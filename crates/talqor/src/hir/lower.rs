//! Typed AST -> HIR lowering, static type resolution, flow-sensitive nullable
//! narrowing, and fail-fast span-accurate diagnostics (Milestone 1B, ADR 0012).

use super::intrinsics::{is_builtin, is_stdlib_intrinsic, stdlib_intrinsic_return_ty};
use super::nodes::{
    ClassInfo, FuncSig, HirClass, HirConstValue, HirEnum, HirEnumVariant, HirExpr,
    HirExternFunction, HirField, HirFunction, HirLowering, HirMatchExprArm, HirMatchPattern,
    HirMatchStmtArm, HirModule, HirParam, HirStmt, HirVtableSlot, ModuleConstInfo, VarInfo,
};
use super::ty::TyKind;
use crate::ast;
use crate::common::{DiagnosticBag, Span};
use std::collections::{HashMap, HashSet, VecDeque};

#[derive(Debug, Default, Clone)]
struct NullGuard {
    when_true_non_null: HashSet<String>,
    when_false_non_null: HashSet<String>,
}

#[derive(Debug, Clone, Copy)]
enum ValueStructMutation<'a> {
    FieldAssign(&'a str),
    MethodCall(&'a str),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum WeakTargetError {
    NonNullableClass(String),
    ValueStruct(String),
    InvalidType(TyKind),
}

impl HirLowering {
    // -----------------------------------------------------------------------
    // Entry point: multi-pass module lowering (zero thread-local globals)
    // -----------------------------------------------------------------------

    pub fn lower(mut self, program: &ast::Program) -> Result<HirModule, DiagnosticBag> {
        match self.lower_inner(program) {
            Ok(module) => Ok(module),
            Err(()) => Err(self.diagnostics),
        }
    }

    pub(super) fn lower_sub_module(
        mut self,
        program: &ast::Program,
    ) -> Result<
        (
            HirModule,
            i64,
            usize,
            HashMap<String, std::rc::Rc<HirModule>>,
            HashSet<String>,
        ),
        DiagnosticBag,
    > {
        match self.lower_inner(program) {
            Ok(module) => Ok((
                module,
                self.next_class_id,
                self.closure_counter,
                self.module_cache,
                self.imported_init_modules,
            )),
            Err(()) => Err(self.diagnostics),
        }
    }

    fn lower_inner(&mut self, program: &ast::Program) -> Result<HirModule, ()> {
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
                ast::TopLevelDecl::VarDecl(v) if v.is_exported => {
                    self.exported_symbols.push(v.name.node.clone());
                }
                _ => {}
            }
        }
        // Snapshot imported module constants as initially active at top level before
        // Pass 1 pre-registers this module's own top-level `const`s into `self.module_consts`.
        self.active_top_level_consts = self.module_consts.clone();
        self.compute_imported_struct_mutating_methods();

        // Pass 1a: pre-register enums and reserve class/structure names + IDs
        // so forward type references resolve to TyKind::Class(Name) / TyKind::Enum(Name) regardless of order.
        for decl in &program.decls {
            match decl {
                ast::TopLevelDecl::Enum(e) => {
                    self.pre_register_enum(e);
                }
                ast::TopLevelDecl::Class(c) => {
                    self.pre_register_class_name(
                        &c.name.node,
                        false,
                        c.super_class.as_ref().map(|s| s.node.clone()),
                    );
                }
                ast::TopLevelDecl::Structure(s) => {
                    self.pre_register_class_name(&s.name.node, true, None);
                }
                _ => {}
            }
        }

        // Pass 1a.2: resolve enum variant payload types once all enum/class/struct names exist.
        for decl in &program.decls {
            if let ast::TopLevelDecl::Enum(e) = decl {
                self.resolve_enum_payload_types(e);
            }
        }

        // Pass 1a.3: validate class inheritance targets (existing class, non-struct, acyclic)
        // before flattening inherited fields/methods in Pass 1b.
        self.validate_class_inheritance_hierarchy(program);

        // Pass 1a.5: pre-register top-level `const` declarations in source order so
        // functions, methods, and class field defaults declared above OR below a top-level
        // `const` see all module constants (while preserving const-to-const order).
        self.pre_register_module_consts(program);

        // Pass 1b: collect externs, iterators, class/structure members, and function signatures
        let mut top_level_env: HashMap<String, TyKind> = self
            .module_consts
            .iter()
            .map(|(k, info)| (k.clone(), info.ty.clone()))
            .collect();

        // Register `class` declarations in topological parent-before-child order so derived
        // classes always see flattened ancestor fields and inherited methods even when
        // declared before their base class.
        let topo_classes = self.topological_class_decls(program);
        for c in &topo_classes {
            self.register_class(c, false, &top_level_env);
        }

        for decl in &program.decls {
            match decl {
                ast::TopLevelDecl::Extern(e) => {
                    self.register_extern(e);
                }
                ast::TopLevelDecl::Iterator(it) => {
                    let is_variadic = it.params.iter().any(|p| p.is_variadic);
                    let min_arity = it
                        .params
                        .iter()
                        .filter(|p| p.default.is_none() && !p.is_variadic)
                        .count();
                    let params: Vec<TyKind> = it
                        .params
                        .iter()
                        .map(|p| self.resolve_type(&p.type_ann))
                        .collect();
                    self.functions.insert(
                        it.name.node.clone(),
                        FuncSig {
                            params,
                            min_arity,
                            is_variadic,
                            return_ty: TyKind::Iterator,
                            is_async: false,
                        },
                    );
                }
                ast::TopLevelDecl::Class(_) => {
                    // Already registered in topological order above.
                }
                ast::TopLevelDecl::Structure(s) => {
                    self.register_structure(s, &top_level_env);
                }
                ast::TopLevelDecl::VarDecl(v) => {
                    if v.prefix == ast::VarPrefix::Const {
                        if let Some(existing) = self.module_consts.get(&v.name.node).cloned() {
                            if existing.value.is_none()
                                && existing.ty == TyKind::Any
                                && v.type_ann.is_none()
                            {
                                if let Some(ref init) = v.init {
                                    if let Some(inferred) =
                                        self.infer_ast_expr_ty(init, &top_level_env, None, None)
                                    {
                                        if inferred != TyKind::Void && inferred != TyKind::None {
                                            if let Some(entry) =
                                                self.module_consts.get_mut(&v.name.node)
                                            {
                                                entry.ty = inferred.clone();
                                            }
                                            top_level_env.insert(v.name.node.clone(), inferred);
                                            continue;
                                        }
                                    }
                                }
                            }
                            top_level_env.insert(v.name.node.clone(), existing.ty);
                        }
                    } else {
                        let ty = if let Some(ref tr) = v.type_ann {
                            Some(self.resolve_type(tr))
                        } else if let Some(ref init) = v.init {
                            self.infer_ast_expr_ty(init, &top_level_env, None, None)
                                .map(|t| self.adjust_inferred_weak_ty(t, v.is_weak))
                        } else {
                            None
                        };
                        if let Some(ty) = ty {
                            top_level_env.insert(v.name.node.clone(), ty);
                        }
                    }
                }
                ast::TopLevelDecl::Function(f) => {
                    let mut param_env = top_level_env.clone();
                    let is_variadic = f.params.iter().any(|p| p.is_variadic);
                    let min_arity = f
                        .params
                        .iter()
                        .filter(|p| p.default.is_none() && !p.is_variadic)
                        .count();
                    let params: Vec<TyKind> = f
                        .params
                        .iter()
                        .map(|p| {
                            let ty = self.resolve_type(&p.type_ann);
                            param_env.insert(p.name.node.clone(), ty.clone());
                            ty
                        })
                        .collect();
                    let return_ty = if let Some(ref t) = f.return_type {
                        self.resolve_type(t)
                    } else {
                        self.infer_block_return_ty_pass1(&f.body, &mut param_env, None)
                            .unwrap_or(TyKind::Void)
                    };
                    self.functions.insert(
                        f.name.node.clone(),
                        FuncSig {
                            params,
                            min_arity,
                            is_variadic,
                            return_ty,
                            is_async: f.is_async,
                        },
                    );
                }
                _ => {}
            }
        }

        // Validate value-type structs for infinite-size direct or mutual by-value cycles
        // once all Pass 1b field types are registered.
        self.validate_recursive_value_structs(program);
        // Refine transitive mutating-method sets across all structs (including forward-declared
        // inline struct fields).
        self.compute_program_struct_mutating_methods(program);
        self.refine_tier2_module_consts(program, &mut top_level_env);

        // Pass 1c: refine inferred return types for functions/methods that forward-called
        // functions or closure constants declared later in the file.
        self.refine_unannotated_returns_pass1(program, &top_level_env);
        if self.refine_tier2_module_consts(program, &mut top_level_env) {
            self.refine_unannotated_returns_pass1(program, &top_level_env);
        }

        // Pass 1d: propagate refined ancestor return types, enforce `override` rules &
        // invariant signatures, and assign deterministic root-to-leaf `vtable_slots`.
        self.finalize_class_inheritance_and_vtables(&topo_classes);

        // Pass 2: lower declarations and statements
        let mut hir_functions = Vec::new();
        let mut hir_classes = Vec::new();
        let mut main_body = Vec::new();

        // Prepend imported module init code (runs before current module's top-level)
        main_body.extend(self.imported_init.drain(..));

        Self::collect_mutably_captured_in_decls(&program.decls, &mut self.mutably_captured_spans);

        // Lower classes in topological parent-before-child order so inherited field defaults
        // are always lowered before subclasses clone them.
        for c in &topo_classes {
            let hir_class = self.lower_class(c, false);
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

        for decl in &program.decls {
            match decl {
                ast::TopLevelDecl::Function(f) => {
                    hir_functions.push(self.lower_function(f));
                }
                ast::TopLevelDecl::Iterator(it) => {
                    hir_functions.push(self.lower_iterator(it));
                }
                ast::TopLevelDecl::Class(_) => {
                    // Already lowered in topological order above.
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
                    if v.prefix == ast::VarPrefix::Const {
                        self.lower_top_level_const(v, &mut main_body);
                    } else {
                        main_body.push(self.lower_var_decl(v));
                    }
                }
                ast::TopLevelDecl::Stmt(s) => {
                    main_body.extend(self.lower_stmt(s));
                }
                _ => {}
            }
        }

        // Assemble functions: imported functions -> current module functions -> lifted closures
        let mut all_functions = std::mem::take(&mut self.imported_functions);
        all_functions.extend(hir_functions);
        all_functions.append(&mut self.pending_closures);

        let mut all_classes = std::mem::take(&mut self.imported_classes);
        all_classes.extend(hir_classes);

        let mut all_enum_defs = std::mem::take(&mut self.imported_enums);
        let mut own_enum_names: Vec<String> = self.enum_defs.keys().cloned().collect();
        own_enum_names.sort();
        for name in own_enum_names {
            if let Some(def) = self.enum_defs.remove(&name) {
                if !all_enum_defs.iter().any(|existing| existing.name == def.name) {
                    all_enum_defs.push(def);
                }
            }
        }

        if self.diagnostics.has_errors() {
            return Err(());
        }

        let exported_set: HashSet<&str> =
            self.exported_symbols.iter().map(|s| s.as_str()).collect();
        let own_or_reexported_consts = std::mem::take(&mut self.module_consts)
            .into_iter()
            .filter(|(name, info)| !info.is_imported || exported_set.contains(name.as_str()))
            .collect();

        Ok(HirModule {
            functions: all_functions,
            main_body,
            classes: all_classes,
            externs: std::mem::take(&mut self.externs),
            enums: std::mem::take(&mut self.enums),
            enum_defs: all_enum_defs,
            consts: own_or_reexported_consts,
        })
    }

    // -----------------------------------------------------------------------
    // Cross-module scope & symbol API (used by sibling hir/ submodules)
    // -----------------------------------------------------------------------

    pub(super) fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    pub(super) fn pop_scope(&mut self) {
        if let Some(popped) = self.scopes.pop() {
            for name in popped.keys() {
                self.narrowed_non_null.remove(name);
            }
        }
    }

    pub(super) fn define_var(&mut self, name: &str, ty: TyKind) {
        self.define_var_full(name, ty, false, false, None, None);
    }

    pub(super) fn define_var_with_const(&mut self, name: &str, ty: TyKind, is_const: bool) {
        self.define_var_full(name, ty, is_const, false, None, None);
    }

    fn define_var_full(
        &mut self,
        name: &str,
        ty: TyKind,
        is_const: bool,
        is_weak: bool,
        closure_param_tys: Option<Vec<TyKind>>,
        closure_ret_ty: Option<TyKind>,
    ) {
        self.narrowed_non_null.remove(name);
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(
                name.to_string(),
                VarInfo {
                    ty,
                    is_const,
                    is_weak,
                    is_mutably_captured: false,
                    closure_param_tys,
                    closure_ret_ty,
                },
            );
        }
    }

    pub(super) fn mark_var_mutably_captured(&mut self, name: &str, span: Span) {
        if self.mutably_captured_spans.contains(&span) {
            if let Some(info) = self.scopes.last_mut().and_then(|s| s.get_mut(name)) {
                info.is_mutably_captured = true;
            }
        }
    }

    pub(super) fn is_var_mutably_captured(&self, name: &str) -> bool {
        if self.is_innermost_local(name) {
            let floor = self.closure_scope_floor.min(self.scopes.len());
            for scope in self.scopes[floor..].iter().rev() {
                if let Some(info) = scope.get(name) {
                    return info.is_mutably_captured;
                }
            }
            return false;
        }
        if self.find_capture(name).is_some() {
            return self.current_closure_mutated_captures.contains(name);
        }
        self.lookup_declared_var(name)
            .is_some_and(|info| info.is_mutably_captured)
    }

    fn intersect_var_closure_sig(
        &mut self,
        name: &str,
        rhs_param_tys: Option<Vec<TyKind>>,
        rhs_ret_ty: Option<TyKind>,
    ) {
        for scope in self.scopes.iter_mut().rev() {
            if let Some(info) = scope.get_mut(name) {
                if info.closure_param_tys != rhs_param_tys {
                    info.closure_param_tys = None;
                }
                if info.closure_ret_ty != rhs_ret_ty {
                    info.closure_ret_ty = None;
                }
                return;
            }
        }
    }

    fn lookup_outer_var_info(&self, name: &str) -> Option<VarInfo> {
        let floor = self.closure_scope_floor.min(self.scopes.len());
        for scope in self.scopes[..floor].iter().rev() {
            if let Some(info) = scope.get(name) {
                return Some(info.clone());
            }
        }
        None
    }

    fn infer_expr_closure_sig(&self, expr: &HirExpr) -> (Option<Vec<TyKind>>, Option<TyKind>) {
        match expr {
            HirExpr::ClosureCreate { func_name, .. } => {
                if let Some(f) = self
                    .pending_closures
                    .iter()
                    .rev()
                    .find(|f| f.name == *func_name)
                {
                    let user_param_tys: Vec<TyKind> =
                        f.params.iter().skip(1).map(|p| p.ty.clone()).collect();
                    (Some(user_param_tys), Some(f.return_ty.clone()))
                } else if let Some(sig) = self.functions.get(func_name) {
                    let user_param_tys: Vec<TyKind> = sig.params.iter().skip(1).cloned().collect();
                    (Some(user_param_tys), Some(sig.return_ty.clone()))
                } else {
                    (None, None)
                }
            }
            HirExpr::Var { name, ty } => {
                if let TyKind::Func { params, ret } = ty.non_null() {
                    return (Some(params.clone()), Some((**ret).clone()));
                }
                if let Some(info) = self.lookup_declared_var(name) {
                    (info.closure_param_tys, info.closure_ret_ty)
                } else if !self.is_local_or_captured_var(name) {
                    if let Some(sig) = self.functions.get(name) {
                        let ret_ty = if sig.is_async {
                            TyKind::Task
                        } else {
                            sig.return_ty.clone()
                        };
                        (Some(sig.params.clone()), Some(ret_ty))
                    } else {
                        (None, None)
                    }
                } else {
                    (None, None)
                }
            }
            HirExpr::CaptureGet { idx, ty } => {
                if let TyKind::Func { params, ret } = ty.non_null() {
                    return (Some(params.clone()), Some((**ret).clone()));
                }
                let Some(cap_name) = self
                    .current_captures
                    .as_ref()
                    .and_then(|caps| caps.get(*idx))
                    .map(|(n, _)| n.as_str())
                else {
                    return (None, None);
                };
                if let Some(info) = self.lookup_outer_var_info(cap_name) {
                    (info.closure_param_tys, info.closure_ret_ty)
                } else {
                    (None, None)
                }
            }
            HirExpr::ModuleConstGet { slot_key, ty } => {
                if let TyKind::Func { params, ret } = ty.non_null() {
                    return (Some(params.clone()), Some((**ret).clone()));
                }
                if let Some(name) = self.const_slot_names.get(slot_key) {
                    if let Some(sig) = self.module_const_closure_sigs.get(name) {
                        return sig.clone();
                    }
                    if let Some(info) = self.module_consts.get(name) {
                        if info.closure_param_tys.is_some() || info.closure_ret_ty.is_some() {
                            return (info.closure_param_tys.clone(), info.closure_ret_ty.clone());
                        }
                    }
                }
                for qmap in self.qualified_module_consts.values() {
                    for info in qmap.values() {
                        if info.slot_key == Some(*slot_key) {
                            return (info.closure_param_tys.clone(), info.closure_ret_ty.clone());
                        }
                    }
                }
                (None, None)
            }
            HirExpr::FieldGet { field_ty, .. } => match field_ty.non_null() {
                TyKind::Func { params, ret } => (Some(params.clone()), Some((**ret).clone())),
                _ => (None, None),
            },
            HirExpr::IndexGet { ret_ty, .. } => match ret_ty.non_null() {
                TyKind::Func { params, ret } => (Some(params.clone()), Some((**ret).clone())),
                _ => (None, None),
            },
            HirExpr::BitCast { expr: inner, ty } => {
                if let TyKind::Func { params, ret } = ty.non_null() {
                    (Some(params.clone()), Some((**ret).clone()))
                } else if matches!(ty, TyKind::Closure | TyKind::Nullable(_)) {
                    self.infer_expr_closure_sig(inner)
                } else {
                    (None, None)
                }
            }
            _ => (None, None),
        }
    }

    pub(super) fn lookup_var(&self, name: &str) -> Option<TyKind> {
        let info = self.lookup_declared_var(name)?;
        if self.narrowed_non_null.contains(name) {
            Some(info.ty.non_null().clone())
        } else {
            Some(info.ty)
        }
    }

    pub(super) fn lookup_declared_var(&self, name: &str) -> Option<VarInfo> {
        if self.in_function_depth > 0 {
            for scope in self.scopes[1..].iter().rev() {
                if let Some(info) = scope.get(name) {
                    return Some(info.clone());
                }
            }
            if self.module_consts.contains_key(name) {
                return None;
            }
            return self.scopes.first().and_then(|s| s.get(name)).cloned();
        }
        for scope in self.scopes.iter().rev() {
            if let Some(info) = scope.get(name) {
                return Some(info.clone());
            }
        }
        None
    }

    pub(super) fn is_shadowed_by_local_scope(&self, name: &str) -> bool {
        if let Some(ref captures) = self.current_captures {
            if captures.iter().any(|(n, _)| n == name) {
                return true;
            }
        }
        if self.in_function_depth > 0 {
            self.scopes[1..].iter().any(|scope| scope.contains_key(name))
        } else {
            self.scopes.iter().any(|scope| scope.contains_key(name))
        }
    }

    pub(super) fn lookup_visible_module_const(&self, name: &str) -> Option<&ModuleConstInfo> {
        if self.is_shadowed_by_local_scope(name) {
            return None;
        }
        if self.in_function_depth > 0 {
            self.module_consts.get(name)
        } else {
            self.active_top_level_consts.get(name)
        }
    }

    pub(super) fn materialize_tier1_const(val: &HirConstValue, ty: &TyKind) -> HirExpr {
        let lit = match val {
            HirConstValue::Int(v) => HirExpr::IntLit(*v),
            HirConstValue::Float(v) => HirExpr::FloatLit(*v),
            HirConstValue::Bool(v) => HirExpr::BoolLit(*v),
            HirConstValue::Str(s) => HirExpr::StringLit(s.clone()),
            HirConstValue::None => HirExpr::NoneLit,
        };
        if lit.ty() == *ty {
            lit
        } else {
            HirExpr::BitCast {
                expr: Box::new(lit),
                ty: ty.clone(),
            }
        }
    }

    fn materialize_module_const_read(&self, name: &str, info: &ModuleConstInfo) -> HirExpr {
        let effective_ty = if self.narrowed_non_null.contains(name) {
            info.ty.non_null().clone()
        } else {
            info.ty.clone()
        };
        if let Some(ref val) = info.value {
            Self::materialize_tier1_const(val, &effective_ty)
        } else if let Some(slot_key) = info.slot_key {
            let get_expr = HirExpr::ModuleConstGet {
                slot_key,
                ty: info.ty.clone(),
            };
            if effective_ty == info.ty {
                get_expr
            } else {
                HirExpr::BitCast {
                    expr: Box::new(get_expr),
                    ty: effective_ty,
                }
            }
        } else {
            Self::poison_expr()
        }
    }

    fn find_const_container_root(&self, mut expr: &HirExpr) -> Option<String> {
        if !matches!(
            expr.ty(),
            TyKind::List(_)
                | TyKind::Dict
                | TyKind::Vector
                | TyKind::Tuple
                | TyKind::Any
                | TyKind::PyObject
        ) {
            return None;
        }
        loop {
            match expr {
                HirExpr::ModuleConstGet { slot_key, .. } => {
                    return Some(
                        self.const_slot_names
                            .get(slot_key)
                            .cloned()
                            .unwrap_or_else(|| "<const>".to_string()),
                    );
                }
                HirExpr::Var { name, .. } => {
                    if name != "self" {
                        if let Some(declared) = self.lookup_declared_var(name) {
                            if declared.is_const {
                                return Some(name.clone());
                            }
                        }
                    }
                    return None;
                }
                HirExpr::CaptureGet { idx, .. } => {
                    if let Some(cap_name) = self
                        .current_captures
                        .as_ref()
                        .and_then(|caps| caps.get(*idx))
                        .map(|(n, _)| n.clone())
                    {
                        if cap_name != "self" {
                            if let Some(declared) = self
                                .lookup_outer_var_info(&cap_name)
                                .or_else(|| self.lookup_declared_var(&cap_name))
                            {
                                if declared.is_const {
                                    return Some(cap_name);
                                }
                            }
                        }
                    }
                    return None;
                }
                HirExpr::BitCast { expr: inner, .. }
                | HirExpr::IndexGet { object: inner, .. } => {
                    expr = inner;
                }
                _ => return None,
            }
        }
    }

    // -----------------------------------------------------------------------
    // Structured type resolution
    // -----------------------------------------------------------------------

    pub(super) fn resolve_type(&mut self, type_ref: &ast::TypeRef) -> TyKind {
        if let Some(ref fn_sig) = type_ref.fn_sig {
            let params: Vec<TyKind> = fn_sig.params.iter().map(|p| self.resolve_type(p)).collect();
            let ret = fn_sig
                .ret
                .as_ref()
                .map(|r| self.resolve_type(r))
                .unwrap_or(TyKind::Void);
            let func_ty = TyKind::Func {
                params,
                ret: Box::new(ret),
            };
            return if type_ref.nullable {
                TyKind::nullable(func_ty)
            } else {
                func_ty
            };
        }
        if type_ref.segments.is_empty()
            || type_ref.segments.iter().any(|s| s.node.is_empty())
        {
            // Synthetic error-recovery TypeRef produced after a parser diagnostic.
            return TyKind::Any;
        }

        let path: Vec<&str> = type_ref.segments.iter().map(|s| s.node.as_str()).collect();
        let display_name = path.join(".");

        if path.as_slice() != ["list"] && !type_ref.type_args.is_empty() {
            for arg in &type_ref.type_args {
                let _ = self.resolve_type(arg);
            }
            self.emit_unique_error(
                type_ref.span,
                format!("type '{}' does not accept type arguments", display_name),
            );
        }

        let base_ty = match path.as_slice() {
            ["Number", "int8" | "int16" | "int32" | "int64"] => TyKind::Int64,
            ["Number", "uint8" | "uint16" | "uint32" | "uint64"] => TyKind::Int64,
            ["Number", "float16" | "float32" | "float64"] => TyKind::Float64,
            ["Number", "decimal128" | "decimal256"] => TyKind::Float64,
            ["Const", "bool"] => TyKind::Bool,
            ["Character", "string" | "document"] => TyKind::String,
            ["Character", "char"] => TyKind::Int64,
            ["Const" | "Number" | "Character" | "Dataset" | "Extended" | "Exception", "none"] => {
                TyKind::None
            }
            ["Dataset", "list"] => TyKind::untyped_list(),
            ["Dataset", "tuple"] => TyKind::Tuple,
            ["Dataset", "dict"] => TyKind::Dict,
            ["Dataset", "vector"] => TyKind::Vector,
            ["Dataset", "tensor"] => TyKind::Tensor,
            ["Extended", "Function"] => TyKind::Closure,
            ["Extended", "Iterator"] => TyKind::Iterator,
            ["Extended", "Class"] => TyKind::Object,
            ["Extended", "Structure"] => TyKind::Object,
            ["Extended", "AsyncTask" | "Task"] => TyKind::Task,
            ["Extended", "PyObject"] => TyKind::PyObject,
            ["Extended", "Tensor"] => TyKind::Tensor,
            ["Extended", "Parameter"] => TyKind::Tensor,
            ["Extended", "Module"] => TyKind::untyped_list(),
            ["Extended", "Any" | "any"] => TyKind::Any,
            ["Exception", _] => TyKind::Exception,
            [name] => match *name {
                "int" | "i64" | "i32" | "i16" | "i8" | "u64" | "u32" | "u16" | "u8" => {
                    TyKind::Int64
                }
                "float" | "f64" | "f32" => TyKind::Float64,
                "bool" => TyKind::Bool,
                "str" | "string" => TyKind::String,
                "list" => {
                    if type_ref.type_args.is_empty() {
                        TyKind::untyped_list()
                    } else if type_ref.type_args.len() == 1 {
                        let elem_ty = self.resolve_type(&type_ref.type_args[0]);
                        TyKind::list_of(elem_ty)
                    } else {
                        for arg in &type_ref.type_args {
                            let _ = self.resolve_type(arg);
                        }
                        self.emit_unique_error(
                            type_ref.span,
                            "list[...] expects exactly 1 type argument".to_string(),
                        );
                        TyKind::untyped_list()
                    }
                }
                "vec" | "vector" => TyKind::Vector,
                "dict" => TyKind::Dict,
                "tuple" => TyKind::Tuple,
                "tensor" => TyKind::Tensor,
                "any" => TyKind::Any,
                "none" => TyKind::None,
                _ if self.enum_defs.contains_key(*name) => {
                    if self.enum_defs[*name].has_payload {
                        TyKind::Enum((*name).to_string())
                    } else {
                        TyKind::Int64
                    }
                }
                _ if self.enums.contains_key(*name) => TyKind::Int64,
                _ if self.classes.contains_key(*name) => TyKind::Class((*name).to_string()),
                _ => {
                    self.emit_unique_error(
                        type_ref.span,
                        format!("unknown type '{}'", display_name),
                    );
                    TyKind::Any
                }
            },
            _ => {
                self.emit_unique_error(
                    type_ref.span,
                    format!("unknown type '{}'", display_name),
                );
                TyKind::Any
            }
        };

        if type_ref.nullable {
            TyKind::nullable(base_ty)
        } else {
            base_ty
        }
    }

    // -----------------------------------------------------------------------
    // Extern, Enum, Class, and Structure registration (Pass 1)
    // -----------------------------------------------------------------------

    fn emit_unique_error(&mut self, span: Span, message: String) {
        let exists = self
            .diagnostics
            .diagnostics
            .iter()
            .any(|d| d.span == span && d.message == message);
        if !exists {
            self.diagnostics.error(span, message);
        }
    }

    fn is_valid_weak_target_ty(&self, ty: &TyKind) -> Result<String, WeakTargetError> {
        match ty {
            TyKind::Nullable(inner) => match inner.as_ref() {
                TyKind::Class(class_name) => match self.classes.get(class_name) {
                    Some(cls_info) if cls_info.is_structure => {
                        Err(WeakTargetError::ValueStruct(class_name.clone()))
                    }
                    Some(_) => Ok(class_name.clone()),
                    None => Err(WeakTargetError::InvalidType(ty.clone())),
                },
                _ => Err(WeakTargetError::InvalidType(ty.clone())),
            },
            TyKind::Class(class_name) => match self.classes.get(class_name) {
                Some(cls_info) if cls_info.is_structure => {
                    Err(WeakTargetError::ValueStruct(class_name.clone()))
                }
                Some(_) => Err(WeakTargetError::NonNullableClass(class_name.clone())),
                None => Err(WeakTargetError::InvalidType(ty.clone())),
            },
            _ => Err(WeakTargetError::InvalidType(ty.clone())),
        }
    }

    fn adjust_inferred_weak_ty(&self, ty: TyKind, is_weak: bool) -> TyKind {
        if !is_weak {
            return ty;
        }
        match &ty {
            TyKind::Class(cls_name)
                if self
                    .classes
                    .get(cls_name)
                    .map_or(false, |info| !info.is_structure) =>
            {
                TyKind::nullable(ty)
            }
            _ => ty,
        }
    }

    fn emit_weak_target_diagnostic(
        &mut self,
        err: WeakTargetError,
        name: &str,
        is_field: bool,
        span: Span,
    ) -> Option<TyKind> {
        match err {
            WeakTargetError::NonNullableClass(cls_name) => {
                let msg = if is_field {
                    format!(
                        "weak field '{}' must have a nullable class type '{}?'",
                        name, cls_name
                    )
                } else {
                    format!(
                        "weak reference '{}' must have a nullable class type '{}?'",
                        name, cls_name
                    )
                };
                self.diagnostics.error(span, msg);
                Some(TyKind::nullable(TyKind::Class(cls_name)))
            }
            WeakTargetError::ValueStruct(struct_name) => {
                self.diagnostics.error(
                    span,
                    format!(
                        "cannot declare weak reference to value struct '{}'; only reference 'class' types support 'weak'",
                        struct_name
                    ),
                );
                Some(TyKind::nullable(TyKind::Class(struct_name)))
            }
            WeakTargetError::InvalidType(bad_ty) => {
                self.diagnostics.error(
                    span,
                    format!(
                        "weak reference requires a nullable class type, found '{}'",
                        bad_ty
                    ),
                );
                None
            }
        }
    }

    fn register_extern(&mut self, e: &ast::ExternDecl) {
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

        let mut param_tys: Vec<TyKind> = Vec::new();
        for p in &e.params {
            let ty = self.resolve_type(&p.type_ann);
            if ty != TyKind::Any && !Self::is_extern_legal_ty(&ty) {
                self.diagnostics.error(
                    p.span,
                    format!(
                        "type '{}' is not supported across extern boundary in v1 (param '{}')",
                        ty, p.name.node
                    ),
                );
            }
            param_tys.push(ty);
        }

        let return_ty = e
            .return_type
            .as_ref()
            .map(|t| self.resolve_type(t))
            .unwrap_or(TyKind::Void);
        if return_ty != TyKind::Void
            && return_ty != TyKind::Any
            && !Self::is_extern_legal_ty(&return_ty)
        {
            let span = e
                .return_type
                .as_ref()
                .map(|t| t.span)
                .unwrap_or(e.span);
            self.diagnostics.error(
                span,
                format!(
                    "return type '{}' is not supported across extern boundary in v1 (function '{}')",
                    return_ty, e.name.node
                ),
            );
        }

        let is_variadic = e.params.iter().any(|p| p.is_variadic);
        let min_arity = e
            .params
            .iter()
            .filter(|p| p.default.is_none() && !p.is_variadic)
            .count();

        self.functions.insert(
            e.name.node.clone(),
            FuncSig {
                params: param_tys.clone(),
                min_arity,
                is_variadic,
                return_ty: return_ty.clone(),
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

    fn is_extern_legal_ty(ty: &TyKind) -> bool {
        matches!(
            ty,
            TyKind::Int64 | TyKind::Float64 | TyKind::Bool | TyKind::String
        )
    }

    fn pre_register_enum(&mut self, e: &ast::EnumDecl) {
        let mut variants_map = HashMap::new();
        let mut variants_vec = Vec::with_capacity(e.variants.len());
        let mut seen_discs: HashMap<i64, String> = HashMap::new();
        let mut next_discriminant: i64 = 0;
        let has_payload = e.variants.iter().any(|v| !v.fields.is_empty());

        for variant in &e.variants {
            let disc = if let Some(ref disc_expr) = variant.discriminant {
                match self.eval_enum_discriminant(disc_expr) {
                    Some(val) => val,
                    None => {
                        self.diagnostics.error(
                            disc_expr.span,
                            format!(
                                "enum discriminant for '{}.{}' must be an integer literal",
                                e.name.node, variant.name.node
                            ),
                        );
                        next_discriminant
                    }
                }
            } else {
                next_discriminant
            };
            next_discriminant = disc.wrapping_add(1);
            if variants_map
                .insert(variant.name.node.clone(), disc)
                .is_some()
            {
                self.diagnostics.error(
                    variant.span,
                    format!(
                        "duplicate variant '{}' in enum '{}'",
                        variant.name.node, e.name.node
                    ),
                );
            } else {
                if let Some(prev_name) = seen_discs.insert(disc, variant.name.node.clone()) {
                    if has_payload {
                        self.diagnostics.error(
                            variant.span,
                            format!(
                                "duplicate discriminant {} in payload enum '{}' (used by '{}' and '{}')",
                                disc, e.name.node, prev_name, variant.name.node
                            ),
                        );
                    }
                }
                variants_vec.push(HirEnumVariant {
                    name: variant.name.node.clone(),
                    discriminant: disc,
                    payload_tys: Vec::new(),
                });
            }
        }

        let type_id = if has_payload {
            let id = self.next_class_id;
            self.next_class_id += 1;
            id
        } else {
            0
        };

        self.enums.insert(e.name.node.clone(), variants_map);
        self.enum_defs.insert(
            e.name.node.clone(),
            HirEnum {
                name: e.name.node.clone(),
                type_id,
                has_payload,
                variants: variants_vec,
            },
        );
    }

    fn resolve_enum_payload_types(&mut self, e: &ast::EnumDecl) {
        let mut resolved_variants = Vec::new();
        for variant in &e.variants {
            let payload_tys: Vec<TyKind> = variant
                .fields
                .iter()
                .map(|tr| self.resolve_type(tr))
                .collect();
            resolved_variants.push((variant.name.node.clone(), payload_tys));
        }
        if let Some(def) = self.enum_defs.get_mut(&e.name.node) {
            for (v_name, payload_tys) in resolved_variants {
                if let Some(hv) = def.variants.iter_mut().find(|v| v.name == v_name) {
                    hv.payload_tys = payload_tys;
                }
            }
        }
    }

    fn eval_enum_discriminant(&self, expr: &ast::Expr) -> Option<i64> {
        match &expr.node {
            ast::ExprKind::IntLiteral(s) => Some(self.parse_int(s)),
            ast::ExprKind::UnaryOp {
                op: ast::UnaryOp::Neg,
                operand,
            } => self
                .eval_enum_discriminant(operand)
                .map(|v| v.wrapping_neg()),
            ast::ExprKind::Grouped(inner) => self.eval_enum_discriminant(inner),
            _ => None,
        }
    }

    fn pre_register_class_name(
        &mut self,
        name: &str,
        is_structure: bool,
        super_class: Option<String>,
    ) {
        if self.classes.contains_key(name) {
            return;
        }
        let class_id = self.next_class_id;
        self.next_class_id += 1;
        self.classes.insert(
            name.to_string(),
            ClassInfo {
                class_id,
                is_structure,
                super_class,
                fields: Vec::new(),
                field_defaults_ast: Vec::new(),
                field_defaults_hir: Vec::new(),
                field_declaring_class: HashMap::new(),
                methods: HashMap::new(),
                method_targets: HashMap::new(),
                method_declaring_class: HashMap::new(),
                own_method_names: Vec::new(),
                static_methods: HashMap::new(),
                has_init: false,
                private_fields: Vec::new(),
                private_methods: Vec::new(),
                const_fields: Vec::new(),
                weak_fields: Vec::new(),
                vtable_slots: Vec::new(),
            },
        );
    }

    fn validate_class_inheritance_hierarchy(&mut self, program: &ast::Program) {
        let mut class_super_spans: HashMap<String, Span> = HashMap::new();
        let mut class_order: Vec<String> = Vec::new();
        for decl in &program.decls {
            if let ast::TopLevelDecl::Class(c) = decl {
                class_order.push(c.name.node.clone());
                if let Some(ref sup) = c.super_class {
                    class_super_spans.insert(c.name.node.clone(), sup.span);
                }
            }
        }

        // 1. Validate that every declared `super_class` names an in-scope reference `class`.
        for name in &class_order {
            let sup_opt = self
                .classes
                .get(name)
                .and_then(|ci| ci.super_class.clone());
            let Some(sup_name) = sup_opt else {
                continue;
            };
            let span = class_super_spans
                .get(name)
                .copied()
                .unwrap_or_else(|| Span::new(0, 0));
            match self.classes.get(&sup_name) {
                None => {
                    let msg = if self.enums.contains_key(&sup_name)
                        || self.functions.contains_key(&sup_name)
                    {
                        format!(
                            "class '{}' cannot inherit from non-class type '{}'",
                            name, sup_name
                        )
                    } else {
                        format!("unknown base class '{}' for class '{}'", sup_name, name)
                    };
                    self.diagnostics.error(span, msg);
                    if let Some(ci) = self.classes.get_mut(name) {
                        ci.super_class = None;
                    }
                }
                Some(sup_info) if sup_info.is_structure => {
                    self.diagnostics.error(
                        span,
                        format!(
                            "class '{}' cannot inherit from value struct '{}'; only reference 'class' types can be subclassed",
                            name, sup_name
                        ),
                    );
                    if let Some(ci) = self.classes.get_mut(name) {
                        ci.super_class = None;
                    }
                }
                Some(_) => {}
            }
        }

        // 2. Reject cyclic inheritance chains (`class A : A`, `A : B` + `B : A`, etc.).
        let mut reported_cycle: HashSet<String> = HashSet::new();
        for start in &class_order {
            if reported_cycle.contains(start) {
                continue;
            }
            let mut path: Vec<String> = Vec::new();
            let mut pos_in_path: HashMap<String, usize> = HashMap::new();
            let mut cur = start.clone();
            while let Some(next) = self
                .classes
                .get(&cur)
                .and_then(|ci| ci.super_class.clone())
            {
                pos_in_path.insert(cur.clone(), path.len());
                path.push(cur.clone());
                if let Some(&cycle_start_idx) = pos_in_path.get(&next) {
                    let mut chain: Vec<String> = path[cycle_start_idx..].to_vec();
                    chain.push(next.clone());
                    for node in &chain {
                        reported_cycle.insert(node.clone());
                        if let Some(ci) = self.classes.get_mut(node) {
                            ci.super_class = None;
                        }
                    }
                    let span = class_super_spans
                        .get(&chain[0])
                        .copied()
                        .unwrap_or_else(|| Span::new(0, 0));
                    self.diagnostics.error(
                        span,
                        format!("cyclic class inheritance detected: {}", chain.join(" -> ")),
                    );
                    break;
                }
                cur = next;
            }
        }
    }

    fn topological_class_decls<'a>(&self, program: &'a ast::Program) -> Vec<&'a ast::ClassDecl> {
        let mut by_name: HashMap<&str, &'a ast::ClassDecl> = HashMap::new();
        let mut order: Vec<&'a ast::ClassDecl> = Vec::new();
        for decl in &program.decls {
            if let ast::TopLevelDecl::Class(c) = decl {
                by_name.insert(c.name.node.as_str(), c);
                order.push(c);
            }
        }

        let mut visited: HashSet<&str> = HashSet::new();
        let mut out: Vec<&'a ast::ClassDecl> = Vec::with_capacity(order.len());
        fn visit<'a>(
            c: &'a ast::ClassDecl,
            by_name: &HashMap<&str, &'a ast::ClassDecl>,
            classes: &HashMap<String, ClassInfo>,
            visited: &mut HashSet<&'a str>,
            out: &mut Vec<&'a ast::ClassDecl>,
        ) {
            if !visited.insert(c.name.node.as_str()) {
                return;
            }
            if let Some(sup_name) = classes
                .get(&c.name.node)
                .and_then(|ci| ci.super_class.as_deref())
            {
                if let Some(&sup_decl) = by_name.get(sup_name) {
                    visit(sup_decl, by_name, classes, visited, out);
                }
            }
            out.push(c);
        }
        for c in order {
            visit(c, &by_name, &self.classes, &mut visited, &mut out);
        }
        out
    }

    // -----------------------------------------------------------------------
    // Two-tier module `const` pre-registration, folding & Pass-2 lowering
    // -----------------------------------------------------------------------

    fn pre_register_module_consts(&mut self, program: &ast::Program) {
        let mut sequential_consts = self.module_consts.clone();
        let mut top_level_let_env: HashMap<String, TyKind> = HashMap::new();

        for decl in &program.decls {
            let ast::TopLevelDecl::VarDecl(v) = decl else {
                continue;
            };
            if v.prefix != ast::VarPrefix::Const {
                let ty = if let Some(ref tr) = v.type_ann {
                    self.resolve_type(tr)
                } else if let Some(ref init) = v.init {
                    self.infer_ast_expr_ty(init, &top_level_let_env, None, None)
                        .map(|t| self.adjust_inferred_weak_ty(t, v.is_weak))
                        .unwrap_or(TyKind::Any)
                } else {
                    TyKind::Any
                };
                sequential_consts.remove(&v.name.node);
                top_level_let_env.insert(v.name.node.clone(), ty);
                continue;
            }

            top_level_let_env.remove(&v.name.node);
            let annotated_ty = v.type_ann.as_ref().map(|tr| self.resolve_type(tr));

            if !v.is_weak {
                if let Some(ref init) = v.init {
                    let valid_ann = match &v.type_ann {
                        Some(tr) => self.try_resolve_type_quiet(tr).is_some(),
                        None => true,
                    };
                    if valid_ann {
                        if let Some((folded_val, folded_ty)) = self.try_fold_tier1_const_decl(
                            init,
                            annotated_ty.as_ref(),
                            &sequential_consts,
                            &top_level_let_env,
                        ) {
                            let info = ModuleConstInfo {
                                ty: folded_ty,
                                value: Some(folded_val),
                                slot_key: None,
                                closure_param_tys: None,
                                closure_ret_ty: None,
                                is_imported: false,
                            };
                            sequential_consts.insert(v.name.node.clone(), info.clone());
                            self.module_consts.insert(v.name.node.clone(), info);
                            continue;
                        }
                    }
                }
            }

            let mut env_for_infer: HashMap<String, TyKind> = sequential_consts
                .iter()
                .map(|(k, info)| (k.clone(), info.ty.clone()))
                .collect();
            for (k, t) in &top_level_let_env {
                env_for_infer.insert(k.clone(), t.clone());
            }

            let ty = if let Some(decl_ty) = annotated_ty {
                if v.is_weak && !decl_ty.is_nullable() {
                    TyKind::nullable(decl_ty)
                } else {
                    decl_ty
                }
            } else if let Some(ref init) = v.init {
                self.infer_ast_expr_ty(init, &env_for_infer, None, None)
                    .filter(|t| *t != TyKind::Void && *t != TyKind::None)
                    .map(|t| self.adjust_inferred_weak_ty(t, v.is_weak))
                    .unwrap_or(TyKind::Any)
            } else {
                TyKind::Any
            };

            let (mut closure_param_tys, mut closure_ret_ty) = (None, None);
            if let TyKind::Func {
                ref params,
                ref ret,
            } = ty
            {
                closure_param_tys = Some(params.clone());
                closure_ret_ty = Some((**ret).clone());
                self.module_const_closure_sigs
                    .insert(v.name.node.clone(), (closure_param_tys.clone(), closure_ret_ty.clone()));
            } else if ty == TyKind::Closure {
                if let Some(ref init) = v.init {
                    if let Some((p_tys, r_ty)) = self.infer_pass1_closure_sig(init, &env_for_infer)
                    {
                        closure_param_tys = p_tys.clone();
                        closure_ret_ty = r_ty.clone();
                        self.module_const_closure_sigs
                            .insert(v.name.node.clone(), (p_tys, r_ty));
                    }
                }
            }

            let slot_key = self.compute_const_slot_key(&v.name.node);
            self.const_slot_names
                .insert(slot_key, v.name.node.clone());
            let info = ModuleConstInfo {
                ty,
                value: None,
                slot_key: Some(slot_key),
                closure_param_tys,
                closure_ret_ty,
                is_imported: false,
            };
            sequential_consts.insert(v.name.node.clone(), info.clone());
            self.module_consts.insert(v.name.node.clone(), info);
        }
    }

    fn refine_unannotated_returns_pass1(
        &mut self,
        program: &ast::Program,
        top_level_env: &HashMap<String, TyKind>,
    ) {
        for decl in &program.decls {
            match decl {
                ast::TopLevelDecl::Function(f) if f.return_type.is_none() => {
                    let mut param_env = top_level_env.clone();
                    for p in &f.params {
                        let ty = self.resolve_type(&p.type_ann);
                        param_env.insert(p.name.node.clone(), ty);
                    }
                    if let Some(inferred) =
                        self.infer_block_return_ty_pass1(&f.body, &mut param_env, None)
                    {
                        if let Some(sig) = self.functions.get_mut(&f.name.node) {
                            sig.return_ty = inferred;
                        }
                    }
                }
                ast::TopLevelDecl::Class(c) => {
                    self.refine_class_method_returns_pass1(
                        &c.name.node,
                        &c.members,
                        top_level_env,
                    );
                }
                ast::TopLevelDecl::Structure(s) => {
                    let as_class_members: Vec<ast::ClassMember> = s
                        .members
                        .iter()
                        .cloned()
                        .map(|m| match m {
                            ast::StructureMember::Field(f) => ast::ClassMember::Field(f),
                            ast::StructureMember::Method(f) => ast::ClassMember::Method(f),
                        })
                        .collect();
                    self.refine_class_method_returns_pass1(
                        &s.name.node,
                        &as_class_members,
                        top_level_env,
                    );
                }
                _ => {}
            }
        }
    }

    fn refine_tier2_module_consts(
        &mut self,
        program: &ast::Program,
        top_level_env: &mut HashMap<String, TyKind>,
    ) -> bool {
        let mut changed = false;
        let mut sequential_env: HashMap<String, TyKind> = self
            .active_top_level_consts
            .iter()
            .map(|(k, info)| (k.clone(), info.ty.clone()))
            .collect();

        for decl in &program.decls {
            let ast::TopLevelDecl::VarDecl(v) = decl else {
                continue;
            };
            if v.prefix != ast::VarPrefix::Const {
                let ty = if let Some(ref tr) = v.type_ann {
                    Some(self.resolve_type(tr))
                } else if let Some(ref init) = v.init {
                    self.infer_ast_expr_ty(init, &sequential_env, None, None)
                        .map(|t| self.adjust_inferred_weak_ty(t, v.is_weak))
                } else {
                    None
                };
                if let Some(ty) = ty {
                    sequential_env.insert(v.name.node.clone(), ty.clone());
                    top_level_env.insert(v.name.node.clone(), ty);
                }
                continue;
            }

            if let Some(existing) = self.module_consts.get(&v.name.node).cloned() {
                let mut updated_ty = existing.ty.clone();
                let mut updated_param_tys = existing.closure_param_tys.clone();
                let mut updated_ret_ty = existing.closure_ret_ty.clone();
                if existing.value.is_none() {
                    if let Some(ref init) = v.init {
                        if v.type_ann.is_none() {
                            if let Some(inferred) =
                                self.infer_ast_expr_ty(init, &sequential_env, None, None)
                            {
                                if inferred != TyKind::Void && inferred != TyKind::None {
                                    updated_ty = inferred;
                                }
                            }
                        }
                        if let TyKind::Func {
                            ref params,
                            ref ret,
                        } = updated_ty
                        {
                            updated_param_tys = Some(params.clone());
                            updated_ret_ty = Some((**ret).clone());
                            self.module_const_closure_sigs.insert(
                                v.name.node.clone(),
                                (updated_param_tys.clone(), updated_ret_ty.clone()),
                            );
                        } else if updated_ty == TyKind::Closure {
                            if let Some((p_tys, r_ty)) =
                                self.infer_pass1_closure_sig(init, &sequential_env)
                            {
                                updated_param_tys = p_tys.clone();
                                updated_ret_ty = r_ty.clone();
                                self.module_const_closure_sigs
                                    .insert(v.name.node.clone(), (p_tys, r_ty));
                            }
                        }
                    }
                }
                if updated_ty != existing.ty
                    || updated_param_tys != existing.closure_param_tys
                    || updated_ret_ty != existing.closure_ret_ty
                {
                    changed = true;
                }
                if let Some(entry) = self.module_consts.get_mut(&v.name.node) {
                    entry.ty = updated_ty.clone();
                    entry.closure_param_tys = updated_param_tys;
                    entry.closure_ret_ty = updated_ret_ty;
                }
                sequential_env.insert(v.name.node.clone(), updated_ty.clone());
                top_level_env.insert(v.name.node.clone(), updated_ty);
            }
        }
        changed
    }

    fn infer_pass1_closure_sig(
        &mut self,
        expr: &ast::Expr,
        env: &HashMap<String, TyKind>,
    ) -> Option<(Option<Vec<TyKind>>, Option<TyKind>)> {
        match &Self::unwrap_grouped(expr).node {
            ast::ExprKind::ArrowFunction { params, body } => {
                let mut inner_env = env.clone();
                let mut param_tys = Vec::with_capacity(params.len());
                for p in params {
                    let p_ty = p
                        .type_ann
                        .as_ref()
                        .map(|t| self.resolve_type(t))
                        .unwrap_or(TyKind::Int64);
                    inner_env.insert(p.name.node.clone(), p_ty.clone());
                    param_tys.push(p_ty);
                }
                let ret_ty = self
                    .infer_ast_expr_ty(body, &inner_env, None, None)
                    .unwrap_or(TyKind::Void);
                Some((Some(param_tys), Some(ret_ty)))
            }
            ast::ExprKind::AnonFunction {
                params,
                return_type,
                body,
                ..
            } => {
                let mut inner_env = env.clone();
                let mut param_tys = Vec::with_capacity(params.len());
                for p in params {
                    let p_ty = self.resolve_type(&p.type_ann);
                    inner_env.insert(p.name.node.clone(), p_ty.clone());
                    param_tys.push(p_ty);
                }
                let ret_ty = if let Some(ref rt) = return_type {
                    self.resolve_type(rt)
                } else {
                    self.infer_block_return_ty_pass1(body, &mut inner_env, None)
                        .unwrap_or(TyKind::Void)
                };
                Some((Some(param_tys), Some(ret_ty)))
            }
            ast::ExprKind::Ident(src_name) => {
                if let Some(env_ty) = env.get(src_name) {
                    if let TyKind::Func { params, ret } = env_ty.non_null() {
                        return Some((Some(params.clone()), Some((**ret).clone())));
                    }
                    if !matches!(env_ty, TyKind::Closure | TyKind::Any) {
                        return None;
                    }
                }
                if let Some((p, r)) = self.module_const_closure_sigs.get(src_name) {
                    if p.is_some() || r.is_some() {
                        return Some((p.clone(), r.clone()));
                    }
                }
                self.module_consts.get(src_name).and_then(|info| {
                    if info.closure_param_tys.is_some() || info.closure_ret_ty.is_some() {
                        Some((info.closure_param_tys.clone(), info.closure_ret_ty.clone()))
                    } else {
                        None
                    }
                })
            }
            ast::ExprKind::MemberAccess { object, field } => {
                if let ast::ExprKind::Ident(mod_name) = &object.node {
                    if !env.contains_key(mod_name) {
                        if let Some(info) = self.classes.get(mod_name) {
                            if info.static_methods.contains_key(&field.node) {
                                let mangled = format!("{}_{}", mod_name, field.node);
                                if let Some(sig) = self.functions.get(&mangled) {
                                    let r_ty = if sig.is_async {
                                        TyKind::Task
                                    } else {
                                        sig.return_ty.clone()
                                    };
                                    return Some((Some(sig.params.clone()), Some(r_ty)));
                                }
                            }
                        } else if !self.enums.contains_key(mod_name) {
                            if let Some(cinfo) = self
                                .qualified_module_consts
                                .get(mod_name)
                                .and_then(|q| q.get(&field.node))
                            {
                                if cinfo.closure_param_tys.is_some()
                                    || cinfo.closure_ret_ty.is_some()
                                {
                                    return Some((
                                        cinfo.closure_param_tys.clone(),
                                        cinfo.closure_ret_ty.clone(),
                                    ));
                                }
                            }
                        }
                    }
                }
                None
            }
            ast::ExprKind::Cast {
                target_type,
                expr: inner,
            } => {
                let target_ty = self.try_resolve_type_quiet(target_type)?;
                if let TyKind::Func { params, ret } = target_ty.non_null() {
                    Some((Some(params.clone()), Some((**ret).clone())))
                } else if matches!(target_ty, TyKind::Closure | TyKind::Nullable(_)) {
                    self.infer_pass1_closure_sig(inner, env)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn try_resolve_type_quiet(&self, type_ref: &ast::TypeRef) -> Option<TyKind> {
        if let Some(ref fn_sig) = type_ref.fn_sig {
            let mut params = Vec::with_capacity(fn_sig.params.len());
            for p in &fn_sig.params {
                params.push(self.try_resolve_type_quiet(p)?);
            }
            let ret = match &fn_sig.ret {
                Some(r) => self.try_resolve_type_quiet(r)?,
                None => TyKind::Void,
            };
            let func_ty = TyKind::Func {
                params,
                ret: Box::new(ret),
            };
            return Some(if type_ref.nullable {
                TyKind::nullable(func_ty)
            } else {
                func_ty
            });
        }
        if type_ref.segments.is_empty()
            || type_ref.segments.iter().any(|s| s.node.is_empty())
        {
            return None;
        }
        let path: Vec<&str> = type_ref.segments.iter().map(|s| s.node.as_str()).collect();
        if path.as_slice() != ["list"] && !type_ref.type_args.is_empty() {
            return None;
        }
        let base_ty = match path.as_slice() {
            ["Number", "int8" | "int16" | "int32" | "int64"] => TyKind::Int64,
            ["Number", "uint8" | "uint16" | "uint32" | "uint64"] => TyKind::Int64,
            ["Number", "float16" | "float32" | "float64"] => TyKind::Float64,
            ["Number", "decimal128" | "decimal256"] => TyKind::Float64,
            ["Const", "bool"] => TyKind::Bool,
            ["Character", "string" | "document"] => TyKind::String,
            ["Character", "char"] => TyKind::Int64,
            ["Const" | "Number" | "Character" | "Dataset" | "Extended" | "Exception", "none"] => {
                TyKind::None
            }
            ["Dataset", "list"] => TyKind::untyped_list(),
            ["Dataset", "tuple"] => TyKind::Tuple,
            ["Dataset", "dict"] => TyKind::Dict,
            ["Dataset", "vector"] => TyKind::Vector,
            ["Dataset", "tensor"] => TyKind::Tensor,
            ["Extended", "Function"] => TyKind::Closure,
            ["Extended", "Iterator"] => TyKind::Iterator,
            ["Extended", "Class" | "Structure"] => TyKind::Object,
            ["Extended", "AsyncTask" | "Task"] => TyKind::Task,
            ["Extended", "PyObject"] => TyKind::PyObject,
            ["Extended", "Tensor" | "Parameter"] => TyKind::Tensor,
            ["Extended", "Module"] => TyKind::untyped_list(),
            ["Extended", "Any" | "any"] => TyKind::Any,
            ["Exception", _] => TyKind::Exception,
            [name] => match *name {
                "int" | "i64" | "i32" | "i16" | "i8" | "u64" | "u32" | "u16" | "u8" => {
                    TyKind::Int64
                }
                "float" | "f64" | "f32" => TyKind::Float64,
                "bool" => TyKind::Bool,
                "str" | "string" => TyKind::String,
                "list" => {
                    if type_ref.type_args.is_empty() {
                        TyKind::untyped_list()
                    } else if type_ref.type_args.len() == 1 {
                        let elem_ty = self.try_resolve_type_quiet(&type_ref.type_args[0])?;
                        TyKind::list_of(elem_ty)
                    } else {
                        return None;
                    }
                }
                "vec" | "vector" => TyKind::Vector,
                "dict" => TyKind::Dict,
                "tuple" => TyKind::Tuple,
                "tensor" => TyKind::Tensor,
                "any" => TyKind::Any,
                "none" => TyKind::None,
                _ if self.enum_defs.contains_key(*name) => {
                    if self.enum_defs[*name].has_payload {
                        TyKind::Enum((*name).to_string())
                    } else {
                        TyKind::Int64
                    }
                }
                _ if self.enums.contains_key(*name) => TyKind::Int64,
                _ if self.classes.contains_key(*name) => TyKind::Class((*name).to_string()),
                _ => return None,
            },
            _ => return None,
        };
        Some(if type_ref.nullable {
            TyKind::nullable(base_ty)
        } else {
            base_ty
        })
    }

    fn try_fold_tier1_const_decl(
        &self,
        init: &ast::Expr,
        annotated_ty: Option<&TyKind>,
        visible_consts: &HashMap<String, ModuleConstInfo>,
        shadowed_vars: &HashMap<String, TyKind>,
    ) -> Option<(HirConstValue, TyKind)> {
        let (mut val, expr_ty) =
            self.eval_tier1_const_expr(init, visible_consts, shadowed_vars)?;
        match annotated_ty {
            Some(decl_ty) => {
                if *decl_ty == TyKind::Void || !self.is_assignable_to(&expr_ty, decl_ty) {
                    return None;
                }
                if *decl_ty == TyKind::Float64 {
                    if let HirConstValue::Int(i) = val {
                        val = HirConstValue::Float(i as f64);
                    }
                } else if let TyKind::Nullable(ref inner) = decl_ty {
                    if **inner == TyKind::Float64 {
                        if let HirConstValue::Int(i) = val {
                            val = HirConstValue::Float(i as f64);
                        }
                    }
                }
                Some((val, decl_ty.clone()))
            }
            None => {
                if expr_ty == TyKind::None || expr_ty == TyKind::Void {
                    return None;
                }
                Some((val, expr_ty))
            }
        }
    }

    fn eval_tier1_cast_value(
        &self,
        val: HirConstValue,
        src_ty: TyKind,
        target_ty: TyKind,
    ) -> Option<(HirConstValue, TyKind)> {
        if src_ty == target_ty {
            return Some((val, target_ty));
        }
        if target_ty == TyKind::Void || src_ty == TyKind::Void {
            return None;
        }
        if target_ty == TyKind::Int64
            && matches!(
                src_ty,
                TyKind::Int64 | TyKind::Float64 | TyKind::Bool | TyKind::String | TyKind::Any
            )
        {
            let i = match val {
                HirConstValue::Int(i) => i,
                HirConstValue::Float(f)
                    if f.is_finite()
                        && f >= (i64::MIN as f64)
                        && f < (i64::MAX as f64) =>
                {
                    f as i64
                }
                HirConstValue::Bool(b) => i64::from(b),
                HirConstValue::Str(ref s) => s.trim().parse::<i64>().ok()?,
                _ => return None,
            };
            return Some((HirConstValue::Int(i), TyKind::Int64));
        }
        if target_ty == TyKind::Float64
            && matches!(
                src_ty,
                TyKind::Int64 | TyKind::Float64 | TyKind::Bool | TyKind::String | TyKind::Any
            )
        {
            let f = match val {
                HirConstValue::Int(i) => i as f64,
                HirConstValue::Float(f) => f,
                HirConstValue::Bool(b) => {
                    if b {
                        1.0
                    } else {
                        0.0
                    }
                }
                HirConstValue::Str(ref s) => s.trim().parse::<f64>().ok().filter(|v| v.is_finite())?,
                _ => return None,
            };
            return Some((HirConstValue::Float(f), TyKind::Float64));
        }
        if target_ty == TyKind::String {
            let s = match val {
                HirConstValue::Str(s) => s,
                HirConstValue::Int(i) => i.to_string(),
                HirConstValue::Float(f) if f.is_finite() => {
                    if f.fract() == 0.0 && f.is_finite() {
                        format!("{:.1}", f)
                    } else {
                        f.to_string()
                    }
                }
                HirConstValue::Bool(b) => if b { "true" } else { "false" }.to_string(),
                HirConstValue::None => "none".to_string(),
                _ => return None,
            };
            return Some((HirConstValue::Str(s), TyKind::String));
        }
        if target_ty == TyKind::Bool {
            match (&val, &src_ty) {
                (HirConstValue::Bool(b), TyKind::Bool | TyKind::Any) => {
                    return Some((HirConstValue::Bool(*b), TyKind::Bool));
                }
                (HirConstValue::Bool(b), TyKind::Nullable(inner)) if **inner == TyKind::Bool => {
                    return Some((HirConstValue::Bool(*b), TyKind::Bool));
                }
                _ => return None,
            }
        }
        if let TyKind::Nullable(ref target_inner) = target_ty {
            if src_ty == TyKind::None {
                return Some((HirConstValue::None, target_ty));
            }
            if self.is_assignable_to(&src_ty, &target_ty) || src_ty == TyKind::Any {
                let coerced_val = if src_ty == TyKind::Int64 && **target_inner == TyKind::Float64 {
                    match val {
                        HirConstValue::Int(i) => HirConstValue::Float(i as f64),
                        _ => return None,
                    }
                } else {
                    val
                };
                return Some((coerced_val, target_ty));
            }
        }
        if let TyKind::Nullable(ref src_inner) = src_ty {
            if **src_inner == target_ty && val != HirConstValue::None {
                return Some((val, target_ty));
            }
            if target_ty == TyKind::Any {
                return Some((val, TyKind::Any));
            }
        }
        if target_ty == TyKind::Any {
            return Some((val, TyKind::Any));
        }
        None
    }

    fn eval_tier1_const_expr(
        &self,
        expr: &ast::Expr,
        visible_consts: &HashMap<String, ModuleConstInfo>,
        shadowed_vars: &HashMap<String, TyKind>,
    ) -> Option<(HirConstValue, TyKind)> {
        match &expr.node {
            ast::ExprKind::IntLiteral(s) => {
                Some((HirConstValue::Int(self.parse_int(s)), TyKind::Int64))
            }
            ast::ExprKind::FloatLiteral(s) | ast::ExprKind::HighPrecLiteral(s) => {
                Some((HirConstValue::Float(self.parse_float(s)), TyKind::Float64))
            }
            ast::ExprKind::BoolLiteral(b) => Some((HirConstValue::Bool(*b), TyKind::Bool)),
            ast::ExprKind::StringLiteral(s) => {
                Some((HirConstValue::Str(self.unescape_string(s)), TyKind::String))
            }
            ast::ExprKind::CharLiteral(s) => {
                let ch = self.unescape_char(s);
                Some((HirConstValue::Int(ch as i64), TyKind::Int64))
            }
            ast::ExprKind::NoneLiteral => Some((HirConstValue::None, TyKind::None)),
            ast::ExprKind::Grouped(inner) => {
                self.eval_tier1_const_expr(inner, visible_consts, shadowed_vars)
            }
            ast::ExprKind::Ident(name) => {
                if shadowed_vars.contains_key(name) {
                    return None;
                }
                let info = visible_consts.get(name)?;
                let val = info.value.as_ref()?;
                Some((val.clone(), info.ty.clone()))
            }
            ast::ExprKind::MemberAccess { object, field } => {
                if let ast::ExprKind::Ident(enum_name) = &object.node {
                    if !shadowed_vars.contains_key(enum_name)
                        && !visible_consts.contains_key(enum_name)
                    {
                        if let Some(variants) = self.enums.get(enum_name) {
                            let is_payload = self
                                .enum_defs
                                .get(enum_name)
                                .map_or(false, |d| d.has_payload);
                            if !is_payload {
                                if let Some(&disc) = variants.get(&field.node) {
                                    return Some((HirConstValue::Int(disc), TyKind::Int64));
                                }
                            }
                        } else if !self.classes.contains_key(enum_name) {
                            if let Some(info) = self
                                .qualified_module_consts
                                .get(enum_name)
                                .and_then(|q| q.get(&field.node))
                            {
                                if let Some(ref val) = info.value {
                                    return Some((val.clone(), info.ty.clone()));
                                }
                            }
                        }
                    }
                }
                None
            }
            ast::ExprKind::Cast {
                target_type,
                expr: inner,
            } => {
                let target_ty = self.try_resolve_type_quiet(target_type)?;
                let (val, src_ty) =
                    self.eval_tier1_const_expr(inner, visible_consts, shadowed_vars)?;
                self.eval_tier1_cast_value(val, src_ty, target_ty)
            }
            ast::ExprKind::Call { callee, args } => {
                if args.len() != 1 {
                    return None;
                }
                let ast::ExprKind::Ident(name) = &callee.node else {
                    return None;
                };
                if shadowed_vars.contains_key(name) || visible_consts.contains_key(name) {
                    return None;
                }
                let target_ty = match name.as_str() {
                    "int" => TyKind::Int64,
                    "float" => TyKind::Float64,
                    "str" => TyKind::String,
                    _ => return None,
                };
                let (val, src_ty) =
                    self.eval_tier1_const_expr(&args[0].value, visible_consts, shadowed_vars)?;
                self.eval_tier1_cast_value(val, src_ty, target_ty)
            }
            ast::ExprKind::UnaryOp { op, operand } => {
                let (val, ty) =
                    self.eval_tier1_const_expr(operand, visible_consts, shadowed_vars)?;
                match op {
                    ast::UnaryOp::Neg => match (val, ty) {
                        (HirConstValue::Int(v), TyKind::Int64) => {
                            Some((HirConstValue::Int(v.wrapping_neg()), TyKind::Int64))
                        }
                        (HirConstValue::Float(v), TyKind::Float64) => {
                            Some((HirConstValue::Float(-v), TyKind::Float64))
                        }
                        _ => None,
                    },
                    ast::UnaryOp::Not => match (val, ty) {
                        (HirConstValue::Bool(b), TyKind::Bool) => {
                            Some((HirConstValue::Bool(!b), TyKind::Bool))
                        }
                        _ => None,
                    },
                    ast::UnaryOp::BitNot => match (val, ty) {
                        (HirConstValue::Int(v), TyKind::Int64) => {
                            Some((HirConstValue::Int(!v), TyKind::Int64))
                        }
                        _ => None,
                    },
                }
            }
            ast::ExprKind::BinaryOp { op, left, right } => {
                use ast::BinaryOp::*;
                let (lval, lty) =
                    self.eval_tier1_const_expr(left, visible_consts, shadowed_vars)?;
                let (rval, rty) =
                    self.eval_tier1_const_expr(right, visible_consts, shadowed_vars)?;

                match op {
                    And => match (lval, lty, rval, rty) {
                        (HirConstValue::Bool(a), TyKind::Bool, HirConstValue::Bool(b), TyKind::Bool) => {
                            Some((HirConstValue::Bool(a && b), TyKind::Bool))
                        }
                        _ => None,
                    },
                    Or => match (lval, lty, rval, rty) {
                        (HirConstValue::Bool(a), TyKind::Bool, HirConstValue::Bool(b), TyKind::Bool) => {
                            Some((HirConstValue::Bool(a || b), TyKind::Bool))
                        }
                        _ => None,
                    },
                    BitAnd | BitOr | BitXor | Shl | Shr => match (lval, lty, rval, rty) {
                        (HirConstValue::Int(a), TyKind::Int64, HirConstValue::Int(b), TyKind::Int64) => {
                            let res = match op {
                                BitAnd => a & b,
                                BitOr => a | b,
                                BitXor => a ^ b,
                                Shl => a.wrapping_shl((b & 63) as u32),
                                Shr => a.wrapping_shr((b & 63) as u32),
                                _ => unreachable!(),
                            };
                            Some((HirConstValue::Int(res), TyKind::Int64))
                        }
                        _ => None,
                    },
                    Add if lty == TyKind::String && rty == TyKind::String => match (lval, rval) {
                        (HirConstValue::Str(a), HirConstValue::Str(b)) => {
                            Some((HirConstValue::Str(format!("{}{}", a, b)), TyKind::String))
                        }
                        _ => None,
                    },
                    Add | Sub | Mul | Div | Mod | Pow => {
                        if !matches!(lty, TyKind::Int64 | TyKind::Float64)
                            || !matches!(rty, TyKind::Int64 | TyKind::Float64)
                        {
                            return None;
                        }
                        if lty == TyKind::Int64 && rty == TyKind::Int64 {
                            let (HirConstValue::Int(a), HirConstValue::Int(b)) = (lval, rval)
                            else {
                                return None;
                            };
                            let res = match op {
                                Add => a.wrapping_add(b),
                                Sub => a.wrapping_sub(b),
                                Mul => a.wrapping_mul(b),
                                Div => {
                                    if b == 0 {
                                        return None;
                                    }
                                    a.checked_div(b)?
                                }
                                Mod => {
                                    if b == 0 {
                                        return None;
                                    }
                                    a.checked_rem(b)?
                                }
                                Pow => {
                                    let exp = u32::try_from(b).ok()?;
                                    a.checked_pow(exp)?
                                }
                                _ => unreachable!(),
                            };
                            Some((HirConstValue::Int(res), TyKind::Int64))
                        } else {
                            let a_f = match lval {
                                HirConstValue::Int(i) => i as f64,
                                HirConstValue::Float(f) => f,
                                _ => return None,
                            };
                            let b_f = match rval {
                                HirConstValue::Int(i) => i as f64,
                                HirConstValue::Float(f) => f,
                                _ => return None,
                            };
                            let res = match op {
                                Add => a_f + b_f,
                                Sub => a_f - b_f,
                                Mul => a_f * b_f,
                                Div => {
                                    if b_f == 0.0 {
                                        return None;
                                    }
                                    a_f / b_f
                                }
                                Mod => {
                                    if b_f == 0.0 {
                                        return None;
                                    }
                                    a_f % b_f
                                }
                                Pow => {
                                    let p = a_f.powf(b_f);
                                    if p.is_nan() {
                                        return None;
                                    }
                                    p
                                }
                                _ => unreachable!(),
                            };
                            Some((HirConstValue::Float(res), TyKind::Float64))
                        }
                    }
                    Lt | Le | Gt | Ge => {
                        if matches!(lty, TyKind::Int64 | TyKind::Float64)
                            && matches!(rty, TyKind::Int64 | TyKind::Float64)
                        {
                            let cmp = if lty == TyKind::Int64 && rty == TyKind::Int64 {
                                let (HirConstValue::Int(a), HirConstValue::Int(b)) = (lval, rval)
                                else {
                                    return None;
                                };
                                match op {
                                    Lt => a < b,
                                    Le => a <= b,
                                    Gt => a > b,
                                    Ge => a >= b,
                                    _ => unreachable!(),
                                }
                            } else {
                                let a_f = match lval {
                                    HirConstValue::Int(i) => i as f64,
                                    HirConstValue::Float(f) => f,
                                    _ => return None,
                                };
                                let b_f = match rval {
                                    HirConstValue::Int(i) => i as f64,
                                    HirConstValue::Float(f) => f,
                                    _ => return None,
                                };
                                match op {
                                    Lt => a_f < b_f,
                                    Le => a_f <= b_f,
                                    Gt => a_f > b_f,
                                    Ge => a_f >= b_f,
                                    _ => unreachable!(),
                                }
                            };
                            Some((HirConstValue::Bool(cmp), TyKind::Bool))
                        } else if lty == TyKind::String && rty == TyKind::String {
                            let (HirConstValue::Str(a), HirConstValue::Str(b)) = (lval, rval)
                            else {
                                return None;
                            };
                            let cmp = match op {
                                Lt => a < b,
                                Le => a <= b,
                                Gt => a > b,
                                Ge => a >= b,
                                _ => unreachable!(),
                            };
                            Some((HirConstValue::Bool(cmp), TyKind::Bool))
                        } else {
                            None
                        }
                    }
                    StrictEq => {
                        if !self.are_equality_comparable(&lty, &rty) {
                            return None;
                        }
                        let eq = match (lval, rval) {
                            (HirConstValue::Int(a), HirConstValue::Int(b)) => a == b,
                            (HirConstValue::Float(a), HirConstValue::Float(b)) => a == b,
                            (HirConstValue::Bool(a), HirConstValue::Bool(b)) => a == b,
                            (HirConstValue::Str(a), HirConstValue::Str(b)) => a == b,
                            (HirConstValue::None, HirConstValue::None) => true,
                            _ => false,
                        };
                        Some((HirConstValue::Bool(eq), TyKind::Bool))
                    }
                    Eq | Ne => {
                        if !self.are_equality_comparable(&lty, &rty) {
                            return None;
                        }
                        let eq = match (lval, rval) {
                            (HirConstValue::Int(a), HirConstValue::Int(b)) => a == b,
                            (HirConstValue::Float(a), HirConstValue::Float(b)) => a == b,
                            (HirConstValue::Int(a), HirConstValue::Float(b)) => (a as f64) == b,
                            (HirConstValue::Float(a), HirConstValue::Int(b)) => a == (b as f64),
                            (HirConstValue::Bool(a), HirConstValue::Bool(b)) => a == b,
                            (HirConstValue::Str(a), HirConstValue::Str(b)) => a == b,
                            (HirConstValue::None, HirConstValue::None) => true,
                            (HirConstValue::None, _) | (_, HirConstValue::None) => false,
                            _ => return None,
                        };
                        let res = if *op == Ne { !eq } else { eq };
                        Some((HirConstValue::Bool(res), TyKind::Bool))
                    }
                }
            }
            _ => None,
        }
    }

    fn lower_top_level_const(&mut self, v: &ast::VarDeclStmt, main_body: &mut Vec<HirStmt>) {
        if v.is_weak {
            self.emit_unique_error(
                v.span,
                "module-level 'const' cannot be declared 'weak'; use 'let weak' or a class field"
                    .to_string(),
            );
            let fallback_ty = v
                .type_ann
                .as_ref()
                .and_then(|tr| self.try_resolve_type_quiet(tr))
                .map(|t| {
                    if t.is_nullable() {
                        t
                    } else {
                        TyKind::nullable(t)
                    }
                })
                .or_else(|| self.module_consts.get(&v.name.node).map(|c| c.ty.clone()))
                .unwrap_or(TyKind::Any);
            let slot_key = self.compute_const_slot_key(&v.name.node);
            self.const_slot_names
                .insert(slot_key, v.name.node.clone());
            let info = ModuleConstInfo {
                ty: fallback_ty,
                value: None,
                slot_key: Some(slot_key),
                closure_param_tys: None,
                closure_ret_ty: None,
                is_imported: false,
            };
            if let Some(root_scope) = self.scopes.first_mut() {
                root_scope.remove(&v.name.node);
            }
            self.narrowed_non_null.remove(&v.name.node);
            self.module_consts.insert(v.name.node.clone(), info.clone());
            self.active_top_level_consts
                .insert(v.name.node.clone(), info);
            return;
        }

        let diag_before = self.diagnostics.diagnostics.len();

        let annotated_ty = v.type_ann.as_ref().map(|tr| self.resolve_type(tr));
        if let (Some(ref tr), Some(TyKind::Void)) = (&v.type_ann, &annotated_ty) {
            self.diagnostics.error(
                tr.span,
                format!("variable '{}' cannot have void type", v.name.node),
            );
        }

        let Some(ref init_ast) = v.init else {
            self.diagnostics.error(
                v.span,
                format!("const variable '{}' must have an initializer", v.name.node),
            );
            let fallback_ty = annotated_ty.unwrap_or(TyKind::Any);
            let slot_key = self.compute_const_slot_key(&v.name.node);
            self.const_slot_names
                .insert(slot_key, v.name.node.clone());
            let info = ModuleConstInfo {
                ty: fallback_ty,
                value: None,
                slot_key: Some(slot_key),
                closure_param_tys: None,
                closure_ret_ty: None,
                is_imported: false,
            };
            if let Some(root_scope) = self.scopes.first_mut() {
                root_scope.remove(&v.name.node);
            }
            self.narrowed_non_null.remove(&v.name.node);
            self.module_consts.insert(v.name.node.clone(), info.clone());
            self.active_top_level_consts
                .insert(v.name.node.clone(), info);
            return;
        };

        // Lower `init_ast` BEFORE activating `v.name.node` in `active_top_level_consts`
        // so const-to-const forward references and self-references fail with exact `Span`.
        let init_expr = self.lower_expr_allow_await_with_expected(init_ast, annotated_ty.as_ref());

        let (final_ty, coerced_init) = match annotated_ty.clone() {
            Some(decl_ty) => {
                let coerced = match self.coerce_expr_to(init_expr.clone(), &decl_ty) {
                    Some(c) => c,
                    None => {
                        self.diagnostics.error(
                            init_ast.span,
                            format!(
                                "type mismatch in declaration of '{}': expected '{}', found '{}'",
                                v.name.node,
                                decl_ty,
                                init_expr.ty()
                            ),
                        );
                        init_expr
                    }
                };
                (decl_ty, coerced)
            }
            None => {
                let inferred = init_expr.ty();
                if matches!(init_expr, HirExpr::NoneLit) {
                    self.diagnostics.error(
                        v.span,
                        format!(
                            "cannot infer type for '{}' from 'none'; add an explicit nullable type annotation (e.g. ': T?')",
                            v.name.node
                        ),
                    );
                    (TyKind::Any, init_expr)
                } else if inferred == TyKind::Void {
                    self.diagnostics.error(
                        init_ast.span,
                        format!(
                            "cannot initialize variable '{}' with a void expression",
                            v.name.node
                        ),
                    );
                    (TyKind::Any, HirExpr::NoneLit)
                } else {
                    (inferred, init_expr)
                }
            }
        };

        let had_const_errors = self.diagnostics.diagnostics.len() > diag_before;
        let shadowed_top_vars: HashMap<String, TyKind> = self
            .scopes
            .first()
            .map(|s| s.iter().map(|(k, vi)| (k.clone(), vi.ty.clone())).collect())
            .unwrap_or_default();

        // Top-level `const` takes lexical precedence at top level over any earlier `let` of the same name.
        if let Some(root_scope) = self.scopes.first_mut() {
            root_scope.remove(&v.name.node);
        }
        self.narrowed_non_null.remove(&v.name.node);

        if !had_const_errors {
            if let Some((folded_val, folded_ty)) = self.try_fold_tier1_const_decl(
                init_ast,
                annotated_ty.as_ref(),
                &self.active_top_level_consts,
                &shadowed_top_vars,
            ) {
                let info = ModuleConstInfo {
                    ty: folded_ty,
                    value: Some(folded_val),
                    slot_key: None,
                    closure_param_tys: None,
                    closure_ret_ty: None,
                    is_imported: false,
                };
                self.module_consts.insert(v.name.node.clone(), info.clone());
                self.active_top_level_consts
                    .insert(v.name.node.clone(), info);
                return;
            }
        }

        let slot_key = self.compute_const_slot_key(&v.name.node);
        self.const_slot_names
            .insert(slot_key, v.name.node.clone());
        let (closure_param_tys, closure_ret_ty) = self.infer_expr_closure_sig(&coerced_init);
        if closure_param_tys.is_some() || closure_ret_ty.is_some() {
            self.module_const_closure_sigs.insert(
                v.name.node.clone(),
                (closure_param_tys.clone(), closure_ret_ty.clone()),
            );
        } else {
            self.module_const_closure_sigs.remove(&v.name.node);
        }

        main_body.push(HirStmt::ModuleConstInit {
            slot_key,
            value: coerced_init,
            ty: final_ty.clone(),
        });

        let info = ModuleConstInfo {
            ty: final_ty,
            value: None,
            slot_key: Some(slot_key),
            closure_param_tys,
            closure_ret_ty,
            is_imported: false,
        };
        self.module_consts.insert(v.name.node.clone(), info.clone());
        self.active_top_level_consts
            .insert(v.name.node.clone(), info);
    }

    fn register_class(
        &mut self,
        c: &ast::ClassDecl,
        is_structure: bool,
        top_level_env: &HashMap<String, TyKind>,
    ) {
        let (class_id, super_class) = self
            .classes
            .get(&c.name.node)
            .map(|info| (info.class_id, info.super_class.clone()))
            .unwrap_or_else(|| {
                let id = self.next_class_id;
                self.next_class_id += 1;
                (id, None)
            });

        let has_init_decl = c.members.iter().any(|member| {
            matches!(member, ast::ClassMember::Method(m) if m.name.node == "_init")
        });

        let mut fields = Vec::new();
        let mut field_defaults_ast = Vec::new();
        let mut field_defaults_hir = Vec::new();
        let mut field_declaring_class = HashMap::new();
        let mut known_fields = HashMap::new();
        let mut private_fields = Vec::new();
        let mut const_fields = Vec::new();
        let mut weak_fields = Vec::new();

        // Inherit prefix fields 0..K verbatim from immediate superclass (already flattened).
        if !is_structure {
            if let Some(ref sup_name) = super_class {
                if let Some(sup_info) = self.classes.get(sup_name).cloned() {
                    for (idx, (fname, fty, _)) in sup_info.fields.iter().enumerate() {
                        known_fields.insert(fname.clone(), fty.clone());
                        fields.push((fname.clone(), fty.clone(), idx));
                        field_defaults_ast
                            .push(sup_info.field_defaults_ast.get(idx).cloned().flatten());
                        field_defaults_hir
                            .push(sup_info.field_defaults_hir.get(idx).cloned().flatten());
                        let decl_cls = sup_info
                            .field_declaring_class
                            .get(fname)
                            .cloned()
                            .unwrap_or_else(|| sup_name.clone());
                        field_declaring_class.insert(fname.clone(), decl_cls);
                    }
                    private_fields.extend(sup_info.private_fields);
                    const_fields.extend(sup_info.const_fields);
                    weak_fields.extend(sup_info.weak_fields);
                }
            }
        }

        let mut field_idx = fields.len();

        for member in &c.members {
            if let ast::ClassMember::Field(f) = member {
                let ty = self.resolve_or_infer_field_type(
                    &c.name.node,
                    is_structure,
                    f,
                    &known_fields,
                    top_level_env,
                );
                if let Some(prev_decl_cls) = field_declaring_class.get(&f.name.node) {
                    if prev_decl_cls != &c.name.node {
                        self.diagnostics.error(
                            f.name.span,
                            format!(
                                "field '{}' in class '{}' shadows inherited field from class '{}'",
                                f.name.node, c.name.node, prev_decl_cls
                            ),
                        );
                        continue;
                    }
                }
                known_fields.insert(f.name.node.clone(), ty.clone());
                let is_private =
                    !is_structure && f.annotations.iter().any(|a| a.name.node == "private");
                if is_private {
                    private_fields.push(f.name.node.clone());
                }
                if !f.mutable {
                    const_fields.push(f.name.node.clone());
                }
                if f.is_weak {
                    weak_fields.push(f.name.node.clone());
                }
                fields.push((f.name.node.clone(), ty, field_idx));
                field_defaults_ast.push(f.default.clone());
                field_defaults_hir.push(None);
                field_declaring_class.insert(f.name.node.clone(), c.name.node.clone());
                field_idx += 1;
            }
        }

        // Seed methods from immediate superclass before publishing fields so Pass 1
        // return-type inference inside `Sub` can also resolve inherited `self.m()` / `super.m()`.
        let mut methods = HashMap::new();
        let mut method_targets = HashMap::new();
        let mut method_declaring_class = HashMap::new();
        let mut private_methods = Vec::new();
        if !is_structure {
            if let Some(ref sup_name) = super_class {
                if let Some(sup_info) = self.classes.get(sup_name).cloned() {
                    methods = sup_info.methods;
                    method_targets = sup_info.method_targets;
                    method_declaring_class = sup_info.method_declaring_class;
                    private_methods = sup_info.private_methods;
                }
            }
        }

        // Publish fields & inherited methods first so method return-type inference can resolve `self.<member>`.
        self.classes.insert(
            c.name.node.clone(),
            ClassInfo {
                class_id,
                is_structure,
                super_class: super_class.clone(),
                fields: fields.clone(),
                field_defaults_ast: field_defaults_ast.clone(),
                field_defaults_hir: field_defaults_hir.clone(),
                field_declaring_class: field_declaring_class.clone(),
                methods: methods.clone(),
                method_targets: method_targets.clone(),
                method_declaring_class: method_declaring_class.clone(),
                own_method_names: Vec::new(),
                static_methods: HashMap::new(),
                has_init: has_init_decl,
                private_fields: private_fields.clone(),
                private_methods: private_methods.clone(),
                const_fields: const_fields.clone(),
                weak_fields: weak_fields.clone(),
                vtable_slots: Vec::new(),
            },
        );

        let mut static_methods = HashMap::new();
        let mut own_method_names = Vec::new();
        let mut has_init = false;

        for member in &c.members {
            if let ast::ClassMember::Method(m) = member {
                let is_static = m.annotations.iter().any(|a| a.name.node == "static");
                let is_private = m.annotations.iter().any(|a| a.name.node == "private");
                let mangled = format!("{}_{}", c.name.node, m.name.node);
                if m.name.node == "_init" {
                    has_init = true;
                }
                if is_private && !private_methods.contains(&m.name.node) {
                    private_methods.push(m.name.node.clone());
                } else if !is_private && !is_static && m.name.node != "_init" {
                    // Non-private override widens or keeps non-private visibility.
                    private_methods.retain(|pm| pm != &m.name.node);
                }

                let is_variadic = m.params.iter().any(|p| p.is_variadic);
                let user_min_arity = m
                    .params
                    .iter()
                    .filter(|p| p.default.is_none() && !p.is_variadic)
                    .count();

                let mut param_env = top_level_env.clone();
                let (params, min_arity): (Vec<TyKind>, usize) = if is_static {
                    let ps = m
                        .params
                        .iter()
                        .map(|p| {
                            let ty = self.resolve_type(&p.type_ann);
                            param_env.insert(p.name.node.clone(), ty.clone());
                            ty
                        })
                        .collect();
                    (ps, user_min_arity)
                } else {
                    let self_ty = TyKind::Class(c.name.node.clone());
                    param_env.insert("self".to_string(), self_ty.clone());
                    let mut ps = vec![self_ty];
                    for p in &m.params {
                        let ty = self.resolve_type(&p.type_ann);
                        param_env.insert(p.name.node.clone(), ty.clone());
                        ps.push(ty);
                    }
                    (ps, 1 + user_min_arity)
                };

                let ret_ty = if m.name.node == "_init" {
                    TyKind::Void
                } else if let Some(ref t) = m.return_type {
                    self.resolve_type(t)
                } else {
                    let owner = if is_static {
                        None
                    } else {
                        Some(c.name.node.as_str())
                    };
                    self.infer_block_return_ty_pass1(&m.body, &mut param_env, owner)
                        .unwrap_or(TyKind::Void)
                };

                if is_static {
                    static_methods.insert(m.name.node.clone(), ret_ty.clone());
                } else {
                    methods.insert(m.name.node.clone(), ret_ty.clone());
                    method_targets.insert(m.name.node.clone(), mangled.clone());
                    method_declaring_class.insert(m.name.node.clone(), c.name.node.clone());
                    if m.name.node != "_init"
                        && !is_private
                        && !own_method_names.contains(&m.name.node)
                    {
                        own_method_names.push(m.name.node.clone());
                    }
                }
                self.functions.insert(
                    mangled,
                    FuncSig {
                        params,
                        min_arity,
                        is_variadic,
                        return_ty: ret_ty,
                        is_async: m.is_async,
                    },
                );
            }
        }

        self.classes.insert(
            c.name.node.clone(),
            ClassInfo {
                class_id,
                is_structure,
                super_class,
                fields,
                field_defaults_ast,
                field_defaults_hir,
                field_declaring_class,
                methods,
                method_targets,
                method_declaring_class,
                own_method_names,
                static_methods,
                has_init,
                private_fields,
                private_methods,
                const_fields,
                weak_fields,
                vtable_slots: Vec::new(),
            },
        );

        if is_structure {
            self.compute_struct_mutating_methods_for_class_decl(c);
        }
    }

    fn register_structure(
        &mut self,
        s: &ast::StructureDecl,
        top_level_env: &HashMap<String, TyKind>,
    ) {
        let members: Vec<ast::ClassMember> = s
            .members
            .iter()
            .cloned()
            .map(|m| match m {
                ast::StructureMember::Field(f) => ast::ClassMember::Field(f),
                ast::StructureMember::Method(f) => ast::ClassMember::Method(f),
            })
            .collect();
        let synthetic = ast::ClassDecl {
            annotations: s.annotations.clone(),
            name: s.name.clone(),
            super_class: None,
            members,
            span: s.span,
        };
        self.register_class(&synthetic, true, top_level_env);
    }

    fn finalize_class_inheritance_and_vtables(&mut self, topo_classes: &[&ast::ClassDecl]) {
        // 1. Propagate any refined Pass 1c return types down inherited non-overridden methods.
        for c in topo_classes {
            let Some(sup_name) = self
                .classes
                .get(&c.name.node)
                .and_then(|ci| ci.super_class.clone())
            else {
                continue;
            };
            let Some(sup_info) = self.classes.get(&sup_name).cloned() else {
                continue;
            };
            if let Some(sub_info) = self.classes.get_mut(&c.name.node) {
                for (mname, mret) in &sup_info.methods {
                    if !sub_info.own_method_names.contains(mname) && mname != "_init" {
                        sub_info.methods.insert(mname.clone(), mret.clone());
                    }
                }
            }
        }

        // 2. Enforce all `override` rules and invariant signatures (ADR 0015 §1.2).
        for c in topo_classes {
            let sup_opt = self
                .classes
                .get(&c.name.node)
                .and_then(|ci| ci.super_class.clone());
            let sup_info_opt = sup_opt
                .as_ref()
                .and_then(|s| self.classes.get(s).cloned());

            for member in &c.members {
                let ast::ClassMember::Method(m) = member else {
                    continue;
                };
                let is_static = m.annotations.iter().any(|a| a.name.node == "static");
                let is_private = m.annotations.iter().any(|a| a.name.node == "private");

                if m.name.node == "_init" {
                    if m.is_override {
                        self.diagnostics.error(
                            m.name.span,
                            format!(
                                "constructor '_init' of class '{}' cannot be marked 'override'",
                                c.name.node
                            ),
                        );
                    }
                    continue;
                }
                if is_static {
                    if m.is_override {
                        self.diagnostics.error(
                            m.name.span,
                            format!(
                                "static method '{}.{}' cannot be marked 'override'",
                                c.name.node, m.name.node
                            ),
                        );
                    }
                    continue;
                }

                let ancestor_target = sup_info_opt.as_ref().and_then(|si| {
                    si.method_targets
                        .get(&m.name.node)
                        .map(|t| (t.clone(), si.private_methods.contains(&m.name.node)))
                });
                let ancestor_decl_cls = sup_info_opt.as_ref().and_then(|si| {
                    si.method_declaring_class.get(&m.name.node).cloned()
                });

                match (m.is_override, ancestor_target) {
                    (false, Some((_, anc_is_private))) => {
                        if !anc_is_private {
                            let anc_name = ancestor_decl_cls
                                .as_deref()
                                .or(sup_opt.as_deref())
                                .unwrap_or("base");
                            self.diagnostics.error(
                                m.name.span,
                                format!(
                                    "method '{}' in class '{}' overrides inherited method from '{}'; add explicit 'override' modifier",
                                    m.name.node, c.name.node, anc_name
                                ),
                            );
                        }
                    }
                    (true, None) => {
                        self.diagnostics.error(
                            m.name.span,
                            format!(
                                "method '{}' in class '{}' is marked 'override' but does not override any ancestor method",
                                m.name.node, c.name.node
                            ),
                        );
                    }
                    (true, Some((anc_mangled, anc_is_private))) => {
                        let anc_name = ancestor_decl_cls
                            .as_deref()
                            .or(sup_opt.as_deref())
                            .unwrap_or("base");
                        if anc_is_private {
                            self.diagnostics.error(
                                m.name.span,
                                format!(
                                    "cannot override private method '{}' from class '{}'",
                                    m.name.node, anc_name
                                ),
                            );
                            continue;
                        }
                        if is_private {
                            self.diagnostics.error(
                                m.name.span,
                                format!(
                                    "override method '{}' in class '{}' cannot reduce visibility of non-private method from '{}'",
                                    m.name.node, c.name.node, anc_name
                                ),
                            );
                        }
                        let sub_mangled = format!("{}_{}", c.name.node, m.name.node);
                        if let (Some(sub_sig), Some(base_sig)) = (
                            self.functions.get(&sub_mangled).cloned(),
                            self.functions.get(&anc_mangled).cloned(),
                        ) {
                            let sub_params = if sub_sig.params.is_empty() {
                                &[][..]
                            } else {
                                &sub_sig.params[1..]
                            };
                            let base_params = if base_sig.params.is_empty() {
                                &[][..]
                            } else {
                                &base_sig.params[1..]
                            };
                            if sub_sig.is_async != base_sig.is_async
                                || sub_params != base_params
                                || sub_sig.return_ty != base_sig.return_ty
                                || sub_sig.min_arity != base_sig.min_arity
                                || sub_sig.is_variadic != base_sig.is_variadic
                            {
                                let fmt_sig = |is_async: bool, ps: &[TyKind], ret: &TyKind| {
                                    let pstr: Vec<String> =
                                        ps.iter().map(|t| t.to_string()).collect();
                                    let prefix = if is_async { "async fn" } else { "fn" };
                                    format!("{}({}) -> {}", prefix, pstr.join(", "), ret)
                                };
                                self.diagnostics.error(
                                    m.name.span,
                                    format!(
                                        "override signature mismatch for '{}.{}': expected '{}', found '{}'",
                                        c.name.node,
                                        m.name.node,
                                        fmt_sig(base_sig.is_async, base_params, &base_sig.return_ty),
                                        fmt_sig(sub_sig.is_async, sub_params, &sub_sig.return_ty),
                                    ),
                                );
                            }
                        }
                    }
                    (false, None) => {}
                }
            }
        }

        // 3. Identify all classes participating in an inheritance hierarchy (have a superclass
        // or at least one subclass), then compute deterministic root-to-leaf `vtable_slots`.
        let mut has_subclass: HashSet<String> = HashSet::new();
        for info in self.classes.values() {
            if !info.is_structure {
                let mut cur = info.super_class.as_deref();
                let mut seen = HashSet::new();
                while let Some(anc) = cur {
                    if !seen.insert(anc.to_string()) {
                        break;
                    }
                    has_subclass.insert(anc.to_string());
                    cur = self
                        .classes
                        .get(anc)
                        .and_then(|ci| ci.super_class.as_deref());
                }
            }
        }

        // Build topological order over ALL non-struct classes in `self.classes` (including imported
        // bases that might now have subclasses in this module).
        let mut all_cls_names: Vec<String> = self
            .classes
            .iter()
            .filter(|(_, ci)| !ci.is_structure)
            .map(|(n, _)| n.clone())
            .collect();
        all_cls_names.sort();
        let mut visited: HashSet<String> = HashSet::new();
        let mut topo_all: Vec<String> = Vec::with_capacity(all_cls_names.len());
        fn visit_all(
            name: &str,
            classes: &HashMap<String, ClassInfo>,
            visited: &mut HashSet<String>,
            out: &mut Vec<String>,
        ) {
            if !visited.insert(name.to_string()) {
                return;
            }
            if let Some(sup) = classes
                .get(name)
                .and_then(|ci| ci.super_class.as_deref())
            {
                if classes.contains_key(sup) {
                    visit_all(sup, classes, visited, out);
                }
            }
            out.push(name.to_string());
        }
        for name in &all_cls_names {
            visit_all(name, &self.classes, &mut visited, &mut topo_all);
        }

        let mut newly_virtualized_roots: HashMap<String, Vec<HirVtableSlot>> = HashMap::new();
        for cls_name in topo_all {
            let Some(info) = self.classes.get(&cls_name).cloned() else {
                continue;
            };
            let in_hierarchy = info.super_class.is_some() || has_subclass.contains(&cls_name);
            if !in_hierarchy {
                continue;
            }
            let was_imported_root_without_vtable = info.super_class.is_none()
                && info.vtable_slots.is_empty()
                && self.imported_classes.iter().any(|c| c.name == cls_name);
            // Preserve pre-computed vtable slots for already-finalized imported classes
            // (which already carry exact inherited prefix slots and `declaring_class`es).
            let vtable = if !info.vtable_slots.is_empty() {
                info.vtable_slots.clone()
            } else {
                let mut vt: Vec<HirVtableSlot> = match &info.super_class {
                    Some(sup_name) => self
                        .classes
                        .get(sup_name)
                        .map(|si| si.vtable_slots.clone())
                        .or_else(|| {
                            self.imported_classes
                                .iter()
                                .find(|c| c.name == *sup_name)
                                .map(|c| c.vtable_slots.clone())
                        })
                        .unwrap_or_default(),
                    None => Vec::new(),
                };
                for mname in &info.own_method_names {
                    // `@private` methods are strictly non-virtual and never enter `vtable_slots`.
                    if info.private_methods.contains(mname) {
                        continue;
                    }
                    let target_func = format!("{}_{}", cls_name, mname);
                    if let Some(existing) = vt.iter_mut().find(|s| s.method_name == *mname) {
                        existing.target_func = target_func;
                    } else {
                        let slot_idx = vt.len();
                        vt.push(HirVtableSlot {
                            slot_idx,
                            method_name: mname.clone(),
                            target_func,
                            declaring_class: cls_name.clone(),
                        });
                    }
                }
                vt
            };
            if was_imported_root_without_vtable && !vtable.is_empty() {
                newly_virtualized_roots.insert(cls_name.clone(), vtable.clone());
            }
            if let Some(ci) = self.classes.get_mut(&cls_name) {
                ci.vtable_slots = vtable.clone();
            }
            // Keep imported HirClass metadata synchronized when an imported class gains subclasses.
            for imp_cls in &mut self.imported_classes {
                if imp_cls.name == cls_name {
                    imp_cls.vtable_slots = vtable.clone();
                }
            }
        }

        // 4. When an imported root class had no subclasses in its defining module, its
        // imported template methods and helper functions lowered `self.m()` / `r.m()` as
        // direct `HirExpr::MethodCall`. Upgrade those calls to `HirExpr::VirtualMethodCall`
        // now that the root class has subclasses in this module. (Safe because root classes
        // have `super_class == None` and thus never contain `super.m()` calls, and `@private`
        // methods are absent from `vtable_slots`.)
        if !newly_virtualized_roots.is_empty() {
            for func in &mut self.imported_functions {
                upgrade_imported_virtual_calls_in_stmts(&mut func.body, &newly_virtualized_roots);
            }
            upgrade_imported_virtual_calls_in_stmts(
                &mut self.imported_init,
                &newly_virtualized_roots,
            );
            for imp_cls in &mut self.imported_classes {
                for m in &mut imp_cls.methods {
                    upgrade_imported_virtual_calls_in_stmts(&mut m.body, &newly_virtualized_roots);
                }
                for m in &mut imp_cls.static_methods {
                    upgrade_imported_virtual_calls_in_stmts(&mut m.body, &newly_virtualized_roots);
                }
                if let Some(ref mut init) = imp_cls.init_method {
                    upgrade_imported_virtual_calls_in_stmts(
                        &mut init.body,
                        &newly_virtualized_roots,
                    );
                }
                for f in &mut imp_cls.fields {
                    if let Some(ref mut def) = f.default {
                        upgrade_imported_virtual_calls_in_expr(def, &newly_virtualized_roots);
                    }
                }
            }
        }
    }

    fn validate_recursive_value_structs(&mut self, program: &ast::Program) {
        let mut struct_order: Vec<String> = Vec::new();
        let mut struct_spans: HashMap<String, (Span, Vec<Span>)> = HashMap::new();
        for decl in &program.decls {
            if let ast::TopLevelDecl::Structure(s) = decl {
                let field_spans: Vec<Span> = s
                    .members
                    .iter()
                    .filter_map(|m| match m {
                        ast::StructureMember::Field(f) => Some(f.span),
                        ast::StructureMember::Method(_) => None,
                    })
                    .collect();
                let struct_span = if s.name.span.start > 0 || s.name.span.end > 0 {
                    s.name.span
                } else {
                    s.span
                };
                if !struct_spans.contains_key(&s.name.node) {
                    struct_order.push(s.name.node.clone());
                }
                struct_spans.insert(s.name.node.clone(), (struct_span, field_spans));
            }
        }

        let mut reported_cycle_structs: HashSet<String> = HashSet::new();

        for root_name in &struct_order {
            if reported_cycle_structs.contains(root_name) {
                continue;
            }
            let Some(root_info) = self.classes.get(root_name) else {
                continue;
            };
            if !root_info.is_structure {
                continue;
            }
            let (root_span, field_spans) = match struct_spans.get(root_name) {
                Some(entry) => entry,
                None => continue,
            };

            let fields_snapshot: Vec<TyKind> = root_info
                .fields
                .iter()
                .map(|(_, ty, _)| ty.clone())
                .collect();

            for (field_pos, field_ty) in fields_snapshot.iter().enumerate() {
                let TyKind::Class(ref target_name) = field_ty else {
                    continue;
                };
                let is_target_struct = self
                    .classes
                    .get(target_name)
                    .map_or(false, |info| info.is_structure);
                if !is_target_struct {
                    continue;
                }

                let cycle_chain = if target_name == root_name {
                    Some(vec![root_name.clone(), root_name.clone()])
                } else {
                    self.find_value_struct_path(target_name, root_name)
                        .map(|mut tail| {
                            let mut chain = Vec::with_capacity(tail.len() + 1);
                            chain.push(root_name.clone());
                            chain.append(&mut tail);
                            chain
                        })
                };

                if let Some(chain) = cycle_chain {
                    for member in &chain {
                        reported_cycle_structs.insert(member.clone());
                    }
                    let span = field_spans
                        .get(field_pos)
                        .copied()
                        .filter(|sp| sp.start > 0 || sp.end > 0)
                        .unwrap_or(*root_span);
                    let message = if chain.len() <= 2 {
                        format!(
                            "recursive struct '{}' has infinite size; wrap recursive fields in '?' or 'list[...]', or declare '{}' as a 'class'",
                            root_name, root_name
                        )
                    } else {
                        format!(
                            "recursive struct '{}' has infinite size (cycle: {}); wrap recursive fields in '?' or 'list[...]', or declare '{}' as a 'class'",
                            root_name,
                            chain.join(" -> "),
                            root_name
                        )
                    };
                    self.diagnostics.error(span, message);
                    break;
                }
            }
        }
    }

    fn find_value_struct_path(&self, start: &str, goal: &str) -> Option<Vec<String>> {
        let mut queue: VecDeque<String> = VecDeque::new();
        let mut visited: HashSet<String> = HashSet::new();
        let mut parent: HashMap<String, String> = HashMap::new();

        visited.insert(start.to_string());
        queue.push_back(start.to_string());

        while let Some(curr) = queue.pop_front() {
            let Some(info) = self.classes.get(&curr) else {
                continue;
            };
            if !info.is_structure {
                continue;
            }
            for (_fname, fty, _idx) in &info.fields {
                let TyKind::Class(ref next) = fty else {
                    continue;
                };
                let is_next_struct = self
                    .classes
                    .get(next)
                    .map_or(false, |ni| ni.is_structure);
                if !is_next_struct {
                    continue;
                }
                if next == goal {
                    let mut rev_path = vec![goal.to_string(), curr.clone()];
                    let mut walk = curr.as_str();
                    while let Some(prev) = parent.get(walk) {
                        rev_path.push(prev.clone());
                        walk = prev.as_str();
                    }
                    rev_path.reverse();
                    return Some(rev_path);
                }
                if visited.insert(next.clone()) {
                    parent.insert(next.clone(), curr.clone());
                    queue.push_back(next.clone());
                }
            }
        }
        None
    }

    fn refine_class_method_returns_pass1(
        &mut self,
        class_name: &str,
        members: &[ast::ClassMember],
        top_level_env: &HashMap<String, TyKind>,
    ) {
        for member in members {
            let ast::ClassMember::Method(m) = member else {
                continue;
            };
            if m.name.node == "_init" || m.return_type.is_some() {
                continue;
            }
            let is_static = m.annotations.iter().any(|a| a.name.node == "static");
            let mangled = format!("{}_{}", class_name, m.name.node);
            let mut param_env = top_level_env.clone();
            if !is_static {
                param_env.insert("self".to_string(), TyKind::Class(class_name.to_string()));
            }
            for p in &m.params {
                let ty = self.resolve_type(&p.type_ann);
                param_env.insert(p.name.node.clone(), ty);
            }
            let owner = if is_static { None } else { Some(class_name) };
            if let Some(inferred) =
                self.infer_block_return_ty_pass1(&m.body, &mut param_env, owner)
            {
                if let Some(sig) = self.functions.get_mut(&mangled) {
                    sig.return_ty = inferred.clone();
                }
                if let Some(cls_info) = self.classes.get_mut(class_name) {
                    if is_static {
                        cls_info
                            .static_methods
                            .insert(m.name.node.clone(), inferred);
                    } else {
                        cls_info.methods.insert(m.name.node.clone(), inferred);
                    }
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Class, Structure, Method, Function, and Iterator lowering (Pass 2)
    // -----------------------------------------------------------------------

    fn lower_class(&mut self, c: &ast::ClassDecl, is_structure: bool) -> HirClass {
        let info = self.classes.get(&c.name.node).unwrap().clone();
        let mut fields = Vec::new();
        let mut field_defaults_hir = Vec::new();
        let mut methods = Vec::new();
        let mut static_methods = Vec::new();
        let mut init_method = None;

        // Prepend flattened inherited prefix fields 0..K from superclass (already lowered in
        // topological order or imported).
        let mut inherited_names: HashSet<String> = HashSet::new();
        if !is_structure {
            if let Some(ref sup_name) = info.super_class {
                if let Some(sup_info) = self.classes.get(sup_name).cloned() {
                    for (idx, (fname, fty, _)) in sup_info.fields.iter().enumerate() {
                        let def_hir = sup_info.field_defaults_hir.get(idx).cloned().flatten();
                        field_defaults_hir.push(def_hir.clone());
                        fields.push(HirField {
                            name: fname.clone(),
                            ty: fty.clone(),
                            index: idx,
                            default: def_hir,
                            is_private: sup_info.private_fields.contains(fname),
                            is_const: sup_info.const_fields.contains(fname),
                            is_weak: sup_info.weak_fields.contains(fname),
                        });
                        inherited_names.insert(fname.clone());
                    }
                }
            }
        }

        let prev_class = self.current_class.replace(c.name.node.clone());

        for member in &c.members {
            match member {
                ast::ClassMember::Field(f) => {
                    // Skip shadowed fields that already emitted a diagnostic in Pass 1b.
                    if inherited_names.contains(&f.name.node) {
                        continue;
                    }
                    let idx = fields.len();
                    let ty = info
                        .fields
                        .get(idx)
                        .map(|(_, t, _)| t.clone())
                        .unwrap_or_else(|| {
                            f.type_ann
                                .as_ref()
                                .map(|tr| self.resolve_type(tr))
                                .unwrap_or(TyKind::Int64)
                        });
                    let is_private =
                        !is_structure && f.annotations.iter().any(|a| a.name.node == "private");
                    let is_const = !f.mutable;
                    let is_weak = f.is_weak;
                    let default = match f.default.as_ref() {
                        Some(def_expr) => {
                            self.in_function_depth += 1;
                            let lowered = self.lower_expr_with_expected(def_expr, Some(&ty));
                            self.in_function_depth -= 1;
                            Some(match self.coerce_expr_to(lowered.clone(), &ty) {
                                Some(coerced) => coerced,
                                None => {
                                    self.diagnostics.error(
                                        def_expr.span,
                                        format!(
                                            "default value for field '{}.{}' has incompatible type: expected '{}', found '{}'",
                                            c.name.node,
                                            f.name.node,
                                            ty,
                                            lowered.ty()
                                        ),
                                    );
                                    lowered
                                }
                            })
                        }
                        None if is_weak && !is_structure => Some(HirExpr::NoneLit),
                        None => None,
                    };
                    field_defaults_hir.push(default.clone());
                    fields.push(HirField {
                        name: f.name.node.clone(),
                        ty,
                        index: idx,
                        default,
                        is_private,
                        is_const,
                        is_weak,
                    });
                }
                ast::ClassMember::Method(m) => {
                    let is_static = m.annotations.iter().any(|a| a.name.node == "static");
                    let mangled = format!("{}_{}", c.name.node, m.name.node);

                    if m.name.node == "_init" {
                        if is_static {
                            self.diagnostics.error(
                                m.name.span,
                                format!("constructor '_init' of '{}' cannot be '@static'", c.name.node),
                            );
                        }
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

        if let Some(cls_info) = self.classes.get_mut(&c.name.node) {
            cls_info.field_defaults_hir = field_defaults_hir;
        }

        self.current_class = prev_class;

        HirClass {
            name: c.name.node.clone(),
            class_id: info.class_id,
            is_structure,
            super_class: info.super_class,
            fields,
            methods,
            static_methods,
            init_method,
            private_methods: info.private_methods,
            vtable_slots: info.vtable_slots,
        }
    }

    fn lower_structure(&mut self, s: &ast::StructureDecl) -> HirClass {
        let members: Vec<ast::ClassMember> = s
            .members
            .iter()
            .cloned()
            .map(|m| match m {
                ast::StructureMember::Field(f) => ast::ClassMember::Field(f),
                ast::StructureMember::Method(f) => ast::ClassMember::Method(f),
            })
            .collect();
        let synthetic = ast::ClassDecl {
            annotations: s.annotations.clone(),
            name: s.name.clone(),
            super_class: None,
            members,
            span: s.span,
        };
        self.lower_class(&synthetic, true)
    }

    fn lower_method(
        &mut self,
        m: &ast::FunctionDecl,
        class_name: &str,
        is_static: bool,
    ) -> HirFunction {
        let saved_narrowed = std::mem::take(&mut self.narrowed_non_null);
        let mut method_mutably_captured_spans = HashSet::new();
        Self::collect_mutably_captured_in_fn_body(
            &m.params,
            &m.body,
            &mut method_mutably_captured_spans,
        );
        let saved_mutably_captured = std::mem::replace(
            &mut self.mutably_captured_spans,
            method_mutably_captured_spans,
        );
        let saved_closure_mutated =
            std::mem::take(&mut self.current_closure_mutated_captures);
        self.in_function_depth += 1;
        self.push_scope();

        let mut params = Vec::new();
        if !is_static {
            let self_ty = TyKind::Class(class_name.to_string());
            self.define_var_with_const("self", self_ty.clone(), true);
            params.push(HirParam {
                name: "self".to_string(),
                ty: self_ty,
            });
        }
        let is_derived = self
            .classes
            .get(class_name)
            .is_some_and(|ci| ci.super_class.is_some());
        for p in &m.params {
            if is_derived && p.name.node == "super" {
                self.diagnostics.error(
                    p.name.span,
                    format!(
                        "cannot name parameter 'super' inside derived class '{}'",
                        class_name
                    ),
                );
            }
            let ty = self.resolve_type(&p.type_ann);
            self.define_var(&p.name.node, ty.clone());
            self.mark_var_mutably_captured(&p.name.node, p.name.span);
            params.push(HirParam {
                name: p.name.node.clone(),
                ty,
            });
        }

        let explicit_return_ty = if m.name.node == "_init" {
            Some(TyKind::Void)
        } else {
            m.return_type.as_ref().map(|t| self.resolve_type(t))
        };

        if explicit_return_ty.is_none() {
            self.check_unannotated_recursion(
                &m.body,
                &m.name.node,
                if is_static { None } else { Some(class_name) },
            );
        }

        let old_class = self.current_class.replace(class_name.to_string());
        let old_in_init = self.in_init_of_class.clone();
        self.in_init_of_class = if !is_static && m.name.node == "_init" {
            Some(class_name.to_string())
        } else {
            None
        };
        let prev_return_ty = self.current_return_ty.clone();
        self.current_return_ty = explicit_return_ty.clone();
        let prev_async = self.current_async;
        self.current_async = m.is_async;

        let mut body = self.lower_block(&m.body);

        self.current_async = prev_async;
        self.current_return_ty = prev_return_ty;
        self.in_init_of_class = old_in_init;
        self.current_class = old_class;

        let mangled = format!("{}_{}", class_name, m.name.node);
        let return_ty = match explicit_return_ty {
            Some(ty) => {
                self.check_explicit_return_coverage(&m.body, &ty, m.name.span, &m.name.node);
                ty
            }
            None => {
                let inferred =
                    self.validate_and_infer_unannotated_returns(&m.body, &mut body, &m.name.node);
                if let Some(sig) = self.functions.get_mut(&mangled) {
                    sig.return_ty = inferred.clone();
                }
                if let Some(cls_info) = self.classes.get_mut(class_name) {
                    if is_static {
                        cls_info
                            .static_methods
                            .insert(m.name.node.clone(), inferred.clone());
                    } else {
                        cls_info
                            .methods
                            .insert(m.name.node.clone(), inferred.clone());
                    }
                }
                inferred
            }
        };

        self.pop_scope();
        self.in_function_depth -= 1;
        self.current_closure_mutated_captures = saved_closure_mutated;
        self.mutably_captured_spans = saved_mutably_captured;
        self.narrowed_non_null = saved_narrowed;

        HirFunction {
            name: m.name.node.clone(),
            params,
            return_ty,
            body,
            is_closure_body: false,
            captures: Vec::new(),
            weak_captures: HashSet::new(),
            is_async: m.is_async,
        }
    }

    fn lower_function(&mut self, f: &ast::FunctionDecl) -> HirFunction {
        let saved_narrowed = std::mem::take(&mut self.narrowed_non_null);
        let mut fn_mutably_captured_spans = HashSet::new();
        Self::collect_mutably_captured_in_fn_body(
            &f.params,
            &f.body,
            &mut fn_mutably_captured_spans,
        );
        let saved_mutably_captured = std::mem::replace(
            &mut self.mutably_captured_spans,
            fn_mutably_captured_spans,
        );
        let saved_closure_mutated =
            std::mem::take(&mut self.current_closure_mutated_captures);
        let prev_class = self.current_class.take();
        let prev_in_init = self.in_init_of_class.take();
        self.in_function_depth += 1;
        self.push_scope();

        let mut params = Vec::new();
        for p in &f.params {
            let ty = self.resolve_type(&p.type_ann);
            self.define_var(&p.name.node, ty.clone());
            self.mark_var_mutably_captured(&p.name.node, p.name.span);
            params.push(HirParam {
                name: p.name.node.clone(),
                ty,
            });
        }

        let explicit_return_ty = f.return_type.as_ref().map(|t| self.resolve_type(t));
        if explicit_return_ty.is_none() {
            self.check_unannotated_recursion(&f.body, &f.name.node, None);
        }

        let prev_return_ty = self.current_return_ty.clone();
        self.current_return_ty = explicit_return_ty.clone();
        let prev_async = self.current_async;
        self.current_async = f.is_async;

        let mut body = self.lower_block(&f.body);

        self.current_async = prev_async;
        self.current_return_ty = prev_return_ty;

        let return_ty = match explicit_return_ty {
            Some(ty) => {
                self.check_explicit_return_coverage(&f.body, &ty, f.name.span, &f.name.node);
                ty
            }
            None => {
                let inferred =
                    self.validate_and_infer_unannotated_returns(&f.body, &mut body, &f.name.node);
                if let Some(sig) = self.functions.get_mut(&f.name.node) {
                    sig.return_ty = inferred.clone();
                }
                inferred
            }
        };

        self.pop_scope();
        self.in_function_depth -= 1;
        self.in_init_of_class = prev_in_init;
        self.current_class = prev_class;
        self.current_closure_mutated_captures = saved_closure_mutated;
        self.mutably_captured_spans = saved_mutably_captured;
        self.narrowed_non_null = saved_narrowed;

        HirFunction {
            name: f.name.node.clone(),
            params,
            return_ty,
            body,
            is_closure_body: false,
            captures: Vec::new(),
            weak_captures: HashSet::new(),
            is_async: f.is_async,
        }
    }

    fn lower_iterator(&mut self, it: &ast::IteratorDecl) -> HirFunction {
        let saved_narrowed = std::mem::take(&mut self.narrowed_non_null);
        let mut iter_mutably_captured_spans = HashSet::new();
        Self::collect_mutably_captured_in_fn_body(
            &it.params,
            &it.body,
            &mut iter_mutably_captured_spans,
        );
        let saved_mutably_captured = std::mem::replace(
            &mut self.mutably_captured_spans,
            iter_mutably_captured_spans,
        );
        let saved_closure_mutated =
            std::mem::take(&mut self.current_closure_mutated_captures);
        let prev_class = self.current_class.take();
        let prev_in_init = self.in_init_of_class.take();
        let prev_return_ty = self.current_return_ty.replace(TyKind::Void);
        self.in_function_depth += 1;
        self.push_scope();

        let mut params = Vec::new();
        for p in &it.params {
            let ty = self.resolve_type(&p.type_ann);
            self.define_var(&p.name.node, ty.clone());
            self.mark_var_mutably_captured(&p.name.node, p.name.span);
            params.push(HirParam {
                name: p.name.node.clone(),
                ty,
            });
        }

        if let Some(ref ret_ann) = it.return_type {
            let resolved = self.resolve_type(ret_ann);
            if resolved != TyKind::Iterator && resolved != TyKind::Any {
                self.diagnostics.error(
                    ret_ann.span,
                    format!(
                        "iterator '{}' return type must be 'Extended.Iterator', found '{}'",
                        it.name.node, resolved
                    ),
                );
            }
        }

        let inner_body = self.lower_block(&it.body);
        self.pop_scope();
        self.in_function_depth -= 1;
        self.current_return_ty = prev_return_ty;
        self.in_init_of_class = prev_in_init;
        self.current_class = prev_class;
        self.current_closure_mutated_captures = saved_closure_mutated;
        self.mutably_captured_spans = saved_mutably_captured;
        self.narrowed_non_null = saved_narrowed;

        let mut body = Vec::new();
        body.push(HirStmt::Expr(HirExpr::Call {
            func: "__iter_begin".to_string(),
            args: vec![],
            ty: TyKind::Void,
        }));
        body.extend(inner_body);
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
            weak_captures: HashSet::new(),
            is_async: false,
        }
    }

    // -----------------------------------------------------------------------
    // Block and statement lowering
    // -----------------------------------------------------------------------

    pub(super) fn lower_block(&mut self, block: &ast::Block) -> Vec<HirStmt> {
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
            ast::Stmt::Match(m) => vec![self.lower_match_stmt(m)],
            ast::Stmt::While(w) => vec![self.lower_while(w)],
            ast::Stmt::For(f) => vec![self.lower_for(f)],
            ast::Stmt::Return(r) => vec![self.lower_return(r)],
            ast::Stmt::Break(_) => vec![HirStmt::Break],
            ast::Stmt::Continue(_) => vec![HirStmt::Continue],
            ast::Stmt::Block(b) => {
                self.push_scope();
                let stmts = self.lower_block(b);
                self.pop_scope();
                stmts
            }
            ast::Stmt::Try(t) => vec![self.lower_try(t)],
            ast::Stmt::Raise(r) => {
                let expr = self.lower_expr(&r.expr);
                let ty = expr.ty();
                if !matches!(ty, TyKind::String | TyKind::Exception | TyKind::Any) {
                    self.diagnostics.error(
                        r.expr.span,
                        format!("'raise' expects a string or exception message, found '{}'", ty),
                    );
                }
                vec![HirStmt::Raise { expr }]
            }
            ast::Stmt::Giveup(g) => {
                let expr = self.lower_expr(&g.expr);
                let ty = expr.ty();
                if !matches!(ty, TyKind::String | TyKind::Exception | TyKind::Any) {
                    self.diagnostics.error(
                        g.expr.span,
                        format!("'giveup' expects a string or exception message, found '{}'", ty),
                    );
                }
                vec![HirStmt::Giveup { expr }]
            }
            ast::Stmt::Yield(y) => {
                let expr = self.lower_expr(&y.expr);
                let expr_ty = expr.ty();
                vec![HirStmt::Yield { expr, expr_ty }]
            }
        }
    }

    fn lower_return(&mut self, r: &ast::ReturnStmt) -> HirStmt {
        let expected_ret = self.current_return_ty.clone();
        match (&r.value, expected_ret) {
            (None, Some(TyKind::Void)) | (None, None) => HirStmt::Return(None),
            (None, Some(TyKind::None)) => HirStmt::Return(Some(HirExpr::NoneLit)),
            (None, Some(expected)) => {
                self.diagnostics.error(
                    r.span,
                    format!(
                        "expected return value of type '{}', found bare 'return'",
                        expected
                    ),
                );
                HirStmt::Return(None)
            }
            (Some(val_expr), Some(TyKind::Void)) => {
                let _ = self.lower_expr_allow_await_with_expected(val_expr, None);
                self.diagnostics.error(
                    val_expr.span,
                    "void function cannot return a value".to_string(),
                );
                HirStmt::Return(None)
            }
            (Some(val_expr), Some(expected)) => {
                let lowered =
                    self.lower_expr_allow_await_with_expected(val_expr, Some(&expected));
                match self.coerce_expr_to(lowered.clone(), &expected) {
                    Some(coerced) => HirStmt::Return(Some(coerced)),
                    None => {
                        self.diagnostics.error(
                            val_expr.span,
                            format!(
                                "return type mismatch: expected '{}', found '{}'",
                                expected,
                                lowered.ty()
                            ),
                        );
                        HirStmt::Return(Some(lowered))
                    }
                }
            }
            (Some(val_expr), None) => {
                let lowered = self.lower_expr_allow_await_with_expected(val_expr, None);
                if lowered.ty() == TyKind::Void {
                    self.diagnostics.error(
                        val_expr.span,
                        "cannot return a void expression".to_string(),
                    );
                }
                HirStmt::Return(Some(lowered))
            }
        }
    }

    fn lower_var_decl(&mut self, v: &ast::VarDeclStmt) -> HirStmt {
        let is_const = v.prefix == ast::VarPrefix::Const;
        let is_weak = v.is_weak;
        let mut had_decl_err = false;

        if v.name.node == "super" {
            if let Some(ref cls_name) = self.current_class {
                if self
                    .classes
                    .get(cls_name)
                    .is_some_and(|ci| ci.super_class.is_some())
                {
                    self.diagnostics.error(
                        v.name.span,
                        format!(
                            "cannot declare variable named 'super' inside derived class '{}'",
                            cls_name
                        ),
                    );
                }
            }
        }

        if is_const && v.init.is_none() {
            self.diagnostics.error(
                v.span,
                format!("const variable '{}' must have an initializer", v.name.node),
            );
            had_decl_err = true;
        } else if !is_const && v.type_ann.is_none() && v.init.is_none() {
            self.diagnostics.error(
                v.span,
                format!(
                    "variable '{}' requires a type annotation or initializer",
                    v.name.node
                ),
            );
            had_decl_err = true;
        }

        let diag_before_ty = self.diagnostics.diagnostics.len();
        let mut annotated_ty = v.type_ann.as_ref().map(|tr| self.resolve_type(tr));
        if self.diagnostics.diagnostics.len() > diag_before_ty {
            had_decl_err = true;
        }
        if let (Some(ref tr), Some(TyKind::Void)) = (&v.type_ann, &annotated_ty) {
            self.diagnostics.error(
                tr.span,
                format!("variable '{}' cannot have void type", v.name.node),
            );
            had_decl_err = true;
        }

        if is_weak && !had_decl_err {
            if let (Some(ref tr), Some(ref decl_ty)) = (&v.type_ann, &annotated_ty) {
                if let Err(err) = self.is_valid_weak_target_ty(decl_ty) {
                    let err_span = if tr.span.start > 0 || tr.span.end > 0 {
                        tr.span
                    } else {
                        v.span
                    };
                    if let Some(recovered) =
                        self.emit_weak_target_diagnostic(err, &v.name.node, false, err_span)
                    {
                        annotated_ty = Some(recovered);
                    }
                    had_decl_err = true;
                }
            }
        }

        let diag_before_init = self.diagnostics.diagnostics.len();
        let lowered_init = v
            .init
            .as_ref()
            .map(|e| self.lower_expr_allow_await_with_expected(e, annotated_ty.as_ref()));
        let had_init_err = self.diagnostics.diagnostics.len() > diag_before_init;

        let (mut ty, mut init) = match (annotated_ty, lowered_init) {
            (Some(decl_ty), Some(init_expr)) => {
                let coerced = match self.coerce_expr_to(init_expr.clone(), &decl_ty) {
                    Some(c) => c,
                    None => {
                        if let Some(ref init_ast) = v.init {
                            self.diagnostics.error(
                                init_ast.span,
                                format!(
                                    "type mismatch in declaration of '{}': expected '{}', found '{}'",
                                    v.name.node,
                                    decl_ty,
                                    init_expr.ty()
                                ),
                            );
                        }
                        init_expr
                    }
                };
                (decl_ty, coerced)
            }
            (Some(decl_ty), None) => {
                let default_init = Self::default_expr_for_type(&decl_ty);
                (decl_ty, default_init)
            }
            (None, Some(init_expr)) => {
                let inferred = init_expr.ty();
                if matches!(init_expr, HirExpr::NoneLit) {
                    self.diagnostics.error(
                        v.span,
                        format!(
                            "cannot infer type for '{}' from 'none'; add an explicit nullable type annotation (e.g. ': T?')",
                            v.name.node
                        ),
                    );
                    had_decl_err = true;
                    (TyKind::Any, init_expr)
                } else if inferred == TyKind::Void {
                    if let Some(ref init_ast) = v.init {
                        self.diagnostics.error(
                            init_ast.span,
                            format!(
                                "cannot initialize variable '{}' with a void expression",
                                v.name.node
                            ),
                        );
                    }
                    had_decl_err = true;
                    (TyKind::Any, HirExpr::NoneLit)
                } else if is_weak {
                    let promoted = self.adjust_inferred_weak_ty(inferred, true);
                    let coerced = self
                        .coerce_expr_to(init_expr.clone(), &promoted)
                        .unwrap_or(init_expr);
                    (promoted, coerced)
                } else {
                    (inferred, init_expr)
                }
            }
            (None, None) => (TyKind::Any, HirExpr::NoneLit),
        };

        if is_weak && v.type_ann.is_none() && !had_decl_err && !had_init_err {
            if let Err(err) = self.is_valid_weak_target_ty(&ty) {
                if let Some(recovered) =
                    self.emit_weak_target_diagnostic(err, &v.name.node, false, v.span)
                {
                    ty = recovered;
                    init = self.coerce_expr_to(init.clone(), &ty).unwrap_or(init);
                }
            }
        }

        let (closure_param_tys, closure_ret_ty) = self.infer_expr_closure_sig(&init);
        self.define_var_full(
            &v.name.node,
            ty.clone(),
            is_const,
            is_weak,
            closure_param_tys,
            closure_ret_ty,
        );
        self.mark_var_mutably_captured(&v.name.node, v.name.span);

        if is_weak {
            HirStmt::LetWeak {
                name: v.name.node.clone(),
                ty,
                init,
            }
        } else {
            HirStmt::Let {
                name: v.name.node.clone(),
                ty,
                init,
            }
        }
    }

    fn default_expr_for_type(ty: &TyKind) -> HirExpr {
        match ty {
            TyKind::Int64 => HirExpr::IntLit(0),
            TyKind::Float64 => HirExpr::FloatLit(0.0),
            TyKind::Bool => HirExpr::BoolLit(false),
            TyKind::String => HirExpr::StringLit(String::new()),
            _ => HirExpr::NoneLit,
        }
    }

    fn fresh_temp_name(&mut self, prefix: &str) -> String {
        let id = self.temp_counter;
        self.temp_counter += 1;
        format!("__{}_{}", prefix, id)
    }

    pub(super) fn is_innermost_local(&self, name: &str) -> bool {
        let floor = self.closure_scope_floor.min(self.scopes.len());
        self.scopes[floor..]
            .iter()
            .any(|scope| scope.contains_key(name))
    }

    fn find_capture(&self, name: &str) -> Option<(usize, TyKind)> {
        if self.is_innermost_local(name) {
            return None;
        }
        let captures = self.current_captures.as_ref()?;
        let pos = captures.iter().position(|(n, _)| n == name)?;
        Some((pos, captures[pos].1.clone()))
    }

    fn lower_assign(&mut self, a: &ast::AssignStmt) -> Vec<HirStmt> {
        let Some(bin_op) = a.op else {
            return match &a.target.node {
                ast::ExprKind::Ident(name) => {
                    if let Some((pos, cap_ty)) = self.find_capture(name) {
                        if let Some(declared) = self
                            .lookup_outer_var_info(name)
                            .or_else(|| self.lookup_declared_var(name))
                        {
                            if declared.is_const {
                                self.diagnostics.error(
                                    a.span,
                                    format!("cannot assign to const variable '{}'", name),
                                );
                            }
                        }
                        let raw_val =
                            self.lower_expr_allow_await_with_expected(&a.value, Some(&cap_ty));
                        let raw_ty = raw_val.ty();
                        let value = match self.coerce_expr_to(raw_val.clone(), &cap_ty) {
                            Some(v) => v,
                            None => {
                                self.diagnostics.error(
                                    a.value.span,
                                    format!(
                                        "type mismatch in assignment to '{}': expected '{}', found '{}'",
                                        name,
                                        cap_ty,
                                        raw_ty
                                    ),
                                );
                                raw_val
                            }
                        };
                        if self.current_weak_captures.contains(name) || raw_ty.is_nullable() {
                            self.narrowed_non_null.remove(name);
                        } else if cap_ty.is_nullable() {
                            self.narrowed_non_null.insert(name.clone());
                        }
                        let (rhs_param_tys, rhs_ret_ty) = self.infer_expr_closure_sig(&value);
                        self.intersect_var_closure_sig(name, rhs_param_tys, rhs_ret_ty);
                        return vec![HirStmt::CaptureSet {
                            idx: pos,
                            value,
                            ty: cap_ty,
                        }];
                    }

                    let Some(declared) = self.lookup_declared_var(name) else {
                        if let Some(const_info) = self.lookup_visible_module_const(name).cloned() {
                            self.diagnostics.error(
                                a.span,
                                format!("cannot assign to const variable '{}'", name),
                            );
                            let value = self.lower_expr_allow_await_with_expected(
                                &a.value,
                                Some(&const_info.ty),
                            );
                            return vec![HirStmt::Expr(value)];
                        }
                        self.emit_undefined_var_diagnostic(name, a.target.span);
                        let value = self.lower_expr_allow_await_with_expected(&a.value, None);
                        return vec![HirStmt::Expr(value)];
                    };

                    if declared.is_const {
                        self.diagnostics.error(
                            a.span,
                            format!("cannot assign to const variable '{}'", name),
                        );
                    }

                    let raw_val =
                        self.lower_expr_allow_await_with_expected(&a.value, Some(&declared.ty));
                    let raw_ty = raw_val.ty();
                    let value = match self.coerce_expr_to(raw_val.clone(), &declared.ty) {
                        Some(v) => v,
                        None => {
                            self.diagnostics.error(
                                a.value.span,
                                format!(
                                    "type mismatch in assignment to '{}': expected '{}', found '{}'",
                                    name, declared.ty, raw_ty
                                ),
                            );
                            raw_val
                        }
                    };

                    if declared.is_weak || raw_ty.is_nullable() {
                        self.narrowed_non_null.remove(name);
                    } else if declared.ty.is_nullable() {
                        self.narrowed_non_null.insert(name.clone());
                    }

                    let (rhs_param_tys, rhs_ret_ty) = self.infer_expr_closure_sig(&value);
                    self.intersect_var_closure_sig(name, rhs_param_tys, rhs_ret_ty);

                    vec![HirStmt::Assign {
                        name: name.clone(),
                        value,
                    }]
                }
                ast::ExprKind::MemberAccess { object, field } => {
                    if let ast::ExprKind::Ident(ref mod_name) = object.node {
                        if !self.is_local_or_captured_var(mod_name)
                            && !self.classes.contains_key(mod_name)
                            && !self.enums.contains_key(mod_name)
                        {
                            if let Some(qmap) = self.qualified_module_consts.get(mod_name).cloned()
                            {
                                if let Some(const_info) = qmap.get(&field.node) {
                                    self.diagnostics.error(
                                        a.span,
                                        format!(
                                            "cannot assign to const variable '{}.{}'",
                                            mod_name, field.node
                                        ),
                                    );
                                    let value = self.lower_expr_allow_await_with_expected(
                                        &a.value,
                                        Some(&const_info.ty),
                                    );
                                    return vec![HirStmt::Expr(value)];
                                } else {
                                    self.diagnostics.error(
                                        field.span,
                                        format!(
                                            "module '{}' has no exported constant '{}'",
                                            mod_name, field.node
                                        ),
                                    );
                                    let value =
                                        self.lower_expr_allow_await_with_expected(&a.value, None);
                                    return vec![HirStmt::Expr(value)];
                                }
                            }
                        }
                    }
                    let obj = self.lower_expr(object);
                    if let Some((field_idx, field_ty)) =
                        self.resolve_field_for_assign(&obj, &obj, field, a.target.span, a.span)
                    {
                        let raw_val =
                            self.lower_expr_allow_await_with_expected(&a.value, Some(&field_ty));
                        let value = match self.coerce_expr_to(raw_val.clone(), &field_ty) {
                            Some(v) => v,
                            None => {
                                self.diagnostics.error(
                                    a.value.span,
                                    format!(
                                        "type mismatch in assignment to field '{}': expected '{}', found '{}'",
                                        field.node,
                                        field_ty,
                                        raw_val.ty()
                                    ),
                                );
                                raw_val
                            }
                        };
                        vec![HirStmt::FieldAssign {
                            object: obj,
                            field_idx,
                            field_ty,
                            value,
                        }]
                    } else {
                        let value = self.lower_expr_allow_await_with_expected(&a.value, None);
                        vec![HirStmt::Expr(value)]
                    }
                }
                ast::ExprKind::Index { object, index } => {
                    let obj = self.lower_expr(object);
                    let obj_ty = obj.ty();
                    match index {
                        ast::IndexKind::Single(idx_expr) => {
                            let idx = self.lower_expr(idx_expr);
                            if let Some(const_name) = self.find_const_container_root(&obj) {
                                self.diagnostics.error(
                                    a.span,
                                    format!(
                                        "cannot mutate const variable '{}' via index assignment",
                                        const_name
                                    ),
                                );
                                if matches!(obj_ty, TyKind::List(_) | TyKind::Vector) {
                                    self.validate_index_assign_target(
                                        &obj_ty,
                                        &idx,
                                        idx_expr.span,
                                        a.span,
                                    );
                                }
                            } else {
                                self.validate_index_assign_target(
                                    &obj_ty,
                                    &idx,
                                    idx_expr.span,
                                    a.span,
                                );
                            }
                            let expected_elem = Self::expected_index_assign_elem_ty(&obj_ty);
                            let raw_val = self.lower_expr_allow_await_with_expected(
                                &a.value,
                                expected_elem.as_ref(),
                            );
                            let value = self.validate_and_coerce_index_assign_value(
                                &obj_ty,
                                raw_val,
                                a.value.span,
                            );
                            vec![HirStmt::IndexAssign {
                                object: obj,
                                index: idx,
                                value,
                                obj_ty,
                            }]
                        }
                        ast::IndexKind::Slice { .. } => {
                            self.diagnostics.error(
                                a.target.span,
                                "slice assignment is not supported".to_string(),
                            );
                            let value = self.lower_expr_allow_await_with_expected(&a.value, None);
                            vec![HirStmt::Expr(value)]
                        }
                    }
                }
                _ => {
                    self.diagnostics
                        .error(a.target.span, "invalid assignment target".to_string());
                    let value = self.lower_expr_allow_await_with_expected(&a.value, None);
                    vec![HirStmt::Expr(value)]
                }
            };
        };

        // Compound assignment (`+=`, `-=`, `*=`, `/=`, `%=`, `<<=`, `>>=`)
        // ADR 0003 §4: `await` is NOT permitted on the RHS of a compound assignment.
        match &a.target.node {
            ast::ExprKind::Ident(name) => {
                if let Some((pos, cap_ty)) = self.find_capture(name) {
                    if let Some(declared) = self
                        .lookup_outer_var_info(name)
                        .or_else(|| self.lookup_declared_var(name))
                    {
                        if declared.is_const {
                            self.diagnostics.error(
                                a.span,
                                format!("cannot assign to const variable '{}'", name),
                            );
                        }
                    }
                    let cap_get = HirExpr::CaptureGet {
                        idx: pos,
                        ty: cap_ty.clone(),
                    };
                    let current = if cap_ty.is_nullable() && self.narrowed_non_null.contains(name) {
                        HirExpr::BitCast {
                            expr: Box::new(cap_get),
                            ty: cap_ty.non_null().clone(),
                        }
                    } else {
                        cap_get
                    };
                    let rhs = self.lower_expr(&a.value);
                    let combined = self.make_checked_binary_hir(bin_op, current, rhs, a.span);
                    let comb_ty = combined.ty();
                    let value = match self.coerce_expr_to(combined.clone(), &cap_ty) {
                        Some(v) => v,
                        None => {
                            self.diagnostics.error(
                                a.span,
                                format!(
                                    "compound assignment result '{}' cannot be assigned to '{}' of type '{}'",
                                    comb_ty,
                                    name,
                                    cap_ty
                                ),
                            );
                            combined
                        }
                    };
                    if self.current_weak_captures.contains(name) || comb_ty.is_nullable() {
                        self.narrowed_non_null.remove(name);
                    } else if cap_ty.is_nullable() {
                        self.narrowed_non_null.insert(name.clone());
                    }
                    self.intersect_var_closure_sig(name, None, None);
                    return vec![HirStmt::CaptureSet {
                        idx: pos,
                        value,
                        ty: cap_ty,
                    }];
                }

                let Some(declared) = self.lookup_declared_var(name) else {
                    if let Some(const_info) = self.lookup_visible_module_const(name).cloned() {
                        self.diagnostics.error(
                            a.span,
                            format!("cannot assign to const variable '{}'", name),
                        );
                        let current = self.materialize_module_const_read(name, &const_info);
                        let rhs = self.lower_expr(&a.value);
                        let _ = self.make_checked_binary_hir(bin_op, current, rhs.clone(), a.span);
                        return vec![HirStmt::Expr(rhs)];
                    }
                    self.emit_undefined_var_diagnostic(name, a.target.span);
                    let rhs = self.lower_expr(&a.value);
                    return vec![HirStmt::Expr(rhs)];
                };

                if declared.is_const {
                    self.diagnostics.error(
                        a.span,
                        format!("cannot assign to const variable '{}'", name),
                    );
                }

                let current_ty = self.lookup_var(name).unwrap_or_else(|| declared.ty.clone());
                let current = HirExpr::Var {
                    name: name.clone(),
                    ty: current_ty,
                };
                let rhs = self.lower_expr(&a.value);
                let combined = self.make_checked_binary_hir(bin_op, current, rhs, a.span);
                let comb_ty = combined.ty();
                let value = match self.coerce_expr_to(combined.clone(), &declared.ty) {
                    Some(v) => v,
                    None => {
                        self.diagnostics.error(
                            a.span,
                            format!(
                                "compound assignment result '{}' cannot be assigned to '{}' of type '{}'",
                                comb_ty, name, declared.ty
                            ),
                        );
                        combined
                    }
                };

                if declared.is_weak || comb_ty.is_nullable() {
                    self.narrowed_non_null.remove(name);
                } else if declared.ty.is_nullable() {
                    self.narrowed_non_null.insert(name.clone());
                }

                self.intersect_var_closure_sig(name, None, None);

                vec![HirStmt::Assign {
                    name: name.clone(),
                    value,
                }]
            }
            ast::ExprKind::MemberAccess { object, field } => {
                if let ast::ExprKind::Ident(ref mod_name) = object.node {
                    if !self.is_local_or_captured_var(mod_name)
                        && !self.classes.contains_key(mod_name)
                        && !self.enums.contains_key(mod_name)
                    {
                        if let Some(qmap) = self.qualified_module_consts.get(mod_name).cloned() {
                            if qmap.contains_key(&field.node) {
                                self.diagnostics.error(
                                    a.span,
                                    format!(
                                        "cannot assign to const variable '{}.{}'",
                                        mod_name, field.node
                                    ),
                                );
                            } else {
                                self.diagnostics.error(
                                    field.span,
                                    format!(
                                        "module '{}' has no exported constant '{}'",
                                        mod_name, field.node
                                    ),
                                );
                            }
                            let rhs = self.lower_expr(&a.value);
                            return vec![HirStmt::Expr(rhs)];
                        }
                    }
                }
                let mut stmts = Vec::new();
                let lowered_obj = self.lower_expr(object);
                let orig_obj = lowered_obj.clone();
                let obj_ref = if Self::is_pure_compound_field_place(&lowered_obj) {
                    lowered_obj
                } else {
                    match Self::peel_field_gets_to_index_get(lowered_obj) {
                        Ok((
                            container_box,
                            index_box,
                            obj_ty,
                            ret_ty,
                            outer_fields_outer_to_inner,
                        )) => {
                            let container_expr = *container_box;
                            let container_ref = if matches!(
                                container_expr,
                                HirExpr::Var { .. } | HirExpr::SelfExpr(_)
                            ) {
                                container_expr
                            } else {
                                let container_ty = container_expr.ty();
                                let tmp_container = self.fresh_temp_name("target_container");
                                self.define_var(&tmp_container, container_ty.clone());
                                stmts.push(HirStmt::Let {
                                    name: tmp_container.clone(),
                                    ty: container_ty.clone(),
                                    init: container_expr,
                                });
                                HirExpr::Var {
                                    name: tmp_container,
                                    ty: container_ty,
                                }
                            };

                            let index_expr = *index_box;
                            let index_ref = if matches!(
                                index_expr,
                                HirExpr::IntLit(_) | HirExpr::Var { .. }
                            ) {
                                index_expr
                            } else {
                                let idx_ty = index_expr.ty();
                                let tmp_idx = self.fresh_temp_name("target_idx");
                                self.define_var(&tmp_idx, idx_ty.clone());
                                stmts.push(HirStmt::Let {
                                    name: tmp_idx.clone(),
                                    ty: idx_ty.clone(),
                                    init: index_expr,
                                });
                                HirExpr::Var {
                                    name: tmp_idx,
                                    ty: idx_ty,
                                }
                            };

                            let mut rebuilt = HirExpr::IndexGet {
                                object: Box::new(container_ref),
                                index: Box::new(index_ref),
                                obj_ty,
                                ret_ty,
                            };
                            for (field_idx, field_ty) in
                                outer_fields_outer_to_inner.into_iter().rev()
                            {
                                rebuilt = HirExpr::FieldGet {
                                    object: Box::new(rebuilt),
                                    field_idx,
                                    field_ty,
                                };
                            }
                            rebuilt
                        }
                        Err(lowered_obj) => {
                            let tmp_name = self.fresh_temp_name("target_obj");
                            let obj_ty = lowered_obj.ty();
                            self.define_var(&tmp_name, obj_ty.clone());
                            stmts.push(HirStmt::Let {
                                name: tmp_name.clone(),
                                ty: obj_ty.clone(),
                                init: lowered_obj,
                            });
                            HirExpr::Var {
                                name: tmp_name,
                                ty: obj_ty,
                            }
                        }
                    }
                };
                let rhs = self.lower_expr(&a.value);
                if let Some((field_idx, field_ty)) =
                    self.resolve_field_for_assign(&obj_ref, &orig_obj, field, a.target.span, a.span)
                {
                    let current = HirExpr::FieldGet {
                        object: Box::new(obj_ref.clone()),
                        field_idx,
                        field_ty: field_ty.clone(),
                    };
                    let combined = self.make_checked_binary_hir(bin_op, current, rhs, a.span);
                    let value = match self.coerce_expr_to(combined.clone(), &field_ty) {
                        Some(v) => v,
                        None => {
                            self.diagnostics.error(
                                a.span,
                                format!(
                                    "compound assignment result '{}' cannot be assigned to field '{}' of type '{}'",
                                    combined.ty(),
                                    field.node,
                                    field_ty
                                ),
                            );
                            combined
                        }
                    };
                    stmts.push(HirStmt::FieldAssign {
                        object: obj_ref,
                        field_idx,
                        field_ty,
                        value,
                    });
                } else {
                    stmts.push(HirStmt::Expr(rhs));
                }
                stmts
            }
            ast::ExprKind::Index { object, index } => {
                if let ast::IndexKind::Single(idx_expr) = index {
                    let mut stmts = Vec::new();
                    let lowered_obj = self.lower_expr(object);
                    let const_root = self.find_const_container_root(&lowered_obj);
                    if let Some(ref const_name) = const_root {
                        self.diagnostics.error(
                            a.span,
                            format!(
                                "cannot mutate const variable '{}' via index assignment",
                                const_name
                            ),
                        );
                    }
                    let obj_ty = lowered_obj.ty();
                    let obj_ref = if matches!(
                        lowered_obj,
                        HirExpr::SelfExpr(_)
                            | HirExpr::Var { .. }
                            | HirExpr::CaptureGet { .. }
                            | HirExpr::ModuleConstGet { .. }
                    ) {
                        lowered_obj
                    } else {
                        let tmp_obj = self.fresh_temp_name("target_obj");
                        self.define_var(&tmp_obj, obj_ty.clone());
                        stmts.push(HirStmt::Let {
                            name: tmp_obj.clone(),
                            ty: obj_ty.clone(),
                            init: lowered_obj,
                        });
                        HirExpr::Var {
                            name: tmp_obj,
                            ty: obj_ty.clone(),
                        }
                    };
                    let lowered_idx = self.lower_expr(idx_expr);
                    if const_root.is_none() || matches!(obj_ty, TyKind::List(_) | TyKind::Vector) {
                        self.validate_index_assign_target(
                            &obj_ty,
                            &lowered_idx,
                            idx_expr.span,
                            a.span,
                        );
                    }
                    let idx_ref = if matches!(
                        lowered_idx,
                        HirExpr::IntLit(_)
                            | HirExpr::FloatLit(_)
                            | HirExpr::BoolLit(_)
                            | HirExpr::NoneLit
                            | HirExpr::Var { .. }
                    ) {
                        lowered_idx
                    } else {
                        let idx_ty = lowered_idx.ty();
                        let tmp_idx = self.fresh_temp_name("target_idx");
                        self.define_var(&tmp_idx, idx_ty.clone());
                        stmts.push(HirStmt::Let {
                            name: tmp_idx.clone(),
                            ty: idx_ty.clone(),
                            init: lowered_idx,
                        });
                        HirExpr::Var {
                            name: tmp_idx,
                            ty: idx_ty,
                        }
                    };
                    let elem_ret_ty = Self::index_get_ret_ty(&obj_ty);
                    let rhs = self.lower_expr(&a.value);
                    let current = HirExpr::IndexGet {
                        object: Box::new(obj_ref.clone()),
                        index: Box::new(idx_ref.clone()),
                        obj_ty: obj_ty.clone(),
                        ret_ty: elem_ret_ty,
                    };
                    let combined = self.make_checked_binary_hir(bin_op, current, rhs, a.span);
                    let value =
                        self.validate_and_coerce_index_assign_value(&obj_ty, combined, a.span);
                    stmts.push(HirStmt::IndexAssign {
                        object: obj_ref,
                        index: idx_ref,
                        value,
                        obj_ty,
                    });
                    stmts
                } else {
                    self.diagnostics.error(
                        a.target.span,
                        "slice assignment is not supported".to_string(),
                    );
                    let _ = self.lower_expr(object);
                    let rhs = self.lower_expr(&a.value);
                    vec![HirStmt::Expr(rhs)]
                }
            }
            _ => {
                self.diagnostics
                    .error(a.target.span, "invalid assignment target".to_string());
                let rhs = self.lower_expr(&a.value);
                vec![HirStmt::Expr(rhs)]
            }
        }
    }

    fn is_pure_compound_field_place(expr: &HirExpr) -> bool {
        match expr {
            HirExpr::SelfExpr(_)
            | HirExpr::Var { .. }
            | HirExpr::CaptureGet { .. }
            | HirExpr::ModuleConstGet { .. } => true,
            HirExpr::FieldGet { object, .. } => Self::is_pure_compound_field_place(object),
            _ => false,
        }
    }

    fn peel_field_gets_to_index_get(
        expr: HirExpr,
    ) -> Result<
        (
            Box<HirExpr>,
            Box<HirExpr>,
            TyKind,
            TyKind,
            Vec<(usize, TyKind)>,
        ),
        HirExpr,
    > {
        let mut fields_outer_to_inner: Vec<(usize, TyKind)> = Vec::new();
        let mut curr = expr;
        loop {
            match curr {
                HirExpr::FieldGet {
                    object,
                    field_idx,
                    field_ty,
                } => {
                    fields_outer_to_inner.push((field_idx, field_ty));
                    curr = *object;
                }
                HirExpr::IndexGet {
                    object,
                    index,
                    obj_ty,
                    ret_ty,
                } => {
                    return Ok((object, index, obj_ty, ret_ty, fields_outer_to_inner));
                }
                other => {
                    let mut rebuilt = other;
                    for (field_idx, field_ty) in fields_outer_to_inner.into_iter().rev() {
                        rebuilt = HirExpr::FieldGet {
                            object: Box::new(rebuilt),
                            field_idx,
                            field_ty,
                        };
                    }
                    return Err(rebuilt);
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Control-flow lowering & flow-sensitive non-null narrowing
    // -----------------------------------------------------------------------

    fn extract_null_guard(&self, cond: &ast::Expr) -> NullGuard {
        match &cond.node {
            ast::ExprKind::Grouped(inner) => self.extract_null_guard(inner),
            ast::ExprKind::UnaryOp {
                op: ast::UnaryOp::Not,
                operand,
            } => {
                let inner = self.extract_null_guard(operand);
                NullGuard {
                    when_true_non_null: inner.when_false_non_null,
                    when_false_non_null: inner.when_true_non_null,
                }
            }
            ast::ExprKind::BinaryOp { op, left, right } => match op {
                ast::BinaryOp::Ne => {
                    let mut guard = NullGuard::default();
                    if let Some(var_name) = self.match_var_compared_to_none(left, right) {
                        guard.when_true_non_null.insert(var_name);
                    }
                    guard
                }
                ast::BinaryOp::Eq | ast::BinaryOp::StrictEq => {
                    let mut guard = NullGuard::default();
                    if let Some(var_name) = self.match_var_compared_to_none(left, right) {
                        guard.when_false_non_null.insert(var_name);
                    }
                    guard
                }
                ast::BinaryOp::And => {
                    let mut l = self.extract_null_guard(left);
                    if Self::expr_may_invoke_closure(right) {
                        self.strip_mutably_captured(&mut l.when_true_non_null);
                    }
                    let r = self.extract_null_guard(right);
                    let mut when_true = l.when_true_non_null;
                    when_true.extend(r.when_true_non_null);
                    NullGuard {
                        when_true_non_null: when_true,
                        when_false_non_null: HashSet::new(),
                    }
                }
                ast::BinaryOp::Or => {
                    let mut l = self.extract_null_guard(left);
                    if Self::expr_may_invoke_closure(right) {
                        self.strip_mutably_captured(&mut l.when_false_non_null);
                    }
                    let r = self.extract_null_guard(right);
                    let mut when_false = l.when_false_non_null;
                    when_false.extend(r.when_false_non_null);
                    NullGuard {
                        when_true_non_null: HashSet::new(),
                        when_false_non_null: when_false,
                    }
                }
                _ => NullGuard::default(),
            },
            _ => NullGuard::default(),
        }
    }

    fn match_var_compared_to_none(&self, left: &ast::Expr, right: &ast::Expr) -> Option<String> {
        let l = Self::unwrap_grouped(left);
        let r = Self::unwrap_grouped(right);
        let candidate = match (&l.node, &r.node) {
            (ast::ExprKind::Ident(name), ast::ExprKind::NoneLiteral)
            | (ast::ExprKind::NoneLiteral, ast::ExprKind::Ident(name)) => name,
            _ => return None,
        };
        if let Some((_, cap_ty)) = self.find_capture(candidate) {
            if self.current_weak_captures.contains(candidate) {
                return None;
            }
            return if matches!(cap_ty, TyKind::Nullable(_)) {
                Some(candidate.clone())
            } else {
                None
            };
        }
        if !self.is_innermost_local(candidate) && self.current_weak_captures.contains(candidate) {
            return None;
        }
        if let Some(declared) = self.lookup_declared_var(candidate) {
            if declared.is_weak {
                return None;
            }
            return if matches!(declared.ty, TyKind::Nullable(_)) {
                Some(candidate.clone())
            } else {
                None
            };
        }
        if let Some(const_info) = self.lookup_visible_module_const(candidate) {
            if matches!(const_info.ty, TyKind::Nullable(_)) {
                return Some(candidate.clone());
            }
        }
        None
    }

    fn unwrap_grouped(mut expr: &ast::Expr) -> &ast::Expr {
        while let ast::ExprKind::Grouped(ref inner) = expr.node {
            expr = inner;
        }
        expr
    }

    fn stmts_definitely_diverge(stmts: &[HirStmt]) -> bool {
        stmts.iter().any(|stmt| match stmt {
            HirStmt::Return(_)
            | HirStmt::Raise { .. }
            | HirStmt::Giveup { .. }
            | HirStmt::Break
            | HirStmt::Continue => true,
            HirStmt::If {
                then_body,
                elif_branches,
                else_body,
                ..
            } => {
                !else_body.is_empty()
                    && Self::stmts_definitely_diverge(then_body)
                    && elif_branches
                        .iter()
                        .all(|(_, b)| Self::stmts_definitely_diverge(b))
                    && Self::stmts_definitely_diverge(else_body)
            }
            HirStmt::Match { arms, .. } => {
                !arms.is_empty()
                    && arms
                        .iter()
                        .all(|arm| Self::stmts_definitely_diverge(&arm.body))
            }
            _ => false,
        })
    }

    fn collect_assigned_vars_in_block(block: &ast::Block, out: &mut HashSet<String>) {
        for stmt in &block.stmts {
            Self::collect_assigned_vars_in_stmt(stmt, out);
        }
    }

    fn collect_assigned_vars_in_stmt(stmt: &ast::Stmt, out: &mut HashSet<String>) {
        match stmt {
            ast::Stmt::Assign(a) => {
                if let ast::ExprKind::Ident(ref name) = a.target.node {
                    out.insert(name.clone());
                }
            }
            ast::Stmt::If(i) => {
                Self::collect_assigned_vars_in_block(&i.body, out);
                for elif in &i.elif_clauses {
                    Self::collect_assigned_vars_in_block(&elif.body, out);
                }
                if let Some(ref eb) = i.else_body {
                    Self::collect_assigned_vars_in_block(eb, out);
                }
            }
            ast::Stmt::Match(m) => {
                for arm in &m.arms {
                    Self::collect_assigned_vars_in_stmt(&arm.body, out);
                }
            }
            ast::Stmt::While(w) => Self::collect_assigned_vars_in_block(&w.body, out),
            ast::Stmt::For(f) => Self::collect_assigned_vars_in_block(&f.body, out),
            ast::Stmt::Block(b) => Self::collect_assigned_vars_in_block(b, out),
            ast::Stmt::Try(t) => {
                Self::collect_assigned_vars_in_block(&t.body, out);
                for clause in &t.except_clauses {
                    Self::collect_assigned_vars_in_block(&clause.body, out);
                }
                if let Some(ref fin) = t.finally {
                    Self::collect_assigned_vars_in_block(fin, out);
                }
            }
            _ => {}
        }
    }

    fn check_bool_condition(&mut self, cond: &HirExpr, span: Span) {
        let ty = cond.ty();
        if !matches!(ty, TyKind::Bool | TyKind::Any) {
            self.diagnostics.error(
                span,
                format!("condition must be 'bool', found '{}'", ty),
            );
        }
    }

    fn strip_mutably_captured(&self, set: &mut HashSet<String>) {
        if set.is_empty()
            || (self.mutably_captured_spans.is_empty()
                && self.current_closure_mutated_captures.is_empty())
        {
            return;
        }
        set.retain(|name| !self.is_var_mutably_captured(name));
    }

    pub(super) fn invalidate_narrowed_for_call(&mut self) {
        if self.narrowed_non_null.is_empty()
            || (self.mutably_captured_spans.is_empty()
                && self.current_closure_mutated_captures.is_empty())
        {
            return;
        }
        let to_remove: Vec<String> = self
            .narrowed_non_null
            .iter()
            .filter(|name| self.is_var_mutably_captured(name))
            .cloned()
            .collect();
        for name in to_remove {
            self.narrowed_non_null.remove(&name);
        }
    }

    fn block_may_invoke_closure(block: &ast::Block) -> bool {
        block.stmts.iter().any(Self::stmt_may_invoke_closure)
    }

    fn stmt_may_invoke_closure(stmt: &ast::Stmt) -> bool {
        match stmt {
            ast::Stmt::VarDecl(v) => v
                .init
                .as_ref()
                .is_some_and(Self::expr_may_invoke_closure),
            ast::Stmt::Assign(a) => {
                Self::expr_may_invoke_closure(&a.target) || Self::expr_may_invoke_closure(&a.value)
            }
            ast::Stmt::Expr(e) => Self::expr_may_invoke_closure(&e.expr),
            ast::Stmt::If(i) => {
                Self::expr_may_invoke_closure(&i.condition)
                    || Self::block_may_invoke_closure(&i.body)
                    || i.elif_clauses.iter().any(|elif| {
                        Self::expr_may_invoke_closure(&elif.condition)
                            || Self::block_may_invoke_closure(&elif.body)
                    })
                    || i.else_body
                        .as_ref()
                        .is_some_and(Self::block_may_invoke_closure)
            }
            ast::Stmt::Match(m) => {
                Self::expr_may_invoke_closure(&m.scrutinee)
                    || m.arms
                        .iter()
                        .any(|arm| Self::stmt_may_invoke_closure(&arm.body))
            }
            ast::Stmt::While(w) => {
                Self::expr_may_invoke_closure(&w.condition)
                    || Self::block_may_invoke_closure(&w.body)
            }
            ast::Stmt::For(f) => {
                Self::expr_may_invoke_closure(&f.iterable)
                    || Self::block_may_invoke_closure(&f.body)
            }
            ast::Stmt::Return(r) => r
                .value
                .as_ref()
                .is_some_and(Self::expr_may_invoke_closure),
            ast::Stmt::Try(t) => {
                Self::block_may_invoke_closure(&t.body)
                    || t.except_clauses
                        .iter()
                        .any(|c| Self::block_may_invoke_closure(&c.body))
                    || t.finally
                        .as_ref()
                        .is_some_and(Self::block_may_invoke_closure)
            }
            ast::Stmt::Raise(r) => Self::expr_may_invoke_closure(&r.expr),
            ast::Stmt::Giveup(g) => Self::expr_may_invoke_closure(&g.expr),
            ast::Stmt::Yield(y) => Self::expr_may_invoke_closure(&y.expr),
            ast::Stmt::Block(b) => Self::block_may_invoke_closure(b),
            ast::Stmt::Break(_) | ast::Stmt::Continue(_) => false,
        }
    }

    fn expr_may_invoke_closure(expr: &ast::Expr) -> bool {
        match &expr.node {
            ast::ExprKind::Call { .. }
            | ast::ExprKind::New { .. }
            | ast::ExprKind::Await(_) => true,
            // Creating a closure does not execute its body.
            ast::ExprKind::AnonFunction { .. } | ast::ExprKind::ArrowFunction { .. } => false,
            ast::ExprKind::BinaryOp { left, right, .. } => {
                Self::expr_may_invoke_closure(left) || Self::expr_may_invoke_closure(right)
            }
            ast::ExprKind::UnaryOp { operand, .. }
            | ast::ExprKind::Cast { expr: operand, .. }
            | ast::ExprKind::Grouped(operand)
            | ast::ExprKind::MemberAccess {
                object: operand, ..
            } => Self::expr_may_invoke_closure(operand),
            ast::ExprKind::Index { object, index } => {
                Self::expr_may_invoke_closure(object)
                    || match index {
                        ast::IndexKind::Single(idx) => Self::expr_may_invoke_closure(idx),
                        ast::IndexKind::Slice { start, end, step } => {
                            start.as_ref().is_some_and(Self::expr_may_invoke_closure)
                                || end.as_ref().is_some_and(Self::expr_may_invoke_closure)
                                || step.as_ref().is_some_and(Self::expr_may_invoke_closure)
                        }
                    }
            }
            ast::ExprKind::StructLiteral { fields, .. } => fields
                .iter()
                .any(|f| Self::expr_may_invoke_closure(&f.value)),
            ast::ExprKind::ListLiteral(elems)
            | ast::ExprKind::TupleLiteral(elems)
            | ast::ExprKind::VectorLiteral(elems) => {
                elems.iter().any(Self::expr_may_invoke_closure)
            }
            ast::ExprKind::ListFill { value, count } => {
                Self::expr_may_invoke_closure(value) || Self::expr_may_invoke_closure(count)
            }
            ast::ExprKind::Range { start, end } => {
                Self::expr_may_invoke_closure(start) || Self::expr_may_invoke_closure(end)
            }
            ast::ExprKind::DictLiteral(entries) => entries.iter().any(|e| {
                Self::expr_may_invoke_closure(&e.key) || Self::expr_may_invoke_closure(&e.value)
            }),
            ast::ExprKind::Match { scrutinee, arms } => {
                Self::expr_may_invoke_closure(scrutinee)
                    || arms.iter().any(|a| Self::expr_may_invoke_closure(&a.body))
            }
            ast::ExprKind::IntLiteral(_)
            | ast::ExprKind::FloatLiteral(_)
            | ast::ExprKind::HighPrecLiteral(_)
            | ast::ExprKind::CharLiteral(_)
            | ast::ExprKind::StringLiteral(_)
            | ast::ExprKind::BoolLiteral(_)
            | ast::ExprKind::NoneLiteral
            | ast::ExprKind::SelfExpr
            | ast::ExprKind::Ident(_) => false,
        }
    }

    fn lower_if(&mut self, i: &ast::IfStmt) -> HirStmt {
        let mut base_narrowed = self.narrowed_non_null.clone();
        let guard = self.extract_null_guard(&i.condition);
        let cond = self.lower_expr(&i.condition);
        self.check_bool_condition(&cond, i.condition.span);
        if Self::expr_may_invoke_closure(&i.condition) {
            self.strip_mutably_captured(&mut base_narrowed);
        }

        let mut surviving_branches: Vec<HashSet<String>> = Vec::new();

        // Lower `then` branch with `when_true_non_null` active
        self.narrowed_non_null = base_narrowed.clone();
        self.narrowed_non_null
            .extend(guard.when_true_non_null.into_iter());
        self.push_scope();
        let then_body = self.lower_block(&i.body);
        self.pop_scope();
        if !Self::stmts_definitely_diverge(&then_body) {
            surviving_branches.push(self.narrowed_non_null.clone());
        }

        // Fallthrough to `elif` / `else` implies `i.condition` evaluated to `false`
        let mut false_path_narrowed = base_narrowed;
        false_path_narrowed.extend(guard.when_false_non_null.into_iter());

        let mut elif_branches = Vec::new();
        for elif in &i.elif_clauses {
            self.narrowed_non_null = false_path_narrowed.clone();
            let elif_guard = self.extract_null_guard(&elif.condition);
            let elif_cond = self.lower_expr(&elif.condition);
            self.check_bool_condition(&elif_cond, elif.condition.span);
            if Self::expr_may_invoke_closure(&elif.condition) {
                self.strip_mutably_captured(&mut false_path_narrowed);
            }

            self.narrowed_non_null = false_path_narrowed.clone();
            self.narrowed_non_null
                .extend(elif_guard.when_true_non_null.into_iter());
            self.push_scope();
            let elif_body = self.lower_block(&elif.body);
            self.pop_scope();
            if !Self::stmts_definitely_diverge(&elif_body) {
                surviving_branches.push(self.narrowed_non_null.clone());
            }

            false_path_narrowed.extend(elif_guard.when_false_non_null.into_iter());
            elif_branches.push((elif_cond, elif_body));
        }

        let else_body = if let Some(ref else_block) = i.else_body {
            self.narrowed_non_null = false_path_narrowed;
            self.push_scope();
            let body = self.lower_block(else_block);
            self.pop_scope();
            if !Self::stmts_definitely_diverge(&body) {
                surviving_branches.push(self.narrowed_non_null.clone());
            }
            body
        } else {
            surviving_branches.push(false_path_narrowed);
            vec![]
        };

        // Intersect non-null proof sets across all non-diverging paths
        self.narrowed_non_null = if let Some((first, rest)) = surviving_branches.split_first() {
            let mut merged = first.clone();
            for other in rest {
                merged.retain(|k| other.contains(k));
            }
            merged
        } else {
            HashSet::new()
        };

        HirStmt::If {
            cond,
            then_body,
            elif_branches,
            else_body,
        }
    }

    fn lower_match_stmt(&mut self, m: &ast::MatchStmt) -> HirStmt {
        let mut base_narrowed = self.narrowed_non_null.clone();
        let scrutinee = self.lower_expr(&m.scrutinee);
        let scrutinee_ty = scrutinee.ty();
        if Self::expr_may_invoke_closure(&m.scrutinee) {
            self.strip_mutably_captured(&mut base_narrowed);
        }

        let patterns_with_spans: Vec<(&ast::MatchPattern, Span)> = m
            .arms
            .iter()
            .map(|arm| (&arm.pattern, arm.span))
            .collect();
        let hir_patterns = self.check_and_lower_match_patterns(
            &scrutinee_ty,
            &patterns_with_spans,
            m.span,
        );

        let mut surviving_branches: Vec<HashSet<String>> = Vec::new();
        let mut hir_arms = Vec::with_capacity(m.arms.len());

        for (arm, hir_pat) in m.arms.iter().zip(hir_patterns.into_iter()) {
            self.narrowed_non_null = base_narrowed.clone();
            self.push_scope();
            if let (
                HirMatchPattern::EnumVariant { ref bindings, .. },
                ast::MatchPattern::EnumVariant {
                    bindings: ref ast_bindings,
                    ..
                },
            ) = (&hir_pat, &arm.pattern)
            {
                for ((binding_opt, payload_ty), ast_b) in
                    bindings.iter().zip(ast_bindings.iter())
                {
                    if let Some(ref var_name) = binding_opt {
                        self.define_var(var_name, payload_ty.clone());
                        self.mark_var_mutably_captured(var_name, ast_b.span);
                    }
                }
            }
            let body = match arm.body.as_ref() {
                ast::Stmt::Block(b) => self.lower_block(b),
                other => self.lower_stmt(other),
            };
            self.pop_scope();
            if !Self::stmts_definitely_diverge(&body) {
                surviving_branches.push(self.narrowed_non_null.clone());
            }
            hir_arms.push(HirMatchStmtArm {
                pattern: hir_pat,
                body,
            });
        }

        self.narrowed_non_null = if let Some((first, rest)) = surviving_branches.split_first() {
            let mut merged = first.clone();
            for other in rest {
                merged.retain(|k| other.contains(k));
            }
            merged
        } else {
            HashSet::new()
        };

        HirStmt::Match {
            scrutinee,
            scrutinee_ty,
            arms: hir_arms,
        }
    }

    fn lower_match_expr(
        &mut self,
        scrutinee_ast: &ast::Expr,
        arms_ast: &[ast::MatchExprArm],
        expected: Option<&TyKind>,
        match_span: Span,
    ) -> HirExpr {
        let mut base_narrowed = self.narrowed_non_null.clone();
        let scrutinee = self.lower_expr(scrutinee_ast);
        let scrutinee_ty = scrutinee.ty();
        if Self::expr_may_invoke_closure(scrutinee_ast) {
            self.strip_mutably_captured(&mut base_narrowed);
        }

        let patterns_with_spans: Vec<(&ast::MatchPattern, Span)> = arms_ast
            .iter()
            .map(|arm| (&arm.pattern, arm.span))
            .collect();
        let hir_patterns = self.check_and_lower_match_patterns(
            &scrutinee_ty,
            &patterns_with_spans,
            match_span,
        );

        let mut surviving_branches: Vec<HashSet<String>> = Vec::new();
        let mut raw_arms: Vec<(HirMatchPattern, HirExpr, Span)> =
            Vec::with_capacity(arms_ast.len());

        for (arm, hir_pat) in arms_ast.iter().zip(hir_patterns.into_iter()) {
            self.narrowed_non_null = base_narrowed.clone();
            self.push_scope();
            if let (
                HirMatchPattern::EnumVariant { ref bindings, .. },
                ast::MatchPattern::EnumVariant {
                    bindings: ref ast_bindings,
                    ..
                },
            ) = (&hir_pat, &arm.pattern)
            {
                for ((binding_opt, payload_ty), ast_b) in
                    bindings.iter().zip(ast_bindings.iter())
                {
                    if let Some(ref var_name) = binding_opt {
                        self.define_var(var_name, payload_ty.clone());
                        self.mark_var_mutably_captured(var_name, ast_b.span);
                    }
                }
            }
            let body_expr = self.lower_expr_with_expected(&arm.body, expected);
            self.pop_scope();
            surviving_branches.push(self.narrowed_non_null.clone());
            raw_arms.push((hir_pat, body_expr, arm.body.span));
        }

        self.narrowed_non_null = if let Some((first, rest)) = surviving_branches.split_first() {
            let mut merged = first.clone();
            for other in rest {
                merged.retain(|k| other.contains(k));
            }
            merged
        } else {
            base_narrowed
        };

        let result_ty = if let Some(exp_ty) = expected {
            if *exp_ty != TyKind::Any && *exp_ty != TyKind::Void {
                exp_ty.clone()
            } else {
                self.unify_match_expr_arm_types(&raw_arms, match_span)
            }
        } else {
            self.unify_match_expr_arm_types(&raw_arms, match_span)
        };

        let mut hir_arms = Vec::with_capacity(raw_arms.len());
        for (pattern, body_expr, body_span) in raw_arms {
            let coerced = match self.coerce_expr_to(body_expr.clone(), &result_ty) {
                Some(c) => c,
                None => {
                    self.diagnostics.error(
                        body_span,
                        format!(
                            "match arm type mismatch: expected '{}', found '{}'",
                            result_ty,
                            body_expr.ty()
                        ),
                    );
                    body_expr
                }
            };
            hir_arms.push(HirMatchExprArm {
                pattern,
                body: coerced,
            });
        }

        HirExpr::MatchExpr {
            scrutinee: Box::new(scrutinee),
            scrutinee_ty,
            arms: hir_arms,
            ty: result_ty,
        }
    }

    fn unify_match_expr_arm_types(
        &mut self,
        arms: &[(HirMatchPattern, HirExpr, Span)],
        match_span: Span,
    ) -> TyKind {
        let mut acc: Option<TyKind> = None;
        for (_, expr, span) in arms {
            let ty = expr.ty();
            if ty == TyKind::Void {
                self.diagnostics.error(
                    *span,
                    "match expression arm cannot evaluate to 'void'".to_string(),
                );
                continue;
            }
            acc = match acc {
                None => Some(ty),
                Some(prev) => match self.try_unify_two_return_types(&prev, &ty) {
                    Some(unified) => Some(unified),
                    None => {
                        self.diagnostics.error(
                            *span,
                            format!(
                                "incompatible match arm types: expected '{}', found '{}'",
                                prev, ty
                            ),
                        );
                        Some(prev)
                    }
                },
            };
        }
        let _ = match_span;
        acc.unwrap_or(TyKind::Any)
    }

    fn check_and_lower_match_patterns(
        &mut self,
        scrutinee_ty: &TyKind,
        arms: &[(&ast::MatchPattern, Span)],
        match_span: Span,
    ) -> Vec<HirMatchPattern> {
        if arms.is_empty() {
            self.diagnostics.error(
                match_span,
                "match must have at least one arm".to_string(),
            );
            return Vec::new();
        }

        let payload_enum_target: Option<(String, bool)> = match scrutinee_ty {
            TyKind::Enum(name) => Some((name.clone(), false)),
            TyKind::Nullable(inner) => match inner.as_ref() {
                TyKind::Enum(name) => Some((name.clone(), true)),
                _ => None,
            },
            _ => None,
        };

        let unit_enum_target: Option<String> = if *scrutinee_ty == TyKind::Int64 {
            arms.iter().find_map(|(pat, _)| match pat {
                ast::MatchPattern::EnumVariant { enum_name, .. } => Some(enum_name.node.clone()),
                _ => None,
            })
        } else {
            None
        };

        let mut seen_wildcard = false;
        let mut seen_none = false;
        let mut seen_variants: HashSet<String> = HashSet::new();
        let mut seen_ints: HashSet<i64> = HashSet::new();
        let mut seen_floats: HashSet<u64> = HashSet::new();
        let mut seen_bools: HashSet<bool> = HashSet::new();
        let mut seen_strings: HashSet<String> = HashSet::new();
        let mut out = Vec::with_capacity(arms.len());

        for (pat, arm_span) in arms {
            if seen_wildcard {
                self.diagnostics.error(
                    *arm_span,
                    "unreachable match arm after wildcard '_'".to_string(),
                );
            }

            if let ast::MatchPattern::Wildcard(_) = pat {
                seen_wildcard = true;
                out.push(HirMatchPattern::Wildcard);
                continue;
            }

            if let Some((ref target_enum, is_nullable_enum)) = payload_enum_target {
                match pat {
                    ast::MatchPattern::NoneLiteral(sp) if is_nullable_enum => {
                        if !seen_none {
                            seen_none = true;
                        } else {
                            self.diagnostics.error(
                                *sp,
                                "duplicate 'none' pattern in match".to_string(),
                            );
                        }
                        out.push(HirMatchPattern::NoneLit);
                    }
                    ast::MatchPattern::EnumVariant {
                        enum_name,
                        variant_name,
                        bindings,
                        has_parens,
                        span,
                    } => {
                        if &enum_name.node != target_enum {
                            self.diagnostics.error(
                                enum_name.span,
                                format!(
                                    "pattern enum '{}' does not match scrutinee type '{}'",
                                    enum_name.node, scrutinee_ty
                                ),
                            );
                            out.push(HirMatchPattern::Wildcard);
                            continue;
                        }
                        let Some(enum_def) = self.enum_defs.get(target_enum).cloned() else {
                            self.diagnostics.error(
                                enum_name.span,
                                format!("unknown enum '{}'", target_enum),
                            );
                            out.push(HirMatchPattern::Wildcard);
                            continue;
                        };
                        let Some(variant) = enum_def
                            .variants
                            .iter()
                            .find(|v| v.name == variant_name.node)
                        else {
                            self.diagnostics.error(
                                variant_name.span,
                                format!(
                                    "enum '{}' has no variant '{}'",
                                    target_enum, variant_name.node
                                ),
                            );
                            out.push(HirMatchPattern::Wildcard);
                            continue;
                        };
                        if !seen_variants.insert(variant.name.clone()) {
                            self.diagnostics.error(
                                *span,
                                format!(
                                    "duplicate match arm for variant '{}.{}'",
                                    target_enum, variant.name
                                ),
                            );
                        }
                        if variant.payload_tys.is_empty() && *has_parens && bindings.is_empty() {
                            self.diagnostics.error(
                                *span,
                                format!(
                                    "unit variant '{}.{}' takes no payload bindings",
                                    target_enum, variant.name
                                ),
                            );
                        } else if bindings.len() != variant.payload_tys.len() {
                            self.diagnostics.error(
                                *span,
                                format!(
                                    "variant '{}.{}' expects {} payload binding(s), found {}",
                                    target_enum,
                                    variant.name,
                                    variant.payload_tys.len(),
                                    bindings.len()
                                ),
                            );
                        }
                        let mut seen_binding_names = HashSet::new();
                        let mut lowered_bindings = Vec::with_capacity(variant.payload_tys.len());
                        for (idx, payload_ty) in variant.payload_tys.iter().enumerate() {
                            if let Some(b) = bindings.get(idx) {
                                if b.node == "_" {
                                    lowered_bindings.push((None, payload_ty.clone()));
                                } else {
                                    if !seen_binding_names.insert(b.node.clone()) {
                                        self.diagnostics.error(
                                            b.span,
                                            format!(
                                                "duplicate binding '{}' in match pattern",
                                                b.node
                                            ),
                                        );
                                    }
                                    lowered_bindings
                                        .push((Some(b.node.clone()), payload_ty.clone()));
                                }
                            } else {
                                lowered_bindings.push((None, payload_ty.clone()));
                            }
                        }
                        out.push(HirMatchPattern::EnumVariant {
                            enum_name: target_enum.clone(),
                            discriminant: variant.discriminant,
                            bindings: lowered_bindings,
                        });
                    }
                    other => {
                        self.diagnostics.error(
                            other.span(),
                            format!(
                                "invalid pattern for enum scrutinee of type '{}'",
                                scrutinee_ty
                            ),
                        );
                        out.push(HirMatchPattern::Wildcard);
                    }
                }
                continue;
            }

            if let Some(ref unit_enum_name) = unit_enum_target {
                match pat {
                    ast::MatchPattern::EnumVariant {
                        enum_name,
                        variant_name,
                        bindings,
                        has_parens,
                        span,
                    } => {
                        if &enum_name.node != unit_enum_name {
                            self.diagnostics.error(
                                enum_name.span,
                                format!(
                                    "cannot mix enum '{}' with '{}' in the same match",
                                    enum_name.node, unit_enum_name
                                ),
                            );
                            out.push(HirMatchPattern::Wildcard);
                            continue;
                        }
                        let Some(enum_def) = self.enum_defs.get(unit_enum_name).cloned() else {
                            self.diagnostics.error(
                                enum_name.span,
                                format!("unknown enum '{}'", unit_enum_name),
                            );
                            out.push(HirMatchPattern::Wildcard);
                            continue;
                        };
                        if enum_def.has_payload {
                            self.diagnostics.error(
                                *span,
                                format!(
                                    "cannot match 'int' scrutinee against payload enum '{}'",
                                    unit_enum_name
                                ),
                            );
                            out.push(HirMatchPattern::Wildcard);
                            continue;
                        }
                        let Some(variant) = enum_def
                            .variants
                            .iter()
                            .find(|v| v.name == variant_name.node)
                        else {
                            self.diagnostics.error(
                                variant_name.span,
                                format!(
                                    "enum '{}' has no variant '{}'",
                                    unit_enum_name, variant_name.node
                                ),
                            );
                            out.push(HirMatchPattern::Wildcard);
                            continue;
                        };
                        if *has_parens || !bindings.is_empty() {
                            self.diagnostics.error(
                                *span,
                                format!(
                                    "unit enum variant '{}.{}' takes no payload bindings",
                                    unit_enum_name, variant.name
                                ),
                            );
                        }
                        if !seen_variants.insert(variant.name.clone()) {
                            self.diagnostics.error(
                                *span,
                                format!(
                                    "duplicate match arm for variant '{}.{}'",
                                    unit_enum_name, variant.name
                                ),
                            );
                        }
                        out.push(HirMatchPattern::IntLit(variant.discriminant));
                    }
                    other => {
                        self.diagnostics.error(
                            other.span(),
                            format!(
                                "cannot mix non-enum pattern with unit enum '{}' in match",
                                unit_enum_name
                            ),
                        );
                        out.push(HirMatchPattern::Wildcard);
                    }
                }
                continue;
            }

            // Literal / none patterns
            match pat {
                ast::MatchPattern::IntLiteral {
                    negated,
                    value,
                    span,
                } => {
                    let parsed = self.parse_int(value);
                    let v = if *negated { parsed.wrapping_neg() } else { parsed };
                    if !matches!(scrutinee_ty.non_null(), TyKind::Int64 | TyKind::Any) {
                        self.diagnostics.error(
                            *span,
                            format!(
                                "integer pattern does not match scrutinee of type '{}'",
                                scrutinee_ty
                            ),
                        );
                    } else if !seen_ints.insert(v) {
                        self.diagnostics.error(
                            *span,
                            format!("duplicate match arm for integer literal '{}'", v),
                        );
                    }
                    out.push(HirMatchPattern::IntLit(v));
                }
                ast::MatchPattern::FloatLiteral {
                    negated,
                    value,
                    span,
                } => {
                    let parsed = self.parse_float(value);
                    let v = if *negated { -parsed } else { parsed };
                    if !matches!(scrutinee_ty.non_null(), TyKind::Float64 | TyKind::Any) {
                        self.diagnostics.error(
                            *span,
                            format!(
                                "float pattern does not match scrutinee of type '{}'",
                                scrutinee_ty
                            ),
                        );
                    } else if !seen_floats.insert(v.to_bits()) {
                        self.diagnostics.error(
                            *span,
                            format!("duplicate match arm for float literal '{}'", v),
                        );
                    }
                    out.push(HirMatchPattern::FloatLit(v));
                }
                ast::MatchPattern::BoolLiteral(b, span) => {
                    if !matches!(scrutinee_ty.non_null(), TyKind::Bool | TyKind::Any) {
                        self.diagnostics.error(
                            *span,
                            format!(
                                "boolean pattern does not match scrutinee of type '{}'",
                                scrutinee_ty
                            ),
                        );
                    } else if !seen_bools.insert(*b) {
                        self.diagnostics.error(
                            *span,
                            format!("duplicate match arm for boolean literal '{}'", b),
                        );
                    }
                    out.push(HirMatchPattern::BoolLit(*b));
                }
                ast::MatchPattern::StringLiteral(raw, span) => {
                    let unescaped = self.unescape_string(raw);
                    if !matches!(scrutinee_ty.non_null(), TyKind::String | TyKind::Any) {
                        self.diagnostics.error(
                            *span,
                            format!(
                                "string pattern does not match scrutinee of type '{}'",
                                scrutinee_ty
                            ),
                        );
                    } else if !seen_strings.insert(unescaped.clone()) {
                        self.diagnostics.error(
                            *span,
                            format!("duplicate match arm for string literal \"{}\"", unescaped),
                        );
                    }
                    out.push(HirMatchPattern::StringLit(unescaped));
                }
                ast::MatchPattern::NoneLiteral(span) => {
                    if !scrutinee_ty.is_nullable() && *scrutinee_ty != TyKind::Any {
                        self.diagnostics.error(
                            *span,
                            format!(
                                "'none' pattern is only valid for nullable scrutinees, found '{}'",
                                scrutinee_ty
                            ),
                        );
                    } else if seen_none {
                        self.diagnostics.error(
                            *span,
                            "duplicate 'none' pattern in match".to_string(),
                        );
                    } else {
                        seen_none = true;
                    }
                    out.push(HirMatchPattern::NoneLit);
                }
                ast::MatchPattern::EnumVariant {
                    enum_name, span, ..
                } => {
                    self.diagnostics.error(
                        *span,
                        format!(
                            "enum pattern '{}' does not match scrutinee of type '{}'",
                            enum_name.node, scrutinee_ty
                        ),
                    );
                    out.push(HirMatchPattern::Wildcard);
                }
                ast::MatchPattern::Wildcard(_) => unreachable!(),
            }
        }

        // Exhaustiveness check
        if !seen_wildcard {
            if let Some((ref target_enum, is_nullable_enum)) = payload_enum_target {
                if let Some(enum_def) = self.enum_defs.get(target_enum) {
                    let mut missing: Vec<String> = Vec::new();
                    if is_nullable_enum && !seen_none {
                        missing.push("none".to_string());
                    }
                    for v in &enum_def.variants {
                        if !seen_variants.contains(&v.name) {
                            missing.push(format!("{}.{}", target_enum, v.name));
                        }
                    }
                    if !missing.is_empty() {
                        self.diagnostics.error(
                            match_span,
                            format!(
                                "non-exhaustive match on '{}': missing {}",
                                scrutinee_ty,
                                missing.join(", ")
                            ),
                        );
                    }
                }
            } else if let Some(ref unit_enum_name) = unit_enum_target {
                if let Some(enum_def) = self.enum_defs.get(unit_enum_name) {
                    if !enum_def.has_payload {
                        let missing: Vec<String> = enum_def
                            .variants
                            .iter()
                            .filter(|v| !seen_variants.contains(&v.name))
                            .map(|v| format!("{}.{}", unit_enum_name, v.name))
                            .collect();
                        if !missing.is_empty() {
                            self.diagnostics.error(
                                match_span,
                                format!(
                                    "non-exhaustive match on enum '{}': missing {}",
                                    unit_enum_name,
                                    missing.join(", ")
                                ),
                            );
                        }
                    }
                }
            } else if *scrutinee_ty == TyKind::Bool {
                let mut missing = Vec::new();
                if !seen_bools.contains(&true) {
                    missing.push("true");
                }
                if !seen_bools.contains(&false) {
                    missing.push("false");
                }
                if !missing.is_empty() {
                    self.diagnostics.error(
                        match_span,
                        format!(
                            "non-exhaustive match on 'bool': missing {}",
                            missing.join(", ")
                        ),
                    );
                }
            } else if *scrutinee_ty == TyKind::None {
                if !seen_none {
                    self.diagnostics.error(
                        match_span,
                        "non-exhaustive match on 'none': missing none".to_string(),
                    );
                }
            } else {
                self.diagnostics.error(
                    match_span,
                    format!(
                        "non-exhaustive match on '{}': add a wildcard '_' arm",
                        scrutinee_ty
                    ),
                );
            }
        }

        out
    }

    fn tracked_loop_closure_sigs(
        &self,
        assigned_vars: &HashSet<String>,
        shadowed_var: Option<&str>,
    ) -> Vec<(String, Option<Vec<TyKind>>, Option<TyKind>)> {
        let mut tracked = Vec::new();
        for var in assigned_vars {
            if shadowed_var == Some(var.as_str()) {
                continue;
            }
            if let Some(info) = self.lookup_declared_var(var) {
                if info.closure_param_tys.is_some() || info.closure_ret_ty.is_some() {
                    tracked.push((var.clone(), info.closure_param_tys, info.closure_ret_ty));
                }
            }
        }
        tracked
    }

    fn loop_closure_sigs_changed(
        &self,
        tracked_before: &[(String, Option<Vec<TyKind>>, Option<TyKind>)],
    ) -> Option<Vec<(String, Option<Vec<TyKind>>, Option<TyKind>)>> {
        let mut changed = false;
        let mut updated = Vec::with_capacity(tracked_before.len());
        for (name, p_before, r_before) in tracked_before {
            let (p_after, r_after) = self
                .lookup_declared_var(name)
                .map(|info| (info.closure_param_tys, info.closure_ret_ty))
                .unwrap_or((None, None));
            if &p_after != p_before || &r_after != r_before {
                changed = true;
            }
            updated.push((name.clone(), p_after, r_after));
        }
        if changed {
            Some(updated)
        } else {
            None
        }
    }

    fn lower_while(&mut self, w: &ast::WhileStmt) -> HirStmt {
        let mut loop_base_narrowed = self.narrowed_non_null.clone();
        let mut assigned_in_loop = HashSet::new();
        Self::collect_assigned_vars_in_block(&w.body, &mut assigned_in_loop);
        for var in &assigned_in_loop {
            loop_base_narrowed.remove(var);
        }
        if Self::expr_may_invoke_closure(&w.condition)
            || Self::block_may_invoke_closure(&w.body)
        {
            self.strip_mutably_captured(&mut loop_base_narrowed);
        }

        let tracked_before = self.tracked_loop_closure_sigs(&assigned_in_loop, None);
        let checkpoint = if !tracked_before.is_empty() {
            Some((
                self.scopes.clone(),
                self.diagnostics.diagnostics.len(),
                self.temp_counter,
                self.closure_counter,
                self.pending_closures.len(),
                self.functions.clone(),
            ))
        } else {
            None
        };

        self.narrowed_non_null = loop_base_narrowed.clone();
        let guard = self.extract_null_guard(&w.condition);
        let mut cond = self.lower_expr(&w.condition);
        self.check_bool_condition(&cond, w.condition.span);

        self.narrowed_non_null
            .extend(guard.when_true_non_null.clone().into_iter());
        self.push_scope();
        let mut body = self.lower_block(&w.body);
        self.pop_scope();

        if let Some((
            saved_scopes,
            saved_diag_len,
            saved_temp_counter,
            saved_closure_counter,
            saved_pending_len,
            saved_functions,
        )) = checkpoint
        {
            if let Some(converged) = self.loop_closure_sigs_changed(&tracked_before) {
                self.scopes = saved_scopes;
                for (name, p_sig, r_sig) in converged {
                    self.intersect_var_closure_sig(&name, p_sig, r_sig);
                }
                self.diagnostics.diagnostics.truncate(saved_diag_len);
                self.temp_counter = saved_temp_counter;
                self.closure_counter = saved_closure_counter;
                self.pending_closures.truncate(saved_pending_len);
                self.functions = saved_functions;

                self.narrowed_non_null = loop_base_narrowed.clone();
                cond = self.lower_expr(&w.condition);
                self.check_bool_condition(&cond, w.condition.span);
                self.narrowed_non_null
                    .extend(guard.when_true_non_null.into_iter());
                self.push_scope();
                body = self.lower_block(&w.body);
                self.pop_scope();
            }
        }

        self.narrowed_non_null = loop_base_narrowed;
        HirStmt::While { cond, body }
    }

    fn lower_for(&mut self, f: &ast::ForStmt) -> HirStmt {
        let iterable = self.lower_expr(&f.iterable);
        let iter_ty = iterable.ty();

        let var_ty = if matches!(iterable, HirExpr::RangeCall { .. }) {
            TyKind::Int64
        } else {
            match &iter_ty {
                TyKind::List(elem) => (**elem).clone(),
                TyKind::Vector | TyKind::Tensor => TyKind::Float64,
                TyKind::String => TyKind::String,
                TyKind::Iterator
                | TyKind::Tuple
                | TyKind::Dict
                | TyKind::Any
                | TyKind::PyObject => TyKind::Any,
                _ => {
                    self.diagnostics.error(
                        f.iterable.span,
                        format!("type '{}' is not iterable", iter_ty),
                    );
                    TyKind::Any
                }
            }
        };

        let mut loop_base_narrowed = self.narrowed_non_null.clone();
        let mut assigned_in_loop = HashSet::new();
        Self::collect_assigned_vars_in_block(&f.body, &mut assigned_in_loop);
        for var in &assigned_in_loop {
            loop_base_narrowed.remove(var);
        }
        if Self::block_may_invoke_closure(&f.body) {
            self.strip_mutably_captured(&mut loop_base_narrowed);
        }

        let tracked_before =
            self.tracked_loop_closure_sigs(&assigned_in_loop, Some(&f.var.node));
        let checkpoint = if !tracked_before.is_empty() {
            Some((
                self.scopes.clone(),
                self.diagnostics.diagnostics.len(),
                self.temp_counter,
                self.closure_counter,
                self.pending_closures.len(),
                self.functions.clone(),
            ))
        } else {
            None
        };

        self.narrowed_non_null = loop_base_narrowed.clone();

        self.push_scope();
        self.define_var_with_const(&f.var.node, var_ty.clone(), true);
        let mut body = self.lower_block(&f.body);
        self.pop_scope();

        if let Some((
            saved_scopes,
            saved_diag_len,
            saved_temp_counter,
            saved_closure_counter,
            saved_pending_len,
            saved_functions,
        )) = checkpoint
        {
            if let Some(converged) = self.loop_closure_sigs_changed(&tracked_before) {
                self.scopes = saved_scopes;
                for (name, p_sig, r_sig) in converged {
                    self.intersect_var_closure_sig(&name, p_sig, r_sig);
                }
                self.diagnostics.diagnostics.truncate(saved_diag_len);
                self.temp_counter = saved_temp_counter;
                self.closure_counter = saved_closure_counter;
                self.pending_closures.truncate(saved_pending_len);
                self.functions = saved_functions;

                self.narrowed_non_null = loop_base_narrowed.clone();
                self.push_scope();
                self.define_var_with_const(&f.var.node, var_ty.clone(), true);
                body = self.lower_block(&f.body);
                self.pop_scope();
            }
        }

        self.narrowed_non_null = loop_base_narrowed;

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
                iter_ty,
                iterable,
                body,
            },
        }
    }

    fn lower_try(&mut self, t: &ast::TryStmt) -> HirStmt {
        let base_narrowed = self.narrowed_non_null.clone();
        let mut assigned_in_try = HashSet::new();
        Self::collect_assigned_vars_in_block(&t.body, &mut assigned_in_try);

        self.push_scope();
        let body = self.lower_block(&t.body);
        self.pop_scope();
        let after_try_narrowed = self.narrowed_non_null.clone();

        for clause in &t.except_clauses {
            let _ = self.resolve_type(&clause.exception_type);
        }

        let mut except_var = None;
        let mut except_body = Vec::new();
        let mut pre_except_narrowed = base_narrowed.clone();
        for v in &assigned_in_try {
            pre_except_narrowed.remove(v);
        }
        if Self::block_may_invoke_closure(&t.body) {
            self.strip_mutably_captured(&mut pre_except_narrowed);
        }
        let mut after_except_narrowed = pre_except_narrowed.clone();

        if let Some(first_except) = t.except_clauses.first() {
            if let Some(ref name) = first_except.name {
                except_var = Some(name.node.clone());
            }
            self.narrowed_non_null = after_except_narrowed.clone();
            self.push_scope();
            if let Some(ref var_name) = except_var {
                self.define_var(var_name, TyKind::String);
                if let Some(ref exc_name) = first_except.name {
                    self.mark_var_mutably_captured(var_name, exc_name.span);
                }
            }
            except_body = self.lower_block(&first_except.body);
            self.pop_scope();
            after_except_narrowed = self.narrowed_non_null.clone();
        }

        let mut merged_narrowed = after_try_narrowed;
        if !t.except_clauses.is_empty() && !Self::stmts_definitely_diverge(&except_body) {
            merged_narrowed.retain(|k| after_except_narrowed.contains(k));
        }
        self.narrowed_non_null = merged_narrowed;

        let finally_body = if let Some(ref fin) = t.finally {
            let mut finally_base = self.narrowed_non_null.clone();
            finally_base.retain(|k| pre_except_narrowed.contains(k));
            let mut assigned_in_except = HashSet::new();
            for clause in &t.except_clauses {
                Self::collect_assigned_vars_in_block(&clause.body, &mut assigned_in_except);
            }
            for v in &assigned_in_except {
                finally_base.remove(v);
            }
            if t.except_clauses
                .iter()
                .any(|c| Self::block_may_invoke_closure(&c.body))
            {
                self.strip_mutably_captured(&mut finally_base);
            }
            self.narrowed_non_null = finally_base;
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

    // -----------------------------------------------------------------------
    // Expression lowering (bidirectional expected-type propagation)
    // -----------------------------------------------------------------------

    pub(super) fn lower_expr(&mut self, expr: &ast::Expr) -> HirExpr {
        self.lower_expr_with_expected(expr, None)
    }

    fn lower_expr_with_expected(&mut self, expr: &ast::Expr, expected: Option<&TyKind>) -> HirExpr {
        match &expr.node {
            ast::ExprKind::IntLiteral(s) => HirExpr::IntLit(self.parse_int(s)),
            ast::ExprKind::FloatLiteral(s) | ast::ExprKind::HighPrecLiteral(s) => {
                HirExpr::FloatLit(self.parse_float(s))
            }
            ast::ExprKind::BoolLiteral(b) => HirExpr::BoolLit(*b),
            ast::ExprKind::StringLiteral(s) => HirExpr::StringLit(self.unescape_string(s)),
            ast::ExprKind::NoneLiteral => HirExpr::NoneLit,
            ast::ExprKind::CharLiteral(s) => {
                let ch = self.unescape_char(s);
                HirExpr::IntLit(ch as i64)
            }
            ast::ExprKind::Ident(name) => {
                if let Some((pos, ty)) = self.find_capture(name) {
                    let cap_get = HirExpr::CaptureGet {
                        idx: pos,
                        ty: ty.clone(),
                    };
                    if ty.is_nullable() && self.narrowed_non_null.contains(name) {
                        return HirExpr::BitCast {
                            expr: Box::new(cap_get),
                            ty: ty.non_null().clone(),
                        };
                    }
                    return cap_get;
                }
                if let Some(ty) = self.lookup_var(name) {
                    return HirExpr::Var {
                        name: name.clone(),
                        ty,
                    };
                }
                if let Some(info) = self.lookup_visible_module_const(name).cloned() {
                    return self.materialize_module_const_read(name, &info);
                }
                if name == "super" {
                    self.diagnostics.error(
                        expr.span,
                        "'super' can only be used as the target of a method call ('super.method(...)' or 'super._init(...)')".to_string(),
                    );
                    return Self::poison_expr();
                }
                self.emit_undefined_var_diagnostic(name, expr.span);
                HirExpr::Var {
                    name: name.clone(),
                    ty: TyKind::Any,
                }
            }
            ast::ExprKind::SelfExpr => {
                if self.current_class.is_some() && self.is_local_or_captured_var("self") {
                    if let Some((pos, ty)) = self.find_capture("self") {
                        HirExpr::CaptureGet { idx: pos, ty }
                    } else {
                        HirExpr::SelfExpr(self.current_class.clone())
                    }
                } else {
                    self.diagnostics.error(
                        expr.span,
                        "cannot use 'self' outside of a non-static class or struct method"
                            .to_string(),
                    );
                    HirExpr::SelfExpr(None)
                }
            }
            ast::ExprKind::BinaryOp { op, left, right } => {
                let left_hir = self.lower_equality_operand_against_none(*op, left, right);
                let right_hir = match op {
                    ast::BinaryOp::And => {
                        let guard = self.extract_null_guard(left);
                        let saved = self.narrowed_non_null.clone();
                        self.narrowed_non_null
                            .extend(guard.when_true_non_null.into_iter());
                        let r = self.lower_expr(right);
                        let mut next = saved;
                        next.retain(|k| self.narrowed_non_null.contains(k));
                        self.narrowed_non_null = next;
                        r
                    }
                    ast::BinaryOp::Or => {
                        let guard = self.extract_null_guard(left);
                        let saved = self.narrowed_non_null.clone();
                        self.narrowed_non_null
                            .extend(guard.when_false_non_null.into_iter());
                        let r = self.lower_expr(right);
                        let mut next = saved;
                        next.retain(|k| self.narrowed_non_null.contains(k));
                        self.narrowed_non_null = next;
                        r
                    }
                    _ => self.lower_equality_operand_against_none(*op, right, left),
                };
                self.make_checked_binary_hir(*op, left_hir, right_hir, expr.span)
            }
            ast::ExprKind::UnaryOp { op, operand } => {
                let lowered = self.lower_expr(operand);
                let op_ty = lowered.ty();
                let ty = match op {
                    ast::UnaryOp::Neg => {
                        if !op_ty.is_numeric() && op_ty != TyKind::Any {
                            self.diagnostics.error(
                                expr.span,
                                format!("unary '-' requires numeric operand, found '{}'", op_ty),
                            );
                        }
                        if op_ty == TyKind::Float64 {
                            TyKind::Float64
                        } else {
                            TyKind::Int64
                        }
                    }
                    ast::UnaryOp::Not => {
                        if !matches!(op_ty, TyKind::Bool | TyKind::Any) {
                            self.diagnostics.error(
                                expr.span,
                                format!("logical 'not' requires 'bool' operand, found '{}'", op_ty),
                            );
                        }
                        TyKind::Bool
                    }
                    ast::UnaryOp::BitNot => {
                        if !matches!(op_ty, TyKind::Int64 | TyKind::Any) {
                            self.diagnostics.error(
                                expr.span,
                                format!("bitwise '~' requires 'int' operand, found '{}'", op_ty),
                            );
                        }
                        TyKind::Int64
                    }
                };
                HirExpr::Unary {
                    op: *op,
                    operand: Box::new(lowered),
                    ty,
                }
            }
            ast::ExprKind::Call { callee, args } => self.lower_call(callee, args, expr.span),
            ast::ExprKind::Grouped(inner) => self.lower_expr_with_expected(inner, expected),
            ast::ExprKind::MemberAccess { object, field } => {
                self.lower_member_access(object, field, expr.span)
            }
            ast::ExprKind::New { type_ref, args } => self.lower_new(type_ref, args, expr.span),
            ast::ExprKind::StructLiteral { type_name, fields } => {
                self.lower_struct_literal(type_name, fields, expr.span)
            }
            ast::ExprKind::Index { object, index } => self.lower_index(object, index, expr.span),
            ast::ExprKind::ListLiteral(elements) => self.lower_list_literal(elements, expected),
            ast::ExprKind::ListFill { value, count } => {
                self.lower_list_fill(value, count, expected)
            }
            ast::ExprKind::Range { start, end } => {
                let s = self.lower_expr(start);
                let e = self.lower_expr(end);
                if !matches!(s.ty(), TyKind::Int64 | TyKind::Any) {
                    self.diagnostics.error(
                        start.span,
                        format!("range start bound must be 'int', found '{}'", s.ty()),
                    );
                }
                if !matches!(e.ty(), TyKind::Int64 | TyKind::Any) {
                    self.diagnostics.error(
                        end.span,
                        format!("range end bound must be 'int', found '{}'", e.ty()),
                    );
                }
                HirExpr::RangeCall {
                    start: Box::new(s),
                    stop: Box::new(e),
                    step: Box::new(HirExpr::IntLit(1)),
                }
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
                let mut elems = Vec::with_capacity(elements.len());
                for e in elements {
                    let lowered = self.lower_expr_with_expected(e, Some(&TyKind::Float64));
                    if !lowered.ty().is_numeric() && lowered.ty() != TyKind::Any {
                        self.diagnostics.error(
                            e.span,
                            format!(
                                "vector element must be numeric ('int' or 'float'), found '{}'",
                                lowered.ty()
                            ),
                        );
                    }
                    elems.push(lowered);
                }
                HirExpr::VectorLit { elements: elems }
            }
            ast::ExprKind::AnonFunction {
                is_async,
                params,
                return_type,
                body,
            } => self.lower_anon_function(*is_async, params, return_type.as_ref(), body, expr.span),
            ast::ExprKind::ArrowFunction { params, body } => self.lower_arrow_function(params, body),
            ast::ExprKind::Cast {
                target_type,
                expr: inner,
            } => self.lower_cast(target_type, inner, expr.span),
            ast::ExprKind::Match { scrutinee, arms } => {
                self.lower_match_expr(scrutinee, arms, expected, expr.span)
            }
            ast::ExprKind::Await(inner) => {
                self.diagnostics.error(
                    expr.span,
                    "`await` only allowed at statement position in v1 (let/assign/return). Split the expression into a temporary.".to_string(),
                );
                let _ = self.lower_expr(inner);
                Self::poison_expr()
            }
        }
    }

    fn poison_expr() -> HirExpr {
        HirExpr::BitCast {
            expr: Box::new(HirExpr::NoneLit),
            ty: TyKind::Any,
        }
    }

    fn lower_equality_operand_against_none(
        &mut self,
        op: ast::BinaryOp,
        side: &ast::Expr,
        other_side: &ast::Expr,
    ) -> HirExpr {
        if matches!(
            op,
            ast::BinaryOp::Eq | ast::BinaryOp::Ne | ast::BinaryOp::StrictEq
        ) && matches!(Self::unwrap_grouped(other_side).node, ast::ExprKind::NoneLiteral)
        {
            if let ast::ExprKind::Ident(ref name) = Self::unwrap_grouped(side).node {
                if let Some((pos, cap_ty)) = self.find_capture(name) {
                    if cap_ty.is_nullable() {
                        return HirExpr::CaptureGet {
                            idx: pos,
                            ty: cap_ty,
                        };
                    }
                } else if let Some(declared) = self.lookup_declared_var(name) {
                    if declared.ty.is_nullable() {
                        return HirExpr::Var {
                            name: name.clone(),
                            ty: declared.ty,
                        };
                    }
                } else if let Some(info) = self.lookup_visible_module_const(name).cloned() {
                    if info.ty.is_nullable() {
                        if let Some(ref val) = info.value {
                            return Self::materialize_tier1_const(val, &info.ty);
                        } else if let Some(slot_key) = info.slot_key {
                            return HirExpr::ModuleConstGet {
                                slot_key,
                                ty: info.ty,
                            };
                        }
                    }
                }
            }
        }
        self.lower_expr(side)
    }

    fn emit_undefined_var_diagnostic(&mut self, name: &str, span: Span) {
        if let Some(ref cls_name) = self.current_class {
            if self.is_local_or_captured_var("self") {
                if let Some(info) = self.classes.get(cls_name) {
                    let is_member = info.fields.iter().any(|(f, _, _)| f == name)
                        || info.methods.contains_key(name);
                    if is_member {
                        self.diagnostics.error(
                            span,
                            format!(
                                "undefined variable '{}' (did you mean 'self.{}'?)",
                                name, name
                            ),
                        );
                        return;
                    }
                }
            }
        }
        if is_builtin(name) {
            self.diagnostics.error(
                span,
                format!("builtin '{}' must be called as a function", name),
            );
            return;
        }
        self.diagnostics
            .error(span, format!("undefined variable '{}'", name));
    }

    fn lower_list_literal(
        &mut self,
        elements: &[ast::Expr],
        expected: Option<&TyKind>,
    ) -> HirExpr {
        let expected_elem = expected.and_then(|t| t.non_null().list_elem());

        if elements.is_empty() {
            let elem_ty = expected_elem.cloned().unwrap_or(TyKind::Any);
            return HirExpr::ListLit {
                elements: Vec::new(),
                elem_ty,
            };
        }

        if let Some(exp_elem) = expected_elem {
            if *exp_elem == TyKind::Any {
                let elems = elements.iter().map(|e| self.lower_expr(e)).collect();
                return HirExpr::ListLit {
                    elements: elems,
                    elem_ty: TyKind::Any,
                };
            }
            let mut elems = Vec::with_capacity(elements.len());
            for e in elements {
                let lowered = self.lower_expr_with_expected(e, Some(exp_elem));
                match self.coerce_expr_to(lowered.clone(), exp_elem) {
                    Some(coerced) => elems.push(coerced),
                    None => {
                        self.diagnostics.error(
                            e.span,
                            format!(
                                "list element type mismatch: expected '{}', found '{}'",
                                exp_elem,
                                lowered.ty()
                            ),
                        );
                        elems.push(lowered);
                    }
                }
            }
            return HirExpr::ListLit {
                elements: elems,
                elem_ty: exp_elem.clone(),
            };
        }

        let raw_elems: Vec<HirExpr> = elements.iter().map(|e| self.lower_expr(e)).collect();
        let elem_tys: Vec<TyKind> = raw_elems.iter().map(|e| e.ty()).collect();
        let unified = self.unify_list_element_types(&elem_tys);

        let elems = if unified != TyKind::Any {
            raw_elems
                .into_iter()
                .map(|e| {
                    if e.ty() != unified {
                        self.coerce_expr_to(e.clone(), &unified).unwrap_or(e)
                    } else {
                        e
                    }
                })
                .collect()
        } else {
            raw_elems
        };

        HirExpr::ListLit {
            elements: elems,
            elem_ty: unified,
        }
    }

    fn lower_list_fill(
        &mut self,
        value: &ast::Expr,
        count: &ast::Expr,
        expected: Option<&TyKind>,
    ) -> HirExpr {
        let expected_elem = expected.and_then(|t| t.non_null().list_elem());

        let (val_hir, elem_ty) = if let Some(exp_elem) = expected_elem {
            if *exp_elem == TyKind::Any {
                let lowered = self.lower_expr(value);
                (lowered, TyKind::Any)
            } else {
                let lowered = self.lower_expr_with_expected(value, Some(exp_elem));
                match self.coerce_expr_to(lowered.clone(), exp_elem) {
                    Some(coerced) => (coerced, exp_elem.clone()),
                    None => {
                        self.diagnostics.error(
                            value.span,
                            format!(
                                "list fill element type mismatch: expected '{}', found '{}'",
                                exp_elem,
                                lowered.ty()
                            ),
                        );
                        (lowered, exp_elem.clone())
                    }
                }
            }
        } else {
            let lowered = self.lower_expr(value);
            let vty = lowered.ty();
            let elem_ty = if vty == TyKind::None || vty == TyKind::Void {
                if vty == TyKind::None {
                    self.diagnostics.error(
                        value.span,
                        "cannot infer element type for '[none; n]'; annotate as 'list[T?]'"
                            .to_string(),
                    );
                }
                TyKind::Any
            } else {
                vty
            };
            (lowered, elem_ty)
        };

        let count_hir = self.lower_expr(count);
        let count_ty = count_hir.ty();
        if !matches!(count_ty, TyKind::Int64 | TyKind::Any) {
            self.diagnostics.error(
                count.span,
                format!("list repeat count must be 'int', found '{}'", count_ty),
            );
        }

        HirExpr::ListFill {
            value: Box::new(val_hir),
            count: Box::new(count_hir),
            elem_ty,
        }
    }

    fn lower_cast(
        &mut self,
        target_type: &ast::TypeRef,
        inner: &ast::Expr,
        cast_span: Span,
    ) -> HirExpr {
        if target_type.fn_sig.is_none()
            && target_type.type_args.is_empty()
            && !target_type.nullable
            && target_type.segments.len() == 1
            && self.try_resolve_type_quiet(target_type).is_none()
            && (self.is_local_or_captured_var(&target_type.segments[0].node)
                || self.functions.contains_key(&target_type.segments[0].node)
                || self
                    .lookup_visible_module_const(&target_type.segments[0].node)
                    .is_some())
        {
            let callee = ast::Expr::new(ast::Spanned::new(
                ast::ExprKind::Ident(target_type.segments[0].node.clone()),
                target_type.span,
            ));
            let arg = ast::Argument {
                name: None,
                is_spread: false,
                value: inner.clone(),
                span: inner.span,
            };
            return self.lower_call(&callee, &[arg], cast_span);
        }
        let target_ty = self.resolve_type(target_type);
        let lowered = self.lower_expr(inner);
        let src_ty = lowered.ty();

        if src_ty == target_ty {
            return lowered;
        }
        if target_ty == TyKind::Void {
            self.diagnostics
                .error(cast_span, "cannot cast to 'void'".to_string());
            return lowered;
        }

        // Numeric casts (`int` / `float`)
        if target_ty == TyKind::Int64
            && matches!(
                src_ty,
                TyKind::Int64 | TyKind::Float64 | TyKind::Bool | TyKind::String | TyKind::Any
            )
        {
            return HirExpr::IntCastCall {
                arg: Box::new(lowered),
                arg_ty: src_ty,
            };
        }
        if target_ty == TyKind::Float64
            && matches!(
                src_ty,
                TyKind::Int64 | TyKind::Float64 | TyKind::Bool | TyKind::String | TyKind::Any
            )
        {
            return HirExpr::FloatCastCall {
                arg: Box::new(lowered),
                arg_ty: src_ty,
            };
        }

        // String conversion `(str)(x)`
        if target_ty == TyKind::String && src_ty != TyKind::Void {
            return if src_ty == TyKind::Bool {
                HirExpr::StrFromBoolCall {
                    arg: Box::new(lowered),
                }
            } else {
                HirExpr::StrCall {
                    arg: Box::new(lowered),
                    arg_ty: src_ty,
                }
            };
        }

        // Nullable widening `(T?)(x)`
        if let TyKind::Nullable(ref target_inner) = target_ty {
            let closure_sig_ok = match (&src_ty, target_inner.as_ref()) {
                (TyKind::Closure, TyKind::Func { params, ret }) => {
                    self.closure_cast_sig_compatible(&lowered, params, ret)
                }
                _ => true,
            };
            if closure_sig_ok
                && (src_ty == TyKind::None
                    || self.is_assignable_to(&src_ty, &target_ty)
                    || src_ty == TyKind::Any
                    || (src_ty == TyKind::Object && target_inner.is_object_like()))
            {
                let inner_expr = if src_ty == TyKind::Int64 && **target_inner == TyKind::Float64 {
                    self.coerce_expr_to(lowered.clone(), &TyKind::Float64)
                        .unwrap_or(lowered)
                } else {
                    lowered
                };
                return HirExpr::BitCast {
                    expr: Box::new(inner_expr),
                    ty: target_ty,
                };
            }
        }

        // Nullable narrowing `(T)(x)` from `T?`
        if let TyKind::Nullable(ref src_inner) = src_ty {
            if **src_inner == target_ty
                || Self::is_list_cast_compatible(src_inner, &target_ty)
                || (src_inner.is_class() && target_ty == TyKind::Object)
                || target_ty == TyKind::Any
            {
                return HirExpr::BitCast {
                    expr: Box::new(lowered),
                    ty: target_ty,
                };
            }
        }

        // List(Any) <-> List(T)
        if Self::is_list_cast_compatible(&src_ty, &target_ty) {
            return HirExpr::BitCast {
                expr: Box::new(lowered),
                ty: target_ty,
            };
        }

        // Dynamic narrowing / erasure involving Any or Object
        if src_ty == TyKind::Any || target_ty == TyKind::Any {
            return HirExpr::BitCast {
                expr: Box::new(lowered),
                ty: target_ty,
            };
        }
        if (src_ty == TyKind::Object && target_ty.is_class())
            || (src_ty.is_class() && target_ty == TyKind::Object)
            || (matches!(src_ty, TyKind::Func { .. }) && target_ty == TyKind::Closure)
            || matches!(
                (&src_ty, &target_ty),
                (TyKind::Closure, TyKind::Func { params, ret })
                    if self.closure_cast_sig_compatible(&lowered, params, ret)
            )
        {
            return HirExpr::BitCast {
                expr: Box::new(lowered),
                ty: target_ty,
            };
        }
        if let (TyKind::Class(ref src_cls), TyKind::Class(ref dst_cls)) = (&src_ty, &target_ty) {
            if self.is_subtype_or_eq(src_cls, dst_cls) {
                return HirExpr::BitCast {
                    expr: Box::new(lowered),
                    ty: target_ty,
                };
            }
        }
        // Unparameterized `Extended.Function` (`TyKind::Closure`) calls erase their 1-word `i64`
        // return register to `TyKind::Int64`; permit explicit `(T)(cb(...))` casts back to pointer
        // or boxed value-struct types.
        if matches!(
            lowered,
            HirExpr::ClosureCall {
                ret_ty: TyKind::Int64,
                ..
            }
        ) && (target_ty.is_pointer() || target_ty == TyKind::Bool)
        {
            return HirExpr::BitCast {
                expr: Box::new(lowered),
                ty: target_ty,
            };
        }

        self.diagnostics.error(
            cast_span,
            format!("cannot cast '{}' to '{}'", src_ty, target_ty),
        );
        HirExpr::BitCast {
            expr: Box::new(lowered),
            ty: target_ty,
        }
    }

    fn closure_cast_sig_compatible(
        &self,
        expr: &HirExpr,
        dst_params: &[TyKind],
        dst_ret: &TyKind,
    ) -> bool {
        let (s_params, s_ret) = self.infer_expr_closure_sig(expr);
        if let Some(ref sp) = s_params {
            if sp != dst_params {
                return false;
            }
        }
        if let Some(ref sr) = s_ret {
            if sr != dst_ret {
                return false;
            }
        }
        true
    }

    fn is_list_cast_compatible(src: &TyKind, dst: &TyKind) -> bool {
        match (src, dst) {
            (TyKind::List(s), TyKind::List(d)) => {
                **s == TyKind::Any
                    || **d == TyKind::Any
                    || s == d
                    || Self::is_list_cast_compatible(s, d)
            }
            _ => false,
        }
    }

    fn lower_expr_allow_await_with_expected(
        &mut self,
        expr: &ast::Expr,
        expected: Option<&TyKind>,
    ) -> HirExpr {
        if let ast::ExprKind::Await(inner) = &expr.node {
            if !self.current_async {
                self.diagnostics.error(
                    expr.span,
                    "`await` is only allowed inside an async function body".to_string(),
                );
            }
            let task_expr = self.lower_expr(inner);
            if !matches!(task_expr.ty(), TyKind::Task | TyKind::Any) {
                self.diagnostics.error(
                    inner.span,
                    format!("'await' expects a task, found '{}'", task_expr.ty()),
                );
            }
            let inner_ty = self.await_inner_ty(&task_expr);
            if inner_ty.is_pointer() {
                self.diagnostics.error(
                    expr.span,
                    "v1: only scalar (int/float/bool) values may be awaited; pointer types (string, list, object, etc.) cannot cross an `await` yet (ADR 0003)".to_string(),
                );
            }
            self.invalidate_narrowed_for_call();
            HirExpr::Await {
                task: Box::new(task_expr),
                ret_ty: inner_ty,
            }
        } else {
            self.lower_expr_with_expected(expr, expected)
        }
    }

    fn await_inner_ty(&self, task_expr: &HirExpr) -> TyKind {
        match task_expr {
            HirExpr::Call { func, .. } => {
                if let Some(sig) = self.functions.get(func) {
                    if sig.is_async {
                        return sig.return_ty.clone();
                    }
                }
            }
            HirExpr::MethodCall { method_name, .. }
            | HirExpr::StaticCall { method_name, .. }
            | HirExpr::VirtualMethodCall {
                static_target: method_name,
                ..
            } => {
                if let Some(sig) = self.functions.get(method_name) {
                    if sig.is_async {
                        return sig.return_ty.clone();
                    }
                }
            }
            HirExpr::RuntimeIntrinsic { func, .. } => {
                if func == "talqor_timer_new" {
                    return TyKind::None;
                }
                if func == "talqor_io_read_line_async" {
                    return TyKind::String;
                }
            }
            _ => {}
        }
        TyKind::Int64
    }

    // -----------------------------------------------------------------------
    // Calls, methods, constructors, fields, and indexing
    // -----------------------------------------------------------------------

    fn isolate_typed_list_for_erased_call(expr: HirExpr) -> HirExpr {
        match expr.ty() {
            TyKind::List(ref elem) if **elem != TyKind::Any => HirExpr::BitCast {
                expr: Box::new(expr),
                ty: TyKind::untyped_list(),
            },
            TyKind::Nullable(ref inner)
                if matches!(inner.as_ref(), TyKind::List(ref elem) if **elem != TyKind::Any) =>
            {
                HirExpr::BitCast {
                    expr: Box::new(expr),
                    ty: TyKind::nullable(TyKind::untyped_list()),
                }
            }
            _ => expr,
        }
    }

    fn lower_closure_call_args(
        &mut self,
        callee_label: &str,
        opt_param_tys: Option<&[TyKind]>,
        args: &[ast::Argument],
        call_span: Span,
    ) -> Vec<HirExpr> {
        if let Some(param_tys) = opt_param_tys {
            self.lower_and_check_args(
                callee_label,
                param_tys,
                param_tys.len(),
                false,
                false,
                args,
                call_span,
            )
        } else {
            args.iter()
                .map(|a| Self::isolate_typed_list_for_erased_call(self.lower_expr(&a.value)))
                .collect()
        }
    }

    fn lower_and_check_args(
        &mut self,
        callee_label: &str,
        params: &[TyKind],
        min_arity: usize,
        is_variadic: bool,
        is_extern: bool,
        args: &[ast::Argument],
        call_span: Span,
    ) -> Vec<HirExpr> {
        if is_variadic && !is_extern {
            if let Some(TyKind::List(elem_ty)) = params.last() {
                let fixed_count = params.len() - 1;
                let required_fixed = min_arity.min(fixed_count);
                if args.len() < required_fixed {
                    self.diagnostics.error(
                        call_span,
                        format!(
                            "'{}' expects at least {} argument(s), found {}",
                            callee_label,
                            required_fixed,
                            args.len()
                        ),
                    );
                }

                let mut lowered_args = Vec::with_capacity(params.len());
                for (i, arg) in args.iter().enumerate().take(fixed_count) {
                    let exp_ty = &params[i];
                    let lowered = self.lower_expr_with_expected(&arg.value, Some(exp_ty));
                    match self.coerce_expr_to(lowered.clone(), exp_ty) {
                        Some(coerced) => lowered_args.push(coerced),
                        None => {
                            self.diagnostics.error(
                                arg.span,
                                format!(
                                    "argument {} to '{}' has incompatible type: expected '{}', found '{}'",
                                    i + 1,
                                    callee_label,
                                    exp_ty,
                                    lowered.ty()
                                ),
                            );
                            lowered_args.push(lowered);
                        }
                    }
                }

                let mut trailing_exprs =
                    Vec::with_capacity(args.len().saturating_sub(fixed_count));
                for (i, arg) in args.iter().enumerate().skip(fixed_count) {
                    if **elem_ty != TyKind::Any {
                        let lowered = self.lower_expr_with_expected(&arg.value, Some(elem_ty));
                        match self.coerce_expr_to(lowered.clone(), elem_ty) {
                            Some(coerced) => trailing_exprs.push(coerced),
                            None => {
                                self.diagnostics.error(
                                    arg.span,
                                    format!(
                                        "argument {} to '{}' has incompatible type: expected '{}', found '{}'",
                                        i + 1,
                                        callee_label,
                                        elem_ty,
                                        lowered.ty()
                                    ),
                                );
                                trailing_exprs.push(lowered);
                            }
                        }
                    } else {
                        let lowered = self.lower_expr(&arg.value);
                        if lowered.ty() == TyKind::Void {
                            self.diagnostics.error(
                                arg.span,
                                format!(
                                    "argument {} to '{}' has incompatible type: expected 'any', found 'void'",
                                    i + 1,
                                    callee_label
                                ),
                            );
                            trailing_exprs.push(HirExpr::NoneLit);
                        } else {
                            trailing_exprs.push(Self::isolate_typed_list_for_erased_call(lowered));
                        }
                    }
                }

                lowered_args.push(HirExpr::ListLit {
                    elements: trailing_exprs,
                    elem_ty: (**elem_ty).clone(),
                });
                return lowered_args;
            }
        }

        let max_arity = params.len();
        if is_variadic {
            if args.len() < min_arity {
                self.diagnostics.error(
                    call_span,
                    format!(
                        "'{}' expects at least {} argument(s), found {}",
                        callee_label,
                        min_arity,
                        args.len()
                    ),
                );
            }
        } else if args.len() < min_arity || args.len() > max_arity {
            if min_arity == max_arity {
                self.diagnostics.error(
                    call_span,
                    format!(
                        "'{}' expects {} argument(s), found {}",
                        callee_label,
                        max_arity,
                        args.len()
                    ),
                );
            } else {
                self.diagnostics.error(
                    call_span,
                    format!(
                        "'{}' expects {} to {} argument(s), found {}",
                        callee_label,
                        min_arity,
                        max_arity,
                        args.len()
                    ),
                );
            }
        }

        let fixed_count = if is_variadic && !is_extern {
            params.len().saturating_sub(1)
        } else {
            params.len()
        };
        let variadic_ty = if is_variadic && !is_extern {
            params.last().map(|t| t.list_elem().unwrap_or(t).clone())
        } else {
            None
        };

        let mut lowered_args = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            let expected_ty = if i < fixed_count {
                params.get(i)
            } else {
                variadic_ty.as_ref()
            };
            let lowered = self.lower_expr_with_expected(&arg.value, expected_ty);
            if let Some(exp_ty) = expected_ty {
                match self.coerce_expr_to(lowered.clone(), exp_ty) {
                    Some(coerced) => lowered_args.push(coerced),
                    None => {
                        self.diagnostics.error(
                            arg.span,
                            format!(
                                "argument {} to '{}' has incompatible type: expected '{}', found '{}'",
                                i + 1,
                                callee_label,
                                exp_ty,
                                lowered.ty()
                            ),
                        );
                        lowered_args.push(lowered);
                    }
                }
            } else {
                lowered_args.push(lowered);
            }
        }
        lowered_args
    }

    fn lower_call(
        &mut self,
        callee: &ast::Expr,
        args: &[ast::Argument],
        call_span: Span,
    ) -> HirExpr {
        if let ast::ExprKind::MemberAccess { object, field } = &callee.node {
            if let ast::ExprKind::Ident(ref mod_name) = object.node {
                if !self.is_local_or_captured_var(mod_name) {
                    if let Some(enum_def) = self.enum_defs.get(mod_name).cloned() {
                        if !enum_def.has_payload {
                            for a in args {
                                let _ = self.lower_expr(&a.value);
                            }
                            self.diagnostics.error(
                                call_span,
                                format!(
                                    "unit enum variant '{}.{}' takes no payload arguments",
                                    mod_name, field.node
                                ),
                            );
                            return HirExpr::IntLit(0);
                        }
                        let Some(variant) = enum_def
                            .variants
                            .iter()
                            .find(|v| v.name == field.node)
                            .cloned()
                        else {
                            for a in args {
                                let _ = self.lower_expr(&a.value);
                            }
                            self.diagnostics.error(
                                field.span,
                                format!("enum '{}' has no variant '{}'", mod_name, field.node),
                            );
                            return Self::poison_expr();
                        };
                        if args.len() != variant.payload_tys.len() {
                            self.diagnostics.error(
                                call_span,
                                format!(
                                    "enum variant '{}.{}' expects {} argument(s), found {}",
                                    mod_name,
                                    field.node,
                                    variant.payload_tys.len(),
                                    args.len()
                                ),
                            );
                        }
                        let mut lowered_args = Vec::with_capacity(args.len());
                        for (idx, arg) in args.iter().enumerate() {
                            if arg.name.is_some() || arg.is_spread {
                                self.diagnostics.error(
                                    arg.span,
                                    format!(
                                        "enum variant '{}.{}' does not accept named or spread arguments",
                                        mod_name, field.node
                                    ),
                                );
                            }
                            if let Some(exp_ty) = variant.payload_tys.get(idx) {
                                let lowered =
                                    self.lower_expr_with_expected(&arg.value, Some(exp_ty));
                                match self.coerce_expr_to(lowered.clone(), exp_ty) {
                                    Some(c) => lowered_args.push(c),
                                    None => {
                                        self.diagnostics.error(
                                            arg.span,
                                            format!(
                                                "argument {} to '{}.{}' has incompatible type: expected '{}', found '{}'",
                                                idx + 1,
                                                mod_name,
                                                field.node,
                                                exp_ty,
                                                lowered.ty()
                                            ),
                                        );
                                        lowered_args.push(lowered);
                                    }
                                }
                            } else {
                                lowered_args.push(self.lower_expr(&arg.value));
                            }
                        }
                        return HirExpr::EnumConstruct {
                            enum_name: enum_def.name,
                            type_id: enum_def.type_id,
                            discriminant: variant.discriminant,
                            args: lowered_args,
                            arg_tys: variant.payload_tys,
                        };
                    }
                }
                if !self.is_local_or_captured_var(mod_name)
                    && !self.classes.contains_key(mod_name)
                    && !self.enums.contains_key(mod_name)
                {
                    if let Some(qmap) = self.qualified_module_consts.get(mod_name).cloned() {
                        if let Some(const_info) = qmap.get(&field.node) {
                            let qual_label = format!("{}.{}", mod_name, field.node);
                            let eff_ty = if self.narrowed_non_null.contains(&qual_label) {
                                const_info.ty.non_null().clone()
                            } else {
                                const_info.ty.clone()
                            };
                            if matches!(eff_ty, TyKind::Closure | TyKind::Func { .. } | TyKind::Any) {
                                let (fn_params, fn_ret) = match eff_ty {
                                    TyKind::Func { params, ret } => {
                                        (Some(params), Some(*ret))
                                    }
                                    _ => (
                                        const_info.closure_param_tys.clone(),
                                        const_info.closure_ret_ty.clone(),
                                    ),
                                };
                                let lowered_args = self.lower_closure_call_args(
                                    &qual_label,
                                    fn_params.as_deref(),
                                    args,
                                    call_span,
                                );
                                let ret_ty = fn_ret.unwrap_or(TyKind::Int64);
                                let closure_expr =
                                    self.materialize_module_const_read(&qual_label, const_info);
                                let closure_box = if matches!(
                                    closure_expr.ty(),
                                    TyKind::Closure | TyKind::Func { .. }
                                ) {
                                    closure_expr
                                } else {
                                    HirExpr::BitCast {
                                        expr: Box::new(closure_expr),
                                        ty: TyKind::Closure,
                                    }
                                };
                                self.invalidate_narrowed_for_call();
                                return HirExpr::ClosureCall {
                                    closure: Box::new(closure_box),
                                    args: lowered_args,
                                    ret_ty,
                                };
                            } else {
                                for a in args {
                                    let _ = self.lower_expr(&a.value);
                                }
                                self.diagnostics.error(
                                    call_span,
                                    format!(
                                        "cannot call variable '{}' of non-callable type '{}'",
                                        qual_label, eff_ty
                                    ),
                                );
                                return Self::poison_expr();
                            }
                        } else {
                            for a in args {
                                let _ = self.lower_expr(&a.value);
                            }
                            self.diagnostics.error(
                                field.span,
                                format!(
                                    "module '{}' has no exported constant '{}'",
                                    mod_name, field.node
                                ),
                            );
                            return Self::poison_expr();
                        }
                    }
                }
            }
            return self.lower_method_call(object, field, args, call_span);
        }

        if let ast::ExprKind::Ident(name) = &callee.node {
            // 1. Local or captured variable takes lexical precedence over builtins/globals
            if let Some((pos, cap_ty)) = self.find_capture(name) {
                if matches!(cap_ty, TyKind::Closure | TyKind::Func { .. } | TyKind::Any) {
                    let (opt_param_tys, opt_ret_ty) = match cap_ty {
                        TyKind::Func { ref params, ref ret } => {
                            (Some(params.clone()), Some((**ret).clone()))
                        }
                        _ => self
                            .lookup_outer_var_info(name)
                            .map(|info| (info.closure_param_tys, info.closure_ret_ty))
                            .unwrap_or((None, None)),
                    };
                    let lowered_args = self.lower_closure_call_args(
                        name,
                        opt_param_tys.as_deref(),
                        args,
                        call_span,
                    );
                    let ret_ty = opt_ret_ty.unwrap_or(TyKind::Int64);
                    self.invalidate_narrowed_for_call();
                    return HirExpr::ClosureCall {
                        closure: Box::new(HirExpr::CaptureGet {
                            idx: pos,
                            ty: TyKind::Closure,
                        }),
                        args: lowered_args,
                        ret_ty,
                    };
                } else {
                    for a in args {
                        let _ = self.lower_expr(&a.value);
                    }
                    self.diagnostics.error(
                        call_span,
                        format!("cannot call variable '{}' of non-callable type '{}'", name, cap_ty),
                    );
                    return Self::poison_expr();
                }
            }
            if let Some(var_ty) = self.lookup_var(name) {
                if matches!(var_ty, TyKind::Closure | TyKind::Func { .. } | TyKind::Any) {
                    let (opt_param_tys, opt_ret_ty) = match var_ty {
                        TyKind::Func { ref params, ref ret } => {
                            (Some(params.clone()), Some((**ret).clone()))
                        }
                        _ => self
                            .lookup_declared_var(name)
                            .map(|info| (info.closure_param_tys, info.closure_ret_ty))
                            .unwrap_or((None, None)),
                    };
                    let lowered_args = self.lower_closure_call_args(
                        name,
                        opt_param_tys.as_deref(),
                        args,
                        call_span,
                    );
                    let ret_ty = opt_ret_ty.unwrap_or(TyKind::Int64);
                    self.invalidate_narrowed_for_call();
                    return HirExpr::ClosureCall {
                        closure: Box::new(HirExpr::Var {
                            name: name.clone(),
                            ty: TyKind::Closure,
                        }),
                        args: lowered_args,
                        ret_ty,
                    };
                } else {
                    for a in args {
                        let _ = self.lower_expr(&a.value);
                    }
                    self.diagnostics.error(
                        call_span,
                        format!("cannot call variable '{}' of non-callable type '{}'", name, var_ty),
                    );
                    return Self::poison_expr();
                }
            }
            if let Some(const_info) = self.lookup_visible_module_const(name).cloned() {
                let eff_ty = if self.narrowed_non_null.contains(name) {
                    const_info.ty.non_null().clone()
                } else {
                    const_info.ty.clone()
                };
                if matches!(eff_ty, TyKind::Closure | TyKind::Func { .. } | TyKind::Any) {
                    let (opt_param_tys, opt_ret_ty) = match eff_ty {
                        TyKind::Func { ref params, ref ret } => {
                            (Some(params.clone()), Some((**ret).clone()))
                        }
                        _ => self
                            .module_const_closure_sigs
                            .get(name)
                            .cloned()
                            .unwrap_or_else(|| {
                                (
                                    const_info.closure_param_tys.clone(),
                                    const_info.closure_ret_ty.clone(),
                                )
                            }),
                    };
                    let lowered_args = self.lower_closure_call_args(
                        name,
                        opt_param_tys.as_deref(),
                        args,
                        call_span,
                    );
                    let ret_ty = opt_ret_ty.unwrap_or(TyKind::Int64);
                    let closure_expr = self.materialize_module_const_read(name, &const_info);
                    let closure_box = if matches!(
                        closure_expr.ty(),
                        TyKind::Closure | TyKind::Func { .. }
                    ) {
                        closure_expr
                    } else {
                        HirExpr::BitCast {
                            expr: Box::new(closure_expr),
                            ty: TyKind::Closure,
                        }
                    };
                    self.invalidate_narrowed_for_call();
                    return HirExpr::ClosureCall {
                        closure: Box::new(closure_box),
                        args: lowered_args,
                        ret_ty,
                    };
                } else {
                    for a in args {
                        let _ = self.lower_expr(&a.value);
                    }
                    self.diagnostics.error(
                        call_span,
                        format!(
                            "cannot call variable '{}' of non-callable type '{}'",
                            name, eff_ty
                        ),
                    );
                    return Self::poison_expr();
                }
            }

            // 2. Core language builtins
            match name.as_str() {
                "print" => {
                    let mut lowered_args = Vec::with_capacity(args.len());
                    for a in args {
                        let lowered = self.lower_expr(&a.value);
                        if lowered.ty() == TyKind::Void {
                            self.diagnostics.error(
                                a.span,
                                "cannot pass void expression to 'print'".to_string(),
                            );
                        }
                        lowered_args.push(lowered);
                    }
                    if lowered_args.len() == 1 {
                        let arg = lowered_args.into_iter().next().unwrap();
                        let arg_ty = arg.ty();
                        return HirExpr::PrintCall {
                            arg: Box::new(arg),
                            arg_ty,
                        };
                    } else {
                        return HirExpr::Call {
                            func: "__print_multi".to_string(),
                            args: lowered_args,
                            ty: TyKind::Void,
                        };
                    }
                }
                "str" => {
                    if args.len() != 1 {
                        for a in args {
                            let _ = self.lower_expr(&a.value);
                        }
                        self.diagnostics.error(
                            call_span,
                            format!("'str' expects 1 argument, found {}", args.len()),
                        );
                        return HirExpr::StringLit(String::new());
                    }
                    let arg = self.lower_expr(&args[0].value);
                    let arg_ty = arg.ty();
                    if arg_ty == TyKind::Void {
                        self.diagnostics.error(
                            args[0].span,
                            "cannot convert void expression to 'str'".to_string(),
                        );
                    }
                    if arg_ty == TyKind::Bool {
                        return HirExpr::StrFromBoolCall { arg: Box::new(arg) };
                    }
                    return HirExpr::StrCall {
                        arg: Box::new(arg),
                        arg_ty,
                    };
                }
                "len" => {
                    if args.len() != 1 {
                        for a in args {
                            let _ = self.lower_expr(&a.value);
                        }
                        self.diagnostics.error(
                            call_span,
                            format!("'len' expects 1 argument, found {}", args.len()),
                        );
                        return HirExpr::IntLit(0);
                    }
                    let arg = self.lower_expr(&args[0].value);
                    let arg_ty = arg.ty();
                    if !matches!(
                        arg_ty,
                        TyKind::String
                            | TyKind::List(_)
                            | TyKind::Tuple
                            | TyKind::Dict
                            | TyKind::Vector
                            | TyKind::Tensor
                            | TyKind::Any
                            | TyKind::PyObject
                    ) {
                        self.diagnostics.error(
                            args[0].span,
                            format!("'len' expects a string or container, found '{}'", arg_ty),
                        );
                    }
                    return HirExpr::LenCall {
                        arg: Box::new(arg),
                        arg_ty,
                    };
                }
                "range" => {
                    if args.is_empty() || args.len() > 3 {
                        for a in args {
                            let _ = self.lower_expr(&a.value);
                        }
                        self.diagnostics.error(
                            call_span,
                            format!("'range' expects 1 to 3 arguments, found {}", args.len()),
                        );
                        return HirExpr::RangeCall {
                            start: Box::new(HirExpr::IntLit(0)),
                            stop: Box::new(HirExpr::IntLit(0)),
                            step: Box::new(HirExpr::IntLit(1)),
                        };
                    }
                    let mut lowered_args = Vec::with_capacity(args.len());
                    for a in args {
                        let lowered = self.lower_expr(&a.value);
                        if !lowered.ty().is_numeric() && lowered.ty() != TyKind::Any {
                            self.diagnostics.error(
                                a.span,
                                format!(
                                    "'range' argument must be numeric, found '{}'",
                                    lowered.ty()
                                ),
                            );
                        }
                        lowered_args.push(lowered);
                    }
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
                    if args.len() != 1 {
                        for a in args {
                            let _ = self.lower_expr(&a.value);
                        }
                        self.diagnostics.error(
                            call_span,
                            format!("'type' expects 1 argument, found {}", args.len()),
                        );
                        return HirExpr::StringLit(String::new());
                    }
                    let arg = self.lower_expr(&args[0].value);
                    let arg_ty = arg.ty();
                    if arg_ty == TyKind::Void {
                        self.diagnostics.error(
                            args[0].span,
                            "cannot inspect type of void expression".to_string(),
                        );
                    }
                    return HirExpr::TypeOfCall {
                        arg: Box::new(arg),
                        arg_ty,
                    };
                }
                "int" => {
                    if args.len() != 1 {
                        for a in args {
                            let _ = self.lower_expr(&a.value);
                        }
                        self.diagnostics.error(
                            call_span,
                            format!("'int' expects 1 argument, found {}", args.len()),
                        );
                        return HirExpr::IntLit(0);
                    }
                    let arg = self.lower_expr(&args[0].value);
                    let arg_ty = arg.ty();
                    if !matches!(
                        arg_ty,
                        TyKind::Int64
                            | TyKind::Float64
                            | TyKind::Bool
                            | TyKind::String
                            | TyKind::Any
                    ) {
                        self.diagnostics.error(
                            args[0].span,
                            format!("cannot convert '{}' to 'int'", arg_ty),
                        );
                    }
                    return HirExpr::IntCastCall {
                        arg: Box::new(arg),
                        arg_ty,
                    };
                }
                "float" => {
                    if args.len() != 1 {
                        for a in args {
                            let _ = self.lower_expr(&a.value);
                        }
                        self.diagnostics.error(
                            call_span,
                            format!("'float' expects 1 argument, found {}", args.len()),
                        );
                        return HirExpr::FloatLit(0.0);
                    }
                    let arg = self.lower_expr(&args[0].value);
                    let arg_ty = arg.ty();
                    if !matches!(
                        arg_ty,
                        TyKind::Int64
                            | TyKind::Float64
                            | TyKind::Bool
                            | TyKind::String
                            | TyKind::Any
                    ) {
                        self.diagnostics.error(
                            args[0].span,
                            format!("cannot convert '{}' to 'float'", arg_ty),
                        );
                    }
                    return HirExpr::FloatCastCall {
                        arg: Box::new(arg),
                        arg_ty,
                    };
                }
                "append" => {
                    if args.len() != 2 {
                        for a in args {
                            let _ = self.lower_expr(&a.value);
                        }
                        self.diagnostics.error(
                            call_span,
                            format!("'append' expects 2 arguments, found {}", args.len()),
                        );
                        return HirExpr::NoneLit;
                    }
                    let list = self.lower_expr(&args[0].value);
                    if let Some(const_name) = self.find_const_container_root(&list) {
                        self.diagnostics.error(
                            call_span,
                            format!(
                                "cannot mutate const variable '{}' via 'append'",
                                const_name
                            ),
                        );
                    }
                    let list_ty = list.ty();
                    if !matches!(list_ty, TyKind::List(_) | TyKind::Any) {
                        self.diagnostics.error(
                            args[0].span,
                            format!(
                                "first argument to 'append' must be a list, found '{}'",
                                list_ty
                            ),
                        );
                    }
                    let item = if let TyKind::List(ref elem_ty) = list_ty {
                        let raw_item = self.lower_expr_with_expected(&args[1].value, Some(elem_ty));
                        if **elem_ty != TyKind::Any {
                            match self.coerce_expr_to(raw_item.clone(), elem_ty) {
                                Some(coerced) => coerced,
                                None => {
                                    self.diagnostics.error(
                                        args[1].span,
                                        format!(
                                            "cannot append '{}' to '{}'",
                                            raw_item.ty(),
                                            list_ty
                                        ),
                                    );
                                    raw_item
                                }
                            }
                        } else {
                            raw_item
                        }
                    } else {
                        self.lower_expr(&args[1].value)
                    };
                    let item_ty = item.ty();
                    return HirExpr::AppendCall {
                        list: Box::new(list),
                        item: Box::new(item),
                        item_ty,
                    };
                }
                "run_task" => {
                    if args.len() != 1 {
                        for a in args {
                            let _ = self.lower_expr(&a.value);
                        }
                        self.diagnostics.error(
                            call_span,
                            format!("'run_task' expects 1 argument, found {}", args.len()),
                        );
                        return HirExpr::NoneLit;
                    }
                    let task = self.lower_expr(&args[0].value);
                    if !matches!(task.ty(), TyKind::Task | TyKind::Any) {
                        self.diagnostics.error(
                            args[0].span,
                            format!("'run_task' expects a task, found '{}'", task.ty()),
                        );
                    }
                    let ret_ty = self.await_inner_ty(&task);
                    self.invalidate_narrowed_for_call();
                    return HirExpr::RunTask {
                        task: Box::new(task),
                        ret_ty,
                    };
                }
                _ => {}
            }

            // 3. User-defined / imported / extern functions (take priority over stdlib intrinsics)
            if let Some(sig) = self.functions.get(name).cloned() {
                let is_extern = self.extern_names.contains(name);
                let lowered_args = self.lower_and_check_args(
                    name,
                    &sig.params,
                    sig.min_arity,
                    sig.is_variadic,
                    is_extern,
                    args,
                    call_span,
                );
                if is_extern {
                    let mut arg_types = sig.params.clone();
                    if sig.is_variadic && lowered_args.len() > arg_types.len() {
                        for extra in lowered_args.iter().skip(arg_types.len()) {
                            arg_types.push(extra.ty());
                        }
                    }
                    self.invalidate_narrowed_for_call();
                    return HirExpr::RuntimeIntrinsic {
                        func: name.clone(),
                        args: lowered_args,
                        arg_types,
                        ret_ty: sig.return_ty,
                    };
                }
                let call_ty = if sig.is_async {
                    TyKind::Task
                } else {
                    sig.return_ty
                };
                self.invalidate_narrowed_for_call();
                return HirExpr::Call {
                    func: name.clone(),
                    args: lowered_args,
                    ty: call_ty,
                };
            }

            // 4. Table-driven stdlib intrinsics
            let prev_diags = self.diagnostics.diagnostics.len();
            if let Some(intr) = self.lower_stdlib_intrinsic(name, args, call_span) {
                if self.diagnostics.diagnostics.len() > prev_diags
                    && matches!(intr, HirExpr::NoneLit)
                {
                    return Self::poison_expr();
                }
                return intr;
            }
            if is_stdlib_intrinsic(name) {
                return Self::poison_expr();
            }

            // 5. Constructor call sugar: `ClassName(args)`
            if self.classes.contains_key(name) {
                return self.lower_constructor_call(name, args, call_span);
            }

            // 6. Python bridge feature hint or unknown function diagnostic
            for a in args {
                let _ = self.lower_expr(&a.value);
            }
            if name.starts_with("py_") && !cfg!(feature = "python") {
                self.diagnostics.error(
                    call_span,
                    format!(
                        "unknown function '{}'; rebuild with --features python to enable the Python bridge",
                        name
                    ),
                );
                return Self::poison_expr();
            }

            if let Some(ref cls_name) = self.current_class {
                if self.is_local_or_captured_var("self") {
                    if let Some(info) = self.classes.get(cls_name) {
                        if info.methods.contains_key(name) {
                            self.diagnostics.error(
                                callee.span,
                                format!(
                                    "unknown function '{}' (did you mean 'self.{}(...)'?)",
                                    name, name
                                ),
                            );
                            return Self::poison_expr();
                        }
                    }
                }
            }

            self.diagnostics
                .error(callee.span, format!("unknown function '{}'", name));
            HirExpr::Call {
                func: name.clone(),
                args: Vec::new(),
                ty: TyKind::Any,
            }
        } else {
            let callee_expr = self.lower_expr(callee);
            let callee_ty = callee_expr.ty();
            if matches!(callee_ty, TyKind::Closure | TyKind::Func { .. } | TyKind::Any) {
                let (opt_param_tys, opt_ret_ty) = self.infer_expr_closure_sig(&callee_expr);
                let lowered_args = self.lower_closure_call_args(
                    "closure",
                    opt_param_tys.as_deref(),
                    args,
                    call_span,
                );
                let ret_ty = opt_ret_ty.unwrap_or(TyKind::Int64);
                self.invalidate_narrowed_for_call();
                HirExpr::ClosureCall {
                    closure: Box::new(callee_expr),
                    args: lowered_args,
                    ret_ty,
                }
            } else {
                for a in args {
                    let _ = self.lower_expr(&a.value);
                }
                self.diagnostics.error(
                    call_span,
                    format!("cannot call value of non-callable type '{}'", callee_ty),
                );
                Self::poison_expr()
            }
        }
    }

    fn lower_method_call(
        &mut self,
        object: &ast::Expr,
        method_ident: &ast::Spanned<String>,
        args: &[ast::Argument],
        call_span: Span,
    ) -> HirExpr {
        let method = method_ident.node.as_str();

        // Check for contextual `super.method(args)` / `super._init(args)` non-virtual base call
        if let ast::ExprKind::Ident(name) = &object.node {
            if name == "super" && !self.is_local_or_captured_var("super") {
                return self.lower_super_method_call(method_ident, args, call_span);
            }
        }

        // Check for static method call: ClassName.method(args)
        if let ast::ExprKind::Ident(name) = &object.node {
            if !self.is_local_or_captured_var(name) {
                if let Some(info) = self.classes.get(name).cloned() {
                    if info.static_methods.contains_key(method) {
                        if info.private_methods.contains(&method.to_string())
                            && self.current_class.as_deref() != Some(name.as_str())
                        {
                            self.diagnostics.error(
                                call_span,
                                format!(
                                    "cannot call private method '{}' of class '{}'",
                                    method, name
                                ),
                            );
                        }
                        let mangled = format!("{}_{}", name, method);
                        if let Some(sig) = self.functions.get(&mangled).cloned() {
                            let label = format!("{}.{}", name, method);
                            let lowered_args = self.lower_and_check_args(
                                &label,
                                &sig.params,
                                sig.min_arity,
                                sig.is_variadic,
                                false,
                                args,
                                call_span,
                            );
                            let call_ty = if sig.is_async {
                                TyKind::Task
                            } else {
                                sig.return_ty
                            };
                            self.invalidate_narrowed_for_call();
                            return HirExpr::StaticCall {
                                method_name: mangled,
                                args: lowered_args,
                                ty: call_ty,
                            };
                        }
                    } else if info.methods.contains_key(method) {
                        for a in args {
                            let _ = self.lower_expr(&a.value);
                        }
                        self.diagnostics.error(
                            call_span,
                            format!(
                                "method '{}' of '{}' is an instance method, not '@static'",
                                method, name
                            ),
                        );
                        return Self::poison_expr();
                    } else {
                        for a in args {
                            let _ = self.lower_expr(&a.value);
                        }
                        self.diagnostics.error(
                            method_ident.span,
                            format!("class '{}' has no static method '{}'", name, method),
                        );
                        return Self::poison_expr();
                    }
                }
            }
        }

        let obj = self.lower_expr(object);
        let obj_ty = obj.ty();

        if matches!(obj_ty, TyKind::Nullable(_)) {
            for a in args {
                let _ = self.lower_expr(&a.value);
            }
            let msg = self.format_nullable_member_access_error(&obj, method, &obj_ty);
            self.diagnostics.error(call_span, msg);
            return Self::poison_expr();
        }

        if obj_ty == TyKind::String {
            match method {
                "byte_len" => {
                    if !args.is_empty() {
                        for a in args {
                            let _ = self.lower_expr(&a.value);
                        }
                        self.diagnostics.error(
                            call_span,
                            format!("'str.byte_len' expects 0 argument(s), found {}", args.len()),
                        );
                        return Self::poison_expr();
                    }
                    return HirExpr::RuntimeIntrinsic {
                        func: "talqor_str_byte_len".to_string(),
                        args: vec![obj],
                        arg_types: vec![TyKind::String],
                        ret_ty: TyKind::Int64,
                    };
                }
                "byte_at" => {
                    let diag_before = self.diagnostics.diagnostics.len();
                    let lowered_args = self.lower_and_check_args(
                        "str.byte_at",
                        &[TyKind::Int64],
                        1,
                        false,
                        false,
                        args,
                        call_span,
                    );
                    if self.diagnostics.diagnostics.len() > diag_before || lowered_args.len() != 1 {
                        return Self::poison_expr();
                    }
                    let idx_expr = lowered_args.into_iter().next().unwrap();
                    return HirExpr::RuntimeIntrinsic {
                        func: "talqor_str_byte_at".to_string(),
                        args: vec![obj, idx_expr],
                        arg_types: vec![TyKind::String, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    };
                }
                "byte_slice" => {
                    let diag_before = self.diagnostics.diagnostics.len();
                    let lowered_args = self.lower_and_check_args(
                        "str.byte_slice",
                        &[TyKind::Int64, TyKind::Int64],
                        2,
                        false,
                        false,
                        args,
                        call_span,
                    );
                    if self.diagnostics.diagnostics.len() > diag_before || lowered_args.len() != 2 {
                        return Self::poison_expr();
                    }
                    let mut it = lowered_args.into_iter();
                    let start_expr = it.next().unwrap();
                    let end_expr = it.next().unwrap();
                    return HirExpr::RuntimeIntrinsic {
                        func: "talqor_str_byte_slice_checked".to_string(),
                        args: vec![obj, start_expr, end_expr],
                        arg_types: vec![TyKind::String, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::String,
                    };
                }
                _ => {}
            }
        }

        if let Some(class_name) = Self::object_class_name(&obj).map(|s| s.to_string()) {
            if let Some(info) = self.classes.get(&class_name).cloned() {
                if !info.methods.contains_key(method) {
                    if let Some((field_name, field_ty, field_idx)) = info
                        .fields
                        .iter()
                        .find(|(n, _, _)| n == method)
                        .cloned()
                    {
                        if info.private_fields.contains(&field_name)
                            && self.current_class.as_deref() != Some(class_name.as_str())
                        {
                            for a in args {
                                let _ = self.lower_expr(&a.value);
                            }
                            self.diagnostics.error(
                                method_ident.span,
                                format!(
                                    "cannot access private field '{}' of class '{}'",
                                    method, class_name
                                ),
                            );
                            return Self::poison_expr();
                        }
                        if matches!(
                            field_ty,
                            TyKind::Nullable(ref inner)
                                if matches!(
                                    inner.as_ref(),
                                    TyKind::Closure | TyKind::Func { .. } | TyKind::Any
                                )
                        ) {
                            for a in args {
                                let _ = self.lower_expr(&a.value);
                            }
                            self.diagnostics.error(
                                call_span,
                                format!(
                                    "cannot call nullable field '{}' of type '{}' without checking for none",
                                    method, field_ty
                                ),
                            );
                            return Self::poison_expr();
                        }
                        if matches!(
                            field_ty,
                            TyKind::Func { .. } | TyKind::Closure | TyKind::Any
                        ) {
                            let (opt_param_tys, opt_ret_ty) = match &field_ty {
                                TyKind::Func { params, ret } => {
                                    (Some(params.as_slice()), Some((**ret).clone()))
                                }
                                _ => (None, None),
                            };
                            let label = format!("{}.{}", class_name, method);
                            let lowered_args = self.lower_closure_call_args(
                                &label,
                                opt_param_tys,
                                args,
                                call_span,
                            );
                            let ret_ty = opt_ret_ty.unwrap_or(TyKind::Int64);
                            let field_get = HirExpr::FieldGet {
                                object: Box::new(obj),
                                field_idx,
                                field_ty: field_ty.clone(),
                            };
                            let closure_expr = if matches!(
                                field_ty,
                                TyKind::Closure | TyKind::Func { .. }
                            ) {
                                field_get
                            } else {
                                HirExpr::BitCast {
                                    expr: Box::new(field_get),
                                    ty: TyKind::Closure,
                                }
                            };
                            self.invalidate_narrowed_for_call();
                            return HirExpr::ClosureCall {
                                closure: Box::new(closure_expr),
                                args: lowered_args,
                                ret_ty,
                            };
                        }
                    }
                    for a in args {
                        let _ = self.lower_expr(&a.value);
                    }
                    if info.static_methods.contains_key(method) {
                        self.diagnostics.error(
                            call_span,
                            format!(
                                "method '{}' of '{}' is '@static'; call it as '{}.{}()'",
                                method, class_name, class_name, method
                            ),
                        );
                    } else {
                        self.diagnostics.error(
                            method_ident.span,
                            format!("type '{}' has no method '{}'", class_name, method),
                        );
                    }
                    return Self::poison_expr();
                }

                let method_decl_cls = info
                    .method_declaring_class
                    .get(method)
                    .map(|s| s.as_str())
                    .unwrap_or(class_name.as_str());
                if info.private_methods.contains(&method.to_string())
                    && self.current_class.as_deref() != Some(method_decl_cls)
                {
                    self.diagnostics.error(
                        call_span,
                        format!(
                            "cannot call private method '{}' of class '{}'",
                            method, method_decl_cls
                        ),
                    );
                }

                if info.is_structure && self.is_mutating_struct_method(&class_name, method) {
                    self.check_value_struct_receiver_mutable(
                        &obj,
                        ValueStructMutation::MethodCall(method),
                        call_span,
                    );
                }

                let mangled = info
                    .method_targets
                    .get(method)
                    .cloned()
                    .unwrap_or_else(|| format!("{}_{}", class_name, method));
                if let Some(sig) = self.functions.get(&mangled).cloned() {
                    let method_params = if sig.params.is_empty() {
                        &[][..]
                    } else {
                        &sig.params[1..]
                    };
                    let method_min_arity = sig.min_arity.saturating_sub(1);
                    let label = format!("{}.{}", class_name, method);
                    let lowered_args = self.lower_and_check_args(
                        &label,
                        method_params,
                        method_min_arity,
                        sig.is_variadic,
                        false,
                        args,
                        call_span,
                    );
                    let call_ty = if sig.is_async {
                        TyKind::Task
                    } else {
                        sig.return_ty
                    };
                    self.invalidate_narrowed_for_call();
                    if !info.is_structure
                        && !info.private_methods.iter().any(|pm| pm == method)
                    {
                        if let Some(slot) = info
                            .vtable_slots
                            .iter()
                            .find(|s| s.method_name == method)
                        {
                            return HirExpr::VirtualMethodCall {
                                object: Box::new(obj),
                                base_class: class_name,
                                vtable_slot: slot.slot_idx,
                                static_target: mangled,
                                args: lowered_args,
                                ty: call_ty,
                            };
                        }
                    }
                    return HirExpr::MethodCall {
                        object: Box::new(obj),
                        method_name: mangled,
                        args: lowered_args,
                        ty: call_ty,
                    };
                }
            }
        }

        let lowered_args: Vec<HirExpr> = args.iter().map(|a| self.lower_expr(&a.value)).collect();
        if matches!(obj_ty, TyKind::Any | TyKind::Object | TyKind::PyObject) {
            let mangled = format!("unknown_{}", method);
            self.invalidate_narrowed_for_call();
            HirExpr::MethodCall {
                object: Box::new(obj),
                method_name: mangled,
                args: lowered_args,
                ty: TyKind::Any,
            }
        } else {
            self.diagnostics.error(
                method_ident.span,
                format!("type '{}' has no method '{}'", obj_ty, method),
            );
            Self::poison_expr()
        }
    }

    fn lower_super_method_call(
        &mut self,
        method_ident: &ast::Spanned<String>,
        args: &[ast::Argument],
        call_span: Span,
    ) -> HirExpr {
        let method = method_ident.node.as_str();
        let Some(cur_cls) = self.current_class.clone() else {
            for a in args {
                let _ = self.lower_expr(&a.value);
            }
            self.diagnostics.error(
                call_span,
                "cannot use 'super' outside an instance method or '_init' of a derived class"
                    .to_string(),
            );
            return Self::poison_expr();
        };
        if !self.is_local_or_captured_var("self") {
            for a in args {
                let _ = self.lower_expr(&a.value);
            }
            self.diagnostics.error(
                call_span,
                format!(
                    "cannot use 'super' inside static method of class '{}'",
                    cur_cls
                ),
            );
            return Self::poison_expr();
        }
        let base_opt = self
            .classes
            .get(&cur_cls)
            .and_then(|ci| ci.super_class.clone());
        let Some(base_name) = base_opt else {
            for a in args {
                let _ = self.lower_expr(&a.value);
            }
            self.diagnostics.error(
                call_span,
                format!("class '{}' has no base class for 'super'", cur_cls),
            );
            return Self::poison_expr();
        };

        let self_expr = if let Some((pos, ty)) = self.find_capture("self") {
            HirExpr::CaptureGet { idx: pos, ty }
        } else {
            HirExpr::SelfExpr(Some(cur_cls.clone()))
        };

        if method == "_init" {
            if self.in_init_of_class.as_deref() != Some(cur_cls.as_str()) {
                for a in args {
                    let _ = self.lower_expr(&a.value);
                }
                self.diagnostics.error(
                    call_span,
                    "'super._init(...)' can only be called inside '_init'".to_string(),
                );
                return Self::poison_expr();
            }
            // Find nearest ancestor defining `_init`.
            let mut target_ancestor = None;
            let mut walk = Some(base_name.clone());
            let mut visited = HashSet::new();
            while let Some(anc) = walk {
                if !visited.insert(anc.clone()) {
                    break;
                }
                if let Some(anc_info) = self.classes.get(&anc) {
                    if anc_info.has_init {
                        target_ancestor = Some(anc);
                        break;
                    }
                    walk = anc_info.super_class.clone();
                } else {
                    break;
                }
            }
            let Some(anc_name) = target_ancestor else {
                for a in args {
                    let _ = self.lower_expr(&a.value);
                }
                self.diagnostics.error(
                    method_ident.span,
                    format!("base class '{}' has no '_init' constructor", base_name),
                );
                return Self::poison_expr();
            };
            let mangled = format!("{}__init", anc_name);
            if let Some(sig) = self.functions.get(&mangled).cloned() {
                let init_params = if sig.params.is_empty() {
                    &[][..]
                } else {
                    &sig.params[1..]
                };
                let init_min_arity = sig.min_arity.saturating_sub(1);
                let label = format!("{}._init", anc_name);
                let lowered_args = self.lower_and_check_args(
                    &label,
                    init_params,
                    init_min_arity,
                    sig.is_variadic,
                    false,
                    args,
                    call_span,
                );
                self.invalidate_narrowed_for_call();
                return HirExpr::MethodCall {
                    object: Box::new(self_expr),
                    method_name: mangled,
                    args: lowered_args,
                    ty: TyKind::Void,
                };
            }
            return Self::poison_expr();
        }

        let Some(base_info) = self.classes.get(&base_name).cloned() else {
            for a in args {
                let _ = self.lower_expr(&a.value);
            }
            self.diagnostics.error(
                call_span,
                format!("unknown base class '{}' for 'super'", base_name),
            );
            return Self::poison_expr();
        };
        let Some(target_mangled) = base_info.method_targets.get(method).cloned() else {
            for a in args {
                let _ = self.lower_expr(&a.value);
            }
            self.diagnostics.error(
                method_ident.span,
                format!(
                    "base class '{}' has no instance method '{}'",
                    base_name, method
                ),
            );
            return Self::poison_expr();
        };
        let decl_cls = base_info
            .method_declaring_class
            .get(method)
            .map(|s| s.as_str())
            .unwrap_or(base_name.as_str());
        if base_info.private_methods.contains(&method.to_string())
            && self.current_class.as_deref() != Some(decl_cls)
        {
            self.diagnostics.error(
                call_span,
                format!(
                    "cannot call private method '{}' of class '{}' via 'super'",
                    method, decl_cls
                ),
            );
        }
        if let Some(sig) = self.functions.get(&target_mangled).cloned() {
            let method_params = if sig.params.is_empty() {
                &[][..]
            } else {
                &sig.params[1..]
            };
            let method_min_arity = sig.min_arity.saturating_sub(1);
            let label = format!("super.{}", method);
            let lowered_args = self.lower_and_check_args(
                &label,
                method_params,
                method_min_arity,
                sig.is_variadic,
                false,
                args,
                call_span,
            );
            let call_ty = if sig.is_async {
                TyKind::Task
            } else {
                sig.return_ty
            };
            self.invalidate_narrowed_for_call();
            return HirExpr::MethodCall {
                object: Box::new(self_expr),
                method_name: target_mangled,
                args: lowered_args,
                ty: call_ty,
            };
        }
        Self::poison_expr()
    }

    fn lower_member_access(
        &mut self,
        object: &ast::Expr,
        field: &ast::Spanned<String>,
        expr_span: Span,
    ) -> HirExpr {
        if let ast::ExprKind::Ident(name) = &object.node {
            if name == "super" && !self.is_local_or_captured_var("super") {
                self.diagnostics.error(
                    expr_span,
                    format!(
                        "cannot access field 'super.{}'; use 'self.{}' for inherited fields or 'super.method(...)' for base methods",
                        field.node, field.node
                    ),
                );
                return Self::poison_expr();
            }
            if !self.is_local_or_captured_var(name) {
                if let Some(enum_def) = self.enum_defs.get(name).cloned() {
                    if let Some(variant) = enum_def.variants.iter().find(|v| v.name == field.node) {
                        if !enum_def.has_payload {
                            return HirExpr::IntLit(variant.discriminant);
                        }
                        if variant.payload_tys.is_empty() {
                            return HirExpr::EnumConstruct {
                                enum_name: enum_def.name,
                                type_id: enum_def.type_id,
                                discriminant: variant.discriminant,
                                args: Vec::new(),
                                arg_tys: Vec::new(),
                            };
                        } else {
                            self.diagnostics.error(
                                expr_span,
                                format!(
                                    "enum variant '{}.{}' requires {} payload argument(s)",
                                    name,
                                    field.node,
                                    variant.payload_tys.len()
                                ),
                            );
                            return Self::poison_expr();
                        }
                    } else {
                        self.diagnostics.error(
                            field.span,
                            format!("enum '{}' has no variant '{}'", name, field.node),
                        );
                        return if enum_def.has_payload {
                            Self::poison_expr()
                        } else {
                            HirExpr::IntLit(0)
                        };
                    }
                }
                if let Some(variants) = self.enums.get(name) {
                    if let Some(&disc) = variants.get(&field.node) {
                        return HirExpr::IntLit(disc);
                    } else {
                        self.diagnostics.error(
                            field.span,
                            format!("enum '{}' has no variant '{}'", name, field.node),
                        );
                        return HirExpr::IntLit(0);
                    }
                }

                if let Some(info) = self.classes.get(name).cloned() {
                    if info.static_methods.contains_key(&field.node) {
                        if info.private_methods.contains(&field.node)
                            && self.current_class.as_deref() != Some(name.as_str())
                        {
                            self.diagnostics.error(
                                field.span,
                                format!(
                                    "cannot access private method '{}' of class '{}'",
                                    field.node, name
                                ),
                            );
                        }
                        let mangled = format!("{}_{}", name, field.node);
                        return HirExpr::Var {
                            name: mangled,
                            ty: TyKind::Closure,
                        };
                    } else {
                        self.diagnostics.error(
                            field.span,
                            format!("class '{}' has no static member '{}'", name, field.node),
                        );
                        return Self::poison_expr();
                    }
                }

                if let Some(qmap) = self.qualified_module_consts.get(name).cloned() {
                    if let Some(const_info) = qmap.get(&field.node) {
                        let qual_name = format!("{}.{}", name, field.node);
                        return self.materialize_module_const_read(&qual_name, const_info);
                    } else {
                        self.diagnostics.error(
                            field.span,
                            format!(
                                "module '{}' has no exported constant '{}'",
                                name, field.node
                            ),
                        );
                        return Self::poison_expr();
                    }
                }
            }
        }

        let obj = self.lower_expr(object);
        if let Some((field_idx, field_ty)) = self.resolve_field(&obj, field, expr_span) {
            HirExpr::FieldGet {
                object: Box::new(obj),
                field_idx,
                field_ty,
            }
        } else {
            Self::poison_expr()
        }
    }

    fn lower_new(
        &mut self,
        type_ref: &ast::TypeRef,
        args: &[ast::Argument],
        expr_span: Span,
    ) -> HirExpr {
        if type_ref.segments.len() != 1 || type_ref.nullable || !type_ref.type_args.is_empty() {
            for a in args {
                let _ = self.lower_expr(&a.value);
            }
            let display = type_ref
                .segments
                .iter()
                .map(|s| s.node.as_str())
                .collect::<Vec<_>>()
                .join(".");
            self.diagnostics.error(
                type_ref.span,
                format!("cannot instantiate type '{}' with 'new'", display),
            );
            return Self::poison_expr();
        }
        let name = type_ref.segments[0].node.as_str();
        if !self.classes.contains_key(name) {
            for a in args {
                let _ = self.lower_expr(&a.value);
            }
            self.diagnostics
                .error(type_ref.span, format!("unknown class or struct '{}'", name));
            return Self::poison_expr();
        }
        self.lower_constructor_call(name, args, expr_span)
    }

    fn lower_constructor_call(
        &mut self,
        name: &str,
        args: &[ast::Argument],
        call_span: Span,
    ) -> HirExpr {
        let Some(info) = self.classes.get(name).cloned() else {
            for a in args {
                let _ = self.lower_expr(&a.value);
            }
            self.diagnostics
                .error(call_span, format!("unknown class or struct '{}'", name));
            return Self::poison_expr();
        };

        let lowered_args = if info.has_init {
            let init_mangled = format!("{}__init", name);
            if let Some(sig) = self.functions.get(&init_mangled).cloned() {
                let init_params = if sig.params.is_empty() {
                    &[][..]
                } else {
                    &sig.params[1..]
                };
                let init_min_arity = sig.min_arity.saturating_sub(1);
                self.lower_and_check_args(
                    name,
                    init_params,
                    init_min_arity,
                    sig.is_variadic,
                    false,
                    args,
                    call_span,
                )
            } else {
                args.iter().map(|a| self.lower_expr(&a.value)).collect()
            }
        } else {
            let field_tys: Vec<TyKind> = info.fields.iter().map(|(_, t, _)| t.clone()).collect();
            if args.is_empty() {
                Vec::new()
            } else {
                let trailing_have_defaults =
                    (args.len()..info.fields.len()).all(|idx| Self::class_field_has_default(&info, idx));
                if args.len() > field_tys.len()
                    || (args.len() < field_tys.len() && !trailing_have_defaults)
                {
                    self.diagnostics.error(
                        call_span,
                        format!(
                            "constructor '{}' expects 0 or {} argument(s), found {}",
                            name,
                            field_tys.len(),
                            args.len()
                        ),
                    );
                }
                let mut out = Vec::with_capacity(args.len());
                for (i, arg) in args.iter().enumerate() {
                    let exp = field_tys.get(i);
                    let lowered = self.lower_expr_with_expected(&arg.value, exp);
                    if let Some(exp_ty) = exp {
                        match self.coerce_expr_to(lowered.clone(), exp_ty) {
                            Some(coerced) => out.push(coerced),
                            None => {
                                self.diagnostics.error(
                                    arg.span,
                                    format!(
                                        "argument {} to '{}' has incompatible type: expected '{}', found '{}'",
                                        i + 1,
                                        name,
                                        exp_ty,
                                        lowered.ty()
                                    ),
                                );
                                out.push(lowered);
                            }
                        }
                    } else {
                        out.push(lowered);
                    }
                }
                out
            }
        };

        if info.has_init {
            self.invalidate_narrowed_for_call();
        }
        HirExpr::NewObject {
            class_name: name.to_string(),
            class_id: info.class_id,
            is_structure: info.is_structure,
            num_fields: info.fields.len(),
            args: lowered_args,
            has_init: info.has_init,
        }
    }

    fn class_field_has_default(info: &ClassInfo, idx: usize) -> bool {
        info.field_defaults_hir
            .get(idx)
            .and_then(|d| d.as_ref())
            .is_some()
            || info
                .field_defaults_ast
                .get(idx)
                .and_then(|d| d.as_ref())
                .is_some()
            || (!info.is_structure
                && info
                    .fields
                    .get(idx)
                    .map_or(false, |(fname, _, _)| info.weak_fields.contains(fname)))
    }

    fn lower_struct_literal(
        &mut self,
        type_name: &[ast::Spanned<String>],
        fields: &[ast::StructLiteralField],
        expr_span: Span,
    ) -> HirExpr {
        let full_name = type_name
            .iter()
            .map(|s| s.node.as_str())
            .collect::<Vec<_>>()
            .join(".");
        if type_name.len() != 1 || !self.classes.contains_key(&type_name[0].node) {
            for sf in fields {
                let _ = self.lower_expr(&sf.value);
            }
            let span = type_name.first().map(|s| s.span).unwrap_or(expr_span);
            self.diagnostics
                .error(span, format!("unknown class or struct '{}'", full_name));
            return Self::poison_expr();
        }

        let name = type_name[0].node.as_str();
        let info = self.classes.get(name).unwrap().clone();

        let mut seen_fields = HashSet::new();
        let mut provided: Vec<Option<HirExpr>> = vec![None; info.fields.len()];
        for sf in fields {
            if !seen_fields.insert(sf.name.node.clone()) {
                self.diagnostics.error(
                    sf.name.span,
                    format!("duplicate field '{}' in '{}' literal", sf.name.node, name),
                );
            }
            if let Some((_, field_ty, idx)) =
                info.fields.iter().find(|(n, _, _)| n == &sf.name.node)
            {
                let lowered = self.lower_expr_with_expected(&sf.value, Some(field_ty));
                let val = match self.coerce_expr_to(lowered.clone(), field_ty) {
                    Some(coerced) => coerced,
                    None => {
                        self.diagnostics.error(
                            sf.value.span,
                            format!(
                                "field '{}.{}' expects '{}', found '{}'",
                                name,
                                sf.name.node,
                                field_ty,
                                lowered.ty()
                            ),
                        );
                        lowered
                    }
                };
                provided[*idx] = Some(val);
            } else {
                let _ = self.lower_expr(&sf.value);
                self.diagnostics.error(
                    sf.name.span,
                    format!("type '{}' has no field '{}'", name, sf.name.node),
                );
            }
        }

        let mut args = Vec::with_capacity(info.fields.len());
        for (idx, item) in provided.into_iter().enumerate() {
            if let Some(val) = item {
                args.push(val);
            } else if let Some(Some(hir_def)) = info.field_defaults_hir.get(idx) {
                args.push(hir_def.clone());
            } else if let Some(Some(ast_def)) = info.field_defaults_ast.get(idx) {
                let fty = info.fields.get(idx).map(|(_, t, _)| t);
                self.in_function_depth += 1;
                let lowered = self.lower_expr_with_expected(ast_def, fty);
                self.in_function_depth -= 1;
                let coerced = fty
                    .and_then(|t| self.coerce_expr_to(lowered.clone(), t))
                    .unwrap_or(lowered);
                args.push(coerced);
            } else {
                let default_expr = info
                    .fields
                    .get(idx)
                    .map(|(_, t, _)| Self::default_expr_for_type(t))
                    .unwrap_or(HirExpr::NoneLit);
                args.push(default_expr);
            }
        }

        HirExpr::NewObject {
            class_name: name.to_string(),
            class_id: info.class_id,
            is_structure: info.is_structure,
            num_fields: info.fields.len(),
            args,
            has_init: false,
        }
    }

    fn index_get_ret_ty(obj_ty: &TyKind) -> TyKind {
        match obj_ty {
            TyKind::List(elem) => (**elem).clone(),
            TyKind::Vector | TyKind::Tensor => TyKind::Float64,
            TyKind::String => TyKind::String,
            TyKind::Tuple | TyKind::Dict | TyKind::Any | TyKind::PyObject => TyKind::Any,
            _ => TyKind::Any,
        }
    }

    fn expected_index_assign_elem_ty(obj_ty: &TyKind) -> Option<TyKind> {
        match obj_ty {
            TyKind::List(elem) => Some((**elem).clone()),
            TyKind::Vector => Some(TyKind::Float64),
            _ => None,
        }
    }

    fn validate_index_assign_target(
        &mut self,
        obj_ty: &TyKind,
        idx: &HirExpr,
        idx_span: Span,
        assign_span: Span,
    ) {
        let idx_ty = idx.ty();
        match obj_ty {
            TyKind::List(_) | TyKind::Vector => {
                if !matches!(idx_ty, TyKind::Int64 | TyKind::Any) {
                    self.diagnostics.error(
                        idx_span,
                        format!("index for '{}' must be 'int', found '{}'", obj_ty, idx_ty),
                    );
                }
            }
            TyKind::Dict | TyKind::Any | TyKind::PyObject => {}
            TyKind::Tuple | TyKind::String => {
                self.diagnostics.error(
                    assign_span,
                    format!("cannot assign to index of immutable type '{}'", obj_ty),
                );
            }
            TyKind::Nullable(_) => {
                self.diagnostics.error(
                    assign_span,
                    format!(
                        "cannot index nullable type '{}'; check '!= none' or cast first",
                        obj_ty
                    ),
                );
            }
            _ => {
                self.diagnostics.error(
                    assign_span,
                    format!("type '{}' does not support index assignment", obj_ty),
                );
            }
        }
    }

    fn validate_and_coerce_index_assign_value(
        &mut self,
        obj_ty: &TyKind,
        value: HirExpr,
        val_span: Span,
    ) -> HirExpr {
        match obj_ty {
            TyKind::List(elem) if **elem != TyKind::Any => {
                match self.coerce_expr_to(value.clone(), elem) {
                    Some(coerced) => coerced,
                    None => {
                        self.diagnostics.error(
                            val_span,
                            format!(
                                "cannot assign '{}' to element of '{}' (expected '{}')",
                                value.ty(),
                                obj_ty,
                                elem
                            ),
                        );
                        value
                    }
                }
            }
            TyKind::Vector => match self.coerce_expr_to(value.clone(), &TyKind::Float64) {
                Some(coerced) => coerced,
                None => {
                    self.diagnostics.error(
                        val_span,
                        format!(
                            "cannot assign '{}' to element of 'vec' (expected 'float')",
                            value.ty()
                        ),
                    );
                    value
                }
            },
            _ => {
                if value.ty() == TyKind::Void {
                    self.diagnostics.error(
                        val_span,
                        "cannot assign void expression to container element".to_string(),
                    );
                }
                value
            }
        }
    }

    fn lower_index(
        &mut self,
        object: &ast::Expr,
        index: &ast::IndexKind,
        expr_span: Span,
    ) -> HirExpr {
        let obj = self.lower_expr(object);
        let obj_ty = obj.ty();

        if matches!(obj_ty, TyKind::Nullable(_)) {
            match index {
                ast::IndexKind::Single(idx_expr) => {
                    let _ = self.lower_expr(idx_expr);
                }
                ast::IndexKind::Slice { start, end, step } => {
                    if let Some(s) = start {
                        let _ = self.lower_expr(s);
                    }
                    if let Some(e) = end {
                        let _ = self.lower_expr(e);
                    }
                    if let Some(st) = step {
                        let _ = self.lower_expr(st);
                    }
                }
            }
            self.diagnostics.error(
                expr_span,
                format!(
                    "cannot index nullable type '{}'; check '!= none' or cast first",
                    obj_ty
                ),
            );
            return Self::poison_expr();
        }

        match index {
            ast::IndexKind::Single(idx_expr) => {
                let idx = self.lower_expr(idx_expr);
                let idx_ty = idx.ty();
                let ret_ty = match &obj_ty {
                    TyKind::List(elem) => {
                        if !matches!(idx_ty, TyKind::Int64 | TyKind::Any) {
                            self.diagnostics.error(
                                idx_expr.span,
                                format!("list index must be 'int', found '{}'", idx_ty),
                            );
                        }
                        (**elem).clone()
                    }
                    TyKind::Vector | TyKind::Tensor => {
                        if !matches!(idx_ty, TyKind::Int64 | TyKind::Any) {
                            self.diagnostics.error(
                                idx_expr.span,
                                format!("'{}' index must be 'int', found '{}'", obj_ty, idx_ty),
                            );
                        }
                        TyKind::Float64
                    }
                    TyKind::String => {
                        if !matches!(idx_ty, TyKind::Int64 | TyKind::Any) {
                            self.diagnostics.error(
                                idx_expr.span,
                                format!("string index must be 'int', found '{}'", idx_ty),
                            );
                        }
                        TyKind::String
                    }
                    TyKind::Tuple => {
                        if !matches!(idx_ty, TyKind::Int64 | TyKind::Any) {
                            self.diagnostics.error(
                                idx_expr.span,
                                format!("tuple index must be 'int', found '{}'", idx_ty),
                            );
                        }
                        TyKind::Any
                    }
                    TyKind::Dict | TyKind::Any | TyKind::PyObject => TyKind::Any,
                    _ => {
                        self.diagnostics.error(
                            expr_span,
                            format!("type '{}' is not indexable", obj_ty),
                        );
                        TyKind::Any
                    }
                };
                HirExpr::IndexGet {
                    object: Box::new(obj),
                    index: Box::new(idx),
                    obj_ty,
                    ret_ty,
                }
            }
            ast::IndexKind::Slice { start, end, step } => {
                if !matches!(
                    obj_ty,
                    TyKind::List(_)
                        | TyKind::String
                        | TyKind::Vector
                        | TyKind::Tuple
                        | TyKind::Tensor
                        | TyKind::Any
                        | TyKind::PyObject
                ) {
                    self.diagnostics
                        .error(expr_span, format!("type '{}' cannot be sliced", obj_ty));
                }
                let s = match start {
                    Some(se) => {
                        let lowered = self.lower_expr(se);
                        if !matches!(lowered.ty(), TyKind::Int64 | TyKind::Any) {
                            self.diagnostics.error(
                                se.span,
                                format!("slice start must be 'int', found '{}'", lowered.ty()),
                            );
                        }
                        lowered
                    }
                    None => HirExpr::IntLit(0),
                };
                let e = match end {
                    Some(ee) => {
                        let lowered = self.lower_expr(ee);
                        if !matches!(lowered.ty(), TyKind::Int64 | TyKind::Any) {
                            self.diagnostics.error(
                                ee.span,
                                format!("slice end must be 'int', found '{}'", lowered.ty()),
                            );
                        }
                        lowered
                    }
                    None => HirExpr::IntLit(i64::MAX),
                };
                if let Some(ste) = step {
                    let lowered = self.lower_expr(ste);
                    if obj_ty == TyKind::String {
                        self.diagnostics.error(
                            ste.span,
                            "string slice step is not supported".to_string(),
                        );
                    } else if !matches!(lowered.ty(), TyKind::Int64 | TyKind::Any) {
                        self.diagnostics.error(
                            ste.span,
                            format!("slice step must be 'int', found '{}'", lowered.ty()),
                        );
                    }
                }
                HirExpr::SliceGet {
                    object: Box::new(obj),
                    start: Box::new(s),
                    end: Box::new(e),
                    obj_ty,
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Compositional class & field resolution (zero side-tables!)
    // -----------------------------------------------------------------------

    fn is_local_or_captured_var(&self, name: &str) -> bool {
        if let Some(ref captures) = self.current_captures {
            if captures.iter().any(|(n, _)| n == name) {
                return true;
            }
        }
        if self.lookup_declared_var(name).is_some() {
            return true;
        }
        name != "self" && self.lookup_visible_module_const(name).is_some()
    }

    fn object_class_name(expr: &HirExpr) -> Option<String> {
        expr.ty().class_name().map(|s| s.to_string())
    }

    fn weak_binding_name_of_hir_expr(&self, expr: &HirExpr) -> Option<String> {
        match expr {
            HirExpr::Var { name, .. } => {
                if self.lookup_declared_var(name).map_or(false, |d| d.is_weak) {
                    Some(name.clone())
                } else {
                    None
                }
            }
            HirExpr::CaptureGet { idx, .. } => {
                let cap_name = self
                    .current_captures
                    .as_ref()
                    .and_then(|caps| caps.get(*idx))
                    .map(|(n, _)| n.as_str())?;
                if self.current_weak_captures.contains(cap_name) {
                    Some(cap_name.to_string())
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn format_nullable_member_access_error(
        &self,
        receiver: &HirExpr,
        member_name: &str,
        obj_ty: &TyKind,
    ) -> String {
        if let Some(weak_name) = self.weak_binding_name_of_hir_expr(receiver) {
            let strong_var = if weak_name == "p" { "strong" } else { "p" };
            format!(
                "cannot access member '{}' on nullable type '{}' (weak reference '{}'); upgrade it into a strong local binding first (e.g. 'let {} = {}') before checking '!= none'",
                member_name, obj_ty, weak_name, strong_var, weak_name
            )
        } else {
            format!(
                "cannot access member '{}' on nullable type '{}'; check '!= none' or cast first",
                member_name, obj_ty
            )
        }
    }

    fn resolve_field(
        &mut self,
        obj_expr: &HirExpr,
        field: &ast::Spanned<String>,
        access_span: Span,
    ) -> Option<(usize, TyKind)> {
        let obj_ty = obj_expr.ty();
        if matches!(obj_ty, TyKind::Nullable(_)) {
            let msg = self.format_nullable_member_access_error(obj_expr, &field.node, &obj_ty);
            self.diagnostics.error(access_span, msg);
            return None;
        }

        if let Some(class_name) = Self::object_class_name(obj_expr) {
            if let Some(info) = self.classes.get(&class_name).cloned() {
                for (name, ty, idx) in &info.fields {
                    if name == &field.node {
                        let decl_cls = info
                            .field_declaring_class
                            .get(name)
                            .map(|s| s.as_str())
                            .unwrap_or(class_name.as_str());
                        if info.private_fields.contains(name)
                            && self.current_class.as_deref() != Some(decl_cls)
                        {
                            self.diagnostics.error(
                                field.span,
                                format!(
                                    "cannot access private field '{}' of class '{}'",
                                    field.node, decl_cls
                                ),
                            );
                            return None;
                        }
                        return Some((*idx, ty.clone()));
                    }
                }
                self.diagnostics.error(
                    field.span,
                    format!("type '{}' has no field '{}'", class_name, field.node),
                );
                return None;
            }
        }

        self.diagnostics.error(
            access_span,
            format!(
                "cannot access field '{}' on value of type '{}'",
                field.node, obj_ty
            ),
        );
        None
    }

    fn resolve_field_for_assign(
        &mut self,
        obj_expr: &HirExpr,
        place_expr: &HirExpr,
        field: &ast::Spanned<String>,
        target_span: Span,
        assign_span: Span,
    ) -> Option<(usize, TyKind)> {
        let resolved = self.resolve_field(place_expr, field, target_span)?;
        let mut emitted_const_field_err = false;
        if let Some(cls_name) = Self::object_class_name(obj_expr) {
            if let Some(info) = self.classes.get(&cls_name) {
                let decl_cls = info
                    .field_declaring_class
                    .get(&field.node)
                    .map(|s| s.as_str())
                    .unwrap_or(cls_name.as_str());
                if info.const_fields.contains(&field.node)
                    && self.in_init_of_class.as_deref() != Some(decl_cls)
                {
                    self.diagnostics.error(
                        assign_span,
                        format!(
                            "cannot assign to const field '{}' of '{}'",
                            field.node, decl_cls
                        ),
                    );
                    emitted_const_field_err = true;
                }
            }
        }
        if !emitted_const_field_err {
            self.check_value_struct_receiver_mutable(
                place_expr,
                ValueStructMutation::FieldAssign(&field.node),
                assign_span,
            );
        }
        Some(resolved)
    }

    fn check_value_struct_receiver_mutable(
        &mut self,
        receiver: &HirExpr,
        mutation: ValueStructMutation<'_>,
        span: Span,
    ) {
        if !self.is_value_struct_ty(&receiver.ty()) {
            return;
        }
        let format_const_var_err = |var_name: &str| match mutation {
            ValueStructMutation::FieldAssign(field_name) => format!(
                "cannot assign to field '{}' of const struct variable '{}'",
                field_name, var_name
            ),
            ValueStructMutation::MethodCall(method_name) => format!(
                "cannot call mutating method '{}' on const struct variable '{}'",
                method_name, var_name
            ),
        };
        let format_const_field_err = |parent_field_name: &str, parent_cls: &str| match mutation {
            ValueStructMutation::FieldAssign(_) => format!(
                "cannot assign to const field '{}' of '{}'",
                parent_field_name, parent_cls
            ),
            ValueStructMutation::MethodCall(method_name) => format!(
                "cannot call mutating method '{}' on const field '{}' of '{}'",
                method_name, parent_field_name, parent_cls
            ),
        };
        let mut curr = receiver;
        loop {
            match curr {
                HirExpr::SelfExpr(_) => break,
                HirExpr::Var { name, .. } => {
                    if name != "self" {
                        if let Some(declared) = self.lookup_declared_var(name) {
                            if declared.is_const {
                                self.diagnostics.error(span, format_const_var_err(name));
                            }
                        }
                    }
                    break;
                }
                HirExpr::CaptureGet { idx, .. } => {
                    if let Some(cap_name) = self
                        .current_captures
                        .as_ref()
                        .and_then(|caps| caps.get(*idx))
                        .map(|(n, _)| n.clone())
                    {
                        if cap_name != "self" {
                            if let Some(declared) = self
                                .lookup_outer_var_info(&cap_name)
                                .or_else(|| self.lookup_declared_var(&cap_name))
                            {
                                if declared.is_const {
                                    self.diagnostics
                                        .error(span, format_const_var_err(&cap_name));
                                }
                            }
                        }
                    }
                    break;
                }
                HirExpr::ModuleConstGet { slot_key, .. } => {
                    let const_name = self
                        .const_slot_names
                        .get(slot_key)
                        .map(|s| s.as_str())
                        .unwrap_or("<const>");
                    self.diagnostics
                        .error(span, format_const_var_err(const_name));
                    break;
                }
                HirExpr::BitCast { expr: inner, .. } => {
                    curr = inner;
                }
                HirExpr::FieldGet {
                    object: parent,
                    field_idx,
                    ..
                } => {
                    if let Some(parent_cls) = Self::object_class_name(parent) {
                        if let Some(parent_info) = self.classes.get(&parent_cls) {
                            if let Some((parent_field_name, _, _)) =
                                parent_info.fields.iter().find(|(_, _, idx)| idx == field_idx)
                            {
                                if parent_info.const_fields.contains(parent_field_name)
                                    && self.in_init_of_class.as_deref()
                                        != Some(parent_cls.as_str())
                                {
                                    self.diagnostics.error(
                                        span,
                                        format_const_field_err(parent_field_name, &parent_cls),
                                    );
                                    break;
                                }
                            }
                        }
                    }
                    if self.is_value_struct_ty(&parent.ty()) {
                        curr = parent;
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
    }

    fn is_mutating_struct_method(&self, struct_name: &str, method_name: &str) -> bool {
        self.struct_mutating_methods
            .get(struct_name)
            .map_or(false, |set| set.contains(method_name))
    }

    fn compute_struct_mutating_methods_for_class_decl(&mut self, c: &ast::ClassDecl) {
        let non_static_methods: Vec<(&str, &ast::Block)> = c
            .members
            .iter()
            .filter_map(|member| match member {
                ast::ClassMember::Method(m)
                    if !m.annotations.iter().any(|a| a.name.node == "static") =>
                {
                    Some((m.name.node.as_str(), &m.body))
                }
                _ => None,
            })
            .collect();

        loop {
            let mut newly_found: Vec<String> = Vec::new();
            for &(m_name, m_body) in &non_static_methods {
                if self.is_mutating_struct_method(&c.name.node, m_name) {
                    continue;
                }
                if self.ast_block_mutates_self(m_body, &c.name.node) {
                    newly_found.push(m_name.to_string());
                }
            }
            if newly_found.is_empty() {
                break;
            }
            let entry = self
                .struct_mutating_methods
                .entry(c.name.node.clone())
                .or_default();
            for name in newly_found {
                entry.insert(name);
            }
        }
    }

    fn compute_program_struct_mutating_methods(&mut self, program: &ast::Program) {
        let struct_methods: Vec<(&str, &str, &ast::Block)> = program
            .decls
            .iter()
            .filter_map(|decl| match decl {
                ast::TopLevelDecl::Structure(s) => Some(
                    s.members
                        .iter()
                        .filter_map(move |member| match member {
                            ast::StructureMember::Method(m)
                                if !m.annotations.iter().any(|a| a.name.node == "static") =>
                            {
                                Some((s.name.node.as_str(), m.name.node.as_str(), &m.body))
                            }
                            _ => None,
                        }),
                ),
                _ => None,
            })
            .flatten()
            .collect();

        loop {
            let mut newly_found: Vec<(String, String)> = Vec::new();
            for &(struct_name, m_name, m_body) in &struct_methods {
                if self.is_mutating_struct_method(struct_name, m_name) {
                    continue;
                }
                if self.ast_block_mutates_self(m_body, struct_name) {
                    newly_found.push((struct_name.to_string(), m_name.to_string()));
                }
            }
            if newly_found.is_empty() {
                break;
            }
            for (struct_name, m_name) in newly_found {
                self.struct_mutating_methods
                    .entry(struct_name)
                    .or_default()
                    .insert(m_name);
            }
        }
    }

    fn compute_imported_struct_mutating_methods(&mut self) {
        loop {
            let mut newly_found: Vec<(String, String)> = Vec::new();
            for cls in &self.imported_classes {
                if !cls.is_structure {
                    continue;
                }
                let prefix = format!("{}_", cls.name);
                for m in &cls.methods {
                    let short_name = m.name.strip_prefix(&prefix).unwrap_or(&m.name);
                    if self.is_mutating_struct_method(&cls.name, short_name) {
                        continue;
                    }
                    if self.hir_stmts_mutate_self(&m.body, &cls.name) {
                        newly_found.push((cls.name.clone(), short_name.to_string()));
                    }
                }
            }
            if newly_found.is_empty() {
                break;
            }
            for (struct_name, m_name) in newly_found {
                self.struct_mutating_methods
                    .entry(struct_name)
                    .or_default()
                    .insert(m_name);
            }
        }
    }

    fn resolve_self_value_struct_chain_ast(
        &self,
        expr: &ast::Expr,
        owner_struct: &str,
    ) -> Option<String> {
        let unwrapped = Self::unwrap_grouped(expr);
        match &unwrapped.node {
            ast::ExprKind::SelfExpr => Some(owner_struct.to_string()),
            ast::ExprKind::MemberAccess { object, field } => {
                let parent_struct =
                    self.resolve_self_value_struct_chain_ast(object, owner_struct)?;
                let parent_info = self.classes.get(&parent_struct)?;
                let (_, field_ty, _) = parent_info
                    .fields
                    .iter()
                    .find(|(fname, _, _)| fname == &field.node)?;
                let TyKind::Class(ref field_cls) = field_ty else {
                    return None;
                };
                if self
                    .classes
                    .get(field_cls)
                    .map_or(false, |ci| ci.is_structure)
                {
                    Some(field_cls.clone())
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn ast_block_mutates_self(&self, block: &ast::Block, owner_struct: &str) -> bool {
        block
            .stmts
            .iter()
            .any(|s| self.ast_stmt_mutates_self(s, owner_struct))
    }

    fn ast_stmt_mutates_self(&self, stmt: &ast::Stmt, owner_struct: &str) -> bool {
        match stmt {
            ast::Stmt::VarDecl(v) => v
                .init
                .as_ref()
                .map_or(false, |e| self.ast_expr_mutates_self(e, owner_struct)),
            ast::Stmt::Assign(a) => {
                let target_unwrapped = Self::unwrap_grouped(&a.target);
                let mutates_self_field = match &target_unwrapped.node {
                    ast::ExprKind::MemberAccess { object, .. } => self
                        .resolve_self_value_struct_chain_ast(object, owner_struct)
                        .is_some(),
                    _ => false,
                };
                mutates_self_field
                    || self.ast_expr_mutates_self(&a.target, owner_struct)
                    || self.ast_expr_mutates_self(&a.value, owner_struct)
            }
            ast::Stmt::Expr(e) => self.ast_expr_mutates_self(&e.expr, owner_struct),
            ast::Stmt::Return(r) => r
                .value
                .as_ref()
                .map_or(false, |e| self.ast_expr_mutates_self(e, owner_struct)),
            ast::Stmt::If(i) => {
                self.ast_expr_mutates_self(&i.condition, owner_struct)
                    || self.ast_block_mutates_self(&i.body, owner_struct)
                    || i.elif_clauses.iter().any(|elif| {
                        self.ast_expr_mutates_self(&elif.condition, owner_struct)
                            || self.ast_block_mutates_self(&elif.body, owner_struct)
                    })
                    || i.else_body
                        .as_ref()
                        .map_or(false, |eb| self.ast_block_mutates_self(eb, owner_struct))
            }
            ast::Stmt::Match(m) => {
                self.ast_expr_mutates_self(&m.scrutinee, owner_struct)
                    || m.arms
                        .iter()
                        .any(|arm| self.ast_stmt_mutates_self(&arm.body, owner_struct))
            }
            ast::Stmt::While(w) => {
                self.ast_expr_mutates_self(&w.condition, owner_struct)
                    || self.ast_block_mutates_self(&w.body, owner_struct)
            }
            ast::Stmt::For(f) => {
                self.ast_expr_mutates_self(&f.iterable, owner_struct)
                    || self.ast_block_mutates_self(&f.body, owner_struct)
            }
            ast::Stmt::Block(b) => self.ast_block_mutates_self(b, owner_struct),
            ast::Stmt::Try(t) => {
                self.ast_block_mutates_self(&t.body, owner_struct)
                    || t.except_clauses
                        .iter()
                        .any(|c| self.ast_block_mutates_self(&c.body, owner_struct))
                    || t.finally
                        .as_ref()
                        .map_or(false, |fin| self.ast_block_mutates_self(fin, owner_struct))
            }
            ast::Stmt::Raise(r) => self.ast_expr_mutates_self(&r.expr, owner_struct),
            ast::Stmt::Giveup(g) => self.ast_expr_mutates_self(&g.expr, owner_struct),
            ast::Stmt::Yield(y) => self.ast_expr_mutates_self(&y.expr, owner_struct),
            ast::Stmt::Break(_) | ast::Stmt::Continue(_) => false,
        }
    }

    fn ast_expr_mutates_self(&self, expr: &ast::Expr, owner_struct: &str) -> bool {
        match &expr.node {
            ast::ExprKind::Call { callee, args } => {
                if let ast::ExprKind::MemberAccess { object, field } =
                    &Self::unwrap_grouped(callee).node
                {
                    if let Some(target_struct) =
                        self.resolve_self_value_struct_chain_ast(object, owner_struct)
                    {
                        if self.is_mutating_struct_method(&target_struct, &field.node) {
                            return true;
                        }
                    }
                }
                self.ast_expr_mutates_self(callee, owner_struct)
                    || args
                        .iter()
                        .any(|a| self.ast_expr_mutates_self(&a.value, owner_struct))
            }
            ast::ExprKind::BinaryOp { left, right, .. }
            | ast::ExprKind::Range {
                start: left,
                end: right,
            }
            | ast::ExprKind::ListFill {
                value: left,
                count: right,
            } => {
                self.ast_expr_mutates_self(left, owner_struct)
                    || self.ast_expr_mutates_self(right, owner_struct)
            }
            ast::ExprKind::UnaryOp { operand, .. }
            | ast::ExprKind::Grouped(operand)
            | ast::ExprKind::Await(operand)
            | ast::ExprKind::Cast { expr: operand, .. }
            | ast::ExprKind::MemberAccess {
                object: operand, ..
            } => self.ast_expr_mutates_self(operand, owner_struct),
            ast::ExprKind::Index { object, index } => {
                self.ast_expr_mutates_self(object, owner_struct)
                    || match index {
                        ast::IndexKind::Single(idx) => {
                            self.ast_expr_mutates_self(idx, owner_struct)
                        }
                        ast::IndexKind::Slice { start, end, step } => {
                            start
                                .as_ref()
                                .map_or(false, |e| self.ast_expr_mutates_self(e, owner_struct))
                                || end
                                    .as_ref()
                                    .map_or(false, |e| self.ast_expr_mutates_self(e, owner_struct))
                                || step
                                    .as_ref()
                                    .map_or(false, |e| self.ast_expr_mutates_self(e, owner_struct))
                        }
                    }
            }
            ast::ExprKind::New { args, .. } => args
                .iter()
                .any(|a| self.ast_expr_mutates_self(&a.value, owner_struct)),
            ast::ExprKind::StructLiteral { fields, .. } => fields
                .iter()
                .any(|f| self.ast_expr_mutates_self(&f.value, owner_struct)),
            ast::ExprKind::ListLiteral(elems)
            | ast::ExprKind::TupleLiteral(elems)
            | ast::ExprKind::VectorLiteral(elems) => elems
                .iter()
                .any(|e| self.ast_expr_mutates_self(e, owner_struct)),
            ast::ExprKind::DictLiteral(entries) => entries.iter().any(|entry| {
                self.ast_expr_mutates_self(&entry.key, owner_struct)
                    || self.ast_expr_mutates_self(&entry.value, owner_struct)
            }),
            ast::ExprKind::Match { scrutinee, arms } => {
                self.ast_expr_mutates_self(scrutinee, owner_struct)
                    || arms
                        .iter()
                        .any(|arm| self.ast_expr_mutates_self(&arm.body, owner_struct))
            }
            ast::ExprKind::IntLiteral(_)
            | ast::ExprKind::FloatLiteral(_)
            | ast::ExprKind::HighPrecLiteral(_)
            | ast::ExprKind::BoolLiteral(_)
            | ast::ExprKind::StringLiteral(_)
            | ast::ExprKind::NoneLiteral
            | ast::ExprKind::CharLiteral(_)
            | ast::ExprKind::Ident(_)
            | ast::ExprKind::SelfExpr
            | ast::ExprKind::AnonFunction { .. }
            | ast::ExprKind::ArrowFunction { .. } => false,
        }
    }

    fn resolve_self_value_struct_chain_hir(
        &self,
        expr: &HirExpr,
        owner_struct: &str,
    ) -> Option<String> {
        match expr {
            HirExpr::SelfExpr(cls) => {
                Some(cls.clone().unwrap_or_else(|| owner_struct.to_string()))
            }
            HirExpr::Var { name, .. } if name == "self" => Some(owner_struct.to_string()),
            HirExpr::FieldGet {
                object, field_ty, ..
            } => {
                let _ = self.resolve_self_value_struct_chain_hir(object, owner_struct)?;
                let TyKind::Class(ref field_cls) = field_ty else {
                    return None;
                };
                if self
                    .classes
                    .get(field_cls)
                    .map_or(false, |ci| ci.is_structure)
                {
                    Some(field_cls.clone())
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn hir_stmts_mutate_self(&self, stmts: &[HirStmt], owner_struct: &str) -> bool {
        stmts
            .iter()
            .any(|s| self.hir_stmt_mutates_self(s, owner_struct))
    }

    fn hir_stmt_mutates_self(&self, stmt: &HirStmt, owner_struct: &str) -> bool {
        match stmt {
            HirStmt::FieldAssign { object, value, .. } => {
                self.resolve_self_value_struct_chain_hir(object, owner_struct)
                    .is_some()
                    || self.hir_expr_mutates_self(object, owner_struct)
                    || self.hir_expr_mutates_self(value, owner_struct)
            }
            HirStmt::Let { init, .. } | HirStmt::LetWeak { init, .. } => {
                self.hir_expr_mutates_self(init, owner_struct)
            }
            HirStmt::Assign { value, .. } => self.hir_expr_mutates_self(value, owner_struct),
            HirStmt::IndexAssign {
                object,
                index,
                value,
                ..
            } => {
                self.hir_expr_mutates_self(object, owner_struct)
                    || self.hir_expr_mutates_self(index, owner_struct)
                    || self.hir_expr_mutates_self(value, owner_struct)
            }
            HirStmt::If {
                cond,
                then_body,
                elif_branches,
                else_body,
            } => {
                self.hir_expr_mutates_self(cond, owner_struct)
                    || self.hir_stmts_mutate_self(then_body, owner_struct)
                    || elif_branches.iter().any(|(c, b)| {
                        self.hir_expr_mutates_self(c, owner_struct)
                            || self.hir_stmts_mutate_self(b, owner_struct)
                    })
                    || self.hir_stmts_mutate_self(else_body, owner_struct)
            }
            HirStmt::Match {
                scrutinee, arms, ..
            } => {
                self.hir_expr_mutates_self(scrutinee, owner_struct)
                    || arms
                        .iter()
                        .any(|arm| self.hir_stmts_mutate_self(&arm.body, owner_struct))
            }
            HirStmt::While { cond, body } => {
                self.hir_expr_mutates_self(cond, owner_struct)
                    || self.hir_stmts_mutate_self(body, owner_struct)
            }
            HirStmt::For { iterable, body, .. } => {
                self.hir_expr_mutates_self(iterable, owner_struct)
                    || self.hir_stmts_mutate_self(body, owner_struct)
            }
            HirStmt::ForRange {
                start,
                stop,
                step,
                body,
                ..
            } => {
                self.hir_expr_mutates_self(start, owner_struct)
                    || self.hir_expr_mutates_self(stop, owner_struct)
                    || self.hir_expr_mutates_self(step, owner_struct)
                    || self.hir_stmts_mutate_self(body, owner_struct)
            }
            HirStmt::Return(Some(expr)) | HirStmt::Expr(expr) => {
                self.hir_expr_mutates_self(expr, owner_struct)
            }
            HirStmt::Return(None) | HirStmt::Break | HirStmt::Continue => false,
            HirStmt::Print { args } => args
                .iter()
                .any(|a| self.hir_expr_mutates_self(a, owner_struct)),
            HirStmt::Try {
                body,
                except_body,
                finally_body,
                ..
            } => {
                self.hir_stmts_mutate_self(body, owner_struct)
                    || self.hir_stmts_mutate_self(except_body, owner_struct)
                    || self.hir_stmts_mutate_self(finally_body, owner_struct)
            }
            HirStmt::Raise { expr }
            | HirStmt::Giveup { expr }
            | HirStmt::Yield { expr, .. }
            | HirStmt::CaptureSet { value: expr, .. }
            | HirStmt::ModuleConstInit { value: expr, .. } => {
                self.hir_expr_mutates_self(expr, owner_struct)
            }
        }
    }

    fn hir_expr_mutates_self(&self, expr: &HirExpr, owner_struct: &str) -> bool {
        match expr {
            HirExpr::MethodCall {
                object,
                method_name,
                args,
                ..
            } => {
                if let Some(target_struct) =
                    self.resolve_self_value_struct_chain_hir(object, owner_struct)
                {
                    let prefix = format!("{}_", target_struct);
                    let base_method = method_name.strip_prefix(&prefix).unwrap_or(method_name);
                    if self.is_mutating_struct_method(&target_struct, base_method) {
                        return true;
                    }
                }
                self.hir_expr_mutates_self(object, owner_struct)
                    || args
                        .iter()
                        .any(|a| self.hir_expr_mutates_self(a, owner_struct))
            }
            HirExpr::VirtualMethodCall { object, args, .. } => {
                self.hir_expr_mutates_self(object, owner_struct)
                    || args
                        .iter()
                        .any(|a| self.hir_expr_mutates_self(a, owner_struct))
            }
            HirExpr::IntLit(_)
            | HirExpr::FloatLit(_)
            | HirExpr::BoolLit(_)
            | HirExpr::StringLit(_)
            | HirExpr::NoneLit
            | HirExpr::Var { .. }
            | HirExpr::ClosureCreate { .. }
            | HirExpr::CaptureGet { .. }
            | HirExpr::ModuleConstGet { .. }
            | HirExpr::SelfExpr(_) => false,
            HirExpr::EnumConstruct { args, .. } => args
                .iter()
                .any(|a| self.hir_expr_mutates_self(a, owner_struct)),
            HirExpr::MatchExpr {
                scrutinee, arms, ..
            } => {
                self.hir_expr_mutates_self(scrutinee, owner_struct)
                    || arms
                        .iter()
                        .any(|arm| self.hir_expr_mutates_self(&arm.body, owner_struct))
            }
            HirExpr::Binary { left, right, .. }
            | HirExpr::ListFill {
                value: left,
                count: right,
                ..
            }
            | HirExpr::IndexGet {
                object: left,
                index: right,
                ..
            }
            | HirExpr::AppendCall {
                list: left,
                item: right,
                ..
            } => {
                self.hir_expr_mutates_self(left, owner_struct)
                    || self.hir_expr_mutates_self(right, owner_struct)
            }
            HirExpr::Unary { operand: inner, .. }
            | HirExpr::PrintCall { arg: inner, .. }
            | HirExpr::StrCall { arg: inner, .. }
            | HirExpr::FieldGet { object: inner, .. }
            | HirExpr::LenCall { arg: inner, .. }
            | HirExpr::StrFromBoolCall { arg: inner }
            | HirExpr::TypeOfCall { arg: inner, .. }
            | HirExpr::IntCastCall { arg: inner, .. }
            | HirExpr::FloatCastCall { arg: inner, .. }
            | HirExpr::BitCast { expr: inner, .. }
            | HirExpr::Await { task: inner, .. }
            | HirExpr::RunTask { task: inner, .. } => {
                self.hir_expr_mutates_self(inner, owner_struct)
            }
            HirExpr::Call { args, .. }
            | HirExpr::NewObject { args, .. }
            | HirExpr::StaticCall { args, .. }
            | HirExpr::ListLit { elements: args, .. }
            | HirExpr::TupleLit { elements: args }
            | HirExpr::VectorLit { elements: args }
            | HirExpr::RuntimeIntrinsic { args, .. } => args
                .iter()
                .any(|a| self.hir_expr_mutates_self(a, owner_struct)),
            HirExpr::ClosureCall { closure, args, .. } => {
                self.hir_expr_mutates_self(closure, owner_struct)
                    || args
                        .iter()
                        .any(|a| self.hir_expr_mutates_self(a, owner_struct))
            }
            HirExpr::DictLit { keys, values } => {
                keys.iter()
                    .any(|k| self.hir_expr_mutates_self(k, owner_struct))
                    || values
                        .iter()
                        .any(|v| self.hir_expr_mutates_self(v, owner_struct))
            }
            HirExpr::SliceGet {
                object, start, end, ..
            }
            | HirExpr::RangeCall {
                start: object,
                stop: start,
                step: end,
            } => {
                self.hir_expr_mutates_self(object, owner_struct)
                    || self.hir_expr_mutates_self(start, owner_struct)
                    || self.hir_expr_mutates_self(end, owner_struct)
            }
        }
    }

    // -----------------------------------------------------------------------
    // Assignability, coercions, and binary operator type checking
    // -----------------------------------------------------------------------

    fn class_super_name(&self, name: &str) -> Option<&str> {
        if let Some(ci) = self.classes.get(name) {
            return ci.super_class.as_deref();
        }
        self.imported_classes
            .iter()
            .find(|c| c.name == name)
            .and_then(|c| c.super_class.as_deref())
    }

    fn is_subtype_or_eq(&self, sub: &str, sup: &str) -> bool {
        if sub == sup {
            return true;
        }
        if self.classes.get(sub).is_some_and(|ci| ci.is_structure)
            || self.classes.get(sup).is_some_and(|ci| ci.is_structure)
        {
            return false;
        }
        let mut cur = sub;
        let mut visited: HashSet<&str> = HashSet::new();
        while let Some(next) = self.class_super_name(cur) {
            if next == sup {
                return true;
            }
            if !visited.insert(next) {
                break;
            }
            cur = next;
        }
        false
    }

    fn common_superclass(&self, a: &str, b: &str) -> Option<String> {
        if a == b {
            return Some(a.to_string());
        }
        if self.classes.get(a).is_some_and(|ci| ci.is_structure)
            || self.classes.get(b).is_some_and(|ci| ci.is_structure)
        {
            return None;
        }
        let mut ancestors_a: HashSet<&str> = HashSet::new();
        let mut cur = a;
        ancestors_a.insert(cur);
        while let Some(next) = self.class_super_name(cur) {
            if !ancestors_a.insert(next) {
                break;
            }
            cur = next;
        }
        let mut cur_b = b;
        let mut seen_b: HashSet<&str> = HashSet::new();
        loop {
            if ancestors_a.contains(cur_b) {
                return Some(cur_b.to_string());
            }
            if !seen_b.insert(cur_b) {
                break;
            }
            let Some(next) = self.class_super_name(cur_b) else {
                break;
            };
            cur_b = next;
        }
        None
    }

    fn is_assignable_to(&self, src: &TyKind, dst: &TyKind) -> bool {
        if src == dst {
            return true;
        }
        if *src == TyKind::Void || *dst == TyKind::Void {
            return false;
        }
        if *src == TyKind::Any || *dst == TyKind::Any {
            return true;
        }
        match (src, dst) {
            (TyKind::Int64, TyKind::Float64) => true,
            (TyKind::None, TyKind::Nullable(_)) => true,
            (TyKind::Nullable(s_inner), TyKind::Nullable(d_inner)) => {
                s_inner == d_inner
                    || matches!(
                        (s_inner.as_ref(), d_inner.as_ref()),
                        (TyKind::List(a), TyKind::List(b)) if **a == TyKind::Any || **b == TyKind::Any
                    )
                    || matches!(
                        (s_inner.as_ref(), d_inner.as_ref()),
                        (TyKind::Class(s), TyKind::Class(d)) if self.is_subtype_or_eq(s, d)
                    )
                    || ((s_inner.is_class() || s_inner.is_enum()) && **d_inner == TyKind::Object)
                    || matches!(
                        (s_inner.as_ref(), d_inner.as_ref()),
                        (TyKind::Func { .. }, TyKind::Closure)
                    )
            }
            (non_null_src, TyKind::Nullable(d_inner)) => {
                self.is_assignable_to(non_null_src, d_inner)
            }
            // `list[T]` is strictly INVARIANT (no `list[Sub] -> list[Base]` covariance).
            (TyKind::List(s_elem), TyKind::List(d_elem)) => {
                **s_elem == TyKind::Any || **d_elem == TyKind::Any || s_elem == d_elem
            }
            (TyKind::Func { .. }, TyKind::Closure) | (TyKind::Closure, TyKind::Func { .. }) => {
                true
            }
            (TyKind::Class(s), TyKind::Class(d)) => self.is_subtype_or_eq(s, d),
            (TyKind::Class(_) | TyKind::Enum(_), TyKind::Object) => true,
            _ => false,
        }
    }

    fn coerce_expr_to(&self, expr: HirExpr, dst: &TyKind) -> Option<HirExpr> {
        let src = expr.ty();
        if !self.is_assignable_to(&src, dst) {
            return None;
        }
        if src == *dst {
            return Some(expr);
        }
        if *dst == TyKind::Float64 && matches!(src, TyKind::Int64 | TyKind::Any) {
            return Some(Self::promote_hir_to_float(expr, src));
        }
        if *dst == TyKind::Bool && src == TyKind::Any {
            return Some(HirExpr::BitCast {
                expr: Box::new(expr),
                ty: TyKind::Bool,
            });
        }
        if matches!(dst, TyKind::List(_)) && matches!(src, TyKind::List(_) | TyKind::Any) {
            return Some(HirExpr::BitCast {
                expr: Box::new(expr),
                ty: dst.clone(),
            });
        }
        if let TyKind::Func {
            params: d_params,
            ret: d_ret,
        } = dst
        {
            if src == TyKind::Closure {
                let (Some(s_params), Some(s_ret)) = self.infer_expr_closure_sig(&expr) else {
                    return None;
                };
                if s_params != *d_params || s_ret != **d_ret {
                    return None;
                }
                return Some(HirExpr::BitCast {
                    expr: Box::new(expr),
                    ty: dst.clone(),
                });
            }
            if src == TyKind::Any {
                return Some(HirExpr::BitCast {
                    expr: Box::new(expr),
                    ty: dst.clone(),
                });
            }
        }
        if *dst == TyKind::Closure && matches!(src, TyKind::Func { .. }) {
            return Some(HirExpr::BitCast {
                expr: Box::new(expr),
                ty: TyKind::Closure,
            });
        }
        if let TyKind::Nullable(ref inner) = dst {
            if src == TyKind::Any
                && matches!(inner.as_ref(), TyKind::List(_) | TyKind::Func { .. })
            {
                return Some(HirExpr::BitCast {
                    expr: Box::new(expr),
                    ty: dst.clone(),
                });
            }
            if **inner == TyKind::Closure
                && matches!(src, TyKind::Nullable(ref s_inner) if matches!(s_inner.as_ref(), TyKind::Func { .. }))
            {
                return Some(HirExpr::BitCast {
                    expr: Box::new(expr),
                    ty: dst.clone(),
                });
            }
            let coerced = if src != TyKind::None && !src.is_nullable() {
                self.coerce_expr_to(expr, inner)?
            } else {
                expr
            };
            if !inner.is_pointer() && coerced.ty() != *dst {
                return Some(HirExpr::BitCast {
                    expr: Box::new(coerced),
                    ty: dst.clone(),
                });
            }
            let needs_nullable_list_cast = matches!(inner.as_ref(), TyKind::List(_))
                && (matches!(src, TyKind::Nullable(ref s_inner) if s_inner != inner)
                    || (src != TyKind::None
                        && coerced.ty() != *dst
                        && coerced.ty() != **inner));
            if needs_nullable_list_cast {
                return Some(HirExpr::BitCast {
                    expr: Box::new(coerced),
                    ty: dst.clone(),
                });
            }
            return Some(coerced);
        }
        if *dst == TyKind::Any && matches!(src, TyKind::Float64 | TyKind::Bool) {
            return Some(HirExpr::BitCast {
                expr: Box::new(expr),
                ty: TyKind::Any,
            });
        }
        Some(expr)
    }

    fn promote_hir_to_float(expr: HirExpr, src_ty: TyKind) -> HirExpr {
        match expr {
            HirExpr::IntLit(v) => HirExpr::FloatLit(v as f64),
            HirExpr::Unary {
                op: ast::UnaryOp::Neg,
                operand,
                ty: TyKind::Int64,
            } if matches!(*operand, HirExpr::IntLit(_)) => {
                let HirExpr::IntLit(v) = *operand else {
                    unreachable!()
                };
                HirExpr::FloatLit(-(v as f64))
            }
            other => HirExpr::FloatCastCall {
                arg: Box::new(other),
                arg_ty: src_ty,
            },
        }
    }

    fn make_checked_binary_hir(
        &mut self,
        op: ast::BinaryOp,
        left: HirExpr,
        right: HirExpr,
        span: Span,
    ) -> HirExpr {
        use ast::BinaryOp::*;
        let lty = left.ty();
        let rty = right.ty();

        let ty = match op {
            And | Or => {
                if !matches!(lty, TyKind::Bool | TyKind::Any)
                    || !matches!(rty, TyKind::Bool | TyKind::Any)
                {
                    self.diagnostics.error(
                        span,
                        format!(
                            "logical operator requires 'bool' operands, found '{}' and '{}'",
                            lty, rty
                        ),
                    );
                }
                TyKind::Bool
            }
            BitAnd | BitOr | BitXor | Shl | Shr => {
                if !matches!(lty, TyKind::Int64 | TyKind::Any)
                    || !matches!(rty, TyKind::Int64 | TyKind::Any)
                {
                    self.diagnostics.error(
                        span,
                        format!(
                            "bitwise operator requires 'int' operands, found '{}' and '{}'",
                            lty, rty
                        ),
                    );
                }
                TyKind::Int64
            }
            Add => {
                let both_string_like = matches!(lty, TyKind::String | TyKind::Any)
                    && matches!(rty, TyKind::String | TyKind::Any)
                    && (lty == TyKind::String || rty == TyKind::String);
                let both_numeric_like = (lty.is_numeric() || lty == TyKind::Any)
                    && (rty.is_numeric() || rty == TyKind::Any);
                if both_string_like {
                    TyKind::String
                } else if both_numeric_like {
                    if lty == TyKind::Float64 || rty == TyKind::Float64 {
                        TyKind::Float64
                    } else {
                        TyKind::Int64
                    }
                } else {
                    self.diagnostics.error(
                        span,
                        format!("cannot apply '+' to '{}' and '{}'", lty, rty),
                    );
                    if lty == TyKind::String || rty == TyKind::String {
                        TyKind::String
                    } else if lty == TyKind::Float64 || rty == TyKind::Float64 {
                        TyKind::Float64
                    } else {
                        TyKind::Int64
                    }
                }
            }
            Sub | Mul | Div | Mod | Pow => {
                if !(lty.is_numeric() || lty == TyKind::Any)
                    || !(rty.is_numeric() || rty == TyKind::Any)
                {
                    self.diagnostics.error(
                        span,
                        format!(
                            "arithmetic operator requires numeric operands, found '{}' and '{}'",
                            lty, rty
                        ),
                    );
                }
                if lty == TyKind::Float64 || rty == TyKind::Float64 {
                    TyKind::Float64
                } else {
                    TyKind::Int64
                }
            }
            Lt | Gt | Le | Ge => {
                let valid_numeric = (lty.is_numeric() || lty == TyKind::Any)
                    && (rty.is_numeric() || rty == TyKind::Any);
                let valid_string = matches!(lty, TyKind::String | TyKind::Any)
                    && matches!(rty, TyKind::String | TyKind::Any);
                if !valid_numeric && !valid_string {
                    self.diagnostics.error(
                        span,
                        format!("cannot order-compare '{}' and '{}'", lty, rty),
                    );
                }
                TyKind::Bool
            }
            Eq | Ne | StrictEq => {
                if !self.are_equality_comparable(&lty, &rty) {
                    self.diagnostics.error(
                        span,
                        format!("cannot compare '{}' and '{}' for equality", lty, rty),
                    );
                }
                TyKind::Bool
            }
        };

        HirExpr::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
            ty,
        }
    }

    fn is_value_struct_ty(&self, ty: &TyKind) -> bool {
        match ty {
            TyKind::Class(name) => self
                .classes
                .get(name)
                .map_or(false, |info| info.is_structure),
            _ => false,
        }
    }

    fn are_equality_comparable(&self, lty: &TyKind, rty: &TyKind) -> bool {
        if *lty == TyKind::Void || *rty == TyKind::Void {
            return false;
        }
        if lty == rty || *lty == TyKind::Any || *rty == TyKind::Any {
            return true;
        }
        if lty.is_numeric() && rty.is_numeric() {
            return true;
        }
        match (lty, rty) {
            (TyKind::None, other) | (other, TyKind::None) => {
                other.is_nullable() || (other.is_pointer() && !self.is_value_struct_ty(other))
            }
            (TyKind::Nullable(inner), other) | (other, TyKind::Nullable(inner)) => {
                self.are_equality_comparable(inner, other)
            }
            (TyKind::List(a), TyKind::List(b)) => **a == TyKind::Any || **b == TyKind::Any || a == b,
            (TyKind::Class(a), TyKind::Class(b))
                if !self.is_value_struct_ty(lty) && !self.is_value_struct_ty(rty) =>
            {
                self.is_subtype_or_eq(a, b) || self.is_subtype_or_eq(b, a)
            }
            (TyKind::Class(_) | TyKind::Enum(_), TyKind::Object)
            | (TyKind::Object, TyKind::Class(_) | TyKind::Enum(_)) => true,
            _ => false,
        }
    }

    fn binary_result_type(&self, op: ast::BinaryOp, left: &TyKind, right: &TyKind) -> TyKind {
        use ast::BinaryOp::*;
        match op {
            Add if *left == TyKind::String || *right == TyKind::String => TyKind::String,
            Add | Sub | Mul | Div | Mod | Pow => {
                if *left == TyKind::Float64 || *right == TyKind::Float64 {
                    TyKind::Float64
                } else {
                    TyKind::Int64
                }
            }
            BitAnd | BitOr | BitXor | Shl | Shr => TyKind::Int64,
            Eq | Ne | StrictEq | Lt | Gt | Le | Ge | And | Or => TyKind::Bool,
        }
    }

    // -----------------------------------------------------------------------
    // Type unification & return-type inference (Pass 1 & Pass 2)
    // -----------------------------------------------------------------------

    fn unify_list_element_types(&self, tys: &[TyKind]) -> TyKind {
        let mut saw_none = false;
        let mut acc: Option<TyKind> = None;

        for ty in tys {
            if *ty == TyKind::Any || *ty == TyKind::Void {
                return TyKind::Any;
            }
            if *ty == TyKind::None {
                saw_none = true;
                continue;
            }
            acc = Some(match acc {
                None => ty.clone(),
                Some(prev) if prev == *ty => prev,
                Some(TyKind::Int64) if *ty == TyKind::Float64 => TyKind::Float64,
                Some(TyKind::Float64) if *ty == TyKind::Int64 => TyKind::Float64,
                Some(TyKind::Class(ref a)) if matches!(ty, TyKind::Class(_)) => {
                    let TyKind::Class(ref b) = ty else {
                        unreachable!()
                    };
                    match self.common_superclass(a, b) {
                        Some(lca) => TyKind::Class(lca),
                        None => return TyKind::Any,
                    }
                }
                Some(TyKind::Nullable(ref inner))
                    if **inner == *ty || (**inner == TyKind::Float64 && *ty == TyKind::Int64) =>
                {
                    TyKind::nullable((**inner).clone())
                }
                Some(TyKind::Nullable(ref inner))
                    if **inner == TyKind::Int64 && *ty == TyKind::Float64 =>
                {
                    TyKind::nullable(TyKind::Float64)
                }
                Some(ref prev_ty)
                    if matches!(ty, TyKind::Nullable(inner) if **inner == *prev_ty) =>
                {
                    ty.clone()
                }
                Some(TyKind::Int64)
                    if matches!(ty, TyKind::Nullable(inner) if **inner == TyKind::Float64) =>
                {
                    TyKind::nullable(TyKind::Float64)
                }
                Some(TyKind::Float64)
                    if matches!(ty, TyKind::Nullable(inner) if **inner == TyKind::Int64) =>
                {
                    TyKind::nullable(TyKind::Float64)
                }
                Some(TyKind::List(ref a)) if matches!(ty, TyKind::List(_)) => {
                    let TyKind::List(ref b) = ty else {
                        unreachable!()
                    };
                    if a == b {
                        TyKind::list_of((**a).clone())
                    } else {
                        TyKind::untyped_list()
                    }
                }
                Some(_) => return TyKind::Any,
            });
        }

        match acc {
            Some(ty) if saw_none => TyKind::nullable(ty),
            Some(ty) => ty,
            None => TyKind::Any,
        }
    }

    fn try_unify_two_return_types(&self, a: &TyKind, b: &TyKind) -> Option<TyKind> {
        if a == b {
            return Some(a.clone());
        }
        if *a == TyKind::Any {
            return Some(b.clone());
        }
        if *b == TyKind::Any {
            return Some(a.clone());
        }
        match (a, b) {
            (TyKind::Int64, TyKind::Float64) | (TyKind::Float64, TyKind::Int64) => {
                Some(TyKind::Float64)
            }
            (TyKind::Class(ca), TyKind::Class(cb)) => {
                self.common_superclass(ca, cb).map(TyKind::Class)
            }
            (TyKind::None, other) | (other, TyKind::None) if *other != TyKind::Void => {
                Some(TyKind::nullable(other.clone()))
            }
            (TyKind::Nullable(inner), other) | (other, TyKind::Nullable(inner)) => {
                let unified_inner = self.try_unify_two_return_types(inner, other)?;
                Some(TyKind::nullable(unified_inner))
            }
            (TyKind::List(la), TyKind::List(lb)) => {
                if la == lb {
                    Some(TyKind::list_of((**la).clone()))
                } else if **la == TyKind::Any {
                    Some(TyKind::list_of((**lb).clone()))
                } else if **lb == TyKind::Any {
                    Some(TyKind::list_of((**la).clone()))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn unify_return_types(&self, tys: &[TyKind]) -> Option<TyKind> {
        let mut saw_none = false;
        let mut acc: Option<TyKind> = None;
        for ty in tys {
            if *ty == TyKind::Void {
                continue;
            }
            if *ty == TyKind::None {
                saw_none = true;
                continue;
            }
            acc = Some(match acc {
                None => ty.clone(),
                Some(prev) => self.try_unify_two_return_types(&prev, ty).unwrap_or(prev),
            });
        }
        match acc {
            Some(ty) if saw_none => Some(TyKind::nullable(ty)),
            Some(ty) => Some(ty),
            None if saw_none => Some(TyKind::None),
            None => None,
        }
    }

    fn collect_ast_return_spans(
        block: &ast::Block,
        value_returns: &mut Vec<Span>,
        bare_returns: &mut Vec<Span>,
    ) {
        for stmt in &block.stmts {
            match stmt {
                ast::Stmt::Return(r) => {
                    if let Some(ref val) = r.value {
                        value_returns.push(val.span);
                    } else {
                        bare_returns.push(r.span);
                    }
                }
                ast::Stmt::If(i) => {
                    Self::collect_ast_return_spans(&i.body, value_returns, bare_returns);
                    for elif in &i.elif_clauses {
                        Self::collect_ast_return_spans(&elif.body, value_returns, bare_returns);
                    }
                    if let Some(ref eb) = i.else_body {
                        Self::collect_ast_return_spans(eb, value_returns, bare_returns);
                    }
                }
                ast::Stmt::Match(m) => {
                    for arm in &m.arms {
                        let tmp_block = ast::Block {
                            stmts: vec![(*arm.body).clone()],
                            span: arm.span,
                        };
                        Self::collect_ast_return_spans(&tmp_block, value_returns, bare_returns);
                    }
                }
                ast::Stmt::While(w) => {
                    Self::collect_ast_return_spans(&w.body, value_returns, bare_returns);
                }
                ast::Stmt::For(f) => {
                    Self::collect_ast_return_spans(&f.body, value_returns, bare_returns);
                }
                ast::Stmt::Block(b) => {
                    Self::collect_ast_return_spans(b, value_returns, bare_returns);
                }
                ast::Stmt::Try(t) => {
                    Self::collect_ast_return_spans(&t.body, value_returns, bare_returns);
                    for clause in &t.except_clauses {
                        Self::collect_ast_return_spans(&clause.body, value_returns, bare_returns);
                    }
                    if let Some(ref fin) = t.finally {
                        Self::collect_ast_return_spans(fin, value_returns, bare_returns);
                    }
                }
                _ => {}
            }
        }
    }

    fn find_direct_recursive_call_span(
        block: &ast::Block,
        fn_name: &str,
        owner_class: Option<&str>,
    ) -> Option<Span> {
        for stmt in &block.stmts {
            if let Some(span) = Self::find_recursive_call_in_stmt(stmt, fn_name, owner_class) {
                return Some(span);
            }
        }
        None
    }

    fn find_recursive_call_in_stmt(
        stmt: &ast::Stmt,
        fn_name: &str,
        owner_class: Option<&str>,
    ) -> Option<Span> {
        match stmt {
            ast::Stmt::VarDecl(v) => v
                .init
                .as_ref()
                .and_then(|e| Self::find_recursive_call_in_expr(e, fn_name, owner_class)),
            ast::Stmt::Assign(a) => {
                Self::find_recursive_call_in_expr(&a.target, fn_name, owner_class)
                    .or_else(|| Self::find_recursive_call_in_expr(&a.value, fn_name, owner_class))
            }
            ast::Stmt::Expr(e) => {
                Self::find_recursive_call_in_expr(&e.expr, fn_name, owner_class)
            }
            ast::Stmt::Return(r) => r
                .value
                .as_ref()
                .and_then(|e| Self::find_recursive_call_in_expr(e, fn_name, owner_class)),
            ast::Stmt::If(i) => Self::find_recursive_call_in_expr(
                &i.condition,
                fn_name,
                owner_class,
            )
            .or_else(|| Self::find_direct_recursive_call_span(&i.body, fn_name, owner_class))
            .or_else(|| {
                for elif in &i.elif_clauses {
                    if let Some(sp) =
                        Self::find_recursive_call_in_expr(&elif.condition, fn_name, owner_class)
                            .or_else(|| {
                                Self::find_direct_recursive_call_span(
                                    &elif.body,
                                    fn_name,
                                    owner_class,
                                )
                            })
                    {
                        return Some(sp);
                    }
                }
                None
            })
            .or_else(|| {
                i.else_body
                    .as_ref()
                    .and_then(|eb| Self::find_direct_recursive_call_span(eb, fn_name, owner_class))
            }),
            ast::Stmt::While(w) => {
                Self::find_recursive_call_in_expr(&w.condition, fn_name, owner_class).or_else(
                    || Self::find_direct_recursive_call_span(&w.body, fn_name, owner_class),
                )
            }
            ast::Stmt::For(f) => {
                Self::find_recursive_call_in_expr(&f.iterable, fn_name, owner_class).or_else(|| {
                    Self::find_direct_recursive_call_span(&f.body, fn_name, owner_class)
                })
            }
            ast::Stmt::Block(b) => Self::find_direct_recursive_call_span(b, fn_name, owner_class),
            ast::Stmt::Try(t) => Self::find_direct_recursive_call_span(&t.body, fn_name, owner_class)
                .or_else(|| {
                    for clause in &t.except_clauses {
                        if let Some(sp) =
                            Self::find_direct_recursive_call_span(&clause.body, fn_name, owner_class)
                        {
                            return Some(sp);
                        }
                    }
                    None
                })
                .or_else(|| {
                    t.finally.as_ref().and_then(|fin| {
                        Self::find_direct_recursive_call_span(fin, fn_name, owner_class)
                    })
                }),
            ast::Stmt::Match(m) => Self::find_recursive_call_in_expr(
                &m.scrutinee,
                fn_name,
                owner_class,
            )
            .or_else(|| {
                for arm in &m.arms {
                    if let Some(sp) =
                        Self::find_recursive_call_in_stmt(&arm.body, fn_name, owner_class)
                    {
                        return Some(sp);
                    }
                }
                None
            }),
            ast::Stmt::Raise(r) => {
                Self::find_recursive_call_in_expr(&r.expr, fn_name, owner_class)
            }
            ast::Stmt::Giveup(g) => {
                Self::find_recursive_call_in_expr(&g.expr, fn_name, owner_class)
            }
            ast::Stmt::Yield(y) => {
                Self::find_recursive_call_in_expr(&y.expr, fn_name, owner_class)
            }
            ast::Stmt::Break(_) | ast::Stmt::Continue(_) => None,
        }
    }

    fn find_recursive_call_in_expr(
        expr: &ast::Expr,
        fn_name: &str,
        owner_class: Option<&str>,
    ) -> Option<Span> {
        match &expr.node {
            ast::ExprKind::Call { callee, args } => {
                match &callee.node {
                    ast::ExprKind::Ident(name) if owner_class.is_none() && name == fn_name => {
                        return Some(expr.span);
                    }
                    ast::ExprKind::MemberAccess { object, field } if field.node == fn_name => {
                        if let Some(cls) = owner_class {
                            let is_self = matches!(object.node, ast::ExprKind::SelfExpr);
                            let is_cls =
                                matches!(&object.node, ast::ExprKind::Ident(n) if n == cls);
                            if is_self || is_cls {
                                return Some(expr.span);
                            }
                        }
                    }
                    _ => {}
                }
                if let Some(sp) = Self::find_recursive_call_in_expr(callee, fn_name, owner_class) {
                    return Some(sp);
                }
                for a in args {
                    if let Some(sp) =
                        Self::find_recursive_call_in_expr(&a.value, fn_name, owner_class)
                    {
                        return Some(sp);
                    }
                }
                None
            }
            ast::ExprKind::BinaryOp { left, right, .. }
            | ast::ExprKind::Range {
                start: left,
                end: right,
            }
            | ast::ExprKind::ListFill {
                value: left,
                count: right,
            } => Self::find_recursive_call_in_expr(left, fn_name, owner_class)
                .or_else(|| Self::find_recursive_call_in_expr(right, fn_name, owner_class)),
            ast::ExprKind::UnaryOp { operand, .. }
            | ast::ExprKind::Grouped(operand)
            | ast::ExprKind::Await(operand)
            | ast::ExprKind::Cast { expr: operand, .. }
            | ast::ExprKind::MemberAccess {
                object: operand, ..
            } => Self::find_recursive_call_in_expr(operand, fn_name, owner_class),
            ast::ExprKind::Index { object, index } => {
                Self::find_recursive_call_in_expr(object, fn_name, owner_class).or_else(|| {
                    match index {
                        ast::IndexKind::Single(idx) => {
                            Self::find_recursive_call_in_expr(idx, fn_name, owner_class)
                        }
                        ast::IndexKind::Slice { start, end, step } => start
                            .as_ref()
                            .and_then(|e| Self::find_recursive_call_in_expr(e, fn_name, owner_class))
                            .or_else(|| {
                                end.as_ref().and_then(|e| {
                                    Self::find_recursive_call_in_expr(e, fn_name, owner_class)
                                })
                            })
                            .or_else(|| {
                                step.as_ref().and_then(|e| {
                                    Self::find_recursive_call_in_expr(e, fn_name, owner_class)
                                })
                            }),
                    }
                })
            }
            ast::ExprKind::New { args, .. } => {
                for a in args {
                    if let Some(sp) =
                        Self::find_recursive_call_in_expr(&a.value, fn_name, owner_class)
                    {
                        return Some(sp);
                    }
                }
                None
            }
            ast::ExprKind::StructLiteral { fields, .. } => {
                for f in fields {
                    if let Some(sp) =
                        Self::find_recursive_call_in_expr(&f.value, fn_name, owner_class)
                    {
                        return Some(sp);
                    }
                }
                None
            }
            ast::ExprKind::ListLiteral(elems)
            | ast::ExprKind::TupleLiteral(elems)
            | ast::ExprKind::VectorLiteral(elems) => {
                for e in elems {
                    if let Some(sp) = Self::find_recursive_call_in_expr(e, fn_name, owner_class) {
                        return Some(sp);
                    }
                }
                None
            }
            ast::ExprKind::DictLiteral(entries) => {
                for entry in entries {
                    if let Some(sp) =
                        Self::find_recursive_call_in_expr(&entry.key, fn_name, owner_class)
                            .or_else(|| {
                                Self::find_recursive_call_in_expr(&entry.value, fn_name, owner_class)
                            })
                    {
                        return Some(sp);
                    }
                }
                None
            }
            ast::ExprKind::Match { scrutinee, arms } => {
                if let Some(sp) = Self::find_recursive_call_in_expr(scrutinee, fn_name, owner_class)
                {
                    return Some(sp);
                }
                for arm in arms {
                    if let Some(sp) =
                        Self::find_recursive_call_in_expr(&arm.body, fn_name, owner_class)
                    {
                        return Some(sp);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn check_unannotated_recursion(
        &mut self,
        body: &ast::Block,
        fn_name: &str,
        owner_class: Option<&str>,
    ) {
        let mut value_returns = Vec::new();
        let mut bare_returns = Vec::new();
        Self::collect_ast_return_spans(body, &mut value_returns, &mut bare_returns);
        // Recursive void procedures with zero value-return statements are valid (`permute`, `move_disks`).
        if value_returns.is_empty() {
            return;
        }
        if let Some(rec_span) = Self::find_direct_recursive_call_span(body, fn_name, owner_class) {
            self.diagnostics.error(
                rec_span,
                format!(
                    "recursive function '{}' requires an explicit '-> ReturnType' annotation",
                    fn_name
                ),
            );
        }
    }

    fn check_explicit_return_coverage(
        &mut self,
        ast_body: &ast::Block,
        return_ty: &TyKind,
        fn_span: Span,
        fn_name: &str,
    ) {
        if matches!(return_ty, TyKind::Void | TyKind::None | TyKind::Any) {
            return;
        }
        if !Self::ast_block_has_return_or_throw(ast_body) {
            self.diagnostics.error(
                fn_span,
                format!(
                    "function '{}' declares return type '{}' but has no 'return' statement",
                    fn_name, return_ty
                ),
            );
        }
    }

    fn ast_stmt_has_return_or_throw(s: &ast::Stmt) -> bool {
        match s {
            ast::Stmt::Return(_) | ast::Stmt::Raise(_) | ast::Stmt::Giveup(_) => true,
            ast::Stmt::If(i) => {
                Self::ast_block_has_return_or_throw(&i.body)
                    || i.elif_clauses
                        .iter()
                        .any(|e| Self::ast_block_has_return_or_throw(&e.body))
                    || i.else_body
                        .as_ref()
                        .map_or(false, Self::ast_block_has_return_or_throw)
            }
            ast::Stmt::Match(m) => m
                .arms
                .iter()
                .any(|arm| Self::ast_stmt_has_return_or_throw(&arm.body)),
            ast::Stmt::While(w) => Self::ast_block_has_return_or_throw(&w.body),
            ast::Stmt::For(f) => Self::ast_block_has_return_or_throw(&f.body),
            ast::Stmt::Block(b) => Self::ast_block_has_return_or_throw(b),
            ast::Stmt::Try(t) => {
                Self::ast_block_has_return_or_throw(&t.body)
                    || t.except_clauses
                        .iter()
                        .any(|c| Self::ast_block_has_return_or_throw(&c.body))
                    || t.finally
                        .as_ref()
                        .map_or(false, Self::ast_block_has_return_or_throw)
            }
            _ => false,
        }
    }

    fn ast_block_has_return_or_throw(block: &ast::Block) -> bool {
        block.stmts.iter().any(Self::ast_stmt_has_return_or_throw)
    }

    fn validate_and_infer_unannotated_returns(
        &mut self,
        ast_body: &ast::Block,
        hir_body: &mut [HirStmt],
        fn_name: &str,
    ) -> TyKind {
        let mut value_spans = Vec::new();
        let mut bare_spans = Vec::new();
        Self::collect_ast_return_spans(ast_body, &mut value_spans, &mut bare_spans);

        if !value_spans.is_empty() && !bare_spans.is_empty() {
            self.diagnostics.error(
                bare_spans[0],
                format!(
                    "cannot mix 'return <value>' and bare 'return' in function '{}'",
                    fn_name
                ),
            );
        }

        let mut hir_tys = Vec::new();
        Self::collect_hir_return_types(hir_body, &mut hir_tys);
        if hir_tys.is_empty() {
            return TyKind::Void;
        }

        let mut acc: Option<TyKind> = None;
        for (idx, ty) in hir_tys.iter().enumerate() {
            if *ty == TyKind::Void {
                continue;
            }
            acc = match acc {
                None => Some(ty.clone()),
                Some(prev) => match self.try_unify_two_return_types(&prev, ty) {
                    Some(unified) => Some(unified),
                    None => {
                        let span = value_spans
                            .get(idx)
                            .copied()
                            .or_else(|| value_spans.last().copied())
                            .unwrap_or(ast_body.span);
                        self.diagnostics.error(
                            span,
                            format!(
                                "incompatible return types in '{}': '{}' vs '{}'",
                                fn_name, prev, ty
                            ),
                        );
                        Some(prev)
                    }
                },
            };
        }

        let inferred = acc.unwrap_or(TyKind::Void);
        self.rewrite_unannotated_returns_in_hir_stmts(hir_body, &inferred);
        inferred
    }

    pub(super) fn rewrite_unannotated_returns_in_hir_stmts(
        &self,
        hir_body: &mut [HirStmt],
        inferred: &TyKind,
    ) {
        if *inferred.non_null() == TyKind::Float64 {
            Self::coerce_int_returns_in_hir_stmts(hir_body);
        }
        if matches!(inferred, TyKind::Nullable(ref inner) if !inner.is_pointer()) {
            self.coerce_scalar_nullable_returns_in_hir_stmts(hir_body, inferred);
        }
        let target_list_elem = match inferred {
            TyKind::List(ref elem) => Some((**elem).clone()),
            TyKind::Nullable(ref inner) => match inner.as_ref() {
                TyKind::List(ref elem) => Some((**elem).clone()),
                _ => None,
            },
            _ => None,
        };
        if let Some(ref elem_ty) = target_list_elem {
            self.coerce_list_returns_in_hir_stmts(hir_body, inferred, elem_ty);
        }
    }

    fn coerce_list_returns_in_hir_stmts(
        &self,
        stmts: &mut [HirStmt],
        inferred: &TyKind,
        target_elem_ty: &TyKind,
    ) {
        for stmt in stmts {
            match stmt {
                HirStmt::Return(Some(ref mut expr)) => {
                    if *target_elem_ty != TyKind::Any {
                        if let HirExpr::ListLit { elements, elem_ty } = expr {
                            if elements.is_empty() && *elem_ty == TyKind::Any {
                                *elem_ty = target_elem_ty.clone();
                                continue;
                            }
                        }
                    }
                    let expr_ty = expr.ty();
                    if expr_ty != *inferred && self.is_assignable_to(&expr_ty, inferred) {
                        let old = std::mem::replace(expr, HirExpr::NoneLit);
                        *expr = self.coerce_expr_to(old.clone(), inferred).unwrap_or(old);
                    }
                }
                HirStmt::If {
                    then_body,
                    elif_branches,
                    else_body,
                    ..
                } => {
                    self.coerce_list_returns_in_hir_stmts(then_body, inferred, target_elem_ty);
                    for (_, branch_body) in elif_branches {
                        self.coerce_list_returns_in_hir_stmts(
                            branch_body,
                            inferred,
                            target_elem_ty,
                        );
                    }
                    self.coerce_list_returns_in_hir_stmts(else_body, inferred, target_elem_ty);
                }
                HirStmt::While { body, .. }
                | HirStmt::For { body, .. }
                | HirStmt::ForRange { body, .. } => {
                    self.coerce_list_returns_in_hir_stmts(body, inferred, target_elem_ty);
                }
                HirStmt::Try {
                    body,
                    except_body,
                    finally_body,
                    ..
                } => {
                    self.coerce_list_returns_in_hir_stmts(body, inferred, target_elem_ty);
                    self.coerce_list_returns_in_hir_stmts(except_body, inferred, target_elem_ty);
                    self.coerce_list_returns_in_hir_stmts(finally_body, inferred, target_elem_ty);
                }
                HirStmt::Match { arms, .. } => {
                    for arm in arms {
                        self.coerce_list_returns_in_hir_stmts(
                            &mut arm.body,
                            inferred,
                            target_elem_ty,
                        );
                    }
                }
                _ => {}
            }
        }
    }

    fn coerce_scalar_nullable_returns_in_hir_stmts(
        &self,
        stmts: &mut [HirStmt],
        target_ty: &TyKind,
    ) {
        for stmt in stmts {
            match stmt {
                HirStmt::Return(Some(ref mut expr)) => {
                    if expr.ty() != *target_ty {
                        let old = std::mem::replace(expr, HirExpr::NoneLit);
                        *expr = self.coerce_expr_to(old.clone(), target_ty).unwrap_or(old);
                    }
                }
                HirStmt::If {
                    then_body,
                    elif_branches,
                    else_body,
                    ..
                } => {
                    self.coerce_scalar_nullable_returns_in_hir_stmts(then_body, target_ty);
                    for (_, branch_body) in elif_branches {
                        self.coerce_scalar_nullable_returns_in_hir_stmts(branch_body, target_ty);
                    }
                    self.coerce_scalar_nullable_returns_in_hir_stmts(else_body, target_ty);
                }
                HirStmt::While { body, .. }
                | HirStmt::For { body, .. }
                | HirStmt::ForRange { body, .. } => {
                    self.coerce_scalar_nullable_returns_in_hir_stmts(body, target_ty);
                }
                HirStmt::Try {
                    body,
                    except_body,
                    finally_body,
                    ..
                } => {
                    self.coerce_scalar_nullable_returns_in_hir_stmts(body, target_ty);
                    self.coerce_scalar_nullable_returns_in_hir_stmts(except_body, target_ty);
                    self.coerce_scalar_nullable_returns_in_hir_stmts(finally_body, target_ty);
                }
                HirStmt::Match { arms, .. } => {
                    for arm in arms {
                        self.coerce_scalar_nullable_returns_in_hir_stmts(&mut arm.body, target_ty);
                    }
                }
                _ => {}
            }
        }
    }

    fn coerce_int_returns_in_hir_stmts(stmts: &mut [HirStmt]) {
        for stmt in stmts {
            match stmt {
                HirStmt::Return(Some(ref mut expr)) => {
                    if expr.ty() == TyKind::Int64 {
                        let old = std::mem::replace(expr, HirExpr::NoneLit);
                        *expr = Self::promote_hir_to_float(old, TyKind::Int64);
                    }
                }
                HirStmt::If {
                    then_body,
                    elif_branches,
                    else_body,
                    ..
                } => {
                    Self::coerce_int_returns_in_hir_stmts(then_body);
                    for (_, branch_body) in elif_branches {
                        Self::coerce_int_returns_in_hir_stmts(branch_body);
                    }
                    Self::coerce_int_returns_in_hir_stmts(else_body);
                }
                HirStmt::While { body, .. }
                | HirStmt::For { body, .. }
                | HirStmt::ForRange { body, .. } => {
                    Self::coerce_int_returns_in_hir_stmts(body);
                }
                HirStmt::Try {
                    body,
                    except_body,
                    finally_body,
                    ..
                } => {
                    Self::coerce_int_returns_in_hir_stmts(body);
                    Self::coerce_int_returns_in_hir_stmts(except_body);
                    Self::coerce_int_returns_in_hir_stmts(finally_body);
                }
                HirStmt::Match { arms, .. } => {
                    for arm in arms {
                        Self::coerce_int_returns_in_hir_stmts(&mut arm.body);
                    }
                }
                _ => {}
            }
        }
    }

    fn collect_hir_return_types(stmts: &[HirStmt], out: &mut Vec<TyKind>) {
        for stmt in stmts {
            match stmt {
                HirStmt::Return(Some(expr)) => out.push(expr.ty()),
                HirStmt::If {
                    then_body,
                    elif_branches,
                    else_body,
                    ..
                } => {
                    Self::collect_hir_return_types(then_body, out);
                    for (_, branch_body) in elif_branches {
                        Self::collect_hir_return_types(branch_body, out);
                    }
                    Self::collect_hir_return_types(else_body, out);
                }
                HirStmt::While { body, .. }
                | HirStmt::For { body, .. }
                | HirStmt::ForRange { body, .. } => {
                    Self::collect_hir_return_types(body, out);
                }
                HirStmt::Try {
                    body,
                    except_body,
                    finally_body,
                    ..
                } => {
                    Self::collect_hir_return_types(body, out);
                    Self::collect_hir_return_types(except_body, out);
                    Self::collect_hir_return_types(finally_body, out);
                }
                HirStmt::Match { arms, .. } => {
                    for arm in arms {
                        Self::collect_hir_return_types(&arm.body, out);
                    }
                }
                _ => {}
            }
        }
    }

    pub(super) fn infer_hir_body_return_ty(&self, stmts: &[HirStmt]) -> TyKind {
        let mut tys = Vec::new();
        Self::collect_hir_return_types(stmts, &mut tys);
        self.unify_return_types(&tys).unwrap_or(TyKind::Void)
    }

    // -----------------------------------------------------------------------
    // Pass 1 AST-level field & return-type inference helpers
    // -----------------------------------------------------------------------

    fn resolve_or_infer_field_type(
        &mut self,
        owner_name: &str,
        is_structure: bool,
        f: &ast::FieldDecl,
        known_fields: &HashMap<String, TyKind>,
        top_level_env: &HashMap<String, TyKind>,
    ) -> TyKind {
        if is_structure && f.is_weak {
            self.diagnostics.error(
                f.span,
                format!(
                    "value struct '{}' cannot declare weak field '{}'; use 'class' for reference graphs with weak edges",
                    owner_name, f.name.node
                ),
            );
            return f
                .type_ann
                .as_ref()
                .and_then(|tr| self.try_resolve_type_quiet(tr))
                .map(|t| {
                    if t.is_nullable() {
                        t
                    } else {
                        TyKind::nullable(t)
                    }
                })
                .unwrap_or(TyKind::Any);
        }

        if let Some(ref ty_ref) = f.type_ann {
            let diag_before = self.diagnostics.diagnostics.len();
            let mut resolved = self.resolve_type(ty_ref);
            let had_resolve_err = self.diagnostics.diagnostics.len() > diag_before;
            if f.is_weak && !had_resolve_err {
                if let Err(err) = self.is_valid_weak_target_ty(&resolved) {
                    let err_span = if ty_ref.span.start > 0 || ty_ref.span.end > 0 {
                        ty_ref.span
                    } else {
                        f.span
                    };
                    if let Some(recovered) =
                        self.emit_weak_target_diagnostic(err, &f.name.node, true, err_span)
                    {
                        resolved = recovered;
                    }
                }
            }
            return resolved;
        }
        let Some(ref default_expr) = f.default else {
            self.diagnostics.error(
                f.span,
                "field declaration requires a type annotation or default value".to_string(),
            );
            return if f.is_weak {
                TyKind::Any
            } else {
                TyKind::Int64
            };
        };
        if let Some(raw_ty) = self.infer_ast_expr_ty(
            default_expr,
            top_level_env,
            Some(owner_name),
            Some(known_fields),
        ) {
            if raw_ty != TyKind::Void && raw_ty != TyKind::None {
                let mut ty = self.adjust_inferred_weak_ty(raw_ty, f.is_weak);
                if f.is_weak {
                    if let Err(err) = self.is_valid_weak_target_ty(&ty) {
                        if let Some(recovered) =
                            self.emit_weak_target_diagnostic(err, &f.name.node, true, f.span)
                        {
                            ty = recovered;
                        }
                    }
                }
                return ty;
            }
        }
        self.diagnostics.error(
            f.span,
            format!(
                "cannot infer type for field '{}' in '{}'; add a type annotation",
                f.name.node, owner_name
            ),
        );
        if f.is_weak {
            TyKind::Any
        } else {
            TyKind::Int64
        }
    }

    fn infer_block_return_ty_pass1(
        &mut self,
        block: &ast::Block,
        env: &mut HashMap<String, TyKind>,
        owner_class: Option<&str>,
    ) -> Option<TyKind> {
        let mut out = Vec::new();
        let mut weak_vars = HashSet::new();
        self.collect_block_return_tys_pass1(block, env, &mut weak_vars, owner_class, &mut out);
        self.unify_return_types(&out)
    }

    fn collect_block_return_tys_pass1(
        &mut self,
        block: &ast::Block,
        env: &mut HashMap<String, TyKind>,
        weak_vars: &mut HashSet<String>,
        owner_class: Option<&str>,
        out: &mut Vec<TyKind>,
    ) {
        for stmt in &block.stmts {
            match stmt {
                ast::Stmt::VarDecl(v) => {
                    let ty = if let Some(ref tr) = v.type_ann {
                        Some(self.resolve_type(tr))
                    } else if let Some(ref init) = v.init {
                        self.infer_ast_expr_ty(init, env, owner_class, None)
                            .map(|t| self.adjust_inferred_weak_ty(t, v.is_weak))
                    } else {
                        None
                    };
                    if v.is_weak {
                        weak_vars.insert(v.name.node.clone());
                    } else {
                        weak_vars.remove(&v.name.node);
                    }
                    if let Some(ty) = ty {
                        env.insert(v.name.node.clone(), ty);
                    }
                }
                ast::Stmt::Return(r) => {
                    if let Some(ref val) = r.value {
                        if let Some(ty) = self.infer_ast_expr_ty(val, env, owner_class, None) {
                            out.push(ty);
                        }
                    }
                }
                ast::Stmt::If(i) => {
                    let guard = Self::extract_null_guard_env(&i.condition, env, weak_vars);
                    let mut then_env = env.clone();
                    let mut then_weak = weak_vars.clone();
                    for name in &guard.when_true_non_null {
                        if let Some(t) = then_env.get(name).cloned() {
                            then_env.insert(name.clone(), t.non_null().clone());
                        }
                    }
                    self.collect_block_return_tys_pass1(
                        &i.body,
                        &mut then_env,
                        &mut then_weak,
                        owner_class,
                        out,
                    );

                    let mut false_env = env.clone();
                    for name in &guard.when_false_non_null {
                        if let Some(t) = false_env.get(name).cloned() {
                            false_env.insert(name.clone(), t.non_null().clone());
                        }
                    }
                    for elif in &i.elif_clauses {
                        let mut elif_env = false_env.clone();
                        let mut elif_weak = weak_vars.clone();
                        self.collect_block_return_tys_pass1(
                            &elif.body,
                            &mut elif_env,
                            &mut elif_weak,
                            owner_class,
                            out,
                        );
                    }
                    if let Some(ref eb) = i.else_body {
                        let mut else_env = false_env.clone();
                        let mut else_weak = weak_vars.clone();
                        self.collect_block_return_tys_pass1(
                            eb,
                            &mut else_env,
                            &mut else_weak,
                            owner_class,
                            out,
                        );
                    }
                }
                ast::Stmt::While(w) => {
                    let mut inner_env = env.clone();
                    let mut inner_weak = weak_vars.clone();
                    self.collect_block_return_tys_pass1(
                        &w.body,
                        &mut inner_env,
                        &mut inner_weak,
                        owner_class,
                        out,
                    );
                }
                ast::Stmt::For(f) => {
                    let mut inner_env = env.clone();
                    let mut inner_weak = weak_vars.clone();
                    let iter_ty = self.infer_ast_expr_ty(&f.iterable, env, owner_class, None);
                    let var_ty = match iter_ty {
                        Some(TyKind::List(elem)) => *elem,
                        Some(TyKind::Vector | TyKind::Tensor) => TyKind::Float64,
                        Some(TyKind::String) => TyKind::String,
                        _ => TyKind::Int64,
                    };
                    inner_weak.remove(&f.var.node);
                    inner_env.insert(f.var.node.clone(), var_ty);
                    self.collect_block_return_tys_pass1(
                        &f.body,
                        &mut inner_env,
                        &mut inner_weak,
                        owner_class,
                        out,
                    );
                }
                ast::Stmt::Block(b) => {
                    let mut inner_env = env.clone();
                    let mut inner_weak = weak_vars.clone();
                    self.collect_block_return_tys_pass1(
                        b,
                        &mut inner_env,
                        &mut inner_weak,
                        owner_class,
                        out,
                    );
                }
                ast::Stmt::Match(m) => {
                    for arm in &m.arms {
                        let mut arm_env = env.clone();
                        let mut arm_weak = weak_vars.clone();
                        if let ast::MatchPattern::EnumVariant {
                            enum_name,
                            variant_name,
                            bindings,
                            ..
                        } = &arm.pattern
                        {
                            if let Some(def) = self.enum_defs.get(&enum_name.node) {
                                if let Some(v) =
                                    def.variants.iter().find(|v| v.name == variant_name.node)
                                {
                                    for (b, ty) in bindings.iter().zip(v.payload_tys.iter()) {
                                        if b.node != "_" {
                                            arm_weak.remove(&b.node);
                                            arm_env.insert(b.node.clone(), ty.clone());
                                        }
                                    }
                                }
                            }
                        }
                        let tmp_block = ast::Block {
                            stmts: vec![(*arm.body).clone()],
                            span: arm.span,
                        };
                        self.collect_block_return_tys_pass1(
                            &tmp_block,
                            &mut arm_env,
                            &mut arm_weak,
                            owner_class,
                            out,
                        );
                    }
                }
                ast::Stmt::Try(t) => {
                    let mut inner_env = env.clone();
                    let mut inner_weak = weak_vars.clone();
                    self.collect_block_return_tys_pass1(
                        &t.body,
                        &mut inner_env,
                        &mut inner_weak,
                        owner_class,
                        out,
                    );
                    for clause in &t.except_clauses {
                        let mut exc_env = env.clone();
                        let mut exc_weak = weak_vars.clone();
                        if let Some(ref name) = clause.name {
                            exc_weak.remove(&name.node);
                            exc_env.insert(name.node.clone(), TyKind::String);
                        }
                        self.collect_block_return_tys_pass1(
                            &clause.body,
                            &mut exc_env,
                            &mut exc_weak,
                            owner_class,
                            out,
                        );
                    }
                    if let Some(ref fin) = t.finally {
                        let mut fin_env = env.clone();
                        let mut fin_weak = weak_vars.clone();
                        self.collect_block_return_tys_pass1(
                            fin,
                            &mut fin_env,
                            &mut fin_weak,
                            owner_class,
                            out,
                        );
                    }
                }
                _ => {}
            }
        }
    }

    fn extract_null_guard_env(
        cond: &ast::Expr,
        env: &HashMap<String, TyKind>,
        weak_vars: &HashSet<String>,
    ) -> NullGuard {
        let unwrapped = Self::unwrap_grouped(cond);
        let mut guard = NullGuard::default();
        if let ast::ExprKind::BinaryOp { op, left, right } = &unwrapped.node {
            let l = Self::unwrap_grouped(left);
            let r = Self::unwrap_grouped(right);
            if let (ast::ExprKind::Ident(name), ast::ExprKind::NoneLiteral)
            | (ast::ExprKind::NoneLiteral, ast::ExprKind::Ident(name)) = (&l.node, &r.node)
            {
                if !weak_vars.contains(name) && env.get(name).map_or(false, |t| t.is_nullable()) {
                    match op {
                        ast::BinaryOp::Ne => {
                            guard.when_true_non_null.insert(name.clone());
                        }
                        ast::BinaryOp::Eq | ast::BinaryOp::StrictEq => {
                            guard.when_false_non_null.insert(name.clone());
                        }
                        _ => {}
                    }
                }
            }
        }
        guard
    }

    fn infer_ast_expr_ty(
        &mut self,
        expr: &ast::Expr,
        env: &HashMap<String, TyKind>,
        owner_class: Option<&str>,
        known_fields: Option<&HashMap<String, TyKind>>,
    ) -> Option<TyKind> {
        match &expr.node {
            ast::ExprKind::IntLiteral(_) | ast::ExprKind::CharLiteral(_) => Some(TyKind::Int64),
            ast::ExprKind::FloatLiteral(_) | ast::ExprKind::HighPrecLiteral(_) => {
                Some(TyKind::Float64)
            }
            ast::ExprKind::BoolLiteral(_) => Some(TyKind::Bool),
            ast::ExprKind::StringLiteral(_) => Some(TyKind::String),
            ast::ExprKind::NoneLiteral => Some(TyKind::None),
            ast::ExprKind::ListLiteral(elems) => {
                if elems.is_empty() {
                    Some(TyKind::untyped_list())
                } else {
                    let mut elem_tys = Vec::with_capacity(elems.len());
                    for e in elems {
                        elem_tys.push(
                            self.infer_ast_expr_ty(e, env, owner_class, known_fields)
                                .unwrap_or(TyKind::Any),
                        );
                    }
                    Some(TyKind::list_of(self.unify_list_element_types(&elem_tys)))
                }
            }
            ast::ExprKind::ListFill { value, .. } => {
                let elem_ty = self
                    .infer_ast_expr_ty(value, env, owner_class, known_fields)
                    .filter(|t| *t != TyKind::None && *t != TyKind::Void)
                    .unwrap_or(TyKind::Any);
                Some(TyKind::list_of(elem_ty))
            }
            ast::ExprKind::TupleLiteral(_) => Some(TyKind::Tuple),
            ast::ExprKind::DictLiteral(_) => Some(TyKind::Dict),
            ast::ExprKind::VectorLiteral(_) => Some(TyKind::Vector),
            ast::ExprKind::Range { .. } => Some(TyKind::Iterator),
            ast::ExprKind::New { type_ref, .. } => Some(self.resolve_type(type_ref)),
            ast::ExprKind::StructLiteral { type_name, .. } => {
                if type_name.len() == 1 && self.classes.contains_key(&type_name[0].node) {
                    Some(TyKind::Class(type_name[0].node.clone()))
                } else {
                    None
                }
            }
            ast::ExprKind::SelfExpr => owner_class.map(|c| TyKind::Class(c.to_string())),
            ast::ExprKind::AnonFunction { .. } | ast::ExprKind::ArrowFunction { .. } => {
                Some(TyKind::Closure)
            }
            ast::ExprKind::Grouped(inner) => {
                self.infer_ast_expr_ty(inner, env, owner_class, known_fields)
            }
            ast::ExprKind::Cast { target_type, .. } => Some(self.resolve_type(target_type)),
            ast::ExprKind::Ident(name) => env
                .get(name)
                .cloned()
                .or_else(|| self.lookup_var(name))
                .or_else(|| self.module_consts.get(name).map(|c| c.ty.clone())),
            ast::ExprKind::UnaryOp { op, operand } => match op {
                ast::UnaryOp::Not => Some(TyKind::Bool),
                ast::UnaryOp::BitNot => Some(TyKind::Int64),
                ast::UnaryOp::Neg => {
                    self.infer_ast_expr_ty(operand, env, owner_class, known_fields)
                }
            },
            ast::ExprKind::BinaryOp { op, left, right } => {
                use ast::BinaryOp::*;
                if matches!(op, Eq | Ne | StrictEq | Lt | Gt | Le | Ge | And | Or) {
                    return Some(TyKind::Bool);
                }
                let lty = self.infer_ast_expr_ty(left, env, owner_class, known_fields);
                let rty = self.infer_ast_expr_ty(right, env, owner_class, known_fields);
                if *op == Add && (lty == Some(TyKind::String) || rty == Some(TyKind::String)) {
                    return Some(TyKind::String);
                }
                if lty == Some(TyKind::Float64) || rty == Some(TyKind::Float64) {
                    return Some(TyKind::Float64);
                }
                match (lty, rty) {
                    (Some(l), Some(r)) if l != TyKind::Void && r != TyKind::Void => {
                        Some(self.binary_result_type(*op, &l, &r))
                    }
                    (Some(l), None) if l != TyKind::Void => {
                        Some(self.binary_result_type(*op, &l, &TyKind::Int64))
                    }
                    (None, Some(r)) if r != TyKind::Void => {
                        Some(self.binary_result_type(*op, &TyKind::Int64, &r))
                    }
                    _ => None,
                }
            }
            ast::ExprKind::MemberAccess { object, field } => match &object.node {
                ast::ExprKind::Ident(name)
                    if !env.contains_key(name)
                        && !self.is_local_or_captured_var(name)
                        && self.enums.contains_key(name) =>
                {
                    if self.enum_defs.get(name).map_or(false, |d| d.has_payload) {
                        Some(TyKind::Enum(name.clone()))
                    } else {
                        Some(TyKind::Int64)
                    }
                }
                ast::ExprKind::Ident(name)
                    if !env.contains_key(name)
                        && !self.is_local_or_captured_var(name)
                        && !self.classes.contains_key(name)
                        && self.qualified_module_consts.contains_key(name) =>
                {
                    self.qualified_module_consts
                        .get(name)
                        .and_then(|q| q.get(&field.node))
                        .map(|c| c.ty.clone())
                }
                ast::ExprKind::SelfExpr => {
                    if let Some(kf) = known_fields {
                        if let Some(ty) = kf.get(&field.node) {
                            return Some(ty.clone());
                        }
                    }
                    let cls_name = owner_class?;
                    let info = self.classes.get(cls_name)?;
                    info.fields
                        .iter()
                        .find(|(n, _, _)| n == &field.node)
                        .map(|(_, ty, _)| ty.clone())
                }
                _ => {
                    let obj_ty = self.infer_ast_expr_ty(object, env, owner_class, known_fields)?;
                    let cls_name = obj_ty.non_null().class_name()?;
                    let info = self.classes.get(cls_name)?;
                    info.fields
                        .iter()
                        .find(|(n, _, _)| n == &field.node)
                        .map(|(_, ty, _)| ty.clone())
                }
            },
            ast::ExprKind::Index { object, index } => {
                let obj_ty = self.infer_ast_expr_ty(object, env, owner_class, known_fields)?;
                match index {
                    ast::IndexKind::Slice { .. } => Some(obj_ty),
                    ast::IndexKind::Single(_) => Some(Self::index_get_ret_ty(&obj_ty)),
                }
            }
            ast::ExprKind::Call { callee, args } => match &Self::unwrap_grouped(callee).node {
                ast::ExprKind::Ident(name) => {
                    if matches!(
                        env.get(name),
                        None | Some(TyKind::Closure | TyKind::Func { .. } | TyKind::Any)
                    ) {
                        if let Some(TyKind::Func { ret, .. }) = env.get(name) {
                            return if **ret != TyKind::Void {
                                Some((**ret).clone())
                            } else {
                                None
                            };
                        }
                        let const_ret = self
                            .module_const_closure_sigs
                            .get(name)
                            .and_then(|(_, r)| r.clone())
                            .or_else(|| {
                                self.module_consts
                                    .get(name)
                                    .and_then(|c| c.closure_ret_ty.clone())
                            });
                        if let Some(ret_ty) = const_ret {
                            return if ret_ty != TyKind::Void {
                                Some(ret_ty)
                            } else {
                                None
                            };
                        }
                        if self.module_consts.get(name).map_or(false, |c| {
                            matches!(c.ty, TyKind::Closure | TyKind::Func { .. })
                        }) {
                            return Some(TyKind::Int64);
                        }
                    }
                    match name.as_str() {
                        "print" | "append" => Some(TyKind::Void),
                        "str" | "type" => Some(TyKind::String),
                        "len" | "int" => Some(TyKind::Int64),
                        "float" => Some(TyKind::Float64),
                        "range" => Some(TyKind::Iterator),
                        "run_task" => {
                            if let Some(first_arg) = args.first() {
                                if let ast::ExprKind::Call {
                                    callee: inner_callee,
                                    ..
                                } = &first_arg.value.node
                                {
                                    if let ast::ExprKind::Ident(fn_name) = &inner_callee.node {
                                        if let Some(sig) = self.functions.get(fn_name) {
                                            if sig.is_async && sig.return_ty != TyKind::Void {
                                                return Some(sig.return_ty.clone());
                                            }
                                        }
                                    }
                                }
                            }
                            Some(TyKind::Int64)
                        }
                        _ => {
                            if let Some(sig) = self.functions.get(name) {
                                let ty = if sig.is_async {
                                    TyKind::Task
                                } else {
                                    sig.return_ty.clone()
                                };
                                return if ty != TyKind::Void { Some(ty) } else { None };
                            }
                            if is_stdlib_intrinsic(name) {
                                let arg_tys: Vec<Option<TyKind>> = args
                                    .iter()
                                    .map(|a| {
                                        self.infer_ast_expr_ty(
                                            &a.value,
                                            env,
                                            owner_class,
                                            known_fields,
                                        )
                                    })
                                    .collect();
                                return Self::infer_stdlib_intrinsic_return_ty(name, &arg_tys);
                            }
                            if !env.contains_key(name)
                                && !self.is_local_or_captured_var(name)
                                && self.classes.contains_key(name)
                            {
                                return Some(TyKind::Class(name.clone()));
                            }
                            None
                        }
                    }
                }
                ast::ExprKind::MemberAccess { object, field } => {
                    if let ast::ExprKind::Ident(name) = &object.node {
                        if name == "super"
                            && !env.contains_key("super")
                            && !self.is_local_or_captured_var("super")
                        {
                            if let Some(cls_name) = owner_class {
                                if let Some(base_name) = self
                                    .classes
                                    .get(cls_name)
                                    .and_then(|ci| ci.super_class.as_deref())
                                {
                                    if let Some(base_info) = self.classes.get(base_name) {
                                        if let Some(ty) = base_info.methods.get(&field.node) {
                                            if *ty != TyKind::Void {
                                                return Some(ty.clone());
                                            }
                                        }
                                    }
                                }
                            }
                            return None;
                        }
                        if !env.contains_key(name) && !self.is_local_or_captured_var(name) {
                            if let Some(info) = self.classes.get(name) {
                                if let Some(ty) = info.static_methods.get(&field.node) {
                                    if *ty != TyKind::Void {
                                        return Some(ty.clone());
                                    }
                                }
                            } else if let Some(def) = self.enum_defs.get(name) {
                                if def.has_payload {
                                    return Some(TyKind::Enum(name.clone()));
                                }
                                return Some(TyKind::Int64);
                            } else if !self.enums.contains_key(name) {
                                if let Some(cinfo) = self
                                    .qualified_module_consts
                                    .get(name)
                                    .and_then(|q| q.get(&field.node))
                                {
                                    if let Some(ref ret_ty) = cinfo.closure_ret_ty {
                                        return if *ret_ty != TyKind::Void {
                                            Some(ret_ty.clone())
                                        } else {
                                            None
                                        };
                                    }
                                    if matches!(
                                        cinfo.ty,
                                        TyKind::Closure | TyKind::Func { .. } | TyKind::Any
                                    ) {
                                        return Some(TyKind::Int64);
                                    }
                                }
                            }
                        }
                    }
                    let obj_ty = if matches!(object.node, ast::ExprKind::SelfExpr) {
                        owner_class.map(|s| TyKind::Class(s.to_string()))
                    } else {
                        self.infer_ast_expr_ty(object, env, owner_class, known_fields)
                    };
                    if obj_ty == Some(TyKind::String) {
                        match field.node.as_str() {
                            "byte_len" | "byte_at" => return Some(TyKind::Int64),
                            "byte_slice" => return Some(TyKind::String),
                            _ => {}
                        }
                    }
                    if let Some(cls_name) =
                        obj_ty.as_ref().and_then(|t| t.non_null().class_name())
                    {
                        if let Some(info) = self.classes.get(cls_name) {
                            if let Some(ty) = info.methods.get(&field.node) {
                                if *ty != TyKind::Void {
                                    return Some(ty.clone());
                                }
                            } else if let Some((_, fty, _)) =
                                info.fields.iter().find(|(n, _, _)| n == &field.node)
                            {
                                match fty {
                                    TyKind::Func { ret, .. } if **ret != TyKind::Void => {
                                        return Some((**ret).clone());
                                    }
                                    TyKind::Closure => return Some(TyKind::Int64),
                                    _ => {}
                                }
                            }
                        }
                    }
                    None
                }
                _ => match &Self::unwrap_grouped(callee).node {
                    ast::ExprKind::AnonFunction {
                        return_type: Some(rt),
                        ..
                    } => {
                        let ty = self.resolve_type(rt);
                        if ty != TyKind::Void { Some(ty) } else { None }
                    }
                    ast::ExprKind::ArrowFunction { body, .. } => {
                        self.infer_ast_expr_ty(body, env, owner_class, known_fields)
                    }
                    _ => None,
                },
            },
            ast::ExprKind::Match { arms, .. } => {
                let mut arm_tys = Vec::new();
                for arm in arms {
                    let mut arm_env = env.clone();
                    if let ast::MatchPattern::EnumVariant {
                        enum_name,
                        variant_name,
                        bindings,
                        ..
                    } = &arm.pattern
                    {
                        if let Some(def) = self.enum_defs.get(&enum_name.node) {
                            if let Some(v) =
                                def.variants.iter().find(|v| v.name == variant_name.node)
                            {
                                for (b, ty) in bindings.iter().zip(v.payload_tys.iter()) {
                                    if b.node != "_" {
                                        arm_env.insert(b.node.clone(), ty.clone());
                                    }
                                }
                            }
                        }
                    }
                    if let Some(ty) =
                        self.infer_ast_expr_ty(&arm.body, &arm_env, owner_class, known_fields)
                    {
                        arm_tys.push(ty);
                    }
                }
                self.unify_return_types(&arm_tys)
            }
            ast::ExprKind::Await(inner) => {
                if let ast::ExprKind::Call { callee, .. } = &inner.node {
                    if let ast::ExprKind::Ident(fn_name) = &callee.node {
                        if let Some(sig) = self.functions.get(fn_name) {
                            if sig.is_async && sig.return_ty != TyKind::Void {
                                return Some(sig.return_ty.clone());
                            }
                        }
                    }
                }
                Some(TyKind::Int64)
            }
        }
    }

    fn infer_stdlib_intrinsic_return_ty(
        name: &str,
        arg_tys: &[Option<TyKind>],
    ) -> Option<TyKind> {
        match name {
            "abs" => match arg_tys.first().and_then(|t| t.as_ref()) {
                Some(TyKind::Float64) => Some(TyKind::Float64),
                _ => Some(TyKind::Int64),
            },
            "min" | "max" => {
                let has_float = arg_tys
                    .iter()
                    .any(|t| matches!(t, Some(TyKind::Float64)));
                if has_float {
                    Some(TyKind::Float64)
                } else {
                    Some(TyKind::Int64)
                }
            }
            _ => stdlib_intrinsic_return_ty(name).filter(|ty| *ty != TyKind::Void),
        }
    }

    // -----------------------------------------------------------------------
    // Literal parsing & unescaping
    // -----------------------------------------------------------------------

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

    pub(super) fn unescape_string(&self, s: &str) -> String {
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
                    Some('b') => result.push('\x08'),
                    Some('f') => result.push('\x0c'),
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

    pub(super) fn unescape_char(&self, s: &str) -> char {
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
                Some('b') => '\x08',
                Some('f') => '\x0c',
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
}

fn upgrade_imported_virtual_calls_in_stmts(
    stmts: &mut [HirStmt],
    roots: &HashMap<String, Vec<HirVtableSlot>>,
) {
    for stmt in stmts {
        match stmt {
            HirStmt::Let { init, .. } | HirStmt::LetWeak { init, .. } => {
                upgrade_imported_virtual_calls_in_expr(init, roots);
            }
            HirStmt::Assign { value, .. }
            | HirStmt::CaptureSet { value, .. }
            | HirStmt::ModuleConstInit { value, .. } => {
                upgrade_imported_virtual_calls_in_expr(value, roots);
            }
            HirStmt::FieldAssign { object, value, .. } => {
                upgrade_imported_virtual_calls_in_expr(object, roots);
                upgrade_imported_virtual_calls_in_expr(value, roots);
            }
            HirStmt::IndexAssign {
                object,
                index,
                value,
                ..
            } => {
                upgrade_imported_virtual_calls_in_expr(object, roots);
                upgrade_imported_virtual_calls_in_expr(index, roots);
                upgrade_imported_virtual_calls_in_expr(value, roots);
            }
            HirStmt::If {
                cond,
                then_body,
                elif_branches,
                else_body,
            } => {
                upgrade_imported_virtual_calls_in_expr(cond, roots);
                upgrade_imported_virtual_calls_in_stmts(then_body, roots);
                for (ec, eb) in elif_branches {
                    upgrade_imported_virtual_calls_in_expr(ec, roots);
                    upgrade_imported_virtual_calls_in_stmts(eb, roots);
                }
                upgrade_imported_virtual_calls_in_stmts(else_body, roots);
            }
            HirStmt::Match {
                scrutinee, arms, ..
            } => {
                upgrade_imported_virtual_calls_in_expr(scrutinee, roots);
                for arm in arms {
                    upgrade_imported_virtual_calls_in_stmts(&mut arm.body, roots);
                }
            }
            HirStmt::While { cond, body } => {
                upgrade_imported_virtual_calls_in_expr(cond, roots);
                upgrade_imported_virtual_calls_in_stmts(body, roots);
            }
            HirStmt::For { iterable, body, .. } => {
                upgrade_imported_virtual_calls_in_expr(iterable, roots);
                upgrade_imported_virtual_calls_in_stmts(body, roots);
            }
            HirStmt::ForRange {
                start,
                stop,
                step,
                body,
                ..
            } => {
                upgrade_imported_virtual_calls_in_expr(start, roots);
                upgrade_imported_virtual_calls_in_expr(stop, roots);
                upgrade_imported_virtual_calls_in_expr(step, roots);
                upgrade_imported_virtual_calls_in_stmts(body, roots);
            }
            HirStmt::Return(Some(e))
            | HirStmt::Expr(e)
            | HirStmt::Raise { expr: e }
            | HirStmt::Giveup { expr: e }
            | HirStmt::Yield { expr: e, .. } => {
                upgrade_imported_virtual_calls_in_expr(e, roots);
            }
            HirStmt::Print { args } => {
                for a in args {
                    upgrade_imported_virtual_calls_in_expr(a, roots);
                }
            }
            HirStmt::Try {
                body,
                except_body,
                finally_body,
                ..
            } => {
                upgrade_imported_virtual_calls_in_stmts(body, roots);
                upgrade_imported_virtual_calls_in_stmts(except_body, roots);
                upgrade_imported_virtual_calls_in_stmts(finally_body, roots);
            }
            HirStmt::Return(None) | HirStmt::Break | HirStmt::Continue => {}
        }
    }
}

fn upgrade_imported_virtual_calls_in_expr(
    expr: &mut HirExpr,
    roots: &HashMap<String, Vec<HirVtableSlot>>,
) {
    match expr {
        HirExpr::Binary { left, right, .. } => {
            upgrade_imported_virtual_calls_in_expr(left, roots);
            upgrade_imported_virtual_calls_in_expr(right, roots);
        }
        HirExpr::Unary { operand, .. } => {
            upgrade_imported_virtual_calls_in_expr(operand, roots);
        }
        HirExpr::Call { args, .. }
        | HirExpr::NewObject { args, .. }
        | HirExpr::StaticCall { args, .. }
        | HirExpr::RuntimeIntrinsic { args, .. } => {
            for a in args {
                upgrade_imported_virtual_calls_in_expr(a, roots);
            }
        }
        HirExpr::PrintCall { arg, .. }
        | HirExpr::StrCall { arg, .. }
        | HirExpr::LenCall { arg, .. }
        | HirExpr::StrFromBoolCall { arg }
        | HirExpr::TypeOfCall { arg, .. }
        | HirExpr::IntCastCall { arg, .. }
        | HirExpr::FloatCastCall { arg, .. } => {
            upgrade_imported_virtual_calls_in_expr(arg, roots);
        }
        HirExpr::FieldGet { object, .. } => {
            upgrade_imported_virtual_calls_in_expr(object, roots);
        }
        HirExpr::MethodCall {
            object,
            method_name,
            args,
            ty,
        } => {
            upgrade_imported_virtual_calls_in_expr(object, roots);
            for a in args.iter_mut() {
                upgrade_imported_virtual_calls_in_expr(a, roots);
            }
            if let TyKind::Class(cls_name) = object.ty().non_null() {
                if let Some(vtable) = roots.get(cls_name) {
                    if let Some(slot) = vtable.iter().find(|s| s.target_func == *method_name) {
                        let moved_obj = std::mem::replace(object.as_mut(), HirExpr::NoneLit);
                        let moved_args = std::mem::take(args);
                        let moved_target = std::mem::take(method_name);
                        let moved_ty = ty.clone();
                        *expr = HirExpr::VirtualMethodCall {
                            object: Box::new(moved_obj),
                            base_class: cls_name.clone(),
                            vtable_slot: slot.slot_idx,
                            static_target: moved_target,
                            args: moved_args,
                            ty: moved_ty,
                        };
                    }
                }
            }
        }
        HirExpr::VirtualMethodCall { object, args, .. } => {
            upgrade_imported_virtual_calls_in_expr(object, roots);
            for a in args {
                upgrade_imported_virtual_calls_in_expr(a, roots);
            }
        }
        HirExpr::ListLit { elements, .. }
        | HirExpr::TupleLit { elements }
        | HirExpr::VectorLit { elements } => {
            for e in elements {
                upgrade_imported_virtual_calls_in_expr(e, roots);
            }
        }
        HirExpr::ListFill { value, count, .. } => {
            upgrade_imported_virtual_calls_in_expr(value, roots);
            upgrade_imported_virtual_calls_in_expr(count, roots);
        }
        HirExpr::DictLit { keys, values } => {
            for k in keys {
                upgrade_imported_virtual_calls_in_expr(k, roots);
            }
            for v in values {
                upgrade_imported_virtual_calls_in_expr(v, roots);
            }
        }
        HirExpr::IndexGet { object, index, .. } => {
            upgrade_imported_virtual_calls_in_expr(object, roots);
            upgrade_imported_virtual_calls_in_expr(index, roots);
        }
        HirExpr::SliceGet {
            object, start, end, ..
        } => {
            upgrade_imported_virtual_calls_in_expr(object, roots);
            upgrade_imported_virtual_calls_in_expr(start, roots);
            upgrade_imported_virtual_calls_in_expr(end, roots);
        }
        HirExpr::ClosureCall { closure, args, .. } => {
            upgrade_imported_virtual_calls_in_expr(closure, roots);
            for a in args {
                upgrade_imported_virtual_calls_in_expr(a, roots);
            }
        }
        HirExpr::RangeCall { start, stop, step } => {
            upgrade_imported_virtual_calls_in_expr(start, roots);
            upgrade_imported_virtual_calls_in_expr(stop, roots);
            upgrade_imported_virtual_calls_in_expr(step, roots);
        }
        HirExpr::BitCast { expr: inner, .. } => {
            upgrade_imported_virtual_calls_in_expr(inner, roots);
        }
        HirExpr::AppendCall { list, item, .. } => {
            upgrade_imported_virtual_calls_in_expr(list, roots);
            upgrade_imported_virtual_calls_in_expr(item, roots);
        }
        HirExpr::Await { task, .. } | HirExpr::RunTask { task, .. } => {
            upgrade_imported_virtual_calls_in_expr(task, roots);
        }
        HirExpr::EnumConstruct { args, .. } => {
            for a in args {
                upgrade_imported_virtual_calls_in_expr(a, roots);
            }
        }
        HirExpr::MatchExpr {
            scrutinee, arms, ..
        } => {
            upgrade_imported_virtual_calls_in_expr(scrutinee, roots);
            for arm in arms {
                upgrade_imported_virtual_calls_in_expr(&mut arm.body, roots);
            }
        }
        HirExpr::IntLit(_)
        | HirExpr::FloatLit(_)
        | HirExpr::BoolLit(_)
        | HirExpr::StringLit(_)
        | HirExpr::NoneLit
        | HirExpr::Var { .. }
        | HirExpr::ClosureCreate { .. }
        | HirExpr::CaptureGet { .. }
        | HirExpr::SelfExpr(_)
        | HirExpr::ModuleConstGet { .. } => {}
    }
}
