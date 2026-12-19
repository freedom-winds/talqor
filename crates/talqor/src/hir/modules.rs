//! Module source resolution, embedded stdlib registry, and cross-module import lowering.

use super::nodes::{
    ClassInfo, FuncSig, HirClass, HirEnum, HirExpr, HirFunction, HirLowering, HirMatchPattern,
    HirModule, HirStmt, ModuleResolutionContext,
};
use super::ty::TyKind;
use crate::ast;
use std::collections::{HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// How an imported module was located — a real file on disk, a package
/// environment module, or an embedded stdlib source string baked into the compiler.
#[derive(Debug)]
pub(super) enum ModuleSource {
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

fn mangled_method_name(class_name: &str, method_name: &str) -> String {
    let prefix = format!("{}_", class_name);
    if method_name.starts_with(&prefix) {
        method_name.to_string()
    } else {
        format!("{}_{}", class_name, method_name)
    }
}

fn enqueue_ty_deps(
    ty: &TyKind,
    class_queue: &mut VecDeque<String>,
    enum_queue: &mut VecDeque<String>,
) {
    if let Some(cls_name) = ty.non_null().class_name() {
        class_queue.push_back(cls_name.to_string());
    } else if let Some(enum_name) = ty.non_null().enum_name() {
        enum_queue.push_back(enum_name.to_string());
    } else if let Some(elem_ty) = ty.non_null().list_elem() {
        enqueue_ty_deps(elem_ty, class_queue, enum_queue);
    } else if let TyKind::Func { params, ret } = ty.non_null() {
        for p in params {
            enqueue_ty_deps(p, class_queue, enum_queue);
        }
        enqueue_ty_deps(ret, class_queue, enum_queue);
    }
}

fn sig_from_hir_function(func: &HirFunction) -> FuncSig {
    let params: Vec<TyKind> = func.params.iter().map(|p| p.ty.clone()).collect();
    let min_arity = params.len();
    FuncSig {
        params,
        min_arity,
        is_variadic: false,
        return_ty: func.return_ty.clone(),
        is_async: func.is_async,
    }
}

fn collect_refs_in_stmts(
    stmts: &[HirStmt],
    func_queue: &mut VecDeque<String>,
    class_queue: &mut VecDeque<String>,
    enum_queue: &mut VecDeque<String>,
) {
    for stmt in stmts {
        match stmt {
            HirStmt::Let { ty, init, .. } | HirStmt::LetWeak { ty, init, .. } => {
                enqueue_ty_deps(ty, class_queue, enum_queue);
                collect_refs_in_expr(init, func_queue, class_queue, enum_queue);
            }
            HirStmt::Assign { value, .. } => {
                collect_refs_in_expr(value, func_queue, class_queue, enum_queue)
            }
            HirStmt::FieldAssign { object, value, .. } => {
                collect_refs_in_expr(object, func_queue, class_queue, enum_queue);
                collect_refs_in_expr(value, func_queue, class_queue, enum_queue);
            }
            HirStmt::IndexAssign {
                object,
                index,
                value,
                ..
            } => {
                collect_refs_in_expr(object, func_queue, class_queue, enum_queue);
                collect_refs_in_expr(index, func_queue, class_queue, enum_queue);
                collect_refs_in_expr(value, func_queue, class_queue, enum_queue);
            }
            HirStmt::If {
                cond,
                then_body,
                elif_branches,
                else_body,
            } => {
                collect_refs_in_expr(cond, func_queue, class_queue, enum_queue);
                collect_refs_in_stmts(then_body, func_queue, class_queue, enum_queue);
                for (elif_cond, elif_body) in elif_branches {
                    collect_refs_in_expr(elif_cond, func_queue, class_queue, enum_queue);
                    collect_refs_in_stmts(elif_body, func_queue, class_queue, enum_queue);
                }
                collect_refs_in_stmts(else_body, func_queue, class_queue, enum_queue);
            }
            HirStmt::Match {
                scrutinee,
                scrutinee_ty,
                arms,
            } => {
                enqueue_ty_deps(scrutinee_ty, class_queue, enum_queue);
                collect_refs_in_expr(scrutinee, func_queue, class_queue, enum_queue);
                for arm in arms {
                    if let HirMatchPattern::EnumVariant {
                        enum_name,
                        bindings,
                        ..
                    } = &arm.pattern
                    {
                        enum_queue.push_back(enum_name.clone());
                        for (_, ty) in bindings {
                            enqueue_ty_deps(ty, class_queue, enum_queue);
                        }
                    }
                    collect_refs_in_stmts(&arm.body, func_queue, class_queue, enum_queue);
                }
            }
            HirStmt::While { cond, body } => {
                collect_refs_in_expr(cond, func_queue, class_queue, enum_queue);
                collect_refs_in_stmts(body, func_queue, class_queue, enum_queue);
            }
            HirStmt::For { iterable, body, .. } => {
                collect_refs_in_expr(iterable, func_queue, class_queue, enum_queue);
                collect_refs_in_stmts(body, func_queue, class_queue, enum_queue);
            }
            HirStmt::ForRange {
                start,
                stop,
                step,
                body,
                ..
            } => {
                collect_refs_in_expr(start, func_queue, class_queue, enum_queue);
                collect_refs_in_expr(stop, func_queue, class_queue, enum_queue);
                collect_refs_in_expr(step, func_queue, class_queue, enum_queue);
                collect_refs_in_stmts(body, func_queue, class_queue, enum_queue);
            }
            HirStmt::Return(Some(expr)) | HirStmt::Expr(expr) => {
                collect_refs_in_expr(expr, func_queue, class_queue, enum_queue);
            }
            HirStmt::Return(None) | HirStmt::Break | HirStmt::Continue => {}
            HirStmt::Print { args } => {
                for arg in args {
                    collect_refs_in_expr(arg, func_queue, class_queue, enum_queue);
                }
            }
            HirStmt::Try {
                body,
                except_body,
                finally_body,
                ..
            } => {
                collect_refs_in_stmts(body, func_queue, class_queue, enum_queue);
                collect_refs_in_stmts(except_body, func_queue, class_queue, enum_queue);
                collect_refs_in_stmts(finally_body, func_queue, class_queue, enum_queue);
            }
            HirStmt::Raise { expr }
            | HirStmt::Giveup { expr }
            | HirStmt::Yield { expr, .. }
            | HirStmt::CaptureSet { value: expr, .. }
            | HirStmt::ModuleConstInit { value: expr, .. } => {
                collect_refs_in_expr(expr, func_queue, class_queue, enum_queue);
            }
        }
    }
}

fn collect_refs_in_expr(
    expr: &HirExpr,
    func_queue: &mut VecDeque<String>,
    class_queue: &mut VecDeque<String>,
    enum_queue: &mut VecDeque<String>,
) {
    match expr {
        HirExpr::IntLit(_)
        | HirExpr::FloatLit(_)
        | HirExpr::BoolLit(_)
        | HirExpr::StringLit(_)
        | HirExpr::NoneLit
        | HirExpr::CaptureGet { .. }
        | HirExpr::ModuleConstGet { .. }
        | HirExpr::SelfExpr(_) => {}
        HirExpr::Var { name, ty } => {
            enqueue_ty_deps(ty, class_queue, enum_queue);
            if matches!(ty, TyKind::Closure | TyKind::Func { .. }) {
                func_queue.push_back(name.clone());
            }
        }
        HirExpr::Binary { left, right, .. } => {
            collect_refs_in_expr(left, func_queue, class_queue, enum_queue);
            collect_refs_in_expr(right, func_queue, class_queue, enum_queue);
        }
        HirExpr::Unary { operand, .. } => {
            collect_refs_in_expr(operand, func_queue, class_queue, enum_queue);
        }
        HirExpr::Call { func, args, .. } => {
            func_queue.push_back(func.clone());
            for arg in args {
                collect_refs_in_expr(arg, func_queue, class_queue, enum_queue);
            }
        }
        HirExpr::MethodCall {
            object,
            method_name,
            args,
            ..
        } => {
            func_queue.push_back(method_name.clone());
            collect_refs_in_expr(object, func_queue, class_queue, enum_queue);
            for arg in args {
                collect_refs_in_expr(arg, func_queue, class_queue, enum_queue);
            }
        }
        HirExpr::VirtualMethodCall {
            object,
            base_class,
            static_target,
            args,
            ..
        } => {
            class_queue.push_back(base_class.clone());
            func_queue.push_back(static_target.clone());
            collect_refs_in_expr(object, func_queue, class_queue, enum_queue);
            for arg in args {
                collect_refs_in_expr(arg, func_queue, class_queue, enum_queue);
            }
        }
        HirExpr::StaticCall {
            method_name, args, ..
        } => {
            func_queue.push_back(method_name.clone());
            for arg in args {
                collect_refs_in_expr(arg, func_queue, class_queue, enum_queue);
            }
        }
        HirExpr::NewObject {
            class_name,
            args,
            has_init,
            ..
        } => {
            class_queue.push_back(class_name.clone());
            if *has_init {
                func_queue.push_back(format!("{}__init", class_name));
            }
            for arg in args {
                collect_refs_in_expr(arg, func_queue, class_queue, enum_queue);
            }
        }
        HirExpr::EnumConstruct {
            enum_name,
            args,
            arg_tys,
            ..
        } => {
            enum_queue.push_back(enum_name.clone());
            for ty in arg_tys {
                enqueue_ty_deps(ty, class_queue, enum_queue);
            }
            for arg in args {
                collect_refs_in_expr(arg, func_queue, class_queue, enum_queue);
            }
        }
        HirExpr::MatchExpr {
            scrutinee,
            scrutinee_ty,
            arms,
            ty,
        } => {
            enqueue_ty_deps(scrutinee_ty, class_queue, enum_queue);
            enqueue_ty_deps(ty, class_queue, enum_queue);
            collect_refs_in_expr(scrutinee, func_queue, class_queue, enum_queue);
            for arm in arms {
                if let HirMatchPattern::EnumVariant {
                    enum_name,
                    bindings,
                    ..
                } = &arm.pattern
                {
                    enum_queue.push_back(enum_name.clone());
                    for (_, bty) in bindings {
                        enqueue_ty_deps(bty, class_queue, enum_queue);
                    }
                }
                collect_refs_in_expr(&arm.body, func_queue, class_queue, enum_queue);
            }
        }
        HirExpr::ClosureCreate { func_name, .. } => {
            func_queue.push_back(func_name.clone());
        }
        HirExpr::ClosureCall { closure, args, .. } => {
            collect_refs_in_expr(closure, func_queue, class_queue, enum_queue);
            for arg in args {
                collect_refs_in_expr(arg, func_queue, class_queue, enum_queue);
            }
        }
        HirExpr::PrintCall { arg, .. }
        | HirExpr::StrCall { arg, .. }
        | HirExpr::LenCall { arg, .. }
        | HirExpr::StrFromBoolCall { arg }
        | HirExpr::TypeOfCall { arg, .. }
        | HirExpr::IntCastCall { arg, .. }
        | HirExpr::FloatCastCall { arg, .. }
        | HirExpr::BitCast { expr: arg, .. }
        | HirExpr::Await { task: arg, .. }
        | HirExpr::RunTask { task: arg, .. }
        | HirExpr::FieldGet { object: arg, .. } => {
            collect_refs_in_expr(arg, func_queue, class_queue, enum_queue);
        }
        HirExpr::ListLit { elements, elem_ty } => {
            enqueue_ty_deps(elem_ty, class_queue, enum_queue);
            for elem in elements {
                collect_refs_in_expr(elem, func_queue, class_queue, enum_queue);
            }
        }
        HirExpr::TupleLit { elements }
        | HirExpr::VectorLit { elements }
        | HirExpr::RuntimeIntrinsic { args: elements, .. } => {
            for elem in elements {
                collect_refs_in_expr(elem, func_queue, class_queue, enum_queue);
            }
        }
        HirExpr::ListFill {
            value: lhs,
            count: rhs,
            elem_ty,
        } => {
            enqueue_ty_deps(elem_ty, class_queue, enum_queue);
            collect_refs_in_expr(lhs, func_queue, class_queue, enum_queue);
            collect_refs_in_expr(rhs, func_queue, class_queue, enum_queue);
        }
        HirExpr::IndexGet {
            object: lhs,
            index: rhs,
            ..
        }
        | HirExpr::AppendCall {
            list: lhs,
            item: rhs,
            ..
        } => {
            collect_refs_in_expr(lhs, func_queue, class_queue, enum_queue);
            collect_refs_in_expr(rhs, func_queue, class_queue, enum_queue);
        }
        HirExpr::DictLit { keys, values } => {
            for key in keys {
                collect_refs_in_expr(key, func_queue, class_queue, enum_queue);
            }
            for val in values {
                collect_refs_in_expr(val, func_queue, class_queue, enum_queue);
            }
        }
        HirExpr::SliceGet {
            object, start, end, ..
        } => {
            collect_refs_in_expr(object, func_queue, class_queue, enum_queue);
            collect_refs_in_expr(start, func_queue, class_queue, enum_queue);
            collect_refs_in_expr(end, func_queue, class_queue, enum_queue);
        }
        HirExpr::RangeCall { start, stop, step } => {
            collect_refs_in_expr(start, func_queue, class_queue, enum_queue);
            collect_refs_in_expr(stop, func_queue, class_queue, enum_queue);
            collect_refs_in_expr(step, func_queue, class_queue, enum_queue);
        }
    }
}

impl HirLowering {
    pub(super) fn resolve_module_source(
        &self,
        module_path: &[ast::Spanned<String>],
    ) -> Option<ModuleSource> {
        // 1. Embedded stdlib takes priority — always available regardless of cwd.
        if module_path.len() == 1 {
            if let Some(src) = lookup_embedded_stdlib(&module_path[0].node) {
                return Some(ModuleSource::Embedded {
                    virtual_name: format!("<stdlib>/{}.tq", module_path[0].node),
                    source: src,
                });
            }
        }

        // 2. User modules resolved relative to the importing file.
        if let Some(base) = self.module_context.base_dir.as_ref() {
            if let Some(file_path) = resolve_module_file(base, module_path) {
                return Some(ModuleSource::File(file_path));
            }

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

    pub(super) fn process_import(&mut self, imp: &ast::ImportDecl) {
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
            } => (source.to_string(), virtual_name.clone(), virtual_name, None),
            ModuleSource::Package {
                source,
                display_path,
                canonical_id,
                base_dir,
            } => (source, display_path, canonical_id, base_dir),
        };

        let cached_hir = self.module_cache.get(&canonical_id).cloned();
        if cached_hir.is_none() && self.loaded_modules.contains(&canonical_id) {
            return;
        }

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

        let module_hir: Rc<HirModule> = if let Some(cached) = cached_hir {
            cached
        } else {
            self.loaded_modules.insert(canonical_id.clone());

            let mut sub_lowering =
                HirLowering::new_with_module_resolution_context(ModuleResolutionContext {
                    base_dir: module_base,
                    extra_search_roots: self.module_context.extra_search_roots.clone(),
                    package_env: self.module_context.package_env.clone(),
                });
            sub_lowering.module_id = canonical_id.clone();
            sub_lowering.loaded_modules = self.loaded_modules.clone();
            sub_lowering.module_cache = self.module_cache.clone();
            sub_lowering.imported_init_modules = self.imported_init_modules.clone();
            sub_lowering.next_class_id = self.next_class_id;
            sub_lowering.closure_counter = self.closure_counter;

            let lowered_res = sub_lowering.lower_sub_module(&module_ast);
            self.loaded_modules.remove(&canonical_id);

            let (sub_hir, next_cls, next_clos, sub_cache, sub_init_mods) = match lowered_res {
                Ok(res) => res,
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

            self.next_class_id = next_cls;
            self.closure_counter = next_clos;
            self.module_cache = sub_cache;
            self.imported_init_modules = sub_init_mods;

            let rc_hir = Rc::new(sub_hir);
            self.module_cache
                .insert(canonical_id.clone(), rc_hir.clone());
            rc_hir
        };

        let has_exports = module_ast.decls.iter().any(|d| match d {
            ast::TopLevelDecl::Export(_) => true,
            ast::TopLevelDecl::VarDecl(v) => v.is_exported,
            _ => false,
        });
        let mut exported_names: HashSet<String> = HashSet::new();
        if has_exports {
            for decl in &module_ast.decls {
                match decl {
                    ast::TopLevelDecl::Export(exp) => {
                        for name in &exp.names {
                            exported_names.insert(name.node.clone());
                        }
                    }
                    ast::TopLevelDecl::VarDecl(v) if v.is_exported => {
                        exported_names.insert(v.name.node.clone());
                    }
                    _ => {}
                }
            }
        }

        let filter: Box<dyn Fn(&str) -> bool> = match &imp.items {
            ast::ImportItems::Module | ast::ImportItems::Wildcard => {
                if has_exports {
                    Box::new(move |name: &str| exported_names.contains(name))
                } else {
                    Box::new(|_: &str| true)
                }
            }
            ast::ImportItems::Names(names) => {
                let name_set: HashSet<String> = names.iter().map(|n| n.node.clone()).collect();
                if has_exports {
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
        };

        // Track all mangled class method names so top-level function import
        // distinguishes standalone functions from class methods.
        let mut all_class_method_names = HashSet::new();
        for class in &module_hir.classes {
            if let Some(ref init) = class.init_method {
                all_class_method_names.insert(mangled_method_name(&class.name, &init.name));
            }
            for m in &class.methods {
                all_class_method_names.insert(mangled_method_name(&class.name, &m.name));
            }
            for m in &class.static_methods {
                all_class_method_names.insert(mangled_method_name(&class.name, &m.name));
            }
        }

        let mut func_queue: VecDeque<String> = VecDeque::new();
        let mut class_queue: VecDeque<String> = VecDeque::new();
        let mut enum_queue: VecDeque<String> = VecDeque::new();

        // 1. Import matching functions and always import synthesized closure bodies.
        for func in &module_hir.functions {
            if func.is_closure_body {
                self.functions
                    .insert(func.name.clone(), sig_from_hir_function(func));
                self.push_imported_function(
                    func.clone(),
                    &mut func_queue,
                    &mut class_queue,
                    &mut enum_queue,
                );
            } else if !all_class_method_names.contains(&func.name) && filter(&func.name) {
                self.functions
                    .insert(func.name.clone(), sig_from_hir_function(func));
                self.push_imported_function(
                    func.clone(),
                    &mut func_queue,
                    &mut class_queue,
                    &mut enum_queue,
                );
            }
        }

        // 2. Import matching classes and their methods, preserving private, const, and inheritance metadata.
        let module_class_map: HashMap<&str, &HirClass> = module_hir
            .classes
            .iter()
            .map(|c| (c.name.as_str(), c))
            .collect();
        let module_func_map: HashMap<&str, &HirFunction> = module_hir
            .functions
            .iter()
            .map(|f| (f.name.as_str(), f))
            .collect();
        for class in &module_hir.classes {
            if !filter(&class.name) {
                continue;
            }
            let fields = class
                .fields
                .iter()
                .map(|field| (field.name.clone(), field.ty.clone(), field.index))
                .collect::<Vec<_>>();
            let mut field_declaring_class = HashMap::new();
            for field in &class.fields {
                // Walk ancestor chain to locate the original declaring class of this field.
                let mut decl_cls = class.name.clone();
                let mut cur = class.super_class.as_deref();
                let mut seen = HashSet::new();
                while let Some(anc_name) = cur {
                    if !seen.insert(anc_name) {
                        break;
                    }
                    if let Some(&anc) = module_class_map.get(anc_name) {
                        if anc.fields.iter().any(|f| f.name == field.name) {
                            decl_cls = anc.name.clone();
                        }
                        cur = anc.super_class.as_deref();
                    } else {
                        break;
                    }
                }
                field_declaring_class.insert(field.name.clone(), decl_cls);
            }

            let mut methods = HashMap::new();
            let mut method_targets = HashMap::new();
            let mut method_declaring_class = HashMap::new();
            let mut own_method_names = Vec::new();
            let mut static_methods = HashMap::new();
            let private_fields = class
                .fields
                .iter()
                .filter(|field| field.is_private)
                .map(|field| field.name.clone())
                .collect::<Vec<_>>();
            let mut private_methods = class.private_methods.clone();
            let const_fields = class
                .fields
                .iter()
                .filter(|field| field.is_const)
                .map(|field| field.name.clone())
                .collect::<Vec<_>>();
            let weak_fields = class
                .fields
                .iter()
                .filter(|field| field.is_weak)
                .map(|field| field.name.clone())
                .collect::<Vec<_>>();

            // Inherit methods from ancestor chain (root-to-parent order).
            let mut ancestors = Vec::new();
            {
                let mut cur = class.super_class.as_deref();
                let mut seen = HashSet::new();
                while let Some(anc_name) = cur {
                    if !seen.insert(anc_name) {
                        break;
                    }
                    if let Some(&anc) = module_class_map.get(anc_name) {
                        ancestors.push(anc);
                        cur = anc.super_class.as_deref();
                    } else {
                        break;
                    }
                }
                ancestors.reverse();
            }
            for anc in &ancestors {
                let anc_prefix = format!("{}_", anc.name);
                for pm in &anc.private_methods {
                    if !private_methods.contains(pm) {
                        private_methods.push(pm.clone());
                    }
                }
                for m in &anc.methods {
                    let method_base = m.name.strip_prefix(&anc_prefix).unwrap_or(&m.name);
                    let mangled = mangled_method_name(&anc.name, &m.name);
                    methods.insert(method_base.to_string(), m.return_ty.clone());
                    method_targets.insert(method_base.to_string(), mangled.clone());
                    method_declaring_class.insert(method_base.to_string(), anc.name.clone());
                    let mut mangled_fn = m.clone();
                    mangled_fn.name = mangled.clone();
                    self.functions
                        .insert(mangled, sig_from_hir_function(&mangled_fn));
                    self.push_imported_function(
                        mangled_fn,
                        &mut func_queue,
                        &mut class_queue,
                        &mut enum_queue,
                    );
                }
                if let Some(ref anc_init) = anc.init_method {
                    let mangled = mangled_method_name(&anc.name, &anc_init.name);
                    let mut mangled_fn = anc_init.clone();
                    mangled_fn.name = mangled.clone();
                    self.functions
                        .insert(mangled, sig_from_hir_function(&mangled_fn));
                    self.push_imported_function(
                        mangled_fn,
                        &mut func_queue,
                        &mut class_queue,
                        &mut enum_queue,
                    );
                }
            }

            let class_prefix = format!("{}_", class.name);

            if let Some(ref init) = class.init_method {
                let mangled = mangled_method_name(&class.name, &init.name);
                let mut mangled_fn = init.clone();
                mangled_fn.name = mangled.clone();
                self.functions
                    .insert(mangled, sig_from_hir_function(&mangled_fn));
                self.push_imported_function(
                    mangled_fn,
                    &mut func_queue,
                    &mut class_queue,
                    &mut enum_queue,
                );
            }
            for m in &class.methods {
                let method_base = m.name.strip_prefix(&class_prefix).unwrap_or(&m.name);
                let mangled = mangled_method_name(&class.name, &m.name);
                let is_own_private = class.private_methods.iter().any(|pm| pm == method_base);
                if is_own_private {
                    if !private_methods.iter().any(|pm| pm == method_base) {
                        private_methods.push(method_base.to_string());
                    }
                } else {
                    // Own non-private method overrides/shadows any inherited `@private` method
                    // of the same name and participates in virtual dispatch.
                    private_methods.retain(|pm| pm != method_base);
                    if !own_method_names.iter().any(|n| n == method_base) {
                        own_method_names.push(method_base.to_string());
                    }
                }
                methods.insert(method_base.to_string(), m.return_ty.clone());
                method_targets.insert(method_base.to_string(), mangled.clone());
                method_declaring_class.insert(method_base.to_string(), class.name.clone());
                let mut mangled_fn = m.clone();
                mangled_fn.name = mangled.clone();
                self.functions
                    .insert(mangled, sig_from_hir_function(&mangled_fn));
                self.push_imported_function(
                    mangled_fn,
                    &mut func_queue,
                    &mut class_queue,
                    &mut enum_queue,
                );
            }
            for m in &class.static_methods {
                let method_base = m.name.strip_prefix(&class_prefix).unwrap_or(&m.name);
                static_methods.insert(method_base.to_string(), m.return_ty.clone());
                let mangled = mangled_method_name(&class.name, &m.name);
                let mut mangled_fn = m.clone();
                mangled_fn.name = mangled.clone();
                self.functions
                    .insert(mangled, sig_from_hir_function(&mangled_fn));
                self.push_imported_function(
                    mangled_fn,
                    &mut func_queue,
                    &mut class_queue,
                    &mut enum_queue,
                );
            }
            for slot in &class.vtable_slots {
                if let Some(&target_fn) = module_func_map.get(slot.target_func.as_str()) {
                    self.functions
                        .entry(slot.target_func.clone())
                        .or_insert_with(|| sig_from_hir_function(target_fn));
                    func_queue.push_back(slot.target_func.clone());
                }
            }

            let field_defaults_hir = class
                .fields
                .iter()
                .map(|field| field.default.clone())
                .collect::<Vec<_>>();
            self.classes.insert(
                class.name.clone(),
                ClassInfo {
                    class_id: class.class_id,
                    is_structure: class.is_structure,
                    super_class: class.super_class.clone(),
                    fields,
                    field_defaults_ast: Vec::new(),
                    field_defaults_hir,
                    field_declaring_class,
                    methods,
                    method_targets,
                    method_declaring_class,
                    own_method_names,
                    static_methods,
                    has_init: class.init_method.is_some(),
                    private_fields,
                    private_methods,
                    const_fields,
                    weak_fields,
                    vtable_slots: class.vtable_slots.clone(),
                },
            );

            self.push_imported_class(
                class.clone(),
                &mut func_queue,
                &mut class_queue,
                &mut enum_queue,
            );
        }

        // 3. Import matching enums (preserving both unit discriminants and payload enum definitions).
        for (enum_name, variants) in &module_hir.enums {
            if filter(enum_name) {
                self.enums.insert(enum_name.clone(), variants.clone());
            }
        }
        for enum_def in &module_hir.enum_defs {
            if filter(&enum_def.name) {
                self.enum_defs
                    .insert(enum_def.name.clone(), enum_def.clone());
                self.push_imported_enum(enum_def.clone(), &mut class_queue, &mut enum_queue);
            }
        }

        // 3.5. Import matching module constants (preserving closure ABI signatures,
        // `is_imported: true`, `import mod [as alias]` qualifiers, and `from mod import C as A`).
        let module_qualifier = if matches!(imp.items, ast::ImportItems::Module) {
            let q = imp
                .alias
                .as_ref()
                .map(|a| a.node.clone())
                .unwrap_or_else(|| {
                    imp.module_path
                        .last()
                        .map(|s| s.node.clone())
                        .unwrap_or_default()
                });
            self.qualified_module_consts.entry(q.clone()).or_default();
            Some(q)
        } else {
            None
        };

        for (const_name, const_info) in &module_hir.consts {
            if filter(const_name) {
                let mut imported_info = const_info.clone();
                imported_info.is_imported = true;

                enqueue_ty_deps(&imported_info.ty, &mut class_queue, &mut enum_queue);
                if let Some(ref params) = imported_info.closure_param_tys {
                    for p_ty in params {
                        enqueue_ty_deps(p_ty, &mut class_queue, &mut enum_queue);
                    }
                }
                if let Some(ref ret_ty) = imported_info.closure_ret_ty {
                    enqueue_ty_deps(ret_ty, &mut class_queue, &mut enum_queue);
                }

                if let Some(ref qualifier) = module_qualifier {
                    self.qualified_module_consts
                        .entry(qualifier.clone())
                        .or_default()
                        .insert(const_name.clone(), imported_info.clone());

                    if imp.alias.is_none() {
                        if let Some(slot_key) = imported_info.slot_key {
                            self.const_slot_names.insert(slot_key, const_name.clone());
                        }
                        if imported_info.closure_param_tys.is_some()
                            || imported_info.closure_ret_ty.is_some()
                        {
                            self.module_const_closure_sigs.insert(
                                const_name.clone(),
                                (
                                    imported_info.closure_param_tys.clone(),
                                    imported_info.closure_ret_ty.clone(),
                                ),
                            );
                        }
                        self.module_consts
                            .insert(const_name.clone(), imported_info.clone());
                        self.active_top_level_consts
                            .insert(const_name.clone(), imported_info);
                    } else if let Some(slot_key) = imported_info.slot_key {
                        self.const_slot_names
                            .entry(slot_key)
                            .or_insert_with(|| format!("{}.{}", qualifier, const_name));
                    }
                } else {
                    let bound_name = match (&imp.items, &imp.alias) {
                        (ast::ImportItems::Names(names), Some(alias_ident)) if names.len() == 1 => {
                            alias_ident.node.clone()
                        }
                        _ => const_name.clone(),
                    };
                    if let Some(slot_key) = imported_info.slot_key {
                        self.const_slot_names.insert(slot_key, bound_name.clone());
                    }
                    if imported_info.closure_param_tys.is_some()
                        || imported_info.closure_ret_ty.is_some()
                    {
                        self.module_const_closure_sigs.insert(
                            bound_name.clone(),
                            (
                                imported_info.closure_param_tys.clone(),
                                imported_info.closure_ret_ty.clone(),
                            ),
                        );
                    }
                    self.module_consts
                        .insert(bound_name.clone(), imported_info.clone());
                    self.active_top_level_consts
                        .insert(bound_name, imported_info);
                }
            }
        }

        // 4. Import module initialization code (top-level statements) and seed reachability.
        let include_init = self.imported_init_modules.insert(canonical_id);
        if include_init {
            collect_refs_in_stmts(
                &module_hir.main_body,
                &mut func_queue,
                &mut class_queue,
                &mut enum_queue,
            );
            self.imported_init
                .extend(module_hir.main_body.iter().cloned());
        }

        // 5. Retain private helper functions/classes/enums transitively referenced by imported
        // functions, methods, or init code so MIR/codegen never encounters missing symbols,
        // without leaking unexported symbols into the importer's HIR lookup tables.
        let func_by_name: HashMap<&str, &HirFunction> = module_hir
            .functions
            .iter()
            .map(|f| (f.name.as_str(), f))
            .collect();
        let class_by_name: HashMap<&str, &HirClass> = module_hir
            .classes
            .iter()
            .map(|c| (c.name.as_str(), c))
            .collect();
        let enum_by_name: HashMap<&str, &HirEnum> = module_hir
            .enum_defs
            .iter()
            .map(|e| (e.name.as_str(), e))
            .collect();

        while !func_queue.is_empty() || !class_queue.is_empty() || !enum_queue.is_empty() {
            while let Some(callee) = func_queue.pop_front() {
                if let Some(&helper_fn) = func_by_name.get(callee.as_str()) {
                    self.push_imported_function(
                        helper_fn.clone(),
                        &mut func_queue,
                        &mut class_queue,
                        &mut enum_queue,
                    );
                }
            }
            while let Some(cls_name) = class_queue.pop_front() {
                if let Some(&helper_cls) = class_by_name.get(cls_name.as_str()) {
                    self.push_imported_class(
                        helper_cls.clone(),
                        &mut func_queue,
                        &mut class_queue,
                        &mut enum_queue,
                    );
                }
            }
            while let Some(enum_name) = enum_queue.pop_front() {
                if let Some(&helper_enum) = enum_by_name.get(enum_name.as_str()) {
                    self.push_imported_enum(
                        helper_enum.clone(),
                        &mut class_queue,
                        &mut enum_queue,
                    );
                }
            }
        }

        // 6. Propagate extern declarations from imported modules.
        for ext in &module_hir.externs {
            if !self.extern_names.contains(&ext.name) {
                let min_arity = ext.params.len();
                self.functions.insert(
                    ext.name.clone(),
                    FuncSig {
                        params: ext.params.clone(),
                        min_arity,
                        is_variadic: false,
                        return_ty: ext.return_ty.clone(),
                        is_async: false,
                    },
                );
                self.extern_names.insert(ext.name.clone());
                self.externs.push(ext.clone());
            }
        }
    }

    fn push_imported_function(
        &mut self,
        func: HirFunction,
        func_queue: &mut VecDeque<String>,
        class_queue: &mut VecDeque<String>,
        enum_queue: &mut VecDeque<String>,
    ) {
        if self
            .imported_functions
            .iter()
            .any(|existing| existing.name == func.name)
        {
            return;
        }
        for param in &func.params {
            enqueue_ty_deps(&param.ty, class_queue, enum_queue);
        }
        enqueue_ty_deps(&func.return_ty, class_queue, enum_queue);
        collect_refs_in_stmts(&func.body, func_queue, class_queue, enum_queue);
        self.imported_functions.push(func);
    }

    fn push_imported_class(
        &mut self,
        class: HirClass,
        func_queue: &mut VecDeque<String>,
        class_queue: &mut VecDeque<String>,
        enum_queue: &mut VecDeque<String>,
    ) {
        if self
            .imported_classes
            .iter()
            .any(|existing| existing.name == class.name)
        {
            return;
        }
        if let Some(ref sup) = class.super_class {
            class_queue.push_back(sup.clone());
        }
        for slot in &class.vtable_slots {
            func_queue.push_back(slot.target_func.clone());
            class_queue.push_back(slot.declaring_class.clone());
        }
        for field in &class.fields {
            enqueue_ty_deps(&field.ty, class_queue, enum_queue);
            if let Some(ref def_expr) = field.default {
                collect_refs_in_expr(def_expr, func_queue, class_queue, enum_queue);
            }
        }
        self.imported_classes.push(class);
    }

    fn push_imported_enum(
        &mut self,
        enum_def: HirEnum,
        class_queue: &mut VecDeque<String>,
        enum_queue: &mut VecDeque<String>,
    ) {
        if self
            .imported_enums
            .iter()
            .any(|existing| existing.name == enum_def.name)
        {
            return;
        }
        for variant in &enum_def.variants {
            for ty in &variant.payload_tys {
                enqueue_ty_deps(ty, class_queue, enum_queue);
            }
        }
        self.imported_enums.push(enum_def);
    }
}
