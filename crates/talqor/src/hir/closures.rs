//! Anonymous function and arrow function HIR lowering with session-scoped
//! closure synthesis and exhaustive free-variable analysis.

use super::intrinsics::{is_builtin, is_stdlib_intrinsic};
use super::nodes::{FuncSig, HirExpr, HirFunction, HirLowering, HirParam, HirStmt};
use super::ty::TyKind;
use crate::ast;
use crate::common::Span;
use std::collections::{HashMap, HashSet};

impl HirLowering {
    pub(super) fn lower_anon_function(
        &mut self,
        is_async: bool,
        params: &[ast::Param],
        return_type: Option<&ast::TypeRef>,
        body: &ast::Block,
        span: Span,
    ) -> HirExpr {
        if is_async {
            self.diagnostics.error(
                span,
                "async anonymous functions are not supported".to_string(),
            );
        }

        let closure_name = format!("__closure_{}", self.closure_counter);
        self.closure_counter += 1;

        let param_names: Vec<String> = params.iter().map(|p| p.name.node.clone()).collect();
        let free_vars = self.find_free_vars_block(body, &param_names);
        let mut mutated_in_closure = HashSet::new();
        Self::collect_assigned_free_vars_in_block(body, &param_names, &mut mutated_in_closure);

        let mut captures = Vec::new();
        let mut weak_captures = HashSet::new();
        let mut closure_mutated_captures = HashSet::new();
        for name in &free_vars {
            let is_mutated =
                mutated_in_closure.contains(name) || self.is_var_mutably_captured(name);
            if let Some((ty, is_weak)) = self.lookup_capture_source(name, is_mutated) {
                captures.push((name.clone(), ty));
                if is_weak {
                    weak_captures.insert(name.clone());
                }
                if is_mutated {
                    closure_mutated_captures.insert(name.clone());
                }
            }
        }

        let mut resolved_params = Vec::with_capacity(params.len());
        let mut hir_params = Vec::with_capacity(params.len() + 1);
        hir_params.push(HirParam {
            name: "__env".to_string(),
            ty: TyKind::Int64,
        });
        for p in params {
            let ty = self.resolve_type(&p.type_ann);
            resolved_params.push((p.name.node.clone(), ty.clone(), p.name.span));
            hir_params.push(HirParam {
                name: p.name.node.clone(),
                ty,
            });
        }

        let explicit_return_ty = return_type.map(|t| self.resolve_type(t));

        let mut nested_mutably_captured_spans = HashSet::new();
        Self::collect_mutably_captured_in_fn_body(
            params,
            body,
            &mut nested_mutably_captured_spans,
        );
        let old_mutably_captured_spans = std::mem::replace(
            &mut self.mutably_captured_spans,
            nested_mutably_captured_spans,
        );
        let old_closure_mutated = std::mem::replace(
            &mut self.current_closure_mutated_captures,
            closure_mutated_captures,
        );

        let prev_floor = self.closure_scope_floor;
        self.closure_scope_floor = self.scopes.len();
        self.push_scope();
        for (param_name, param_ty, param_span) in resolved_params {
            self.define_var(&param_name, param_ty);
            self.mark_var_mutably_captured(&param_name, param_span);
        }

        let old_captures = self.current_captures.replace(captures.clone());
        let old_weak_captures =
            std::mem::replace(&mut self.current_weak_captures, weak_captures.clone());
        let old_return_ty =
            std::mem::replace(&mut self.current_return_ty, explicit_return_ty.clone());
        let old_async = self.current_async;
        self.current_async = false;
        let old_in_init = self.in_init_of_class.take();
        let old_narrowed = self.narrowed_non_null.clone();
        for (cap_name, _) in &captures {
            self.narrowed_non_null.remove(cap_name);
        }

        let mut hir_body = self.lower_block(body);

        self.narrowed_non_null = old_narrowed;
        self.in_init_of_class = old_in_init;
        self.current_async = old_async;
        self.current_return_ty = old_return_ty;
        self.current_weak_captures = old_weak_captures;
        self.current_captures = old_captures;
        self.pop_scope();
        self.closure_scope_floor = prev_floor;
        self.current_closure_mutated_captures = old_closure_mutated;
        self.mutably_captured_spans = old_mutably_captured_spans;

        let return_ty = explicit_return_ty.unwrap_or_else(|| {
            let inferred = self.infer_hir_body_return_ty(&hir_body);
            self.rewrite_unannotated_returns_in_hir_stmts(&mut hir_body, &inferred);
            inferred
        });

        let sig_params: Vec<TyKind> = hir_params.iter().map(|p| p.ty.clone()).collect();
        let min_arity = sig_params.len();
        self.functions.insert(
            closure_name.clone(),
            FuncSig {
                params: sig_params,
                min_arity,
                is_variadic: false,
                return_ty: return_ty.clone(),
                is_async: false,
            },
        );

        self.pending_closures.push(HirFunction {
            name: closure_name.clone(),
            params: hir_params,
            return_ty,
            body: hir_body,
            is_closure_body: true,
            captures: captures.clone(),
            weak_captures,
            is_async: false,
        });

        HirExpr::ClosureCreate {
            func_name: closure_name,
            captures,
        }
    }

    pub(super) fn lower_arrow_function(
        &mut self,
        params: &[ast::ArrowParam],
        body: &ast::Expr,
    ) -> HirExpr {
        let closure_name = format!("__closure_{}", self.closure_counter);
        self.closure_counter += 1;

        let param_names: Vec<String> = params.iter().map(|p| p.name.node.clone()).collect();
        let free_vars = self.find_free_vars_expr(body, &param_names);
        let mut mutated_in_closure = HashSet::new();
        Self::collect_assigned_free_vars_in_expr(body, &param_names, &mut mutated_in_closure);

        let mut captures = Vec::new();
        let mut weak_captures = HashSet::new();
        let mut closure_mutated_captures = HashSet::new();
        for name in &free_vars {
            let is_mutated =
                mutated_in_closure.contains(name) || self.is_var_mutably_captured(name);
            if let Some((ty, is_weak)) = self.lookup_capture_source(name, is_mutated) {
                captures.push((name.clone(), ty));
                if is_weak {
                    weak_captures.insert(name.clone());
                }
                if is_mutated {
                    closure_mutated_captures.insert(name.clone());
                }
            }
        }

        let mut resolved_params = Vec::with_capacity(params.len());
        let mut hir_params = Vec::with_capacity(params.len() + 1);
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
            resolved_params.push((p.name.node.clone(), ty.clone(), p.name.span));
            hir_params.push(HirParam {
                name: p.name.node.clone(),
                ty,
            });
        }

        let mut nested_mutably_captured_spans = HashSet::new();
        let mut arrow_scope_stack: Vec<HashMap<String, Option<Span>>> = vec![params
            .iter()
            .map(|p| (p.name.node.clone(), Some(p.name.span)))
            .collect()];
        Self::collect_mutably_captured_in_expr(
            body,
            &mut arrow_scope_stack,
            &mut nested_mutably_captured_spans,
        );
        let old_mutably_captured_spans = std::mem::replace(
            &mut self.mutably_captured_spans,
            nested_mutably_captured_spans,
        );
        let old_closure_mutated = std::mem::replace(
            &mut self.current_closure_mutated_captures,
            closure_mutated_captures,
        );

        let prev_floor = self.closure_scope_floor;
        self.closure_scope_floor = self.scopes.len();
        self.push_scope();
        for (param_name, param_ty, param_span) in resolved_params {
            self.define_var(&param_name, param_ty);
            self.mark_var_mutably_captured(&param_name, param_span);
        }

        let old_captures = self.current_captures.replace(captures.clone());
        let old_weak_captures =
            std::mem::replace(&mut self.current_weak_captures, weak_captures.clone());
        let old_return_ty = self.current_return_ty.take();
        let old_async = self.current_async;
        self.current_async = false;
        let old_in_init = self.in_init_of_class.take();
        let old_narrowed = self.narrowed_non_null.clone();
        for (cap_name, _) in &captures {
            self.narrowed_non_null.remove(cap_name);
        }

        let body_expr = self.lower_expr(body);

        self.narrowed_non_null = old_narrowed;
        self.in_init_of_class = old_in_init;
        self.current_async = old_async;
        self.current_return_ty = old_return_ty;
        self.current_weak_captures = old_weak_captures;
        self.current_captures = old_captures;
        self.pop_scope();
        self.closure_scope_floor = prev_floor;
        self.current_closure_mutated_captures = old_closure_mutated;
        self.mutably_captured_spans = old_mutably_captured_spans;

        let return_ty = body_expr.ty();
        let hir_body = vec![HirStmt::Return(Some(body_expr))];

        let sig_params: Vec<TyKind> = hir_params.iter().map(|p| p.ty.clone()).collect();
        let min_arity = sig_params.len();
        self.functions.insert(
            closure_name.clone(),
            FuncSig {
                params: sig_params,
                min_arity,
                is_variadic: false,
                return_ty: return_ty.clone(),
                is_async: false,
            },
        );

        self.pending_closures.push(HirFunction {
            name: closure_name.clone(),
            params: hir_params,
            return_ty,
            body: hir_body,
            is_closure_body: true,
            captures: captures.clone(),
            weak_captures,
            is_async: false,
        });

        HirExpr::ClosureCreate {
            func_name: closure_name,
            captures,
        }
    }

    fn lookup_capture_source(&self, name: &str, skip_narrow: bool) -> Option<(TyKind, bool)> {
        if self.closure_scope_floor > 0 {
            let floor = self.closure_scope_floor.min(self.scopes.len());
            for scope in self.scopes[floor..].iter().rev() {
                if let Some(info) = scope.get(name) {
                    let ty = if info.is_weak || skip_narrow {
                        info.ty.clone()
                    } else if self.narrowed_non_null.contains(name) {
                        info.ty.non_null().clone()
                    } else {
                        info.ty.clone()
                    };
                    return Some((ty, info.is_weak));
                }
            }
            if let Some(ref outer_captures) = self.current_captures {
                if let Some((_, ty)) = outer_captures.iter().find(|(n, _)| n == name) {
                    let is_weak = self.current_weak_captures.contains(name);
                    return Some((ty.clone(), is_weak));
                }
            }
        } else if !self.is_innermost_local(name) {
            if let Some(ref outer_captures) = self.current_captures {
                if let Some((_, ty)) = outer_captures.iter().find(|(n, _)| n == name) {
                    let is_weak = self.current_weak_captures.contains(name);
                    return Some((ty.clone(), is_weak));
                }
            }
        }
        if !self.is_shadowed_by_local_scope(name) && self.lookup_visible_module_const(name).is_some()
        {
            return None;
        }
        let info = self.lookup_declared_var(name)?;
        let ty = if info.is_weak || skip_narrow {
            info.ty.clone()
        } else if self.narrowed_non_null.contains(name) {
            info.ty.non_null().clone()
        } else {
            info.ty.clone()
        };
        Some((ty, info.is_weak))
    }

    // -- Mutable-capture tracking for flow-sensitive null narrowing --

    pub(super) fn collect_mutably_captured_in_decls(
        decls: &[ast::TopLevelDecl],
        out: &mut HashSet<Span>,
    ) {
        let mut scope_stack: Vec<HashMap<String, Option<Span>>> = vec![HashMap::new()];
        for decl in decls {
            match decl {
                ast::TopLevelDecl::VarDecl(v) => {
                    if let Some(ref init) = v.init {
                        Self::collect_mutably_captured_in_expr(init, &mut scope_stack, out);
                    }
                    if let Some(top) = scope_stack.last_mut() {
                        top.insert(v.name.node.clone(), Some(v.name.span));
                    }
                }
                ast::TopLevelDecl::Stmt(s) => {
                    Self::collect_mutably_captured_in_stmt(s, &mut scope_stack, out);
                }
                _ => {}
            }
        }
    }

    pub(super) fn collect_mutably_captured_in_fn_body(
        params: &[ast::Param],
        body: &ast::Block,
        out: &mut HashSet<Span>,
    ) {
        let param_scope: HashMap<String, Option<Span>> = params
            .iter()
            .map(|p| (p.name.node.clone(), Some(p.name.span)))
            .collect();
        let mut scope_stack = vec![param_scope];
        Self::collect_mutably_captured_in_block(body, &mut scope_stack, out);
    }

    fn record_mutated_free_vars(
        assigned_free: HashSet<String>,
        scope_stack: &[HashMap<String, Option<Span>>],
        out: &mut HashSet<Span>,
    ) {
        for name in assigned_free {
            for scope in scope_stack.iter().rev() {
                if let Some(maybe_span) = scope.get(&name) {
                    if let Some(span) = maybe_span {
                        out.insert(*span);
                    }
                    break;
                }
            }
        }
    }

    fn collect_mutably_captured_in_block(
        block: &ast::Block,
        scope_stack: &mut Vec<HashMap<String, Option<Span>>>,
        out: &mut HashSet<Span>,
    ) {
        scope_stack.push(HashMap::new());
        for stmt in &block.stmts {
            Self::collect_mutably_captured_in_stmt(stmt, scope_stack, out);
            if let ast::Stmt::VarDecl(v) = stmt {
                if let Some(top) = scope_stack.last_mut() {
                    top.insert(v.name.node.clone(), Some(v.name.span));
                }
            }
        }
        scope_stack.pop();
    }

    fn collect_mutably_captured_in_stmt(
        stmt: &ast::Stmt,
        scope_stack: &mut Vec<HashMap<String, Option<Span>>>,
        out: &mut HashSet<Span>,
    ) {
        match stmt {
            ast::Stmt::VarDecl(v) => {
                if let Some(ref init) = v.init {
                    Self::collect_mutably_captured_in_expr(init, scope_stack, out);
                }
            }
            ast::Stmt::Assign(a) => {
                Self::collect_mutably_captured_in_expr(&a.target, scope_stack, out);
                Self::collect_mutably_captured_in_expr(&a.value, scope_stack, out);
            }
            ast::Stmt::Expr(e) => {
                Self::collect_mutably_captured_in_expr(&e.expr, scope_stack, out)
            }
            ast::Stmt::If(i) => {
                Self::collect_mutably_captured_in_expr(&i.condition, scope_stack, out);
                Self::collect_mutably_captured_in_block(&i.body, scope_stack, out);
                for elif in &i.elif_clauses {
                    Self::collect_mutably_captured_in_expr(&elif.condition, scope_stack, out);
                    Self::collect_mutably_captured_in_block(&elif.body, scope_stack, out);
                }
                if let Some(ref eb) = i.else_body {
                    Self::collect_mutably_captured_in_block(eb, scope_stack, out);
                }
            }
            ast::Stmt::Match(m) => {
                Self::collect_mutably_captured_in_expr(&m.scrutinee, scope_stack, out);
                for arm in &m.arms {
                    let mut arm_scope = HashMap::new();
                    if let ast::MatchPattern::EnumVariant { bindings, .. } = &arm.pattern {
                        for b in bindings {
                            if b.node != "_" {
                                arm_scope.insert(b.node.clone(), Some(b.span));
                            }
                        }
                    }
                    scope_stack.push(arm_scope);
                    Self::collect_mutably_captured_in_stmt(&arm.body, scope_stack, out);
                    scope_stack.pop();
                }
            }
            ast::Stmt::While(w) => {
                Self::collect_mutably_captured_in_expr(&w.condition, scope_stack, out);
                Self::collect_mutably_captured_in_block(&w.body, scope_stack, out);
            }
            ast::Stmt::For(f) => {
                Self::collect_mutably_captured_in_expr(&f.iterable, scope_stack, out);
                let mut loop_scope = HashMap::new();
                loop_scope.insert(f.var.node.clone(), Some(f.var.span));
                scope_stack.push(loop_scope);
                Self::collect_mutably_captured_in_block(&f.body, scope_stack, out);
                scope_stack.pop();
            }
            ast::Stmt::Return(r) => {
                if let Some(ref val) = r.value {
                    Self::collect_mutably_captured_in_expr(val, scope_stack, out);
                }
            }
            ast::Stmt::Try(t) => {
                Self::collect_mutably_captured_in_block(&t.body, scope_stack, out);
                for clause in &t.except_clauses {
                    let mut exc_scope = HashMap::new();
                    if let Some(ref name) = clause.name {
                        exc_scope.insert(name.node.clone(), Some(name.span));
                    }
                    scope_stack.push(exc_scope);
                    Self::collect_mutably_captured_in_block(&clause.body, scope_stack, out);
                    scope_stack.pop();
                }
                if let Some(ref fin) = t.finally {
                    Self::collect_mutably_captured_in_block(fin, scope_stack, out);
                }
            }
            ast::Stmt::Raise(r) => {
                Self::collect_mutably_captured_in_expr(&r.expr, scope_stack, out)
            }
            ast::Stmt::Giveup(g) => {
                Self::collect_mutably_captured_in_expr(&g.expr, scope_stack, out)
            }
            ast::Stmt::Yield(y) => {
                Self::collect_mutably_captured_in_expr(&y.expr, scope_stack, out)
            }
            ast::Stmt::Block(b) => Self::collect_mutably_captured_in_block(b, scope_stack, out),
            ast::Stmt::Break(_) | ast::Stmt::Continue(_) => {}
        }
    }

    fn collect_mutably_captured_in_expr(
        expr: &ast::Expr,
        scope_stack: &mut Vec<HashMap<String, Option<Span>>>,
        out: &mut HashSet<Span>,
    ) {
        match &expr.node {
            ast::ExprKind::AnonFunction { params, body, .. } => {
                let mut locals: Vec<String> = Vec::with_capacity(params.len());
                for p in params {
                    if let Some(ref def_expr) = p.default {
                        Self::collect_mutably_captured_in_expr(def_expr, scope_stack, out);
                    }
                    locals.push(p.name.node.clone());
                }
                let mut assigned_free = HashSet::new();
                Self::collect_assigned_free_vars_in_block(body, &locals, &mut assigned_free);
                Self::record_mutated_free_vars(assigned_free, scope_stack, out);
            }
            ast::ExprKind::ArrowFunction { params, body } => {
                let locals: Vec<String> = params.iter().map(|p| p.name.node.clone()).collect();
                let mut assigned_free = HashSet::new();
                Self::collect_assigned_free_vars_in_expr(body, &locals, &mut assigned_free);
                Self::record_mutated_free_vars(assigned_free, scope_stack, out);
            }
            ast::ExprKind::BinaryOp { left, right, .. } => {
                Self::collect_mutably_captured_in_expr(left, scope_stack, out);
                Self::collect_mutably_captured_in_expr(right, scope_stack, out);
            }
            ast::ExprKind::UnaryOp { operand, .. }
            | ast::ExprKind::Await(operand)
            | ast::ExprKind::Cast { expr: operand, .. }
            | ast::ExprKind::Grouped(operand)
            | ast::ExprKind::MemberAccess {
                object: operand, ..
            } => {
                Self::collect_mutably_captured_in_expr(operand, scope_stack, out);
            }
            ast::ExprKind::Call { callee, args } => {
                Self::collect_mutably_captured_in_expr(callee, scope_stack, out);
                for arg in args {
                    Self::collect_mutably_captured_in_expr(&arg.value, scope_stack, out);
                }
            }
            ast::ExprKind::Index { object, index } => {
                Self::collect_mutably_captured_in_expr(object, scope_stack, out);
                match index {
                    ast::IndexKind::Single(idx) => {
                        Self::collect_mutably_captured_in_expr(idx, scope_stack, out);
                    }
                    ast::IndexKind::Slice { start, end, step } => {
                        if let Some(s) = start {
                            Self::collect_mutably_captured_in_expr(s, scope_stack, out);
                        }
                        if let Some(e) = end {
                            Self::collect_mutably_captured_in_expr(e, scope_stack, out);
                        }
                        if let Some(st) = step {
                            Self::collect_mutably_captured_in_expr(st, scope_stack, out);
                        }
                    }
                }
            }
            ast::ExprKind::New { args, .. } => {
                for arg in args {
                    Self::collect_mutably_captured_in_expr(&arg.value, scope_stack, out);
                }
            }
            ast::ExprKind::StructLiteral { fields, .. } => {
                for field in fields {
                    Self::collect_mutably_captured_in_expr(&field.value, scope_stack, out);
                }
            }
            ast::ExprKind::ListLiteral(elems)
            | ast::ExprKind::TupleLiteral(elems)
            | ast::ExprKind::VectorLiteral(elems) => {
                for elem in elems {
                    Self::collect_mutably_captured_in_expr(elem, scope_stack, out);
                }
            }
            ast::ExprKind::ListFill { value, count } => {
                Self::collect_mutably_captured_in_expr(value, scope_stack, out);
                Self::collect_mutably_captured_in_expr(count, scope_stack, out);
            }
            ast::ExprKind::Range { start, end } => {
                Self::collect_mutably_captured_in_expr(start, scope_stack, out);
                Self::collect_mutably_captured_in_expr(end, scope_stack, out);
            }
            ast::ExprKind::DictLiteral(entries) => {
                for entry in entries {
                    Self::collect_mutably_captured_in_expr(&entry.key, scope_stack, out);
                    Self::collect_mutably_captured_in_expr(&entry.value, scope_stack, out);
                }
            }
            ast::ExprKind::Match { scrutinee, arms } => {
                Self::collect_mutably_captured_in_expr(scrutinee, scope_stack, out);
                for arm in arms {
                    let mut arm_scope = HashMap::new();
                    if let ast::MatchPattern::EnumVariant { bindings, .. } = &arm.pattern {
                        for b in bindings {
                            if b.node != "_" {
                                arm_scope.insert(b.node.clone(), Some(b.span));
                            }
                        }
                    }
                    scope_stack.push(arm_scope);
                    Self::collect_mutably_captured_in_expr(&arm.body, scope_stack, out);
                    scope_stack.pop();
                }
            }
            ast::ExprKind::IntLiteral(_)
            | ast::ExprKind::FloatLiteral(_)
            | ast::ExprKind::HighPrecLiteral(_)
            | ast::ExprKind::CharLiteral(_)
            | ast::ExprKind::StringLiteral(_)
            | ast::ExprKind::BoolLiteral(_)
            | ast::ExprKind::NoneLiteral
            | ast::ExprKind::SelfExpr
            | ast::ExprKind::Ident(_) => {}
        }
    }

    pub(super) fn collect_assigned_free_vars_in_block(
        block: &ast::Block,
        locals: &[String],
        out: &mut HashSet<String>,
    ) {
        let mut inner_locals: Vec<String> = locals.to_vec();
        for stmt in &block.stmts {
            Self::collect_assigned_free_vars_in_stmt(stmt, &inner_locals, out);
            if let ast::Stmt::VarDecl(v) = stmt {
                inner_locals.push(v.name.node.clone());
            }
        }
    }

    fn collect_assigned_free_vars_in_stmt(
        stmt: &ast::Stmt,
        locals: &[String],
        out: &mut HashSet<String>,
    ) {
        match stmt {
            ast::Stmt::VarDecl(v) => {
                if let Some(ref init) = v.init {
                    Self::collect_assigned_free_vars_in_expr(init, locals, out);
                }
            }
            ast::Stmt::Assign(a) => {
                if let ast::ExprKind::Ident(ref name) = a.target.node {
                    if !locals.contains(name) {
                        out.insert(name.clone());
                    }
                }
                Self::collect_assigned_free_vars_in_expr(&a.target, locals, out);
                Self::collect_assigned_free_vars_in_expr(&a.value, locals, out);
            }
            ast::Stmt::Expr(e) => Self::collect_assigned_free_vars_in_expr(&e.expr, locals, out),
            ast::Stmt::If(i) => {
                Self::collect_assigned_free_vars_in_expr(&i.condition, locals, out);
                Self::collect_assigned_free_vars_in_block(&i.body, locals, out);
                for elif in &i.elif_clauses {
                    Self::collect_assigned_free_vars_in_expr(&elif.condition, locals, out);
                    Self::collect_assigned_free_vars_in_block(&elif.body, locals, out);
                }
                if let Some(ref eb) = i.else_body {
                    Self::collect_assigned_free_vars_in_block(eb, locals, out);
                }
            }
            ast::Stmt::Match(m) => {
                Self::collect_assigned_free_vars_in_expr(&m.scrutinee, locals, out);
                for arm in &m.arms {
                    let mut inner_locals = locals.to_vec();
                    if let ast::MatchPattern::EnumVariant { bindings, .. } = &arm.pattern {
                        for b in bindings {
                            if b.node != "_" {
                                inner_locals.push(b.node.clone());
                            }
                        }
                    }
                    Self::collect_assigned_free_vars_in_stmt(&arm.body, &inner_locals, out);
                }
            }
            ast::Stmt::While(w) => {
                Self::collect_assigned_free_vars_in_expr(&w.condition, locals, out);
                Self::collect_assigned_free_vars_in_block(&w.body, locals, out);
            }
            ast::Stmt::For(f) => {
                Self::collect_assigned_free_vars_in_expr(&f.iterable, locals, out);
                let mut inner_locals = locals.to_vec();
                inner_locals.push(f.var.node.clone());
                Self::collect_assigned_free_vars_in_block(&f.body, &inner_locals, out);
            }
            ast::Stmt::Return(r) => {
                if let Some(ref val) = r.value {
                    Self::collect_assigned_free_vars_in_expr(val, locals, out);
                }
            }
            ast::Stmt::Try(t) => {
                Self::collect_assigned_free_vars_in_block(&t.body, locals, out);
                for clause in &t.except_clauses {
                    let mut inner_locals = locals.to_vec();
                    if let Some(ref name) = clause.name {
                        inner_locals.push(name.node.clone());
                    }
                    Self::collect_assigned_free_vars_in_block(&clause.body, &inner_locals, out);
                }
                if let Some(ref fin) = t.finally {
                    Self::collect_assigned_free_vars_in_block(fin, locals, out);
                }
            }
            ast::Stmt::Raise(r) => Self::collect_assigned_free_vars_in_expr(&r.expr, locals, out),
            ast::Stmt::Giveup(g) => Self::collect_assigned_free_vars_in_expr(&g.expr, locals, out),
            ast::Stmt::Yield(y) => Self::collect_assigned_free_vars_in_expr(&y.expr, locals, out),
            ast::Stmt::Block(b) => Self::collect_assigned_free_vars_in_block(b, locals, out),
            ast::Stmt::Break(_) | ast::Stmt::Continue(_) => {}
        }
    }

    fn collect_assigned_free_vars_in_expr(
        expr: &ast::Expr,
        locals: &[String],
        out: &mut HashSet<String>,
    ) {
        match &expr.node {
            ast::ExprKind::AnonFunction { params, body, .. } => {
                let mut inner_locals = locals.to_vec();
                for p in params {
                    if let Some(ref def_expr) = p.default {
                        Self::collect_assigned_free_vars_in_expr(def_expr, &inner_locals, out);
                    }
                    inner_locals.push(p.name.node.clone());
                }
                Self::collect_assigned_free_vars_in_block(body, &inner_locals, out);
            }
            ast::ExprKind::ArrowFunction { params, body } => {
                let mut inner_locals = locals.to_vec();
                for p in params {
                    inner_locals.push(p.name.node.clone());
                }
                Self::collect_assigned_free_vars_in_expr(body, &inner_locals, out);
            }
            ast::ExprKind::BinaryOp { left, right, .. } => {
                Self::collect_assigned_free_vars_in_expr(left, locals, out);
                Self::collect_assigned_free_vars_in_expr(right, locals, out);
            }
            ast::ExprKind::UnaryOp { operand, .. }
            | ast::ExprKind::Await(operand)
            | ast::ExprKind::Cast { expr: operand, .. }
            | ast::ExprKind::Grouped(operand)
            | ast::ExprKind::MemberAccess {
                object: operand, ..
            } => {
                Self::collect_assigned_free_vars_in_expr(operand, locals, out);
            }
            ast::ExprKind::Call { callee, args } => {
                Self::collect_assigned_free_vars_in_expr(callee, locals, out);
                for arg in args {
                    Self::collect_assigned_free_vars_in_expr(&arg.value, locals, out);
                }
            }
            ast::ExprKind::Index { object, index } => {
                Self::collect_assigned_free_vars_in_expr(object, locals, out);
                match index {
                    ast::IndexKind::Single(idx) => {
                        Self::collect_assigned_free_vars_in_expr(idx, locals, out);
                    }
                    ast::IndexKind::Slice { start, end, step } => {
                        if let Some(s) = start {
                            Self::collect_assigned_free_vars_in_expr(s, locals, out);
                        }
                        if let Some(e) = end {
                            Self::collect_assigned_free_vars_in_expr(e, locals, out);
                        }
                        if let Some(st) = step {
                            Self::collect_assigned_free_vars_in_expr(st, locals, out);
                        }
                    }
                }
            }
            ast::ExprKind::New { args, .. } => {
                for arg in args {
                    Self::collect_assigned_free_vars_in_expr(&arg.value, locals, out);
                }
            }
            ast::ExprKind::StructLiteral { fields, .. } => {
                for field in fields {
                    Self::collect_assigned_free_vars_in_expr(&field.value, locals, out);
                }
            }
            ast::ExprKind::ListLiteral(elems)
            | ast::ExprKind::TupleLiteral(elems)
            | ast::ExprKind::VectorLiteral(elems) => {
                for elem in elems {
                    Self::collect_assigned_free_vars_in_expr(elem, locals, out);
                }
            }
            ast::ExprKind::ListFill { value, count } => {
                Self::collect_assigned_free_vars_in_expr(value, locals, out);
                Self::collect_assigned_free_vars_in_expr(count, locals, out);
            }
            ast::ExprKind::Range { start, end } => {
                Self::collect_assigned_free_vars_in_expr(start, locals, out);
                Self::collect_assigned_free_vars_in_expr(end, locals, out);
            }
            ast::ExprKind::DictLiteral(entries) => {
                for entry in entries {
                    Self::collect_assigned_free_vars_in_expr(&entry.key, locals, out);
                    Self::collect_assigned_free_vars_in_expr(&entry.value, locals, out);
                }
            }
            ast::ExprKind::Match { scrutinee, arms } => {
                Self::collect_assigned_free_vars_in_expr(scrutinee, locals, out);
                for arm in arms {
                    let mut inner_locals = locals.to_vec();
                    if let ast::MatchPattern::EnumVariant { bindings, .. } = &arm.pattern {
                        for b in bindings {
                            if b.node != "_" {
                                inner_locals.push(b.node.clone());
                            }
                        }
                    }
                    Self::collect_assigned_free_vars_in_expr(&arm.body, &inner_locals, out);
                }
            }
            ast::ExprKind::IntLiteral(_)
            | ast::ExprKind::FloatLiteral(_)
            | ast::ExprKind::HighPrecLiteral(_)
            | ast::ExprKind::CharLiteral(_)
            | ast::ExprKind::StringLiteral(_)
            | ast::ExprKind::BoolLiteral(_)
            | ast::ExprKind::NoneLiteral
            | ast::ExprKind::SelfExpr
            | ast::ExprKind::Ident(_) => {}
        }
    }

    // -- Exhaustive free variable detection for closures --

    fn find_free_vars_block(&self, block: &ast::Block, local_names: &[String]) -> Vec<String> {
        let mut free = Vec::new();
        self.find_free_vars_block_inner(block, local_names, &mut free);
        free
    }

    fn find_free_vars_expr(&self, expr: &ast::Expr, local_names: &[String]) -> Vec<String> {
        let mut free = Vec::new();
        self.find_free_vars_in_expr(expr, local_names, &mut free);
        free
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
            ast::Stmt::Match(m) => {
                self.find_free_vars_in_expr(&m.scrutinee, locals, free);
                for arm in &m.arms {
                    let mut inner_locals = locals.to_vec();
                    if let ast::MatchPattern::EnumVariant { bindings, .. } = &arm.pattern {
                        for b in bindings {
                            if b.node != "_" {
                                inner_locals.push(b.node.clone());
                            }
                        }
                    }
                    self.find_free_vars_stmt(&arm.body, &inner_locals, free);
                }
            }
            ast::Stmt::While(w) => {
                self.find_free_vars_in_expr(&w.condition, locals, free);
                self.find_free_vars_block_inner(&w.body, locals, free);
            }
            ast::Stmt::For(f) => {
                self.find_free_vars_in_expr(&f.iterable, locals, free);
                let mut inner_locals = locals.to_vec();
                inner_locals.push(f.var.node.clone());
                self.find_free_vars_block_inner(&f.body, &inner_locals, free);
            }
            ast::Stmt::Break(_) | ast::Stmt::Continue(_) => {}
            ast::Stmt::Return(r) => {
                if let Some(ref val) = r.value {
                    self.find_free_vars_in_expr(val, locals, free);
                }
            }
            ast::Stmt::Try(t) => {
                self.find_free_vars_block_inner(&t.body, locals, free);
                for clause in &t.except_clauses {
                    let mut inner_locals = locals.to_vec();
                    if let Some(ref name) = clause.name {
                        inner_locals.push(name.node.clone());
                    }
                    self.find_free_vars_block_inner(&clause.body, &inner_locals, free);
                }
                if let Some(ref fin) = t.finally {
                    self.find_free_vars_block_inner(fin, locals, free);
                }
            }
            ast::Stmt::Raise(r) => {
                self.find_free_vars_in_expr(&r.expr, locals, free);
            }
            ast::Stmt::Giveup(g) => {
                self.find_free_vars_in_expr(&g.expr, locals, free);
            }
            ast::Stmt::Yield(y) => {
                self.find_free_vars_in_expr(&y.expr, locals, free);
            }
            ast::Stmt::Block(b) => {
                self.find_free_vars_block_inner(b, locals, free);
            }
        }
    }

    fn find_free_vars_in_expr(&self, expr: &ast::Expr, locals: &[String], free: &mut Vec<String>) {
        match &expr.node {
            ast::ExprKind::IntLiteral(_)
            | ast::ExprKind::FloatLiteral(_)
            | ast::ExprKind::HighPrecLiteral(_)
            | ast::ExprKind::CharLiteral(_)
            | ast::ExprKind::StringLiteral(_)
            | ast::ExprKind::BoolLiteral(_)
            | ast::ExprKind::NoneLiteral => {}
            ast::ExprKind::SelfExpr => {
                if !locals.iter().any(|l| l == "self")
                    && !free.iter().any(|f| f == "self")
                    && self.lookup_capture_source("self", false).is_some()
                {
                    free.push("self".to_string());
                }
            }
            ast::ExprKind::Ident(name) => {
                if name == "super"
                    && !locals.iter().any(|l| l == "super")
                    && self
                        .current_class
                        .as_deref()
                        .and_then(|c| self.classes.get(c))
                        .is_some_and(|ci| ci.super_class.is_some())
                {
                    if !locals.iter().any(|l| l == "self")
                        && !free.iter().any(|f| f == "self")
                        && self.lookup_capture_source("self", false).is_some()
                    {
                        free.push("self".to_string());
                    }
                    return;
                }
                let is_enclosing_var = self.lookup_capture_source(name, false).is_some();
                let is_known_non_var = !is_enclosing_var
                    && (self.lookup_visible_module_const(name).is_some()
                        || self.functions.contains_key(name)
                        || self.classes.contains_key(name)
                        || self.enums.contains_key(name)
                        || self.extern_names.contains(name)
                        || is_builtin(name)
                        || is_stdlib_intrinsic(name));
                if !locals.contains(name) && !free.contains(name) && !is_known_non_var {
                    free.push(name.clone());
                }
            }
            ast::ExprKind::BinaryOp {
                op: _,
                left,
                right,
            } => {
                self.find_free_vars_in_expr(left, locals, free);
                self.find_free_vars_in_expr(right, locals, free);
            }
            ast::ExprKind::UnaryOp { op: _, operand } => {
                self.find_free_vars_in_expr(operand, locals, free);
            }
            ast::ExprKind::MemberAccess { object, field: _ } => {
                self.find_free_vars_in_expr(object, locals, free);
            }
            ast::ExprKind::Call { callee, args } => {
                self.find_free_vars_in_expr(callee, locals, free);
                for arg in args {
                    self.find_free_vars_in_expr(&arg.value, locals, free);
                }
            }
            ast::ExprKind::Index { object, index } => {
                self.find_free_vars_in_expr(object, locals, free);
                match index {
                    ast::IndexKind::Single(idx) => {
                        self.find_free_vars_in_expr(idx, locals, free);
                    }
                    ast::IndexKind::Slice { start, end, step } => {
                        if let Some(s) = start {
                            self.find_free_vars_in_expr(s, locals, free);
                        }
                        if let Some(e) = end {
                            self.find_free_vars_in_expr(e, locals, free);
                        }
                        if let Some(st) = step {
                            self.find_free_vars_in_expr(st, locals, free);
                        }
                    }
                }
            }
            ast::ExprKind::New { type_ref: _, args } => {
                for arg in args {
                    self.find_free_vars_in_expr(&arg.value, locals, free);
                }
            }
            ast::ExprKind::StructLiteral {
                type_name: _,
                fields,
            } => {
                for field in fields {
                    self.find_free_vars_in_expr(&field.value, locals, free);
                }
            }
            ast::ExprKind::ListLiteral(elems) => {
                for elem in elems {
                    self.find_free_vars_in_expr(elem, locals, free);
                }
            }
            ast::ExprKind::ListFill { value, count } => {
                self.find_free_vars_in_expr(value, locals, free);
                self.find_free_vars_in_expr(count, locals, free);
            }
            ast::ExprKind::Range { start, end } => {
                self.find_free_vars_in_expr(start, locals, free);
                self.find_free_vars_in_expr(end, locals, free);
            }
            ast::ExprKind::TupleLiteral(elems) => {
                for elem in elems {
                    self.find_free_vars_in_expr(elem, locals, free);
                }
            }
            ast::ExprKind::DictLiteral(entries) => {
                for entry in entries {
                    self.find_free_vars_in_expr(&entry.key, locals, free);
                    self.find_free_vars_in_expr(&entry.value, locals, free);
                }
            }
            ast::ExprKind::VectorLiteral(elems) => {
                for elem in elems {
                    self.find_free_vars_in_expr(elem, locals, free);
                }
            }
            ast::ExprKind::AnonFunction {
                is_async: _,
                params,
                return_type: _,
                body,
            } => {
                let mut inner_locals = locals.to_vec();
                for p in params {
                    if let Some(ref def_expr) = p.default {
                        self.find_free_vars_in_expr(def_expr, &inner_locals, free);
                    }
                    inner_locals.push(p.name.node.clone());
                }
                self.find_free_vars_block_inner(body, &inner_locals, free);
            }
            ast::ExprKind::ArrowFunction { params, body } => {
                let mut inner_locals = locals.to_vec();
                for p in params {
                    inner_locals.push(p.name.node.clone());
                }
                self.find_free_vars_in_expr(body, &inner_locals, free);
            }
            ast::ExprKind::Await(inner) => {
                self.find_free_vars_in_expr(inner, locals, free);
            }
            ast::ExprKind::Cast {
                target_type: _,
                expr: inner,
            } => {
                self.find_free_vars_in_expr(inner, locals, free);
            }
            ast::ExprKind::Grouped(inner) => {
                self.find_free_vars_in_expr(inner, locals, free);
            }
            ast::ExprKind::Match { scrutinee, arms } => {
                self.find_free_vars_in_expr(scrutinee, locals, free);
                for arm in arms {
                    let mut inner_locals = locals.to_vec();
                    if let ast::MatchPattern::EnumVariant { bindings, .. } = &arm.pattern {
                        for b in bindings {
                            if b.node != "_" {
                                inner_locals.push(b.node.clone());
                            }
                        }
                    }
                    self.find_free_vars_in_expr(&arm.body, &inner_locals, free);
                }
            }
        }
    }
}
