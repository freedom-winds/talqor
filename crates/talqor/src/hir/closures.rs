//! Anonymous function and arrow function HIR lowering with session-scoped
//! closure synthesis and exhaustive free-variable analysis.

use super::intrinsics::{is_builtin, is_stdlib_intrinsic};
use super::nodes::{FuncSig, HirExpr, HirFunction, HirLowering, HirParam, HirStmt};
use super::ty::TyKind;
use crate::ast;
use crate::common::Span;
use std::collections::HashSet;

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

        let mut captures = Vec::new();
        let mut weak_captures = HashSet::new();
        for name in &free_vars {
            if let Some((ty, is_weak)) = self.lookup_capture_source(name) {
                captures.push((name.clone(), ty));
                if is_weak {
                    weak_captures.insert(name.clone());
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
            resolved_params.push((p.name.node.clone(), ty.clone()));
            hir_params.push(HirParam {
                name: p.name.node.clone(),
                ty,
            });
        }

        let explicit_return_ty = return_type.map(|t| self.resolve_type(t));

        let prev_floor = self.closure_scope_floor;
        self.closure_scope_floor = self.scopes.len();
        self.push_scope();
        for (param_name, param_ty) in resolved_params {
            self.define_var(&param_name, param_ty);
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

        let return_ty = explicit_return_ty.unwrap_or_else(|| {
            let inferred = Self::infer_hir_body_return_ty(&hir_body);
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

        let mut captures = Vec::new();
        let mut weak_captures = HashSet::new();
        for name in &free_vars {
            if let Some((ty, is_weak)) = self.lookup_capture_source(name) {
                captures.push((name.clone(), ty));
                if is_weak {
                    weak_captures.insert(name.clone());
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
            resolved_params.push((p.name.node.clone(), ty.clone()));
            hir_params.push(HirParam {
                name: p.name.node.clone(),
                ty,
            });
        }

        let prev_floor = self.closure_scope_floor;
        self.closure_scope_floor = self.scopes.len();
        self.push_scope();
        for (param_name, param_ty) in resolved_params {
            self.define_var(&param_name, param_ty);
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

    fn lookup_capture_source(&self, name: &str) -> Option<(TyKind, bool)> {
        if self.closure_scope_floor > 0 {
            let floor = self.closure_scope_floor.min(self.scopes.len());
            for scope in self.scopes[floor..].iter().rev() {
                if let Some(info) = scope.get(name) {
                    let ty = if info.is_weak {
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
        let ty = if info.is_weak {
            info.ty.clone()
        } else if self.narrowed_non_null.contains(name) {
            info.ty.non_null().clone()
        } else {
            info.ty.clone()
        };
        Some((ty, info.is_weak))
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
                    && self.lookup_capture_source("self").is_some()
                {
                    free.push("self".to_string());
                }
            }
            ast::ExprKind::Ident(name) => {
                let is_enclosing_var = self.lookup_capture_source(name).is_some();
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
        }
    }
}
