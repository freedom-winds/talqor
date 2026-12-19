use talqor::ast;

pub fn format_program(program: &ast::Program) -> String {
    let mut printer = PrettyPrinter::new();
    printer.write_program(program);
    printer.finish()
}

pub fn format_type_ref(ty: &ast::TypeRef) -> String {
    if let Some(fn_sig) = &ty.fn_sig {
        let mut inner = String::from("fn(");
        inner.push_str(
            &fn_sig
                .params
                .iter()
                .map(format_type_ref)
                .collect::<Vec<_>>()
                .join(", "),
        );
        inner.push(')');
        if let Some(ret) = &fn_sig.ret {
            inner.push_str(" -> ");
            inner.push_str(&format_type_ref(ret));
        }
        return if ty.nullable {
            format!("({})?", inner)
        } else {
            inner
        };
    }
    let mut out = ty
        .segments
        .iter()
        .map(|segment| segment.node.as_str())
        .collect::<Vec<_>>()
        .join(".");
    if !ty.type_args.is_empty() {
        out.push('[');
        out.push_str(
            &ty.type_args
                .iter()
                .map(format_type_ref)
                .collect::<Vec<_>>()
                .join(", "),
        );
        out.push(']');
    }
    if ty.nullable {
        out.push('?');
    }
    out
}

pub fn function_signature(function: &ast::FunctionDecl) -> String {
    let mut out = String::new();
    if function.is_override {
        out.push_str("override ");
    }
    if function.is_async {
        out.push_str("async ");
    }
    out.push_str("fn ");
    out.push_str(&function.name.node);
    out.push('(');
    out.push_str(&format_params(&function.params));
    out.push(')');
    if let Some(return_type) = &function.return_type {
        out.push_str(" -> ");
        out.push_str(&format_type_ref(return_type));
    }
    out
}

pub fn iterator_signature(iterator: &ast::IteratorDecl) -> String {
    let mut out = String::from("iter ");
    out.push_str(&iterator.name.node);
    out.push('(');
    out.push_str(&format_params(&iterator.params));
    out.push(')');
    if let Some(return_type) = &iterator.return_type {
        out.push_str(" -> ");
        out.push_str(&format_type_ref(return_type));
    }
    out
}

pub fn extern_signature(extern_decl: &ast::ExternDecl) -> String {
    let mut out = format!(
        "extern \"{}\" fn {}",
        extern_decl.abi.node, extern_decl.name.node
    );
    out.push('(');
    out.push_str(&format_params(&extern_decl.params));
    out.push(')');
    if let Some(return_type) = &extern_decl.return_type {
        out.push_str(" -> ");
        out.push_str(&format_type_ref(return_type));
    }
    out
}

pub fn field_signature(field: &ast::FieldDecl) -> String {
    let mut out = String::new();
    match (field.mutable, field.is_weak) {
        (true, false) => out.push_str("let "),
        (false, false) => out.push_str("const "),
        (true, true) => out.push_str("weak "),
        (false, true) => out.push_str("const weak "),
    }
    out.push_str(&field.name.node);
    if let Some(type_ann) = &field.type_ann {
        out.push_str(": ");
        out.push_str(&format_type_ref(type_ann));
    }
    if let Some(default) = &field.default {
        out.push_str(" = ");
        out.push_str(&format_expr(default));
    }
    out
}

pub fn enum_variant_signature(variant: &ast::EnumVariant) -> String {
    let mut out = variant.name.node.clone();
    if !variant.fields.is_empty() {
        out.push('(');
        out.push_str(
            &variant
                .fields
                .iter()
                .map(format_type_ref)
                .collect::<Vec<_>>()
                .join(", "),
        );
        out.push(')');
    }
    if let Some(discriminant) = &variant.discriminant {
        out.push_str(" = ");
        out.push_str(&format_expr(discriminant));
    }
    out
}

pub fn var_decl_signature(var_decl: &ast::VarDeclStmt) -> String {
    let mut out = String::new();
    if var_decl.is_exported {
        out.push_str("export ");
    }
    out.push_str(match var_decl.prefix {
        ast::VarPrefix::Let => "let ",
        ast::VarPrefix::Const => "const ",
        ast::VarPrefix::Global => "global ",
        ast::VarPrefix::Local => "local ",
    });
    if var_decl.is_weak {
        out.push_str("weak ");
    }
    out.push_str(&var_decl.name.node);
    if let Some(type_ann) = &var_decl.type_ann {
        out.push_str(": ");
        out.push_str(&format_type_ref(type_ann));
    }
    if let Some(init) = &var_decl.init {
        out.push_str(" = ");
        out.push_str(&format_expr(init));
    }
    out
}

pub fn format_expr(expr: &ast::Expr) -> String {
    format_expr_prec(expr, 0)
}

fn format_params(params: &[ast::Param]) -> String {
    params
        .iter()
        .map(format_param)
        .collect::<Vec<_>>()
        .join(", ")
}

fn format_param(param: &ast::Param) -> String {
    let mut out = String::new();
    if param.is_variadic {
        out.push_str("...");
    }
    out.push_str(&param.name.node);
    out.push_str(": ");
    out.push_str(&format_type_ref(&param.type_ann));
    if let Some(default) = &param.default {
        out.push_str(" = ");
        out.push_str(&format_expr(default));
    }
    out
}

fn format_annotations(annotations: &[ast::Annotation]) -> String {
    annotations
        .iter()
        .map(|annotation| format!("@{}", annotation.name.node))
        .collect::<Vec<_>>()
        .join("\n")
}

struct PrettyPrinter {
    out: String,
    indent: usize,
}

impl PrettyPrinter {
    fn new() -> Self {
        Self {
            out: String::new(),
            indent: 0,
        }
    }

    fn finish(mut self) -> String {
        if !self.out.ends_with('\n') {
            self.out.push('\n');
        }
        self.out
    }

    fn write_program(&mut self, program: &ast::Program) {
        for (index, decl) in program.decls.iter().enumerate() {
            if index > 0 {
                self.out.push_str("\n\n");
            }
            self.write_top_level_decl(decl);
            if program
                .decls
                .get(index + 1)
                .map(is_empty_block_top_decl)
                .unwrap_or(false)
                && is_simple_top_decl(decl)
            {
                self.out.push(';');
            }
        }
    }

    fn write_top_level_decl(&mut self, decl: &ast::TopLevelDecl) {
        match decl {
            ast::TopLevelDecl::Import(import_decl) => self.write_import(import_decl),
            ast::TopLevelDecl::Export(export_decl) => self.write_export(export_decl),
            ast::TopLevelDecl::VarDecl(var_decl) => {
                self.out.push_str(&var_decl_signature(var_decl));
            }
            ast::TopLevelDecl::Function(function) => self.write_function(function),
            ast::TopLevelDecl::Extern(extern_decl) => {
                self.out.push_str(&extern_signature(extern_decl));
            }
            ast::TopLevelDecl::Class(class_decl) => self.write_class(class_decl),
            ast::TopLevelDecl::Structure(structure_decl) => self.write_structure(structure_decl),
            ast::TopLevelDecl::Enum(enum_decl) => self.write_enum(enum_decl),
            ast::TopLevelDecl::Iterator(iterator) => self.write_iterator(iterator),
            ast::TopLevelDecl::Stmt(stmt) => self.write_stmt(stmt),
        }
    }

    fn write_import(&mut self, import_decl: &ast::ImportDecl) {
        let module_path = import_decl
            .module_path
            .iter()
            .map(|segment| segment.node.as_str())
            .collect::<Vec<_>>()
            .join(".");
        match &import_decl.items {
            ast::ImportItems::Module => {
                self.out.push_str("import ");
                self.out.push_str(&module_path);
                if let Some(alias) = &import_decl.alias {
                    self.out.push_str(" as ");
                    self.out.push_str(&alias.node);
                }
            }
            ast::ImportItems::Names(names) => {
                self.out.push_str("from ");
                self.out.push_str(&module_path);
                if let Some(mode) = import_decl.mode {
                    self.out.push(' ');
                    self.out.push_str(match mode {
                        ast::ImportMode::Strict => "strict",
                        ast::ImportMode::Loose => "loose",
                    });
                }
                self.out.push_str(" import ");
                self.out.push_str(
                    &names
                        .iter()
                        .map(|name| name.node.as_str())
                        .collect::<Vec<_>>()
                        .join(", "),
                );
                if let Some(alias) = &import_decl.alias {
                    self.out.push_str(" as ");
                    self.out.push_str(&alias.node);
                }
            }
            ast::ImportItems::Wildcard => {
                self.out.push_str("from ");
                self.out.push_str(&module_path);
                if let Some(mode) = import_decl.mode {
                    self.out.push(' ');
                    self.out.push_str(match mode {
                        ast::ImportMode::Strict => "strict",
                        ast::ImportMode::Loose => "loose",
                    });
                }
                self.out.push_str(" import *");
                if let Some(alias) = &import_decl.alias {
                    self.out.push_str(" as ");
                    self.out.push_str(&alias.node);
                }
            }
        }
    }

    fn write_export(&mut self, export_decl: &ast::ExportDecl) {
        self.out.push_str("export ");
        self.out.push_str(
            &export_decl
                .names
                .iter()
                .map(|name| name.node.as_str())
                .collect::<Vec<_>>()
                .join(", "),
        );
    }

    fn write_function(&mut self, function: &ast::FunctionDecl) {
        if !function.annotations.is_empty() {
            self.out
                .push_str(&format_annotations(&function.annotations));
            self.out.push('\n');
        }
        self.out.push_str(&function_signature(function));
        self.out.push(' ');
        self.write_block(&function.body);
    }

    fn write_iterator(&mut self, iterator: &ast::IteratorDecl) {
        if !iterator.annotations.is_empty() {
            self.out
                .push_str(&format_annotations(&iterator.annotations));
            self.out.push('\n');
        }
        self.out.push_str(&iterator_signature(iterator));
        self.out.push(' ');
        self.write_block(&iterator.body);
    }

    fn write_class(&mut self, class_decl: &ast::ClassDecl) {
        if !class_decl.annotations.is_empty() {
            self.out
                .push_str(&format_annotations(&class_decl.annotations));
            self.out.push('\n');
        }
        self.out.push_str("class ");
        self.out.push_str(&class_decl.name.node);
        if let Some(ref sup) = class_decl.super_class {
            self.out.push_str(" : ");
            self.out.push_str(&sup.node);
        }
        self.out.push(' ');
        self.write_class_body(&class_decl.members);
    }

    fn write_structure(&mut self, structure_decl: &ast::StructureDecl) {
        if !structure_decl.annotations.is_empty() {
            self.out
                .push_str(&format_annotations(&structure_decl.annotations));
            self.out.push('\n');
        }
        self.out.push_str("struct ");
        self.out.push_str(&structure_decl.name.node);
        self.out.push(' ');
        self.write_structure_body(&structure_decl.members);
    }

    fn write_enum(&mut self, enum_decl: &ast::EnumDecl) {
        if !enum_decl.annotations.is_empty() {
            self.out
                .push_str(&format_annotations(&enum_decl.annotations));
            self.out.push('\n');
        }
        self.out.push_str("enum ");
        self.out.push_str(&enum_decl.name.node);
        self.out.push_str(" {\n");
        self.indent += 1;
        for variant in &enum_decl.variants {
            self.write_indent();
            self.out.push_str(&enum_variant_signature(variant));
            self.out.push_str(",\n");
        }
        self.indent -= 1;
        self.write_indent();
        self.out.push('}');
    }

    fn write_class_body(&mut self, members: &[ast::ClassMember]) {
        self.out.push_str("{\n");
        self.indent += 1;
        for (index, member) in members.iter().enumerate() {
            self.write_indent();
            match member {
                ast::ClassMember::Field(field) => self.write_field(field),
                ast::ClassMember::Method(method) => self.write_function(method),
            }
            if index + 1 < members.len() {
                self.out.push_str("\n\n");
            } else {
                self.out.push('\n');
            }
        }
        self.indent -= 1;
        self.write_indent();
        self.out.push('}');
    }

    fn write_structure_body(&mut self, members: &[ast::StructureMember]) {
        self.out.push_str("{\n");
        self.indent += 1;
        for (index, member) in members.iter().enumerate() {
            self.write_indent();
            match member {
                ast::StructureMember::Field(field) => self.write_field(field),
                ast::StructureMember::Method(method) => self.write_function(method),
            }
            if index + 1 < members.len() {
                self.out.push_str("\n\n");
            } else {
                self.out.push('\n');
            }
        }
        self.indent -= 1;
        self.write_indent();
        self.out.push('}');
    }

    fn write_field(&mut self, field: &ast::FieldDecl) {
        if !field.annotations.is_empty() {
            self.out.push_str(&format_annotations(&field.annotations));
            self.out.push('\n');
            self.write_indent();
        }
        self.out.push_str(&field_signature(field));
    }

    fn write_block(&mut self, block: &ast::Block) {
        self.out.push_str("{\n");
        self.indent += 1;
        for (index, stmt) in block.stmts.iter().enumerate() {
            self.write_indent();
            self.write_stmt(stmt);
            if block
                .stmts
                .get(index + 1)
                .map(is_empty_block_stmt)
                .unwrap_or(false)
                && is_simple_stmt(stmt)
            {
                self.out.push(';');
            }
            self.out.push('\n');
        }
        self.indent -= 1;
        self.write_indent();
        self.out.push('}');
    }

    fn write_stmt(&mut self, stmt: &ast::Stmt) {
        match stmt {
            ast::Stmt::VarDecl(var_decl) => {
                self.out.push_str(&var_decl_signature(var_decl));
            }
            ast::Stmt::Assign(assign) => {
                self.out.push_str(&format_expr(&assign.target));
                match assign.op {
                    None => self.out.push_str(" = "),
                    Some(op) => {
                        let (_, _, op_text) = binary_op_info(op);
                        self.out.push(' ');
                        self.out.push_str(op_text);
                        self.out.push_str("= ");
                    }
                }
                self.out.push_str(&format_expr(&assign.value));
            }
            ast::Stmt::Expr(expr_stmt) => {
                self.out.push_str(&format_expr(&expr_stmt.expr));
            }
            ast::Stmt::If(if_stmt) => self.write_if_stmt(if_stmt),
            ast::Stmt::Match(match_stmt) => self.write_match_stmt(match_stmt),
            ast::Stmt::While(while_stmt) => {
                self.out.push_str("while ");
                self.out.push_str(&format_header_expr(&while_stmt.condition));
                self.out.push(' ');
                self.write_block(&while_stmt.body);
            }
            ast::Stmt::For(for_stmt) => {
                self.out.push_str("for ");
                self.out.push_str(&for_stmt.var.node);
                self.out.push_str(" in ");
                self.out.push_str(&format_header_expr(&for_stmt.iterable));
                self.out.push(' ');
                self.write_block(&for_stmt.body);
            }
            ast::Stmt::Break(_) => self.out.push_str("break"),
            ast::Stmt::Continue(_) => self.out.push_str("continue"),
            ast::Stmt::Return(return_stmt) => {
                self.out.push_str("return");
                if let Some(value) = &return_stmt.value {
                    self.out.push(' ');
                    self.out.push_str(&format_expr(value));
                }
            }
            ast::Stmt::Try(try_stmt) => self.write_try_stmt(try_stmt),
            ast::Stmt::Raise(raise_stmt) => {
                self.out.push_str("raise ");
                self.out.push_str(&format_expr(&raise_stmt.expr));
            }
            ast::Stmt::Giveup(giveup_stmt) => {
                self.out.push_str("giveup ");
                self.out.push_str(&format_expr(&giveup_stmt.expr));
            }
            ast::Stmt::Yield(yield_stmt) => {
                self.out.push_str("yield ");
                self.out.push_str(&format_expr(&yield_stmt.expr));
            }
            ast::Stmt::Block(block) => self.write_block(block),
        }
    }

    fn write_if_stmt(&mut self, if_stmt: &ast::IfStmt) {
        self.out.push_str("if ");
        self.out.push_str(&format_header_expr(&if_stmt.condition));
        self.out.push(' ');
        self.write_block(&if_stmt.body);
        for elif_clause in &if_stmt.elif_clauses {
            self.out.push_str(" elif ");
            self.out.push_str(&format_header_expr(&elif_clause.condition));
            self.out.push(' ');
            self.write_block(&elif_clause.body);
        }
        if let Some(else_body) = &if_stmt.else_body {
            self.out.push_str(" else ");
            self.write_block(else_body);
        }
    }

    fn write_match_stmt(&mut self, match_stmt: &ast::MatchStmt) {
        self.out.push_str("match ");
        self.out.push_str(&format_header_expr(&match_stmt.scrutinee));
        self.out.push_str(" {\n");
        self.indent += 1;
        for arm in &match_stmt.arms {
            self.write_indent();
            self.out.push_str(&format_match_pattern(&arm.pattern));
            self.out.push_str(" => ");
            self.write_stmt(&arm.body);
            self.out.push_str(",\n");
        }
        self.indent -= 1;
        self.write_indent();
        self.out.push('}');
    }

    fn write_try_stmt(&mut self, try_stmt: &ast::TryStmt) {
        self.out.push_str("try ");
        self.write_block(&try_stmt.body);
        for except_clause in &try_stmt.except_clauses {
            self.out.push_str(" except (");
            self.out
                .push_str(&format_type_ref(&except_clause.exception_type));
            if let Some(name) = &except_clause.name {
                self.out.push(' ');
                self.out.push_str(&name.node);
            }
            self.out.push_str(") ");
            self.write_block(&except_clause.body);
        }
        if let Some(finally_body) = &try_stmt.finally {
            self.out.push_str(" finally ");
            self.write_block(finally_body);
        }
    }

    fn write_indent(&mut self) {
        for _ in 0..self.indent {
            self.out.push_str("    ");
        }
    }
}

fn format_expr_prec(expr: &ast::Expr, min_prec: u8) -> String {
    let (text, prec) = match &expr.node {
        ast::ExprKind::IntLiteral(text)
        | ast::ExprKind::FloatLiteral(text)
        | ast::ExprKind::HighPrecLiteral(text)
        | ast::ExprKind::CharLiteral(text)
        | ast::ExprKind::StringLiteral(text) => (text.clone(), 100),
        ast::ExprKind::BoolLiteral(value) => {
            ((if *value { "true" } else { "false" }).to_string(), 100)
        }
        ast::ExprKind::NoneLiteral => ("none".to_string(), 100),
        ast::ExprKind::Ident(name) => (name.clone(), 100),
        ast::ExprKind::SelfExpr => ("self".to_string(), 100),
        ast::ExprKind::UnaryOp { op, operand } => {
            let text = format!(
                "{}{}",
                match op {
                    ast::UnaryOp::Neg => "-",
                    ast::UnaryOp::Not => "!",
                    ast::UnaryOp::BitNot => "~",
                },
                format_expr_prec(operand, 80)
            );
            (text, 80)
        }
        ast::ExprKind::BinaryOp { op, left, right } => {
            let (prec, right_assoc, op_text) = binary_op_info(*op);
            let left_text = if right_assoc {
                format_expr_prec(left, prec + 1)
            } else {
                format_expr_prec(left, prec)
            };
            let right_text = if right_assoc {
                format_expr_prec(right, prec)
            } else {
                format_expr_prec(right, prec + 1)
            };
            (format!("{} {} {}", left_text, op_text, right_text), prec)
        }
        ast::ExprKind::MemberAccess { object, field } => (
            format!("{}.{}", format_expr_prec(object, 90), field.node),
            90,
        ),
        ast::ExprKind::Call { callee, args } => {
            let args = args
                .iter()
                .map(format_argument)
                .collect::<Vec<_>>()
                .join(", ");
            (format!("{}({})", format_expr_prec(callee, 90), args), 90)
        }
        ast::ExprKind::Index { object, index } => (
            format!("{}[{}]", format_expr_prec(object, 90), format_index(index)),
            90,
        ),
        ast::ExprKind::New { type_ref, args } => {
            let args = args
                .iter()
                .map(format_argument)
                .collect::<Vec<_>>()
                .join(", ");
            (format!("new {}({})", format_type_ref(type_ref), args), 85)
        }
        ast::ExprKind::StructLiteral { type_name, fields } => {
            let name = type_name
                .iter()
                .map(|segment| segment.node.as_str())
                .collect::<Vec<_>>()
                .join(".");
            let text = if fields.is_empty() {
                format!("{} {{}}", name)
            } else {
                let fields = fields
                    .iter()
                    .map(|field| format!("{}: {}", field.name.node, format_expr(&field.value)))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{} {{ {} }}", name, fields)
            };
            (text, 95)
        }
        ast::ExprKind::ListLiteral(elements) => {
            let elements = elements
                .iter()
                .map(format_expr)
                .collect::<Vec<_>>()
                .join(", ");
            (format!("[{}]", elements), 100)
        }
        ast::ExprKind::ListFill { value, count } => (
            format!("[{}; {}]", format_expr(value), format_expr(count)),
            100,
        ),
        ast::ExprKind::Range { start, end } => (
            format!(
                "{}..{}",
                format_expr_prec(start, 40),
                format_expr_prec(end, 40)
            ),
            38,
        ),
        ast::ExprKind::TupleLiteral(elements) => {
            let formatted = elements.iter().map(format_expr).collect::<Vec<_>>();
            let joined = formatted.join(", ");
            let text = if formatted.len() == 1 {
                format!("({},)", joined)
            } else {
                format!("({})", joined)
            };
            (text, 100)
        }
        ast::ExprKind::DictLiteral(entries) => {
            let text = if entries.is_empty() {
                "{}".to_string()
            } else {
                let entries = entries
                    .iter()
                    .map(|entry| {
                        format!("{}: {}", format_expr(&entry.key), format_expr(&entry.value))
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{{ {} }}", entries)
            };
            (text, 100)
        }
        ast::ExprKind::VectorLiteral(elements) => {
            let elements = elements
                .iter()
                .map(format_expr)
                .collect::<Vec<_>>()
                .join(", ");
            (format!("vector[{}]", elements), 100)
        }
        ast::ExprKind::AnonFunction {
            is_async,
            params,
            return_type,
            body,
        } => {
            let mut printer = PrettyPrinter::new();
            if *is_async {
                printer.out.push_str("async ");
            }
            printer.out.push_str("fn (");
            printer.out.push_str(&format_params(params));
            printer.out.push(')');
            if let Some(return_type) = return_type {
                printer.out.push_str(" -> ");
                printer.out.push_str(&format_type_ref(return_type));
            }
            printer.out.push(' ');
            printer.write_block(body);
            (printer.out, 5)
        }
        ast::ExprKind::ArrowFunction { params, body } => {
            let params = params
                .iter()
                .map(|param| {
                    if let Some(type_ann) = &param.type_ann {
                        format!("{}: {}", param.name.node, format_type_ref(type_ann))
                    } else {
                        param.name.node.clone()
                    }
                })
                .collect::<Vec<_>>()
                .join(", ");
            (format!("({}) => {}", params, format_expr(body)), 5)
        }
        ast::ExprKind::Await(inner) => (format!("await {}", format_expr_prec(inner, 80)), 80),
        ast::ExprKind::Cast { target_type, expr } => (
            format!("({})({})", format_type_ref(target_type), format_expr(expr)),
            85,
        ),
        ast::ExprKind::Grouped(inner) => (format!("({})", format_expr(inner)), 100),
        ast::ExprKind::Match { scrutinee, arms } => {
            let mut out = format!("match {} {{\n", format_header_expr(scrutinee));
            for arm in arms {
                out.push_str("    ");
                out.push_str(&format_match_pattern(&arm.pattern));
                out.push_str(" => ");
                out.push_str(&format_expr(&arm.body));
                out.push_str(",\n");
            }
            out.push('}');
            (out, 100)
        }
    };

    if prec < min_prec {
        format!("({})", text)
    } else {
        text
    }
}

fn is_empty_block_stmt(stmt: &ast::Stmt) -> bool {
    matches!(stmt, ast::Stmt::Block(block) if block.stmts.is_empty())
}

fn is_empty_block_top_decl(decl: &ast::TopLevelDecl) -> bool {
    matches!(decl, ast::TopLevelDecl::Stmt(stmt) if is_empty_block_stmt(stmt))
}

fn is_simple_stmt(stmt: &ast::Stmt) -> bool {
    matches!(
        stmt,
        ast::Stmt::VarDecl(_)
            | ast::Stmt::Assign(_)
            | ast::Stmt::Expr(_)
            | ast::Stmt::Return(_)
            | ast::Stmt::Raise(_)
            | ast::Stmt::Giveup(_)
            | ast::Stmt::Yield(_)
    )
}

fn is_simple_top_decl(decl: &ast::TopLevelDecl) -> bool {
    matches!(decl, ast::TopLevelDecl::VarDecl(_))
        || matches!(decl, ast::TopLevelDecl::Stmt(stmt) if is_simple_stmt(stmt))
}

fn format_header_expr(expr: &ast::Expr) -> String {
    let mut inner = expr;
    while let ast::ExprKind::Grouped(grouped) = &inner.node {
        inner = grouped;
    }
    let formatted = format_expr(inner);
    if will_expose_struct_literal(inner, 0) {
        format!("({})", formatted)
    } else {
        formatted
    }
}

fn expr_prec(expr: &ast::Expr) -> u8 {
    match &expr.node {
        ast::ExprKind::IntLiteral(_)
        | ast::ExprKind::FloatLiteral(_)
        | ast::ExprKind::HighPrecLiteral(_)
        | ast::ExprKind::CharLiteral(_)
        | ast::ExprKind::StringLiteral(_)
        | ast::ExprKind::BoolLiteral(_)
        | ast::ExprKind::NoneLiteral
        | ast::ExprKind::Ident(_)
        | ast::ExprKind::SelfExpr
        | ast::ExprKind::ListLiteral(_)
        | ast::ExprKind::ListFill { .. }
        | ast::ExprKind::TupleLiteral(_)
        | ast::ExprKind::DictLiteral(_)
        | ast::ExprKind::VectorLiteral(_)
        | ast::ExprKind::Grouped(_)
        | ast::ExprKind::Match { .. } => 100,
        ast::ExprKind::StructLiteral { .. } => 95,
        ast::ExprKind::MemberAccess { .. }
        | ast::ExprKind::Call { .. }
        | ast::ExprKind::Index { .. } => 90,
        ast::ExprKind::New { .. } | ast::ExprKind::Cast { .. } => 85,
        ast::ExprKind::UnaryOp { .. } | ast::ExprKind::Await(_) => 80,
        ast::ExprKind::BinaryOp { op, .. } => binary_op_info(*op).0,
        ast::ExprKind::Range { .. } => 38,
        ast::ExprKind::AnonFunction { .. } | ast::ExprKind::ArrowFunction { .. } => 5,
    }
}

fn will_expose_struct_literal(expr: &ast::Expr, min_prec: u8) -> bool {
    if expr_prec(expr) < min_prec {
        return false;
    }
    match &expr.node {
        ast::ExprKind::StructLiteral { .. } => true,
        ast::ExprKind::UnaryOp { operand, .. } | ast::ExprKind::Await(operand) => {
            will_expose_struct_literal(operand, 80)
        }
        ast::ExprKind::BinaryOp { op, left, right } => {
            let (prec, right_assoc, _) = binary_op_info(*op);
            let left_min = if right_assoc { prec + 1 } else { prec };
            let right_min = if right_assoc { prec } else { prec + 1 };
            will_expose_struct_literal(left, left_min)
                || will_expose_struct_literal(right, right_min)
        }
        ast::ExprKind::Range { start, end } => {
            will_expose_struct_literal(start, 40) || will_expose_struct_literal(end, 40)
        }
        ast::ExprKind::MemberAccess { object, .. } | ast::ExprKind::Index { object, .. } => {
            will_expose_struct_literal(object, 90)
        }
        ast::ExprKind::Call { callee, .. } => will_expose_struct_literal(callee, 90),
        ast::ExprKind::ArrowFunction { body, .. } => will_expose_struct_literal(body, 0),
        ast::ExprKind::IntLiteral(_)
        | ast::ExprKind::FloatLiteral(_)
        | ast::ExprKind::HighPrecLiteral(_)
        | ast::ExprKind::CharLiteral(_)
        | ast::ExprKind::StringLiteral(_)
        | ast::ExprKind::BoolLiteral(_)
        | ast::ExprKind::NoneLiteral
        | ast::ExprKind::Ident(_)
        | ast::ExprKind::SelfExpr
        | ast::ExprKind::New { .. }
        | ast::ExprKind::ListLiteral(_)
        | ast::ExprKind::ListFill { .. }
        | ast::ExprKind::TupleLiteral(_)
        | ast::ExprKind::DictLiteral(_)
        | ast::ExprKind::VectorLiteral(_)
        | ast::ExprKind::AnonFunction { .. }
        | ast::ExprKind::Cast { .. }
        | ast::ExprKind::Grouped(_)
        | ast::ExprKind::Match { .. } => false,
    }
}

fn format_match_pattern(pattern: &ast::MatchPattern) -> String {
    match pattern {
        ast::MatchPattern::Wildcard(_) => "_".to_string(),
        ast::MatchPattern::EnumVariant {
            enum_name,
            variant_name,
            bindings,
            has_parens,
            ..
        } => {
            if *has_parens || !bindings.is_empty() {
                let args = bindings
                    .iter()
                    .map(|b| b.node.as_str())
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{}.{}({})", enum_name.node, variant_name.node, args)
            } else {
                format!("{}.{}", enum_name.node, variant_name.node)
            }
        }
        ast::MatchPattern::IntLiteral { negated, value, .. } => {
            if *negated {
                format!("-{}", value)
            } else {
                value.clone()
            }
        }
        ast::MatchPattern::FloatLiteral { negated, value, .. } => {
            if *negated {
                format!("-{}", value)
            } else {
                value.clone()
            }
        }
        ast::MatchPattern::BoolLiteral(b, _) => b.to_string(),
        ast::MatchPattern::StringLiteral(s, _) => s.clone(),
        ast::MatchPattern::NoneLiteral(_) => "none".to_string(),
    }
}

fn format_argument(argument: &ast::Argument) -> String {
    let mut out = String::new();
    if let Some(name) = &argument.name {
        out.push_str(&name.node);
        out.push_str(" = ");
    } else if argument.is_spread {
        out.push_str("...");
    }
    out.push_str(&format_expr(&argument.value));
    out
}

fn format_index(index: &ast::IndexKind) -> String {
    match index {
        ast::IndexKind::Single(expr) => format_expr(expr),
        ast::IndexKind::Slice { start, end, step } => {
            let mut out = String::new();
            if let Some(start) = start {
                out.push_str(&format_expr(start));
            }
            out.push(':');
            if let Some(end) = end {
                out.push_str(&format_expr(end));
            }
            if let Some(step) = step {
                out.push(':');
                out.push_str(&format_expr(step));
            }
            out
        }
    }
}

fn binary_op_info(op: ast::BinaryOp) -> (u8, bool, &'static str) {
    match op {
        ast::BinaryOp::Or => (10, false, "||"),
        ast::BinaryOp::And => (20, false, "&&"),
        ast::BinaryOp::Eq => (30, false, "=="),
        ast::BinaryOp::Ne => (30, false, "!="),
        ast::BinaryOp::StrictEq => (30, false, "==="),
        ast::BinaryOp::Lt => (35, false, "<"),
        ast::BinaryOp::Gt => (35, false, ">"),
        ast::BinaryOp::Le => (35, false, "<="),
        ast::BinaryOp::Ge => (35, false, ">="),
        ast::BinaryOp::BitOr => (40, false, "|"),
        ast::BinaryOp::BitXor => (45, false, "^^"),
        ast::BinaryOp::BitAnd => (50, false, "&"),
        ast::BinaryOp::Shl => (55, false, "<<"),
        ast::BinaryOp::Shr => (55, false, ">>"),
        ast::BinaryOp::Add => (60, false, "+"),
        ast::BinaryOp::Sub => (60, false, "-"),
        ast::BinaryOp::Mul => (70, false, "*"),
        ast::BinaryOp::Div => (70, false, "/"),
        ast::BinaryOp::Mod => (70, false, "%"),
        ast::BinaryOp::Pow => (75, true, "^"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use talqor::common::Span;
    use talqor::parser;

    fn dummy_span() -> Span {
        Span::new(0, 0)
    }

    fn spanned<T>(node: T) -> ast::Spanned<T> {
        ast::Spanned::new(node, dummy_span())
    }

    fn expr(kind: ast::ExprKind) -> ast::Expr {
        Box::new(spanned(kind))
    }

    fn simple_type(name: &str) -> ast::TypeRef {
        ast::TypeRef {
            segments: vec![spanned(name.to_string())],
            type_args: Vec::new(),
            fn_sig: None,
            nullable: false,
            span: dummy_span(),
        }
    }

    fn zero_spanned<T>(s: &ast::Spanned<T>, f: impl FnOnce(&T) -> T) -> ast::Spanned<T> {
        spanned(f(&s.node))
    }

    fn zero_ident(s: &ast::Spanned<String>) -> ast::Spanned<String> {
        zero_spanned(s, Clone::clone)
    }

    fn zero_annotations(anns: &[ast::Annotation]) -> Vec<ast::Annotation> {
        anns.iter()
            .map(|ann| ast::Annotation {
                name: zero_ident(&ann.name),
                span: dummy_span(),
            })
            .collect()
    }

    fn zero_type_ref(ty: &ast::TypeRef) -> ast::TypeRef {
        ast::TypeRef {
            segments: ty.segments.iter().map(zero_ident).collect(),
            type_args: ty.type_args.iter().map(zero_type_ref).collect(),
            fn_sig: ty.fn_sig.as_ref().map(|sig| {
                Box::new(ast::FnTypeRef {
                    params: sig.params.iter().map(zero_type_ref).collect(),
                    ret: sig.ret.as_ref().map(|r| Box::new(zero_type_ref(r))),
                })
            }),
            nullable: ty.nullable,
            span: dummy_span(),
        }
    }

    fn zero_param(param: &ast::Param) -> ast::Param {
        ast::Param {
            is_variadic: param.is_variadic,
            name: zero_ident(&param.name),
            type_ann: zero_type_ref(&param.type_ann),
            default: param.default.as_ref().map(zero_expr),
            span: dummy_span(),
        }
    }

    fn zero_field(field: &ast::FieldDecl) -> ast::FieldDecl {
        ast::FieldDecl {
            annotations: zero_annotations(&field.annotations),
            mutable: field.mutable,
            is_weak: field.is_weak,
            name: zero_ident(&field.name),
            type_ann: field.type_ann.as_ref().map(zero_type_ref),
            default: field.default.as_ref().map(zero_expr),
            span: dummy_span(),
        }
    }

    fn zero_function(func: &ast::FunctionDecl) -> ast::FunctionDecl {
        ast::FunctionDecl {
            annotations: zero_annotations(&func.annotations),
            is_async: func.is_async,
            is_override: func.is_override,
            name: zero_ident(&func.name),
            params: func.params.iter().map(zero_param).collect(),
            return_type: func.return_type.as_ref().map(zero_type_ref),
            body: zero_block(&func.body),
            span: dummy_span(),
        }
    }

    fn zero_var_decl(v: &ast::VarDeclStmt) -> ast::VarDeclStmt {
        ast::VarDeclStmt {
            is_exported: v.is_exported,
            is_weak: v.is_weak,
            prefix: v.prefix,
            name: zero_ident(&v.name),
            type_ann: v.type_ann.as_ref().map(zero_type_ref),
            init: v.init.as_ref().map(zero_expr),
            span: dummy_span(),
        }
    }

    fn zero_argument(arg: &ast::Argument) -> ast::Argument {
        ast::Argument {
            name: arg.name.as_ref().map(zero_ident),
            is_spread: arg.is_spread,
            value: zero_expr(&arg.value),
            span: dummy_span(),
        }
    }

    fn zero_expr(e: &ast::Expr) -> ast::Expr {
        let kind = match &e.node {
            ast::ExprKind::IntLiteral(v) => ast::ExprKind::IntLiteral(v.clone()),
            ast::ExprKind::FloatLiteral(v) => ast::ExprKind::FloatLiteral(v.clone()),
            ast::ExprKind::HighPrecLiteral(v) => ast::ExprKind::HighPrecLiteral(v.clone()),
            ast::ExprKind::CharLiteral(v) => ast::ExprKind::CharLiteral(v.clone()),
            ast::ExprKind::StringLiteral(v) => ast::ExprKind::StringLiteral(v.clone()),
            ast::ExprKind::BoolLiteral(v) => ast::ExprKind::BoolLiteral(*v),
            ast::ExprKind::NoneLiteral => ast::ExprKind::NoneLiteral,
            ast::ExprKind::Ident(v) => ast::ExprKind::Ident(v.clone()),
            ast::ExprKind::SelfExpr => ast::ExprKind::SelfExpr,
            ast::ExprKind::BinaryOp { op, left, right } => ast::ExprKind::BinaryOp {
                op: *op,
                left: zero_expr(left),
                right: zero_expr(right),
            },
            ast::ExprKind::UnaryOp { op, operand } => ast::ExprKind::UnaryOp {
                op: *op,
                operand: zero_expr(operand),
            },
            ast::ExprKind::MemberAccess { object, field } => ast::ExprKind::MemberAccess {
                object: zero_expr(object),
                field: zero_ident(field),
            },
            ast::ExprKind::Call { callee, args } => ast::ExprKind::Call {
                callee: zero_expr(callee),
                args: args.iter().map(zero_argument).collect(),
            },
            ast::ExprKind::Index { object, index } => ast::ExprKind::Index {
                object: zero_expr(object),
                index: match index {
                    ast::IndexKind::Single(idx) => ast::IndexKind::Single(zero_expr(idx)),
                    ast::IndexKind::Slice { start, end, step } => ast::IndexKind::Slice {
                        start: start.as_ref().map(zero_expr),
                        end: end.as_ref().map(zero_expr),
                        step: step.as_ref().map(zero_expr),
                    },
                },
            },
            ast::ExprKind::New { type_ref, args } => ast::ExprKind::New {
                type_ref: zero_type_ref(type_ref),
                args: args.iter().map(zero_argument).collect(),
            },
            ast::ExprKind::StructLiteral { type_name, fields } => ast::ExprKind::StructLiteral {
                type_name: type_name.iter().map(zero_ident).collect(),
                fields: fields
                    .iter()
                    .map(|f| ast::StructLiteralField {
                        name: zero_ident(&f.name),
                        value: zero_expr(&f.value),
                        span: dummy_span(),
                    })
                    .collect(),
            },
            ast::ExprKind::ListLiteral(items) => {
                ast::ExprKind::ListLiteral(items.iter().map(zero_expr).collect())
            }
            ast::ExprKind::ListFill { value, count } => ast::ExprKind::ListFill {
                value: zero_expr(value),
                count: zero_expr(count),
            },
            ast::ExprKind::Range { start, end } => ast::ExprKind::Range {
                start: zero_expr(start),
                end: zero_expr(end),
            },
            ast::ExprKind::TupleLiteral(items) => {
                ast::ExprKind::TupleLiteral(items.iter().map(zero_expr).collect())
            }
            ast::ExprKind::DictLiteral(entries) => ast::ExprKind::DictLiteral(
                entries
                    .iter()
                    .map(|entry| ast::DictEntry {
                        key: zero_expr(&entry.key),
                        value: zero_expr(&entry.value),
                        span: dummy_span(),
                    })
                    .collect(),
            ),
            ast::ExprKind::VectorLiteral(items) => {
                ast::ExprKind::VectorLiteral(items.iter().map(zero_expr).collect())
            }
            ast::ExprKind::AnonFunction {
                is_async,
                params,
                return_type,
                body,
            } => ast::ExprKind::AnonFunction {
                is_async: *is_async,
                params: params.iter().map(zero_param).collect(),
                return_type: return_type.as_ref().map(zero_type_ref),
                body: zero_block(body),
            },
            ast::ExprKind::ArrowFunction { params, body } => ast::ExprKind::ArrowFunction {
                params: params
                    .iter()
                    .map(|p| ast::ArrowParam {
                        name: zero_ident(&p.name),
                        type_ann: p.type_ann.as_ref().map(zero_type_ref),
                        span: dummy_span(),
                    })
                    .collect(),
                body: zero_expr(body),
            },
            ast::ExprKind::Await(inner) => ast::ExprKind::Await(zero_expr(inner)),
            ast::ExprKind::Cast { target_type, expr } => ast::ExprKind::Cast {
                target_type: zero_type_ref(target_type),
                expr: zero_expr(expr),
            },
            ast::ExprKind::Grouped(inner) => ast::ExprKind::Grouped(zero_expr(inner)),
            ast::ExprKind::Match { scrutinee, arms } => ast::ExprKind::Match {
                scrutinee: zero_expr(scrutinee),
                arms: arms
                    .iter()
                    .map(|arm| ast::MatchExprArm {
                        pattern: zero_match_pattern(&arm.pattern),
                        body: zero_expr(&arm.body),
                        span: dummy_span(),
                    })
                    .collect(),
            },
        };
        expr(kind)
    }

    fn zero_match_pattern(pat: &ast::MatchPattern) -> ast::MatchPattern {
        match pat {
            ast::MatchPattern::Wildcard(_) => ast::MatchPattern::Wildcard(dummy_span()),
            ast::MatchPattern::EnumVariant {
                enum_name,
                variant_name,
                bindings,
                has_parens,
                ..
            } => ast::MatchPattern::EnumVariant {
                enum_name: zero_ident(enum_name),
                variant_name: zero_ident(variant_name),
                bindings: bindings.iter().map(zero_ident).collect(),
                has_parens: *has_parens,
                span: dummy_span(),
            },
            ast::MatchPattern::IntLiteral { negated, value, .. } => ast::MatchPattern::IntLiteral {
                negated: *negated,
                value: value.clone(),
                span: dummy_span(),
            },
            ast::MatchPattern::FloatLiteral { negated, value, .. } => {
                ast::MatchPattern::FloatLiteral {
                    negated: *negated,
                    value: value.clone(),
                    span: dummy_span(),
                }
            }
            ast::MatchPattern::BoolLiteral(b, _) => ast::MatchPattern::BoolLiteral(*b, dummy_span()),
            ast::MatchPattern::StringLiteral(s, _) => {
                ast::MatchPattern::StringLiteral(s.clone(), dummy_span())
            }
            ast::MatchPattern::NoneLiteral(_) => ast::MatchPattern::NoneLiteral(dummy_span()),
        }
    }

    fn zero_block(block: &ast::Block) -> ast::Block {
        ast::Block {
            stmts: block.stmts.iter().map(zero_stmt).collect(),
            span: dummy_span(),
        }
    }

    fn zero_stmt(stmt: &ast::Stmt) -> ast::Stmt {
        match stmt {
            ast::Stmt::VarDecl(v) => ast::Stmt::VarDecl(zero_var_decl(v)),
            ast::Stmt::Assign(a) => ast::Stmt::Assign(ast::AssignStmt {
                op: a.op,
                target: zero_expr(&a.target),
                value: zero_expr(&a.value),
                span: dummy_span(),
            }),
            ast::Stmt::Expr(e) => ast::Stmt::Expr(ast::ExprStmt {
                expr: zero_expr(&e.expr),
                span: dummy_span(),
            }),
            ast::Stmt::If(if_stmt) => ast::Stmt::If(ast::IfStmt {
                condition: zero_expr(&if_stmt.condition),
                body: zero_block(&if_stmt.body),
                elif_clauses: if_stmt
                    .elif_clauses
                    .iter()
                    .map(|clause| ast::ElifClause {
                        condition: zero_expr(&clause.condition),
                        body: zero_block(&clause.body),
                        span: dummy_span(),
                    })
                    .collect(),
                else_body: if_stmt.else_body.as_ref().map(zero_block),
                span: dummy_span(),
            }),
            ast::Stmt::Match(m) => ast::Stmt::Match(ast::MatchStmt {
                scrutinee: zero_expr(&m.scrutinee),
                arms: m
                    .arms
                    .iter()
                    .map(|arm| ast::MatchStmtArm {
                        pattern: zero_match_pattern(&arm.pattern),
                        body: Box::new(zero_stmt(&arm.body)),
                        span: dummy_span(),
                    })
                    .collect(),
                span: dummy_span(),
            }),
            ast::Stmt::While(w) => ast::Stmt::While(ast::WhileStmt {
                condition: zero_expr(&w.condition),
                body: zero_block(&w.body),
                span: dummy_span(),
            }),
            ast::Stmt::For(f) => ast::Stmt::For(ast::ForStmt {
                var: zero_ident(&f.var),
                iterable: zero_expr(&f.iterable),
                body: zero_block(&f.body),
                span: dummy_span(),
            }),
            ast::Stmt::Break(_) => ast::Stmt::Break(dummy_span()),
            ast::Stmt::Continue(_) => ast::Stmt::Continue(dummy_span()),
            ast::Stmt::Return(r) => ast::Stmt::Return(ast::ReturnStmt {
                value: r.value.as_ref().map(zero_expr),
                span: dummy_span(),
            }),
            ast::Stmt::Try(t) => ast::Stmt::Try(ast::TryStmt {
                body: zero_block(&t.body),
                except_clauses: t
                    .except_clauses
                    .iter()
                    .map(|clause| ast::ExceptClause {
                        exception_type: zero_type_ref(&clause.exception_type),
                        name: clause.name.as_ref().map(zero_ident),
                        body: zero_block(&clause.body),
                        span: dummy_span(),
                    })
                    .collect(),
                finally: t.finally.as_ref().map(zero_block),
                span: dummy_span(),
            }),
            ast::Stmt::Raise(r) => ast::Stmt::Raise(ast::RaiseStmt {
                expr: zero_expr(&r.expr),
                span: dummy_span(),
            }),
            ast::Stmt::Giveup(g) => ast::Stmt::Giveup(ast::GiveupStmt {
                expr: zero_expr(&g.expr),
                span: dummy_span(),
            }),
            ast::Stmt::Yield(y) => ast::Stmt::Yield(ast::YieldStmt {
                expr: zero_expr(&y.expr),
                span: dummy_span(),
            }),
            ast::Stmt::Block(b) => ast::Stmt::Block(zero_block(b)),
        }
    }

    fn zero_program(program: &ast::Program) -> ast::Program {
        let decls = program
            .decls
            .iter()
            .map(|decl| match decl {
                ast::TopLevelDecl::Import(imp) => ast::TopLevelDecl::Import(ast::ImportDecl {
                    module_path: imp.module_path.iter().map(zero_ident).collect(),
                    mode: imp.mode,
                    items: match &imp.items {
                        ast::ImportItems::Module => ast::ImportItems::Module,
                        ast::ImportItems::Names(names) => {
                            ast::ImportItems::Names(names.iter().map(zero_ident).collect())
                        }
                        ast::ImportItems::Wildcard => ast::ImportItems::Wildcard,
                    },
                    alias: imp.alias.as_ref().map(zero_ident),
                    span: dummy_span(),
                }),
                ast::TopLevelDecl::Export(exp) => ast::TopLevelDecl::Export(ast::ExportDecl {
                    names: exp.names.iter().map(zero_ident).collect(),
                    span: dummy_span(),
                }),
                ast::TopLevelDecl::VarDecl(v) => ast::TopLevelDecl::VarDecl(zero_var_decl(v)),
                ast::TopLevelDecl::Function(f) => ast::TopLevelDecl::Function(zero_function(f)),
                ast::TopLevelDecl::Extern(ext) => ast::TopLevelDecl::Extern(ast::ExternDecl {
                    abi: zero_ident(&ext.abi),
                    name: zero_ident(&ext.name),
                    params: ext.params.iter().map(zero_param).collect(),
                    return_type: ext.return_type.as_ref().map(zero_type_ref),
                    span: dummy_span(),
                }),
                ast::TopLevelDecl::Class(c) => ast::TopLevelDecl::Class(ast::ClassDecl {
                    annotations: zero_annotations(&c.annotations),
                    name: zero_ident(&c.name),
                    super_class: c.super_class.as_ref().map(zero_ident),
                    members: c
                        .members
                        .iter()
                        .map(|m| match m {
                            ast::ClassMember::Field(f) => ast::ClassMember::Field(zero_field(f)),
                            ast::ClassMember::Method(m) => {
                                ast::ClassMember::Method(zero_function(m))
                            }
                        })
                        .collect(),
                    span: dummy_span(),
                }),
                ast::TopLevelDecl::Structure(s) => {
                    ast::TopLevelDecl::Structure(ast::StructureDecl {
                        annotations: zero_annotations(&s.annotations),
                        name: zero_ident(&s.name),
                        members: s
                            .members
                            .iter()
                            .map(|m| match m {
                                ast::StructureMember::Field(f) => {
                                    ast::StructureMember::Field(zero_field(f))
                                }
                                ast::StructureMember::Method(m) => {
                                    ast::StructureMember::Method(zero_function(m))
                                }
                            })
                            .collect(),
                        span: dummy_span(),
                    })
                }
                ast::TopLevelDecl::Enum(e) => ast::TopLevelDecl::Enum(ast::EnumDecl {
                    annotations: zero_annotations(&e.annotations),
                    name: zero_ident(&e.name),
                    variants: e
                        .variants
                        .iter()
                        .map(|v| ast::EnumVariant {
                            name: zero_ident(&v.name),
                            fields: v.fields.iter().map(zero_type_ref).collect(),
                            discriminant: v.discriminant.as_ref().map(zero_expr),
                            span: dummy_span(),
                        })
                        .collect(),
                    span: dummy_span(),
                }),
                ast::TopLevelDecl::Iterator(it) => ast::TopLevelDecl::Iterator(ast::IteratorDecl {
                    annotations: zero_annotations(&it.annotations),
                    name: zero_ident(&it.name),
                    params: it.params.iter().map(zero_param).collect(),
                    return_type: it.return_type.as_ref().map(zero_type_ref),
                    body: zero_block(&it.body),
                    span: dummy_span(),
                }),
                ast::TopLevelDecl::Stmt(s) => ast::TopLevelDecl::Stmt(zero_stmt(s)),
            })
            .collect();
        ast::Program {
            decls,
            span: dummy_span(),
        }
    }

    fn assert_programs_ast_eq(expected: &ast::Program, actual: &ast::Program) {
        let lhs = format!("{:#?}", zero_program(expected));
        let rhs = format!("{:#?}", zero_program(actual));
        assert_eq!(lhs, rhs, "AST mismatch after formatting round-trip");
    }

    fn parse_clean(source: &str, label: &str) -> ast::Program {
        let (program, diag) = parser::parse(source);
        assert!(
            !diag.has_errors(),
            "parse errors in {}: {}",
            label,
            diag.format(source, label)
        );
        program
    }

    #[test]
    fn format_round_trip_for_simple_function() {
        let source = r#"
def func add(a: Number.int32, b: Number.int32) -> Number.int32 {
let result=a+b;
return result;
}
"#;
        let program = parse_clean(source, "<legacy-simple>");
        let formatted = format_program(&program);
        let expected = "\
fn add(a: Number.int32, b: Number.int32) -> Number.int32 {
    let result = a + b
    return result
}
";
        assert_eq!(formatted, expected);

        let reparsed = parse_clean(&formatted, "<formatted>");
        assert_eq!(format_program(&reparsed), formatted);
        assert_programs_ast_eq(&program, &reparsed);
    }

    #[test]
    fn formats_milestone_1a_ast_nodes() {
        let list_int = ast::TypeRef {
            segments: vec![spanned("list".to_string())],
            type_args: vec![simple_type("int")],
            fn_sig: None,
            nullable: false,
            span: dummy_span(),
        };
        let list_int_nullable = ast::TypeRef {
            segments: vec![spanned("list".to_string())],
            type_args: vec![simple_type("int")],
            fn_sig: None,
            nullable: true,
            span: dummy_span(),
        };
        assert_eq!(format_type_ref(&list_int_nullable), "list[int]?");

        let untyped_field = ast::FieldDecl {
            annotations: Vec::new(),
            mutable: true,
            is_weak: false,
            name: spanned("count".to_string()),
            type_ann: None,
            default: Some(expr(ast::ExprKind::IntLiteral("0".to_string()))),
            span: dummy_span(),
        };
        assert_eq!(field_signature(&untyped_field), "let count = 0");

        let typed_field = ast::FieldDecl {
            annotations: Vec::new(),
            mutable: false,
            is_weak: false,
            name: spanned("items".to_string()),
            type_ann: Some(list_int_nullable.clone()),
            default: None,
            span: dummy_span(),
        };
        assert_eq!(field_signature(&typed_field), "const items: list[int]?");

        let structure_decl = ast::StructureDecl {
            annotations: Vec::new(),
            name: spanned("Holder".to_string()),
            members: vec![
                ast::StructureMember::Field(untyped_field),
                ast::StructureMember::Field(typed_field),
            ],
            span: dummy_span(),
        };

        let enum_decl = ast::EnumDecl {
            annotations: vec![ast::Annotation {
                name: spanned("repr_int".to_string()),
                span: dummy_span(),
            }],
            name: spanned("Token".to_string()),
            variants: vec![
                ast::EnumVariant {
                    name: spanned("Eof".to_string()),
                    fields: Vec::new(),
                    discriminant: Some(expr(ast::ExprKind::IntLiteral("0".to_string()))),
                    span: dummy_span(),
                },
                ast::EnumVariant {
                    name: spanned("Span".to_string()),
                    fields: vec![simple_type("int"), simple_type("int")],
                    discriminant: None,
                    span: dummy_span(),
                },
            ],
            span: dummy_span(),
        };

        let fill_expr = expr(ast::ExprKind::ListFill {
            value: expr(ast::ExprKind::IntLiteral("0".to_string())),
            count: expr(ast::ExprKind::Ident("n".to_string())),
        });
        assert_eq!(format_expr(&fill_expr), "[0; n]");

        let range_plus_expr = expr(ast::ExprKind::Range {
            start: expr(ast::ExprKind::IntLiteral("0".to_string())),
            end: expr(ast::ExprKind::BinaryOp {
                op: ast::BinaryOp::Add,
                left: expr(ast::ExprKind::Ident("n".to_string())),
                right: expr(ast::ExprKind::IntLiteral("1".to_string())),
            }),
        });
        assert_eq!(format_expr(&range_plus_expr), "0..n + 1");

        let range_eq_expr = expr(ast::ExprKind::BinaryOp {
            op: ast::BinaryOp::Eq,
            left: expr(ast::ExprKind::Range {
                start: expr(ast::ExprKind::IntLiteral("0".to_string())),
                end: expr(ast::ExprKind::Ident("n".to_string())),
            }),
            right: expr(ast::ExprKind::Ident("r".to_string())),
        });
        assert_eq!(format_expr(&range_eq_expr), "0..n == r");

        let cast_expr = expr(ast::ExprKind::Cast {
            target_type: list_int_nullable,
            expr: expr(ast::ExprKind::Ident("xs".to_string())),
        });
        assert_eq!(format_expr(&cast_expr), "(list[int]?)(xs)");

        let compound_ops = [
            ast::BinaryOp::Add,
            ast::BinaryOp::Sub,
            ast::BinaryOp::Mul,
            ast::BinaryOp::Div,
            ast::BinaryOp::Mod,
            ast::BinaryOp::Shl,
            ast::BinaryOp::Shr,
        ];
        let compound_stmts: Vec<ast::Stmt> = compound_ops
            .into_iter()
            .map(|op| {
                ast::Stmt::Assign(ast::AssignStmt {
                    op: Some(op),
                    target: expr(ast::ExprKind::Ident("total".to_string())),
                    value: expr(ast::ExprKind::IntLiteral("1".to_string())),
                    span: dummy_span(),
                })
            })
            .collect();

        let for_stmt = ast::Stmt::For(ast::ForStmt {
            var: spanned("i".to_string()),
            iterable: expr(ast::ExprKind::Range {
                start: expr(ast::ExprKind::IntLiteral("0".to_string())),
                end: expr(ast::ExprKind::Ident("n".to_string())),
            }),
            body: ast::Block {
                stmts: compound_stmts,
                span: dummy_span(),
            },
            span: dummy_span(),
        });

        let program = ast::Program {
            decls: vec![
                ast::TopLevelDecl::Enum(enum_decl),
                ast::TopLevelDecl::Structure(structure_decl),
                ast::TopLevelDecl::VarDecl(ast::VarDeclStmt {
                    is_exported: false,
                    is_weak: false,
                    prefix: ast::VarPrefix::Let,
                    name: spanned("buf".to_string()),
                    type_ann: Some(list_int),
                    init: Some(fill_expr),
                    span: dummy_span(),
                }),
                ast::TopLevelDecl::VarDecl(ast::VarDeclStmt {
                    is_exported: false,
                    is_weak: false,
                    prefix: ast::VarPrefix::Let,
                    name: spanned("casted".to_string()),
                    type_ann: None,
                    init: Some(cast_expr),
                    span: dummy_span(),
                }),
                ast::TopLevelDecl::VarDecl(ast::VarDeclStmt {
                    is_exported: false,
                    is_weak: false,
                    prefix: ast::VarPrefix::Let,
                    name: spanned("same_range".to_string()),
                    type_ann: None,
                    init: Some(range_eq_expr),
                    span: dummy_span(),
                }),
                ast::TopLevelDecl::Stmt(for_stmt),
            ],
            span: dummy_span(),
        };

        let expected = "\
@repr_int
enum Token {
    Eof = 0,
    Span(int, int),
}

struct Holder {
    let count = 0

    const items: list[int]?
}

let buf: list[int] = [0; n]

let casted = (list[int]?)(xs)

let same_range = 0..n == r

for i in 0..n {
    total += 1
    total -= 1
    total *= 1
    total /= 1
    total %= 1
    total <<= 1
    total >>= 1
}
";
        let formatted = format_program(&program);
        assert_eq!(formatted, expected);

        let reparsed = parse_clean(&formatted, "<formatted>");
        assert_eq!(format_program(&reparsed), formatted);
        assert_programs_ast_eq(&program, &reparsed);
    }

    #[test]
    fn formats_legacy_v17_into_canonical_v18_and_round_trips_idempotently() {
        let legacy_source = r#"
import std.math as math;
from std.io strict import println, read_line;
export Counter, Pair, step_sum;

extern "C" def func puts(s: Character.string) -> Number.int32;

def class Counter {
    let value: Number.int64 = 0;

    def func _init(start: Number.int64) {
        self.value = start;
    }

    def func bump(delta: Number.int64) -> Number.int64 {
        self.value = self.value + delta;
        return self.value;
    }
}

def structure Pair {
    let left: Number.int64;
    const right: Number.int64 = 1;
}

def iter count_to(limit: Number.int64) -> Extended.Iterator {
    let i: Number.int64 = 0;
    while (i < limit) {
        yield i;
        i = i + 1;
    }
}

async def func fetch_label(ok: Const.bool) -> Character.string {
    if (ok) {
        return "ready";
    } else {
        return "idle";
    }
}

def func step_sum(n: Number.int64) -> Number.int64 {
    let acc: Number.int64 = 0;
    for i in range(10) run {
        if (i > n) {
            break;
        } elif (i == 0) {
            continue;
        } else {
            acc = acc + i;
        }
    }
    let mapper = def func (x: Number.int64) -> Number.int64 {
        return x + 1;
    };
    return mapper(acc);
}
"#;

        let legacy_program = parse_clean(legacy_source, "<legacy-v17>");
        let formatted_once = format_program(&legacy_program);

        assert!(!formatted_once.contains("def func"));
        assert!(!formatted_once.contains("def class"));
        assert!(!formatted_once.contains("def structure"));
        assert!(!formatted_once.contains("def iter"));
        assert!(!formatted_once.contains(" run {"));
        assert!(!formatted_once.contains(';'));
        assert!(formatted_once.contains("extern \"C\" fn puts(s: Character.string) -> Number.int32"));
        assert!(formatted_once.contains("class Counter {"));
        assert!(formatted_once.contains("struct Pair {"));
        assert!(formatted_once.contains("iter count_to(limit: Number.int64) -> Extended.Iterator {"));
        assert!(formatted_once.contains("async fn fetch_label(ok: Const.bool) -> Character.string {"));
        assert!(formatted_once.contains("for i in range(10) {"));
        assert!(formatted_once.contains("if i > n {"));
        assert!(formatted_once.contains("} elif i == 0 {"));
        assert!(formatted_once.contains("while i < limit {"));
        assert!(formatted_once.contains("let mapper = fn (x: Number.int64) -> Number.int64 {"));

        let reparsed_once = parse_clean(&formatted_once, "<formatted-once>");
        let formatted_twice = format_program(&reparsed_once);
        assert_eq!(formatted_twice, formatted_once);

        let reparsed_twice = parse_clean(&formatted_twice, "<formatted-twice>");
        assert_programs_ast_eq(&reparsed_once, &reparsed_twice);
    }

    #[test]
    fn round_trips_modern_v18_ai_better_with_ast_equivalence() {
        let modern_source = r#"
enum Mode {
    Fast = 0,
    Accurate = 1,
    Fallback,
}

struct Vec2 {
    let x: float = 0.0
    let y = 0.0
    const tag = "v18"

    fn norm2() {
        return self.x * self.x + self.y * self.y
    }
}

class Accumulator {
    let weights: list[float]
    let parent: Accumulator?

    fn _init(n: int) {
        self.weights = [0.0; n]
        self.parent = none
    }

    fn update(n: int, mask: int) -> float? {
        if n <= 0 {
            return none
        }
        let bits = mask
        bits <<= 2
        bits >>= 1
        bits %= 7
        let total = 0.0
        for i in 0..n {
            self.weights[i] += 1.5
            self.weights[i] -= 0.25
            self.weights[i] *= 2.0
            self.weights[i] /= 5.0
            total += self.weights[i]
        }
        return (float?)(total + (float)(bits))
    }
}

async fn run_pipeline(items: list[Vec2?], count: int) -> list[float] {
    let out: list[float] = [0.0; count]
    let idx = 0
    while idx < count {
        let maybe_vec = items[idx]
        if maybe_vec != none {
            out[idx] = 1.0
        }
        idx += 1
    }
    return out
}

fn finish_early(flag: bool) {
    if flag {
        return
    }
    let scale = (x: int) => x * 2
    scale(Mode.Accurate)
}
"#;

        let program = parse_clean(modern_source, "<modern-v18>");
        let formatted = format_program(&program);
        let reparsed = parse_clean(&formatted, "<formatted-modern-v18>");

        assert_eq!(format_program(&reparsed), formatted);
        assert_programs_ast_eq(&program, &reparsed);
    }

    #[test]
    fn preserves_header_struct_literal_parens_and_strips_redundant_condition_parens() {
        let redundant_parens_src = r#"
fn check_parens(x: int) -> int {
    let acc = 0
    while (x > 0) {
        if (x > 10) {
            acc += 2
        } else if (x == 5) {
            acc += 1
        } else {
            break
        }
    }
    return acc
}
"#;
        let canonical_src = r#"
fn check_parens(x: int) -> int {
    let acc = 0
    while x > 0 {
        if x > 10 {
            acc += 2
        } elif x == 5 {
            acc += 1
        } else {
            break
        }
    }
    return acc
}
"#;
        let formatted_from_parens =
            format_program(&parse_clean(redundant_parens_src, "<redundant-parens>"));
        let canonical_program = parse_clean(canonical_src, "<canonical-conds>");
        let formatted_from_canonical = format_program(&canonical_program);
        assert_eq!(formatted_from_parens, formatted_from_canonical);
        assert!(formatted_from_canonical.contains("while x > 0 {"));
        assert!(formatted_from_canonical.contains("if x > 10 {"));
        assert!(formatted_from_canonical.contains("} elif x == 5 {"));

        let struct_lit_headers_src = r#"
struct Config {
    let ok: bool
    let items: list[int]
}

fn run_with_config(cfg: Config, xs: list[int]) -> int {
    if (Config { ok: true, items: xs }.ok) {
        let sum = 0
        for item in (Config { ok: true, items: xs }.items) {
            sum += item
        }
        return sum
    } elif (cfg == Config { ok: false, items: xs }) {
        return 0
    }
    while (Config { ok: false, items: xs }.ok) {
        break
    }
    return -1
}
"#;
        let struct_program = parse_clean(struct_lit_headers_src, "<struct-lit-headers>");
        let formatted_struct = format_program(&struct_program);
        assert!(formatted_struct.contains("if (Config { ok: true, items: xs }.ok) {"));
        assert!(formatted_struct.contains("for item in (Config { ok: true, items: xs }.items) {"));
        assert!(formatted_struct.contains("} elif (cfg == Config { ok: false, items: xs }) {"));
        assert!(formatted_struct.contains("while (Config { ok: false, items: xs }.ok) {"));

        let reparsed_struct = parse_clean(&formatted_struct, "<formatted-struct-lit-headers>");
        assert_eq!(format_program(&reparsed_struct), formatted_struct);
        assert_programs_ast_eq(&struct_program, &reparsed_struct);
    }

    #[test]
    fn cross_newline_disambiguation_edge_cases_round_trip_with_ast_equivalence() {
        let edge_cases_src = r#"
fn cross_newline_edges(x: int, a: int, b: int, arr: list[int], i: int, flag: bool) {
    if flag {
        return
    }
    return
    (int?)(x)
    (a + b)
    (x)
    (a + b)
    arr[i]
    [1, 2]
    [1, 2]
    [3, 4]
    a
    -b
    let uninit_list: list
    [5, 6]
    let ident_before_empty_block = a
    {}
}

fn value_return_before_expr(x: int, a: int, b: int) -> int {
    let casted = (int?)(x)
    (a + b)
    return a
}
"#;

        let program = parse_clean(edge_cases_src, "<cross-newline-edges>");
        let formatted = format_program(&program);
        let reparsed = parse_clean(&formatted, "<formatted-cross-newline-edges>");

        assert_eq!(format_program(&reparsed), formatted);
        assert_programs_ast_eq(&program, &reparsed);
    }

    #[test]
    fn round_trips_inline_export_const_and_module_constants() {
        let source = "\
export const PI = 3.14;
export const TAU: float = 2.0 * PI
const SOLAR_MASS = 4.0 * PI * PI;
export SOLAR_MASS
";
        let program = parse_clean(source, "<export-const>");
        let formatted = format_program(&program);
        let expected = "\
export const PI = 3.14

export const TAU: float = 2.0 * PI

const SOLAR_MASS = 4.0 * PI * PI

export SOLAR_MASS
";
        assert_eq!(formatted, expected);

        let reparsed = parse_clean(&formatted, "<formatted-export-const>");
        assert_eq!(format_program(&reparsed), formatted);
        assert_programs_ast_eq(&program, &reparsed);
    }

    #[test]
    fn round_trips_weak_fields_and_weak_local_bindings_with_normalization() {
        let source = "\
class TreeNode {
    weak parent: TreeNode? = none;
    let weak prev: TreeNode? = none;
    const weak root: TreeNode? = none;
    private const weak hidden_root: TreeNode? = none;

    fn link(curr: TreeNode) {
        let weak a: TreeNode? = curr;
        const weak b: TreeNode? = curr;
        weak c: TreeNode? = curr;
    }
}
";
        let program = parse_clean(source, "<weak-decls>");
        let formatted = format_program(&program);
        let expected = "\
class TreeNode {
    weak parent: TreeNode? = none

    weak prev: TreeNode? = none

    const weak root: TreeNode? = none

    @private
    const weak hidden_root: TreeNode? = none

    fn link(curr: TreeNode) {
        let weak a: TreeNode? = curr
        const weak b: TreeNode? = curr
        let weak c: TreeNode? = curr
    }
}
";
        assert_eq!(formatted, expected);

        let reparsed = parse_clean(&formatted, "<formatted-weak-decls>");
        assert_eq!(format_program(&reparsed), formatted);
        assert_programs_ast_eq(&program, &reparsed);
    }

    #[test]
    fn round_trips_payload_enum_and_match_stmt_expr() {
        let source = "\
enum JsonValue {
    Null,
    Bool(bool),
    Pair(int, str),
}

fn classify(v: JsonValue) -> int {
    let tag = match v {
        JsonValue.Null => 0,
        JsonValue.Bool(_) => 1,
        JsonValue.Pair(n, _) => n,
    }
    match tag {
        0 => return 0,
        _ => {
            return tag
        },
    }
}
";
        let program = parse_clean(source, "<enum-match>");
        let formatted = format_program(&program);
        let reparsed = parse_clean(&formatted, "<formatted-enum-match>");
        assert_eq!(format_program(&reparsed), formatted);
        assert_programs_ast_eq(&program, &reparsed);
    }

    #[test]
    fn formats_function_type_refs_and_disambiguates_nullability() {
        let src = "\
class Holder {
    cb: fn(int, str) -> bool?
    sink: fn(int)
    zero: fn() -> int
    opt_cb: (fn(int) -> int)? = none
    opt_sink: (fn(int))? = none
    nested: fn(fn(int) -> int) -> (fn(int))?
}
";
        let expected = "\
class Holder {
    let cb: fn(int, str) -> bool?

    let sink: fn(int)

    let zero: fn() -> int

    let opt_cb: (fn(int) -> int)? = none

    let opt_sink: (fn(int))? = none

    let nested: fn(fn(int) -> int) -> (fn(int))?
}
";
        let program = parse_clean(src, "<fn-types>");
        let formatted = format_program(&program);
        assert_eq!(formatted, expected);

        let reparsed = parse_clean(&formatted, "<formatted-fn-types>");
        assert_eq!(format_program(&reparsed), formatted);
        assert_programs_ast_eq(&program, &reparsed);
    }

    #[test]
    fn round_trips_single_inheritance_override_and_super_calls() {
        let source = "\
class Base {
    value: int = 1
    fn score(x: int) -> int { return self.value + x }
}

class Child : Base {
    bonus: int = 2
    fn _init(v: int, b: int) {
        super._init(v)
        self.bonus = b
    }
    override fn score(x: int) -> int {
        return super.score(x) + self.bonus
    }
}
";
        let program = parse_clean(source, "<inheritance-4c>");
        let formatted = format_program(&program);
        assert!(formatted.contains("class Child : Base {"));
        assert!(formatted.contains("override fn score(x: int) -> int {"));
        assert!(formatted.contains("super._init(v)"));
        assert!(formatted.contains("super.score(x)"));
        let reparsed = parse_clean(&formatted, "<formatted-inheritance-4c>");
        assert_eq!(format_program(&reparsed), formatted);
        assert_programs_ast_eq(&program, &reparsed);
    }
}
