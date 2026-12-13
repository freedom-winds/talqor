use talqor::ast;

pub fn format_program(program: &ast::Program) -> String {
    let mut printer = PrettyPrinter::new();
    printer.write_program(program);
    printer.finish()
}

pub fn format_type_ref(ty: &ast::TypeRef) -> String {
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
    if function.is_async {
        out.push_str("async ");
    }
    out.push_str("def func ");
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
    let mut out = String::from("def iter ");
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
        "extern \"{}\" def func {}",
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
    out.push_str(if field.mutable { "let " } else { "const " });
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
    out.push_str(match var_decl.prefix {
        ast::VarPrefix::Let => "let ",
        ast::VarPrefix::Const => "const ",
        ast::VarPrefix::Global => "global ",
        ast::VarPrefix::Local => "local ",
    });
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
        }
    }

    fn write_top_level_decl(&mut self, decl: &ast::TopLevelDecl) {
        match decl {
            ast::TopLevelDecl::Import(import_decl) => self.write_import(import_decl),
            ast::TopLevelDecl::Export(export_decl) => self.write_export(export_decl),
            ast::TopLevelDecl::VarDecl(var_decl) => {
                self.out.push_str(&var_decl_signature(var_decl));
                self.out.push(';');
            }
            ast::TopLevelDecl::Function(function) => self.write_function(function),
            ast::TopLevelDecl::Extern(extern_decl) => {
                self.out.push_str(&extern_signature(extern_decl));
                self.out.push(';');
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
        self.out.push(';');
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
        self.out.push(';');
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
        self.out.push_str("def class ");
        self.out.push_str(&class_decl.name.node);
        self.out.push(' ');
        self.write_class_body(&class_decl.members);
    }

    fn write_structure(&mut self, structure_decl: &ast::StructureDecl) {
        if !structure_decl.annotations.is_empty() {
            self.out
                .push_str(&format_annotations(&structure_decl.annotations));
            self.out.push('\n');
        }
        self.out.push_str("def structure ");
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
        self.out.push(';');
    }

    fn write_block(&mut self, block: &ast::Block) {
        self.out.push_str("{\n");
        self.indent += 1;
        for stmt in &block.stmts {
            self.write_indent();
            self.write_stmt(stmt);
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
                self.out.push(';');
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
                self.out.push(';');
            }
            ast::Stmt::Expr(expr_stmt) => {
                self.out.push_str(&format_expr(&expr_stmt.expr));
                self.out.push(';');
            }
            ast::Stmt::If(if_stmt) => self.write_if_stmt(if_stmt),
            ast::Stmt::While(while_stmt) => {
                self.out.push_str("while (");
                self.out.push_str(&format_expr(&while_stmt.condition));
                self.out.push_str(") ");
                self.write_block(&while_stmt.body);
            }
            ast::Stmt::For(for_stmt) => {
                self.out.push_str("for ");
                self.out.push_str(&for_stmt.var.node);
                self.out.push_str(" in ");
                self.out.push_str(&format_expr(&for_stmt.iterable));
                self.out.push_str(" run ");
                self.write_block(&for_stmt.body);
            }
            ast::Stmt::Break(_) => self.out.push_str("break;"),
            ast::Stmt::Continue(_) => self.out.push_str("continue;"),
            ast::Stmt::Return(return_stmt) => {
                self.out.push_str("return");
                if let Some(value) = &return_stmt.value {
                    self.out.push(' ');
                    self.out.push_str(&format_expr(value));
                }
                self.out.push(';');
            }
            ast::Stmt::Try(try_stmt) => self.write_try_stmt(try_stmt),
            ast::Stmt::Raise(raise_stmt) => {
                self.out.push_str("raise ");
                self.out.push_str(&format_expr(&raise_stmt.expr));
                self.out.push(';');
            }
            ast::Stmt::Giveup(giveup_stmt) => {
                self.out.push_str("giveup ");
                self.out.push_str(&format_expr(&giveup_stmt.expr));
                self.out.push(';');
            }
            ast::Stmt::Yield(yield_stmt) => {
                self.out.push_str("yield ");
                self.out.push_str(&format_expr(&yield_stmt.expr));
                self.out.push(';');
            }
            ast::Stmt::Block(block) => self.write_block(block),
        }
    }

    fn write_if_stmt(&mut self, if_stmt: &ast::IfStmt) {
        self.out.push_str("if (");
        self.out.push_str(&format_expr(&if_stmt.condition));
        self.out.push_str(") ");
        self.write_block(&if_stmt.body);
        for elif_clause in &if_stmt.elif_clauses {
            self.out.push_str(" elif (");
            self.out.push_str(&format_expr(&elif_clause.condition));
            self.out.push_str(") ");
            self.write_block(&elif_clause.body);
        }
        if let Some(else_body) = &if_stmt.else_body {
            self.out.push_str(" else ");
            self.write_block(else_body);
        }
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
            let fields = fields
                .iter()
                .map(|field| format!("{}: {}", field.name.node, format_expr(&field.value)))
                .collect::<Vec<_>>()
                .join(", ");
            (format!("{} {{ {} }}", name, fields), 85)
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
            let entries = entries
                .iter()
                .map(|entry| format!("{}: {}", format_expr(&entry.key), format_expr(&entry.value)))
                .collect::<Vec<_>>()
                .join(", ");
            (format!("{{ {} }}", entries), 100)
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
            printer.out.push_str("def func (");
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
    };

    if prec < min_prec {
        format!("({})", text)
    } else {
        text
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
            nullable: false,
            span: dummy_span(),
        }
    }

    #[test]
    fn format_round_trip_for_simple_function() {
        let source = r#"
def func add(a: Number.int32, b: Number.int32) -> Number.int32 {
let result=a+b;
return result;
}
"#;
        let (program, diag) = parser::parse(source);
        assert!(
            !diag.has_errors(),
            "parse errors: {}",
            diag.format(source, "<test>")
        );
        let formatted = format_program(&program);
        let (_program, formatted_diag) = parser::parse(&formatted);
        assert!(
            !formatted_diag.has_errors(),
            "formatted output failed to parse: {}",
            formatted_diag.format(&formatted, "<formatted>")
        );
    }

    #[test]
    fn formats_milestone_1a_ast_nodes() {
        let list_int = ast::TypeRef {
            segments: vec![spanned("list".to_string())],
            type_args: vec![simple_type("int")],
            nullable: false,
            span: dummy_span(),
        };
        let list_int_nullable = ast::TypeRef {
            segments: vec![spanned("list".to_string())],
            type_args: vec![simple_type("int")],
            nullable: true,
            span: dummy_span(),
        };
        assert_eq!(format_type_ref(&list_int_nullable), "list[int]?");

        let untyped_field = ast::FieldDecl {
            annotations: Vec::new(),
            mutable: true,
            name: spanned("count".to_string()),
            type_ann: None,
            default: Some(expr(ast::ExprKind::IntLiteral("0".to_string()))),
            span: dummy_span(),
        };
        assert_eq!(field_signature(&untyped_field), "let count = 0");

        let typed_field = ast::FieldDecl {
            annotations: Vec::new(),
            mutable: false,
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
                    prefix: ast::VarPrefix::Let,
                    name: spanned("buf".to_string()),
                    type_ann: Some(list_int),
                    init: Some(fill_expr),
                    span: dummy_span(),
                }),
                ast::TopLevelDecl::VarDecl(ast::VarDeclStmt {
                    prefix: ast::VarPrefix::Let,
                    name: spanned("casted".to_string()),
                    type_ann: None,
                    init: Some(cast_expr),
                    span: dummy_span(),
                }),
                ast::TopLevelDecl::VarDecl(ast::VarDeclStmt {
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

def structure Holder {
    let count = 0;

    const items: list[int]?;
}

let buf: list[int] = [0; n];

let casted = (list[int]?)(xs);

let same_range = 0..n == r;

for i in 0..n run {
    total += 1;
    total -= 1;
    total *= 1;
    total /= 1;
    total %= 1;
    total <<= 1;
    total >>= 1;
}
";
        let formatted = format_program(&program);
        assert_eq!(formatted, expected);

        let (reparsed, reparse_diag) = parser::parse(&formatted);
        assert!(
            !reparse_diag.has_errors(),
            "formatted Milestone 1A output failed to reparse: {}",
            reparse_diag.format(&formatted, "<formatted>")
        );
        assert_eq!(format_program(&reparsed), formatted);
    }
}
