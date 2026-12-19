use std::collections::{BTreeSet, HashMap};
use std::io::{self, BufRead, Read, Write};
use std::process;

use serde_json::{json, Map, Value};
use talqor::ast;
use talqor::common::{Diagnostic, Severity, Span};
use talqor::lexer::{Lexer, TokenKind};

use crate::symbols::{self, SymbolKind, SymbolNode};
use crate::tooling;

pub fn cmd_lsp() {
    if let Err(e) = run_server() {
        eprintln!("lsp error: {}", e);
        process::exit(1);
    }
}

fn run_server() -> Result<(), String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = io::BufReader::new(stdin.lock());
    let mut writer = stdout.lock();
    let mut state = ServerState::default();

    while let Some(message) = read_message(&mut reader)? {
        let json: Value = serde_json::from_str(&message)
            .map_err(|e| format!("invalid JSON-RPC payload: {}", e))?;
        if !state.handle_message(json, &mut writer)? {
            break;
        }
    }

    Ok(())
}

#[derive(Default)]
struct ServerState {
    documents: HashMap<String, String>,
    shutdown_requested: bool,
}

impl ServerState {
    fn handle_message<W: Write>(&mut self, message: Value, writer: &mut W) -> Result<bool, String> {
        let method = message
            .get("method")
            .and_then(Value::as_str)
            .unwrap_or_default()
            .to_string();
        let id = message.get("id").cloned();
        let params = message.get("params").cloned().unwrap_or(Value::Null);

        match method.as_str() {
            "initialize" => {
                let result = json!({
                    "capabilities": {
                        "textDocumentSync": {
                            "openClose": true,
                            "change": 1
                        },
                        "definitionProvider": true,
                        "hoverProvider": true,
                        "documentSymbolProvider": true,
                        "referencesProvider": true,
                        "renameProvider": true,
                        "completionProvider": {
                            "resolveProvider": false,
                            "triggerCharacters": ["."]
                        }
                    },
                    "serverInfo": {
                        "name": "talqor-lsp",
                        "version": env!("CARGO_PKG_VERSION")
                    }
                });
                if let Some(id) = id {
                    send_response(writer, id, result)?;
                }
            }
            "initialized" => {}
            "shutdown" => {
                self.shutdown_requested = true;
                if let Some(id) = id {
                    send_response(writer, id, Value::Null)?;
                }
            }
            "exit" => {
                if self.shutdown_requested {
                    return Ok(false);
                }
                return Err("received exit before shutdown".to_string());
            }
            "textDocument/didOpen" => {
                let uri = params
                    .get("textDocument")
                    .and_then(|doc| doc.get("uri"))
                    .and_then(Value::as_str)
                    .ok_or("didOpen missing textDocument.uri")?;
                let text = params
                    .get("textDocument")
                    .and_then(|doc| doc.get("text"))
                    .and_then(Value::as_str)
                    .ok_or("didOpen missing textDocument.text")?
                    .to_string();
                self.documents.insert(uri.to_string(), text.clone());
                self.publish_diagnostics(writer, uri, &text)?;
            }
            "textDocument/didChange" => {
                let uri = params
                    .get("textDocument")
                    .and_then(|doc| doc.get("uri"))
                    .and_then(Value::as_str)
                    .ok_or("didChange missing textDocument.uri")?;
                let text = params
                    .get("contentChanges")
                    .and_then(Value::as_array)
                    .and_then(|changes| changes.first())
                    .and_then(|change| change.get("text"))
                    .and_then(Value::as_str)
                    .ok_or("didChange missing contentChanges[0].text")?
                    .to_string();
                self.documents.insert(uri.to_string(), text.clone());
                self.publish_diagnostics(writer, uri, &text)?;
            }
            "textDocument/didClose" => {
                if let Some(uri) = params
                    .get("textDocument")
                    .and_then(|doc| doc.get("uri"))
                    .and_then(Value::as_str)
                {
                    self.documents.remove(uri);
                    send_notification(
                        writer,
                        "textDocument/publishDiagnostics",
                        json!({
                            "uri": uri,
                            "diagnostics": []
                        }),
                    )?;
                }
            }
            "textDocument/documentSymbol" => {
                if let Some(id) = id {
                    let result = self.document_symbols_result(&params)?;
                    send_response(writer, id, result)?;
                }
            }
            "textDocument/definition" => {
                if let Some(id) = id {
                    let result = self.definition_result(&params)?;
                    send_response(writer, id, result)?;
                }
            }
            "textDocument/hover" => {
                if let Some(id) = id {
                    let result = self.hover_result(&params)?;
                    send_response(writer, id, result)?;
                }
            }
            "textDocument/completion" => {
                if let Some(id) = id {
                    let result = self.completion_result(&params)?;
                    send_response(writer, id, result)?;
                }
            }
            "textDocument/references" => {
                if let Some(id) = id {
                    let result = self.references_result(&params)?;
                    send_response(writer, id, result)?;
                }
            }
            "textDocument/rename" => {
                if let Some(id) = id {
                    let result = self.rename_result(&params)?;
                    send_response(writer, id, result)?;
                }
            }
            "$/cancelRequest" => {}
            other => {
                if let Some(id) = id {
                    send_error(
                        writer,
                        id,
                        -32601,
                        &format!("unsupported method: {}", other),
                    )?;
                }
            }
        }

        Ok(true)
    }

    fn publish_diagnostics<W: Write>(
        &self,
        writer: &mut W,
        uri: &str,
        source: &str,
    ) -> Result<(), String> {
        let path = tooling::uri_to_path(uri);
        let diagnostics = tooling::collect_compile_diagnostics(source, path.as_deref());
        let diagnostics = diagnostics
            .iter()
            .map(|diagnostic| diagnostic_to_json(source, diagnostic))
            .collect::<Vec<_>>();
        send_notification(
            writer,
            "textDocument/publishDiagnostics",
            json!({
                "uri": uri,
                "diagnostics": diagnostics,
            }),
        )
    }

    fn document_symbols_result(&self, params: &Value) -> Result<Value, String> {
        let (_uri, source) = self.document_source(params)?;
        let symbols = collect_symbols(source);
        let items = symbols
            .iter()
            .map(|symbol| symbol_to_json(source, symbol))
            .collect::<Vec<_>>();
        Ok(Value::Array(items))
    }

    fn definition_result(&self, params: &Value) -> Result<Value, String> {
        let (uri, source) = self.document_source(params)?;
        let position = params
            .get("position")
            .ok_or("definition missing position")?;
        let offset = position_to_offset(source, position)?;
        let (program, top_symbols) = parse_and_collect_symbols(source);

        if let Some((symbol, _ident_span)) =
            resolve_symbol_at(&program, &top_symbols, source, offset)
        {
            return Ok(location_json(uri, source, symbol.selection_span));
        }

        Ok(Value::Null)
    }

    fn hover_result(&self, params: &Value) -> Result<Value, String> {
        let (_uri, source) = self.document_source(params)?;
        let position = params.get("position").ok_or("hover missing position")?;
        let offset = position_to_offset(source, position)?;
        let (program, top_symbols) = parse_and_collect_symbols(source);

        if let Some((symbol, ident_span)) =
            resolve_symbol_at(&program, &top_symbols, source, offset)
        {
            return Ok(json!({
                "contents": {
                    "kind": "markdown",
                    "value": format!("```talqor\n{}\n```", symbol.detail),
                },
                "range": range_json(source, ident_span),
            }));
        }

        Ok(Value::Null)
    }

    fn completion_result(&self, params: &Value) -> Result<Value, String> {
        let (_uri, source) = self.document_source(params)?;
        let position = params
            .get("position")
            .ok_or("completion missing position")?;
        let offset = position_to_offset(source, position)?;
        let safe_offset = clamp_char_boundary(source, offset as usize) as u32;
        let prefix = tooling::find_identifier_prefix(source, safe_offset);
        let prefix_start = (safe_offset as usize).saturating_sub(prefix.len());
        let (program, top_symbols) = parse_and_collect_symbols(source);

        let mut seen = BTreeSet::new();
        let mut items = Vec::new();

        if let Some(receiver_opt) = find_dot_receiver(source, prefix_start) {
            let candidate_members = if let Some(receiver) = receiver_opt {
                if let Some(owner_name) =
                    infer_receiver_type_name(&program, &receiver, safe_offset, &top_symbols)
                {
                    top_symbols
                        .iter()
                        .find(|sym| {
                            sym.name == owner_name
                                && matches!(
                                    sym.kind,
                                    SymbolKind::Class | SymbolKind::Structure | SymbolKind::Enum
                                )
                        })
                        .map(|owner| owner.children.clone())
                        .unwrap_or_default()
                } else {
                    collect_all_member_symbols(&top_symbols)
                }
            } else {
                collect_all_member_symbols(&top_symbols)
            };

            for symbol in candidate_members {
                if !prefix.is_empty() && !symbol.name.starts_with(&prefix) {
                    continue;
                }
                if !seen.insert(symbol.name.clone()) {
                    continue;
                }
                items.push(json!({
                    "label": symbol.name,
                    "kind": completion_kind(symbol.kind),
                    "detail": symbol.detail,
                }));
            }

            return Ok(json!({
                "isIncomplete": false,
                "items": items,
            }));
        }

        for symbol in symbols::flatten_symbols(&top_symbols)
            .into_iter()
            .chain(collect_enclosing_local_var_symbols(&program, safe_offset))
        {
            if !prefix.is_empty() && !symbol.name.starts_with(&prefix) {
                continue;
            }
            if !seen.insert(symbol.name.clone()) {
                continue;
            }
            items.push(json!({
                "label": symbol.name,
                "kind": completion_kind(symbol.kind),
                "detail": symbol.detail,
            }));
        }

        for keyword in KEYWORDS {
            if (prefix.is_empty() || keyword.starts_with(&prefix))
                && seen.insert((*keyword).to_string())
            {
                items.push(json!({
                    "label": keyword,
                    "kind": 14,
                }));
            }
        }

        Ok(json!({
            "isIncomplete": false,
            "items": items,
        }))
    }

    fn references_result(&self, params: &Value) -> Result<Value, String> {
        let (uri, source) = self.document_source(params)?;
        let position = params
            .get("position")
            .ok_or("references missing position")?;
        let offset = position_to_offset(source, position)?;
        let Some((name, _span)) = find_code_identifier_at_offset(source, offset) else {
            return Ok(Value::Array(Vec::new()));
        };

        let locations = find_identifier_occurrences(source, &name)
            .into_iter()
            .map(|span| location_json(uri, source, span))
            .collect::<Vec<_>>();
        Ok(Value::Array(locations))
    }

    fn rename_result(&self, params: &Value) -> Result<Value, String> {
        let (uri, source) = self.document_source(params)?;
        let position = params.get("position").ok_or("rename missing position")?;
        let offset = position_to_offset(source, position)?;
        let Some((name, _span)) = find_code_identifier_at_offset(source, offset) else {
            return Ok(Value::Null);
        };
        let new_name = params
            .get("newName")
            .and_then(Value::as_str)
            .ok_or("rename missing newName")?;

        let occurrences = find_identifier_occurrences(source, &name);
        if occurrences.is_empty() {
            return Ok(Value::Null);
        }

        let edits = occurrences
            .into_iter()
            .map(|span| {
                json!({
                    "range": range_json(source, span),
                    "newText": new_name,
                })
            })
            .collect::<Vec<_>>();

        let mut changes = Map::new();
        changes.insert(uri.to_string(), Value::Array(edits));

        Ok(json!({
            "changes": changes,
        }))
    }

    fn document_source<'a>(&'a self, params: &'a Value) -> Result<(&'a str, &'a str), String> {
        let uri = params
            .get("textDocument")
            .and_then(|doc| doc.get("uri"))
            .and_then(Value::as_str)
            .ok_or("missing textDocument.uri")?;
        let source = self
            .documents
            .get(uri)
            .map(String::as_str)
            .ok_or_else(|| format!("document not open: {}", uri))?;
        Ok((uri, source))
    }
}

fn parse_and_collect_symbols(source: &str) -> (ast::Program, Vec<SymbolNode>) {
    let (program, _diag) = talqor::parser::parse(source);
    let symbols = symbols::collect_document_symbols(&program);
    (program, symbols)
}

fn collect_symbols(source: &str) -> Vec<SymbolNode> {
    parse_and_collect_symbols(source).1
}

fn collect_all_member_symbols(top_symbols: &[SymbolNode]) -> Vec<SymbolNode> {
    symbols::flatten_symbols(top_symbols)
        .into_iter()
        .filter(|sym| {
            matches!(
                sym.kind,
                SymbolKind::Field | SymbolKind::Method | SymbolKind::EnumMember
            )
        })
        .collect()
}

fn resolve_symbol_at(
    program: &ast::Program,
    top_symbols: &[SymbolNode],
    source: &str,
    offset: u32,
) -> Option<(SymbolNode, Span)> {
    let (name, ident_span) = find_code_identifier_at_offset(source, offset)?;
    let flat = symbols::flatten_symbols(top_symbols);

    if let Some(exact) = flat.iter().find(|sym| sym.selection_span == ident_span) {
        return Some((exact.clone(), ident_span));
    }

    if let Some(receiver_opt) = find_dot_receiver(source, ident_span.start as usize) {
        if let Some(receiver) = receiver_opt {
            if let Some(owner_name) =
                infer_receiver_type_name(program, &receiver, offset, top_symbols)
            {
                if let Some(owner) = top_symbols.iter().find(|sym| {
                    sym.name == owner_name
                        && matches!(
                            sym.kind,
                            SymbolKind::Class | SymbolKind::Structure | SymbolKind::Enum
                        )
                }) {
                    if let Some(member) = owner.children.iter().find(|child| child.name == name) {
                        return Some((member.clone(), ident_span));
                    }
                }
            }
        }
        if let Some(member) = flat.iter().find(|sym| {
            sym.name == name
                && matches!(
                    sym.kind,
                    SymbolKind::Field | SymbolKind::Method | SymbolKind::EnumMember
                )
        }) {
            return Some((member.clone(), ident_span));
        }
    }

    let local_vars = collect_enclosing_local_var_symbols(program, offset);
    if let Some(exact_local) = local_vars
        .iter()
        .find(|sym| sym.selection_span == ident_span)
    {
        return Some((exact_local.clone(), ident_span));
    }
    if let Some(local) = local_vars.into_iter().find(|sym| sym.name == name) {
        return Some((local, ident_span));
    }

    if let Some(top) = top_symbols.iter().find(|sym| sym.name == name) {
        return Some((top.clone(), ident_span));
    }

    flat.into_iter().find(|sym| sym.name == name).map(|sym| (sym, ident_span))
}

fn collect_enclosing_local_var_symbols(program: &ast::Program, offset: u32) -> Vec<SymbolNode> {
    for decl in &program.decls {
        match decl {
            ast::TopLevelDecl::Function(func) if span_contains(func.span, offset) => {
                return symbols::collect_block_var_symbols(&func.body);
            }
            ast::TopLevelDecl::Iterator(iter) if span_contains(iter.span, offset) => {
                return symbols::collect_block_var_symbols(&iter.body);
            }
            ast::TopLevelDecl::Class(class_decl) if span_contains(class_decl.span, offset) => {
                for member in &class_decl.members {
                    if let ast::ClassMember::Method(method) = member {
                        if span_contains(method.span, offset) {
                            return symbols::collect_block_var_symbols(&method.body);
                        }
                    }
                }
            }
            ast::TopLevelDecl::Structure(struct_decl)
                if span_contains(struct_decl.span, offset) =>
            {
                for member in &struct_decl.members {
                    if let ast::StructureMember::Method(method) = member {
                        if span_contains(method.span, offset) {
                            return symbols::collect_block_var_symbols(&method.body);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    Vec::new()
}

fn find_dot_receiver(source: &str, member_start: usize) -> Option<Option<String>> {
    let bytes = source.as_bytes();
    let mut idx = member_start.min(bytes.len());
    while idx > 0 && matches!(bytes[idx - 1], b' ' | b'\t') {
        idx -= 1;
    }
    if idx == 0 || bytes[idx - 1] != b'.' {
        return None;
    }
    if idx >= 2 && bytes[idx - 2] == b'.' {
        return None;
    }

    let mut recv_end = idx - 1;
    while recv_end > 0 && matches!(bytes[recv_end - 1], b' ' | b'\t') {
        recv_end -= 1;
    }
    if recv_end == 0 || !is_ident_byte(bytes[recv_end - 1]) {
        return Some(None);
    }

    let mut recv_start = recv_end;
    while recv_start > 0 && is_ident_byte(bytes[recv_start - 1]) {
        recv_start -= 1;
    }
    let candidate = &source[recv_start..recv_end];
    if candidate.as_bytes()[0].is_ascii_digit() {
        return None;
    }

    Some(Some(candidate.to_string()))
}

fn infer_receiver_type_name(
    program: &ast::Program,
    receiver: &str,
    offset: u32,
    top_symbols: &[SymbolNode],
) -> Option<String> {
    if receiver == "self" {
        return top_symbols
            .iter()
            .find(|sym| {
                matches!(sym.kind, SymbolKind::Class | SymbolKind::Structure)
                    && sym.span.start <= offset
                    && offset <= sym.span.end
            })
            .map(|sym| sym.name.clone());
    }
    if receiver == "super" {
        for decl in &program.decls {
            if let ast::TopLevelDecl::Class(class_decl) = decl {
                if span_contains(class_decl.span, offset) {
                    return class_decl.super_class.as_ref().map(|s| s.node.clone());
                }
            }
        }
        return None;
    }

    if let Some(nominal) = top_symbols.iter().find(|sym| {
        sym.name == receiver
            && matches!(
                sym.kind,
                SymbolKind::Class | SymbolKind::Structure | SymbolKind::Enum
            )
    }) {
        return Some(nominal.name.clone());
    }

    let candidate = find_var_nominal_type(program, receiver, offset)?;
    if top_symbols.iter().any(|sym| {
        sym.name == candidate && matches!(sym.kind, SymbolKind::Class | SymbolKind::Structure)
    }) {
        Some(candidate)
    } else {
        None
    }
}

fn find_var_nominal_type(program: &ast::Program, var_name: &str, offset: u32) -> Option<String> {
    for decl in &program.decls {
        match decl {
            ast::TopLevelDecl::Function(func) if span_contains(func.span, offset) => {
                if let Some(ty) =
                    find_nominal_in_params_and_block(&func.params, &func.body, var_name)
                {
                    return Some(ty);
                }
            }
            ast::TopLevelDecl::Iterator(iter) if span_contains(iter.span, offset) => {
                if let Some(ty) =
                    find_nominal_in_params_and_block(&iter.params, &iter.body, var_name)
                {
                    return Some(ty);
                }
            }
            ast::TopLevelDecl::Class(class_decl) if span_contains(class_decl.span, offset) => {
                for member in &class_decl.members {
                    if let ast::ClassMember::Method(method) = member {
                        if span_contains(method.span, offset) {
                            if let Some(ty) = find_nominal_in_params_and_block(
                                &method.params,
                                &method.body,
                                var_name,
                            ) {
                                return Some(ty);
                            }
                        }
                    }
                }
            }
            ast::TopLevelDecl::Structure(struct_decl)
                if span_contains(struct_decl.span, offset) =>
            {
                for member in &struct_decl.members {
                    if let ast::StructureMember::Method(method) = member {
                        if span_contains(method.span, offset) {
                            if let Some(ty) = find_nominal_in_params_and_block(
                                &method.params,
                                &method.body,
                                var_name,
                            ) {
                                return Some(ty);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    for decl in &program.decls {
        match decl {
            ast::TopLevelDecl::VarDecl(var_decl) if var_decl.name.node == var_name => {
                if let Some(ty) = var_decl_nominal_name(var_decl) {
                    return Some(ty);
                }
            }
            ast::TopLevelDecl::Stmt(stmt) => {
                if let Some(ty) = find_nominal_in_stmt(stmt, var_name) {
                    return Some(ty);
                }
            }
            _ => {}
        }
    }

    None
}

fn span_contains(span: Span, offset: u32) -> bool {
    span.start <= offset && offset <= span.end
}

fn find_nominal_in_params_and_block(
    params: &[ast::Param],
    body: &ast::Block,
    var_name: &str,
) -> Option<String> {
    if let Some(param) = params.iter().find(|p| p.name.node == var_name) {
        if let Some(ty) = type_ref_nominal_name(&param.type_ann) {
            return Some(ty);
        }
    }
    find_nominal_in_block(body, var_name)
}

fn find_nominal_in_block(block: &ast::Block, var_name: &str) -> Option<String> {
    for stmt in &block.stmts {
        if let Some(ty) = find_nominal_in_stmt(stmt, var_name) {
            return Some(ty);
        }
    }
    None
}

fn find_nominal_in_stmt(stmt: &ast::Stmt, var_name: &str) -> Option<String> {
    match stmt {
        ast::Stmt::VarDecl(var_decl) if var_decl.name.node == var_name => {
            var_decl_nominal_name(var_decl)
        }
        ast::Stmt::If(if_stmt) => {
            if let Some(ty) = find_nominal_in_block(&if_stmt.body, var_name) {
                return Some(ty);
            }
            for elif in &if_stmt.elif_clauses {
                if let Some(ty) = find_nominal_in_block(&elif.body, var_name) {
                    return Some(ty);
                }
            }
            if let Some(else_body) = &if_stmt.else_body {
                return find_nominal_in_block(else_body, var_name);
            }
            None
        }
        ast::Stmt::Match(match_stmt) => {
            for arm in &match_stmt.arms {
                if let Some(ty) = find_nominal_in_stmt(&arm.body, var_name) {
                    return Some(ty);
                }
            }
            None
        }
        ast::Stmt::While(while_stmt) => find_nominal_in_block(&while_stmt.body, var_name),
        ast::Stmt::For(for_stmt) => find_nominal_in_block(&for_stmt.body, var_name),
        ast::Stmt::Try(try_stmt) => {
            if let Some(ty) = find_nominal_in_block(&try_stmt.body, var_name) {
                return Some(ty);
            }
            for clause in &try_stmt.except_clauses {
                if let Some(ty) = find_nominal_in_block(&clause.body, var_name) {
                    return Some(ty);
                }
            }
            if let Some(finally_body) = &try_stmt.finally {
                return find_nominal_in_block(finally_body, var_name);
            }
            None
        }
        ast::Stmt::Block(block) => find_nominal_in_block(block, var_name),
        _ => None,
    }
}

fn var_decl_nominal_name(var_decl: &ast::VarDeclStmt) -> Option<String> {
    if let Some(type_ann) = &var_decl.type_ann {
        if let Some(ty) = type_ref_nominal_name(type_ann) {
            return Some(ty);
        }
    }
    var_decl.init.as_ref().and_then(expr_nominal_name)
}

fn type_ref_nominal_name(ty: &ast::TypeRef) -> Option<String> {
    if ty.fn_sig.is_some() {
        return None;
    }
    if ty.segments.len() == 1 && ty.type_args.is_empty() {
        Some(ty.segments[0].node.clone())
    } else {
        None
    }
}

fn expr_nominal_name(expr: &ast::Expr) -> Option<String> {
    match &expr.node {
        ast::ExprKind::New { type_ref, .. } => type_ref_nominal_name(type_ref),
        ast::ExprKind::StructLiteral { type_name, .. } if type_name.len() == 1 => {
            Some(type_name[0].node.clone())
        }
        ast::ExprKind::Call { callee, .. } => match &callee.node {
            ast::ExprKind::Ident(name) => Some(name.clone()),
            _ => None,
        },
        ast::ExprKind::Cast { target_type, .. } => type_ref_nominal_name(target_type),
        ast::ExprKind::Grouped(inner) => expr_nominal_name(inner),
        _ => None,
    }
}

fn completion_kind(kind: SymbolKind) -> i64 {
    match kind {
        SymbolKind::Function | SymbolKind::Iterator => 3,
        SymbolKind::Method => 2,
        SymbolKind::Field => 5,
        SymbolKind::Variable | SymbolKind::Import => 6,
        SymbolKind::Class => 7,
        SymbolKind::Structure => 22,
        SymbolKind::Enum => 13,
        SymbolKind::EnumMember => 20,
        SymbolKind::Extern => 3,
    }
}

fn symbol_to_json(source: &str, symbol: &SymbolNode) -> Value {
    json!({
        "name": symbol.name,
        "detail": symbol.detail,
        "kind": symbol_kind_to_lsp(symbol.kind),
        "range": range_json(source, symbol.span),
        "selectionRange": range_json(source, symbol.selection_span),
        "children": symbol
            .children
            .iter()
            .map(|child| symbol_to_json(source, child))
            .collect::<Vec<_>>(),
    })
}

fn symbol_kind_to_lsp(kind: SymbolKind) -> i64 {
    match kind {
        SymbolKind::Import => 13,
        SymbolKind::Variable => 13,
        SymbolKind::Function => 12,
        SymbolKind::Iterator => 12,
        SymbolKind::Extern => 12,
        SymbolKind::Class => 5,
        SymbolKind::Structure => 23,
        SymbolKind::Enum => 10,
        SymbolKind::EnumMember => 22,
        SymbolKind::Method => 6,
        SymbolKind::Field => 8,
    }
}

fn diagnostic_to_json(source: &str, diagnostic: &Diagnostic) -> Value {
    json!({
        "range": range_json(source, diagnostic.span),
        "severity": severity_to_lsp(diagnostic.severity),
        "source": "talqor",
        "message": diagnostic.message,
    })
}

fn severity_to_lsp(severity: Severity) -> i64 {
    match severity {
        Severity::Error => 1,
        Severity::Warning => 2,
        Severity::Info => 3,
    }
}

fn position_to_offset(source: &str, value: &Value) -> Result<u32, String> {
    let line = value
        .get("line")
        .and_then(Value::as_u64)
        .ok_or("position missing line")? as u32;
    let character = value
        .get("character")
        .and_then(Value::as_u64)
        .ok_or("position missing character")? as u32;
    Ok(lsp_position_to_offset(source, line, character))
}

fn clamp_char_boundary(source: &str, mut byte_offset: usize) -> usize {
    if byte_offset >= source.len() {
        return source.len();
    }
    while byte_offset > 0 && !source.is_char_boundary(byte_offset) {
        byte_offset -= 1;
    }
    byte_offset
}

fn has_crlf_or_surrogates(source: &str) -> bool {
    source.contains('\r') || source.chars().any(|ch| ch.len_utf16() > 1)
}

fn lsp_position_to_offset(source: &str, line: u32, character: u32) -> u32 {
    if !has_crlf_or_surrogates(source) {
        return tooling::line_col_to_offset(source, line, character);
    }

    let mut current_line = 0u32;
    let mut current_col = 0u32;
    let bytes = source.as_bytes();

    for (idx, ch) in source.char_indices() {
        if idx == 0 && ch == '\u{FEFF}' {
            continue;
        }
        if current_line == line && current_col >= character {
            return idx as u32;
        }
        if ch == '\n' {
            if current_line == line {
                return idx as u32;
            }
            current_line += 1;
            current_col = 0;
        } else if ch == '\r' && bytes.get(idx + 1) == Some(&b'\n') {
            if current_line == line {
                return idx as u32;
            }
        } else if current_line == line {
            let width = ch.len_utf16() as u32;
            if current_col + width > character {
                return idx as u32;
            }
            current_col += width;
        }
    }

    source.len() as u32
}

fn offset_to_lsp_position(source: &str, raw_offset: u32) -> (usize, usize) {
    let target = clamp_char_boundary(source, raw_offset as usize);
    let mut line = 0usize;
    let mut character = 0usize;
    let bytes = source.as_bytes();

    for (idx, ch) in source.char_indices() {
        if idx >= target {
            break;
        }
        if idx == 0 && ch == '\u{FEFF}' {
            continue;
        }
        if ch == '\n' {
            line += 1;
            character = 0;
        } else if ch == '\r' && bytes.get(idx + 1) == Some(&b'\n') {
            // Do not advance column on '\r' in CRLF line breaks.
        } else {
            character += ch.len_utf16();
        }
    }

    (line, character)
}

fn normalize_span(source: &str, span: Span) -> Span {
    let start = clamp_char_boundary(source, span.start as usize);
    let end = clamp_char_boundary(source, (span.end as usize).max(start));
    Span::new(start as u32, end as u32)
}

fn range_json(source: &str, span: Span) -> Value {
    let normalized = normalize_span(source, span);
    let ((start_line, start_col), (end_line, end_col)) = if !has_crlf_or_surrogates(source) {
        tooling::span_to_line_col(source, normalized)
    } else {
        (
            offset_to_lsp_position(source, normalized.start),
            offset_to_lsp_position(source, normalized.end),
        )
    };
    json!({
        "start": {
            "line": start_line,
            "character": start_col,
        },
        "end": {
            "line": end_line,
            "character": end_col,
        }
    })
}

fn location_json(uri: &str, source: &str, span: Span) -> Value {
    json!({
        "uri": uri,
        "range": range_json(source, span),
    })
}

fn find_code_identifier_at_offset(source: &str, offset: u32) -> Option<(String, Span)> {
    if source.is_empty() {
        return None;
    }
    let clamped = clamp_char_boundary(source, offset as usize);
    if clamped >= source.len() && source.as_bytes().last().copied() == Some(b'\n') {
        return None;
    }
    let (candidate_name, candidate_span) = tooling::find_identifier_at(source, clamped as u32)?;
    let (tokens, _diag) = Lexer::new(source).tokenize();
    let is_real_ident = tokens.iter().any(|token| {
        token.kind == TokenKind::Identifier
            && token.span == candidate_span
            && token.text == candidate_name
    });
    if is_real_ident {
        Some((candidate_name, candidate_span))
    } else {
        None
    }
}

fn find_identifier_occurrences(source: &str, name: &str) -> Vec<Span> {
    if name.is_empty() {
        return Vec::new();
    }
    let (tokens, _diag) = Lexer::new(source).tokenize();
    tokens
        .into_iter()
        .filter(|token| token.kind == TokenKind::Identifier && token.text == name)
        .map(|token| token.span)
        .collect()
}

fn is_ident_byte(byte: u8) -> bool {
    byte == b'_' || byte.is_ascii_alphanumeric()
}

fn read_message<R: BufRead + Read>(reader: &mut R) -> Result<Option<String>, String> {
    let mut content_length = None::<usize>;

    loop {
        let mut line = String::new();
        let read = reader
            .read_line(&mut line)
            .map_err(|e| format!("cannot read LSP header: {}", e))?;
        if read == 0 {
            return Ok(None);
        }

        if line == "\r\n" || line == "\n" {
            break;
        }

        let line = line.trim();
        if let Some(value) = line.strip_prefix("Content-Length:") {
            content_length = Some(
                value
                    .trim()
                    .parse::<usize>()
                    .map_err(|e| format!("invalid Content-Length header: {}", e))?,
            );
        }
    }

    let content_length = content_length.ok_or("missing Content-Length header")?;
    let mut buf = vec![0u8; content_length];
    reader
        .read_exact(&mut buf)
        .map_err(|e| format!("cannot read LSP body: {}", e))?;
    String::from_utf8(buf)
        .map(Some)
        .map_err(|e| format!("LSP body is not valid UTF-8: {}", e))
}

fn send_response<W: Write>(writer: &mut W, id: Value, result: Value) -> Result<(), String> {
    send_message(
        writer,
        json!({
            "jsonrpc": "2.0",
            "id": id,
            "result": result,
        }),
    )
}

fn send_error<W: Write>(writer: &mut W, id: Value, code: i64, message: &str) -> Result<(), String> {
    send_message(
        writer,
        json!({
            "jsonrpc": "2.0",
            "id": id,
            "error": {
                "code": code,
                "message": message,
            },
        }),
    )
}

fn send_notification<W: Write>(writer: &mut W, method: &str, params: Value) -> Result<(), String> {
    send_message(
        writer,
        json!({
            "jsonrpc": "2.0",
            "method": method,
            "params": params,
        }),
    )
}

fn send_message<W: Write>(writer: &mut W, value: Value) -> Result<(), String> {
    let payload = value.to_string();
    write!(
        writer,
        "Content-Length: {}\r\n\r\n{}",
        payload.as_bytes().len(),
        payload
    )
    .map_err(|e| format!("cannot write LSP payload: {}", e))?;
    writer
        .flush()
        .map_err(|e| format!("cannot flush LSP payload: {}", e))
}

const KEYWORDS: &[&str] = &[
    "const",
    "let",
    "global",
    "local",
    "weak",
    "from",
    "import",
    "as",
    "strict",
    "loose",
    "export",
    "extern",
    "if",
    "elif",
    "else",
    "for",
    "while",
    "run",
    "in",
    "break",
    "continue",
    "def",
    "func",
    "fn",
    "class",
    "structure",
    "struct",
    "enum",
    "match",
    "return",
    "new",
    "async",
    "await",
    "yield",
    "iter",
    "try",
    "except",
    "finally",
    "raise",
    "giveup",
    "and",
    "or",
    "not",
    "true",
    "false",
    "none",
    "vector",
    "self",
    "int",
    "i64",
    "i32",
    "i16",
    "i8",
    "u64",
    "u32",
    "u16",
    "u8",
    "float",
    "f64",
    "f32",
    "bool",
    "str",
    "string",
    "list",
    "dict",
    "tuple",
    "vec",
    "tensor",
];

#[cfg(test)]
mod tests {
    use super::*;

    fn send_and_decode(state: &mut ServerState, message: Value) -> Vec<Value> {
        let mut out = Vec::new();
        let running = state
            .handle_message(message, &mut out)
            .expect("LSP message handling should succeed");
        assert!(running || state.shutdown_requested);

        let mut cursor = io::Cursor::new(out);
        let mut decoded = Vec::new();
        while let Some(payload) = read_message(&mut cursor).expect("valid LSP framing") {
            let value: Value = serde_json::from_str(&payload).expect("valid JSON-RPC payload");
            decoded.push(value);
        }
        decoded
    }

    fn position_of_nth(source: &str, needle: &str, occurrence: usize) -> Value {
        let mut search_from = 0usize;
        let mut found_offset = None;
        for current in 0..=occurrence {
            let rel = source[search_from..]
                .find(needle)
                .unwrap_or_else(|| panic!("missing occurrence {} of '{}'", occurrence, needle));
            let abs = search_from + rel;
            if current == occurrence {
                found_offset = Some(abs as u32);
                break;
            }
            search_from = abs + needle.len();
        }
        let (line, character) = offset_to_lsp_position(source, found_offset.unwrap());
        json!({
            "line": line,
            "character": character,
        })
    }

    #[test]
    fn keywords_cover_all_v1_8_keywords_and_builtin_types_without_duplicates() {
        let mut unique = BTreeSet::new();
        for &kw in KEYWORDS {
            assert!(
                unique.insert(kw),
                "duplicate entry '{}' found in lsp::KEYWORDS",
                kw
            );
        }
        assert_eq!(unique.len(), KEYWORDS.len());

        for required in [
            "fn", "struct", "enum", "match", "class", "iter", "extern", "export", "import", "from", "as",
            "strict", "loose", "const", "let", "global", "local", "weak", "if", "elif", "else",
            "for",
            "in", "while", "run", "break", "continue", "return", "new", "async", "await", "yield",
            "try", "except", "finally", "raise", "giveup", "and", "or", "not", "true", "false",
            "none", "self", "int", "i64", "i32", "i16", "i8", "u64", "u32", "u16", "u8", "float",
            "f64", "f32", "bool", "str", "string", "list", "vec", "vector", "dict", "tuple",
            "tensor",
        ] {
            assert!(
                unique.contains(required),
                "expected '{}' in lsp::KEYWORDS",
                required
            );
        }
    }

    #[test]
    fn utf8_multiline_eof_and_empty_span_conversions_never_panic() {
        assert_eq!(lsp_position_to_offset("", 0, 0), 0);
        assert_eq!(lsp_position_to_offset("", 10, 25), 0);
        assert_eq!(
            range_json("", Span::new(0, 0)),
            json!({
                "start": { "line": 0, "character": 0 },
                "end": { "line": 0, "character": 0 },
            })
        );
        assert_eq!(
            range_json("", Span::new(50, 10)),
            json!({
                "start": { "line": 0, "character": 0 },
                "end": { "line": 0, "character": 0 },
            })
        );

        let trailing_nl = "fn ok() {}\n";
        assert_eq!(
            lsp_position_to_offset(trailing_nl, 1, 0),
            trailing_nl.len() as u32
        );
        assert_eq!(
            find_code_identifier_at_offset(trailing_nl, trailing_nl.len() as u32),
            None
        );

        let utf8_src = "// 中文🚀\nlet title = \"🚀\"\nlet copy = title\n";
        let copy_pos = position_of_nth(utf8_src, "copy", 0);
        assert_eq!(copy_pos, json!({ "line": 2, "character": 4 }));
        let copy_offset = position_to_offset(utf8_src, &copy_pos).unwrap();
        assert_eq!(
            find_code_identifier_at_offset(utf8_src, copy_offset)
                .map(|(name, _)| name),
            Some("copy".to_string())
        );

        // Mid-UTF-8 byte offsets and inverted/past-EOF spans clamp cleanly without panicking.
        let _ = range_json(utf8_src, Span::new(4, 5));
        let _ = range_json(utf8_src, Span::new(999, 100));

        // Surrogate-pair line column round-trip on the same line as an emoji literal.
        let inline_emoji = "let tag = \"🚀\"; let after = tag";
        let after_offset = inline_emoji.find("after").unwrap() as u32;
        let (line, col) = offset_to_lsp_position(inline_emoji, after_offset);
        assert_eq!(line, 0);
        assert_eq!(lsp_position_to_offset(inline_emoji, line as u32, col as u32), after_offset);
    }

    #[test]
    fn initialize_handshake_and_shutdown_exit_lifecycle() {
        let mut state = ServerState::default();
        let responses = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": { "capabilities": {} },
            }),
        );
        assert_eq!(responses.len(), 1);
        let result = &responses[0]["result"];
        assert_eq!(result["serverInfo"]["name"], "talqor-lsp");
        let caps = &result["capabilities"];
        assert_eq!(caps["textDocumentSync"]["openClose"], true);
        assert_eq!(caps["textDocumentSync"]["change"], 1);
        assert_eq!(caps["definitionProvider"], true);
        assert_eq!(caps["hoverProvider"], true);
        assert_eq!(caps["documentSymbolProvider"], true);
        assert_eq!(caps["referencesProvider"], true);
        assert_eq!(caps["renameProvider"], true);
        assert_eq!(caps["completionProvider"]["triggerCharacters"], json!(["."]));

        let init_notif = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "method": "initialized",
                "params": {},
            }),
        );
        assert!(init_notif.is_empty());

        let shutdown_resp = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 2,
                "method": "shutdown",
                "params": null,
            }),
        );
        assert_eq!(shutdown_resp.len(), 1);
        assert!(shutdown_resp[0]["result"].is_null());

        let mut exit_out = Vec::new();
        let keep_running = state
            .handle_message(
                json!({
                    "jsonrpc": "2.0",
                    "method": "exit",
                }),
                &mut exit_out,
            )
            .expect("exit after shutdown should succeed");
        assert!(!keep_running);
    }

    #[test]
    fn did_open_valid_v1_8_code_publishes_zero_diagnostics() {
        let mut state = ServerState::default();
        let uri = "file:///workspace/model.tq";
        let valid_v1_8 = "\
enum Mode {
    Fast,
    Safe = 2,
}

struct Vec2 {
    x: float = 0.0
    y: float = 0.0

    fn norm2() -> float {
        return self.x * self.x + self.y * self.y
    }
}

class Node {
    value: float = 0.0
    next: Node? = none

    fn _init(value: float, next: Node? = none) {
        self.value = value
        self.next = next
    }

    fn add_delta(delta: float) -> float {
        self.value += delta
        return self.value
    }
}

fn accumulate(n: int, head: Node?) -> list[float] {
    let buf: list[float] = [0.0; n]
    let total = 0.0
    for i in 0..n {
        total += 1.0
        buf[i] = total
    }
    if head != none {
        buf[0] += head.add_delta(1.0)
    }
    let origin = Vec2 { x: 1.0, y: 2.0 }
    let bonus = origin.norm2()
    if Mode.Safe > Mode.Fast {
        total += bonus
    }
    return buf
}
";

        let notifications = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": uri,
                        "languageId": "talqor",
                        "version": 1,
                        "text": valid_v1_8,
                    }
                }
            }),
        );

        assert_eq!(notifications.len(), 1);
        assert_eq!(
            notifications[0]["method"],
            "textDocument/publishDiagnostics"
        );
        assert_eq!(notifications[0]["params"]["uri"], uri);
        let diags = notifications[0]["params"]["diagnostics"]
            .as_array()
            .expect("diagnostics array");
        assert!(
            diags.is_empty(),
            "expected 0 diagnostics for valid v1.8 program, got: {:?}",
            diags
        );
    }

    #[test]
    fn did_open_invalid_v1_8_code_publishes_accurate_nonzero_diagnostic_ranges() {
        let mut state = ServerState::default();

        // 1. Undefined variable
        let undef_src =
            "fn compute(x: int) -> int {\n    let y = x + 1\n    return missing_value + y\n}\n";
        let undef_msgs = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": "file:///workspace/undef.tq",
                        "languageId": "talqor",
                        "version": 1,
                        "text": undef_src,
                    }
                }
            }),
        );
        let undef_diags = undef_msgs[0]["params"]["diagnostics"].as_array().unwrap();
        assert!(!undef_diags.is_empty(), "expected undefined variable diagnostic");
        let d0 = &undef_diags[0];
        assert_eq!(d0["severity"], 1);
        assert!(d0["message"]
            .as_str()
            .unwrap()
            .contains("undefined variable 'missing_value'"));
        assert_eq!(d0["range"]["start"]["line"], 2);
        assert_eq!(d0["range"]["start"]["character"], 11);
        assert_eq!(d0["range"]["end"]["line"], 2);
        assert_eq!(d0["range"]["end"]["character"], 24);

        // 2. Missing `self.` inside method
        let missing_self_src = "class Counter {\n    count: int = 0\n    fn inc() -> int {\n        return count + 1\n    }\n}\n";
        let self_msgs = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": "file:///workspace/missing_self.tq",
                        "languageId": "talqor",
                        "version": 1,
                        "text": missing_self_src,
                    }
                }
            }),
        );
        let self_diags = self_msgs[0]["params"]["diagnostics"].as_array().unwrap();
        assert!(
            !self_diags.is_empty(),
            "expected missing self. diagnostic inside method"
        );
        let d1 = &self_diags[0];
        assert_eq!(d1["severity"], 1);
        assert!(d1["message"].as_str().unwrap().contains("self.count"));
        assert_eq!(d1["range"]["start"]["line"], 3);
        assert_eq!(d1["range"]["start"]["character"], 15);
        assert_eq!(d1["range"]["end"]["character"], 20);

        // 3. `const` reassignment
        let const_src = "fn freeze() {\n    const limit = 10\n    limit = 20\n}\n";
        let const_msgs = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": "file:///workspace/const_err.tq",
                        "languageId": "talqor",
                        "version": 1,
                        "text": const_src,
                    }
                }
            }),
        );
        let const_diags = const_msgs[0]["params"]["diagnostics"].as_array().unwrap();
        assert!(
            !const_diags.is_empty(),
            "expected const reassignment diagnostic"
        );
        let d2 = &const_diags[0];
        assert_eq!(d2["severity"], 1);
        assert!(d2["message"]
            .as_str()
            .unwrap()
            .contains("const variable 'limit'"));
        assert_eq!(d2["range"]["start"]["line"], 2);
        assert_eq!(d2["range"]["start"]["character"], 4);
        assert_eq!(d2["range"]["end"]["character"], 14);

        // 4. Assigning `none` to non-nullable `int`
        let null_src = "fn assign_null() {\n    let count: int = 1\n    count = none\n}\n";
        let null_msgs = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": "file:///workspace/null_err.tq",
                        "languageId": "talqor",
                        "version": 1,
                        "text": null_src,
                    }
                }
            }),
        );
        let null_diags = null_msgs[0]["params"]["diagnostics"].as_array().unwrap();
        assert!(
            !null_diags.is_empty(),
            "expected non-nullable int = none diagnostic"
        );
        let d3 = &null_diags[0];
        assert_eq!(d3["severity"], 1);
        assert!(d3["message"]
            .as_str()
            .unwrap()
            .contains("expected 'int', found 'none'"));
        assert_eq!(d3["range"]["start"]["line"], 2);
        assert_eq!(d3["range"]["start"]["character"], 12);
        assert_eq!(d3["range"]["end"]["character"], 16);
    }

    #[test]
    fn document_symbol_hover_definition_completion_and_rename_on_v1_8_declarations() {
        let mut state = ServerState::default();
        let uri = "file:///workspace/nav.tq";
        let source = "\
// accumulate comment should never be renamed
enum Mode {
    Fast,
    Safe = 2,
}

struct Vec2 {
    x: float = 0.0
    y = 0.0

    fn norm2() -> float {
        return self.x * self.x + self.y * self.y
    }
}

class Node {
    value: float = 0.0
    next: Node? = none

    fn _init(value: float, next: Node? = none) {
        self.value = value
        self.next = next
    }

    fn add_delta(delta: float) -> float {
        self.value += delta
        return self.value
    }
}

fn accumulate(n: int, head: Node?) -> list[float] {
    let label = \"accumulate\"
    let origin = Vec2 { x: 1.0, y: 2.0 }
    let bonus = origin.norm2()
    let buf: list[float] = [bonus; n]
    if head != none {
        buf[0] += head.add_delta(1.0)
    }
    if Mode.Safe > Mode.Fast {
        buf[0] += 1.0
    }
    return buf
}

let out = accumulate(2, none)
";

        let open_msgs = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": uri,
                        "languageId": "talqor",
                        "version": 1,
                        "text": source,
                    }
                }
            }),
        );
        assert_eq!(
            open_msgs[0]["params"]["diagnostics"]
                .as_array()
                .unwrap()
                .len(),
            0
        );

        // 1. textDocument/documentSymbol
        let sym_resp = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 10,
                "method": "textDocument/documentSymbol",
                "params": { "textDocument": { "uri": uri } },
            }),
        );
        let doc_symbols = sym_resp[0]["result"].as_array().unwrap();
        let top_names: Vec<&str> = doc_symbols
            .iter()
            .map(|s| s["name"].as_str().unwrap())
            .collect();
        assert_eq!(top_names, vec!["Mode", "Vec2", "Node", "accumulate", "out"]);
        assert_eq!(doc_symbols[0]["detail"], "enum Mode");
        assert_eq!(doc_symbols[0]["kind"], 10);
        assert_eq!(doc_symbols[0]["children"].as_array().unwrap().len(), 2);
        assert_eq!(doc_symbols[1]["detail"], "struct Vec2");
        assert_eq!(doc_symbols[1]["kind"], 23);
        assert_eq!(doc_symbols[1]["children"].as_array().unwrap().len(), 3);
        assert_eq!(doc_symbols[2]["detail"], "class Node");
        assert_eq!(doc_symbols[2]["kind"], 5);
        assert_eq!(doc_symbols[2]["children"].as_array().unwrap().len(), 4);

        // 2. textDocument/hover on class, struct, enum variant, method, and fn
        let hover_node = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 11,
                "method": "textDocument/hover",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": position_of_nth(source, "Node?", 0),
                },
            }),
        );
        assert!(hover_node[0]["result"]["contents"]["value"]
            .as_str()
            .unwrap()
            .contains("class Node"));

        let hover_variant = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 12,
                "method": "textDocument/hover",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": position_of_nth(source, "Safe", 1),
                },
            }),
        );
        assert!(hover_variant[0]["result"]["contents"]["value"]
            .as_str()
            .unwrap()
            .contains("Safe = 2"));

        let hover_method = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 13,
                "method": "textDocument/hover",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": position_of_nth(source, "add_delta", 1),
                },
            }),
        );
        assert!(hover_method[0]["result"]["contents"]["value"]
            .as_str()
            .unwrap()
            .contains("add_delta(delta: float) -> float"));

        // 3. textDocument/definition on struct usage, enum variant, and member field
        let def_vec = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 14,
                "method": "textDocument/definition",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": position_of_nth(source, "Vec2", 1),
                },
            }),
        );
        let vec_decl_pos = position_of_nth(source, "Vec2", 0);
        assert_eq!(def_vec[0]["result"]["uri"], uri);
        assert_eq!(def_vec[0]["result"]["range"]["start"], vec_decl_pos);

        let def_on_self_kw = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 15,
                "method": "textDocument/definition",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": position_of_nth(source, "self.value +=", 0),
                },
            }),
        );
        assert!(def_on_self_kw[0]["result"].is_null());

        let self_val_offset = source.find("self.value += delta").unwrap() + "self.".len();
        let (sv_line, sv_col) = offset_to_lsp_position(source, self_val_offset as u32);
        let def_self_value = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 16,
                "method": "textDocument/definition",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": sv_line, "character": sv_col },
                },
            }),
        );
        let value_decl_pos = position_of_nth(source, "value: float = 0.0", 0);
        assert_eq!(
            def_self_value[0]["result"]["range"]["start"],
            value_decl_pos
        );

        // 4. textDocument/completion (enum dot, self dot, struct var dot, and top-level)
        let enum_dot_offset = source.find("Mode.Safe").unwrap() + "Mode.".len();
        let (ed_line, ed_col) = offset_to_lsp_position(source, enum_dot_offset as u32);
        let enum_comp = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 17,
                "method": "textDocument/completion",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": ed_line, "character": ed_col },
                },
            }),
        );
        let enum_labels: Vec<&str> = enum_comp[0]["result"]["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item["label"].as_str().unwrap())
            .collect();
        assert_eq!(enum_labels, vec!["Fast", "Safe"]);

        let self_comp = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 21,
                "method": "textDocument/completion",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": sv_line, "character": sv_col },
                },
            }),
        );
        let self_labels: Vec<&str> = self_comp[0]["result"]["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item["label"].as_str().unwrap())
            .collect();
        assert_eq!(self_labels, vec!["value", "next", "_init", "add_delta"]);

        let origin_dot_offset = source.find("origin.norm2").unwrap() + "origin.".len();
        let (od_line, od_col) = offset_to_lsp_position(source, origin_dot_offset as u32);
        let struct_comp = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 18,
                "method": "textDocument/completion",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": od_line, "character": od_col },
                },
            }),
        );
        let struct_labels: Vec<&str> = struct_comp[0]["result"]["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item["label"].as_str().unwrap())
            .collect();
        assert_eq!(struct_labels, vec!["x", "y", "norm2"]);

        let general_comp = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 19,
                "method": "textDocument/completion",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 0, "character": 0 },
                },
            }),
        );
        let general_labels: BTreeSet<&str> = general_comp[0]["result"]["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item["label"].as_str().unwrap())
            .collect();
        for expected in [
            "Mode",
            "Fast",
            "Safe",
            "Vec2",
            "norm2",
            "Node",
            "add_delta",
            "accumulate",
            "fn",
            "struct",
            "enum",
            "match",
            "list",
            "i32",
            "f32",
        ] {
            assert!(
                general_labels.contains(expected),
                "expected '{}' in general completion items",
                expected
            );
        }

        // 5. textDocument/rename (skips comment & string literal occurrences)
        let rename_resp = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 20,
                "method": "textDocument/rename",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": position_of_nth(source, "accumulate(", 0),
                    "newName": "collect_totals",
                },
            }),
        );
        let edits = rename_resp[0]["result"]["changes"][uri]
            .as_array()
            .expect("rename edits for document uri");
        assert_eq!(
            edits.len(),
            2,
            "rename must update declaration + call site without touching comments or strings"
        );
        assert_eq!(edits[0]["newText"], "collect_totals");
        assert_eq!(edits[1]["newText"], "collect_totals");
    }

    #[test]
    fn export_const_document_symbol_hover_definition_completion_and_rename() {
        let mut state = ServerState::default();
        let uri = "file:///workspace/constants.tq";
        let source = "\
// ORIGIN and PI in comments must not be renamed
struct Vec2 {
    x: float = 0.0
    y: float = 0.0

    fn norm2() -> float {
        return self.x * self.x + self.y * self.y
    }
}

export const PI: float = 3.14
export const ORIGIN = Vec2 { x: 1.0, y: 2.0 }

fn circle_metric(r: float) -> float {
    let tag = \"ORIGIN\"
    return PI * r * r + ORIGIN.norm2() + ORIGIN.x
}
";

        let open_msgs = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": uri,
                        "languageId": "talqor",
                        "version": 1,
                        "text": source,
                    }
                }
            }),
        );
        assert_eq!(
            open_msgs[0]["params"]["diagnostics"]
                .as_array()
                .unwrap()
                .len(),
            0
        );

        // 1. textDocument/documentSymbol
        let sym_resp = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 30,
                "method": "textDocument/documentSymbol",
                "params": { "textDocument": { "uri": uri } },
            }),
        );
        let doc_symbols = sym_resp[0]["result"].as_array().unwrap();
        let top_names: Vec<&str> = doc_symbols
            .iter()
            .map(|s| s["name"].as_str().unwrap())
            .collect();
        assert_eq!(top_names, vec!["Vec2", "PI", "ORIGIN", "circle_metric"]);

        let pi_doc = &doc_symbols[1];
        assert_eq!(pi_doc["kind"], 13);
        assert!(pi_doc["detail"]
            .as_str()
            .unwrap()
            .starts_with("export const "));
        assert!(pi_doc["detail"]
            .as_str()
            .unwrap()
            .contains("PI: float = 3.14"));
        assert_eq!(
            pi_doc["range"]["start"],
            position_of_nth(source, "export const PI", 0)
        );
        assert_eq!(
            pi_doc["selectionRange"]["start"],
            position_of_nth(source, "PI: float", 0)
        );

        let origin_doc = &doc_symbols[2];
        assert_eq!(origin_doc["kind"], 13);
        assert!(origin_doc["detail"]
            .as_str()
            .unwrap()
            .starts_with("export const "));
        assert!(origin_doc["detail"].as_str().unwrap().contains("ORIGIN"));
        assert_eq!(
            origin_doc["range"]["start"],
            position_of_nth(source, "export const ORIGIN", 0)
        );
        assert_eq!(
            origin_doc["selectionRange"]["start"],
            position_of_nth(source, "ORIGIN = Vec2", 0)
        );

        // 2. textDocument/hover on exported constants at use sites
        let hover_pi = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 31,
                "method": "textDocument/hover",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": position_of_nth(source, "PI * r", 0),
                },
            }),
        );
        let hover_pi_text = hover_pi[0]["result"]["contents"]["value"]
            .as_str()
            .unwrap();
        assert!(hover_pi_text.contains("export const "));
        assert!(hover_pi_text.contains("PI: float = 3.14"));

        let hover_origin = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 32,
                "method": "textDocument/hover",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": position_of_nth(source, "ORIGIN.norm2()", 0),
                },
            }),
        );
        let hover_origin_text = hover_origin[0]["result"]["contents"]["value"]
            .as_str()
            .unwrap();
        assert!(hover_origin_text.contains("export const "));
        assert!(hover_origin_text.contains("ORIGIN"));

        // 3. textDocument/definition on exported constants at use sites
        let def_pi = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 33,
                "method": "textDocument/definition",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": position_of_nth(source, "PI * r", 0),
                },
            }),
        );
        assert_eq!(def_pi[0]["result"]["uri"], uri);
        assert_eq!(
            def_pi[0]["result"]["range"]["start"],
            position_of_nth(source, "PI: float", 0)
        );

        let def_origin = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 34,
                "method": "textDocument/definition",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": position_of_nth(source, "ORIGIN.x", 0),
                },
            }),
        );
        assert_eq!(def_origin[0]["result"]["uri"], uri);
        assert_eq!(
            def_origin[0]["result"]["range"]["start"],
            position_of_nth(source, "ORIGIN = Vec2", 0)
        );

        // 4. textDocument/completion on nominal dot receiver `ORIGIN.`
        let origin_dot_offset = source.find("ORIGIN.norm2()").unwrap() + "ORIGIN.".len();
        let (od_line, od_col) = offset_to_lsp_position(source, origin_dot_offset as u32);
        let origin_comp = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 35,
                "method": "textDocument/completion",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": od_line, "character": od_col },
                },
            }),
        );
        let origin_member_labels: Vec<&str> = origin_comp[0]["result"]["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item["label"].as_str().unwrap())
            .collect();
        assert_eq!(origin_member_labels, vec!["x", "y", "norm2"]);

        // 5. textDocument/rename on `export const` declarations and use sites
        let rename_origin = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 36,
                "method": "textDocument/rename",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": position_of_nth(source, "ORIGIN = Vec2", 0),
                    "newName": "UNIT_VEC",
                },
            }),
        );
        let origin_edits = rename_origin[0]["result"]["changes"][uri]
            .as_array()
            .expect("rename edits for ORIGIN");
        assert_eq!(
            origin_edits.len(),
            3,
            "rename must update export const declaration + both code references while skipping comments and strings"
        );
        assert_eq!(
            origin_edits[0]["range"]["start"],
            position_of_nth(source, "ORIGIN = Vec2", 0)
        );
        assert_eq!(
            origin_edits[1]["range"]["start"],
            position_of_nth(source, "ORIGIN.norm2()", 0)
        );
        assert_eq!(
            origin_edits[2]["range"]["start"],
            position_of_nth(source, "ORIGIN.x", 0)
        );
        for edit in origin_edits {
            assert_eq!(edit["newText"], "UNIT_VEC");
        }
    }

    #[test]
    fn weak_fields_and_let_weak_bindings_hover_symbol_and_completion() {
        let mut state = ServerState::default();
        let uri = "file:///workspace/weak_tree.tq";
        let source = "\
class TreeNode {
    id: int = 0
    weak parent: TreeNode? = none

    fn _init(id: int) {
        self.id = id
    }
}

fn inspect_parent(curr: TreeNode, root: TreeNode) -> int {
    curr.parent = root
    let weak prev: TreeNode? = curr
    let upgraded: TreeNode? = prev
    if upgraded != none {
        return curr.id
    }
    return 0
}
";

        let open_msgs = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": uri,
                        "languageId": "talqor",
                        "version": 1,
                        "text": source,
                    }
                }
            }),
        );
        assert_eq!(
            open_msgs[0]["params"]["diagnostics"]
                .as_array()
                .unwrap()
                .len(),
            0,
            "expected zero diagnostics on valid weak program: {:?}",
            open_msgs[0]["params"]["diagnostics"]
        );

        // 1. textDocument/documentSymbol includes `weak` in field detail
        let sym_resp = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 40,
                "method": "textDocument/documentSymbol",
                "params": { "textDocument": { "uri": uri } },
            }),
        );
        let doc_symbols = sym_resp[0]["result"].as_array().unwrap();
        let tree_children = doc_symbols[0]["children"].as_array().unwrap();
        let parent_sym = tree_children
            .iter()
            .find(|c| c["name"] == "parent")
            .expect("expected parent field symbol");
        assert_eq!(parent_sym["kind"], 8);
        assert_eq!(parent_sym["detail"], "weak parent: TreeNode? = none");

        // 2. textDocument/hover on `curr.parent` and on `let weak prev` / `prev` use site
        let parent_use_offset = source.find("curr.parent").unwrap() + "curr.".len();
        let (pu_line, pu_col) = offset_to_lsp_position(source, parent_use_offset as u32);
        let hover_parent = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 41,
                "method": "textDocument/hover",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": pu_line, "character": pu_col },
                },
            }),
        );
        assert!(hover_parent[0]["result"]["contents"]["value"]
            .as_str()
            .unwrap()
            .contains("weak parent: TreeNode? = none"));

        let hover_prev_use = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 42,
                "method": "textDocument/hover",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": position_of_nth(source, "prev\n", 0),
                },
            }),
        );
        assert!(hover_prev_use[0]["result"]["contents"]["value"]
            .as_str()
            .unwrap()
            .contains("let weak prev: TreeNode? = curr"));

        // 3. textDocument/completion on `curr.` shows `weak parent: TreeNode? = none`,
        //    and in-function completion offers `prev` (`let weak ...`) + `"weak"` keyword
        let curr_dot_offset = source.find("curr.parent").unwrap() + "curr.".len();
        let (cd_line, cd_col) = offset_to_lsp_position(source, curr_dot_offset as u32);
        let dot_comp = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 43,
                "method": "textDocument/completion",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": cd_line, "character": cd_col },
                },
            }),
        );
        let dot_items = dot_comp[0]["result"]["items"].as_array().unwrap();
        let parent_comp = dot_items
            .iter()
            .find(|item| item["label"] == "parent")
            .expect("expected parent in dot completion");
        assert_eq!(parent_comp["detail"], "weak parent: TreeNode? = none");

        let body_comp = send_and_decode(
            &mut state,
            json!({
                "jsonrpc": "2.0",
                "id": 44,
                "method": "textDocument/completion",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": position_of_nth(source, "return 0", 0),
                },
            }),
        );
        let body_items = body_comp[0]["result"]["items"].as_array().unwrap();
        let prev_comp = body_items
            .iter()
            .find(|item| item["label"] == "prev")
            .expect("expected local weak binding `prev` in body completion");
        assert_eq!(prev_comp["detail"], "let weak prev: TreeNode? = curr");
        assert!(
            body_items
                .iter()
                .any(|item| item["label"] == "weak" && item["kind"] == 14),
            "expected 'weak' keyword in completion items"
        );
    }
}
