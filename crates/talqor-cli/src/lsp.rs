use std::collections::HashMap;
use std::io::{self, BufRead, Read, Write};
use std::process;

use serde_json::{json, Map, Value};
use talqor::common::{Diagnostic, Severity, Span};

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
        let Some((name, _span)) = tooling::find_identifier_at(source, offset) else {
            return Ok(Value::Null);
        };

        let symbols = symbols::flatten_symbols(&collect_symbols(source));
        if let Some(symbol) = symbols.iter().find(|symbol| symbol.name == name) {
            return Ok(location_json(uri, source, symbol.selection_span));
        }

        Ok(Value::Null)
    }

    fn hover_result(&self, params: &Value) -> Result<Value, String> {
        let (_uri, source) = self.document_source(params)?;
        let position = params.get("position").ok_or("hover missing position")?;
        let offset = position_to_offset(source, position)?;
        let Some((name, span)) = tooling::find_identifier_at(source, offset) else {
            return Ok(Value::Null);
        };

        let symbols = symbols::flatten_symbols(&collect_symbols(source));
        if let Some(symbol) = symbols.iter().find(|symbol| symbol.name == name) {
            return Ok(json!({
                "contents": {
                    "kind": "markdown",
                    "value": format!("```talqor\n{}\n```", symbol.detail),
                },
                "range": range_json(source, span),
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
        let prefix = tooling::find_identifier_prefix(source, offset);
        let symbols = symbols::flatten_symbols(&collect_symbols(source));

        let mut seen = std::collections::BTreeSet::new();
        let mut items = Vec::new();

        for keyword in KEYWORDS {
            if prefix.is_empty() || keyword.starts_with(&prefix) {
                items.push(json!({
                    "label": keyword,
                    "kind": 14,
                }));
                seen.insert(keyword.to_string());
            }
        }

        for symbol in symbols {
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
        let Some((name, _span)) = tooling::find_identifier_at(source, offset) else {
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
        let Some((name, _span)) = tooling::find_identifier_at(source, offset) else {
            return Ok(Value::Null);
        };
        let new_name = params
            .get("newName")
            .and_then(Value::as_str)
            .ok_or("rename missing newName")?;

        let edits = find_identifier_occurrences(source, &name)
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

fn collect_symbols(source: &str) -> Vec<SymbolNode> {
    let (program, _diag) = talqor::parser::parse(source);
    symbols::collect_document_symbols(&program)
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
    Ok(tooling::line_col_to_offset(source, line, character))
}

fn range_json(source: &str, span: Span) -> Value {
    let ((start_line, start_col), (end_line, end_col)) = tooling::span_to_line_col(source, span);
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

fn find_identifier_occurrences(source: &str, name: &str) -> Vec<Span> {
    let bytes = source.as_bytes();
    let needle = name.as_bytes();
    let mut spans = Vec::new();
    if needle.is_empty() || bytes.len() < needle.len() {
        return spans;
    }

    let mut index = 0usize;
    while index + needle.len() <= bytes.len() {
        if &bytes[index..index + needle.len()] == needle
            && (index == 0 || !is_ident_byte(bytes[index - 1]))
            && (index + needle.len() == bytes.len() || !is_ident_byte(bytes[index + needle.len()]))
        {
            spans.push(Span::new(index as u32, (index + needle.len()) as u32));
            index += needle.len();
        } else {
            index += 1;
        }
    }
    spans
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
    "int",
    "i64",
    "float",
    "f64",
    "bool",
    "str",
    "string",
    "list",
    "dict",
    "tuple",
    "vec",
    "vector",
    "tensor",
    "self",
];
