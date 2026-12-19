//! Recursive-descent parser with a Pratt expression core.
//!
//! Grammar source of truth: docs/spec/grammar.md

use crate::ast::*;
use crate::common::{DiagnosticBag, Pos, Span};
use crate::lexer::{Token, TokenKind};

// Re-export a convenience entry point.
pub fn parse(source: &str) -> (Program, DiagnosticBag) {
    let lexer = crate::lexer::Lexer::new(source);
    let (tokens, mut diag) = lexer.tokenize();
    let mut parser = Parser::new(source, tokens, &mut diag);
    let program = parser.parse_program();
    (program, diag)
}

// ---------------------------------------------------------------------------
// Parser
// ---------------------------------------------------------------------------

enum ParsedMember {
    Field(FieldDecl),
    Method(FunctionDecl),
}

pub struct Parser<'src, 'd> {
    source: &'src str,
    tokens: Vec<Token>,
    pos: usize,
    diag: &'d mut DiagnosticBag,
    paren_depth: u32,
    allow_struct_literal: bool,
    in_match_arm: bool,
}

impl<'src, 'd> Parser<'src, 'd> {
    pub fn new(source: &'src str, tokens: Vec<Token>, diag: &'d mut DiagnosticBag) -> Self {
        Self {
            source,
            tokens,
            pos: 0,
            diag,
            paren_depth: 0,
            allow_struct_literal: true,
            in_match_arm: false,
        }
    }

    // -- cursor helpers --

    fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().unwrap())
    }

    fn peek_kind(&self) -> TokenKind {
        self.peek().kind
    }

    fn peek_nth_kind(&self, n: usize) -> TokenKind {
        self.tokens
            .get(self.pos + n)
            .unwrap_or_else(|| self.tokens.last().unwrap())
            .kind
    }

    fn had_newline_before_peek(&self) -> bool {
        if self.pos == 0 {
            return false;
        }
        self.had_newline_between(self.pos - 1, self.pos)
    }

    fn had_newline_between(&self, idx_a: usize, idx_b: usize) -> bool {
        let Some(tok_a) = self.tokens.get(idx_a) else {
            return false;
        };
        let Some(tok_b) = self.tokens.get(idx_b) else {
            return false;
        };
        let prev_end = tok_a.span.end as usize;
        let next_start = tok_b.span.start as usize;
        if prev_end < next_start && next_start <= self.source.len() {
            self.source.as_bytes()[prev_end..next_start].contains(&b'\n')
        } else {
            false
        }
    }

    fn with_parens<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let prev_paren = self.paren_depth;
        let prev_struct = self.allow_struct_literal;
        self.paren_depth += 1;
        self.allow_struct_literal = true;
        let out = f(self);
        self.paren_depth = prev_paren;
        self.allow_struct_literal = prev_struct;
        out
    }

    fn with_braces<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let prev_paren = self.paren_depth;
        let prev_struct = self.allow_struct_literal;
        let prev_match_arm = self.in_match_arm;
        self.paren_depth = 0;
        self.allow_struct_literal = true;
        self.in_match_arm = false;
        let out = f(self);
        self.paren_depth = prev_paren;
        self.allow_struct_literal = prev_struct;
        self.in_match_arm = prev_match_arm;
        out
    }

    fn parse_header_expr(&mut self) -> Expr {
        let prev = self.allow_struct_literal;
        self.allow_struct_literal = false;
        let expr = self.parse_expr();
        self.allow_struct_literal = prev;
        expr
    }

    fn expect_stmt_end(&mut self) {
        if self.eat(TokenKind::Semicolon).is_some() {
            return;
        }
        if self.in_match_arm && self.at(TokenKind::Comma) {
            return;
        }
        if self.at(TokenKind::RBrace)
            || self.at(TokenKind::Eof)
            || self.had_newline_before_peek()
        {
            return;
        }
        let tok = self.peek().clone();
        self.diag.error(
            tok.span,
            format!(
                "expected ';' or newline after statement, found {:?}",
                tok.kind
            ),
        );
    }

    fn expect_field_end(&mut self) {
        if self.eat(TokenKind::Semicolon).is_some() || self.eat(TokenKind::Comma).is_some() {
            return;
        }
        if self.at(TokenKind::RBrace)
            || self.at(TokenKind::Eof)
            || self.had_newline_before_peek()
        {
            return;
        }
        let tok = self.peek().clone();
        self.diag.error(
            tok.span,
            format!(
                "expected ';', ',', or newline after field declaration, found {:?}",
                tok.kind
            ),
        );
    }

    fn at(&self, kind: TokenKind) -> bool {
        self.peek_kind() == kind
    }

    #[allow(dead_code)]
    fn at_any(&self, kinds: &[TokenKind]) -> bool {
        kinds.contains(&self.peek_kind())
    }

    fn advance(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn expect(&mut self, kind: TokenKind) -> Token {
        if self.at(kind) {
            self.advance()
        } else {
            let tok = self.peek().clone();
            self.diag.error(
                tok.span,
                format!("expected {:?}, found {:?}", kind, tok.kind),
            );
            // Return a synthetic token to allow recovery
            Token {
                kind,
                span: tok.span,
                text: String::new(),
            }
        }
    }

    fn eat(&mut self, kind: TokenKind) -> Option<Token> {
        if self.at(kind) {
            Some(self.advance())
        } else {
            None
        }
    }

    fn span_from(&self, start: Pos) -> Span {
        let end = if self.pos > 0 {
            self.tokens[self.pos - 1].span.end
        } else {
            start
        };
        Span::new(start, end)
    }

    fn current_pos(&self) -> Pos {
        self.peek().span.start
    }

    // -----------------------------------------------------------------------
    // Program
    // -----------------------------------------------------------------------

    pub fn parse_program(&mut self) -> Program {
        let start = self.current_pos();
        let mut decls = Vec::new();
        while !self.at(TokenKind::Eof) {
            if self.eat(TokenKind::Semicolon).is_some() {
                continue;
            }
            match self.parse_top_level_decl() {
                Some(d) => decls.push(d),
                None => {
                    // Skip the offending token for recovery.
                    let tok = self.advance();
                    self.diag
                        .error(tok.span, format!("unexpected token: {:?}", tok.kind));
                }
            }
        }
        let span = self.span_from(start);
        Program { decls, span }
    }

    fn parse_top_level_decl(&mut self) -> Option<TopLevelDecl> {
        // Collect leading annotations
        let annotations = self.parse_annotations();

        match self.peek_kind() {
            TokenKind::KwImport | TokenKind::KwFrom => {
                Some(TopLevelDecl::Import(self.parse_import()))
            }
            TokenKind::KwExport => match self.peek_nth_kind(1) {
                TokenKind::KwWeak => {
                    let export_tok = self.advance(); // export
                    let kw_span = Span::new(export_tok.span.start, self.peek().span.end);
                    self.diag.error(kw_span, "cannot export a weak binding");
                    Some(TopLevelDecl::VarDecl(
                        self.parse_var_decl_from(export_tok.span.start, false),
                    ))
                }
                TokenKind::KwConst
                | TokenKind::KwLet
                | TokenKind::KwGlobal
                | TokenKind::KwLocal
                    if self.peek_nth_kind(2) == TokenKind::KwWeak =>
                {
                    let export_tok = self.advance(); // export
                    let weak_end = self
                        .tokens
                        .get(self.pos + 1)
                        .map(|t| t.span.end)
                        .unwrap_or_else(|| self.peek().span.end);
                    let kw_span = Span::new(export_tok.span.start, weak_end);
                    self.diag.error(kw_span, "cannot export a weak binding");
                    Some(TopLevelDecl::VarDecl(
                        self.parse_var_decl_from(export_tok.span.start, false),
                    ))
                }
                TokenKind::KwConst => {
                    let export_tok = self.advance(); // export
                    Some(TopLevelDecl::VarDecl(
                        self.parse_var_decl_from(export_tok.span.start, true),
                    ))
                }
                TokenKind::KwLet | TokenKind::KwGlobal | TokenKind::KwLocal => {
                    let export_tok = self.advance(); // export
                    let kw_span = Span::new(export_tok.span.start, self.peek().span.end);
                    self.diag.error(
                        kw_span,
                        "only 'const' variable declarations may be exported inline; use 'export const ...'",
                    );
                    Some(TopLevelDecl::VarDecl(
                        self.parse_var_decl_from(export_tok.span.start, false),
                    ))
                }
                _ => Some(TopLevelDecl::Export(self.parse_export())),
            },
            TokenKind::KwLet
            | TokenKind::KwConst
            | TokenKind::KwGlobal
            | TokenKind::KwLocal
            | TokenKind::KwWeak => Some(TopLevelDecl::VarDecl(self.parse_var_decl())),
            TokenKind::KwDef => self.parse_def_decl(annotations),
            TokenKind::KwFn => {
                let start = self.current_pos();
                Some(TopLevelDecl::Function(self.parse_function_decl(
                    annotations,
                    false,
                    start,
                )))
            }
            TokenKind::KwAsync => self.parse_async_decl(annotations),
            TokenKind::KwClass => {
                let start = self.current_pos();
                Some(TopLevelDecl::Class(
                    self.parse_class_decl(annotations, start),
                ))
            }
            TokenKind::KwStruct => {
                let start = self.current_pos();
                Some(TopLevelDecl::Structure(
                    self.parse_structure_decl(annotations, start),
                ))
            }
            TokenKind::KwEnum => {
                let start = self.current_pos();
                Some(TopLevelDecl::Enum(self.parse_enum_decl(annotations, start)))
            }
            TokenKind::KwIter => {
                let start = self.current_pos();
                Some(TopLevelDecl::Iterator(
                    self.parse_iterator_decl(annotations, start),
                ))
            }
            TokenKind::KwExtern => {
                if !annotations.is_empty() {
                    self.diag.error(
                        annotations[0].span,
                        "annotations are not allowed on extern declarations",
                    );
                }
                Some(TopLevelDecl::Extern(self.parse_extern_decl()))
            }
            // Fall through to statement parsing for script-style top-level code:
            // e.g. print("hello"); if (...) { ... }; x = 1;
            _ => {
                if !annotations.is_empty() {
                    // Annotations were consumed but no declaration followed
                    self.diag.error(
                        annotations[0].span,
                        "annotation not followed by a declaration",
                    );
                }
                self.parse_stmt().map(TopLevelDecl::Stmt)
            }
        }
    }

    // -----------------------------------------------------------------------
    // Annotations
    // -----------------------------------------------------------------------

    fn parse_annotations(&mut self) -> Vec<Annotation> {
        let mut anns = Vec::new();
        while self.at(TokenKind::At) {
            let start = self.current_pos();
            self.advance(); // @
            let name_tok = self.expect(TokenKind::Identifier);
            let span = self.span_from(start);
            anns.push(Annotation {
                name: Spanned::new(name_tok.text, name_tok.span),
                span,
            });
        }
        anns
    }

    // -----------------------------------------------------------------------
    // Imports
    // -----------------------------------------------------------------------

    fn parse_import(&mut self) -> ImportDecl {
        let start = self.current_pos();

        if self.at(TokenKind::KwFrom) {
            // from <path> [strict|loose] import <items> [as <alias>] ;
            self.advance(); // from
            let module_path = self.parse_module_path();
            let mode = self.parse_import_mode();
            self.expect(TokenKind::KwImport);
            let items = self.parse_import_items();
            let alias = if self.eat(TokenKind::KwAs).is_some() {
                let tok = self.expect(TokenKind::Identifier);
                Some(Spanned::new(tok.text, tok.span))
            } else {
                None
            };
            self.expect_stmt_end();
            let span = self.span_from(start);
            ImportDecl {
                module_path,
                mode,
                items,
                alias,
                span,
            }
        } else {
            // import <path> [as <alias>] ;
            self.advance(); // import
            let module_path = self.parse_module_path();
            let alias = if self.eat(TokenKind::KwAs).is_some() {
                let tok = self.expect(TokenKind::Identifier);
                Some(Spanned::new(tok.text, tok.span))
            } else {
                None
            };
            self.expect_stmt_end();
            let span = self.span_from(start);
            ImportDecl {
                module_path,
                mode: None,
                items: ImportItems::Module,
                alias,
                span,
            }
        }
    }

    fn parse_module_path(&mut self) -> Vec<Spanned<String>> {
        let mut segments = Vec::new();
        let tok = self.expect(TokenKind::Identifier);
        segments.push(Spanned::new(tok.text, tok.span));
        while self.eat(TokenKind::Dot).is_some() {
            let tok = self.expect(TokenKind::Identifier);
            segments.push(Spanned::new(tok.text, tok.span));
        }
        segments
    }

    fn parse_import_mode(&mut self) -> Option<ImportMode> {
        if self.eat(TokenKind::KwStrict).is_some() {
            Some(ImportMode::Strict)
        } else if self.eat(TokenKind::KwLoose).is_some() {
            Some(ImportMode::Loose)
        } else {
            None
        }
    }

    fn parse_import_items(&mut self) -> ImportItems {
        if self.at(TokenKind::Star) {
            self.advance();
            return ImportItems::Wildcard;
        }
        let mut names = Vec::new();
        let tok = self.expect(TokenKind::Identifier);
        names.push(Spanned::new(tok.text, tok.span));
        while self.eat(TokenKind::Comma).is_some() {
            if self.at(TokenKind::Semicolon)
                || self.at(TokenKind::KwAs)
                || self.at(TokenKind::Eof)
            {
                break;
            }
            let tok = self.expect(TokenKind::Identifier);
            names.push(Spanned::new(tok.text, tok.span));
        }
        ImportItems::Names(names)
    }

    // -----------------------------------------------------------------------
    // Exports
    // -----------------------------------------------------------------------

    fn parse_export(&mut self) -> ExportDecl {
        let start = self.current_pos();
        self.advance(); // export
        let mut names = Vec::new();
        let tok = self.expect(TokenKind::Identifier);
        names.push(Spanned::new(tok.text, tok.span));
        while self.eat(TokenKind::Comma).is_some() {
            let tok = self.expect(TokenKind::Identifier);
            names.push(Spanned::new(tok.text, tok.span));
        }
        self.expect_stmt_end();
        let span = self.span_from(start);
        ExportDecl { names, span }
    }

    // -----------------------------------------------------------------------
    // def <func|class|structure|iter>
    // -----------------------------------------------------------------------

    fn parse_def_decl(&mut self, annotations: Vec<Annotation>) -> Option<TopLevelDecl> {
        let start = self.current_pos();
        self.advance(); // def

        match self.peek_kind() {
            TokenKind::KwFunc => Some(TopLevelDecl::Function(
                self.parse_function_decl(annotations, false, start),
            )),
            TokenKind::KwClass => Some(TopLevelDecl::Class(
                self.parse_class_decl(annotations, start),
            )),
            TokenKind::KwStructure => Some(TopLevelDecl::Structure(
                self.parse_structure_decl(annotations, start),
            )),
            TokenKind::KwIter => Some(TopLevelDecl::Iterator(
                self.parse_iterator_decl(annotations, start),
            )),
            _ => {
                self.diag.error(
                    self.peek().span,
                    "expected 'func', 'class', 'structure', or 'iter' after 'def'",
                );
                None
            }
        }
    }

    fn parse_async_decl(&mut self, annotations: Vec<Annotation>) -> Option<TopLevelDecl> {
        let start = self.current_pos();
        self.advance(); // async
        if self.eat(TokenKind::KwDef).is_some() {
            if self.at(TokenKind::KwFunc) {
                Some(TopLevelDecl::Function(self.parse_function_decl(
                    annotations,
                    true,
                    start,
                )))
            } else {
                self.diag
                    .error(self.peek().span, "expected 'func' after 'async def'");
                None
            }
        } else if self.at(TokenKind::KwFn) {
            Some(TopLevelDecl::Function(self.parse_function_decl(
                annotations,
                true,
                start,
            )))
        } else {
            self.diag.error(
                self.peek().span,
                "expected 'fn' or 'def func' after 'async'",
            );
            None
        }
    }

    // -----------------------------------------------------------------------
    // Function declarations
    // -----------------------------------------------------------------------

    fn parse_function_decl(
        &mut self,
        annotations: Vec<Annotation>,
        is_async: bool,
        start: Pos,
    ) -> FunctionDecl {
        self.advance(); // fn or func
        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);
        self.expect(TokenKind::LParen);
        let params = self.with_parens(|p| p.parse_param_list());
        self.expect(TokenKind::RParen);
        let return_type = if self.eat(TokenKind::Arrow).is_some() {
            Some(self.parse_type_ref())
        } else {
            None
        };
        let body = self.parse_block();
        let span = self.span_from(start);
        FunctionDecl {
            annotations,
            is_async,
            is_override: false,
            name,
            params,
            return_type,
            body,
            span,
        }
    }

    /// Parses `extern "C" [fn | def func] name(params) [-> return_type]`
    fn parse_extern_decl(&mut self) -> ExternDecl {
        let start = self.current_pos();
        self.advance(); // extern

        // ABI string literal — strip surrounding quotes from the raw token text.
        let abi_tok = if self.at(TokenKind::StringLiteral) {
            let tok = self.advance().clone();
            let raw: &str = &tok.text;
            let inner = if raw.len() >= 2 && raw.starts_with('"') && raw.ends_with('"') {
                raw[1..raw.len() - 1].to_string()
            } else {
                raw.to_string()
            };
            Spanned::new(inner, tok.span)
        } else {
            self.diag.error(
                self.peek().span,
                "expected ABI string literal after 'extern' (only \"C\" is supported in v1)",
            );
            Spanned::new("C".to_string(), self.peek().span)
        };

        if abi_tok.node != "C" {
            self.diag.error(
                abi_tok.span,
                format!(
                    "unsupported extern ABI \"{}\"; only \"C\" is supported in v1",
                    abi_tok.node
                ),
            );
        }

        if self.eat(TokenKind::KwDef).is_some() {
            self.expect(TokenKind::KwFunc);
        } else if self.eat(TokenKind::KwFn).is_some() {
            // canonical short extern function declaration
        } else {
            self.diag.error(
                self.peek().span,
                "expected 'fn' or 'def func' in extern declaration",
            );
        }

        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);

        self.expect(TokenKind::LParen);
        let params = self.with_parens(|p| p.parse_param_list());
        self.expect(TokenKind::RParen);

        // v1 restriction: no default values, no variadic params on extern
        for p in &params {
            if p.is_variadic {
                self.diag.error(
                    p.span,
                    "variadic parameters are not allowed in extern declarations (v1)",
                );
            }
            if p.default.is_some() {
                self.diag.error(
                    p.span,
                    "default values are not allowed in extern declarations (v1)",
                );
            }
        }

        let return_type = if self.eat(TokenKind::Arrow).is_some() {
            Some(self.parse_type_ref())
        } else {
            None
        };

        self.expect_stmt_end();

        let span = self.span_from(start);
        ExternDecl {
            abi: abi_tok,
            name,
            params,
            return_type,
            span,
        }
    }

    fn parse_iterator_decl(&mut self, annotations: Vec<Annotation>, start: Pos) -> IteratorDecl {
        self.advance(); // iter
        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);
        self.expect(TokenKind::LParen);
        let params = self.with_parens(|p| p.parse_param_list());
        self.expect(TokenKind::RParen);
        let return_type = if self.eat(TokenKind::Arrow).is_some() {
            Some(self.parse_type_ref())
        } else {
            None
        };
        let body = self.parse_block();
        let span = self.span_from(start);
        IteratorDecl {
            annotations,
            name,
            params,
            return_type,
            body,
            span,
        }
    }

    // -----------------------------------------------------------------------
    // Parameters
    // -----------------------------------------------------------------------

    fn parse_param_list(&mut self) -> Vec<Param> {
        let mut params = Vec::new();
        if self.at(TokenKind::RParen) {
            return params;
        }
        params.push(self.parse_param());
        while self.eat(TokenKind::Comma).is_some() {
            if self.at(TokenKind::RParen) {
                break; // trailing comma
            }
            params.push(self.parse_param());
        }
        params
    }

    fn parse_param(&mut self) -> Param {
        let start = self.current_pos();
        let is_variadic = self.eat(TokenKind::DotDotDot).is_some();
        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);
        self.expect(TokenKind::Colon);
        let type_ann = self.parse_type_ref();
        let default = if self.eat(TokenKind::Eq).is_some() {
            Some(self.parse_expr())
        } else {
            None
        };
        let span = self.span_from(start);
        Param {
            is_variadic,
            name,
            type_ann,
            default,
            span,
        }
    }

    // -----------------------------------------------------------------------
    // Type references
    // -----------------------------------------------------------------------

    fn parse_type_ref(&mut self) -> TypeRef {
        let start = self.current_pos();
        if self.at(TokenKind::KwFn) {
            self.advance(); // fn
            self.expect(TokenKind::LParen);
            let mut params = Vec::new();
            self.with_parens(|p| {
                if !p.at(TokenKind::RParen) {
                    params.push(p.parse_type_ref());
                    while p.eat(TokenKind::Comma).is_some() {
                        if p.at(TokenKind::RParen) {
                            break;
                        }
                        params.push(p.parse_type_ref());
                    }
                }
            });
            self.expect(TokenKind::RParen);
            let ret = if self.eat(TokenKind::Arrow).is_some() {
                Some(Box::new(self.parse_type_ref()))
            } else {
                None
            };
            let span = self.span_from(start);
            return TypeRef {
                segments: Vec::new(),
                type_args: Vec::new(),
                fn_sig: Some(Box::new(FnTypeRef { params, ret })),
                nullable: false,
                span,
            };
        }
        if self.at(TokenKind::LParen) && self.starts_paren_fn_type_at(self.pos) {
            self.advance(); // (
            let mut inner = self.with_parens(|p| p.parse_type_ref());
            self.expect(TokenKind::RParen);
            let outer_nullable = self.eat(TokenKind::Question).is_some();
            inner.nullable = inner.nullable || outer_nullable;
            inner.span = self.span_from(start);
            return inner;
        }
        let mut segments = Vec::new();
        let tok = self.expect_type_segment();
        segments.push(Spanned::new(tok.text, tok.span));
        while self.eat(TokenKind::Dot).is_some() {
            let tok = self.expect_type_segment();
            segments.push(Spanned::new(tok.text, tok.span));
        }
        let mut type_args = Vec::new();
        if self.at(TokenKind::LBracket)
            && !(self.paren_depth == 0 && self.had_newline_before_peek())
        {
            self.advance(); // [
            self.with_parens(|p| {
                if !p.at(TokenKind::RBracket) {
                    type_args.push(p.parse_type_ref());
                    while p.eat(TokenKind::Comma).is_some() {
                        if p.at(TokenKind::RBracket) {
                            break;
                        }
                        type_args.push(p.parse_type_ref());
                    }
                } else {
                    p.diag
                        .error(p.peek().span, "expected type argument inside '[...]'");
                }
            });
            self.expect(TokenKind::RBracket);
        }
        let nullable = self.eat(TokenKind::Question).is_some();
        let span = self.span_from(start);
        TypeRef {
            segments,
            type_args,
            fn_sig: None,
            nullable,
            span,
        }
    }

    fn expect_type_segment(&mut self) -> Token {
        if self.at(TokenKind::Identifier)
            || self.at(TokenKind::KwVector)
            || self.at(TokenKind::KwNone)
        {
            self.advance()
        } else {
            self.expect(TokenKind::Identifier)
        }
    }

    // -----------------------------------------------------------------------
    // Class, Structure, and Enum declarations
    // -----------------------------------------------------------------------

    fn parse_type_body_members(&mut self, body_kind: &str) -> Vec<ParsedMember> {
        let mut members = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            if self.eat(TokenKind::Semicolon).is_some() {
                continue;
            }
            if self.at(TokenKind::RBrace) || self.at(TokenKind::Eof) {
                break;
            }
            let mut member_anns = self.parse_annotations();
            if self.at(TokenKind::RBrace) || self.at(TokenKind::Eof) {
                if !member_anns.is_empty() {
                    self.diag.error(
                        member_anns[0].span,
                        format!("annotation not followed by a member in {} body", body_kind),
                    );
                }
                break;
            }

            let mut priv_start: Option<Pos> = None;
            if self.at(TokenKind::Identifier)
                && self.peek().text == "private"
                && !self.had_newline_between(self.pos, self.pos + 1)
                && matches!(
                    self.peek_nth_kind(1),
                    TokenKind::KwWeak
                        | TokenKind::KwLet
                        | TokenKind::KwConst
                        | TokenKind::Identifier
                        | TokenKind::KwFn
                        | TokenKind::KwDef
                        | TokenKind::KwAsync
                )
            {
                let priv_tok = self.advance();
                priv_start = Some(priv_tok.span.start);
                if !member_anns.iter().any(|a| a.name.node == "private") {
                    member_anns.push(Annotation {
                        name: Spanned::new(priv_tok.text, priv_tok.span),
                        span: priv_tok.span,
                    });
                }
            }

            let mut is_override = false;
            let mut override_span: Option<Span> = None;
            if self.at(TokenKind::Identifier)
                && self.peek().text == "override"
                && !self.had_newline_between(self.pos, self.pos + 1)
                && matches!(
                    self.peek_nth_kind(1),
                    TokenKind::KwFn | TokenKind::KwDef | TokenKind::KwAsync
                )
            {
                let ov_tok = self.advance();
                if priv_start.is_none() {
                    priv_start = Some(ov_tok.span.start);
                }
                is_override = true;
                override_span = Some(ov_tok.span);
                if body_kind != "class" {
                    self.diag.error(
                        ov_tok.span,
                        "value 'struct' methods cannot be marked 'override'",
                    );
                }
            }

            if !is_override
                && (self.at(TokenKind::KwLet)
                    || self.at(TokenKind::KwConst)
                    || self.at(TokenKind::KwWeak)
                    || self.at(TokenKind::Identifier))
            {
                let f_start = priv_start.unwrap_or_else(|| self.current_pos());
                members.push(ParsedMember::Field(
                    self.parse_field_decl(member_anns, f_start),
                ));
            } else if self.at(TokenKind::KwFn) {
                let m_start = priv_start.unwrap_or_else(|| self.current_pos());
                let mut method = self.parse_function_decl(member_anns, false, m_start);
                method.is_override = is_override;
                members.push(ParsedMember::Method(method));
            } else if self.at(TokenKind::KwDef) {
                let m_start = priv_start.unwrap_or_else(|| self.current_pos());
                self.advance(); // def
                if self.at(TokenKind::KwFunc) {
                    let mut method = self.parse_function_decl(member_anns, false, m_start);
                    method.is_override = is_override;
                    members.push(ParsedMember::Method(method));
                } else {
                    self.diag.error(
                        self.peek().span,
                        format!("expected 'func' after 'def' in {} body", body_kind),
                    );
                    self.advance();
                }
            } else if self.at(TokenKind::KwAsync) {
                let m_start = priv_start.unwrap_or_else(|| self.current_pos());
                self.advance(); // async
                if self.eat(TokenKind::KwDef).is_some() {
                    if self.at(TokenKind::KwFunc) {
                        let mut method = self.parse_function_decl(member_anns, true, m_start);
                        method.is_override = is_override;
                        members.push(ParsedMember::Method(method));
                    } else {
                        self.diag.error(
                            self.peek().span,
                            format!("expected 'func' after 'async def' in {} body", body_kind),
                        );
                        self.advance();
                    }
                } else if self.at(TokenKind::KwFn) {
                    let mut method = self.parse_function_decl(member_anns, true, m_start);
                    method.is_override = is_override;
                    members.push(ParsedMember::Method(method));
                } else {
                    self.diag.error(
                        self.peek().span,
                        format!(
                            "expected 'fn' or 'def func' after 'async' in {} body",
                            body_kind
                        ),
                    );
                    self.advance();
                }
            } else {
                let _ = override_span;
                let tok = self.advance();
                self.diag
                    .error(tok.span, format!("unexpected token in {} body", body_kind));
            }
        }
        members
    }

    fn parse_class_decl(&mut self, annotations: Vec<Annotation>, start: Pos) -> ClassDecl {
        self.advance(); // class
        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);
        let super_class = if self.eat(TokenKind::Colon).is_some() {
            let base_tok = self.expect(TokenKind::Identifier);
            let base = Spanned::new(base_tok.text, base_tok.span);
            if self.at(TokenKind::Comma) {
                let comma_span = self.peek().span;
                self.diag.error(
                    comma_span,
                    "multiple inheritance is not supported; a class may inherit from at most one base class",
                );
                while self.eat(TokenKind::Comma).is_some() {
                    if self.at(TokenKind::Identifier) {
                        self.advance();
                    } else {
                        break;
                    }
                }
            }
            Some(base)
        } else {
            None
        };
        self.expect(TokenKind::LBrace);
        let parsed = self.with_braces(|p| p.parse_type_body_members("class"));
        let members = parsed
            .into_iter()
            .map(|m| match m {
                ParsedMember::Field(f) => ClassMember::Field(f),
                ParsedMember::Method(f) => ClassMember::Method(f),
            })
            .collect();
        self.expect(TokenKind::RBrace);
        let span = self.span_from(start);
        ClassDecl {
            annotations,
            name,
            super_class,
            members,
            span,
        }
    }

    fn parse_structure_decl(&mut self, annotations: Vec<Annotation>, start: Pos) -> StructureDecl {
        self.advance(); // struct or structure
        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);
        if let Some(colon_tok) = self.eat(TokenKind::Colon) {
            let mut err_end = colon_tok.span.end;
            if self.at(TokenKind::Identifier) {
                err_end = self.advance().span.end;
                while self.eat(TokenKind::Comma).is_some() {
                    if self.at(TokenKind::Identifier) {
                        err_end = self.advance().span.end;
                    } else {
                        break;
                    }
                }
            }
            self.diag.error(
                Span::new(colon_tok.span.start, err_end),
                "value 'struct' types cannot inherit from another type (only reference 'class' supports single inheritance)",
            );
        }
        self.expect(TokenKind::LBrace);
        let parsed = self.with_braces(|p| p.parse_type_body_members("structure"));
        let members = parsed
            .into_iter()
            .map(|m| match m {
                ParsedMember::Field(f) => StructureMember::Field(f),
                ParsedMember::Method(f) => StructureMember::Method(f),
            })
            .collect();
        self.expect(TokenKind::RBrace);
        let span = self.span_from(start);
        StructureDecl {
            annotations,
            name,
            members,
            span,
        }
    }

    fn parse_enum_decl(&mut self, annotations: Vec<Annotation>, start: Pos) -> EnumDecl {
        self.advance(); // enum
        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);
        self.expect(TokenKind::LBrace);
        let variants = self.with_braces(|p| {
            let mut variants = Vec::new();
            while !p.at(TokenKind::RBrace) && !p.at(TokenKind::Eof) {
                if p.eat(TokenKind::Comma).is_some() || p.eat(TokenKind::Semicolon).is_some() {
                    continue;
                }
                if p.at(TokenKind::RBrace) || p.at(TokenKind::Eof) {
                    break;
                }
                if !p.at(TokenKind::Identifier) {
                    let tok = p.advance();
                    p.diag.error(tok.span, "expected enum variant name");
                    continue;
                }

                let v_start = p.current_pos();
                let v_name_tok = p.advance();
                let v_name = Spanned::new(v_name_tok.text, v_name_tok.span);

                let mut fields = Vec::new();
                if p.eat(TokenKind::LParen).is_some() {
                    p.with_parens(|inner| {
                        if !inner.at(TokenKind::RParen) {
                            fields.push(inner.parse_type_ref());
                            while inner.eat(TokenKind::Comma).is_some() {
                                if inner.at(TokenKind::RParen) {
                                    break;
                                }
                                fields.push(inner.parse_type_ref());
                            }
                        }
                    });
                    p.expect(TokenKind::RParen);
                }

                let discriminant = if p.eat(TokenKind::Eq).is_some() {
                    Some(p.parse_expr())
                } else {
                    None
                };

                let v_span = p.span_from(v_start);
                variants.push(EnumVariant {
                    name: v_name,
                    fields,
                    discriminant,
                    span: v_span,
                });

                if p.eat(TokenKind::Comma).is_none()
                    && p.eat(TokenKind::Semicolon).is_none()
                    && !p.at(TokenKind::RBrace)
                    && !p.at(TokenKind::Eof)
                    && !p.had_newline_before_peek()
                {
                    p.diag.error(
                        p.peek().span,
                        "expected ',', ';', or newline after enum variant",
                    );
                }
            }
            variants
        });
        self.expect(TokenKind::RBrace);
        let span = self.span_from(start);
        EnumDecl {
            annotations,
            name,
            variants,
            span,
        }
    }

    // -----------------------------------------------------------------------
    // Field declarations (shared by class / structure)
    // -----------------------------------------------------------------------

    fn parse_field_decl(&mut self, annotations: Vec<Annotation>, start: Pos) -> FieldDecl {
        let (mutable, is_weak) = if self.eat(TokenKind::KwLet).is_some() {
            let is_weak = self.eat(TokenKind::KwWeak).is_some();
            (true, is_weak)
        } else if self.eat(TokenKind::KwConst).is_some() {
            let is_weak = self.eat(TokenKind::KwWeak).is_some();
            (false, is_weak)
        } else if let Some(weak_tok) = self.eat(TokenKind::KwWeak) {
            if matches!(self.peek_kind(), TokenKind::KwLet | TokenKind::KwConst) {
                let kw_tok = self.advance();
                self.diag.error(
                    Span::new(weak_tok.span.start, kw_tok.span.end),
                    "'weak' modifier must appear after 'let' or 'const', not before",
                );
                (kw_tok.kind == TokenKind::KwLet, true)
            } else {
                (true, true)
            }
        } else {
            (true, false)
        };
        while self.at(TokenKind::KwWeak) {
            let dup = self.advance();
            self.diag.error(dup.span, "duplicate 'weak' modifier");
        }
        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);
        let type_ann = if self.eat(TokenKind::Colon).is_some() {
            Some(self.parse_type_ref())
        } else {
            None
        };
        let default = if self.eat(TokenKind::Eq).is_some() {
            Some(self.parse_expr())
        } else {
            None
        };
        if type_ann.is_none() && default.is_none() {
            self.diag.error(
                name.span,
                "field declaration requires a type annotation or default value",
            );
        }
        self.expect_field_end();
        let span = self.span_from(start);
        FieldDecl {
            annotations,
            mutable,
            is_weak,
            name,
            type_ann,
            default,
            span,
        }
    }

    // -----------------------------------------------------------------------
    // Variable declarations
    // -----------------------------------------------------------------------

    fn parse_var_decl(&mut self) -> VarDeclStmt {
        let start = self.current_pos();
        self.parse_var_decl_from(start, false)
    }

    fn parse_var_decl_from(&mut self, start: Pos, is_exported: bool) -> VarDeclStmt {
        let (prefix, is_weak) = match self.peek_kind() {
            TokenKind::KwLet => {
                self.advance();
                let is_weak = self.eat(TokenKind::KwWeak).is_some();
                (VarPrefix::Let, is_weak)
            }
            TokenKind::KwConst => {
                self.advance();
                let is_weak = self.eat(TokenKind::KwWeak).is_some();
                (VarPrefix::Const, is_weak)
            }
            TokenKind::KwWeak => {
                let weak_tok = self.advance();
                match self.peek_kind() {
                    TokenKind::KwLet | TokenKind::KwConst => {
                        let kw_tok = self.advance();
                        self.diag.error(
                            Span::new(weak_tok.span.start, kw_tok.span.end),
                            "'weak' modifier must appear after 'let' or 'const', not before",
                        );
                        let p = if kw_tok.kind == TokenKind::KwConst {
                            VarPrefix::Const
                        } else {
                            VarPrefix::Let
                        };
                        (p, true)
                    }
                    TokenKind::KwGlobal | TokenKind::KwLocal => {
                        let kw_tok = self.advance();
                        self.diag.error(
                            Span::new(weak_tok.span.start, kw_tok.span.end),
                            "weak modifier is only supported on 'let', 'const', or bare 'weak' bindings",
                        );
                        let p = if kw_tok.kind == TokenKind::KwGlobal {
                            VarPrefix::Global
                        } else {
                            VarPrefix::Local
                        };
                        (p, false)
                    }
                    _ => (VarPrefix::Let, true),
                }
            }
            TokenKind::KwGlobal => {
                let kw_tok = self.advance();
                if let Some(weak_tok) = self.eat(TokenKind::KwWeak) {
                    self.diag.error(
                        Span::new(kw_tok.span.start, weak_tok.span.end),
                        "weak modifier is only supported on 'let', 'const', or bare 'weak' bindings",
                    );
                }
                (VarPrefix::Global, false)
            }
            TokenKind::KwLocal => {
                let kw_tok = self.advance();
                if let Some(weak_tok) = self.eat(TokenKind::KwWeak) {
                    self.diag.error(
                        Span::new(kw_tok.span.start, weak_tok.span.end),
                        "weak modifier is only supported on 'let', 'const', or bare 'weak' bindings",
                    );
                }
                (VarPrefix::Local, false)
            }
            _ => {
                self.diag
                    .error(self.peek().span, "expected variable keyword");
                self.advance();
                (VarPrefix::Let, false)
            }
        };
        while self.at(TokenKind::KwWeak) {
            let dup = self.advance();
            self.diag.error(dup.span, "duplicate 'weak' modifier");
        }
        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);
        let type_ann = if self.eat(TokenKind::Colon).is_some() {
            Some(self.parse_type_ref())
        } else {
            None
        };
        let init = if self.eat(TokenKind::Eq).is_some() {
            Some(self.parse_expr())
        } else {
            None
        };
        self.expect_stmt_end();
        let span = self.span_from(start);
        VarDeclStmt {
            is_exported,
            is_weak,
            prefix,
            name,
            type_ann,
            init,
            span,
        }
    }

    // -----------------------------------------------------------------------
    // Blocks and Statements
    // -----------------------------------------------------------------------

    fn parse_block(&mut self) -> Block {
        let start = self.current_pos();
        self.expect(TokenKind::LBrace);
        let stmts = self.with_braces(|p| {
            let mut stmts = Vec::new();
            while !p.at(TokenKind::RBrace) && !p.at(TokenKind::Eof) {
                if p.eat(TokenKind::Semicolon).is_some() {
                    continue;
                }
                if p.at(TokenKind::RBrace) || p.at(TokenKind::Eof) {
                    break;
                }
                match p.parse_stmt() {
                    Some(s) => stmts.push(s),
                    None => {
                        let tok = p.advance();
                        p.diag.error(
                            tok.span,
                            format!("unexpected token in block: {:?}", tok.kind),
                        );
                    }
                }
            }
            stmts
        });
        self.expect(TokenKind::RBrace);
        let span = self.span_from(start);
        Block { stmts, span }
    }

    fn parse_stmt(&mut self) -> Option<Stmt> {
        match self.peek_kind() {
            TokenKind::KwExport => {
                let export_tok = self.advance();
                self.diag.error(
                    export_tok.span,
                    "'export' declarations are only allowed at module top level",
                );
                if matches!(
                    self.peek_kind(),
                    TokenKind::KwLet
                        | TokenKind::KwConst
                        | TokenKind::KwGlobal
                        | TokenKind::KwLocal
                        | TokenKind::KwWeak
                ) {
                    if self.peek_kind() == TokenKind::KwWeak
                        || self.peek_nth_kind(1) == TokenKind::KwWeak
                    {
                        let weak_end = if self.peek_kind() == TokenKind::KwWeak {
                            self.peek().span.end
                        } else {
                            self.tokens
                                .get(self.pos + 1)
                                .map(|t| t.span.end)
                                .unwrap_or_else(|| self.peek().span.end)
                        };
                        self.diag.error(
                            Span::new(export_tok.span.start, weak_end),
                            "cannot export a weak binding",
                        );
                    }
                    Some(Stmt::VarDecl(
                        self.parse_var_decl_from(export_tok.span.start, false),
                    ))
                } else {
                    while self.at(TokenKind::Identifier) {
                        self.advance();
                        if self.eat(TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    self.expect_stmt_end();
                    let span = self.span_from(export_tok.span.start);
                    Some(Stmt::Expr(ExprStmt {
                        expr: Box::new(Spanned::new(ExprKind::NoneLiteral, span)),
                        span,
                    }))
                }
            }
            TokenKind::KwLet
            | TokenKind::KwConst
            | TokenKind::KwGlobal
            | TokenKind::KwLocal
            | TokenKind::KwWeak => Some(Stmt::VarDecl(self.parse_var_decl())),
            TokenKind::KwIf => Some(Stmt::If(self.parse_if_stmt())),
            TokenKind::KwMatch => Some(Stmt::Match(self.parse_match_stmt())),
            TokenKind::KwWhile => Some(Stmt::While(self.parse_while_stmt())),
            TokenKind::KwFor => Some(Stmt::For(self.parse_for_stmt())),
            TokenKind::KwBreak => {
                let tok = self.advance();
                self.expect_stmt_end();
                Some(Stmt::Break(tok.span))
            }
            TokenKind::KwContinue => {
                let tok = self.advance();
                self.expect_stmt_end();
                Some(Stmt::Continue(tok.span))
            }
            TokenKind::KwReturn => Some(Stmt::Return(self.parse_return_stmt())),
            TokenKind::KwTry => Some(Stmt::Try(self.parse_try_stmt())),
            TokenKind::KwRaise => Some(Stmt::Raise(self.parse_raise_stmt())),
            TokenKind::KwGiveup => Some(Stmt::Giveup(self.parse_giveup_stmt())),
            TokenKind::KwYield => Some(Stmt::Yield(self.parse_yield_stmt())),
            TokenKind::LBrace => Some(Stmt::Block(self.parse_block())),
            _ => self.parse_expr_or_assign_stmt(),
        }
    }

    fn parse_if_stmt(&mut self) -> IfStmt {
        let start = self.current_pos();
        self.advance(); // if
        let condition = self.parse_header_expr();
        let body = self.parse_block();

        let mut elif_clauses = Vec::new();
        loop {
            if self.at(TokenKind::KwElif) {
                let elif_start = self.current_pos();
                self.advance(); // elif
                let elif_cond = self.parse_header_expr();
                let elif_body = self.parse_block();
                let elif_span = self.span_from(elif_start);
                elif_clauses.push(ElifClause {
                    condition: elif_cond,
                    body: elif_body,
                    span: elif_span,
                });
            } else if self.at(TokenKind::KwElse) && self.peek_nth_kind(1) == TokenKind::KwIf {
                let elif_start = self.current_pos();
                self.advance(); // else
                self.advance(); // if
                let elif_cond = self.parse_header_expr();
                let elif_body = self.parse_block();
                let elif_span = self.span_from(elif_start);
                elif_clauses.push(ElifClause {
                    condition: elif_cond,
                    body: elif_body,
                    span: elif_span,
                });
            } else {
                break;
            }
        }

        let else_body = if self.eat(TokenKind::KwElse).is_some() {
            Some(self.parse_block())
        } else {
            None
        };

        let span = self.span_from(start);
        IfStmt {
            condition,
            body,
            elif_clauses,
            else_body,
            span,
        }
    }

    fn parse_match_pattern(&mut self) -> MatchPattern {
        let start = self.current_pos();
        match self.peek_kind() {
            TokenKind::Identifier => {
                let tok = self.advance();
                if tok.text == "_" && !self.at(TokenKind::Dot) {
                    return MatchPattern::Wildcard(tok.span);
                }
                if self.eat(TokenKind::Dot).is_some() {
                    let enum_name = Spanned::new(tok.text, tok.span);
                    let var_tok = self.expect(TokenKind::Identifier);
                    let variant_name = Spanned::new(var_tok.text, var_tok.span);
                    let mut bindings = Vec::new();
                    let mut has_parens = false;
                    if self.eat(TokenKind::LParen).is_some() {
                        has_parens = true;
                        self.with_parens(|p| {
                            if !p.at(TokenKind::RParen) {
                                let b = p.expect(TokenKind::Identifier);
                                bindings.push(Spanned::new(b.text, b.span));
                                while p.eat(TokenKind::Comma).is_some() {
                                    if p.at(TokenKind::RParen) {
                                        break;
                                    }
                                    let b = p.expect(TokenKind::Identifier);
                                    bindings.push(Spanned::new(b.text, b.span));
                                }
                            }
                        });
                        self.expect(TokenKind::RParen);
                    }
                    let span = self.span_from(start);
                    MatchPattern::EnumVariant {
                        enum_name,
                        variant_name,
                        bindings,
                        has_parens,
                        span,
                    }
                } else {
                    self.diag.error(
                        tok.span,
                        format!(
                            "expected enum pattern '{}.Variant', literal, or '_' in match arm",
                            tok.text
                        ),
                    );
                    MatchPattern::Wildcard(tok.span)
                }
            }
            TokenKind::Minus => {
                self.advance();
                if self.at(TokenKind::IntLiteral) {
                    let lit = self.advance();
                    let span = self.span_from(start);
                    MatchPattern::IntLiteral {
                        negated: true,
                        value: lit.text,
                        span,
                    }
                } else if self.at(TokenKind::FloatLiteral) {
                    let lit = self.advance();
                    let span = self.span_from(start);
                    MatchPattern::FloatLiteral {
                        negated: true,
                        value: lit.text,
                        span,
                    }
                } else {
                    let tok = self.peek().clone();
                    self.diag.error(
                        tok.span,
                        "expected integer or float literal after '-' in match pattern",
                    );
                    MatchPattern::Wildcard(self.span_from(start))
                }
            }
            TokenKind::IntLiteral => {
                let lit = self.advance();
                MatchPattern::IntLiteral {
                    negated: false,
                    value: lit.text,
                    span: lit.span,
                }
            }
            TokenKind::FloatLiteral => {
                let lit = self.advance();
                MatchPattern::FloatLiteral {
                    negated: false,
                    value: lit.text,
                    span: lit.span,
                }
            }
            TokenKind::KwTrue => {
                let tok = self.advance();
                MatchPattern::BoolLiteral(true, tok.span)
            }
            TokenKind::KwFalse => {
                let tok = self.advance();
                MatchPattern::BoolLiteral(false, tok.span)
            }
            TokenKind::StringLiteral => {
                let tok = self.advance();
                MatchPattern::StringLiteral(tok.text, tok.span)
            }
            TokenKind::KwNone => {
                let tok = self.advance();
                MatchPattern::NoneLiteral(tok.span)
            }
            _ => {
                let tok = self.advance();
                self.diag.error(
                    tok.span,
                    format!(
                        "expected match pattern (enum variant, literal, or '_'), found {:?}",
                        tok.kind
                    ),
                );
                MatchPattern::Wildcard(tok.span)
            }
        }
    }

    fn parse_match_stmt(&mut self) -> MatchStmt {
        let start = self.current_pos();
        self.advance(); // match
        let scrutinee = self.parse_header_expr();
        self.expect(TokenKind::LBrace);
        let arms = self.with_braces(|p| {
            let mut arms = Vec::new();
            while !p.at(TokenKind::RBrace) && !p.at(TokenKind::Eof) {
                if p.eat(TokenKind::Comma).is_some() || p.eat(TokenKind::Semicolon).is_some() {
                    continue;
                }
                if p.at(TokenKind::RBrace) || p.at(TokenKind::Eof) {
                    break;
                }
                let arm_start = p.current_pos();
                let pattern = p.parse_match_pattern();
                p.expect(TokenKind::FatArrow);
                let body = if p.at(TokenKind::LBrace) {
                    Stmt::Block(p.parse_block())
                } else {
                    let prev_in_match_arm = p.in_match_arm;
                    p.in_match_arm = true;
                    let stmt = p.parse_stmt().unwrap_or_else(|| {
                        let tok = p.advance();
                        p.diag.error(
                            tok.span,
                            format!("expected statement or block in match arm, found {:?}", tok.kind),
                        );
                        Stmt::Block(Block {
                            stmts: Vec::new(),
                            span: tok.span,
                        })
                    });
                    p.in_match_arm = prev_in_match_arm;
                    stmt
                };
                let arm_span = p.span_from(arm_start);
                arms.push(MatchStmtArm {
                    pattern,
                    body: Box::new(body),
                    span: arm_span,
                });
                let _ = p.eat(TokenKind::Comma).or_else(|| p.eat(TokenKind::Semicolon));
            }
            arms
        });
        self.expect(TokenKind::RBrace);
        let span = self.span_from(start);
        MatchStmt {
            scrutinee,
            arms,
            span,
        }
    }

    fn parse_match_expr(&mut self, start: Pos) -> Expr {
        self.advance(); // match
        let scrutinee = self.parse_header_expr();
        self.expect(TokenKind::LBrace);
        let arms = self.with_braces(|p| {
            let mut arms = Vec::new();
            while !p.at(TokenKind::RBrace) && !p.at(TokenKind::Eof) {
                if p.eat(TokenKind::Comma).is_some() || p.eat(TokenKind::Semicolon).is_some() {
                    continue;
                }
                if p.at(TokenKind::RBrace) || p.at(TokenKind::Eof) {
                    break;
                }
                let arm_start = p.current_pos();
                let pattern = p.parse_match_pattern();
                p.expect(TokenKind::FatArrow);
                let body = p.parse_expr();
                let arm_span = p.span_from(arm_start);
                arms.push(MatchExprArm {
                    pattern,
                    body,
                    span: arm_span,
                });
                if p.eat(TokenKind::Comma).is_none()
                    && p.eat(TokenKind::Semicolon).is_none()
                    && !p.at(TokenKind::RBrace)
                    && !p.at(TokenKind::Eof)
                    && !p.had_newline_before_peek()
                {
                    p.diag.error(
                        p.peek().span,
                        "expected ',', ';', or newline after match arm expression",
                    );
                }
            }
            arms
        });
        self.expect(TokenKind::RBrace);
        let span = self.span_from(start);
        Box::new(Spanned::new(ExprKind::Match { scrutinee, arms }, span))
    }

    fn parse_while_stmt(&mut self) -> WhileStmt {
        let start = self.current_pos();
        self.advance(); // while
        let condition = self.parse_header_expr();
        let body = self.parse_block();
        let span = self.span_from(start);
        WhileStmt {
            condition,
            body,
            span,
        }
    }

    fn parse_for_stmt(&mut self) -> ForStmt {
        let start = self.current_pos();
        self.advance(); // for
        let var_tok = self.expect(TokenKind::Identifier);
        let var = Spanned::new(var_tok.text, var_tok.span);
        self.expect(TokenKind::KwIn);
        let iterable = self.parse_header_expr();
        self.eat(TokenKind::KwRun);
        let body = self.parse_block();
        let span = self.span_from(start);
        ForStmt {
            var,
            iterable,
            body,
            span,
        }
    }

    fn parse_return_stmt(&mut self) -> ReturnStmt {
        let start = self.current_pos();
        self.advance(); // return
        let value = if !self.at(TokenKind::Semicolon)
            && !(self.in_match_arm && self.at(TokenKind::Comma))
            && !self.at(TokenKind::RBrace)
            && !self.at(TokenKind::Eof)
            && !self.had_newline_before_peek()
        {
            Some(self.parse_expr())
        } else {
            None
        };
        self.expect_stmt_end();
        let span = self.span_from(start);
        ReturnStmt { value, span }
    }

    fn parse_try_stmt(&mut self) -> TryStmt {
        let start = self.current_pos();
        self.advance(); // try
        let body = self.parse_block();

        let mut except_clauses = Vec::new();
        while self.at(TokenKind::KwExcept) {
            let ex_start = self.current_pos();
            self.advance(); // except
            self.expect(TokenKind::LParen);
            let (exception_type, name) = self.with_parens(|p| {
                let exception_type = p.parse_type_ref();
                let name = if p.at(TokenKind::Identifier) {
                    let tok = p.advance();
                    Some(Spanned::new(tok.text, tok.span))
                } else {
                    None
                };
                (exception_type, name)
            });
            self.expect(TokenKind::RParen);
            let ex_body = self.parse_block();
            let ex_span = self.span_from(ex_start);
            except_clauses.push(ExceptClause {
                exception_type,
                name,
                body: ex_body,
                span: ex_span,
            });
        }

        let finally = if self.eat(TokenKind::KwFinally).is_some() {
            Some(self.parse_block())
        } else {
            None
        };

        let span = self.span_from(start);
        TryStmt {
            body,
            except_clauses,
            finally,
            span,
        }
    }

    fn parse_raise_stmt(&mut self) -> RaiseStmt {
        let start = self.current_pos();
        self.advance(); // raise
        let expr = self.parse_expr();
        self.expect_stmt_end();
        let span = self.span_from(start);
        RaiseStmt { expr, span }
    }

    fn parse_giveup_stmt(&mut self) -> GiveupStmt {
        let start = self.current_pos();
        self.advance(); // giveup
        let expr = self.parse_expr();
        self.expect_stmt_end();
        let span = self.span_from(start);
        GiveupStmt { expr, span }
    }

    fn parse_yield_stmt(&mut self) -> YieldStmt {
        let start = self.current_pos();
        self.advance(); // yield
        let expr = self.parse_expr();
        self.expect_stmt_end();
        let span = self.span_from(start);
        YieldStmt { expr, span }
    }

    /// Parse an expression statement or an assignment statement.
    fn parse_expr_or_assign_stmt(&mut self) -> Option<Stmt> {
        let start = self.current_pos();
        let expr = self.parse_expr();
        let assign_op = match self.peek_kind() {
            TokenKind::Eq => Some(None),
            TokenKind::PlusEq => Some(Some(BinaryOp::Add)),
            TokenKind::MinusEq => Some(Some(BinaryOp::Sub)),
            TokenKind::StarEq => Some(Some(BinaryOp::Mul)),
            TokenKind::SlashEq => Some(Some(BinaryOp::Div)),
            TokenKind::PercentEq => Some(Some(BinaryOp::Mod)),
            TokenKind::LtLtEq => Some(Some(BinaryOp::Shl)),
            TokenKind::GtGtEq => Some(Some(BinaryOp::Shr)),
            _ => None,
        };
        if let Some(op) = assign_op {
            self.advance();
            let value = self.parse_expr();
            self.expect_stmt_end();
            let span = self.span_from(start);
            Some(Stmt::Assign(AssignStmt {
                op,
                target: expr,
                value,
                span,
            }))
        } else {
            self.expect_stmt_end();
            let span = self.span_from(start);
            Some(Stmt::Expr(ExprStmt { expr, span }))
        }
    }

    // -----------------------------------------------------------------------
    // Expression parsing — Pratt parser
    // -----------------------------------------------------------------------

    fn parse_expr(&mut self) -> Expr {
        self.parse_pratt(0)
    }

    /// Pratt parser: parse an expression with minimum binding power `min_bp`.
    fn parse_pratt(&mut self, min_bp: u8) -> Expr {
        let mut lhs = self.parse_prefix();

        loop {
            // Postfix: call, index, member access
            if let Some(postfix_bp) = self.postfix_bp() {
                if postfix_bp < min_bp {
                    break;
                }
                lhs = self.parse_postfix(lhs);
                continue;
            }

            // Infix: binary operators
            if let Some((l_bp, r_bp)) = self.infix_bp() {
                if l_bp < min_bp {
                    break;
                }
                lhs = self.parse_infix(lhs, r_bp);
                continue;
            }

            break;
        }

        lhs
    }

    /// Parse prefix expressions (unary ops, literals, identifiers, etc.)
    fn parse_prefix(&mut self) -> Expr {
        let start = self.current_pos();

        match self.peek_kind() {
            // Unary operators (level 2: tighter than `^` at 25/24, looser than postfix at 29)
            TokenKind::Minus => {
                self.advance();
                let operand = self.parse_pratt(26);
                let span = self.span_from(start);
                Box::new(Spanned::new(
                    ExprKind::UnaryOp {
                        op: UnaryOp::Neg,
                        operand,
                    },
                    span,
                ))
            }
            TokenKind::Bang | TokenKind::KwNot => {
                self.advance();
                let operand = self.parse_pratt(26);
                let span = self.span_from(start);
                Box::new(Spanned::new(
                    ExprKind::UnaryOp {
                        op: UnaryOp::Not,
                        operand,
                    },
                    span,
                ))
            }
            TokenKind::Tilde => {
                self.advance();
                let operand = self.parse_pratt(26);
                let span = self.span_from(start);
                Box::new(Spanned::new(
                    ExprKind::UnaryOp {
                        op: UnaryOp::BitNot,
                        operand,
                    },
                    span,
                ))
            }

            // await expr
            TokenKind::KwAwait => {
                self.advance();
                let operand = self.parse_pratt(26);
                let span = self.span_from(start);
                Box::new(Spanned::new(ExprKind::Await(operand), span))
            }

            // new Type(args)
            TokenKind::KwNew => {
                self.advance();
                let type_ref = self.parse_type_ref();
                self.expect(TokenKind::LParen);
                let args = self.with_parens(|p| p.parse_argument_list());
                self.expect(TokenKind::RParen);
                let span = self.span_from(start);
                Box::new(Spanned::new(ExprKind::New { type_ref, args }, span))
            }

            // Literals
            TokenKind::IntLiteral => {
                let tok = self.advance();
                Box::new(Spanned::new(ExprKind::IntLiteral(tok.text), tok.span))
            }
            TokenKind::FloatLiteral => {
                let tok = self.advance();
                Box::new(Spanned::new(ExprKind::FloatLiteral(tok.text), tok.span))
            }
            TokenKind::HighPrecLiteral => {
                let tok = self.advance();
                Box::new(Spanned::new(ExprKind::HighPrecLiteral(tok.text), tok.span))
            }
            TokenKind::CharLiteral => {
                let tok = self.advance();
                Box::new(Spanned::new(ExprKind::CharLiteral(tok.text), tok.span))
            }
            TokenKind::StringLiteral => {
                let tok = self.advance();
                Box::new(Spanned::new(ExprKind::StringLiteral(tok.text), tok.span))
            }
            TokenKind::KwTrue => {
                let tok = self.advance();
                Box::new(Spanned::new(ExprKind::BoolLiteral(true), tok.span))
            }
            TokenKind::KwFalse => {
                let tok = self.advance();
                Box::new(Spanned::new(ExprKind::BoolLiteral(false), tok.span))
            }
            TokenKind::KwNone => {
                let tok = self.advance();
                Box::new(Spanned::new(ExprKind::NoneLiteral, tok.span))
            }
            TokenKind::KwSelf => {
                let tok = self.advance();
                Box::new(Spanned::new(ExprKind::SelfExpr, tok.span))
            }

            // Identifier — may also be the start of a struct literal (Name { ... })
            TokenKind::Identifier => {
                let tok = self.advance();
                let ident = Spanned::new(tok.text.clone(), tok.span);

                // Check for struct literal: Ident { field: value, ... }
                if self.allow_struct_literal
                    && self.at(TokenKind::LBrace)
                    && self.looks_like_struct_literal()
                {
                    let segments = vec![ident];
                    self.expect(TokenKind::LBrace);
                    let fields = self.with_braces(|p| p.parse_struct_literal_fields());
                    self.expect(TokenKind::RBrace);
                    let span = self.span_from(start);
                    Box::new(Spanned::new(
                        ExprKind::StructLiteral {
                            type_name: segments,
                            fields,
                        },
                        span,
                    ))
                } else {
                    Box::new(Spanned::new(ExprKind::Ident(tok.text), tok.span))
                }
            }

            // Parenthesized expression, tuple literal, or arrow function params
            TokenKind::LParen => self.parse_paren_expr(start),

            // List literal: [a, b, c] or list fill: [value; count]
            TokenKind::LBracket => {
                self.advance();
                if self.at(TokenKind::RBracket) {
                    self.advance();
                    let span = self.span_from(start);
                    return Box::new(Spanned::new(ExprKind::ListLiteral(Vec::new()), span));
                }
                let kind = self.with_parens(|p| {
                    let first = p.parse_expr();
                    if p.eat(TokenKind::Semicolon).is_some() {
                        let count = p.parse_expr();
                        ExprKind::ListFill {
                            value: first,
                            count,
                        }
                    } else {
                        let mut elements = vec![first];
                        while p.eat(TokenKind::Comma).is_some() {
                            if p.at(TokenKind::RBracket) {
                                break;
                            }
                            elements.push(p.parse_expr());
                        }
                        ExprKind::ListLiteral(elements)
                    }
                });
                self.expect(TokenKind::RBracket);
                let span = self.span_from(start);
                Box::new(Spanned::new(kind, span))
            }

            // Dict literal: { key: value, ... }
            TokenKind::LBrace => {
                self.advance();
                let entries = self.with_braces(|p| {
                    let mut entries = Vec::new();
                    if !p.at(TokenKind::RBrace) {
                        entries.push(p.parse_dict_entry());
                        while p.eat(TokenKind::Comma).is_some() {
                            if p.at(TokenKind::RBrace) {
                                break;
                            }
                            entries.push(p.parse_dict_entry());
                        }
                    }
                    entries
                });
                self.expect(TokenKind::RBrace);
                let span = self.span_from(start);
                Box::new(Spanned::new(ExprKind::DictLiteral(entries), span))
            }

            // vector[a, b, c]
            TokenKind::KwVector => {
                self.advance();
                self.expect(TokenKind::LBracket);
                let elements = self.with_parens(|p| {
                    let mut elements = Vec::new();
                    if !p.at(TokenKind::RBracket) {
                        elements.push(p.parse_expr());
                        while p.eat(TokenKind::Comma).is_some() {
                            if p.at(TokenKind::RBracket) {
                                break;
                            }
                            elements.push(p.parse_expr());
                        }
                    }
                    elements
                });
                self.expect(TokenKind::RBracket);
                let span = self.span_from(start);
                Box::new(Spanned::new(ExprKind::VectorLiteral(elements), span))
            }

            TokenKind::KwMatch => self.parse_match_expr(start),

            // Anonymous function: fn (...) -> T { ... } / def func (...) -> T { ... }
            // or: async fn (...) -> T { ... } / async def func (...) -> T { ... }
            TokenKind::KwFn | TokenKind::KwDef => self.parse_anon_function(start, false),
            TokenKind::KwAsync => {
                self.advance(); // async
                if self.at(TokenKind::KwFn) || self.at(TokenKind::KwDef) {
                    self.parse_anon_function(start, true)
                } else {
                    self.diag.error(
                        self.peek().span,
                        "expected 'fn' or 'def func' after 'async' in expression",
                    );
                    Box::new(Spanned::new(ExprKind::NoneLiteral, self.span_from(start)))
                }
            }

            _ => {
                let tok = self.advance();
                self.diag.error(
                    tok.span,
                    format!("unexpected token in expression: {:?}", tok.kind),
                );
                Box::new(Spanned::new(ExprKind::NoneLiteral, tok.span))
            }
        }
    }

    /// Check whether `{` after an identifier looks like a struct literal (Ident: expr)
    /// rather than a block statement. Heuristic: look for `Ident :` pattern.
    fn looks_like_struct_literal(&self) -> bool {
        // Look at tokens after `{`
        let saved = self.pos;
        if saved + 2 < self.tokens.len() {
            let after_brace = &self.tokens[saved + 1];
            let maybe_colon = &self.tokens[saved + 2];
            if after_brace.kind == TokenKind::Identifier && maybe_colon.kind == TokenKind::Colon {
                return true;
            }
            // Empty struct literal: { }
            if after_brace.kind == TokenKind::RBrace {
                return true;
            }
        }
        false
    }

    fn parse_struct_literal_fields(&mut self) -> Vec<StructLiteralField> {
        let mut fields = Vec::new();
        if self.at(TokenKind::RBrace) {
            return fields;
        }
        fields.push(self.parse_struct_literal_field());
        while self.eat(TokenKind::Comma).is_some() {
            if self.at(TokenKind::RBrace) {
                break;
            }
            fields.push(self.parse_struct_literal_field());
        }
        fields
    }

    fn parse_struct_literal_field(&mut self) -> StructLiteralField {
        let start = self.current_pos();
        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);
        self.expect(TokenKind::Colon);
        let value = self.parse_expr();
        let span = self.span_from(start);
        StructLiteralField { name, value, span }
    }

    fn parse_dict_entry(&mut self) -> DictEntry {
        let start = self.current_pos();
        let key = self.parse_expr();
        self.expect(TokenKind::Colon);
        let value = self.parse_expr();
        let span = self.span_from(start);
        DictEntry { key, value, span }
    }

    /// Parse `(expr)`, `(expr,)` tuple, `(expr, expr, ...)` tuple, or arrow-function params.
    fn parse_paren_expr(&mut self, start: Pos) -> Expr {
        self.advance(); // (

        // Empty tuple is not valid, but empty parens before => is arrow-fn with no params
        if self.at(TokenKind::RParen) {
            self.advance(); // )
            if self.at(TokenKind::FatArrow) {
                self.advance(); // =>
                let body = self.parse_expr();
                let span = self.span_from(start);
                return Box::new(Spanned::new(
                    ExprKind::ArrowFunction {
                        params: Vec::new(),
                        body,
                    },
                    span,
                ));
            }
            let span = self.span_from(start);
            return Box::new(Spanned::new(ExprKind::TupleLiteral(Vec::new()), span));
        }

        // Try to detect arrow function: (ident: Type, ...) => expr
        if self.looks_like_arrow_params() {
            let params = self.with_parens(|p| p.parse_arrow_params());
            self.expect(TokenKind::RParen);
            self.expect(TokenKind::FatArrow);
            let body = self.parse_expr();
            let span = self.span_from(start);
            return Box::new(Spanned::new(ExprKind::ArrowFunction { params, body }, span));
        }

        // Try to detect explicit cast: (TypeRef)(expr), including nullable `T?`,
        // `vector`, and parameterized `list[T]`. At statement level (`paren_depth == 0`),
        // `(x)\n(y)` across a newline is NOT fused into a cast.
        if self.looks_like_cast_type_ref() {
            let target_type = self.with_parens(|p| p.parse_type_ref());
            self.expect(TokenKind::RParen);
            self.expect(TokenKind::LParen);
            let inner = self.with_parens(|p| p.parse_expr());
            self.expect(TokenKind::RParen);
            let span = self.span_from(start);
            return Box::new(Spanned::new(
                ExprKind::Cast {
                    target_type,
                    expr: inner,
                },
                span,
            ));
        }

        let (first, tuple_elems) = self.with_parens(|p| {
            let first = p.parse_expr();
            if p.eat(TokenKind::Comma).is_some() {
                let mut elems = Vec::new();
                if !p.at(TokenKind::RParen) {
                    elems.push(p.parse_expr());
                    while p.eat(TokenKind::Comma).is_some() {
                        if p.at(TokenKind::RParen) {
                            break;
                        }
                        elems.push(p.parse_expr());
                    }
                }
                (first, Some(elems))
            } else {
                (first, None)
            }
        });

        // Single element with trailing comma or multi-element = tuple
        if let Some(mut rest) = tuple_elems {
            let mut elems = vec![first];
            elems.append(&mut rest);
            self.expect(TokenKind::RParen);
            let span = self.span_from(start);
            return Box::new(Spanned::new(ExprKind::TupleLiteral(elems), span));
        }

        // Single grouped expression
        self.expect(TokenKind::RParen);

        let span = self.span_from(start);
        Box::new(Spanned::new(ExprKind::Grouped(first), span))
    }

    fn token_kind_at(&self, idx: usize) -> TokenKind {
        self.tokens
            .get(idx)
            .map(|t| t.kind)
            .unwrap_or(TokenKind::Eof)
    }

    fn is_type_segment_kind(kind: TokenKind) -> bool {
        matches!(
            kind,
            TokenKind::Identifier | TokenKind::KwVector | TokenKind::KwNone
        )
    }

    fn starts_paren_fn_type_at(&self, start_idx: usize) -> bool {
        let mut idx = start_idx;
        if self.token_kind_at(idx) != TokenKind::LParen {
            return false;
        }
        while self.token_kind_at(idx) == TokenKind::LParen {
            idx += 1;
        }
        self.token_kind_at(idx) == TokenKind::KwFn
    }

    /// Pure token-index lookahead matching `TypeRef` without mutating parser state.
    /// Returns the token index immediately after the `TypeRef` if valid.
    fn scan_type_ref_lookahead(&self, start_idx: usize) -> Option<usize> {
        if self.token_kind_at(start_idx) == TokenKind::KwFn {
            if self.token_kind_at(start_idx + 1) != TokenKind::LParen {
                return None;
            }
            let mut cur = start_idx + 2;
            if self.token_kind_at(cur) != TokenKind::RParen {
                cur = self.scan_type_ref_lookahead(cur)?;
                while self.token_kind_at(cur) == TokenKind::Comma {
                    cur += 1;
                    if self.token_kind_at(cur) == TokenKind::RParen {
                        break;
                    }
                    cur = self.scan_type_ref_lookahead(cur)?;
                }
            }
            if self.token_kind_at(cur) != TokenKind::RParen {
                return None;
            }
            cur += 1;
            if self.token_kind_at(cur) == TokenKind::Arrow {
                cur = self.scan_type_ref_lookahead(cur + 1)?;
            }
            return Some(cur);
        }
        if self.token_kind_at(start_idx) == TokenKind::LParen {
            if !self.starts_paren_fn_type_at(start_idx) {
                return None;
            }
            let mut cur = self.scan_type_ref_lookahead(start_idx + 1)?;
            if self.token_kind_at(cur) != TokenKind::RParen {
                return None;
            }
            cur += 1;
            if self.token_kind_at(cur) == TokenKind::Question {
                cur += 1;
            }
            return Some(cur);
        }
        if !Self::is_type_segment_kind(self.token_kind_at(start_idx)) {
            return None;
        }
        let mut cur = start_idx + 1;
        while self.token_kind_at(cur) == TokenKind::Dot {
            if !Self::is_type_segment_kind(self.token_kind_at(cur + 1)) {
                return None;
            }
            cur += 2;
        }
        if self.token_kind_at(cur) == TokenKind::LBracket {
            cur += 1;
            if self.token_kind_at(cur) == TokenKind::RBracket {
                return None;
            }
            cur = self.scan_type_ref_lookahead(cur)?;
            while self.token_kind_at(cur) == TokenKind::Comma {
                cur += 1;
                if self.token_kind_at(cur) == TokenKind::RBracket {
                    break;
                }
                cur = self.scan_type_ref_lookahead(cur)?;
            }
            if self.token_kind_at(cur) != TokenKind::RBracket {
                return None;
            }
            cur += 1;
        }
        if self.token_kind_at(cur) == TokenKind::Question {
            cur += 1;
        }
        Some(cur)
    }

    fn is_builtin_type_namespace(name: &str) -> bool {
        matches!(
            name,
            "Number" | "Character" | "Const" | "Dataset" | "Extended" | "Exception"
        )
    }

    /// Returns `true` when tokens starting at `self.pos` (right after `(`) form
    /// `TypeRef ')' '('` without a statement-level newline between `')'` and `'('`.
    fn looks_like_cast_type_ref(&self) -> bool {
        let Some(rparen_idx) = self.scan_type_ref_lookahead(self.pos) else {
            return false;
        };
        if self.token_kind_at(rparen_idx) != TokenKind::RParen {
            return false;
        }
        // Disambiguate `(obj.fn_field)(arg)` / `(mod.FN)(arg)` from qualified casts
        // `(Number.int64)(x)`: multi-segment Talqor types only live under the 6 built-in
        // type namespaces.
        if self.token_kind_at(self.pos + 1) == TokenKind::Dot
            && !Self::is_builtin_type_namespace(&self.tokens[self.pos].text)
        {
            return false;
        }
        let lparen_idx = rparen_idx + 1;
        if self.token_kind_at(lparen_idx) != TokenKind::LParen {
            return false;
        }
        // Grouped calls with 0 args `(f)()` or >=2 args `(add)(a, b)` are never casts.
        if self.token_kind_at(lparen_idx + 1) == TokenKind::RParen {
            return false;
        }
        let mut depth = 0usize;
        let mut cur = lparen_idx;
        while cur < self.tokens.len() {
            match self.tokens[cur].kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        break;
                    }
                }
                TokenKind::Comma if depth == 1 => return false,
                _ => {}
            }
            cur += 1;
        }
        if self.paren_depth == 0 {
            let rparen_end = self.tokens[rparen_idx].span.end as usize;
            let lparen_start = self.tokens[lparen_idx].span.start as usize;
            if rparen_end < lparen_start
                && lparen_start <= self.source.len()
                && self.source.as_bytes()[rparen_end..lparen_start].contains(&b'\n')
            {
                return false;
            }
        }
        true
    }

    /// Heuristic: does the content of `(...)` look like arrow function params?
    /// Pattern: Ident `:` ...
    fn looks_like_arrow_params(&self) -> bool {
        if self.at(TokenKind::Identifier) {
            // Look ahead: Ident, then : (type annotation = arrow param)
            let saved = self.pos;
            if saved + 1 < self.tokens.len() {
                let next = &self.tokens[saved + 1];
                if next.kind == TokenKind::Colon {
                    return true;
                }
            }
        }
        false
    }

    fn parse_arrow_params(&mut self) -> Vec<ArrowParam> {
        let mut params = Vec::new();
        params.push(self.parse_arrow_param());
        while self.eat(TokenKind::Comma).is_some() {
            if self.at(TokenKind::RParen) {
                break;
            }
            params.push(self.parse_arrow_param());
        }
        params
    }

    fn parse_arrow_param(&mut self) -> ArrowParam {
        let start = self.current_pos();
        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);
        let type_ann = if self.eat(TokenKind::Colon).is_some() {
            Some(self.parse_type_ref())
        } else {
            None
        };
        let span = self.span_from(start);
        ArrowParam {
            name,
            type_ann,
            span,
        }
    }

    fn parse_anon_function(&mut self, start: Pos, is_async: bool) -> Expr {
        if self.eat(TokenKind::KwDef).is_some() {
            self.expect(TokenKind::KwFunc);
        } else {
            self.expect(TokenKind::KwFn);
        }
        self.expect(TokenKind::LParen);
        let params = self.with_parens(|p| p.parse_param_list());
        self.expect(TokenKind::RParen);
        let return_type = if self.eat(TokenKind::Arrow).is_some() {
            Some(self.parse_type_ref())
        } else {
            None
        };
        let body = self.parse_block();
        let span = self.span_from(start);
        Box::new(Spanned::new(
            ExprKind::AnonFunction {
                is_async,
                params,
                return_type,
                body,
            },
            span,
        ))
    }

    // -- Postfix binding powers --

    fn postfix_bp(&self) -> Option<u8> {
        // Postfix operators (call, index, member) are level 1 = highest precedence.
        // Must be higher than any infix bp (max is power at 25).
        match self.peek_kind() {
            TokenKind::LParen | TokenKind::LBracket => {
                if self.paren_depth == 0 && self.had_newline_before_peek() {
                    None
                } else {
                    Some(29)
                }
            }
            TokenKind::Dot => Some(29), // member access (fluent chains allowed across newlines)
            _ => None,
        }
    }

    fn parse_postfix(&mut self, lhs: Expr) -> Expr {
        let start_pos = lhs.span.start;
        match self.peek_kind() {
            TokenKind::Dot => {
                self.advance();
                let field_tok = self.expect(TokenKind::Identifier);
                let field = Spanned::new(field_tok.text, field_tok.span);
                let span = self.span_from(start_pos);
                Box::new(Spanned::new(
                    ExprKind::MemberAccess { object: lhs, field },
                    span,
                ))
            }
            TokenKind::LParen => {
                self.advance(); // (
                let args = self.with_parens(|p| p.parse_argument_list());
                self.expect(TokenKind::RParen);
                let span = self.span_from(start_pos);
                Box::new(Spanned::new(ExprKind::Call { callee: lhs, args }, span))
            }
            TokenKind::LBracket => {
                self.advance(); // [
                let index = self.with_parens(|p| p.parse_index_or_slice());
                self.expect(TokenKind::RBracket);
                let span = self.span_from(start_pos);
                Box::new(Spanned::new(ExprKind::Index { object: lhs, index }, span))
            }
            _ => unreachable!(),
        }
    }

    fn parse_argument_list(&mut self) -> Vec<Argument> {
        let mut args = Vec::new();
        if self.at(TokenKind::RParen) {
            return args;
        }
        args.push(self.parse_argument());
        while self.eat(TokenKind::Comma).is_some() {
            if self.at(TokenKind::RParen) {
                break;
            }
            args.push(self.parse_argument());
        }
        args
    }

    fn parse_argument(&mut self) -> Argument {
        let start = self.current_pos();

        // Check for spread: ...expr
        if self.eat(TokenKind::DotDotDot).is_some() {
            let value = self.parse_expr();
            let span = self.span_from(start);
            return Argument {
                name: None,
                is_spread: true,
                value,
                span,
            };
        }

        // Check for named argument: ident = expr
        if self.at(TokenKind::Identifier) {
            let saved = self.pos;
            if saved + 1 < self.tokens.len() && self.tokens[saved + 1].kind == TokenKind::Eq {
                let name_tok = self.advance();
                self.advance(); // =
                let value = self.parse_expr();
                let span = self.span_from(start);
                return Argument {
                    name: Some(Spanned::new(name_tok.text, name_tok.span)),
                    is_spread: false,
                    value,
                    span,
                };
            }
        }

        // Positional argument
        let value = self.parse_expr();
        let span = self.span_from(start);
        Argument {
            name: None,
            is_spread: false,
            value,
            span,
        }
    }

    fn parse_index_or_slice(&mut self) -> IndexKind {
        // Detect slices: look for `:` at the top level
        // Simple index: expr
        // Slice: [start?]:[end?][:[step?]]

        if self.at(TokenKind::Colon) {
            // [:end] or [::step] etc.
            self.advance(); // first :
            let end = if !self.at(TokenKind::Colon) && !self.at(TokenKind::RBracket) {
                Some(self.parse_expr())
            } else {
                None
            };
            let step = if self.eat(TokenKind::Colon).is_some() {
                if !self.at(TokenKind::RBracket) {
                    Some(self.parse_expr())
                } else {
                    None
                }
            } else {
                None
            };
            return IndexKind::Slice {
                start: None,
                end,
                step,
            };
        }

        let first = self.parse_expr();

        if self.eat(TokenKind::Colon).is_some() {
            // start:end or start:end:step
            let end = if !self.at(TokenKind::Colon) && !self.at(TokenKind::RBracket) {
                Some(self.parse_expr())
            } else {
                None
            };
            let step = if self.eat(TokenKind::Colon).is_some() {
                if !self.at(TokenKind::RBracket) {
                    Some(self.parse_expr())
                } else {
                    None
                }
            } else {
                None
            };
            IndexKind::Slice {
                start: Some(first),
                end,
                step,
            }
        } else {
            IndexKind::Single(first)
        }
    }

    // -- Infix binding powers (left, right) --
    // From the grammar spec precedence table (§4.3), mapped to binding powers.
    // Higher number = tighter binding.

    fn infix_bp(&self) -> Option<(u8, u8)> {
        if self.at(TokenKind::Minus) && self.paren_depth == 0 && self.had_newline_before_peek() {
            return None;
        }
        Some(match self.peek_kind() {
            // Level 15: = and compound assignments — handled in parse_expr_or_assign_stmt.
            // Level 14: => (arrow, right-assoc) — handled in parse_paren_expr.

            // Level 13: || / or (left-assoc)
            TokenKind::PipePipe | TokenKind::KwOr => (2, 3),

            // Level 12: && / and (left-assoc)
            TokenKind::AmpAmp | TokenKind::KwAnd => (4, 5),

            // Level 11: == != === (left-assoc)
            TokenKind::EqEq | TokenKind::BangEq | TokenKind::EqEqEq => (6, 7),

            // Level 10: < > <= >= (left-assoc)
            TokenKind::Lt | TokenKind::Gt | TokenKind::LtEq | TokenKind::GtEq => (8, 9),

            // Range: .. (non-associative; tighter than comparison, looser than bitwise/arithmetic)
            TokenKind::DotDot => (10, 11),

            // Level 9: | (bitwise or, left-assoc)
            TokenKind::Pipe => (12, 13),

            // Level 8: ^^ (bitwise xor, left-assoc)
            TokenKind::DoubleCaret => (14, 15),

            // Level 7: & (bitwise and, left-assoc)
            TokenKind::Amp => (16, 17),

            // Level 6: << >> (shift, left-assoc)
            TokenKind::LtLt | TokenKind::GtGt => (18, 19),

            // Level 5: + - (add, left-assoc)
            TokenKind::Plus | TokenKind::Minus => (20, 21),

            // Level 4: * / % (mul, left-assoc)
            TokenKind::Star | TokenKind::Slash | TokenKind::Percent => (22, 23),

            // Level 3: ^ (power, right-assoc)
            TokenKind::Caret => (25, 24),

            _ => return None,
        })
    }

    fn parse_infix(&mut self, lhs: Expr, r_bp: u8) -> Expr {
        let start_pos = lhs.span.start;
        let op_tok = self.advance();
        if op_tok.kind == TokenKind::DotDot {
            let rhs = self.parse_pratt(r_bp);
            if self.at(TokenKind::DotDot) {
                self.diag
                    .error(self.peek().span, "range operator '..' cannot be chained");
            }
            let span = self.span_from(start_pos);
            return Box::new(Spanned::new(
                ExprKind::Range {
                    start: lhs,
                    end: rhs,
                },
                span,
            ));
        }
        let op = match op_tok.kind {
            TokenKind::Plus => BinaryOp::Add,
            TokenKind::Minus => BinaryOp::Sub,
            TokenKind::Star => BinaryOp::Mul,
            TokenKind::Slash => BinaryOp::Div,
            TokenKind::Percent => BinaryOp::Mod,
            TokenKind::Caret => BinaryOp::Pow,
            TokenKind::Amp => BinaryOp::BitAnd,
            TokenKind::Pipe => BinaryOp::BitOr,
            TokenKind::DoubleCaret => BinaryOp::BitXor,
            TokenKind::LtLt => BinaryOp::Shl,
            TokenKind::GtGt => BinaryOp::Shr,
            TokenKind::AmpAmp | TokenKind::KwAnd => BinaryOp::And,
            TokenKind::PipePipe | TokenKind::KwOr => BinaryOp::Or,
            TokenKind::EqEq => BinaryOp::Eq,
            TokenKind::BangEq => BinaryOp::Ne,
            TokenKind::EqEqEq => BinaryOp::StrictEq,
            TokenKind::Lt => BinaryOp::Lt,
            TokenKind::Gt => BinaryOp::Gt,
            TokenKind::LtEq => BinaryOp::Le,
            TokenKind::GtEq => BinaryOp::Ge,
            _ => unreachable!(),
        };
        let rhs = self.parse_pratt(r_bp);
        let span = self.span_from(start_pos);
        Box::new(Spanned::new(
            ExprKind::BinaryOp {
                op,
                left: lhs,
                right: rhs,
            },
            span,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_single_expr(expr_src: &str) -> Expr {
        let src = format!("{};", expr_src);
        let (program, diag) = parse(&src);
        assert!(
            !diag.has_errors(),
            "unexpected diagnostics for `{}`: {:?}",
            expr_src,
            diag.diagnostics
        );
        assert_eq!(program.decls.len(), 1);
        match program.decls.into_iter().next().unwrap() {
            TopLevelDecl::Stmt(Stmt::Expr(ExprStmt { expr, .. })) => expr,
            other => panic!("expected top-level ExprStmt, got {:?}", other),
        }
    }

    fn sexpr(expr: &Expr) -> String {
        match &expr.node {
            ExprKind::IntLiteral(s)
            | ExprKind::FloatLiteral(s)
            | ExprKind::HighPrecLiteral(s)
            | ExprKind::Ident(s) => s.clone(),
            ExprKind::BoolLiteral(b) => b.to_string(),
            ExprKind::UnaryOp { op, operand } => {
                let sym = match op {
                    UnaryOp::Neg => "-",
                    UnaryOp::Not => "!",
                    UnaryOp::BitNot => "~",
                };
                format!("({} {})", sym, sexpr(operand))
            }
            ExprKind::Await(operand) => format!("(await {})", sexpr(operand)),
            ExprKind::Grouped(inner) => format!("(group {})", sexpr(inner)),
            ExprKind::BinaryOp { op, left, right } => {
                let sym = match op {
                    BinaryOp::Add => "+",
                    BinaryOp::Sub => "-",
                    BinaryOp::Mul => "*",
                    BinaryOp::Div => "/",
                    BinaryOp::Mod => "%",
                    BinaryOp::Pow => "^",
                    BinaryOp::BitAnd => "&",
                    BinaryOp::BitOr => "|",
                    BinaryOp::BitXor => "^^",
                    BinaryOp::Shl => "<<",
                    BinaryOp::Shr => ">>",
                    BinaryOp::And => "and",
                    BinaryOp::Or => "or",
                    BinaryOp::Eq => "==",
                    BinaryOp::Ne => "!=",
                    BinaryOp::StrictEq => "===",
                    BinaryOp::Lt => "<",
                    BinaryOp::Gt => ">",
                    BinaryOp::Le => "<=",
                    BinaryOp::Ge => ">=",
                };
                format!("({} {} {})", sym, sexpr(left), sexpr(right))
            }
            ExprKind::MemberAccess { object, field } => {
                format!("(. {} {})", sexpr(object), field.node)
            }
            ExprKind::Call { callee, args } => {
                if args.is_empty() {
                    format!("(call {})", sexpr(callee))
                } else {
                    let rendered = args
                        .iter()
                        .map(|a| sexpr(&a.value))
                        .collect::<Vec<_>>()
                        .join(" ");
                    format!("(call {} {})", sexpr(callee), rendered)
                }
            }
            ExprKind::Index { object, index } => match index {
                IndexKind::Single(idx) => format!("(index {} {})", sexpr(object), sexpr(idx)),
                _ => panic!("unexpected slice in test sexpr"),
            },
            ExprKind::Range { start, end } => {
                format!("(.. {} {})", sexpr(start), sexpr(end))
            }
            ExprKind::ListFill { value, count } => {
                format!("(fill {} {})", sexpr(value), sexpr(count))
            }
            other => panic!("unsupported expr in test sexpr: {:?}", other),
        }
    }

    #[test]
    fn unary_arithmetic_and_power_precedence() {
        assert_eq!(sexpr(&parse_single_expr("-a + b")), "(+ (- a) b)");
        assert_eq!(sexpr(&parse_single_expr("-a * b")), "(* (- a) b)");
        assert_eq!(sexpr(&parse_single_expr("-2 ^ 2")), "(^ (- 2) 2)");
        assert_eq!(sexpr(&parse_single_expr("2 ^ -2")), "(^ 2 (- 2))");
        assert_eq!(sexpr(&parse_single_expr("2 ^ -3")), "(^ 2 (- 3))");
        assert_eq!(sexpr(&parse_single_expr("2 ^ -3 ^ 4")), "(^ 2 (^ (- 3) 4))");
        assert_eq!(sexpr(&parse_single_expr("-foo.bar()")), "(- (call (. foo bar)))");
    }

    #[test]
    fn unary_bitwise_and_logical_precedence() {
        assert_eq!(sexpr(&parse_single_expr("~a & b")), "(& (~ a) b)");
        assert_eq!(sexpr(&parse_single_expr("~a << 1")), "(<< (~ a) 1)");
        assert_eq!(sexpr(&parse_single_expr("!a == b")), "(== (! a) b)");
        assert_eq!(sexpr(&parse_single_expr("not a and b")), "(and (! a) b)");
        assert_eq!(sexpr(&parse_single_expr("not a == b")), "(== (! a) b)");
    }

    #[test]
    fn await_precedence_with_postfix_and_infix() {
        assert_eq!(
            sexpr(&parse_single_expr("await foo() + 1")),
            "(+ (await (call foo)) 1)"
        );
        assert_eq!(
            sexpr(&parse_single_expr("await foo.bar()[0] + 1")),
            "(+ (await (index (call (. foo bar)) 0)) 1)"
        );
        assert_eq!(
            sexpr(&parse_single_expr("(await f)()")),
            "(call (group (await f)))"
        );
    }

    fn parse_ok(src: &str) -> Program {
        let (program, diag) = parse(src);
        assert!(
            !diag.has_errors(),
            "unexpected diagnostics for:\n{}\n---\n{:?}",
            src,
            diag.diagnostics
        );
        program
    }

    fn format_type_ref(ty: &TypeRef) -> String {
        if let Some(fn_sig) = &ty.fn_sig {
            let params = fn_sig
                .params
                .iter()
                .map(format_type_ref)
                .collect::<Vec<_>>()
                .join(", ");
            let inner = match &fn_sig.ret {
                Some(ret) => format!("fn({}) -> {}", params, format_type_ref(ret)),
                None => format!("fn({})", params),
            };
            return if ty.nullable {
                format!("({})?", inner)
            } else {
                inner
            };
        }
        let base = ty
            .segments
            .iter()
            .map(|s| s.node.as_str())
            .collect::<Vec<_>>()
            .join(".");
        let with_args = if ty.type_args.is_empty() {
            base
        } else {
            let args = ty
                .type_args
                .iter()
                .map(format_type_ref)
                .collect::<Vec<_>>()
                .join(", ");
            format!("{}[{}]", base, args)
        };
        if ty.nullable {
            format!("{}?", with_args)
        } else {
            with_args
        }
    }

    #[test]
    fn short_declarations_enums_and_fields() {
        let src = r#"
@inline
fn add(a: int, b: int) -> int {
    return a + b
}

async fn fetch(url: str) -> str {
    return await get(url)
}

extern "C" fn c_abs(x: int) -> int

class Counter {
    count = 0
    const step: int = 1
    let label: str?

    fn inc() {
        self.count += self.step
    }

    async fn sync_remote() -> int {
        return self.count
    }
}

struct Vec2 {
    x: float, y: float
    tag = "origin"

    async fn norm_async() -> float {
        return self.x
    }
}

enum TokenType {
    Eof
    Number(float)
    Pair(int, str),
    Custom = 100;
}

iter count_up(n: int) -> int {
    yield n
}

let f = fn (x: int) -> int { return x + 1 }
let af = async fn (x: int) -> int { return x }
"#;
        let program = parse_ok(src);
        assert_eq!(program.decls.len(), 9);

        match &program.decls[0] {
            TopLevelDecl::Function(f) => {
                assert_eq!(f.name.node, "add");
                assert!(!f.is_async);
                assert_eq!(f.annotations.len(), 1);
                assert_eq!(f.annotations[0].name.node, "inline");
                assert_eq!(f.params.len(), 2);
                assert_eq!(
                    format_type_ref(f.return_type.as_ref().unwrap()),
                    "int"
                );
            }
            other => panic!("expected Function, got {:?}", other),
        }

        match &program.decls[1] {
            TopLevelDecl::Function(f) => {
                assert_eq!(f.name.node, "fetch");
                assert!(f.is_async);
            }
            other => panic!("expected async Function, got {:?}", other),
        }

        match &program.decls[2] {
            TopLevelDecl::Extern(ext) => {
                assert_eq!(ext.abi.node, "C");
                assert_eq!(ext.name.node, "c_abs");
                assert_eq!(ext.params.len(), 1);
            }
            other => panic!("expected Extern, got {:?}", other),
        }

        match &program.decls[3] {
            TopLevelDecl::Class(cls) => {
                assert_eq!(cls.name.node, "Counter");
                assert_eq!(cls.members.len(), 5);
                match &cls.members[0] {
                    ClassMember::Field(fld) => {
                        assert_eq!(fld.name.node, "count");
                        assert!(fld.mutable);
                        assert!(fld.type_ann.is_none());
                        assert!(fld.default.is_some());
                    }
                    other => panic!("expected Field, got {:?}", other),
                }
                match &cls.members[1] {
                    ClassMember::Field(fld) => {
                        assert_eq!(fld.name.node, "step");
                        assert!(!fld.mutable);
                        assert_eq!(format_type_ref(fld.type_ann.as_ref().unwrap()), "int");
                    }
                    other => panic!("expected const Field, got {:?}", other),
                }
                match &cls.members[4] {
                    ClassMember::Method(m) => {
                        assert_eq!(m.name.node, "sync_remote");
                        assert!(m.is_async);
                    }
                    other => panic!("expected async Method, got {:?}", other),
                }
            }
            other => panic!("expected Class, got {:?}", other),
        }

        match &program.decls[4] {
            TopLevelDecl::Structure(st) => {
                assert_eq!(st.name.node, "Vec2");
                assert_eq!(st.members.len(), 4);
                match &st.members[3] {
                    StructureMember::Method(m) => {
                        assert_eq!(m.name.node, "norm_async");
                        assert!(m.is_async);
                    }
                    other => panic!("expected async struct Method, got {:?}", other),
                }
            }
            other => panic!("expected Structure, got {:?}", other),
        }

        match &program.decls[5] {
            TopLevelDecl::Enum(en) => {
                assert_eq!(en.name.node, "TokenType");
                assert_eq!(en.variants.len(), 4);
                assert_eq!(en.variants[0].name.node, "Eof");
                assert!(en.variants[0].fields.is_empty());
                assert!(en.variants[0].discriminant.is_none());
                assert_eq!(en.variants[1].name.node, "Number");
                assert_eq!(en.variants[1].fields.len(), 1);
                assert_eq!(format_type_ref(&en.variants[1].fields[0]), "float");
                assert_eq!(en.variants[2].name.node, "Pair");
                assert_eq!(en.variants[2].fields.len(), 2);
                assert_eq!(en.variants[3].name.node, "Custom");
                assert!(en.variants[3].discriminant.is_some());
            }
            other => panic!("expected Enum, got {:?}", other),
        }

        match &program.decls[6] {
            TopLevelDecl::Iterator(it) => assert_eq!(it.name.node, "count_up"),
            other => panic!("expected Iterator, got {:?}", other),
        }

        match &program.decls[7] {
            TopLevelDecl::VarDecl(v) => {
                assert!(matches!(
                    v.init.as_ref().unwrap().node,
                    ExprKind::AnonFunction { is_async: false, .. }
                ));
            }
            other => panic!("expected VarDecl, got {:?}", other),
        }

        match &program.decls[8] {
            TopLevelDecl::VarDecl(v) => {
                assert!(matches!(
                    v.init.as_ref().unwrap().node,
                    ExprKind::AnonFunction { is_async: true, .. }
                ));
            }
            other => panic!("expected VarDecl, got {:?}", other),
        }
    }

    #[test]
    fn field_without_type_or_default_reports_diagnostic() {
        let (_, diag) = parse("struct Bad { mystery }");
        assert!(diag.has_errors());
        assert!(
            diag.diagnostics
                .iter()
                .any(|d| d.message.contains("field declaration requires a type annotation or default value")),
            "unexpected diagnostics: {:?}",
            diag.diagnostics
        );
    }

    #[test]
    fn parameterized_and_nullable_type_refs_and_builtin_type_calls() {
        let src = r#"
let a: int = int("42")
let b: float = float(1)
let c: bool = true
let d: str = str(123)
let e: vec = vector[1.0, 2.0]
let f: Node? = none
let g: list[int] = [1, 2, 3]
let h: list[Element?] = []
let m: list[list[float]]? = none
let legacy1: Const.bool = false
let legacy2: Dataset.list = []
let legacy3: Number.int64 = 7
"#;
        let program = parse_ok(src);
        let rendered: Vec<String> = program
            .decls
            .iter()
            .map(|d| match d {
                TopLevelDecl::VarDecl(v) => format_type_ref(v.type_ann.as_ref().unwrap()),
                other => panic!("expected VarDecl, got {:?}", other),
            })
            .collect();
        assert_eq!(
            rendered,
            vec![
                "int",
                "float",
                "bool",
                "str",
                "vec",
                "Node?",
                "list[int]",
                "list[Element?]",
                "list[list[float]]?",
                "Const.bool",
                "Dataset.list",
                "Number.int64",
            ]
        );

        let (_, empty_arg_diag) = parse("let bad: list[] = []");
        assert!(empty_arg_diag.has_errors());
    }

    #[test]
    fn optional_semicolons_and_cross_newline_disambiguation() {
        // Multiple `;`-separated statements on one line + newline-terminated statements
        let program = parse_ok(
            "let a = 1; let b = 2; a += b\n\
             foo\n\
             (a + b)\n\
             (x)\n\
             (y)\n\
             a\n\
             -b\n\
             obj\n\
             .method()\n",
        );
        // 1: let a, 2: let b, 3: a += b, 4: foo, 5: (a + b), 6: (x), 7: (y), 8: a, 9: -b, 10: obj.method()
        assert_eq!(program.decls.len(), 10);

        // `foo\n(a + b)` -> Ident("foo") then Grouped(a + b)
        match &program.decls[3] {
            TopLevelDecl::Stmt(Stmt::Expr(ExprStmt { expr, .. })) => {
                assert_eq!(sexpr(expr), "foo");
            }
            other => panic!("expected `foo` ExprStmt, got {:?}", other),
        }
        match &program.decls[4] {
            TopLevelDecl::Stmt(Stmt::Expr(ExprStmt { expr, .. })) => {
                assert_eq!(sexpr(expr), "(group (+ a b))");
            }
            other => panic!("expected `(a + b)` ExprStmt, got {:?}", other),
        }

        // `(x)\n(y)` -> Grouped(x) then Grouped(y), NOT Cast!
        match &program.decls[5] {
            TopLevelDecl::Stmt(Stmt::Expr(ExprStmt { expr, .. })) => {
                assert_eq!(sexpr(expr), "(group x)");
            }
            other => panic!("expected `(x)` ExprStmt, got {:?}", other),
        }
        match &program.decls[6] {
            TopLevelDecl::Stmt(Stmt::Expr(ExprStmt { expr, .. })) => {
                assert_eq!(sexpr(expr), "(group y)");
            }
            other => panic!("expected `(y)` ExprStmt, got {:?}", other),
        }

        // Same-line `(int)(y)` still parses as Cast
        let cast_prog = parse_ok("let c = (int)(y)");
        match &cast_prog.decls[0] {
            TopLevelDecl::VarDecl(v) => {
                assert!(matches!(v.init.as_ref().unwrap().node, ExprKind::Cast { .. }));
            }
            other => panic!("expected Cast VarDecl, got {:?}", other),
        }

        // `a\n-b` -> Ident("a") then UnaryOp(Neg, b), NOT BinaryOp(Sub, a, b)!
        match &program.decls[7] {
            TopLevelDecl::Stmt(Stmt::Expr(ExprStmt { expr, .. })) => {
                assert_eq!(sexpr(expr), "a");
            }
            other => panic!("expected `a` ExprStmt, got {:?}", other),
        }
        match &program.decls[8] {
            TopLevelDecl::Stmt(Stmt::Expr(ExprStmt { expr, .. })) => {
                assert_eq!(sexpr(expr), "(- b)");
            }
            other => panic!("expected `-b` ExprStmt, got {:?}", other),
        }

        // Trailing `-` on first line (`a -\nb`) and parenthesized `(a\n- b)` DO subtract
        let sub_prog = parse_ok("let s1 = a -\n b\nlet s2 = (a\n - b)");
        assert_eq!(sub_prog.decls.len(), 2);

        // Fluent `.method()` across newline continues chain
        match &program.decls[9] {
            TopLevelDecl::Stmt(Stmt::Expr(ExprStmt { expr, .. })) => {
                assert_eq!(sexpr(expr), "(call (. obj method))");
            }
            other => panic!("expected fluent call ExprStmt, got {:?}", other),
        }

        // Bare `return\n` followed by another statement does NOT consume next line as return value
        let ret_prog = parse_ok(
            "fn early(flag: bool) {\n\
                 if flag {\n\
                     return\n\
                     let unreachable_val = 1\n\
                 }\n\
                 return\n\
             }",
        );
        match &ret_prog.decls[0] {
            TopLevelDecl::Function(f) => {
                assert_eq!(f.body.stmts.len(), 2);
                match &f.body.stmts[0] {
                    Stmt::If(if_stmt) => {
                        assert_eq!(if_stmt.body.stmts.len(), 2);
                        assert!(matches!(
                            if_stmt.body.stmts[0],
                            Stmt::Return(ReturnStmt { value: None, .. })
                        ));
                    }
                    other => panic!("expected IfStmt, got {:?}", other),
                }
                assert!(matches!(
                    f.body.stmts[1],
                    Stmt::Return(ReturnStmt { value: None, .. })
                ));
            }
            other => panic!("expected Function, got {:?}", other),
        }

        // Two statements on same line without `;` must report a diagnostic
        let (_, bad_same_line) = parse("let a = 1 let b = 2");
        assert!(bad_same_line.has_errors());
    }

    #[test]
    fn optional_parens_control_flow_else_if_and_for_ranges() {
        let src = r#"
if cond {}
if (a + b) == c {
    step()
} elif x == 1 {
} else if x == 2 {
} else {
}
if (x == Foo { a: 1 }) {}
while running {}
for i in 0..n {}
for item in items {}
for k in 0..10 run {}
"#;
        let program = parse_ok(src);
        assert_eq!(program.decls.len(), 7);

        match &program.decls[0] {
            TopLevelDecl::Stmt(Stmt::If(s)) => {
                assert_eq!(sexpr(&s.condition), "cond");
                assert!(s.body.stmts.is_empty());
            }
            other => panic!("expected If, got {:?}", other),
        }

        match &program.decls[1] {
            TopLevelDecl::Stmt(Stmt::If(s)) => {
                assert_eq!(sexpr(&s.condition), "(== (group (+ a b)) c)");
                assert_eq!(s.elif_clauses.len(), 2);
                assert!(s.else_body.is_some());
            }
            other => panic!("expected If with elif/else if, got {:?}", other),
        }

        match &program.decls[3] {
            TopLevelDecl::Stmt(Stmt::While(w)) => {
                assert_eq!(sexpr(&w.condition), "running");
                assert!(w.body.stmts.is_empty());
            }
            other => panic!("expected While, got {:?}", other),
        }

        match &program.decls[4] {
            TopLevelDecl::Stmt(Stmt::For(f)) => {
                assert_eq!(f.var.node, "i");
                assert_eq!(sexpr(&f.iterable), "(.. 0 n)");
                assert!(f.body.stmts.is_empty());
            }
            other => panic!("expected For, got {:?}", other),
        }
    }

    #[test]
    fn compound_assignments_range_precedence_and_list_fill() {
        // Range precedence: looser than unary/arithmetic/shifts/bitwise, tighter than comparisons
        assert_eq!(
            sexpr(&parse_single_expr("-1..n + 1")),
            "(.. (- 1) (+ n 1))"
        );
        assert_eq!(
            sexpr(&parse_single_expr("0..1 << k")),
            "(.. 0 (<< 1 k))"
        );
        assert_eq!(
            sexpr(&parse_single_expr("a | b .. c | d")),
            "(.. (| a b) (| c d))"
        );
        assert_eq!(
            sexpr(&parse_single_expr("0..n == r")),
            "(== (.. 0 n) r)"
        );

        // Chained `..` is non-associative and reports a diagnostic
        let (_, chained_diag) = parse("let r = 0..5..10");
        assert!(chained_diag.has_errors());

        // List fill `[val; n]`
        assert_eq!(sexpr(&parse_single_expr("[0; n]")), "(fill 0 n)");
        assert_eq!(
            sexpr(&parse_single_expr("[0.0; size * size]")),
            "(fill 0.0 (* size size))"
        );

        // Compound assignments
        let assign_prog = parse_ok(
            "x = 0\n\
             x += 1\n\
             self.x -= dx\n\
             arr[i] *= 2\n\
             x /= 3\n\
             x %= 4\n\
             mask <<= 1\n\
             mask >>= 1\n",
        );
        let ops: Vec<Option<BinaryOp>> = assign_prog
            .decls
            .into_iter()
            .map(|d| match d {
                TopLevelDecl::Stmt(Stmt::Assign(a)) => a.op,
                other => panic!("expected Assign, got {:?}", other),
            })
            .collect();
        assert_eq!(
            ops,
            vec![
                None,
                Some(BinaryOp::Add),
                Some(BinaryOp::Sub),
                Some(BinaryOp::Mul),
                Some(BinaryOp::Div),
                Some(BinaryOp::Mod),
                Some(BinaryOp::Shl),
                Some(BinaryOp::Shr),
            ]
        );
    }

    #[test]
    fn cast_supports_nullable_vector_and_parameterized_type_refs() {
        let src = r#"
let c1 = (int?)(x)
let c2 = (vector)(x)
let c3 = (list[int])(x)
let c4 = (list[str?]?)(x)
let c5 = (Number.float64)(x)
"#;
        let program = parse_ok(src);
        let cast_types: Vec<String> = program
            .decls
            .iter()
            .map(|d| match d {
                TopLevelDecl::VarDecl(v) => match &v.init.as_ref().unwrap().node {
                    ExprKind::Cast {
                        target_type, expr, ..
                    } => {
                        assert_eq!(sexpr(expr), "x");
                        format_type_ref(target_type)
                    }
                    other => panic!("expected ExprKind::Cast, got {:?}", other),
                },
                other => panic!("expected VarDecl, got {:?}", other),
            })
            .collect();
        assert_eq!(
            cast_types,
            vec![
                "int?",
                "vector",
                "list[int]",
                "list[str?]?",
                "Number.float64",
            ]
        );

        // Cross-newline `(x)\n(y)` at statement level remains two separate statements, not a Cast
        let sep = parse_ok("(x)\n(y)");
        assert_eq!(sep.decls.len(), 2);
        assert!(matches!(
            sep.decls[0],
            TopLevelDecl::Stmt(Stmt::Expr(ExprStmt {
                expr: ref e,
                ..
            })) if matches!(e.node, ExprKind::Grouped(_))
        ));
        assert!(matches!(
            sep.decls[1],
            TopLevelDecl::Stmt(Stmt::Expr(ExprStmt {
                expr: ref e,
                ..
            })) if matches!(e.node, ExprKind::Grouped(_))
        ));
    }

    #[test]
    fn legacy_declarations_work_and_undocumented_hybrids_rejected() {
        let legacy_src = r#"
def func f(x: int) -> int { return x }
async def func af(x: int) -> int { return x }
extern "C" def func cf(x: int) -> int
def class Cls {
    def func m() {}
    async def func am() {}
}
def structure St {
    def func m() {}
    async def func am() {}
}
def iter it(n: int) -> int { yield n }
let anon1 = def func (x: int) -> int { return x }
let anon2 = async def func (x: int) -> int { return x }
"#;
        let program = parse_ok(legacy_src);
        assert_eq!(program.decls.len(), 8);

        for invalid in [
            "def fn bad() {}",
            "func bad() {}",
            "async def fn bad() {}",
            "async func bad() {}",
            "extern \"C\" func bad()",
            "extern \"C\" def fn bad()",
            "def struct Bad {}",
            "structure Bad {}",
            "def enum Bad { A }",
            "class C { def fn bad() {} }",
            "class C { func bad() {} }",
            "class C { async func bad() {} }",
            "let f = def fn () {}",
            "let f = func () {}",
            "let f = async func () {}",
        ] {
            let (_, diag) = parse(invalid);
            assert!(
                diag.has_errors(),
                "expected hybrid/invalid form `{}` to produce a parse diagnostic",
                invalid
            );
        }
    }

    #[test]
    fn inline_export_const_and_legacy_export() {
        let src = "\
export const PI = 3.14\n\
export const PI_TYPED: float = 3.14\n\
const SOLAR_MASS = 4.0 * PI * PI\n\
export PI, Foo\n";
        let program = parse_ok(src);
        assert_eq!(program.decls.len(), 4);

        match &program.decls[0] {
            TopLevelDecl::VarDecl(v) => {
                assert!(v.is_exported);
                assert_eq!(v.prefix, VarPrefix::Const);
                assert_eq!(v.name.node, "PI");
                assert!(v.type_ann.is_none());
                assert_eq!(sexpr(v.init.as_ref().unwrap()), "3.14");
                assert_eq!(v.span.start, 0);
                assert_eq!(
                    &src[v.span.start as usize..v.span.end as usize],
                    "export const PI = 3.14"
                );
            }
            other => panic!("expected exported const VarDecl, got {:?}", other),
        }

        match &program.decls[1] {
            TopLevelDecl::VarDecl(v) => {
                assert!(v.is_exported);
                assert_eq!(v.prefix, VarPrefix::Const);
                assert_eq!(v.name.node, "PI_TYPED");
                assert_eq!(format_type_ref(v.type_ann.as_ref().unwrap()), "float");
                assert_eq!(sexpr(v.init.as_ref().unwrap()), "3.14");
            }
            other => panic!("expected typed exported const VarDecl, got {:?}", other),
        }

        match &program.decls[2] {
            TopLevelDecl::VarDecl(v) => {
                assert!(!v.is_exported);
                assert_eq!(v.prefix, VarPrefix::Const);
                assert_eq!(v.name.node, "SOLAR_MASS");
                assert_eq!(sexpr(v.init.as_ref().unwrap()), "(* (* 4.0 PI) PI)");
            }
            other => panic!("expected non-exported const VarDecl, got {:?}", other),
        }

        match &program.decls[3] {
            TopLevelDecl::Export(exp) => {
                let names: Vec<&str> = exp.names.iter().map(|n| n.node.as_str()).collect();
                assert_eq!(names, vec!["PI", "Foo"]);
            }
            other => panic!("expected legacy ExportDecl, got {:?}", other),
        }

        for non_const_export in [
            "export let x = 1",
            "export global g = 1",
            "export local l = 1",
        ] {
            let (prog, diag) = parse(non_const_export);
            assert!(
                diag.has_errors(),
                "expected `{}` to be rejected",
                non_const_export
            );
            assert!(
                diag.diagnostics.iter().any(|d| d
                    .message
                    .contains("only 'const' variable declarations may be exported inline; use 'export const ...'")
                    && d.span.end > d.span.start),
                "unexpected diagnostics for `{}`: {:?}",
                non_const_export,
                diag.diagnostics
            );
            assert_eq!(prog.decls.len(), 1);
            match &prog.decls[0] {
                TopLevelDecl::VarDecl(v) => assert!(!v.is_exported),
                other => panic!("expected recovered VarDecl, got {:?}", other),
            }
        }

        for block_export in [
            "fn f() { export const PI = 3.14 }",
            "{ export const INNER: int = 1 }",
        ] {
            let (_, diag) = parse(block_export);
            assert!(
                diag.has_errors(),
                "expected block-level `{}` to be rejected",
                block_export
            );
            assert!(
                diag.diagnostics.iter().any(|d| d
                    .message
                    .contains("'export' declarations are only allowed at module top level")
                    && d.span.end > d.span.start),
                "unexpected diagnostics for `{}`: {:?}",
                block_export,
                diag.diagnostics
            );
        }
    }

    #[test]
    fn weak_variable_declarations_positive_forms() {
        let src = "\
let weak p: Node? = root\n\
const weak q: Node? = root\n\
weak r: Node? = root\n\
let weak p_inferred = root\n\
const weak q_inferred = root\n\
weak r_inferred = root\n\
fn link(n: Node) {\n\
    let weak a: Node? = n\n\
    const weak b: Node? = n\n\
    weak c: Node? = n\n\
    let strong_ref: Node? = n\n\
}\n";
        let program = parse_ok(src);
        assert_eq!(program.decls.len(), 7);

        let expected_top = [
            ("p", VarPrefix::Let, Some("Node?"), "let weak p: Node? = root"),
            ("q", VarPrefix::Const, Some("Node?"), "const weak q: Node? = root"),
            ("r", VarPrefix::Let, Some("Node?"), "weak r: Node? = root"),
            ("p_inferred", VarPrefix::Let, None, "let weak p_inferred = root"),
            ("q_inferred", VarPrefix::Const, None, "const weak q_inferred = root"),
            ("r_inferred", VarPrefix::Let, None, "weak r_inferred = root"),
        ];

        for (idx, (name, prefix, ty, span_text)) in expected_top.iter().enumerate() {
            match &program.decls[idx] {
                TopLevelDecl::VarDecl(v) => {
                    assert!(!v.is_exported);
                    assert!(v.is_weak, "expected `{}` to have is_weak=true", name);
                    assert_eq!(v.prefix, *prefix);
                    assert_eq!(v.name.node, *name);
                    assert_eq!(
                        v.type_ann.as_ref().map(format_type_ref).as_deref(),
                        *ty
                    );
                    assert_eq!(sexpr(v.init.as_ref().unwrap()), "root");
                    assert_eq!(
                        &src[v.span.start as usize..v.span.end as usize],
                        *span_text
                    );
                }
                other => panic!("expected top-level VarDecl at {}, got {:?}", idx, other),
            }
        }

        match &program.decls[6] {
            TopLevelDecl::Function(f) => {
                assert_eq!(f.body.stmts.len(), 4);
                let expected_local = [
                    ("a", VarPrefix::Let, true),
                    ("b", VarPrefix::Const, true),
                    ("c", VarPrefix::Let, true),
                    ("strong_ref", VarPrefix::Let, false),
                ];
                for (stmt, (name, prefix, is_weak)) in
                    f.body.stmts.iter().zip(expected_local.iter())
                {
                    match stmt {
                        Stmt::VarDecl(v) => {
                            assert!(!v.is_exported);
                            assert_eq!(v.name.node, *name);
                            assert_eq!(v.prefix, *prefix);
                            assert_eq!(v.is_weak, *is_weak);
                            assert_eq!(
                                format_type_ref(v.type_ann.as_ref().unwrap()),
                                "Node?"
                            );
                            assert_eq!(sexpr(v.init.as_ref().unwrap()), "n");
                        }
                        other => panic!("expected local VarDecl, got {:?}", other),
                    }
                }
            }
            other => panic!("expected Function, got {:?}", other),
        }
    }

    #[test]
    fn weak_field_declarations_and_private_modifiers() {
        let src = "\
class TreeNode {\n\
    weak parent: TreeNode? = none\n\
    let weak prev: TreeNode? = none\n\
    const weak root: TreeNode? = none\n\
    private weak hidden_parent: TreeNode? = none\n\
    private let weak hidden_prev: TreeNode? = none\n\
    private const weak hidden_root: TreeNode? = none\n\
    @private\n\
    weak ann_parent: TreeNode?\n\
    @private\n\
    const weak ann_root = none\n\
    private: bool = false\n\
    next: TreeNode? = none\n\
}\n\
struct Holder {\n\
    weak target: TreeNode? = none\n\
}\n";
        let program = parse_ok(src);
        assert_eq!(program.decls.len(), 2);

        match &program.decls[0] {
            TopLevelDecl::Class(cls) => {
                assert_eq!(cls.name.node, "TreeNode");
                assert_eq!(cls.members.len(), 10);
                // (name, mutable, is_weak, is_private, has_type, has_default)
                let expected = [
                    ("parent", true, true, false, true, true),
                    ("prev", true, true, false, true, true),
                    ("root", false, true, false, true, true),
                    ("hidden_parent", true, true, true, true, true),
                    ("hidden_prev", true, true, true, true, true),
                    ("hidden_root", false, true, true, true, true),
                    ("ann_parent", true, true, true, true, false),
                    ("ann_root", false, true, true, false, true),
                    ("private", true, false, false, true, true),
                    ("next", true, false, false, true, true),
                ];
                for (member, (name, mutable, is_weak, is_priv, has_ty, has_def)) in
                    cls.members.iter().zip(expected.iter())
                {
                    match member {
                        ClassMember::Field(fld) => {
                            assert_eq!(fld.name.node, *name);
                            assert_eq!(fld.mutable, *mutable, "mutable mismatch on {}", name);
                            assert_eq!(fld.is_weak, *is_weak, "is_weak mismatch on {}", name);
                            let has_priv_ann =
                                fld.annotations.iter().any(|a| a.name.node == "private");
                            assert_eq!(has_priv_ann, *is_priv, "private mismatch on {}", name);
                            assert_eq!(fld.type_ann.is_some(), *has_ty);
                            assert_eq!(fld.default.is_some(), *has_def);
                        }
                        other => panic!("expected Field, got {:?}", other),
                    }
                }
            }
            other => panic!("expected Class, got {:?}", other),
        }

        match &program.decls[1] {
            TopLevelDecl::Structure(st) => match &st.members[0] {
                StructureMember::Field(fld) => {
                    assert_eq!(fld.name.node, "target");
                    assert!(fld.mutable);
                    assert!(fld.is_weak);
                }
                other => panic!("expected struct Field, got {:?}", other),
            },
            other => panic!("expected Structure, got {:?}", other),
        }
    }

    #[test]
    fn weak_rejected_forms_report_exact_diagnostics_and_spans() {
        for (bad_export, expected_span_slice) in [
            ("export weak p: Node? = n", "export weak"),
            ("export const weak p: Node? = n", "export const weak"),
            ("export let weak p: Node? = n", "export let weak"),
            ("fn f() { export weak p: Node? = n }", "export weak"),
            ("fn f() { export const weak p: Node? = n }", "export const weak"),
            ("fn f() { export let weak p: Node? = n }", "export let weak"),
        ] {
            let (_, diag) = parse(bad_export);
            assert!(
                diag.has_errors(),
                "expected `{}` to be rejected",
                bad_export
            );
            let matched = diag
                .diagnostics
                .iter()
                .find(|d| d.message == "cannot export a weak binding")
                .unwrap_or_else(|| {
                    panic!(
                        "expected 'cannot export a weak binding' for `{}`, got {:?}",
                        bad_export, diag.diagnostics
                    )
                });
            assert_eq!(
                &bad_export[matched.span.start as usize..matched.span.end as usize],
                expected_span_slice
            );
        }

        for (bad_scope_prefix, expected_span_slice) in [
            ("global weak g: Node? = n", "global weak"),
            ("local weak l: Node? = n", "local weak"),
            ("fn f() { local weak l: Node? = n }", "local weak"),
            ("weak global g: Node? = n", "weak global"),
            ("weak local l: Node? = n", "weak local"),
        ] {
            let (_, diag) = parse(bad_scope_prefix);
            assert!(
                diag.has_errors(),
                "expected `{}` to be rejected",
                bad_scope_prefix
            );
            let matched = diag
                .diagnostics
                .iter()
                .find(|d| {
                    d.message
                        == "weak modifier is only supported on 'let', 'const', or bare 'weak' bindings"
                })
                .unwrap_or_else(|| {
                    panic!(
                        "expected weak-prefix diagnostic for `{}`, got {:?}",
                        bad_scope_prefix, diag.diagnostics
                    )
                });
            assert_eq!(
                &bad_scope_prefix[matched.span.start as usize..matched.span.end as usize],
                expected_span_slice
            );
        }

        for bad_untyped_field in [
            "class Bad { weak mystery }",
            "class Bad { let weak mystery }",
            "class Bad { const weak mystery }",
            "class Bad { private weak mystery }",
            "class Bad { @private weak mystery }",
        ] {
            let (_, diag) = parse(bad_untyped_field);
            assert!(diag.has_errors());
            let matched = diag
                .diagnostics
                .iter()
                .find(|d| {
                    d.message == "field declaration requires a type annotation or default value"
                })
                .unwrap_or_else(|| {
                    panic!(
                        "expected missing type/default diagnostic for `{}`, got {:?}",
                        bad_untyped_field, diag.diagnostics
                    )
                });
            assert_eq!(
                &bad_untyped_field[matched.span.start as usize..matched.span.end as usize],
                "mystery"
            );
        }

        for bad_modifier_order in [
            "weak let x: Node? = n",
            "weak const x: Node? = n",
            "let weak weak x: Node? = n",
            "weak weak x: Node? = n",
            "class Bad { weak let p: Node? = none }",
            "class Bad { weak const p: Node? = none }",
            "class Bad { let weak weak p: Node? = none }",
            "class Bad { weak weak p: Node? = none }",
        ] {
            let (_, diag) = parse(bad_modifier_order);
            assert!(
                diag.has_errors(),
                "expected `{}` to produce a parse diagnostic",
                bad_modifier_order
            );
        }
    }

    #[test]
    fn parses_function_types_nullability_and_casts() {
        let src = r#"
class Task {
    callback: fn(Packet?) -> Task?
    sink: fn(int,)
    opt_cb: (fn(int) -> int)? = none
    opt_void: (fn(int))? = none

    fn execute(msg: Packet?, extra: fn() -> int) -> Task? {
        let a = (fn(int) -> int)(extra)
        let b = ((fn(int) -> int)?)(none)
        let c = (fn (x: int) -> int { return x + 1 })(5)
        return (self.callback)(msg)
    }
}
"#;
        let program = parse_ok(src);
        let TopLevelDecl::Class(cls) = &program.decls[0] else {
            panic!("expected class");
        };
        let ClassMember::Field(cb_field) = &cls.members[0] else {
            panic!("expected callback field");
        };
        let cb_ty = cb_field.type_ann.as_ref().unwrap();
        assert!(!cb_ty.nullable, "trailing ? must bind to return type, not fn");
        assert_eq!(format_type_ref(cb_ty), "fn(Packet?) -> Task?");
        assert!(cb_ty.fn_sig.as_ref().unwrap().ret.as_ref().unwrap().nullable);

        let ClassMember::Field(sink_field) = &cls.members[1] else {
            panic!("expected sink field");
        };
        assert_eq!(format_type_ref(sink_field.type_ann.as_ref().unwrap()), "fn(int)");

        let ClassMember::Field(opt_cb_field) = &cls.members[2] else {
            panic!("expected opt_cb field");
        };
        let opt_cb_ty = opt_cb_field.type_ann.as_ref().unwrap();
        assert!(opt_cb_ty.nullable);
        assert_eq!(format_type_ref(opt_cb_ty), "(fn(int) -> int)?");

        let ClassMember::Field(opt_void_field) = &cls.members[3] else {
            panic!("expected opt_void field");
        };
        let opt_void_ty = opt_void_field.type_ann.as_ref().unwrap();
        assert!(opt_void_ty.nullable);
        assert_eq!(format_type_ref(opt_void_ty), "(fn(int))?");

        let ClassMember::Method(run_m) = &cls.members[4] else {
            panic!("expected run method");
        };
        let Stmt::VarDecl(va) = &run_m.body.stmts[0] else {
            panic!("expected let a");
        };
        assert!(matches!(
            va.init.as_ref().unwrap().node,
            ExprKind::Cast { ref target_type, .. } if format_type_ref(target_type) == "fn(int) -> int"
        ));
        let Stmt::VarDecl(vb) = &run_m.body.stmts[1] else {
            panic!("expected let b");
        };
        assert!(matches!(
            vb.init.as_ref().unwrap().node,
            ExprKind::Cast { ref target_type, .. } if format_type_ref(target_type) == "(fn(int) -> int)?"
        ));
        let Stmt::VarDecl(vc) = &run_m.body.stmts[2] else {
            panic!("expected let c");
        };
        assert!(
            matches!(vc.init.as_ref().unwrap().node, ExprKind::Call { .. }),
            "immediately-invoked anonymous function must parse as call, not cast"
        );

        let let_d = r#"
fn grouped_calls(f: fn() -> int, add: fn(int, int) -> int) -> int {
    let z = (f)()
    let s = (add)(10, 32)
    let cast_nested = (int)(add(1, 2))
    return z + s + cast_nested
}
"#;
        let gprog = parse_ok(let_d);
        let TopLevelDecl::Function(gf) = &gprog.decls[0] else {
            panic!("expected function");
        };
        let Stmt::VarDecl(vz) = &gf.body.stmts[0] else {
            panic!("expected let z");
        };
        assert!(
            matches!(vz.init.as_ref().unwrap().node, ExprKind::Call { .. }),
            "0-arg grouped call (f)() must parse as call, not cast"
        );
        let Stmt::VarDecl(vs) = &gf.body.stmts[1] else {
            panic!("expected let s");
        };
        assert!(
            matches!(vs.init.as_ref().unwrap().node, ExprKind::Call { .. }),
            "multi-arg grouped call (add)(10, 32) must parse as call, not cast"
        );
        let Stmt::VarDecl(vc_nested) = &gf.body.stmts[2] else {
            panic!("expected let cast_nested");
        };
        assert!(
            matches!(vc_nested.init.as_ref().unwrap().node, ExprKind::Cast { .. }),
            "cast with nested multi-arg call (int)(add(1, 2)) must remain a cast"
        );
    }
}
