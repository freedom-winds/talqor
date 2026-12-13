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
    let mut parser = Parser::new(tokens, &mut diag);
    let program = parser.parse_program();
    (program, diag)
}

// ---------------------------------------------------------------------------
// Parser
// ---------------------------------------------------------------------------

pub struct Parser<'d> {
    tokens: Vec<Token>,
    pos: usize,
    diag: &'d mut DiagnosticBag,
}

impl<'d> Parser<'d> {
    pub fn new(tokens: Vec<Token>, diag: &'d mut DiagnosticBag) -> Self {
        Self {
            tokens,
            pos: 0,
            diag,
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
            TokenKind::KwExport => Some(TopLevelDecl::Export(self.parse_export())),
            TokenKind::KwLet | TokenKind::KwConst | TokenKind::KwGlobal | TokenKind::KwLocal => {
                Some(TopLevelDecl::VarDecl(self.parse_var_decl()))
            }
            TokenKind::KwDef => self.parse_def_decl(annotations),
            TokenKind::KwAsync => self.parse_async_decl(annotations),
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
            self.expect(TokenKind::Semicolon);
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
            self.expect(TokenKind::Semicolon);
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
            if self.at(TokenKind::Semicolon) || self.at(TokenKind::KwAs) {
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
        self.expect(TokenKind::Semicolon);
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
            TokenKind::KwFunc => Some(TopLevelDecl::Function(self.parse_function_decl(
                annotations,
                false,
                start,
            ))),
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
        self.expect(TokenKind::KwDef);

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
        self.advance(); // func
        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);
        self.expect(TokenKind::LParen);
        let params = self.parse_param_list();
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
            name,
            params,
            return_type,
            body,
            span,
        }
    }

    /// Parses `extern "C" def func name(params) -> return_type;`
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

        self.expect(TokenKind::KwDef);
        self.expect(TokenKind::KwFunc);

        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);

        self.expect(TokenKind::LParen);
        let params = self.parse_param_list();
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

        self.expect(TokenKind::Semicolon);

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
        let params = self.parse_param_list();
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
        let mut segments = Vec::new();
        let tok = self.expect_type_segment();
        segments.push(Spanned::new(tok.text, tok.span));
        while self.eat(TokenKind::Dot).is_some() {
            let tok = self.expect_type_segment();
            segments.push(Spanned::new(tok.text, tok.span));
        }
        let nullable = self.eat(TokenKind::Question).is_some();
        let span = self.span_from(start);
        TypeRef {
            segments,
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
    // Class declarations
    // -----------------------------------------------------------------------

    fn parse_class_decl(&mut self, annotations: Vec<Annotation>, start: Pos) -> ClassDecl {
        self.advance(); // class
        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);
        self.expect(TokenKind::LBrace);
        let mut members = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let member_anns = self.parse_annotations();
            if self.at(TokenKind::KwLet) || self.at(TokenKind::KwConst) {
                members.push(ClassMember::Field(self.parse_field_decl(member_anns)));
            } else if self.at(TokenKind::KwDef) {
                let m_start = self.current_pos();
                self.advance(); // def
                if self.at(TokenKind::KwFunc) {
                    members.push(ClassMember::Method(self.parse_function_decl(
                        member_anns,
                        false,
                        m_start,
                    )));
                } else {
                    self.diag
                        .error(self.peek().span, "expected 'func' in class body");
                    self.advance();
                }
            } else if self.at(TokenKind::KwAsync) {
                let m_start = self.current_pos();
                self.advance(); // async
                self.expect(TokenKind::KwDef);
                if self.at(TokenKind::KwFunc) {
                    members.push(ClassMember::Method(self.parse_function_decl(
                        member_anns,
                        true,
                        m_start,
                    )));
                } else {
                    self.diag.error(
                        self.peek().span,
                        "expected 'func' after 'async def' in class body",
                    );
                    self.advance();
                }
            } else {
                let tok = self.advance();
                self.diag.error(tok.span, "unexpected token in class body");
            }
        }
        self.expect(TokenKind::RBrace);
        let span = self.span_from(start);
        ClassDecl {
            annotations,
            name,
            members,
            span,
        }
    }

    // -----------------------------------------------------------------------
    // Structure declarations
    // -----------------------------------------------------------------------

    fn parse_structure_decl(&mut self, annotations: Vec<Annotation>, start: Pos) -> StructureDecl {
        self.advance(); // structure
        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);
        self.expect(TokenKind::LBrace);
        let mut members = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let member_anns = self.parse_annotations();
            if self.at(TokenKind::KwLet) || self.at(TokenKind::KwConst) {
                members.push(StructureMember::Field(self.parse_field_decl(member_anns)));
            } else if self.at(TokenKind::KwDef) {
                let m_start = self.current_pos();
                self.advance(); // def
                if self.at(TokenKind::KwFunc) {
                    members.push(StructureMember::Method(self.parse_function_decl(
                        member_anns,
                        false,
                        m_start,
                    )));
                } else {
                    self.diag
                        .error(self.peek().span, "expected 'func' in structure body");
                    self.advance();
                }
            } else {
                let tok = self.advance();
                self.diag
                    .error(tok.span, "unexpected token in structure body");
            }
        }
        self.expect(TokenKind::RBrace);
        let span = self.span_from(start);
        StructureDecl {
            annotations,
            name,
            members,
            span,
        }
    }

    // -----------------------------------------------------------------------
    // Field declarations (shared by class / structure)
    // -----------------------------------------------------------------------

    fn parse_field_decl(&mut self, annotations: Vec<Annotation>) -> FieldDecl {
        let start = self.current_pos();
        let mutable = if self.eat(TokenKind::KwLet).is_some() {
            true
        } else {
            self.expect(TokenKind::KwConst);
            false
        };
        let name_tok = self.expect(TokenKind::Identifier);
        let name = Spanned::new(name_tok.text, name_tok.span);
        self.expect(TokenKind::Colon);
        let type_ann = self.parse_type_ref();
        let default = if self.eat(TokenKind::Eq).is_some() {
            Some(self.parse_expr())
        } else {
            None
        };
        self.expect(TokenKind::Semicolon);
        let span = self.span_from(start);
        FieldDecl {
            annotations,
            mutable,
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
        let prefix = match self.peek_kind() {
            TokenKind::KwLet => {
                self.advance();
                VarPrefix::Let
            }
            TokenKind::KwConst => {
                self.advance();
                VarPrefix::Const
            }
            TokenKind::KwGlobal => {
                self.advance();
                VarPrefix::Global
            }
            TokenKind::KwLocal => {
                self.advance();
                VarPrefix::Local
            }
            _ => {
                self.diag
                    .error(self.peek().span, "expected variable keyword");
                self.advance();
                VarPrefix::Let
            }
        };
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
        self.expect(TokenKind::Semicolon);
        let span = self.span_from(start);
        VarDeclStmt {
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
        let mut stmts = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            match self.parse_stmt() {
                Some(s) => stmts.push(s),
                None => {
                    let tok = self.advance();
                    self.diag.error(
                        tok.span,
                        format!("unexpected token in block: {:?}", tok.kind),
                    );
                }
            }
        }
        self.expect(TokenKind::RBrace);
        let span = self.span_from(start);
        Block { stmts, span }
    }

    fn parse_stmt(&mut self) -> Option<Stmt> {
        match self.peek_kind() {
            TokenKind::KwLet | TokenKind::KwConst | TokenKind::KwGlobal | TokenKind::KwLocal => {
                Some(Stmt::VarDecl(self.parse_var_decl()))
            }
            TokenKind::KwIf => Some(Stmt::If(self.parse_if_stmt())),
            TokenKind::KwWhile => Some(Stmt::While(self.parse_while_stmt())),
            TokenKind::KwFor => Some(Stmt::For(self.parse_for_stmt())),
            TokenKind::KwBreak => {
                let tok = self.advance();
                self.expect(TokenKind::Semicolon);
                Some(Stmt::Break(tok.span))
            }
            TokenKind::KwContinue => {
                let tok = self.advance();
                self.expect(TokenKind::Semicolon);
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
        self.expect(TokenKind::LParen);
        let condition = self.parse_expr();
        self.expect(TokenKind::RParen);
        let body = self.parse_block();

        let mut elif_clauses = Vec::new();
        while self.at(TokenKind::KwElif) {
            let elif_start = self.current_pos();
            self.advance(); // elif
            self.expect(TokenKind::LParen);
            let elif_cond = self.parse_expr();
            self.expect(TokenKind::RParen);
            let elif_body = self.parse_block();
            let elif_span = self.span_from(elif_start);
            elif_clauses.push(ElifClause {
                condition: elif_cond,
                body: elif_body,
                span: elif_span,
            });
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

    fn parse_while_stmt(&mut self) -> WhileStmt {
        let start = self.current_pos();
        self.advance(); // while
        self.expect(TokenKind::LParen);
        let condition = self.parse_expr();
        self.expect(TokenKind::RParen);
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
        let iterable = self.parse_expr();
        self.expect(TokenKind::KwRun);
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
        let value = if !self.at(TokenKind::Semicolon) {
            Some(self.parse_expr())
        } else {
            None
        };
        self.expect(TokenKind::Semicolon);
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
            let exception_type = self.parse_type_ref();
            let name = if self.at(TokenKind::Identifier) {
                let tok = self.advance();
                Some(Spanned::new(tok.text, tok.span))
            } else {
                None
            };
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
        self.expect(TokenKind::Semicolon);
        let span = self.span_from(start);
        RaiseStmt { expr, span }
    }

    fn parse_giveup_stmt(&mut self) -> GiveupStmt {
        let start = self.current_pos();
        self.advance(); // giveup
        let expr = self.parse_expr();
        self.expect(TokenKind::Semicolon);
        let span = self.span_from(start);
        GiveupStmt { expr, span }
    }

    fn parse_yield_stmt(&mut self) -> YieldStmt {
        let start = self.current_pos();
        self.advance(); // yield
        let expr = self.parse_expr();
        self.expect(TokenKind::Semicolon);
        let span = self.span_from(start);
        YieldStmt { expr, span }
    }

    /// Parse an expression statement or an assignment statement.
    fn parse_expr_or_assign_stmt(&mut self) -> Option<Stmt> {
        let start = self.current_pos();
        let expr = self.parse_expr();
        if self.eat(TokenKind::Eq).is_some() {
            let value = self.parse_expr();
            self.expect(TokenKind::Semicolon);
            let span = self.span_from(start);
            Some(Stmt::Assign(AssignStmt {
                target: expr,
                value,
                span,
            }))
        } else {
            self.expect(TokenKind::Semicolon);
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
            // Unary operators (level 2: tighter than `^` at 23/22, looser than postfix at 27)
            TokenKind::Minus => {
                self.advance();
                let operand = self.parse_pratt(24);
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
                let operand = self.parse_pratt(24);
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
                let operand = self.parse_pratt(24);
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
                let operand = self.parse_pratt(24);
                let span = self.span_from(start);
                Box::new(Spanned::new(ExprKind::Await(operand), span))
            }

            // new Type(args)
            TokenKind::KwNew => {
                self.advance();
                let type_ref = self.parse_type_ref();
                self.expect(TokenKind::LParen);
                let args = self.parse_argument_list();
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
                // Only if the identifier starts with uppercase (convention for types)
                // AND next token is { AND it looks like field:value (not a block)
                if self.at(TokenKind::LBrace) && self.looks_like_struct_literal() {
                    let segments = vec![ident];
                    // could be Foo.Bar { ... } if we already consumed Foo
                    self.expect(TokenKind::LBrace);
                    let fields = self.parse_struct_literal_fields();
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

            // List literal: [a, b, c]
            TokenKind::LBracket => {
                self.advance();
                let mut elements = Vec::new();
                if !self.at(TokenKind::RBracket) {
                    elements.push(self.parse_expr());
                    while self.eat(TokenKind::Comma).is_some() {
                        if self.at(TokenKind::RBracket) {
                            break;
                        }
                        elements.push(self.parse_expr());
                    }
                }
                self.expect(TokenKind::RBracket);
                let span = self.span_from(start);
                Box::new(Spanned::new(ExprKind::ListLiteral(elements), span))
            }

            // Dict literal: { key: value, ... }
            TokenKind::LBrace => {
                self.advance();
                let mut entries = Vec::new();
                if !self.at(TokenKind::RBrace) {
                    entries.push(self.parse_dict_entry());
                    while self.eat(TokenKind::Comma).is_some() {
                        if self.at(TokenKind::RBrace) {
                            break;
                        }
                        entries.push(self.parse_dict_entry());
                    }
                }
                self.expect(TokenKind::RBrace);
                let span = self.span_from(start);
                Box::new(Spanned::new(ExprKind::DictLiteral(entries), span))
            }

            // vector[a, b, c]
            TokenKind::KwVector => {
                self.advance();
                self.expect(TokenKind::LBracket);
                let mut elements = Vec::new();
                if !self.at(TokenKind::RBracket) {
                    elements.push(self.parse_expr());
                    while self.eat(TokenKind::Comma).is_some() {
                        if self.at(TokenKind::RBracket) {
                            break;
                        }
                        elements.push(self.parse_expr());
                    }
                }
                self.expect(TokenKind::RBracket);
                let span = self.span_from(start);
                Box::new(Spanned::new(ExprKind::VectorLiteral(elements), span))
            }

            // Anonymous function: def func (...) -> T { ... }
            // or: async def func (...) -> T { ... }
            TokenKind::KwDef => self.parse_anon_function(start, false),
            TokenKind::KwAsync => {
                self.advance(); // async
                if self.at(TokenKind::KwDef) {
                    self.parse_anon_function(start, true)
                } else {
                    self.diag.error(
                        self.peek().span,
                        "expected 'def' after 'async' in expression",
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
            let params = self.parse_arrow_params();
            self.expect(TokenKind::RParen);
            self.expect(TokenKind::FatArrow);
            let body = self.parse_expr();
            let span = self.span_from(start);
            return Box::new(Spanned::new(ExprKind::ArrowFunction { params, body }, span));
        }

        let first = self.parse_expr();

        // Single element with trailing comma = tuple
        if self.eat(TokenKind::Comma).is_some() {
            let mut elems = vec![first];
            if !self.at(TokenKind::RParen) {
                elems.push(self.parse_expr());
                while self.eat(TokenKind::Comma).is_some() {
                    if self.at(TokenKind::RParen) {
                        break;
                    }
                    elems.push(self.parse_expr());
                }
            }
            self.expect(TokenKind::RParen);
            let span = self.span_from(start);
            return Box::new(Spanned::new(ExprKind::TupleLiteral(elems), span));
        }

        // Single grouped expression
        self.expect(TokenKind::RParen);

        // Check for cast: (Type)(expr) — if followed by (
        // We detect this if the inner expression is just an identifier with dots (a type path)
        if self.at(TokenKind::LParen) {
            if let ExprKind::Ident(ref name) = first.node {
                // Looks like a cast: (TypeName)(expr)
                let type_ref = TypeRef {
                    segments: vec![Spanned::new(name.clone(), first.span)],
                    nullable: false,
                    span: first.span,
                };
                self.advance(); // (
                let inner = self.parse_expr();
                self.expect(TokenKind::RParen);
                let span = self.span_from(start);
                return Box::new(Spanned::new(
                    ExprKind::Cast {
                        target_type: type_ref,
                        expr: inner,
                    },
                    span,
                ));
            }
            if let ExprKind::MemberAccess {
                object: _,
                field: _,
            } = first.node
            {
                // e.g. (Number.float64)(a) — reconstruct type path
                if let Some(segments) = self.expr_to_type_segments(&first) {
                    let type_ref = TypeRef {
                        segments,
                        nullable: false,
                        span: first.span,
                    };
                    self.advance(); // (
                    let inner = self.parse_expr();
                    self.expect(TokenKind::RParen);
                    let span = self.span_from(start);
                    return Box::new(Spanned::new(
                        ExprKind::Cast {
                            target_type: type_ref,
                            expr: inner,
                        },
                        span,
                    ));
                }
            }
        }

        let span = self.span_from(start);
        Box::new(Spanned::new(ExprKind::Grouped(first), span))
    }

    /// Try to extract type path segments from a member-access chain expression.
    fn expr_to_type_segments(&self, expr: &Spanned<ExprKind>) -> Option<Vec<Spanned<String>>> {
        match &expr.node {
            ExprKind::Ident(name) => Some(vec![Spanned::new(name.clone(), expr.span)]),
            ExprKind::MemberAccess { object, field } => {
                let mut segs = self.expr_to_type_segments(object)?;
                segs.push(field.clone());
                Some(segs)
            }
            _ => None,
        }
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
        self.advance(); // def
        self.expect(TokenKind::KwFunc);
        self.expect(TokenKind::LParen);
        let params = self.parse_param_list();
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
        // Must be higher than any infix bp (max is power at 23).
        match self.peek_kind() {
            TokenKind::LParen => Some(27),   // call
            TokenKind::LBracket => Some(27), // index
            TokenKind::Dot => Some(27),      // member access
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
                let args = self.parse_argument_list();
                self.expect(TokenKind::RParen);
                let span = self.span_from(start_pos);
                Box::new(Spanned::new(ExprKind::Call { callee: lhs, args }, span))
            }
            TokenKind::LBracket => {
                self.advance(); // [
                let index = self.parse_index_or_slice();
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
        Some(match self.peek_kind() {
            // Level 15: = (assignment, right-assoc)
            // Handled separately in parse_expr_or_assign_stmt, not here.
            // But we still need it for expression-level assignment
            // Actually, assignments are statements, not expression-level in Talqor.
            // We skip = here.

            // Level 14: => (arrow, right-assoc) — handled in paren_expr
            // TokenKind::FatArrow => (1, 0),

            // Level 13: || / or (left-assoc)
            TokenKind::PipePipe | TokenKind::KwOr => (2, 3),

            // Level 12: && / and (left-assoc)
            TokenKind::AmpAmp | TokenKind::KwAnd => (4, 5),

            // Level 11: == != === (left-assoc)
            TokenKind::EqEq | TokenKind::BangEq | TokenKind::EqEqEq => (6, 7),

            // Level 10: < > <= >= (left-assoc)
            TokenKind::Lt | TokenKind::Gt | TokenKind::LtEq | TokenKind::GtEq => (8, 9),

            // Level 9: | (bitwise or, left-assoc)
            TokenKind::Pipe => (10, 11),

            // Level 8: ^^ (bitwise xor, left-assoc)
            TokenKind::DoubleCaret => (12, 13),

            // Level 7: & (bitwise and, left-assoc)
            TokenKind::Amp => (14, 15),

            // Level 6: << >> (shift, left-assoc)
            TokenKind::LtLt | TokenKind::GtGt => (16, 17),

            // Level 5: + - (add, left-assoc)
            TokenKind::Plus | TokenKind::Minus => (18, 19),

            // Level 4: * / % (mul, left-assoc)
            TokenKind::Star | TokenKind::Slash | TokenKind::Percent => (20, 21),

            // Level 3: ^ (power, right-assoc)
            TokenKind::Caret => (23, 22),

            _ => return None,
        })
    }

    fn parse_infix(&mut self, lhs: Expr, r_bp: u8) -> Expr {
        let start_pos = lhs.span.start;
        let op_tok = self.advance();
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
}
