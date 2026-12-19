use crate::common::{DiagnosticBag, Pos, Span};

// ---------------------------------------------------------------------------
// Token kinds — every terminal the grammar can produce
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TokenKind {
    // -- Literals --
    IntLiteral,      // 42, 0xFF, 0b1010, 42i8, 255u8 …
    FloatLiteral,    // 3.14, 2.0f32, 1.0f64, 1.234d128 …
    HighPrecLiteral, // 1.234h1024, 3.14h4096
    CharLiteral,     // 'a', '\n'
    StringLiteral,   // "hello"

    // -- Identifiers --
    Identifier,

    // -- Keywords --
    KwConst,
    KwLet,
    KwGlobal,
    KwLocal,
    KwWeak,
    KwFrom,
    KwImport,
    KwAs,
    KwStrict,
    KwLoose,
    KwExport,
    KwExtern,
    KwIf,
    KwElif,
    KwElse,
    KwMatch,
    KwFor,
    KwWhile,
    KwRun,
    KwIn,
    KwBreak,
    KwContinue,
    KwDef,
    KwFn,
    KwFunc,
    KwClass,
    KwStruct,
    KwStructure,
    KwEnum,
    KwReturn,
    KwNew,
    KwAsync,
    KwAwait,
    KwYield,
    KwIter,
    KwTry,
    KwExcept,
    KwFinally,
    KwRaise,
    KwGiveup,
    KwAnd,
    KwOr,
    KwNot,
    KwTrue,
    KwFalse,
    KwNone,
    KwVector,
    KwSelf,

    // -- Punctuation / operators --
    Plus,        // +
    Minus,       // -
    Star,        // *
    Slash,       // /
    Percent,     // %
    Caret,       // ^  (power)
    Amp,         // &
    Pipe,        // |
    DoubleCaret, // ^^
    Tilde,       // ~
    LtLt,        // <<
    GtGt,        // >>
    AmpAmp,      // &&
    PipePipe,    // ||
    Bang,        // !
    Lt,          // <
    Gt,          // >
    LtEq,        // <=
    GtEq,        // >=
    EqEq,        // ==
    BangEq,      // !=
    EqEqEq,      // ===
    Eq,          // =
    PlusEq,      // +=
    MinusEq,     // -=
    StarEq,      // *=
    SlashEq,     // /=
    PercentEq,   // %=
    LtLtEq,      // <<=
    GtGtEq,      // >>=
    Arrow,       // ->
    FatArrow,    // =>
    Dot,         // .
    DotDot,      // ..
    DotDotDot,   // ...
    Colon,       // :
    Semicolon,   // ;
    Comma,       // ,
    At,          // @
    Question,    // ?

    LParen,   // (
    RParen,   // )
    LBracket, // [
    RBracket, // ]
    LBrace,   // {
    RBrace,   // }

    // -- Special --
    Eof,
    Error,
}

impl TokenKind {
    pub fn is_trivia(self) -> bool {
        false // we skip whitespace/comments during lexing
    }
}

// ---------------------------------------------------------------------------
// Token
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
    pub text: String,
}

impl Token {
    pub fn eof(pos: Pos) -> Self {
        Token {
            kind: TokenKind::Eof,
            span: Span::new(pos, pos),
            text: String::new(),
        }
    }
}

// ---------------------------------------------------------------------------
// Keyword table
// ---------------------------------------------------------------------------

fn keyword_kind(word: &str) -> Option<TokenKind> {
    Some(match word {
        "const" => TokenKind::KwConst,
        "let" => TokenKind::KwLet,
        "global" => TokenKind::KwGlobal,
        "local" => TokenKind::KwLocal,
        "weak" => TokenKind::KwWeak,
        "from" => TokenKind::KwFrom,
        "import" => TokenKind::KwImport,
        "as" => TokenKind::KwAs,
        "strict" => TokenKind::KwStrict,
        "loose" => TokenKind::KwLoose,
        "export" => TokenKind::KwExport,
        "extern" => TokenKind::KwExtern,
        "if" => TokenKind::KwIf,
        "elif" => TokenKind::KwElif,
        "else" => TokenKind::KwElse,
        "match" => TokenKind::KwMatch,
        "for" => TokenKind::KwFor,
        "while" => TokenKind::KwWhile,
        "run" => TokenKind::KwRun,
        "in" => TokenKind::KwIn,
        "break" => TokenKind::KwBreak,
        "continue" => TokenKind::KwContinue,
        "def" => TokenKind::KwDef,
        "fn" => TokenKind::KwFn,
        "func" => TokenKind::KwFunc,
        "class" => TokenKind::KwClass,
        "struct" => TokenKind::KwStruct,
        "structure" => TokenKind::KwStructure,
        "enum" => TokenKind::KwEnum,
        "return" => TokenKind::KwReturn,
        "new" => TokenKind::KwNew,
        "async" => TokenKind::KwAsync,
        "await" => TokenKind::KwAwait,
        "yield" => TokenKind::KwYield,
        "iter" => TokenKind::KwIter,
        "try" => TokenKind::KwTry,
        "except" => TokenKind::KwExcept,
        "finally" => TokenKind::KwFinally,
        "raise" => TokenKind::KwRaise,
        "giveup" => TokenKind::KwGiveup,
        "and" => TokenKind::KwAnd,
        "or" => TokenKind::KwOr,
        "not" => TokenKind::KwNot,
        "true" => TokenKind::KwTrue,
        "false" => TokenKind::KwFalse,
        "none" => TokenKind::KwNone,
        "vector" => TokenKind::KwVector,
        "self" => TokenKind::KwSelf,
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// Lexer
// ---------------------------------------------------------------------------

pub struct Lexer<'src> {
    source: &'src str,
    pos: usize,
    pub diagnostics: DiagnosticBag,
}

impl<'src> Lexer<'src> {
    pub fn new(source: &'src str) -> Self {
        let pos = if source.starts_with('\u{FEFF}') {
            '\u{FEFF}'.len_utf8()
        } else {
            0
        };
        Self {
            source,
            pos,
            diagnostics: DiagnosticBag::new(),
        }
    }

    /// Tokenize the entire source, returning a Vec<Token> ending with Eof.
    pub fn tokenize(mut self) -> (Vec<Token>, DiagnosticBag) {
        let mut tokens = Vec::new();
        loop {
            let tok = self.next_token();
            let is_eof = tok.kind == TokenKind::Eof;
            tokens.push(tok);
            if is_eof {
                break;
            }
        }
        (tokens, self.diagnostics)
    }

    // -- helpers --

    fn at_end(&self) -> bool {
        self.pos >= self.source.len()
    }

    fn rest(&self) -> &'src str {
        &self.source[self.pos..]
    }

    fn peek_char(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn peek_nth_char(&self, n: usize) -> Option<char> {
        self.rest().chars().nth(n)
    }

    fn advance_char(&mut self) -> Option<char> {
        let ch = self.peek_char()?;
        self.pos += ch.len_utf8();
        debug_assert!(self.source.is_char_boundary(self.pos));
        Some(ch)
    }

    fn skip_whitespace_and_comments(&mut self) {
        loop {
            // whitespace
            while matches!(self.peek_char(), Some(ch) if ch.is_ascii_whitespace()) {
                self.advance_char();
            }
            // single-line comment
            if self.peek_char() == Some('/') && self.peek_nth_char(1) == Some('/') {
                while matches!(self.peek_char(), Some(ch) if ch != '\n') {
                    self.advance_char();
                }
                continue;
            }
            // multi-line comment
            if self.peek_char() == Some('/') && self.peek_nth_char(1) == Some('*') {
                let start = self.pos as Pos;
                self.advance_char(); // /
                self.advance_char(); // *
                let mut depth = 1u32;
                while !self.at_end() && depth > 0 {
                    if self.peek_char() == Some('/') && self.peek_nth_char(1) == Some('*') {
                        self.advance_char();
                        self.advance_char();
                        depth += 1;
                    } else if self.peek_char() == Some('*') && self.peek_nth_char(1) == Some('/') {
                        self.advance_char();
                        self.advance_char();
                        depth -= 1;
                    } else {
                        self.advance_char();
                    }
                }
                if depth > 0 {
                    self.diagnostics.error(
                        Span::new(start, self.pos as Pos),
                        "unterminated multi-line comment",
                    );
                }
                continue;
            }
            break;
        }
    }

    fn text_from(&self, start: usize) -> String {
        self.source[start..self.pos].to_string()
    }

    fn span_from(&self, start: usize) -> Span {
        Span::new(start as Pos, self.pos as Pos)
    }

    // -- main dispatch --

    pub fn next_token(&mut self) -> Token {
        self.skip_whitespace_and_comments();

        let Some(ch) = self.peek_char() else {
            return Token::eof(self.pos as Pos);
        };

        let start = self.pos;

        // Identifiers and keywords
        if ch == '_' || ch.is_ascii_alphabetic() {
            return self.lex_identifier_or_keyword(start);
        }

        // Numeric literals
        if ch.is_ascii_digit() {
            return self.lex_number(start);
        }

        // Char literal
        if ch == '\'' {
            return self.lex_char(start);
        }

        // String literal
        if ch == '"' {
            return self.lex_string(start);
        }

        // Operators and punctuation
        self.lex_punctuation(start)
    }

    // -- identifier / keyword --

    fn lex_identifier_or_keyword(&mut self, start: usize) -> Token {
        while matches!(self.peek_char(), Some(ch) if ch.is_ascii_alphanumeric() || ch == '_') {
            self.advance_char();
        }
        let text = self.text_from(start);
        let kind = keyword_kind(&text).unwrap_or(TokenKind::Identifier);
        Token {
            kind,
            span: self.span_from(start),
            text,
        }
    }

    // -- numbers --

    fn lex_number(&mut self, start: usize) -> Token {
        // Check for 0b / 0x prefix
        if self.peek_char() == Some('0') {
            if matches!(self.peek_nth_char(1), Some('b' | 'B')) {
                self.advance_char(); // 0
                self.advance_char(); // b
                while matches!(self.peek_char(), Some('0' | '1' | '_')) {
                    self.advance_char();
                }
                self.eat_number_suffix(start);
                return Token {
                    kind: TokenKind::IntLiteral,
                    span: self.span_from(start),
                    text: self.text_from(start),
                };
            }
            if matches!(self.peek_nth_char(1), Some('x' | 'X')) {
                self.advance_char(); // 0
                self.advance_char(); // x
                while matches!(self.peek_char(), Some(ch) if ch.is_ascii_hexdigit() || ch == '_') {
                    self.advance_char();
                }
                self.eat_number_suffix(start);
                return Token {
                    kind: TokenKind::IntLiteral,
                    span: self.span_from(start),
                    text: self.text_from(start),
                };
            }
        }

        // Decimal digits
        while matches!(self.peek_char(), Some(ch) if ch.is_ascii_digit() || ch == '_') {
            self.advance_char();
        }

        let mut is_float = false;

        // Decimal point (but not `..` or range-like)
        if self.peek_char() == Some('.')
            && matches!(self.peek_nth_char(1), Some(ch) if ch.is_ascii_digit())
        {
            is_float = true;
            self.advance_char(); // .
            while matches!(self.peek_char(), Some(ch) if ch.is_ascii_digit() || ch == '_') {
                self.advance_char();
            }
        }

        // Scientific notation
        if matches!(self.peek_char(), Some('e' | 'E')) {
            is_float = true;
            self.advance_char();
            if matches!(self.peek_char(), Some('+' | '-')) {
                self.advance_char();
            }
            while matches!(self.peek_char(), Some(ch) if ch.is_ascii_digit()) {
                self.advance_char();
            }
        }

        // Suffix
        let kind = self.eat_number_suffix_with_hint(start, is_float);

        Token {
            kind,
            span: self.span_from(start),
            text: self.text_from(start),
        }
    }

    /// Eat optional suffix letters for int-only paths.
    fn eat_number_suffix(&mut self, _start: usize) {
        // i8, u8, i16, u16, i32, u32, i64, u64
        if matches!(self.peek_char(), Some('i' | 'u'))
            && matches!(self.peek_nth_char(1), Some(ch) if ch.is_ascii_digit())
        {
            self.advance_char();
            while matches!(self.peek_char(), Some(ch) if ch.is_ascii_digit()) {
                self.advance_char();
            }
        }
    }

    /// Eat suffix, return correct token kind.
    fn eat_number_suffix_with_hint(&mut self, _start: usize, has_dot: bool) -> TokenKind {
        let next_is_digit = matches!(self.peek_nth_char(1), Some(ch) if ch.is_ascii_digit());
        match self.peek_char() {
            // Integer suffixes: i8, u8, i16, u16, i32, u32, i64, u64
            Some('i' | 'u') if next_is_digit => {
                self.advance_char();
                while matches!(self.peek_char(), Some(ch) if ch.is_ascii_digit()) {
                    self.advance_char();
                }
                return TokenKind::IntLiteral;
            }
            // Float suffixes: f32, f64
            // Decimal suffixes: d128, d256
            Some('f' | 'd') if next_is_digit => {
                self.advance_char();
                while matches!(self.peek_char(), Some(ch) if ch.is_ascii_digit()) {
                    self.advance_char();
                }
                return TokenKind::FloatLiteral;
            }
            // High-precision suffixes: h1024, h4096
            Some('h') if next_is_digit => {
                self.advance_char();
                while matches!(self.peek_char(), Some(ch) if ch.is_ascii_digit()) {
                    self.advance_char();
                }
                return TokenKind::HighPrecLiteral;
            }
            _ => {}
        }
        if has_dot {
            TokenKind::FloatLiteral
        } else {
            TokenKind::IntLiteral
        }
    }

    // -- char literal --

    fn lex_char(&mut self, start: usize) -> Token {
        self.advance_char(); // opening '
        if self.peek_char() == Some('\\') {
            self.advance_char(); // backslash
            self.advance_char(); // escaped char
        } else if matches!(self.peek_char(), Some(ch) if ch != '\'') {
            self.advance_char(); // full Unicode scalar value
        }
        if self.peek_char() == Some('\'') {
            self.advance_char();
        } else {
            self.diagnostics
                .error(self.span_from(start), "unterminated character literal");
        }
        Token {
            kind: TokenKind::CharLiteral,
            span: self.span_from(start),
            text: self.text_from(start),
        }
    }

    // -- string literal --

    fn lex_string(&mut self, start: usize) -> Token {
        self.advance_char(); // opening "
        while let Some(ch) = self.peek_char() {
            if ch == '"' {
                break;
            }
            if ch == '\\' {
                self.advance_char(); // backslash
                self.advance_char(); // escaped char
            } else {
                // Multi-line strings and multi-byte UTF-8 are consumed one char at a time
                self.advance_char();
            }
        }
        if self.peek_char() == Some('"') {
            self.advance_char();
        } else {
            self.diagnostics
                .error(self.span_from(start), "unterminated string literal");
        }
        Token {
            kind: TokenKind::StringLiteral,
            span: self.span_from(start),
            text: self.text_from(start),
        }
    }

    // -- punctuation / operators --

    fn lex_punctuation(&mut self, start: usize) -> Token {
        let ch = self.advance_char().expect("lex_punctuation called at EOF");
        let kind = match ch {
            '+' => {
                if self.peek_char() == Some('=') {
                    self.advance_char();
                    TokenKind::PlusEq
                } else {
                    TokenKind::Plus
                }
            }
            '-' => {
                if self.peek_char() == Some('>') {
                    self.advance_char();
                    TokenKind::Arrow
                } else if self.peek_char() == Some('=') {
                    self.advance_char();
                    TokenKind::MinusEq
                } else {
                    TokenKind::Minus
                }
            }
            '*' => {
                if self.peek_char() == Some('=') {
                    self.advance_char();
                    TokenKind::StarEq
                } else {
                    TokenKind::Star
                }
            }
            '/' => {
                if self.peek_char() == Some('=') {
                    self.advance_char();
                    TokenKind::SlashEq
                } else {
                    TokenKind::Slash
                }
            }
            '%' => {
                if self.peek_char() == Some('=') {
                    self.advance_char();
                    TokenKind::PercentEq
                } else {
                    TokenKind::Percent
                }
            }
            '^' => {
                if self.peek_char() == Some('^') {
                    self.advance_char();
                    TokenKind::DoubleCaret
                } else {
                    TokenKind::Caret
                }
            }
            '&' => {
                if self.peek_char() == Some('&') {
                    self.advance_char();
                    TokenKind::AmpAmp
                } else {
                    TokenKind::Amp
                }
            }
            '|' => {
                if self.peek_char() == Some('|') {
                    self.advance_char();
                    TokenKind::PipePipe
                } else {
                    TokenKind::Pipe
                }
            }
            '~' => TokenKind::Tilde,
            '!' => {
                if self.peek_char() == Some('=') {
                    self.advance_char();
                    TokenKind::BangEq
                } else {
                    TokenKind::Bang
                }
            }
            '<' => {
                if self.peek_char() == Some('=') {
                    self.advance_char();
                    TokenKind::LtEq
                } else if self.peek_char() == Some('<') {
                    self.advance_char();
                    if self.peek_char() == Some('=') {
                        self.advance_char();
                        TokenKind::LtLtEq
                    } else {
                        TokenKind::LtLt
                    }
                } else {
                    TokenKind::Lt
                }
            }
            '>' => {
                if self.peek_char() == Some('=') {
                    self.advance_char();
                    TokenKind::GtEq
                } else if self.peek_char() == Some('>') {
                    self.advance_char();
                    if self.peek_char() == Some('=') {
                        self.advance_char();
                        TokenKind::GtGtEq
                    } else {
                        TokenKind::GtGt
                    }
                } else {
                    TokenKind::Gt
                }
            }
            '=' => {
                if self.peek_char() == Some('=') {
                    self.advance_char();
                    if self.peek_char() == Some('=') {
                        self.advance_char();
                        TokenKind::EqEqEq
                    } else {
                        TokenKind::EqEq
                    }
                } else if self.peek_char() == Some('>') {
                    self.advance_char();
                    TokenKind::FatArrow
                } else {
                    TokenKind::Eq
                }
            }
            '.' => {
                if self.peek_char() == Some('.') && self.peek_nth_char(1) == Some('.') {
                    self.advance_char();
                    self.advance_char();
                    TokenKind::DotDotDot
                } else if self.peek_char() == Some('.') {
                    self.advance_char();
                    TokenKind::DotDot
                } else {
                    TokenKind::Dot
                }
            }
            ':' => TokenKind::Colon,
            ';' => TokenKind::Semicolon,
            ',' => TokenKind::Comma,
            '@' => TokenKind::At,
            '?' => TokenKind::Question,
            '(' => TokenKind::LParen,
            ')' => TokenKind::RParen,
            '[' => TokenKind::LBracket,
            ']' => TokenKind::RBracket,
            '{' => TokenKind::LBrace,
            '}' => TokenKind::RBrace,
            _ => {
                self.diagnostics.error(
                    self.span_from(start),
                    format!("unexpected character: {:?}", ch),
                );
                TokenKind::Error
            }
        };

        Token {
            kind,
            span: self.span_from(start),
            text: self.text_from(start),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lex(src: &str) -> Vec<TokenKind> {
        let lexer = Lexer::new(src);
        let (tokens, _) = lexer.tokenize();
        tokens.iter().map(|t| t.kind).collect()
    }

    #[test]
    fn keywords() {
        assert_eq!(
            lex("let const def func class"),
            vec![
                TokenKind::KwLet,
                TokenKind::KwConst,
                TokenKind::KwDef,
                TokenKind::KwFunc,
                TokenKind::KwClass,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn int_literals() {
        assert_eq!(lex("0"), vec![TokenKind::IntLiteral, TokenKind::Eof]);
        assert_eq!(lex("42i8"), vec![TokenKind::IntLiteral, TokenKind::Eof]);
        assert_eq!(lex("0xFF"), vec![TokenKind::IntLiteral, TokenKind::Eof]);
        assert_eq!(lex("0b1010"), vec![TokenKind::IntLiteral, TokenKind::Eof]);
    }

    #[test]
    fn float_literals() {
        assert_eq!(lex("3.14"), vec![TokenKind::FloatLiteral, TokenKind::Eof]);
        assert_eq!(lex("2.0f32"), vec![TokenKind::FloatLiteral, TokenKind::Eof]);
    }

    #[test]
    fn operators() {
        assert_eq!(
            lex("+ - * / % ^ && || ! == != === <= >= << >>"),
            vec![
                TokenKind::Plus,
                TokenKind::Minus,
                TokenKind::Star,
                TokenKind::Slash,
                TokenKind::Percent,
                TokenKind::Caret,
                TokenKind::AmpAmp,
                TokenKind::PipePipe,
                TokenKind::Bang,
                TokenKind::EqEq,
                TokenKind::BangEq,
                TokenKind::EqEqEq,
                TokenKind::LtEq,
                TokenKind::GtEq,
                TokenKind::LtLt,
                TokenKind::GtGt,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn string_and_char() {
        assert_eq!(
            lex(r#""hello" 'a'"#),
            vec![
                TokenKind::StringLiteral,
                TokenKind::CharLiteral,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn comments_skipped() {
        assert_eq!(
            lex("42 // this is a comment\n43"),
            vec![TokenKind::IntLiteral, TokenKind::IntLiteral, TokenKind::Eof]
        );
        assert_eq!(
            lex("42 /* block */ 43"),
            vec![TokenKind::IntLiteral, TokenKind::IntLiteral, TokenKind::Eof]
        );
    }

    fn assert_all_spans_valid_utf8(src: &str, tokens: &[Token], diag: &DiagnosticBag) {
        for tok in tokens {
            let start = tok.span.start as usize;
            let end = tok.span.end as usize;
            assert!(start <= end && end <= src.len());
            assert!(src.is_char_boundary(start));
            assert!(src.is_char_boundary(end));
            assert_eq!(&src[start..end], tok.text);
        }
        for d in &diag.diagnostics {
            let start = d.span.start as usize;
            let end = d.span.end as usize;
            assert!(start <= end && end <= src.len());
            assert!(src.is_char_boundary(start));
            assert!(src.is_char_boundary(end));
        }
    }

    #[test]
    fn leading_utf8_bom() {
        let src = "\u{FEFF}let x = 1;";
        let (tokens, diag) = Lexer::new(src).tokenize();
        assert!(!diag.has_errors());
        assert_all_spans_valid_utf8(src, &tokens, &diag);
        assert_eq!(
            tokens.iter().map(|t| t.kind).collect::<Vec<_>>(),
            vec![
                TokenKind::KwLet,
                TokenKind::Identifier,
                TokenKind::Eq,
                TokenKind::IntLiteral,
                TokenKind::Semicolon,
                TokenKind::Eof,
            ]
        );
        // Byte spans match untouched `source` (`\u{FEFF}` is 3 bytes).
        assert_eq!(tokens[0].span, Span::new(3, 6));
        assert_eq!(tokens[0].text, "let");

        // BOM-only source produces Eof at byte 3 with no errors.
        let bom_only = "\u{FEFF}";
        let (bom_tokens, bom_diag) = Lexer::new(bom_only).tokenize();
        assert!(!bom_diag.has_errors());
        assert_eq!(bom_tokens, vec![Token::eof(3)]);

        // Diagnostic rendering on BOM-prefixed source aligns line 1 col and strips BOM.
        let err_src = "\u{FEFF}let $ = 1;";
        let (_, err_diag) = Lexer::new(err_src).tokenize();
        assert_eq!(
            err_diag.format(err_src, "bom.tq"),
            "bom.tq:1:5: error: unexpected character: '$'\n  let $ = 1;\n      ^\n"
        );
    }

    #[test]
    fn utf8_in_line_and_nested_block_comments() {
        let src = "// 单行注释 π 🚀\n42 /* 外层 π /* 内层 中文 🚀 */ 结尾 */ 43";
        let (tokens, diag) = Lexer::new(src).tokenize();
        assert!(!diag.has_errors());
        assert_all_spans_valid_utf8(src, &tokens, &diag);
        assert_eq!(
            tokens.iter().map(|t| t.kind).collect::<Vec<_>>(),
            vec![TokenKind::IntLiteral, TokenKind::IntLiteral, TokenKind::Eof]
        );
        assert_eq!(tokens[0].text, "42");
        assert_eq!(tokens[1].text, "43");

        // Unterminated nested block comment containing multi-byte UTF-8 reports clean error.
        let unclosed = "42 /* 未闭合 🚀 /* 嵌套 π";
        let (u_tokens, u_diag) = Lexer::new(unclosed).tokenize();
        assert_all_spans_valid_utf8(unclosed, &u_tokens, &u_diag);
        assert_eq!(u_diag.diagnostics.len(), 1);
        assert_eq!(
            u_diag.diagnostics[0].message,
            "unterminated multi-line comment"
        );
    }

    #[test]
    fn multibyte_char_literals() {
        let src = r#"'π' '中' '🚀' '\n' '\π'"#;
        let (tokens, diag) = Lexer::new(src).tokenize();
        assert!(!diag.has_errors());
        assert_all_spans_valid_utf8(src, &tokens, &diag);
        assert_eq!(
            tokens.iter().map(|t| t.kind).collect::<Vec<_>>(),
            vec![
                TokenKind::CharLiteral,
                TokenKind::CharLiteral,
                TokenKind::CharLiteral,
                TokenKind::CharLiteral,
                TokenKind::CharLiteral,
                TokenKind::Eof,
            ]
        );
        assert_eq!(tokens[0].text, "'π'");
        assert_eq!(tokens[1].text, "'中'");
        assert_eq!(tokens[2].text, "'🚀'");
        assert_eq!(tokens[3].text, r"'\n'");
        assert_eq!(tokens[4].text, r"'\π'");
    }

    #[test]
    fn unterminated_multibyte_char_and_string_literals() {
        for bad_char in ["'π", "'中", "'🚀", r"'\π"] {
            let (tokens, diag) = Lexer::new(bad_char).tokenize();
            assert_all_spans_valid_utf8(bad_char, &tokens, &diag);
            assert_eq!(
                tokens.iter().map(|t| t.kind).collect::<Vec<_>>(),
                vec![TokenKind::CharLiteral, TokenKind::Eof]
            );
            assert_eq!(diag.diagnostics.len(), 1);
            assert_eq!(
                diag.diagnostics[0].message,
                "unterminated character literal"
            );
        }

        for bad_str in ["\"未闭合字符串 π 🚀", "\"escape \\π"] {
            let (tokens, diag) = Lexer::new(bad_str).tokenize();
            assert_all_spans_valid_utf8(bad_str, &tokens, &diag);
            assert_eq!(
                tokens.iter().map(|t| t.kind).collect::<Vec<_>>(),
                vec![TokenKind::StringLiteral, TokenKind::Eof]
            );
            assert_eq!(diag.diagnostics.len(), 1);
            assert_eq!(diag.diagnostics[0].message, "unterminated string literal");
        }
    }

    #[test]
    fn non_ascii_identifier_and_punctuation_diagnostics() {
        let src = "let α = 1；";
        let (tokens, diag) = Lexer::new(src).tokenize();
        assert_all_spans_valid_utf8(src, &tokens, &diag);
        assert_eq!(
            tokens.iter().map(|t| t.kind).collect::<Vec<_>>(),
            vec![
                TokenKind::KwLet,
                TokenKind::Error,
                TokenKind::Eq,
                TokenKind::IntLiteral,
                TokenKind::Error,
                TokenKind::Eof,
            ]
        );
        assert_eq!(diag.diagnostics.len(), 2);
        assert_eq!(diag.diagnostics[0].message, "unexpected character: 'α'");
        assert_eq!(
            diag.diagnostics[0].span,
            Span::new(4, (4 + 'α'.len_utf8()) as Pos)
        );
        assert_eq!(diag.diagnostics[1].message, "unexpected character: '；'");

        // Multi-char CJK identifier and mid-file stray BOM produce clean per-char diagnostics.
        let cjk_and_stray_bom = "let 变量\u{FEFF} = 1;";
        let (tokens2, diag2) = Lexer::new(cjk_and_stray_bom).tokenize();
        assert_all_spans_valid_utf8(cjk_and_stray_bom, &tokens2, &diag2);
        assert_eq!(diag2.diagnostics.len(), 3);
        assert_eq!(diag2.diagnostics[0].message, "unexpected character: '变'");
        assert_eq!(diag2.diagnostics[1].message, "unexpected character: '量'");
        assert_eq!(
            diag2.diagnostics[2].message,
            "unexpected character: '\\u{feff}'"
        );
    }

    #[test]
    fn short_decl_keywords_and_non_keyword_type_names() {
        assert_eq!(
            lex("fn struct enum"),
            vec![
                TokenKind::KwFn,
                TokenKind::KwStruct,
                TokenKind::KwEnum,
                TokenKind::Eof,
            ]
        );

        // Type names must remain ordinary identifiers so builtin calls like
        // `int(x)` / `float(x)` / `str(x)` and legacy `Const.bool` / `Dataset.list` work.
        for ident in [
            "int", "i64", "float", "f64", "bool", "str", "string", "list", "vec", "dict", "tuple",
            "tensor",
        ] {
            assert_eq!(
                lex(ident),
                vec![TokenKind::Identifier, TokenKind::Eof],
                "`{}` must lex as Identifier",
                ident
            );
        }
    }

    #[test]
    fn range_and_ellipsis_tokens() {
        let src_ident = "0..n";
        let (toks_ident, diag_ident) = Lexer::new(src_ident).tokenize();
        assert!(!diag_ident.has_errors());
        assert_all_spans_valid_utf8(src_ident, &toks_ident, &diag_ident);
        assert_eq!(
            toks_ident.iter().map(|t| t.kind).collect::<Vec<_>>(),
            vec![
                TokenKind::IntLiteral,
                TokenKind::DotDot,
                TokenKind::Identifier,
                TokenKind::Eof,
            ]
        );
        assert_eq!(toks_ident[0].text, "0");
        assert_eq!(toks_ident[1].text, "..");
        assert_eq!(toks_ident[2].text, "n");

        let src_ints = "0..10";
        let (toks_ints, diag_ints) = Lexer::new(src_ints).tokenize();
        assert!(!diag_ints.has_errors());
        assert_all_spans_valid_utf8(src_ints, &toks_ints, &diag_ints);
        assert_eq!(
            toks_ints.iter().map(|t| t.kind).collect::<Vec<_>>(),
            vec![
                TokenKind::IntLiteral,
                TokenKind::DotDot,
                TokenKind::IntLiteral,
                TokenKind::Eof,
            ]
        );
        assert_eq!(toks_ints[0].text, "0");
        assert_eq!(toks_ints[1].text, "..");
        assert_eq!(toks_ints[2].text, "10");

        assert_eq!(
            lex("... .. ."),
            vec![
                TokenKind::DotDotDot,
                TokenKind::DotDot,
                TokenKind::Dot,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn compound_assignment_operators() {
        let src = "+= -= *= /= %= <<= >>= -> << >> =";
        let (tokens, diag) = Lexer::new(src).tokenize();
        assert!(!diag.has_errors());
        assert_all_spans_valid_utf8(src, &tokens, &diag);
        assert_eq!(
            tokens.iter().map(|t| t.kind).collect::<Vec<_>>(),
            vec![
                TokenKind::PlusEq,
                TokenKind::MinusEq,
                TokenKind::StarEq,
                TokenKind::SlashEq,
                TokenKind::PercentEq,
                TokenKind::LtLtEq,
                TokenKind::GtGtEq,
                TokenKind::Arrow,
                TokenKind::LtLt,
                TokenKind::GtGt,
                TokenKind::Eq,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn weak_keyword_and_case_sensitive_identifiers() {
        let src = "weak parent: TreeNode? = none\nlet weak prev = curr\nconst weak root = curr";
        let (tokens, diag) = Lexer::new(src).tokenize();
        assert!(!diag.has_errors());
        assert_all_spans_valid_utf8(src, &tokens, &diag);
        assert_eq!(tokens[0].kind, TokenKind::KwWeak);
        assert_eq!(tokens[0].text, "weak");
        assert_eq!(tokens[0].span, Span::new(0, 4));
        assert_eq!(
            lex("weak let weak const weak"),
            vec![
                TokenKind::KwWeak,
                TokenKind::KwLet,
                TokenKind::KwWeak,
                TokenKind::KwConst,
                TokenKind::KwWeak,
                TokenKind::Eof,
            ]
        );

        for ident in ["Weak", "WEAK", "weakness", "is_weak", "_weak", "weak_ref"] {
            assert_eq!(
                lex(ident),
                vec![TokenKind::Identifier, TokenKind::Eof],
                "`{}` must lex as Identifier",
                ident
            );
        }
    }
}
