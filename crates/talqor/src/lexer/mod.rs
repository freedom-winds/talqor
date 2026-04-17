use crate::common::{DiagnosticBag, Pos, Span};

// ---------------------------------------------------------------------------
// Token kinds — every terminal the grammar can produce
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TokenKind {
    // -- Literals --
    IntLiteral,       // 42, 0xFF, 0b1010, 42i8, 255u8 …
    FloatLiteral,     // 3.14, 2.0f32, 1.0f64, 1.234d128 …
    HighPrecLiteral,  // 1.234h1024, 3.14h4096
    CharLiteral,      // 'a', '\n'
    StringLiteral,    // "hello"

    // -- Identifiers --
    Identifier,

    // -- Keywords --
    KwConst,
    KwLet,
    KwGlobal,
    KwLocal,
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
    KwFor,
    KwWhile,
    KwRun,
    KwIn,
    KwBreak,
    KwContinue,
    KwDef,
    KwFunc,
    KwClass,
    KwStructure,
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
    Plus,         // +
    Minus,        // -
    Star,         // *
    Slash,        // /
    Percent,      // %
    Caret,        // ^  (power)
    Amp,          // &
    Pipe,         // |
    DoubleCaret,  // ^^
    Tilde,        // ~
    LtLt,         // <<
    GtGt,         // >>
    AmpAmp,       // &&
    PipePipe,     // ||
    Bang,         // !
    Lt,           // <
    Gt,           // >
    LtEq,        // <=
    GtEq,        // >=
    EqEq,        // ==
    BangEq,       // !=
    EqEqEq,      // ===
    Eq,           // =
    Arrow,        // ->
    FatArrow,     // =>
    Dot,          // .
    DotDotDot,    // ...
    Colon,        // :
    Semicolon,    // ;
    Comma,        // ,
    At,           // @
    Question,     // ?

    LParen,       // (
    RParen,       // )
    LBracket,     // [
    RBracket,     // ]
    LBrace,       // {
    RBrace,       // }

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
        "for" => TokenKind::KwFor,
        "while" => TokenKind::KwWhile,
        "run" => TokenKind::KwRun,
        "in" => TokenKind::KwIn,
        "break" => TokenKind::KwBreak,
        "continue" => TokenKind::KwContinue,
        "def" => TokenKind::KwDef,
        "func" => TokenKind::KwFunc,
        "class" => TokenKind::KwClass,
        "structure" => TokenKind::KwStructure,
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
    bytes: &'src [u8],
    pos: usize,
    pub diagnostics: DiagnosticBag,
}

impl<'src> Lexer<'src> {
    pub fn new(source: &'src str) -> Self {
        Self {
            source,
            bytes: source.as_bytes(),
            pos: 0,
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
        self.pos >= self.bytes.len()
    }

    fn peek(&self) -> u8 {
        if self.at_end() {
            0
        } else {
            self.bytes[self.pos]
        }
    }

    fn peek_at(&self, offset: usize) -> u8 {
        let i = self.pos + offset;
        if i >= self.bytes.len() {
            0
        } else {
            self.bytes[i]
        }
    }

    fn advance(&mut self) -> u8 {
        let b = self.peek();
        if !self.at_end() {
            self.pos += 1;
        }
        b
    }

    fn skip_whitespace_and_comments(&mut self) {
        loop {
            // whitespace
            while !self.at_end() && self.peek().is_ascii_whitespace() {
                self.advance();
            }
            // single-line comment
            if self.peek() == b'/' && self.peek_at(1) == b'/' {
                while !self.at_end() && self.peek() != b'\n' {
                    self.advance();
                }
                continue;
            }
            // multi-line comment
            if self.peek() == b'/' && self.peek_at(1) == b'*' {
                let start = self.pos as Pos;
                self.advance(); // /
                self.advance(); // *
                let mut depth = 1u32;
                while !self.at_end() && depth > 0 {
                    if self.peek() == b'/' && self.peek_at(1) == b'*' {
                        self.advance();
                        self.advance();
                        depth += 1;
                    } else if self.peek() == b'*' && self.peek_at(1) == b'/' {
                        self.advance();
                        self.advance();
                        depth -= 1;
                    } else {
                        self.advance();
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

        if self.at_end() {
            return Token::eof(self.pos as Pos);
        }

        let start = self.pos;
        let ch = self.peek();

        // Identifiers and keywords
        if ch == b'_' || ch.is_ascii_alphabetic() {
            return self.lex_identifier_or_keyword(start);
        }

        // Numeric literals
        if ch.is_ascii_digit() {
            return self.lex_number(start);
        }

        // Char literal
        if ch == b'\'' {
            return self.lex_char(start);
        }

        // String literal
        if ch == b'"' {
            return self.lex_string(start);
        }

        // Operators and punctuation
        self.lex_punctuation(start)
    }

    // -- identifier / keyword --

    fn lex_identifier_or_keyword(&mut self, start: usize) -> Token {
        while !self.at_end()
            && (self.peek().is_ascii_alphanumeric() || self.peek() == b'_')
        {
            self.advance();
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
        if self.peek() == b'0' {
            let next = self.peek_at(1);
            if next == b'b' || next == b'B' {
                self.advance(); // 0
                self.advance(); // b
                while !self.at_end()
                    && (self.peek() == b'0' || self.peek() == b'1' || self.peek() == b'_')
                {
                    self.advance();
                }
                self.eat_number_suffix(start);
                return Token {
                    kind: TokenKind::IntLiteral,
                    span: self.span_from(start),
                    text: self.text_from(start),
                };
            }
            if next == b'x' || next == b'X' {
                self.advance(); // 0
                self.advance(); // x
                while !self.at_end()
                    && (self.peek().is_ascii_hexdigit() || self.peek() == b'_')
                {
                    self.advance();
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
        while !self.at_end() && (self.peek().is_ascii_digit() || self.peek() == b'_') {
            self.advance();
        }

        let mut is_float = false;

        // Decimal point (but not `..` or range-like)
        if self.peek() == b'.' && self.peek_at(1).is_ascii_digit() {
            is_float = true;
            self.advance(); // .
            while !self.at_end() && (self.peek().is_ascii_digit() || self.peek() == b'_') {
                self.advance();
            }
        }

        // Scientific notation
        if self.peek() == b'e' || self.peek() == b'E' {
            is_float = true;
            self.advance();
            if self.peek() == b'+' || self.peek() == b'-' {
                self.advance();
            }
            while !self.at_end() && self.peek().is_ascii_digit() {
                self.advance();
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
        if (self.peek() == b'i' || self.peek() == b'u') && self.peek_at(1).is_ascii_digit() {
            self.advance();
            while !self.at_end() && self.peek().is_ascii_digit() {
                self.advance();
            }
        }
    }

    /// Eat suffix, return correct token kind.
    fn eat_number_suffix_with_hint(&mut self, _start: usize, has_dot: bool) -> TokenKind {
        let p = self.peek();
        // Integer suffixes: i8, u8, i16, u16, i32, u32, i64, u64
        if (p == b'i' || p == b'u') && self.peek_at(1).is_ascii_digit() {
            self.advance();
            while !self.at_end() && self.peek().is_ascii_digit() {
                self.advance();
            }
            return TokenKind::IntLiteral;
        }
        // Float suffixes: f32, f64
        if p == b'f' && (self.peek_at(1).is_ascii_digit()) {
            self.advance();
            while !self.at_end() && self.peek().is_ascii_digit() {
                self.advance();
            }
            return TokenKind::FloatLiteral;
        }
        // Decimal suffixes: d128, d256
        if p == b'd' && self.peek_at(1).is_ascii_digit() {
            self.advance();
            while !self.at_end() && self.peek().is_ascii_digit() {
                self.advance();
            }
            return TokenKind::FloatLiteral;
        }
        // High-precision suffixes: h1024, h4096
        if p == b'h' && self.peek_at(1).is_ascii_digit() {
            self.advance();
            while !self.at_end() && self.peek().is_ascii_digit() {
                self.advance();
            }
            return TokenKind::HighPrecLiteral;
        }
        if has_dot {
            TokenKind::FloatLiteral
        } else {
            TokenKind::IntLiteral
        }
    }

    // -- char literal --

    fn lex_char(&mut self, start: usize) -> Token {
        self.advance(); // opening '
        if self.peek() == b'\\' {
            self.advance(); // backslash
            self.advance(); // escaped char
        } else if !self.at_end() && self.peek() != b'\'' {
            self.advance(); // the char
        }
        if self.peek() == b'\'' {
            self.advance();
        } else {
            self.diagnostics.error(
                self.span_from(start),
                "unterminated character literal",
            );
        }
        Token {
            kind: TokenKind::CharLiteral,
            span: self.span_from(start),
            text: self.text_from(start),
        }
    }

    // -- string literal --

    fn lex_string(&mut self, start: usize) -> Token {
        self.advance(); // opening "
        while !self.at_end() && self.peek() != b'"' {
            if self.peek() == b'\\' {
                self.advance(); // backslash
                if !self.at_end() {
                    self.advance(); // escaped char
                }
            } else if self.peek() == b'\n' {
                // Allow multi-line strings but track them
                self.advance();
            } else {
                self.advance();
            }
        }
        if self.peek() == b'"' {
            self.advance();
        } else {
            self.diagnostics.error(
                self.span_from(start),
                "unterminated string literal",
            );
        }
        Token {
            kind: TokenKind::StringLiteral,
            span: self.span_from(start),
            text: self.text_from(start),
        }
    }

    // -- punctuation / operators --

    fn lex_punctuation(&mut self, start: usize) -> Token {
        let ch = self.advance();
        let kind = match ch {
            b'+' => TokenKind::Plus,
            b'-' => {
                if self.peek() == b'>' {
                    self.advance();
                    TokenKind::Arrow
                } else {
                    TokenKind::Minus
                }
            }
            b'*' => TokenKind::Star,
            b'/' => TokenKind::Slash,
            b'%' => TokenKind::Percent,
            b'^' => {
                if self.peek() == b'^' {
                    self.advance();
                    TokenKind::DoubleCaret
                } else {
                    TokenKind::Caret
                }
            }
            b'&' => {
                if self.peek() == b'&' {
                    self.advance();
                    TokenKind::AmpAmp
                } else {
                    TokenKind::Amp
                }
            }
            b'|' => {
                if self.peek() == b'|' {
                    self.advance();
                    TokenKind::PipePipe
                } else {
                    TokenKind::Pipe
                }
            }
            b'~' => TokenKind::Tilde,
            b'!' => {
                if self.peek() == b'=' {
                    self.advance();
                    TokenKind::BangEq
                } else {
                    TokenKind::Bang
                }
            }
            b'<' => {
                if self.peek() == b'=' {
                    self.advance();
                    TokenKind::LtEq
                } else if self.peek() == b'<' {
                    self.advance();
                    TokenKind::LtLt
                } else {
                    TokenKind::Lt
                }
            }
            b'>' => {
                if self.peek() == b'=' {
                    self.advance();
                    TokenKind::GtEq
                } else if self.peek() == b'>' {
                    self.advance();
                    TokenKind::GtGt
                } else {
                    TokenKind::Gt
                }
            }
            b'=' => {
                if self.peek() == b'=' {
                    self.advance();
                    if self.peek() == b'=' {
                        self.advance();
                        TokenKind::EqEqEq
                    } else {
                        TokenKind::EqEq
                    }
                } else if self.peek() == b'>' {
                    self.advance();
                    TokenKind::FatArrow
                } else {
                    TokenKind::Eq
                }
            }
            b'.' => {
                if self.peek() == b'.' && self.peek_at(1) == b'.' {
                    self.advance();
                    self.advance();
                    TokenKind::DotDotDot
                } else {
                    TokenKind::Dot
                }
            }
            b':' => TokenKind::Colon,
            b';' => TokenKind::Semicolon,
            b',' => TokenKind::Comma,
            b'@' => TokenKind::At,
            b'?' => TokenKind::Question,
            b'(' => TokenKind::LParen,
            b')' => TokenKind::RParen,
            b'[' => TokenKind::LBracket,
            b']' => TokenKind::RBracket,
            b'{' => TokenKind::LBrace,
            b'}' => TokenKind::RBrace,
            _ => {
                self.diagnostics.error(
                    self.span_from(start),
                    format!("unexpected character: {:?}", ch as char),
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
}
