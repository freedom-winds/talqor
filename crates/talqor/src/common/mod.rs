/// Byte offset into source text.
pub type Pos = u32;

/// A half-open byte range `[start, end)` in source text.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Span {
    pub start: Pos,
    pub end: Pos,
}

impl Span {
    pub fn new(start: Pos, end: Pos) -> Self {
        Self { start, end }
    }

    pub fn dummy() -> Self {
        Self { start: 0, end: 0 }
    }

    pub fn merge(self, other: Span) -> Span {
        Span {
            start: self.start.min(other.start),
            end: self.end.max(other.end),
        }
    }
}

/// Severity of a diagnostic message.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
    Info,
}

/// A compiler diagnostic.
#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub severity: Severity,
    pub span: Span,
    pub message: String,
}

impl Diagnostic {
    pub fn error(span: Span, message: impl Into<String>) -> Self {
        Self {
            severity: Severity::Error,
            span,
            message: message.into(),
        }
    }

    pub fn warning(span: Span, message: impl Into<String>) -> Self {
        Self {
            severity: Severity::Warning,
            span,
            message: message.into(),
        }
    }
}

/// Collects diagnostics during compilation.
#[derive(Debug, Default)]
pub struct DiagnosticBag {
    pub diagnostics: Vec<Diagnostic>,
}

impl DiagnosticBag {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn error(&mut self, span: Span, message: impl Into<String>) {
        self.diagnostics.push(Diagnostic::error(span, message));
    }

    pub fn warning(&mut self, span: Span, message: impl Into<String>) {
        self.diagnostics.push(Diagnostic::warning(span, message));
    }

    pub fn has_errors(&self) -> bool {
        self.diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
    }

    /// Format diagnostics with source context for display.
    pub fn format(&self, source: &str, filename: &str) -> String {
        let mut out = String::new();
        for diag in &self.diagnostics {
            let (line, col) = offset_to_line_col(source, diag.span.start);
            let sev = match diag.severity {
                Severity::Error => "error",
                Severity::Warning => "warning",
                Severity::Info => "info",
            };
            out.push_str(&format!(
                "{}:{}:{}: {}: {}\n",
                filename,
                line + 1,
                col + 1,
                sev,
                diag.message
            ));
            // Show source line
            if let Some(src_line) = source.lines().nth(line) {
                let src_line = if line == 0 {
                    src_line.strip_prefix('\u{FEFF}').unwrap_or(src_line)
                } else {
                    src_line
                };
                out.push_str(&format!("  {}\n", src_line));
                out.push_str(&format!("  {}^\n", " ".repeat(col)));
            }
        }
        out
    }
}

/// Convert byte offset to (0-based line, 0-based column).
pub fn offset_to_line_col(source: &str, offset: Pos) -> (usize, usize) {
    let offset = offset as usize;
    let mut line = 0;
    let mut col = 0;
    for (i, ch) in source.char_indices() {
        if i >= offset {
            break;
        }
        if i == 0 && ch == '\u{FEFF}' {
            continue;
        }
        if ch == '\n' {
            line += 1;
            col = 0;
        } else {
            col += 1;
        }
    }
    (line, col)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn offset_to_line_col_skips_leading_bom() {
        let src = "\u{FEFF}let x = 1;\nlet y = 2;";
        assert_eq!(offset_to_line_col(src, 3), (0, 0));
        assert_eq!(offset_to_line_col(src, 7), (0, 4));
        // Second line starts after '\n' at byte 13 (3 + 10 + 1 = 14)
        assert_eq!(offset_to_line_col(src, 14), (1, 0));
        assert_eq!(offset_to_line_col(src, 18), (1, 4));
    }

    #[test]
    fn diagnostic_format_strips_leading_bom_and_aligns_caret() {
        let src = "\u{FEFF}let $ = 1;\nlet @ = 2;";
        let mut bag = DiagnosticBag::new();
        bag.error(Span::new(7, 8), "unexpected character: '$'");
        bag.error(Span::new(18, 19), "unexpected character: '@'");

        let formatted = bag.format(src, "test.tq");
        let expected = concat!(
            "test.tq:1:5: error: unexpected character: '$'\n",
            "  let $ = 1;\n",
            "      ^\n",
            "test.tq:2:5: error: unexpected character: '@'\n",
            "  let @ = 2;\n",
            "      ^\n",
        );
        assert_eq!(formatted, expected);
    }
}
