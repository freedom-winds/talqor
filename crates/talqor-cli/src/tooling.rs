use std::fs;
use std::path::{Path, PathBuf};

use talqor::ast;
use talqor::common::{offset_to_line_col, Diagnostic, Span};
use talqor::{hir, parser};

pub struct ParsedSource {
    pub path: PathBuf,
    pub source: String,
    pub program: ast::Program,
}

pub fn read_source(path: &Path) -> Result<String, String> {
    fs::read_to_string(path).map_err(|e| format!("cannot read '{}': {}", path.display(), e))
}

pub fn parse_file(path: &Path) -> Result<ParsedSource, String> {
    let source = read_source(path)?;
    let (program, diag) = parser::parse(&source);
    if diag.has_errors() {
        return Err(diag.format(&source, &path.display().to_string()));
    }
    Ok(ParsedSource {
        path: path.to_path_buf(),
        source,
        program,
    })
}

pub fn collect_compile_diagnostics(source: &str, file_path: Option<&Path>) -> Vec<Diagnostic> {
    let (program, parse_diag) = parser::parse(source);
    let mut diagnostics = parse_diag.diagnostics.clone();
    if parse_diag.has_errors() {
        return diagnostics;
    }

    let base_dir = file_path.and_then(Path::parent);
    if let Err(hir_diag) = hir::HirLowering::new_with_module_context(base_dir).lower(&program) {
        diagnostics.extend(hir_diag.diagnostics);
    }

    diagnostics
}

pub fn collect_talqor_files(inputs: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let roots = if inputs.is_empty() {
        vec![PathBuf::from(".")]
    } else {
        inputs.to_vec()
    };

    let mut files = Vec::new();
    for root in roots {
        collect_matching_files(&root, &mut files, &|path| is_talqor_source(path))?;
    }
    files.sort();
    files.dedup();
    Ok(files)
}

pub fn collect_doc_files(inputs: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let mut roots = Vec::new();
    if inputs.is_empty() {
        for candidate in ["stdlib", "examples", "tests"] {
            let path = PathBuf::from(candidate);
            if path.exists() {
                roots.push(path);
            }
        }
        if roots.is_empty() {
            roots.push(PathBuf::from("."));
        }
    } else {
        roots.extend_from_slice(inputs);
    }

    let mut files = Vec::new();
    for root in roots {
        collect_matching_files(&root, &mut files, &|path| is_talqor_source(path))?;
    }
    files.sort();
    files.dedup();
    Ok(files)
}

pub fn collect_test_files(inputs: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    if inputs.is_empty() {
        let tests_dir = PathBuf::from("tests");
        if tests_dir.exists() {
            collect_matching_files(&tests_dir, &mut files, &|path| is_talqor_source(path))?;
        }

        let examples_dir = PathBuf::from("examples");
        if examples_dir.exists() {
            collect_matching_files(&examples_dir, &mut files, &|path| {
                is_talqor_source(path)
                    && path
                        .file_name()
                        .and_then(|name| name.to_str())
                        .map(|name| name.starts_with("test_") || name.ends_with("_fail.tq"))
                        .unwrap_or(false)
            })?;
        }
    } else {
        for input in inputs {
            collect_matching_files(input, &mut files, &|path| is_talqor_source(path))?;
        }
    }

    files.sort();
    files.dedup();
    Ok(files)
}

fn collect_matching_files(
    path: &Path,
    out: &mut Vec<PathBuf>,
    matcher: &dyn Fn(&Path) -> bool,
) -> Result<(), String> {
    if !path.exists() {
        return Err(format!("path does not exist: {}", path.display()));
    }

    if path.is_file() {
        if matcher(path) {
            out.push(path.to_path_buf());
        }
        return Ok(());
    }

    let entries = fs::read_dir(path)
        .map_err(|e| format!("cannot read directory '{}': {}", path.display(), e))?;

    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read directory entry: {}", e))?;
        let child = entry.path();
        if child.is_dir() {
            if should_skip_dir(&child) {
                continue;
            }
            collect_matching_files(&child, out, matcher)?;
            continue;
        }
        if matcher(&child) {
            out.push(child);
        }
    }

    Ok(())
}

fn should_skip_dir(path: &Path) -> bool {
    path.file_name()
        .and_then(|name| name.to_str())
        .map(|name| matches!(name, ".git" | "target" | "node_modules"))
        .unwrap_or(false)
}

fn is_talqor_source(path: &Path) -> bool {
    path.extension()
        .and_then(|ext| ext.to_str())
        .map(|ext| ext.eq_ignore_ascii_case("tq") || ext.eq_ignore_ascii_case("talqor"))
        .unwrap_or(false)
}

pub fn line_col_to_offset(source: &str, line: u32, col: u32) -> u32 {
    let mut current_line = 0u32;
    let mut current_col = 0u32;

    for (idx, ch) in source.char_indices() {
        if idx == 0 && ch == '\u{FEFF}' {
            continue;
        }
        if current_line == line && current_col == col {
            return idx as u32;
        }
        if ch == '\n' {
            current_line += 1;
            current_col = 0;
            if current_line > line {
                return idx as u32;
            }
        } else if current_line == line {
            current_col += 1;
        }
    }

    source.len() as u32
}

pub fn span_to_line_col(source: &str, span: Span) -> ((usize, usize), (usize, usize)) {
    (
        offset_to_line_col(source, span.start),
        offset_to_line_col(source, span.end),
    )
}

pub fn find_identifier_at(source: &str, offset: u32) -> Option<(String, Span)> {
    let bytes = source.as_bytes();
    if bytes.is_empty() {
        return None;
    }

    let mut index = offset as usize;
    if index >= bytes.len() {
        index = bytes.len().saturating_sub(1);
    }
    if !is_ident_byte(bytes[index]) && index > 0 && is_ident_byte(bytes[index - 1]) {
        index -= 1;
    }
    if !is_ident_byte(bytes[index]) {
        return None;
    }

    let mut start = index;
    while start > 0 && is_ident_byte(bytes[start - 1]) {
        start -= 1;
    }

    let mut end = index + 1;
    while end < bytes.len() && is_ident_byte(bytes[end]) {
        end += 1;
    }

    let text = &source[start..end];
    Some((text.to_string(), Span::new(start as u32, end as u32)))
}

fn is_ident_byte(byte: u8) -> bool {
    byte == b'_' || byte.is_ascii_alphanumeric()
}

pub fn find_identifier_prefix(source: &str, offset: u32) -> String {
    let bytes = source.as_bytes();
    let mut end = offset as usize;
    if end > bytes.len() {
        end = bytes.len();
    }

    let mut start = end;
    while start > 0 && is_ident_byte(bytes[start - 1]) {
        start -= 1;
    }

    source[start..end].to_string()
}

pub fn uri_to_path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file:///")?;
    let decoded = percent_decode(rest);
    if cfg!(windows) {
        Some(PathBuf::from(decoded.replace('/', "\\")))
    } else {
        Some(PathBuf::from(format!("/{}", decoded)))
    }
}

pub fn relative_display_path(path: &Path) -> String {
    let cwd = std::env::current_dir().ok();
    if let Some(cwd) = cwd {
        if let Ok(relative) = path.strip_prefix(&cwd) {
            return relative.display().to_string();
        }
    }
    path.display().to_string()
}

fn percent_decode(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut index = 0usize;
    while index < bytes.len() {
        if bytes[index] == b'%' && index + 2 < bytes.len() {
            if let Ok(value) = u8::from_str_radix(&text[index + 1..index + 3], 16) {
                out.push(value);
                index += 3;
                continue;
            }
        }
        out.push(bytes[index]);
        index += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn line_col_to_offset_skips_leading_utf8_bom() {
        let plain = "let alpha = 1;\nlet beta = alpha;";
        assert_eq!(line_col_to_offset(plain, 0, 0), 0);
        assert_eq!(line_col_to_offset(plain, 0, 4), 4);
        assert_eq!(line_col_to_offset(plain, 1, 4), 19);

        let with_bom = "\u{FEFF}let alpha = 1;\nlet beta = alpha;";
        assert_eq!(line_col_to_offset(with_bom, 0, 0), 3);
        assert_eq!(line_col_to_offset(with_bom, 0, 4), 7);
        assert_eq!(line_col_to_offset(with_bom, 1, 4), 22);
        assert_eq!(
            find_identifier_at(with_bom, line_col_to_offset(with_bom, 0, 4)),
            Some(("alpha".to_string(), Span::new(7, 12)))
        );
        assert_eq!(
            find_identifier_at(with_bom, line_col_to_offset(with_bom, 1, 4)),
            Some(("beta".to_string(), Span::new(22, 26)))
        );
    }
}
