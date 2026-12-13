use std::fs;
use std::path::PathBuf;
use std::process;

use crate::pretty;
use crate::tooling;

#[derive(Debug, PartialEq, Eq)]
struct FmtOutcome {
    check: bool,
    changed: Vec<String>,
}

#[derive(Debug, PartialEq, Eq)]
enum FmtError {
    Cli(String),
    Diagnostic(String),
    CheckFailed(Vec<String>),
}

pub fn cmd_fmt(args: &[String]) {
    match run_fmt(args) {
        Ok(outcome) => {
            if outcome.check {
                println!("fmt: all files are already formatted");
            } else if outcome.changed.is_empty() {
                println!("fmt: no changes");
            } else {
                for file in &outcome.changed {
                    println!("formatted: {}", file);
                }
            }
        }
        Err(FmtError::Cli(message)) => {
            eprintln!("fmt error: {}", message);
            process::exit(1);
        }
        Err(FmtError::Diagnostic(diagnostic)) => {
            eprint!("{}", diagnostic);
            process::exit(1);
        }
        Err(FmtError::CheckFailed(changed)) => {
            for file in &changed {
                println!("needs format: {}", file);
            }
            process::exit(1);
        }
    }
}

fn run_fmt(args: &[String]) -> Result<FmtOutcome, FmtError> {
    let mut check = false;
    let mut inputs = Vec::<PathBuf>::new();

    for arg in args {
        if arg == "--check" {
            check = true;
            continue;
        }
        inputs.push(PathBuf::from(arg));
    }

    let files = tooling::collect_talqor_files(&inputs).map_err(FmtError::Cli)?;
    if files.is_empty() {
        return Err(FmtError::Cli("no Talqor source files found".to_string()));
    }

    let mut changed = Vec::new();

    for path in files {
        let parsed = tooling::parse_file(&path).map_err(FmtError::Diagnostic)?;
        if contains_comments(&parsed.source) {
            return Err(FmtError::Cli(format!(
                "'{}' contains comments; comment-preserving formatting is not implemented yet",
                path.display()
            )));
        }
        let formatted = pretty::format_program(&parsed.program);
        if normalized(&parsed.source) != normalized(&formatted) {
            changed.push(tooling::relative_display_path(&path));
            if !check {
                fs::write(&path, formatted).map_err(|e| {
                    FmtError::Cli(format!("cannot write '{}': {}", path.display(), e))
                })?;
            }
        }
    }

    if check && !changed.is_empty() {
        return Err(FmtError::CheckFailed(changed));
    }

    Ok(FmtOutcome { check, changed })
}

fn normalized(text: &str) -> String {
    text.replace("\r\n", "\n").trim().to_string()
}

fn contains_comments(source: &str) -> bool {
    let bytes = source.as_bytes();
    let mut index = 0usize;
    let mut in_string = false;
    let mut in_char = false;
    let mut escaped = false;

    while index < bytes.len() {
        let byte = bytes[index];
        if in_string {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'"' {
                in_string = false;
            }
            index += 1;
            continue;
        }
        if in_char {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'\'' {
                in_char = false;
            }
            index += 1;
            continue;
        }

        match byte {
            b'"' => in_string = true,
            b'\'' => in_char = true,
            b'/' if index + 1 < bytes.len()
                && (bytes[index + 1] == b'/' || bytes[index + 1] == b'*') =>
            {
                return true;
            }
            _ => {}
        }

        index += 1;
    }

    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::{SystemTime, UNIX_EPOCH};

    static COUNTER: AtomicU64 = AtomicU64::new(0);

    fn make_temp_dir(prefix: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock after epoch")
            .as_nanos();
        let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "talqor_fmt_tool_{}_{}_{}_{}",
            prefix,
            std::process::id(),
            nanos,
            seq
        ));
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    #[test]
    fn check_mode_detects_unformatted_files_without_modifying_and_passes_after_format() {
        let dir = make_temp_dir("check_mode");
        let file = dir.join("sample.tq");
        let legacy_src = "\
def func compute(n: int) -> int {
    let total = 0;
    for i in 0..n run {
        if (i > 0) {
            total += i;
        }
    }
    return total;
}
";
        fs::write(&file, legacy_src).expect("write legacy source");

        let check_args = vec![
            "--check".to_string(),
            file.to_string_lossy().into_owned(),
        ];
        let check_res = run_fmt(&check_args);
        assert_eq!(
            check_res,
            Err(FmtError::CheckFailed(vec![tooling::relative_display_path(
                &file
            )]))
        );
        assert_eq!(
            fs::read_to_string(&file).expect("read after --check"),
            legacy_src,
            "--check must not modify unformatted files"
        );

        let fmt_args = vec![file.to_string_lossy().into_owned()];
        let fmt_outcome = run_fmt(&fmt_args).expect("in-place format should succeed");
        assert_eq!(
            fmt_outcome,
            FmtOutcome {
                check: false,
                changed: vec![tooling::relative_display_path(&file)],
            }
        );

        let formatted_on_disk = fs::read_to_string(&file).expect("read formatted source");
        let expected = "\
fn compute(n: int) -> int {
    let total = 0
    for i in 0..n {
        if i > 0 {
            total += i
        }
    }
    return total
}
";
        assert_eq!(formatted_on_disk, expected);

        let recheck_outcome = run_fmt(&check_args).expect("--check after format should pass");
        assert_eq!(
            recheck_outcome,
            FmtOutcome {
                check: true,
                changed: Vec::new(),
            }
        );

        let second_fmt = run_fmt(&fmt_args).expect("second format should be a no-op");
        assert_eq!(
            second_fmt,
            FmtOutcome {
                check: false,
                changed: Vec::new(),
            }
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn comment_preservation_guard_blocks_comments_but_allows_strings_chars_and_division() {
        assert!(contains_comments("// top comment\nlet x = 1\n"));
        assert!(contains_comments("let x = 1 /* inline block */\n"));
        assert!(!contains_comments(
            "let url = \"https://talqor.dev/*api*/\"\nlet slash = '/'\nlet q = 8 / 2\nq /= 2\n"
        ));

        let dir = make_temp_dir("comments");
        let line_comment_file = dir.join("with_line_comment.tq");
        let line_src = "// preserve me\ndef func f() {\n    return;\n}\n";
        fs::write(&line_comment_file, line_src).expect("write line comment file");

        let err = run_fmt(&[line_comment_file.to_string_lossy().into_owned()])
            .expect_err("formatting file with line comment should fail");
        match err {
            FmtError::Cli(msg) => {
                assert!(
                    msg.contains("contains comments; comment-preserving formatting is not implemented yet"),
                    "unexpected message: {}",
                    msg
                );
            }
            other => panic!("expected FmtError::Cli, got {:?}", other),
        }
        assert_eq!(
            fs::read_to_string(&line_comment_file).expect("read line comment file"),
            line_src,
            "comment guard must leave file untouched"
        );

        let block_comment_file = dir.join("with_block_comment.tq");
        let block_src = "/* block comment */\nfn g(x: int) -> int {\n    return x\n}\n";
        fs::write(&block_comment_file, block_src).expect("write block comment file");

        let check_err = run_fmt(&[
            "--check".to_string(),
            block_comment_file.to_string_lossy().into_owned(),
        ])
        .expect_err("--check on file with block comment should fail");
        match check_err {
            FmtError::Cli(msg) => {
                assert!(
                    msg.contains("contains comments; comment-preserving formatting is not implemented yet"),
                    "unexpected message: {}",
                    msg
                );
            }
            other => panic!("expected FmtError::Cli, got {:?}", other),
        }
        assert_eq!(
            fs::read_to_string(&block_comment_file).expect("read block comment file"),
            block_src
        );

        let safe_file = dir.join("strings_and_div.tq");
        let safe_src = "\
def func urls(x: float) -> float {
    let u = \"http://example.com/*ok*/\";
    let c = '/';
    let y = x / 2.0;
    y /= 2.0;
    return y;
}
";
        fs::write(&safe_file, safe_src).expect("write safe file");
        let safe_outcome = run_fmt(&[safe_file.to_string_lossy().into_owned()])
            .expect("strings and division must not trigger comment guard");
        assert_eq!(safe_outcome.changed.len(), 1);

        let _ = fs::remove_dir_all(&dir);
    }
}
