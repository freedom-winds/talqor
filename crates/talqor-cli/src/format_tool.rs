use std::fs;
use std::path::PathBuf;
use std::process;

use crate::pretty;
use crate::tooling;

pub fn cmd_fmt(args: &[String]) {
    let mut check = false;
    let mut inputs = Vec::<PathBuf>::new();

    for arg in args {
        if arg == "--check" {
            check = true;
            continue;
        }
        inputs.push(PathBuf::from(arg));
    }

    let files = match tooling::collect_talqor_files(&inputs) {
        Ok(files) => files,
        Err(e) => {
            eprintln!("fmt error: {}", e);
            process::exit(1);
        }
    };

    if files.is_empty() {
        eprintln!("fmt error: no Talqor source files found");
        process::exit(1);
    }

    let mut changed = Vec::new();

    for path in files {
        let parsed = match tooling::parse_file(&path) {
            Ok(parsed) => parsed,
            Err(e) => {
                eprint!("{}", e);
                process::exit(1);
            }
        };
        if contains_comments(&parsed.source) {
            eprintln!(
                "fmt error: '{}' contains comments; comment-preserving formatting is not implemented yet",
                path.display()
            );
            process::exit(1);
        }
        let formatted = pretty::format_program(&parsed.program);
        if normalized(&parsed.source) != normalized(&formatted) {
            changed.push(tooling::relative_display_path(&path));
            if !check {
                if let Err(e) = fs::write(&path, formatted) {
                    eprintln!("fmt error: cannot write '{}': {}", path.display(), e);
                    process::exit(1);
                }
            }
        }
    }

    if check {
        if changed.is_empty() {
            println!("fmt: all files are already formatted");
            return;
        }
        for file in &changed {
            println!("needs format: {}", file);
        }
        process::exit(1);
    }

    if changed.is_empty() {
        println!("fmt: no changes");
    } else {
        for file in &changed {
            println!("formatted: {}", file);
        }
    }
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
