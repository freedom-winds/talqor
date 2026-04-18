use std::path::PathBuf;
use std::process;

use crate::package_tool;
use crate::tooling;

pub fn cmd_test(args: &[String]) {
    let inputs = args.iter().map(PathBuf::from).collect::<Vec<_>>();
    let files = match tooling::collect_test_files(&inputs) {
        Ok(files) => files,
        Err(e) => {
            eprintln!("test error: {}", e);
            process::exit(1);
        }
    };

    if files.is_empty() {
        eprintln!("test error: no Talqor test files found");
        process::exit(1);
    }

    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut skipped = 0usize;

    for path in files {
        let display = tooling::relative_display_path(&path);
        let source = match tooling::read_source(&path) {
            Ok(source) => source,
            Err(e) => {
                eprintln!("FAIL {}: {}", display, e);
                failed += 1;
                continue;
            }
        };

        if !cfg!(feature = "python") && requires_python(&source, &path) {
            println!("SKIP {} (requires --features python)", display);
            skipped += 1;
            continue;
        }

        let expect_failure = path
            .file_stem()
            .and_then(|stem| stem.to_str())
            .map(|stem| stem.ends_with("_fail"))
            .unwrap_or(false);

        let result = package_tool::run_file_with_project_context(&path);
        match (expect_failure, result) {
            (false, Ok(())) => {
                println!("PASS {}", display);
                passed += 1;
            }
            (true, Err(_)) => {
                println!("PASS {} (expected failure)", display);
                passed += 1;
            }
            (false, Err(error)) => {
                println!("FAIL {}", display);
                eprint!("{}", error);
                failed += 1;
            }
            (true, Ok(())) => {
                println!("FAIL {} (expected failure, but it succeeded)", display);
                failed += 1;
            }
        }
    }

    println!(
        "test summary: {} passed, {} failed, {} skipped",
        passed, failed, skipped
    );

    if failed > 0 {
        process::exit(1);
    }
}

fn requires_python(source: &str, path: &PathBuf) -> bool {
    if path
        .file_name()
        .and_then(|name| name.to_str())
        .map(|name| name.contains("python"))
        .unwrap_or(false)
    {
        return true;
    }

    [
        "py_import(",
        "py_call(",
        "py_call_func(",
        "py_getattr(",
        "py_setattr(",
        "py_to_",
        "py_from_",
    ]
    .iter()
    .any(|needle| source.contains(needle))
}
