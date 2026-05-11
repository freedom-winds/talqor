use std::env;
use std::path::PathBuf;
use std::process;

use crate::py_translate::{
    translate, DependencyMode, TranslateOptions, TranslateSource, TranslationOutcome,
};

pub fn cmd_translate(args: &[String]) {
    match run_translate(args) {
        Ok(outcome) => print_outcome(outcome),
        Err(error) => {
            eprintln!("{}", error);
            process::exit(1);
        }
    }
}

fn run_translate(args: &[String]) -> Result<TranslationOutcome, String> {
    if args.is_empty() {
        return Err(usage_error("expected a Python package name or local path"));
    }

    let mut source = None::<String>;
    let mut version = None::<String>;
    let mut package_name = None::<String>;
    let mut add_to_project = false;
    let mut dry_run = false;
    let mut deps = DependencyMode::Stub;

    let mut index = 0usize;
    while index < args.len() {
        let arg = &args[index];
        if let Some(value) = arg.strip_prefix("--version=") {
            version = Some(value.to_string());
            index += 1;
            continue;
        }
        if arg == "--version" {
            let value = args
                .get(index + 1)
                .ok_or_else(|| usage_error("--version requires a value"))?;
            version = Some(value.clone());
            index += 2;
            continue;
        }
        if let Some(value) = arg.strip_prefix("--name=") {
            package_name = Some(value.to_string());
            index += 1;
            continue;
        }
        if arg == "--name" {
            let value = args
                .get(index + 1)
                .ok_or_else(|| usage_error("--name requires a value"))?;
            package_name = Some(value.clone());
            index += 2;
            continue;
        }
        if let Some(value) = arg.strip_prefix("--deps=") {
            deps = parse_deps(value)?;
            index += 1;
            continue;
        }
        match arg.as_str() {
            "--add" => {
                add_to_project = true;
                index += 1;
            }
            "--dry-run" => {
                dry_run = true;
                index += 1;
            }
            value if value.starts_with('-') => {
                return Err(usage_error(&format!("unknown option '{}'", value)));
            }
            value => {
                if source.is_some() {
                    return Err(usage_error("only one Python package source can be passed"));
                }
                source = Some(value.to_string());
                index += 1;
            }
        }
    }

    let source =
        source.ok_or_else(|| usage_error("expected a Python package name or local path"))?;
    let source_path = PathBuf::from(&source);
    let source = if source_path.is_dir() {
        TranslateSource::LocalPath(source_path)
    } else {
        TranslateSource::Pypi(source)
    };
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    translate(
        TranslateOptions {
            source,
            package_name,
            version,
            add_to_project,
            dry_run,
            deps,
        },
        &cwd,
    )
}

fn parse_deps(value: &str) -> Result<DependencyMode, String> {
    match value {
        "none" => Ok(DependencyMode::None),
        "stub" => Ok(DependencyMode::Stub),
        "translate" => Ok(DependencyMode::Translate),
        other => Err(usage_error(&format!(
            "unknown --deps value '{}' (expected none|stub|translate)",
            other
        ))),
    }
}

fn usage_error(message: &str) -> String {
    format!(
        "translate error: {}\nusage: talqor translate <python-package|path> [--version <version>] [--name <name>] [--add] [--dry-run] [--deps=none|stub|translate]",
        message
    )
}

fn print_outcome(outcome: TranslationOutcome) {
    let _report_markdown_bytes = outcome.markdown.len();
    if outcome.dry_run {
        println!(
            "dry-run: {} files, {} functions, {} classes, {} stubs -> {}",
            outcome.report.files_translated,
            outcome.report.functions_translated,
            outcome.report.classes_translated,
            outcome.report.stubs,
            outcome.report.output_package
        );
        if !outcome.report.unsupported.is_empty() {
            println!("unsupported:");
            for item in &outcome.report.unsupported {
                println!(
                    "  {}:{} {} -> {}",
                    item.file, item.line, item.feature, item.action
                );
            }
        }
        return;
    }

    println!(
        "translated: {} {} -> {}",
        outcome.report.python_package,
        outcome.report.python_version,
        outcome.output_root.display()
    );
    println!(
        "files {} | functions {} | classes {} | stubs {} | unsupported {}",
        outcome.report.files_translated,
        outcome.report.functions_translated,
        outcome.report.classes_translated,
        outcome.report.stubs,
        outcome.report.unsupported.len()
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_deps_modes() {
        assert_eq!(parse_deps("none").unwrap(), DependencyMode::None);
        assert_eq!(parse_deps("stub").unwrap(), DependencyMode::Stub);
        assert_eq!(parse_deps("translate").unwrap(), DependencyMode::Translate);
        assert!(parse_deps("bad").is_err());
    }
}
