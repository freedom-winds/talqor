use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

fn write_temp_source(source: &str) -> PathBuf {
    let unique = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system clock should be after epoch")
        .as_nanos();
    let path = std::env::temp_dir().join(format!(
        "talqor_phase3_nested_numeric_{}_{}.tq",
        std::process::id(),
        unique
    ));
    fs::write(&path, source).expect("temp talqor source should be writable");
    path
}

fn run_talqor(path: &PathBuf, extra_args: &[&str]) -> String {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talqor"));
    command.arg("run").arg(path);
    for arg in extra_args {
        command.arg(arg);
    }

    let output = command.output().expect("talqor binary should run");
    assert!(
        output.status.success(),
        "talqor failed with status {:?}\nstdout:\n{}\nstderr:\n{}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    String::from_utf8(output.stdout)
        .expect("talqor output should be utf-8")
        .trim()
        .to_string()
}

#[test]
fn o2_scalar_ssa_matches_baseline_on_nested_numeric_loops() {
    let source = r#"
        let acc = 0;

        for outer in range(64) run {
            for inner in range(32) run {
                acc = (acc + outer * 3 + inner * 5) % 2147483647;
            }
        }

        print(acc);
    "#;

    let path = write_temp_source(source);
    let baseline = run_talqor(&path, &["-O1"]);
    let optimized = run_talqor(&path, &["-O2"]);
    let no_scalar = run_talqor(&path, &["-O2", "--no-scalar-ssa"]);
    let _ = fs::remove_file(&path);

    assert_eq!(optimized, baseline, "O2 output diverged from O1 baseline");
    assert_eq!(
        optimized, no_scalar,
        "O2 scalar SSA output diverged from the debug-disable path"
    );
}
