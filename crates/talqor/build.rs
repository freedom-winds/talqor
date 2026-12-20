use std::env;
use std::path::{Path, PathBuf};

fn main() {
    println!("cargo:rerun-if-env-changed=LLVM_SYS_180_PREFIX");

    if env::var_os("CARGO_FEATURE_LLVM").is_some() {
        configure_llvm_linking();
    }
}

fn configure_llvm_linking() {
    let target_os = env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    if target_os != "windows" {
        configure_llvm_linking_unix();
        return;
    }

    let prefix = find_llvm_prefix().unwrap_or_else(|| {
        panic!(
            "LLVM 18 not found for the `llvm` feature.\n\
             Set LLVM_SYS_180_PREFIX to an LLVM 18 install prefix containing `bin/clang.exe` and `lib/LLVM-C.lib`."
        )
    });

    let lib_dir = prefix.join("lib");
    let llvm_c = lib_dir.join("LLVM-C.lib");
    if !llvm_c.exists() {
        panic!(
            "LLVM 18 install at '{}' is missing '{}'",
            prefix.display(),
            llvm_c.display()
        );
    }

    println!("cargo:rustc-env=TALQOR_LLVM_PREFIX={}", prefix.display());
    println!("cargo:rustc-link-search=native={}", lib_dir.display());
    println!("cargo:rustc-link-lib=dylib=LLVM-C");

    cc::Build::new()
        .file("build/llvm_target_wrappers.c")
        .compile("talqor_llvm_target_wrappers");
}

fn configure_llvm_linking_unix() {
    let prefix = find_llvm_prefix_unix().unwrap_or_else(|| {
        panic!(
            "LLVM 18 not found for the `llvm` feature on non-Windows host.\n\
             Set LLVM_SYS_180_PREFIX to an LLVM 18 install prefix containing `bin/clang` and `lib/libLLVM-18.so`."
        )
    });

    let lib_dir = prefix.join("lib");
    let link_name = if lib_dir.join("libLLVM-18.so").exists()
        || lib_dir.join("libLLVM-18.dylib").exists()
    {
        "LLVM-18"
    } else if lib_dir.join("libLLVM.so").exists() || lib_dir.join("libLLVM.dylib").exists() {
        "LLVM"
    } else {
        panic!(
            "LLVM 18 install at '{}' is missing `lib/libLLVM-18.so` or `lib/libLLVM.so`",
            prefix.display()
        );
    };

    println!("cargo:rustc-env=TALQOR_LLVM_PREFIX={}", prefix.display());
    println!("cargo:rustc-link-search=native={}", lib_dir.display());
    println!("cargo:rustc-link-lib=dylib={}", link_name);
    println!("cargo:rustc-link-arg=-Wl,-rpath,{}", lib_dir.display());

    cc::Build::new()
        .file("build/llvm_target_wrappers.c")
        .compile("talqor_llvm_target_wrappers");
}

fn find_llvm_prefix_unix() -> Option<PathBuf> {
    if let Some(prefix) = env::var_os("LLVM_SYS_180_PREFIX") {
        let prefix = PathBuf::from(prefix);
        if looks_like_llvm_prefix_unix(&prefix) {
            return Some(prefix);
        }
    }

    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            if dir.join("clang").exists() || dir.join("clang-18").exists() {
                if let Some(prefix) = dir.parent() {
                    if looks_like_llvm_prefix_unix(prefix) {
                        return Some(prefix.to_path_buf());
                    }
                }
            }
        }
    }

    let mut common = vec![
        PathBuf::from("/usr/lib/llvm-18"),
        PathBuf::from("/usr/local/opt/llvm@18"),
        PathBuf::from("/opt/homebrew/opt/llvm@18"),
    ];
    if let Some(home) = env::var_os("HOME") {
        common.push(PathBuf::from(home).join(".local/talqor_linux_tools/llvm-18"));
    }
    for prefix in common {
        if looks_like_llvm_prefix_unix(&prefix) {
            return Some(prefix);
        }
    }

    None
}

fn looks_like_llvm_prefix_unix(prefix: &Path) -> bool {
    let bin_dir = prefix.join("bin");
    let lib_dir = prefix.join("lib");
    bin_dir.is_dir()
        && lib_dir.is_dir()
        && (bin_dir.join("clang").exists() || bin_dir.join("clang-18").exists())
        && (lib_dir.join("libLLVM-18.so").exists()
            || lib_dir.join("libLLVM.so").exists()
            || lib_dir.join("libLLVM-18.dylib").exists()
            || lib_dir.join("libLLVM.dylib").exists())
}

fn find_llvm_prefix() -> Option<PathBuf> {
    if let Some(prefix) = env::var_os("LLVM_SYS_180_PREFIX") {
        let prefix = PathBuf::from(prefix);
        if looks_like_llvm_prefix(&prefix) {
            return Some(prefix);
        }
    }

    if let Some(prefix) = prefix_from_clang_in_path() {
        return Some(prefix);
    }

    let common_windows = [
        PathBuf::from(r"C:\Program Files\LLVM"),
        PathBuf::from(r"C:\Program Files\LLVM-18"),
        PathBuf::from(r"G:\Programs\LLVM"),
    ];
    for prefix in common_windows {
        if looks_like_llvm_prefix(&prefix) {
            return Some(prefix);
        }
    }

    None
}

fn prefix_from_clang_in_path() -> Option<PathBuf> {
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        let clang = if cfg!(windows) {
            dir.join("clang.exe")
        } else {
            dir.join("clang")
        };
        if clang.exists() {
            let prefix = dir.parent()?.to_path_buf();
            if looks_like_llvm_prefix(&prefix) {
                return Some(prefix);
            }
        }
    }
    None
}

fn looks_like_llvm_prefix(prefix: &Path) -> bool {
    prefix.join("bin").is_dir()
        && prefix.join("lib").is_dir()
        && (prefix.join("bin").join("clang.exe").exists()
            || prefix.join("bin").join("clang").exists())
        && prefix.join("lib").join("LLVM-C.lib").exists()
}
