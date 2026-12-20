#!/usr/bin/env bash
# Builds native Linux x86_64 Talqor (both Cranelift & LLVM-18) into an isolated target dir.
# NEVER touches Windows `f:\projects\talqor\target`.
set -euo pipefail

REPO_ROOT="${REPO_ROOT:-/mnt/f/projects/talqor}"
LINUX_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/talqor_linux_target}"
LLVM_PREFIX="${LLVM_SYS_180_PREFIX:-$HOME/.local/talqor_linux_tools/llvm-18}"

[ -f "$HOME/.cargo/env" ] && . "$HOME/.cargo/env"
export PATH="$LLVM_PREFIX/bin:$HOME/.local/bin:$PATH"
export LLVM_SYS_180_PREFIX="$LLVM_PREFIX"
export LD_LIBRARY_PATH="$LLVM_PREFIX/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export CARGO_TARGET_DIR="$LINUX_TARGET_DIR"

cd "$REPO_ROOT"

# Step 1: Build ordinary non-LTO static runtime (`libtalqor_rt.a`) for Cranelift & non-LTO LLVM
cargo build --release --locked -p talqor-rt

# Step 2: Build Talqor CLI with LLVM 18 enabled (supports both --backend=cranelift and --backend=llvm)
cargo build --release --locked -p talqor-cli --features llvm

echo "Built Linux Talqor:"
ls -lh "$LINUX_TARGET_DIR/release/talqor" "$LINUX_TARGET_DIR/release/libtalqor_rt.a"
"$LINUX_TARGET_DIR/release/talqor" --version
