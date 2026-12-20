#!/usr/bin/env bash
# User-space installer for Nim 2.2.2 and LLVM/Clang 18 inside WSL2 Linux.
# Strictly user-space (no sudo): downloads official Nim tarball and unpacks
# official LLVM 18 .deb packages via `dpkg-deb -x` under ~/.local/talqor_linux_tools
# (persistent across WSL2 VM restarts, unlike /tmp).
set -euo pipefail

TOOLS_DIR="${TOOLS_DIR:-$HOME/.local/talqor_linux_tools}"
mkdir -p "$TOOLS_DIR/debs" "$TOOLS_DIR/llvm-18-root" "$HOME/.local/bin"

NIM_VER="2.2.2"
NIM_TAR="$TOOLS_DIR/nim-${NIM_VER}-linux_x64.tar.xz"
NIM_URL="https://nim-lang.org/download/nim-${NIM_VER}-linux_x64.tar.xz"
if [ ! -x "$TOOLS_DIR/nim-${NIM_VER}/bin/nim" ]; then
  if [ ! -f "$NIM_TAR" ]; then
    echo "Downloading Nim ${NIM_VER}..."
    curl -fL --retry 3 -o "$NIM_TAR" "$NIM_URL"
  fi
  echo "Extracting Nim ${NIM_VER}..."
  tar -xJf "$NIM_TAR" -C "$TOOLS_DIR"
fi
ln -sfn "$TOOLS_DIR/nim-${NIM_VER}/bin/nim" "$HOME/.local/bin/nim"

LLVM_PREFIX="$TOOLS_DIR/llvm-18"
if [ ! -x "$LLVM_PREFIX/bin/clang" ] || [ ! -e "$LLVM_PREFIX/lib/libLLVM-18.so" ]; then
  echo "Fetching LLVM 18 .deb package list from TUNA mirror..."
  python3 - "$TOOLS_DIR/debs" <<'PY'
import re, sys, urllib.request, pathlib

debs_dir = pathlib.Path(sys.argv[1])
candidates = [
    "https://mirrors.tuna.tsinghua.edu.cn/llvm-apt/jammy/pool/main/l/llvm-toolchain-18/",
    "https://mirrors.tuna.tsinghua.edu.cn/ubuntu/pool/universe/l/llvm-toolchain-18/",
    "https://mirrors.ustc.edu.cn/ubuntu/pool/universe/l/llvm-toolchain-18/",
]
needed = [
    "libllvm18",
    "libclang-cpp18",
    "clang-18",
    "libclang-common-18-dev",
    "llvm-18-linker-tools",
]
selected_url = None
picked = {}
for base in candidates:
    try:
        html = urllib.request.urlopen(base, timeout=15).read().decode("utf-8", "replace")
    except Exception as exc:
        print(f"Mirror failed {base}: {exc}", flush=True)
        continue
    found = {}
    for pkg in needed:
        pat = rf'href="({re.escape(pkg)}_[^"]+_amd64\.deb)"'
        matches = sorted(set(re.findall(pat, html)))
        if not matches:
            # also check _all.deb for libclang-common-18-dev
            pat_all = rf'href="({re.escape(pkg)}_[^"]+_all\.deb)"'
            matches = sorted(set(re.findall(pat_all, html)))
        if matches:
            # Prefer 18.1.8 if present, else last sorted
            pref = [m for m in matches if "18.1.8" in m]
            found[pkg] = pref[-1] if pref else matches[-1]
    if "libllvm18" in found and "clang-18" in found and "libclang-cpp18" in found:
        selected_url = base
        picked = found
        break

if not selected_url:
    raise SystemExit("ERROR: Could not locate LLVM 18 .deb packages on any mirror")

print(f"Selected mirror: {selected_url}", flush=True)
for pkg, fname in picked.items():
    dst = debs_dir / fname
    if not dst.is_file() or dst.stat().st_size == 0:
        url = selected_url + fname
        print(f"Downloading {fname} ...", flush=True)
        urllib.request.urlretrieve(url, dst)
    print(f"  {fname}: {dst.stat().st_size / (1024*1024):.2f} MB", flush=True)
PY

  for deb in "$TOOLS_DIR/debs"/*.deb; do
    echo "Unpacking $(basename "$deb")..."
    dpkg-deb -x "$deb" "$TOOLS_DIR/llvm-18-root"
  done

  ln -sfn "$TOOLS_DIR/llvm-18-root/usr/lib/llvm-18" "$LLVM_PREFIX"
  # Ensure `bin/clang` and `lib/libLLVM-18.so` exist in prefix
  if [ ! -e "$LLVM_PREFIX/bin/clang" ] && [ -e "$LLVM_PREFIX/bin/clang-18" ]; then
    ln -sfn "$LLVM_PREFIX/bin/clang-18" "$LLVM_PREFIX/bin/clang"
  fi
  if [ ! -e "$LLVM_PREFIX/lib/libLLVM-18.so" ]; then
    SO_TARGET=$(ls "$TOOLS_DIR/llvm-18-root/usr/lib/x86_64-linux-gnu"/libLLVM-18.so* "$LLVM_PREFIX/lib"/libLLVM.so.18* "$LLVM_PREFIX/lib"/libLLVM-18.so* 2>/dev/null | head -n 1 || true)
    if [ -n "$SO_TARGET" ]; then
      ln -sfn "$SO_TARGET" "$LLVM_PREFIX/lib/libLLVM-18.so"
    fi
  fi
  # Ensure libLLVM-18.so and libclang-cpp.so.18 are findable in $LLVM_PREFIX/lib
  for lib in "$TOOLS_DIR/llvm-18-root/usr/lib/x86_64-linux-gnu"/libLLVM*.so* "$TOOLS_DIR/llvm-18-root/usr/lib/x86_64-linux-gnu"/libclang-cpp*.so*; do
    [ -e "$lib" ] || continue
    dst="$LLVM_PREFIX/lib/$(basename "$lib")"
    [ "$lib" -ef "$dst" ] || ln -sfn "$lib" "$dst"
  done
  if [ ! -e "$LLVM_PREFIX/lib/libLLVM-18.so" ]; then
    SO_TARGET=$(ls "$LLVM_PREFIX/lib"/libLLVM-18.so* "$LLVM_PREFIX/lib"/libLLVM.so.18* 2>/dev/null | head -n 1 || true)
    if [ -n "$SO_TARGET" ]; then
      ln -sfn "$SO_TARGET" "$LLVM_PREFIX/lib/libLLVM-18.so"
    fi
  fi
fi

export LD_LIBRARY_PATH="$LLVM_PREFIX/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
echo "=== VERIFY ==="
"$HOME/.local/bin/nim" --version | head -n 1
"$LLVM_PREFIX/bin/clang" --version | head -n 1
echo "--- ldd clang ---"
ldd "$LLVM_PREFIX/bin/clang" | grep -E "not found|libLLVM|libclang" || true
echo "--- ldd libLLVM-18.so ---"
ldd "$LLVM_PREFIX/lib/libLLVM-18.so" | grep -E "not found" || echo "ALL_LIBS_FOUND"
ls -lh "$LLVM_PREFIX/lib"/libLLVM*.so* | head -n 10
