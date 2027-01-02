#!/usr/bin/env bash
set -euo pipefail

FORMAL_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CACHE_DIR="${LEAN_WASM_CACHE:-$FORMAL_DIR/wasm/lean-runtime}"
LIBUV_TAG="v1.48.0"

for tool in lean emcc em++ emar git; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "build-lean-runtime.sh: '$tool' not found on PATH" >&2
    exit 1
  fi
done

cd "$FORMAL_DIR"
LEAN_TAG="$(sed 's/.*://' lean-toolchain | tr -d '[:space:]')"
TOOLCHAIN_DIR="$(lean --print-prefix)"
LEAN_GITHASH="$(lean --githash)"
STAMP="$CACHE_DIR/.complete-$LEAN_TAG"

if [ -f "$STAMP" ] && [ -f "$CACHE_DIR/libleanrt.a" ] && [ -f "$CACHE_DIR/libInit.a" ]; then
  exit 0
fi

LEAN_REPO="$CACHE_DIR/lean4-src"
LEAN_SRC="$LEAN_REPO/src"
LIBUV_DIR="$CACHE_DIR/libuv-src"

mkdir -p "$CACHE_DIR"

if [ ! -d "$LEAN_REPO/.git" ]; then
  git clone --depth 1 --filter=blob:none --sparse --branch "$LEAN_TAG" https://github.com/leanprover/lean4.git "$LEAN_REPO"
  git -C "$LEAN_REPO" sparse-checkout set src/include src/initialize src/runtime src/util
  git -C "$LEAN_REPO" apply "$FORMAL_DIR/wasm/lean-runtime-emscripten.patch"
fi

if [ ! -d "$LIBUV_DIR/.git" ]; then
  git clone --depth 1 --filter=blob:none --sparse --branch "$LIBUV_TAG" https://github.com/libuv/libuv.git "$LIBUV_DIR"
  git -C "$LIBUV_DIR" sparse-checkout set include
fi

rm -rf "$CACHE_DIR/include" "$CACHE_DIR/rt_obj" "$CACHE_DIR/init_c" "$CACHE_DIR/init_obj" "$CACHE_DIR/libleanrt.a" "$CACHE_DIR/libInit.a"
mkdir -p "$CACHE_DIR/include/lean" "$CACHE_DIR/rt_obj" "$CACHE_DIR/init_c" "$CACHE_DIR/init_obj"

cp "$LEAN_SRC/include/lean/lean.h" "$CACHE_DIR/include/lean/lean.h"
cp "$LEAN_SRC/include/lean/lean_gmp.h" "$CACHE_DIR/include/lean/lean_gmp.h"
cp "$LEAN_SRC/include/lean/lean_libuv.h" "$CACHE_DIR/include/lean/lean_libuv.h"
cp "$TOOLCHAIN_DIR/include/lean/version.h" "$CACHE_DIR/include/lean/version.h"

cat > "$CACHE_DIR/include/lean/config.h" <<'CONFIG'
#pragma once
#include <lean/version.h>
#define LEAN_IS_STAGE0 0
#define LEAN_EMSCRIPTEN 1
CONFIG

cat > "$CACHE_DIR/include/githash.h" <<GITHASH
#pragma once
#define LEAN_GITHASH "$LEAN_GITHASH"
GITHASH

RT_SRCS=(
  debug.cpp thread.cpp mpz.cpp utf8.cpp object.cpp apply.cpp exception.cpp
  interrupt.cpp memory.cpp stackinfo.cpp compact.cpp init_module.cpp io.cpp
  hash.cpp byteslice.cpp platform.cpp alloc.cpp allocprof.cpp sharecommon.cpp
  stack_overflow.cpp process.cpp object_ref.cpp mpn.cpp mutex.cpp libuv.cpp
  uv/net_addr.cpp uv/event_loop.cpp uv/timer.cpp uv/tcp.cpp uv/udp.cpp
  uv/dns.cpp uv/system.cpp uv/signal.cpp openssl.cpp cadical.cpp
)
for f in "${RT_SRCS[@]}"; do
  em++ -std=c++20 -O3 -ffunction-sections -fdata-sections -fwasm-exceptions -DNDEBUG -DLEAN_EMSCRIPTEN -DLEAN_EXPORTING \
    -DLEAN_BUILD_TYPE=Release -UUSE_GMP -ULEAN_USE_GMP -ULEAN_MULTI_THREAD -ULEAN_MIMALLOC \
    -include mutex -I"$CACHE_DIR/include" -I"$LEAN_SRC" -I"$LIBUV_DIR/include" \
    -c "$LEAN_SRC/runtime/$f" -o "$CACHE_DIR/rt_obj/$(echo "$f" | tr '/' '_').o"
done
emar rcs "$CACHE_DIR/libleanrt.a" "$CACHE_DIR/rt_obj"/*.o

INIT_ROOT="$TOOLCHAIN_DIR/src/lean"
export INIT_ROOT CACHE_DIR TOOLCHAIN_DIR
find "$INIT_ROOT/Init.lean" "$INIT_ROOT/Init" -name '*.lean' | sort | xargs -P "${JOBS:-4}" -I{} bash -c '
  set -euo pipefail
  rel="${1#"$INIT_ROOT"/}"
  mod="$(echo "${rel%.lean}" | tr "/" "_")"
  "$TOOLCHAIN_DIR/bin/lean" -R "$INIT_ROOT" --c="$CACHE_DIR/init_c/$mod.c" "$1"
  emcc -O3 -ffunction-sections -fdata-sections -fwasm-exceptions -DNDEBUG -DLEAN_EMSCRIPTEN \
    -UUSE_GMP -ULEAN_USE_GMP -ULEAN_MULTI_THREAD -ULEAN_MIMALLOC \
    -Wno-unused-parameter -Wno-unused-label -Wno-unused-but-set-variable \
    -I"$CACHE_DIR/include" -c "$CACHE_DIR/init_c/$mod.c" -o "$CACHE_DIR/init_obj/$mod.o"
' _ {}
emar rcs "$CACHE_DIR/libInit.a" "$CACHE_DIR/init_obj"/*.o

touch "$STAMP"
