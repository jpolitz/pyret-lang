#!/usr/bin/env bash
set -euo pipefail

FORMAL_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CACHE_DIR="${LEAN_WASM_CACHE:-$FORMAL_DIR/wasm/lean-runtime}"
OUT_DIR="${FORMAL_DIR}/wasm/dist"

for tool in lake emcc em++; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "build-wasm.sh: '$tool' not found on PATH" >&2
    exit 1
  fi
done

LEAN_WASM_CACHE="$CACHE_DIR" "$FORMAL_DIR/wasm/build-lean-runtime.sh"

cd "$FORMAL_DIR"
lake build

mkdir -p "$OUT_DIR" "$FORMAL_DIR/.lake/build/wasm_obj"
rm -rf "$FORMAL_DIR/.lake/build/wasm_obj"/*

for cfile in "$FORMAL_DIR"/.lake/build/ir/StaticPyret/*.c "$FORMAL_DIR/.lake/build/ir/StaticPyret.c"; do
  if [ -f "$cfile" ]; then
    base="$(basename "${cfile%.c}")"
    emcc -O3 -ffunction-sections -fdata-sections -fwasm-exceptions -DNDEBUG -DLEAN_EMSCRIPTEN \
      -UUSE_GMP -ULEAN_USE_GMP -ULEAN_MULTI_THREAD -ULEAN_MIMALLOC \
      -Wno-unused-parameter -Wno-unused-label -Wno-unused-but-set-variable \
      -I"$CACHE_DIR/include" -c "$cfile" -o "$FORMAL_DIR/.lake/build/wasm_obj/${base}.o"
  fi
done

emcc -O3 -ffunction-sections -fdata-sections -fwasm-exceptions -DNDEBUG -DLEAN_EMSCRIPTEN \
  -UUSE_GMP -ULEAN_USE_GMP -ULEAN_MULTI_THREAD -ULEAN_MIMALLOC \
  -I"$CACHE_DIR/include" -c "$FORMAL_DIR/wasm/entry.c" -o "$FORMAL_DIR/.lake/build/wasm_obj/entry.o"

em++ -O3 -fwasm-exceptions \
  "$FORMAL_DIR/.lake/build/wasm_obj"/*.o \
  "$CACHE_DIR/libInit.a" \
  "$CACHE_DIR/libleanrt.a" \
  -Wl,--gc-sections \
  -sMODULARIZE=1 \
  -sEXPORT_NAME=createStaticPyretChecker \
  -sALLOW_MEMORY_GROWTH=1 \
  -sSTACK_SIZE=8388608 \
  -sENVIRONMENT=web,worker,node \
  -sERROR_ON_UNDEFINED_SYMBOLS=0 \
  -sEXPORTED_FUNCTIONS='["_sp_call","_malloc","_free"]' \
  -sEXPORTED_RUNTIME_METHODS='["UTF8ToString","stringToUTF8","lengthBytesUTF8"]' \
  -o "$OUT_DIR/checker.js"
