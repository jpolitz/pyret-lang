#!/usr/bin/env bash
set -euo pipefail

FORMAL_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CACHE_DIR="${LEAN_WASM_CACHE:-$FORMAL_DIR/wasm/lean-runtime}"
OUT_DIR="${FORMAL_DIR}/wasm/dist"
OBJ_DIR="${FORMAL_DIR}/.lake/build/wasm_obj"

for tool in lake emcc em++; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "build-wasm.sh: '$tool' not found on PATH" >&2
    exit 1
  fi
done

LEAN_WASM_CACHE="$CACHE_DIR" "$FORMAL_DIR/wasm/build-lean-runtime.sh"

cd "$FORMAL_DIR"
lake build

mkdir -p "$OUT_DIR" "$OBJ_DIR"
rm -rf "$OBJ_DIR"/* "$OUT_DIR"/checker.js "$OUT_DIR"/checker.wasm "$OUT_DIR"/eval.js "$OUT_DIR"/eval.wasm

CHECK_MODS=(
  Types
  PrimId
  Syntax
  DynSyntax
  Wire
  VCGen
  Subtyping
  PrimSig
  Typing
  Checker
  ModuleCheck
  WasmCheckEntry
)

EVAL_ONLY_MODS=(
  Prim
  DynSemantics
  DynEval
  Modules
  WasmEntry
)

export FORMAL_DIR CACHE_DIR OBJ_DIR
printf '%s\n' "${CHECK_MODS[@]}" | xargs -P "${JOBS:-4}" -I{} bash -c '
  set -euo pipefail
  mod="$1"
  cfile="$FORMAL_DIR/.lake/build/ir/StaticPyret/${mod}.c"
  emcc -Oz -ffunction-sections -fdata-sections -fwasm-exceptions -DNDEBUG -DLEAN_EMSCRIPTEN \
    -UUSE_GMP -ULEAN_USE_GMP -ULEAN_MULTI_THREAD -ULEAN_MIMALLOC \
    -Wno-unused-parameter -Wno-unused-label -Wno-unused-but-set-variable \
    -I"$CACHE_DIR/include" -c "$cfile" -o "$OBJ_DIR/${mod}.o"
' _ {}

printf '%s\n' "${EVAL_ONLY_MODS[@]}" | xargs -P "${JOBS:-4}" -I{} bash -c '
  set -euo pipefail
  mod="$1"
  cfile="$FORMAL_DIR/.lake/build/ir/StaticPyret/${mod}.c"
  emcc -O3 -ffunction-sections -fdata-sections -fwasm-exceptions -DNDEBUG -DLEAN_EMSCRIPTEN \
    -UUSE_GMP -ULEAN_USE_GMP -ULEAN_MULTI_THREAD -ULEAN_MIMALLOC \
    -Wno-unused-parameter -Wno-unused-label -Wno-unused-but-set-variable \
    -I"$CACHE_DIR/include" -c "$cfile" -o "$OBJ_DIR/${mod}.o"
' _ {}

emcc -Oz -ffunction-sections -fdata-sections -fwasm-exceptions -DNDEBUG -DLEAN_EMSCRIPTEN -DSP_CHECK_ONLY \
  -UUSE_GMP -ULEAN_USE_GMP -ULEAN_MULTI_THREAD -ULEAN_MIMALLOC \
  -I"$CACHE_DIR/include" -c "$FORMAL_DIR/wasm/entry.c" -o "$OBJ_DIR/entry_check.o"

emcc -O3 -ffunction-sections -fdata-sections -fwasm-exceptions -DNDEBUG -DLEAN_EMSCRIPTEN \
  -UUSE_GMP -ULEAN_USE_GMP -ULEAN_MULTI_THREAD -ULEAN_MIMALLOC \
  -I"$CACHE_DIR/include" -c "$FORMAL_DIR/wasm/entry.c" -o "$OBJ_DIR/entry_eval.o"

CHECK_OBJS=()
for mod in "${CHECK_MODS[@]}"; do
  CHECK_OBJS+=("$OBJ_DIR/${mod}.o")
done

EVAL_OBJS=("${CHECK_OBJS[@]}")
for mod in "${EVAL_ONLY_MODS[@]}"; do
  EVAL_OBJS+=("$OBJ_DIR/${mod}.o")
done

COMMON_LINK_FLAGS=(
  "$CACHE_DIR/libInit.a"
  "$CACHE_DIR/libleanrt.a"
  -Wl,--gc-sections
  -sMODULARIZE=1
  -sALLOW_MEMORY_GROWTH=1
  -sSTACK_SIZE=8388608
  -sENVIRONMENT=web,worker,node
  -sERROR_ON_UNDEFINED_SYMBOLS=0
  -sEXPORTED_FUNCTIONS='["_sp_call","_malloc","_free"]'
  -sEXPORTED_RUNTIME_METHODS='["UTF8ToString","stringToUTF8","lengthBytesUTF8"]'
)

em++ -Oz -fwasm-exceptions \
  "${CHECK_OBJS[@]}" \
  "$OBJ_DIR/entry_check.o" \
  "${COMMON_LINK_FLAGS[@]}" \
  -sEXPORT_NAME=createStaticPyretChecker \
  -o "$OUT_DIR/checker.js"

em++ -O3 -fwasm-exceptions \
  "${EVAL_OBJS[@]}" \
  "$OBJ_DIR/entry_eval.o" \
  "${COMMON_LINK_FLAGS[@]}" \
  -sEXPORT_NAME=createStaticPyretEvaluator \
  -o "$OUT_DIR/eval.js"
