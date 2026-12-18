#!/bin/bash
set -e

cd "$(dirname "$0")"

(cd ../lang && npm ci && make phaseA libA)

(cd ../lang && make ts-compiler static-wasm)
if [ "${PYRET_NPM_TS:-}" = "1" ]; then
  (cd ../lang && make ts-libA)
fi

rm -rf pyret-lang
mkdir -p pyret-lang/build pyret-lang/src/arr pyret-lang/src/js pyret-lang/src/scripts pyret-lang/lib pyret-lang/formal/wasm
cp -r ../lang/build/phaseA pyret-lang/build/
cp -r ../lang/build/ts-compiler pyret-lang/build/
if [ "${PYRET_NPM_TS:-}" != "1" ]; then
  rm -f pyret-lang/build/ts-compiler/pyret.js
fi
cp -r ../lang/formal/wasm/dist pyret-lang/formal/wasm/
cp -r ../lang/src/arr/compiler ../lang/src/arr/trove ../lang/src/arr/static-trove pyret-lang/src/arr/
cp -r ../lang/src/js/trove ../lang/src/js/base ../lang/src/js/static pyret-lang/src/js/
cp ../lang/src/scripts/standalone-configA.json pyret-lang/src/scripts/
cp ../lang/src/scripts/precompile-static-trove.js pyret-lang/src/scripts/
cp -r ../lang/lib/jglr pyret-lang/lib/
NODE_PATH="$(cd ../lang/node_modules && pwd)" node pyret-lang/src/scripts/precompile-static-trove.js pyret-lang/precompiled-trove
