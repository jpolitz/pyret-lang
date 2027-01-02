'use strict';

const fs = require('fs');
const path = require('path');

const modeOrOut = process.argv[2];
if (!modeOrOut) {
  console.error('usage: node make-static-pyret-entry.js <output-file> | --wrap <bundle-file>');
  process.exit(1);
}

const pyretRoot = path.resolve(__dirname, '..', '..', 'pyret');

if (modeOrOut === '--wrap') {
  const bundlePath = process.argv[3];
  if (!bundlePath) {
    console.error('usage: node make-static-pyret-entry.js --wrap <bundle-file>');
    process.exit(1);
  }
  const checkerJsSrc = fs.readFileSync(path.join(pyretRoot, 'formal', 'wasm', 'dist', 'checker.js'), 'utf8');
  const wasmB64 = fs.readFileSync(path.join(pyretRoot, 'formal', 'wasm', 'dist', 'checker.wasm')).toString('base64');
  const rawBundle = fs.readFileSync(bundlePath, 'utf8');
  const header = [
    '(function() {',
    '  var module = { exports: {} };',
    '  var exports = module.exports;',
    checkerJsSrc,
    '  globalThis.__STATIC_PYRET_CHECKER_FACTORY__ = module.exports;',
    '  globalThis.__STATIC_PYRET_WASM_B64__ = ' + JSON.stringify(wasmB64) + ';',
    '})();',
    rawBundle,
  ].join('\n');
  fs.writeFileSync(bundlePath, header, 'utf8');
  process.exit(0);
}

const out = modeOrOut;
const amdMain = path.join(pyretRoot, 'build', 'ts-compiler', 'interop', 'amd.js');
const stdlibMain = path.join(pyretRoot, 'build', 'ts-compiler', 'static', 'stdlib.js');
const staticPyretMain = path.join(pyretRoot, 'build', 'ts-compiler', 'static', 'index.js');
const staticRtMain = path.join(pyretRoot, 'src', 'js', 'static', 'static-runtime.js');
const cpoStaticUiMain = path.resolve(__dirname, '..', 'web', 'js', 'cpo-static-main.js');

const amdModules = {
  'pyret-base/js/pyret-tokenizer': 'src/js/base/pyret-tokenizer.js',
  'pyret-base/js/static-pyret-parser': 'build/ts-compiler/js/static-pyret-parser.js',
  'pyret-base/js/static-lezer-parser': 'build/ts-compiler/js/static-lezer-parser.js',
  'pyret-base/js/pyret-parser': 'build/ts-compiler/js/pyret-parser.js',
  'pyret-base/js/js-numbers': 'src/js/base/js-numbers.js',
  'pyret-base/js/type-util': 'src/js/base/type-util.js',
  'jglr/jglr': 'lib/jglr/jglr.js',
  'jglr/rnglr': 'lib/jglr/rnglr.js',
  'jglr/cyclicJSON': 'lib/jglr/cyclicJSON.js',
};

const troveDir = path.join(pyretRoot, 'src', 'arr', 'static-trove');
const troveFiles = fs.readdirSync(troveDir).filter((f) => f.endsWith('.arr')).sort();

let entry = '';
entry += 'var rtmPkg = require(' + JSON.stringify(staticRtMain) + ');\n';
entry += 'if (typeof globalThis !== "undefined") { globalThis.StaticPyretRuntime = rtmPkg; }\n';
entry += 'var amd = require(' + JSON.stringify(amdMain) + ');\n';
for (const [name, rel] of Object.entries(amdModules)) {
  const src = fs.readFileSync(path.join(pyretRoot, rel), 'utf8');
  entry += 'amd.registerModuleSource(' + JSON.stringify(name) + ', ' + JSON.stringify(src) + ');\n';
}
entry += 'var stdlibPkg = require(' + JSON.stringify(stdlibMain) + ');\n';
for (const fname of troveFiles) {
  const modName = fname.slice(0, -4);
  const src = fs.readFileSync(path.join(troveDir, fname), 'utf8');
  entry += 'stdlibPkg.registerStaticTroveSource(' + JSON.stringify(modName) + ', ' + JSON.stringify(src) + ');\n';
}
const jsTroveDir = path.join(pyretRoot, 'build', 'ts-compiler', 'static', 'trove');
if (fs.existsSync(jsTroveDir)) {
  const jsTroveFiles = fs.readdirSync(jsTroveDir).filter((f) => f.endsWith('.js')).sort();
  for (const fname of jsTroveFiles) {
    const modName = fname.slice(0, -3);
    const src = fs.readFileSync(path.join(jsTroveDir, fname), 'utf8');
    entry += 'stdlibPkg.registerStaticJsTroveSource(' + JSON.stringify(modName) + ', ' + JSON.stringify(src) + ');\n';
  }
}
entry += 'function decodeWasmBytes(b64) {\n';
entry += '  if (typeof atob === "function") {\n';
entry += '    var bin = atob(b64);\n';
entry += '    var arr = new Uint8Array(bin.length);\n';
entry += '    for (var i = 0; i < bin.length; i++) arr[i] = bin.charCodeAt(i);\n';
entry += '    return arr;\n';
entry += '  }\n';
entry += '  return new Uint8Array(Buffer.from(b64, "base64"));\n';
entry += '}\n';
entry += 'var cachedWasmBytes = null;\n';
entry += 'function instantiateBundledLeanWasm() {\n';
entry += '  var wasmB64 = globalThis.__STATIC_PYRET_WASM_B64__;\n';
entry += '  var createCheckerMod = globalThis.__STATIC_PYRET_CHECKER_FACTORY__;\n';
entry += '  if (!cachedWasmBytes) cachedWasmBytes = decodeWasmBytes(wasmB64);\n';
entry += '  var fn = typeof createCheckerMod === "function" ? createCheckerMod : createCheckerMod.default;\n';
entry += '  return fn({\n';
entry += '    instantiateWasm: function(imports, successCallback) {\n';
entry += '      WebAssembly.instantiate(cachedWasmBytes, imports).then(function(res) {\n';
entry += '        successCallback(res.instance, res.module);\n';
entry += '      });\n';
entry += '      return {};\n';
entry += '    }\n';
entry += '  });\n';
entry += '}\n';
entry += 'var staticPyret = require(' + JSON.stringify(staticPyretMain) + ');\n';
entry += 'function initBundledLeanWasm() {\n';
entry += '  return staticPyret.initLeanWasm(instantiateBundledLeanWasm);\n';
entry += '}\n';
entry += 'var uiPkg = require(' + JSON.stringify(cpoStaticUiMain) + ');\n';
entry += 'var bundleObj = { amd: amd, staticPyret: staticPyret, runtimePkg: rtmPkg, initBundledLeanWasm: initBundledLeanWasm };\n';
entry += 'if (typeof window !== "undefined") { window.StaticPyretBundle = bundleObj; }\n';
entry += 'if (typeof document !== "undefined" && document.getElementById("REPL")) {\n';
entry += '  uiPkg.bootStaticPyretCPO(bundleObj);\n';
entry += '}\n';
entry += 'module.exports = bundleObj;\n';

fs.mkdirSync(path.dirname(path.resolve(out)), { recursive: true });
fs.writeFileSync(out, entry, 'utf8');
