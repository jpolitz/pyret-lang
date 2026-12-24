const fs = require('fs');
const path = require('path');
const browserify = require('browserify');

const langRoot = path.resolve(__dirname, '..', '..');
const outDir = path.join(langRoot, 'build', 'static-browser');
fs.mkdirSync(outDir, { recursive: true });

const jsNumsSrc = fs.readFileSync(path.join(langRoot, 'src', 'js', 'base', 'js-numbers.js'), 'utf8');

const amdSources = {
  'pyret-base/js/js-numbers': jsNumsSrc,
  'pyret-base/js/type-util': fs.readFileSync(path.join(langRoot, 'src', 'js', 'base', 'type-util.js'), 'utf8'),
  'pyret-base/js/pyret-tokenizer': fs.readFileSync(path.join(langRoot, 'src', 'js', 'base', 'pyret-tokenizer.js'), 'utf8'),
  'pyret-base/js/static-pyret-parser': fs.readFileSync(path.join(langRoot, 'build', 'ts-compiler', 'js', 'static-pyret-parser.js'), 'utf8'),
  'pyret-base/js/static-lezer-parser': fs.readFileSync(path.join(langRoot, 'build', 'ts-compiler', 'js', 'static-lezer-parser.js'), 'utf8'),
  'jglr/jglr': fs.readFileSync(path.join(langRoot, 'lib', 'jglr', 'jglr.js'), 'utf8'),
  'jglr/rnglr': fs.readFileSync(path.join(langRoot, 'lib', 'jglr', 'rnglr.js'), 'utf8'),
  'jglr/cyclicJSON': fs.readFileSync(path.join(langRoot, 'lib', 'jglr', 'cyclicJSON.js'), 'utf8'),
};

const troveDir = path.join(langRoot, 'src', 'arr', 'static-trove');
const troveSources = {};
for (const fname of fs.readdirSync(troveDir).sort()) {
  if (fname.endsWith('.arr')) {
    const modName = fname.slice(0, -4);
    troveSources[modName] = fs.readFileSync(path.join(troveDir, fname), 'utf8');
  }
}

const jsTroveDir = path.join(langRoot, 'build', 'ts-compiler', 'static', 'trove');
const jsTroveSources = {};
if (fs.existsSync(jsTroveDir)) {
  for (const fname of fs.readdirSync(jsTroveDir).sort()) {
    if (fname.endsWith('.js')) {
      const modName = fname.slice(0, -3);
      jsTroveSources[modName] = fs.readFileSync(path.join(jsTroveDir, fname), 'utf8');
    }
  }
}

const staticRuntimeSrc = fs.readFileSync(path.join(langRoot, 'src', 'js', 'static', 'static-runtime.js'), 'utf8');
const checkerJsSrc = fs.readFileSync(path.join(langRoot, 'formal', 'wasm', 'dist', 'checker.js'), 'utf8');
const checkerWasmB64 = fs.readFileSync(path.join(langRoot, 'formal', 'wasm', 'dist', 'checker.wasm')).toString('base64');

const entryPath = path.join(langRoot, 'build', 'ts-compiler', 'static', 'browser-entry.js');
const rendererEntryPath = path.join(langRoot, 'build', 'ts-compiler', 'static', 'renderer-browser-entry.js');

function runBrowserify(entryFile, standaloneName) {
  return new Promise((resolve, reject) => {
    const b = browserify([entryFile], { standalone: standaloneName });
    b.ignore('fs');
    b.ignore('child_process');
    b.ignore('vm');
    b.ignore('crypto');
    b.bundle((err, buf) => {
      if (err) reject(err);
      else resolve(buf.toString('utf8'));
    });
  });
}

function tryMinifyEsm(code) {
  const terserCandidates = [
    path.resolve(langRoot, '..', 'code.pyret.org', 'node_modules', 'terser'),
    'terser',
  ];
  for (const cand of terserCandidates) {
    try {
      const terser = require(cand);
      if (terser && typeof terser.minify === 'function') {
        return terser.minify(code, {
          module: true,
          compress: { passes: 1 },
          mangle: true,
        });
      }
    } catch (_e) {}
  }
  return Promise.resolve({ code });
}

async function buildAll() {
  const [evalUmdBody, renderUmdBody] = await Promise.all([
    runBrowserify(entryPath, 'StaticPyretBundle'),
    runBrowserify(rendererEntryPath, 'StaticPyretRendererBundle'),
  ]);

  const preloadCore = [
    '(function() {',
    '  const module = { exports: {} }; const exports = module.exports;',
    staticRuntimeSrc,
    '  globalThis.StaticPyretRuntime = module.exports;',
    `  globalThis.__STATIC_PYRET_AMD_SOURCES__ = ${JSON.stringify(amdSources)};`,
    `  globalThis.__STATIC_PYRET_TROVE_SOURCES__ = ${JSON.stringify(troveSources)};`,
    `  globalThis.__STATIC_PYRET_JS_TROVE_SOURCES__ = ${JSON.stringify(jsTroveSources)};`,
    '})();',
  ].join('\n');

  fs.writeFileSync(
    path.join(outDir, 'static-pyret-browser.js'),
    [preloadCore, evalUmdBody].join('\n'),
    'utf8'
  );

  const inlineWasmHeader = [
    '(function() {',
    '  var module = { exports: {} }; var exports = module.exports;',
    checkerJsSrc,
    '  globalThis.__STATIC_PYRET_CHECKER_FACTORY__ = module.exports;',
    `  globalThis.__STATIC_PYRET_WASM_B64__ = ${JSON.stringify(checkerWasmB64)};`,
    '})();',
  ].join('\n');

  const evalEsmRaw = [
    inlineWasmHeader,
    preloadCore,
    evalUmdBody,
    'const __sp = globalThis.StaticPyretBrowser;',
    'export const createPyret = __sp.createPyret;',
    'export const hermeticModuleLoader = __sp.hermeticModuleLoader;',
    'export const httpModuleLoader = __sp.httpModuleLoader;',
    'export const hostRpcModuleLoader = __sp.hostRpcModuleLoader;',
    'export const chaseModuleDependenciesAsync = __sp.chaseModuleDependenciesAsync;',
    'export const definePyretModule = __sp.definePyretModule;',
    'export const t = __sp.t;',
    'export const parseSectionDoc = __sp.parseSectionDoc;',
    'export const serializeSectionDoc = __sp.serializeSectionDoc;',
    'export const splitSourceOnSections = __sp.splitSourceOnSections;',
    'export const serializeSectionsToSource = __sp.serializeSectionsToSource;',
    'export const formatSectionMetaLiteral = __sp.formatSectionMetaLiteral;',
    'export const StaticPyret = __sp;',
    'export default __sp;',
  ].join('\n');

  const renderEsmRaw = [
    '(function() {',
    '  if (!globalThis.__STATIC_PYRET_JSNUMS_SRC__) {',
    `    globalThis.__STATIC_PYRET_JSNUMS_SRC__ = ${JSON.stringify(jsNumsSrc)};`,
    '  }',
    '})();',
    renderUmdBody,
    'const __spr = globalThis.StaticPyretRenderer;',
    'export const createPyretRenderer = __spr.createPyretRenderer;',
    'export const PYRET_OUTPUT_CSS = __spr.PYRET_OUTPUT_CSS;',
    'export const parsePyretLocString = __spr.parsePyretLocString;',
    'export default __spr;',
  ].join('\n');

  const [evalMin, renderMin] = await Promise.all([
    tryMinifyEsm(evalEsmRaw),
    tryMinifyEsm(renderEsmRaw),
  ]);

  fs.writeFileSync(path.join(outDir, 'pyret-eval.mjs'), evalMin.code || evalEsmRaw, 'utf8');
  fs.writeFileSync(path.join(outDir, 'pyret-render.mjs'), renderMin.code || renderEsmRaw, 'utf8');

  fs.copyFileSync(
    path.join(langRoot, 'formal', 'wasm', 'dist', 'checker.js'),
    path.join(outDir, 'checker.js')
  );
  fs.copyFileSync(
    path.join(langRoot, 'formal', 'wasm', 'dist', 'checker.wasm'),
    path.join(outDir, 'checker.wasm')
  );
  const vegaMinCandidate = path.join(langRoot, 'node_modules', 'vega', 'build', 'vega.min.js');
  if (fs.existsSync(vegaMinCandidate)) {
    fs.copyFileSync(vegaMinCandidate, path.join(outDir, 'vega.min.js'));
  }
  fs.copyFileSync(
    path.join(__dirname, 'index.html'),
    path.join(outDir, 'index.html')
  );
}

buildAll().catch((err) => {
  process.stderr.write(String((err && err.stack) || err) + '\n');
  process.exit(1);
});
