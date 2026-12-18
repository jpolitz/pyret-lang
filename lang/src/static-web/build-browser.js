const fs = require('fs');
const path = require('path');
const browserify = require('browserify');

const langRoot = path.resolve(__dirname, '..', '..');
const outDir = path.join(langRoot, 'build', 'static-browser');
fs.mkdirSync(outDir, { recursive: true });

const amdSources = {
  'pyret-base/js/js-numbers': fs.readFileSync(path.join(langRoot, 'src', 'js', 'base', 'js-numbers.js'), 'utf8'),
  'pyret-base/js/type-util': fs.readFileSync(path.join(langRoot, 'src', 'js', 'base', 'type-util.js'), 'utf8'),
  'pyret-base/js/pyret-tokenizer': fs.readFileSync(path.join(langRoot, 'src', 'js', 'base', 'pyret-tokenizer.js'), 'utf8'),
  'pyret-base/js/pyret-parser': fs.readFileSync(path.join(langRoot, 'build', 'ts-compiler', 'js', 'pyret-parser.js'), 'utf8'),
  'pyret-base/js/static-pyret-parser': fs.readFileSync(path.join(langRoot, 'build', 'ts-compiler', 'js', 'static-pyret-parser.js'), 'utf8'),
  'pyret-base/js/static-lezer-parser': fs.readFileSync(path.join(langRoot, 'build', 'ts-compiler', 'js', 'static-lezer-parser.js'), 'utf8'),
  'jglr/jglr': fs.readFileSync(path.join(langRoot, 'lib', 'jglr', 'jglr.js'), 'utf8'),
  'jglr/rnglr': fs.readFileSync(path.join(langRoot, 'lib', 'jglr', 'rnglr.js'), 'utf8'),
  'jglr/cyclicJSON': fs.readFileSync(path.join(langRoot, 'lib', 'jglr', 'cyclicJSON.js'), 'utf8'),
};

const troveDir = path.join(langRoot, 'src', 'arr', 'static-trove');
const troveSources = {};
for (const fname of fs.readdirSync(troveDir)) {
  if (fname.endsWith('.arr')) {
    const modName = fname.slice(0, -4);
    troveSources[modName] = fs.readFileSync(path.join(troveDir, fname), 'utf8');
  }
}

const jsTroveDir = path.join(langRoot, 'build', 'ts-compiler', 'static', 'trove');
const jsTroveSources = {};
if (fs.existsSync(jsTroveDir)) {
  for (const fname of fs.readdirSync(jsTroveDir)) {
    if (fname.endsWith('.js')) {
      const modName = fname.slice(0, -3);
      jsTroveSources[modName] = fs.readFileSync(path.join(jsTroveDir, fname), 'utf8');
    }
  }
}

const staticRuntimeSrc = fs.readFileSync(path.join(langRoot, 'src', 'js', 'static', 'static-runtime.js'), 'utf8');
const entryPath = path.join(langRoot, 'build', 'ts-compiler', 'static', 'browser-entry.js');

const b = browserify([entryPath], { standalone: 'StaticPyretBundle' });
b.ignore('fs');
b.ignore('child_process');
b.ignore('vm');

b.bundle((err, buf) => {
  if (err) {
    process.stderr.write(String(err.stack || err) + '\n');
    process.exit(1);
  }
  const preloadLines = [
    '(function() {',
    '  const module = { exports: {} }; const exports = module.exports;',
    staticRuntimeSrc,
    '  globalThis.StaticPyretRuntime = module.exports;',
    `  globalThis.__STATIC_PYRET_AMD_SOURCES__ = ${JSON.stringify(amdSources)};`,
    `  globalThis.__STATIC_PYRET_TROVE_SOURCES__ = ${JSON.stringify(troveSources)};`,
    `  globalThis.__STATIC_PYRET_JS_TROVE_SOURCES__ = ${JSON.stringify(jsTroveSources)};`,
    '})();',
    buf.toString('utf8'),
  ].join('\n');

  fs.writeFileSync(path.join(outDir, 'static-pyret-browser.js'), preloadLines, 'utf8');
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
});
