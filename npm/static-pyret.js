#!/usr/bin/env node
'use strict';

const os = require('os');
const path = require('path');

try {
  const nodeModule = require('module');
  if (typeof nodeModule.enableCompileCache === 'function') {
    const v8CacheDir = process.env.NODE_COMPILE_CACHE || path.join(os.tmpdir(), 'static-pyret-v8-cache');
    nodeModule.enableCompileCache(v8CacheDir);
  }
} catch (_e) {}

const fs = require('fs');
const { version } = require('./package.json');

const cliCandidates = [
  path.join(__dirname, '..', 'lang', 'build', 'ts-compiler', 'static-cli.js'),
  path.join(__dirname, 'pyret-lang', 'build', 'ts-compiler', 'static-cli.js'),
];
const cliPath = cliCandidates.find((p) => fs.existsSync(p));
if (!cliPath) {
  process.stderr.write(
    'static-pyret is not built yet (missing build/ts-compiler/static-cli.js). Run `npm run build` in npm/ or `make ts-compiler` in lang/.\n'
  );
  process.exit(1);
}

const precompiledCandidates = [
  path.join(__dirname, '..', 'lang', 'build', 'precompiled-trove'),
  path.join(__dirname, 'pyret-lang', 'precompiled-trove'),
];

const { runStaticPyretCli } = require(cliPath);
runStaticPyretCli(process.argv.slice(2), {
  version,
  precompiledTroveDirs: precompiledCandidates,
}).then(
  (code) => process.exit(code),
  (err) => {
    process.stderr.write((err && err.message ? err.message : String(err)) + '\n');
    process.exit(1);
  }
);
