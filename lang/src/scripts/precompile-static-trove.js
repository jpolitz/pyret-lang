'use strict';

const fs = require('fs');
const path = require('path');

async function main() {
  const outDirArg = process.argv[2];
  const langRoot = path.resolve(__dirname, '..', '..');
  const outDir = outDirArg ? path.resolve(outDirArg) : path.join(langRoot, 'build', 'precompiled-trove');

  const spIndexCandidates = [
    path.join(langRoot, 'build', 'ts-compiler', 'static', 'index.js'),
    path.resolve(__dirname, '..', '..', 'build', 'ts-compiler', 'static', 'index.js'),
  ];
  const spIndexPath = spIndexCandidates.find((p) => fs.existsSync(p));
  if (!spIndexPath) {
    throw new Error('Could not find build/ts-compiler/static/index.js');
  }

  const SP = require(spIndexPath);
  await SP.initLeanWasm();

  fs.rmSync(outDir, { recursive: true, force: true });
  fs.mkdirSync(outDir, { recursive: true });

  const troveDir = path.join(langRoot, 'src', 'arr', 'static-trove');
  const troveNames = fs
    .readdirSync(troveDir)
    .filter((f) => f.endsWith('.arr'))
    .map((f) => f.slice(0, -4))
    .sort();

  const skipDirectImport = new Set(['prelude', 'starter2024', 'dcic2024', 'essentials2024']);
  const importLines = troveNames
    .filter((nm) => !skipDirectImport.has(nm))
    .map((nm, idx) => `import ${nm} as _M${idx}`);

  const workloads = [
    ['use static prelude', ...importLines, '0'].join('\n'),
    'use static starter2024\n0\n',
    'use static essentials2020\n0\n',
    'use static essentials2021\n0\n',
    'use static dcic2024\n0\n',
    'use static essentials2024\n0\n',
  ];

  for (const noGas of [true, false]) {
    for (let i = 0; i < workloads.length; i++) {
      SP.resetDefaultModuleSession();
      SP.compileStatic(workloads[i], {
        uri: `precompile-warmup-${i}.arr`,
        baseDir: langRoot,
        compiledDir: outDir,
        checkMode: false,
        noGas,
        requireContextHeader: true,
        staticFlagEnabled: true,
      });
    }
  }

  for (const fn of fs.readdirSync(outDir)) {
    if (fn.startsWith('static-v2-leaf_')) {
      fs.unlinkSync(path.join(outDir, fn));
    }
  }
}

main().catch((err) => {
  process.stderr.write((err && err.stack ? err.stack : String(err)) + '\n');
  process.exit(1);
});
