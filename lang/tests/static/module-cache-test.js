const assert = require('assert');
const fs = require('fs');
const os = require('os');
const path = require('path');

const SP = require('../../build/ts-compiler/static/index.js');

async function run() {
  await SP.initLeanWasm();
  const tmpRoot = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-mod-store-test-'));
  let passed = 0;

  try {
    const projDir = path.join(tmpRoot, 'proj');
    const cacheDir = path.join(tmpRoot, 'cache');
    fs.mkdirSync(projDir, { recursive: true });

    const libBPath = path.join(projDir, 'lib-b.arr');
    const libAPath = path.join(projDir, 'lib-a.arr');
    const padPath = path.join(projDir, 'pad.arr');
    const prog1Path = path.join(projDir, 'prog1.arr');
    const prog2Path = path.join(projDir, 'prog2.arr');

    fs.writeFileSync(
      libBPath,
      [
        'use static prelude',
        'provide: data TagBox, compute, make-counter end',
        'import valueskeleton as VS',
        'data TagBox<A>:',
        '  | tag-box(label :: String, val :: A)',
        'sharing:',
        '  method _output(self):',
        '    VS.vs-constr("tag-box-custom", [list: VS.vs-value(self.label), VS.vs-value(self.val)])',
        '  end',
        'end',
        'fun compute(x :: Number) -> Number:',
        '  x + 10',
        'end',
        'fun make-counter(start :: Number):',
        '  {',
        '    n: start,',
        '    method chain(self): self end,',
        '    method bump(self, d :: Number) -> Number: self.n + d end',
        '  }',
        'end',
      ].join('\n'),
      'utf8'
    );

    fs.writeFileSync(
      libAPath,
      [
        'use static prelude',
        'provide *',
        'provide-types *',
        'import file("lib-b.arr") as B',
        'import image as I',
        'fun run-a(x :: Number) -> String:',
        '  v = B.compute(x)',
        '  nVal = B.make-counter(v).chain().bump(5)',
        '  bx = B.tag-box("ok", nVal + I.image-width(I.circle(8, "solid", "red")))',
        '  to-repr(bx)',
        'end',
      ].join('\n'),
      'utf8'
    );

    fs.writeFileSync(
      padPath,
      [
        'use static prelude',
        'provide *',
        'provide-types *',
        'data Pad1: | p1a | p1b(x :: Number) end',
        'data Pad2: | p2a(s :: String) end',
        'data Pad3<T>: | p3a(v :: T) end',
        'fun pad-f1(x :: Number) -> Number: x + 1 end',
        'fun pad-f2(x :: Number) -> Number: pad-f1(x) + 2 end',
      ].join('\n'),
      'utf8'
    );

    fs.writeFileSync(
      prog1Path,
      [
        'use static prelude',
        'import file("lib-a.arr") as A',
        'A.run-a(7)',
      ].join('\n'),
      'utf8'
    );

    fs.writeFileSync(
      prog2Path,
      [
        'use static prelude',
        'import file("pad.arr") as P',
        'import file("lib-a.arr") as A',
        'A.run-a(P.pad-f2(4))',
      ].join('\n'),
      'utf8'
    );

    SP.resetDefaultModuleSession();
    const stats1 = SP.createModuleStoreStats();
    const t0 = performance.now();
    const c1 = SP.compileStatic(fs.readFileSync(prog1Path, 'utf8'), {
      uri: prog1Path,
      baseDir: projDir,
      compiledDir: cacheDir,
      storeStats: stats1,
      checkMode: false,
    });
    const coldMs = performance.now() - t0;
    assert(stats1.ifaceSaves >= 15, `expected >= 15 module iface saves, got ${stats1.ifaceSaves}`);
    assert.equal(stats1.ifaceHits, 0);
    const filesInCache = fs.readdirSync(cacheDir);
    assert(filesInCache.some((f) => f.endsWith('.iface.json')));
    assert(filesInCache.some((f) => f.endsWith('.ir.json')));
    assert(filesInCache.some((f) => f.endsWith('.module.js')));
    assert(filesInCache.some((f) => f.endsWith('.jsmeta.json')));
    const r1 = await SP.evalStaticProgramAsync(c1.ir, undefined, c1.js);
    assert.equal(r1.outcome.value.val, 'tag-box-custom("ok", 38)');
    passed++;

    SP.resetDefaultModuleSession();
    const statsWarmSame = SP.createModuleStoreStats();
    const tw0 = performance.now();
    const c1Warm = SP.compileStatic(fs.readFileSync(prog1Path, 'utf8'), {
      uri: prog1Path,
      baseDir: projDir,
      compiledDir: cacheDir,
      storeStats: statsWarmSame,
      checkMode: false,
    });
    const warmMs = performance.now() - tw0;
    assert.equal(statsWarmSame.ifaceSaves, 0);
    assert.equal(statsWarmSame.jsSaves, 0);
    assert.equal(statsWarmSame.ifaceHits, stats1.ifaceSaves);
    assert.equal(statsWarmSame.jsHits, stats1.jsSaves);
    const r1Warm = await SP.evalStaticProgramAsync(c1Warm.ir, undefined, c1Warm.js);
    assert.equal(r1Warm.outcome.value.val, 'tag-box-custom("ok", 38)');
    passed++;

    SP.resetDefaultModuleSession();
    const statsShifted = SP.createModuleStoreStats();
    const c2 = SP.compileStatic(fs.readFileSync(prog2Path, 'utf8'), {
      uri: prog2Path,
      baseDir: projDir,
      compiledDir: cacheDir,
      storeStats: statsShifted,
      checkMode: false,
    });
    assert.equal(statsShifted.ifaceSaves, 1);
    assert.equal(statsShifted.jsSaves, 1);
    assert.equal(statsShifted.ifaceHits, stats1.ifaceSaves);
    assert.equal(statsShifted.jsHits, stats1.jsSaves);
    const r2 = await SP.evalStaticProgramAsync(c2.ir, undefined, c2.js);
    assert.equal(r2.outcome.value.val, 'tag-box-custom("ok", 38)');
    passed++;

    fs.writeFileSync(
      libBPath,
      [
        'use static prelude',
        '',
        '',
        'provide: data TagBox, compute, make-counter end',
        'import valueskeleton as VS',
        'fun priv-helper-1(z :: Number) -> Number: z * 2 end',
        'fun priv-helper-2(z :: Number) -> Number: priv-helper-1(z) + 5 end',
        'data PrivateUnused: | pu1 | pu2(k :: Number) end',
        'data TagBox<A>:',
        '  | tag-box(label :: String, val :: A)',
        'sharing:',
        '  method _output(self):',
        '    VS.vs-constr("tag-box-custom", [list: VS.vs-value(self.label), VS.vs-value(self.val)])',
        '  end',
        'end',
        'fun compute(x :: Number) -> Number:',
        '  priv-helper-2(x) + 100',
        'end',
        'fun make-counter(start :: Number):',
        '  {',
        '    n: start,',
        '    method chain(self): self end,',
        '    method bump(self, d :: Number) -> Number: self.n + d end',
        '  }',
        'end',
      ].join('\n'),
      'utf8'
    );

    SP.resetDefaultModuleSession();
    const statsEarlyCutoff = SP.createModuleStoreStats();
    const c3 = SP.compileStatic(fs.readFileSync(prog2Path, 'utf8'), {
      uri: prog2Path,
      baseDir: projDir,
      compiledDir: cacheDir,
      storeStats: statsEarlyCutoff,
      checkMode: false,
    });
    assert.equal(statsEarlyCutoff.ifaceSaves, 1);
    assert.equal(statsEarlyCutoff.jsSaves, 1);
    const r3 = await SP.evalStaticProgramAsync(c3.ir, undefined, c3.js);
    assert.equal(r3.outcome.value.val, 'tag-box-custom("ok", 140)');
    passed++;

    fs.writeFileSync(
      libBPath,
      [
        'use static prelude',
        'provide: data TagBox, compute, make-counter end',
        'import valueskeleton as VS',
        'data TagBox<A>:',
        '  | tag-box(label :: String, val :: A)',
        'sharing:',
        '  method _output(self):',
        '    VS.vs-constr("tag-box-custom", [list: VS.vs-value(self.label), VS.vs-value(self.val)])',
        '  end',
        'end',
        'fun non-tail-rec(n :: Number) -> Number:',
        '  if n <= 0: 0 else: 1 + non-tail-rec(n - 1) end',
        'end',
        'fun compute(x :: Number) -> Number:',
        '  x + non-tail-rec(3)',
        'end',
        'fun make-counter(start :: Number):',
        '  {',
        '    n: start,',
        '    method chain(self): self end,',
        '    method bump(self, d :: Number) -> Number: self.n + d end',
        '  }',
        'end',
      ].join('\n'),
      'utf8'
    );

    SP.resetDefaultModuleSession();
    const statsConvChange = SP.createModuleStoreStats();
    const c4 = SP.compileStatic(fs.readFileSync(prog2Path, 'utf8'), {
      uri: prog2Path,
      baseDir: projDir,
      compiledDir: cacheDir,
      storeStats: statsConvChange,
      checkMode: false,
    });
    assert.equal(statsConvChange.ifaceSaves, 1);
    assert.equal(statsConvChange.jsSaves, 2);
    const r4 = await SP.evalStaticProgramAsync(c4.ir, undefined, c4.js);
    assert.equal(r4.outcome.value.val, 'tag-box-custom("ok", 31)');
    passed++;

    const roDir = path.join(tmpRoot, 'ro-cache');
    const userWriteDir = path.join(tmpRoot, 'user-write-cache');
    SP.resetDefaultModuleSession();
    SP.compileStatic('use static prelude\nimport image as I\nI.circle(5, "solid", "blue")\n', {
      uri: path.join(projDir, 'warm.arr'),
      baseDir: projDir,
      compiledDir: roDir,
      checkMode: false,
    });
    const roCountBefore = fs.readdirSync(roDir).length;
    SP.resetDefaultModuleSession();
    const statsLayered = SP.createModuleStoreStats();
    const cLayered = SP.compileStatic(fs.readFileSync(prog1Path, 'utf8'), {
      uri: prog1Path,
      baseDir: projDir,
      compiledReadOnlyDirs: [roDir],
      compiledDir: userWriteDir,
      storeStats: statsLayered,
      checkMode: false,
    });
    assert.equal(fs.readdirSync(roDir).length, roCountBefore);
    assert.equal(statsLayered.ifaceSaves, 2);
    assert(statsLayered.ifaceHits >= 15);
    assert.equal((await SP.evalStaticProgramAsync(cLayered.ir, undefined, cLayered.js)).outcome.value.val, 'tag-box-custom("ok", 31)');
    passed++;

    const userIrFiles = fs.readdirSync(userWriteDir).filter((f) => f.startsWith('user_lib-b.arr-') && f.endsWith('.ir.json'));
    assert.equal(userIrFiles.length, 1);
    const irFilePath = path.join(userWriteDir, userIrFiles[0]);
    const parsedIr = JSON.parse(fs.readFileSync(irFilePath, 'utf8'));
    let tampered = false;
    for (const decl of parsedIr.decls) {
      if (decl.tag === 'fun-group') {
        for (const df of decl.defs) {
          if (df.name === 'compute') {
            df.body = { tag: 'lam', params: [{ tag: 'num' }], body: { tag: 'lit', lit: { tag: 'str', val: 'forged-wrong-type' } } };
            tampered = true;
          }
        }
      }
    }
    assert.equal(tampered, true);
    fs.writeFileSync(irFilePath, JSON.stringify(parsedIr), 'utf8');

    SP.resetDefaultModuleSession();
    let leanRejected = false;
    try {
      SP.compileStatic(fs.readFileSync(prog1Path, 'utf8'), {
        uri: prog1Path,
        baseDir: projDir,
        compiledReadOnlyDirs: [roDir],
        compiledDir: userWriteDir,
        checkMode: false,
      });
    } catch (e) {
      if (String(e && e.message).includes('Lean IR checker rejected module')) {
        leanRejected = true;
      } else {
        throw e;
      }
    }
    assert.equal(leanRejected, true, 'expected Lean registerModuleWasm to reject tampered cached .ir.json');
    passed++;

    const reexportDir = path.join(tmpRoot, 'reexport-ctor-cache');
    const hubPath = path.join(projDir, 'ctor-hub.arr');
    const consumerPath = path.join(projDir, 'ctor-consumer.arr');
    fs.writeFileSync(
      hubPath,
      [
        'use static empty-context',
        'import starter2024 as S',
        'import tables as T',
        'import lists as L',
        'provide from S: list, string end',
        'provide: module T, module L end',
      ].join('\n'),
      'utf8'
    );
    fs.writeFileSync(
      consumerPath,
      [
        'use static context file("ctor-hub.arr")',
        'words = [list: "a", "b", "c", "d", "e", "f"]',
        'tbl = [T.table-from-columns: {"word"; words}]',
        'msg = [string: "n=", tbl.length(), ":", tbl.row-n(0)["word"], ",", [L.list: 1, 2, 3, 4, 5, 6].length()]',
        'msg',
      ].join('\n'),
      'utf8'
    );
    SP.resetDefaultModuleSession();
    SP.compileStatic(fs.readFileSync(consumerPath, 'utf8'), {
      uri: consumerPath,
      baseDir: projDir,
      compiledDir: reexportDir,
      checkMode: false,
    });
    SP.resetDefaultModuleSession();
    const cReexport = SP.compileStatic(fs.readFileSync(consumerPath, 'utf8'), {
      uri: consumerPath,
      baseDir: projDir,
      compiledDir: reexportDir,
      checkMode: false,
    });
    const rReexport = await SP.evalStaticProgramAsync(cReexport.ir, undefined, cReexport.js);
    assert.equal(rReexport.outcome.value.val, 'n=6:a,6');
    passed++;

    const eqHookCacheDir = path.join(tmpRoot, 'eq-hook-cache');
    const eqLibPath = path.join(projDir, 'eq-hook-lib.arr');
    const eqCons1Path = path.join(projDir, 'eq-consumer1.arr');
    const eqCons2Path = path.join(projDir, 'eq-consumer2.arr');
    fs.writeFileSync(
      eqLibPath,
      [
        'use static prelude',
        'provide: data ModCell, mod-cell end',
        'import equality as EQ',
        'data ModCell<A>:',
        '  | mod-cell(ref v :: A)',
        'sharing:',
        '  method _equals(self, other, eq, mode):',
        '    cases (EQ.EqualityMode) mode:',
        '      | EqualAlways => EQ.NotEqual("always-mutable", self, other)',
        '      | EqualNow => eq(self!v, other!v)',
        '    end',
        '  end',
        'end',
      ].join('\n'),
      'utf8'
    );
    fs.writeFileSync(
      eqCons1Path,
      [
        'use static prelude',
        'import file("eq-hook-lib.arr") as EL',
        'block:',
        '  c1 = EL.mod-cell(42)',
        '  c2 = EL.mod-cell(42)',
        '  [string: c1 == c2, ":", c1 =~ c2, ":", [list: c1] =~ [list: c2]]',
        'end',
      ].join('\n'),
      'utf8'
    );
    fs.writeFileSync(
      eqCons2Path,
      [
        'use static prelude',
        'import file("pad.arr") as P',
        'import file("eq-hook-lib.arr") as EL',
        'block:',
        '  n = P.pad-f2(39)',
        '  c1 = EL.mod-cell(n)',
        '  c2 = EL.mod-cell(42)',
        '  [string: c1 == c2, ":", c1 =~ c2, ":", [list: c1] =~ [list: c2]]',
        'end',
      ].join('\n'),
      'utf8'
    );
    SP.resetDefaultModuleSession();
    SP.compileStatic(fs.readFileSync(eqCons1Path, 'utf8'), {
      uri: eqCons1Path,
      baseDir: projDir,
      compiledDir: eqHookCacheDir,
      checkMode: false,
    });
    SP.resetDefaultModuleSession();
    const eqWarmStats = SP.createModuleStoreStats();
    const cEqWarm = SP.compileStatic(fs.readFileSync(eqCons1Path, 'utf8'), {
      uri: eqCons1Path,
      baseDir: projDir,
      compiledDir: eqHookCacheDir,
      storeStats: eqWarmStats,
      checkMode: false,
    });
    assert.equal(eqWarmStats.ifaceSaves, 0);
    assert.equal(eqWarmStats.jsSaves, 0);
    const rEqWarm = await SP.evalStaticProgramAsync(cEqWarm.ir, undefined, cEqWarm.js);
    assert.equal(rEqWarm.outcome.value.val, 'false:true:true');
    SP.resetDefaultModuleSession();
    const eqShiftStats = SP.createModuleStoreStats();
    const cEqShift = SP.compileStatic(fs.readFileSync(eqCons2Path, 'utf8'), {
      uri: eqCons2Path,
      baseDir: projDir,
      compiledDir: eqHookCacheDir,
      storeStats: eqShiftStats,
      checkMode: false,
    });
    assert.equal(eqShiftStats.ifaceSaves, 1);
    assert.equal(eqShiftStats.jsSaves, 1);
    const rEqShift = await SP.evalStaticProgramAsync(cEqShift.ir, undefined, cEqShift.js);
    assert.equal(rEqShift.outcome.value.val, 'false:true:true');
    passed++;

    console.log(
      `module-cache-test: ${passed}/9 passed (cold ${coldMs.toFixed(1)} ms -> warm fresh-session ${warmMs.toFixed(1)} ms)`
    );
  } finally {
    fs.rmSync(tmpRoot, { recursive: true, force: true });
  }
}

run().catch((err) => {
  console.error(err);
  process.exit(1);
});
