const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const util = require('node:util');

const SP = require('../../build/ts-compiler/static/index.js');
const fmt = (x) => util.inspect(x, { depth: 8 });

function buildMultiModuleWorkloads() {
  return [
    {
      name: 'diamond-shared-val-and-ref',
      files: {
        'base.arr': [
          'use context static-pyret',
          'provide: bump, read-count, init-stamp end',
          'var counter :: Number = 10',
          'fun bump(delta :: Number) -> Number:',
          '  block:',
          '    counter := counter + delta',
          '    counter',
          '  end',
          'end',
          'fun read-count() -> Number:',
          '  counter',
          'end',
          'init-stamp = bump(5)',
        ].join('\n'),
        'left.arr': [
          'use context static-pyret',
          'provide: left-step end',
          'import file("base.arr") as B',
          'left-init = B.bump(2)',
          'fun left-step() -> Number:',
          '  left-init + B.bump(1)',
          'end',
        ].join('\n'),
        'right.arr': [
          'use context static-pyret',
          'provide: right-step end',
          'import file("base.arr") as B',
          'right-init = B.bump(3)',
          'fun right-step() -> Number:',
          '  right-init + B.read-count()',
          'end',
        ].join('\n'),
      },
      main: [
        'use context static-pyret',
        'import file("base.arr") as B',
        'import file("left.arr") as L',
        'import file("right.arr") as R',
        'a = B.init-stamp',
        'b = L.left-step()',
        'c = R.right-step()',
        'd = B.read-count()',
        '{ a; b; c; d }',
      ].join('\n'),
    },
    {
      name: 'cross-module-poly-adt-hooks-and-checks',
      files: {
        'poly-box.arr': [
          'use context static-pyret',
          'provide *',
          'provide-types *',
          'data TagBox<A>:',
          '  | tag-box(label :: String, val :: A)',
          'sharing:',
          '  method describe(self) -> String:',
          '    self.label + ":" + to-repr(self.val)',
          '  end',
          'end',
          'id-val = lam<T>(x :: T) -> T: x end',
          'fun wrap-pair<X, Y>(a :: X, b :: Y) -> { X; Y }:',
          '  { id-val(a); id-val(b) }',
          'end',
        ].join('\n'),
      },
      main: [
        'use context static-pyret',
        'import file("poly-box.arr") as PB',
        'b1 = PB.tag-box("num", 42)',
        'b2 = PB.tag-box("str", "ok")',
        'p = PB.wrap-pair(b1.describe(), b2.describe())',
        'check "box checks":',
        '  b1 is PB.tag-box("num", 42)',
        '  b1 is-not PB.tag-box("num", 99)',
        '  p.{0} is "num:42"',
        '  p.{1} is "str:\\"ok\\""',
        'end',
        'p',
      ].join('\n'),
    },
    {
      name: 'mutual-fun-groups-interleaved-with-val-decls',
      files: {
        'parity.arr': [
          'use context static-pyret',
          'provide: tag-even, base-offset end',
          'var calls :: Number = 0',
          'fun is-ev(n :: Number) -> Boolean:',
          '  block:',
          '    calls := calls + 1',
          '    if n == 0: true else: is-od(n - 1) end',
          '  end',
          'end',
          'fun is-od(n :: Number) -> Boolean:',
          '  if n == 0: false else: is-ev(n - 1) end',
          'end',
          'warm = is-ev(4)',
          'base-offset = if warm: calls * 10 else: 0 end',
          'fun tag-even(n :: Number) -> Number:',
          '  if is-ev(n): base-offset + calls else: 0 - calls end',
          'end',
        ].join('\n'),
      },
      main: [
        'use context static-pyret',
        'import file("parity.arr") as P',
        'x = P.base-offset',
        'y = P.tag-even(6)',
        '{ x; y }',
      ].join('\n'),
    },
  ];
}

async function verifyWorkloadAllWays(workload, wasm) {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), `sp-p7-${workload.name}-`));
  try {
    for (const [rel, content] of Object.entries(workload.files)) {
      fs.writeFileSync(path.join(tmpDir, rel), content, 'utf8');
    }
    const mainPath = path.join(tmpDir, 'main.arr');
    fs.writeFileSync(mainPath, workload.main, 'utf8');

    const session = new SP.StaticModuleSession();
    const compiled = SP.compileStatic(workload.main, {
      uri: mainPath,
      filePath: mainPath,
      baseDir: tmpDir,
      checkMode: true,
      session,
      skipLeanCheck: true,
    });

    const resetRes = SP.resetModulesWasm(wasm);
    assert.equal(resetRes.ok, true, `[${workload.name}] resetModulesWasm failed: ${fmt(resetRes)}`);
    for (let i = 0; i < compiled.dag.modules.length; i++) {
      const regRes = SP.registerModuleWasm(compiled.dag.modules[i], wasm);
      assert.equal(regRes.ok, true, `[${workload.name}] registerModuleWasm(${i}) failed: ${fmt(regRes)}`);
      assert.equal(regRes.index, i);
    }
    const leafChk = SP.checkLeafWasm(compiled.dag.leaf, wasm);
    assert.equal(leafChk.ok, true, `[${workload.name}] checkLeafWasm failed: ${fmt(leafChk)}`);
    const leafEval = SP.evalLeafWasm(compiled.dag.leaf, 800000, wasm);
    assert.equal(leafEval.kind, 'done', `[${workload.name}] evalLeafWasm did not finish: ${fmt(leafEval)}`);

    const dagChkWasm = SP.checkDagWasm(compiled.dag, wasm);
    assert.equal(dagChkWasm.ok, true, `[${workload.name}] checkDagWasm failed: ${fmt(dagChkWasm)}`);
    const dagEvalWasm = SP.evalDagWasm(compiled.dag, 800000, wasm);
    assert.equal(dagEvalWasm.kind, 'done', `[${workload.name}] evalDagWasm did not finish: ${fmt(dagEvalWasm)}`);
    assert.equal(SP.outcomesMatch(leafEval.outcome, dagEvalWasm.outcome), true);

    const dagChkCli = SP.checkDagCli(compiled.dag);
    assert.equal(dagChkCli.ok, true, `[${workload.name}] checkDagCli failed: ${fmt(dagChkCli)}`);
    const dagEvalCli = SP.evalDagCli(compiled.dag, 800000);
    assert.equal(dagEvalCli.kind, 'done', `[${workload.name}] evalDagCli did not finish: ${fmt(dagEvalCli)}`);
    assert.equal(SP.outcomesMatch(leafEval.outcome, dagEvalCli.outcome), true);

    const jsCachedSync = SP.evalStaticProgramSync(compiled.ir);
    assert.equal(SP.outcomesMatch(leafEval.outcome, jsCachedSync.outcome), true);
    if (jsCachedSync.checkResults) {
      assert.equal(jsCachedSync.checkResults.failed, 0, `[${workload.name}] check failures: ${fmt(jsCachedSync.checkResults)}`);
    }

    const jsBundleSync = SP.evalStaticProgramSync(compiled.dag, undefined, compiled.js);
    assert.equal(SP.outcomesMatch(leafEval.outcome, jsBundleSync.outcome), true);

    const jsPaused1 = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 1 });
    assert.equal(SP.outcomesMatch(leafEval.outcome, jsPaused1.outcome), true);

    const jsPaused5 = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 5 });
    assert.equal(SP.outcomesMatch(leafEval.outcome, jsPaused5.outcome), true);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

async function testSessionCachingInvalidationAndIsolation(wasm) {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-p7-session-'));
  try {
    const baseFile = path.join(tmpDir, 'base.arr');
    const midFile = path.join(tmpDir, 'mid.arr');
    const sideFile = path.join(tmpDir, 'side.arr');
    const mainA = path.join(tmpDir, 'main-a.arr');
    const mainB = path.join(tmpDir, 'main-b.arr');

    fs.writeFileSync(
      baseFile,
      ['use context static-pyret', 'provide: k end', 'k = 100'].join('\n'),
      'utf8'
    );
    fs.writeFileSync(
      midFile,
      ['use context static-pyret', 'provide: compute end', 'import file("base.arr") as B', 'fun compute(x :: Number) -> Number: B.k + x end'].join('\n'),
      'utf8'
    );
    fs.writeFileSync(
      sideFile,
      ['use context static-pyret', 'provide: tag end', 's = print("SIDE_RAN\\n")', 'tag = 7'].join('\n'),
      'utf8'
    );

    const session = new SP.StaticModuleSession();
    const srcA1 = ['use context static-pyret', 'import file("mid.arr") as M', 'import file("side.arr") as S', 'M.compute(5) + S.tag'].join('\n');
    const c1 = SP.compileStatic(srcA1, { uri: mainA, baseDir: tmpDir, session });
    const r1 = SP.evalStaticProgramSync(c1.ir);
    assert.deepEqual(r1.outcome, { status: 'val', value: { kind: 'num', val: { tag: 'exact', num: 112n, den: 1n } } });
    assert.equal(r1.stdout, 'SIDE_RAN\n');

    const snapRefs1 = session.modules.slice();
    const baseIdx = session.modules.findIndex((m) => m.key.includes('base.arr'));
    const midIdx = session.modules.findIndex((m) => m.key.includes('mid.arr'));
    const sideIdx = session.modules.findIndex((m) => m.key.includes('side.arr'));
    assert.equal(baseIdx >= 0 && midIdx > baseIdx && sideIdx > midIdx, true);

    const srcA2 = ['use context static-pyret', 'import file("mid.arr") as M', 'import file("side.arr") as S', 'M.compute(20) + S.tag'].join('\n');
    const c2 = SP.compileStatic(srcA2, { uri: mainA, baseDir: tmpDir, session });
    assert.equal(session.modules.length, snapRefs1.length);
    for (let i = 0; i < snapRefs1.length; i++) {
      assert.equal(session.modules[i], snapRefs1[i], `Expected cached module ${i} to be reused identically`);
      assert.equal(c2.jsModuleFactories[i], c1.jsModuleFactories[i], `Expected cached JS factory ${i} to be reused`);
    }
    const r2 = SP.evalStaticProgramSync(c2.ir);
    assert.deepEqual(r2.outcome, { status: 'val', value: { kind: 'num', val: { tag: 'exact', num: 127n, den: 1n } } });
    assert.equal(r2.stdout, 'SIDE_RAN\n');

    fs.writeFileSync(
      midFile,
      ['use context static-pyret', 'provide: compute end', 'import file("base.arr") as B', 'fun compute(x :: Number) -> Number: (B.k * 2) + x end'].join('\n'),
      'utf8'
    );
    const c3 = SP.compileStatic(srcA2, { uri: mainA, baseDir: tmpDir, session });
    for (let i = 0; i <= baseIdx; i++) {
      assert.equal(session.modules[i], snapRefs1[i], `Prefix module ${i} up to base.arr must remain cached`);
    }
    assert.notEqual(session.modules[midIdx], snapRefs1[midIdx], 'Edited mid.arr must be recompiled');
    const r3 = SP.evalStaticProgramSync(c3.ir);
    const r3Wasm = SP.evalLeafWasm(c3.dag.leaf, 400000, wasm);
    assert.equal(r3Wasm.kind, 'done');
    assert.equal(SP.outcomesMatch(r3Wasm.outcome, r3.outcome), true);
    assert.deepEqual(r3.outcome, { status: 'val', value: { kind: 'num', val: { tag: 'exact', num: 227n, den: 1n } } });

    const srcNoSide = ['use context static-pyret', 'import file("mid.arr") as M', 'M.compute(1)'].join('\n');
    const c4 = SP.compileStatic(srcNoSide, { uri: mainB, baseDir: tmpDir, session });
    assert.equal(session.modules.some((m) => m.key.includes('side.arr')), false, 'Unimported user module side.arr must be truncated');
    const r4 = SP.evalStaticProgramSync(c4.ir);
    assert.equal(r4.stdout, '', 'Unimported side.arr must not execute or print');
    assert.deepEqual(r4.outcome, { status: 'val', value: { kind: 'num', val: { tag: 'exact', num: 201n, den: 1n } } });
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

function testModuleDagTamperRejection(wasm) {
  const numLit = (n) => ({ tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: BigInt(n), den: 1n } } });
  const strLit = (s) => ({ tag: 'lit', lit: { tag: 'str', val: s } });

  const validMod0 = {
    name: 'mod0',
    baseAdts: 0,
    baseDefs: 0,
    adts: [],
    decls: [
      {
        tag: 'fun-group',
        defs: [
          {
            name: 'inc',
            ty: SP.tyArrow([SP.tyNum], SP.tyNum),
            body: {
              tag: 'lam',
              params: [SP.tyNum],
              body: { tag: 'prim', prim: 'num-add', args: [{ tag: 'bvar', idx: 0 }, numLit(1)] },
            },
          },
        ],
      },
      {
        tag: 'val-decl',
        name: 'seed',
        ty: SP.tyNum,
        init: { tag: 'app', fn: { tag: 'gvar', idx: 0 }, args: [numLit(41)] },
      },
    ],
  };

  const dagForgedCases = [
    [
      'forged-base-adts-mismatch',
      {
        modules: [{ ...validMod0, baseAdts: 3 }],
        leaf: {
          name: 'leaf',
          baseAdts: 3,
          baseDefs: 2,
          adts: [],
          decls: [],
          main: numLit(0),
          mainTy: SP.tyNum,
        },
      },
    ],
    [
      'forged-leaf-base-defs-mismatch',
      {
        modules: [validMod0],
        leaf: {
          name: 'leaf',
          baseAdts: 0,
          baseDefs: 99,
          adts: [],
          decls: [],
          main: numLit(0),
          mainTy: SP.tyNum,
        },
      },
    ],
    [
      'forward-gvar-from-mod0-into-leaf',
      {
        modules: [
          {
            name: 'mod0-bad-ref',
            baseAdts: 0,
            baseDefs: 0,
            adts: [],
            decls: [
              {
                tag: 'val-decl',
                name: 'bad',
                ty: SP.tyNum,
                init: { tag: 'gvar', idx: 1 },
              },
            ],
          },
        ],
        leaf: {
          name: 'leaf',
          baseAdts: 0,
          baseDefs: 1,
          adts: [],
          decls: [{ tag: 'val-decl', name: 'later', ty: SP.tyNum, init: numLit(7) }],
          main: { tag: 'gvar', idx: 0 },
          mainTy: SP.tyNum,
        },
      },
    ],
    [
      'ill-typed-val-decl-init',
      {
        modules: [
          {
            name: 'mod-bad-val',
            baseAdts: 0,
            baseDefs: 0,
            adts: [],
            decls: [
              {
                tag: 'val-decl',
                name: 'not-a-num',
                ty: SP.tyNum,
                init: strLit('oops'),
              },
            ],
          },
        ],
        leaf: {
          name: 'leaf',
          baseAdts: 0,
          baseDefs: 1,
          adts: [],
          decls: [],
          main: { tag: 'gvar', idx: 0 },
          mainTy: SP.tyNum,
        },
      },
    ],
    [
      'non-value-body-inside-fun-group',
      {
        modules: [
          {
            name: 'mod-nonval-fun',
            baseAdts: 0,
            baseDefs: 0,
            adts: [],
            decls: [
              {
                tag: 'fun-group',
                defs: [
                  {
                    name: 'not-a-val',
                    ty: SP.tyNum,
                    body: { tag: 'prim', prim: 'num-add', args: [numLit(1), numLit(2)] },
                  },
                ],
              },
            ],
          },
        ],
        leaf: {
          name: 'leaf',
          baseAdts: 0,
          baseDefs: 1,
          adts: [],
          decls: [],
          main: { tag: 'gvar', idx: 0 },
          mainTy: SP.tyNum,
        },
      },
    ],
    [
      'cross-module-type-mismatch-in-leaf',
      {
        modules: [validMod0],
        leaf: {
          name: 'leaf-bad-call',
          baseAdts: 0,
          baseDefs: 2,
          adts: [],
          decls: [],
          main: { tag: 'app', fn: { tag: 'gvar', idx: 0 }, args: [strLit('wrong-arg-ty')] },
          mainTy: SP.tyNum,
        },
      },
    ],
  ];

  let count = 0;
  for (const [name, forgedDag] of dagForgedCases) {
    const wRes = SP.checkDagWasm(forgedDag, wasm);
    const cRes = SP.checkDagCli(forgedDag);
    assert.equal(wRes.ok, false, `[tamper:${name}] checkDagWasm accepted forged DAG!`);
    assert.equal(cRes.ok, false, `[tamper:${name}] checkDagCli accepted forged DAG!`);
    count++;
  }

  assert.equal(SP.resetModulesWasm(wasm).ok, true);
  const okReg = SP.registerModuleWasm(validMod0, wasm);
  assert.equal(okReg.ok, true);
  const badRegBase = SP.registerModuleWasm({ ...validMod0, baseDefs: 0 }, wasm);
  assert.equal(badRegBase.ok, false, 'Stateful registerModuleWasm must reject wrong baseDefs');
  const badLeaf = SP.checkLeafWasm(
    {
      name: 'bad-leaf',
      baseAdts: 0,
      baseDefs: 2,
      adts: [],
      decls: [],
      main: { tag: 'gvar', idx: 1 },
      mainTy: SP.tyStr,
    },
    wasm
  );
  assert.equal(badLeaf.ok, false, 'Stateful checkLeafWasm must reject cross-module type mismatch');
  count += 2;

  return count;
}

function testSlmZeroCopyAndWarmLatencyGate() {
  const sfAiDir = path.resolve(__dirname, '..', '..', '..', '..', 'starter-files', 'ai');
  if (!fs.existsSync(sfAiDir)) {
    return 'skipped-no-starter-files';
  }
  const slmSrc = [
    'use context url-file("/starter-files/ai", "../libraries/core.arr")',
    'corpus = "she swallowed the cat to catch the bird she swallowed the bird to catch the spider"',
    'model = stat-lang-model(corpus)',
    'next-words = completions(model, "she swallowed")',
    'next-words',
    'examples:',
    '  next-words.get-column("next-word") is [list: "the"]',
    '  next-words.get-column("probability") is [list: 1]',
    'end',
  ].join('\n');
  const uri = path.join(sfAiDir, 'slm-gate.arr');
  const session = new SP.StaticModuleSession();

  const coldComp = SP.compileStatic(slmSrc, { uri, baseDir: sfAiDir, urlFileMode: 'local', session });
  const totalDagWireBytes = coldComp.wire.length;
  const leafWireBytes = SP.encodeModuleUnit(coldComp.dag.leaf).length;
  const leafJsBytes = Buffer.byteLength(coldComp.leafJs, 'utf8');

  assert.equal(
    totalDagWireBytes < 2 * 1024 * 1024,
    true,
    `Expected zero-copy total DAG wire < 2MB, got ${totalDagWireBytes} bytes`
  );
  assert.equal(
    leafWireBytes < 30 * 1024,
    true,
    `Expected leaf wire < 30KB, got ${leafWireBytes} bytes`
  );
  assert.equal(
    leafJsBytes < 100 * 1024,
    true,
    `Expected leaf JS < 100KB, got ${leafJsBytes} bytes`
  );

  SP.compileStatic(slmSrc, { uri, baseDir: sfAiDir, urlFileMode: 'local', session });

  const replSrc = slmSrc + '\ncompletions(model, "she swallowed the").get-column("next-word")';
  const t0 = performance.now();
  const warmComp = SP.compileStatic(replSrc, { uri, baseDir: sfAiDir, urlFileMode: 'local', session });
  const warmMs = performance.now() - t0;
  assert.equal(
    warmMs < 100,
    true,
    `Expected warm compile+checkLeaf+codegen < 100ms, got ${warmMs.toFixed(1)}ms`
  );

  const warmRes = SP.evalStaticProgramSync(warmComp.ir);
  assert.equal(warmRes.exitCode, 0);
  assert.equal(warmRes.checkResults.passed, 2);
  assert.equal(warmRes.checkResults.failed, 0);
  return `ok(dagWire=${(totalDagWireBytes / 1024).toFixed(1)}KB,leafJs=${(leafJsBytes / 1024).toFixed(1)}KB,warm=${warmMs.toFixed(1)}ms)`;
}

async function main() {
  const wasm = await SP.initLeanWasm();
  const workloads = buildMultiModuleWorkloads();
  for (const w of workloads) {
    await verifyWorkloadAllWays(w, wasm);
  }
  await testSessionCachingInvalidationAndIsolation(wasm);
  const tamperCount = testModuleDagTamperRejection(wasm);
  const slmStatus = testSlmZeroCopyAndWarmLatencyGate();
  console.log(
    `PHASE7_SUITE_OK: dag_6way=${workloads.length} session_cache=ok tamper=${tamperCount} slm=${slmStatus}`
  );
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
