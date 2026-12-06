const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const cp = require('node:child_process');
const util = require('node:util');

const SP = require('../../build/ts-compiler/static/index.js');
const fmt = (x) => util.inspect(x, { depth: 8 });

const POSITIVE_6WAY_CASES = [
  [
    'check-block-operators-comprehensive',
    [
      'import error as E',
      'fun approx-mod10(a :: Number, b :: Number) -> Boolean:',
      '  num-modulo(a, 10) == num-modulo(b, 10)',
      'end',
      'data Box:',
      '  | box(ref v :: Number)',
      'end',
      'b1 = box(7)',
      'b2 = box(7)',
      'check "all operators":',
      '  (2 + 3) is 5 because ((1 + 4) == 5)',
      '  b1 is b2',
      '  b1 is=~ b2',
      '  b1 is-not== b2',
      '  b1 is== b1',
      '  b1 is<=> b1',
      '  b1 is-not<=> b2',
      '  ~3.14159 is-roughly ~3.141592',
      '  ~3.14 is-not-roughly ~9.99',
      '  27 is%(approx-mod10) 7',
      '  28 is-not%(approx-mod10) 7',
      '  10 satisfies num-is-positive',
      '  -5 violates num-is-positive',
      '  raise("kaboom-error") raises "kaboom"',
      '  raise("kaboom-error") raises-other-than "different"',
      '  (10 + 20) does-not-raise',
      '  (1 / 0) raises ""',
      '  [list: 1, 2].get(9) raises ""',
      '  raise("custom-msg") raises-satisfies E.is-message-exception',
      '  raise("custom-msg") raises-violates E.is-equality-failure',
      'end',
      'examples "sanity examples":',
      '  (6 * 7) is 42',
      'end',
      'b1!v + 35',
    ].join('\n'),
  ],
  [
    'run-task-catches-user-and-div-errors',
    [
      'block:',
      '  r1 = run-task(lam(): 100 + 23 end)',
      '  r2 = run-task(lam(): raise("boom-payload") end)',
      '  r3 = run-task(lam(): 1 / 0 end)',
      '  {is-left(r1); is-right(r2); is-right(r3)}',
      'end',
    ].join('\n'),
  ],
  [
    'starter2024-context-and-template-dots',
    [
      'use context starter2024',
      'fun unfinished-model(x :: Number) -> Number:',
      '  (... * x) + ...',
      'end',
      'c = circle(15, "solid", "red")',
      'check:',
      '  image-width(c) is 30',
      '  unfinished-model(5) raises "template"',
      'end',
      'image-height(c)',
    ].join('\n'),
  ],
  [
    'kleene-three-valued-equality-helpers',
    [
      'import equality as EQ',
      'block:',
      '  a = equal-always3(1, 1)',
      '  b = equal-always3(~1, ~1)',
      '  c = identical3(~2, ~2)',
      '  d = within3(0.1)(~1.0, ~1.05)',
      '  {EQ.is-Equal(a); EQ.is-Unknown(b); EQ.is-Unknown(c); EQ.is-Equal(d)}',
      'end',
    ].join('\n'),
  ],
];

function buildPhase5TamperCases() {
  return [
    [
      'try-catch-wrong-handler-arity-1',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'try-catch',
          body: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 1n } } },
          handler: {
            tag: 'lam',
            params: [SP.tyStr],
            body: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 0n, den: 1n } } },
          },
        },
        mainTy: SP.tyNum,
      },
    ],
    [
      'try-catch-narrow-payload-param-str',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'try-catch',
          body: {
            tag: 'seq',
            first: { tag: 'raise', expr: { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 99n, den: 1n } } } },
            second: { tag: 'lit', lit: { tag: 'str', val: 'ok' } },
          },
          handler: {
            tag: 'lam',
            params: [SP.tyStr, SP.tyStr],
            body: { tag: 'bvar', idx: 1 },
          },
        },
        mainTy: SP.tyStr,
      },
    ],
    [
      'tylam-wrapping-try-catch-not-polysafe',
      {
        adts: [],
        defs: [],
        main: {
          tag: 'ty-lam',
          body: {
            tag: 'try-catch',
            body: { tag: 'lit', lit: { tag: 'nothing' } },
            handler: {
              tag: 'lam',
              params: [SP.tyStr, SP.tyTop],
              body: { tag: 'lit', lit: { tag: 'nothing' } },
            },
          },
        },
        mainTy: SP.tyForall(SP.tyNothing),
      },
    ],
  ];
}

function runPyretCli(args, cwd) {
  const pyretJs = path.resolve(__dirname, '..', '..', 'build', 'ts-compiler', 'pyret.js');
  return cp.spawnSync(process.execPath, [pyretJs, ...args], {
    cwd,
    encoding: 'utf8',
    timeout: 60000,
  });
}

function testMultiModuleDagAndCli() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-v2-p5-'));
  try {
    fs.writeFileSync(
      path.join(tmpDir, 'base-state.arr'),
      [
        'use context static-pyret',
        'provide: counter, bump, data Token, type TokAlias end',
        'data Token:',
        '  | tok(n :: Number)',
        'end',
        'type TokAlias = Token',
        'var counter :: Number = 10',
        'fun bump(delta :: Number) -> Number block:',
        '  counter := counter + delta',
        '  counter',
        'end',
      ].join('\n'),
      'utf8'
    );

    fs.writeFileSync(
      path.join(tmpDir, 'reexport.arr'),
      [
        'use context static-pyret',
        'import file("base-state.arr") as B',
        'provide from B: counter, bump, data Token, type TokAlias as SharedTok end',
      ].join('\n'),
      'utf8'
    );

    fs.writeFileSync(
      path.join(tmpDir, 'custom-ctx.arr'),
      [
        'use context static-pyret',
        'import file("reexport.arr") as R',
        'provide: magic-offset, module R end',
        'provide from R: type SharedTok, data Token end',
        'magic-offset = 100',
      ].join('\n'),
      'utf8'
    );

    const mainFile = path.join(tmpDir, 'main-dag.arr');
    fs.writeFileSync(
      mainFile,
      [
        'use context file("custom-ctx.arr")',
        'import file("base-state.arr") as B',
        'fun unwrap-tok(t :: SharedTok) -> Number:',
        '  cases (Token) t:',
        '    | tok(n) => n + magic-offset',
        '  end',
        'end',
        'check "diamond dag shared var and nominal adt":',
        '  R.counter is 10',
        '  B.bump(5) is 15',
        '  R.counter is 15',
        '  R.bump(7) is 22',
        '  B.counter is 22',
        '  unwrap-tok(B.tok(8)) is 108',
        'end',
      ].join('\n'),
      'utf8'
    );

    const cacheDir = path.join(tmpDir, 'compiled-cache');
    const r1 = runPyretCli(['-static', '--compiled-dir', cacheDir, '--run', mainFile], tmpDir);
    assert.equal(r1.status, 0, `CLI diamond DAG run failed: ${r1.stdout}\n${r1.stderr}`);

    const outJarr = path.join(tmpDir, 'bundle.jarr');
    const schedPath = path.resolve(__dirname, '..', 'pause-schedules', 'sawtooth.js');
    const b1 = runPyretCli(
      ['-static', '--compiled-dir', cacheDir, '--pause-schedule', schedPath, '--build-runnable', mainFile, '--outfile', outJarr],
      tmpDir
    );
    assert.equal(b1.status, 0, `CLI build-runnable failed: ${b1.stdout}\n${b1.stderr}`);
    const execOut = cp.spawnSync(process.execPath, [outJarr], { cwd: tmpDir, encoding: 'utf8', timeout: 60000 });
    assert.equal(execOut.status, 0, `Standalone bundle failed under sawtooth pause schedule: ${execOut.stdout}\n${execOut.stderr}`);

    const dynGate = runPyretCli(['--run', path.join(tmpDir, 'base-state.arr')], tmpDir);
    assert.notEqual(dynGate.status, 0, 'Dynamic compiler without -static must reject use context static-pyret');

    fs.writeFileSync(path.join(tmpDir, 'm1.arr'), 'use context static-pyret\nprovide: *, data Foo end\ndata Foo: | foo(x :: Number) end\n', 'utf8');
    fs.writeFileSync(path.join(tmpDir, 'm2.arr'), 'use context static-pyret\nprovide: *, data Foo end\ndata Foo: | foo(x :: Number) end\n', 'utf8');
    const nomBad = path.join(tmpDir, 'nominal-bad.arr');
    fs.writeFileSync(
      nomBad,
      'use context static-pyret\nimport file("m1.arr") as M1\nimport file("m2.arr") as M2\nbad :: M1.Foo = M2.foo(1)\n',
      'utf8'
    );
    const rNom = runPyretCli(['-static', '--run', nomBad], tmpDir);
    assert.notEqual(rNom.status, 0, 'Distinct modules defining data Foo must have distinct nominal types');

    const unresExport = path.join(tmpDir, 'unresolved-export.arr');
    fs.writeFileSync(unresExport, 'use context static-pyret\nprovide: xs end\nvar xs = empty\n', 'utf8');
    const rUnres = runPyretCli(['-static', '--run', unresExport], tmpDir);
    assert.notEqual(rUnres.status, 0, 'Unannotated polymorphic mutable export must be rejected (no cross-module inference)');

    const failingCheck = path.join(tmpDir, 'failing-check.arr');
    fs.writeFileSync(failingCheck, 'use context static-pyret\ncheck:\n  (2 + 2) is 5\nend\n', 'utf8');
    const rFail = runPyretCli(['-static', '--run', failingCheck], tmpDir);
    assert.notEqual(rFail.status, 0, 'Failing check block must exit non-zero');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

async function main() {
  const wasm = await SP.initLeanWasm();
  const baseDir = path.resolve(__dirname, '..', '..');

  let posCount = 0;
  for (const [name, src] of POSITIVE_6WAY_CASES) {
    const compiled = SP.compileStatic(src, {
      uri: path.join(baseDir, `${name}.arr`),
      baseDir,
      checkMode: true,
      skipLeanCheck: true,
    });

    const wasmChk = SP.checkProgramWasm(compiled.ir, wasm);
    assert.equal(wasmChk.ok, true, `[${name}] checker.wasm rejected IR: ${fmt(wasmChk)}`);

    const cliChk = SP.checkProgramCli(compiled.ir);
    assert.equal(cliChk.ok, true, `[${name}] sp-cli rejected IR: ${fmt(cliChk)}`);

    const wasmEval = SP.evalProgramWasm(compiled.ir, 800000, wasm);
    assert.equal(wasmEval.kind, 'done', `[${name}] checker.wasm eval did not finish: ${fmt(wasmEval)}`);

    const cliEval = SP.evalProgramCli(compiled.ir, 800000);
    assert.equal(cliEval.kind, 'done', `[${name}] sp-cli eval did not finish: ${fmt(cliEval)}`);

    assert.equal(SP.outcomesMatch(wasmEval.outcome, cliEval.outcome), true);

    const jsSync = SP.evalStaticProgramSync(compiled.ir, undefined, compiled.js);
    assert.equal(SP.outcomesMatch(wasmEval.outcome, jsSync.outcome), true);

    const jsPaused1 = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 1 }, compiled.js);
    assert.equal(SP.outcomesMatch(wasmEval.outcome, jsPaused1.outcome), true);

    const jsPaused5 = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 5 }, compiled.js);
    assert.equal(SP.outcomesMatch(wasmEval.outcome, jsPaused5.outcome), true);

    posCount++;
  }

  testMultiModuleDagAndCli();

  let tamperCount = 0;
  for (const [name, forgedIr] of buildPhase5TamperCases()) {
    const wRes = SP.checkProgramWasm(forgedIr, wasm);
    const cRes = SP.checkProgramCli(forgedIr);
    assert.equal(wRes.ok, false, `[tamper:${name}] checker.wasm accepted forged IR!`);
    assert.equal(cRes.ok, false, `[tamper:${name}] sp-cli accepted forged IR!`);
    tamperCount++;
  }

  console.log(`PHASE5_SUITE_OK: positive=${posCount} dag_cli=ok tamper=${tamperCount}`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
