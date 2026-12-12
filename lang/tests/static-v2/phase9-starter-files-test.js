const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const util = require('node:util');

const SP = require('../../build/ts-compiler/static/index.js');
const fmt = (x) => util.inspect(x, { depth: 6 });

const PAUSE_SCHED_DIR = path.resolve(__dirname, '..', 'pause-schedules');

const INTENTIONAL_TEMPLATES = new Set([
  'core/Bug Hunting.arr',
  'data-science/Blank Starter File.arr',
  'projects/Blank DS Starter File.arr',
  'projects/Snack Habits Template.arr',
]);

const PHASE9_POSITIVE_CASES = [
  [
    'multi-branch-if-else-if-match-and-fallthrough',
    [
      'use context static-pyret',
      'fun classify-num(n :: Number) -> String:',
      '  if n == 1: "one"',
      '  else if n == 2: "two"',
      '  else if n == 3: "three"',
      '  end',
      'end',
      'classify-num(2)',
    ].join('\n'),
  ],
  [
    'multi-branch-if-fallthrough-raises',
    [
      'use context static-pyret',
      'fun classify-num(n :: Number) -> String:',
      '  if n == 1: "one"',
      '  else if n == 2: "two"',
      '  end',
      'end',
      'classify-num(99)',
    ].join('\n'),
  ],
  [
    'row-bracket-template-and-bare-row-param',
    [
      'use context static-pyret',
      't = table: name :: String, age :: Number',
      '  row: "Ada", 12',
      '  row: "Bob", 15',
      'end',
      'fun unfinished-classifier(r):',
      '  if r[...] == ... :',
      '    ...',
      '  else:',
      '    ...',
      '  end',
      'end',
      'fun scaled-age(r :: Row) -> Number:',
      '  5 * r["age"]',
      'end',
      't.build-column("scaled", scaled-age).row-n(1)["scaled"]',
    ].join('\n'),
  ],
  [
    'unannotated-adt-fields-and-deferred-dot-projection',
    [
      'use context static-pyret',
      'data Player:',
      '  player(x, y)',
      'end',
      'data Thing:',
      '  thing(x, y, speed)',
      'end',
      'p0 = player(10, 20)',
      't0 = thing(13, 24, 5)',
      'fun dx-plus-dy(a, b):',
      '  (b.x - a.x) + (b.y - a.y)',
      'end',
      'fun get-rec-x(r):',
      '  r.x',
      'end',
      'fun poly-reduce(f, l):',
      '  for fold(acc from l.first, elt from l.rest):',
      '    f(acc, elt)',
      '  end',
      'end',
      's1 = poly-reduce(lam(a, b): a + b end, [list: 10, 20, 30])',
      's2 = poly-reduce(lam(a, b): a + b end, [list: "a", "b", "c"])',
      'to-string(dx-plus-dy(p0, t0) + get-rec-x({ x: 5 }) + get-rec-x({ x: 8, extra: "ok" }) + s1) + ":" + s2',
    ].join('\n'),
  ],
  [
    'data-output-forward-fun-mutual-group',
    [
      'use context starter2024',
      'include valueskeleton',
      'data Node:',
      '  | leaf(v :: Number)',
      '  | branch(l :: Node, r :: Node)',
      'sharing:',
      '  method _output(self):',
      '    vs-str("sum=" + num-to-string(node-sum(self)))',
      '  end',
      'end',
      'fun node-sum(n :: Node) -> Number:',
      '  cases (Node) n:',
      '    | leaf(v) => v',
      '    | branch(l, r) => node-sum(l) + node-sum(r)',
      '  end',
      'end',
      'branch(leaf(7), branch(leaf(8), leaf(9)))._output()',
    ].join('\n'),
  ],
];

const PHASE9_NEGATIVE_CASES = [
  [
    'single-arm-if-still-rejected',
    'use context static-pyret\nif true: 1 end',
    /(?:if expression requires an else: branch|only have one branch|one branch)/i,
  ],
  [
    'bare-row-param-catches-column-typo-at-call',
    [
      'use context static-pyret',
      't = table: species :: String, age :: Number',
      '  row: "cat", 4',
      'end',
      'fun is-cat(r :: Row) -> Boolean:',
      '  r["speceis"] == "cat"',
      'end',
      't.filter(is-cat)',
    ].join('\n'),
    /speceis/i,
  ],
];

function walkArr(dir) {
  const out = [];
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    if (ent.name === '.git' || ent.name === 'node_modules') continue;
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) out.push(...walkArr(full));
    else if (ent.isFile() && ent.name.endsWith('.arr')) out.push(full);
  }
  return out.sort();
}

async function main() {
  const wasm = await SP.initLeanWasm();
  const constSmall = fs.readFileSync(path.join(PAUSE_SCHED_DIR, 'const-small.js'), 'utf8');
  const randSmall = fs.readFileSync(path.join(PAUSE_SCHED_DIR, 'rand-small.js'), 'utf8');

  for (const [name, src] of PHASE9_POSITIVE_CASES) {
    const compiled = SP.compileStatic(src, { uri: `${name}.arr` });
    const cChk = SP.checkDagCli(compiled.dag);
    assert.equal(cChk.ok, true, `[${name}] checkDagCli failed`);
    const wEval = SP.evalDagWasm(compiled.dag, 900000, wasm);
    assert.equal(wEval.kind, 'done', `[${name}] evalDagWasm did not finish`);
    const cEval = SP.evalDagCli(compiled.dag, 900000);
    assert.equal(cEval.kind, 'done', `[${name}] evalDagCli did not finish`);
    assert.equal(SP.outcomesMatch(wEval.outcome, cEval.outcome), true, `[${name}] WASM vs CLI mismatch`);
    const leanOut = wEval.outcome;
    const jsSync = SP.evalStaticProgramSync(compiled.ir);
    assert.equal(
      SP.outcomesMatch(leanOut, jsSync.outcome),
      true,
      `[${name}] Lean vs JS sync mismatch: ${fmt(leanOut)} vs ${fmt(jsSync.outcome)}`
    );
    const jsGas1 = await SP.evalStaticProgramAsync(compiled.ir, { gasPerSlice: 1 });
    assert.equal(SP.outcomesMatch(leanOut, jsGas1.outcome), true, `[${name}] gas=1 mismatch`);
    const jsCS = await SP.evalStaticProgramAsync(compiled.ir, { pauseSchedule: constSmall });
    assert.equal(SP.outcomesMatch(leanOut, jsCS.outcome), true, `[${name}] const-small mismatch`);
    const jsRS = await SP.evalStaticProgramAsync(compiled.ir, { pauseSchedule: randSmall });
    assert.equal(SP.outcomesMatch(leanOut, jsRS.outcome), true, `[${name}] rand-small mismatch`);
  }

  for (const [name, src, pat] of PHASE9_NEGATIVE_CASES) {
    assert.throws(
      () => SP.compileStatic(src, { uri: `${name}.arr` }),
      (err) => err && pat.test(String(err.message || err)),
      `[${name}] expected compile failure matching ${pat}`
    );
  }

  const starterRoot = path.resolve(__dirname, '..', '..', '..', '..', 'starter-files');
  let starterStatus = 'skipped';
  if (fs.existsSync(starterRoot)) {
    const files = walkArr(starterRoot);
    const session = new SP.StaticModuleSession();
    let okCount = 0;
    let templateSkipCount = 0;
    for (const f of files) {
      const rel = path.relative(starterRoot, f).split(path.sep).join('/');
      if (INTENTIONAL_TEMPLATES.has(rel)) {
        templateSkipCount++;
        continue;
      }
      const src = fs.readFileSync(f, 'utf8');
      SP.compileStatic(src, {
        uri: '/starter-files/' + rel,
        baseDir: path.dirname(f),
        requireContextHeader: false,
        session,
      });
      okCount++;
    }
    assert.equal(okCount, files.length - templateSkipCount);
    starterStatus = `${okCount}/${okCount}(+${templateSkipCount}templates)`;
  }

  console.log(
    `PHASE9_SUITE_OK: positive=${PHASE9_POSITIVE_CASES.length} negative=${PHASE9_NEGATIVE_CASES.length} starter_files=${starterStatus}`
  );
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
