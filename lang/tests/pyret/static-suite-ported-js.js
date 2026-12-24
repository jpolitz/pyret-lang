'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');

const LANG_DIR = path.resolve(__dirname, '../..');
const SP = require(path.join(LANG_DIR, 'build/ts-compiler/static/index.js'));
const A = require(path.join(LANG_DIR, 'build/ts-compiler/ast.js'));
const AV = require(path.join(LANG_DIR, 'build/ts-compiler/ast-visitors.js'));
const { jsnums } = require(path.join(LANG_DIR, 'build/ts-compiler/interop/js-numbers.js'));

function doesParse(src) {
  const r = SP.maybeStaticSurfaceParse(src, 'parse-test.arr');
  return r.$name === 'right';
}

function getParseError(src) {
  const r = SP.maybeStaticSurfaceParse(src, 'parse-err-test.arr');
  if (r.$name !== 'left') return null;
  return r.v.exn;
}

function tryCompile(src, opts) {
  try {
    const res = SP.compileStatic(src, opts);
    return { ok: true, res };
  } catch (err) {
    return {
      ok: false,
      err,
      msg: err && err.message ? String(err.message) : String(err),
    };
  }
}

async function runTestParse() {
  let passed = 0;
  const checkParse = (src, expected, label) => {
    const actual = doesParse(src);
    assert.equal(actual, expected, `[test-parse:${label}] expected ${expected} for ${JSON.stringify(src)}`);
    passed++;
  };

  const wss = [' ', ' \n', '\n ', ' \n', ' \n '];
  const expEnOps = ['or', 'and'];
  const testEnOps = ['is', 'satisfies', 'raises'];
  const enOps = [...expEnOps, ...testEnOps];

  for (const [s, exp] of [
    ['```asd`asd```', true],
    ['```asd``asd```', true],
    ['```asd``\\`asd```', true],
    ['```asd``\\````', true],
    ['```asd```asd```', false],
  ]) {
    checkParse(s, exp, 'triple-quote');
  }

  for (const op of enOps) {
    checkParse(`${op}=false`, false, `en-op:${op}=false`);
    for (const ws of wss) {
      checkParse(`(${op}${ws}${op}${ws}${op})`, false, `en-op-3:${op}`);
      checkParse(`${op}${ws}=false`, false, `en-op-ws1:${op}`);
      checkParse(`${op}=${ws}false`, false, `en-op-ws2:${op}`);
      checkParse(`${op}${ws}=${ws}false`, false, `en-op-ws3:${op}`);
    }
    checkParse(`(false)${op}`, false, `en-op-post:${op}`);
    checkParse(`${op}(false)`, false, `en-op-pre:${op}`);
    checkParse(`(false)${op}(false)`, true, `en-op-bin:${op}`);
    for (const ws of wss) {
      checkParse(`(false)${ws}${op}`, false, `en-op-ws-post:${op}`);
      checkParse(`${op}${ws}(false)`, false, `en-op-ws-pre:${op}`);
      checkParse(`(false)${ws}${op}(false)`, true, `en-op-ws-l:${op}`);
      checkParse(`(false)${op}${ws}(false)`, true, `en-op-ws-r:${op}`);
      checkParse(`(false)${ws}${op}${ws}(false)`, true, `en-op-ws-lr:${op}`);
    }
  }

  const upstreamPath = path.join(LANG_DIR, 'tests/pyret/tests/test-parse.arr');
  const lines = fs.readFileSync(upstreamPath, 'utf8').split(/\r?\n/);
  for (let i = 13; i < lines.length; i++) {
    const line = lines[i].trim();
    const m =
      /^does-parse\("((?:[^"\\]|\\.)*)"\)\s+is\s+(true|false)$/.exec(line) ||
      /^does-parse\('((?:[^'\\]|\\.)*)'\)\s+is\s+(true|false)$/.exec(line);
    if (!m) continue;
    const decoded = m[1]
      .replace(/\\n/g, '\n')
      .replace(/\\r/g, '\r')
      .replace(/\\"/g, '"')
      .replace(/\\'/g, "'")
      .replace(/\\\\/g, '\\');
    checkParse(decoded, m[2] === 'true', `L${i + 1}`);
  }

  for (const [s, exp] of [
    ['block:\n  fun x<T>(x :: T) -> T: x end\n  fun x<T>(x :: T) -> T: x end end', true],
    ['block:\n  fun x<T>(x :: T) -> T: x end \n  fun x<T>(x :: T) -> T: x end end', true],
    ['provide:\n  data *,\n  type *,\n  module *,\n  *\nend', true],
    [
      'import lists as L\ninclude from L:\n  data Option,\n  type NumList,\n  type NumList as NList,\n  module A,\n  type A.AnotherType as NList\nend',
      true,
    ],
    ['import lists as L\ninclude from L:\n  *,\n  type *,\n  module *,\n  data *\nend', true],
    ['use lang shared-gdrive("cse019-assignment1", "j0fd91328fhhf")', true],
    ['use uninterpreted-token file("cse019-assignment1.arr")', true],
    [
      'use uninterpreted-token file("cse019-assignment1.arr")\nuse uninterpreted-token2 file("cse019-assignment2.arr")',
      false,
    ],
    ['use a b("c")\nimport e("f") as G', true],
    ['use b("c")', false],
    ['use static starter2024', true],
    ['use static context starter2024', true],
    ['use static context file("cse019-assignment1.arr")', true],
    ['use static context', false],
  ]) {
    checkParse(s, exp, 'multiline');
  }

  return { passed };
}

async function runTestParseErrors() {
  let passed = 0;
  const expectKind = (src, kind) => {
    const err = getParseError(src);
    assert.ok(err && err.kind === kind, `Expected ${kind} for ${JSON.stringify(src)}, got ${err ? err.kind : 'none'}`);
    passed++;
  };

  for (const p of [
    'end',
    'foo(args no-comma)',
    'fun foo(params no-comma): nothing end',
    'data: foo end',
    'or',
    'and',
  ]) {
    expectKind(p, 'parse-error-next-token');
  }

  for (const p of ['is', 'satisfies', 'raises']) {
    expectKind(p, 'parse-error-bad-check-operator');
  }

  expectKind('lam(a :: A):\n  {v1; s1} :: {B; D} = f2(a)\nend', 'parse-error-colon-colon');

  for (const p of [
    'block: none',
    'check: 0 is 0',
    'data foo: bar',
    'for map(x from empty): x',
    'fun foo(x, y):',
    'import foo as',
    'include',
    'let foo = 0:',
    'provide',
    'provide-types',
    'type foo',
    'when true: 0',
    'foo =',
    'foo +',
  ]) {
    expectKind(p, 'parse-error-eof');
  }

  for (const p of ["'foo", "foo'", '"bar', 'bar"', '```baz', 'baz```']) {
    expectKind(p, 'parse-error-unterminated-string');
  }

  for (const p of ['0+', '*0', '0+0', '0*0', '0 *0', '0* 0']) {
    expectKind(p, 'parse-error-bad-operator');
  }

  for (const p of ['.0', '~.0', 'foo.0']) {
    expectKind(p, 'parse-error-bad-number');
  }

  for (const p of ['foo ()', 'foo (x, y)']) {
    expectKind(p, 'parse-error-bad-app');
  }

  assert.equal(doesParse('foo (x)'), true);
  passed++;
  const sameLineApp = tryCompile('foo = lam(y :: Number): y end\nx = 1\nfoo (x)', { skipLeanCheck: true });
  assert.equal(sameLineApp.ok, false);
  passed++;

  for (const p of [
    'fun foo (): 6 end',
    'fun foo (x): 6 end',
    'fun foo (x :: Number): 6 end',
    'fun foo (x, y): 6 end',
    'lam (): 6 end',
    'lam (x): 6 end',
    'lam (x :: Number): 6 end',
    'lam (x, y): 6 end',
    '{ (): 6 }',
    '{ (x): 6 }',
    '{ (x :: Number): 6 }',
    '{ (x, y): 6 }',
    'method (): 6 end',
    'method (x): 6 end',
    'method (x :: Number): 6 end',
    'method (x, y): 6 end',
    'data Foo: z with: method foo (): 6 end end',
    'data Foo: z with: method foo (x): 6 end end',
    'data Foo: z with: method foo (x :: Number): 6 end end',
    'data Foo: x with: method foo (x, y): 6 end end',
    '{ x : method (): 6 end }',
    '{ x : method (x): 6 end }',
    '{ x : method (x :: Number): 6 end }',
    '{ x : method (x, y): 6 end }',
    '{ method x (): 6 end }',
    '{ method x (x): 6 end }',
    '{ method x (x :: Number): 6 end }',
    '{ method x (x, y): 6 end }',
  ]) {
    expectKind(p, 'parse-error-bad-fun-header');
  }

  return { passed };
}

async function runTestRec() {
  await SP.initLeanWasm();
  let passed = 0;

  assert.equal(tryCompile('rec _ = 5').ok, false);
  passed++;

  for (const src of [
    'rec x = lam(): y() end\nz = 10\nrec y = lam(): 1 end',
    'rec x = lam(): y() end\nvar z = 10\nrec y = lam(): 1 end',
    'rec x = lam(): y() end\nvar z = 10\ny = lam(): 1 end',
    'rec x = lam(): y() end\nfun f(): x() end\ny = lam(): 1 end',
  ]) {
    const r = tryCompile(src);
    assert.equal(r.ok, false, `Expected let/var rec-boundary failure for:\n${src}`);
    passed++;
  }

  for (const [src, expectNum] of [
    ['rec x = lam() -> D: y() end\ndata D: mt end\nrec y = lam() -> D: mt end\nis-mt(x())', null],
    ['rec x = lam() -> D2: y() end\ndata D: mt end\ndata D2: mt2 | mt3 end\nrec y = lam() -> D2: mt2 end\nis-mt2(x())', null],
    ['rec x = lam() -> Number: f() end\nfun f() -> Number: y() end\nrec y = lam() -> Number: 42 end\nx()', 42n],
    ['rec x = lam() -> Number: g() end\nfun f() -> Number: y() end\nfun g() -> Number: f() end\nrec y = lam() -> Number: 42 end\nx()', 42n],
    [
      'rec x = lam() -> D: g() end\nfun f() -> D: y() end\ndata D: mt end\nfun g() -> D: if false: mt else: f() end end\nrec y = lam() -> D: mt end\nis-mt(x())',
      null,
    ],
  ]) {
    const compiled = SP.compileStatic(src, { uri: 'test-rec-pos.arr' });
    const out = await SP.evalStaticProgramAsync(compiled.ir, undefined, compiled.js);
    assert.equal(out.outcome.status, 'val');
    if (expectNum !== null) {
      assert.deepEqual(out.outcome.value, { kind: 'num', val: { tag: 'exact', num: expectNum, den: 1n } });
    } else {
      assert.deepEqual(out.outcome.value, { kind: 'bool', val: true });
    }
    passed++;
  }

  return { passed };
}

async function runTestWellFormed() {
  let passed = 0;
  const expectFail = (src, sub) => {
    const r = tryCompile(src, { skipLeanCheck: true });
    assert.equal(r.ok, false, `Expected well-formed failure for: ${JSON.stringify(src)}`);
    if (sub) {
      assert.ok(r.msg.toLowerCase().includes(sub.toLowerCase()), `Expected ${JSON.stringify(sub)} in ${JSON.stringify(r.msg)}`);
    }
    passed++;
  };
  const expectOk = (src) => {
    const r = tryCompile(src, { skipLeanCheck: true });
    assert.equal(r.ok, true, `Expected well-formed success for ${JSON.stringify(src)}, got: ${r.msg}`);
    passed++;
  };

  for (const src of [
    'true and false or true',
    '1 + 2 - 3',
    '1 + 2 + 3 * 4',
    '1 / 2 + 3 * 4 - 5',
    'method(): nothing end',
    '{method foo(): nothing end}',
    '(5) (-2)',
    "'ab''de'",
    'a = 1\na"abc"',
    'a=3b=4',
    'fun f(x) block: f x end',
    'fun f(x) block: f (x) end',
    'var _ = 5',
    'shadow _ = 5',
    'rec _ = 5',
    '5 is 5',
    '5 is-not 5',
    '5 is== 5',
    '5 is=~ 5',
    '5 is<=> 5',
    '5 satisfies is-number',
    '5 violates is-number',
    '5 raises "a"',
    '5 does-not-raise',
    '5 raises-other-than "a"',
    '5 raises-satisfies is-string',
    '5 raises-violates is-string',
    'lam(): 5 is 5 end',
    'check: 5 satisfies%(is-number) is-number end',
    'check: 5 violates%(is-number) is-number end',
    'check: 5 is==%(num-equal) 5 end',
    'check: 5 is=~%(num-equal) 5 end',
    'check: 5 is<=>%(num-equal) 5 end',
    'check: 5 raises%(is-string) "a" end',
    'check: 5 raises-satisfies%(is-string) is-string end',
    'check: 5 raises-violates%(is-string) is-string end',
    '{__proto__: 42}',
    'data Foo: return end',
    'data Foo: return(x) end',
    'data Foo: foo end\ncases(Foo) foo: | return => 3 end',
    'data Foo: foo(x) end\ncases(Foo) foo(1): | return(x) => 3 end',
    'fun foo():\n x = 10\nend\n10',
    'fun foo():\n var x = 10\nend\n10',
    'fun foo():\n fun f(): nothing end\nend\n10',
    'fun foo():\n 123\n 456\nend\n10',
    'for map(): end',
    'lam(): x = 5 end',
    'lam(): var x = 5 end',
    'lam(): fun f(): nothing end end',
    'x = 1\nfun f():\n  [list: 1]\n  spy: x end\nend',
    'x = 1\nfun f() block:\n  [list: 1]\n  spy: x end\nend',
    'lam():\n  data D:\n    | var1()\n  end\n  42\nend',
    'block:\n  x = 5\n  y = 10\nend',
    "x = 1\ny = 2\nif x < y:\n  print('x less than y')\nend",
    'lam(): true where: 5 is 5 end',
    'method(self): nothing where: 5 is 5 end',
    '{method m(self): nothing where: 5 is 5 end}',
    'table: a, b row: end',
    'table: a, b row: 1 end',
    'table: row: end',
    'load-table: h1 end',
    'import csv as C\nload-table: source: C.csv-table-str("", {}) end',
    'import data-source as DS\nload-table: h1 sanitize h1 using DS.string-sanitizer end',
    'import csv as C\nimport data-source as DS\nload-table: h1 source: C.csv-table-str("", {}) sanitize h1 using DS.string-sanitizer source: C.csv-table-str("", {}) end',
    'import csv as C\nimport data-source as DS\nload-table: h1, h2 source: C.csv-table-str("", {}) sanitize h1 using DS.string-sanitizer sanitize h2 using DS.string-sanitizer sanitize h1 using DS.string-sanitizer end',
    'import csv as C\nimport data-source as DS\nload-table: h1 source: C.csv-table-str("", {}) sanitize h1 using DS.string-sanitizer sanitize h2 using DS.string-sanitizer end',
    'table: a, b, a row: 1, 2, 3 end',
    'import csv as C\nload-table: a, b, a source: C.csv-table-str("", {}) end',
    'import csv as C\nload-table: timestamp, name, class source: C.csv-table-str("", {}) end',
    'data D: d({x;y}) end',
    'let var {x;y} = {1;2}: x end',
    'var {x;y} = {1;2}',
    'rec {x;y} = {1;2}',
    'letrec {x;y} = {1;2}: x end',
    'lam(): var {x;y} = {1;2}\nx end',
    'lam(): rec {x;y} = {1;2}\nx end',
    'include reactors\nreactor: todraw: 67 end',
    'include reactors\nreactor: init: 5, todraw: 67 end',
    'include reactors\nreactor: method f(self): 5 end end',
    'include reactors\nreactor: init: 5, init: 10 end',
    'include reactors\nreactor: on(x): 10 end',
    'include reactors\nx = 5\nreactor: init: 5, on-to(x, _): 10 end',
    'include reactors\nx = 5\nreactor: init: 5, on(x): _ end',
    'include reactors\nreactor: init: 5, on(_): 10 end',
    'data Foo: is-Foo end',
    'data Foo: Foo end',
    'data is-Foo3: Foo3 | baz end',
    'data Foo: bar | is-bar end',
    'data Foo: is-bar | bar end',
    'data Foo: bar | bar end',
    'type foo = {x :: Number, x :: Number}',
    'type foo = {x :: Number, y :: Number, x :: Boolean}',
    'table: _, a row: 1, 2 end',
    '{a: 1}.{_: 2}',
    '{a: 1}._',
    'block: 1 + 2\n1 + 3 end',
    'x = 1\ny = 2\nblock: x\ny end',
    'block: x = 10\nx\nx + 1 end',
    'if true: else if false: 4 end',
    'if true: 4 else if false: end',
    'if true: end',
    'lam(): end',
    'for each(elt from [list: ]): end',
    'letrec x = 10: end',
    'let x = 10: end',
    'when true: end',
    "import mydrive('foo') as D",
    "import my-gdrive('a', 'b') as D",
    "import shared-gdrive('a') as D",
  ]) {
    expectFail(src);
  }

  for (const [src, sub] of [
    ['cases(List) [list: ]:\n  | empty => 1\n  | empty => 2\nend', 'also matching `empty`'],
    ['cases(List) [list: ]:\n  | empty => 1\n  | link(f, r) => 2\n  | empty => 2\nend', 'also matching `empty`'],
    ['cases(List) [list: ]:\n  | empty => 1\n  | empty => 2\n  | else => 3\nend', 'also matching `empty`'],
    [
      "cases(List) [list: ]:\n  | link(f, r) => 2\n  | bogus => 'bogus'\n  | bogus2 => 'bogus'\n  | empty => 1\n  | bogus3 => 'bogus'\n  | empty => 2\n  | else => 3\nend",
      'also matching `empty`',
    ],
    [
      "cases(List) [list: ]:\n  | empty => 2\n  | bogus => 'bogus'\n  | bogus2 => 'bogus'\n  | link(f, r) => 1\n  | bogus3 => 'bogus'\n  | link(_, _) => 2\nend",
      'also matching `link`',
    ],
    ['1/0', 'denominator is zero'],
    ['100/0', 'denominator is zero'],
    ['0/0', 'denominator is zero'],
    ['0/00000', 'denominator is zero'],
    ['fun f(): 1 end\nexamples: f() end', 'must only contain testing statements'],
    ['cases(List) _: | empty => 5 end', 'underscore'],
    ['cases(List) _: | empty => 5 | else => 6 end', 'underscore'],
    ['cases(List) empty: | empty => _ end', 'underscore'],
    ['cases(List) empty: | _ => 5 end', 'cannot be used as a pattern in a cases expression'],
    ['block:\n _ \n 5 \n end', 'standalone variable name'],
    ['{ method foo(self): _ end }', 'underscore'],
    ['{ fieldname: _ }', 'underscore'],
    ['method(self): _ end', 'underscore'],
    ['lam(self): _ end', 'underscore'],
    ['fun foo(self): _ end', 'underscore'],
    ['check: _ end', 'standalone variable name'],
    ['provide _ end', 'provide statement must contain an object literal'],
    ['x = {1; 2; 3}\nx.{-1}', 'negative index'],
    ['include reactors\nreactor: init: 5, foo(x): 10 end', 'must be written `on(event-source)`'],
    ['include reactors\nreactor: init: 5, foo(x): 10 end', 'found one named `foo`'],
    ['include reactors\nreactor: init: 5, on(x, y): 10 end', 'must be written `on(event-source)`, but found 2 arguments'],
    ['include reactors\nreactor: init: 5, to(x, y): 10 end', 'must be written `to(event-sink)`, but found 2 arguments'],
    ['include reactors\nreactor: init: 5, on-to(x): 10 end', 'must be written `on-to(event-source, event-sink)`, but found 1 arguments'],
    ['include reactors\nreactor: init: 5, on-to(x, y, z): 10 end', 'but found 3 arguments'],
    ['include reactors\nreactor: init: 5, on-key: lam(s, k): s end, on-raw-key: lam(s, k): s end end', 'only specify one of on-key and on-raw-key'],
  ]) {
    expectFail(src, sub);
  }

  const reservedNames = [
    'function', 'break', 'return', 'do', 'yield', 'throw', 'continue', 'while',
    'class', 'interface', 'generator', 'alias', 'extends', 'implements', 'module',
    'package', 'namespace', 'use', 'public', 'private', 'protected', 'static',
    'const', 'enum', 'super', 'export', 'new', 'try', 'finally', 'debug', 'spy',
    'switch', 'this', 'match', 'case', 'with',
  ];
  const grammarKeywords = new Set(['do', 'module', 'use', 'spy', 'with', 'try']);
  for (const rn of reservedNames) {
    const sub = grammarKeywords.has(rn) ? undefined : `\`${rn}\``;
    expectFail(rn, sub);
    expectFail(`${rn} = 5`, sub);
    expectFail(`fun f(${rn}): 5 end`, sub);
    expectFail(`fun ${rn}(): 5 end`, sub);
    expectFail(`{ ${rn} : 42 }`, sub);
    expectFail(`{ method ${rn}(self): 42 end }`, sub);
  }

  for (const src of [
    'fun f(x :: (Number -> Number)) block: _ = num-sqr(5)\n x(10) end\n10',
    'x = 1\nfun f() block:\n  spy: x end\n  [list: 1]\nend',
    'data NoVariants: end',
    'data NoVariants:\nend',
    '1 + 2\n1 + 5',
    'x = 5\n1 == 1\nx',
    'x = 10\nx + 1\nx',
    'x = 5\ny = 12\nx\ny',
  ]) {
    expectOk(src);
  }

  return { passed };
}

async function runTestCompileErrors() {
  let passed = 0;
  const expectFail = (src, subs, forbiddenSubs = []) => {
    const r = tryCompile(src, { skipLeanCheck: true });
    assert.equal(r.ok, false, `Expected compile failure for: ${JSON.stringify(src)}`);
    for (const s of subs || []) {
      assert.ok(r.msg.includes(s), `Expected ${JSON.stringify(s)} in ${JSON.stringify(r.msg)}`);
    }
    for (const s of forbiddenSubs) {
      assert.ok(!r.msg.includes(s), `Did not expect ${JSON.stringify(s)} in ${JSON.stringify(r.msg)}`);
    }
    passed++;
  };
  const expectOk = (src) => {
    const r = tryCompile(src, { skipLeanCheck: true });
    assert.equal(r.ok, true, `Expected compile success for ${JSON.stringify(src)}, got: ${r.msg}`);
    passed++;
  };

  expectOk('fun f(x): ... x ... end');
  expectFail('fun f(): ... ... end');
  expectFail('fun f(): block: 5 3 end end');
  expectFail('fun f(): 5 \n 3 end');
  expectOk('fun f() block: num-sqr(5) \n 3 end');
  expectOk('fun f(): 5 \n ... \n 3 end');
  expectOk('fun f(): 5 \n ... end');
  expectOk('fun f(): 5 \n ... 3 end');

  expectFail('provide _ end');
  expectFail('a = 5\nprovide a end');

  for (const src of [
    'a = _',
    'when _: 5 end',
    'if _: 5 else: 10 end',
    'cases(List) _: | empty => true end',
    'cases(List) empty: | empty => _ end',
    'check: _ end',
    'fun f(): _ end',
    'lam(): _ end',
    'method(self): _ end',
    '{x: _}',
    'a :: _ = 5',
    'a :: _.List = empty',
  ]) {
    expectFail(src);
  }

  expectFail(
    'some = 5',
    ['declaration of `some` at ', 'shadows a previous declaration of `some` defined at builtin://option'],
    ['and imported from']
  );
  expectFail('import some from option\nsome = 5', [
    'declaration of `some` at ',
    'shadows a previous declaration of `some` defined at builtin://option',
    'and imported from',
  ]);

  for (const src of [
    'data Node: node(a, a, a) end',
    'data Node: node(a, b, a) end',
    'data Node: node(a :: Number, a :: String) end',
    'data Node: node(z, a, a, c) end',
    'data Node: node(_) end',
    'data Node: node(_, _) end',
    'data Node: node(a, _) end',
    'data Node: node(_, a) end',
    '{_: 5}',
    'data D: n() with: method _(self): 5 end end',
    'data D: n() sharing: method _(self): 5 end end',
    'data D: _() sharing: method m(self): 5 end end',
    'data _: d() sharing: method m(self): 5 end end',
    'fun f({k;v;}, {a;k;c;}): a + c end',
    'fun f({a;a;}, {x;y;z;}): z end',
    'fun f(w, {k; w;}): k end',
    'provide: u end',
    'link<NotDefined>(1, empty)',
    'fun test<A>(a :: A): a end\ncheck:\n test<A>(1) is 1\nend',
  ]) {
    expectFail(src);
  }

  expectOk('type N = Number\ntype N2 = N\nfun test<A>(a :: A): a end\ncheck:\n test<N>(1) is 1\nend');

  return { passed };
}

function withStaticModuleHeaders(rawMods) {
  const out = {};
  for (const [k, v] of Object.entries(rawMods)) {
    out[k] = /^\s*use\s+/.test(v) ? v : `use static prelude\n${v}`;
  }
  return out;
}

async function runTestInclude() {
  await SP.initLeanWasm();
  let passed = 0;

  const mods = withStaticModuleHeaders({
    bar: 'provide *\ny = 10\nfun g(x :: Number) -> Number: x end',
    foo: 'include file("bar")\nfun f(x :: Number) -> Number: g(x) + y end\nf(42)',
    'provides-a-type': 'provide-types *\ntype N = Number',
    'includes-a-type': 'include file("provides-a-type")\nx :: N = 42\nx',
    'includes-and-violates': 'include file("provides-a-type")\nx :: N = "not-a-num"\nx',
    'same-type-and-val-name': 'provide *\nprovide-types *\ntype n = Number\nn = 12',
    'type-and-val': 'include file("same-type-and-val-name")\nx :: n = n\nx',
    'overlapping-def1': 'provide *\nn = 10',
    'overlapping-def2': 'provide *\nn = 15',
    'overlapping-import': 'include file("overlapping-def1")\ninclude file("overlapping-def2")\nn',
    'shadows-a-global': 'provide *\nshadow tostring = "not-tostring"',
    'global-shadow-import': 'include file("shadows-a-global")',
    'include-world': 'include world\nis-function(big-bang)',
    'gather-includes': 'provide *\ninclude world\ninclude image\nshadow big-bang = big-bang\nshadow rectangle = rectangle',
    'gather-includes-include': 'include file("gather-includes")\nis-function(rectangle) and is-function(big-bang)',
  });

  for (const [entry, expectedVal] of [
    ['foo', { kind: 'num', val: { tag: 'exact', num: 52n, den: 1n } }],
    ['includes-a-type', { kind: 'num', val: { tag: 'exact', num: 42n, den: 1n } }],
    ['type-and-val', { kind: 'num', val: { tag: 'exact', num: 12n, den: 1n } }],
    ['include-world', { kind: 'bool', val: true }],
    ['gather-includes-include', { kind: 'bool', val: true }],
  ]) {
    const compiled = SP.compileStatic(mods[entry], { modules: mods, uri: entry });
    const out = await SP.evalStaticProgramAsync(compiled.ir, undefined, compiled.js);
    assert.equal(out.outcome.status, 'val');
    assert.deepEqual(out.outcome.value, expectedVal);
    passed++;
  }

  for (const [entry, expectedSub] of [
    ['includes-and-violates', 'Number'],
    ['overlapping-import', 'shadows'],
    ['global-shadow-import', 'shadows'],
  ]) {
    const r = tryCompile(mods[entry], { modules: mods, uri: entry });
    assert.equal(r.ok, false, `Expected failure for ${entry}`);
    assert.ok(r.msg.includes(expectedSub), `Expected ${expectedSub} in ${r.msg}`);
    passed++;
  }

  return { passed };
}

async function runTestModules() {
  await SP.initLeanWasm();
  let passed = 0;

  const checkMod = (label, rawMods, entry, expectSub, session) => {
    const mods = withStaticModuleHeaders(rawMods);
    const r = tryCompile(mods[entry], { modules: mods, uri: entry, session });
    if (expectSub === null) {
      assert.equal(r.ok, true, `[${label}] expected success, got: ${r.msg}`);
    } else {
      assert.equal(r.ok, false, `[${label}] expected failure containing ${expectSub}`);
      assert.ok(r.msg.includes(expectSub), `[${label}] expected ${JSON.stringify(expectSub)} in ${JSON.stringify(r.msg)}`);
    }
    passed++;
  };

  checkMod(
    '1-star-hiding-unknown-j',
    { a: 'provide:\n  * hiding (j, pos2d),\nend\ndata MyPosn:\n  | pos2d(x, y)\n  | pos3d(x, y, z)\nend' },
    'a',
    'j'
  );

  checkMod(
    '2-data-hiding-unknown-j',
    { a: 'provide:\n  data MyPosn hiding (j, pos2d),\nend\ndata MyPosn:\n  | pos2d(x, y)\n  | pos3d(x, y, z)\nend' },
    'a',
    'j'
  );

  checkMod(
    '3-data-star-hiding-ctors-and-types',
    {
      a: 'provide:\n  data * hiding (pos2d, MyPosn, YourPosn),\nend\ndata MyPosn:\n  | pos2d(x, y)\n  | pos3d(x, y, z)\nend\ndata YourPosn:\n  | y-pos2d(x, y)\n  | y-pos3d(x, y, z)\nend',
    },
    'a',
    null
  );

  checkMod(
    '4-data-star-hiding-unknown',
    {
      a: 'provide:\n  data * hiding (not-a-pos2d),\nend\ndata MyPosn:\n  | pos2d(x, y)\n  | pos3d(x, y, z)\nend\ndata YourPosn:\n  | y-pos2d(x, y)\n  | y-pos3d(x, y, z)\nend',
    },
    'a',
    'not-a-pos2d'
  );

  checkMod(
    '5-data-hiding-variant-checker',
    {
      a: 'provide:\n  data MyPosn hiding (is-pos2d),\nend\ndata MyPosn:\n  | pos2d(x, y)\n  | pos3d(x, y, z)\nend\ndata YourPosn:\n  | y-pos2d(x, y)\n  | y-pos3d(x, y, z)\nend',
    },
    'a',
    null
  );

  {
    const sharedSession = new SP.StaticModuleSession();
    const mods6 = {
      a: 'provide:\n  data MyPosn\nend\ndata MyPosn:\n  | pos2d(x, y)\n  | pos3d(x, y, z)\nend',
      b: 'import file("a") as A\nprovide:\n  data A.MyPosn\nend',
      c: 'import file("b") as B\nB.pos2d',
    };
    checkMod('6a-reprovide-data-ok', mods6, 'c', null, sharedSession);
    mods6.a = 'provide:\n  data MyPosn\nend\ndata MyPosn:\n  | pos-2d(x, y)\n  | pos-3d(x, y, z)\nend';
    checkMod('6b-reprovide-data-invalidated-in-session', mods6, 'c', 'pos2d', sharedSession);
  }

  checkMod(
    '7-transitive-bad-hiding-papaya',
    {
      'provide-data.arr':
        'provide:\n  data MyPosn hiding (PAPAYA, MyPosn),\n  type MyPosn as P\nend\ndata MyPosn:\n  | pos2d(x, y)\n  | pos3d(x, y, z)\nend',
      're-provide-data.arr': 'import file("provide-data.arr") as D\nprovide from D: type P as N end',
      'test-mod': 'import file("re-provide-data.arr") as D\nx :: D.N = 10',
    },
    'test-mod',
    'PAPAYA'
  );

  checkMod(
    '8-reprovide-nonexistent-type-papaya',
    {
      'something.arr': 'provide: end',
      'bad-re-export.arr': 'import file("something.arr") as D\nprovide from D: type PAPAYA as N end',
    },
    'bad-re-export.arr',
    'PAPAYA'
  );

  checkMod(
    '9-provide-from-star-hiding-unknown-jalapeno',
    {
      'provide-data.arr': 'provide: data Data end\ndata Data:\n  | x\nend',
      'data.arr': 'import file("provide-data.arr") as D\nprovide from D: * hiding(JALAPENO) end',
    },
    'data.arr',
    'JALAPENO'
  );

  checkMod(
    '10-data-star-hiding-type-name-then-include-type',
    {
      'provide-data.arr': 'provide:\n  data * hiding(MyPosn)\nend\ndata MyPosn:\n  | pos2d(x, y)\n  | pos3d(x, y, z)\nend',
      'data.arr': 'import my-gdrive("provide-data.arr") as D\ninclude from D: type MyPosn end',
    },
    'data.arr',
    'MyPosn'
  );

  checkMod(
    '11-partial-data-hiding-ctor-rejected-by-include-data',
    {
      'provide-partial-data.arr': 'provide: data * hiding(pos2d) end\ndata MyPosn:\n  | pos2d(x, y)\n  | pos3d(x, y, z)\nend',
      'data.arr': 'import my-gdrive("provide-partial-data.arr") as D\ninclude from D: data MyPosn end',
    },
    'data.arr',
    'pos2d'
  );

  checkMod(
    '12-partial-data-repaired-by-aliased-ctor-accepted-by-include-data',
    {
      'provide-partial-data.arr':
        'provide: data * hiding(pos2d), pos3d as pos2d end\ndata MyPosn:\n  | pos2d(x, y)\n  | pos3d(x, y, z)\nend',
      'data.arr': 'import my-gdrive("provide-partial-data.arr") as D\ninclude from D: data MyPosn end',
    },
    'data.arr',
    null
  );

  checkMod(
    '13-provide-from-before-import-values',
    {
      'internal-image-shared.arr': 'provide *\nred = 10',
      'image.arr': 'provide from IS: *, end\nimport file("internal-image-shared.arr") as IS',
    },
    'image.arr',
    null
  );

  checkMod(
    '14-provide-from-before-import-types',
    {
      'internal-image-shared.arr': 'provide-types *\ntype ShouldBeFound = Number',
      'image.arr': 'provide from IS: type *, end\nimport file("internal-image-shared.arr") as IS',
    },
    'image.arr',
    null
  );

  checkMod(
    '15-data-hiding-unknown-j-with-type-alias',
    {
      'main.arr':
        'provide:\n  data MyPosn hiding (j, MyPosn),\n  type MyPosn as P\nend\ndata MyPosn:\n  | pos2d(x, y)\n  | pos3d(x, y, z)\nend',
    },
    'main.arr',
    'j'
  );

  checkMod(
    '16-issue-1790-provide-data-on-type-alias',
    { 'main.arr': 'provide:\n  data Foo\nend\ntype Foo = {}' },
    'main.arr',
    'Foo'
  );

  checkMod(
    '17-issue-1790-provide-data-on-unbound',
    { 'main.arr': 'provide:\n  data Foo\nend\ndata Bar:\n  | variant\nend' },
    'main.arr',
    'Foo'
  );

  return { passed };
}

async function runTestRepl() {
  await SP.initLeanWasm();
  let passed = 0;
  const repl = SP.createStaticRepl();

  const exactNum = (n) => ({ kind: 'num', val: { tag: 'exact', num: BigInt(n), den: 1n } });

  let r = await repl.restart('5');
  assert.equal(r.ok, true, r.message);
  assert.equal(r.hasAnswer, true);
  assert.deepEqual(r.answer, exactNum(5));
  passed++;

  r = await repl.restart('x = 5');
  assert.equal(r.ok, true, r.message);
  assert.equal(r.hasAnswer, false);
  passed++;

  r = await repl.runInteraction('y = 10\nx');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(5));
  passed++;

  r = await repl.runInteraction('y');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(10));
  passed++;

  r = await repl.runInteraction('include string-dict');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('is-function(make-string-dict)');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, { kind: 'bool', val: true });
  passed++;

  r = await repl.restart('import string-dict as SD\ninclude from SD:\n  string-dict as sd\nend');
  assert.equal(r.ok, true, r.message);
  assert.equal(r.hasAnswer, false);
  r = await repl.runInteraction('sd');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('sd = 5');
  assert.equal(r.ok, false);
  assert.equal(r.isCompileError, true);
  assert.ok(r.message.includes('declaration of `sd` at '));
  assert.ok(r.message.includes('imported from'));
  passed++;

  r = await repl.restart('import some from option');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('some = 5');
  assert.equal(r.ok, false);
  assert.ok(r.message.includes('declaration of `some` at '));
  assert.ok(r.message.includes('shadows a previous declaration of `some` defined at builtin://option'));
  assert.ok(r.message.includes('and imported from'));
  passed++;

  r = await repl.restart('some = 5');
  assert.equal(r.ok, false);
  assert.ok(r.message.includes('declaration of `some` at'));
  assert.ok(r.message.includes('shadows a previous declaration of `some` defined at builtin://option'));
  assert.ok(!r.message.includes('and imported from'));
  passed++;

  r = await repl.restart('include s-exp');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('s-list = 5');
  assert.equal(r.ok, false);
  assert.ok(r.message.includes('declaration of `s-list` at '));
  assert.ok(r.message.includes('shadows a previous declaration of `s-list` defined at builtin://s-exp'));
  assert.ok(r.message.includes('and imported from'));
  passed++;

  r = await repl.restart('import string-dict as SD\nstring-dict = SD.string-dict\n55');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(55));
  r = await repl.runInteraction('y');
  assert.equal(r.ok, false);
  assert.equal(r.isCompileError, true);
  r = await repl.runInteraction('is-function(string-dict.make)');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, { kind: 'bool', val: true });
  r = await repl.runInteraction('import string-dict as SD2');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('sd1 :: SD.StringDict<Number> = [SD2.string-dict:]\nsd2 :: SD.StringDict<Number> = [SD.string-dict:]\nsd1 == sd2');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, { kind: 'bool', val: true });
  r = await repl.runInteraction('import string-dict as SD');
  assert.equal(r.ok, false);
  assert.equal(r.isCompileError, true);
  r = await repl.runInteraction(
    'include from SD:\n  mutable-string-dict,\n  type MutableStringDict\nend\nmsd1 :: SD.MutableStringDict<Number> = [mutable-string-dict:]\nmsd2 :: MutableStringDict<Number> = [SD2.mutable-string-dict:]\nequal-now(msd1, msd2)'
  );
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, { kind: 'bool', val: true });
  passed++;

  r = await repl.restart('import string-dict as SD\ninclude from SD:\n  string-dict as sd,\n  type StringDict as StrD\nend');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('sd');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('s :: StrD<Number> = [sd:]');
  assert.equal(r.ok, true, r.message);
  passed++;

  r = await repl.restart('import string-dict as SD\nstring-dict = SD.string-dict');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction("[string-dict: 'x', 10].get-value('x')");
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(10));
  r = await repl.runInteraction('shadow string-dict = 57');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('string-dict');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(57));
  r = await repl.runInteraction('import repl("interactions://2") as I2');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('I2.string-dict');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(57));
  r = await repl.runInteraction('import repl("definitions://") as Defs');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('is-object(Defs.string-dict)');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, { kind: 'bool', val: true });
  passed++;

  r = await repl.restart('x :: Number = 5\nx');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(5));
  r = await repl.runInteraction('fun f() -> String: x end');
  assert.equal(r.ok, false);
  assert.equal(r.isCompileError, true);
  r = await repl.runInteraction('fun g() -> Number: x end\ng()');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(5));
  passed++;

  r = await repl.restart('{x; y} = {1; 2}\nx');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(1));
  r = await repl.runInteraction('x + y');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(3));
  passed++;

  r = await repl.restart('{{a; b}; {c; d; e} as f; {g; h}} = {{1; 2}; {3; 4; {5; 6}}; {{7; 8}; 9}}\na');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(1));
  r = await repl.runInteraction('a + e.{1} + f.{0} + g.{1} + h');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(27));
  passed++;

  r = await repl.restart('var var-to-change-at-repl = 7');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('var-to-change-at-repl := 5\nvar-to-change-at-repl');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(5));
  r = await repl.runInteraction('var-to-change-at-repl');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(5));
  r = await repl.runInteraction('fun f(): var-to-change-at-repl end');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('var-to-change-at-repl := 22');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('f()');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(22));
  passed++;

  r = await repl.restart('fun f() -> Number: raise("boom") end');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('fun g() -> Number: f() end');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('g()');
  assert.equal(r.ok, false);
  assert.equal(r.isCompileError, false);
  assert.deepEqual(r.stacktrace, [
    'definitions://: line 1, column 19',
    'interactions://1: line 1, column 19',
    'interactions://2: line 1, column 0',
  ]);
  passed++;

  r = await repl.restart(
    'fun f(s :: String) -> String: if s == "": raise("empty") else: s end end\n' +
      'fun g() -> String: f("") end\n' +
      'fun h() -> String: f("a") end\n' +
      'fun j() -> String: string-append(g(), h()) end'
  );
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('j()');
  assert.equal(r.ok, false);
  assert.equal(r.isCompileError, false);
  assert.equal(r.stacktrace.length, 4);
  assert.ok(r.stacktrace[0].startsWith('definitions://: line 1,'));
  assert.ok(r.stacktrace[1].startsWith('definitions://: line 2,'));
  assert.ok(r.stacktrace[2].startsWith('definitions://: line 4,'));
  assert.equal(r.stacktrace[3], 'interactions://1: line 1, column 0');
  passed++;

  r = await repl.restart(
    'fun len(l :: List<Number>, acc :: Number) -> Number:\n' +
      '  cases (List) l:\n' +
      '    | empty => raise("done")\n' +
      '    | link(_, rest) => len(rest, 1 + acc)\n' +
      '  end\n' +
      'end'
  );
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('len(range(0, 10), 0)');
  assert.equal(r.ok, false);
  assert.ok(r.stacktrace[0].startsWith('definitions://: line 3,'));
  assert.equal(r.stacktrace[r.stacktrace.length - 1], 'interactions://1: line 1, column 0');
  passed++;

  r = await repl.restart(
    'fun f(o :: { x :: ( -> Number) }) -> Number: o.x() end\n' +
      'fun g() -> Number: f({ method x(self) -> Number: raise("m-err") end }) end'
  );
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('g()');
  assert.equal(r.ok, false);
  assert.ok(r.stacktrace.some((s) => s.startsWith('definitions://: line 1,')));
  assert.ok(r.stacktrace.some((s) => s.startsWith('definitions://: line 2,')));
  assert.equal(r.stacktrace[r.stacktrace.length - 1], 'interactions://1: line 1, column 0');
  passed++;

  r = await repl.restart(
    'fun f() -> List<Number>:\n' +
      '  h = lam(x :: Number) -> Number: raise("map-boom") end\n' +
      '  [list: 1, 2, 3].map(h)\n' +
      'end'
  );
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('f()');
  assert.equal(r.ok, false);
  assert.equal(r.stacktrace.length, 5, JSON.stringify(r.stacktrace));
  assert.ok(r.stacktrace[0].startsWith('definitions://: line 2,'));
  assert.match(r.stacktrace[1], /^(?:builtin:\/\/lists|static-trove\/lists\.arr):/);
  assert.match(r.stacktrace[2], /^(?:builtin:\/\/lists|static-trove\/lists\.arr):/);
  assert.ok(r.stacktrace[3].startsWith('definitions://: line 3,'));
  assert.equal(r.stacktrace[4], 'interactions://1: line 1, column 0');
  passed++;

  r = await repl.restart(
    'fun sum(x :: Number) -> Number:\n' +
      '  if x == 0:\n' +
      '    raise("deep")\n' +
      '  else:\n' +
      '    x + sum(x - 1)\n' +
      '  end\n' +
      'end'
  );
  assert.equal(r.ok, true, r.message);
  const ncalls = 1000;
  r = await repl.runInteraction(`sum(${ncalls})`);
  assert.equal(r.ok, false);
  assert.equal(r.stacktrace.length, ncalls + 2);
  assert.equal(r.stacktrace[0], 'definitions://: line 3, column 4');
  for (let i = 1; i <= ncalls; i++) {
    assert.equal(r.stacktrace[i], 'definitions://: line 5, column 8');
  }
  assert.equal(r.stacktrace[ncalls + 1], 'interactions://1: line 1, column 0');
  passed++;

  r = await repl.runInteraction('lists.sort([list: 3, 2, 1]) == [list: 1, 2, 3]');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, { kind: 'bool', val: true });
  r = await repl.runInteraction('sets.any(lam(x :: Number): x == 0 end, [set: 1, 2, 3])');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, { kind: 'bool', val: false });
  r = await repl.runInteraction('sets.empty-set == [list-set: ]');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, { kind: 'bool', val: true });
  passed++;

  r = await repl.restart('import string-dict as SD');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction("SD.make-mutable-string-dict().set-now('a', 2)");
  assert.equal(r.ok, true, r.message);
  r = await repl.restart('include string-dict');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('is-function(make-string-dict)');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, { kind: 'bool', val: true });
  r = await repl.restart('import string-dict as SD');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('x = SD.make-mutable-string-dict()');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction("x.set-now('a', 5)");
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction("x.get-value-now('a')");
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(5));
  passed++;

  r = await repl.restart('provide: * hiding (j), x as y end\nx = 10\nj = 50');
  assert.equal(r.ok, true, r.message);
  r = await repl.runInteraction('x');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(10));
  r = await repl.runInteraction('j');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(50));
  r = await repl.runInteraction('y');
  assert.equal(r.ok, false);
  assert.equal(r.isCompileError, true);
  assert.match(r.message, /unbound/i);
  passed++;

  r = await repl.restart('provide: * hiding (nonsense), x as y end\nx = 10\nj = 50');
  assert.equal(r.ok, false);
  assert.equal(r.isCompileError, true);
  assert.ok(r.message.includes('nonsense'));
  passed++;

  r = await repl.restart('o = { m: {(): raise("something") } }\n"success"');
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, { kind: 'str', val: 'success' });
  passed++;

  r = await repl.restart("include image\na = circle(50, 'solid', 'red')\nimage-width(a)");
  assert.equal(r.ok, true, r.message);
  assert.deepEqual(r.answer, exactNum(100));
  passed++;

  return { passed };
}

async function runTestPprint() {
  class FixNumbersVisitor extends AV.DefaultMapVisitor {
    sFrac(node) {
      return new A.SNum(node.l, jsnums.divide(node.num, node.den));
    }
    sRfrac(node) {
      return new A.SNum(node.l, jsnums.toRoughnum(jsnums.divide(node.num, node.den)));
    }
  }
  const fixNums = new FixNumbersVisitor();
  const dummyLoc = new AV.DummyLocVisitor();

  function walkArrFiles(dir) {
    const out = [];
    for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
      const p = path.join(dir, ent.name);
      if (ent.isDirectory()) out.push(...walkArrFiles(p));
      else if (ent.isFile() && ent.name.endsWith('.arr')) out.push(p);
    }
    return out.sort();
  }

  function astRoughlyEqual(a, b) {
    if (a === b) return true;
    if (typeof a === 'number' && typeof b === 'number') {
      if (Number.isNaN(a) && Number.isNaN(b)) return true;
      const diff = Math.abs(a - b);
      const scale = Math.max(1, Math.abs(a), Math.abs(b));
      return diff <= 1e-6 * scale;
    }
    if (!a || !b || typeof a !== 'object' || typeof b !== 'object') return false;
    if (jsnums.isPyretNumber(a) && jsnums.isPyretNumber(b)) {
      if (jsnums.isRoughnum(a) || jsnums.isRoughnum(b)) {
        const na = Number(jsnums.toFixnum(a));
        const nb = Number(jsnums.toFixnum(b));
        const diff = Math.abs(na - nb);
        const scale = Math.max(1, Math.abs(na), Math.abs(nb));
        return diff <= 1e-6 * scale;
      }
      return Boolean(jsnums.equals(a, b));
    }
    if (Array.isArray(a) || Array.isArray(b)) {
      if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
      for (let i = 0; i < a.length; i++) {
        if (!astRoughlyEqual(a[i], b[i])) return false;
      }
      return true;
    }
    const ka = Object.keys(a);
    const kb = Object.keys(b);
    if (ka.length !== kb.length) return false;
    for (const k of ka) {
      if (!Object.prototype.hasOwnProperty.call(b, k)) return false;
      if (!astRoughlyEqual(a[k], b[k])) return false;
    }
    return true;
  }

  let passed = 0;
  for (const filePath of walkArrFiles(path.join(LANG_DIR, 'tests/pyret/tests'))) {
    const src = fs.readFileSync(filePath, 'utf8');
    const r1 = SP.maybeStaticSurfaceParse(src, filePath);
    if (r1.$name !== 'right') continue;
    const fixed1 = r1.v.visit(fixNums);
    const norm1 = fixed1.visit(dummyLoc);
    const doc = fixed1.tosource();
    for (const width of [40, 80, 160]) {
      const pretty = doc.pretty(width).join('\n');
      const r2 = SP.maybeStaticSurfaceParse(pretty, filePath);
      assert.equal(r2.$name, 'right', `[test-pprint:${path.basename(filePath)}:w=${width}] failed to re-parse`);
      const norm2 = r2.v.visit(fixNums).visit(dummyLoc);
      assert.equal(astRoughlyEqual(norm1, norm2), true, `[test-pprint:${path.basename(filePath)}:w=${width}] AST mismatch`);
      passed++;
    }
  }
  return { passed };
}

async function runTestErrorRendering() {
  let passed = 0;

  {
    const r = tryCompile('data D:\n  c(a, b)\nend\nfun f():\n  c(1)\nend\nf()', { uri: 'err1.arr', skipLeanCheck: true });
    assert.equal(r.ok, false);
    assert.ok(r.msg.includes('err1.arr:5:2-5:6'), r.msg);
    assert.match(r.msg, /expects 2 arguments, got 1/);
    passed++;
  }

  {
    const r = tryCompile('fun f():\n  link(1)\nend\nf()', { uri: 'err2.arr', skipLeanCheck: true });
    assert.equal(r.ok, false);
    assert.ok(r.msg.includes('err2.arr:2:2-2:9'), r.msg);
    assert.match(r.msg, /'link' expects 2 arguments, got 1/);
    passed++;
  }

  {
    const r = tryCompile('data D:\n  c(a, b)\nend\nfun f():\n  lists.map(c, [list: "irrelevant"])\nend\nf()', {
      uri: 'err3.arr',
      skipLeanCheck: true,
    });
    assert.equal(r.ok, false);
    assert.ok(r.msg.includes('err3.arr:5:'), r.msg);
    passed++;
  }

  {
    const r = tryCompile('t = table: cola :: Number, colb :: Number end\nt.row(1, 2, 3)', {
      uri: 'err4.arr',
      skipLeanCheck: true,
    });
    assert.equal(r.ok, false);
    assert.ok(r.msg.includes('err4.arr:2:'), r.msg);
    assert.match(r.msg, /2[\s\S]*3|arity|arguments|columns/i);
    passed++;
  }

  return { passed };
}

const PORTED_SUITES = {
  'test-parse.arr': runTestParse,
  'test-parse-errors.arr': runTestParseErrors,
  'test-rec.arr': runTestRec,
  'test-well-formed.arr': runTestWellFormed,
  'test-compile-errors.arr': runTestCompileErrors,
  'test-include.arr': runTestInclude,
  'test-modules.arr': runTestModules,
  'test-repl.arr': runTestRepl,
  'test-pprint.arr': runTestPprint,
  'test-error-rendering.arr': runTestErrorRendering,
};

async function runPortedSuite(relName) {
  const fn = PORTED_SUITES[relName];
  if (!fn) {
    throw new Error(`No ported JS suite registered for ${relName}`);
  }
  return await fn();
}

async function main() {
  let total = 0;
  const counts = {};
  for (const [rel, fn] of Object.entries(PORTED_SUITES)) {
    const res = await fn();
    counts[rel] = res.passed;
    total += res.passed;
  }
  console.log('PORTED_JS_SUITES_OK', JSON.stringify({ total, counts }));
}

if (require.main === module) {
  main().catch((err) => {
    console.error(err);
    process.exit(1);
  });
}

module.exports = {
  PORTED_SUITES,
  runPortedSuite,
};
