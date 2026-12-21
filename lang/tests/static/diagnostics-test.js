const assert = require('node:assert/strict');

const { SP, runMain } = require('./harness');

async function runDiagnosticAndNegativeTests() {
  const negCases = [
    [
      'incompatible-late-self-after-type-changing-override',
      'use context static-pyret\no = { y: 1, method m(self): self.y + 1 end }\no.{ y: "bad" }.m()',
      /method|Type mismatch|self/i,
    ],
    [
      'brown-jellybeans-missing-column-with-available-list',
      [
        'use context static-pyret',
        'jelly = table: get-acne, brown, orange',
        '  row: true, false, true',
        'end',
        'fun count-consumers(t, color):',
        '  t.filter(lam(r): r["color"] end).length()',
        'end',
        'count-consumers(jelly, "brown")',
      ].join('\n'),
      /color[\s\S]*get-acne/i,
    ],
    [
      'unshadowed-duplicate-let-rejected',
      'use context static-pyret\nscore = 10\nscore = 20\nscore',
      /(?:shadows a previous declaration|another declaration also named [`']score[`'])/i,
    ],
    [
      'adt-dot-brace-missing-field-typo-diagnostic',
      'use context static-pyret\ndata Game: | game(x :: Number, score :: Number) end\ng = game(1, 0)\ng.{ scroe: 2 }',
      /Type 'Game' has no field or method 'scroe'[\s\S]*did you mean 'score'\?/,
    ],
    [
      'typo-unbound-identifier-did-you-mean',
      'use context starter2024\ncirlce(20, "solid", "red")',
      /did you mean 'circle'/i,
    ],
    [
      'named-function-arity-diagnostic',
      'use context starter2024\ncircle(20, "solid")',
      /'circle' expects 3 arguments, got 2/i,
    ],
    [
      'parse-single-equals-in-if-hint',
      'use context starter2024\nx = 5\nif x = 5: "five" else: "other" end',
      /==/,
    ],
    [
      'binding-context-type-mismatch',
      'use context static-pyret\ny :: String = 42',
      /Type mismatch for 'y': expected String, got Number/,
    ],
    [
      'function-arg-context-type-mismatch',
      'use context static-pyret\nfun greet(n :: Number, s :: String) -> String: s end\ngreet(1, 2)',
      /Type mismatch in argument 2 of 'greet': expected String, got Number/,
    ],
    [
      'function-return-context-type-mismatch',
      'use context static-pyret\nfun bad-ret(x :: Number) -> String: x + 1 end\nbad-ret(1)',
      /Type mismatch in return value of 'bad-ret': expected String, got Number/,
    ],
    [
      'operator-plus-incompatible-types',
      'use context static-pyret\n1 + "hello"',
      /Type mismatch in '\+' right operand: expected Number, got String/,
    ],
    [
      'deferred-adt-dot-typo-suggestion',
      'use context static-pyret\ndata World: world(cat-x :: Number, score :: Number) end\nfun gx(w): w.catx end\ngx(world(1, 2))',
      /Type 'World' has no field or method 'catx'[\s\S]*did you mean 'cat-x'\?/,
    ],
    [
      'row-column-typo-suggestion',
      'use context static-pyret\nt = table: species :: String, pounds :: Number\n  row: "cat", 9\nend\nt.row-n(0)["poundz"]',
      /Row does not have column 'poundz'[\s\S]*did you mean 'pounds'\?/,
    ],
    [
      'non-function-call-shows-actual-type',
      'use context static-pyret\nx = 5\nx(1)',
      /Attempted to call a non-function value of type Number/,
    ],
    [
      'reactor-handler-missing-field-annotated-explains-init-state',
      [
        'use context starter2024',
        'include image',
        'type State = { vy :: Number, y :: Number, color :: String }',
        'fun draw(state :: State): circle(state.y, "solid", state.color) end',
        'r = reactor:',
        '  init: { vy: 0, y: 100 },',
        '  to-draw: draw',
        'end',
      ].join('\n'),
      /Reactor 'to-draw' handler is incompatible with state type[\s\S]*from 'init' at line 6[\s\S]*Record is missing required field 'color' \(available fields: vy, y\)/,
    ],
    [
      'reactor-handler-missing-field-unannotated-uses-fields-not-columns',
      [
        'use context starter2024',
        'include image',
        'fun draw(state): circle(state.y, "solid", state.color) end',
        'r = reactor:',
        '  init: { vy: 0, y: 100 },',
        '  to-draw: draw',
        'end',
      ].join('\n'),
      /Reactor 'to-draw' handler is incompatible with state type[\s\S]*Record is missing required field 'color' \(available fields: vy, y\)/,
    ],
    [
      'ambient-prim-fs-read-file-rejected',
      'use context starter2024\nprim-fs-read-file("secret.txt")',
      /Unbound identifier 'prim-fs-read-file'/,
    ],
    [
      'ambient-prim-sys-exit-rejected',
      'use context static-pyret\nprim-sys-exit(0, false)',
      /Unbound identifier 'prim-sys-exit'/,
    ],
  ];

  for (const [name, src, expectedPattern] of negCases) {
    let caught = null;
    try {
      SP.compileStatic(src, { uri: `${name}.arr` });
    } catch (e) {
      caught = e;
    }
    assert.notEqual(caught, null, `[${name}] expected compile failure`);
    if (caught instanceof SP.StaticCompileError) {
      assert.equal(typeof caught.rawMessage, 'string', `[${name}] expected StaticCompileError.rawMessage`);
      assert.ok(caught.rawMessage.length > 0, `[${name}] expected non-empty rawMessage`);
    }
    assert.doesNotMatch(caught.message, /\b(open_rec|uvar|ruvar|kuvar|sing_str|\$__sp_k)\b/, `[${name}] leaked internal tag: ${caught.message}`);
    assert.match(caught.message, expectedPattern, `[${name}] diagnostic mismatch: ${caught.message}`);
  }

  const allowedShadow = SP.compileStatic('use context static-pyret\nscore = 10\nscore = 20\nscore', {
    uri: 'allow-shadow.arr',
    allowShadow: true,
  });
  const shOut = await SP.evalStaticProgramAsync(allowedShadow.ir, undefined, allowedShadow.js);
  assert.equal(shOut.outcome.status, 'val');

  const qMap = SP.queryStaticType('use context starter2024\nmap');
  assert.equal(qMap.kind, 'value');
  assert.equal(qMap.formatted, '<A, B>((A -> B), List<A> -> List<B>)');

  const qId = SP.queryStaticType('use context static-pyret\nlam(x): x end');
  assert.equal(qId.kind, 'value');
  assert.equal(qId.formatted, '<A>(A -> A)');

  const qListType = SP.queryStaticType('use context starter2024\nList');
  assert.equal(qListType.kind, 'type');
  assert.equal(qListType.formatted, 'data List<A>: empty | link(first :: A, rest :: List<A>)');

  const qAdtUpdate = SP.queryStaticType(
    'use context static-pyret\ndata Game: | game(x :: Number, score :: Number) end\ng = game(1, 0)\ng.{ x: 2 }'
  );
  assert.equal(qAdtUpdate.kind, 'value');
  assert.equal(qAdtUpdate.formatted, 'Game');

  const qNestedTbl = SP.queryStaticType([
    'use context static-pyret',
    't = table: species :: String, pounds :: Number',
    '  row: "cat", 8',
    'end',
    'sub = table: label :: String, subtable',
    '  row: "cats", t',
    'end',
    'sub.row-n(0)["subtable"].row-n(0)["pounds"]',
  ].join('\n'));
  assert.equal(qNestedTbl.kind, 'value');
  assert.equal(qNestedTbl.formatted, 'Number');
}

runMain(async () => {
  await SP.initLeanWasm();
  await runDiagnosticAndNegativeTests();
  console.log('DIAGNOSTICS_OK');
});
