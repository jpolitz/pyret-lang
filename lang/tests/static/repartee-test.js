const assert = require('assert');
const SP = require('../../build/ts-compiler/static/index.js');

async function run() {
  await SP.initLeanWasm();
  let passed = 0;

  {
    let defsPrints = 0;
    const runner = SP.createStaticReparteeRunner({
      stdout: (s) => {
        if (s.includes('DEFS_INIT')) defsPrints++;
      },
    });

    const roster1 = [
      {
        id: 'defs',
        kind: 'definitions',
        source: [
          'use context static-pyret',
          'print("DEFS_INIT\\n")',
          'fun base(n :: Number) -> Number: n + 1 end',
          'check:',
          '  base(2) is 3',
          'end',
        ].join('\n'),
      },
      { id: 'c1', kind: 'interaction', source: 'x = base(9)' },
      { id: 'c2', kind: 'interaction', source: 'y = x * 3' },
      { id: 'c3', kind: 'interaction', source: 'y + 5' },
    ];

    const res1 = await runner.rerunInteractions(roster1, 0);
    assert.equal(defsPrints, 1);
    assert.equal(res1[0].tag, 'run-success');
    assert.equal(res1[0].checkSummary.total, 1);
    assert.equal(res1[0].checkSummary.passed, 1);
    assert.equal(res1[1].tag, 'run-success');
    assert.deepEqual(res1[1].definedValues, [{ name: 'x', value: 10 }]);
    assert.equal(res1[2].tag, 'run-success');
    assert.deepEqual(res1[2].definedValues, [{ name: 'y', value: 30 }]);
    assert.equal(res1[3].tag, 'run-success');
    assert.equal(res1[3].hasAnswer, true);
    assert.equal(res1[3].rawValue, 35);
    passed++;

    const roster2 = [
      roster1[0],
      roster1[1],
      { id: 'c2', kind: 'interaction', source: 'y = x * 4' },
      roster1[3],
    ];
    const res2 = await runner.rerunInteractions(roster2, 2);
    assert.equal(defsPrints, 1);
    assert.equal(res2[0].tag, 'prefix-skipped');
    assert.equal(res2[1].tag, 'prefix-skipped');
    assert.equal(res2[2].tag, 'run-success');
    assert.deepEqual(res2[2].definedValues, [{ name: 'y', value: 40 }]);
    assert.equal(res2[3].tag, 'run-success');
    assert.equal(res2[3].rawValue, 45);
    passed++;

    const rosterTypeErr = [
      roster1[0],
      roster1[1],
      { id: 'c2', kind: 'interaction', source: 'y = x + "bad"' },
      roster1[3],
    ];
    const resErr = await runner.rerunInteractions(rosterTypeErr, 2);
    assert.equal(resErr[0].tag, 'prefix-skipped');
    assert.equal(resErr[1].tag, 'prefix-skipped');
    assert.equal(resErr[2].tag, 'compile-error');
    assert.equal(resErr[3].tag, 'not-reached');
    assert.equal(runner.hasEndState('c1'), true);
    assert.equal(runner.hasEndState('c2'), false);
    assert.equal(runner.hasEndState('c3'), false);
    passed++;

    const rosterFixed = [
      roster1[0],
      roster1[1],
      { id: 'c2', kind: 'interaction', source: 'y = x * 5\ncheck:\n  y is 50\nend' },
      roster1[3],
    ];
    const resFixed = await runner.rerunInteractions(rosterFixed, 2);
    assert.equal(resFixed[2].tag, 'run-success');
    assert.equal(resFixed[2].checkSummary.total, 1);
    assert.equal(resFixed[2].checkSummary.passed, 1);
    assert.equal(resFixed[3].tag, 'run-success');
    assert.equal(resFixed[3].rawValue, 55);
    passed++;

    const rosterRunErr = [
      roster1[0],
      roster1[1],
      { id: 'c2', kind: 'interaction', source: 'raise("kaboom")' },
      roster1[3],
    ];
    const resRunErr = await runner.rerunInteractions(rosterRunErr, 2);
    assert.equal(resRunErr[2].tag, 'run-error');
    assert(resRunErr[2].message.includes('kaboom'));
    assert.equal(resRunErr[3].tag, 'not-reached');
    passed++;

    const rosterDeleted = [roster1[0], roster1[1], roster1[3]];
    const resDeleted = await runner.rerunInteractions(rosterDeleted, 2);
    assert.equal(runner.hasEndState('c2'), false);
    assert.equal(resDeleted[2].tag, 'compile-error');
    assert(resDeleted[2].message.includes("Unbound identifier 'y'"));
    passed++;
  }

  {
    const runner = SP.createStaticReparteeRunner();
    const defs = {
      id: 'defs',
      kind: 'definitions',
      source: 'use context static-pyret\nvar counter :: Number = 0\n',
    };
    const r1 = await runner.rerunInteractions(
      [
        defs,
        { id: 's1', kind: 'interaction', source: 'block:\n  counter := counter + 1\n  counter\nend' },
        { id: 's2', kind: 'interaction', source: 'counter + 100' },
      ],
      0
    );
    assert.equal(r1[1].rawValue, 1);
    assert.equal(r1[2].rawValue, 101);

    const r2 = await runner.rerunInteractions(
      [
        defs,
        { id: 's1', kind: 'interaction', source: 'block:\n  counter := counter + 10\n  counter\nend' },
        { id: 's2', kind: 'interaction', source: 'counter + 100' },
      ],
      1
    );
    assert.equal(r2[1].rawValue, 11);
    assert.equal(r2[2].rawValue, 111);

    const r3 = await runner.rerunInteractions(
      [
        defs,
        { id: 's1', kind: 'interaction', source: 'block:\n  counter := counter + 10\n  counter\nend' },
        { id: 's2', kind: 'interaction', source: 'counter + 100' },
      ],
      0
    );
    assert.equal(r3[1].rawValue, 10);
    assert.equal(r3[2].rawValue, 110);
    passed++;
  }

  {
    const runner = SP.createStaticReparteeRunner();
    const resA = await runner.rerunInteractions(
      [
        { id: 'defs', kind: 'definitions', source: 'use context static-pyret\nfun f(n :: Number): n + 1 end' },
        { id: 'tq', kind: 'interaction', source: ':: f' },
        { id: 'imp', kind: 'interaction', source: 'import image as I\nI.image-width(I.circle(6, "solid", "red"))' },
        { id: 'usef', kind: 'interaction', source: 'f(7)' },
      ],
      0
    );
    assert.equal(resA[1].tag, 'type-query');
    assert.equal(resA[1].formatted, '(Number -> Number)');
    assert.equal(resA[2].tag, 'run-success');
    assert.equal(resA[2].rawValue, 12);
    assert.equal(resA[3].tag, 'run-success');
    assert.equal(resA[3].rawValue, 8);

    const resB = await runner.rerunInteractions(
      [
        { id: 'defs', kind: 'definitions', source: 'use context static-pyret\nfun f(n :: Number): num-to-string(n) end' },
        { id: 'tq', kind: 'interaction', source: ':: f' },
        { id: 'usef', kind: 'interaction', source: 'string-length(f(77))' },
      ],
      0
    );
    assert.equal(resB[1].tag, 'type-query');
    assert.equal(resB[1].formatted, '(Number -> String)');
    assert.equal(resB[2].tag, 'run-success');
    assert.equal(resB[2].rawValue, 2);
    passed++;
  }

  {
    const secProg = [
      'use context starter2024',
      'a = 10',
      '@section: ""',
      'b = a + 5',
      '@section: ```editor note\nline 2```',
      'b * 2',
    ].join('\n');
    const secEval = await SP.evalStaticString(secProg, { uri: 'section-erase.arr' });
    assert.equal(secEval.outcome.status, 'val');
    assert.equal(secEval.outcome.value.val.num, 30n);

    assert.throws(
      () =>
        SP.compileStatic(
          'use context starter2024\nfun bad() block:\n  @section: "nested"\n  1\nend',
          { uri: 'bad-nested-section.arr' }
        ),
      /only define the `section declaration`.*top-level/
    );

    const brokenWithSections = [
      'use context starter2024',
      'msg = "@section: \\"not-a-section\\""',
      '# @section: "commented-out"',
      '@section: ""',
      'fun broken(x:',
      '  x + "unterminated',
      '@section: ```meta\nblock```',
      'z = 77',
    ].join('\n');
    const split = SP.splitSourceOnSections(brokenWithSections);
    assert.equal(split.sections.length, 2);
    assert.equal(split.sections[0].meta, '');
    assert.equal(split.sections[1].meta, 'meta\nblock');
    const serialized = SP.serializeSectionsToSource(split.headerSource, split.sections);
    const resplit = SP.splitSourceOnSections(serialized);
    assert.equal(resplit.headerSource, split.headerSource);
    assert.equal(resplit.sections.length, 2);
    assert.equal(resplit.sections[0].source, split.sections[0].source);
    assert.equal(resplit.sections[1].source, split.sections[1].source);
    passed++;
  }

  {
    const runner = SP.createStaticReparteeRunner({ recoverWithTemplates: true });

    const preludeInSec = await runner.rerunInteractions(
      [
        { id: 'hdr', kind: 'definitions', source: 'use context starter2024' },
        { id: 's1', kind: 'section', source: 'include image' },
        { id: 's2', kind: 'section', source: '1 + 1' },
      ],
      0
    );
    assert.equal(preludeInSec[1].tag, 'compile-error');
    assert.match(preludeInSec[1].message, /only allowed in the top definitions area/);
    assert.equal(preludeInSec[2].tag, 'not-reached');

    const shadowInSec = await runner.rerunInteractions(
      [
        { id: 'hdr', kind: 'definitions', source: 'use context starter2024\nx = 1' },
        { id: 's1', kind: 'section', source: 'x = 2' },
        { id: 's2', kind: 'section', source: 'x' },
      ],
      0
    );
    assert.equal(shadowInSec[1].tag, 'compile-error');
    assert.equal(shadowInSec[2].tag, 'not-reached');

    const parseInSec = await runner.rerunInteractions(
      [
        { id: 'hdr', kind: 'definitions', source: 'use context starter2024' },
        { id: 's1', kind: 'section', source: 'fun oops(x:' },
        { id: 's2', kind: 'section', source: '1 + 1' },
      ],
      0
    );
    assert.equal(parseInSec[1].tag, 'compile-error');
    assert.equal(parseInSec[2].tag, 'not-reached');
    passed++;
  }

  {
    const runner = SP.createStaticReparteeRunner({ recoverWithTemplates: true });
    const vfs = {
      'good-lib.arr': [
        'use context starter2024',
        'provide *',
        '@section: ""',
        'fun triple(n :: Number) -> Number: n * 3 end',
      ].join('\n'),
      'bad-lib.arr': [
        'use context starter2024',
        'provide *',
        '@section: ""',
        'fun bad(n :: Number) -> Number: "wrong" end',
      ].join('\n'),
    };

    const recoveredRun = await runner.rerunInteractions(
      [
        {
          id: 'hdr',
          kind: 'definitions',
          source: 'use context starter2024\nimport file("good-lib.arr") as G',
        },
        {
          id: 's1',
          kind: 'section',
          source: [
            'fun step-pos(x :: Number) -> Number:',
            '  if x > 0:',
            '    G.triple(x)',
            '  else:',
            '    "bad-branch"',
            '  end',
            'end',
          ].join('\n'),
        },
        { id: 's2', kind: 'section', source: 'ans = step-pos(7)\nans' },
        {
          id: 's3',
          kind: 'section',
          source: 'check:\n  step-pos(4) is 12\n  step-pos(-1) is 0\nend',
        },
        { id: 's4', kind: 'section', source: 'step-pos(-2)' },
        { id: 's5', kind: 'section', source: 'ans + 1' },
      ],
      0,
      { modules: vfs }
    );

    assert.equal(recoveredRun[0].tag, 'run-success');
    assert.equal(recoveredRun[1].tag, 'run-success');
    assert.ok(recoveredRun[1].templateRecovery);
    assert.equal(recoveredRun[1].templateRecovery.substitutions.length, 1);
    assert.equal(recoveredRun[2].tag, 'run-success');
    assert.equal(Number(recoveredRun[2].rawValue), 21);
    assert.equal(recoveredRun[3].tag, 'run-success');
    assert.equal(recoveredRun[3].checkSummary.total, 2);
    assert.equal(recoveredRun[3].checkSummary.passed, 1);
    assert.equal(recoveredRun[4].tag, 'run-error');
    assert.equal(recoveredRun[5].tag, 'not-reached');

    const eagerErrRun = await runner.rerunInteractions(
      [
        { id: 'hdr', kind: 'definitions', source: 'use context starter2024' },
        { id: 's1', kind: 'section', source: 'bad-val = 1 + "oops"' },
        { id: 's2', kind: 'section', source: '100' },
      ],
      0
    );
    assert.equal(eagerErrRun[1].tag, 'compile-error');
    assert.equal(eagerErrRun[1].eagerTemplateHit, true);
    assert.equal(eagerErrRun[2].tag, 'not-reached');

    const badImpRun = await runner.rerunInteractions(
      [
        { id: 'hdr', kind: 'definitions', source: 'use context starter2024\nimport file("bad-lib.arr") as B' },
        { id: 's1', kind: 'section', source: '1 + 1' },
      ],
      0,
      { modules: vfs }
    );
    assert.equal(badImpRun[0].tag, 'compile-error');
    assert.equal(badImpRun[1].tag, 'not-reached');
    passed++;
  }

  {
    const runner = SP.createStaticReparteeRunner({ recoverWithTemplates: true });
    const clsRun = await runner.rerunInteractions(
      [
        {
          id: 'hdr',
          kind: 'definitions',
          source: [
            'use context starter2024',
            'type NumAlias = Number',
            'data Box:',
            '  | empty-box',
            '  | full-box(v :: Number)',
            'end',
          ].join('\n'),
        },
        { id: 's1', kind: 'section', source: 'lit-num = 10\nlit-str = "hi"' },
        { id: 's2', kind: 'section', source: 'aliased-num = lit-num\nfn-val = lam(n :: Number): n + 1 end' },
        { id: 's3', kind: 'section', source: 'any-fn :: Any = lam(n :: Number): n end' },
      ],
      0
    );
    assert.equal(clsRun[0].tag, 'run-success');
    assert.deepEqual(
      clsRun[0].definedTypes.map((t) => t.name).sort(),
      ['Box', 'NumAlias']
    );
    assert.deepEqual(clsRun[0].definedValues, []);
    assert.deepEqual(clsRun[0].definedFunctions, []);

    assert.equal(clsRun[1].tag, 'run-success');
    assert.deepEqual(clsRun[1].definedFunctions, []);
    assert.deepEqual(clsRun[1].definedValues, [
      { name: 'lit-num', value: 10 },
      { name: 'lit-str', value: 'hi' },
    ]);

    assert.equal(clsRun[2].tag, 'run-success');
    assert.deepEqual(clsRun[2].definedValues, [{ name: 'aliased-num', value: 10 }]);
    assert.deepEqual(
      clsRun[2].definedFunctions.map((f) => f.name),
      ['fn-val']
    );

    assert.equal(clsRun[3].tag, 'run-success');
    assert.deepEqual(clsRun[3].definedValues, []);
    assert.deepEqual(
      clsRun[3].definedFunctions.map((f) => f.name),
      ['any-fn']
    );
    passed++;
  }

  {
    const strictRunner = SP.createStaticReparteeRunner({ recoverWithTemplates: false });
    const strictRes = await strictRunner.rerunInteractions(
      [
        { id: 'hdr', kind: 'definitions', source: 'use context starter2024\ninclude image' },
        {
          id: 's1',
          kind: 'section',
          source: [
            'fun score-badge(n :: Number):',
            '  if n >= 0:',
            '    circle(10, "solid", "red")',
            '  else:',
            '    "negative-not-an-image"',
            '  end',
            'end',
          ].join('\n'),
        },
        { id: 's2', kind: 'section', source: '[list: 1, "two"]' },
      ],
      0
    );
    assert.equal(strictRes[0].tag, 'run-success');
    assert.equal(strictRes[1].tag, 'compile-error');
    assert.ok(String(strictRes[1].message).includes('Image'));
    assert.ok(!String(strictRes[1].message).includes('Union<'));

    const recRunner = SP.createStaticReparteeRunner({ recoverWithTemplates: true });
    const recRes = await recRunner.rerunInteractions(
      [
        { id: 'hdr', kind: 'definitions', source: 'use context starter2024\ninclude image' },
        {
          id: 's1',
          kind: 'section',
          source: [
            'fun score-badge(n :: Number):',
            '  if n >= 0:',
            '    circle(10, "solid", "red")',
            '  else:',
            '    "negative-not-an-image"',
            '  end',
            'end',
          ].join('\n'),
        },
        { id: 's2', kind: 'section', source: 'image-width(score-badge(10))' },
        {
          id: 's3',
          kind: 'section',
          source: 'fun pick-col(b :: Boolean): if b: color-named("red") else: "blue" end end',
        },
        { id: 's4', kind: 'interaction', source: ':: if true: color-named("red") else: "blue" end' },
        { id: 's5', kind: 'section', source: 'type NumOrStr = Union<Number, String>' },
        { id: 's6', kind: 'interaction', source: ':: [list: 1, "two"]' },
      ],
      0
    );
    assert.equal(recRes[1].tag, 'run-success');
    assert.ok(recRes[1].templateRecovery);
    assert.equal(recRes[1].definedFunctions[0].typeText, '(Number -> Image)');
    assert.equal(recRes[2].tag, 'run-success');
    assert.equal(Number(recRes[2].rawValue), 20);
    assert.equal(recRes[3].tag, 'run-success');
    assert.equal(recRes[3].templateRecovery, undefined);
    assert.equal(recRes[3].definedFunctions[0].typeText, '(Boolean -> ImageColor)');
    assert.equal(recRes[4].tag, 'type-query');
    assert.equal(recRes[4].formatted, 'ImageColor');
    assert.equal(recRes[5].tag, 'run-success');
    assert.equal(recRes[5].definedTypes[0].defText, 'type NumOrStr = Union<Number, String>');
    assert.equal(recRes[6].tag, 'type-query');
    assert.equal(recRes[6].formatted, 'List<NumOrStr>');

    const noAliasList = await strictRunner.rerunInteractions(
      [
        { id: 'hdr', kind: 'definitions', source: 'use context starter2024\ninclude image' },
        { id: 's1', kind: 'section', source: '[list: 1, "two"]' },
      ],
      0
    );
    assert.equal(noAliasList[1].tag, 'compile-error');

    const hitRun = await recRunner.rerunInteractions(
      [
        { id: 'hdr', kind: 'definitions', source: 'use context starter2024\ninclude image' },
        {
          id: 's1',
          kind: 'section',
          uri: 'section-1',
          source: [
            'fun score-badge(n :: Number) -> Image:',
            '  if n >= 0:',
            '    circle(10, "solid", "red")',
            '  else:',
            '    "negative-score-not-an-image"',
            '  end',
            'end',
          ].join('\n'),
        },
        {
          id: 's2',
          kind: 'section',
          uri: 'section-2',
          source: 'fun draw-it(s :: Number) -> Image:\n  score-badge(s)\nend\ndraw-it(-10)',
        },
      ],
      0
    );
    assert.equal(hitRun[1].tag, 'run-success');
    assert.equal(hitRun[2].tag, 'run-error');
    assert.equal(hitRun[2].error.loc, 'section-1:5:4-5:33');
    assert.ok(Array.isArray(hitRun[2].error.pyretStack));
    assert.equal(hitRun[2].error.pyretStack[0], 'section-1:5:4-5:33');
    assert.ok(hitRun[2].error.pyretStack.some((f) => f.startsWith('section-2:')));
    assert.ok(!hitRun[2].error.pyretStack.some((f) => f.includes('error.arr')));
    passed++;
  }

  {
    const expectNonRecoverableCompileErr = (src, opts) => {
      let caught = null;
      try {
        SP.compileStatic(src, { uri: 'probe-check.arr', ...(opts || {}) });
      } catch (e) {
        caught = e;
      }
      assert.ok(caught instanceof SP.StaticCompileError);
      assert.equal(caught instanceof SP.StaticTypeError, false);
      assert.equal(SP.isRecoverableStaticTypeError(caught, 'probe-check.arr'), false);
    };

    expectNonRecoverableCompileErr('use context starter2024\nimport file("no-such-file.arr") as M\n1');
    expectNonRecoverableCompileErr(
      'use context starter2024\nimport file("cyc-a.arr") as A\n1',
      {
        modules: {
          'cyc-a.arr': 'use context starter2024\nimport file("cyc-b.arr") as B\nprovide *',
          'cyc-b.arr': 'use context starter2024\nimport file("cyc-a.arr") as A\nprovide *',
        },
      }
    );
    expectNonRecoverableCompileErr('use context starter2024\nfun dup-param(x, x): x end\n1');
    expectNonRecoverableCompileErr('use context starter2024\nx :: BogusType = 5\nx');
    expectNonRecoverableCompileErr('use context starter2024\nxs :: List<Number, String> = empty\nxs');
    expectNonRecoverableCompileErr('use context starter2024\na = 1\na = 2\na');

    let caughtTypeErr = null;
    try {
      SP.compileStatic('use context starter2024\n1 + "bad"', { uri: 'probe-check.arr' });
    } catch (e) {
      caughtTypeErr = e;
    }
    assert.ok(caughtTypeErr instanceof SP.StaticCompileError);
    assert.ok(caughtTypeErr instanceof SP.StaticTypeError);
    assert.equal(SP.isRecoverableStaticTypeError(caughtTypeErr, 'probe-check.arr'), true);

    const recRunner = SP.createStaticReparteeRunner({ recoverWithTemplates: true });
    const badAnnRes = await recRunner.rerunInteractions(
      [
        { id: 'hdr', kind: 'definitions', source: 'use context starter2024' },
        { id: 's1', kind: 'section', source: 'fun bad-sig(x :: NoSuchType): x end' },
        { id: 's2', kind: 'section', source: '10' },
      ],
      0
    );
    assert.equal(badAnnRes[1].tag, 'compile-error');
    assert.equal(badAnnRes[2].tag, 'not-reached');
    passed++;
  }

  console.log(`repartee-test: ${passed}/14 passed`);
}

run().catch((err) => {
  console.error(err);
  process.exit(1);
});
