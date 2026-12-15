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

  console.log(`repartee-test: ${passed}/8 passed`);
}

run().catch((err) => {
  console.error(err);
  process.exit(1);
});
