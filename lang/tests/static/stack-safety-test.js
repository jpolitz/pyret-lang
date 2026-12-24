'use strict';

const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const path = require('node:path');

const STACK_KB = 600;

if (process.env.STATIC_STACK_CHILD !== '1') {
  const res = spawnSync(process.execPath, ['--stack-size=' + STACK_KB, __filename], {
    cwd: path.join(__dirname, '..', '..'),
    encoding: 'utf8',
    timeout: 120000,
    env: { ...process.env, STATIC_STACK_CHILD: '1' },
  });
  if (res.stdout) process.stdout.write(res.stdout);
  if (res.stderr) process.stderr.write(res.stderr);
  assert.equal(res.status, 0, `Static stack-safety child exited with ${res.status}`);
  process.exit(0);
}

const SP = require('../../build/ts-compiler/static/index.js');

const line = (n, fn) => Array.from({ length: n }, (_, i) => fn(i + 1)).join('\n');
const cols = (n) => Array.from({ length: n }, (_, i) => `c${i}`);

async function runChildSuite() {
  const cs900 = cols(900);
  const csv900Text = `${cs900.join(',')}\n${cs900.map((_, i) => String((i % 7) + 1)).join(',')}`;

  const pyret = await SP.createPyret({
    resources: {
      'wide900.csv': csv900Text,
    },
  });

  const cases = [
    {
      name: 'load-table-900-cols',
      backends: ['js'],
      expectedFloat: 1,
      source: [
        'use static context dcic2024',
        'include data-source',
        'include csv',
        `t = load-table: ${cs900.join(', ')}`,
        `  source: csv-table-str(${JSON.stringify(csv900Text)}, default-options)`,
        cs900.slice(0, 24).map((c) => `  sanitize ${c} using num-sanitizer`).join('\n'),
        'end',
        't.length()',
      ].join('\n'),
    },
    {
      name: 'load-table-900-all-sanitized',
      backends: ['js'],
      expectedFloat: 1,
      source: [
        'use static context dcic2024',
        'include data-source',
        'include csv',
        `t = load-table: ${cs900.join(', ')}`,
        `  source: csv-table-str(${JSON.stringify(csv900Text)}, default-options)`,
        cs900.map((c) => `  sanitize ${c} using num-sanitizer`).join('\n'),
        'end',
        't.length()',
      ].join('\n'),
    },
    {
      name: 'resource-csv-900-cols',
      backends: ['js'],
      expectedFloat: 1,
      source: [
        'use static context dcic2024',
        'resource csv-file(".", "wide900.csv") as Wide',
        'Wide.length()',
      ].join('\n'),
    },
    {
      name: 'table-lit-900-cols',
      backends: ['js'],
      expectedFloat: 1,
      source: [
        'use static context dcic2024',
        `t = table: ${cs900.join(', ')}`,
        `  row: ${cs900.map((_, i) => i).join(', ')}`,
        'end',
        't.length()',
      ].join('\n'),
    },
    {
      name: 'table-from-columns-400-cols',
      backends: ['js'],
      expectedFloat: 1,
      source: [
        'use static context dcic2024',
        `t = [table-from-columns: ${cols(400).map((c, i) => `{${JSON.stringify(c)}; [list: ${i}]}`).join(', ')}]`,
        't.length()',
      ].join('\n'),
    },
    {
      name: 'top-stmts-4000',
      backends: ['js'],
      expectedFloat: 4001,
      source: 'use static context starter2024\n' + line(4000, (i) => `x${i} = ${i}`) + '\nx1 + x4000',
    },
    {
      name: 'local-block-stmts-2000',
      backends: ['js', 'vm'],
      expectedFloat: 2001,
      source:
        'use static context starter2024\nfun big():\n  block:\n' +
        line(2000, (i) => `    x${i} = ${i}`) +
        '\n    x1 + x2000\n  end\nend\nbig()',
    },
    {
      name: 'alternating-val-decls-2000',
      backends: ['js'],
      expectedFloat: 2000,
      source:
        'use static context starter2024\n' +
        line(2000, (i) => `y${i} = ${i}\n_ = num-tostring(y${i})`) +
        '\ny2000',
    },
    {
      name: 'ask-arms-1500',
      backends: ['js', 'vm'],
      expectedFloat: 1500,
      source:
        'use static context starter2024\nfun pick-arm(x :: Number) -> Number:\n  ask:\n' +
        line(1500, (i) => `    | x == ${i} then: ${i}`) +
        '\n    | otherwise: 0\n  end\nend\npick-arm(1500)',
    },
    {
      name: 'funs-1500',
      backends: ['js'],
      expectedFloat: 1500,
      source: 'use static context starter2024\n' + line(1500, (i) => `fun h${i}(): ${i} end`) + '\nh1500()',
    },
    {
      name: 'list-lit-4000',
      backends: ['js'],
      expectedFloat: 4000,
      source:
        'use static context starter2024\nl = [list: ' +
        Array.from({ length: 4000 }, (_, i) => i % 10).join(', ') +
        ']\nl.length()',
    },
    {
      name: 'binop-arith-1000',
      backends: ['js', 'vm'],
      expectedFloat: 1000,
      source: 'use static context starter2024\nn = ' + new Array(1000).fill('1').join(' + ') + '\nn',
    },
    {
      name: 'binop-and-1000',
      backends: ['js', 'vm'],
      expectedBool: true,
      source: 'use static context starter2024\nb = ' + new Array(1000).fill('true').join(' and ') + '\nb',
    },
  ];

  let count = 0;
  for (const c of cases) {
    for (const backend of c.backends) {
      pyret.reset();
      const res = await pyret.run(c.source, { backend });
      assert.equal(res.ok, true, `[${c.name}/${backend}] failed: ${res.errorMessage}`);
      if (c.expectedFloat !== undefined) {
        assert.equal(pyret.ffi.toFloat(res.answer), c.expectedFloat, `[${c.name}/${backend}] wrong numeric answer`);
      }
      if (c.expectedBool !== undefined) {
        assert.equal(res.answer, c.expectedBool, `[${c.name}/${backend}] wrong boolean answer`);
      }
      count++;
    }
  }

  console.log(`STATIC_STACK_SAFETY_OK: ${count}/${count} passed at ${STACK_KB}KB`);
}

runChildSuite().catch((err) => {
  console.error(err);
  process.exit(1);
});
