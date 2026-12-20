const { SP } = require('../harness');

const accepts = [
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
    { compile: { checkMode: true } },
  ],
  [
    'run-task-catches-user-and-div-errors',
    [
      'include either',
      'block:',
      '  r1 = run-task(lam(): 100 + 23 end)',
      '  r2 = run-task(lam(): raise("boom-payload") end)',
      '  r3 = run-task(lam(): 1 / 0 end)',
      '  {is-left(r1); is-right(r2); is-right(r3)}',
      'end',
    ].join('\n'),
    { compile: { checkMode: true } },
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
    { compile: { checkMode: true } },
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
    { compile: { checkMode: true } },
  ],
  [
    'because-clause-single-eval-and-top-var-deferral',
    [
      'var log :: Number = 0',
      'fun step(tag :: Number, v :: Number) -> Number block:',
      '  log := (log * 10) + tag',
      '  v',
      'end',
      'fun mk-eq() -> (Number, Number -> Boolean) block:',
      '  log := (log * 10) + 1',
      '  lam(a :: Number, b :: Number) -> Boolean: a == b end',
      'end',
      'fun mk-pos() -> (Number -> Boolean) block:',
      '  log := (log * 10) + 6',
      '  lam(a :: Number) -> Boolean: a > 0 end',
      'end',
      'check "because single evaluation":',
      '  log is 9',
      '  log := 0',
      '  step(2, 10) is%(mk-eq()) step(3, 10) because step(4, 10)',
      '  log is 1234',
      '  log := 0',
      '  step(5, 7) satisfies mk-pos() because step(7, 3)',
      '  log is 567',
      'end',
      'log := 9',
      'log',
    ].join('\n'),
    { value: true, compile: { checkMode: true } },
  ],
];

const rejects = [

];

function forgedPhase5() {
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

function forged() {
  return [...forgedPhase5()];
}

module.exports = { accepts, rejects, forged };
