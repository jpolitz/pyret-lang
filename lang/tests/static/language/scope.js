const L = (...lines) => lines.join('\n');
const inFun = (...lines) => L('fun test() block:', ...lines.map((x) => `  ${x}`), 'end', 'test()');
const expect = (cond) => `if ${cond}: true else: raise("mismatch") end`;

const accepts = [
  ['scope-top-fun-then-rec-shadow', L('fun a(): 1 end', 'rec shadow a = lam(): 2 end', expect('a() == 2')), { value: true }],
  ['scope-local-fun-then-rec-shadow', inFun('fun a(): 1 end', 'rec shadow a = lam(): 2 end', expect('a() == 2')), { value: true }],
  ['scope-earlier-fun-sees-rec-shadow', L('fun f(): a() end', 'fun a(): 1 end', 'rec shadow a = lam(): 2 end', expect('f() == 2')), { value: true }],
  ['scope-local-earlier-fun-sees-rec-shadow', inFun('fun f(): a() end', 'fun a(): 1 end', 'rec shadow a = lam(): 2 end', expect('f() == 2')), { value: true }],
  ['scope-data-ctor-shadowed-by-rec', L('data A: | a end', 'rec shadow a = 2', expect('not(is-A(a))')), { value: true }],
  ['scope-data-ctor-shadowed-by-rec-self-read', L('data A: | a end', 'rec shadow a = a', 'is-A(a)'), { dynErr: 'uninitialized' }],
  ['scope-data-pred-shadowed-by-rec', L('data A: | a end', 'rec shadow is-A = lam(_): false end', expect('not(is-A(a))')), { value: true }],
  ['scope-rec-then-rec-shadow', L('rec a = 1', 'rec shadow a = 2', expect('a == 2')), { value: true }],
  ['scope-rec-then-rec-shadow-self-read', L('rec a = 1', 'rec shadow a = a', 'a'), { dynErr: 'uninitialized' }],
  ['scope-local-rec-then-rec-shadow-self-read', inFun('rec a = 1', 'rec shadow a = a', 'a'), { dynErr: 'uninitialized' }],
  ['scope-rec-fun-rec-shadow', L('rec a = 1', 'fun f(): a end', 'rec shadow a = "two"', expect('f() == "two"')), { value: true }],
  ['scope-local-rec-fun-rec-shadow', inFun('rec a = 1', 'fun f(): a end', 'rec shadow a = "two"', expect('f() == "two"')), { value: true }],
  ['scope-provide-all-exports-final-shadow', L('provide *', 'fun a(): 1 end', 'rec shadow a = lam(): 2 end', expect('a() == 2')), { value: true }],
  ['scope-shadow-before-check-runs-in-final-env', L('x = 1', 'check: x is 2 end', 'shadow x = 2', expect('x == 2')), { value: true }],
  ['scope-param-shadow-and-table-column-shadow', inFun('a = 999', 't = table: a', '  row: 1', '  row: 20', 'end', 'u = sieve t using shadow a: a > 10 end', 'fun g(shadow a): a + 1 end', expect('{u.length(); g(1); a} == {1; 2; 999}')), { value: true }],
];

const rejects = [
  ['scope-duplicate-contract-in-group', L('a :: ( -> Number)', 'fun a(): 1 end', 'a :: ( -> String)', 'rec shadow a = lam(): "hi" end', 'a()'), /Contracts for functions can only be defined once/],
  ['scope-duplicate-type-alias', L('type T = Number', 'type T = String', '1'), /shadows a previous declaration of `T`/],
  ['scope-check-before-let-is-unbound', L('examples: f() is 7 end', 'x = 7', 'fun f(): x end'), /Unbound identifier 'f'/],
];

module.exports = { accepts, rejects, forged: () => [], forgedWire: [] };
