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
  ['scope-fun-group-spans-rec', L('fun g(): h() end', 'rec x = 1', 'fun h(): 42 end', expect('g() == 42')), { value: true }],
  ['scope-local-fun-group-spans-check', inFun('fun g(): h() end', 'check: 1 is 1 end', 'fun h(): 42 end', expect('g() == 42')), { value: true }],
  ['scope-rec-transitive-forward-fun-uninit', L('fun g(): h() end', 'rec x = g()', 'fun h(): 42 end', 'x'), { dynErr: 'uninitialized' }],
  ['scope-hoisted-fun-reads-rec-and-calls-fun', L('fun f(): g() + r end', 'rec r = 1', 'rec s = lam(): g() end', 'fun g(): 10 end', 'fun h(): f() end', expect('(h() + s()) == 21')), { value: true }],
  ['scope-local-hoisted-fun-with-check', inFun('rec a = 5', 'fun k(): a + j() end', 'rec b = lam(): k() end', 'check: k() is 8 end', 'fun j(): 3 end', expect('b() == 8')), { value: true }],
  ['scope-top-tail-after-data-is-nothing', L('7', 'data D: d end'), { valueKind: 'nothing' }],
  ['scope-local-check-runs-after-block-tail', L('var trail = ""', 'fun test() block:', '  check: trail := string-append(trail, "b") end', '  trail := string-append(trail, "!")', '  0', 'end', 'trail := "a"', 'test()', expect('trail == "a!b"')), { value: true }],
];

const rejects = [
  ['scope-duplicate-contract-in-group', L('a :: ( -> Number)', 'fun a(): 1 end', 'a :: ( -> String)', 'rec shadow a = lam(): "hi" end', 'a()'), /Contracts for functions can only be defined once/],
  ['scope-duplicate-type-alias', L('type T = Number', 'type T = String', '1'), /shadows a previous declaration of `T`/],
  ['scope-check-before-let-is-unbound', L('examples: f() is 7 end', 'x = 7', 'fun f(): x end'), /Unbound identifier 'f'/],
  ['scope-where-before-let-is-unbound', L('fun f(): y where: f() is 3 end', 'y = 3', 'f()'), /Unbound identifier 'y'/],
  ['scope-local-check-before-let-is-unbound', inFun('check: z is 4 end', 'z = 4', 'z'), /Unbound identifier 'z'/],
];

module.exports = { accepts, rejects, forged: () => [], forgedWire: [] };
