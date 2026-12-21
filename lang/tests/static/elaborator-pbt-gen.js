'use strict';

function makeRng(seed) {
  let s = seed >>> 0;
  return {
    nextU32() {
      s = (Math.imul(s, 1664525) + 1013904223) >>> 0;
      return s;
    },
    int(lo, hi) {
      return lo + (this.nextU32() % (hi - lo + 1));
    },
    pick(arr) {
      return arr[this.nextU32() % arr.length];
    },
    bool(probTrue = 0.5) {
      return (this.nextU32() / 0x100000000) < probTrue;
    },
  };
}

function genNumAtom(rng, env) {
  const numVars = env.vars.filter((v) => v.ty === 'Num');
  if (numVars.length > 0 && rng.bool(0.55)) {
    return rng.pick(numVars).name;
  }
  const n = rng.int(-9, 25);
  return rng.bool(0.45) ? `bump_num(${n})` : String(n);
}

function genStrAtom(rng, env) {
  const strVars = env.vars.filter((v) => v.ty === 'Str');
  if (strVars.length > 0 && rng.bool(0.45)) {
    return rng.pick(strVars).name;
  }
  const lit = JSON.stringify(rng.pick(['u', 'v', 'w', 'x', 'y', 'z']));
  return rng.bool(0.5) ? `bump_str(${lit})` : lit;
}

function genBoolAtom(rng, env) {
  const boolVars = env.vars.filter((v) => v.ty === 'Bool');
  if (boolVars.length > 0 && rng.bool(0.45)) {
    return rng.pick(boolVars).name;
  }
  const b = rng.bool(0.5) ? 'true' : 'false';
  return rng.bool(0.45) ? `bump_bool(${b})` : b;
}

function genColKeyExpr(rng, colName, allowDynamic, env) {
  const lit = JSON.stringify(colName);
  if (!allowDynamic || rng.bool(0.5)) {
    return { code: lit, isStatic: true };
  }
  if (rng.bool(0.4)) {
    const tmp = `__ck_${env ? env.gensym() : rng.int(1, 999999)}`;
    return { code: `(block:\n  _ = bump_num(1)\n  ${tmp} :: ${lit} = ${lit}\n  ${tmp}\nend)`, isStatic: true };
  }
  return { code: `bump_str(${lit})`, isStatic: false };
}

function genBoolExpr(rng, depth, env) {
  if (depth <= 0 || rng.bool(0.35)) {
    return genBoolAtom(rng, env);
  }
  switch (rng.int(0, 7)) {
    case 0:
      return `(${genNumExpr(rng, depth - 1, env)} ${rng.pick(['<', '<=', '>', '>=', '==', '<>', '=~', '<=>'])} ${genNumExpr(rng, depth - 1, env)})`;
    case 1:
      return `(${genBoolExpr(rng, depth - 1, env)} and ${genBoolExpr(rng, depth - 1, env)})`;
    case 2:
      return `(${genBoolExpr(rng, depth - 1, env)} or ${genBoolExpr(rng, depth - 1, env)})`;
    case 3:
      return `not(${genBoolExpr(rng, depth - 1, env)})`;
    case 4:
      return `(${genStrExpr(rng, depth - 1, env)} ${rng.pick(['==', '<>', '=~', '<=>'])} ${genStrExpr(rng, depth - 1, env)})`;
    case 5:
      return `(m_cell(${genNumExpr(rng, depth - 1, env)}) ${rng.pick(['==', '<>', '=~', '<=>'])} m_cell(${genNumExpr(rng, depth - 1, env)}))`;
    case 6:
      return `([array: ${genNumExpr(rng, depth - 1, env)}] ${rng.pick(['==', '<>', '=~', '<=>'])} [array: ${genNumExpr(rng, depth - 1, env)}])`;
    default:
      return `(if ${genBoolExpr(rng, depth - 1, env)}: ${genBoolExpr(rng, depth - 1, env)} else: ${genBoolExpr(rng, depth - 1, env)} end)`;
  }
}

function genStrExpr(rng, depth, env) {
  if (depth <= 0 || rng.bool(0.45)) {
    return genStrAtom(rng, env);
  }
  switch (rng.int(0, 3)) {
    case 0:
      return `string-append(${genStrExpr(rng, depth - 1, env)}, ${genStrExpr(rng, depth - 1, env)})`;
    case 1:
      return `(if ${genBoolExpr(rng, depth - 1, env)}: ${genStrExpr(rng, depth - 1, env)} else: ${genStrExpr(rng, depth - 1, env)} end)`;
    case 2:
      return `num-to-string(${genNumExpr(rng, depth - 1, env)})`;
    default:
      return `({ s: ${genStrExpr(rng, depth - 1, env)}, n: ${genNumExpr(rng, depth - 1, env)} }).s`;
  }
}

function genTableToNumExpr(rng, depth, env) {
  const n1 = genNumExpr(rng, depth - 1, env);
  const n2 = genNumExpr(rng, depth - 1, env);
  const s1 = genStrExpr(rng, depth - 1, env);
  const s2 = genStrExpr(rng, depth - 1, env);
  const b1 = genBoolExpr(rng, depth - 1, env);
  const tblExpr = rng.bool(0.5)
    ? 'base_tbl'
    : `(table: a :: Number, b :: String\n  row: ${n1}, ${s1}\n  row: ${n2}, ${s2}\nend)`;

  switch (rng.int(0, 23)) {
    case 0: {
      const ck = genColKeyExpr(rng, 'c', true, env);
      return `(${tblExpr}).add-column(${ck.code}, [list: ${genNumExpr(rng, depth - 1, env)}, ${genNumExpr(rng, depth - 1, env)}]).length()`;
    }
    case 1: {
      const ck = genColKeyExpr(rng, 'c', true, env);
      return `(${tblExpr}).build-column(${ck.code}, lam(r): r["a"] + 1 end).length()`;
    }
    case 2: {
      const cols = rng.bool(0.5) ? '[list: "a"]' : '[list: "b", "a"]';
      return `(${tblExpr}).select-columns(${cols}).length()`;
    }
    case 3: {
      return `(${tblExpr}).select-columns(if ${b1}: [list: "a"] else: [list: "b"] end).length()`;
    }
    case 4: {
      return `(${tblExpr}).transform-column("a", lam(v): v + 2 end).row-n(0)["a"]`;
    }
    case 5: {
      const newCk = genColKeyExpr(rng, 'z', false, env);
      return `(${tblExpr}).rename-column("a", ${newCk.code}).row-n(0)["z"]`;
    }
    case 6: {
      return `(${tblExpr}).drop("b").row-n(0)["a"]`;
    }
    case 7: {
      return `(${tblExpr}).filter(lam(r): r["a"] >= -100 end).length()`;
    }
    case 8: {
      return `(${tblExpr}).filter-by("a", lam(v): v >= -100 end).length()`;
    }
    case 9: {
      return `(${tblExpr}).order-by("a", ${b1}).row-n(0)["a"]`;
    }
    case 10: {
      const dirMeth = rng.bool(0.5) ? 'increasing-by' : 'decreasing-by';
      return `(${tblExpr}).${dirMeth}("a").row-n(0)["a"]`;
    }
    case 11: {
      const arity = rng.int(0, 2);
      if (arity === 0) return `(${tblExpr}).order-by-columns([list: ]).length()`;
      if (arity === 1) return `(${tblExpr}).order-by-columns([list: {"a"; ${b1}}]).row-n(0)["a"]`;
      return `(${tblExpr}).order-by-columns([list: {"a"; ${b1}}, {"b"; ${genBoolExpr(rng, depth - 1, env)}}]).row-n(0)["a"]`;
    }
    case 12: {
      return `(${tblExpr}).reduce("a", get_sum_reducer())`;
    }
    case 13: {
      return `(${tblExpr}).stack(base_tbl2).add-row((${tblExpr}).row(${genNumExpr(rng, depth - 1, env)}, ${genStrExpr(rng, depth - 1, env)})).length()`;
    }
    case 14: {
      return `(${tblExpr}).adjoin(extra_tbl).row-n(0)["d"]`;
    }
    case 15: {
      return `((${tblExpr}).column("a").length() + (${tblExpr}).column-n(0).length() + (${tblExpr}).column-names().length() + (${tblExpr}).all-rows().length() + (${tblExpr}).all-columns().length() + (${tblExpr}).empty().length())`;
    }
    case 16: {
      const curriedChoice = rng.int(0, 4);
      if (curriedChoice === 0) return `((${tblExpr}).length)()`;
      if (curriedChoice === 1) return `((${tblExpr}).select-columns)([list: "a"]).length()`;
      if (curriedChoice === 2) return `((${tblExpr}).add-column)(${genColKeyExpr(rng, 'c', true, env).code}, [list: 1, 2]).length()`;
      if (curriedChoice === 3) return `(((${tblExpr}).row-n(0)).get-value)("a")`;
      return `(((${tblExpr}).row-n(0)).get-column-names)().length()`;
    }
    case 17: {
      return `(select a from ${tblExpr} end).row-n(0)["a"]`;
    }
    case 18: {
      return `(sieve ${tblExpr} using a, b: (a > -100) and (string-length(b) >= 0) end).length()`;
    }
    case 19: {
      return `(extend ${tblExpr} using a: c :: Number: a + ${genNumExpr(rng, depth - 1, env)}, tot: get_sum_reducer() of a end).row-n(0)["tot"]`;
    }
    case 20: {
      return `((order ${tblExpr}: a ascending, b descending end).row-n(0)["a"] + (extract a from ${tblExpr} end).length())`;
    }
    case 21: {
      const ck = genColKeyExpr(rng, 'k', true, env);
      return `TS.table-from-column(${ck.code}, [list: ${n1}, ${n2}]).length()`;
    }
    case 22: {
      const c1 = genColKeyExpr(rng, 'a', false, env);
      const c2 = genColKeyExpr(rng, 'b', false, env);
      return `[TS.table-from-columns: {${c1.code}; [list: ${n1}, ${n2}]}, {${c2.code}; [list: ${s1}, ${s2}]}].row-n(0)["a"]`;
    }
    default: {
      return `[TS.table-from-rows: [TS.raw-row: {"a"; ${n1}}, {"b"; ${s1}}], [(${tblExpr}).new-row: ${n2}, ${s2}]].row-n(0)["a"]`;
    }
  }
}

function genSlushTableToNumExpr(rng, depth, env) {
  const n1 = genNumExpr(rng, depth - 1, env);
  const n2 = genNumExpr(rng, depth - 1, env);
  const slushExpr = `(num_tbl.add-column(bump_str("c"), [list: ${n1}, ${n2}]))`;
  const dynKey = `bump_str("a")`;
  switch (rng.int(0, 7)) {
    case 0:
      return `${slushExpr}.column(${dynKey}).length()`;
    case 1:
      return `${slushExpr}.drop(${dynKey}).length()`;
    case 2:
      return `${slushExpr}.rename-column(${dynKey}, bump_str("z")).length()`;
    case 3:
      return `${slushExpr}.transform-column(${dynKey}, lam(v): v + 1 end).length()`;
    case 4:
      return `${slushExpr}.filter-by(${dynKey}, lam(v): v > -100 end).length()`;
    case 5:
      return `${slushExpr}.order-by(${dynKey}, ${genBoolExpr(rng, depth - 1, env)}).length()`;
    case 6:
      return `${slushExpr}.reduce(${dynKey}, get_sum_reducer())`;
    default:
      return `${slushExpr}.row-n(0)[${dynKey}]`;
  }
}

function genConstructToNumExpr(rng, depth, env) {
  const arity = rng.pick([0, 1, 2, 4, 6]);
  const nums = Array.from({ length: Math.max(arity, 2) }, () => genNumExpr(rng, depth - 1, env));
  switch (rng.int(0, env.dynamicCompat ? 5 : 7)) {
    case 0:
      return `[list: ${nums.slice(0, arity).join(', ')}].length()`;
    case 1:
      return `[array: ${nums.slice(0, arity).join(', ')}].length()`;
    case 2:
      return `raw-array-length([raw-array: ${nums.slice(0, arity).join(', ')}])`;
    case 3:
      return `[S.set: ${nums.slice(0, arity).join(', ')}].size()`;
    case 4: {
      const kvCount = rng.pick([0, 1, 2, 3]);
      const pairs = [];
      for (let i = 0; i < kvCount; i++) {
        pairs.push(`${JSON.stringify('k' + i)}, ${nums[i % nums.length]}`);
      }
      const dictCtor = rng.bool(0.5) ? 'SD.string-dict' : 'SD.mutable-string-dict';
      const countMeth = dictCtor === 'SD.string-dict' ? 'count' : 'count-now';
      return `[${dictCtor}: ${pairs.join(', ')}].${countMeth}()`;
    }
    case 5: {
      const ctorExpr = rng.bool(0.6) ? 'get_num_ctor()' : 'my_num_ctor';
      return `[${ctorExpr}: ${nums.slice(0, arity).join(', ')}]`;
    }
    case 6: {
      const strArgs = [
        `out_box(${nums[0]})`,
        genNumExpr(rng, depth - 1, env),
        genStrExpr(rng, depth - 1, env),
      ].slice(0, Math.max(2, Math.min(3, arity || 2)));
      return `string-length([string: ${strArgs.join(', ')}])`;
    }
    default: {
      const kvCount = rng.pick([0, 1, 2, 3]);
      const pairs = [];
      for (let i = 0; i < kvCount; i++) {
        pairs.push(`${genStrExpr(rng, depth - 1, env)}, ${nums[i % nums.length]}`);
      }
      const ctorExpr = rng.bool(0.6) ? 'get_kv_ctor()' : 'my_kv_ctor';
      return `[${ctorExpr}: ${pairs.join(', ')}]`;
    }
  }
}

function genNumExpr(rng, depth, env) {
  if (depth <= 0 || rng.bool(0.28)) {
    return genNumAtom(rng, env);
  }
  switch (rng.int(0, env.dynamicCompat ? 14 : 16)) {
    case 0:
      return `(${genNumExpr(rng, depth - 1, env)} ${rng.pick(['+', '-', '*'])} ${genNumExpr(rng, depth - 1, env)})`;
    case 1:
      return `(if ${genBoolExpr(rng, depth - 1, env)}: ${genNumExpr(rng, depth - 1, env)} else: ${genNumExpr(rng, depth - 1, env)} end)`;
    case 2:
      return `(ask:\n  | ${genBoolExpr(rng, depth - 1, env)} then: ${genNumExpr(rng, depth - 1, env)}\n  | ${genBoolExpr(rng, depth - 1, env)} then: ${genNumExpr(rng, depth - 1, env)}\n  | otherwise: ${genNumExpr(rng, depth - 1, env)}\nend)`;
    case 3: {
      const id = env.gensym();
      const v1 = `x_${id}`;
      const v2 = `y_${id}`;
      const e1 = genNumExpr(rng, depth - 1, env);
      const e2 = genNumExpr(rng, depth - 1, env);
      const body = genNumExpr(rng, depth - 1, {
        ...env,
        vars: [
          { name: v1, ty: 'Num' },
          { name: v2, ty: 'Num' },
          ...env.vars,
        ],
      });
      return `(block:\n  { ${v1}; ${v2} } = { ${e1}; ${e2} }\n  when ${genBoolExpr(rng, depth - 1, env)}:\n    g_fx := g_fx + 1\n  end\n  ((${body} + ${v1}) - ${v2})\nend)`;
    }
    case 4:
      return `(${genNumExpr(rng, depth - 1, env)} ^ get_adder(${genNumExpr(rng, depth - 1, env)}))`;
    case 5: {
      const id = env.gensym();
      const lv = `it_${id}`;
      if (rng.bool(0.5)) {
        return `(for map(${lv} from [list: ${genNumExpr(rng, depth - 1, env)}, ${genNumExpr(rng, depth - 1, env)}]): ${lv} + 1 end).length()`;
      }
      const acc = `ac_${id}`;
      return `(for fold(${acc} from ${genNumExpr(rng, depth - 1, env)}, ${lv} from [list: ${genNumExpr(rng, depth - 1, env)}, ${genNumExpr(rng, depth - 1, env)}]): ${acc} + ${lv} end)`;
    }
    case 6: {
      const a = genNumExpr(rng, depth - 1, env);
      const b = genNumExpr(rng, depth - 1, env);
      return `(({ x: ${a}, s: ${genStrExpr(rng, depth - 1, env)}, method add(self, d :: Number) -> Number: self.x + d end }).{ x: ${b} }).add(${genNumExpr(rng, depth - 1, env)})`;
    }
    case 7: {
      const a = genNumExpr(rng, depth - 1, env);
      const b = genNumExpr(rng, depth - 1, env);
      return `{ ${a}; ${b} }.{${rng.int(0, 1)}}`;
    }
    case 8: {
      const id = env.gensym();
      const mc = `mc_${id}`;
      const init = genNumExpr(rng, depth - 1, env);
      const upd = genNumExpr(rng, depth - 1, env);
      return `(block:\n  ${mc} = m_cell(${init})\n  _ = ${mc}!{ v: ${upd} }\n  ${mc}!v\nend)`;
    }
    case 9: {
      const id = env.gensym();
      const va = `va_${id}`;
      const vb = `vb_${id}`;
      const boxChoice = rng.int(0, 2);
      const scrut =
        boxChoice === 0
          ? 'p_empty'
          : boxChoice === 1
            ? `p_one(${genNumExpr(rng, depth - 1, env)})`
            : `p_pair(${genNumExpr(rng, depth - 1, env)}, ${genNumExpr(rng, depth - 1, env)})`;
      if (rng.bool(0.35)) {
        return `((${scrut}).tag-num)()`;
      }
      return `(cases (PBox<Number>) ${scrut}:\n  | p_one(${va}) => ${va} + 1\n  | p_pair(${va}, ${vb}) => ${va} + ${vb}\n  | else => ${genNumExpr(rng, depth - 1, env)}\nend)`;
    }
    case 10:
      return genTableToNumExpr(rng, depth, env);
    case 11:
      return genTableToNumExpr(rng, depth, env);
    case 12:
      return genSlushTableToNumExpr(rng, depth, env);
    case 13:
      return genConstructToNumExpr(rng, depth, env);
    case 15: {
      const nA = genNumExpr(rng, depth - 1, env);
      const nB = genNumExpr(rng, depth - 1, env);
      const hExpr = rng.bool(0.65)
        ? `get_catch_handler(${nB})`
        : `lam(_t :: String, _m :: Any) -> Number: ${nB} end`;
      if (rng.bool(0.5)) {
        const tExpr = rng.bool(0.5)
          ? `get_ok_thunk(${nA})`
          : `lam() -> Number: ${nA} end`;
        return `prim-try-catch(${tExpr}, ${hExpr})`;
      }
      return `prim-try-catch(lam() -> Number block:\n  _ = ${nA}\n  raise("pbt-caught")\nend, ${hExpr})`;
    }
    case 16: {
      const nA = genNumExpr(rng, depth - 1, env);
      const nB = genNumExpr(rng, depth - 1, env);
      const choice = rng.int(0, 3);
      if (choice === 0) {
        return `(if less(${nA}, ${nB}): 1 else: 0 end)`;
      }
      if (choice === 1) {
        return `(if within(0.5)(${nA}, ${nB}): 1 else: 0 end)`;
      }
      if (choice === 2) {
        return `raw-array-get(raw-array-of(${nA}, 2), 1) + (${nB} - ${nB})`;
      }
      return `string-length([string: out_box(${nA}), ${nB}])`;
    }
    default: {
      const id = env.gensym();
      const mv = `mv_${id}`;
      return `(block:\n  var ${mv} :: Number = ${genNumExpr(rng, depth - 1, env)}\n  ${mv} := ${mv} + ${genNumExpr(rng, depth - 1, env)}\n  ${mv}\nend)`;
    }
  }
}

function generateCheckBlock(rng, env) {
  const lines = ['check:'];
  const nTests = rng.int(2, 4);
  for (let i = 0; i < nTests; i++) {
    const k = rng.int(-20, 40);
    const kind = rng.int(0, 4);
    if (kind === 0) {
      lines.push(`  bump_num(${k}) is bump_num(${k})`);
    } else if (kind === 1) {
      lines.push(`  bump_num(${k}) is%(get_num_eq()) bump_num(${k})`);
    } else if (kind === 2) {
      lines.push(`  (bump_num(${k}) + 0) is bump_num(${k}) because (bump_num(${k}) * 1)`);
    } else if (kind === 3) {
      lines.push(`  (bump_num(${k}) + 0) is%(get_num_eq()) bump_num(${k}) because (bump_num(${k}) * 1)`);
    } else {
      lines.push(`  bump_num(${k}) satisfies get_always_num_pred()`);
    }
  }
  lines.push('end');
  return lines.join('\n');
}

const PREAMBLE = [
  'import tables as TS',
  'import sets as S',
  'import string-dict as SD',
  'import valueskeleton as VS',
  '',
  'var g_fx :: Number = 0',
  'fun bump_num(n :: Number) -> Number block:',
  '  g_fx := g_fx + 1',
  '  n',
  'end',
  'fun bump_str(s :: String) -> String block:',
  '  g_fx := g_fx + 1',
  '  s',
  'end',
  'fun bump_bool(b :: Boolean) -> Boolean block:',
  '  g_fx := g_fx + 1',
  '  b',
  'end',
  'fun get_adder(d :: Number) -> (Number -> Number) block:',
  '  g_fx := g_fx + 1',
  '  lam(x :: Number) -> Number: x + d end',
  'end',
  'fun get_num_eq() -> (Number, Number -> Boolean) block:',
  '  g_fx := g_fx + 1',
  '  lam(a :: Number, b :: Number) -> Boolean: a == b end',
  'end',
  'fun get_always_num_pred() -> (Number -> Boolean) block:',
  '  g_fx := g_fx + 1',
  '  lam(_ :: Number) -> Boolean: true end',
  'end',
  'fun get_ok_thunk(v :: Number) -> ( -> Number) block:',
  '  g_fx := g_fx + 1',
  '  lam() -> Number: v end',
  'end',
  'fun get_catch_handler(v :: Number) -> (String, Any -> Number) block:',
  '  g_fx := g_fx + 1',
  '  lam(_t :: String, _m :: Any) -> Number: v end',
  'end',
  '',
  'data OutBox:',
  '  | out_box(n :: Number)',
  'sharing:',
  '  method _output(self) -> VS.ValueSkeleton block:',
  '    _ = bump_num(self.n)',
  '    VS.vs-str(num-to-string(self.n))',
  '  end',
  'end',
  '',
  'data PBox<A>:',
  '  | p_empty',
  '  | p_one(v :: A)',
  '  | p_pair(a :: A, b :: A)',
  'sharing:',
  '  method tag-num(self) -> Number:',
  '    cases (PBox<A>) self:',
  '      | p_empty => 0',
  '      | p_one(_) => 1',
  '      | p_pair(_, _) => 2',
  '    end',
  '  end',
  'end',
  '',
  'data MCell:',
  '  | m_cell(ref v :: Number)',
  'end',
  '',
  'my_num_ctor = {',
  '  make0: lam() -> Number: 0 end,',
  '  make1: lam(a :: Number) -> Number: a end,',
  '  make2: lam(a :: Number, b :: Number) -> Number: a + b end,',
  '  make3: lam(a :: Number, b :: Number, c :: Number) -> Number: a + b + c end,',
  '  make4: lam(a :: Number, b :: Number, c :: Number, d :: Number) -> Number: a + b + c + d end,',
  '  make5: lam(a :: Number, b :: Number, c :: Number, d :: Number, e :: Number) -> Number: a + b + c + d + e end,',
  '  make: lam(arr :: RawArray<Number>) -> Number: raw-array-length(arr) end',
  '}',
  'fun get_num_ctor() block:',
  '  g_fx := g_fx + 1',
  '  my_num_ctor',
  'end',
  '',
  'my_kv_ctor = {',
  '  make0: lam() -> Number: 0 end,',
  '  make1: lam(_a :: Any) -> Number: raise("odd") end,',
  '  make2: lam(_k1 :: String, _v1 :: Number) -> Number: 1 end,',
  '  make3: lam(_a :: Any, _b :: Any, _c :: Any) -> Number: raise("odd") end,',
  '  make4: lam(_k1 :: String, _v1 :: Number, _k2 :: String, _v2 :: Number) -> Number: 2 end,',
  '  make5: lam(_a :: Any, _b :: Any, _c :: Any, _d :: Any, _e :: Any) -> Number: raise("odd") end,',
  '  make: lam(arr :: RawArray<Any>) -> Number: raw-array-length(arr) / 2 end',
  '}',
  'fun get_kv_ctor() block:',
  '  g_fx := g_fx + 1',
  '  my_kv_ctor',
  'end',
  '',
  'sum_reducer = {',
  '  one: lam(n :: Number) -> {Number; Number}: {n; n} end,',
  '  reduce: lam(acc :: Number, n :: Number) -> {Number; Number}: {acc + n; acc + n} end',
  '}',
  'fun get_sum_reducer() block:',
  '  g_fx := g_fx + 1',
  '  sum_reducer',
  'end',
  '',
  'base_tbl = table: a :: Number, b :: String',
  '  row: 10, "x"',
  '  row: 20, "y"',
  'end',
  'base_tbl2 = table: a :: Number, b :: String',
  '  row: 30, "z"',
  'end',
  'extra_tbl = table: d :: Number',
  '  row: 100',
  '  row: 200',
  'end',
  'num_tbl = table: a :: Number',
  '  row: 5',
  '  row: 8',
  'end',
].join('\n');

function generateProgram(seed, opts = {}) {
  const rng = makeRng(seed);
  let sym = 0;
  const env = {
    vars: [],
    dynamicCompat: Boolean(opts.dynamicCompat),
    gensym() {
      sym += 1;
      return `${seed}_${sym}`;
    },
  };
  const depth = opts.depth ?? 3;
  const e1 = genNumExpr(rng, depth, env);
  const e2 = genNumExpr(rng, depth, env);
  const s1 = genStrExpr(rng, Math.max(1, depth - 1), env);
  const b1 = genBoolExpr(rng, Math.max(1, depth - 1), env);
  const chk = opts.includeChecks !== false ? '\n' + generateCheckBlock(rng, env) + '\n' : '\n';
  return [
    ...(opts.dynamicCompat ? [] : ['include builtin-prims']),
    PREAMBLE,
    '',
    `r_n1 = ${e1}`,
    `r_s1 = ${s1}`,
    `r_b1 = ${b1}`,
    `r_n2 = ${e2}`,
    chk,
    '{ r_n1 + r_n2; r_s1; r_b1; g_fx }',
  ].join('\n');
}

function generateThrowingPrograms() {
  return [
    [
      'throw-prim-try-catch-thunk-expr-aborts',
      [
        'include builtin-prims',
        PREAMBLE,
        'prim-try-catch(raise("thunk-expr-boom"), get_catch_handler(bump_num(7)))',
      ].join('\n'),
    ],
    [
      'throw-table-from-columns-early-length-mismatch',
      [
        PREAMBLE,
        '[TS.table-from-columns: {"a"; [list: bump_num(1), bump_num(2)]}, {"b"; [list: bump_num(3)]}, {"c"; [list: bump_num(4), bump_num(5)]}]',
      ].join('\n'),
    ],
    [
      'throw-table-from-rows-slush-early-mismatch',
      [
        PREAMBLE,
        'r1 :: Row = [TS.raw-row: {"a"; bump_num(1)}]',
        'r2 :: Row = [TS.raw-row: {"b"; bump_num(2)}]',
        'r3 :: Row = [TS.raw-row: {"a"; bump_num(3)}]',
        '[TS.table-from-rows: r1, r2, (block:\n  _ = bump_num(99)\n  r3\nend)]',
      ].join('\n'),
    ],
    [
      'throw-order-by-columns-missing-col-drops-arg',
      [
        PREAMBLE,
        'base_tbl.order-by-columns([list: {"a"; bump_bool(true)}, {"no_such_col"; bump_bool(false)}])',
      ].join('\n'),
    ],
    [
      'throw-raw-array-of-neg-count-after-init',
      [
        PREAMBLE,
        'raw-array-of(bump_num(11), bump_num(-3))',
      ].join('\n'),
    ],
    [
      'throw-within-neg-tol',
      [
        PREAMBLE,
        'within(bump_num(-1))(bump_num(1), bump_num(2))',
      ].join('\n'),
    ],
  ];
}

module.exports = {
  PREAMBLE,
  makeRng,
  generateProgram,
  generateThrowingPrograms,
};
