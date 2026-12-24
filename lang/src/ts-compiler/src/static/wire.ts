import {
  AdtDecl,
  CanonicalOutcome,
  CanonicalValue,
  ColKey,
  CoreModuleDAG,
  CoreModuleUnit,
  CoreProgram,
  DefEntry,
  DynErrTag,
  Expr,
  FixSig,
  GroundTag,
  Lit,
  NumVal,
  PolyArg,
  PolyBinder,
  RowTail,
  Schema,
  TopDecl,
  Ty,
  VariantDecl,
  isDynErrTag,
} from './ir';

export function escapeWireString(s: string): string {
  let out = '"';
  for (let i = 0; i < s.length; i++) {
    const code = s.charCodeAt(i);
    if (code === 34) out += '\\"';
    else if (code === 92) out += '\\\\';
    else if (code === 10) out += '\\n';
    else if (code === 13) out += '\\r';
    else if (code === 9) out += '\\t';
    else if (code >= 32 && code <= 126) out += s[i];
    else out += '\\u' + code.toString(16).toUpperCase().padStart(4, '0');
  }
  return out + '"';
}

export function encodeColKey(k: ColKey): string {
  if (k.tag === 'lit') return `(klit ${escapeWireString(k.name)})`;
  return `(kvar ${k.idx})`;
}

export function encodeRowTail(tl: RowTail): string {
  switch (tl.tag) {
    case 'closed':
      return 'rclosed';
    case 'slush':
      return `(rslush ${encodeTy(tl.ty)})`;
    case 'rvar':
      return `(rvar ${tl.idx})`;
  }
}

export function encodeSchema(s: Schema): string {
  const es = s.entries.map((e) => `(${encodeColKey(e.key)} ${encodeTy(e.ty)})`).join(' ');
  return `(schema (${es}) ${encodeRowTail(s.tail)} ${s.ordered ? 'true' : 'false'})`;
}

export function encodePolyBinder(b: PolyBinder): string {
  switch (b.tag) {
    case 'ty':
      return 'pb-ty';
    case 'key':
      return `(pb-key (${b.avoid.map(encodeColKey).join(' ')}))`;
    case 'row':
      return `(pb-row (${b.avoid.map(encodeColKey).join(' ')}))`;
  }
}

export function encodePolyArg(a: PolyArg): string {
  switch (a.tag) {
    case 'ty':
      return `(pa-ty ${encodeTy(a.ty)})`;
    case 'key':
      return `(pa-key ${encodeColKey(a.key)})`;
    case 'row':
      return `(pa-row ${encodeSchema(a.schema)})`;
  }
}

export function encodeTy(t: Ty): string {
  switch (t.tag) {
    case 'num':
    case 'str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
      return t.tag;
    case 'sing-str':
      return `(sing-str ${encodeColKey(t.key)})`;
    case 'tvar':
      return `(tvar ${t.idx})`;
    case 'arrow':
      return `(arrow (${t.params.map(encodeTy).join(' ')}) ${encodeTy(t.ret)})`;
    case 'meth':
      return `(meth ${encodeTy(t.selfTy)} ${encodeTy(t.fnTy)})`;
    case 'forall':
      return `(forall ${encodeTy(t.body)})`;
    case 'forall-key':
      return `(forall-key (${t.avoid.map(encodeColKey).join(' ')}) ${encodeTy(t.body)})`;
    case 'forall-row':
      return `(forall-row (${t.avoid.map(encodeColKey).join(' ')}) ${encodeTy(t.body)})`;
    case 'mu':
      return `(mu ${encodeTy(t.body)})`;
    case 'tuple':
      return `(tuple (${t.elems.map(encodeTy).join(' ')}))`;
    case 'record':
      return `(record (${t.fields.map((f) => `(${escapeWireString(f.name)} ${encodeTy(f.ty)})`).join(' ')}))`;
    case 'open-rec':
      return `(open-rec ${encodeSchema(t.schema)})`;
    case 'table':
      return `(table ${encodeSchema(t.schema)})`;
    case 'row':
      return `(row ${encodeSchema(t.schema)})`;
    case 'ref':
      return `(ref ${encodeTy(t.ty)})`;
    case 'raw-array':
      return `(raw-array ${encodeTy(t.ty)})`;
    case 'data':
      return `(data ${t.adtId} (${t.args.map((a) => `(${a.variance} ${encodeTy(a.ty)})`).join(' ')}))`;
    case 'union':
      return `(union ${encodeTy(t.left)} ${encodeTy(t.right)})`;
  }
}

export function encodeNumVal(nv: NumVal): string {
  if (nv.tag === 'exact') {
    return `(exact ${nv.num.toString(10)} ${nv.den.toString(10)})`;
  }
  return `(rough ${nv.bits.toString(10)})`;
}

export function encodeLit(lit: Lit): string {
  switch (lit.tag) {
    case 'num':
      return `(lnum ${encodeNumVal(lit.val)})`;
    case 'str':
      return `(lstr ${escapeWireString(lit.val)})`;
    case 'bool':
      return `(lbool ${lit.val ? 'true' : 'false'})`;
    case 'nothing':
      return `(lnothing)`;
  }
}

function encodeFixSig(s: FixSig): string {
  if (s.binders !== undefined) {
    return `((${s.binders.map(encodePolyBinder).join(' ')}) (${s.params.map(encodeTy).join(' ')}) ${encodeTy(s.ret)})`;
  }
  const ar = s.tyArity ?? 0;
  return `(${ar} (${s.params.map(encodeTy).join(' ')}) ${encodeTy(s.ret)})`;
}

function encodeAlloc(allocId?: number): string {
  return allocId === undefined ? 'none' : `(some ${allocId})`;
}

export function encodeExpr(e: Expr): string {
  switch (e.tag) {
    case 'bvar':
      return `(bvar ${e.idx})`;
    case 'gvar':
      return `(gvar ${e.idx})`;
    case 'lit':
      return `(lit ${encodeLit(e.lit)})`;
    case 'lam':
      return `(lam (${e.params.map(encodeTy).join(' ')}) ${encodeExpr(e.body)})`;
    case 'rec-lam': {
      const pasStr = e.polyArgs
        ? e.polyArgs.map(encodePolyArg).join(' ')
        : (e.tyArgs ?? []).map(encodeTy).join(' ');
      return `(rec-lam (${e.sigs.map(encodeFixSig).join(' ')}) (${e.bodies.map(encodeExpr).join(' ')}) ${e.idx} (${pasStr}))`;
    }
    case 'letrec':
      return `(letrec (${e.sigs.map(encodeFixSig).join(' ')}) (${e.bodies.map(encodeExpr).join(' ')}) ${encodeExpr(e.body)})`;
    case 'meth-val':
      return `(meth-val ${encodeTy(e.selfTy)} ${encodeExpr(e.fnBody)})`;
    case 'inst-fields': {
      const items = e.insts
        .map(
          (fi) =>
            `(${escapeWireString(fi.name)} (${fi.polyArgs.map(encodePolyArg).join(' ')}) (${fi.params.map(encodeTy).join(' ')}))`
        )
        .join(' ');
      return `(inst-fields ${encodeExpr(e.expr)} (${items}))`;
    }
    case 'ty-lam':
      return `(ty-lam ${encodeExpr(e.body)})`;
    case 'ty-app':
      return `(ty-app ${encodeExpr(e.expr)} ${encodeTy(e.ty)})`;
    case 'key-lam':
      return `(key-lam (${e.avoid.map(encodeColKey).join(' ')}) ${encodeExpr(e.body)})`;
    case 'key-app':
      return `(key-app ${encodeExpr(e.expr)} ${encodeColKey(e.key)})`;
    case 'row-lam':
      return `(row-lam (${e.avoid.map(encodeColKey).join(' ')}) ${encodeExpr(e.body)})`;
    case 'row-app':
      return `(row-app ${encodeExpr(e.expr)} ${encodeSchema(e.schema)})`;
    case 'fold':
      return `(fold ${encodeTy(e.ty)} ${encodeExpr(e.expr)})`;
    case 'unfold':
      return `(unfold ${encodeExpr(e.expr)})`;
    case 'tuple':
      return `(tuple ${encodeAlloc(e.allocId)} (${e.elems.map(encodeExpr).join(' ')}))`;
    case 'tuple-get':
      return `(tuple-get ${encodeExpr(e.tup)} ${e.idx})`;
    case 'record':
      return `(record ${encodeAlloc(e.allocId)} (${e.fields.map((f) => `(${escapeWireString(f.name)} ${encodeExpr(f.expr)})`).join(' ')}))`;
    case 'rec-extend':
      return `(rec-extend ${encodeExpr(e.base)} (${e.updates.map((f) => `(${escapeWireString(f.name)} ${encodeExpr(f.expr)})`).join(' ')}))`;
    case 'get-field':
      return `(get-field ${encodeExpr(e.expr)} ${escapeWireString(e.field)})`;
    case 'get-field-direct':
      return `(get-field-direct ${encodeExpr(e.expr)} ${escapeWireString(e.field)})`;
    case 'row-lit':
      return `(row-lit ${encodeAlloc(e.allocId)} (${e.fields.map((f) => `(${escapeWireString(f.name)} ${encodeExpr(f.expr)})`).join(' ')}))`;
    case 'row-lit1':
      return `(row-lit1 ${encodeExpr(e.col)} ${encodeExpr(e.val)})`;
    case 'row-get':
      return `(row-get ${encodeExpr(e.row)} ${encodeExpr(e.col)})`;
    case 'row-has':
      return `(row-has ${encodeExpr(e.row)} ${encodeExpr(e.col)})`;
    case 'row-col-count':
      return `(row-col-count ${encodeExpr(e.row)})`;
    case 'row-col-name-n':
      return `(row-col-name-n ${encodeExpr(e.row)} ${encodeExpr(e.idx)})`;
    case 'table-lit':
      return `(table-lit ${encodeAlloc(e.allocId)} (${e.cols.map(escapeWireString).join(' ')}) (${e.colTys.map(encodeTy).join(' ')}) (${e.rows.map((r) => `(${r.map(encodeExpr).join(' ')})`).join(' ')}))`;
    case 'table-empty1':
      return `(table-empty1 ${encodeExpr(e.col)} ${encodeTy(e.valTy)})`;
    case 'table-empty-from-row':
      return `(table-empty-from-row ${encodeExpr(e.row)})`;
    case 'table-len':
      return `(table-len ${encodeExpr(e.tbl)})`;
    case 'table-col-count':
      return `(table-col-count ${encodeExpr(e.tbl)})`;
    case 'table-col-name-n':
      return `(table-col-name-n ${encodeExpr(e.tbl)} ${encodeExpr(e.idx)})`;
    case 'table-row-n':
      return `(table-row-n ${encodeExpr(e.tbl)} ${encodeExpr(e.idx)})`;
    case 'table-cell':
      return `(table-cell ${encodeExpr(e.tbl)} ${encodeExpr(e.rowIdx)} ${encodeExpr(e.col)})`;
    case 'table-cell-index':
      return `(table-cell-index ${encodeExpr(e.tbl)} ${encodeExpr(e.rowIdx)} ${encodeExpr(e.colIdx)})`;
    case 'table-row':
      return `(table-row ${encodeExpr(e.tbl)} (${e.args.map(encodeExpr).join(' ')}))`;
    case 'table-empty':
      return `(table-empty ${encodeExpr(e.tbl)})`;
    case 'table-add-row':
      return `(table-add-row ${encodeExpr(e.tbl)} ${encodeExpr(e.row)})`;
    case 'table-stack':
      return `(table-stack ${encodeExpr(e.t1)} ${encodeExpr(e.t2)})`;
    case 'table-hconcat':
      return `(table-hconcat ${encodeExpr(e.t1)} ${encodeExpr(e.t2)})`;
    case 'table-replace-col':
      return `(table-replace-col ${encodeExpr(e.tbl)} ${encodeExpr(e.col)} ${encodeExpr(e.valsTbl)})`;
    case 'table-drop':
      return `(table-drop ${encodeExpr(e.tbl)} ${encodeExpr(e.col)})`;
    case 'table-rename':
      return `(table-rename ${encodeExpr(e.tbl)} ${encodeExpr(e.oldCol)} ${encodeExpr(e.newCol)})`;
    case 'table-select':
      return `(table-select ${encodeExpr(e.tbl)} (${e.cols.map(encodeExpr).join(' ')}))`;
    case 'ref-val':
      return `(ref-val ${e.locIdx})`;
    case 'alloc-ref':
      return `(alloc-ref ${encodeTy(e.ty)} ${encodeExpr(e.init)})`;
    case 'alloc-uninit':
      return `(alloc-uninit ${encodeTy(e.ty)})`;
    case 'deref':
      return `(deref ${encodeExpr(e.refExpr)})`;
    case 'set-ref':
      return `(set-ref ${encodeExpr(e.refExpr)} ${encodeExpr(e.val)})`;
    case 'arr-val':
      return `(arr-val ${e.locIdx})`;
    case 'raw-array-lit':
      return `(raw-array-lit ${encodeTy(e.elemTy)} (${e.elems.map(encodeExpr).join(' ')}))`;
    case 'raw-array-of':
      return `(raw-array-of ${encodeTy(e.elemTy)} ${encodeExpr(e.init)} ${encodeExpr(e.count)})`;
    case 'raw-array-get':
      return `(raw-array-get ${encodeExpr(e.arr)} ${encodeExpr(e.idx)})`;
    case 'raw-array-set':
      return `(raw-array-set ${encodeExpr(e.arr)} ${encodeExpr(e.idx)} ${encodeExpr(e.val)})`;
    case 'raw-array-len':
      return `(raw-array-len ${encodeExpr(e.arr)})`;
    case 'adt-ctor':
      return `(adt-ctor ${e.adtId} ${e.varIdx} (${e.tyArgs.map(encodeTy).join(' ')}) ${encodeAlloc(e.allocId)} (${e.args.map(encodeExpr).join(' ')}))`;
    case 'cases': {
      const elseStr = e.elseBranch ? `(some ${encodeExpr(e.elseBranch)})` : 'none';
      return `(cases ${e.adtId} (${e.tyArgs.map(encodeTy).join(' ')}) ${encodeTy(e.retTy)} ${encodeExpr(e.scrut)} (${e.branches.map((b) => `(${b.varIdx} ${encodeExpr(b.body)})`).join(' ')}) ${elseStr})`;
    }
    case 'is-adt':
      return `(is-adt ${e.adtId} ${encodeExpr(e.expr)})`;
    case 'is-variant':
      return `(is-variant ${e.adtId} ${e.varIdx} ${encodeExpr(e.expr)})`;
    case 'as-tag': {
      const tagStr = e.groundTag.kind === 'adt0' ? `(adt0 ${e.groundTag.adtId})` : e.groundTag.kind;
      return `(as-tag ${tagStr} ${encodeExpr(e.scrut)} ${encodeExpr(e.elseBranch)})`;
    }
    case 'app':
      return `(app ${encodeExpr(e.fn)} (${e.args.map(encodeExpr).join(' ')}))`;
    case 'prim': {
      if (e.args.length === 2 && e.args[0].tag === 'prim') {
        const frames: Extract<Expr, { tag: 'prim' }>[] = [];
        let cur: Expr = e;
        while (cur.tag === 'prim' && cur.args.length === 2) {
          frames.push(cur);
          cur = cur.args[0];
        }
        let acc = encodeExpr(cur);
        for (let i = frames.length - 1; i >= 0; i--) {
          const f = frames[i];
          acc = `(prim ${f.prim} (${acc} ${encodeExpr(f.args[1])}))`;
        }
        return acc;
      }
      return `(prim ${e.prim} (${e.args.map(encodeExpr).join(' ')}))`;
    }
    case 'eq-step':
      return `(eq-step ${e.eqStepAdtId} ${e.eqResAdtId} ${e.eqModeAdtId} (${e.args.map(encodeExpr).join(' ')}))`;
    case 'let': {
      const prefixes: string[] = [];
      let cur: Expr = e;
      while (cur.tag === 'let') {
        prefixes.push(`(let ${encodeTy(cur.ty)} ${encodeExpr(cur.val)} `);
        cur = cur.body;
      }
      return prefixes.join('') + encodeExpr(cur) + ')'.repeat(prefixes.length);
    }
    case 'if': {
      const prefixes: string[] = [];
      const suffixes: string[] = [];
      let cur: Expr = e;
      while (cur.tag === 'if') {
        if (cur.thenBranch.tag === 'if' && cur.elseBranch.tag !== 'if') {
          prefixes.push(`(if ${encodeExpr(cur.cond)} `);
          suffixes.push(` ${encodeExpr(cur.elseBranch)})`);
          cur = cur.thenBranch;
        } else {
          prefixes.push(`(if ${encodeExpr(cur.cond)} ${encodeExpr(cur.thenBranch)} `);
          suffixes.push(')');
          cur = cur.elseBranch;
        }
      }
      return prefixes.join('') + encodeExpr(cur) + suffixes.reverse().join('');
    }
    case 'seq': {
      const prefixes: string[] = [];
      let cur: Expr = e;
      while (cur.tag === 'seq') {
        prefixes.push(`(seq ${encodeExpr(cur.first)} `);
        cur = cur.second;
      }
      return prefixes.join('') + encodeExpr(cur) + ')'.repeat(prefixes.length);
    }
    case 'sub':
      return `(sub ${encodeExpr(e.expr)} ${encodeTy(e.ty)})`;
    case 'try-catch':
      return `(try-catch ${encodeExpr(e.body)} ${encodeExpr(e.handler)})`;
    case 'raise':
      return `(raise ${encodeExpr(e.expr)})`;
  }
}

function encodeVariantDecl(v: VariantDecl): string {
  return `(${escapeWireString(v.name)} ${v.isSingleton ? 'true' : 'false'} (${v.fields.map((f) => `(${escapeWireString(f.name)} ${encodeTy(f.ty)})`).join(' ')}))`;
}

export function encodeAdtDecl(a: AdtDecl): string {
  if (a.equalsHook !== undefined) {
    const h = a.equalsHook;
    return `(adt ${escapeWireString(a.name)} (${a.variances.join(' ')}) (${a.variants.map(encodeVariantDecl).join(' ')}) (eq-hook ${h.defIdx} ${h.eqResAdtId} ${h.eqModeAdtId}))`;
  }
  return `(adt ${escapeWireString(a.name)} (${a.variances.join(' ')}) (${a.variants.map(encodeVariantDecl).join(' ')}))`;
}

export function encodeDefEntry(d: DefEntry): string {
  return `(def ${encodeTy(d.ty)} ${encodeExpr(d.body)})`;
}

export function encodeTopDecl(d: TopDecl): string {
  if (d.tag === 'fun-group') {
    return `(fun-group (${d.defs.map(encodeDefEntry).join(' ')}))`;
  }
  return `(val-decl ${encodeTy(d.ty)} ${encodeExpr(d.init)})`;
}

export function encodeModuleUnit(m: CoreModuleUnit): string {
  const adtsStr = m.adts.map(encodeAdtDecl).join(' ');
  const declsStr = m.decls.map(encodeTopDecl).join(' ');
  if (m.main !== undefined && m.mainTy !== undefined) {
    return `(module ${escapeWireString(m.name)} ${m.baseAdts} ${m.baseDefs} (${adtsStr}) (${declsStr}) ${encodeExpr(m.main)} ${encodeTy(m.mainTy)})`;
  }
  return `(module ${escapeWireString(m.name)} ${m.baseAdts} ${m.baseDefs} (${adtsStr}) (${declsStr}))`;
}

export function encodeProgram(p: CoreProgram): string {
  return `(program (${p.adts.map(encodeAdtDecl).join(' ')}) (${p.defs.map(encodeDefEntry).join(' ')}) ${encodeExpr(p.main)} ${encodeTy(p.mainTy)})`;
}

export function encodeCheckRequest(p: CoreProgram): string {
  return `(check ${encodeProgram(p)})`;
}

export function encodeEvalRequest(p: CoreProgram, fuel: number = 200000): string {
  return `(eval ${fuel} ${encodeProgram(p)})`;
}

export function encodeResetModulesRequest(): string {
  return '(reset-modules)';
}

export function encodeTruncateModulesRequest(count: number): string {
  return `(truncate-modules ${count})`;
}

export function encodeRegisterModuleRequest(m: CoreModuleUnit): string {
  return `(register-module ${encodeModuleUnit(m)})`;
}

export function encodeRegisterModuleSigRequest(
  name: string,
  baseAdts: number,
  baseDefs: number,
  adts: readonly AdtDecl[],
  slotTys: readonly Ty[]
): string {
  const adtsStr = adts.map(encodeAdtDecl).join(' ');
  const tysStr = slotTys.map(encodeTy).join(' ');
  return `(register-module-sig (module-sig ${escapeWireString(name)} ${baseAdts} ${baseDefs} (${adtsStr}) (${tysStr})))`;
}

export function encodeCheckLeafRequest(leaf: CoreModuleUnit): string {
  return `(check-leaf ${encodeModuleUnit(leaf)})`;
}

export function encodeEvalLeafRequest(leaf: CoreModuleUnit, fuel: number = 200000): string {
  return `(eval-leaf ${fuel} ${encodeModuleUnit(leaf)})`;
}

export function encodeCheckDagRequest(dag: CoreModuleDAG): string {
  return `(check-dag (${dag.modules.map(encodeModuleUnit).join(' ')}) ${encodeModuleUnit(dag.leaf)})`;
}

export function encodeEvalDagRequest(dag: CoreModuleDAG, fuel: number = 200000): string {
  return `(eval-dag ${fuel} (${dag.modules.map(encodeModuleUnit).join(' ')}) ${encodeModuleUnit(dag.leaf)})`;
}

export type WireSExp =
  | { readonly kind: 'atom'; readonly val: string }
  | { readonly kind: 'str'; readonly val: string }
  | { readonly kind: 'list'; readonly items: readonly WireSExp[] };

export function parseWireSExp(input: string): WireSExp {
  const stack: WireSExp[][] = [];
  let cur: WireSExp[] = [];
  let i = 0;
  const n = input.length;
  while (i < n) {
    const ch = input.charCodeAt(i);
    if (ch === 32 || ch === 9 || ch === 10 || ch === 13) {
      i++;
      continue;
    }
    if (ch === 40) {
      stack.push(cur);
      cur = [];
      i++;
      continue;
    }
    if (ch === 41) {
      const parent = stack.pop();
      if (!parent) throw new Error('Unexpected ) in wire response');
      parent.push({ kind: 'list', items: cur });
      cur = parent;
      i++;
      continue;
    }
    if (ch === 34) {
      i++;
      let s = '';
      while (i < n) {
        const c = input.charCodeAt(i);
        if (c === 34) {
          i++;
          break;
        }
        if (c === 92) {
          i++;
          const esc = input.charCodeAt(i);
          if (esc === 34) { s += '"'; i++; }
          else if (esc === 92) { s += '\\'; i++; }
          else if (esc === 110) { s += '\n'; i++; }
          else if (esc === 114) { s += '\r'; i++; }
          else if (esc === 116) { s += '\t'; i++; }
          else if (esc === 117) {
            const hex = input.slice(i + 1, i + 5);
            s += String.fromCharCode(parseInt(hex, 16));
            i += 5;
          } else {
            throw new Error('Invalid string escape in wire response');
          }
        } else {
          s += input[i++];
        }
      }
      cur.push({ kind: 'str', val: s });
      continue;
    }
    let j = i;
    while (j < n) {
      const c = input.charCodeAt(j);
      if (c === 32 || c === 9 || c === 10 || c === 13 || c === 40 || c === 41 || c === 34) break;
      j++;
    }
    cur.push({ kind: 'atom', val: input.slice(i, j) });
    i = j;
  }
  if (stack.length !== 0 || cur.length !== 1) {
    throw new Error(`Malformed wire S-expression: ${input}`);
  }
  return cur[0];
}

export function decodeCheckResponse(raw: string): { ok: true } | { ok: false; error: string } {
  const s = parseWireSExp(raw);
  if (s.kind === 'list' && s.items.length === 1 && s.items[0].kind === 'atom' && s.items[0].val === 'ok') {
    return { ok: true };
  }
  if (
    s.kind === 'list' &&
    s.items.length === 2 &&
    s.items[0].kind === 'atom' &&
    s.items[0].val === 'err' &&
    s.items[1].kind === 'str'
  ) {
    return { ok: false, error: s.items[1].val };
  }
  return { ok: false, error: raw };
}

export function decodeRegisterModuleResponse(raw: string): { ok: true; index: number } | { ok: false; error: string } {
  const s = parseWireSExp(raw);
  if (
    s.kind === 'list' &&
    s.items.length === 2 &&
    s.items[0].kind === 'atom' &&
    s.items[0].val === 'ok' &&
    s.items[1].kind === 'atom'
  ) {
    const idx = parseInt(s.items[1].val, 10);
    if (!Number.isNaN(idx)) {
      return { ok: true, index: idx };
    }
  }
  if (
    s.kind === 'list' &&
    s.items.length === 2 &&
    s.items[0].kind === 'atom' &&
    s.items[0].val === 'err' &&
    s.items[1].kind === 'str'
  ) {
    return { ok: false, error: s.items[1].val };
  }
  return { ok: false, error: raw };
}

function decodeCanonicalValue(s: WireSExp): CanonicalValue {
  if (s.kind !== 'list' || s.items.length === 0 || s.items[0].kind !== 'atom') {
    throw new Error('Malformed canonical value');
  }
  const tag = s.items[0].val;
  if (tag === 'vnothing') return { kind: 'nothing' };
  if (tag === 'vfun') return { kind: 'fun' };
  if (tag === 'vmeth') return { kind: 'meth' };
  if (tag === 'vref') return { kind: 'ref' };
  if (tag === 'vcycle') return { kind: 'cycle' };
  if (tag === 'varr' && s.items.length === 2 && s.items[1].kind === 'list') {
    return { kind: 'raw-array', elems: s.items[1].items.map(decodeCanonicalValue) };
  }
  if (tag === 'vbool' && s.items.length === 2 && s.items[1].kind === 'atom') {
    return { kind: 'bool', val: s.items[1].val === 'true' };
  }
  if (tag === 'vstr' && s.items.length === 2 && s.items[1].kind === 'str') {
    return { kind: 'str', val: s.items[1].val };
  }
  if (tag === 'vnum' && s.items.length === 2 && s.items[1].kind === 'list') {
    const nv = s.items[1].items;
    if (nv.length === 3 && nv[0].kind === 'atom' && nv[0].val === 'exact' && nv[1].kind === 'atom' && nv[2].kind === 'atom') {
      return { kind: 'num', val: { tag: 'exact', num: BigInt(nv[1].val), den: BigInt(nv[2].val) } };
    }
    if (nv.length === 2 && nv[0].kind === 'atom' && nv[0].val === 'rough' && nv[1].kind === 'atom') {
      return { kind: 'num', val: { tag: 'rough', bits: BigInt(nv[1].val) } };
    }
  }
  if (tag === 'vtuple' && s.items.length === 2 && s.items[1].kind === 'list') {
    return { kind: 'tuple', elems: s.items[1].items.map(decodeCanonicalValue) };
  }
  if (tag === 'vrec' && s.items.length === 2 && s.items[1].kind === 'list') {
    const fields = s.items[1].items.map((entry) => {
      if (entry.kind === 'list' && entry.items.length === 2 && entry.items[0].kind === 'str') {
        return { name: entry.items[0].val, val: decodeCanonicalValue(entry.items[1]) };
      }
      throw new Error('Malformed vrec field in canonical value');
    });
    return { kind: 'record', fields };
  }
  if (tag === 'vrow' && s.items.length === 2 && s.items[1].kind === 'list') {
    const fields = s.items[1].items.map((entry) => {
      if (entry.kind === 'list' && entry.items.length === 2 && entry.items[0].kind === 'str') {
        return { name: entry.items[0].val, val: decodeCanonicalValue(entry.items[1]) };
      }
      throw new Error('Malformed vrow field in canonical value');
    });
    return { kind: 'row', fields };
  }
  if (
    tag === 'vtbl' &&
    s.items.length === 3 &&
    s.items[1].kind === 'list' &&
    s.items[2].kind === 'list'
  ) {
    const cols = s.items[1].items.map((c) => {
      if (c.kind === 'str') return c.val;
      throw new Error('Malformed vtbl column name in canonical value');
    });
    const rows = s.items[2].items.map((r) => {
      if (r.kind === 'list') return r.items.map(decodeCanonicalValue);
      throw new Error('Malformed vtbl row in canonical value');
    });
    return { kind: 'table', cols, rows };
  }
  if (
    tag === 'vadt' &&
    s.items.length === 4 &&
    s.items[1].kind === 'atom' &&
    s.items[2].kind === 'atom' &&
    s.items[3].kind === 'list'
  ) {
    return {
      kind: 'adt',
      adtId: parseInt(s.items[1].val, 10),
      varIdx: parseInt(s.items[2].val, 10),
      fields: s.items[3].items.map(decodeCanonicalValue),
    };
  }
  throw new Error('Unrecognized canonical value S-expression');
}

export function decodeEvalResponse(
  raw: string
): { kind: 'done'; outcome: CanonicalOutcome } | { kind: 'out-of-fuel' } | { kind: 'error'; message: string } {
  const s = parseWireSExp(raw);
  if (s.kind !== 'list' || s.items.length === 0 || s.items[0].kind !== 'atom') {
    return { kind: 'error', message: raw };
  }
  const head = s.items[0].val;
  if (head === 'val' && s.items.length === 2) {
    return { kind: 'done', outcome: { status: 'val', value: decodeCanonicalValue(s.items[1]) } };
  }
  if (head === 'dyn-err' && s.items.length === 2 && s.items[1].kind === 'str') {
    if (!isDynErrTag(s.items[1].val)) {
      return { kind: 'error', message: `unknown dyn-err tag: ${s.items[1].val}` };
    }
    return { kind: 'done', outcome: { status: 'dyn-err', err: s.items[1].val } };
  }
  if (head === 'out-of-fuel') {
    return { kind: 'out-of-fuel' };
  }
  if ((head === 'check-err' || head === 'parse-err') && s.items.length === 2 && s.items[1].kind === 'str') {
    return { kind: 'error', message: `${head}: ${s.items[1].val}` };
  }
  return { kind: 'error', message: raw };
}

const floatBuf = new ArrayBuffer(8);
const floatView = new DataView(floatBuf);

export function floatToBits(f: number): bigint {
  floatView.setFloat64(0, f, false);
  return floatView.getBigUint64(0, false);
}

export function bitsToFloat(bits: bigint): number {
  floatView.setBigUint64(0, bits, false);
  return floatView.getFloat64(0, false);
}
