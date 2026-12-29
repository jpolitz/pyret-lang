import {
  AdtDecl,
  CanonicalOutcome,
  CanonicalValue,
  CasesBranchExpr,
  ColKey,
  CoreModuleDAG,
  CoreModuleUnit,
  CoreProgram,
  DataTypeArg,
  DefEntry,
  DynErrTag,
  Expr,
  FieldPolyInst,
  FixSig,
  GroundTag,
  Lit,
  NumVal,
  PolyArg,
  PolyBinder,
  PrimName,
  RecordFieldExpr,
  RecordFieldTy,
  RefineDecl,
  RowTail,
  Schema,
  SchemaEntry,
  TopDecl,
  Ty,
  ValIndex,
  Variance,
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

export function encodeValIndex(v: ValIndex): string {
  switch (v.kind) {
    case 'global':
      return `(vg ${v.defIdx} ${v.derefTopRef ? 'true' : 'false'})`;
    case 'local':
      return `(vl ${v.idx})`;
    case 'param':
      return `(vp ${v.arrowDepth} ${v.paramIdx})`;
    case 'unres':
      return 'vunres';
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
    case 'refine':
      return `(refine ${t.refineId} (${t.args.map((a) => `(${a.variance} ${encodeTy(a.ty)})`).join(' ')}) (${t.valArgs.map(encodeValIndex).join(' ')}) ${encodeTy(t.unfolded)})`;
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
    case 'let':
    case 'seq': {
      const prefixes: string[] = [];
      let cur: Expr = e;
      while (cur.tag === 'let' || cur.tag === 'seq') {
        if (cur.tag === 'let') {
          prefixes.push(`(let ${encodeTy(cur.ty)} ${encodeExpr(cur.val)} `);
          cur = cur.body;
        } else {
          prefixes.push(`(seq ${encodeExpr(cur.first)} `);
          cur = cur.second;
        }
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
    case 'sub':
      return `(sub ${encodeExpr(e.expr)} ${encodeTy(e.ty)})`;
    case 'try-catch':
      return `(try-catch ${encodeExpr(e.body)} ${encodeExpr(e.handler)})`;
    case 'raise':
      return `(raise ${encodeExpr(e.expr)})`;
    case 'refine-cast':
      return `(refine-cast ${encodeTy(e.ty)} ${escapeWireString(e.label)} ${encodeExpr(e.val)} ${encodeExpr(e.cond)})`;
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

export function encodeRefineDecl(r: RefineDecl): string {
  const predStr = r.predDefIdx === undefined ? 'none' : `(some ${r.predDefIdx})`;
  return `(refine-decl ${escapeWireString(r.name)} (${r.variances.join(' ')}) (${r.valParamTys.map(encodeTy).join(' ')}) ${encodeTy(r.baseTy)} ${predStr})`;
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
  const baseRefines = m.baseRefines ?? 0;
  const refines = m.refines ?? [];
  const adtsStr = m.adts.map(encodeAdtDecl).join(' ');
  const refinesStr = refines.map(encodeRefineDecl).join(' ');
  const declsStr = m.decls.map(encodeTopDecl).join(' ');
  if (m.main !== undefined && m.mainTy !== undefined) {
    return `(module ${escapeWireString(m.name)} ${m.baseAdts} ${baseRefines} ${m.baseDefs} (${adtsStr}) (${refinesStr}) (${declsStr}) ${encodeExpr(m.main)} ${encodeTy(m.mainTy)})`;
  }
  return `(module ${escapeWireString(m.name)} ${m.baseAdts} ${baseRefines} ${m.baseDefs} (${adtsStr}) (${refinesStr}) (${declsStr}))`;
}

export function encodeProgram(p: CoreProgram): string {
  const refines = p.refines ?? [];
  return `(program (${p.adts.map(encodeAdtDecl).join(' ')}) (${refines.map(encodeRefineDecl).join(' ')}) (${p.defs.map(encodeDefEntry).join(' ')}) ${encodeExpr(p.main)} ${encodeTy(p.mainTy)})`;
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
  baseRefines: number,
  baseDefs: number,
  adts: readonly AdtDecl[],
  refines: readonly RefineDecl[],
  slotTys: readonly Ty[]
): string {
  const adtsStr = adts.map(encodeAdtDecl).join(' ');
  const refinesStr = refines.map(encodeRefineDecl).join(' ');
  const tysStr = slotTys.map(encodeTy).join(' ');
  return `(register-module-sig (module-sig ${escapeWireString(name)} ${baseAdts} ${baseRefines} ${baseDefs} (${adtsStr}) (${refinesStr}) (${tysStr})))`;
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

export type AstPath = readonly number[];

export type WireValPredArg =
  | { readonly kind: 'local'; readonly idx: number }
  | { readonly kind: 'global'; readonly defIdx: number }
  | { readonly kind: 'unres' };

export type WireValPredSpec =
  | { readonly kind: 'anyVal' }
  | { readonly kind: 'num' }
  | { readonly kind: 'str' }
  | { readonly kind: 'bool' }
  | { readonly kind: 'nothing' }
  | { readonly kind: 'list'; readonly adtId: number; readonly elemTy: Ty; readonly elemPred: WireValPredSpec }
  | { readonly kind: 'adtOther'; readonly adtId: number; readonly erasedTy: Ty; readonly argPreds: readonly WireValPredSpec[] }
  | { readonly kind: 'record'; readonly fields: readonly { readonly name: string; readonly pred: WireValPredSpec }[] }
  | { readonly kind: 'recordSeedOnly'; readonly preds: readonly WireValPredSpec[] }
  | {
      readonly kind: 'refine';
      readonly base: WireValPredSpec;
      readonly predDefIdx?: number;
      readonly tyArgs: readonly Ty[];
      readonly valArgs: readonly WireValPredArg[];
    };

export interface WireParamHintTriple {
  readonly name: string | null;
  readonly isPolyOrRef: boolean;
  readonly pred: WireValPredSpec;
}

export type WirePathHint =
  | {
      readonly kind: 'cast';
      readonly path: AstPath;
      readonly siteId: number;
      readonly actualPred: WireValPredSpec;
    }
  | {
      readonly kind: 'let-bind';
      readonly path: AstPath;
      readonly name: string | null;
      readonly isPolyOrRef: boolean;
      readonly pred: WireValPredSpec;
    }
  | {
      readonly kind: 'lam-bind';
      readonly path: AstPath;
      readonly params: readonly WireParamHintTriple[];
    }
  | {
      readonly kind: 'cases-bind';
      readonly path: AstPath;
      readonly branches: readonly {
        readonly varIdx: number;
        readonly fields: readonly { readonly name: string | null; readonly pred: WireValPredSpec }[];
      }[];
    }
  | {
      readonly kind: 'letrec-bind';
      readonly path: AstPath;
      readonly fnNames: readonly (string | null)[];
      readonly paramLists: readonly (readonly WireParamHintTriple[])[];
    };

export interface WireVcBinderEntry {
  readonly rawName: string | null;
  readonly isPolyOrRef: boolean;
  readonly predSpec: WireValPredSpec;
  readonly letRhs?: Expr;
}

export type WireVcPathFact =
  | { readonly kind: 'if-cond'; readonly polarity: boolean; readonly condExpr: Expr }
  | {
      readonly kind: 'cases-match';
      readonly scrutExpr: Expr;
      readonly adtId: number;
      readonly varIdx: number;
      readonly tyArgs: readonly Ty[];
      readonly fieldLocalIdxs: readonly number[];
    };

export interface WireGeneratedVcItem {
  readonly siteId: number;
  readonly vcHash: string;
  readonly leanModuleName: string;
  readonly leanVcSource: string;
  readonly isPredicateStoreFree: boolean;
  readonly binders: readonly WireVcBinderEntry[];
  readonly pathFacts: readonly WireVcPathFact[];
  readonly valExpr: Expr;
  readonly condOnBvar0Expr: Expr;
}

export interface WireVcGenOutput {
  readonly vcs: readonly WireGeneratedVcItem[];
  readonly elidedSiteIds: readonly number[];
  readonly elidedCastPaths: readonly AstPath[];
}

function encodeAstPath(p: AstPath): string {
  return `(${p.join(' ')})`;
}

function encodeOptWireStr(s: string | null): string {
  return s === null ? 'none' : `(some ${escapeWireString(s)})`;
}

function encodeValPredArg(a: WireValPredArg): string {
  switch (a.kind) {
    case 'local':
      return `(va-local ${a.idx})`;
    case 'global':
      return `(va-global ${a.defIdx})`;
    case 'unres':
      return 'va-unres';
  }
}

export function encodeValPredSpec(p: WireValPredSpec): string {
  switch (p.kind) {
    case 'anyVal':
      return 'vp-any';
    case 'num':
      return 'vp-num';
    case 'str':
      return 'vp-str';
    case 'bool':
      return 'vp-bool';
    case 'nothing':
      return 'vp-nothing';
    case 'list':
      return `(vp-list ${p.adtId} ${encodeTy(p.elemTy)} ${encodeValPredSpec(p.elemPred)})`;
    case 'adtOther':
      return `(vp-adt ${p.adtId} ${encodeTy(p.erasedTy)} (${p.argPreds.map(encodeValPredSpec).join(' ')}))`;
    case 'record':
      return `(vp-rec (${p.fields.map((f) => `(${escapeWireString(f.name)} ${encodeValPredSpec(f.pred)})`).join(' ')}))`;
    case 'recordSeedOnly':
      return `(vp-rec-seed (${p.preds.map(encodeValPredSpec).join(' ')}))`;
    case 'refine': {
      const pIdx = p.predDefIdx === undefined ? 'none' : `(some ${p.predDefIdx})`;
      return `(vp-refine ${encodeValPredSpec(p.base)} ${pIdx} (${p.tyArgs.map(encodeTy).join(' ')}) (${p.valArgs.map(encodeValPredArg).join(' ')}))`;
    }
  }
}

function encodeParamHintTriple(t: WireParamHintTriple): string {
  return `(${encodeOptWireStr(t.name)} ${t.isPolyOrRef ? 'true' : 'false'} ${encodeValPredSpec(t.pred)})`;
}

export function encodePathHint(h: WirePathHint): string {
  switch (h.kind) {
    case 'cast':
      return `(cast ${encodeAstPath(h.path)} ${h.siteId} ${encodeValPredSpec(h.actualPred)})`;
    case 'let-bind':
      return `(let-bind ${encodeAstPath(h.path)} ${encodeOptWireStr(h.name)} ${h.isPolyOrRef ? 'true' : 'false'} ${encodeValPredSpec(h.pred)})`;
    case 'lam-bind':
      return `(lam-bind ${encodeAstPath(h.path)} (${h.params.map(encodeParamHintTriple).join(' ')}))`;
    case 'cases-bind': {
      const brs = h.branches
        .map(
          (b) =>
            `(${b.varIdx} (${b.fields.map((f) => `(${encodeOptWireStr(f.name)} ${encodeValPredSpec(f.pred)})`).join(' ')}))`
        )
        .join(' ');
      return `(cases-bind ${encodeAstPath(h.path)} (${brs}))`;
    }
    case 'letrec-bind': {
      const fns = h.fnNames.map(encodeOptWireStr).join(' ');
      const pss = h.paramLists.map((ps) => `(${ps.map(encodeParamHintTriple).join(' ')})`).join(' ');
      return `(letrec-bind ${encodeAstPath(h.path)} (${fns}) (${pss}))`;
    }
  }
}

export function encodeVcResetDepsRequest(): string {
  return '(vc-reset-deps)';
}

export function encodeVcTruncateDepsRequest(count: number): string {
  return `(vc-truncate-deps ${count})`;
}

export function encodeVcRegisterDepRequest(m: CoreModuleUnit): string {
  return `(vc-register-dep ${encodeModuleUnit(m)})`;
}

export function encodeGenVcsLeafRequest(
  leaf: CoreModuleUnit,
  hints: readonly WirePathHint[],
  verifiedHashes: readonly string[]
): string {
  return `(gen-vcs-leaf ${encodeModuleUnit(leaf)} (${hints.map(encodePathHint).join(' ')}) (${verifiedHashes.map(escapeWireString).join(' ')}))`;
}

export function encodeGenVcsDagRequest(
  deps: readonly CoreModuleUnit[],
  leaf: CoreModuleUnit,
  hints: readonly WirePathHint[],
  verifiedHashes: readonly string[]
): string {
  return `(gen-vcs-dag (${deps.map(encodeModuleUnit).join(' ')}) ${encodeModuleUnit(leaf)} (${hints.map(encodePathHint).join(' ')}) (${verifiedHashes.map(escapeWireString).join(' ')}))`;
}

function expectAtom(s: WireSExp): string {
  if (s.kind !== 'atom') throw new Error('Expected wire atom');
  return s.val;
}

function expectStr(s: WireSExp): string {
  if (s.kind !== 'str') throw new Error('Expected wire str');
  return s.val;
}

function expectList(s: WireSExp): readonly WireSExp[] {
  if (s.kind !== 'list') throw new Error('Expected wire list');
  return s.items;
}

function expectNat(s: WireSExp): number {
  const n = parseInt(expectAtom(s), 10);
  if (Number.isNaN(n) || n < 0) throw new Error('Expected non-negative wire integer');
  return n;
}

function expectBool(s: WireSExp): boolean {
  const a = expectAtom(s);
  if (a === 'true') return true;
  if (a === 'false') return false;
  throw new Error(`Expected wire bool, got ${a}`);
}

function decodeOptNatFromSExp(s: WireSExp): number | undefined {
  if (s.kind === 'atom' && s.val === 'none') return undefined;
  const items = expectList(s);
  if (items.length === 2 && expectAtom(items[0]) === 'some') {
    return expectNat(items[1]);
  }
  throw new Error('Malformed optional nat');
}

function decodeOptStrFromSExp(s: WireSExp): string | null {
  if (s.kind === 'atom' && s.val === 'none') return null;
  const items = expectList(s);
  if (items.length === 2 && expectAtom(items[0]) === 'some') {
    return expectStr(items[1]);
  }
  throw new Error('Malformed optional str');
}

function decodeVarianceFromSExp(s: WireSExp): Variance {
  const a = expectAtom(s);
  if (a === 'cov' || a === 'contra' || a === 'inv' || a === 'bivar') return a;
  throw new Error(`Unknown wire variance ${a}`);
}

function decodeColKeyFromSExp(s: WireSExp): ColKey {
  const items = expectList(s);
  if (items.length === 2) {
    const tag = expectAtom(items[0]);
    if (tag === 'klit') return { tag: 'lit', name: expectStr(items[1]) };
    if (tag === 'kvar') return { tag: 'kvar', idx: expectNat(items[1]) };
  }
  throw new Error('Malformed wire ColKey');
}

function decodeRowTailFromSExp(s: WireSExp): RowTail {
  if (s.kind === 'atom' && s.val === 'rclosed') return { tag: 'closed' };
  const items = expectList(s);
  if (items.length === 2) {
    const tag = expectAtom(items[0]);
    if (tag === 'rslush') return { tag: 'slush', ty: decodeTyFromSExp(items[1]) };
    if (tag === 'rvar') return { tag: 'rvar', idx: expectNat(items[1]) };
  }
  throw new Error('Malformed wire RowTail');
}

function decodeSchemaFromSExp(s: WireSExp): Schema {
  const items = expectList(s);
  if (items.length === 4 && expectAtom(items[0]) === 'schema') {
    const entries: SchemaEntry[] = expectList(items[1]).map((ent) => {
      const pair = expectList(ent);
      if (pair.length !== 2) throw new Error('Malformed schema entry');
      return { key: decodeColKeyFromSExp(pair[0]), ty: decodeTyFromSExp(pair[1]) };
    });
    return {
      entries,
      tail: decodeRowTailFromSExp(items[2]),
      ordered: expectBool(items[3]),
    };
  }
  throw new Error('Malformed wire Schema');
}

export function decodeValIndexFromSExp(s: WireSExp): ValIndex {
  if (s.kind === 'atom' && s.val === 'vunres') return { kind: 'unres' };
  const items = expectList(s);
  const tag = expectAtom(items[0]);
  if (tag === 'vg' && items.length === 3) {
    return { kind: 'global', defIdx: expectNat(items[1]), derefTopRef: expectBool(items[2]) };
  }
  if (tag === 'vl' && items.length === 2) {
    return { kind: 'local', idx: expectNat(items[1]) };
  }
  if (tag === 'vp' && items.length === 3) {
    return { kind: 'param', arrowDepth: expectNat(items[1]), paramIdx: expectNat(items[2]) };
  }
  throw new Error('Malformed wire ValIndex');
}

export function decodeTyFromSExp(s: WireSExp): Ty {
  if (s.kind === 'atom') {
    switch (s.val) {
      case 'num':
      case 'str':
      case 'bool':
      case 'nothing':
      case 'top':
      case 'bot':
        return { tag: s.val };
      default:
        throw new Error(`Unknown wire Ty atom ${s.val}`);
    }
  }
  const items = expectList(s);
  if (items.length === 0) throw new Error('Empty wire Ty list');
  const tag = expectAtom(items[0]);
  switch (tag) {
    case 'sing-str':
      return { tag: 'sing-str', key: decodeColKeyFromSExp(items[1]) };
    case 'tvar':
      return { tag: 'tvar', idx: expectNat(items[1]) };
    case 'arrow':
      return {
        tag: 'arrow',
        params: expectList(items[1]).map(decodeTyFromSExp),
        ret: decodeTyFromSExp(items[2]),
      };
    case 'meth':
      if (items.length === 4) {
        return {
          tag: 'meth',
          selfTy: decodeTyFromSExp(items[1]),
          fnTy: { tag: 'arrow', params: expectList(items[2]).map(decodeTyFromSExp), ret: decodeTyFromSExp(items[3]) },
        };
      }
      return { tag: 'meth', selfTy: decodeTyFromSExp(items[1]), fnTy: decodeTyFromSExp(items[2]) };
    case 'forall':
      return { tag: 'forall', body: decodeTyFromSExp(items[1]) };
    case 'forall-key':
      return {
        tag: 'forall-key',
        avoid: expectList(items[1]).map(decodeColKeyFromSExp),
        body: decodeTyFromSExp(items[2]),
      };
    case 'forall-row':
      return {
        tag: 'forall-row',
        avoid: expectList(items[1]).map(decodeColKeyFromSExp),
        body: decodeTyFromSExp(items[2]),
      };
    case 'mu':
      return { tag: 'mu', body: decodeTyFromSExp(items[1]) };
    case 'tuple':
      return { tag: 'tuple', elems: expectList(items[1]).map(decodeTyFromSExp) };
    case 'record': {
      const fields: RecordFieldTy[] = expectList(items[1]).map((f) => {
        const pair = expectList(f);
        return { name: expectStr(pair[0]), ty: decodeTyFromSExp(pair[1]) };
      });
      return { tag: 'record', fields };
    }
    case 'open-rec':
      return { tag: 'open-rec', schema: decodeSchemaFromSExp(items[1]) };
    case 'table':
      return { tag: 'table', schema: decodeSchemaFromSExp(items[1]) };
    case 'row':
      return { tag: 'row', schema: decodeSchemaFromSExp(items[1]) };
    case 'ref':
      return { tag: 'ref', ty: decodeTyFromSExp(items[1]) };
    case 'raw-array':
      return { tag: 'raw-array', ty: decodeTyFromSExp(items[1]) };
    case 'data': {
      const adtId = expectNat(items[1]);
      const args: DataTypeArg[] = expectList(items[2]).map((a) => {
        const pair = expectList(a);
        return { variance: decodeVarianceFromSExp(pair[0]), ty: decodeTyFromSExp(pair[1]) };
      });
      return { tag: 'data', adtId, args };
    }
    case 'refine': {
      const refineId = expectNat(items[1]);
      const args: DataTypeArg[] = expectList(items[2]).map((a) => {
        const pair = expectList(a);
        return { variance: decodeVarianceFromSExp(pair[0]), ty: decodeTyFromSExp(pair[1]) };
      });
      const valArgs = expectList(items[3]).map(decodeValIndexFromSExp);
      const unfolded = decodeTyFromSExp(items[4]);
      return { tag: 'refine', refineId, args, valArgs, unfolded };
    }
    case 'union':
      return { tag: 'union', left: decodeTyFromSExp(items[1]), right: decodeTyFromSExp(items[2]) };
    default:
      throw new Error(`Unknown wire Ty tag ${tag}`);
  }
}

function decodePolyBinderFromSExp(s: WireSExp): PolyBinder {
  if (s.kind === 'atom' && s.val === 'pb-ty') return { tag: 'ty' };
  const items = expectList(s);
  if (items.length === 2) {
    const tag = expectAtom(items[0]);
    if (tag === 'pb-key') return { tag: 'key', avoid: expectList(items[1]).map(decodeColKeyFromSExp) };
    if (tag === 'pb-row') return { tag: 'row', avoid: expectList(items[1]).map(decodeColKeyFromSExp) };
  }
  throw new Error('Malformed wire PolyBinder');
}

function decodePolyArgFromSExp(s: WireSExp): PolyArg {
  if (s.kind === 'list' && s.items.length === 2 && s.items[0].kind === 'atom') {
    const tag = s.items[0].val;
    if (tag === 'pa-ty') return { tag: 'ty', ty: decodeTyFromSExp(s.items[1]) };
    if (tag === 'pa-key') return { tag: 'key', key: decodeColKeyFromSExp(s.items[1]) };
    if (tag === 'pa-row') return { tag: 'row', schema: decodeSchemaFromSExp(s.items[1]) };
  }
  return { tag: 'ty', ty: decodeTyFromSExp(s) };
}

function decodeFixSigFromSExp(s: WireSExp): FixSig {
  const items = expectList(s);
  if (items.length === 3) {
    if (items[0].kind === 'atom') {
      const ar = expectNat(items[0]);
      return {
        ...(ar > 0 ? { tyArity: ar } : {}),
        params: expectList(items[1]).map(decodeTyFromSExp),
        ret: decodeTyFromSExp(items[2]),
      };
    }
    const pbs = expectList(items[0]).map(decodePolyBinderFromSExp);
    const allTy = pbs.every((b) => b.tag === 'ty');
    return {
      ...(allTy && pbs.length > 0 ? { tyArity: pbs.length } : {}),
      ...(!allTy && pbs.length > 0 ? { binders: pbs } : {}),
      params: expectList(items[1]).map(decodeTyFromSExp),
      ret: decodeTyFromSExp(items[2]),
    };
  }
  if (items.length === 2) {
    return {
      params: expectList(items[0]).map(decodeTyFromSExp),
      ret: decodeTyFromSExp(items[1]),
    };
  }
  throw new Error('Malformed wire FixSig');
}

function decodeLitFromSExp(s: WireSExp): Lit {
  const items = expectList(s);
  const tag = expectAtom(items[0]);
  if (tag === 'lnum') {
    const nv = expectList(items[1]);
    const ntag = expectAtom(nv[0]);
    if (ntag === 'exact') {
      return { tag: 'num', val: { tag: 'exact', num: BigInt(expectAtom(nv[1])), den: BigInt(expectAtom(nv[2])) } };
    }
    if (ntag === 'rough') {
      return { tag: 'num', val: { tag: 'rough', bits: BigInt(expectAtom(nv[1])) } };
    }
    throw new Error(`Unknown wire NumVal tag ${ntag}`);
  }
  if (tag === 'lstr') return { tag: 'str', val: expectStr(items[1]) };
  if (tag === 'lbool') return { tag: 'bool', val: expectBool(items[1]) };
  if (tag === 'lnothing') return { tag: 'nothing' };
  throw new Error(`Unknown wire Lit tag ${tag}`);
}

function decodeGroundTagFromSExp(s: WireSExp): GroundTag {
  if (s.kind === 'atom') {
    if (s.val === 'num' || s.val === 'str' || s.val === 'bool' || s.val === 'nothing') {
      return { kind: s.val };
    }
  }
  const items = expectList(s);
  if (items.length === 2 && expectAtom(items[0]) === 'adt0') {
    return { kind: 'adt0', adtId: expectNat(items[1]) };
  }
  throw new Error('Malformed wire GroundTag');
}

function decodeRecordFieldsFromSExp(s: WireSExp): RecordFieldExpr[] {
  return expectList(s).map((f) => {
    const pair = expectList(f);
    return { name: expectStr(pair[0]), expr: decodeExprFromSExp(pair[1]) };
  });
}

export function decodeExprFromSExp(s: WireSExp): Expr {
  const items = expectList(s);
  if (items.length === 0) throw new Error('Empty wire Expr list');
  const tag = expectAtom(items[0]);
  switch (tag) {
    case 'bvar':
      return { tag: 'bvar', idx: expectNat(items[1]) };
    case 'gvar':
      return { tag: 'gvar', idx: expectNat(items[1]) };
    case 'lit':
      return { tag: 'lit', lit: decodeLitFromSExp(items[1]) };
    case 'lam':
      return {
        tag: 'lam',
        params: expectList(items[1]).map(decodeTyFromSExp),
        body: decodeExprFromSExp(items[2]),
      };
    case 'rec-lam':
      return {
        tag: 'rec-lam',
        sigs: expectList(items[1]).map(decodeFixSigFromSExp),
        bodies: expectList(items[2]).map(decodeExprFromSExp),
        idx: expectNat(items[3]),
        polyArgs: items.length >= 5 ? expectList(items[4]).map(decodePolyArgFromSExp) : [],
      };
    case 'letrec':
      return {
        tag: 'letrec',
        sigs: expectList(items[1]).map(decodeFixSigFromSExp),
        bodies: expectList(items[2]).map(decodeExprFromSExp),
        body: decodeExprFromSExp(items[3]),
      };
    case 'meth-val':
      if (items.length === 4) {
        return {
          tag: 'meth-val',
          selfTy: decodeTyFromSExp(items[1]),
          fnBody: {
            tag: 'lam',
            params: expectList(items[2]).map(decodeTyFromSExp),
            body: decodeExprFromSExp(items[3]),
          },
        };
      }
      return { tag: 'meth-val', selfTy: decodeTyFromSExp(items[1]), fnBody: decodeExprFromSExp(items[2]) };
    case 'inst-fields': {
      const insts: FieldPolyInst[] = expectList(items[2]).map((fi) => {
        const parts = expectList(fi);
        return {
          name: expectStr(parts[0]),
          polyArgs: expectList(parts[1]).map(decodePolyArgFromSExp),
          params: expectList(parts[2]).map(decodeTyFromSExp),
        };
      });
      return { tag: 'inst-fields', expr: decodeExprFromSExp(items[1]), insts };
    }
    case 'ty-lam':
      return { tag: 'ty-lam', body: decodeExprFromSExp(items[1]) };
    case 'ty-app':
      return { tag: 'ty-app', expr: decodeExprFromSExp(items[1]), ty: decodeTyFromSExp(items[2]) };
    case 'key-lam':
      return {
        tag: 'key-lam',
        avoid: expectList(items[1]).map(decodeColKeyFromSExp),
        body: decodeExprFromSExp(items[2]),
      };
    case 'key-app':
      return { tag: 'key-app', expr: decodeExprFromSExp(items[1]), key: decodeColKeyFromSExp(items[2]) };
    case 'row-lam':
      return {
        tag: 'row-lam',
        avoid: expectList(items[1]).map(decodeColKeyFromSExp),
        body: decodeExprFromSExp(items[2]),
      };
    case 'row-app':
      return { tag: 'row-app', expr: decodeExprFromSExp(items[1]), schema: decodeSchemaFromSExp(items[2]) };
    case 'fold':
      return { tag: 'fold', ty: decodeTyFromSExp(items[1]), expr: decodeExprFromSExp(items[2]) };
    case 'unfold':
      return { tag: 'unfold', expr: decodeExprFromSExp(items[1]) };
    case 'tuple': {
      const allocId = decodeOptNatFromSExp(items[1]);
      return {
        tag: 'tuple',
        ...(allocId !== undefined ? { allocId } : {}),
        elems: expectList(items[2]).map(decodeExprFromSExp),
      };
    }
    case 'tuple-get':
      return { tag: 'tuple-get', tup: decodeExprFromSExp(items[1]), idx: expectNat(items[2]) };
    case 'record': {
      const allocId = decodeOptNatFromSExp(items[1]);
      return {
        tag: 'record',
        ...(allocId !== undefined ? { allocId } : {}),
        fields: decodeRecordFieldsFromSExp(items[2]),
      };
    }
    case 'rec-extend':
      return {
        tag: 'rec-extend',
        base: decodeExprFromSExp(items[1]),
        updates: decodeRecordFieldsFromSExp(items[2]),
      };
    case 'get-field':
      return { tag: 'get-field', expr: decodeExprFromSExp(items[1]), field: expectStr(items[2]) };
    case 'get-field-direct':
      return { tag: 'get-field-direct', expr: decodeExprFromSExp(items[1]), field: expectStr(items[2]) };
    case 'row-lit': {
      const allocId = decodeOptNatFromSExp(items[1]);
      return {
        tag: 'row-lit',
        ...(allocId !== undefined ? { allocId } : {}),
        fields: decodeRecordFieldsFromSExp(items[2]),
      };
    }
    case 'row-lit1':
      return { tag: 'row-lit1', col: decodeExprFromSExp(items[1]), val: decodeExprFromSExp(items[2]) };
    case 'row-get':
      return { tag: 'row-get', row: decodeExprFromSExp(items[1]), col: decodeExprFromSExp(items[2]) };
    case 'row-has':
      return { tag: 'row-has', row: decodeExprFromSExp(items[1]), col: decodeExprFromSExp(items[2]) };
    case 'row-col-count':
      return { tag: 'row-col-count', row: decodeExprFromSExp(items[1]) };
    case 'row-col-name-n':
      return { tag: 'row-col-name-n', row: decodeExprFromSExp(items[1]), idx: decodeExprFromSExp(items[2]) };
    case 'table-lit': {
      const allocId = decodeOptNatFromSExp(items[1]);
      return {
        tag: 'table-lit',
        ...(allocId !== undefined ? { allocId } : {}),
        cols: expectList(items[2]).map(expectStr),
        colTys: expectList(items[3]).map(decodeTyFromSExp),
        rows: expectList(items[4]).map((r) => expectList(r).map(decodeExprFromSExp)),
      };
    }
    case 'table-empty1':
      return { tag: 'table-empty1', col: decodeExprFromSExp(items[1]), valTy: decodeTyFromSExp(items[2]) };
    case 'table-empty-from-row':
      return { tag: 'table-empty-from-row', row: decodeExprFromSExp(items[1]) };
    case 'table-len':
      return { tag: 'table-len', tbl: decodeExprFromSExp(items[1]) };
    case 'table-col-count':
      return { tag: 'table-col-count', tbl: decodeExprFromSExp(items[1]) };
    case 'table-col-name-n':
      return { tag: 'table-col-name-n', tbl: decodeExprFromSExp(items[1]), idx: decodeExprFromSExp(items[2]) };
    case 'table-row-n':
      return { tag: 'table-row-n', tbl: decodeExprFromSExp(items[1]), idx: decodeExprFromSExp(items[2]) };
    case 'table-cell':
      return {
        tag: 'table-cell',
        tbl: decodeExprFromSExp(items[1]),
        rowIdx: decodeExprFromSExp(items[2]),
        col: decodeExprFromSExp(items[3]),
      };
    case 'table-cell-index':
      return {
        tag: 'table-cell-index',
        tbl: decodeExprFromSExp(items[1]),
        rowIdx: decodeExprFromSExp(items[2]),
        colIdx: decodeExprFromSExp(items[3]),
      };
    case 'table-row':
      return {
        tag: 'table-row',
        tbl: decodeExprFromSExp(items[1]),
        args: expectList(items[2]).map(decodeExprFromSExp),
      };
    case 'table-empty':
      return { tag: 'table-empty', tbl: decodeExprFromSExp(items[1]) };
    case 'table-add-row':
      return { tag: 'table-add-row', tbl: decodeExprFromSExp(items[1]), row: decodeExprFromSExp(items[2]) };
    case 'table-stack':
      return { tag: 'table-stack', t1: decodeExprFromSExp(items[1]), t2: decodeExprFromSExp(items[2]) };
    case 'table-hconcat':
      return { tag: 'table-hconcat', t1: decodeExprFromSExp(items[1]), t2: decodeExprFromSExp(items[2]) };
    case 'table-replace-col':
      return {
        tag: 'table-replace-col',
        tbl: decodeExprFromSExp(items[1]),
        col: decodeExprFromSExp(items[2]),
        valsTbl: decodeExprFromSExp(items[3]),
      };
    case 'table-drop':
      return { tag: 'table-drop', tbl: decodeExprFromSExp(items[1]), col: decodeExprFromSExp(items[2]) };
    case 'table-rename':
      return {
        tag: 'table-rename',
        tbl: decodeExprFromSExp(items[1]),
        oldCol: decodeExprFromSExp(items[2]),
        newCol: decodeExprFromSExp(items[3]),
      };
    case 'table-select':
      return {
        tag: 'table-select',
        tbl: decodeExprFromSExp(items[1]),
        cols: expectList(items[2]).map(decodeExprFromSExp),
      };
    case 'ref-val':
      return { tag: 'ref-val', locIdx: expectNat(items[1]) };
    case 'alloc-ref':
      return { tag: 'alloc-ref', ty: decodeTyFromSExp(items[1]), init: decodeExprFromSExp(items[2]) };
    case 'alloc-uninit':
      return { tag: 'alloc-uninit', ty: decodeTyFromSExp(items[1]) };
    case 'deref':
      return { tag: 'deref', refExpr: decodeExprFromSExp(items[1]) };
    case 'set-ref':
      return { tag: 'set-ref', refExpr: decodeExprFromSExp(items[1]), val: decodeExprFromSExp(items[2]) };
    case 'arr-val':
      return { tag: 'arr-val', locIdx: expectNat(items[1]) };
    case 'raw-array-lit':
      return {
        tag: 'raw-array-lit',
        elemTy: decodeTyFromSExp(items[1]),
        elems: expectList(items[2]).map(decodeExprFromSExp),
      };
    case 'raw-array-of':
      return {
        tag: 'raw-array-of',
        elemTy: decodeTyFromSExp(items[1]),
        init: decodeExprFromSExp(items[2]),
        count: decodeExprFromSExp(items[3]),
      };
    case 'raw-array-get':
      return { tag: 'raw-array-get', arr: decodeExprFromSExp(items[1]), idx: decodeExprFromSExp(items[2]) };
    case 'raw-array-set':
      return {
        tag: 'raw-array-set',
        arr: decodeExprFromSExp(items[1]),
        idx: decodeExprFromSExp(items[2]),
        val: decodeExprFromSExp(items[3]),
      };
    case 'raw-array-len':
      return { tag: 'raw-array-len', arr: decodeExprFromSExp(items[1]) };
    case 'adt-ctor': {
      const allocId = decodeOptNatFromSExp(items[4]);
      return {
        tag: 'adt-ctor',
        adtId: expectNat(items[1]),
        varIdx: expectNat(items[2]),
        tyArgs: expectList(items[3]).map(decodeTyFromSExp),
        ...(allocId !== undefined ? { allocId } : {}),
        args: expectList(items[5]).map(decodeExprFromSExp),
      };
    }
    case 'cases': {
      const branches: CasesBranchExpr[] = expectList(items[5]).map((b) => {
        const pair = expectList(b);
        return { varIdx: expectNat(pair[0]), body: decodeExprFromSExp(pair[1]) };
      });
      let elseBranch: Expr | undefined = undefined;
      if (!(items[6].kind === 'atom' && items[6].val === 'none')) {
        const ebItems = expectList(items[6]);
        if (ebItems.length === 2 && expectAtom(ebItems[0]) === 'some') {
          elseBranch = decodeExprFromSExp(ebItems[1]);
        } else {
          throw new Error('Malformed cases elseBranch');
        }
      }
      return {
        tag: 'cases',
        adtId: expectNat(items[1]),
        tyArgs: expectList(items[2]).map(decodeTyFromSExp),
        retTy: decodeTyFromSExp(items[3]),
        scrut: decodeExprFromSExp(items[4]),
        branches,
        ...(elseBranch !== undefined ? { elseBranch } : {}),
      };
    }
    case 'is-adt':
      return { tag: 'is-adt', adtId: expectNat(items[1]), expr: decodeExprFromSExp(items[2]) };
    case 'is-variant':
      return {
        tag: 'is-variant',
        adtId: expectNat(items[1]),
        varIdx: expectNat(items[2]),
        expr: decodeExprFromSExp(items[3]),
      };
    case 'as-tag':
      return {
        tag: 'as-tag',
        groundTag: decodeGroundTagFromSExp(items[1]),
        scrut: decodeExprFromSExp(items[2]),
        elseBranch: decodeExprFromSExp(items[3]),
      };
    case 'app':
      return {
        tag: 'app',
        fn: decodeExprFromSExp(items[1]),
        args: expectList(items[2]).map(decodeExprFromSExp),
      };
    case 'prim': {
      const primArgs = expectList(items[2]);
      if (primArgs.length === 2) {
        const frames: { prim: PrimName; rhs: WireSExp }[] = [
          { prim: expectAtom(items[1]) as PrimName, rhs: primArgs[1] },
        ];
        let cur = primArgs[0];
        while (
          cur.kind === 'list' &&
          cur.items.length === 3 &&
          cur.items[0].kind === 'atom' &&
          cur.items[0].val === 'prim' &&
          cur.items[1].kind === 'atom' &&
          cur.items[2].kind === 'list' &&
          cur.items[2].items.length === 2
        ) {
          frames.push({ prim: cur.items[1].val as PrimName, rhs: cur.items[2].items[1] });
          cur = cur.items[2].items[0];
        }
        let acc = decodeExprFromSExp(cur);
        for (let i = frames.length - 1; i >= 0; i--) {
          acc = { tag: 'prim', prim: frames[i].prim, args: [acc, decodeExprFromSExp(frames[i].rhs)] };
        }
        return acc;
      }
      return {
        tag: 'prim',
        prim: expectAtom(items[1]) as PrimName,
        args: primArgs.map(decodeExprFromSExp),
      };
    }
    case 'eq-step':
      return {
        tag: 'eq-step',
        eqStepAdtId: expectNat(items[1]),
        eqResAdtId: expectNat(items[2]),
        eqModeAdtId: expectNat(items[3]),
        args: expectList(items[4]).map(decodeExprFromSExp),
      };
    case 'let':
    case 'seq': {
      const frames: (
        | { kind: 'let'; ty: Ty; val: Expr }
        | { kind: 'seq'; first: Expr }
      )[] = [];
      let cur: WireSExp = s;
      while (cur.kind === 'list' && cur.items.length >= 3 && cur.items[0].kind === 'atom') {
        const h = cur.items[0].val;
        if (h === 'let' && cur.items.length === 4) {
          frames.push({ kind: 'let', ty: decodeTyFromSExp(cur.items[1]), val: decodeExprFromSExp(cur.items[2]) });
          cur = cur.items[3];
        } else if (h === 'seq' && cur.items.length === 3) {
          frames.push({ kind: 'seq', first: decodeExprFromSExp(cur.items[1]) });
          cur = cur.items[2];
        } else {
          break;
        }
      }
      let acc = decodeExprFromSExp(cur);
      for (let i = frames.length - 1; i >= 0; i--) {
        const f = frames[i];
        acc =
          f.kind === 'let'
            ? { tag: 'let', ty: f.ty, val: f.val, body: acc }
            : { tag: 'seq', first: f.first, second: acc };
      }
      return acc;
    }
    case 'if': {
      const frames: { cond: Expr; thenBranch: Expr }[] = [];
      let cur: WireSExp = s;
      while (
        cur.kind === 'list' &&
        cur.items.length === 4 &&
        cur.items[0].kind === 'atom' &&
        cur.items[0].val === 'if'
      ) {
        frames.push({ cond: decodeExprFromSExp(cur.items[1]), thenBranch: decodeExprFromSExp(cur.items[2]) });
        cur = cur.items[3];
      }
      let acc = decodeExprFromSExp(cur);
      for (let i = frames.length - 1; i >= 0; i--) {
        acc = { tag: 'if', cond: frames[i].cond, thenBranch: frames[i].thenBranch, elseBranch: acc };
      }
      return acc;
    }
    case 'sub':
      return { tag: 'sub', expr: decodeExprFromSExp(items[1]), ty: decodeTyFromSExp(items[2]) };
    case 'try-catch':
      return { tag: 'try-catch', body: decodeExprFromSExp(items[1]), handler: decodeExprFromSExp(items[2]) };
    case 'raise':
      return { tag: 'raise', expr: decodeExprFromSExp(items[1]) };
    case 'refine-cast':
      return {
        tag: 'refine-cast',
        ty: decodeTyFromSExp(items[1]),
        label: expectStr(items[2]),
        val: decodeExprFromSExp(items[3]),
        cond: decodeExprFromSExp(items[4]),
      };
    default:
      throw new Error(`Unknown wire Expr tag ${tag}`);
  }
}

function decodeValPredArgFromSExp(s: WireSExp): WireValPredArg {
  if (s.kind === 'atom' && s.val === 'va-unres') return { kind: 'unres' };
  const items = expectList(s);
  if (items.length === 2) {
    const tag = expectAtom(items[0]);
    if (tag === 'va-local') return { kind: 'local', idx: expectNat(items[1]) };
    if (tag === 'va-global') return { kind: 'global', defIdx: expectNat(items[1]) };
  }
  throw new Error('Malformed wire ValPredArg');
}

function decodeValPredSpecFromSExp(s: WireSExp): WireValPredSpec {
  if (s.kind === 'atom') {
    switch (s.val) {
      case 'vp-any':
        return { kind: 'anyVal' };
      case 'vp-num':
        return { kind: 'num' };
      case 'vp-str':
        return { kind: 'str' };
      case 'vp-bool':
        return { kind: 'bool' };
      case 'vp-nothing':
        return { kind: 'nothing' };
      default:
        throw new Error(`Unknown wire ValPredSpec atom ${s.val}`);
    }
  }
  const items = expectList(s);
  const tag = expectAtom(items[0]);
  switch (tag) {
    case 'vp-list':
      return {
        kind: 'list',
        adtId: expectNat(items[1]),
        elemTy: decodeTyFromSExp(items[2]),
        elemPred: decodeValPredSpecFromSExp(items[3]),
      };
    case 'vp-adt':
      return {
        kind: 'adtOther',
        adtId: expectNat(items[1]),
        erasedTy: decodeTyFromSExp(items[2]),
        argPreds: expectList(items[3]).map(decodeValPredSpecFromSExp),
      };
    case 'vp-rec':
      return {
        kind: 'record',
        fields: expectList(items[1]).map((f) => {
          const pair = expectList(f);
          return { name: expectStr(pair[0]), pred: decodeValPredSpecFromSExp(pair[1]) };
        }),
      };
    case 'vp-rec-seed':
      return {
        kind: 'recordSeedOnly',
        preds: expectList(items[1]).map(decodeValPredSpecFromSExp),
      };
    case 'vp-refine': {
      const predDefIdx = decodeOptNatFromSExp(items[2]);
      return {
        kind: 'refine',
        base: decodeValPredSpecFromSExp(items[1]),
        ...(predDefIdx !== undefined ? { predDefIdx } : {}),
        tyArgs: expectList(items[3]).map(decodeTyFromSExp),
        valArgs: expectList(items[4]).map(decodeValPredArgFromSExp),
      };
    }
    default:
      throw new Error(`Unknown wire ValPredSpec tag ${tag}`);
  }
}

function decodeVcBinderFromSExp(s: WireSExp): WireVcBinderEntry {
  const items = expectList(s);
  if (items.length !== 5 || expectAtom(items[0]) !== 'vc-binder') {
    throw new Error('Malformed vc-binder');
  }
  const rawName = decodeOptStrFromSExp(items[1]);
  const isPolyOrRef = expectBool(items[2]);
  const predSpec = decodeValPredSpecFromSExp(items[3]);
  let letRhs: Expr | undefined = undefined;
  if (!(items[4].kind === 'atom' && items[4].val === 'none')) {
    const rhsItems = expectList(items[4]);
    if (rhsItems.length === 2 && expectAtom(rhsItems[0]) === 'some') {
      letRhs = decodeExprFromSExp(rhsItems[1]);
    } else {
      throw new Error('Malformed vc-binder letRhs');
    }
  }
  return {
    rawName,
    isPolyOrRef,
    predSpec,
    ...(letRhs !== undefined ? { letRhs } : {}),
  };
}

function decodeVcPathFactFromSExp(s: WireSExp): WireVcPathFact {
  const items = expectList(s);
  const tag = expectAtom(items[0]);
  if (tag === 'pf-if' && items.length === 3) {
    return {
      kind: 'if-cond',
      polarity: expectBool(items[1]),
      condExpr: decodeExprFromSExp(items[2]),
    };
  }
  if (tag === 'pf-cases' && items.length === 6) {
    return {
      kind: 'cases-match',
      scrutExpr: decodeExprFromSExp(items[1]),
      adtId: expectNat(items[2]),
      varIdx: expectNat(items[3]),
      tyArgs: expectList(items[4]).map(decodeTyFromSExp),
      fieldLocalIdxs: expectList(items[5]).map(expectNat),
    };
  }
  throw new Error(`Malformed vc path fact ${tag}`);
}

function decodeAstPathFromSExp(s: WireSExp): AstPath {
  return expectList(s).map(expectNat);
}

function decodeVcItemFromSExp(s: WireSExp): WireGeneratedVcItem {
  const items = expectList(s);
  if (items.length !== 10 || expectAtom(items[0]) !== 'vc-item') {
    throw new Error('Malformed vc-item');
  }
  return {
    siteId: expectNat(items[1]),
    vcHash: expectStr(items[2]),
    leanModuleName: expectStr(items[3]),
    leanVcSource: expectStr(items[4]),
    isPredicateStoreFree: expectBool(items[5]),
    binders: expectList(items[6]).map(decodeVcBinderFromSExp),
    pathFacts: expectList(items[7]).map(decodeVcPathFactFromSExp),
    valExpr: decodeExprFromSExp(items[8]),
    condOnBvar0Expr: decodeExprFromSExp(items[9]),
  };
}

export function decodeVcGenResponse(
  raw: string
): { readonly ok: true; readonly output: WireVcGenOutput } | { readonly ok: false; readonly error: string } {
  const s = parseWireSExp(raw);
  if (s.kind !== 'list' || s.items.length === 0 || s.items[0].kind !== 'atom') {
    return { ok: false, error: raw };
  }
  const head = s.items[0].val;
  if (head === 'vc-ok' && s.items.length === 4) {
    const vcs = expectList(s.items[1]).map(decodeVcItemFromSExp);
    const elidedSiteIds = expectList(s.items[2]).map(expectNat);
    const elidedCastPaths = expectList(s.items[3]).map(decodeAstPathFromSExp);
    return {
      ok: true,
      output: {
        vcs,
        elidedSiteIds,
        elidedCastPaths,
      },
    };
  }
  if ((head === 'err' || head === 'parse-err') && s.items.length === 2 && s.items[1].kind === 'str') {
    return { ok: false, error: s.items[1].val };
  }
  return { ok: false, error: raw };
}
