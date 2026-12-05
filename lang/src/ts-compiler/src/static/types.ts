import {
  AdtDecl,
  DataTypeArg,
  RecordFieldTy,
  Ty,
  Variance,
  tyArrow,
  tyData,
  tyForall,
  tyMeth,
  tyMu,
  tyRecord,
  tyTuple,
  tyUnion,
  tyVar,
} from './ir';

export function liftTyRen(k: number, rho: (i: number) => number): (i: number) => number {
  return (i: number) => (i < k ? i : k + rho(i - k));
}

export function renameTy(rho: (i: number) => number, t: Ty): Ty {
  switch (t.tag) {
    case 'num':
    case 'str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
      return t;
    case 'tvar':
      return tyVar(rho(t.idx));
    case 'arrow':
      return tyArrow(t.params.map((p) => renameTy(rho, p)), renameTy(rho, t.ret));
    case 'meth':
      return tyMeth(
        renameTy(rho, t.selfTy),
        t.params.map((p) => renameTy(rho, p)),
        renameTy(rho, t.ret)
      );
    case 'forall':
      return tyForall(renameTy(liftTyRen(1, rho), t.body));
    case 'mu':
      return tyMu(renameTy(liftTyRen(1, rho), t.body));
    case 'tuple':
      return tyTuple(t.elems.map((e) => renameTy(rho, e)));
    case 'record':
      return tyRecord(t.fields.map((f) => ({ name: f.name, ty: renameTy(rho, f.ty) })));
    case 'data':
      return tyData(
        t.adtId,
        t.args.map((a) => ({ variance: a.variance, ty: renameTy(rho, a.ty) }))
      );
    case 'union':
      return tyUnion(renameTy(rho, t.left), renameTy(rho, t.right));
  }
}

export function shiftTy(n: number, t: Ty): Ty {
  if (n === 0) return t;
  return renameTy((i) => i + n, t);
}

export function liftTySubst(k: number, sigma: (i: number) => Ty): (i: number) => Ty {
  return (i: number) => (i < k ? tyVar(i) : shiftTy(k, sigma(i - k)));
}

export function substTy(sigma: (i: number) => Ty, t: Ty): Ty {
  switch (t.tag) {
    case 'num':
    case 'str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
      return t;
    case 'tvar':
      return sigma(t.idx);
    case 'arrow':
      return tyArrow(t.params.map((p) => substTy(sigma, p)), substTy(sigma, t.ret));
    case 'meth':
      return tyMeth(
        substTy(sigma, t.selfTy),
        t.params.map((p) => substTy(sigma, p)),
        substTy(sigma, t.ret)
      );
    case 'forall':
      return tyForall(substTy(liftTySubst(1, sigma), t.body));
    case 'mu':
      return tyMu(substTy(liftTySubst(1, sigma), t.body));
    case 'tuple':
      return tyTuple(t.elems.map((e) => substTy(sigma, e)));
    case 'record':
      return tyRecord(t.fields.map((f) => ({ name: f.name, ty: substTy(sigma, f.ty) })));
    case 'data':
      return tyData(
        t.adtId,
        t.args.map((a) => ({ variance: a.variance, ty: substTy(sigma, a.ty) }))
      );
    case 'union':
      return tyUnion(substTy(sigma, t.left), substTy(sigma, t.right));
  }
}

export function substTyList(ts: readonly Ty[], t: Ty): Ty {
  if (ts.length === 0) return t;
  return substTy((i) => (i < ts.length ? ts[i] : tyVar(i - ts.length)), t);
}

export function substTy0(u: Ty, t: Ty): Ty {
  return substTyList([u], t);
}

export function wrapForall(n: number, t: Ty): Ty {
  let acc = t;
  for (let i = 0; i < n; i++) {
    acc = tyForall(acc);
  }
  return acc;
}

export function unfoldMu(t: Ty): Ty {
  if (t.tag !== 'mu') return t;
  return substTy0(t, t.body);
}

export function tyEq(a: Ty, b: Ty): boolean {
  if (a.tag !== b.tag) return false;
  switch (a.tag) {
    case 'num':
    case 'str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
      return true;
    case 'tvar':
      return a.idx === (b as Extract<Ty, { tag: 'tvar' }>).idx;
    case 'arrow': {
      const ba = b as Extract<Ty, { tag: 'arrow' }>;
      if (a.params.length !== ba.params.length) return false;
      for (let i = 0; i < a.params.length; i++) {
        if (!tyEq(a.params[i], ba.params[i])) return false;
      }
      return tyEq(a.ret, ba.ret);
    }
    case 'meth': {
      const bm = b as Extract<Ty, { tag: 'meth' }>;
      if (!tyEq(a.selfTy, bm.selfTy) || a.params.length !== bm.params.length) return false;
      for (let i = 0; i < a.params.length; i++) {
        if (!tyEq(a.params[i], bm.params[i])) return false;
      }
      return tyEq(a.ret, bm.ret);
    }
    case 'forall':
      return tyEq(a.body, (b as Extract<Ty, { tag: 'forall' }>).body);
    case 'mu':
      return tyEq(a.body, (b as Extract<Ty, { tag: 'mu' }>).body);
    case 'tuple': {
      const bt = b as Extract<Ty, { tag: 'tuple' }>;
      if (a.elems.length !== bt.elems.length) return false;
      for (let i = 0; i < a.elems.length; i++) {
        if (!tyEq(a.elems[i], bt.elems[i])) return false;
      }
      return true;
    }
    case 'record': {
      const br = b as Extract<Ty, { tag: 'record' }>;
      if (a.fields.length !== br.fields.length) return false;
      for (let i = 0; i < a.fields.length; i++) {
        if (a.fields[i].name !== br.fields[i].name || !tyEq(a.fields[i].ty, br.fields[i].ty)) {
          return false;
        }
      }
      return true;
    }
    case 'data': {
      const bd = b as Extract<Ty, { tag: 'data' }>;
      if (a.adtId !== bd.adtId || a.args.length !== bd.args.length) return false;
      for (let i = 0; i < a.args.length; i++) {
        if (a.args[i].variance !== bd.args[i].variance || !tyEq(a.args[i].ty, bd.args[i].ty)) {
          return false;
        }
      }
      return true;
    }
    case 'union': {
      const bu = b as Extract<Ty, { tag: 'union' }>;
      return tyEq(a.left, bu.left) && tyEq(a.right, bu.right);
    }
  }
}

export function lookupRecordField(fields: readonly RecordFieldTy[], name: string): Ty | undefined {
  for (const f of fields) {
    if (f.name === name) return f.ty;
  }
  return undefined;
}

export function noSurfaceMeth(t: Ty): boolean {
  if (t.tag === 'meth') return false;
  if (t.tag === 'union') return noSurfaceMeth(t.left) && noSurfaceMeth(t.right);
  return true;
}

function collectMethCandidates(t: Ty): Extract<Ty, { tag: 'meth' }>[] {
  if (t.tag === 'meth') return [t];
  return [];
}

function collectMuCandidatesFromSelf(selfTy: Ty): Extract<Ty, { tag: 'mu' }>[] {
  const out: Extract<Ty, { tag: 'mu' }>[] = [];
  function walk(t: Ty): void {
    if (t.tag === 'mu') {
      out.push(t);
    } else if (t.tag === 'union') {
      walk(t.left);
      walk(t.right);
    }
  }
  walk(selfTy);
  return out;
}

function validSelfCheck(recTy: Ty, selfTy: Ty): boolean {
  if (isSubtype(recTy, selfTy)) return true;
  const mus = collectMuCandidatesFromSelf(selfTy);
  for (const m of mus) {
    if (isSubtype(m, selfTy) && isSubtype(recTy, substTy0(m, m.body))) {
      return true;
    }
  }
  return false;
}

export function isSubtype(s: Ty, t: Ty): boolean {
  if (tyEq(s, t)) return true;
  if (s.tag === 'bot') return true;
  if (s.tag === 'union') {
    return isSubtype(s.left, t) && isSubtype(s.right, t);
  }
  if (t.tag === 'top') return true;
  if (t.tag === 'union') {
    return isSubtype(s, t.left) || isSubtype(s, t.right);
  }
  if (s.tag === 'tvar' && t.tag === 'tvar') {
    return s.idx === t.idx;
  }
  if (s.tag === 'arrow' && t.tag === 'arrow') {
    if (s.params.length !== t.params.length) return false;
    for (let i = 0; i < s.params.length; i++) {
      if (!isSubtype(t.params[i], s.params[i])) return false;
    }
    return isSubtype(s.ret, t.ret);
  }
  if (s.tag === 'meth' && t.tag === 'meth') {
    if (s.params.length !== t.params.length) return false;
    if (!isSubtype(t.selfTy, s.selfTy)) return false;
    for (let i = 0; i < s.params.length; i++) {
      if (!isSubtype(t.params[i], s.params[i])) return false;
    }
    return isSubtype(s.ret, t.ret);
  }
  if (s.tag === 'forall' && t.tag === 'forall') {
    return isSubtype(s.body, t.body);
  }
  if (s.tag === 'mu' && t.tag === 'mu') {
    return tyEq(s.body, t.body);
  }
  if (s.tag === 'tuple' && t.tag === 'tuple') {
    if (s.elems.length !== t.elems.length) return false;
    for (let i = 0; i < s.elems.length; i++) {
      if (!isSubtype(s.elems[i], t.elems[i])) return false;
    }
    return true;
  }
  if (s.tag === 'data' && t.tag === 'data') {
    if (s.adtId !== t.adtId || s.args.length !== t.args.length) return false;
    for (let i = 0; i < s.args.length; i++) {
      const sa: DataTypeArg = s.args[i];
      const ta: DataTypeArg = t.args[i];
      if (sa.variance !== ta.variance) return false;
      switch (sa.variance) {
        case 'bivar':
          break;
        case 'cov':
          if (!isSubtype(sa.ty, ta.ty)) return false;
          break;
        case 'contra':
          if (!isSubtype(ta.ty, sa.ty)) return false;
          break;
        case 'inv':
          if (!isSubtype(sa.ty, ta.ty) || !isSubtype(ta.ty, sa.ty)) return false;
          break;
      }
    }
    return true;
  }
  if (s.tag === 'record' && t.tag === 'record') {
    for (const tf of t.fields) {
      const sfTy = lookupRecordField(s.fields, tf.name);
      if (sfTy === undefined) return false;
      if (isSubtype(sfTy, tf.ty)) continue;
      const meths = collectMethCandidates(sfTy);
      let erasedOk = false;
      for (const m of meths) {
        if (validSelfCheck(s, m.selfTy) && isSubtype(tyArrow(m.params, m.ret), tf.ty)) {
          erasedOk = true;
          break;
        }
      }
      if (!erasedOk) return false;
    }
    return true;
  }
  return s.tag === t.tag && (s.tag === 'num' || s.tag === 'str' || s.tag === 'bool' || s.tag === 'nothing');
}

export function formatTy(t: Ty, adts?: readonly AdtDecl[]): string {
  switch (t.tag) {
    case 'num': return 'Number';
    case 'str': return 'String';
    case 'bool': return 'Boolean';
    case 'nothing': return 'Nothing';
    case 'top': return 'Any';
    case 'bot': return 'Bot';
    case 'tvar': return `'t${t.idx}`;
    case 'arrow':
      return `(${t.params.map((p) => formatTy(p, adts)).join(', ')} -> ${formatTy(t.ret, adts)})`;
    case 'meth':
      return `method(${[formatTy(t.selfTy, adts), ...t.params.map((p) => formatTy(p, adts))].join(', ')} -> ${formatTy(t.ret, adts)})`;
    case 'forall':
      return `forall(${formatTy(t.body, adts)})`;
    case 'mu':
      return `mu(${formatTy(t.body, adts)})`;
    case 'tuple':
      return `{ ${t.elems.map((e) => formatTy(e, adts)).join('; ')} }`;
    case 'record':
      return `{ ${t.fields.map((f) => `${f.name} :: ${formatTy(f.ty, adts)}`).join(', ')} }`;
    case 'data': {
      const base = adts && t.adtId < adts.length ? adts[t.adtId].name : `Adt#${t.adtId}`;
      if (t.args.length === 0) return base;
      return `${base}<${t.args.map((a) => formatTy(a.ty, adts)).join(', ')}>`;
    }
    case 'union':
      return `Union<${formatTy(t.left, adts)}, ${formatTy(t.right, adts)}>`;
  }
}

function joinVariance(a: Variance, b: Variance): Variance {
  if (a === b) return a;
  if (a === 'bivar') return b;
  if (b === 'bivar') return a;
  return 'inv';
}

function composePolarity(pol: 1 | -1 | 0, v: Variance): 1 | -1 | 0 | null {
  if (v === 'bivar') return null;
  if (pol === 0 || v === 'inv') return 0;
  if (v === 'cov') return pol;
  return pol === 1 ? -1 : 1;
}

export function computeAdtVariances(
  selfAdtId: number,
  numParams: number,
  variantFieldTys: readonly Ty[],
  knownAdts: readonly AdtDecl[]
): Variance[] {
  if (numParams === 0) return [];
  let current: Variance[] = new Array(numParams).fill('bivar');
  for (let iter = 0; iter < numParams * 2 + 2; iter++) {
    const next: Variance[] = new Array(numParams).fill('bivar');
    const visit = (t: Ty, pol: 1 | -1 | 0, depth: number): void => {
      switch (t.tag) {
        case 'num':
        case 'str':
        case 'bool':
        case 'nothing':
        case 'top':
        case 'bot':
          return;
        case 'tvar': {
          if (t.idx >= depth && t.idx - depth < numParams) {
            const pIdx = t.idx - depth;
            const add: Variance = pol === 1 ? 'cov' : pol === -1 ? 'contra' : 'inv';
            next[pIdx] = joinVariance(next[pIdx], add);
          }
          return;
        }
        case 'arrow': {
          const domPol: 1 | -1 | 0 = pol === 0 ? 0 : pol === 1 ? -1 : 1;
          for (const p of t.params) visit(p, domPol, depth);
          visit(t.ret, pol, depth);
          return;
        }
        case 'meth': {
          const domPol: 1 | -1 | 0 = pol === 0 ? 0 : pol === 1 ? -1 : 1;
          visit(t.selfTy, domPol, depth);
          for (const p of t.params) visit(p, domPol, depth);
          visit(t.ret, pol, depth);
          return;
        }
        case 'forall':
          visit(t.body, pol, depth + 1);
          return;
        case 'mu':
          visit(t.body, 0, depth + 1);
          return;
        case 'tuple':
          for (const e of t.elems) visit(e, pol, depth);
          return;
        case 'record':
          for (const f of t.fields) visit(f.ty, pol, depth);
          return;
        case 'union':
          visit(t.left, pol, depth);
          visit(t.right, pol, depth);
          return;
        case 'data': {
          const vars =
            t.adtId === selfAdtId
              ? current
              : t.adtId < knownAdts.length
              ? knownAdts[t.adtId].variances
              : undefined;
          for (let j = 0; j < t.args.length; j++) {
            const v = vars && j < vars.length ? vars[j] : 'inv';
            const childPol = composePolarity(pol, v);
            if (childPol !== null) {
              visit(t.args[j].ty, childPol, depth);
            }
          }
          return;
        }
      }
    };
    for (const ft of variantFieldTys) {
      visit(ft, 1, 0);
    }
    let changed = false;
    for (let i = 0; i < numParams; i++) {
      if (next[i] !== current[i]) {
        changed = true;
        break;
      }
    }
    current = next;
    if (!changed) break;
  }
  return current;
}
