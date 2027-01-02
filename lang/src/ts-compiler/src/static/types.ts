import {
  AdtDecl,
  ColKey,
  DataTypeArg,
  PolyArg,
  PolyBinder,
  RecordFieldTy,
  RowTail,
  Schema,
  SchemaEntry,
  Ty,
  ValIndex,
  Variance,
  colKeyLit,
  colKeyVar,
  tyArrow,
  tyData,
  tyForall,
  tyForallKey,
  tyForallRow,
  tyMeth,
  tyMu,
  tyOpenRec,
  tyRawArray,
  tyRecord,
  tyRef,
  tyRefine,
  tyRow,
  tySingStr,
  tyTable,
  tyTuple,
  tyUnion,
  tyVar,
} from './ir';

export function liftTyRen(k: number, rho: (i: number) => number): (i: number) => number {
  return (i: number) => (i < k ? i : k + rho(i - k));
}

export function renameColKey(rhoK: (i: number) => number, k: ColKey): ColKey {
  if (k.tag === 'lit') return k;
  return colKeyVar(rhoK(k.idx));
}

export function renameColKeyList(rhoK: (i: number) => number, ks: readonly ColKey[]): ColKey[] {
  return ks.map((k) => renameColKey(rhoK, k));
}

export function shiftKey(n: number, k: ColKey): ColKey {
  if (n === 0) return k;
  return renameColKey((i) => i + n, k);
}

export function shiftKeyList(n: number, ks: readonly ColKey[]): ColKey[] {
  if (n === 0) return [...ks];
  return renameColKeyList((i) => i + n, ks);
}

export function renameAllRowTail(
  rhoT: (i: number) => number,
  rhoK: (i: number) => number,
  rhoR: (i: number) => number,
  tl: RowTail
): RowTail {
  switch (tl.tag) {
    case 'closed':
      return tl;
    case 'slush':
      return { tag: 'slush', ty: renameAll(rhoT, rhoK, rhoR, tl.ty) };
    case 'rvar':
      return { tag: 'rvar', idx: rhoR(tl.idx) };
  }
}

export function renameAllSchema(
  rhoT: (i: number) => number,
  rhoK: (i: number) => number,
  rhoR: (i: number) => number,
  s: Schema
): Schema {
  return {
    entries: s.entries.map((e) => ({
      key: renameColKey(rhoK, e.key),
      ty: renameAll(rhoT, rhoK, rhoR, e.ty),
    })),
    tail: renameAllRowTail(rhoT, rhoK, rhoR, s.tail),
    ordered: s.ordered,
  };
}

export function renameAll(
  rhoT: (i: number) => number,
  rhoK: (i: number) => number,
  rhoR: (i: number) => number,
  t: Ty
): Ty {
  switch (t.tag) {
    case 'num':
    case 'str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
      return t;
    case 'sing-str':
      return tySingStr(renameColKey(rhoK, t.key));
    case 'tvar':
      return tyVar(rhoT(t.idx));
    case 'arrow':
      return tyArrow(
        t.params.map((p) => renameAll(rhoT, rhoK, rhoR, p)),
        renameAll(rhoT, rhoK, rhoR, t.ret)
      );
    case 'meth':
      return tyMeth(
        renameAll(rhoT, rhoK, rhoR, t.selfTy),
        renameAll(rhoT, rhoK, rhoR, t.fnTy)
      );
    case 'forall':
      return tyForall(renameAll(liftTyRen(1, rhoT), rhoK, rhoR, t.body));
    case 'forall-key':
      return tyForallKey(
        renameColKeyList(rhoK, t.avoid),
        renameAll(rhoT, liftTyRen(1, rhoK), rhoR, t.body)
      );
    case 'forall-row':
      return tyForallRow(
        renameColKeyList(rhoK, t.avoid),
        renameAll(rhoT, rhoK, liftTyRen(1, rhoR), t.body)
      );
    case 'mu':
      return tyMu(renameAll(liftTyRen(1, rhoT), rhoK, rhoR, t.body));
    case 'tuple':
      return tyTuple(t.elems.map((e) => renameAll(rhoT, rhoK, rhoR, e)));
    case 'record':
      return tyRecord(t.fields.map((f) => ({ name: f.name, ty: renameAll(rhoT, rhoK, rhoR, f.ty) })));
    case 'open-rec':
      return tyOpenRec(renameAllSchema(rhoT, rhoK, rhoR, t.schema));
    case 'table':
      return tyTable(renameAllSchema(rhoT, rhoK, rhoR, t.schema));
    case 'row':
      return tyRow(renameAllSchema(rhoT, rhoK, rhoR, t.schema));
    case 'ref':
      return tyRef(renameAll(rhoT, rhoK, rhoR, t.ty));
    case 'raw-array':
      return tyRawArray(renameAll(rhoT, rhoK, rhoR, t.ty));
    case 'data':
      return tyData(
        t.adtId,
        t.args.map((a) => ({ variance: a.variance, ty: renameAll(rhoT, rhoK, rhoR, a.ty) }))
      );
    case 'refine':
      return tyRefine(
        t.refineId,
        t.args.map((a) => ({ variance: a.variance, ty: renameAll(rhoT, rhoK, rhoR, a.ty) })),
        t.valArgs,
        renameAll(rhoT, rhoK, rhoR, t.unfolded)
      );
    case 'union':
      return tyUnion(renameAll(rhoT, rhoK, rhoR, t.left), renameAll(rhoT, rhoK, rhoR, t.right));
  }
}

export function renameTy(rho: (i: number) => number, t: Ty): Ty {
  return renameAll(rho, (i) => i, (i) => i, t);
}

export function shiftAll(dt: number, dk: number, dr: number, t: Ty): Ty {
  if (dt === 0 && dk === 0 && dr === 0) return t;
  return renameAll((i) => i + dt, (i) => i + dk, (i) => i + dr, t);
}

export function shiftSchemaAll(dt: number, dk: number, dr: number, s: Schema): Schema {
  if (dt === 0 && dk === 0 && dr === 0) return s;
  return renameAllSchema((i) => i + dt, (i) => i + dk, (i) => i + dr, s);
}

export function shiftTy(n: number, t: Ty): Ty {
  return shiftAll(n, 0, 0, t);
}

export const idRowSubst = (i: number): Schema => ({
  entries: [],
  tail: { tag: 'rvar', idx: i },
  ordered: false,
});

export function substColKey(sigK: (i: number) => ColKey, k: ColKey): ColKey {
  if (k.tag === 'lit') return k;
  return sigK(k.idx);
}

export function substColKeyList(sigK: (i: number) => ColKey, ks: readonly ColKey[]): ColKey[] {
  return ks.map((k) => substColKey(sigK, k));
}

export function liftTySubstAll(
  dt: number,
  dk: number,
  dr: number,
  sigT: (i: number) => Ty
): (i: number) => Ty {
  return (i: number) => (i < dt ? tyVar(i) : shiftAll(dt, dk, dr, sigT(i - dt)));
}

export function liftKeySubstAll(dk: number, sigK: (i: number) => ColKey): (i: number) => ColKey {
  return (i: number) => (i < dk ? colKeyVar(i) : shiftKey(dk, sigK(i - dk)));
}

export function liftRowSubstAll(
  dt: number,
  dk: number,
  dr: number,
  sigR: (i: number) => Schema
): (i: number) => Schema {
  return (i: number) =>
    i < dr
      ? { entries: [], tail: { tag: 'rvar', idx: i }, ordered: false }
      : shiftSchemaAll(dt, dk, dr, sigR(i - dr));
}

export function liftTySubst(k: number, sigma: (i: number) => Ty): (i: number) => Ty {
  return liftTySubstAll(k, 0, 0, sigma);
}

export function substAllSchema(
  sigT: (i: number) => Ty,
  sigK: (i: number) => ColKey,
  sigR: (i: number) => Schema,
  s: Schema
): Schema {
  const esPrime: SchemaEntry[] = s.entries.map((e) => ({
    key: substColKey(sigK, e.key),
    ty: substAll(sigT, sigK, sigR, e.ty),
  }));
  switch (s.tail.tag) {
    case 'closed':
      return { entries: esPrime, tail: { tag: 'closed' }, ordered: s.ordered };
    case 'slush':
      return {
        entries: esPrime,
        tail: { tag: 'slush', ty: substAll(sigT, sigK, sigR, s.tail.ty) },
        ordered: s.ordered,
      };
    case 'rvar': {
      const repl = sigR(s.tail.idx);
      return {
        entries: [...esPrime, ...repl.entries],
        tail: repl.tail,
        ordered: s.ordered,
      };
    }
  }
}

export function substAll(
  sigT: (i: number) => Ty,
  sigK: (i: number) => ColKey,
  sigR: (i: number) => Schema,
  t: Ty
): Ty {
  switch (t.tag) {
    case 'num':
    case 'str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
      return t;
    case 'sing-str':
      return tySingStr(substColKey(sigK, t.key));
    case 'tvar':
      return sigT(t.idx);
    case 'arrow':
      return tyArrow(
        t.params.map((p) => substAll(sigT, sigK, sigR, p)),
        substAll(sigT, sigK, sigR, t.ret)
      );
    case 'meth':
      return tyMeth(
        substAll(sigT, sigK, sigR, t.selfTy),
        substAll(sigT, sigK, sigR, t.fnTy)
      );
    case 'forall':
      return tyForall(
        substAll(liftTySubstAll(1, 0, 0, sigT), sigK, liftRowSubstAll(1, 0, 0, sigR), t.body)
      );
    case 'forall-key':
      return tyForallKey(
        substColKeyList(sigK, t.avoid),
        substAll(
          liftTySubstAll(0, 1, 0, sigT),
          liftKeySubstAll(1, sigK),
          liftRowSubstAll(0, 1, 0, sigR),
          t.body
        )
      );
    case 'forall-row':
      return tyForallRow(
        substColKeyList(sigK, t.avoid),
        substAll(liftTySubstAll(0, 0, 1, sigT), sigK, liftRowSubstAll(0, 0, 1, sigR), t.body)
      );
    case 'mu':
      return tyMu(
        substAll(liftTySubstAll(1, 0, 0, sigT), sigK, liftRowSubstAll(1, 0, 0, sigR), t.body)
      );
    case 'tuple':
      return tyTuple(t.elems.map((e) => substAll(sigT, sigK, sigR, e)));
    case 'record':
      return tyRecord(t.fields.map((f) => ({ name: f.name, ty: substAll(sigT, sigK, sigR, f.ty) })));
    case 'open-rec':
      return tyOpenRec(substAllSchema(sigT, sigK, sigR, t.schema));
    case 'table':
      return tyTable(substAllSchema(sigT, sigK, sigR, t.schema));
    case 'row':
      return tyRow(substAllSchema(sigT, sigK, sigR, t.schema));
    case 'ref':
      return tyRef(substAll(sigT, sigK, sigR, t.ty));
    case 'raw-array':
      return tyRawArray(substAll(sigT, sigK, sigR, t.ty));
    case 'data':
      return tyData(
        t.adtId,
        t.args.map((a) => ({ variance: a.variance, ty: substAll(sigT, sigK, sigR, a.ty) }))
      );
    case 'refine':
      return tyRefine(
        t.refineId,
        t.args.map((a) => ({ variance: a.variance, ty: substAll(sigT, sigK, sigR, a.ty) })),
        t.valArgs,
        substAll(sigT, sigK, sigR, t.unfolded)
      );
    case 'union':
      return tyUnion(substAll(sigT, sigK, sigR, t.left), substAll(sigT, sigK, sigR, t.right));
  }
}

export function substTy(sigma: (i: number) => Ty, t: Ty): Ty {
  return substAll(sigma, colKeyVar, idRowSubst, t);
}

export function substTyList(ts: readonly Ty[], t: Ty): Ty {
  if (ts.length === 0) return t;
  return substTy((i) => (i < ts.length ? ts[i] : tyVar(i - ts.length)), t);
}

export function substTy0(u: Ty, t: Ty): Ty {
  return substTyList([u], t);
}

export function substKey0Col(k0: ColKey, k: ColKey): ColKey {
  if (k.tag === 'lit') return k;
  return k.idx === 0 ? k0 : colKeyVar(k.idx - 1);
}

export function substKey0(k0: ColKey, t: Ty): Ty {
  return substAll(
    tyVar,
    (i) => (i === 0 ? k0 : colKeyVar(i - 1)),
    idRowSubst,
    t
  );
}

export function substRow0(s0: Schema, t: Ty): Ty {
  const unorderedS0: Schema = { entries: s0.entries, tail: s0.tail, ordered: false };
  return substAll(
    tyVar,
    colKeyVar,
    (i) => (i === 0 ? unorderedS0 : idRowSubst(i - 1)),
    t
  );
}

export function countPolyBinders(bs: readonly PolyBinder[]): { nt: number; nk: number; nr: number } {
  let nt = 0;
  let nk = 0;
  let nr = 0;
  for (const b of bs) {
    if (b.tag === 'ty') nt++;
    else if (b.tag === 'key') nk++;
    else nr++;
  }
  return { nt, nk, nr };
}

export function wrapPolyBinders(bs: readonly PolyBinder[], t: Ty): Ty {
  let acc = t;
  for (let i = bs.length - 1; i >= 0; i--) {
    const b = bs[i];
    if (b.tag === 'ty') acc = tyForall(acc);
    else if (b.tag === 'key') acc = tyForallKey(b.avoid, acc);
    else acc = tyForallRow(b.avoid, acc);
  }
  return acc;
}

export function wrapForall(n: number, t: Ty): Ty {
  let acc = t;
  for (let i = 0; i < n; i++) {
    acc = tyForall(acc);
  }
  return acc;
}

export function applyPolyArgs(args: readonly PolyArg[], t: Ty): Ty | undefined {
  let cur = t;
  for (const a of args) {
    if (a.tag === 'ty') {
      if (cur.tag !== 'forall') return undefined;
      cur = substTy0(a.ty, cur.body);
    } else if (a.tag === 'key') {
      if (cur.tag !== 'forall-key') return undefined;
      cur = substKey0(a.key, cur.body);
    } else {
      if (cur.tag !== 'forall-row') return undefined;
      cur = substRow0(a.schema, cur.body);
    }
  }
  return cur;
}

export function unfoldMu(t: Ty): Ty {
  if (t.tag !== 'mu') return t;
  return substTy0(t, t.body);
}

export function unfoldRefineHead(t: Ty): Ty {
  let cur = t;
  while (cur.tag === 'refine') {
    cur = cur.unfolded;
  }
  return cur;
}

export function valIndexEq(a: ValIndex, b: ValIndex): boolean {
  if (a.kind !== b.kind) return false;
  switch (a.kind) {
    case 'global': {
      const bg = b as Extract<ValIndex, { kind: 'global' }>;
      return a.defIdx === bg.defIdx && a.derefTopRef === bg.derefTopRef;
    }
    case 'local':
      return a.idx === (b as Extract<ValIndex, { kind: 'local' }>).idx;
    case 'param': {
      const bp = b as Extract<ValIndex, { kind: 'param' }>;
      return a.arrowDepth === bp.arrowDepth && a.paramIdx === bp.paramIdx;
    }
    case 'unres':
      return true;
  }
}

export function valIndexListEq(a: readonly ValIndex[], b: readonly ValIndex[]): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (!valIndexEq(a[i], b[i])) return false;
  }
  return true;
}

export type EscapePol = 'cov' | 'contra' | 'inv';

export function flipEscapePol(pol: EscapePol): EscapePol {
  switch (pol) {
    case 'cov':
      return 'contra';
    case 'contra':
      return 'cov';
    case 'inv':
      return 'inv';
  }
}

export function combineEscapePol(pol: EscapePol, v: Variance): EscapePol {
  switch (v) {
    case 'cov':
      return pol;
    case 'contra':
      return flipEscapePol(pol);
    case 'inv':
    case 'bivar':
      return 'inv';
  }
}

function distinctRecordNames(fields: readonly RecordFieldTy[]): boolean {
  for (let i = 0; i < fields.length; i++) {
    for (let j = i + 1; j < fields.length; j++) {
      if (fields[i].name === fields[j].name) return false;
    }
  }
  return true;
}

function mapValIdxInSchema(f: (d: number, vi: ValIndex) => ValIndex, d: number, s: Schema): Schema {
  return {
    entries: s.entries.map((e) => ({ key: e.key, ty: mapValIdxInTy(f, d, e.ty) })),
    tail: s.tail.tag === 'slush' ? { tag: 'slush', ty: mapValIdxInTy(f, d, s.tail.ty) } : s.tail,
    ordered: s.ordered,
  };
}

export function mapValIdxInTy(f: (d: number, vi: ValIndex) => ValIndex, d: number, t: Ty): Ty {
  switch (t.tag) {
    case 'num':
    case 'str':
    case 'sing-str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
    case 'tvar':
    case 'mu':
      return t;
    case 'arrow':
      return tyArrow(
        t.params.map((p) => mapValIdxInTy(f, d + 1, p)),
        mapValIdxInTy(f, d + 1, t.ret)
      );
    case 'meth':
      return tyMeth(mapValIdxInTy(f, d, t.selfTy), mapValIdxInTy(f, d, t.fnTy));
    case 'forall':
      return tyForall(mapValIdxInTy(f, d, t.body));
    case 'forall-key':
      return tyForallKey(t.avoid, mapValIdxInTy(f, d, t.body));
    case 'forall-row':
      return tyForallRow(t.avoid, mapValIdxInTy(f, d, t.body));
    case 'tuple':
      return tyTuple(t.elems.map((e) => mapValIdxInTy(f, d, e)));
    case 'record':
      return distinctRecordNames(t.fields)
        ? tyRecord(t.fields.map((fl) => ({ name: fl.name, ty: mapValIdxInTy(f, d, fl.ty) })))
        : t;
    case 'open-rec':
      return !t.schema.ordered && t.schema.tail.tag !== 'slush'
        ? tyOpenRec(mapValIdxInSchema(f, d, t.schema))
        : t;
    case 'table':
      return tyTable(mapValIdxInSchema(f, d, t.schema));
    case 'row':
      return tyRow(mapValIdxInSchema(f, d, t.schema));
    case 'ref':
      return tyRef(mapValIdxInTy(f, d, t.ty));
    case 'raw-array':
      return tyRawArray(mapValIdxInTy(f, d, t.ty));
    case 'data':
      return tyData(
        t.adtId,
        t.args.map((a) => ({ variance: a.variance, ty: mapValIdxInTy(f, d, a.ty) }))
      );
    case 'refine':
      return tyRefine(
        t.refineId,
        t.args.map((a) => ({ variance: a.variance, ty: mapValIdxInTy(f, d, a.ty) })),
        t.valArgs.map((vi) => f(d, vi)),
        mapValIdxInTy(f, d, t.unfolded)
      );
    case 'union':
      return tyUnion(mapValIdxInTy(f, d, t.left), mapValIdxInTy(f, d, t.right));
  }
}

export function shiftValTy(n: number, t: Ty): Ty {
  if (n === 0) return t;
  return mapValIdxInTy((_d, vi) => (vi.kind === 'local' ? { kind: 'local', idx: vi.idx + n } : vi), 0, t);
}

export function openArrowTy(m: number, targetDepth: number, t: Ty): Ty {
  return mapValIdxInTy(
    (curDepth, vi) => {
      if (vi.kind === 'local') return { kind: 'local', idx: m + vi.idx };
      if (vi.kind === 'param') {
        const eff = targetDepth + curDepth;
        if (vi.arrowDepth < eff) return vi;
        if (vi.arrowDepth === eff) return { kind: 'local', idx: vi.paramIdx };
        return { kind: 'param', arrowDepth: vi.arrowDepth - 1, paramIdx: vi.paramIdx };
      }
      return vi;
    },
    0,
    t
  );
}

export function closeArrowTy(m: number, targetDepth: number, t: Ty): Ty {
  return mapValIdxInTy(
    (curDepth, vi) => {
      const eff = targetDepth + curDepth;
      if (vi.kind === 'local') {
        if (vi.idx < m) return { kind: 'param', arrowDepth: eff, paramIdx: vi.idx };
        return { kind: 'local', idx: vi.idx - m };
      }
      if (vi.kind === 'param') {
        if (vi.arrowDepth < eff) return vi;
        return { kind: 'param', arrowDepth: vi.arrowDepth + 1, paramIdx: vi.paramIdx };
      }
      return vi;
    },
    0,
    t
  );
}

export function substRefineDeclValParams(valArgs: readonly ValIndex[], t: Ty): Ty {
  return mapValIdxInTy(
    (curDepth, vi) => {
      if (vi.kind !== 'param') return vi;
      if (vi.arrowDepth < curDepth) return vi;
      if (vi.arrowDepth === curDepth) {
        const repl = vi.paramIdx < valArgs.length ? valArgs[vi.paramIdx] : undefined;
        if (repl === undefined) return { kind: 'unres' };
        if (repl.kind === 'param') {
          return { kind: 'param', arrowDepth: repl.arrowDepth + curDepth, paramIdx: repl.paramIdx };
        }
        return repl;
      }
      return { kind: 'param', arrowDepth: vi.arrowDepth - 1, paramIdx: vi.paramIdx };
    },
    0,
    t
  );
}

function exitValBindersInSchema(k: number, pol: EscapePol, s: Schema): Schema {
  return {
    entries: s.entries.map((e) => ({ key: e.key, ty: exitValBindersInTy(k, pol, e.ty) })),
    tail: s.tail.tag === 'slush' ? { tag: 'slush', ty: exitValBindersInTy(k, pol, s.tail.ty) } : s.tail,
    ordered: s.ordered,
  };
}

export function exitValBindersInTy(k: number, pol: EscapePol, t: Ty): Ty {
  switch (t.tag) {
    case 'num':
    case 'str':
    case 'sing-str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
    case 'tvar':
    case 'mu':
      return t;
    case 'arrow':
      return tyArrow(
        t.params.map((p) => exitValBindersInTy(k, flipEscapePol(pol), p)),
        exitValBindersInTy(k, pol, t.ret)
      );
    case 'meth':
      return tyMeth(exitValBindersInTy(k, flipEscapePol(pol), t.selfTy), exitValBindersInTy(k, pol, t.fnTy));
    case 'forall':
      return tyForall(exitValBindersInTy(k, pol, t.body));
    case 'forall-key':
      return tyForallKey(t.avoid, exitValBindersInTy(k, pol, t.body));
    case 'forall-row':
      return tyForallRow(t.avoid, exitValBindersInTy(k, pol, t.body));
    case 'tuple':
      return tyTuple(t.elems.map((e) => exitValBindersInTy(k, pol, e)));
    case 'record':
      return distinctRecordNames(t.fields)
        ? tyRecord(t.fields.map((fl) => ({ name: fl.name, ty: exitValBindersInTy(k, pol, fl.ty) })))
        : t;
    case 'open-rec':
      return !t.schema.ordered && t.schema.tail.tag !== 'slush'
        ? tyOpenRec(exitValBindersInSchema(k, 'inv', t.schema))
        : t;
    case 'table':
      return tyTable(exitValBindersInSchema(k, pol, t.schema));
    case 'row':
      return tyRow(exitValBindersInSchema(k, pol, t.schema));
    case 'ref':
      return tyRef(exitValBindersInTy(k, 'inv', t.ty));
    case 'raw-array':
      return tyRawArray(exitValBindersInTy(k, 'inv', t.ty));
    case 'data':
      return tyData(
        t.adtId,
        t.args.map((a) => ({ variance: a.variance, ty: exitValBindersInTy(k, combineEscapePol(pol, a.variance), a.ty) }))
      );
    case 'refine': {
      const uPrime = exitValBindersInTy(k, pol, t.unfolded);
      const escapes = t.valArgs.some((vi) => vi.kind === 'local' && vi.idx < k);
      if (escapes && pol === 'cov') return uPrime;
      const vasPrime: ValIndex[] = t.valArgs.map((vi) => {
        if (vi.kind !== 'local') return vi;
        if (vi.idx < k) return { kind: 'unres' };
        return { kind: 'local', idx: vi.idx - k };
      });
      return tyRefine(
        t.refineId,
        t.args.map((a) => ({ variance: a.variance, ty: exitValBindersInTy(k, combineEscapePol(pol, a.variance), a.ty) })),
        vasPrime,
        uPrime
      );
    }
    case 'union':
      return tyUnion(exitValBindersInTy(k, pol, t.left), exitValBindersInTy(k, pol, t.right));
  }
}

function substArrowParamsInSchema(
  actuals: readonly (ValIndex | undefined)[],
  targetDepth: number,
  pol: EscapePol,
  s: Schema
): Schema {
  return {
    entries: s.entries.map((e) => ({ key: e.key, ty: substArrowParamsInTy(actuals, targetDepth, pol, e.ty) })),
    tail: s.tail.tag === 'slush' ? { tag: 'slush', ty: substArrowParamsInTy(actuals, targetDepth, pol, s.tail.ty) } : s.tail,
    ordered: s.ordered,
  };
}

export function substArrowParamsInTy(
  actuals: readonly (ValIndex | undefined)[],
  targetDepth: number,
  pol: EscapePol,
  t: Ty
): Ty {
  switch (t.tag) {
    case 'num':
    case 'str':
    case 'sing-str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
    case 'tvar':
    case 'mu':
      return t;
    case 'arrow':
      return tyArrow(
        t.params.map((p) => substArrowParamsInTy(actuals, targetDepth + 1, flipEscapePol(pol), p)),
        substArrowParamsInTy(actuals, targetDepth + 1, pol, t.ret)
      );
    case 'meth':
      return tyMeth(
        substArrowParamsInTy(actuals, targetDepth, flipEscapePol(pol), t.selfTy),
        substArrowParamsInTy(actuals, targetDepth, pol, t.fnTy)
      );
    case 'forall':
      return tyForall(substArrowParamsInTy(actuals, targetDepth, pol, t.body));
    case 'forall-key':
      return tyForallKey(t.avoid, substArrowParamsInTy(actuals, targetDepth, pol, t.body));
    case 'forall-row':
      return tyForallRow(t.avoid, substArrowParamsInTy(actuals, targetDepth, pol, t.body));
    case 'tuple':
      return tyTuple(t.elems.map((e) => substArrowParamsInTy(actuals, targetDepth, pol, e)));
    case 'record':
      return distinctRecordNames(t.fields)
        ? tyRecord(t.fields.map((fl) => ({ name: fl.name, ty: substArrowParamsInTy(actuals, targetDepth, pol, fl.ty) })))
        : t;
    case 'open-rec':
      return !t.schema.ordered && t.schema.tail.tag !== 'slush'
        ? tyOpenRec(substArrowParamsInSchema(actuals, targetDepth, 'inv', t.schema))
        : t;
    case 'table':
      return tyTable(substArrowParamsInSchema(actuals, targetDepth, pol, t.schema));
    case 'row':
      return tyRow(substArrowParamsInSchema(actuals, targetDepth, pol, t.schema));
    case 'ref':
      return tyRef(substArrowParamsInTy(actuals, targetDepth, 'inv', t.ty));
    case 'raw-array':
      return tyRawArray(substArrowParamsInTy(actuals, targetDepth, 'inv', t.ty));
    case 'data':
      return tyData(
        t.adtId,
        t.args.map((a) => ({
          variance: a.variance,
          ty: substArrowParamsInTy(actuals, targetDepth, combineEscapePol(pol, a.variance), a.ty),
        }))
      );
    case 'refine': {
      const uPrime = substArrowParamsInTy(actuals, targetDepth, pol, t.unfolded);
      const hasMissing = t.valArgs.some(
        (vi) =>
          vi.kind === 'param' &&
          vi.arrowDepth === targetDepth &&
          (vi.paramIdx >= actuals.length || actuals[vi.paramIdx] === undefined)
      );
      if (hasMissing && pol === 'cov') return uPrime;
      const vasPrime: ValIndex[] = t.valArgs.map((vi) => {
        if (vi.kind !== 'param') return vi;
        if (vi.arrowDepth < targetDepth) return vi;
        if (vi.arrowDepth === targetDepth) {
          const repl = vi.paramIdx < actuals.length ? actuals[vi.paramIdx] : undefined;
          if (repl === undefined) return { kind: 'unres' };
          if (repl.kind === 'param') {
            return { kind: 'param', arrowDepth: repl.arrowDepth + targetDepth, paramIdx: repl.paramIdx };
          }
          return repl;
        }
        return { kind: 'param', arrowDepth: vi.arrowDepth - 1, paramIdx: vi.paramIdx };
      });
      return tyRefine(
        t.refineId,
        t.args.map((a) => ({
          variance: a.variance,
          ty: substArrowParamsInTy(actuals, targetDepth, combineEscapePol(pol, a.variance), a.ty),
        })),
        vasPrime,
        uPrime
      );
    }
    case 'union':
      return tyUnion(
        substArrowParamsInTy(actuals, targetDepth, pol, t.left),
        substArrowParamsInTy(actuals, targetDepth, pol, t.right)
      );
  }
}

export function substArrowParamsInTyList(
  actuals: readonly (ValIndex | undefined)[],
  targetDepth: number,
  pol: EscapePol,
  ts: readonly Ty[]
): Ty[] {
  return ts.map((t) => substArrowParamsInTy(actuals, targetDepth, pol, t));
}

function noInvUnresSchema(inInv: boolean, s: Schema): boolean {
  return (
    s.entries.every((e) => noInvUnresTy(inInv, e.ty)) &&
    (s.tail.tag !== 'slush' || noInvUnresTy(inInv, s.tail.ty))
  );
}

export function noInvUnresTy(inInv: boolean, t: Ty): boolean {
  switch (t.tag) {
    case 'num':
    case 'str':
    case 'sing-str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
    case 'tvar':
      return true;
    case 'arrow':
      return t.params.every((p) => noInvUnresTy(inInv, p)) && noInvUnresTy(inInv, t.ret);
    case 'meth':
      return noInvUnresTy(inInv, t.selfTy) && noInvUnresTy(inInv, t.fnTy);
    case 'forall':
    case 'forall-key':
    case 'forall-row':
      return noInvUnresTy(inInv, t.body);
    case 'mu':
      return noInvUnresTy(true, t.body);
    case 'tuple':
      return t.elems.every((e) => noInvUnresTy(inInv, e));
    case 'record':
      return t.fields.every((f) => noInvUnresTy(inInv, f.ty));
    case 'open-rec':
      return noInvUnresSchema(true, t.schema);
    case 'table':
    case 'row':
      return noInvUnresSchema(inInv, t.schema);
    case 'ref':
    case 'raw-array':
      return noInvUnresTy(true, t.ty);
    case 'data':
      return t.args.every((a) => noInvUnresTy(inInv || a.variance === 'inv', a.ty));
    case 'refine':
      return (
        (!inInv || t.valArgs.every((va) => va.kind !== 'unres')) &&
        t.args.every((a) => noInvUnresTy(inInv || a.variance === 'inv', a.ty)) &&
        noInvUnresTy(inInv, t.unfolded)
      );
    case 'union':
      return noInvUnresTy(inInv, t.left) && noInvUnresTy(inInv, t.right);
  }
}

function isClosedMuValIdx(ar: readonly number[], va: ValIndex): boolean {
  if (va.kind === 'global') return !va.derefTopRef;
  if (va.kind === 'param') return va.arrowDepth < ar.length && va.paramIdx < ar[va.arrowDepth];
  return false;
}

function wfClosedMuBodySchema(ar: readonly number[], s: Schema): boolean {
  return (
    s.entries.every((e) => wfClosedMuBody(ar, e.ty)) &&
    (s.tail.tag !== 'slush' || wfClosedMuBody(ar, s.tail.ty))
  );
}

function wfClosedMuBody(ar: readonly number[], t: Ty): boolean {
  switch (t.tag) {
    case 'num':
    case 'str':
    case 'sing-str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
    case 'tvar':
      return true;
    case 'arrow': {
      const ar2 = [t.params.length, ...ar];
      return t.params.every((p) => wfClosedMuBody(ar2, p)) && wfClosedMuBody(ar2, t.ret);
    }
    case 'meth':
      return wfClosedMuBody(ar, t.selfTy) && wfClosedMuBody(ar, t.fnTy);
    case 'forall':
    case 'forall-key':
    case 'forall-row':
      return wfClosedMuBody(ar, t.body);
    case 'mu':
      return wfClosedMuBody([], t.body);
    case 'tuple':
      return t.elems.every((e) => wfClosedMuBody(ar, e));
    case 'record':
      return t.fields.every((f) => wfClosedMuBody(ar, f.ty));
    case 'open-rec':
      return !t.schema.ordered && t.schema.tail.tag !== 'slush' && wfClosedMuBodySchema(ar, t.schema);
    case 'table':
    case 'row':
      return wfClosedMuBodySchema(ar, t.schema);
    case 'ref':
    case 'raw-array':
      return wfClosedMuBody(ar, t.ty);
    case 'data':
      return t.args.every((a) => wfClosedMuBody(ar, a.ty));
    case 'refine':
      return (
        t.valArgs.every((va) => isClosedMuValIdx(ar, va)) &&
        t.args.every((a) => wfClosedMuBody(ar, a.ty)) &&
        wfClosedMuBody(ar, t.unfolded)
      );
    case 'union':
      return wfClosedMuBody(ar, t.left) && wfClosedMuBody(ar, t.right);
  }
}

function wfMuValClosedSchema(s: Schema): boolean {
  return (
    s.entries.every((e) => wfMuValClosed(e.ty)) &&
    (s.tail.tag !== 'slush' || wfMuValClosed(s.tail.ty))
  );
}

export function wfMuValClosed(t: Ty): boolean {
  switch (t.tag) {
    case 'num':
    case 'str':
    case 'sing-str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
    case 'tvar':
      return true;
    case 'arrow':
      return t.params.every((p) => wfMuValClosed(p)) && wfMuValClosed(t.ret);
    case 'meth':
      return wfMuValClosed(t.selfTy) && wfMuValClosed(t.fnTy);
    case 'forall':
    case 'forall-key':
    case 'forall-row':
      return wfMuValClosed(t.body);
    case 'mu':
      return wfClosedMuBody([], t.body);
    case 'tuple':
      return t.elems.every((e) => wfMuValClosed(e));
    case 'record':
      return t.fields.every((f) => wfMuValClosed(f.ty));
    case 'open-rec':
      return !t.schema.ordered && t.schema.tail.tag !== 'slush' && wfMuValClosedSchema(t.schema);
    case 'table':
    case 'row':
      return wfMuValClosedSchema(t.schema);
    case 'ref':
    case 'raw-array':
      return wfMuValClosed(t.ty);
    case 'data':
      return t.args.every((a) => wfMuValClosed(a.ty));
    case 'refine':
      return t.args.every((a) => wfMuValClosed(a.ty)) && wfMuValClosed(t.unfolded);
    case 'union':
      return wfMuValClosed(t.left) && wfMuValClosed(t.right);
  }
}

export function colKeyEq(a: ColKey, b: ColKey): boolean {
  if (a.tag !== b.tag) return false;
  if (a.tag === 'lit') return a.name === (b as Extract<ColKey, { tag: 'lit' }>).name;
  return a.idx === (b as Extract<ColKey, { tag: 'kvar' }>).idx;
}

export function colKeyListEq(a: readonly ColKey[], b: readonly ColKey[]): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (!colKeyEq(a[i], b[i])) return false;
  }
  return true;
}

export function rowTailEq(a: RowTail, b: RowTail): boolean {
  if (a.tag !== b.tag) return false;
  if (a.tag === 'closed') return true;
  if (a.tag === 'rvar') return a.idx === (b as Extract<RowTail, { tag: 'rvar' }>).idx;
  return tyEq(a.ty, (b as Extract<RowTail, { tag: 'slush' }>).ty);
}

export function schemaEq(a: Schema, b: Schema): boolean {
  if (a.ordered !== b.ordered || a.entries.length !== b.entries.length || !rowTailEq(a.tail, b.tail)) {
    return false;
  }
  for (let i = 0; i < a.entries.length; i++) {
    if (!colKeyEq(a.entries[i].key, b.entries[i].key) || !tyEq(a.entries[i].ty, b.entries[i].ty)) {
      return false;
    }
  }
  return true;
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
    case 'sing-str':
      return colKeyEq(a.key, (b as Extract<Ty, { tag: 'sing-str' }>).key);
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
      return tyEq(a.selfTy, bm.selfTy) && tyEq(a.fnTy, bm.fnTy);
    }
    case 'forall':
      return tyEq(a.body, (b as Extract<Ty, { tag: 'forall' }>).body);
    case 'forall-key': {
      const bk = b as Extract<Ty, { tag: 'forall-key' }>;
      return colKeyListEq(a.avoid, bk.avoid) && tyEq(a.body, bk.body);
    }
    case 'forall-row': {
      const br = b as Extract<Ty, { tag: 'forall-row' }>;
      return colKeyListEq(a.avoid, br.avoid) && tyEq(a.body, br.body);
    }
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
    case 'open-rec':
      return schemaEq(a.schema, (b as Extract<Ty, { tag: 'open-rec' }>).schema);
    case 'table':
      return schemaEq(a.schema, (b as Extract<Ty, { tag: 'table' }>).schema);
    case 'row':
      return schemaEq(a.schema, (b as Extract<Ty, { tag: 'row' }>).schema);
    case 'ref':
      return tyEq(a.ty, (b as Extract<Ty, { tag: 'ref' }>).ty);
    case 'raw-array':
      return tyEq(a.ty, (b as Extract<Ty, { tag: 'raw-array' }>).ty);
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
    case 'refine': {
      const br = b as Extract<Ty, { tag: 'refine' }>;
      if (a.refineId !== br.refineId || !valIndexListEq(a.valArgs, br.valArgs) || a.args.length !== br.args.length) {
        return false;
      }
      for (let i = 0; i < a.args.length; i++) {
        if (a.args[i].variance !== br.args[i].variance || !tyEq(a.args[i].ty, br.args[i].ty)) {
          return false;
        }
      }
      return tyEq(a.unfolded, br.unfolded);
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

export function lookupSchemaEntry(entries: readonly SchemaEntry[], key: ColKey): Ty | undefined {
  for (const e of entries) {
    if (colKeyEq(e.key, key)) return e.ty;
  }
  return undefined;
}

export function keyApart(
  k1: ColKey,
  k2: ColKey,
  kvarAvoids: readonly (readonly ColKey[])[] = []
): boolean {
  if (colKeyEq(k1, k2)) return false;
  if (k1.tag === 'lit' && k2.tag === 'lit') {
    return k1.name !== k2.name;
  }
  if (k1.tag === 'kvar' && k1.idx < kvarAvoids.length) {
    if (kvarAvoids[k1.idx].some((av) => colKeyEq(av, k2))) return true;
  }
  if (k2.tag === 'kvar' && k2.idx < kvarAvoids.length) {
    if (kvarAvoids[k2.idx].some((av) => colKeyEq(av, k1))) return true;
  }
  return false;
}

export function keyApartFromSchema(
  k: ColKey,
  s: Schema,
  kvarAvoids: readonly (readonly ColKey[])[] = [],
  rvarAvoids: readonly (readonly ColKey[])[] = []
): boolean {
  for (const e of s.entries) {
    if (!keyApart(k, e.key, kvarAvoids)) return false;
  }
  switch (s.tail.tag) {
    case 'closed':
      return true;
    case 'rvar':
      if (s.tail.idx < rvarAvoids.length) {
        return rvarAvoids[s.tail.idx].some((av) => colKeyEq(av, k));
      }
      return false;
    case 'slush':
      return false;
  }
}

export function noSurfaceMeth(t: Ty): boolean {
  if (t.tag === 'meth') return false;
  if (t.tag === 'forall' || t.tag === 'forall-key' || t.tag === 'forall-row') {
    return noSurfaceMeth(t.body);
  }
  if (t.tag === 'refine') return noSurfaceMeth(t.unfolded);
  if (t.tag === 'union') return noSurfaceMeth(t.left) && noSurfaceMeth(t.right);
  return true;
}

export function nonMethFieldTy(t: Ty): boolean {
  switch (t.tag) {
    case 'top':
    case 'tvar':
    case 'arrow':
    case 'meth':
    case 'forall':
    case 'forall-key':
    case 'forall-row':
      return false;
    case 'mu':
      return nonMethFieldTy(t.body);
    case 'refine':
      return nonMethFieldTy(t.unfolded);
    case 'union':
      return nonMethFieldTy(t.left) && nonMethFieldTy(t.right);
    default:
      return true;
  }
}

export function noMuOrTvarOnUnionSpine(t: Ty): boolean {
  if (t.tag === 'mu' || t.tag === 'tvar') return false;
  if (t.tag === 'union') return noMuOrTvarOnUnionSpine(t.left) && noMuOrTvarOnUnionSpine(t.right);
  return true;
}

export function validMethSelfTy(t: Ty): boolean {
  return t.tag === 'mu' || noMuOrTvarOnUnionSpine(t);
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

export const SUBTYPE_CHECK_FUEL = 512;

export function validSelfCheck(recTy: Ty, selfTy: Ty, fuel: number = SUBTYPE_CHECK_FUEL): boolean {
  if (fuel <= 0) return false;
  if (isSubtype(recTy, selfTy, fuel)) return true;
  const mus = collectMuCandidatesFromSelf(selfTy);
  for (const m of mus) {
    if (isSubtype(m, selfTy, fuel) && isSubtype(recTy, substTy0(m, m.body), fuel)) {
      return true;
    }
  }
  return false;
}

function collectMethCandidates(t0: Ty): Extract<Ty, { tag: 'meth' }>[] {
  const out: Extract<Ty, { tag: 'meth' }>[] = [];
  function walk(t: Ty): void {
    if (t.tag === 'meth') {
      out.push(t);
    } else if (t.tag === 'union') {
      walk(t.left);
      walk(t.right);
    }
  }
  walk(t0);
  return out;
}

function scMethEraseObj(
  esFull: readonly SchemaEntry[],
  t1: Ty,
  t2: Ty,
  meths: readonly Extract<Ty, { tag: 'meth' }>[],
  fuel: number
): boolean {
  const objTy = tyOpenRec({ entries: esFull, tail: { tag: 'closed' }, ordered: false });
  for (const m of meths) {
    if (
      isSubtype(t1, m, fuel) &&
      validSelfCheck(objTy, m.selfTy, fuel) &&
      isSubtype(m.fnTy, t2, fuel)
    ) {
      return true;
    }
  }
  return false;
}

function scLitKeyObj(
  fs1: readonly RecordFieldTy[],
  esFull: readonly SchemaEntry[],
  entries: readonly SchemaEntry[],
  fuel: number
): boolean {
  for (const e of entries) {
    if (e.key.tag !== 'lit') return false;
    const t1 = lookupRecordField(fs1, e.key.name);
    if (t1 === undefined) return false;
    if (!isSubtype(t1, e.ty, fuel) && !scMethEraseObj(esFull, t1, e.ty, collectMethCandidates(t1), fuel)) {
      return false;
    }
  }
  return true;
}

function scKeyLookup(
  es1: readonly SchemaEntry[],
  es2: readonly SchemaEntry[],
  fuel: number
): boolean {
  for (const e2 of es2) {
    const t1 = lookupSchemaEntry(es1, e2.key);
    if (t1 === undefined || !isSubtype(t1, e2.ty, fuel)) return false;
  }
  return true;
}

function scKeyLookupInv(
  es1: readonly SchemaEntry[],
  es2: readonly SchemaEntry[],
  fuel: number
): boolean {
  for (const e2 of es2) {
    const t1 = lookupSchemaEntry(es1, e2.key);
    if (t1 === undefined || !isSubtype(t1, e2.ty, fuel) || !isSubtype(e2.ty, t1, fuel)) return false;
  }
  return true;
}

function scOpenSame(s1: Schema, s2: Schema, fuel: number): boolean {
  if (s1.tail.tag === 'closed' && s2.tail.tag === 'closed') {
    return (
      scKeyLookupInv(s1.entries, s2.entries, fuel) &&
      s1.entries.every((e1) => lookupSchemaEntry(s2.entries, e1.key) !== undefined)
    );
  }
  if (s1.tail.tag === 'rvar' && s2.tail.tag === 'rvar' && s1.tail.idx === s2.tail.idx) {
    return (
      scKeyLookupInv(s1.entries, s2.entries, fuel) &&
      s1.entries.every((e1) => lookupSchemaEntry(s2.entries, e1.key) !== undefined)
    );
  }
  return false;
}

function addLitIfFresh(k: string, t: Ty, acc: readonly SchemaEntry[]): SchemaEntry[] {
  if (lookupSchemaEntry(acc, colKeyLit(k)) === undefined && noSurfaceMeth(t)) {
    return [{ key: colKeyLit(k), ty: t }, ...acc];
  }
  return [...acc];
}

function buildObjDataAndAllMeths(
  fs1: readonly RecordFieldTy[],
  es2: readonly SchemaEntry[]
): SchemaEntry[] {
  let acc: SchemaEntry[] = [...es2];
  for (const f of fs1) {
    if (f.ty.tag === 'meth') {
      acc = addLitIfFresh(f.name, f.ty.fnTy, acc);
    } else {
      acc = addLitIfFresh(f.name, f.ty, acc);
    }
  }
  return acc;
}

function buildObjWitness(
  fs1: readonly RecordFieldTy[],
  es2: readonly SchemaEntry[],
  fuel: number
): SchemaEntry[] {
  const cand = buildObjDataAndAllMeths(fs1, es2);
  const candTy = tyOpenRec({ entries: cand, tail: { tag: 'closed' }, ordered: false });
  let acc: SchemaEntry[] = [...es2];
  for (const f of fs1) {
    if (f.ty.tag === 'meth') {
      if (validSelfCheck(candTy, f.ty.selfTy, fuel)) {
        acc = addLitIfFresh(f.name, f.ty.fnTy, acc);
      }
    } else {
      acc = addLitIfFresh(f.name, f.ty, acc);
    }
  }
  return acc;
}

export function isSchemaSubtype(
  s1: Schema,
  s2: Schema,
  allowWidthForget: boolean = false,
  fuel: number = SUBTYPE_CHECK_FUEL
): boolean {
  if (fuel <= 0) return false;
  if (schemaEq(s1, s2)) return true;
  if (s2.ordered && !s1.ordered) return false;

  if (s2.ordered) {
    if (s1.entries.length < s2.entries.length) return false;
    for (let i = 0; i < s2.entries.length; i++) {
      if (!colKeyEq(s1.entries[i].key, s2.entries[i].key)) return false;
      if (!isSubtype(s1.entries[i].ty, s2.entries[i].ty, fuel)) return false;
    }
    const extraEntries = s1.entries.slice(s2.entries.length);
    return checkSchemaTailSub(extraEntries, s1.tail, s2.tail, allowWidthForget, fuel);
  }

  const matchedS1 = new Uint8Array(s1.entries.length);
  for (const e2 of s2.entries) {
    let foundIdx = -1;
    for (let i = 0; i < s1.entries.length; i++) {
      if (!matchedS1[i] && colKeyEq(s1.entries[i].key, e2.key)) {
        foundIdx = i;
        break;
      }
    }
    if (foundIdx < 0) return false;
    matchedS1[foundIdx] = 1;
    if (!isSubtype(s1.entries[foundIdx].ty, e2.ty, fuel)) return false;
  }

  const unmatchedS1: SchemaEntry[] = [];
  for (let i = 0; i < s1.entries.length; i++) {
    if (!matchedS1[i]) unmatchedS1.push(s1.entries[i]);
  }

  return checkSchemaTailSub(unmatchedS1, s1.tail, s2.tail, allowWidthForget, fuel);
}

function checkSchemaTailSub(
  extraS1: readonly SchemaEntry[],
  t1: RowTail,
  t2: RowTail,
  allowWidthForget: boolean,
  fuel: number = SUBTYPE_CHECK_FUEL
): boolean {
  if (t2.tag === 'closed') {
    if (allowWidthForget) return true;
    return extraS1.length === 0 && t1.tag === 'closed';
  }
  if (t2.tag === 'rvar') {
    return extraS1.length === 0 && t1.tag === 'rvar' && t1.idx === t2.idx;
  }
  for (const ex of extraS1) {
    if (!isSubtype(ex.ty, t2.ty, fuel)) return false;
  }
  if (t1.tag === 'closed') return true;
  if (t1.tag === 'slush') return isSubtype(t1.ty, t2.ty, fuel);
  return t2.ty.tag === 'top';
}

export function recordFieldsToSchema(fields: readonly RecordFieldTy[]): Schema {
  return {
    entries: fields.map((f) => ({ key: colKeyLit(f.name), ty: f.ty })),
    tail: { tag: 'closed' },
    ordered: false,
  };
}

function scDataArgs(
  as1: readonly DataTypeArg[],
  as2: readonly DataTypeArg[],
  nextFuel: number
): boolean {
  if (as1.length !== as2.length) return false;
  for (let i = 0; i < as1.length; i++) {
    const sa = as1[i];
    const ta = as2[i];
    if (sa.variance !== ta.variance) return false;
    switch (sa.variance) {
      case 'cov':
        if (!isSubtype(sa.ty, ta.ty, nextFuel)) return false;
        break;
      case 'contra':
        if (!isSubtype(ta.ty, sa.ty, nextFuel)) return false;
        break;
      case 'inv':
        if (!isSubtype(sa.ty, ta.ty, nextFuel) || !isSubtype(ta.ty, sa.ty, nextFuel)) return false;
        break;
      case 'bivar':
        break;
    }
  }
  return true;
}

export function isSubtype(s: Ty, t: Ty, fuel: number = SUBTYPE_CHECK_FUEL): boolean {
  if (fuel <= 0) return false;
  const nextFuel = fuel - 1;
  if (s.tag === 'bot') return true;
  if (s.tag === 'union') {
    return isSubtype(s.left, t, nextFuel) && isSubtype(s.right, t, nextFuel);
  }
  if (tyEq(s, t)) return true;
  if (t.tag === 'top') return noSurfaceMeth(s);
  if (t.tag === 'union') {
    if (isSubtype(s, t.left, nextFuel) || isSubtype(s, t.right, nextFuel)) return true;
    return s.tag === 'refine' ? isSubtype(s.unfolded, t, nextFuel) : false;
  }
  if (s.tag === 'refine' && t.tag === 'refine') {
    if (
      s.refineId === t.refineId &&
      valIndexListEq(s.valArgs, t.valArgs) &&
      scDataArgs(s.args, t.args, nextFuel) &&
      isSubtype(s.unfolded, t.unfolded, nextFuel)
    ) {
      return true;
    }
    return isSubtype(s.unfolded, t, nextFuel);
  }
  if (s.tag === 'refine') {
    return isSubtype(s.unfolded, t, nextFuel);
  }
  if (s.tag === 'sing-str') {
    if (t.tag === 'str') return true;
    if (t.tag === 'sing-str') return colKeyEq(s.key, t.key);
    return false;
  }
  if (s.tag === 'tvar' && t.tag === 'tvar') {
    return s.idx === t.idx;
  }
  if (s.tag === 'arrow' && t.tag === 'arrow') {
    if (s.params.length !== t.params.length) return false;
    for (let i = 0; i < s.params.length; i++) {
      if (!isSubtype(t.params[i], s.params[i], nextFuel)) return false;
    }
    return isSubtype(s.ret, t.ret, nextFuel);
  }
  if (s.tag === 'meth' && t.tag === 'meth') {
    return isSubtype(t.selfTy, s.selfTy, nextFuel) && isSubtype(s.fnTy, t.fnTy, nextFuel);
  }
  if (s.tag === 'forall' && t.tag === 'forall') {
    return isSubtype(s.body, t.body, nextFuel);
  }
  if (s.tag === 'forall-key' && t.tag === 'forall-key') {
    return colKeyListEq(s.avoid, t.avoid) && isSubtype(s.body, t.body, nextFuel);
  }
  if (s.tag === 'forall-row' && t.tag === 'forall-row') {
    return colKeyListEq(s.avoid, t.avoid) && isSubtype(s.body, t.body, nextFuel);
  }
  if (s.tag === 'mu' && t.tag === 'mu') {
    return tyEq(s.body, t.body);
  }
  if (s.tag === 'tuple' && t.tag === 'tuple') {
    if (s.elems.length !== t.elems.length) return false;
    for (let i = 0; i < s.elems.length; i++) {
      if (!isSubtype(s.elems[i], t.elems[i], nextFuel)) return false;
    }
    return true;
  }
  if (s.tag === 'record' && t.tag === 'record') {
    for (const tf of t.fields) {
      const sf = lookupRecordField(s.fields, tf.name);
      if (sf === undefined) return false;
      if (!isSubtype(sf, tf.ty, nextFuel)) return false;
    }
    return true;
  }
  if (s.tag === 'record' && t.tag === 'open-rec') {
    if (t.schema.tail.tag !== 'closed') return false;
    if (!t.schema.entries.every((e) => e.key.tag === 'lit' && noSurfaceMeth(e.ty))) return false;
    const esFull = buildObjWitness(s.fields, t.schema.entries, nextFuel);
    return scLitKeyObj(s.fields, esFull, esFull, nextFuel) && scKeyLookupInv(esFull, t.schema.entries, nextFuel);
  }
  if (s.tag === 'open-rec' && t.tag === 'record') {
    if (s.schema.tail.tag === 'slush') return false;
    if (!s.schema.entries.every((e) => noSurfaceMeth(e.ty))) return false;
    if (!t.fields.every((f) => nonMethFieldTy(f.ty))) return false;
    for (const tf of t.fields) {
      const sf = lookupSchemaEntry(s.schema.entries, colKeyLit(tf.name));
      if (sf === undefined || !isSubtype(sf, tf.ty, nextFuel)) return false;
    }
    return true;
  }
  if (s.tag === 'open-rec' && t.tag === 'open-rec') {
    if (s.schema.tail.tag === 'slush' || t.schema.tail.tag === 'slush') return false;
    if (!s.schema.entries.every((e) => noSurfaceMeth(e.ty)) || !t.schema.entries.every((e) => noSurfaceMeth(e.ty))) {
      return false;
    }
    if (scOpenSame(s.schema, t.schema, nextFuel)) return true;
    if (t.schema.tail.tag === 'closed') {
      if (scKeyLookupInv(s.schema.entries, t.schema.entries, nextFuel)) return true;
      if (t.schema.entries.every((e) => nonMethFieldTy(e.ty)) && scKeyLookup(s.schema.entries, t.schema.entries, nextFuel)) {
        return true;
      }
    }
    return false;
  }
  if (s.tag === 'table' && t.tag === 'table') {
    return isSchemaSubtype(s.schema, t.schema, false, nextFuel);
  }
  if (s.tag === 'row' && t.tag === 'row') {
    return isSchemaSubtype({ ...s.schema, ordered: false }, { ...t.schema, ordered: false }, false, nextFuel);
  }
  if (s.tag === 'ref' && t.tag === 'ref') {
    return isSubtype(s.ty, t.ty, nextFuel) && isSubtype(t.ty, s.ty, nextFuel);
  }
  if (s.tag === 'raw-array' && t.tag === 'raw-array') {
    return isSubtype(s.ty, t.ty, nextFuel) && isSubtype(t.ty, s.ty, nextFuel);
  }
  if (s.tag === 'data' && t.tag === 'data') {
    return s.adtId === t.adtId && scDataArgs(s.args, t.args, nextFuel);
  }
  return false;
}

export interface SurfaceUnionAlias {
  readonly name: string;
  readonly leafKey: string;
}

export interface FormatSurfaceTyOptions {
  readonly multiline?: boolean;
  readonly maxWidth?: number;
  readonly botAsWildcard?: boolean;
  readonly unionAliases?: readonly SurfaceUnionAlias[];
  readonly refines?: readonly { readonly name: string; readonly isInlinePred?: boolean }[];
}

interface TyFormatStacks {
  readonly ty: readonly string[];
  readonly key: readonly string[];
  readonly row: readonly string[];
}

const TY_PARAM_LETTERS = [
  'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'M', 'N',
  'P', 'Q', 'S', 'T', 'U', 'V', 'W', 'X', 'Y', 'Z',
];

function pickFreshName(base: string, used: ReadonlySet<string>): string {
  if (!used.has(base)) return base;
  let n = 2;
  while (used.has(`${base}${n}`)) n++;
  return `${base}${n}`;
}

function tyMentionsTVarAt(t: Ty, targetIdx: number): boolean {
  switch (t.tag) {
    case 'num':
    case 'str':
    case 'sing-str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
      return false;
    case 'tvar':
      return t.idx === targetIdx;
    case 'arrow':
      return t.params.some((p) => tyMentionsTVarAt(p, targetIdx)) || tyMentionsTVarAt(t.ret, targetIdx);
    case 'meth':
      return tyMentionsTVarAt(t.selfTy, targetIdx) || tyMentionsTVarAt(t.fnTy, targetIdx);
    case 'forall':
    case 'mu':
      return tyMentionsTVarAt(t.body, targetIdx + 1);
    case 'forall-key':
    case 'forall-row':
      return tyMentionsTVarAt(t.body, targetIdx);
    case 'tuple':
      return t.elems.some((e) => tyMentionsTVarAt(e, targetIdx));
    case 'record':
      return t.fields.some((f) => tyMentionsTVarAt(f.ty, targetIdx));
    case 'open-rec':
    case 'table':
    case 'row':
      return (
        t.schema.entries.some((e) => tyMentionsTVarAt(e.ty, targetIdx)) ||
        (t.schema.tail.tag === 'slush' && tyMentionsTVarAt(t.schema.tail.ty, targetIdx))
      );
    case 'ref':
    case 'raw-array':
      return tyMentionsTVarAt(t.ty, targetIdx);
    case 'data':
      return t.args.some((a) => tyMentionsTVarAt(a.ty, targetIdx));
    case 'refine':
      return t.args.some((a) => tyMentionsTVarAt(a.ty, targetIdx)) || tyMentionsTVarAt(t.unfolded, targetIdx);
    case 'union':
      return tyMentionsTVarAt(t.left, targetIdx) || tyMentionsTVarAt(t.right, targetIdx);
  }
}

function collectUnionBranches(t: Ty, out: Ty[]): void {
  if (t.tag === 'union') {
    collectUnionBranches(t.left, out);
    collectUnionBranches(t.right, out);
  } else {
    out.push(t);
  }
}

export function computeUnionLeafKey(
  t: Ty,
  adts?: readonly Pick<AdtDecl, 'name'>[]
): string | undefined {
  if (t.tag !== 'union') return undefined;
  const leaves: Ty[] = [];
  collectUnionBranches(t, leaves);
  const formatted: string[] = [];
  for (const lf of leaves) {
    const s = formatSurfaceTy(lf, adts);
    if (!formatted.includes(s)) formatted.push(s);
  }
  if (formatted.length < 2) return undefined;
  return [...formatted].sort().join('|');
}

function formatColKeyWithStacks(k: ColKey, stacks: TyFormatStacks): string {
  if (k.tag === 'lit') {
    if (k.name.startsWith('$__sp_k')) return '_';
    return /^[A-Za-z_][A-Za-z0-9_-]*$/.test(k.name) ? k.name : JSON.stringify(k.name);
  }
  const pos = stacks.key.length - 1 - k.idx;
  const nm = pos >= 0 && pos < stacks.key.length ? stacks.key[pos] : `K${k.idx}`;
  return `[${nm}]`;
}

function formatRecordKeyName(name: string): string {
  return /^[A-Za-z_][A-Za-z0-9_-]*$/.test(name) ? name : JSON.stringify(name);
}

export function formatSurfaceTy(
  t0: Ty,
  adts?: readonly Pick<AdtDecl, 'name'>[],
  opts?: FormatSurfaceTyOptions
): string {
  const multiline = Boolean(opts?.multiline);
  const maxWidth = opts?.maxWidth ?? 76;
  const botLabel = opts?.botAsWildcard ? '_' : 'Bot';

  function fmt(t: Ty, stacks: TyFormatStacks, indent: number, inRecordField: boolean): string {
    if (t.tag === 'forall' || t.tag === 'forall-key' || t.tag === 'forall-row') {
      const used = new Set<string>([...stacks.ty, ...stacks.key, ...stacks.row]);
      const kinds: ('ty' | 'key' | 'row')[] = [];
      let cur: Ty = t;
      while (cur.tag === 'forall' || cur.tag === 'forall-key' || cur.tag === 'forall-row') {
        kinds.push(cur.tag === 'forall' ? 'ty' : cur.tag === 'forall-key' ? 'key' : 'row');
        cur = cur.body;
      }
      const totalKeys = kinds.filter((k) => k === 'key').length;
      const totalRows = kinds.filter((k) => k === 'row').length;
      const nextTy = [...stacks.ty];
      const nextKey = [...stacks.key];
      const nextRow = [...stacks.row];
      const headerNames: string[] = [];
      let tyOrd = 0;
      let keyOrd = 0;
      let rowOrd = 0;
      for (const k of kinds) {
        let nm: string;
        if (k === 'ty') {
          const base = tyOrd < TY_PARAM_LETTERS.length ? TY_PARAM_LETTERS[tyOrd] : `T${tyOrd - TY_PARAM_LETTERS.length + 1}`;
          tyOrd++;
          nm = pickFreshName(base, used);
          nextTy.push(nm);
        } else if (k === 'key') {
          keyOrd++;
          const base = totalKeys === 1 && !used.has('K') ? 'K' : `K${keyOrd}`;
          nm = pickFreshName(base, used);
          nextKey.push(nm);
        } else {
          rowOrd++;
          const base = totalRows === 1 && !used.has('R') ? 'R' : `R${rowOrd}`;
          nm = pickFreshName(base, used);
          nextRow.push(nm);
        }
        used.add(nm);
        headerNames.push(nm);
      }
      const bodyStr = fmt(cur, { ty: nextTy, key: nextKey, row: nextRow }, indent, false);
      return `<${headerNames.join(', ')}>${bodyStr}`;
    }

    switch (t.tag) {
      case 'num': return 'Number';
      case 'str': return 'String';
      case 'sing-str': {
        if (t.key.tag === 'lit') {
          return t.key.name.startsWith('$__sp_k') ? 'String' : JSON.stringify(t.key.name);
        }
        const pos = stacks.key.length - 1 - t.key.idx;
        return pos >= 0 && pos < stacks.key.length ? stacks.key[pos] : `K${t.key.idx}`;
      }
      case 'bool': return 'Boolean';
      case 'nothing': return 'Nothing';
      case 'top': return 'Any';
      case 'bot': return botLabel;
      case 'tvar': {
        const pos = stacks.ty.length - 1 - t.idx;
        return pos >= 0 && pos < stacks.ty.length ? stacks.ty[pos] : `'T${t.idx}`;
      }
      case 'arrow':
        return `(${t.params.map((p) => fmt(p, stacks, indent, false)).join(', ')} -> ${fmt(t.ret, stacks, indent, false)})`;
      case 'meth': {
        const used = new Set<string>([...stacks.ty, ...stacks.key, ...stacks.row]);
        const kinds: ('ty' | 'key' | 'row')[] = [];
        let cur: Ty = t.fnTy;
        while (cur.tag === 'forall' || cur.tag === 'forall-key' || cur.tag === 'forall-row') {
          kinds.push(cur.tag === 'forall' ? 'ty' : cur.tag === 'forall-key' ? 'key' : 'row');
          cur = cur.body;
        }
        const totalKeys = kinds.filter((k) => k === 'key').length;
        const totalRows = kinds.filter((k) => k === 'row').length;
        const nextTy = [...stacks.ty];
        const nextKey = [...stacks.key];
        const nextRow = [...stacks.row];
        const headerNames: string[] = [];
        let tyOrd = 0;
        let keyOrd = 0;
        let rowOrd = 0;
        for (const k of kinds) {
          let nm: string;
          if (k === 'ty') {
            const base = tyOrd < TY_PARAM_LETTERS.length ? TY_PARAM_LETTERS[tyOrd] : `T${tyOrd - TY_PARAM_LETTERS.length + 1}`;
            tyOrd++;
            nm = pickFreshName(base, used);
            nextTy.push(nm);
          } else if (k === 'key') {
            keyOrd++;
            const base = totalKeys === 1 && !used.has('K') ? 'K' : `K${keyOrd}`;
            nm = pickFreshName(base, used);
            nextKey.push(nm);
          } else {
            rowOrd++;
            const base = totalRows === 1 && !used.has('R') ? 'R' : `R${rowOrd}`;
            nm = pickFreshName(base, used);
            nextRow.push(nm);
          }
          used.add(nm);
          headerNames.push(nm);
        }
        const fnStacks: TyFormatStacks = { ty: nextTy, key: nextKey, row: nextRow };
        const polyPrefix = headerNames.length > 0 ? `<${headerNames.join(', ')}>` : '';
        if (cur.tag === 'arrow') {
          const ps = cur.params.map((p) => fmt(p, fnStacks, indent, false));
          if (inRecordField) {
            const head = ps.length > 0 ? `self, ${ps.join(', ')}` : 'self';
            return `method${polyPrefix}(${head} -> ${fmt(cur.ret, fnStacks, indent, false)})`;
          }
          const selfStr = fmt(t.selfTy, stacks, indent, false);
          return `method${polyPrefix}(${[selfStr, ...ps].join(', ')} -> ${fmt(cur.ret, fnStacks, indent, false)})`;
        }
        return `method(${inRecordField ? 'self' : fmt(t.selfTy, stacks, indent, false)} -> ${fmt(t.fnTy, stacks, indent, false)})`;
      }
      case 'mu': {
        const used = new Set<string>([...stacks.ty, ...stacks.key, ...stacks.row]);
        const mentionsSelf = tyMentionsTVarAt(t.body, 0);
        const selfName = mentionsSelf ? pickFreshName('Self', used) : '_';
        return fmt(t.body, { ty: [...stacks.ty, selfName], key: stacks.key, row: stacks.row }, indent, false);
      }
      case 'tuple':
        return `{${t.elems.map((e) => fmt(e, stacks, indent, false)).join('; ')}}`;
      case 'record': {
        if (t.fields.length === 0) return '{}';
        const singleItems = t.fields.map(
          (f) => `${formatRecordKeyName(f.name)} :: ${fmt(f.ty, stacks, indent, true)}`
        );
        const single = `{ ${singleItems.join(', ')} }`;
        if (!multiline || t.fields.length < 2 || (indent + single.length <= maxWidth && !single.includes('\n'))) {
          return single;
        }
        const pad = ' '.repeat(indent + 2);
        const closePad = ' '.repeat(indent);
        const multiItems = t.fields.map(
          (f) => `${pad}${formatRecordKeyName(f.name)} :: ${fmt(f.ty, stacks, indent + 2, true)}`
        );
        return `{\n${multiItems.join(',\n')}\n${closePad}}`;
      }
      case 'open-rec':
        return fmtSchema(t.schema, stacks, indent, '');
      case 'table': {
        const ctor = t.schema.ordered ? 'OrderedTable' : 'Table';
        return fmtSchema(t.schema, stacks, indent, ctor);
      }
      case 'row':
        return fmtSchema(t.schema, stacks, indent, 'Row');
      case 'ref':
        return `Ref<${fmt(t.ty, stacks, indent, false)}>`;
      case 'raw-array':
        return `RawArray<${fmt(t.ty, stacks, indent, false)}>`;
      case 'data': {
        const name = adts && adts[t.adtId] ? adts[t.adtId].name : `ADT#${t.adtId}`;
        if (t.args.length === 0) return name;
        return `${name}<${t.args.map((a) => fmt(a.ty, stacks, indent, false)).join(', ')}>`;
      }
      case 'refine': {
        const rInfo = opts?.refines && opts.refines[t.refineId];
        if (!rInfo) return fmt(t.unfolded, stacks, indent, inRecordField);
        if (rInfo.isInlinePred) {
          return `${fmt(t.unfolded, stacks, indent, false)}%(${rInfo.name})`;
        }
        if (t.args.length === 0) return rInfo.name;
        return `${rInfo.name}<${t.args.map((a) => fmt(a.ty, stacks, indent, false)).join(', ')}>`;
      }
      case 'union': {
        const leaves: Ty[] = [];
        collectUnionBranches(t, leaves);
        const formattedLeaves: string[] = [];
        for (const lf of leaves) {
          const s = fmt(lf, stacks, indent, false);
          if (!formattedLeaves.includes(s)) formattedLeaves.push(s);
        }
        if (formattedLeaves.length === 1) return formattedLeaves[0];
        if (opts?.unionAliases && opts.unionAliases.length > 0) {
          const canonKey = [...formattedLeaves].sort().join('|');
          const hit = opts.unionAliases.find((a) => a.leafKey === canonKey);
          if (hit) return hit.name;
        }
        return `Union<${formattedLeaves.join(', ')}>`;
      }
    }
  }

  function fmtSchema(s: Schema, stacks: TyFormatStacks, indent: number, wrapperCtor: string): string {
    const visibleEntries = s.entries.filter(
      (e) => !(e.key.tag === 'lit' && e.key.name.startsWith('$__sp_k'))
    );
    let tailStr = '';
    if (s.tail.tag === 'slush') {
      tailStr = s.tail.ty.tag === 'top' ? ' | ...Any' : ` | ...${fmt(s.tail.ty, stacks, indent, false)}`;
    } else if (s.tail.tag === 'rvar') {
      const pos = stacks.row.length - 1 - s.tail.idx;
      const rNm = pos >= 0 && pos < stacks.row.length ? stacks.row[pos] : `R${s.tail.idx}`;
      tailStr = ` | ${rNm}`;
    }

    const wrap = (inner: string): string => (wrapperCtor ? `${wrapperCtor}<${inner}>` : inner);

    if (visibleEntries.length === 0) {
      if (tailStr.startsWith(' | ')) {
        return wrap(`{ | ${tailStr.slice(3)} }`);
      }
      return wrap('{}');
    }

    const singleEntries = visibleEntries.map(
      (e) => `${formatColKeyWithStacks(e.key, stacks)} :: ${fmt(e.ty, stacks, indent, false)}`
    );
    const singleInner = `{ ${singleEntries.join(', ')}${tailStr} }`;
    const singleFull = wrap(singleInner);
    if (!multiline || (visibleEntries.length < 2 && !singleInner.includes('\n')) || (indent + singleFull.length <= maxWidth && !singleFull.includes('\n'))) {
      return singleFull;
    }

    const pad = ' '.repeat(indent + 2);
    const closePad = ' '.repeat(indent);
    const multiEntries = visibleEntries.map(
      (e) => `${pad}${formatColKeyWithStacks(e.key, stacks)} :: ${fmt(e.ty, stacks, indent + 2, false)}`
    );
    const tailLine = tailStr.startsWith(' | ') ? `\n${pad}| ${tailStr.slice(3)}` : '';
    const multiInner = `{\n${multiEntries.join(',\n')}${tailLine}\n${closePad}}`;
    return wrap(multiInner);
  }

  return fmt(t0, { ty: [], key: [], row: [] }, 0, false);
}

export function formatTy(t: Ty, adts?: readonly Pick<AdtDecl, 'name'>[]): string {
  return formatSurfaceTy(t, adts);
}

export function checkVariance(pos: boolean, v: Variance, idx: number, t: Ty): boolean {
  switch (t.tag) {
    case 'num':
    case 'str':
    case 'sing-str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
      return true;
    case 'tvar':
      if (t.idx !== idx) return true;
      if (v === 'inv') return true;
      if (v === 'bivar') return false;
      if (v === 'cov') return pos;
      return !pos;
    case 'arrow':
      return t.params.every((p) => checkVariance(!pos, v, idx, p)) && checkVariance(pos, v, idx, t.ret);
    case 'meth':
      return checkVariance(!pos, v, idx, t.selfTy) && checkVariance(pos, v, idx, t.fnTy);
    case 'forall':
    case 'mu':
      return checkVariance(pos, v, idx + 1, t.body);
    case 'forall-key':
    case 'forall-row':
      return checkVariance(pos, v, idx, t.body);
    case 'tuple':
      return t.elems.every((e) => checkVariance(pos, v, idx, e));
    case 'record':
      return t.fields.every((f) => checkVariance(pos, v, idx, f.ty));
    case 'open-rec': {
      const s = t.schema;
      if (s.tail.tag === 'slush') return false;
      return s.entries.every((e) => checkVariance(pos, v, idx, e.ty) && checkVariance(!pos, v, idx, e.ty));
    }
    case 'table':
    case 'row': {
      const s = t.schema;
      const entriesOk = s.entries.every((e) => checkVariance(pos, v, idx, e.ty));
      if (!entriesOk) return false;
      if (s.tail.tag === 'slush') return checkVariance(pos, v, idx, s.tail.ty);
      return true;
    }
    case 'ref':
    case 'raw-array':
      return checkVariance(true, v, idx, t.ty) && checkVariance(false, v, idx, t.ty);
    case 'union':
      return checkVariance(pos, v, idx, t.left) && checkVariance(pos, v, idx, t.right);
    case 'data':
      return t.args.every((a) => {
        switch (a.variance) {
          case 'cov':
            return checkVariance(pos, v, idx, a.ty);
          case 'contra':
            return checkVariance(!pos, v, idx, a.ty);
          case 'inv':
            return checkVariance(true, v, idx, a.ty) && checkVariance(false, v, idx, a.ty);
          case 'bivar':
            return true;
        }
      });
    case 'refine':
      return (
        t.args.every((a) => {
          switch (a.variance) {
            case 'cov':
              return checkVariance(pos, v, idx, a.ty);
            case 'contra':
              return checkVariance(!pos, v, idx, a.ty);
            case 'inv':
              return checkVariance(true, v, idx, a.ty) && checkVariance(false, v, idx, a.ty);
            case 'bivar':
              return true;
          }
        }) && checkVariance(pos, v, idx, t.unfolded)
      );
  }
}

export function computeAdtVariances(
  selfAdtId: number,
  arity: number,
  rawFieldTys: readonly Ty[],
  knownAdts: readonly AdtDecl[]
): Variance[] {
  const cur: Variance[] = new Array(arity).fill('bivar');

  function patchSelfVariances(t: Ty): Ty {
    switch (t.tag) {
      case 'num':
      case 'str':
      case 'sing-str':
      case 'bool':
      case 'nothing':
      case 'top':
      case 'bot':
      case 'tvar':
        return t;
      case 'arrow':
        return tyArrow(t.params.map(patchSelfVariances), patchSelfVariances(t.ret));
      case 'meth':
        return tyMeth(
          patchSelfVariances(t.selfTy),
          patchSelfVariances(t.fnTy)
        );
      case 'forall':
        return tyForall(patchSelfVariances(t.body));
      case 'forall-key':
        return tyForallKey(t.avoid, patchSelfVariances(t.body));
      case 'forall-row':
        return tyForallRow(t.avoid, patchSelfVariances(t.body));
      case 'mu':
        return tyMu(patchSelfVariances(t.body));
      case 'tuple':
        return tyTuple(t.elems.map(patchSelfVariances));
      case 'record':
        return tyRecord(t.fields.map((f) => ({ name: f.name, ty: patchSelfVariances(f.ty) })));
      case 'open-rec':
        return tyOpenRec({
          entries: t.schema.entries.map((e) => ({ key: e.key, ty: patchSelfVariances(e.ty) })),
          tail: t.schema.tail.tag === 'slush' ? { tag: 'slush', ty: patchSelfVariances(t.schema.tail.ty) } : t.schema.tail,
          ordered: t.schema.ordered,
        });
      case 'table':
        return tyTable({
          entries: t.schema.entries.map((e) => ({ key: e.key, ty: patchSelfVariances(e.ty) })),
          tail: t.schema.tail.tag === 'slush' ? { tag: 'slush', ty: patchSelfVariances(t.schema.tail.ty) } : t.schema.tail,
          ordered: t.schema.ordered,
        });
      case 'row':
        return tyRow({
          entries: t.schema.entries.map((e) => ({ key: e.key, ty: patchSelfVariances(e.ty) })),
          tail: t.schema.tail.tag === 'slush' ? { tag: 'slush', ty: patchSelfVariances(t.schema.tail.ty) } : t.schema.tail,
          ordered: t.schema.ordered,
        });
      case 'ref':
        return tyRef(patchSelfVariances(t.ty));
      case 'raw-array':
        return tyRawArray(patchSelfVariances(t.ty));
      case 'union':
        return tyUnion(patchSelfVariances(t.left), patchSelfVariances(t.right));
      case 'data': {
        const vars = t.adtId === selfAdtId
          ? cur
          : knownAdts[t.adtId]?.variances;
        return tyData(
          t.adtId,
          t.args.map((a, idx) => ({
            variance: vars && idx < vars.length ? vars[idx] : a.variance,
            ty: patchSelfVariances(a.ty),
          }))
        );
      }
      case 'refine':
        return tyRefine(
          t.refineId,
          t.args.map((a) => ({ variance: a.variance, ty: patchSelfVariances(a.ty) })),
          t.valArgs,
          patchSelfVariances(t.unfolded)
        );
    }
  }

  const order: Variance[] = ['bivar', 'cov', 'contra', 'inv'];
  let changed = true;
  while (changed) {
    changed = false;
    const patched = rawFieldTys.map(patchSelfVariances);
    for (let i = 0; i < arity; i++) {
      while (cur[i] !== 'inv') {
        const ok = patched.every((ft) => checkVariance(true, cur[i], i, ft));
        if (ok) break;
        if (cur[i] === 'bivar') {
          const covOk = patched.every((ft) => checkVariance(true, 'cov', i, ft));
          if (covOk) {
            cur[i] = 'cov';
            changed = true;
            break;
          }
          const contraOk = patched.every((ft) => checkVariance(true, 'contra', i, ft));
          if (contraOk) {
            cur[i] = 'contra';
            changed = true;
            break;
          }
          cur[i] = 'inv';
          changed = true;
          break;
        } else {
          const nextIdx = order.indexOf(cur[i]) + 1;
          cur[i] = nextIdx < order.length ? order[nextIdx] : 'inv';
          changed = true;
        }
      }
    }
  }
  return cur;
}

const NO_EQUALS_HOOK_FUEL = 16;

function noEqualsHookPoly(
  adts: readonly AdtDecl[],
  isNow: boolean,
  allowTVars: number,
  seenAdts: readonly number[],
  fuel: number,
  t: Ty
): boolean {
  if (fuel <= 0) return false;
  const f1 = fuel - 1;
  switch (t.tag) {
    case 'num':
    case 'str':
    case 'sing-str':
    case 'bool':
    case 'nothing':
    case 'bot':
      return true;
    case 'tvar':
      return t.idx < allowTVars;
    case 'top':
    case 'arrow':
    case 'meth':
    case 'forall':
    case 'forall-key':
    case 'forall-row':
    case 'mu':
    case 'record':
    case 'open-rec':
      return false;
    case 'ref':
      return !isNow || noEqualsHookPoly(adts, isNow, allowTVars, seenAdts, f1, t.ty);
    case 'raw-array':
      return !isNow || noEqualsHookPoly(adts, isNow, allowTVars, seenAdts, f1, t.ty);
    case 'tuple':
      return t.elems.every((el) => noEqualsHookPoly(adts, isNow, allowTVars, seenAdts, f1, el));
    case 'row':
    case 'table': {
      const tl = t.schema.tail;
      if (tl.tag === 'rvar') return false;
      if (tl.tag === 'slush' && !noEqualsHookPoly(adts, isNow, allowTVars, seenAdts, f1, tl.ty)) {
        return false;
      }
      return t.schema.entries.every((en) => noEqualsHookPoly(adts, isNow, allowTVars, seenAdts, f1, en.ty));
    }
    case 'data': {
      const adt = adts[t.adtId];
      if (!adt || adt.equalsHook !== undefined) return false;
      if (t.args.length !== adt.variances.length) return false;
      for (let i = 0; i < t.args.length; i++) {
        if (t.args[i].variance !== adt.variances[i]) return false;
        if (!noEqualsHookPoly(adts, isNow, allowTVars, seenAdts, f1, t.args[i].ty)) return false;
      }
      if (seenAdts.includes(t.adtId)) return true;
      const nextSeen = [t.adtId, ...seenAdts];
      const nVars = adt.variances.length;
      return adt.variants.every((vd) =>
        vd.fields.every((fl) => noEqualsHookPoly(adts, isNow, nVars, nextSeen, f1, fl.ty))
      );
    }
    case 'refine':
      return noEqualsHookPoly(adts, isNow, allowTVars, seenAdts, f1, t.unfolded);
    case 'union':
      return (
        noEqualsHookPoly(adts, isNow, allowTVars, seenAdts, f1, t.left) &&
        noEqualsHookPoly(adts, isNow, allowTVars, seenAdts, f1, t.right)
      );
  }
}

export function noEqualsHook(adts: readonly AdtDecl[], isNow: boolean, t: Ty): boolean {
  return noEqualsHookPoly(adts, isNow, 0, [], NO_EQUALS_HOOK_FUEL, t);
}
