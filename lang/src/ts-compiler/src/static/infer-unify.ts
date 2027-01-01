import { Loc, dummyLoc } from '../srcloc';
import { StaticCompileError, StaticTypeError } from './errors';
import {
  InferContext,
  currentDiagContextSuffix,
  freshKUVar,
  freshRUVar,
  freshSkolemId,
  freshUVar,
  withDiagContext,
  withDiagSchemaEntryContext,
} from './infer-context';
import { suggestClosestIdentifier } from './infer-prepass';
import {
  inferAdtMethodProjection,
  inferTableMethodAccess,
  instantiateFieldForallIfNeeded,
  lookupISchemaEntry,
  schemaJoinAllCols,
} from './infer-tables';
import {
  ActiveVarBuckets,
  AdtMeta,
  DeferredExtendInfo,
  EMPTY_ZONK_STACKS,
  ICasesBranch,
  IColKey,
  IDataArg,
  IExpr,
  IMuObjNode,
  IPolyArg,
  IPolyBinder,
  IRecordField,
  IRowTail,
  ISchema,
  ISchemaEntry,
  ITy,
  LocalEntry,
  PolyScheme,
  ScopeEnv,
  SkolemSubstMaps,
  TypeBinding,
  UVarNode,
  ZonkStacks,
  collectActiveUVars,
  collectActiveVarsAll,
  collectUVarVariance,
  deref,
  derefKey,
  hasActiveUVar,
  iColKeySame,
  iklit,
  ityArrow,
  ityBot,
  ityContainsRefine,
  ityData,
  ityNum,
  ityOpenRec,
  ityRawArray,
  ityRecord,
  ityRef,
  ityRefine,
  ityRow,
  ityStr,
  ityTable,
  ityTop,
  mkRaiseFieldNotFoundIExpr,
  ityTuple,
  ityUnion,
  noISurfaceMeth,
  normalizeISchema,
  occursInAndAdjustLevel,
  pickDefaultKeyName,
  pushKeyToStacks,
  pushRowToStacks,
  pushTyToStacks,
  sameValIndex,
  shiftIExprBvars,
  stripEscapingLocalValIndices,
  substITyDb0,
  substSkolemsAll,
  substSkolemsColKey,
  substSkolemsITy,
  unfoldRefineAll,
} from './infer-types';
import {
  ColKey,
  RecordFieldTy,
  RowTail,
  Schema,
  SchemaEntry,
  Ty,
  colKeyLit,
  colKeyVar,
  tyArrow,
  tyBool,
  tyBot,
  tyData,
  tyForall,
  tyForallKey,
  tyForallRow,
  tyMeth,
  tyMu,
  tyNothing,
  tyNum,
  tyOpenRec,
  tyRawArray,
  tyRecord,
  tyRef,
  tyRefine,
  tyRow,
  tySingStr,
  tyStr,
  tyTable,
  tyTop,
  tyTuple,
  tyUnion,
  tyVar,
} from './ir';
import {
  SurfaceUnionAlias,
  computeUnionLeafKey,
  formatSurfaceTy,
  formatTy,
  isSubtype,
  lookupRecordField,
  lookupSchemaEntry,
  substRefineDeclValParams,
  substTyList,
  unfoldMu,
  validSelfCheck,
} from './types';

export function formatIColKey(k0: IColKey): string {
  const k = derefKey(k0);
  switch (k.tag) {
    case 'klit': return `'${k.name}'`;
    case 'kskolem': return k.name;
    case 'kdb': return `K#${k.idx}`;
    case 'kuvar': return `?K${k.id}`;
  }
}

export function collectAdtMemberNames(meta: AdtMeta): string[] {
  const seen = new Set<string>();
  const out: string[] = [];
  for (const vfs of meta.variantFieldITys) {
    for (const vf of vfs) {
      if (!vf.name.startsWith('$') && !seen.has(vf.name)) {
        seen.add(vf.name);
        out.push(vf.name);
      }
    }
  }
  for (const mk of meta.methods.keys()) {
    if (!mk.startsWith('_') && !mk.startsWith('$') && !seen.has(mk)) {
      seen.add(mk);
      out.push(mk);
    }
  }
  if (meta.name === 'Array' && !seen.has('sort-nums')) {
    seen.add('sort-nums');
    out.push('sort-nums');
  }
  return out;
}

export function formatMissingAdtFieldMsg(meta: AdtMeta, field: string): string {
  const avail = collectAdtMemberNames(meta);
  const hint = suggestClosestIdentifier(field, avail);
  const hintStr = hint !== undefined ? ` — did you mean '${hint}'?` : '';
  const availStr = avail.length > 0 && avail.length <= 12 ? ` (available: ${avail.join(', ')})` : '';
  return `Type '${meta.name}' has no field or method '${field}'${hintStr}${availStr}`;
}

export function formatMissingRecordFieldMsg(availNames: readonly string[], field: string): string {
  const clean = availNames.filter((n) => !n.startsWith('$') && !n.startsWith('_'));
  const hint = suggestClosestIdentifier(field, clean);
  const hintStr = hint !== undefined ? ` — did you mean '${hint}'?` : '';
  const availStr = clean.length > 0 && clean.length <= 12 ? ` (available: ${clean.join(', ')})` : '';
  return `Object has no field or method '${field}'${hintStr}${availStr}`;
}

export function describeStructuralMismatch(st: InferContext, expTy: Ty, gotTy: Ty): string {
  if ((expTy.tag === 'table' && gotTy.tag === 'table') || (expTy.tag === 'row' && gotTy.tag === 'row')) {
    const noun = 'column';
    for (const ee of expTy.schema.entries) {
      if (ee.key.tag !== 'lit' || ee.key.name.startsWith('$')) continue;
      const ge = lookupSchemaEntry(gotTy.schema.entries, ee.key);
      if (ge === undefined && gotTy.schema.tail.tag === 'closed') {
        return `(missing ${noun} '${ee.key.name}')`;
      }
      if (ge !== undefined && !isSubtype(ge, ee.ty)) {
        return `(${noun} '${ee.key.name}' has type ${formatTy(ge, st.adts)}, expected ${formatTy(ee.ty, st.adts)})`;
      }
    }
  }
  if (expTy.tag === 'record' && gotTy.tag === 'record') {
    for (const ef of expTy.fields) {
      const gf = lookupRecordField(gotTy.fields, ef.name);
      if (gf === undefined) {
        return `(missing field '${ef.name}')`;
      }
      if (!isSubtype(gf, ef.ty)) {
        return `(field '${ef.name}' has type ${formatTy(gf, st.adts)}, expected ${formatTy(ef.ty, st.adts)})`;
      }
    }
  }
  return '';
}

export function indentLinesAfterFirst(s: string, spaces: number): string {
  const pad = ' '.repeat(spaces);
  return s
    .split('\n')
    .map((line, idx) => (idx === 0 ? line : pad + line))
    .join('\n');
}

export function formatTypeMismatchMsg(st: InferContext, expTy: Ty, gotTy0: Ty, scopeForAliases?: ScopeEnv): string {
  const gotTy = expTy.tag !== 'sing-str' && gotTy0.tag === 'sing-str' ? tyStr : gotTy0;
  const ctxSuffix = currentDiagContextSuffix(st);
  const uAliases = buildFormatUnionAliasesForTypes(st, 
    scopeForAliases ? scopeForAliases.types : st.activeFormatTypesMap
  );
  const expSingle = formatSurfaceTy(expTy, st.adts, { unionAliases: uAliases, refines: st.refines });
  const gotSingle = formatSurfaceTy(gotTy, st.adts, { unionAliases: uAliases, refines: st.refines });
  const detail = describeStructuralMismatch(st, expTy, gotTy);
  if (expSingle.length + gotSingle.length <= 68 && !expSingle.includes('\n') && !gotSingle.includes('\n')) {
    return `Type mismatch${ctxSuffix}: expected ${expSingle}, got ${gotSingle}${detail ? ' ' + detail : ''}`;
  }
  const expMulti = indentLinesAfterFirst(
    formatSurfaceTy(expTy, st.adts, { multiline: true, maxWidth: 64, unionAliases: uAliases, refines: st.refines }),
    12
  );
  const gotMulti = indentLinesAfterFirst(
    formatSurfaceTy(gotTy, st.adts, { multiline: true, maxWidth: 64, unionAliases: uAliases, refines: st.refines }),
    12
  );
  const detailLine = detail ? `\n      note: ${detail.replace(/^\(|\)$/g, '')}` : '';
  return `Type mismatch${ctxSuffix}:\n  expected: ${expMulti}\n       got: ${gotMulti}${detailLine}`;
}

export function canKeysBeApart(a0: IColKey, b0: IColKey): boolean {
  const a = derefKey(a0);
  const b = derefKey(b0);
  if (iColKeySame(a, b)) return false;
  if (a.tag === 'klit' && b.tag === 'klit') return a.name !== b.name;
  return true;
}

export function addUniqueIColKey(list: IColKey[], item: IColKey): void {
  const di = derefKey(item);
  if (!list.some((x) => iColKeySame(x, di))) {
    list.push(di);
  }
}

export function requireKeyApart(st: InferContext, k1: IColKey, k2: IColKey, loc: Loc): void {
  const dk1 = derefKey(k1);
  const dk2 = derefKey(k2);
  if (iColKeySame(dk1, dk2)) {
    throw new StaticTypeError(
      `Duplicate or aliasing column/field key ${formatIColKey(dk1)}`,
      loc,
      'apartness-violation'
    );
  }
  if (dk1.tag === 'klit' && dk2.tag === 'klit') {
    return;
  }
  if (dk1.tag === 'kuvar' && dk1.generalizedParamId === undefined) {
    addUniqueIColKey(dk1.avoid, dk2);
  }
  if (dk2.tag === 'kuvar' && dk2.generalizedParamId === undefined) {
    addUniqueIColKey(dk2.avoid, dk1);
  }
  st.apartPairs.push({ a: dk1, b: dk2, loc });
}

export function requireKeyApartFromSchema(st: InferContext, k0: IColKey, s0: ISchema, loc: Loc): void {
  const k = derefKey(k0);
  const s = normalizeISchema(s0);
  for (const e of s.entries) {
    requireKeyApart(st, k, e.key, loc);
  }
  switch (s.tail.tag) {
    case 'closed':
      return;
    case 'slush':
      throw new StaticTypeError(
        `Cannot guarantee column ${formatIColKey(k)} is absent from open slush schema`,
        loc,
        'apartness-violation'
      );
    case 'rskolem':
      st.rowAvoidConstraints.push({ rowId: s.tail.id, key: k, loc });
      return;
    case 'ruvar':
      if (s.tail.generalizedParamId !== undefined) {
        st.rowAvoidConstraints.push({ rowId: s.tail.generalizedParamId, key: k, loc });
      } else {
        s.tail.requiresNonSlush = true;
        addUniqueIColKey(s.tail.avoid, k);
      }
      return;
    case 'rdb':
      return;
  }
}

export function unifyKey(st: InferContext, a0: IColKey, b0: IColKey, loc: Loc): void {
  const a = derefKey(a0);
  const b = derefKey(b0);
  if (iColKeySame(a, b)) return;
  if (a.tag === 'kuvar' && a.generalizedParamId === undefined) {
    if (b.tag === 'kuvar' && b.generalizedParamId === undefined) {
      if (a.level < b.level) b.level = a.level;
      else a.level = b.level;
    }
    const avs = a.avoid.slice();
    a.link = b;
    for (const av of avs) {
      requireKeyApart(st, b, av, loc);
    }
    return;
  }
  if (b.tag === 'kuvar' && b.generalizedParamId === undefined) {
    const avs = b.avoid.slice();
    b.link = a;
    for (const av of avs) {
      requireKeyApart(st, a, av, loc);
    }
    return;
  }
  throw new StaticTypeError(
    `Column/field key mismatch: expected ${formatIColKey(b)}, got ${formatIColKey(a)}`,
    loc
  );
}

export function canonicalizeBinderKeyRef(k0: IColKey): IColKey {
  const k = derefKey(k0);
  if (k.tag === 'kuvar' && k.generalizedParamId !== undefined) {
    return { tag: 'kskolem', id: k.generalizedParamId, name: `K${k.generalizedParamId}` };
  }
  return k;
}

export function collectKeyBinderAvoid(
  st: InferContext,
  paramId: number,
  existingAvoid: readonly IColKey[],
  isAllowed: (ck: IColKey) => boolean
): IColKey[] {
  const collected: IColKey[] = [];
  for (const existing of existingAvoid) {
    const ce = canonicalizeBinderKeyRef(existing);
    if (isAllowed(ce)) addUniqueIColKey(collected, ce);
  }
  for (const kv of st.allKUVars) {
    if (kv.generalizedParamId === paramId) {
      for (const av of kv.avoid) {
        const ce = canonicalizeBinderKeyRef(av);
        if (isAllowed(ce)) addUniqueIColKey(collected, ce);
      }
    }
  }
  for (const pair of st.apartPairs) {
    const ca = canonicalizeBinderKeyRef(pair.a);
    const cb = canonicalizeBinderKeyRef(pair.b);
    if (ca.tag === 'kskolem' && ca.id === paramId && isAllowed(cb)) {
      addUniqueIColKey(collected, cb);
    } else if (cb.tag === 'kskolem' && cb.id === paramId && isAllowed(ca)) {
      addUniqueIColKey(collected, ca);
    }
  }
  return collected;
}

export function collectRowBinderAvoid(
  st: InferContext,
  paramId: number,
  existingAvoid: readonly IColKey[],
  isAllowed: (ck: IColKey) => boolean
): IColKey[] {
  const collected: IColKey[] = [];
  for (const existing of existingAvoid) {
    const ce = canonicalizeBinderKeyRef(existing);
    if (isAllowed(ce)) addUniqueIColKey(collected, ce);
  }
  for (const rv of st.allRUVars) {
    if (rv.generalizedParamId === paramId) {
      for (const av of rv.avoid) {
        const ce = canonicalizeBinderKeyRef(av);
        if (isAllowed(ce)) addUniqueIColKey(collected, ce);
      }
    }
  }
  for (const rc of st.rowAvoidConstraints) {
    if (rc.rowId === paramId) {
      const ce = canonicalizeBinderKeyRef(rc.key);
      if (isAllowed(ce)) addUniqueIColKey(collected, ce);
    }
  }
  return collected;
}

export function makeInScopeKeyAllowPred(inScopeKeyIds: ReadonlySet<number>): (ck: IColKey) => boolean {
  return (ck: IColKey): boolean => {
    if (ck.tag === 'klit' || ck.tag === 'kdb') return true;
    if (ck.tag === 'kskolem') return inScopeKeyIds.has(ck.id);
    return false;
  };
}

export function refreshBindersAvoidsInPlace(
  st: InferContext,
  binders: readonly IPolyBinder[],
  outerKeyIds: readonly number[] = []
): void {
  const inScope = new Set<number>(outerKeyIds);
  for (const b of binders) {
    if (b.kind === 'key') {
      b.avoid = collectKeyBinderAvoid(st, b.id, b.avoid, makeInScopeKeyAllowPred(inScope));
      inScope.add(b.id);
    } else if (b.kind === 'row') {
      b.avoid = collectRowBinderAvoid(st, b.id, b.avoid, makeInScopeKeyAllowPred(inScope));
    }
  }
}

export function finalizeBindersAvoids(st: InferContext, rawBinders: readonly IPolyBinder[]): IPolyBinder[] {
  for (let idx = 0; idx < rawBinders.length; idx++) {
    if (rawBinders[idx].surfaceIdx === undefined) {
      rawBinders[idx].surfaceIdx = idx;
    }
  }
  const hasAnyRow = rawBinders.some((b) => b.kind === 'row');
  const hasAnyKey = rawBinders.some((b) => b.kind === 'key');
  let ordered = [...rawBinders];
  if (hasAnyRow && hasAnyKey) {
    const firstRowIdx = ordered.findIndex((b) => b.kind === 'row');
    const lastKeyIdx = ordered.map((b) => b.kind).lastIndexOf('key');
    if (firstRowIdx >= 0 && lastKeyIdx > firstRowIdx) {
      const nonRows = ordered.filter((b) => b.kind !== 'row');
      const rows = ordered.filter((b) => b.kind === 'row');
      ordered = [...nonRows, ...rows];
    }
  }

  for (let i = 0; i < ordered.length; i++) {
    const b = ordered[i];
    const notYetInScope = new Set<number>();
    for (let j = i; j < ordered.length; j++) {
      notYetInScope.add(ordered[j].id);
    }
    const isKeyAllowedInAvoid = (ck: IColKey): boolean => {
      if (ck.tag === 'klit') return true;
      if (ck.tag === 'kskolem') return !notYetInScope.has(ck.id);
      if (ck.tag === 'kdb') return true;
      return false;
    };

    if (b.kind === 'key') {
      b.avoid = collectKeyBinderAvoid(st, b.id, b.avoid, isKeyAllowedInAvoid);
    } else if (b.kind === 'row') {
      b.avoid = collectRowBinderAvoid(st, b.id, b.avoid, isKeyAllowedInAvoid);
    }
  }
  return ordered;
}

export function explicitITyToPolyArg(st: InferContext, 
  binder: IPolyBinder,
  explicitTy: ITy,
  substMaps: SkolemSubstMaps,
  loc: Loc
): IPolyArg {
  if (binder.kind === 'ty') {
    return { kind: 'ty', ty: explicitTy };
  }
  if (binder.kind === 'key') {
    const dt = deref(explicitTy);
    if (dt.tag === 'sing_str') {
      const instAvoid = binder.avoid.map((av) => substSkolemsColKey(substMaps, av));
      for (const av of instAvoid) requireKeyApart(st, dt.key, av, loc);
      return { kind: 'key', key: dt.key, avoid: instAvoid };
    }
    throw new StaticCompileError('bad-type-annotation', 'Expected singleton string key argument for key type parameter', loc);
  }
  const dt = deref(explicitTy);
  const instAvoid = binder.avoid.map((av) => substSkolemsColKey(substMaps, av));
  let sch: ISchema;
  if (dt.tag === 'record') {
    sch = {
      entries: dt.fields.map((f) => ({ key: iklit(f.name), ty: f.ty })),
      tail: { tag: 'closed' },
      ordered: false,
    };
  } else if (dt.tag === 'open_rec' || dt.tag === 'table' || dt.tag === 'row') {
    sch = { ...normalizeISchema(dt.schema), ordered: false };
  } else {
    throw new StaticCompileError('bad-type-annotation', 'Expected record/row schema argument for row type parameter', loc);
  }
  for (const av of instAvoid) requireKeyApartFromSchema(st, av, sch, loc);
  return { kind: 'row', schema: sch, avoid: instAvoid };
}

export function instantiateScheme(st: InferContext, 
  scheme: PolyScheme,
  level: number,
  explicitArgs?: readonly ITy[],
  loc?: Loc
): { ty: ITy; polyArgs: IPolyArg[] } {
  const errLoc = loc ?? dummyLoc;
  if (scheme.binders.length === 0) {
    if (explicitArgs && explicitArgs.length > 0) {
      throw new StaticCompileError(
        'bad-type-annotation',
        `Expected 0 type arguments, got ${explicitArgs.length}`,
        errLoc
      );
    }
    return { ty: scheme.bodyTy, polyArgs: [] };
  }
  if (explicitArgs && explicitArgs.length !== scheme.binders.length) {
    throw new StaticCompileError(
      'bad-type-annotation',
      `Expected ${scheme.binders.length} type argument(s), got ${explicitArgs.length}`,
      errLoc
    );
  }
  const tyMap = new Map<number, ITy>();
  const keyMap = new Map<number, IColKey>();
  const rowMap = new Map<number, ISchema>();
  const maps: SkolemSubstMaps = { ty: tyMap, key: keyMap, row: rowMap };
  const polyArgs: IPolyArg[] = [];

  for (let i = 0; i < scheme.binders.length; i++) {
    const b = scheme.binders[i];
    if (explicitArgs) {
      const surfIdx =
        b.surfaceIdx !== undefined && b.surfaceIdx >= 0 && b.surfaceIdx < explicitArgs.length
          ? b.surfaceIdx
          : i;
      const pa = explicitITyToPolyArg(st, b, explicitArgs[surfIdx], maps, errLoc);
      polyArgs.push(pa);
      if (pa.kind === 'ty') tyMap.set(b.id, pa.ty);
      else if (pa.kind === 'key') keyMap.set(b.id, pa.key);
      else rowMap.set(b.id, pa.schema);
    } else if (b.kind === 'ty') {
      const uv = freshUVar(st, level);
      tyMap.set(b.id, uv);
      polyArgs.push({ kind: 'ty', ty: uv });
    } else if (b.kind === 'key') {
      const instAvoid = b.avoid.map((av) => substSkolemsColKey(maps, av));
      const kv = freshKUVar(st, level, instAvoid);
      keyMap.set(b.id, kv);
      polyArgs.push({ kind: 'key', key: kv, avoid: instAvoid });
    } else {
      const instAvoid = b.avoid.map((av) => substSkolemsColKey(maps, av));
      const rv = freshRUVar(st, level, instAvoid);
      const rSchema: ISchema = { entries: [], tail: rv, ordered: false };
      rowMap.set(b.id, rSchema);
      polyArgs.push({ kind: 'row', schema: rSchema, avoid: instAvoid });
    }
  }

  return { ty: substSkolemsAll(maps, scheme.bodyTy), polyArgs };
}

export function applyIPolyApps(base: IExpr, polyArgs: readonly IPolyArg[], bodyTy: ITy, loc?: Loc): IExpr {
  let cur = base;
  for (let i = 0; i < polyArgs.length; i++) {
    const pa = polyArgs[i];
    const remTy = i === polyArgs.length - 1 ? bodyTy : ityTop;
    if (pa.kind === 'ty') {
      cur = { tag: 'ityapp', expr: cur, argTy: pa.ty, resTy: remTy, loc };
    } else if (pa.kind === 'key') {
      cur = { tag: 'ikeyapp', expr: cur, argKey: pa.key, avoid: pa.avoid, resTy: remTy, loc };
    } else {
      cur = { tag: 'irowapp', expr: cur, argSchema: pa.schema, avoid: pa.avoid, resTy: remTy, loc };
    }
  }
  return cur;
}

export function wrapIPolyLams(binders: readonly IPolyBinder[], body: IExpr, loc?: Loc): IExpr {
  let cur = body;
  for (let i = binders.length - 1; i >= 0; i--) {
    const b = binders[i];
    if (b.kind === 'ty') {
      cur = { tag: 'itylam', paramId: b.id, body: cur, loc };
    } else if (b.kind === 'key') {
      cur = { tag: 'ikeylam', paramId: b.id, avoid: b.avoid, body: cur, loc };
    } else {
      cur = { tag: 'irowlam', paramId: b.id, avoid: b.avoid, body: cur, loc };
    }
  }
  return cur;
}

export function zonkColKey(k0: IColKey, keyStack: readonly number[]): ColKey {
  const k = derefKey(k0);
  switch (k.tag) {
    case 'klit':
      return colKeyLit(k.name);
    case 'kdb':
      return colKeyVar(k.idx);
    case 'kskolem': {
      const idx = keyStack.indexOf(k.id);
      return idx >= 0 ? colKeyVar(idx) : colKeyLit(k.name);
    }
    case 'kuvar': {
      if (k.generalizedParamId !== undefined) {
        const idx = keyStack.indexOf(k.generalizedParamId);
        if (idx >= 0) return colKeyVar(idx);
      }
      return colKeyLit(pickDefaultKeyName(k.id, k.avoid));
    }
  }
}

export function zonkSchema(s0: ISchema, stacks: ZonkStacks, st?: InferContext): Schema {
  const s = normalizeISchema(s0);
  const entries: SchemaEntry[] = s.entries.map((e) => ({
    key: zonkColKey(e.key, stacks.key),
    ty: zonkTy(e.ty, stacks, st),
  }));
  let tail: RowTail;
  switch (s.tail.tag) {
    case 'closed':
      tail = { tag: 'closed' };
      break;
    case 'slush':
      tail = { tag: 'slush', ty: zonkTy(s.tail.ty, stacks, st) };
      break;
    case 'rdb':
      tail = { tag: 'rvar', idx: s.tail.idx };
      break;
    case 'rskolem': {
      const idx = stacks.row.indexOf(s.tail.id);
      tail = idx >= 0 ? { tag: 'rvar', idx } : { tag: 'closed' };
      break;
    }
    case 'ruvar': {
      if (s.tail.generalizedParamId !== undefined) {
        const idx = stacks.row.indexOf(s.tail.generalizedParamId);
        if (idx >= 0) {
          tail = { tag: 'rvar', idx };
          break;
        }
      }
      tail = { tag: 'closed' };
      break;
    }
  }
  return { entries, tail, ordered: tail.tag === 'closed' ? s.ordered : false };
}

export function zonkTy(t: ITy, stacks: ZonkStacks, st?: InferContext): Ty {
  const d = deref(t);
  switch (d.tag) {
    case 'num': return tyNum;
    case 'str': return tyStr;
    case 'sing_str': return tySingStr(zonkColKey(d.key, stacks.key));
    case 'bool': return tyBool;
    case 'nothing': return tyNothing;
    case 'top': return tyTop;
    case 'bot': return tyBot;
    case 'dbvar':
      return tyVar(d.idx);
    case 'skolem': {
      const idx = stacks.ty.indexOf(d.id);
      return idx >= 0 ? tyVar(idx) : tyTop;
    }
    case 'uvar': {
      if (d.generalizedParamId !== undefined) {
        const idx = stacks.ty.indexOf(d.generalizedParamId);
        if (idx >= 0) return tyVar(idx);
      }
      return tyTop;
    }
    case 'arrow':
      return tyArrow(
        d.params.map((p) => zonkTy(p, stacks, st)),
        zonkTy(d.ret, stacks, st)
      );
    case 'meth':
      return tyMeth(
        zonkTy(d.selfTy, stacks, st),
        zonkTy(d.fnTy, stacks, st)
      );
    case 'forall_skolem':
      return tyForall(zonkTy(d.body, pushTyToStacks(d.paramId, stacks), st));
    case 'forall_db':
      return tyForall(zonkTy(d.body, pushTyToStacks(-1, stacks), st));
    case 'forall_key_skolem': {
      const rawAvoid = st
        ? collectKeyBinderAvoid(st, d.paramId, d.avoid, makeInScopeKeyAllowPred(new Set(stacks.key)))
        : d.avoid;
      const cAvoid = rawAvoid.map((av) => zonkColKey(av, stacks.key));
      return tyForallKey(cAvoid, zonkTy(d.body, pushKeyToStacks(d.paramId, cAvoid, stacks), st));
    }
    case 'forall_key_db': {
      const cAvoid = d.avoid.map((av) => zonkColKey(av, stacks.key));
      return tyForallKey(cAvoid, zonkTy(d.body, pushKeyToStacks(-1, cAvoid, stacks), st));
    }
    case 'forall_row_skolem': {
      const rawAvoid = st
        ? collectRowBinderAvoid(st, d.paramId, d.avoid, makeInScopeKeyAllowPred(new Set(stacks.key)))
        : d.avoid;
      const cAvoid = rawAvoid.map((av) => zonkColKey(av, stacks.key));
      return tyForallRow(cAvoid, zonkTy(d.body, pushRowToStacks(d.paramId, cAvoid, stacks), st));
    }
    case 'forall_row_db': {
      const cAvoid = d.avoid.map((av) => zonkColKey(av, stacks.key));
      return tyForallRow(cAvoid, zonkTy(d.body, pushRowToStacks(-1, cAvoid, stacks), st));
    }
    case 'mu_db':
      return tyMu(zonkTy(d.body, pushTyToStacks(-1, stacks), st));
    case 'imu_obj': {
      const idx = stacks.ty.indexOf(d.paramId);
      if (idx >= 0) {
        return tyVar(idx);
      }
      const innerStacks = pushTyToStacks(d.paramId, stacks);
      const entries: SchemaEntry[] = d.fields.map((f) => {
        const df = deref(f.ty);
        const erasedITy = df.tag === 'meth' ? df.fnTy : df;
        return {
          key: colKeyLit(f.name),
          ty: zonkTy(erasedITy, innerStacks, st),
        };
      });
      return tyMu(tyOpenRec({ entries, tail: { tag: 'closed' }, ordered: false }));
    }
    case 'tuple':
      return tyTuple(d.elems.map((e) => zonkTy(e, stacks, st)));
    case 'record':
      return tyRecord(d.fields.map((f) => ({ name: f.name, ty: zonkTy(f.ty, stacks, st) })));
    case 'open_rec':
      return tyOpenRec({ ...zonkSchema(d.schema, stacks, st), ordered: false });
    case 'table':
      return tyTable(zonkSchema(d.schema, stacks, st));
    case 'row':
      return tyRow({ ...zonkSchema(d.schema, stacks, st), ordered: false });
    case 'ref':
      return tyRef(zonkTy(d.ty, stacks, st));
    case 'raw_array':
      return tyRawArray(zonkTy(d.ty, stacks, st));
    case 'data':
      return tyData(
        d.adtId,
        d.args.map((a) => ({ variance: a.variance, ty: zonkTy(a.ty, stacks, st) }))
      );
    case 'refine': {
      const cArgs = d.args.map((a) => ({ variance: a.variance, ty: zonkTy(a.ty, stacks, st) }));
      const cValArgs: import('./ir').ValIndex[] = d.valArgs.map((va): import('./ir').ValIndex => {
        if (va.kind === 'global') {
          return { kind: 'global', defIdx: va.defIdx, derefTopRef: va.derefTopRef };
        }
        if (va.kind === 'param') {
          return { kind: 'param', arrowDepth: va.arrowDepth, paramIdx: va.paramIdx };
        }
        const idx = stacks.valSyms !== undefined ? stacks.valSyms.indexOf(va.symId) : -1;
        return idx >= 0 ? { kind: 'local', idx } : { kind: 'unres' };
      });
      const rDecl = stacks.coreRefines?.[d.refineId] ?? st?.refines[d.refineId]?.coreDecl;
      const cUnfolded =
        rDecl !== undefined
          ? substRefineDeclValParams(
              cValArgs,
              substTyList(
                cArgs.map((a) => a.ty),
                rDecl.baseTy
              )
            )
          : zonkTy(d.unfolded, stacks, st);
      return tyRefine(d.refineId, cArgs, cValArgs, cUnfolded);
    }
    case 'union':
      return tyUnion(zonkTy(d.left, stacks, st), zonkTy(d.right, stacks, st));
  }
}

export function makeAllSkolemsZonkStacks(st: InferContext): ZonkStacks {
  const allIds: number[] = [];
  for (let i = 1; i < st.nextSkolemId; i++) allIds.push(i);
  return {
    ty: allIds,
    key: allIds,
    row: allIds,
    keyAvoids: allIds.map(() => []),
    rowAvoids: allIds.map(() => []),
    valSyms: allIds,
  };
}

export function toConcreteIfGround(t: ITy): Ty | undefined {
  if (hasActiveUVar(t)) return undefined;
  return zonkTy(t, EMPTY_ZONK_STACKS);
}

export function unifySchema(st: InferContext, s1: ISchema, s2: ISchema, loc: Loc, entryKind: 'column' | 'field' = 'column'): void {
  constrainSchemaSub(st, s1, s2, false, loc, entryKind);
  constrainSchemaSub(st, s2, s1, false, loc, entryKind);
}

export function applyDeferredDotFieldsToResolvedTy(st: InferContext, 
  targetTy: ITy,
  fields: ReadonlyMap<string, { ty: ITy; loc: Loc }>
): void {
  let dt = unfoldRefineAll(targetTy);
  if (dt.tag === 'imu_obj') {
    dt = unfoldImuObjITy(dt);
  } else if (dt.tag === 'mu_db') {
    dt = substITyDb0(dt, dt.body, 0);
  }
  if (dt.tag === 'data') {
    const meta = st.adts[dt.adtId];
    const map = new Map<number, ITy>();
    for (let i = 0; i < meta.paramIds.length; i++) {
      map.set(meta.paramIds[i], dt.args[i].ty);
    }
    for (const [fName, info] of fields) {
      let joined: ITy | undefined = undefined;
      for (let vIdx = 0; vIdx < meta.variantFieldITys.length; vIdx++) {
        const vFields = meta.variantFieldITys[vIdx];
        const fPos = vFields.findIndex((vf) => vf.name === fName);
        if (fPos >= 0) {
          const instFTy = substSkolemsITy(map, vFields[fPos].ty);
          joined = joined === undefined ? instFTy : joinInferTypes(st, joined, instFTy, info.loc);
        }
      }
      if (joined === undefined) {
        throw new StaticTypeError(formatMissingAdtFieldMsg(meta, fName), info.loc);
      }
      if (deref(info.ty).tag === 'uvar' && (deref(info.ty) as UVarNode).generalizedParamId === undefined) {
        unify(st, info.ty, joined, info.loc);
      } else {
        constrainSub(st, joined, info.ty, info.loc);
      }
    }
    return;
  }
  if (dt.tag === 'record') {
    for (const [fName, info] of fields) {
      const rf = dt.fields.find((x) => x.name === fName);
      if (!rf) {
        throw new StaticTypeError(
          formatMissingRecordFieldMsg(dt.fields.map((x) => x.name), fName),
          info.loc
        );
      }
      const drf = deref(rf.ty);
      const baseResTy = drf.tag === 'meth' ? drf.fnTy : drf;
      constrainSub(st, baseResTy, info.ty, info.loc);
    }
    return;
  }
  if (dt.tag === 'open_rec') {
    for (const [fName, info] of fields) {
      const ns = normalizeISchema(dt.schema);
      let fEntry = lookupISchemaEntry(ns, iklit(fName));
      if (!fEntry && ns.tail.tag === 'ruvar' && ns.tail.generalizedParamId === undefined) {
        for (const av of ns.tail.avoid) requireKeyApart(st, iklit(fName), av, info.loc);
        const fTy = freshUVar(st, ns.tail.level);
        const nextR = freshRUVar(st, ns.tail.level, [...ns.tail.avoid, iklit(fName)]);
        ns.tail.linkSchema = {
          entries: [{ key: iklit(fName), ty: fTy }],
          tail: nextR,
          ordered: false,
        };
        fEntry = { key: iklit(fName), ty: fTy };
      }
      if (!fEntry && ns.tail.tag === 'slush') {
        fEntry = { key: iklit(fName), ty: schemaJoinAllCols(st, ns, info.loc) };
      }
      if (!fEntry) {
        const openNames = ns.entries
          .map((e) => derefKey(e.key))
          .filter((k): k is Extract<IColKey, { tag: 'klit' }> => k.tag === 'klit')
          .map((k) => k.name);
        throw new StaticTypeError(formatMissingRecordFieldMsg(openNames, fName), info.loc);
      }
      const drf = deref(fEntry.ty);
      const baseResTy = drf.tag === 'meth' ? drf.fnTy : drf;
      constrainSub(st, baseResTy, info.ty, info.loc);
    }
    return;
  }
  const firstEntry = fields.entries().next().value as [string, { ty: ITy; loc: Loc }] | undefined;
  if (firstEntry !== undefined) {
    throw new StaticTypeError(
      `Cannot access field '${firstEntry[0]}' on non-object value of type ${formatITyForUser(st, dt)}`,
      firstEntry[1].loc
    );
  }
}

export function checkAdtFunctionalUpdateTypes(st: InferContext, 
  dBase: Extract<ITy, { tag: 'data' }>,
  updates: readonly { readonly name: string; readonly ty: ITy; readonly fieldLoc: Loc; readonly valLoc: Loc }[],
  extLoc: Loc
): number[] {
  const meta = st.adts[dBase.adtId];
  const map = new Map<number, ITy>();
  for (let i = 0; i < meta.paramIds.length; i++) {
    map.set(meta.paramIds[i], dBase.args[i].ty);
  }
  for (const u of updates) {
    const existsAnywhere = meta.variantFieldITys.some((vfs) => vfs.some((vf) => vf.name === u.name));
    if (!existsAnywhere) {
      throw new StaticTypeError(formatMissingAdtFieldMsg(meta, u.name), u.fieldLoc);
    }
  }
  const matchingVariants: number[] = [];
  for (let vIdx = 0; vIdx < meta.variantFieldITys.length; vIdx++) {
    const vfs = meta.variantFieldITys[vIdx];
    if (updates.every((u) => vfs.some((vf) => vf.name === u.name))) {
      matchingVariants.push(vIdx);
    }
  }
  if (matchingVariants.length === 0) {
    throw new StaticTypeError(
      `No variant of '${meta.name}' has all updated fields (${updates.map((u) => `'${u.name}'`).join(', ')})`,
      extLoc
    );
  }
  for (const vIdx of matchingVariants) {
    const vFields = meta.variantFieldITys[vIdx];
    const vMut = meta.variantFieldMutable[vIdx];
    for (const u of updates) {
      const fPos = vFields.findIndex((vf) => vf.name === u.name);
      if (vMut[fPos]) {
        throw new StaticTypeError(
          `Cannot update mutable 'ref' field '${u.name}' on '${meta.name}' via .{ ... }; use !{ ${u.name}: ... } instead`,
          u.fieldLoc
        );
      }
      const instFTy = substSkolemsITy(map, vFields[fPos].ty);
      constrainSub(st, u.ty, instFTy, u.valLoc);
    }
  }
  return matchingVariants;
}

export function buildAdtFunctionalUpdateIExpr(st: InferContext, 
  baseIr: IExpr,
  dBase: Extract<ITy, { tag: 'data' }>,
  updates: readonly { readonly name: string; readonly expr: IExpr; readonly ty: ITy; readonly fieldLoc: Loc; readonly valLoc: Loc }[],
  extLoc: Loc
): IExpr {
  const m = updates.length;
  if (m === 0) return baseIr;
  const meta = st.adts[dBase.adtId];
  const tyArgs = dBase.args.map((a) => a.ty);
  const map = new Map<number, ITy>();
  for (let i = 0; i < meta.paramIds.length; i++) {
    map.set(meta.paramIds[i], tyArgs[i]);
  }
  const matchingSet = new Set(checkAdtFunctionalUpdateTypes(st, dBase, updates, extLoc));
  const updIdxByName = new Map<string, number>();
  for (let k = 0; k < m; k++) {
    updIdxByName.set(updates[k].name, k);
  }
  const mkMissingFieldRaise = (fieldName: string): IExpr => mkRaiseFieldNotFoundIExpr(fieldName, extLoc);

  const branches: ICasesBranch[] = [];
  const nonMatching: { vIdx: number; missingField: string }[] = [];
  for (let vIdx = 0; vIdx < meta.variantFieldITys.length; vIdx++) {
    const vFields = meta.variantFieldITys[vIdx];
    if (matchingSet.has(vIdx)) {
      const fCount = vFields.length;
      const instFieldTys = vFields.map((vf) => substSkolemsITy(map, vf.ty));
      const ctorArgs: IExpr[] = vFields.map((vf, fPos) => {
        const k = updIdxByName.get(vf.name);
        if (k !== undefined) {
          return {
            tag: 'ibvar',
            idx: fCount + (m - 1 - k),
            ty: updates[k].ty,
            loc: updates[k].valLoc,
          };
        }
        return {
          tag: 'ibvar',
          idx: fPos,
          ty: instFieldTys[fPos],
          loc: extLoc,
        };
      });
      branches.push({
        varIdx: vIdx,
        body: {
          tag: 'iadt_ctor',
          adtId: dBase.adtId,
          varIdx: vIdx,
          tyArgs,
          fieldTys: instFieldTys,
          resTy: dBase,
          args: ctorArgs,
          loc: extLoc,
        },
      });
    } else {
      const missingU = updates.find((u) => !vFields.some((vf) => vf.name === u.name))!;
      nonMatching.push({ vIdx, missingField: missingU.name });
    }
  }

  let elseBranch: IExpr | undefined = undefined;
  if (nonMatching.length > 0) {
    const firstMissing = nonMatching[0].missingField;
    if (nonMatching.every((nm) => nm.missingField === firstMissing)) {
      elseBranch = mkMissingFieldRaise(firstMissing);
    } else {
      for (const nm of nonMatching) {
        branches.push({
          varIdx: nm.vIdx,
          body: mkMissingFieldRaise(nm.missingField),
        });
      }
      branches.sort((a, b) => a.varIdx - b.varIdx);
    }
  }

  let curBody: IExpr = {
    tag: 'icases',
    adtId: dBase.adtId,
    tyArgs,
    scrutExpectedTy: dBase,
    retTy: dBase,
    scrut: { tag: 'ibvar', idx: m, ty: dBase, loc: extLoc },
    branches,
    elseBranch,
    loc: extLoc,
  };
  for (let k = m - 1; k >= 0; k--) {
    curBody = {
      tag: 'ilet',
      ty: updates[k].ty,
      val: shiftIExprBvars(st, updates[k].expr, k + 1, 0),
      body: curBody,
      loc: updates[k].fieldLoc,
    };
  }
  curBody = {
    tag: 'ilet',
    ty: dBase,
    val: baseIr,
    body: curBody,
    loc: extLoc,
  };
  return curBody;
}

export function applyDeferredExtendsToResolvedTy(st: InferContext, 
  targetTy: ITy,
  exts: readonly DeferredExtendInfo[]
): void {
  let dt = unfoldRefineAll(targetTy);
  if (dt.tag === 'data') {
    for (const ext of exts) {
      checkAdtFunctionalUpdateTypes(st, dt, ext.updates, ext.loc);
      unify(st, ext.resTy, dt, ext.loc);
    }
    return;
  }
  if (dt.tag === 'imu_obj') {
    dt = unfoldImuObjITy(dt);
  } else if (dt.tag === 'mu_db') {
    dt = substITyDb0(dt, dt.body, 0);
  }
  if (dt.tag === 'record') {
    for (const ext of exts) {
      const updateMap = new Map<string, { ty: ITy; valLoc: Loc }>();
      for (const u of ext.updates) {
        updateMap.set(u.name, { ty: u.ty, valLoc: u.valLoc });
      }
      const mergedFields: IRecordField[] = dt.fields.map((bf) =>
        updateMap.has(bf.name) ? { name: bf.name, ty: updateMap.get(bf.name)!.ty } : bf
      );
      for (const u of ext.updates) {
        if (!mergedFields.some((mf) => mf.name === u.name)) {
          mergedFields.push({ name: u.name, ty: u.ty });
        }
      }
      unify(st, ext.resTy, ityRecord(mergedFields), ext.loc);
    }
    return;
  }
  if (dt.tag === 'open_rec') {
    for (const ext of exts) {
      let ns = normalizeISchema(dt.schema);
      for (const u of ext.updates) {
        let fEntry = lookupISchemaEntry(ns, iklit(u.name));
        if (!fEntry && ns.tail.tag === 'ruvar' && ns.tail.generalizedParamId === undefined) {
          for (const av of ns.tail.avoid) requireKeyApart(st, iklit(u.name), av, u.fieldLoc);
          const fTy = freshUVar(st, ns.tail.level);
          const nextR = freshRUVar(st, ns.tail.level, [...ns.tail.avoid, iklit(u.name)]);
          ns.tail.linkSchema = {
            entries: [{ key: iklit(u.name), ty: fTy }],
            tail: nextR,
            ordered: false,
          };
          ns = normalizeISchema(dt.schema);
          fEntry = lookupISchemaEntry(ns, iklit(u.name));
        }
        if (!fEntry) {
          throw new StaticTypeError(
            `Cannot extend undeclared field '${u.name}' on ${formatITyForUser(st, dt)}`,
            u.fieldLoc
          );
        }
        const sObjTy = ityOpenRec({ entries: ns.entries, tail: ns.tail, ordered: false });
        const duTy = deref(u.ty);
        if (duTy.tag === 'meth') {
          constrainSub(st, sObjTy, duTy.selfTy, u.valLoc);
          constrainSub(st, duTy.fnTy, fEntry.ty, u.valLoc);
        } else {
          constrainSub(st, u.ty, fEntry.ty, u.valLoc);
        }
      }
      ns = normalizeISchema(dt.schema);
      unify(st, ext.resTy, ityOpenRec({ entries: ns.entries, tail: ns.tail, ordered: false }), ext.loc);
    }
    return;
  }
  if (exts.length > 0) {
    throw new StaticTypeError(
      `Record extension .{ ... } requires an object/record value, got ${formatITyForUser(st, dt)}`,
      exts[0].loc,
      'extend-non-object'
    );
  }
}

export function mergeUVarDeferredDotFields(st: InferContext, src: UVarNode, dst: UVarNode): void {
  if (src.deferredExtends) {
    const srcExts = src.deferredExtends;
    src.deferredExtends = undefined;
    if (!dst.deferredExtends) {
      dst.deferredExtends = srcExts.slice();
    } else {
      dst.deferredExtends.push(...srcExts);
    }
  }
  if (!src.deferredDotFields) return;
  const srcMap = src.deferredDotFields;
  src.deferredDotFields = undefined;
  if (!dst.deferredDotFields) {
    dst.deferredDotFields = new Map(srcMap);
    return;
  }
  for (const [fName, info] of srcMap) {
    const existing = dst.deferredDotFields.get(fName);
    if (existing !== undefined) {
      unify(st, existing.ty, info.ty, info.loc);
    } else {
      dst.deferredDotFields.set(fName, info);
    }
  }
}

export function unify(st: InferContext, a: ITy, b: ITy, loc: Loc): void {
  const da = deref(a);
  const db = deref(b);
  if (da === db) return;
  if (da.tag === 'uvar' && da.generalizedParamId === undefined) {
    if (db.tag === 'uvar' && db.generalizedParamId === undefined) {
      if (da.level < db.level) db.level = da.level;
      else da.level = db.level;
      if (da.noSurfaceMethLoc !== undefined && db.noSurfaceMethLoc === undefined) {
        db.noSurfaceMethLoc = da.noSurfaceMethLoc;
      }
      const ubs = da.upperBounds.slice();
      da.link = db;
      mergeUVarDeferredDotFields(st, da, db);
      for (const ub of ubs) {
        constrainSub(st, db, ub, loc);
      }
      return;
    }
    if (db.tag === 'record' && db.selfMu !== undefined && occursInAndAdjustLevel(da.id, da.level, db)) {
      unify(st, da, db.selfMu, loc);
      return;
    }
    if (db.tag === 'imu_obj') {
      occursInAndAdjustLevel(-1, da.level, db);
    } else if (occursInAndAdjustLevel(da.id, da.level, db)) {
      throw new StaticTypeError('Cannot construct infinite recursive type during inference', loc);
    }
    if (da.noSurfaceMethLoc !== undefined && !noISurfaceMeth(db)) {
      throw new StaticTypeError('Bare method values cannot be widened to Any', loc);
    }
    const boundDb = ityContainsRefine(db) ? stripEscapingLocalValIndices(db, da.level, undefined, 'cov', undefined, loc) : db;
    const ubs = da.upperBounds.slice();
    const dFields = da.deferredDotFields;
    const dExts = da.deferredExtends;
    da.deferredDotFields = undefined;
    da.deferredExtends = undefined;
    da.link = boundDb;
    if (dFields !== undefined) {
      applyDeferredDotFieldsToResolvedTy(st, boundDb, dFields);
    }
    if (dExts !== undefined) {
      applyDeferredExtendsToResolvedTy(st, boundDb, dExts);
    }
    for (const ub of ubs) {
      constrainSub(st, boundDb, ub, loc);
    }
    return;
  }
  if (db.tag === 'uvar' && db.generalizedParamId === undefined) {
    if (da.tag === 'record' && da.selfMu !== undefined && occursInAndAdjustLevel(db.id, db.level, da)) {
      unify(st, db, da.selfMu, loc);
      return;
    }
    if (da.tag === 'imu_obj') {
      occursInAndAdjustLevel(-1, db.level, da);
    } else if (occursInAndAdjustLevel(db.id, db.level, da)) {
      throw new StaticTypeError('Cannot construct infinite recursive type during inference', loc);
    }
    if (db.noSurfaceMethLoc !== undefined && !noISurfaceMeth(da)) {
      throw new StaticTypeError('Bare method values cannot be widened to Any', loc);
    }
    const boundDa = ityContainsRefine(da) ? stripEscapingLocalValIndices(da, db.level, undefined, 'cov', undefined, loc) : da;
    const ubs = db.upperBounds.slice();
    const dFields = db.deferredDotFields;
    const dExts = db.deferredExtends;
    db.deferredDotFields = undefined;
    db.deferredExtends = undefined;
    db.link = boundDa;
    if (dFields !== undefined) {
      applyDeferredDotFieldsToResolvedTy(st, boundDa, dFields);
    }
    if (dExts !== undefined) {
      applyDeferredExtendsToResolvedTy(st, boundDa, dExts);
    }
    for (const ub of ubs) {
      constrainSub(st, boundDa, ub, loc);
    }
    return;
  }
  if (da.tag === 'sing_str' && db.tag === 'sing_str') {
    unifyKey(st, da.key, db.key, loc);
    return;
  }
  if (da.tag === 'skolem' && db.tag === 'skolem' && da.id === db.id) return;
  if (da.tag === 'uvar' && db.tag === 'uvar' && da.generalizedParamId !== undefined && da.generalizedParamId === db.generalizedParamId) return;
  if (da.tag === 'dbvar' && db.tag === 'dbvar' && da.idx === db.idx) return;
  if (da.tag === 'imu_obj' && db.tag === 'imu_obj') {
    if (da.paramId === db.paramId) return;
    const pairKey = `${da.paramId}==${db.paramId}`;
    if (st.activeMuUnifyStack.has(pairKey)) return;
    if (da.fields.length !== db.fields.length) {
      throw new StaticTypeError(`Record field count mismatch: ${da.fields.length} vs ${db.fields.length}`, loc);
    }
    st.activeMuUnifyStack.add(pairKey);
    try {
      for (const fa of da.fields) {
        const fb = db.fields.find((x) => x.name === fa.name);
        if (!fb) {
          throw new StaticTypeError(`Record missing field '${fa.name}'`, loc);
        }
        unify(st, fa.ty, fb.ty, loc);
      }
    } finally {
      st.activeMuUnifyStack.delete(pairKey);
    }
    return;
  }
  if (da.tag === 'arrow' && db.tag === 'arrow') {
    if (da.params.length !== db.params.length) {
      throw new StaticTypeError(`Function arity mismatch: ${da.params.length} vs ${db.params.length}`, loc);
    }
    for (let i = 0; i < da.params.length; i++) {
      if (deref(da.params[i]).tag === 'sing_str' || deref(db.params[i]).tag === 'sing_str') {
        unify(st, da.params[i], db.params[i], loc);
      }
    }
    for (let i = 0; i < da.params.length; i++) {
      if (deref(da.params[i]).tag !== 'sing_str' && deref(db.params[i]).tag !== 'sing_str') {
        unify(st, da.params[i], db.params[i], loc);
      }
    }
    unify(st, da.ret, db.ret, loc);
    return;
  }
  if (da.tag === 'meth' && db.tag === 'meth') {
    unify(st, da.selfTy, db.selfTy, loc);
    unify(st, da.fnTy, db.fnTy, loc);
    return;
  }
  if (da.tag === 'tuple' && db.tag === 'tuple') {
    if (da.elems.length !== db.elems.length) {
      throw new StaticTypeError(`Tuple length mismatch: ${da.elems.length} vs ${db.elems.length}`, loc);
    }
    for (let i = 0; i < da.elems.length; i++) {
      unify(st, da.elems[i], db.elems[i], loc);
    }
    return;
  }
  if (da.tag === 'record' && db.tag === 'record') {
    if (da.fields.length !== db.fields.length) {
      throw new StaticTypeError('Record field count mismatch', loc);
    }
    for (let i = 0; i < da.fields.length; i++) {
      const fa = da.fields[i];
      const fb = db.fields.find((x) => x.name === fa.name);
      if (!fb) {
        throw new StaticTypeError(`Record missing field '${fa.name}'`, loc);
      }
      withDiagSchemaEntryContext(st, 'field', `'${fa.name}'`, () => unify(st, fa.ty, fb.ty, loc));
    }
    return;
  }
  if (da.tag === 'open_rec' && db.tag === 'open_rec') {
    unifySchema(st, da.schema, db.schema, loc, 'field');
    return;
  }
  if ((da.tag === 'record' || da.tag === 'imu_obj' || da.tag === 'mu_db') && db.tag === 'open_rec') {
    constrainSub(st, da, db, loc);
    return;
  }
  if (da.tag === 'open_rec' && (db.tag === 'record' || db.tag === 'imu_obj' || db.tag === 'mu_db')) {
    constrainSub(st, db, da, loc);
    return;
  }
  if (da.tag === 'table' && db.tag === 'table') {
    unifySchema(st, da.schema, db.schema, loc);
    return;
  }
  if (da.tag === 'row' && db.tag === 'row') {
    unifySchema(st, da.schema, db.schema, loc);
    return;
  }
  if (da.tag === 'ref' && db.tag === 'ref') {
    unify(st, da.ty, db.ty, loc);
    return;
  }
  if (da.tag === 'raw_array' && db.tag === 'raw_array') {
    unify(st, da.ty, db.ty, loc);
    return;
  }
  if (da.tag === 'data' && db.tag === 'data' && da.adtId === db.adtId && da.args.length === db.args.length) {
    for (let i = 0; i < da.args.length; i++) {
      unify(st, da.args[i].ty, db.args[i].ty, loc);
    }
    return;
  }
  if (
    da.tag === 'refine' &&
    db.tag === 'refine' &&
    da.refineId === db.refineId &&
    da.args.length === db.args.length &&
    da.valArgs.length === db.valArgs.length &&
    da.valArgs.every((va, idx) => sameValIndex(va, db.valArgs[idx]))
  ) {
    for (let i = 0; i < da.args.length; i++) {
      unify(st, da.args[i].ty, db.args[i].ty, loc);
    }
    return;
  }
  if (da.tag === 'union' && db.tag === 'union') {
    unify(st, da.left, db.left, loc);
    unify(st, da.right, db.right, loc);
    return;
  }
  if (
    (da.tag === 'num' || da.tag === 'str' || da.tag === 'bool' || da.tag === 'nothing' || da.tag === 'top' || da.tag === 'bot') &&
    da.tag === db.tag
  ) {
    return;
  }
  if ((da.tag === 'data' && db.tag === 'open_rec') || (da.tag === 'open_rec' && db.tag === 'data')) {
    const adtNode = da.tag === 'data' ? da : (db as Extract<ITy, { tag: 'data' }>);
    const openNode = da.tag === 'open_rec' ? da : (db as Extract<ITy, { tag: 'open_rec' }>);
    const meta = st.adts[adtNode.adtId];
    if (meta) {
      const avail = new Set(collectAdtMemberNames(meta));
      const ns = normalizeISchema(openNode.schema);
      for (const se of ns.entries) {
        const dk = derefKey(se.key);
        if (dk.tag === 'klit' && !dk.name.startsWith('$') && !avail.has(dk.name)) {
          throw new StaticTypeError(formatMissingAdtFieldMsg(meta, dk.name), loc);
        }
      }
    }
  }
  const dispA = db.tag !== 'sing_str' && da.tag === 'sing_str' ? ityStr : da;
  const dispB = da.tag !== 'sing_str' && db.tag === 'sing_str' ? ityStr : db;
  const hasRef = ityContainsRefine(dispA) || ityContainsRefine(dispB);
  const ca = hasRef ? undefined : toConcreteIfGround(dispA);
  const cb = hasRef ? undefined : toConcreteIfGround(dispB);
  const ctxSuffix = currentDiagContextSuffix(st);
  if (ca && cb) {
    throw new StaticTypeError(
      `Type mismatch${ctxSuffix}: incompatible types ${formatTy(ca, st.adts)} and ${formatTy(cb, st.adts)}`,
      loc
    );
  }
  throw new StaticTypeError(
    `Type mismatch${ctxSuffix}: incompatible types ${formatITyForUser(st, dispA)} and ${formatITyForUser(st, dispB)}`,
    loc
  );
}

export function formatISchemaForUser(st: InferContext, s: ISchema, depth: number): string {
  const ns = normalizeISchema(s);
  const parts: string[] = [];
  for (const e of ns.entries) {
    const k = derefKey(e.key);
    if (k.tag === 'klit' && !k.name.startsWith('$__sp_k')) {
      parts.push(`${k.name} :: ${formatITyForUser(st, e.ty, depth + 1)}`);
    }
  }
  const tailStr = ns.tail.tag === 'closed' ? '' : (parts.length > 0 ? ', ...' : '...');
  return `{ ${parts.join(', ')}${tailStr} }`;
}

export function formatITyForUser(st: InferContext, ty: ITy, depth: number = 0): string {
  if (depth > 4) return '...';
  const d = deref(ty);
  const c = ityContainsRefine(d) ? undefined : toConcreteIfGround(d);
  if (c && !formatTy(c, st.adts).includes('$__sp_k')) {
    return formatTy(c, st.adts);
  }
  switch (d.tag) {
    case 'num': return 'Number';
    case 'str': return 'String';
    case 'sing_str': {
      const k = derefKey(d.key);
      return k.tag === 'klit' ? 'String' : `String`;
    }
    case 'bool': return 'Boolean';
    case 'nothing': return 'Nothing';
    case 'top': return 'Any';
    case 'bot': return 'Bot';
    case 'uvar': return '_';
    case 'skolem': return d.name;
    case 'arrow':
      return `(${d.params.map((p) => formatITyForUser(st, p, depth + 1)).join(', ')} -> ${formatITyForUser(st, d.ret, depth + 1)})`;
    case 'meth': {
      let df = deref(d.fnTy);
      while (
        df.tag === 'forall_db' ||
        df.tag === 'forall_skolem' ||
        df.tag === 'forall_key_db' ||
        df.tag === 'forall_key_skolem' ||
        df.tag === 'forall_row_db' ||
        df.tag === 'forall_row_skolem'
      ) {
        df = deref(df.body);
      }
      if (df.tag === 'arrow') {
        return `method(${[d.selfTy, ...df.params].map((p) => formatITyForUser(st, p, depth + 1)).join(', ')} -> ${formatITyForUser(st, df.ret, depth + 1)})`;
      }
      return `method(${formatITyForUser(st, d.selfTy, depth + 1)} -> ${formatITyForUser(st, d.fnTy, depth + 1)})`;
    }
    case 'forall_db':
    case 'forall_skolem':
    case 'forall_key_db':
    case 'forall_key_skolem':
    case 'forall_row_db':
    case 'forall_row_skolem':
      return formatITyForUser(st, d.body, depth + 1);
    case 'imu_obj':
      return `{ ${d.fields.map((f) => `${f.name} :: ${formatITyForUser(st, f.ty, depth + 1)}`).join(', ')} }`;
    case 'mu_db':
      return formatITyForUser(st, d.body, depth + 1);
    case 'tuple':
      return `{ ${d.elems.map((e) => formatITyForUser(st, e, depth + 1)).join('; ')} }`;
    case 'record':
      return `{ ${d.fields.map((f) => `${f.name} :: ${formatITyForUser(st, f.ty, depth + 1)}`).join(', ')} }`;
    case 'open_rec':
      return formatISchemaForUser(st, d.schema, depth + 1);
    case 'table':
      return `Table<${formatISchemaForUser(st, d.schema, depth + 1)}>`;
    case 'row':
      return `Row<${formatISchemaForUser(st, d.schema, depth + 1)}>`;
    case 'ref':
      return `Ref<${formatITyForUser(st, d.ty, depth + 1)}>`;
    case 'raw_array':
      return `RawArray<${formatITyForUser(st, d.ty, depth + 1)}>`;
    case 'data': {
      const nm = st.adts[d.adtId]?.name ?? `ADT#${d.adtId}`;
      if (d.args.length === 0) return nm;
      return `${nm}<${d.args.map((a) => formatITyForUser(st, a.ty, depth + 1)).join(', ')}>`;
    }
    case 'refine': {
      const rm = st.refines[d.refineId];
      if (rm?.isInlinePred) {
        return `${formatITyForUser(st, d.unfolded, depth + 1)}%(${rm.name})`;
      }
      const nm = rm?.name ?? `Refine#${d.refineId}`;
      const tyPart = d.args.length > 0 ? `<${d.args.map((a) => formatITyForUser(st, a.ty, depth + 1)).join(', ')}>` : '';
      const valPart = d.valArgs.length > 0 ? `(${d.valArgs.map((v) => v.label).join(', ')})` : '';
      return `${nm}${tyPart}${valPart}`;
    }
    case 'union':
      return `${formatITyForUser(st, d.left, depth + 1)} | ${formatITyForUser(st, d.right, depth + 1)}`;
    default:
      return '_';
  }
}

export function formatPolySchemeForUser(st: InferContext, scheme: PolyScheme): string {
  const bNames = scheme.binders.map((b, idx) => b.name ?? String.fromCharCode(65 + (idx % 26)));
  const prefix = bNames.length > 0 ? `<${bNames.join(', ')}>` : '';
  let cur = deref(scheme.bodyTy);
  while (
    cur.tag === 'forall_skolem' ||
    cur.tag === 'forall_db' ||
    cur.tag === 'forall_key_skolem' ||
    cur.tag === 'forall_key_db' ||
    cur.tag === 'forall_row_skolem' ||
    cur.tag === 'forall_row_db'
  ) {
    cur = deref(cur.body);
  }
  return `${prefix}${formatITyForUser(st, cur)}`;
}

export function formatAvailableColsSuffix(ns: ISchema, targetKey?: IColKey): string {
  const cols: string[] = [];
  for (const e of ns.entries) {
    const k = derefKey(e.key);
    if (k.tag === 'klit' && !k.name.startsWith('$')) {
      cols.push(k.name);
    }
  }
  let hintStr = '';
  if (targetKey !== undefined) {
    const dk = derefKey(targetKey);
    if (dk.tag === 'klit') {
      const hint = suggestClosestIdentifier(dk.name, cols);
      if (hint !== undefined) {
        hintStr = ` — did you mean '${hint}'?`;
      }
    }
  }
  const availStr = cols.length > 0 ? ` (available columns: ${cols.join(', ')})` : '';
  return `${hintStr}${availStr}`;
}

export function getMuSubNodeId(st: InferContext, o: object): number {
  let id = st.muObjIdentityIds.get(o);
  if (id === undefined) {
    id = st.nextMuSubObjId++;
    st.muObjIdentityIds.set(o, id);
  }
  return id;
}

export function constrainFieldSub(st: InferContext, 
  sfTy: ITy,
  tfTy: ITy,
  allowMethErase: boolean,
  loc: Loc,
  srcObjForSelf?: ITy
): void {
  let dsf = deref(sfTy);
  const dtf = deref(tfTy);
  if (allowMethErase && dsf.tag === 'meth' && dtf.tag !== 'meth') {
    if (srcObjForSelf !== undefined) {
      constrainSub(st, srcObjForSelf, dsf.selfTy, loc);
    }
    dsf = deref(dsf.fnTy);
  }
  while (
    (dsf.tag === 'forall_db' && dtf.tag !== 'forall_db') ||
    (dsf.tag === 'forall_skolem' && dtf.tag !== 'forall_skolem' && dtf.tag !== 'forall_db')
  ) {
    if (dsf.tag === 'forall_db') {
      dsf = deref(substITyDb0(freshUVar(st, 0), dsf.body, 0));
    } else {
      dsf = deref(substSkolemsITy(new Map([[dsf.paramId, freshUVar(st, 0)]]), dsf.body));
    }
  }
  constrainSub(st, dsf, dtf, loc);
}

export function sameFixedRowTail(t1: IRowTail, t2: IRowTail): boolean {
  if (t1.tag === 'rskolem' && t2.tag === 'rskolem') return t1.id === t2.id;
  if (t1.tag === 'rdb' && t2.tag === 'rdb') return t1.idx === t2.idx;
  if (
    t1.tag === 'ruvar' &&
    t2.tag === 'ruvar' &&
    t1.generalizedParamId !== undefined &&
    t1.generalizedParamId === t2.generalizedParamId
  ) {
    return true;
  }
  return false;
}

function unfoldImuObjITy(d: IMuObjNode): ITy {
  const entries: ISchemaEntry[] = d.fields.map((f) => {
    const df = deref(f.ty);
    return {
      key: iklit(f.name),
      ty: df.tag === 'meth' ? df.fnTy : df,
    };
  });
  return ityOpenRec({ entries, tail: { tag: 'closed' }, ordered: false });
}

function isKnownNonMethITy(t0: ITy): boolean {
  const d = deref(t0);
  switch (d.tag) {
    case 'uvar':
    case 'skolem':
    case 'dbvar':
    case 'top':
    case 'arrow':
    case 'meth':
    case 'forall_skolem':
    case 'forall_db':
    case 'forall_key_skolem':
    case 'forall_key_db':
    case 'forall_row_skolem':
    case 'forall_row_db':
      return false;
    case 'union':
      return isKnownNonMethITy(d.left) && isKnownNonMethITy(d.right);
    default:
      return true;
  }
}

export function constrainSchemaSub(st: InferContext, 
  s1Raw: ISchema,
  s2Raw: ISchema,
  allowWidthForget: boolean,
  loc: Loc,
  entryKind: 'column' | 'field' = 'column',
  invariantEntries: boolean = false,
  allowMethErase: boolean = allowWidthForget
): void {
  const constrainEntryTy = (key: IColKey, f1: ITy, f2: ITy): void =>
    withDiagSchemaEntryContext(st, entryKind, formatIColKey(key), () => {
      if (invariantEntries) {
        if (hasActiveUVar(f1) || hasActiveUVar(f2)) {
          unify(st, f1, f2, loc);
        } else {
          constrainSub(st, f1, f2, loc);
          constrainSub(st, f2, f1, loc);
        }
      } else {
        constrainFieldSub(st, f1, f2, allowMethErase, loc);
      }
    });
  const s1 = normalizeISchema(s1Raw);
  const s2 = normalizeISchema(s2Raw);
  if (s2.ordered && !s1.ordered) {
    throw new StaticTypeError('Expected an OrderedTable, got an unordered Table', loc);
  }

  const s1Entries = [...s1.entries];
  let curTail1 = s1.tail;

  if (s2.ordered) {
    while (s1Entries.length < s2.entries.length && curTail1.tag === 'ruvar' && curTail1.generalizedParamId === undefined) {
      const nextE2 = s2.entries[s1Entries.length];
      for (const av of curTail1.avoid) requireKeyApart(st, nextE2.key, av, loc);
      const freshFieldTy = freshUVar(st, curTail1.level);
      const nextR = freshRUVar(st, curTail1.level, [...curTail1.avoid, nextE2.key]);
      curTail1.linkSchema = {
        entries: [{ key: nextE2.key, ty: freshFieldTy }],
        tail: nextR,
        ordered: false,
      };
      s1Entries.push({ key: derefKey(nextE2.key), ty: freshFieldTy });
      curTail1 = nextR;
    }
    if (s1Entries.length < s2.entries.length) {
      throw new StaticTypeError(
        `Schema has ${s1Entries.length} column(s), expected at least ${s2.entries.length}`,
        loc,
        'missing-column'
      );
    }
    for (let i = 0; i < s2.entries.length; i++) {
      unifyKey(st, s1Entries[i].key, s2.entries[i].key, loc);
      constrainEntryTy(s2.entries[i].key, s1Entries[i].ty, s2.entries[i].ty);
    }
    const unmatchedOrdered = s1Entries.slice(s2.entries.length);
    constrainSchemaTailSub(st, unmatchedOrdered, curTail1, s2.tail, allowWidthForget, loc, entryKind, invariantEntries);
    return;
  }

  const matchedS1 = new Uint8Array(s1Entries.length);
  for (const e2 of s2.entries) {
    const k2 = derefKey(e2.key);
    let foundIdx = -1;
    for (let i = 0; i < s1Entries.length; i++) {
      if (!matchedS1[i] && iColKeySame(s1Entries[i].key, k2)) {
        foundIdx = i;
        break;
      }
    }
    if (foundIdx < 0) {
      for (let i = 0; i < s1Entries.length; i++) {
        if (!matchedS1[i]) {
          const k1 = derefKey(s1Entries[i].key);
          if (
            (k1.tag === 'kuvar' && k1.generalizedParamId === undefined) ||
            (k2.tag === 'kuvar' && k2.generalizedParamId === undefined)
          ) {
            foundIdx = i;
            unifyKey(st, k1, k2, loc);
            break;
          }
        }
      }
    }
    if (foundIdx >= 0) {
      matchedS1[foundIdx] = 1;
      constrainEntryTy(e2.key, s1Entries[foundIdx].ty, e2.ty);
    } else if (curTail1.tag === 'ruvar' && curTail1.generalizedParamId === undefined) {
      for (const av of curTail1.avoid) requireKeyApart(st, k2, av, loc);
      const freshFieldTy = freshUVar(st, curTail1.level);
      const nextR = freshRUVar(st, curTail1.level, [...curTail1.avoid, k2], curTail1);
      curTail1.linkSchema = {
        entries: [{ key: k2, ty: freshFieldTy }],
        tail: nextR,
        ordered: false,
      };
      curTail1 = nextR;
      constrainEntryTy(e2.key, freshFieldTy, e2.ty);
    } else {
      const availCols: string[] = [];
      for (const se of s1Entries) {
        const sk = derefKey(se.key);
        if (sk.tag === 'klit' && !sk.name.startsWith('$')) availCols.push(sk.name);
      }
      const hint = k2.tag === 'klit' ? suggestClosestIdentifier(k2.name, availCols) : undefined;
      const hintStr = hint !== undefined ? ` — did you mean '${hint}'?` : '';
      if (entryKind === 'field') {
        const availSuffix = availCols.length > 0 ? ` (available fields: ${availCols.join(', ')})` : '';
        throw new StaticTypeError(
          `Record is missing required field ${formatIColKey(k2)}${hintStr}${availSuffix}`,
          loc
        );
      }
      const availSuffix = availCols.length > 0 ? ` (available columns: ${availCols.join(', ')})` : '';
      throw new StaticTypeError(
        `Missing required column ${formatIColKey(k2)}${hintStr}${availSuffix}`,
        loc,
        'missing-column'
      );
    }
  }

  const unmatchedUnordered: ISchemaEntry[] = [];
  for (let i = 0; i < s1Entries.length; i++) {
    if (!matchedS1[i]) unmatchedUnordered.push(s1Entries[i]);
  }
  constrainSchemaTailSub(st, unmatchedUnordered, curTail1, s2.tail, allowWidthForget, loc, entryKind, invariantEntries);
}

export function constrainSchemaTailSub(st: InferContext, 
  unmatchedS1: readonly ISchemaEntry[],
  tail1Raw: IRowTail,
  tail2Raw: IRowTail,
  allowWidthForget: boolean,
  loc: Loc,
  entryKind: 'column' | 'field' = 'column',
  invariantEntries: boolean = false
): void {
  const norm1 = normalizeISchema({ entries: unmatchedS1, tail: tail1Raw, ordered: false });
  const norm2 = normalizeISchema({ entries: [], tail: tail2Raw, ordered: false });
  if (norm2.entries.length > 0) {
    constrainSchemaSub(st, norm1, norm2, allowWidthForget, loc, entryKind, invariantEntries);
    return;
  }
  const extra1 = norm1.entries;
  const t1 = norm1.tail;
  const t2 = norm2.tail;

  if (t2.tag === 'ruvar' && t2.generalizedParamId === undefined) {
    const ruvarOccursInITy = (ruvarId: number, ty0: ITy, seenMu?: Set<number>): boolean => {
      const d = deref(ty0);
      switch (d.tag) {
        case 'arrow':
          return d.params.some((p) => ruvarOccursInITy(ruvarId, p, seenMu)) || ruvarOccursInITy(ruvarId, d.ret, seenMu);
        case 'meth':
          return (
            ruvarOccursInITy(ruvarId, d.selfTy, seenMu) ||
            ruvarOccursInITy(ruvarId, d.fnTy, seenMu)
          );
        case 'forall_skolem':
        case 'forall_db':
        case 'forall_key_skolem':
        case 'forall_key_db':
        case 'forall_row_skolem':
        case 'forall_row_db':
        case 'mu_db':
          return ruvarOccursInITy(ruvarId, d.body, seenMu);
        case 'imu_obj': {
          const s = seenMu ?? new Set<number>();
          if (s.has(d.paramId)) return false;
          s.add(d.paramId);
          return d.fields.some((f) => ruvarOccursInITy(ruvarId, f.ty, s));
        }
        case 'tuple':
          return d.elems.some((e) => ruvarOccursInITy(ruvarId, e, seenMu));
        case 'record':
          return d.fields.some((f) => ruvarOccursInITy(ruvarId, f.ty, seenMu));
        case 'open_rec':
        case 'table':
        case 'row': {
          const ns = normalizeISchema(d.schema);
          if (ns.tail.tag === 'ruvar' && ns.tail.generalizedParamId === undefined && ns.tail.id === ruvarId) {
            return true;
          }
          if (ns.tail.tag === 'slush' && ruvarOccursInITy(ruvarId, ns.tail.ty, seenMu)) {
            return true;
          }
          return ns.entries.some((e) => ruvarOccursInITy(ruvarId, e.ty, seenMu));
        }
        case 'ref':
        case 'raw_array':
          return ruvarOccursInITy(ruvarId, d.ty, seenMu);
        case 'data':
          return d.args.some((a) => ruvarOccursInITy(ruvarId, a.ty, seenMu));
        case 'union':
          return ruvarOccursInITy(ruvarId, d.left, seenMu) || ruvarOccursInITy(ruvarId, d.right, seenMu);
        default:
          return false;
      }
    };

    if (t1.tag === 'ruvar' && t1.generalizedParamId === undefined && t1.id === t2.id) {
      if (extra1.length === 0) return;
      throw new StaticTypeError('Cannot construct infinite recursive row schema', loc);
    }
    let chosenEntries: ISchemaEntry[];
    if (allowWidthForget) {
      chosenEntries = extra1.filter(
        (e) => t2.avoid.every((av) => canKeysBeApart(e.key, av)) && !ruvarOccursInITy(t2.id, e.ty)
      );
    } else {
      if (extra1.some((e) => ruvarOccursInITy(t2.id, e.ty))) {
        throw new StaticTypeError('Cannot construct infinite recursive row schema', loc);
      }
      chosenEntries = [...extra1];
    }
    let chosenTail: IRowTail = t1;
    if (allowWidthForget && t1.tag === 'slush') {
      chosenTail = { tag: 'closed' };
    } else if (chosenTail.tag === 'slush' && ruvarOccursInITy(t2.id, chosenTail.ty)) {
      throw new StaticTypeError('Cannot construct infinite recursive row schema', loc);
    }
    const candidate: ISchema = { entries: chosenEntries, tail: chosenTail, ordered: false };
    for (const av of t2.avoid) {
      requireKeyApartFromSchema(st, av, candidate, loc);
    }
    if (chosenTail.tag === 'ruvar' && chosenTail.generalizedParamId === undefined) {
      if (chosenTail.level > t2.level) chosenTail.level = t2.level;
      if (t2.defaultToSlushTop) chosenTail.defaultToSlushTop = true;
      if (t2.requiresNonSlush) chosenTail.requiresNonSlush = true;
    }
    for (const ce of chosenEntries) {
      occursInAndAdjustLevel(-1, t2.level, ce.ty);
    }
    t2.linkSchema = candidate;
    return;
  }

  if (t2.tag === 'closed') {
    if (allowWidthForget) return;
    if (extra1.length > 0) {
      throw new StaticTypeError(
        `Unexpected extra column ${formatIColKey(extra1[0].key)} for closed schema`,
        loc,
        'extra-column'
      );
    }
    if (t1.tag === 'closed') return;
    if (t1.tag === 'ruvar' && t1.generalizedParamId === undefined) {
      t1.linkSchema = { entries: [], tail: { tag: 'closed' }, ordered: false };
      return;
    }
    throw new StaticTypeError('Expected closed schema, got open schema', loc);
  }

  if (t2.tag === 'slush') {
    for (const ex of extra1) {
      constrainSub(st, ex.ty, t2.ty, loc);
    }
    if (t1.tag === 'closed') return;
    if (t1.tag === 'slush') {
      constrainSub(st, t1.ty, t2.ty, loc);
      return;
    }
    if (deref(t2.ty).tag === 'top') return;
    if (t1.tag === 'ruvar' && t1.generalizedParamId === undefined) {
      t1.linkSchema = { entries: [], tail: { tag: 'closed' }, ordered: false };
      return;
    }
    throw new StaticTypeError('Open row variable does not subtype typed slush schema', loc);
  }

  if (extra1.length === 0) {
    if (sameFixedRowTail(t1, t2)) return;
    if (t1.tag === 'ruvar' && t1.generalizedParamId === undefined) {
      if (t2.tag === 'ruvar' && t2.generalizedParamId === undefined) {
        if (t1.defaultToSlushTop) t2.defaultToSlushTop = true;
        if (t1.requiresNonSlush) t2.requiresNonSlush = true;
      }
      t1.linkSchema = { entries: [], tail: t2, ordered: false };
      return;
    }
  } else if (allowWidthForget && sameFixedRowTail(t1, t2)) {
    return;
  }
  throw new StaticTypeError('Incompatible row variable tails', loc);
}

export function constrainSub(st: InferContext, s: ITy, t: ITy, loc: Loc): void {
  const ds = deref(s);
  const dt = deref(t);
  if (ds === dt) return;
  if (dt.tag === 'top') {
    if (!noISurfaceMeth(ds)) {
      throw new StaticTypeError('Bare method values cannot be widened to Any', loc);
    }
    if (ds.tag === 'uvar' && ds.generalizedParamId === undefined && ds.noSurfaceMethLoc === undefined) {
      ds.noSurfaceMethLoc = loc;
    }
    return;
  }
  if (ds.tag === 'bot') return;
  if (ds.tag === 'sing_str') {
    if (dt.tag === 'str') return;
    if (dt.tag === 'sing_str') {
      unifyKey(st, ds.key, dt.key, loc);
      return;
    }
  }
  if (ds.tag === 'skolem' && dt.tag === 'skolem' && ds.id === dt.id) return;
  if (ds.tag === 'imu_obj' && dt.tag === 'imu_obj') {
    if (ds.paramId === dt.paramId) return;
    const pairKey = `mu:${ds.paramId}<:mu:${dt.paramId}`;
    if (st.activeMuSubStack.has(pairKey)) return;
    st.activeMuSubStack.add(pairKey);
    try {
      constrainSub(st, unfoldImuObjITy(ds), unfoldImuObjITy(dt), loc);
    } finally {
      st.activeMuSubStack.delete(pairKey);
    }
    return;
  }
  if (ds.tag === 'arrow' && dt.tag === 'arrow') {
    if (ds.params.length !== dt.params.length) {
      throw new StaticTypeError(
        `Function arity mismatch: expected ${dt.params.length} arguments, got ${ds.params.length}`,
        loc
      );
    }
    const keyIdx = new Set<number>();
    for (let i = 0; i < ds.params.length; i++) {
      if (deref(ds.params[i]).tag === 'sing_str' || deref(dt.params[i]).tag === 'sing_str') {
        keyIdx.add(i);
        withDiagContext(st, `in function parameter ${i + 1}`, () => constrainSub(st, dt.params[i], ds.params[i], loc));
      }
    }
    for (let i = 0; i < ds.params.length; i++) {
      if (!keyIdx.has(i)) {
        withDiagContext(st, `in function parameter ${i + 1}`, () => constrainSub(st, dt.params[i], ds.params[i], loc));
      }
    }
    withDiagContext(st, 'in function return type', () => constrainSub(st, ds.ret, dt.ret, loc));
    return;
  }
  if (ds.tag === 'meth' && dt.tag === 'meth') {
    constrainSub(st, dt.selfTy, ds.selfTy, loc);
    constrainSub(st, ds.fnTy, dt.fnTy, loc);
    return;
  }
  if (ds.tag === 'tuple' && dt.tag === 'tuple') {
    if (ds.elems.length !== dt.elems.length) {
      throw new StaticTypeError(
        `Tuple length mismatch: expected ${dt.elems.length}, got ${ds.elems.length}`,
        loc
      );
    }
    for (let i = 0; i < ds.elems.length; i++) {
      constrainSub(st, ds.elems[i], dt.elems[i], loc);
    }
    return;
  }
  if (ds.tag === 'data' && dt.tag === 'data' && ds.adtId === dt.adtId && ds.args.length === dt.args.length) {
    for (let i = 0; i < ds.args.length; i++) {
      const v = ds.args[i].variance;
      if (v === 'bivar') continue;
      if (v === 'cov') constrainSub(st, ds.args[i].ty, dt.args[i].ty, loc);
      else if (v === 'contra') constrainSub(st, dt.args[i].ty, ds.args[i].ty, loc);
      else if (hasActiveUVar(ds.args[i].ty) || hasActiveUVar(dt.args[i].ty)) {
        unify(st, ds.args[i].ty, dt.args[i].ty, loc);
      } else {
        constrainSub(st, ds.args[i].ty, dt.args[i].ty, loc);
        constrainSub(st, dt.args[i].ty, ds.args[i].ty, loc);
      }
    }
    return;
  }
  if (ds.tag === 'refine' && dt.tag === 'refine' && ds.refineId === dt.refineId && ds.args.length === dt.args.length) {
    if (
      ds.valArgs.length !== dt.valArgs.length ||
      !ds.valArgs.every((va, idx) => sameValIndex(va, dt.valArgs[idx]))
    ) {
      throw new StaticTypeError(
        `Type mismatch${currentDiagContextSuffix(st)}: expected ${formatITyForUser(st, dt)}, got ${formatITyForUser(st, ds)}`,
        loc
      );
    }
    for (let i = 0; i < ds.args.length; i++) {
      const v = ds.args[i].variance;
      if (v === 'bivar') continue;
      if (v === 'cov') constrainSub(st, ds.args[i].ty, dt.args[i].ty, loc);
      else if (v === 'contra') constrainSub(st, dt.args[i].ty, ds.args[i].ty, loc);
      else if (hasActiveUVar(ds.args[i].ty) || hasActiveUVar(dt.args[i].ty)) {
        unify(st, ds.args[i].ty, dt.args[i].ty, loc);
      } else {
        constrainSub(st, ds.args[i].ty, dt.args[i].ty, loc);
        constrainSub(st, dt.args[i].ty, ds.args[i].ty, loc);
      }
    }
    return;
  }
  if (ds.tag === 'refine' && !(dt.tag === 'uvar' && dt.generalizedParamId === undefined)) {
    if (dt.tag === 'refine') {
      let probe = deref(ds.unfolded);
      let foundAncestor = false;
      while (probe.tag === 'refine') {
        if (probe.refineId === dt.refineId) {
          foundAncestor = true;
          break;
        }
        probe = deref(probe.unfolded);
      }
      if (!foundAncestor) {
        throw new StaticTypeError(
          `Type mismatch${currentDiagContextSuffix(st)}: expected ${formatITyForUser(st, dt)}, got ${formatITyForUser(st, ds)}`,
          loc
        );
      }
    }
    constrainSub(st, ds.unfolded, dt, loc);
    return;
  }
  if (ds.tag === 'ref' && dt.tag === 'ref') {
    if (hasActiveUVar(ds.ty) || hasActiveUVar(dt.ty)) {
      unify(st, ds.ty, dt.ty, loc);
    } else {
      constrainSub(st, ds.ty, dt.ty, loc);
      constrainSub(st, dt.ty, ds.ty, loc);
    }
    return;
  }
  if (ds.tag === 'raw_array' && dt.tag === 'raw_array') {
    if (hasActiveUVar(ds.ty) || hasActiveUVar(dt.ty)) {
      unify(st, ds.ty, dt.ty, loc);
    } else {
      constrainSub(st, ds.ty, dt.ty, loc);
      constrainSub(st, dt.ty, ds.ty, loc);
    }
    return;
  }
  if (ds.tag === 'imu_obj' && (dt.tag === 'record' || dt.tag === 'open_rec')) {
    const pairKey = `mu:${ds.paramId}<:${getMuSubNodeId(st, dt)}`;
    if (st.activeMuSubStack.has(pairKey)) {
      throw new StaticTypeError('Infinite recursive subtype constraint', loc);
    }
    st.activeMuSubStack.add(pairKey);
    try {
      constrainSub(st, unfoldImuObjITy(ds), dt, loc);
    } finally {
      st.activeMuSubStack.delete(pairKey);
    }
    return;
  }
  if (ds.tag === 'mu_db' && (dt.tag === 'record' || dt.tag === 'open_rec')) {
    const pairKey = `mudb:${getMuSubNodeId(st, ds)}<:${getMuSubNodeId(st, dt)}`;
    if (st.activeMuSubStack.has(pairKey)) {
      throw new StaticTypeError('Infinite recursive subtype constraint', loc);
    }
    st.activeMuSubStack.add(pairKey);
    try {
      constrainSub(st, substITyDb0(ds, ds.body, 0), dt, loc);
    } finally {
      st.activeMuSubStack.delete(pairKey);
    }
    return;
  }
  if ((ds.tag === 'record' || ds.tag === 'open_rec') && dt.tag === 'imu_obj') {
    const pairKey = `${getMuSubNodeId(st, ds)}<:mu:${dt.paramId}`;
    if (st.activeMuSubStack.has(pairKey)) {
      throw new StaticTypeError('Infinite recursive subtype constraint', loc);
    }
    st.activeMuSubStack.add(pairKey);
    try {
      constrainSub(st, ds, unfoldImuObjITy(dt), loc);
    } finally {
      st.activeMuSubStack.delete(pairKey);
    }
    return;
  }
  if ((ds.tag === 'record' || ds.tag === 'open_rec') && dt.tag === 'mu_db') {
    const pairKey = `${getMuSubNodeId(st, ds)}<:mudb:${getMuSubNodeId(st, dt)}`;
    if (st.activeMuSubStack.has(pairKey)) {
      throw new StaticTypeError('Infinite recursive subtype constraint', loc);
    }
    st.activeMuSubStack.add(pairKey);
    try {
      constrainSub(st, ds, substITyDb0(dt, dt.body, 0), loc);
    } finally {
      st.activeMuSubStack.delete(pairKey);
    }
    return;
  }
  if (ds.tag === 'record' && dt.tag === 'record') {
    for (const tf of dt.fields) {
      const sf = ds.fields.find((x) => x.name === tf.name);
      if (!sf) {
        const availFields = ds.fields.map((x) => x.name).filter((n) => !n.startsWith('$'));
        const hint = suggestClosestIdentifier(tf.name, availFields);
        const hintStr = hint !== undefined ? ` — did you mean '${hint}'?` : '';
        const availSuffix = availFields.length > 0 ? ` (available fields: ${availFields.join(', ')})` : '';
        throw new StaticTypeError(`Record is missing required field '${tf.name}'${hintStr}${availSuffix}`, loc);
      }
      withDiagSchemaEntryContext(st, 'field', `'${tf.name}'`, () => constrainFieldSub(st, sf.ty, tf.ty, false, loc));
    }
    return;
  }
  if (ds.tag === 'record' && dt.tag === 'open_rec') {
    const s2 = normalizeISchema(dt.schema);
    const hasOpenRuvarTail = s2.tail.tag === 'ruvar' && s2.tail.generalizedParamId === undefined;
    const allowForget = s2.tail.tag === 'closed' || hasOpenRuvarTail;
    const recAsEntries: ISchemaEntry[] = ds.fields.map((f) => {
      const df = deref(f.ty);
      if (df.tag === 'meth') {
        return { key: iklit(f.name), ty: df.fnTy };
      }
      return { key: iklit(f.name), ty: f.ty };
    });
    if (hasOpenRuvarTail) {
      constrainSchemaSub(
        st,
        { entries: recAsEntries, tail: { tag: 'closed' }, ordered: false },
        { entries: s2.entries, tail: { tag: 'closed' }, ordered: false },
        true,
        loc,
        'field',
        false,
        true
      );
      const s2Mid = normalizeISchema(dt.schema);
      const midNames = new Set<string>();
      const candMidEntries: ISchemaEntry[] = [];
      for (const e2 of s2Mid.entries) {
        const dk2 = derefKey(e2.key);
        if (dk2.tag === 'klit') midNames.add(dk2.name);
        candMidEntries.push({ key: dk2, ty: deref(e2.ty) });
      }
      for (const f of ds.fields) {
        if (!midNames.has(f.name)) {
          const df = deref(f.ty);
          candMidEntries.push({ key: iklit(f.name), ty: df.tag === 'meth' ? df.fnTy : df });
        }
      }
      const candMidOpen = ityOpenRec({ entries: candMidEntries, tail: { tag: 'closed' }, ordered: false });
      const allStacks = makeAllSkolemsZonkStacks(st);
      const candMidClosed = !hasActiveUVar(candMidOpen) ? zonkTy(candMidOpen, allStacks) : undefined;
      const unmatchedForTail: ISchemaEntry[] = [];
      for (const f of ds.fields) {
        if (midNames.has(f.name)) continue;
        const df = deref(f.ty);
        if (
          df.tag === 'meth' &&
          candMidClosed !== undefined &&
          !hasActiveUVar(df.selfTy) &&
          !validSelfCheck(candMidClosed, zonkTy(df.selfTy, allStacks))
        ) {
          continue;
        }
        unmatchedForTail.push({ key: iklit(f.name), ty: df.tag === 'meth' ? df.fnTy : f.ty });
      }
      constrainSchemaTailSub(st, unmatchedForTail, { tag: 'closed' }, s2Mid.tail, true, loc, 'field', false);
    } else {
      constrainSchemaSub(
        st,
        { entries: recAsEntries, tail: { tag: 'closed' }, ordered: false },
        { ...s2, ordered: false },
        allowForget,
        loc,
        'field',
        false,
        true
      );
    }
    const s2Post = normalizeISchema(dt.schema);
    const exposedNames = new Set<string>();
    const candPostEntries: ISchemaEntry[] = [];
    const witnessEntries: ISchemaEntry[] = [];
    for (const e2 of s2Post.entries) {
      const dk2 = derefKey(e2.key);
      const wTy = deref(e2.ty);
      if (dk2.tag === 'klit') {
        exposedNames.add(dk2.name);
      }
      candPostEntries.push({ key: dk2, ty: wTy });
      witnessEntries.push({ key: dk2, ty: wTy });
    }
    for (const f of ds.fields) {
      if (!exposedNames.has(f.name)) {
        const df = deref(f.ty);
        candPostEntries.push({
          key: iklit(f.name),
          ty: df.tag === 'meth' ? df.fnTy : df,
        });
      }
    }
    const candPostOpen = ityOpenRec({ entries: candPostEntries, tail: s2Post.tail, ordered: false });
    const allStacksPost = makeAllSkolemsZonkStacks(st);
    const candPostClosed = !hasActiveUVar(candPostOpen) ? zonkTy(candPostOpen, allStacksPost) : undefined;
    for (const f of ds.fields) {
      if (!exposedNames.has(f.name)) {
        const df = deref(f.ty);
        if (
          df.tag === 'meth' &&
          candPostClosed !== undefined &&
          !hasActiveUVar(df.selfTy) &&
          !validSelfCheck(candPostClosed, zonkTy(df.selfTy, allStacksPost))
        ) {
          continue;
        }
        witnessEntries.push({
          key: iklit(f.name),
          ty: df.tag === 'meth' ? df.fnTy : df,
        });
      }
    }
    const witnessOpen = ityOpenRec({ entries: witnessEntries, tail: s2Post.tail, ordered: false });
    for (const f of ds.fields) {
      if (exposedNames.has(f.name)) {
        const df = deref(f.ty);
        if (df.tag === 'meth') {
          constrainSub(st, witnessOpen, df.selfTy, loc);
        }
      }
    }
    return;
  }
  if (ds.tag === 'open_rec' && dt.tag === 'record') {
    constrainSchemaSub(
      st,
      { ...ds.schema, ordered: false },
      { entries: dt.fields.map((f) => ({ key: iklit(f.name), ty: f.ty })), tail: { tag: 'closed' }, ordered: false },
      true,
      loc,
      'field',
      false
    );
    for (const tf of dt.fields) {
      if (!hasActiveUVar(tf.ty) && !isKnownNonMethITy(tf.ty)) {
        const allStacks = makeAllSkolemsZonkStacks(st);
        throw new StaticTypeError(formatTypeMismatchMsg(st, zonkTy(dt, allStacks), zonkTy(ds, allStacks)), loc);
      }
    }
    return;
  }
  if (ds.tag === 'open_rec' && dt.tag === 'open_rec') {
    const s1 = normalizeISchema(ds.schema);
    const s2 = normalizeISchema(dt.schema);
    const isClosedTarget = s2.tail.tag === 'closed';
    const canForgetToClosed =
      isClosedTarget ||
      (s1.tail.tag === 'closed' && s2.tail.tag === 'ruvar' && s2.tail.generalizedParamId === undefined);
    const covAllowed = isClosedTarget && s2.entries.every((e) => isKnownNonMethITy(e.ty));
    constrainSchemaSub(
      st,
      { ...s1, ordered: false },
      { ...s2, ordered: false },
      canForgetToClosed,
      loc,
      'field',
      !covAllowed
    );
    return;
  }
  if (ds.tag === 'table' && dt.tag === 'table') {
    constrainSchemaSub(st, ds.schema, dt.schema, false, loc);
    return;
  }
  if (ds.tag === 'row' && dt.tag === 'row') {
    constrainSchemaSub(st, { ...ds.schema, ordered: false }, { ...dt.schema, ordered: false }, false, loc);
    return;
  }
  if (ds.tag === 'union' && !hasActiveUVar(dt)) {
    constrainSub(st, ds.left, dt, loc);
    constrainSub(st, ds.right, dt, loc);
    return;
  }
  if (ds.tag === 'uvar' && ds.generalizedParamId === undefined && dt.tag === 'union') {
    ds.upperBounds.push(dt);
    return;
  }
  if (ds.tag === 'sing_str' && dt.tag === 'uvar' && dt.generalizedParamId === undefined) {
    unify(st, ityStr, dt, loc);
    return;
  }
  if (
    ds.tag === 'record' &&
    ds.selfMu !== undefined &&
    dt.tag === 'uvar' &&
    dt.generalizedParamId === undefined &&
    occursInAndAdjustLevel(dt.id, dt.level, ds)
  ) {
    unify(st, ds.selfMu, dt, loc);
    return;
  }
  if (
    (ds.tag === 'record' || ds.tag === 'open_rec' || ds.tag === 'imu_obj' || ds.tag === 'mu_db') &&
    dt.tag === 'uvar' &&
    dt.generalizedParamId === undefined &&
    dt.deferredDotFields !== undefined &&
    dt.deferredExtends === undefined
  ) {
    const recEntries: ISchemaEntry[] = Array.from(dt.deferredDotFields.entries()).map(([name, info]) => ({
      key: iklit(name),
      ty: info.ty,
    }));
    dt.deferredDotFields = undefined;
    const rTail = freshRUVar(
      st,
      dt.level,
      recEntries.map((e) => e.key)
    );
    const targetOpen = ityOpenRec({ entries: recEntries, tail: rTail, ordered: false });
    unify(st, dt, targetOpen, loc);
    constrainSub(st, ds, targetOpen, loc);
    return;
  }
  if (
    (ds.tag === 'uvar' && ds.generalizedParamId === undefined) ||
    (dt.tag === 'uvar' && dt.generalizedParamId === undefined) ||
    hasActiveUVar(ds) ||
    hasActiveUVar(dt)
  ) {
    unify(st, ds, dt, loc);
    return;
  }
  if (dt.tag === 'refine') {
    throw new StaticTypeError(
      `Type mismatch${currentDiagContextSuffix(st)}: expected ${formatITyForUser(st, dt)}, got ${formatITyForUser(st, ds)}`,
      loc
    );
  }
  if (dt.tag === 'union' && (ityContainsRefine(ds) || ityContainsRefine(dt))) {
    let ok = false;
    try {
      constrainSub(st, ds, dt.left, loc);
      ok = true;
    } catch (e) {
      if (!(e instanceof StaticTypeError)) throw e;
    }
    if (!ok) {
      try {
        constrainSub(st, ds, dt.right, loc);
        ok = true;
      } catch (e) {
        if (!(e instanceof StaticTypeError)) throw e;
      }
    }
    if (ok) return;
    throw new StaticTypeError(
      `Type mismatch${currentDiagContextSuffix(st)}: expected ${formatITyForUser(st, dt)}, got ${formatITyForUser(st, ds)}`,
      loc
    );
  }
  const allStacks = makeAllSkolemsZonkStacks(st);
  const cs = zonkTy(ds, allStacks);
  const ct = zonkTy(dt, allStacks);
  if (!isSubtype(cs, ct)) {
    if (ityContainsRefine(ds) || ityContainsRefine(dt)) {
      throw new StaticTypeError(
        `Type mismatch${currentDiagContextSuffix(st)}: expected ${formatITyForUser(st, dt)}, got ${formatITyForUser(st, ds)}`,
        loc
      );
    }
    throw new StaticTypeError(formatTypeMismatchMsg(st, ct, cs), loc);
  }
}

interface JoinTypePolicy {
  readonly allowRawUnion: boolean;
  readonly joinDisjointRecords: boolean;
  readonly scope?: ScopeEnv;
  readonly expectedTy?: ITy;
}

export function collectInScopeUnionAliasesFromTypes(
  st: InferContext,
  typesMap: ReadonlyMap<string, TypeBinding> | undefined
): { readonly name: string; readonly ity: ITy; readonly closedTy: Ty }[] {
  if (!typesMap || typesMap.size === 0) return [];
  const allStacks = makeAllSkolemsZonkStacks(st);
  const out: { readonly name: string; readonly ity: ITy; readonly closedTy: Ty }[] = [];
  for (const [aliasName, tb] of typesMap) {
    if (aliasName.startsWith('$') || aliasName.startsWith('__')) continue;
    if (tb.kind !== 'alias' || tb.binders.length > 0) continue;
    const dBody = deref(tb.body);
    if (dBody.tag !== 'union' || hasActiveUVar(dBody)) continue;
    const closedTy = zonkTy(dBody, allStacks);
    if (closedTy.tag === 'union') {
      out.push({ name: aliasName, ity: dBody, closedTy });
    }
  }
  return out;
}

export function buildFormatUnionAliasesForTypes(
  st: InferContext,
  typesMap: ReadonlyMap<string, TypeBinding> | undefined
): SurfaceUnionAlias[] {
  const entries = collectInScopeUnionAliasesFromTypes(st, typesMap);
  if (entries.length === 0) return [];
  const out: SurfaceUnionAlias[] = [];
  for (const ent of entries) {
    const leafKey = computeUnionLeafKey(ent.closedTy, st.adts);
    if (leafKey !== undefined) {
      out.push({ name: ent.name, leafKey });
    }
  }
  return out;
}

export function closedTyContainsUnion(t: Ty): boolean {
  switch (t.tag) {
    case 'union':
      return true;
    case 'data':
      return t.args.some((a) => (a.variance === 'cov' || a.variance === 'bivar') && closedTyContainsUnion(a.ty));
    case 'refine':
      return (
        t.args.some((a) => (a.variance === 'cov' || a.variance === 'bivar') && closedTyContainsUnion(a.ty)) ||
        closedTyContainsUnion(t.unfolded)
      );
    case 'tuple':
      return t.elems.some(closedTyContainsUnion);
    case 'record':
      return t.fields.some((f) => closedTyContainsUnion(f.ty));
    case 'open-rec':
    case 'table':
    case 'row':
      return (
        t.schema.entries.some((e) => closedTyContainsUnion(e.ty)) ||
        (t.schema.tail.tag === 'slush' && closedTyContainsUnion(t.schema.tail.ty))
      );
    default:
      return false;
  }
}

export function ityMentionsImuParam(t0: ITy, targetParamId: number, seen = new Set<number>()): boolean {
  const t = deref(t0);
  switch (t.tag) {
    case 'imu_obj': {
      if (t.paramId === targetParamId) return true;
      if (seen.has(t.paramId)) return false;
      seen.add(t.paramId);
      return t.fields.some((f) => ityMentionsImuParam(f.ty, targetParamId, seen));
    }
    case 'arrow':
      return t.params.some((p) => ityMentionsImuParam(p, targetParamId, seen)) || ityMentionsImuParam(t.ret, targetParamId, seen);
    case 'meth':
      return (
        ityMentionsImuParam(t.selfTy, targetParamId, seen) ||
        ityMentionsImuParam(t.fnTy, targetParamId, seen)
      );
    case 'forall_skolem':
    case 'forall_db':
    case 'forall_key_skolem':
    case 'forall_key_db':
    case 'forall_row_skolem':
    case 'forall_row_db':
    case 'mu_db':
    case 'ref':
    case 'raw_array':
      return ityMentionsImuParam(t.tag === 'ref' || t.tag === 'raw_array' ? t.ty : t.body, targetParamId, seen);
    case 'tuple':
      return t.elems.some((e) => ityMentionsImuParam(e, targetParamId, seen));
    case 'record':
      return t.fields.some((f) => ityMentionsImuParam(f.ty, targetParamId, seen));
    case 'open_rec':
    case 'table':
    case 'row':
      return (
        t.schema.entries.some((e) => ityMentionsImuParam(e.ty, targetParamId, seen)) ||
        (t.schema.tail.tag === 'slush' && ityMentionsImuParam(t.schema.tail.ty, targetParamId, seen))
      );
    case 'data':
      return t.args.some((a) => ityMentionsImuParam(a.ty, targetParamId, seen));
    case 'refine':
      return (
        t.args.some((a) => ityMentionsImuParam(a.ty, targetParamId, seen)) ||
        ityMentionsImuParam(t.unfolded, targetParamId, seen)
      );
    case 'union':
      return ityMentionsImuParam(t.left, targetParamId, seen) || ityMentionsImuParam(t.right, targetParamId, seen);
    default:
      return false;
  }
}

export function extractErasedRecordFieldsForJoin(t0: ITy): Map<string, ITy> | undefined {
  const t = deref(t0);
  if (t.tag === 'record') {
    const m = new Map<string, ITy>();
    for (const f of t.fields) {
      const df = deref(f.ty);
      m.set(f.name, df.tag === 'meth' ? df.fnTy : df);
    }
    return m;
  }
  if (t.tag === 'open_rec') {
    const ns = normalizeISchema(t.schema);
    if (ns.tail.tag !== 'closed') return undefined;
    const m = new Map<string, ITy>();
    for (const e of ns.entries) {
      const dk = derefKey(e.key);
      if (dk.tag !== 'klit') return undefined;
      const df = deref(e.ty);
      m.set(dk.name, df.tag === 'meth' ? df.fnTy : df);
    }
    return m;
  }
  if (t.tag === 'imu_obj') {
    const m = new Map<string, ITy>();
    for (const f of t.fields) {
      const df = deref(f.ty);
      const erased = df.tag === 'meth' ? df.fnTy : df;
      if (!ityMentionsImuParam(erased, t.paramId)) {
        m.set(f.name, erased);
      }
    }
    return m;
  }
  if (t.tag === 'mu_db') {
    const unf = deref(substITyDb0(t, t.body, 0));
    return extractErasedRecordFieldsForJoin(unf);
  }
  return undefined;
}

function joinTypeListWithPolicy(
  st: InferContext,
  items: readonly { readonly ty: ITy; readonly loc: Loc }[],
  policy: JoinTypePolicy,
  fallbackLoc: Loc
): ITy {
  if (items.length === 0) return policy.expectedTy ?? ityBot;
  const alts: { ity: ITy; loc: Loc }[] = [];
  const allStacks = makeAllSkolemsZonkStacks(st);
  const childPolicy: JoinTypePolicy = {
    allowRawUnion: policy.allowRawUnion,
    joinDisjointRecords: policy.joinDisjointRecords,
    scope: policy.scope,
  };

  for (const item of items) {
    const dn = deref(item.ty);
    if (dn.tag === 'bot') continue;
    if (dn.tag === 'top') {
      for (const a of alts) {
        const da0 = deref(a.ity);
        if (!noISurfaceMeth(da0)) {
          throw new StaticTypeError('Bare method values cannot be widened to Any', a.loc);
        }
        if (da0.tag === 'uvar' && da0.generalizedParamId === undefined && da0.noSurfaceMethLoc === undefined) {
          da0.noSurfaceMethLoc = a.loc;
        }
      }
      alts.length = 0;
      alts.push({ ity: ityTop, loc: item.loc });
      continue;
    }
    if (alts.length === 0) {
      alts.push({ ity: dn, loc: item.loc });
      continue;
    }
    let merged = false;
    for (let ai = 0; ai < alts.length; ai++) {
      const da = deref(alts[ai].ity);
      if (da === dn) {
        merged = true;
        break;
      }
      if (da.tag === 'top') {
        if (!noISurfaceMeth(dn)) {
          throw new StaticTypeError('Bare method values cannot be widened to Any', item.loc);
        }
        if (dn.tag === 'uvar' && dn.generalizedParamId === undefined && dn.noSurfaceMethLoc === undefined) {
          dn.noSurfaceMethLoc = item.loc;
        }
        merged = true;
        break;
      }
      if (da.tag === 'sing_str' && dn.tag === 'sing_str') {
        alts[ai].ity = iColKeySame(da.key, dn.key) ? da : ityStr;
        merged = true;
        break;
      }
      if ((da.tag === 'sing_str' && dn.tag === 'str') || (da.tag === 'str' && dn.tag === 'sing_str')) {
        alts[ai].ity = ityStr;
        merged = true;
        break;
      }
      if (da.tag === 'skolem' && dn.tag === 'skolem' && da.id === dn.id) {
        merged = true;
        break;
      }
      if (da.tag === 'imu_obj' && dn.tag === 'imu_obj' && da.paramId === dn.paramId) {
        merged = true;
        break;
      }
      if (da.tag === 'ref' && dn.tag === 'ref' && (hasActiveUVar(da.ty) || hasActiveUVar(dn.ty))) {
        unify(st, da.ty, dn.ty, item.loc);
        alts[ai].ity = ityRef(deref(da.ty));
        merged = true;
        break;
      }
      if (da.tag === 'raw_array' && dn.tag === 'raw_array' && (hasActiveUVar(da.ty) || hasActiveUVar(dn.ty))) {
        unify(st, da.ty, dn.ty, item.loc);
        alts[ai].ity = ityRawArray(deref(da.ty));
        merged = true;
        break;
      }
      if (da.tag === 'tuple' && dn.tag === 'tuple' && da.elems.length === dn.elems.length) {
        const canTryPure = !policy.allowRawUnion && !hasActiveUVar(da) && !hasActiveUVar(dn);
        let tupJoinFailed = false;
        const joinedElems: ITy[] = [];
        try {
          for (let k = 0; k < da.elems.length; k++) {
            joinedElems.push(
              joinTypeListWithPolicy(
                st,
                [
                  { ty: da.elems[k], loc: alts[ai].loc },
                  { ty: dn.elems[k], loc: item.loc },
                ],
                childPolicy,
                item.loc
              )
            );
          }
        } catch (err) {
          if (canTryPure && err instanceof StaticTypeError) {
            tupJoinFailed = true;
          } else {
            throw err;
          }
        }
        if (!tupJoinFailed) {
          alts[ai].ity = ityTuple(joinedElems);
          merged = true;
          break;
        }
      }
      if ((da.tag === 'row' && dn.tag === 'row') || (da.tag === 'table' && dn.tag === 'table')) {
        const sa = normalizeISchema(da.schema);
        const sn = normalizeISchema(dn.schema);
        const sameFixedTail =
          (sa.tail.tag === 'closed' && sn.tail.tag === 'closed') ||
          (sa.tail.tag === 'rskolem' && sn.tail.tag === 'rskolem' && sa.tail.id === sn.tail.id) ||
          (sa.tail.tag === 'rdb' && sn.tail.tag === 'rdb' && sa.tail.idx === sn.tail.idx);
        if (sameFixedTail && sa.entries.length === sn.entries.length) {
          const matchedN = new Uint8Array(sn.entries.length);
          const pairIdxs: number[] = [];
          let allMatched = true;
          for (const ea of sa.entries) {
            let hit = -1;
            for (let j = 0; j < sn.entries.length; j++) {
              if (!matchedN[j] && iColKeySame(ea.key, sn.entries[j].key)) {
                hit = j;
                break;
              }
            }
            if (hit < 0) {
              allMatched = false;
              break;
            }
            matchedN[hit] = 1;
            pairIdxs.push(hit);
          }
          if (allMatched) {
            const canTryPure = !policy.allowRawUnion && !hasActiveUVar(da) && !hasActiveUVar(dn);
            let schJoinFailed = false;
            const joinedEntries: ISchemaEntry[] = [];
            try {
              for (let k = 0; k < sa.entries.length; k++) {
                const ea = sa.entries[k];
                const en = sn.entries[pairIdxs[k]];
                const jCell = joinTypeListWithPolicy(
                  st,
                  [
                    { ty: ea.ty, loc: alts[ai].loc },
                    { ty: en.ty, loc: item.loc },
                  ],
                  childPolicy,
                  item.loc
                );
                joinedEntries.push({ key: ea.key, ty: jCell });
              }
            } catch (err) {
              if (canTryPure && err instanceof StaticTypeError) {
                schJoinFailed = true;
              } else {
                throw err;
              }
            }
            if (!schJoinFailed) {
              const ordered =
                da.tag === 'table' &&
                sa.ordered &&
                sn.ordered &&
                pairIdxs.every((pIdx, idx) => pIdx === idx);
              const joinedSchema: ISchema = { entries: joinedEntries, tail: sa.tail, ordered };
              alts[ai].ity = da.tag === 'table' ? ityTable(joinedSchema) : ityRow(joinedSchema);
              merged = true;
              break;
            }
          }
        } else if (
          sa.entries.length === 0 &&
          sn.entries.length === 0 &&
          sa.tail.tag === 'slush' &&
          sn.tail.tag === 'slush'
        ) {
          const canTryPure = !policy.allowRawUnion && !hasActiveUVar(da) && !hasActiveUVar(dn);
          let slushJoinFailed = false;
          let jSlush: ITy = ityBot;
          try {
            jSlush = joinTypeListWithPolicy(
              st,
              [
                { ty: sa.tail.ty, loc: alts[ai].loc },
                { ty: sn.tail.ty, loc: item.loc },
              ],
              childPolicy,
              item.loc
            );
          } catch (err) {
            if (canTryPure && err instanceof StaticTypeError) {
              slushJoinFailed = true;
            } else {
              throw err;
            }
          }
          if (!slushJoinFailed) {
            const joinedSchema: ISchema = { entries: [], tail: { tag: 'slush', ty: jSlush }, ordered: false };
            alts[ai].ity = da.tag === 'table' ? ityTable(joinedSchema) : ityRow(joinedSchema);
            merged = true;
            break;
          }
        }
      }
      if (da.tag === 'data' && dn.tag === 'data' && da.adtId === dn.adtId && da.args.length === dn.args.length) {
        if (hasActiveUVar(da) || hasActiveUVar(dn) || da.args.every((ag) => ag.variance === 'cov' || ag.variance === 'bivar')) {
          const canTryPure = !policy.allowRawUnion && !hasActiveUVar(da) && !hasActiveUVar(dn);
          let adtJoinFailed = false;
          const joinedArgs: IDataArg[] = [];
          try {
            for (let k = 0; k < da.args.length; k++) {
              const v = da.args[k].variance;
              if (v === 'cov' || v === 'bivar') {
                joinedArgs.push({
                  variance: v,
                  ty: joinTypeListWithPolicy(
                    st,
                    [
                      { ty: da.args[k].ty, loc: alts[ai].loc },
                      { ty: dn.args[k].ty, loc: item.loc },
                    ],
                    childPolicy,
                    item.loc
                  ),
                });
              } else {
                unify(st, da.args[k].ty, dn.args[k].ty, item.loc);
                joinedArgs.push({ variance: v, ty: deref(da.args[k].ty) });
              }
            }
          } catch (err) {
            if (canTryPure && err instanceof StaticTypeError) {
              adtJoinFailed = true;
            } else {
              throw err;
            }
          }
          if (!adtJoinFailed) {
            alts[ai].ity = ityData(da.adtId, joinedArgs);
            merged = true;
            break;
          }
        }
      }
      if (policy.joinDisjointRecords) {
        const recFieldsA = extractErasedRecordFieldsForJoin(da);
        const recFieldsN = extractErasedRecordFieldsForJoin(dn);
        if (recFieldsA !== undefined && recFieldsN !== undefined) {
          const sharedNames: string[] = [];
          for (const k of recFieldsA.keys()) {
            if (recFieldsN.has(k)) sharedNames.push(k);
          }
          if (sharedNames.length > 0) {
            const canTryPure = !hasActiveUVar(da) && !hasActiveUVar(dn);
            let recJoinFailed = false;
            const joinedFields: IRecordField[] = [];
            try {
              for (const k of sharedNames) {
                const fa = recFieldsA.get(k)!;
                const fn = recFieldsN.get(k)!;
                const jTy = joinTypeListWithPolicy(
                  st,
                  [
                    { ty: fa, loc: alts[ai].loc },
                    { ty: fn, loc: item.loc },
                  ],
                  childPolicy,
                  item.loc
                );
                joinedFields.push({ name: k, ty: jTy });
              }
            } catch (err) {
              if (canTryPure && err instanceof StaticTypeError) {
                recJoinFailed = true;
              } else {
                throw err;
              }
            }
            if (!recJoinFailed) {
              const candRec = ityOpenRec({
                entries: joinedFields.map((jf) => ({ key: iklit(jf.name), ty: jf.ty })),
                tail: { tag: 'closed' },
                ordered: false,
              });
              if (!hasActiveUVar(da) && !hasActiveUVar(dn) && !hasActiveUVar(candRec)) {
                const ca0 = zonkTy(da, allStacks);
                const cn0 = zonkTy(dn, allStacks);
                const cRec = zonkTy(candRec, allStacks);
                const caUnf = ca0.tag === 'mu' ? unfoldMu(ca0) : ca0;
                const cnUnf = cn0.tag === 'mu' ? unfoldMu(cn0) : cn0;
                if (isSubtype(caUnf, cRec) && isSubtype(cnUnf, cRec)) {
                  alts[ai].ity = candRec;
                  merged = true;
                  break;
                }
              } else {
                alts[ai].ity = candRec;
                merged = true;
                break;
              }
            }
          }
        }
      }
      if (alts.length === 1 && (hasActiveUVar(da) || hasActiveUVar(dn))) {
        if (da.tag === 'open_rec' && (dn.tag === 'record' || dn.tag === 'imu_obj' || dn.tag === 'mu_db')) {
          constrainSub(st, dn, da, item.loc);
          alts[ai].ity = deref(da);
        } else if (dn.tag === 'open_rec' && (da.tag === 'record' || da.tag === 'imu_obj' || da.tag === 'mu_db')) {
          constrainSub(st, da, dn, item.loc);
          alts[ai].ity = deref(dn);
        } else {
          unify(st, da, dn, item.loc);
          alts[ai].ity = deref(da);
        }
        merged = true;
        break;
      }
      if (!hasActiveUVar(da) && !hasActiveUVar(dn)) {
        if (ityContainsRefine(da) || ityContainsRefine(dn)) {
          const canSubITy = (sub: ITy, sup: ITy): boolean => {
            try {
              constrainSub(st, sub, sup, item.loc);
              return true;
            } catch (e) {
              if (e instanceof StaticTypeError) return false;
              throw e;
            }
          };
          if (canSubITy(dn, da)) {
            merged = true;
            break;
          }
          if (canSubITy(da, dn)) {
            alts[ai] = { ity: dn, loc: item.loc };
            for (let rj = alts.length - 1; rj >= 0; rj--) {
              if (rj === ai) continue;
              const dr = deref(alts[rj].ity);
              if (!hasActiveUVar(dr) && canSubITy(dr, dn)) {
                alts.splice(rj, 1);
                if (rj < ai) ai--;
              }
            }
            merged = true;
            break;
          }
          if (da.tag === 'refine' || dn.tag === 'refine') {
            let probe: ITy = da.tag === 'refine' ? deref(da.unfolded) : deref((dn as Extract<ITy, { tag: 'refine' }>).unfolded);
            let common: ITy | undefined = undefined;
            while (true) {
              if (canSubITy(da, probe) && canSubITy(dn, probe)) {
                common = probe;
                break;
              }
              if (probe.tag === 'refine') {
                probe = deref(probe.unfolded);
              } else {
                break;
              }
            }
            if (common !== undefined) {
              alts[ai] = { ity: common, loc: item.loc };
              merged = true;
              break;
            }
          }
          continue;
        }
        const ca = zonkTy(da, allStacks);
        const cn = zonkTy(dn, allStacks);
        if (isSubtype(cn, ca) || (ca.tag === 'mu' && isSubtype(cn, unfoldMu(ca)))) {
          merged = true;
          break;
        }
        if (isSubtype(ca, cn) || (cn.tag === 'mu' && isSubtype(ca, unfoldMu(cn)))) {
          alts[ai] = { ity: dn, loc: item.loc };
          for (let rj = alts.length - 1; rj >= 0; rj--) {
            if (rj === ai) continue;
            const dr = deref(alts[rj].ity);
            if (!hasActiveUVar(dr)) {
              const cr = zonkTy(dr, allStacks);
              if (isSubtype(cr, cn) || (cn.tag === 'mu' && isSubtype(cr, unfoldMu(cn)))) {
                alts.splice(rj, 1);
                if (rj < ai) ai--;
              }
            }
          }
          merged = true;
          break;
        }
      }
    }
    if (!merged) {
      alts.push({ ity: dn, loc: item.loc });
    }
  }

  if (alts.length === 0) return policy.expectedTy ?? ityBot;
  if (alts.length === 1) return deref(alts[0].ity);

  if (alts.some((a) => hasActiveUVar(a.ity))) {
    let acc = alts[0].ity;
    for (let i = 1; i < alts.length; i++) {
      unify(st, acc, alts[i].ity, alts[i].loc);
      acc = deref(acc);
    }
    return acc;
  }

  if (policy.allowRawUnion) {
    let acc = deref(alts[0].ity);
    for (let i = 1; i < alts.length; i++) {
      acc = ityUnion(acc, deref(alts[i].ity));
    }
    return acc;
  }

  const closedAlts = alts.map((a) => zonkTy(deref(a.ity), allStacks));
  const uClosed = closedAlts.reduce((acc, cur) => tyUnion(acc, cur));

  if (policy.expectedTy !== undefined && !hasActiveUVar(policy.expectedTy) && !ityContainsRefine(policy.expectedTy)) {
    const ce = zonkTy(deref(policy.expectedTy), allStacks);
    if (isSubtype(uClosed, ce)) {
      return deref(policy.expectedTy);
    }
  }

  const inScopeAliases = collectInScopeUnionAliasesFromTypes(st, policy.scope?.types);
  for (const cand of inScopeAliases) {
    if (isSubtype(uClosed, cand.closedTy) && isSubtype(cand.closedTy, uClosed)) {
      return cand.ity;
    }
  }

  const firstClosed = closedAlts[0].tag === 'sing-str' ? tyStr : closedAlts[0];
  throw new StaticTypeError(
    formatTypeMismatchMsg(st, firstClosed, closedAlts[1], policy.scope),
    alts[1].loc ?? fallbackLoc
  );
}

export function joinInferTypes(st: InferContext, a: ITy, b: ITy, loc: Loc): ITy {
  return joinTypeListWithPolicy(
    st,
    [
      { ty: a, loc },
      { ty: b, loc },
    ],
    { allowRawUnion: true, joinDisjointRecords: false },
    loc
  );
}

export function joinSurfaceBranchList(
  st: InferContext,
  items: readonly { readonly ty: ITy; readonly loc: Loc }[],
  scope: ScopeEnv,
  expectedTy: ITy | undefined,
  fallbackLoc: Loc
): ITy {
  return joinTypeListWithPolicy(
    st,
    items,
    { allowRawUnion: false, joinDisjointRecords: true, scope, expectedTy },
    fallbackLoc
  );
}

export function collectOverloadProtectedIds(st: InferContext): Set<number> {
  const out = new Set<number>();
  const tmp: UVarNode[] = [];
  for (const dd of st.deferredDotNodes) {
    const d = deref(dd.objTy);
    if (d.tag === 'uvar' && d.generalizedParamId === undefined) {
      out.add(d.id);
    } else {
      collectActiveUVars(d, tmp, out);
    }
    const dr = deref(dd.resTy);
    if (dr.tag === 'uvar' && dr.generalizedParamId === undefined) {
      out.add(dr.id);
    } else {
      collectActiveUVars(dr, tmp, out);
    }
  }
  for (const de of st.deferredExtendNodes) {
    const d = deref(de.baseTy);
    if (d.tag === 'uvar' && d.generalizedParamId === undefined) {
      out.add(d.id);
    } else {
      collectActiveUVars(d, tmp, out);
    }
    const dr = deref(de.resTy);
    if (dr.tag === 'uvar' && dr.generalizedParamId === undefined) {
      out.add(dr.id);
    } else {
      collectActiveUVars(dr, tmp, out);
    }
    for (const u of de.updates) {
      collectActiveUVars(u.ty, tmp, out);
    }
  }
  for (const dpd of st.deferredPolyDotNodes) {
    if (dpd.resolvedIr !== undefined) continue;
    const d = deref(dpd.objTy);
    if (d.tag === 'uvar' && d.generalizedParamId === undefined) {
      out.add(d.id);
    } else {
      collectActiveUVars(d, tmp, out);
    }
    const dr = deref(dpd.resTy);
    if (dr.tag === 'uvar' && dr.generalizedParamId === undefined) {
      out.add(dr.id);
    } else {
      collectActiveUVars(dr, tmp, out);
    }
    if (dpd.callArgs) {
      for (const ca of dpd.callArgs) {
        collectActiveUVars(ca.ty, tmp, out);
      }
    }
  }
  for (const buv of st.pendingBlankAdtUVars) {
    const d = deref(buv);
    if (d.tag === 'uvar' && d.generalizedParamId === undefined) {
      out.add(d.id);
    } else {
      collectActiveUVars(d, tmp, out);
    }
  }
  return out;
}

export function defaultDirectionalAndGeneralize(st: InferContext, 
  targetTys: readonly ITy[],
  outerLevel: number,
  outerCtx: readonly LocalEntry[],
  allowGeneralize: boolean
): IPolyBinder[] {
  const protectedTyIds = collectOverloadProtectedIds(st);
  const envBuckets: ActiveVarBuckets = {
    ty: [],
    key: [],
    row: [],
    seenTy: protectedTyIds,
    seenKey: new Set(),
    seenRow: new Set(),
  };
  for (const c of outerCtx) {
    collectActiveVarsAll(c.scheme.bodyTy, envBuckets);
  }
  const cov = new Set<number>();
  const contra = new Set<number>();
  for (const t of targetTys) {
    collectUVarVariance(t, 1, cov, contra);
  }
  for (const id of contra) {
    if (!cov.has(id) && !protectedTyIds.has(id)) {
      const uv = st.allUVars[id];
      if (uv.link === undefined && uv.generalizedParamId === undefined && uv.level > outerLevel && uv.upperBounds.length === 0) {
        uv.link = ityTop;
      }
    }
  }
  for (const id of cov) {
    if (!contra.has(id) && !protectedTyIds.has(id)) {
      const uv = st.allUVars[id];
      if (uv.link === undefined && uv.generalizedParamId === undefined && uv.level > outerLevel && uv.upperBounds.length === 0) {
        uv.link = ityBot;
      }
    }
  }
  if (!allowGeneralize) return [];

  const foundBuckets: ActiveVarBuckets = {
    ty: [],
    key: [],
    row: [],
    seenTy: new Set(),
    seenKey: new Set(),
    seenRow: new Set(),
  };
  for (const t of targetTys) {
    collectActiveVarsAll(t, foundBuckets);
  }

  const genBinders: IPolyBinder[] = [];
  for (const uv of foundBuckets.ty) {
    if (
      uv.link === undefined &&
      uv.generalizedParamId === undefined &&
      uv.level > outerLevel &&
      !protectedTyIds.has(uv.id) &&
      uv.upperBounds.length === 0
    ) {
      const pid = freshSkolemId(st);
      uv.generalizedParamId = pid;
      genBinders.push({ kind: 'ty', id: pid });
    }
  }
  for (const kv of foundBuckets.key) {
    if (
      kv.link === undefined &&
      kv.generalizedParamId === undefined &&
      kv.level > outerLevel &&
      !envBuckets.seenKey.has(kv.id)
    ) {
      const pid = freshSkolemId(st);
      kv.generalizedParamId = pid;
      genBinders.push({ kind: 'key', id: pid, avoid: [...kv.avoid] });
    }
  }
  for (const rv of foundBuckets.row) {
    if (
      rv.linkSchema === undefined &&
      rv.generalizedParamId === undefined &&
      rv.level > outerLevel &&
      !envBuckets.seenRow.has(rv.id)
    ) {
      const pid = freshSkolemId(st);
      rv.generalizedParamId = pid;
      genBinders.push({ kind: 'row', id: pid, avoid: [...rv.avoid] });
    }
  }

  return finalizeBindersAvoids(st, genBinders);
}

export function collectUnionArrowLeaves(
  t: Ty,
  arity: number
): { params: readonly Ty[]; ret: Ty }[] | null {
  if (t.tag === 'bot') return [];
  if (t.tag === 'arrow') {
    return t.params.length === arity ? [{ params: t.params, ret: t.ret }] : null;
  }
  if (t.tag === 'union') {
    const l = collectUnionArrowLeaves(t.left, arity);
    if (!l) return null;
    const r = collectUnionArrowLeaves(t.right, arity);
    if (!r) return null;
    return [...l, ...r];
  }
  return null;
}

export function collectUnionRecordField(st: InferContext, 
  t: ITy,
  fieldName: string,
  loc: Loc
): ITy | undefined {
  const d = unfoldRefineAll(t);
  if (d.tag === 'record') {
    const f = d.fields.find((x) => x.name === fieldName);
    if (!f) return undefined;
    const df = deref(f.ty);
    if (df.tag === 'meth') return df.fnTy;
    return df;
  }
  if (d.tag === 'open_rec') {
    const ns = normalizeISchema(d.schema);
    const hit = ns.entries.find((e) => derefKey(e.key).tag === 'klit' && (derefKey(e.key) as Extract<IColKey, { tag: 'klit' }>).name === fieldName);
    if (!hit) return undefined;
    const df = deref(hit.ty);
    if (df.tag === 'meth') return df.fnTy;
    return df;
  }
  if (d.tag === 'union') {
    const l = collectUnionRecordField(st, d.left, fieldName, loc);
    if (!l) return undefined;
    const r = collectUnionRecordField(st, d.right, fieldName, loc);
    if (!r) return undefined;
    return joinInferTypes(st, l, r, loc);
  }
  return undefined;
}

export function unwrapMuExpr(
  objIr: IExpr,
  objTy: ITy,
  loc: Loc
): { ir: IExpr; ty: ITy } {
  const d = deref(objTy);
  if (d.tag === 'imu_obj') {
    const unfolded = unfoldImuObjITy(d);
    return {
      ir: { tag: 'iunfold', muTy: d, unfoldedTy: unfolded, expr: objIr, loc },
      ty: unfolded,
    };
  }
  if (d.tag === 'mu_db') {
    const unfolded = substITyDb0(d, d.body, 0);
    return {
      ir: { tag: 'iunfold', muTy: d, unfoldedTy: unfolded, expr: objIr, loc },
      ty: unfolded,
    };
  }
  return { ir: objIr, ty: d };
}

function emptyDeferredScope(): ScopeEnv {
  return { values: new Map(), types: new Map(), typeParams: new Map(), modules: new Map() };
}

export function resolveOneDeferredPolyDot(st: InferContext, 
  dpd: Extract<IExpr, { tag: 'ideferred_poly_dot' }>,
  requireResolved: boolean
): boolean {
  if (dpd.resolvedIr !== undefined) return true;
  const rawObjTy = deref(dpd.objTy);
  if (rawObjTy.tag === 'uvar' && rawObjTy.generalizedParamId === undefined) {
    if (requireResolved) {
      if (dpd.ambiguity !== undefined) throw new StaticTypeError(dpd.ambiguity, dpd.loc);
      throw new StaticTypeError(`Field '${dpd.field}' is not polymorphic`, dpd.loc);
    }
    return false;
  }
  const { ir: objIr, ty: unwObjTy } = unwrapMuExpr(dpd.expr, rawObjTy, dpd.loc);
  const dObj = unfoldRefineAll(unwObjTy);
  let projIr: IExpr;
  let curTy: ITy;
  if (dObj.tag === 'record') {
    const rf = dObj.fields.find((x) => x.name === dpd.field);
    if (!rf) {
      throw new StaticTypeError(`Object has no field or method '${dpd.field}'`, dpd.loc);
    }
    const drf = deref(rf.ty);
    const isMeth = drf.tag === 'meth';
    if (isMeth) {
      constrainSub(st, dObj, drf.selfTy, dpd.loc);
    }
    const baseResTy = isMeth ? drf.fnTy : drf;
    const baseProjIr: IExpr = {
      tag: 'iget_field',
      expr: objIr,
      recTy: dObj,
      field: dpd.field,
      resTy: baseResTy,
      eraseMeth: isMeth,
      loc: dpd.loc,
    };
    const inst = instantiateFieldForallIfNeeded(st, 
      baseProjIr,
      baseResTy,
      dpd.field,
      dpd.explicitTyArgs,
      dpd.level,
      dpd.loc
    );
    projIr = inst.ir;
    curTy = inst.ty;
  } else if (dObj.tag === 'open_rec') {
    const ns = normalizeISchema(dObj.schema);
    const fEntry = lookupISchemaEntry(ns, iklit(dpd.field));
    if (!fEntry) {
      throw new StaticTypeError(`Object has no field or method '${dpd.field}'`, dpd.loc);
    }
    const drf = deref(fEntry.ty);
    const isMeth = drf.tag === 'meth';
    const baseResTy = isMeth ? drf.fnTy : drf;
    const baseProjIr: IExpr = {
      tag: 'iget_field',
      expr: objIr,
      recTy: dObj,
      field: dpd.field,
      resTy: baseResTy,
      eraseMeth: isMeth,
      loc: dpd.loc,
    };
    const inst = instantiateFieldForallIfNeeded(st, 
      baseProjIr,
      baseResTy,
      dpd.field,
      dpd.explicitTyArgs,
      dpd.level,
      dpd.loc
    );
    projIr = inst.ir;
    curTy = inst.ty;
  } else if (dObj.tag === 'data') {
    const meta = st.adts[dObj.adtId];
    const mInfo = meta.methods.get(dpd.field);
    if (!mInfo) {
      if (dpd.ambiguity !== undefined) throw new StaticTypeError(dpd.ambiguity, dpd.loc);
      throw new StaticTypeError(`Data type '${meta.name}' has no method '${dpd.field}'`, dpd.loc);
    }
    const emptyScopeEnv: ScopeEnv = {
      values: new Map(),
      types: new Map(),
      typeParams: new Map(),
      modules: new Map(),
    };
    const adtProj = inferAdtMethodProjection(st, 
      objIr,
      dObj.adtId,
      dObj.args,
      mInfo,
      dpd.explicitTyArgs,
      undefined,
      [],
      emptyScopeEnv,
      dpd.level,
      dpd.loc
    );
    projIr = adtProj.iexpr;
    curTy = adtProj.ty;
  } else if (dObj.tag === 'table' && dpd.ambiguity !== undefined && dpd.callArgs !== undefined && dpd.callArgs.length === 0) {
    const tblRes = inferTableMethodAccess(st, dpd.loc, objIr, dObj, dpd.field, [], [], emptyDeferredScope(), dpd.level);
    const dRes = deref(dpd.resTy);
    if (dRes.tag === 'uvar' && dRes.generalizedParamId === undefined && dRes.upperBounds.length === 0) {
      unify(st, dRes, tblRes.ty, dpd.loc);
    } else {
      constrainSub(st, tblRes.ty, dpd.resTy, dpd.loc);
    }
    dpd.resolvedIr = { tag: 'iascribe', expr: tblRes.iexpr, targetTy: dpd.resTy, loc: dpd.loc };
    return true;
  } else {
    if (dpd.ambiguity !== undefined) throw new StaticTypeError(dpd.ambiguity, dpd.loc);
    throw new StaticTypeError(`Cannot access polymorphic member '${dpd.field}' on non-object value`, dpd.loc);
  }

  if (dpd.callArgs !== undefined) {
    const dFn = deref(curTy);
    if (dFn.tag !== 'arrow') {
      throw new StaticTypeError(`Member '${dpd.field}' is not a function`, dpd.loc);
    }
    if (dFn.params.length !== dpd.callArgs.length) {
      throw new StaticTypeError(
        `Method '${dpd.field}' expects ${dFn.params.length} argument(s), got ${dpd.callArgs.length}`,
        dpd.loc
      );
    }
    const coercedArgs: IExpr[] = [];
    for (let i = 0; i < dpd.callArgs.length; i++) {
      constrainSub(st, dpd.callArgs[i].ty, dFn.params[i], dpd.callArgs[i].loc);
      coercedArgs.push({
        tag: 'iascribe',
        expr: dpd.callArgs[i].ir,
        targetTy: dFn.params[i],
        loc: dpd.callArgs[i].loc,
      });
    }
    const dRes = deref(dpd.resTy);
    if (dRes.tag === 'uvar' && dRes.generalizedParamId === undefined && dRes.upperBounds.length === 0) {
      unify(st, dRes, dFn.ret, dpd.loc);
    } else {
      constrainSub(st, dFn.ret, dpd.resTy, dpd.loc);
    }
    dpd.resolvedIr = {
      tag: 'iascribe',
      expr: {
        tag: 'iapp',
        fn: projIr,
        fnParamTys: dFn.params,
        fnRetTy: dFn.ret,
        args: coercedArgs,
        loc: dpd.loc,
      },
      targetTy: dpd.resTy,
      loc: dpd.loc,
    };
  } else {
    const dRes = deref(dpd.resTy);
    if (dRes.tag === 'uvar' && dRes.generalizedParamId === undefined && dRes.upperBounds.length === 0) {
      unify(st, dRes, curTy, dpd.loc);
    } else {
      constrainSub(st, curTy, dpd.resTy, dpd.loc);
    }
    dpd.resolvedIr = {
      tag: 'iascribe',
      expr: projIr,
      targetTy: dpd.resTy,
      loc: dpd.loc,
    };
  }
  return true;
}

export function flushDeferredPolyDots(st: InferContext, requireResolved: boolean): void {
  let progress = true;
  while (progress) {
    progress = false;
    for (const dpd of st.deferredPolyDotNodes) {
      if (dpd.resolvedIr === undefined && resolveOneDeferredPolyDot(st, dpd, false)) {
        progress = true;
      }
    }
  }
  if (requireResolved) {
    for (const dpd of st.deferredPolyDotNodes) {
      if (dpd.resolvedIr === undefined) {
        resolveOneDeferredPolyDot(st, dpd, true);
      }
    }
  }
}

export function resolveModuleDeferredDotsAndBlankAdts(st: InferContext, 
  dotStart: number,
  blankFinalizerStart: number,
  extStart: number = 0
): void {
  flushDeferredPolyDots(st, false);
  for (let i = dotStart; i < st.deferredDotNodes.length; i++) {
    const dd = st.deferredDotNodes[i];
    const dObj = deref(dd.objTy);
    if (dObj.tag === 'uvar' && dObj.generalizedParamId === undefined && dObj.deferredDotFields !== undefined) {
      const recEntries: ISchemaEntry[] = Array.from(dObj.deferredDotFields.entries()).map(([name, info]) => ({
        key: iklit(name),
        ty: info.ty,
      }));
      dObj.deferredDotFields = undefined;
      const rTail = freshRUVar(
        st,
        dObj.level,
        recEntries.map((e) => e.key)
      );
      unify(st, dObj, ityOpenRec({ entries: recEntries, tail: rTail, ordered: false }), dd.loc);
    }
  }
  for (let i = extStart; i < st.deferredExtendNodes.length; i++) {
    const de = st.deferredExtendNodes[i];
    const dObj = deref(de.baseTy);
    if (dObj.tag === 'uvar' && dObj.generalizedParamId === undefined) {
      const neededNames = new Set<string>();
      if (dObj.deferredExtends) {
        for (const ext of dObj.deferredExtends) {
          for (const u of ext.updates) neededNames.add(u.name);
        }
      } else {
        for (const u of de.updates) neededNames.add(u.name);
      }
      const entries: ISchemaEntry[] = Array.from(neededNames).map((nm) => ({
        key: iklit(nm),
        ty: freshUVar(st, dObj.level),
      }));
      const rTail = freshRUVar(
        st,
        dObj.level,
        entries.map((e) => e.key)
      );
      unify(st, dObj, ityOpenRec({ entries, tail: rTail, ordered: false }), de.loc);
    }
  }
  while (st.pendingBlankAdtFinalizers.length > blankFinalizerStart) {
    const fn = st.pendingBlankAdtFinalizers.pop()!;
    fn();
  }
}

export function closeModuleInternalUVars(st: InferContext, 
  uvStart: number,
  kuvStart: number,
  ruvStart: number,
  modBodyTy: ITy
): void {
  const modCov = new Set<number>();
  const modContra = new Set<number>();
  for (let sIdx = 0; sIdx < st.pendingDefs.length; sIdx++) {
    const d = st.pendingDefs[sIdx];
    if (d.slotKind !== 'imported') {
      collectUVarVariance(d.scheme.bodyTy, 1, modCov, modContra);
    }
  }
  collectUVarVariance(modBodyTy, 1, modCov, modContra);

  for (let i = uvStart; i < st.allUVars.length; i++) {
    const uv = st.allUVars[i];
    if (uv.link === undefined && uv.generalizedParamId === undefined && uv.upperBounds.length > 0) {
      let chosen = uv.upperBounds[0];
      for (let k = 1; k < uv.upperBounds.length; k++) {
        constrainSub(st, chosen, uv.upperBounds[k], dummyLoc);
      }
      const dc = deref(chosen);
      if (dc.tag !== 'uvar') {
        uv.link = dc;
      }
    }
  }
  for (let i = uvStart; i < st.allUVars.length; i++) {
    const uv = st.allUVars[i];
    if (uv.link === undefined && uv.generalizedParamId === undefined) {
      const inCov = modCov.has(uv.id);
      const inContra = modContra.has(uv.id);
      if (inContra && !inCov) uv.link = ityTop;
      else if (inCov && !inContra) uv.link = ityBot;
      else uv.link = ityTop;
    }
  }
  for (let i = kuvStart; i < st.allKUVars.length; i++) {
    const kv = st.allKUVars[i];
    if (kv.link === undefined && kv.generalizedParamId === undefined) {
      kv.link = iklit(pickDefaultKeyName(kv.id, kv.avoid));
    }
  }
  for (let i = ruvStart; i < st.allRUVars.length; i++) {
    const rv = st.allRUVars[i];
    if (rv.linkSchema === undefined && rv.generalizedParamId === undefined) {
      rv.linkSchema = {
        entries: [],
        tail: rv.defaultToSlushTop && !rv.requiresNonSlush ? { tag: 'slush', ty: ityTop } : { tag: 'closed' },
        ordered: false,
      };
    }
  }
}
