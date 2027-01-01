import * as A from '../ast';
import { Loc } from '../srcloc';
import { StaticCompileError, StaticTypeError } from './errors';
import {
  InferContext,
  freshKUVar,
  freshRUVar,
  freshUVar,
  getLoadedTroveWithDep,
  lookupLocal,
  makeAdtITy,
  withDiagContext,
} from './infer-context';
import { inferCallArgsWithDeferredLams, inferExpr, isTroveExportedCtor } from './infer-expr';
import { compileTroveModule } from './infer-modules';
import {
  ROW_BUILTIN_METHODS,
  TABLE_BUILTIN_METHODS,
  nextFreshCurryId,
  unwrapParens,
} from './infer-prepass';
import {
  AdtMethodInfo,
  GlobalValRef,
  IColKey,
  IDataArg,
  IExpr,
  IPolyArg,
  IRecordField,
  IRecordFieldExpr,
  ISchema,
  ISchemaEntry,
  ITy,
  LocalEntry,
  ModuleExports,
  ScopeEnv,
  SkolemSubstMaps,
  deref,
  derefKey,
  hasActiveUVar,
  iColKeySame,
  iklit,
  ityArrow,
  ityBool,
  ityBot,
  ityNum,
  ityOpenRec,
  ityRawArray,
  ityRecord,
  ityRef,
  ityRow,
  itySingStr,
  ityStr,
  ityTable,
  ityTop,
  ityTuple,
  mkStrLitAsStr,
  normalizeISchema,
  shiftIExprBvars,
  substIKeyDb0,
  substIRowDb0,
  substITyDb0,
  substSkolemsAll,
  substSkolemsColKey,
  substSkolemsITy,
  wrapPolyBindersITy,
} from './infer-types';
import {
  applyIPolyApps,
  constrainSub,
  explicitITyToPolyArg,
  formatAvailableColsSuffix,
  formatIColKey,
  instantiateScheme,
  joinInferTypes,
  requireKeyApart,
  requireKeyApartFromSchema,
  unify,
  unwrapMuExpr,
} from './infer-unify';
import {
  colKeyLit,
  tyBool,
  tyNum,
  tySingStr,
  tyStr,
  tyTop,
} from './ir';

export function inferGlobalRefExpr(st: InferContext, 
  ref: GlobalValRef,
  level: number,
  loc: Loc,
  explicitTyArgs?: readonly ITy[]
): { iexpr: IExpr; ty: ITy } {
  if (ref.kind === 'internal-prim') {
    if (explicitTyArgs && explicitTyArgs.length > 0) {
      throw new StaticTypeError(
        `Internal primitive '${ref.primName}' cannot be type-instantiated or used as a first-class value`,
        loc
      );
    }
    throw new StaticTypeError(
      `Internal primitive '${ref.primName}' cannot be used as a first-class value`,
      loc
    );
  }
  if (ref.kind === 'val') {
    if (ref.scheme && ref.scheme.binders.length > 0) {
      const base: IExpr = {
        tag: 'igvar',
        idx: ref.defIdx,
        ty: ref.ty,
        capturedArity: ref.scheme.binders.length,
        loc,
      };
      const { ty, polyArgs } = instantiateScheme(st, ref.scheme, level, explicitTyArgs, loc);
      return {
        iexpr: applyIPolyApps(base, polyArgs, ty, loc),
        ty,
      };
    }
    if (explicitTyArgs && explicitTyArgs.length > 0) {
      const base: IExpr = { tag: 'igvar', idx: ref.defIdx, ty: ref.ty, capturedArity: 0, loc };
      const inst = instantiateFieldForallIfNeeded(st, base, ref.ty, '<val>', explicitTyArgs, level, loc);
      return { iexpr: inst.ir, ty: inst.ty };
    }
    return {
      iexpr: { tag: 'igvar', idx: ref.defIdx, ty: ref.ty, capturedArity: 0, loc },
      ty: ref.ty,
    };
  }
  if (ref.kind === 'topref') {
    const refIr: IExpr = { tag: 'igvar', idx: ref.defIdx, ty: ityRef(ref.elemTy), capturedArity: 0, loc };
    const derefIr: IExpr = { tag: 'ideref', ref: refIr, elemTy: ref.elemTy, loc };
    if (explicitTyArgs && explicitTyArgs.length > 0) {
      const inst = instantiateFieldForallIfNeeded(st, derefIr, ref.elemTy, '<ref>', explicitTyArgs, level, loc);
      return { iexpr: inst.ir, ty: inst.ty };
    }
    return { iexpr: derefIr, ty: ref.elemTy };
  }
  const fullTy = wrapPolyBindersITy(ref.scheme.binders, ref.scheme.bodyTy);
  const base: IExpr = { tag: 'igvar', idx: ref.defIdx, ty: fullTy, capturedArity: ref.scheme.binders.length, loc };
  const { ty, polyArgs } = instantiateScheme(st, ref.scheme, level, explicitTyArgs, loc);
  return {
    iexpr: applyIPolyApps(base, polyArgs, ty, loc),
    ty,
  };
}

export function inferModuleRecordExpr(st: InferContext, mod: ModuleExports, level: number, loc: Loc): { iexpr: IExpr; ty: ITy } {
  const fields: IRecordFieldExpr[] = [];
  const fieldTys: IRecordField[] = [];
  for (const [k, ref] of mod.values) {
    const { iexpr, ty } = inferGlobalRefExpr(st, ref, level, loc);
    fields.push({ name: k, expr: iexpr });
    fieldTys.push({ name: k, ty });
  }
  return {
    iexpr: { tag: 'irecord', fields, fieldTys, loc },
    ty: ityRecord(fieldTys),
  };
}

export function inferAdtMethodProjection(st: InferContext, 
  objIr: IExpr,
  adtId: number,
  adtArgs: readonly IDataArg[],
  mInfo: AdtMethodInfo,
  explicitMethodTyArgs: readonly ITy[] | undefined,
  callArgs: readonly A.Expr[] | undefined,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number,
  loc: Loc,
  expectedRet?: ITy
): { iexpr: IExpr; ty: ITy } {
  if (explicitMethodTyArgs && explicitMethodTyArgs.length !== mInfo.methodBinders.length) {
    throw new StaticCompileError(
      'bad-type-annotation',
      `Method '${mInfo.name}' expects ${mInfo.methodBinders.length} type argument(s), got ${explicitMethodTyArgs.length}`,
      loc
    );
  }
  const tyMap = new Map<number, ITy>();
  const keyMap = new Map<number, IColKey>();
  const rowMap = new Map<number, ISchema>();
  const maps: SkolemSubstMaps = { ty: tyMap, key: keyMap, row: rowMap };
  const allPolyArgs: IPolyArg[] = [];

  const skolemOccursInNonSelfParams = (pid: number): boolean => {
    const visit = (t: ITy): boolean => {
      const d = deref(t);
      if (d.tag === 'skolem') return d.id === pid;
      if (d.tag === 'arrow') return d.params.some(visit) || visit(d.ret);
      if (d.tag === 'meth') return visit(d.selfTy) || visit(d.fnTy);
      if (d.tag === 'data') return d.args.some((a) => visit(a.ty));
      if (d.tag === 'tuple') return d.elems.some(visit);
      if (d.tag === 'record') return d.fields.some((f) => visit(f.ty));
      if (d.tag === 'ref' || d.tag === 'raw_array') return visit(d.ty);
      if (d.tag === 'union') return visit(d.left) || visit(d.right);
      if (d.tag === 'forall_skolem' || d.tag === 'forall_db' || d.tag === 'forall_key_skolem' || d.tag === 'forall_key_db' || d.tag === 'forall_row_skolem' || d.tag === 'forall_row_db' || d.tag === 'mu_db') return visit(d.body);
      if (d.tag === 'open_rec' || d.tag === 'table' || d.tag === 'row') {
        return d.schema.entries.some((e) => visit(e.ty)) || (d.schema.tail.tag === 'slush' && visit(d.schema.tail.ty));
      }
      return false;
    };
    return mInfo.paramTys.slice(1).some(visit);
  };

  let widenedReceiver = false;
  for (let i = 0; i < mInfo.adtParamIds.length; i++) {
    const pid = mInfo.adtParamIds[i];
    if (callArgs !== undefined && adtArgs[i].variance === 'cov' && skolemOccursInNonSelfParams(pid)) {
      const uv = freshUVar(st, level);
      constrainSub(st, adtArgs[i].ty, uv, loc);
      tyMap.set(pid, uv);
      allPolyArgs.push({ kind: 'ty', ty: uv });
      widenedReceiver = true;
    } else {
      tyMap.set(pid, adtArgs[i].ty);
      allPolyArgs.push({ kind: 'ty', ty: adtArgs[i].ty });
    }
  }
  for (let i = 0; i < mInfo.methodBinders.length; i++) {
    const mb = mInfo.methodBinders[i];
    if (explicitMethodTyArgs) {
      const surfIdx =
        mb.surfaceIdx !== undefined && mb.surfaceIdx >= 0 && mb.surfaceIdx < explicitMethodTyArgs.length
          ? mb.surfaceIdx
          : i;
      const pa = explicitITyToPolyArg(st, mb, explicitMethodTyArgs[surfIdx], maps, loc);
      allPolyArgs.push(pa);
      if (pa.kind === 'ty') tyMap.set(mb.id, pa.ty);
      else if (pa.kind === 'key') keyMap.set(mb.id, pa.key);
      else rowMap.set(mb.id, pa.schema);
    } else if (mb.kind === 'ty') {
      const uv = freshUVar(st, level);
      tyMap.set(mb.id, uv);
      allPolyArgs.push({ kind: 'ty', ty: uv });
    } else if (mb.kind === 'key') {
      const instAvoid = mb.avoid.map((av) => substSkolemsColKey(maps, av));
      const kv = freshKUVar(st, level, instAvoid);
      keyMap.set(mb.id, kv);
      allPolyArgs.push({ kind: 'key', key: kv, avoid: instAvoid });
    } else {
      const instAvoid = mb.avoid.map((av) => substSkolemsColKey(maps, av));
      const rv = freshRUVar(st, level, instAvoid);
      const rSch: ISchema = { entries: [], tail: rv, ordered: false };
      rowMap.set(mb.id, rSch);
      allPolyArgs.push({ kind: 'row', schema: rSch, avoid: instAvoid });
    }
  }

  const instSelfAndParams = mInfo.paramTys.map((p) => substSkolemsAll(maps, p));
  const instRet = substSkolemsAll(maps, mInfo.retTy);
  const defScheme = st.pendingDefs[mInfo.defIdx].scheme;
  const gvarFullTy = wrapPolyBindersITy(defScheme.binders, defScheme.bodyTy);
  const fnAppTy = ityArrow(instSelfAndParams, instRet);
  const instFnIr = applyIPolyApps(
    { tag: 'igvar', idx: mInfo.defIdx, ty: gvarFullTy, capturedArity: defScheme.binders.length, loc },
    allPolyArgs,
    fnAppTy,
    loc
  );

  const instParamOnly = instSelfAndParams.slice(1);
  if (callArgs !== undefined) {
    if (callArgs.length !== instParamOnly.length) {
      throw new StaticTypeError(
        `Method '${mInfo.name}' expects ${instParamOnly.length} argument(s), got ${callArgs.length}`,
        loc
      );
    }
    if (expectedRet !== undefined && hasActiveUVar(instRet)) {
      constrainSub(st, instRet, expectedRet, loc);
    }
    const argIrs = inferCallArgsWithDeferredLams(st, callArgs, instParamOnly, ctx, scope, level, undefined, `${st.adts[adtId].name}.${mInfo.name}`);
    const recvArgIr: IExpr = widenedReceiver
      ? { tag: 'iascribe', expr: objIr, targetTy: instSelfAndParams[0], loc }
      : objIr;
    return {
      iexpr: {
        tag: 'iapp',
        fn: instFnIr,
        fnParamTys: instSelfAndParams,
        fnRetTy: instRet,
        args: [recvArgIr, ...argIrs],
        loc,
      },
      ty: instRet,
    };
  }

  const selfTy = instSelfAndParams[0];
  const m = instParamOnly.length;
  const callArgBvars: IExpr[] = [
    { tag: 'ibvar', idx: m, ty: selfTy, loc },
    ...instParamOnly.map((pt, idx) => ({ tag: 'ibvar', idx, ty: pt, loc } as IExpr)),
  ];
  const boundLam: IExpr = {
    tag: 'ilam',
    params: instParamOnly,
    retTy: instRet,
    body: {
      tag: 'iapp',
      fn: instFnIr,
      fnParamTys: instSelfAndParams,
      fnRetTy: instRet,
      args: callArgBvars,
      loc,
    },
    loc,
  };
  return {
    iexpr: {
      tag: 'ilet',
      ty: selfTy,
      val: objIr,
      body: boundLam,
      loc,
    },
    ty: ityArrow(instParamOnly, instRet),
  };
}

export function ensureListAdtId(st: InferContext, loc: Loc): number {
  const listsMod = compileTroveModule(st, 'lists', loc);
  return listsMod.adts.get('List')!;
}

export function ensureOptionAdtId(st: InferContext, loc: Loc): number {
  const optMod = compileTroveModule(st, 'option', loc);
  return optMod.adts.get('Option')!;
}

export function inferColKeyArg(st: InferContext, 
  argAst: A.Expr,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number,
  preferKeyVar: boolean = false
): { ir: IExpr; ty: ITy } {
  const unw = unwrapParens(argAst);
  if (A.isSStr(unw)) {
    return {
      ir: { tag: 'ilit', lit: { tag: 'str', val: unw.s }, ty: tySingStr(colKeyLit(unw.s)), loc: unw.l },
      ty: itySingStr(iklit(unw.s)),
    };
  }
  const isMutLocal =
    A.isSId(unw) &&
    !A.isSUnderscore(unw.id) &&
    lookupLocal(unw.id.toname(), ctx)?.refKind === 'var';
  const { iexpr, ty } = inferExpr(st, argAst, ctx, scope, level);
  const dt0 = deref(ty);
  if (
    preferKeyVar &&
    !isMutLocal &&
    dt0.tag === 'uvar' &&
    dt0.generalizedParamId === undefined &&
    dt0.deferredDotFields === undefined &&
    dt0.deferredExtends === undefined &&
    dt0.upperBounds.every((ub) => {
      const dub = deref(ub);
      return dub.tag === 'top' || dub.tag === 'str' || dub.tag === 'sing_str';
    })
  ) {
    const kv = freshKUVar(st, dt0.level);
    unify(st, dt0, itySingStr(kv), argAst.l);
    return { ir: iexpr, ty: deref(dt0) };
  }
  constrainSub(st, ty, ityStr, argAst.l);
  const dt = deref(ty);
  if (dt.tag === 'sing_str') {
    return { ir: iexpr, ty: dt };
  }
  return { ir: { tag: 'iascribe', expr: iexpr, targetTy: ityStr, loc: argAst.l }, ty: ityStr };
}

export function schemaJoinAllCols(st: InferContext, s0: ISchema, loc: Loc): ITy {
  const s = normalizeISchema(s0);
  if (s.tail.tag === 'rskolem' || s.tail.tag === 'rdb' || s.tail.tag === 'ruvar') {
    return ityTop;
  }
  let acc: ITy = s.tail.tag === 'slush' ? s.tail.ty : ityBot;
  for (const e of s.entries) {
    acc = joinInferTypes(st, acc, e.ty, loc);
  }
  return acc;
}

export function lookupISchemaEntry(s0: ISchema, key: IColKey): ISchemaEntry | undefined {
  const s = normalizeISchema(s0);
  const dk = derefKey(key);
  for (const e of s.entries) {
    if (iColKeySame(e.key, dk)) return e;
  }
  return undefined;
}

export function instantiateFieldForallIfNeeded(st: InferContext, 
  baseProjIr: IExpr,
  rawFieldTy: ITy,
  field: string,
  explicitTyArgs: readonly ITy[] | undefined,
  level: number,
  loc: Loc
): { ir: IExpr; ty: ITy } {
  const drf = deref(rawFieldTy);
  const isPoly =
    drf.tag === 'forall_skolem' ||
    drf.tag === 'forall_db' ||
    drf.tag === 'forall_key_skolem' ||
    drf.tag === 'forall_key_db' ||
    drf.tag === 'forall_row_skolem' ||
    drf.tag === 'forall_row_db';
  if (!isPoly) {
    if (explicitTyArgs && explicitTyArgs.length > 0) {
      throw new StaticTypeError(`Field '${field}' is not polymorphic`, loc);
    }
    return { ir: baseProjIr, ty: drf };
  }

  let projIr = baseProjIr;
  let curTy: ITy = drf;
  if (explicitTyArgs) {
    for (let argIdx = 0; argIdx < explicitTyArgs.length; argIdx++) {
      const dc = deref(curTy);
      const surfIdx =
        ('surfaceIdx' in dc &&
          dc.surfaceIdx !== undefined &&
          dc.surfaceIdx >= 0 &&
          dc.surfaceIdx < explicitTyArgs.length)
          ? dc.surfaceIdx
          : argIdx;
      const targ = explicitTyArgs[surfIdx];
      if (dc.tag === 'forall_skolem') {
        curTy = substSkolemsITy(new Map([[dc.paramId, targ]]), dc.body);
        projIr = { tag: 'ityapp', expr: projIr, argTy: targ, resTy: curTy, loc };
      } else if (dc.tag === 'forall_db') {
        curTy = substITyDb0(targ, dc.body, 0);
        projIr = { tag: 'ityapp', expr: projIr, argTy: targ, resTy: curTy, loc };
      } else if (dc.tag === 'forall_key_skolem') {
        const dt = deref(targ);
        if (dt.tag !== 'sing_str') {
          throw new StaticCompileError('bad-type-annotation', 'Expected singleton string key type argument', loc);
        }
        for (const av of dc.avoid) requireKeyApart(st, dt.key, av, loc);
        curTy = substSkolemsAll({ ty: new Map(), key: new Map([[dc.paramId, dt.key]]), row: new Map() }, dc.body);
        projIr = { tag: 'ikeyapp', expr: projIr, argKey: dt.key, avoid: dc.avoid, resTy: curTy, loc };
      } else if (dc.tag === 'forall_key_db') {
        const dt = deref(targ);
        if (dt.tag !== 'sing_str') {
          throw new StaticCompileError('bad-type-annotation', 'Expected singleton string key type argument', loc);
        }
        for (const av of dc.avoid) requireKeyApart(st, dt.key, av, loc);
        curTy = substIKeyDb0(dt.key, dc.body, 0);
        projIr = { tag: 'ikeyapp', expr: projIr, argKey: dt.key, avoid: dc.avoid, resTy: curTy, loc };
      } else if (dc.tag === 'forall_row_skolem') {
        const dt = deref(targ);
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
        for (const av of dc.avoid) requireKeyApartFromSchema(st, av, sch, loc);
        curTy = substSkolemsAll({ ty: new Map(), key: new Map(), row: new Map([[dc.paramId, sch]]) }, dc.body);
        projIr = { tag: 'irowapp', expr: projIr, argSchema: sch, avoid: dc.avoid, resTy: curTy, loc };
      } else if (dc.tag === 'forall_row_db') {
        const dt = deref(targ);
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
        for (const av of dc.avoid) requireKeyApartFromSchema(st, av, sch, loc);
        curTy = substIRowDb0(sch, dc.body, 0, 0, 0);
        projIr = { tag: 'irowapp', expr: projIr, argSchema: sch, avoid: dc.avoid, resTy: curTy, loc };
      } else {
        throw new StaticCompileError('bad-type-annotation', `Field '${field}' expects fewer type arguments`, loc);
      }
    }
    const dcAfter = deref(curTy);
    if (
      (dcAfter.tag === 'forall_skolem' ||
        dcAfter.tag === 'forall_key_skolem' ||
        dcAfter.tag === 'forall_row_skolem') &&
      dcAfter.surfaceIdx !== undefined
    ) {
      throw new StaticCompileError('bad-type-annotation', `Field '${field}' expects more type arguments`, loc);
    }
  } else {
    while (true) {
      const dc = deref(curTy);
      if (dc.tag === 'forall_skolem') {
        const uv = freshUVar(st, level);
        curTy = substSkolemsITy(new Map([[dc.paramId, uv]]), dc.body);
        projIr = { tag: 'ityapp', expr: projIr, argTy: uv, resTy: curTy, loc };
      } else if (dc.tag === 'forall_db') {
        const uv = freshUVar(st, level);
        curTy = substITyDb0(uv, dc.body, 0);
        projIr = { tag: 'ityapp', expr: projIr, argTy: uv, resTy: curTy, loc };
      } else if (dc.tag === 'forall_key_skolem') {
        const kv = freshKUVar(st, level, dc.avoid);
        curTy = substSkolemsAll({ ty: new Map(), key: new Map([[dc.paramId, kv]]), row: new Map() }, dc.body);
        projIr = { tag: 'ikeyapp', expr: projIr, argKey: kv, avoid: dc.avoid, resTy: curTy, loc };
      } else if (dc.tag === 'forall_key_db') {
        const kv = freshKUVar(st, level, dc.avoid);
        curTy = substIKeyDb0(kv, dc.body, 0);
        projIr = { tag: 'ikeyapp', expr: projIr, argKey: kv, avoid: dc.avoid, resTy: curTy, loc };
      } else if (dc.tag === 'forall_row_skolem') {
        const rv = freshRUVar(st, level, dc.avoid);
        const rSch: ISchema = { entries: [], tail: rv, ordered: false };
        curTy = substSkolemsAll({ ty: new Map(), key: new Map(), row: new Map([[dc.paramId, rSch]]) }, dc.body);
        projIr = { tag: 'irowapp', expr: projIr, argSchema: rSch, avoid: dc.avoid, resTy: curTy, loc };
      } else if (dc.tag === 'forall_row_db') {
        const rv = freshRUVar(st, level, dc.avoid);
        const rSch: ISchema = { entries: [], tail: rv, ordered: false };
        curTy = substIRowDb0(rSch, dc.body, 0, 0, 0);
        projIr = { tag: 'irowapp', expr: projIr, argSchema: rSch, avoid: dc.avoid, resTy: curTy, loc };
      } else {
        break;
      }
    }
  }
  return { ir: projIr, ty: curTy };
}

export function inferRowLookup(st: InferContext, 
  loc: Loc,
  rowIr: IExpr,
  rowTy: Extract<ITy, { tag: 'row' }>,
  keyAst: A.Expr,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number
): { iexpr: IExpr; ty: ITy } {
  if (A.isSTemplate(unwrapParens(keyAst))) {
    const { iexpr: keyIr } = inferExpr(st, keyAst, ctx, scope, level);
    return {
      iexpr: { tag: 'iseq', first: rowIr, second: keyIr, loc },
      ty: ityBot,
    };
  }
  const ns0 = normalizeISchema(rowTy.schema);
  const canPromoteKey = ns0.tail.tag === 'ruvar' && ns0.tail.generalizedParamId === undefined;
  const { ir: colIr, ty: colTy } = inferColKeyArg(st, keyAst, ctx, scope, level, canPromoteKey);
  let ns = normalizeISchema(rowTy.schema);
  if (colTy.tag === 'sing_str') {
    const hit = lookupISchemaEntry(ns, colTy.key);
    if (hit !== undefined) {
      return {
        iexpr: {
          tag: 'irow_get',
          row: rowIr,
          rowTy,
          col: colIr,
          colTy,
          resTy: hit.ty,
          loc,
        },
        ty: hit.ty,
      };
    }
    if (ns.tail.tag === 'ruvar' && ns.tail.generalizedParamId === undefined) {
      for (const av of ns.tail.avoid) requireKeyApart(st, colTy.key, av, loc);
      const fTy = freshUVar(st, ns.tail.level);
      const nextR = freshRUVar(st, ns.tail.level, [...ns.tail.avoid, colTy.key], ns.tail);
      ns.tail.linkSchema = {
        entries: [{ key: colTy.key, ty: fTy }],
        tail: nextR,
        ordered: false,
      };
      return {
        iexpr: {
          tag: 'irow_get',
          row: rowIr,
          rowTy,
          col: colIr,
          colTy,
          resTy: fTy,
          loc,
        },
        ty: fTy,
      };
    }
    if (ns.tail.tag === 'slush') {
      const apartTy = slushApartCellTy(ns, colTy);
      if (apartTy !== undefined) {
        return {
          iexpr: { tag: 'irow_get', row: rowIr, rowTy, col: colIr, colTy, resTy: apartTy, loc },
          ty: apartTy,
        };
      }
      const joinTy = schemaJoinAllCols(st, ns, loc);
      return {
        iexpr: {
          tag: 'irow_get',
          row: rowIr,
          rowTy,
          col: { tag: 'iascribe', expr: colIr, targetTy: ityStr, loc },
          colTy: ityStr,
          resTy: joinTy,
          slushJoinTy: joinTy,
          loc,
        },
        ty: joinTy,
      };
    }
    throw new StaticTypeError(
      `Row does not have column ${formatIColKey(colTy.key)}${formatAvailableColsSuffix(ns, colTy.key)}`,
      loc,
      'missing-column'
    );
  }

  if (ns.tail.tag === 'ruvar' && ns.tail.generalizedParamId === undefined && !ns.tail.requiresNonSlush) {
    ns.tail.linkSchema = { entries: [], tail: { tag: 'slush', ty: ityTop }, ordered: false };
    ns = normalizeISchema(rowTy.schema);
  }
  if (ns.tail.tag === 'slush') {
    const joinTy = schemaJoinAllCols(st, ns, loc);
    return {
      iexpr: {
        tag: 'irow_get',
        row: rowIr,
        rowTy,
        col: colIr,
        colTy: ityStr,
        resTy: joinTy,
        slushJoinTy: joinTy,
        loc,
      },
      ty: joinTy,
    };
  }

  throw new StaticTypeError(
    'Dynamic String column lookup on a closed Row requires Row<{ | ...T }> or r.get(col)',
    loc,
    'dynamic-column-on-closed-row'
  );
}

export function inferRowMethodAccess(st: InferContext, 
  loc: Loc,
  rowIr: IExpr,
  rowTy: Extract<ITy, { tag: 'row' }>,
  field: string,
  callArgs: readonly A.Expr[] | undefined,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number
): { iexpr: IExpr; ty: ITy } {
  if (callArgs === undefined) {
    const ar = ROW_BUILTIN_METHODS.get(field)?.arity;
    if (ar === undefined) {
      throw new StaticTypeError(`Row has no method '${field}'`, loc, 'unknown-method');
    }
    const pNames = Array.from({ length: ar }, (_, idx) => new A.SName(loc, `$rm_${idx}`));
    const pBinds = pNames.map((n) => new A.SBind(loc, false, n, new A.ABlank()));
    const pRefs = pNames.map((n) => new A.SId(loc, n));
    const recvNm = `$row_self_${nextFreshCurryId()}`;
    const recvEntry: LocalEntry = { name: recvNm, scheme: { binders: [], bodyTy: rowTy }, shadowedInFrame: false };
    const lamAst = new A.SLam(
      loc,
      '',
      [],
      pBinds,
      new A.ABlank(),
      '',
      new A.SApp(loc, new A.SDot(loc, new A.SId(loc, new A.SName(loc, recvNm)), field), pRefs),
      undefined,
      undefined,
      false
    );
    const { iexpr: lamIr, ty: lamTy } = inferExpr(st, lamAst, [recvEntry, ...ctx], scope, level);
    return {
      iexpr: { tag: 'ilet', ty: rowTy, val: rowIr, body: lamIr, loc },
      ty: lamTy,
    };
  }

  if (field === 'get-value') {
    if (callArgs.length !== 1) {
      throw new StaticTypeError(`Row.get-value expects 1 argument, got ${callArgs.length}`, loc);
    }
    return inferRowLookup(st, loc, rowIr, rowTy, callArgs[0], ctx, scope, level);
  }

  if (field === 'get') {
    if (callArgs.length !== 1) {
      throw new StaticTypeError(`Row.get expects 1 argument, got ${callArgs.length}`, loc);
    }
    const optAdtId = ensureOptionAdtId(st, loc);
    const { ir: colIr, ty: colTy } = inferColKeyArg(st, callArgs[0], ctx, scope, level);
    const ns = normalizeISchema(rowTy.schema);
    let elemJoin: ITy;
    let knownColTy: ITy | undefined = undefined;
    if (colTy.tag === 'sing_str') {
      const hit = lookupISchemaEntry(ns, colTy.key);
      if (hit !== undefined) {
        elemJoin = hit.ty;
        knownColTy = colTy;
      } else {
        elemJoin = schemaJoinAllCols(st, ns, loc);
      }
    } else {
      elemJoin = schemaJoinAllCols(st, ns, loc);
    }
    const optTy = makeAdtITy(st, optAdtId, [elemJoin]);
    return {
      iexpr: {
        tag: 'irow_get_opt',
        row: rowIr,
        rowTy,
        col: knownColTy !== undefined ? colIr : (colTy.tag === 'str' ? colIr : { tag: 'iascribe', expr: colIr, targetTy: ityStr, loc }),
        knownColTy,
        elemJoinTy: elemJoin,
        optAdtId,
        loc,
      },
      ty: optTy,
    };
  }

  if (field === 'get-column-names') {
    if (callArgs.length !== 0) {
      throw new StaticTypeError(`Row.get-column-names expects 0 arguments, got ${callArgs.length}`, loc);
    }
    const listAdtId = ensureListAdtId(st, loc);
    const resTy = makeAdtITy(st, listAdtId, [ityStr]);
    return {
      iexpr: {
        tag: 'itable_helper',
        op: { kind: 'row-col-names', row: rowIr, rowTy, listAdtId },
        resTy,
        loc,
      },
      ty: resTy,
    };
  }

  throw new StaticTypeError(`Row has no method '${field}'`, loc, 'unknown-method');
}

export function wrapAddColLengthCheck(st: InferContext, 
  t1Ir: IExpr,
  t1Ty: ITy,
  colIr: IExpr,
  colArgTy: ITy,
  lstIr: IExpr,
  valTy: ITy,
  listAdtId: number,
  t2Ty: ITy,
  resTy: ITy,
  slushJoinTy: ITy | undefined,
  loc: Loc,
  slushKeepEntries?: boolean
): IExpr {
  const valsAtDepth2: IExpr = {
    tag: 'itable_helper',
    op: {
      kind: 'one-col-from-list',
      col: { tag: 'ibvar', idx: 0, ty: colArgTy, loc },
      colArgTy,
      valTy,
      listAdtId,
      oneColTblTy: t2Ty,
      lst: shiftIExprBvars(st, lstIr, 2, 0),
    },
    resTy: t2Ty,
    loc,
  };
  const bT1: IExpr = { tag: 'ibvar', idx: 2, ty: t1Ty, loc };
  const bCol: IExpr = { tag: 'ibvar', idx: 1, ty: colArgTy, loc };
  const bT2: IExpr = { tag: 'ibvar', idx: 0, ty: t2Ty, loc };
  const hcatIr: IExpr = {
    tag: 'itable_hconcat',
    t1: bT1,
    t1Ty,
    t2: bT2,
    t2Ty,
    resTy,
    slushJoinTy,
    slushKeepEntries,
    loc,
  };
  const errMod = getLoadedTroveWithDep(st, 'error');
  const colMismatchRef = errMod?.values.get('col-length-mismatch');
  const raiseRtErrRef = errMod?.values.get('raise-runtime-error');
  const rtErrAdtId = errMod?.adts.get('RuntimeError');
  let innerBody: IExpr;
  if (colMismatchRef === undefined || raiseRtErrRef === undefined || rtErrAdtId === undefined) {
    innerBody = hcatIr;
  } else {
    const rtErrTy = makeAdtITy(st, rtErrAdtId, []);
    const bColStr: IExpr =
      colArgTy.tag === 'str' ? bCol : { tag: 'iascribe', expr: bCol, targetTy: ityStr, loc };
    const len1: IExpr = { tag: 'itable_len', tbl: bT1, tblTy: t1Ty, loc };
    const len2: IExpr = { tag: 'itable_len', tbl: bT2, tblTy: t2Ty, loc };
    const eqCond: IExpr = {
      tag: 'iprim',
      prim: 'num-equal',
      paramTys: [tyNum, tyNum],
      retTy: tyBool,
      args: [len1, len2],
      loc,
    };
    const ctorFn = inferGlobalRefExpr(st, colMismatchRef, 0, loc).iexpr;
    const raiseRtFn = inferGlobalRefExpr(st, raiseRtErrRef, 0, loc).iexpr;
    const errVal: IExpr = {
      tag: 'iapp',
      fn: shiftIExprBvars(st, ctorFn, 3, 0),
      fnParamTys: [ityStr, ityNum, ityNum, ityTop],
      fnRetTy: rtErrTy,
      args: [
        bColStr,
        len1,
        len2,
        { tag: 'iascribe', expr: { tag: 'ilit', lit: { tag: 'bool', val: false }, ty: tyBool, loc }, targetTy: ityTop, loc },
      ],
      loc,
    };
    const raiseCall: IExpr = {
      tag: 'iapp',
      fn: shiftIExprBvars(st, raiseRtFn, 3, 0),
      fnParamTys: [rtErrTy],
      fnRetTy: ityBot,
      args: [errVal],
      loc,
    };
    innerBody = {
      tag: 'iif',
      cond: eqCond,
      thenBranch: hcatIr,
      elseBranch: raiseCall,
      joinTy: resTy,
      loc,
    };
  }
  return {
    tag: 'ilet',
    ty: t1Ty,
    val: t1Ir,
    body: {
      tag: 'ilet',
      ty: colArgTy,
      val: shiftIExprBvars(st, colIr, 1, 0),
      body: {
        tag: 'ilet',
        ty: t2Ty,
        val: valsAtDepth2,
        body: innerBody,
        loc,
      },
      loc,
    },
    loc,
  };
}

export function slushApartCellTy(s0: ISchema, colTy: ITy): ITy | undefined {
  const s = normalizeISchema(s0);
  if (colTy.tag !== 'sing_str' || s.tail.tag !== 'slush') return undefined;
  const k = derefKey(colTy.key);
  if (k.tag !== 'klit') return undefined;
  for (const e of s.entries) {
    const ek = derefKey(e.key);
    if (ek.tag !== 'klit' || ek.name === k.name) return undefined;
  }
  return s.tail.ty;
}

export function resolveTableColLookupFromKey(
  st: InferContext,
  loc: Loc,
  tblSchema: ISchema,
  colIr: IExpr,
  colTy: ITy,
  methodName: string,
  allowSlushApart: boolean = false
): { colIr: IExpr; colTy: ITy; cellTy: ITy; isSlushFallback: boolean } {
  let ns = normalizeISchema(tblSchema);
  if (colTy.tag === 'sing_str') {
    const hit = lookupISchemaEntry(ns, colTy.key);
    if (hit !== undefined) {
      return { colIr, colTy, cellTy: hit.ty, isSlushFallback: false };
    }
    if (ns.tail.tag === 'ruvar' && ns.tail.generalizedParamId === undefined) {
      for (const av of ns.tail.avoid) requireKeyApart(st, colTy.key, av, loc);
      const fTy = freshUVar(st, ns.tail.level);
      const nextR = freshRUVar(st, ns.tail.level, [...ns.tail.avoid, colTy.key], ns.tail);
      ns.tail.linkSchema = {
        entries: [{ key: colTy.key, ty: fTy }],
        tail: nextR,
        ordered: false,
      };
      return { colIr, colTy, cellTy: fTy, isSlushFallback: false };
    }
    if (ns.tail.tag === 'slush') {
      const apartTy = allowSlushApart ? slushApartCellTy(ns, colTy) : undefined;
      if (apartTy !== undefined) {
        return { colIr, colTy, cellTy: apartTy, isSlushFallback: false };
      }
      const joinTy = schemaJoinAllCols(st, ns, loc);
      return {
        colIr: { tag: 'iascribe', expr: colIr, targetTy: ityStr, loc },
        colTy: ityStr,
        cellTy: joinTy,
        isSlushFallback: true,
      };
    }
    throw new StaticTypeError(
      `${methodName}: Table does not have column ${formatIColKey(colTy.key)}${formatAvailableColsSuffix(ns, colTy.key)}`,
      loc,
      'missing-column'
    );
  }

  if (ns.tail.tag === 'ruvar' && ns.tail.generalizedParamId === undefined && !ns.tail.requiresNonSlush) {
    ns.tail.linkSchema = { entries: [], tail: { tag: 'slush', ty: ityTop }, ordered: false };
    ns = normalizeISchema(tblSchema);
  }
  if (ns.tail.tag === 'slush') {
    const joinTy = schemaJoinAllCols(st, ns, loc);
    return { colIr, colTy: ityStr, cellTy: joinTy, isSlushFallback: true };
  }

  throw new StaticTypeError(
    `${methodName}: Dynamic String column name requires Table<{ | ...T }>`,
    loc,
    'dynamic-column-on-closed-table'
  );
}

export function inferTableColLookupSpec(st: InferContext, 
  loc: Loc,
  tblSchema: ISchema,
  colAst: A.Expr,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number,
  methodName: string,
  allowSlushApart: boolean = false
): { colIr: IExpr; colTy: ITy; cellTy: ITy; isSlushFallback: boolean } {
  const ns0 = normalizeISchema(tblSchema);
  const canPromoteKey = ns0.tail.tag === 'ruvar' && ns0.tail.generalizedParamId === undefined;
  const { ir: colIr, ty: colTy } = inferColKeyArg(st, colAst, ctx, scope, level, canPromoteKey);
  return resolveTableColLookupFromKey(st, loc, tblSchema, colIr, colTy, methodName, allowSlushApart);
}

export function buildOrderSortComparatorLam(st: InferContext, 
  loc: Loc,
  tblSlotIdx: number,
  tblTy: Extract<ITy, { tag: 'table' }>,
  specs: readonly { colIr: IExpr; colTy: ITy; cellTy: ITy; isSlush: boolean; ascIr: IExpr }[],
  outerCtx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number
): IExpr {
  const idxIEntry: LocalEntry = { name: '$ord_i', scheme: { binders: [], bodyTy: ityNum }, shadowedInFrame: false };
  const idxJEntry: LocalEntry = { name: '$ord_j', scheme: { binders: [], bodyTy: ityNum }, shadowedInFrame: false };
  const cmpCtx = [idxIEntry, idxJEntry, ...outerCtx];
  const bvarI: IExpr = { tag: 'ibvar', idx: 0, ty: ityNum, loc };
  const bvarJ: IExpr = { tag: 'ibvar', idx: 1, ty: ityNum, loc };
  const tblBvar: IExpr = { tag: 'ibvar', idx: tblSlotIdx + 2, ty: tblTy, loc };

  const isStringLikeOrderTy = (t: ITy): boolean => {
    const dt = deref(t);
    return (
      dt.tag === 'str' ||
      dt.tag === 'sing_str' ||
      (dt.tag === 'union' && isStringLikeOrderTy(dt.left) && isStringLikeOrderTy(dt.right))
    );
  };

  const isOrderableCellTy = (t: ITy): boolean => {
    const dt = deref(t);
    if (
      dt.tag === 'num' ||
      dt.tag === 'bool' ||
      dt.tag === 'bot' ||
      dt.tag === 'top' ||
      dt.tag === 'uvar'
    ) {
      return true;
    }
    if (isStringLikeOrderTy(dt)) return true;
    if (dt.tag === 'tuple') return dt.elems.every(isOrderableCellTy);
    return false;
  };

  const buildLessExpr = (lhs: IExpr, rhs: IExpr, cellTy: ITy): IExpr => {
    const dc = deref(cellTy);
    const { ty: lUnwTy } = unwrapMuExpr(lhs, dc, loc);
    const dl = deref(lUnwTy);
    if (dl.tag === 'num') {
      return { tag: 'iprim', prim: 'num-lt', paramTys: [tyNum, tyNum], retTy: tyBool, args: [lhs, rhs], loc };
    }
    if (isStringLikeOrderTy(dl)) {
      const lStr: IExpr = dl.tag === 'str' ? lhs : { tag: 'iascribe', expr: lhs, targetTy: ityStr, loc };
      const rStr: IExpr = dl.tag === 'str' ? rhs : { tag: 'iascribe', expr: rhs, targetTy: ityStr, loc };
      return { tag: 'iprim', prim: 'str-lt', paramTys: [tyStr, tyStr], retTy: tyBool, args: [lStr, rStr], loc };
    }
    if (dl.tag === 'bot') {
      return { tag: 'ilit', lit: { tag: 'bool', val: true }, ty: tyBool, loc };
    }
    if (isOrderableCellTy(dl)) {
      return {
        tag: 'iprim',
        prim: 'val-lt',
        paramTys: [tyTop, tyTop],
        retTy: tyBool,
        args: [
          { tag: 'iascribe', expr: lhs, targetTy: ityTop, loc },
          { tag: 'iascribe', expr: rhs, targetTy: ityTop, loc },
        ],
        loc,
      };
    }
    throw new StaticTypeError(
      'Order column type must be Number, String, Boolean, or Tuple of orderable types',
      loc
    );
  };

  const shiftSimpleColExpr = (e: IExpr, delta: number): IExpr => {
    if (e.tag === 'ibvar') return { ...e, idx: e.idx + delta };
    if (e.tag === 'iascribe') return { ...e, expr: shiftSimpleColExpr(e.expr, delta) };
    return e;
  };

  let accCmp: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: true }, ty: tyBool, loc };
  for (let k = specs.length - 1; k >= 0; k--) {
    const sp = specs[k];
    const targetTbl: IExpr = sp.isSlush
      ? {
          tag: 'iascribe',
          expr: tblBvar,
          targetTy: ityTable({ entries: [], tail: { tag: 'slush', ty: sp.cellTy }, ordered: false }),
          loc,
        }
      : tblBvar;
    const shiftedCol = shiftSimpleColExpr(sp.colIr, 2);
    const shiftedAsc = shiftSimpleColExpr(sp.ascIr, 2);
    const rowIrI: IExpr = { tag: 'itable_row_n', tbl: targetTbl, tblTy: sp.isSlush ? ityTable({ entries: [], tail: { tag: 'slush', ty: sp.cellTy }, ordered: false }) : tblTy, idx: bvarI, resTy: ityRow(sp.isSlush ? { entries: [], tail: { tag: 'slush', ty: sp.cellTy }, ordered: false } : { ...normalizeISchema(tblTy.schema), ordered: false }), loc };
    const rowIrJ: IExpr = { tag: 'itable_row_n', tbl: targetTbl, tblTy: sp.isSlush ? ityTable({ entries: [], tail: { tag: 'slush', ty: sp.cellTy }, ordered: false }) : tblTy, idx: bvarJ, resTy: ityRow(sp.isSlush ? { entries: [], tail: { tag: 'slush', ty: sp.cellTy }, ordered: false } : { ...normalizeISchema(tblTy.schema), ordered: false }), loc };
    const cellI: IExpr = {
      tag: 'irow_get',
      row: rowIrI,
      rowTy: rowIrI.resTy,
      col: shiftedCol,
      colTy: sp.colTy,
      resTy: sp.cellTy,
      slushJoinTy: sp.isSlush ? sp.cellTy : undefined,
      loc,
    };
    const cellJ: IExpr = {
      tag: 'irow_get',
      row: rowIrJ,
      rowTy: rowIrJ.resTy,
      col: shiftedCol,
      colTy: sp.colTy,
      resTy: sp.cellTy,
      slushJoinTy: sp.isSlush ? sp.cellTy : undefined,
      loc,
    };
    const ltIJ = buildLessExpr(cellI, cellJ, sp.cellTy);
    const ltJI = buildLessExpr(cellJ, cellI, sp.cellTy);
    const trueLit: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: true }, ty: tyBool, loc };
    const falseLit: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: false }, ty: tyBool, loc };
    const ascBr: IExpr = {
      tag: 'iif',
      cond: ltIJ,
      thenBranch: trueLit,
      elseBranch: { tag: 'iif', cond: ltJI, thenBranch: falseLit, elseBranch: accCmp, joinTy: ityBool, loc },
      joinTy: ityBool,
      loc,
    };
    const descBr: IExpr = {
      tag: 'iif',
      cond: ltJI,
      thenBranch: trueLit,
      elseBranch: { tag: 'iif', cond: ltIJ, thenBranch: falseLit, elseBranch: accCmp, joinTy: ityBool, loc },
      joinTy: ityBool,
      loc,
    };
    if (shiftedAsc.tag === 'ilit' && shiftedAsc.lit.tag === 'bool') {
      accCmp = shiftedAsc.lit.val ? ascBr : descBr;
    } else {
      accCmp = {
        tag: 'iif',
        cond: shiftedAsc,
        thenBranch: ascBr,
        elseBranch: descBr,
        joinTy: ityBool,
        loc,
      };
    }
    void cmpCtx;
  }

  return {
    tag: 'ilam',
    params: [ityNum, ityNum],
    body: accCmp,
    retTy: ityBool,
    loc,
  };
}

export function inferReducerParts(st: InferContext, 
  loc: Loc,
  reducerAst: A.Expr,
  inTy: ITy,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number
): { reducerIr: IExpr; reducerTy: ITy; accTy: ITy; outTy: ITy; oneProj: (bvarIdx: number) => IExpr; redProj: (bvarIdx: number) => IExpr } {
  const accTy = freshUVar(st, level);
  const outTy = freshUVar(st, level);
  const pairTy = ityTuple([accTy, outTy]);
  const oneExpected = ityArrow([inTy], pairTy);
  const redExpected = ityArrow([accTy, inTy], pairTy);
  const expectedRec = ityOpenRec({
    entries: [
      { key: iklit('one'), ty: oneExpected },
      { key: iklit('reduce'), ty: redExpected },
    ],
    tail: { tag: 'closed' },
    ordered: false,
  });
  const { iexpr: rawRedIr, ty: rawRedTy } = inferExpr(st, reducerAst, ctx, scope, level, expectedRec);
  const { ir: unwRedIr, ty: unwRedTy } = unwrapMuExpr(rawRedIr, rawRedTy, loc);
  constrainSub(st, unwRedTy, expectedRec, reducerAst.l);
  return {
    reducerIr: { tag: 'iascribe', expr: unwRedIr, targetTy: expectedRec, loc },
    reducerTy: expectedRec,
    accTy,
    outTy,
    oneProj: (bIdx: number): IExpr => ({
      tag: 'iget_field',
      expr: { tag: 'ibvar', idx: bIdx, ty: expectedRec, loc },
      recTy: expectedRec,
      field: 'one',
      resTy: oneExpected,
      eraseMeth: false,
      loc,
    }),
    redProj: (bIdx: number): IExpr => ({
      tag: 'iget_field',
      expr: { tag: 'ibvar', idx: bIdx, ty: expectedRec, loc },
      recTy: expectedRec,
      field: 'reduce',
      resTy: redExpected,
      eraseMeth: false,
      loc,
    }),
  };
}

export function inferTableMethodAccess(st: InferContext, 
  loc: Loc,
  tblIr: IExpr,
  tblTy: Extract<ITy, { tag: 'table' }>,
  field: string,
  callArgs: readonly A.Expr[] | undefined,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number
): { iexpr: IExpr; ty: ITy } {
  const ns = normalizeISchema(tblTy.schema);

  if (callArgs === undefined) {
    if (field === 'new-row') {
      if (!ns.ordered || ns.tail.tag !== 'closed') {
        throw new StaticTypeError("Table.new-row requires an OrderedTable with closed schema", loc, 'unordered-table-row');
      }
      const arity = ns.entries.length;
      const recvNm = `$tbl_self_${nextFreshCurryId()}`;
      const recvEntry: LocalEntry = { name: recvNm, scheme: { binders: [], bodyTy: tblTy }, shadowedInFrame: false };
      const recvId = new A.SId(loc, new A.SName(loc, recvNm));
      let mkField: A.Member;
      if (arity <= 5) {
        const pNames = Array.from({ length: arity }, (_, idx) => new A.SName(loc, `$nr_${idx}`));
        const pBinds = pNames.map((n) => new A.SBind(loc, false, n, new A.ABlank()));
        const pRefs = pNames.map((n) => new A.SId(loc, n));
        mkField = new A.SDataField(
          loc,
          `make${arity}`,
          new A.SLam(
            loc,
            '',
            [],
            pBinds,
            new A.ABlank(),
            '',
            new A.SApp(loc, new A.SDot(loc, recvId, 'row'), pRefs),
            undefined,
            undefined,
            false
          )
        );
      } else {
        const arrName = new A.SName(loc, `$nr_arr_${nextFreshCurryId()}`);
        const arrBind = new A.SBind(loc, false, arrName, new A.ABlank());
        const pRefs = Array.from({ length: arity }, (_, idx) =>
          new A.SApp(loc, new A.SId(loc, new A.SGlobal('raw-array-get')), [
            new A.SId(loc, arrName),
            new A.SNum(loc, idx),
          ])
        );
        mkField = new A.SDataField(
          loc,
          'make',
          new A.SLam(
            loc,
            '',
            [],
            [arrBind],
            new A.ABlank(),
            '',
            new A.SApp(loc, new A.SDot(loc, recvId, 'row'), pRefs),
            undefined,
            undefined,
            false
          )
        );
      }
      const objAst = new A.SObj(loc, [mkField]);
      const { iexpr: objIr, ty: objTy } = inferExpr(st, objAst, [recvEntry, ...ctx], scope, level);
      return {
        iexpr: { tag: 'ilet', ty: tblTy, val: tblIr, body: objIr, loc },
        ty: objTy,
      };
    }
    let ar: number | undefined = TABLE_BUILTIN_METHODS.get(field)?.arity;
    if (field === 'row') {
      if (!ns.ordered || ns.tail.tag !== 'closed') {
        throw new StaticTypeError("Table.row requires an OrderedTable with closed schema", loc, 'unordered-table-row');
      }
      ar = ns.entries.length;
    }
    if (ar === undefined) {
      throw new StaticTypeError(`Table has no method '${field}'`, loc, 'unknown-method');
    }
    const pNames = Array.from({ length: ar }, (_, idx) => new A.SName(loc, `$tm_${idx}`));
    const pBinds = pNames.map((n) => new A.SBind(loc, false, n, new A.ABlank()));
    const pRefs = pNames.map((n) => new A.SId(loc, n));
    const recvNm = `$tbl_self_${nextFreshCurryId()}`;
    const recvEntry: LocalEntry = { name: recvNm, scheme: { binders: [], bodyTy: tblTy }, shadowedInFrame: false };
    const lamAst = new A.SLam(
      loc,
      '',
      [],
      pBinds,
      new A.ABlank(),
      '',
      new A.SApp(loc, new A.SDot(loc, new A.SId(loc, new A.SName(loc, recvNm)), field), pRefs),
      undefined,
      undefined,
      false
    );
    const { iexpr: lamIr, ty: lamTy } = inferExpr(st, lamAst, [recvEntry, ...ctx], scope, level);
    return {
      iexpr: { tag: 'ilet', ty: tblTy, val: tblIr, body: lamIr, loc },
      ty: lamTy,
    };
  }

  if (field === 'length') {
    if (callArgs.length !== 0) {
      throw new StaticTypeError(`Table.length expects 0 arguments, got ${callArgs.length}`, loc);
    }
    return {
      iexpr: { tag: 'itable_len', tbl: tblIr, tblTy, loc },
      ty: ityNum,
    };
  }

  if (field === 'empty') {
    if (callArgs.length !== 0) {
      throw new StaticTypeError(`Table.empty expects 0 arguments, got ${callArgs.length}`, loc);
    }
    return {
      iexpr: { tag: 'itable_empty', tbl: tblIr, tblTy, loc },
      ty: tblTy,
    };
  }

  const widenBotTableSchema = (
    sch: ISchema
  ): { readonly schema: ISchema; readonly widened: boolean } => {
    let widened = false;
    const entries = sch.entries.map((en) => {
      if (deref(en.ty).tag === 'bot') {
        widened = true;
        return { key: en.key, ty: freshUVar(st, level) };
      }
      return en;
    });
    let tail = sch.tail;
    if (tail.tag === 'slush' && deref(tail.ty).tag === 'bot') {
      widened = true;
      tail = { tag: 'slush', ty: freshUVar(st, level) };
    }
    return {
      schema: widened ? { entries, tail, ordered: sch.ordered } : sch,
      widened,
    };
  };

  if (field === 'row') {
    if (!ns.ordered || ns.tail.tag !== 'closed') {
      throw new StaticTypeError(
        'Table.row(...) is only allowed on an OrderedTable with closed schema',
        loc,
        'unordered-table-row'
      );
    }
    if (callArgs.length !== ns.entries.length) {
      throw new StaticTypeError(
        `Table.row expects ${ns.entries.length} argument(s), got ${callArgs.length}`,
        loc,
        'row-arity-mismatch'
      );
    }
    const { schema: rowSchema, widened: rowWidened } = widenBotTableSchema(ns);
    const rowTblTy = rowWidened ? ityTable(rowSchema) : tblTy;
    const argIrs = inferCallArgsWithDeferredLams(st, 
      callArgs,
      rowSchema.entries.map((e) => e.ty),
      ctx,
      scope,
      level
    );
    const resRowTy = ityRow({ entries: rowSchema.entries, tail: { tag: 'closed' }, ordered: false });
    return {
      iexpr: { tag: 'itable_row', tbl: tblIr, tblTy: rowTblTy, args: argIrs, resTy: resRowTy, loc },
      ty: resRowTy,
    };
  }

  if (field === 'row-n') {
    if (callArgs.length !== 1) {
      throw new StaticTypeError(`Table.row-n expects 1 argument, got ${callArgs.length}`, loc);
    }
    const { iexpr: idxIr, ty: idxTy } = inferExpr(st, callArgs[0], ctx, scope, level, ityNum);
    withDiagContext(st, `in argument 1 of 'Table.${field}'`, () => constrainSub(st, idxTy, ityNum, callArgs[0].l));
    const resRowTy = ityRow({ entries: ns.entries, tail: ns.tail, ordered: false });
    return {
      iexpr: { tag: 'itable_row_n', tbl: tblIr, tblTy, idx: idxIr, resTy: resRowTy, loc },
      ty: resRowTy,
    };
  }

  if (field === 'add-row') {
    if (callArgs.length !== 1) {
      throw new StaticTypeError(`Table.add-row expects 1 argument, got ${callArgs.length}`, loc);
    }
    const { schema: addSchema, widened: addWidened } = widenBotTableSchema(ns);
    const addTblTy = addWidened ? ityTable(addSchema) : tblTy;
    const expectedRowTy = ityRow({ entries: addSchema.entries, tail: addSchema.tail, ordered: false });
    const { iexpr: rIr, ty: rTy } = inferExpr(st, callArgs[0], ctx, scope, level, expectedRowTy);
    withDiagContext(st, `in argument 1 of 'Table.${field}'`, () => constrainSub(st, rTy, expectedRowTy, callArgs[0].l));
    return {
      iexpr: { tag: 'itable_add_row', tbl: tblIr, tblTy: addTblTy, row: rIr, expectedRowTy, loc },
      ty: addTblTy,
    };
  }

  if (field === 'stack') {
    if (callArgs.length !== 1) {
      throw new StaticTypeError(`Table.stack expects 1 argument, got ${callArgs.length}`, loc);
    }
    const { schema: stackSchema, widened: stackWidened } = widenBotTableSchema(ns);
    const baseStackTblTy = stackWidened ? ityTable(stackSchema) : tblTy;
    const expectedT2Ty = ityTable({ entries: stackSchema.entries, tail: stackSchema.tail, ordered: false });
    const { iexpr: t2Ir, ty: t2Ty } = inferExpr(st, callArgs[0], ctx, scope, level, expectedT2Ty);
    withDiagContext(st, `in argument 1 of 'Table.${field}'`, () => constrainSub(st, t2Ty, expectedT2Ty, callArgs[0].l));
    let outOrdered = stackSchema.ordered && stackSchema.tail.tag === 'closed';
    if (outOrdered) {
      const dt2 = deref(t2Ty);
      if (dt2.tag !== 'table') {
        outOrdered = false;
      } else {
        const ns2 = normalizeISchema(dt2.schema);
        if (
          !ns2.ordered ||
          ns2.tail.tag !== 'closed' ||
          ns2.entries.length !== stackSchema.entries.length ||
          ns2.entries.some((e2, idx) => !iColKeySame(e2.key, stackSchema.entries[idx].key))
        ) {
          outOrdered = false;
        }
      }
    }
    const stackTblTy = outOrdered ? baseStackTblTy : expectedT2Ty;
    return {
      iexpr: { tag: 'itable_stack', t1: tblIr, t1Ty: stackTblTy, t2: t2Ir, expectedT2Ty: stackTblTy, loc },
      ty: stackTblTy,
    };
  }

  if (field === 'drop') {
    if (callArgs.length !== 1) {
      throw new StaticTypeError(`Table.drop expects 1 argument, got ${callArgs.length}`, loc);
    }
    const spec = inferTableColLookupSpec(st, loc, ns, callArgs[0], ctx, scope, level, 'Table.drop');
    const nsAfter = normalizeISchema(tblTy.schema);
    if (!spec.isSlushFallback && spec.colTy.tag === 'sing_str') {
      const ck = derefKey((spec.colTy as Extract<ITy, { tag: 'sing_str' }>).key);
      const remEntries = nsAfter.entries.filter((e) => !iColKeySame(e.key, ck));
      const resTy = ityTable({ entries: remEntries, tail: nsAfter.tail, ordered: nsAfter.ordered });
      return {
        iexpr: { tag: 'itable_drop', tbl: tblIr, tblTy, col: spec.colIr, colTy: spec.colTy, resTy, loc },
        ty: resTy,
      };
    }
    const resSlush = ityTable({ entries: [], tail: { tag: 'slush', ty: spec.cellTy }, ordered: false });
    return {
      iexpr: {
        tag: 'itable_drop',
        tbl: tblIr,
        tblTy,
        col: spec.colIr,
        colTy: ityStr,
        resTy: resSlush,
        slushJoinTy: spec.cellTy,
        loc,
      },
      ty: resSlush,
    };
  }

  if (field === 'rename-column') {
    if (callArgs.length !== 2) {
      throw new StaticTypeError(`Table.rename-column expects 2 arguments, got ${callArgs.length}`, loc);
    }
    const oldSpec = inferTableColLookupSpec(st, loc, ns, callArgs[0], ctx, scope, level, 'Table.rename-column');
    const { ir: newColIr, ty: newColTy } = inferColKeyArg(
      st,
      callArgs[1],
      ctx,
      scope,
      level,
      normalizeISchema(tblTy.schema).tail.tag !== 'slush'
    );
    let nsAfter = normalizeISchema(tblTy.schema);
    if (!oldSpec.isSlushFallback && oldSpec.colTy.tag === 'sing_str' && newColTy.tag === 'sing_str') {
      const oldK = derefKey(oldSpec.colTy.key);
      const newK = derefKey(newColTy.key);
      requireKeyApartFromSchema(st, newK, nsAfter, callArgs[1].l);
      const newEntries = nsAfter.entries.map((e) =>
        iColKeySame(e.key, oldK) ? { key: newK, ty: e.ty } : e
      );
      const resTy = ityTable({ entries: newEntries, tail: nsAfter.tail, ordered: nsAfter.ordered });
      return {
        iexpr: {
          tag: 'itable_rename',
          tbl: tblIr,
          tblTy,
          oldCol: oldSpec.colIr,
          oldColTy: oldSpec.colTy,
          newCol: newColIr,
          newColTy,
          resTy,
          loc,
        },
        ty: resTy,
      };
    }
    if (nsAfter.tail.tag === 'ruvar' && nsAfter.tail.generalizedParamId === undefined && !nsAfter.tail.requiresNonSlush) {
      nsAfter.tail.linkSchema = { entries: [], tail: { tag: 'slush', ty: ityTop }, ordered: false };
      nsAfter = normalizeISchema(tblTy.schema);
    }
    if (nsAfter.tail.tag === 'slush') {
      const joinTy = schemaJoinAllCols(st, nsAfter, loc);
      const resSlush = ityTable({ entries: [], tail: { tag: 'slush', ty: joinTy }, ordered: false });
      return {
        iexpr: {
          tag: 'itable_rename',
          tbl: tblIr,
          tblTy,
          oldCol: { tag: 'iascribe', expr: oldSpec.colIr, targetTy: ityStr, loc },
          oldColTy: ityStr,
          newCol: { tag: 'iascribe', expr: newColIr, targetTy: ityStr, loc },
          newColTy: ityStr,
          resTy: resSlush,
          slushJoinTy: joinTy,
          loc,
        },
        ty: resSlush,
      };
    }
    throw new StaticTypeError(
      'Table.rename-column with dynamic String column requires slush Table',
      loc,
      'dynamic-column-on-closed-table'
    );
  }

  if (field === 'select-columns') {
    if (callArgs.length !== 1) {
      throw new StaticTypeError(`Table.select-columns expects 1 argument, got ${callArgs.length}`, loc);
    }
    const listAdtId = ensureListAdtId(st, loc);
    const strListTy = makeAdtITy(st, listAdtId, [ityStr]);
    const argUnw = unwrapParens(callArgs[0]);
    if (
      A.isSConstruct(argUnw) &&
      !A.isSConstructLazy(argUnw.modifier) &&
      isTroveExportedCtor(st, unwrapParens(argUnw.constructorVal), 'lists', 'list', ctx, scope)
    ) {
      if (argUnw.values.length === 0) {
        throw new StaticTypeError('Table.select-columns requires at least 1 column', loc, 'empty-select');
      }
      const canPromoteSelKey = ns.tail.tag === 'ruvar' && ns.tail.generalizedParamId === undefined;
      const colResults = argUnw.values.map((vAst) => inferColKeyArg(st, vAst, ctx, scope, level, canPromoteSelKey));
      if (colResults.every((cr) => cr.ty.tag === 'sing_str')) {
        const specs = colResults.map((cr, idx) =>
          resolveTableColLookupFromKey(st, argUnw.values[idx].l, tblTy.schema, cr.ir, cr.ty, 'Table.select-columns')
        );
        if (specs.every((sp) => !sp.isSlushFallback)) {
          const selEntries: ISchemaEntry[] = [];
          const colIrs: IExpr[] = [];
          const colTys: ITy[] = [];
          for (let i = 0; i < colResults.length; i++) {
            const k = (colResults[i].ty as Extract<ITy, { tag: 'sing_str' }>).key;
            for (let j = 0; j < selEntries.length; j++) {
              requireKeyApart(st, k, selEntries[j].key, argUnw.values[i].l);
            }
            selEntries.push({ key: k, ty: specs[i].cellTy });
            colIrs.push(colResults[i].ir);
            colTys.push(colResults[i].ty);
          }
          const resTy = ityTable({ entries: selEntries, tail: { tag: 'closed' }, ordered: true });
          return {
            iexpr: { tag: 'itable_select', tbl: tblIr, tblTy, cols: colIrs, colTys, resTy, loc },
            ty: resTy,
          };
        }
      }
      const listsMod = st.compiledTroveModules.get('lists')!;
      const emptyRef = listsMod.values.get('empty')!;
      const linkRef = listsMod.values.get('link')!;
      const { iexpr: emptyIr } = inferGlobalRefExpr(st, emptyRef, level, argUnw.l, [ityStr]);
      const { iexpr: linkFnIr } = inferGlobalRefExpr(st, linkRef, level, argUnw.l, [ityStr]);
      let colsIr = emptyIr;
      for (let i = colResults.length - 1; i >= 0; i--) {
        const elemStrIr: IExpr =
          colResults[i].ty.tag === 'str'
            ? colResults[i].ir
            : { tag: 'iascribe', expr: colResults[i].ir, targetTy: ityStr, loc: argUnw.values[i].l };
        colsIr = {
          tag: 'iapp',
          fn: linkFnIr,
          fnParamTys: [ityStr, strListTy],
          fnRetTy: strListTy,
          args: [elemStrIr, colsIr],
          loc: argUnw.l,
        };
      }
      const joinTy = schemaJoinAllCols(st, ns, loc);
      const slushResTy = ityTable({ entries: [], tail: { tag: 'slush', ty: joinTy }, ordered: false });
      return {
        iexpr: {
          tag: 'itable_helper',
          op: { kind: 'dyn-select-cols', tbl: tblIr, elemTy: joinTy, cols: colsIr, listAdtId },
          resTy: slushResTy,
          loc,
        },
        ty: slushResTy,
      };
    }
    const { iexpr: colsIr, ty: colsTy } = inferExpr(st, callArgs[0], ctx, scope, level, strListTy);
    withDiagContext(st, `in argument 1 of 'Table.${field}'`, () => constrainSub(st, colsTy, strListTy, callArgs[0].l));
    const joinTy = schemaJoinAllCols(st, ns, loc);
    const slushResTy = ityTable({ entries: [], tail: { tag: 'slush', ty: joinTy }, ordered: false });
    return {
      iexpr: {
        tag: 'itable_helper',
        op: { kind: 'dyn-select-cols', tbl: tblIr, elemTy: joinTy, cols: colsIr, listAdtId },
        resTy: slushResTy,
        loc,
      },
      ty: slushResTy,
    };
  }

  if (field === 'column' || field === 'get-column') {
    if (callArgs.length !== 1) {
      throw new StaticTypeError(`Table.${field} expects 1 argument, got ${callArgs.length}`, loc);
    }
    const listAdtId = ensureListAdtId(st, loc);
    const spec = inferTableColLookupSpec(st, loc, ns, callArgs[0], ctx, scope, level, `Table.${field}`, true);
    const effTblTy = spec.isSlushFallback
      ? ityTable({ entries: [], tail: { tag: 'slush', ty: spec.cellTy }, ordered: false })
      : tblTy;
    const effTblIr: IExpr = spec.isSlushFallback
      ? { tag: 'iascribe', expr: tblIr, targetTy: effTblTy, loc }
      : tblIr;
    const resTy = makeAdtITy(st, listAdtId, [spec.cellTy]);
    return {
      iexpr: {
        tag: 'itable_helper',
        op: {
          kind: 'tbl-extract-col',
          tbl: effTblIr,
          tblTy: effTblTy,
          col: spec.colIr,
          colArgTy: spec.colTy,
          elemTy: spec.cellTy,
          listAdtId,
        },
        resTy,
        loc,
      },
      ty: resTy,
    };
  }

  if (field === 'column-n') {
    if (callArgs.length !== 1) {
      throw new StaticTypeError(`Table.column-n expects 1 argument, got ${callArgs.length}`, loc);
    }
    const listAdtId = ensureListAdtId(st, loc);
    const { iexpr: idxIr, ty: idxTy } = inferExpr(st, callArgs[0], ctx, scope, level, ityNum);
    withDiagContext(st, `in argument 1 of 'Table.${field}'`, () => constrainSub(st, idxTy, ityNum, callArgs[0].l));
    const joinTy = schemaJoinAllCols(st, ns, loc);
    const resTy = makeAdtITy(st, listAdtId, [joinTy]);
    return {
      iexpr: {
        tag: 'itable_helper',
        op: { kind: 'tbl-col-n', tbl: tblIr, elemTy: joinTy, colIdx: idxIr, listAdtId },
        resTy,
        loc,
      },
      ty: resTy,
    };
  }

  if (field === 'column-names') {
    if (callArgs.length !== 0) {
      throw new StaticTypeError(`Table.column-names expects 0 arguments, got ${callArgs.length}`, loc);
    }
    const listAdtId = ensureListAdtId(st, loc);
    const resTy = makeAdtITy(st, listAdtId, [ityStr]);
    return {
      iexpr: {
        tag: 'itable_helper',
        op: { kind: 'tbl-col-names', tbl: tblIr, tblTy, listAdtId },
        resTy,
        loc,
      },
      ty: resTy,
    };
  }

  if (field === 'all-rows') {
    if (callArgs.length !== 0) {
      throw new StaticTypeError(`Table.all-rows expects 0 arguments, got ${callArgs.length}`, loc);
    }
    const listAdtId = ensureListAdtId(st, loc);
    const rowTy = ityRow({ entries: ns.entries, tail: ns.tail, ordered: false });
    const resTy = makeAdtITy(st, listAdtId, [rowTy]);
    return {
      iexpr: {
        tag: 'itable_helper',
        op: { kind: 'tbl-all-rows', tbl: tblIr, tblTy, rowTy, listAdtId },
        resTy,
        loc,
      },
      ty: resTy,
    };
  }

  if (field === 'all-columns') {
    if (callArgs.length !== 0) {
      throw new StaticTypeError(`Table.all-columns expects 0 arguments, got ${callArgs.length}`, loc);
    }
    const listAdtId = ensureListAdtId(st, loc);
    const joinTy = schemaJoinAllCols(st, ns, loc);
    const resTy = makeAdtITy(st, listAdtId, [makeAdtITy(st, listAdtId, [joinTy])]);
    return {
      iexpr: {
        tag: 'itable_helper',
        op: { kind: 'tbl-all-columns', tbl: tblIr, elemTy: joinTy, listAdtId },
        resTy,
        loc,
      },
      ty: resTy,
    };
  }

  if (field === 'filter') {
    if (callArgs.length !== 1) {
      throw new StaticTypeError(`Table.filter expects 1 argument, got ${callArgs.length}`, loc);
    }
    const rowTy = ityRow({ entries: ns.entries, tail: ns.tail, ordered: false });
    const predExpected = ityArrow([rowTy], ityBool);
    const { iexpr: predIr, ty: predTy } = inferExpr(st, callArgs[0], ctx, scope, level, predExpected);
    withDiagContext(st, `in argument 1 of 'Table.${field}'`, () => constrainSub(st, predTy, predExpected, callArgs[0].l));
    return {
      iexpr: {
        tag: 'itable_helper',
        op: { kind: 'tbl-filter', tbl: tblIr, tblTy, rowTy, pred: predIr },
        resTy: tblTy,
        loc,
      },
      ty: tblTy,
    };
  }

  if (field === 'filter-by') {
    if (callArgs.length !== 2) {
      throw new StaticTypeError(`Table.filter-by expects 2 arguments, got ${callArgs.length}`, loc);
    }
    const spec = inferTableColLookupSpec(st, loc, ns, callArgs[0], ctx, scope, level, 'Table.filter-by', true);
    const predExpected = ityArrow([spec.cellTy], ityBool);
    const { iexpr: predIr, ty: predTy } = inferExpr(st, callArgs[1], ctx, scope, level, predExpected);
    withDiagContext(st, `in argument 2 of 'Table.${field}'`, () => constrainSub(st, predTy, predExpected, callArgs[1].l));
    return {
      iexpr: {
        tag: 'itable_helper',
        op: {
          kind: 'tbl-filter-by',
          tbl: tblIr,
          tblTy,
          col: spec.colIr,
          colArgTy: spec.colTy,
          cellTy: spec.cellTy,
          pred: predIr,
        },
        resTy: tblTy,
        loc,
      },
      ty: tblTy,
    };
  }

  if (field === 'build-column') {
    if (callArgs.length !== 2) {
      throw new StaticTypeError(`Table.build-column expects 2 arguments, got ${callArgs.length}`, loc);
    }
    const { ir: colIr, ty: colTy } = inferColKeyArg(st, callArgs[0], ctx, scope, level, ns.tail.tag !== 'slush');
    const rowTy = ityRow({ entries: ns.entries, tail: ns.tail, ordered: false });
    const valTy = freshUVar(st, level);
    const fnExpected = ityArrow([rowTy], valTy);
    const { iexpr: fnIr, ty: fnTy } = inferExpr(st, callArgs[1], ctx, scope, level, fnExpected);
    withDiagContext(st, `in argument 2 of 'Table.${field}'`, () => constrainSub(st, fnTy, fnExpected, callArgs[1].l));

    const nsAfter = normalizeISchema(tblTy.schema);
    if (colTy.tag === 'sing_str' && nsAfter.tail.tag !== 'slush') {
      requireKeyApartFromSchema(st, colTy.key, nsAfter, callArgs[0].l);
      const oneColTy = ityTable({
        entries: [{ key: colTy.key, ty: valTy }],
        tail: { tag: 'closed' },
        ordered: true,
      });
      const resTy = ityTable({
        entries: [...nsAfter.entries, { key: colTy.key, ty: valTy }],
        tail: nsAfter.tail,
        ordered: nsAfter.ordered,
      });
      const tblTmp: LocalEntry = { name: null, scheme: { binders: [], bodyTy: tblTy }, shadowedInFrame: false };
      void tblTmp;
      const bvar0: IExpr = { tag: 'ibvar', idx: 0, ty: tblTy, loc };
      const shiftedCol: IExpr =
        colIr.tag === 'ilit'
          ? colIr
          : { tag: 'ibvar', idx: 1, ty: colTy, loc };
      if (colIr.tag === 'ilit') {
        const valsIr: IExpr = {
          tag: 'itable_helper',
          op: {
            kind: 'build-col-vals',
            tbl: bvar0,
            tblTy,
            rowTy,
            col: colIr,
            colArgTy: colTy,
            valTy,
            oneColTblTy: oneColTy,
            fn: shiftIExprBvars(st, fnIr, 1, 0),
          },
          resTy: oneColTy,
          loc,
        };
        return {
          iexpr: {
            tag: 'ilet',
            ty: tblTy,
            val: tblIr,
            body: {
              tag: 'itable_hconcat',
              t1: bvar0,
              t1Ty: tblTy,
              t2: valsIr,
              t2Ty: oneColTy,
              resTy,
              loc,
            },
            loc,
          },
          ty: resTy,
        };
      }
      const bvarTbl: IExpr = { tag: 'ibvar', idx: 1, ty: tblTy, loc };
      const bvarCol: IExpr = { tag: 'ibvar', idx: 0, ty: colTy, loc };
      void shiftedCol;
      const valsIr: IExpr = {
        tag: 'itable_helper',
        op: {
          kind: 'build-col-vals',
          tbl: bvarTbl,
          tblTy,
          rowTy,
          col: bvarCol,
          colArgTy: colTy,
          valTy,
          oneColTblTy: oneColTy,
          fn: shiftIExprBvars(st, fnIr, 2, 0),
        },
        resTy: oneColTy,
        loc,
      };
      return {
        iexpr: {
          tag: 'ilet',
          ty: tblTy,
          val: tblIr,
          body: {
            tag: 'ilet',
            ty: colTy,
            val: shiftIExprBvars(st, colIr, 1, 0),
            body: {
              tag: 'itable_hconcat',
              t1: bvarTbl,
              t1Ty: tblTy,
              t2: valsIr,
              t2Ty: oneColTy,
              resTy,
              loc,
            },
            loc,
          },
          loc,
        },
        ty: resTy,
      };
    }

    const joinTy = joinInferTypes(st, schemaJoinAllCols(st, nsAfter, loc), valTy, loc);
    const slushTblTy = ityTable({ entries: [], tail: { tag: 'slush', ty: joinTy }, ordered: false });
    const bvarTbl: IExpr = { tag: 'ibvar', idx: 1, ty: tblTy, loc };
    const bvarCol: IExpr = { tag: 'ibvar', idx: 0, ty: ityStr, loc };
    const valsIr: IExpr = {
      tag: 'itable_helper',
      op: {
        kind: 'build-col-vals',
        tbl: bvarTbl,
        tblTy,
        rowTy,
        col: bvarCol,
        colArgTy: ityStr,
        valTy: joinTy,
        oneColTblTy: slushTblTy,
        fn: {
          tag: 'iascribe',
          expr: shiftIExprBvars(st, fnIr, 2, 0),
          targetTy: ityArrow([rowTy], joinTy),
          loc,
        },
      },
      resTy: slushTblTy,
      loc,
    };
    return {
      iexpr: {
        tag: 'ilet',
        ty: tblTy,
        val: tblIr,
        body: {
          tag: 'ilet',
          ty: ityStr,
          val: { tag: 'iascribe', expr: shiftIExprBvars(st, colIr, 1, 0), targetTy: ityStr, loc },
          body: {
            tag: 'itable_hconcat',
            t1: bvarTbl,
            t1Ty: tblTy,
            t2: valsIr,
            t2Ty: slushTblTy,
            resTy: slushTblTy,
            slushJoinTy: joinTy,
            loc,
          },
          loc,
        },
        loc,
      },
      ty: slushTblTy,
    };
  }

  if (field === 'add-column') {
    if (callArgs.length !== 2) {
      throw new StaticTypeError(`Table.add-column expects 2 arguments, got ${callArgs.length}`, loc);
    }
    const listAdtId = ensureListAdtId(st, loc);
    const { ir: colIr, ty: colTy } = inferColKeyArg(st, callArgs[0], ctx, scope, level, ns.tail.tag !== 'slush');
    const valTy = freshUVar(st, level);
    const expectedLstTy = makeAdtITy(st, listAdtId, [valTy]);
    const { iexpr: lstIr, ty: lstTy } = inferExpr(st, callArgs[1], ctx, scope, level, expectedLstTy);
    withDiagContext(st, `in argument 2 of 'Table.${field}'`, () => constrainSub(st, lstTy, expectedLstTy, callArgs[1].l));

    const nsAfter = normalizeISchema(tblTy.schema);
    if (colTy.tag === 'sing_str' && nsAfter.tail.tag !== 'slush') {
      requireKeyApartFromSchema(st, colTy.key, nsAfter, callArgs[0].l);
      const oneColTy = ityTable({
        entries: [{ key: colTy.key, ty: valTy }],
        tail: { tag: 'closed' },
        ordered: true,
      });
      const resTy = ityTable({
        entries: [...nsAfter.entries, { key: colTy.key, ty: valTy }],
        tail: nsAfter.tail,
        ordered: nsAfter.ordered,
      });
      return {
        iexpr: wrapAddColLengthCheck(
          st,
          tblIr,
          tblTy,
          colIr,
          colTy,
          lstIr,
          valTy,
          listAdtId,
          oneColTy,
          resTy,
          undefined,
          loc
        ),
        ty: resTy,
      };
    }

    const keepEntries = nsAfter.tail.tag === 'closed' || nsAfter.tail.tag === 'slush';
    const joinTy = keepEntries
      ? joinInferTypes(st, nsAfter.tail.tag === 'slush' ? nsAfter.tail.ty : ityBot, valTy, loc)
      : joinInferTypes(st, schemaJoinAllCols(st, nsAfter, loc), valTy, loc);
    const slushTblTy = ityTable({ entries: [], tail: { tag: 'slush', ty: joinTy }, ordered: false });
    const addColResTy = keepEntries
      ? ityTable({ entries: nsAfter.entries, tail: { tag: 'slush', ty: joinTy }, ordered: false })
      : slushTblTy;
    const colStrIr: IExpr =
      colTy.tag === 'str' ? colIr : { tag: 'iascribe', expr: colIr, targetTy: ityStr, loc };
    const widenedLstIr: IExpr = {
      tag: 'iascribe',
      expr: lstIr,
      targetTy: makeAdtITy(st, listAdtId, [joinTy]),
      loc,
    };
    return {
      iexpr: wrapAddColLengthCheck(
        st,
        tblIr,
        tblTy,
        colStrIr,
        ityStr,
        widenedLstIr,
        joinTy,
        listAdtId,
        slushTblTy,
        addColResTy,
        joinTy,
        loc,
        keepEntries
      ),
      ty: addColResTy,
    };
  }

  if (field === 'adjoin') {
    if (callArgs.length !== 1) {
      throw new StaticTypeError(`Table.adjoin expects 1 argument, got ${callArgs.length}`, loc);
    }
    const { iexpr: t2Ir, ty: t2RawTy } = inferExpr(st, callArgs[0], ctx, scope, level);
    let t2Ty = deref(t2RawTy);
    if (t2Ty.tag === 'uvar' && t2Ty.generalizedParamId === undefined) {
      unify(st, t2Ty, ityTable({ entries: [], tail: freshRUVar(st, t2Ty.level), ordered: false }), callArgs[0].l);
      t2Ty = deref(t2Ty);
    }
    if (t2Ty.tag !== 'table') {
      throw new StaticTypeError('Table.adjoin expects a Table argument', callArgs[0].l);
    }
    let ns1 = normalizeISchema(tblTy.schema);
    let ns2 = normalizeISchema(t2Ty.schema);
    if (ns2.tail.tag === 'closed' && ns1.tail.tag !== 'slush') {
      for (const e2 of ns2.entries) {
        requireKeyApartFromSchema(st, e2.key, ns1, callArgs[0].l);
      }
      const resTy = ityTable({
        entries: [...ns1.entries, ...ns2.entries],
        tail: ns1.tail,
        ordered: ns1.ordered && ns2.ordered,
      });
      return {
        iexpr: { tag: 'itable_hconcat', t1: tblIr, t1Ty: tblTy, t2: t2Ir, t2Ty, resTy, loc },
        ty: resTy,
      };
    }
    if (ns1.tail.tag === 'ruvar' && ns1.tail.generalizedParamId === undefined && !ns1.tail.requiresNonSlush) {
      ns1.tail.linkSchema = { entries: [], tail: { tag: 'slush', ty: ityTop }, ordered: false };
      ns1 = normalizeISchema(tblTy.schema);
    }
    if (ns2.tail.tag === 'ruvar' && ns2.tail.generalizedParamId === undefined && !ns2.tail.requiresNonSlush) {
      ns2.tail.linkSchema = { entries: [], tail: { tag: 'slush', ty: ityTop }, ordered: false };
      ns2 = normalizeISchema(t2Ty.schema);
    }
    const tailOk = (t: ISchema['tail']): boolean => t.tag === 'closed' || t.tag === 'slush';
    if (!tailOk(ns1.tail) || !tailOk(ns2.tail)) {
      throw new StaticTypeError('Table.adjoin requires tables with closed or slush schemas', loc);
    }
    const joinTy = joinInferTypes(st, 
      ns1.tail.tag === 'slush' ? ns1.tail.ty : ityBot,
      schemaJoinAllCols(st, ns2, loc),
      loc
    );
    const slushTblTy = ityTable({ entries: [], tail: { tag: 'slush', ty: joinTy }, ordered: false });
    const resTy = ityTable({ entries: ns1.entries, tail: { tag: 'slush', ty: joinTy }, ordered: false });
    return {
      iexpr: {
        tag: 'itable_hconcat',
        t1: tblIr,
        t1Ty: tblTy,
        t2: t2Ir,
        t2Ty: slushTblTy,
        resTy,
        slushJoinTy: joinTy,
        slushKeepEntries: true,
        loc,
      },
      ty: resTy,
    };
  }

  if (field === 'transform-column') {
    if (callArgs.length !== 2) {
      throw new StaticTypeError(`Table.transform-column expects 2 arguments, got ${callArgs.length}`, loc);
    }
    const spec = inferTableColLookupSpec(st, loc, ns, callArgs[0], ctx, scope, level, 'Table.transform-column');
    const newTy = freshUVar(st, level);
    const fnExpected = ityArrow([spec.cellTy], newTy);
    const { iexpr: fnIr, ty: fnTy } = inferExpr(st, callArgs[1], ctx, scope, level, fnExpected);
    withDiagContext(st, `in argument 2 of 'Table.${field}'`, () => constrainSub(st, fnTy, fnExpected, callArgs[1].l));

    const nsAfter = normalizeISchema(tblTy.schema);
    if (!spec.isSlushFallback && spec.colTy.tag === 'sing_str') {
      const ck = derefKey(spec.colTy.key);
      const oneColTy = ityTable({
        entries: [{ key: ck, ty: newTy }],
        tail: { tag: 'closed' },
        ordered: true,
      });
      const resTy = ityTable({
        entries: nsAfter.entries.map((e) => (iColKeySame(e.key, ck) ? { key: ck, ty: newTy } : e)),
        tail: nsAfter.tail,
        ordered: nsAfter.ordered,
      });
      const bvarTbl: IExpr = { tag: 'ibvar', idx: 1, ty: tblTy, loc };
      const bvarCol: IExpr = { tag: 'ibvar', idx: 0, ty: spec.colTy, loc };
      const valsIr: IExpr = {
        tag: 'itable_helper',
        op: {
          kind: 'transform-col-vals',
          tbl: bvarTbl,
          tblTy,
          col: bvarCol,
          colArgTy: spec.colTy,
          oldTy: spec.cellTy,
          newTy,
          oneColTblTy: oneColTy,
          fn: shiftIExprBvars(st, fnIr, 2, 0),
        },
        resTy: oneColTy,
        loc,
      };
      return {
        iexpr: {
          tag: 'ilet',
          ty: tblTy,
          val: tblIr,
          body: {
            tag: 'ilet',
            ty: spec.colTy,
            val: shiftIExprBvars(st, spec.colIr, 1, 0),
            body: {
              tag: 'itable_replace_col',
              tbl: bvarTbl,
              tblTy,
              col: bvarCol,
              colTy: spec.colTy,
              valsTbl: valsIr,
              valsTblTy: oneColTy,
              resTy,
              loc,
            },
            loc,
          },
          loc,
        },
        ty: resTy,
      };
    }

    const joinTy = joinInferTypes(st, spec.cellTy, newTy, loc);
    const slushTblTy = ityTable({ entries: [], tail: { tag: 'slush', ty: joinTy }, ordered: false });
    const bvarTbl: IExpr = { tag: 'ibvar', idx: 1, ty: slushTblTy, loc };
    const bvarCol: IExpr = { tag: 'ibvar', idx: 0, ty: ityStr, loc };
    const valsIr: IExpr = {
      tag: 'itable_helper',
      op: {
        kind: 'transform-col-vals',
        tbl: bvarTbl,
        tblTy: slushTblTy,
        col: bvarCol,
        colArgTy: ityStr,
        oldTy: joinTy,
        newTy: joinTy,
        oneColTblTy: slushTblTy,
        fn: {
          tag: 'iascribe',
          expr: shiftIExprBvars(st, fnIr, 2, 0),
          targetTy: ityArrow([joinTy], joinTy),
          loc,
        },
      },
      resTy: slushTblTy,
      loc,
    };
    return {
      iexpr: {
        tag: 'ilet',
        ty: slushTblTy,
        val: { tag: 'iascribe', expr: tblIr, targetTy: slushTblTy, loc },
        body: {
          tag: 'ilet',
          ty: ityStr,
          val: shiftIExprBvars(st, spec.colIr, 1, 0),
          body: {
            tag: 'itable_replace_col',
            tbl: bvarTbl,
            tblTy: slushTblTy,
            col: bvarCol,
            colTy: ityStr,
            valsTbl: valsIr,
            valsTblTy: slushTblTy,
            resTy: slushTblTy,
            slushJoinTy: joinTy,
            loc,
          },
          loc,
        },
        loc,
      },
      ty: slushTblTy,
    };
  }

  if (field === 'order-by') {
    if (callArgs.length !== 2) {
      throw new StaticTypeError(`Table.order-by expects 2 arguments, got ${callArgs.length}`, loc);
    }
    const listAdtId = ensureListAdtId(st, loc);
    const spec = inferTableColLookupSpec(st, loc, ns, callArgs[0], ctx, scope, level, 'Table.order-by', true);
    const { iexpr: ascIr, ty: ascTy } = inferExpr(st, callArgs[1], ctx, scope, level, ityBool);
    withDiagContext(st, `in argument 2 of 'Table.${field}'`, () => constrainSub(st, ascTy, ityBool, callArgs[1].l));
    const bvarTbl: IExpr = { tag: 'ibvar', idx: 2, ty: tblTy, loc };
    const bvarCol: IExpr = { tag: 'ibvar', idx: 1, ty: spec.colTy, loc };
    const bvarAsc: IExpr = { tag: 'ibvar', idx: 0, ty: ityBool, loc };
    const cmpLam = buildOrderSortComparatorLam(st, 
      loc,
      2,
      tblTy,
      [{ colIr: bvarCol, colTy: spec.colTy, cellTy: spec.cellTy, isSlush: spec.isSlushFallback, ascIr: bvarAsc }],
      ctx,
      scope,
      level
    );
    return {
      iexpr: {
        tag: 'ilet',
        ty: tblTy,
        val: tblIr,
        body: {
          tag: 'ilet',
          ty: spec.colTy,
          val: shiftIExprBvars(st, spec.colIr, 1, 0),
          body: {
            tag: 'ilet',
            ty: ityBool,
            val: shiftIExprBvars(st, ascIr, 2, 0),
            body: {
              tag: 'itable_helper',
              op: { kind: 'tbl-merge-sort', tbl: bvarTbl, tblTy, cmp: cmpLam, listAdtId },
              resTy: tblTy,
              loc,
            },
            loc,
          },
          loc,
        },
        loc,
      },
      ty: tblTy,
    };
  }

  if (field === 'increasing-by') {
    if (callArgs.length !== 1) {
      throw new StaticTypeError(`Table.increasing-by expects 1 argument, got ${callArgs.length}`, loc);
    }
    return inferTableMethodAccess(st, loc, tblIr, tblTy, 'order-by', [callArgs[0], new A.SBool(loc, true)], ctx, scope, level);
  }

  if (field === 'decreasing-by') {
    if (callArgs.length !== 1) {
      throw new StaticTypeError(`Table.decreasing-by expects 1 argument, got ${callArgs.length}`, loc);
    }
    return inferTableMethodAccess(st, loc, tblIr, tblTy, 'order-by', [callArgs[0], new A.SBool(loc, false)], ctx, scope, level);
  }

  if (field === 'order-by-columns') {
    if (callArgs.length !== 1) {
      throw new StaticTypeError(`Table.order-by-columns expects 1 argument, got ${callArgs.length}`, loc);
    }
    const listAdtId = ensureListAdtId(st, loc);
    const argUnw = unwrapParens(callArgs[0]);
    if (
      A.isSConstruct(argUnw) &&
      !A.isSConstructLazy(argUnw.modifier) &&
      isTroveExportedCtor(st, unwrapParens(argUnw.constructorVal), 'lists', 'list', ctx, scope)
    ) {
      if (argUnw.values.length === 0) {
        return { iexpr: tblIr, ty: tblTy };
      }
      const tuplePairs: { colAst: A.Expr; ascAst: A.Expr }[] = [];
      let allTuples = true;
      for (const vAst of argUnw.values) {
        const vu = unwrapParens(vAst);
        if (A.isSTuple(vu) && vu.fields.length === 2) {
          tuplePairs.push({ colAst: vu.fields[0], ascAst: vu.fields[1] });
        } else {
          allTuples = false;
          break;
        }
      }
      if (allTuples) {
        let missingColMsg: string | undefined = undefined;
        const evalSteps: {
          colIr: IExpr;
          colTy: ITy;
          ascIr: IExpr;
          spec?: ReturnType<typeof inferTableColLookupSpec>;
        }[] = [];
        for (const tp of tuplePairs) {
          let colIr: IExpr;
          let colTy: ITy;
          let spec: ReturnType<typeof inferTableColLookupSpec> | undefined = undefined;
          try {
            spec = inferTableColLookupSpec(st, tp.colAst.l, tblTy.schema, tp.colAst, ctx, scope, level, 'Table.order-by-columns', true);
            colIr = spec.colIr;
            colTy = spec.colTy;
          } catch (colErr: any) {
            const cu = unwrapParens(tp.colAst);
            if (colErr instanceof StaticCompileError && colErr.code === 'missing-column' && A.isSStr(cu)) {
              if (missingColMsg === undefined) {
                const nsOrd = normalizeISchema(tblTy.schema);
                missingColMsg = `The table does not have a column named \`${cu.s}\`${formatAvailableColsSuffix(nsOrd)}`;
              }
              const inferredCol = inferExpr(st, tp.colAst, ctx, scope, level, ityStr);
              colIr = inferredCol.iexpr;
              colTy = inferredCol.ty;
            } else {
              throw colErr;
            }
          }
          const { iexpr: ascIr, ty: ascTy } = inferExpr(st, tp.ascAst, ctx, scope, level, ityBool);
          constrainSub(st, ascTy, ityBool, tp.ascAst.l);
          evalSteps.push({ colIr, colTy, ascIr, spec });
        }
        const m = evalSteps.length;
        const totalLets = 1 + 2 * m;
        let innerBody: IExpr;
        if (missingColMsg !== undefined) {
          innerBody = {
            tag: 'iascribe',
            expr: { tag: 'iraise', expr: mkStrLitAsStr(missingColMsg, loc), loc },
            targetTy: tblTy,
            loc,
          };
        } else {
          const bvarTbl: IExpr = { tag: 'ibvar', idx: totalLets - 1, ty: tblTy, loc };
          const boundSpecs = evalSteps.map((rs, idx) => {
            const colSlot = totalLets - 2 - 2 * idx;
            const ascSlot = totalLets - 3 - 2 * idx;
            return {
              colIr: { tag: 'ibvar', idx: colSlot, ty: rs.spec!.colTy, loc } as IExpr,
              colTy: rs.spec!.colTy,
              cellTy: rs.spec!.cellTy,
              isSlush: rs.spec!.isSlushFallback,
              ascIr: { tag: 'ibvar', idx: ascSlot, ty: ityBool, loc } as IExpr,
            };
          });
          const cmpLam = buildOrderSortComparatorLam(st, loc, totalLets - 1, tblTy, boundSpecs, ctx, scope, level);
          innerBody = {
            tag: 'itable_helper',
            op: { kind: 'tbl-merge-sort', tbl: bvarTbl, tblTy, cmp: cmpLam, listAdtId },
            resTy: tblTy,
            loc,
          };
        }
        for (let idx = m - 1; idx >= 0; idx--) {
          const depthBeforeAsc = 1 + 2 * idx + 1;
          const depthBeforeCol = 1 + 2 * idx;
          innerBody = {
            tag: 'ilet',
            ty: ityBool,
            val: shiftIExprBvars(st, evalSteps[idx].ascIr, depthBeforeAsc, 0),
            body: innerBody,
            loc,
          };
          innerBody = {
            tag: 'ilet',
            ty: evalSteps[idx].colTy,
            val: shiftIExprBvars(st, evalSteps[idx].colIr, depthBeforeCol, 0),
            body: innerBody,
            loc,
          };
        }
        return {
          iexpr: { tag: 'ilet', ty: tblTy, val: tblIr, body: innerBody, loc },
          ty: tblTy,
        };
      }
    }
    const specListTy = makeAdtITy(st, listAdtId, [ityTuple([ityStr, ityBool])]);
    const { ty: fallbackSpecTy } = inferExpr(st, callArgs[0], ctx, scope, level, specListTy);
    withDiagContext(st, `in argument 1 of 'Table.${field}'`, () => constrainSub(st, fallbackSpecTy, specListTy, callArgs[0].l));
    throw new StaticTypeError(
      'Table.order-by-columns requires a [list: {col; isAsc}, ...] specification in Static Pyret',
      loc,
      'order-by-columns-static'
    );
  }

  if (field === 'reduce') {
    if (callArgs.length !== 2) {
      throw new StaticTypeError(`Table.reduce expects 2 arguments, got ${callArgs.length}`, loc);
    }
    const spec = inferTableColLookupSpec(st, loc, ns, callArgs[0], ctx, scope, level, 'Table.reduce', true);
    const redParts = inferReducerParts(st, loc, callArgs[1], spec.cellTy, ctx, scope, level);
    const effTblTy = spec.isSlushFallback
      ? ityTable({ entries: [], tail: { tag: 'slush', ty: spec.cellTy }, ordered: false })
      : tblTy;
    const effTblIr: IExpr = spec.isSlushFallback
      ? { tag: 'iascribe', expr: tblIr, targetTy: effTblTy, loc }
      : tblIr;
    const bvarTbl: IExpr = { tag: 'ibvar', idx: 2, ty: effTblTy, loc };
    const bvarCol: IExpr = { tag: 'ibvar', idx: 1, ty: spec.colTy, loc };
    return {
      iexpr: {
        tag: 'ilet',
        ty: effTblTy,
        val: effTblIr,
        body: {
          tag: 'ilet',
          ty: spec.colTy,
          val: shiftIExprBvars(st, spec.colIr, 1, 0),
          body: {
            tag: 'ilet',
            ty: redParts.reducerTy,
            val: shiftIExprBvars(st, redParts.reducerIr, 2, 0),
            body: {
              tag: 'itable_helper',
              op: {
                kind: 'tbl-reduce',
                tbl: bvarTbl,
                tblTy: effTblTy,
                col: bvarCol,
                colArgTy: spec.colTy,
                inTy: spec.cellTy,
                accTy: redParts.accTy,
                outTy: redParts.outTy,
                oneFn: redParts.oneProj(0),
                redFn: redParts.redProj(0),
              },
              resTy: redParts.outTy,
              loc,
            },
            loc,
          },
          loc,
        },
        loc,
      },
      ty: redParts.outTy,
    };
  }

  throw new StaticTypeError(`Table has no method '${field}'`, loc, 'unknown-method');
}

export function buildStaticListLiteralIr(
  st: InferContext,
  listsMod: ModuleExports,
  elemTy: ITy,
  elemIrs: readonly IExpr[],
  level: number,
  loc: Loc
): { readonly iexpr: IExpr; readonly ty: ITy } {
  const listAdtId = listsMod.adts.get('List')!;
  const emptyRef = listsMod.values.get('empty')!;
  const linkRef = listsMod.values.get('link')!;
  const listTy = makeAdtITy(st, listAdtId, [elemTy]);
  if (elemIrs.length === 0) {
    return inferGlobalRefExpr(st, emptyRef, level, loc, [elemTy]);
  }
  const litHelperRef = listsMod.values.get('_raw-array-to-list-lit');
  if (elemIrs.length > 32 && litHelperRef !== undefined) {
    const { iexpr: helperFnIr } = inferGlobalRefExpr(st, litHelperRef, level, loc, [elemTy]);
    const rawArrTy = ityRawArray(elemTy);
    const rawArrIr: IExpr = {
      tag: 'iraw_array_lit',
      elemTy,
      elems: [...elemIrs],
      loc,
    };
    return {
      iexpr: {
        tag: 'iapp',
        fn: helperFnIr,
        fnParamTys: [rawArrTy],
        fnRetTy: listTy,
        args: [rawArrIr],
        loc,
      },
      ty: listTy,
    };
  }
  const { iexpr: emptyIr } = inferGlobalRefExpr(st, emptyRef, level, loc, [elemTy]);
  const { iexpr: linkFnIr } = inferGlobalRefExpr(st, linkRef, level, loc, [elemTy]);
  let accIr = emptyIr;
  for (let i = elemIrs.length - 1; i >= 0; i--) {
    accIr = {
      tag: 'iapp',
      fn: linkFnIr,
      fnParamTys: [elemTy, listTy],
      fnRetTy: listTy,
      args: [elemIrs[i], accIr],
      loc,
    };
  }
  return { iexpr: accIr, ty: listTy };
}

export interface ClosedTableColBuildItem {
  readonly entry: ISchemaEntry;
  readonly oneColIr: IExpr;
  readonly oneColTy: ITy;
  readonly loc: Loc;
}

export function buildBalancedClosedTableHConcat(
  cols: readonly ClosedTableColBuildItem[]
): { readonly ir: IExpr; readonly ty: ITy; readonly entries: ISchemaEntry[] } {
  const buildRange = (
    lo: number,
    hi: number
  ): { readonly ir: IExpr; readonly ty: ITy; readonly entries: ISchemaEntry[] } => {
    if (hi - lo === 1) {
      const c = cols[lo];
      return { ir: c.oneColIr, ty: c.oneColTy, entries: [c.entry] };
    }
    const mid = (lo + hi) >> 1;
    const left = buildRange(lo, mid);
    const right = buildRange(mid, hi);
    const entries = [...left.entries, ...right.entries];
    const resTy = ityTable({ entries, tail: { tag: 'closed' }, ordered: true });
    return {
      ir: {
        tag: 'itable_hconcat',
        t1: left.ir,
        t1Ty: left.ty,
        t2: right.ir,
        t2Ty: right.ty,
        resTy,
        loc: cols[mid].loc,
      },
      ty: resTy,
      entries,
    };
  };
  return buildRange(0, cols.length);
}
