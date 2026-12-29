import * as A from '../ast';
import { jsnums, throwingErrbacks } from '../interop/js-numbers';
import { Loc, dummyLoc } from '../srcloc';
import {
  BUILTIN_TYPE_CTOR_NAMES,
  BuiltinEntry,
  elaborateBuiltinValue,
  getBuiltinValueNames,
  lookupBuiltin,
  lookupBuiltinPrim,
} from './builtins';
import { StaticCompileError, StaticTypeError } from './errors';
import {
  applyDestructOps,
  buildCallableArrowITy,
  buildCallableParams,
  buildMethodExprAndTy,
  planDestructuringFromSlot,
  resolveAnn,
  resolvePatternType,
  resolveTypeTarget,
  withPolyTypeParams,
} from './infer-ann';
import { inferBlock } from './infer-block';
import { formatCheckLocFull, inferCheckBlockExpr, inferCheckTestExpr } from './infer-check';
import {
  InferContext,
  currentDiagContextSuffix,
  freshKUVar,
  freshRUVar,
  freshSkolemId,
  freshUVar,
  getLoadedTroveWithDep,
  isUnshadowedBuiltin,
  lookupLocal,
  makeAdtITy,
  withDiagContext,
} from './infer-context';
import { compileTroveModule } from './infer-modules';
import {
  analyzeSelfUsageInExpr,
  bindNamesInPat,
  bodyReturnLoc,
  checkNoMixedBinops,
  curryUnderscoreExpr,
  exprAccessesSelfFieldOutside,
  inferTypeParamKinds,
  isTableExclusiveMethod,
  isRowIndexingLam,
  nextFreshCurryId,
  suggestClosestIdentifier,
  unwrapParens,
} from './infer-prepass';
import {
  buildBalancedClosedTableHConcat,
  buildOrderSortComparatorLam,
  buildStaticListLiteralIr,
  ensureListAdtId,
  inferAdtMethodProjection,
  inferColKeyArg,
  inferGlobalRefExpr,
  inferModuleRecordExpr,
  inferReducerParts,
  inferRowLookup,
  inferRowMethodAccess,
  inferTableColLookupSpec,
  inferTableMethodAccess,
  instantiateFieldForallIfNeeded,
  lookupISchemaEntry,
  schemaJoinAllCols,
} from './infer-tables';
import {
  DestructOp,
  GlobalValRef,
  ICasesBranch,
  IColKey,
  IExpr,
  IFixSig,
  IMuObjNode,
  IPolyBinder,
  IRecordField,
  IRecordFieldExpr,
  ISchema,
  ISchemaEntry,
  ITy,
  IValIndex,
  LocalEntry,
  ModuleExports,
  ScopeEnv,
  collectReferencedParamIndicesAtDepth0,
  deref,
  derefKey,
  hasActiveUVar,
  iColKeySame,
  iklit,
  isPolySafeIExpr,
  ityArrow,
  ityBool,
  ityBot,
  ityContainsParamValIndex,
  ityContainsRefine,
  ityMeth,
  ityNothing,
  ityNum,
  ityOpenRec,
  mkRaiseFieldNotFoundIExpr,
  ityRawArray,
  ityRecord,
  ityRef,
  ityRow,
  itySingStr,
  ityStr,
  ityTable,
  ityTop,
  ityTuple,
  mkExactNumVal,
  mkStrConcat,
  mkStrLitAsStr,
  normalizeISchema,
  sameValIndex,
  shiftIExprBvars,
  stripEscapingLocalValIndices,
  substArrowParamsInITy,
  substIKeyDb0,
  substIRowDb0,
  substITyDb0,
  substSkolemsAll,
  substSkolemsITy,
  tyToITy,
  unfoldRefineAll,
  wrapPolyBindersITy,
} from './infer-types';
import {
  applyIPolyApps,
  buildAdtFunctionalUpdateIExpr,
  collectUnionArrowLeaves,
  collectUnionRecordField,
  constrainSub,
  defaultDirectionalAndGeneralize,
  finalizeBindersAvoids,
  flushDeferredPolyDots,
  formatAvailableColsSuffix,
  formatITyForUser,
  formatMissingAdtFieldMsg,
  formatMissingRecordFieldMsg,
  instantiateScheme,
  joinInferTypes,
  joinSurfaceBranchList,
  requireKeyApart,
  requireKeyApartFromSchema,
  toConcreteIfGround,
  unify,
  unwrapMuExpr,
  wrapIPolyLams,
} from './infer-unify';
import {
  Expr,
  GroundTag,
  NumVal,
  PrimName,
  colKeyLit,
  tyArrow,
  tyBool,
  tyNothing,
  tyNum,
  tySingStr,
  tyStr,
  tyTop,
} from './ir';
import { isAValApp, isSAs } from './parse';
import { isSubtype } from './types';
import { floatToBits } from './wire';

export function tryResolveModuleExprChain(
  e0: A.Expr,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv
): { modName: string; mod: ModuleExports } | undefined {
  const e = unwrapParens(e0);
  if (A.isSId(e) && !A.isSUnderscore(e.id) && lookupLocal(e.id.toname(), ctx) === undefined) {
    const nm = e.id.toname();
    const mod = scope.modules.get(nm);
    if (mod !== undefined) {
      return { modName: nm, mod };
    }
    return undefined;
  }
  if (A.isSDot(e)) {
    const parent = tryResolveModuleExprChain(e.obj, ctx, scope);
    if (parent !== undefined) {
      const sub = parent.mod.modules.get(e.field);
      if (sub !== undefined) {
        return { modName: `${parent.modName}.${e.field}`, mod: sub };
      }
    }
  }
  return undefined;
}

export function hasLiteralInferContentTrue(srcAst: A.Expr): boolean {
  const u = unwrapParens(srcAst);
  if (!A.isSApp(u) || u.args.length === 0) return false;
  const lastArg = unwrapParens(u.args[u.args.length - 1]);
  if (!A.isSObj(lastArg)) return false;
  for (const f of lastArg.fields) {
    if (A.isSDataField(f) && f.name === 'infer-content') {
      const v = unwrapParens(f.value);
      if (A.isSBool(v) && v.b === true) return true;
    }
  }
  return false;
}

export function inferDotAccess(st: InferContext, 
  loc: Loc,
  objAst: A.Expr,
  field: string,
  explicitTyArgs: readonly ITy[] | undefined,
  callArgs: readonly A.Expr[] | undefined,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number,
  expectedTy?: ITy
): { iexpr: IExpr; ty: ITy } {
  const unwrappedObj = unwrapParens(objAst);
  const modChain = tryResolveModuleExprChain(unwrappedObj, ctx, scope);
  if (modChain !== undefined) {
    const { modName, mod } = modChain;
    const subMod = mod.modules.get(field);
    if (subMod !== undefined && callArgs === undefined && (explicitTyArgs === undefined || explicitTyArgs.length === 0)) {
      return inferModuleRecordExpr(st, subMod, level, loc);
    }
    const valRef = mod.values.get(field);
    if (valRef) {
      if (valRef.kind === 'internal-prim') {
        if (explicitTyArgs !== undefined && explicitTyArgs.length > 0) {
          throw new StaticTypeError(
            `Internal primitive '${valRef.primName}' cannot be type-instantiated or used as a first-class value`,
            loc
          );
        }
        if (callArgs === undefined) {
          throw new StaticTypeError(
            `Internal primitive '${valRef.primName}' cannot be used as a first-class value`,
            loc
          );
        }
        const bEntry = lookupBuiltinPrim(valRef.primName)!;
        return inferBuiltinCall(st, loc, valRef.primName, bEntry, callArgs, ctx, scope, level);
      }
      if (
        field === 'table-from-column' &&
        callArgs !== undefined &&
        callArgs.length === 2 &&
        (explicitTyArgs === undefined || explicitTyArgs.length === 0)
      ) {
        const maybeStatic = tryInferStaticTableFromColumn(st, loc, callArgs, ctx, scope, level);
        if (maybeStatic !== undefined) return maybeStatic;
      }
      const { iexpr: memberIr, ty: memberTy } = inferGlobalRefExpr(st, valRef, level, loc, explicitTyArgs);
      if (callArgs !== undefined) {
        return finishAppOnInferredFn(st, loc, memberIr, memberTy, callArgs, ctx, scope, level, expectedTy, `${modName}.${field}`);
      }
      return { iexpr: memberIr, ty: memberTy };
    }
    if (mod.types.has(field)) {
      throw new StaticTypeError(`Module '${modName}' provides '${field}' as a type, not a value`, loc);
    }
    if (!A.isSId(unwrappedObj) || !scope.values.has(modName)) {
      throw new StaticTypeError(`Module '${modName}' does not provide '${field}'`, loc);
    }
  }

  const { iexpr: rawObjIr, ty: rawObjTy } = inferExpr(st, objAst, ctx, scope, level);
  const { ir: objIr, ty: objTy } = unwrapMuExpr(rawObjIr, rawObjTy, loc);
  let dObj = unfoldRefineAll(objTy);

  if (dObj.tag === 'uvar' && dObj.generalizedParamId === undefined) {
    if (
      callArgs !== undefined &&
      (isTableExclusiveMethod(field) ||
        (field === 'filter' && callArgs.length === 1 && isRowIndexingLam(callArgs[0])))
    ) {
      unify(st, dObj, ityTable({ entries: [], tail: freshRUVar(st, dObj.level), ordered: false }), loc);
      dObj = deref(dObj);
    }
  }

  if (dObj.tag === 'uvar' && dObj.generalizedParamId === undefined) {
    let dictAdtId = -1;
    let colorAdtId = -1;
    if (field === 'keys-list' || field === 'keys-list-now' || field === 'get-value-now' || field === 'items') {
      for (let ai = 0; ai < st.adts.length; ai++) {
        if (st.adts[ai].name === 'AnyStringDict' && st.adts[ai].methods.has(field)) {
          dictAdtId = ai;
          break;
        }
      }
    } else if (
      callArgs !== undefined &&
      !field.startsWith('_') &&
      field !== 'length' &&
      field !== 'get' &&
      field !== 'set' &&
      field !== 'remove' &&
      field !== 'member' &&
      field !== 'size' &&
      field !== 'add' &&
      field !== 'fold' &&
      field !== 'filter' &&
      field !== 'find' &&
      field !== 'pick' &&
      field !== 'push' &&
      field !== 'last' &&
      field !== 'all' &&
      field !== 'any' &&
      field !== 'display' &&
      field !== 'react' &&
      field !== 'draw'
    ) {
      const matchedMethodAdts = new Set<number>();
      for (const tEntry of scope.types.values()) {
        if (tEntry.kind === 'adt') {
          const m = st.adts[tEntry.adtId];
          if (m && (m.methods.has(field) || (m.name === 'Array' && field === 'sort-nums'))) {
            matchedMethodAdts.add(tEntry.adtId);
          }
        }
      }
      if (matchedMethodAdts.size === 1) {
        const aid = [...matchedMethodAdts][0];
        const uLvl = dObj.level;
        const pArgs = st.adts[aid].paramIds.map(() => freshUVar(st, uLvl));
        unify(st, dObj, makeAdtITy(st, aid, pArgs), loc);
        dObj = deref(dObj);
      }
    }
    if (dObj.tag === 'uvar' && dObj.generalizedParamId === undefined) {
      if (dictAdtId >= 0) {
        unify(st, dObj, makeAdtITy(st, dictAdtId, [freshUVar(st, dObj.level)]), loc);
        dObj = deref(dObj);
      } else if (
        callArgs === undefined &&
        field !== 'x' &&
        field !== 'y' &&
        field !== 'value' &&
        field !== 'name' &&
        field !== 'id' &&
        field !== 'first' &&
        field !== 'rest' &&
        field !== 'prefix' &&
        field !== 'suffix' &&
        field !== 'action' &&
        field !== 'key'
      ) {
        const matchedAdts = new Set<number>();
        for (const tEntry of scope.types.values()) {
          if (tEntry.kind === 'adt') {
            const m = st.adts[tEntry.adtId];
            if (
              m &&
              m.variants.length === 1 &&
              m.paramIds.length === 0 &&
              m.variantFieldITys.length === 1 &&
              m.variantFieldITys[0].some((vf) => vf.name === field)
            ) {
              matchedAdts.add(tEntry.adtId);
            }
          }
        }
        if (matchedAdts.size === 0 && (field === 'red' || field === 'green' || field === 'blue' || field === 'alpha')) {
          for (let ai = 0; ai < st.adts.length; ai++) {
            if (st.adts[ai].name === 'Color' && st.adts[ai].variants.length === 1 && st.adts[ai].paramIds.length === 0) {
              matchedAdts.add(ai);
              break;
            }
          }
        }
        if (matchedAdts.size === 1) {
          colorAdtId = [...matchedAdts][0];
        }
      }
      if (dObj.tag === 'uvar' && dObj.generalizedParamId === undefined) {
        if (colorAdtId >= 0) {
          unify(st, dObj, makeAdtITy(st, colorAdtId, []), loc);
          dObj = deref(dObj);
        } else {
          let anyAdtHasField = false;
          if (callArgs === undefined && (explicitTyArgs === undefined || explicitTyArgs.length === 0)) {
            for (const tEntry of scope.types.values()) {
              if (tEntry.kind === 'adt') {
                const m = st.adts[tEntry.adtId];
                if (
                  m &&
                  !m.methods.has(field) &&
                  m.variantFieldITys.some((vfs) => vfs.some((vf) => vf.name === field))
                ) {
                  anyAdtHasField = true;
                  break;
                }
              }
            }
          }
          if (anyAdtHasField) {
            if (!dObj.deferredDotFields) {
              dObj.deferredDotFields = new Map();
            }
            let existing = dObj.deferredDotFields.get(field);
            if (!existing) {
              existing = { ty: freshUVar(st, dObj.level), loc };
              dObj.deferredDotFields.set(field, existing);
            }
            const ddNode: Extract<IExpr, { tag: 'ideferred_dot' }> = {
              tag: 'ideferred_dot',
              expr: objIr,
              objTy: dObj,
              field,
              resTy: existing.ty,
              loc,
            };
            st.deferredDotNodes.push(ddNode);
            return { iexpr: ddNode, ty: existing.ty };
          }
          if (explicitTyArgs && explicitTyArgs.length > 0) {
            const inferredCallArgs = callArgs
              ? callArgs.map((ca) => {
                  const r = inferExpr(st, ca, ctx, scope, level);
                  return { ir: r.iexpr, ty: r.ty, loc: ca.l };
                })
              : undefined;
            const resTy = freshUVar(st, level);
            if (expectedTy !== undefined && callArgs !== undefined) {
              constrainSub(st, resTy, expectedTy, loc);
            }
            const dpdNode: Extract<IExpr, { tag: 'ideferred_poly_dot' }> = {
              tag: 'ideferred_poly_dot',
              expr: objIr,
              objTy: dObj,
              field,
              explicitTyArgs,
              callArgs: inferredCallArgs,
              resTy,
              level,
              loc,
            };
            st.deferredPolyDotNodes.push(dpdNode);
            return { iexpr: dpdNode, ty: resTy };
          }
          const fTy = freshUVar(st, dObj.level);
          const rTail = freshRUVar(st, dObj.level, [iklit(field)]);
          const openTy = ityOpenRec({
            entries: [{ key: iklit(field), ty: fTy }],
            tail: rTail,
            ordered: false,
          });
          unify(st, dObj, openTy, loc);
          dObj = deref(dObj);
        }
      }
    }
  }

  if (dObj.tag === 'record') {
    const rf = dObj.fields.find((x) => x.name === field);
    if (!rf) {
      throw new StaticTypeError(
        formatMissingRecordFieldMsg(dObj.fields.map((x) => x.name), field),
        loc
      );
    }
    const drf = deref(rf.ty);
    const isMeth = drf.tag === 'meth';
    const baseResTy = isMeth ? drf.fnTy : drf;
    const baseProjIr: IExpr = {
      tag: 'iget_field',
      expr: objIr,
      recTy: dObj,
      field,
      resTy: baseResTy,
      eraseMeth: isMeth,
      loc,
    };
    const { ir: projIr, ty: curTy } = instantiateFieldForallIfNeeded(st, 
      baseProjIr,
      baseResTy,
      field,
      explicitTyArgs,
      level,
      loc
    );
    if (callArgs !== undefined) {
      return finishAppOnInferredFn(st, loc, projIr, curTy, callArgs, ctx, scope, level, expectedTy, field);
    }
    return { iexpr: projIr, ty: curTy };
  }

  if (dObj.tag === 'open_rec') {
    const ns = normalizeISchema(dObj.schema);
    let fEntry = lookupISchemaEntry(ns, iklit(field));
    if (!fEntry && ns.tail.tag === 'ruvar' && ns.tail.generalizedParamId === undefined) {
      for (const av of ns.tail.avoid) requireKeyApart(st, iklit(field), av, loc);
      const fTy = freshUVar(st, ns.tail.level);
      const nextR = freshRUVar(st, ns.tail.level, [...ns.tail.avoid, iklit(field)]);
      ns.tail.linkSchema = {
        entries: [{ key: iklit(field), ty: fTy }],
        tail: nextR,
        ordered: false,
      };
      fEntry = { key: iklit(field), ty: fTy };
    }
    if (!fEntry) {
      const openNames = ns.entries
        .map((e) => derefKey(e.key))
        .filter((k): k is Extract<IColKey, { tag: 'klit' }> => k.tag === 'klit')
        .map((k) => k.name);
      throw new StaticTypeError(formatMissingRecordFieldMsg(openNames, field), loc);
    }
    const drf = deref(fEntry.ty);
    const isMeth = drf.tag === 'meth';
    const baseResTy = isMeth ? drf.fnTy : drf;
    const baseProjIr: IExpr = {
      tag: 'iget_field',
      expr: objIr,
      recTy: dObj,
      field,
      resTy: baseResTy,
      eraseMeth: isMeth,
      loc,
    };
    const { ir: projIr, ty: curTy } = instantiateFieldForallIfNeeded(st, 
      baseProjIr,
      baseResTy,
      field,
      explicitTyArgs,
      level,
      loc
    );
    if (callArgs !== undefined) {
      return finishAppOnInferredFn(st, loc, projIr, curTy, callArgs, ctx, scope, level, expectedTy, field);
    }
    return { iexpr: projIr, ty: curTy };
  }

  if (dObj.tag === 'row') {
    if (explicitTyArgs && explicitTyArgs.length > 0) {
      throw new StaticTypeError(`Row method '${field}' does not take type arguments`, loc);
    }
    return inferRowMethodAccess(st, loc, objIr, dObj, field, callArgs, ctx, scope, level);
  }

  if (dObj.tag === 'table') {
    if (explicitTyArgs && explicitTyArgs.length > 0) {
      throw new StaticTypeError(`Table method '${field}' does not take type arguments`, loc);
    }
    return inferTableMethodAccess(st, loc, objIr, dObj, field, callArgs, ctx, scope, level);
  }

  if (dObj.tag === 'data') {
    const meta = st.adts[dObj.adtId];
    if (meta.name === 'List' && (field === 'sort' || field === 'stable-sort') && dObj.args.length === 1) {
      const elemTy = deref(dObj.args[0].ty);
      const helperName = elemTy.tag === 'num' ? 'sort-nums' : (elemTy.tag === 'str' || elemTy.tag === 'sing_str') ? 'sort-strs' : undefined;
      if (helperName !== undefined) {
        const listsMod = getLoadedTroveWithDep(st, 'lists');
        const sortRef = listsMod?.values.get(helperName);
        if (sortRef && sortRef.kind === 'def') {
          const targetListTy = makeAdtITy(st, dObj.adtId, [elemTy.tag === 'num' ? ityNum : ityStr]);
          const coercedObj: IExpr = { tag: 'iascribe', expr: objIr, targetTy: targetListTy, loc };
          if (callArgs !== undefined) {
            if (callArgs.length !== 0) {
              throw new StaticTypeError(`Method '${field}' expects 0 arguments, got ${callArgs.length}`, loc);
            }
            const { iexpr: fnIr } = inferGlobalRefExpr(st, sortRef, level, loc);
            return {
              iexpr: {
                tag: 'iapp',
                fn: fnIr,
                fnParamTys: [targetListTy],
                fnRetTy: targetListTy,
                args: [coercedObj],
                loc,
              },
              ty: targetListTy,
            };
          }
          const { iexpr: fnIr } = inferGlobalRefExpr(st, sortRef, level, loc);
          return {
            iexpr: {
              tag: 'ilet',
              ty: targetListTy,
              val: coercedObj,
              body: {
                tag: 'ilam',
                params: [],
                retTy: targetListTy,
                body: {
                  tag: 'iapp',
                  fn: fnIr,
                  fnParamTys: [targetListTy],
                  fnRetTy: targetListTy,
                  args: [{ tag: 'ibvar', idx: 0, ty: targetListTy, loc }],
                  loc,
                },
                loc,
              },
              loc,
            },
            ty: ityArrow([], targetListTy),
          };
        }
      }
    }

    if (meta.name === 'Array' && field === 'sort-nums' && dObj.args.length === 1) {
      const arraysMod = getLoadedTroveWithDep(st, 'arrays');
      const troveArrType = arraysMod?.types.get('Array');
      const sortRef = arraysMod?.values.get('array-sort-nums');
      if (
        troveArrType &&
        troveArrType.kind === 'adt' &&
        troveArrType.adtId === dObj.adtId &&
        sortRef &&
        sortRef.kind === 'def'
      ) {
        if (explicitTyArgs && explicitTyArgs.length > 0) {
          throw new StaticTypeError(`Method 'sort-nums' does not take type arguments`, loc);
        }
        unify(st, dObj.args[0].ty, ityNum, loc);
        const targetArrTy = makeAdtITy(st, dObj.adtId, [ityNum]);
        const coercedObj: IExpr = { tag: 'iascribe', expr: objIr, targetTy: targetArrTy, loc };
        const { iexpr: fnIr } = inferGlobalRefExpr(st, sortRef, level, loc);
        if (callArgs !== undefined) {
          if (callArgs.length !== 1) {
            throw new StaticTypeError(`Method 'sort-nums' expects 1 argument, got ${callArgs.length}`, loc);
          }
          const { iexpr: ascRaw, ty: ascTy } = inferExpr(st, callArgs[0], ctx, scope, level, ityBool);
          constrainSub(st, ascTy, ityBool, callArgs[0].l);
          const ascIr: IExpr = { tag: 'iascribe', expr: ascRaw, targetTy: ityBool, loc: callArgs[0].l };
          return {
            iexpr: {
              tag: 'iapp',
              fn: fnIr,
              fnParamTys: [targetArrTy, ityBool],
              fnRetTy: targetArrTy,
              args: [coercedObj, ascIr],
              loc,
            },
            ty: targetArrTy,
          };
        }
        return {
          iexpr: {
            tag: 'ilet',
            ty: targetArrTy,
            val: coercedObj,
            body: {
              tag: 'ilam',
              params: [ityBool],
              retTy: targetArrTy,
              body: {
                tag: 'iapp',
                fn: fnIr,
                fnParamTys: [targetArrTy, ityBool],
                fnRetTy: targetArrTy,
                args: [
                  { tag: 'ibvar', idx: 1, ty: targetArrTy, loc },
                  { tag: 'ibvar', idx: 0, ty: ityBool, loc },
                ],
                loc,
              },
              loc,
            },
            loc,
          },
          ty: ityArrow([ityBool], targetArrTy),
        };
      }
    }

    const mInfo = meta.methods.get(field);
    if (mInfo !== undefined) {
      return inferAdtMethodProjection(st, 
        objIr,
        dObj.adtId,
        dObj.args,
        mInfo,
        explicitTyArgs,
        callArgs,
        ctx,
        scope,
        level,
        loc,
        expectedTy
      );
    }

    if (explicitTyArgs && explicitTyArgs.length > 0) {
      throw new StaticTypeError(`Field '${field}' on '${meta.name}' does not take type arguments`, loc);
    }

    const map = new Map<number, ITy>();
    for (let i = 0; i < meta.paramIds.length; i++) {
      map.set(meta.paramIds[i], dObj.args[i].ty);
    }
    const matchingBranches: ICasesBranch[] = [];
    let joinedFieldTy: ITy | undefined = undefined;
    for (let vIdx = 0; vIdx < meta.variantFieldITys.length; vIdx++) {
      const vFields = meta.variantFieldITys[vIdx];
      const fPos = vFields.findIndex((vf) => vf.name === field);
      if (fPos >= 0) {
        const instFTy = substSkolemsITy(map, vFields[fPos].ty);
        joinedFieldTy = joinedFieldTy === undefined ? instFTy : joinInferTypes(st, joinedFieldTy, instFTy, loc);
        matchingBranches.push({
          varIdx: vIdx,
          body: { tag: 'ibvar', idx: fPos, ty: instFTy, loc },
        });
      }
    }
    if (matchingBranches.length === 0 || joinedFieldTy === undefined) {
      throw new StaticTypeError(formatMissingAdtFieldMsg(meta, field), loc);
    }
    const allCovered = matchingBranches.length === meta.variants.length;
    const elseBr: IExpr | undefined = allCovered
      ? undefined
      : mkRaiseFieldNotFoundIExpr(field, loc);
    const projIr: IExpr = {
      tag: 'icases',
      adtId: dObj.adtId,
      tyArgs: dObj.args.map((a) => a.ty),
      scrutExpectedTy: dObj,
      retTy: joinedFieldTy,
      scrut: objIr,
      branches: matchingBranches,
      elseBranch: elseBr,
      loc,
    };
    if (callArgs !== undefined) {
      return finishAppOnInferredFn(st, loc, projIr, joinedFieldTy, callArgs, ctx, scope, level, expectedTy);
    }
    return { iexpr: projIr, ty: joinedFieldTy };
  }

  if (dObj.tag === 'union') {
    const uFieldTy = collectUnionRecordField(st, dObj, field, loc);
    if (uFieldTy !== undefined) {
      const duField = deref(uFieldTy);
      const coercedRecTy = ityOpenRec({
        entries: [{ key: iklit(field), ty: duField }],
        tail: { tag: 'closed' },
        ordered: false,
      });
      const baseProjIr: IExpr = {
        tag: 'iget_field',
        expr: { tag: 'iascribe', expr: objIr, targetTy: coercedRecTy, loc },
        recTy: coercedRecTy,
        field,
        resTy: duField,
        eraseMeth: false,
        loc,
      };
      const { ir: projIr, ty: curTy } = instantiateFieldForallIfNeeded(st, 
        baseProjIr,
        duField,
        field,
        explicitTyArgs,
        level,
        loc
      );
      if (callArgs !== undefined) {
        return finishAppOnInferredFn(st, loc, projIr, curTy, callArgs, ctx, scope, level, expectedTy, field);
      }
      return { iexpr: projIr, ty: curTy };
    }
  }

  throw new StaticTypeError(
    `Cannot access field '${field}' on non-object value of type ${formatITyForUser(st, dObj)}`,
    loc
  );
}

export function isDeferredLamArg(arg: A.Expr): boolean {
  const u = unwrapParens(arg);
  if (curryUnderscoreExpr(u) !== undefined) return true;
  if (!A.isSLam(u)) return false;
  return u.args.some((b) => A.isSBind(b) && A.isABlank(b.ann));
}

function isKeyStageParamTy(t: ITy): boolean {
  const dt = deref(t);
  if (dt.tag === 'sing_str') return true;
  if (dt.tag === 'tuple') return dt.elems.some(isKeyStageParamTy);
  if (dt.tag === 'record') return dt.fields.some((f) => isKeyStageParamTy(f.ty));
  return false;
}

export function inferCallArgsWithDeferredLams(st: InferContext, 
  args: readonly A.Expr[],
  paramTys: readonly ITy[],
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number,
  afterKeyStage?: () => void,
  calleeName?: string
): IExpr[] {
  const out: IExpr[] = new Array(args.length);
  const keyStage: number[] = [];
  const midStage: number[] = [];
  const deferred: number[] = [];
  for (let i = 0; i < args.length; i++) {
    if (isDeferredLamArg(args[i])) {
      deferred.push(i);
    } else if (isKeyStageParamTy(paramTys[i])) {
      keyStage.push(i);
    } else {
      midStage.push(i);
    }
  }
  const inferAndInstArg = (i: number): void => {
    const pDeref = deref(paramTys[i]);
    const pIsForall =
      pDeref.tag === 'forall_skolem' ||
      pDeref.tag === 'forall_db' ||
      pDeref.tag === 'forall_key_skolem' ||
      pDeref.tag === 'forall_key_db' ||
      pDeref.tag === 'forall_row_skolem' ||
      pDeref.tag === 'forall_row_db';
    let { iexpr, ty } = inferExpr(st, args[i], ctx, scope, level, paramTys[i]);
    if (!pIsForall) {
      const inst = instantiateFieldForallIfNeeded(st, iexpr, ty, '<arg>', undefined, level, args[i].l);
      iexpr = inst.ir;
      ty = inst.ty;
    }
    const argCtxLabel = calleeName
      ? `in argument ${i + 1} of '${calleeName}'`
      : `in argument ${i + 1}`;
    withDiagContext(st, argCtxLabel, () => {
      constrainSub(st, ty, paramTys[i], args[i].l);
    });
    out[i] = iexpr;
  };
  for (const i of keyStage) {
    inferAndInstArg(i);
  }
  afterKeyStage?.();
  for (const i of midStage) {
    inferAndInstArg(i);
  }
  for (const i of deferred) {
    inferAndInstArg(i);
  }
  return out;
}

function tryExtractImmutableValIndex(
  st: InferContext,
  argAst0: A.Expr,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number
): IValIndex | undefined {
  const u = unwrapParens(argAst0);
  if (A.isSId(u) && !A.isSUnderscore(u.id)) {
    const nm = u.id.toname();
    const locHit = lookupLocal(nm, ctx);
    if (locHit !== undefined) {
      if (locHit.refKind !== undefined) return undefined;
      const entry = ctx[locHit.idx];
      if (entry.symId === undefined) {
        entry.symId = freshSkolemId(st);
      }
      return {
        kind: 'local',
        symId: entry.symId,
        level: entry.bindLevel ?? level,
        label: nm,
      };
    }
    const gRef = scope.values.get(nm);
    if (
      gRef !== undefined &&
      gRef.kind !== 'internal-prim' &&
      !(gRef.kind === 'topref' && gRef.mutable)
    ) {
      return {
        kind: 'global',
        defIdx: gRef.defIdx,
        derefTopRef: gRef.kind === 'topref',
        label: nm,
      };
    }
    return undefined;
  }
  if (A.isSDot(u)) {
    const modChain = tryResolveModuleExprChain(u.obj, ctx, scope);
    if (modChain !== undefined) {
      const gRef = modChain.mod.values.get(u.field);
      if (
        gRef !== undefined &&
        gRef.kind !== 'internal-prim' &&
        !(gRef.kind === 'topref' && gRef.mutable)
      ) {
        return {
          kind: 'global',
          defIdx: gRef.defIdx,
          derefTopRef: gRef.kind === 'topref',
          label: `${modChain.modName}.${u.field}`,
        };
      }
    }
  }
  return undefined;
}

function inferDependentTelescopeCall(
  st: InferContext,
  loc: Loc,
  fnIr: IExpr,
  dFn: Extract<ITy, { tag: 'arrow' }>,
  args: readonly A.Expr[],
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number,
  calleeName?: string
): { iexpr: IExpr; ty: ITy } {
  const n = args.length;
  const referencedByLaterParam = new Set<number>();
  for (let j = 1; j < n; j++) {
    const s = new Set<number>();
    collectReferencedParamIndicesAtDepth0(dFn.params[j], s, 0);
    for (const idx of s) {
      if (idx >= 0 && idx < j) referencedByLaterParam.add(idx);
    }
  }
  let lastNeededAnfArg = -1;
  for (let i = 0; i < n; i++) {
    if (
      referencedByLaterParam.has(i) &&
      tryExtractImmutableValIndex(st, args[i], ctx, scope, level) === undefined
    ) {
      lastNeededAnfArg = i;
    }
  }

  let curCtx: LocalEntry[] = [...ctx];
  const letBindings: { ty: ITy; valIr: IExpr; loc: Loc; symId?: number }[] = [];
  let fnLetIdx = -1;
  if (lastNeededAnfArg >= 0 && !isPolySafeIExpr(fnIr)) {
    fnLetIdx = letBindings.length;
    letBindings.push({ ty: dFn, valIr: fnIr, loc });
    curCtx = [{ name: null, scheme: { binders: [], bodyTy: dFn }, shadowedInFrame: false }, ...curCtx];
  }

  const actuals: (IValIndex | null)[] = new Array(n).fill(null);
  const tempSymIds = new Set<number>();
  const instParamTys: ITy[] = new Array(n);
  const argLetIdx: number[] = new Array(n).fill(-1);
  const nonAnfArgIrs: (IExpr | undefined)[] = new Array(n);
  const letCountAtArg: number[] = new Array(n).fill(0);

  for (let i = 0; i < n; i++) {
    const pTy = i === 0 ? dFn.params[0] : substArrowParamsInITy(dFn.params[i], actuals, 0);
    instParamTys[i] = pTy;
    const pDeref = deref(pTy);
    const pIsForall =
      pDeref.tag === 'forall_skolem' ||
      pDeref.tag === 'forall_db' ||
      pDeref.tag === 'forall_key_skolem' ||
      pDeref.tag === 'forall_key_db' ||
      pDeref.tag === 'forall_row_skolem' ||
      pDeref.tag === 'forall_row_db';
    let { iexpr: aIr, ty: aTy } = inferExpr(st, args[i], curCtx, scope, level, pTy);
    if (!pIsForall) {
      const inst = instantiateFieldForallIfNeeded(st, aIr, aTy, '<arg>', undefined, level, args[i].l);
      aIr = inst.ir;
      aTy = inst.ty;
    }
    const argCtxLabel = calleeName
      ? `in argument ${i + 1} of '${calleeName}'`
      : `in argument ${i + 1}`;
    withDiagContext(st, argCtxLabel, () => {
      constrainSub(st, aTy, pTy, args[i].l);
    });

    const immIdx = tryExtractImmutableValIndex(st, args[i], curCtx, scope, level);
    if (immIdx !== undefined) {
      actuals[i] = immIdx;
      if (i <= lastNeededAnfArg && !isPolySafeIExpr(aIr)) {
        argLetIdx[i] = letBindings.length;
        letBindings.push({ ty: pTy, valIr: aIr, loc: args[i].l });
        curCtx = [
          {
            name: null,
            scheme: { binders: [], bodyTy: pTy },
            shadowedInFrame: false,
          },
          ...curCtx,
        ];
      } else {
        letCountAtArg[i] = letBindings.length;
        nonAnfArgIrs[i] = aIr;
      }
    } else if (i <= lastNeededAnfArg) {
      const tSym = freshSkolemId(st);
      tempSymIds.add(tSym);
      argLetIdx[i] = letBindings.length;
      letBindings.push({ ty: pTy, valIr: aIr, loc: args[i].l, symId: tSym });
      curCtx = [
        {
          name: null,
          scheme: { binders: [], bodyTy: pTy },
          symId: tSym,
          bindLevel: level,
          shadowedInFrame: false,
        },
        ...curCtx,
      ];
      actuals[i] = { kind: 'local', symId: tSym, level, label: `<arg${i + 1}>` };
    } else {
      const tSym = freshSkolemId(st);
      tempSymIds.add(tSym);
      actuals[i] = { kind: 'local', symId: tSym, level, label: `<arg${i + 1}>` };
      letCountAtArg[i] = letBindings.length;
      nonAnfArgIrs[i] = aIr;
    }
  }

  const totalLets = letBindings.length;
  const finalFnIr: IExpr =
    fnLetIdx >= 0
      ? { tag: 'ibvar', idx: totalLets - 1 - fnLetIdx, ty: dFn, loc }
      : totalLets > 0
        ? shiftIExprBvars(st, fnIr, totalLets, 0)
        : fnIr;

  const finalArgIrs: IExpr[] = new Array(n);
  for (let i = 0; i < n; i++) {
    if (argLetIdx[i] >= 0) {
      finalArgIrs[i] = {
        tag: 'ibvar',
        idx: totalLets - 1 - argLetIdx[i],
        ty: instParamTys[i],
        loc: args[i].l,
      };
    } else {
      const shiftBy = totalLets - letCountAtArg[i];
      finalArgIrs[i] = shiftBy > 0 ? shiftIExprBvars(st, nonAnfArgIrs[i]!, shiftBy, 0) : nonAnfArgIrs[i]!;
    }
  }

  let callRetTy = substArrowParamsInITy(dFn.ret, actuals, 0);
  if (tempSymIds.size > 0) {
    callRetTy = stripEscapingLocalValIndices(callRetTy, Infinity, tempSymIds, 'cov');
  }

  let outIr: IExpr = {
    tag: 'iapp',
    fn: finalFnIr,
    fnParamTys: instParamTys,
    fnRetTy: callRetTy,
    args: finalArgIrs,
    loc,
  };
  for (let k = totalLets - 1; k >= 0; k--) {
    outIr = {
      tag: 'ilet',
      ty: letBindings[k].ty,
      val: letBindings[k].valIr,
      body: outIr,
      loc: letBindings[k].loc,
      binderMeta: { name: null, symId: letBindings[k].symId },
    };
  }
  return { iexpr: outIr, ty: callRetTy };
}

export function finishAppOnInferredFn(
  st: InferContext,
  loc: Loc,
  fnIr0: IExpr,
  fnTy0: ITy,
  args: readonly A.Expr[],
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number,
  expectedTy?: ITy,
  calleeName?: string
): { iexpr: IExpr; ty: ITy } {
  let fnIr = fnIr0;
  let fnTy = fnTy0;
  while (true) {
    const dc = deref(fnTy);
    if (dc.tag === 'forall_skolem') {
      const uv = freshUVar(st, level);
      fnTy = substSkolemsITy(new Map([[dc.paramId, uv]]), dc.body);
      fnIr = { tag: 'ityapp', expr: fnIr, argTy: uv, resTy: fnTy, loc };
    } else if (dc.tag === 'forall_db') {
      const uv = freshUVar(st, level);
      fnTy = substITyDb0(uv, dc.body, 0);
      fnIr = { tag: 'ityapp', expr: fnIr, argTy: uv, resTy: fnTy, loc };
    } else if (dc.tag === 'forall_key_skolem') {
      const kv = freshKUVar(st, level, dc.avoid);
      fnTy = substSkolemsAll({ ty: new Map(), key: new Map([[dc.paramId, kv]]), row: new Map() }, dc.body);
      fnIr = { tag: 'ikeyapp', expr: fnIr, argKey: kv, avoid: dc.avoid, resTy: fnTy, loc };
    } else if (dc.tag === 'forall_key_db') {
      const kv = freshKUVar(st, level, dc.avoid);
      fnTy = substIKeyDb0(kv, dc.body, 0);
      fnIr = { tag: 'ikeyapp', expr: fnIr, argKey: kv, avoid: dc.avoid, resTy: fnTy, loc };
    } else if (dc.tag === 'forall_row_skolem') {
      const rv = freshRUVar(st, level, dc.avoid);
      const rSch: ISchema = { entries: [], tail: rv, ordered: false };
      fnTy = substSkolemsAll({ ty: new Map(), key: new Map(), row: new Map([[dc.paramId, rSch]]) }, dc.body);
      fnIr = { tag: 'irowapp', expr: fnIr, argSchema: rSch, avoid: dc.avoid, resTy: fnTy, loc };
    } else if (dc.tag === 'forall_row_db') {
      const rv = freshRUVar(st, level, dc.avoid);
      const rSch: ISchema = { entries: [], tail: rv, ordered: false };
      fnTy = substIRowDb0(rSch, dc.body, 0, 0, 0);
      fnIr = { tag: 'irowapp', expr: fnIr, argSchema: rSch, avoid: dc.avoid, resTy: fnTy, loc };
    } else {
      break;
    }
  }
  const dFn = unfoldRefineAll(fnTy);
  if (dFn.tag === 'arrow') {
    if (dFn.params.length !== args.length) {
      const fnLabel = calleeName ? `Function '${calleeName}'` : 'Function';
      const expWords = dFn.params.length === 1 ? '1 argument' : `${dFn.params.length} arguments`;
      throw new StaticTypeError(
        `${fnLabel} expects ${expWords}, got ${args.length}`,
        loc
      );
    }
    if (dFn.params.some((p) => ityContainsParamValIndex(p, 0)) || ityContainsParamValIndex(dFn.ret, 0)) {
      return inferDependentTelescopeCall(st, loc, fnIr, dFn, args, ctx, scope, level, calleeName);
    }
    const argIrs = inferCallArgsWithDeferredLams(st, 
      args,
      dFn.params,
      ctx,
      scope,
      level,
      () => {
        if (expectedTy !== undefined && hasActiveUVar(dFn.ret)) {
          const dExp = deref(expectedTy);
          if (dExp.tag === 'refine') {
            const dRet = deref(dFn.ret);
            if (dRet.tag === 'refine') {
              let curExp: ITy = dExp;
              while (curExp.tag === 'refine' && curExp.refineId !== dRet.refineId) {
                curExp = deref(curExp.unfolded);
              }
              if (curExp.tag === 'refine') {
                constrainSub(st, dFn.ret, curExp, loc);
              }
            } else if (dRet.tag !== 'uvar') {
              constrainSub(st, dFn.ret, unfoldRefineAll(dExp), loc);
            }
          } else {
            constrainSub(st, dFn.ret, expectedTy, loc);
          }
        }
      },
      calleeName
    );
    return {
      iexpr: { tag: 'iapp', fn: fnIr, fnParamTys: dFn.params, fnRetTy: dFn.ret, args: argIrs, loc },
      ty: dFn.ret,
    };
  }
  if (dFn.tag === 'uvar' && dFn.generalizedParamId === undefined) {
    const paramTys: ITy[] = args.map(() => freshUVar(st, level));
    const retTy: ITy = expectedTy ?? freshUVar(st, level);
    unify(st, dFn, ityArrow(paramTys, retTy), loc);
    const argIrs = inferCallArgsWithDeferredLams(st, args, paramTys, ctx, scope, level);
    return {
      iexpr: { tag: 'iapp', fn: fnIr, fnParamTys: paramTys, fnRetTy: retTy, args: argIrs, loc },
      ty: retTy,
    };
  }
  if (dFn.tag === 'bot') {
    const argIrs: IExpr[] = [];
    const paramTys: ITy[] = [];
    for (let i = 0; i < args.length; i++) {
      const { iexpr: aIr, ty: aTy } = inferExpr(st, args[i], ctx, scope, level);
      argIrs.push(aIr);
      paramTys.push(aTy);
    }
    return {
      iexpr: { tag: 'iapp', fn: fnIr, fnParamTys: paramTys, fnRetTy: ityBot, args: argIrs, loc },
      ty: ityBot,
    };
  }
  const cFn = toConcreteIfGround(dFn);
  if (cFn) {
    const leaves = collectUnionArrowLeaves(cFn, args.length);
    if (leaves !== null && leaves.length > 0) {
      const argIrs: IExpr[] = [];
      const argTys: ITy[] = [];
      for (let i = 0; i < args.length; i++) {
        const { iexpr: aIr, ty: aTy } = inferExpr(st, args[i], ctx, scope, level);
        for (const lf of leaves) {
          constrainSub(st, aTy, tyToITy(lf.params[i]), args[i].l);
        }
        argIrs.push(aIr);
        argTys.push(aTy);
      }
      let retJoin = tyToITy(leaves[0].ret);
      for (let j = 1; j < leaves.length; j++) {
        retJoin = joinInferTypes(st, retJoin, tyToITy(leaves[j].ret), loc);
      }
      return {
        iexpr: { tag: 'iapp', fn: fnIr, fnParamTys: argTys, fnRetTy: retJoin, args: argIrs, loc },
        ty: retJoin,
      };
    }
  }
  throw new StaticTypeError(
    `Attempted to call a non-function value of type ${formatITyForUser(st, dFn)}`,
    loc
  );
}

export function tryInferStaticTableFromColumn(st: InferContext, 
  loc: Loc,
  args: readonly A.Expr[],
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number
): { iexpr: IExpr; ty: ITy } | undefined {
  if (args.length !== 2) return undefined;
  const { ir: colIr, ty: colTy } = inferColKeyArg(st, args[0], ctx, scope, level, true);
  const listAdtId = ensureListAdtId(st, loc);
  const valTy = freshUVar(st, level);
  const expLstTy = makeAdtITy(st, listAdtId, [valTy]);
  const { iexpr: lstIr, ty: lstTy } = inferExpr(st, args[1], ctx, scope, level, expLstTy);
  constrainSub(st, lstTy, expLstTy, args[1].l);
  if (colTy.tag === 'sing_str') {
    const resTy = ityTable({
      entries: [{ key: colTy.key, ty: valTy }],
      tail: { tag: 'closed' },
      ordered: true,
    });
    return {
      iexpr: {
        tag: 'itable_helper',
        op: {
          kind: 'one-col-from-list',
          col: colIr,
          colArgTy: colTy,
          valTy,
          listAdtId,
          oneColTblTy: resTy,
          lst: lstIr,
        },
        resTy,
        loc,
      },
      ty: resTy,
    };
  }
  const slushTy = ityTable({
    entries: [],
    tail: { tag: 'slush', ty: valTy },
    ordered: false,
  });
  const colStrIr: IExpr =
    colTy.tag === 'str' ? colIr : { tag: 'iascribe', expr: colIr, targetTy: ityStr, loc: args[0].l };
  return {
    iexpr: {
      tag: 'itable_helper',
      op: {
        kind: 'one-col-from-list',
        col: colStrIr,
        colArgTy: ityStr,
        valTy,
        listAdtId,
        oneColTblTy: slushTy,
        lst: lstIr,
      },
      resTy: slushTy,
      loc,
    },
    ty: slushTy,
  };
}

export type StaticCtorSpecKind =
  | 'list'
  | 'raw-row'
  | 'table-from-columns'
  | 'table-from-rows'
  | 'alt-string-dict';

export interface StaticCtorSpec {
  readonly modName: string;
  readonly exportName: string;
  readonly kind: StaticCtorSpecKind;
}

export const STATIC_CTOR_SPECIALIZATIONS: readonly StaticCtorSpec[] = [
  { modName: 'lists', exportName: 'list', kind: 'list' },
  { modName: 'tables', exportName: 'raw-row', kind: 'raw-row' },
  { modName: 'tables', exportName: 'table-from-columns', kind: 'table-from-columns' },
  { modName: 'tables', exportName: 'table-from-rows', kind: 'table-from-rows' },
  { modName: 'string-dict', exportName: 'string-dict', kind: 'alt-string-dict' },
  { modName: 'string-dict', exportName: 'mutable-string-dict', kind: 'alt-string-dict' },
];

export function matchStaticCtorSpecialization(
  st: InferContext,
  ctorAst: A.Expr,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv
): StaticCtorSpec | undefined {
  const u = unwrapParens(ctorAst);
  for (const spec of STATIC_CTOR_SPECIALIZATIONS) {
    if (isTroveExportedCtor(st, u, spec.modName, spec.exportName, ctx, scope)) {
      return spec;
    }
  }
  return undefined;
}

export function detectCtorOrigin(
  st: InferContext,
  rhsAst: A.Expr,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv
): { readonly modName: string; readonly exportName: string } | undefined {
  const spec = matchStaticCtorSpecialization(st, rhsAst, ctx, scope);
  return spec !== undefined ? { modName: spec.modName, exportName: spec.exportName } : undefined;
}

export function isTroveExportedCtor(st: InferContext, 
  ctorAst: A.Expr,
  modName: string,
  exportName: string,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv
): boolean {
  if (A.isSId(ctorAst) && !A.isSUnderscore(ctorAst.id)) {
    const idNm = ctorAst.id.toname();
    const locHit = lookupLocal(idNm, ctx);
    if (locHit !== undefined) {
      return (
        locHit.ctorOrigin !== undefined &&
        locHit.ctorOrigin.modName === modName &&
        locHit.ctorOrigin.exportName === exportName
      );
    }
    const scopeHit = scope.values.get(idNm);
    if (
      scopeHit !== undefined &&
      (scopeHit.kind === 'def' || scopeHit.kind === 'val') &&
      scopeHit.ctorOrigin !== undefined &&
      scopeHit.ctorOrigin.modName === modName &&
      scopeHit.ctorOrigin.exportName === exportName
    ) {
      return true;
    }
    if (idNm === exportName) {
      const mod = st.compiledTroveModules.get(modName);
      const targetRef = mod?.values.get(exportName);
      return (
        targetRef !== undefined &&
        scopeHit !== undefined &&
        targetRef.kind !== 'internal-prim' &&
        scopeHit.kind !== 'internal-prim' &&
        scopeHit.kind === targetRef.kind &&
        scopeHit.defIdx === targetRef.defIdx
      );
    }
  }
  if (A.isSDot(ctorAst) && ctorAst.field === exportName && A.isSId(unwrapParens(ctorAst.obj))) {
    const mAlias = (unwrapParens(ctorAst.obj) as A.SId).id.toname();
    if (lookupLocal(mAlias, ctx) !== undefined) return false;
    const mod = scope.modules.get(mAlias);
    if (mod === undefined) return false;
    const targetMod = st.compiledTroveModules.get(modName);
    if (targetMod !== undefined) {
      if (mod === targetMod) return true;
      const modRef = mod.values.get(exportName);
      const targetRef = targetMod.values.get(exportName);
      if (
        modRef !== undefined &&
        targetRef !== undefined &&
        modRef.kind !== 'internal-prim' &&
        targetRef.kind !== 'internal-prim' &&
        modRef.kind === targetRef.kind &&
        modRef.defIdx === targetRef.defIdx
      ) {
        return true;
      }
    }
    const modRef = mod.values.get(exportName);
    return (
      modRef !== undefined &&
      (modRef.kind === 'def' || modRef.kind === 'val') &&
      modRef.ctorOrigin !== undefined &&
      modRef.ctorOrigin.modName === modName &&
      modRef.ctorOrigin.exportName === exportName
    );
  }
  return false;
}

export function buildUsingRowLambda(st: InferContext, 
  loc: Loc,
  tblSchema: ISchema,
  binds: readonly A.Bind[],
  bodyAst: A.Expr,
  outerCtx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number,
  expectedBodyTy?: ITy
): { lamIr: IExpr; rowTy: ITy; bodyTy: ITy } {
  let ns = normalizeISchema(tblSchema);
  const rowTy = ityRow({ entries: ns.entries, tail: ns.tail, ordered: false });
  const rowEntry: LocalEntry = { name: null, scheme: { binders: [], bodyTy: rowTy }, shadowedInFrame: false };
  let curCtx: LocalEntry[] = [rowEntry, ...outerCtx];
  const colBindings: { colName: string; colTy: ITy; loc: Loc }[] = [];
  const seenCols = new Set<string>();

  for (let i = 0; i < binds.length; i++) {
    ns = normalizeISchema(tblSchema);
    const b = binds[i];
    if (!A.isSBind(b) || A.isSUnderscore(b.id)) {
      throw new StaticCompileError('bad-using-bind', "Table 'using' clause requires named column bindings", b.l);
    }
    const colName = b.id.toname();
    if (seenCols.has(colName) && !b.shadows) {
      throw new StaticCompileError('duplicate-binding', `Duplicate column '${colName}' in using clause`, b.l);
    }
    seenCols.add(colName);
    const hit = lookupISchemaEntry(ns, iklit(colName));
    let cellTy: ITy;
    if (hit !== undefined) {
      cellTy = hit.ty;
    } else if (ns.tail.tag === 'ruvar' && ns.tail.generalizedParamId === undefined) {
      for (const av of ns.tail.avoid) requireKeyApart(st, iklit(colName), av, b.l);
      const fTy = freshUVar(st, ns.tail.level);
      const nextR = freshRUVar(st, ns.tail.level, [...ns.tail.avoid, iklit(colName)], ns.tail);
      ns.tail.linkSchema = {
        entries: [{ key: iklit(colName), ty: fTy }],
        tail: nextR,
        ordered: false,
      };
      cellTy = fTy;
    } else if (ns.tail.tag === 'slush') {
      cellTy = schemaJoinAllCols(st, ns, b.l);
    } else {
      throw new StaticTypeError(`Table does not have column '${colName}'${formatAvailableColsSuffix(ns)}`, b.l, 'missing-column');
    }
    if (!A.isABlank(b.ann)) {
      const annTy = resolveAnn(st, b.ann, scope, level, curCtx, false, true);
      constrainSub(st, cellTy, annTy, b.l);
      cellTy = annTy;
    }
    colBindings.push({ colName, colTy: cellTy, loc: b.l });
    curCtx = [{ name: colName, scheme: { binders: [], bodyTy: cellTy }, shadowedInFrame: false }, ...curCtx];
  }

  const { iexpr: rawBodyIr, ty: rawBodyTy } = inferExpr(st, bodyAst, curCtx, scope, level, expectedBodyTy);
  let finalBodyTy = rawBodyTy;
  if (expectedBodyTy !== undefined) {
    constrainSub(st, rawBodyTy, expectedBodyTy, bodyAst.l);
    finalBodyTy = expectedBodyTy;
  }

  let wrappedBody = rawBodyIr;
  for (let i = colBindings.length - 1; i >= 0; i--) {
    const cb = colBindings[i];
    const rowBvarIdx = i;
    const nsCur = normalizeISchema(tblSchema);
    const inStatic = lookupISchemaEntry(nsCur, iklit(cb.colName)) !== undefined;
    const getIr: IExpr = {
      tag: 'irow_get',
      row: { tag: 'ibvar', idx: rowBvarIdx, ty: rowTy, loc: cb.loc },
      rowTy,
      col: inStatic
        ? { tag: 'ilit', lit: { tag: 'str', val: cb.colName }, ty: tySingStr(colKeyLit(cb.colName)), loc: cb.loc }
        : {
            tag: 'iascribe',
            expr: { tag: 'ilit', lit: { tag: 'str', val: cb.colName }, ty: tySingStr(colKeyLit(cb.colName)), loc: cb.loc },
            targetTy: ityStr,
            loc: cb.loc,
          },
      colTy: inStatic ? itySingStr(iklit(cb.colName)) : ityStr,
      resTy: cb.colTy,
      slushJoinTy: inStatic ? undefined : cb.colTy,
      loc: cb.loc,
    };
    wrappedBody = {
      tag: 'ilet',
      ty: cb.colTy,
      val: getIr,
      body: wrappedBody,
      loc: cb.loc,
    };
  }

  return {
    lamIr: { tag: 'ilam', params: [rowTy], body: wrappedBody, retTy: finalBodyTy, loc },
    rowTy,
    bodyTy: finalBodyTy,
  };
}

function findRefineAncestor(
  t0: ITy,
  targetRefineId: number
): Extract<ITy, { tag: 'refine' }> | undefined {
  let cur = deref(t0);
  while (cur.tag === 'refine') {
    if (cur.refineId === targetRefineId) return cur;
    cur = deref(cur.unfolded);
  }
  return undefined;
}

function buildPredicateFailureRaiseIExpr(
  st: InferContext,
  valBvar: IExpr,
  displayName: string,
  level: number,
  loc: Loc
): IExpr {
  const errMod =
    st.compiledTroveModules.get('error') ??
    (!st.compilingTroveSet.has('error') && !st.compilingTroveSet.has('srcloc')
      ? compileTroveModule(st, 'error', loc)
      : undefined);
  const slMod =
    st.compiledTroveModules.get('srcloc') ??
    (!st.compilingTroveSet.has('srcloc') ? compileTroveModule(st, 'srcloc', loc) : undefined);
  const predFailRef = errMod?.values.get('predicate-failure');
  const raiseRtRef = errMod?.values.get('raise-runtime-error');
  const slRef = slMod?.values.get('srcloc');
  if (predFailRef && raiseRtRef && slRef) {
    const mkNum = (n: number): IExpr => ({
      tag: 'ilit',
      lit: { tag: 'num', val: { tag: 'exact', num: BigInt(Math.max(0, Math.floor(n))), den: 1n } },
      ty: tyNum,
      loc,
    });
    const { iexpr: slFn, ty: slFnTy } = inferGlobalRefExpr(st, slRef, level, loc);
    const dSl = deref(slFnTy) as Extract<ITy, { tag: 'arrow' }>;
    const la = loc as any;
    const slVal: IExpr = {
      tag: 'iapp',
      fn: slFn,
      fnParamTys: dSl.params,
      fnRetTy: dSl.ret,
      args: [
        mkStrLitAsStr(typeof la.source === 'string' ? la.source : '', loc),
        mkNum(typeof la.startLine === 'number' ? la.startLine : 1),
        mkNum(typeof la.startColumn === 'number' ? la.startColumn : 0),
        mkNum(typeof la.startChar === 'number' ? la.startChar : 0),
        mkNum(typeof la.endLine === 'number' ? la.endLine : 1),
        mkNum(typeof la.endColumn === 'number' ? la.endColumn : 0),
        mkNum(typeof la.endChar === 'number' ? la.endChar : 0),
      ],
      loc,
    };
    const { iexpr: pfFn, ty: pfFnTy } = inferGlobalRefExpr(st, predFailRef, level, loc);
    const dPf = deref(pfFnTy) as Extract<ITy, { tag: 'arrow' }>;
    const exnVal: IExpr = {
      tag: 'iapp',
      fn: pfFn,
      fnParamTys: dPf.params,
      fnRetTy: dPf.ret,
      args: [
        { tag: 'iascribe', expr: slVal, targetTy: ityTop, loc },
        { tag: 'iascribe', expr: valBvar, targetTy: ityTop, loc },
        mkStrLitAsStr(displayName, loc),
      ],
      loc,
    };
    const { iexpr: raiseRtFn, ty: raiseRtFnTy } = inferGlobalRefExpr(st, raiseRtRef, level, loc);
    const dRaiseRt = deref(raiseRtFnTy) as Extract<ITy, { tag: 'arrow' }>;
    return {
      tag: 'iapp',
      fn: raiseRtFn,
      fnParamTys: dRaiseRt.params,
      fnRetTy: dRaiseRt.ret,
      args: [exnVal],
      loc,
    };
  }
  return {
    tag: 'iraise',
    expr: mkStrConcat(
      [
        mkStrLitAsStr(`Predicate failure for ${displayName}: `, loc),
        {
          tag: 'iprim',
          prim: 'to-repr',
          paramTys: [tyTop],
          retTy: tyStr,
          args: [{ tag: 'iascribe', expr: valBvar, targetTy: ityTop, loc }],
          loc,
        },
      ],
      loc
    ),
    loc,
  };
}

function buildRefineCheckIExpr(
  st: InferContext,
  rTy: Extract<ITy, { tag: 'refine' }>,
  actualTy: ITy,
  valIr: IExpr,
  ctx: readonly LocalEntry[],
  level: number,
  loc: Loc,
  castRecordMeta?: { readonly castRecordIdx: number; readonly stepCountForCast: number }
): IExpr {
  const rm = st.refines[rTy.refineId];
  if (!rm || !rm.hasPredicate || rm.predDefIdx < 0) {
    return valIr;
  }
  const predSlot = st.pendingDefs[rm.predDefIdx];
  const predRef: GlobalValRef = { kind: 'def', defIdx: rm.predDefIdx, scheme: predSlot.scheme };
  const explicitTyArgs = rTy.args.map((a) => a.ty);
  const { iexpr: predFnIr, ty: predFnTy } = inferGlobalRefExpr(
    st,
    predRef,
    level,
    loc,
    explicitTyArgs.length > 0 ? explicitTyArgs : undefined
  );
  const dPredArrow = deref(predFnTy) as Extract<ITy, { tag: 'arrow' }>;
  const valArgIrsUnderLet: IExpr[] = [];

  for (let j = 0; j < rTy.valArgs.length; j++) {
    const va = rTy.valArgs[j];
    const expectedVpTy = dPredArrow.params[j];
    if (va.kind === 'local') {
      let foundIdx = -1;
      for (let ci = 0; ci < ctx.length; ci++) {
        if (ctx[ci].symId === va.symId) {
          foundIdx = ci;
          break;
        }
      }
      if (foundIdx < 0) {
        throw new StaticTypeError(
          `Cannot synthesize runtime check for '${formatITyForUser(st, rTy)}' because value parameter '${va.label}' is not in scope here`,
          loc
        );
      }
      const entry = ctx[foundIdx];
      const fullTy = wrapPolyBindersITy(entry.scheme.binders, entry.scheme.bodyTy);
      const baseBvar: IExpr = {
        tag: 'ibvar',
        idx: foundIdx + 1,
        ty: fullTy,
        recSelfSig: entry.recSelfSig,
        loc,
      };
      const { ty: instTy, polyArgs } = instantiateScheme(st, entry.scheme, level, undefined, loc);
      const instIr = applyIPolyApps(baseBvar, polyArgs, instTy, loc);
      constrainSub(st, instTy, expectedVpTy, loc);
      valArgIrsUnderLet.push({ tag: 'iascribe', expr: instIr, targetTy: expectedVpTy, loc });
    } else if (va.kind === 'global') {
      const slot = st.pendingDefs[va.defIdx];
      if (va.derefTopRef) {
        const dSlot = deref(slot.scheme.bodyTy);
        const elemTy = dSlot.tag === 'ref' ? dSlot.ty : expectedVpTy;
        const derefIr: IExpr = {
          tag: 'ideref',
          ref: { tag: 'igvar', idx: va.defIdx, ty: ityRef(elemTy), capturedArity: 0, loc },
          elemTy,
          loc,
        };
        constrainSub(st, elemTy, expectedVpTy, loc);
        valArgIrsUnderLet.push({ tag: 'iascribe', expr: derefIr, targetTy: expectedVpTy, loc });
      } else {
        const gRef: GlobalValRef = { kind: 'def', defIdx: va.defIdx, scheme: slot.scheme };
        const { iexpr: gIr, ty: gTy } = inferGlobalRefExpr(st, gRef, level, loc);
        constrainSub(st, gTy, expectedVpTy, loc);
        valArgIrsUnderLet.push({ tag: 'iascribe', expr: gIr, targetTy: expectedVpTy, loc });
      }
    } else {
      throw new StaticTypeError(
        `Uninstantiated dependent parameter '${va.label}' in refinement check`,
        loc
      );
    }
  }

  const baseITy = rTy.unfolded;
  const valAscribed: IExpr = { tag: 'iascribe', expr: valIr, targetTy: baseITy, loc };
  const bvarV: IExpr = { tag: 'ibvar', idx: 0, ty: baseITy, loc };
  const condIr: IExpr = {
    tag: 'iapp',
    fn: predFnIr,
    fnParamTys: dPredArrow.params,
    fnRetTy: ityBool,
    args: [...valArgIrsUnderLet, bvarV],
    loc,
  };
  const displayName = formatITyForUser(st, rTy);
  const failIr = buildPredicateFailureRaiseIExpr(st, bvarV, displayName, level, loc);
  const ifIr: IExpr = {
    tag: 'iif',
    cond: condIr,
    thenBranch: bvarV,
    elseBranch: failIr,
    joinTy: baseITy,
    loc,
  };
  if (castRecordMeta !== undefined) {
    st.hasCandidateRefineCasts = true;
    return {
      tag: 'ilet',
      ty: baseITy,
      val: valAscribed,
      body: ifIr,
      loc,
      castMeta: {
        siteId: st.nextRefineCastSiteId++,
        castRecordIdx: castRecordMeta.castRecordIdx,
        stepCountForCast: castRecordMeta.stepCountForCast,
        actualTy,
      },
    };
  }
  return {
    tag: 'ilet',
    ty: baseITy,
    val: valAscribed,
    body: ifIr,
    loc,
  };
}

function collectRefineChainTopDown(
  targetTy: Extract<ITy, { tag: 'refine' }>
): { chain: Extract<ITy, { tag: 'refine' }>[]; rootBase: ITy } {
  const chain: Extract<ITy, { tag: 'refine' }>[] = [];
  let cur: ITy = targetTy;
  while (cur.tag === 'refine') {
    chain.push(cur);
    cur = deref(cur.unfolded);
  }
  return { chain, rootBase: cur };
}

function maybeCoerceToExpectedRefine(
  st: InferContext,
  res: { iexpr: IExpr; ty: ITy },
  expectedTy: ITy,
  ctx: readonly LocalEntry[],
  level: number,
  loc: Loc
): { iexpr: IExpr; ty: ITy } {
  const targetTy = deref(expectedTy);
  if (targetTy.tag !== 'refine') return res;

  let curIr = res.iexpr;
  let actualTy = deref(res.ty);

  if (actualTy.tag === 'bot') {
    return res;
  }
  if (actualTy.tag === 'uvar' && actualTy.generalizedParamId === undefined) {
    unify(st, actualTy, targetTy, loc);
    return { iexpr: curIr, ty: targetTy };
  }
  if (
    actualTy.tag === 'forall_skolem' ||
    actualTy.tag === 'forall_db' ||
    actualTy.tag === 'forall_key_skolem' ||
    actualTy.tag === 'forall_key_db' ||
    actualTy.tag === 'forall_row_skolem' ||
    actualTy.tag === 'forall_row_db'
  ) {
    const inst = instantiateFieldForallIfNeeded(st, curIr, actualTy, '<expr>', undefined, level, loc);
    curIr = inst.ir;
    actualTy = deref(inst.ty);
  }

  if (findRefineAncestor(actualTy, targetTy.refineId) !== undefined) {
    constrainSub(st, actualTy, targetTy, loc);
    return { iexpr: curIr, ty: targetTy };
  }

  const { chain, rootBase } = collectRefineChainTopDown(targetTy);
  let stepsBottomUp: Extract<ITy, { tag: 'refine' }>[];
  let startBaseTy: ITy;

  if (actualTy.tag === 'refine') {
    let matchIdx = -1;
    for (let i = 1; i < chain.length; i++) {
      if (chain[i].refineId === actualTy.refineId) {
        matchIdx = i;
        break;
      }
    }
    if (matchIdx < 0) {
      constrainSub(st, actualTy, targetTy, loc);
      return res;
    }
    constrainSub(st, actualTy, chain[matchIdx], loc);
    startBaseTy = chain[matchIdx];
    stepsBottomUp = chain.slice(0, matchIdx).reverse();
  } else {
    startBaseTy = rootBase;
    stepsBottomUp = chain.slice().reverse();
  }

  for (const stepR of stepsBottomUp) {
    const rm = st.refines[stepR.refineId];
    if (!rm.hasPredicate) {
      throw new StaticTypeError(
        `Type mismatch${currentDiagContextSuffix(st)}: expected ${formatITyForUser(st, targetTy)}, got ${formatITyForUser(st, actualTy)} (use explicit '... as ${rm.name}' to construct '${rm.name}')`,
        loc
      );
    }
  }

  constrainSub(st, actualTy, startBaseTy, loc);

  let prevTy: ITy = actualTy;
  for (const stepR of stepsBottomUp) {
    const castRecordIdx = st.recordedAsCasts.length;
    st.recordedAsCasts.push({
      loc,
      kind: 'inferred',
      refineName: formatITyForUser(st, stepR),
      fromTypeText: formatITyForUser(st, prevTy),
      toTypeText: formatITyForUser(st, stepR),
    });
    curIr = buildRefineCheckIExpr(st, stepR, prevTy, curIr, ctx, level, loc, {
      castRecordIdx,
      stepCountForCast: 1,
    });
    prevTy = stepR;
  }
  return { iexpr: curIr, ty: targetTy };
}

function isTransparentControlFlowExpr(expr: A.Expr): boolean {
  return (
    A.isSParen(expr) ||
    A.isSHintExp(expr) ||
    A.isSUserBlock(expr) ||
    A.isSBlock(expr) ||
    A.isSLetExpr(expr) ||
    A.isSTypeLetExpr(expr) ||
    A.isSLetrec(expr) ||
    A.isSIf(expr) ||
    A.isSIfElse(expr) ||
    A.isSIfPipe(expr) ||
    A.isSIfPipeElse(expr) ||
    A.isSCases(expr) ||
    A.isSCasesElse(expr) ||
    A.isSFor(expr)
  );
}

export function inferExpr(
  st: InferContext,
  expr: A.Expr,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number,
  expectedTy?: ITy
): { iexpr: IExpr; ty: ITy } {
  if (A.isSParen(expr)) {
    return inferExpr(st, expr.expr, ctx, scope, level, expectedTy);
  }
  if (A.isSHintExp(expr)) {
    return inferExpr(st, expr.exp, ctx, scope, level, expectedTy);
  }
  const res = inferExprCore(st, expr, ctx, scope, level, expectedTy);
  if (
    expectedTy !== undefined &&
    deref(expectedTy).tag === 'refine' &&
    !isTransparentControlFlowExpr(expr)
  ) {
    return maybeCoerceToExpectedRefine(st, res, expectedTy, ctx, level, expr.l);
  }
  return res;
}

function inferExprCore(
  st: InferContext,
  expr: A.Expr,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number,
  expectedTy?: ITy
): { iexpr: IExpr; ty: ITy } {
  if (A.isSApp(expr)) {
    let fnU = unwrapParens(expr._fun);
    if (A.isSInstantiate(fnU)) {
      fnU = unwrapParens(fnU.expr);
    }
    let candInternalPrim: string | undefined = undefined;
    if (A.isSId(fnU) && !A.isSUnderscore(fnU.id)) {
      const nm = fnU.id.toname();
      if (lookupLocal(nm, ctx) === undefined) {
        const gRef = scope.values.get(nm);
        if (gRef?.kind === 'internal-prim') {
          candInternalPrim = gRef.primName;
        }
      }
    } else if (A.isSDot(fnU)) {
      const modChain = tryResolveModuleExprChain(unwrapParens(fnU.obj), ctx, scope);
      const vRef = modChain?.mod.values.get(fnU.field);
      if (vRef?.kind === 'internal-prim') {
        candInternalPrim = vRef.primName;
      }
    }
    if (
      candInternalPrim !== undefined &&
      expr.args.some((a) => {
        const au = unwrapParens(a);
        return A.isSId(au) && A.isSUnderscore(au.id);
      })
    ) {
      throw new StaticTypeError(
        `Internal primitive '${candInternalPrim}' cannot be curried or used as a first-class value`,
        expr.l
      );
    }
  }
  const curried = curryUnderscoreExpr(expr);
  if (curried !== undefined) {
    return inferExpr(st, curried, ctx, scope, level, expectedTy);
  }
  if (A.isSNum(expr)) {
    const n = expr.n;
    let nv: NumVal;
    if (jsnums.isRoughnum(n)) {
      const f = jsnums.toFixnum(n);
      if (!Number.isFinite(f)) {
        throw new StaticCompileError('well-formed', 'Roughnum literal overflow', expr.l);
      }
      nv = { tag: 'rough', bits: floatToBits(f) };
    } else {
      const num = BigInt(String(jsnums.numerator(n)));
      const den = BigInt(String(jsnums.denominator(n)));
      nv = mkExactNumVal(num, den);
    }
    return {
      iexpr: { tag: 'ilit', lit: { tag: 'num', val: nv }, ty: tyNum, loc: expr.l },
      ty: ityNum,
    };
  }
  if (A.isSFrac(expr)) {
    const num = BigInt(String(expr.num));
    const den = BigInt(String(expr.den));
    if (den === 0n) {
      throw new StaticCompileError('well-formed', 'Fraction literal cannot have zero denominator', expr.l);
    }
    const nv = mkExactNumVal(num, den);
    return {
      iexpr: { tag: 'ilit', lit: { tag: 'num', val: nv }, ty: tyNum, loc: expr.l },
      ty: ityNum,
    };
  }
  if (A.isSRfrac(expr)) {
    const den = BigInt(String(expr.den));
    if (den === 0n) {
      throw new StaticCompileError('well-formed', 'Rough fraction literal cannot have zero denominator', expr.l);
    }
    let roughVal: any;
    try {
      roughVal = jsnums.toRoughnum(jsnums.divide(expr.num, expr.den, throwingErrbacks), throwingErrbacks);
    } catch (e: any) {
      throw new StaticCompileError('well-formed', e && e.message ? e.message : 'Invalid rough fraction literal', expr.l);
    }
    const f = jsnums.toFixnum(roughVal);
    if (!Number.isFinite(f)) {
      throw new StaticCompileError('well-formed', 'Rough fraction literal overflow', expr.l);
    }
    return {
      iexpr: { tag: 'ilit', lit: { tag: 'num', val: { tag: 'rough', bits: floatToBits(f) } }, ty: tyNum, loc: expr.l },
      ty: ityNum,
    };
  }
  if (A.isSStr(expr)) {
    const rawLit: IExpr = {
      tag: 'ilit',
      lit: { tag: 'str', val: expr.s },
      ty: tySingStr(colKeyLit(expr.s)),
      loc: expr.l,
    };
    if (expectedTy !== undefined && unfoldRefineAll(expectedTy).tag === 'sing_str') {
      return {
        iexpr: rawLit,
        ty: itySingStr(iklit(expr.s)),
      };
    }
    return {
      iexpr: { tag: 'iascribe', expr: rawLit, targetTy: ityStr, loc: expr.l },
      ty: ityStr,
    };
  }
  if (A.isSBool(expr)) {
    return {
      iexpr: { tag: 'ilit', lit: { tag: 'bool', val: expr.b }, ty: tyBool, loc: expr.l },
      ty: ityBool,
    };
  }
  if (A.isSId(expr) || A.isSIdLetrec(expr)) {
    if (A.isSUnderscore(expr.id)) {
      throw new StaticCompileError('well-formed', "Underscore '_' cannot be used as an expression", expr.l);
    }
    const name = expr.id.toname();
    const locHit = lookupLocal(name, ctx);
    if (locHit !== undefined) {
      if (locHit.refKind !== undefined) {
        const elemTy = locHit.scheme.bodyTy;
        const refBvar: IExpr = { tag: 'ibvar', idx: locHit.idx, ty: ityRef(elemTy), loc: expr.l };
        const rawDeref: IExpr = { tag: 'ideref', ref: refBvar, elemTy, loc: expr.l };
        return {
          iexpr: rawDeref,
          ty: elemTy,
        };
      }
      const fullTy = wrapPolyBindersITy(locHit.scheme.binders, locHit.scheme.bodyTy);
      const base: IExpr = { tag: 'ibvar', idx: locHit.idx, ty: fullTy, recSelfSig: locHit.recSelfSig, loc: expr.l };
      const { ty, polyArgs } = instantiateScheme(st, locHit.scheme, level, undefined, expr.l);
      return {
        iexpr: applyIPolyApps(base, polyArgs, ty, expr.l),
        ty,
      };
    }
    const gRef = scope.values.get(name);
    if (gRef !== undefined) {
      if (gRef.kind === 'val' && gRef.builtinName === 'nothing') {
        return {
          iexpr: { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc: expr.l },
          ty: ityNothing,
        };
      }
      return inferGlobalRefExpr(st, gRef, level, expr.l);
    }
    const modHit = scope.modules.get(name);
    if (modHit !== undefined) {
      return inferModuleRecordExpr(st, modHit, level, expr.l);
    }
    const bEntry = lookupBuiltin(name, st.contextName);
    if (bEntry !== undefined) {
      const elab = elaborateBuiltinValueInContext(st, bEntry, expr.l);
      const expD = expectedTy !== undefined ? deref(expectedTy) : undefined;
      if (
        expD !== undefined &&
        expD.tag !== 'uvar' &&
        expD.tag !== 'forall_db' &&
        expD.tag !== 'forall_skolem'
      ) {
        const inst = instantiateFieldForallIfNeeded(st, elab.iexpr, elab.ty, name, undefined, level, expr.l);
        return { iexpr: inst.ir, ty: inst.ty };
      }
      return elab;
    }
    if (scope.types.has(name) || BUILTIN_TYPE_CTOR_NAMES.has(name)) {
      throw new StaticTypeError(`Unbound identifier '${name}' ('${name}' is a type, not a value)`, expr.l);
    }
    const candidates: string[] = [];
    for (const le of ctx) {
      if (le.name !== null) candidates.push(le.name);
    }
    for (const vk of scope.values.keys()) candidates.push(vk);
    for (const mk of scope.modules.keys()) candidates.push(mk);
    for (const bk of getBuiltinValueNames(st.contextName)) candidates.push(bk);
    const hint = suggestClosestIdentifier(name, candidates);
    const suffix = hint !== undefined ? ` — did you mean '${hint}'?` : '';
    throw new StaticTypeError(`Unbound identifier '${name}'${suffix}`, expr.l);
  }
  if (A.isSInstantiate(expr)) {
    const explicitTyArgs = expr.params.map((p) => resolveAnn(st, p, scope, level, ctx, false, false));
    const inner = unwrapParens(expr.expr);
    if (A.isSDot(inner)) {
      return inferDotAccess(st, expr.l, inner.obj, inner.field, explicitTyArgs, undefined, ctx, scope, level, expectedTy);
    }
    if (A.isSId(inner) || A.isSIdLetrec(inner)) {
      const name = inner.id.toname();
      const locHit = lookupLocal(name, ctx);
      if (locHit !== undefined) {
        if (locHit.refKind !== undefined) {
          const elemTy = deref(locHit.scheme.bodyTy);
          const refBvar: IExpr = { tag: 'ibvar', idx: locHit.idx, ty: ityRef(elemTy), loc: expr.l };
          const derefIr: IExpr = { tag: 'ideref', ref: refBvar, elemTy, loc: expr.l };
          const inst = instantiateFieldForallIfNeeded(st, derefIr, elemTy, name, explicitTyArgs, level, expr.l);
          return { iexpr: inst.ir, ty: inst.ty };
        }
        const fullTy = wrapPolyBindersITy(locHit.scheme.binders, locHit.scheme.bodyTy);
        const base: IExpr = { tag: 'ibvar', idx: locHit.idx, ty: fullTy, recSelfSig: locHit.recSelfSig, loc: expr.l };
        const { ty, polyArgs } = instantiateScheme(st, locHit.scheme, level, explicitTyArgs, expr.l);
        return { iexpr: applyIPolyApps(base, polyArgs, ty, expr.l), ty };
      }
      const gRef = scope.values.get(name);
      if (gRef !== undefined) {
        return inferGlobalRefExpr(st, gRef, level, expr.l, explicitTyArgs);
      }
    }
    const { iexpr: baseIr, ty: baseTy } = inferExpr(st, expr.expr, ctx, scope, level);
    const dBase = deref(baseTy);
    const inst = instantiateFieldForallIfNeeded(st, baseIr, dBase, '<expr>', explicitTyArgs, level, expr.l);
    return { iexpr: inst.ir, ty: inst.ty };
  }
  if (A.isSDot(expr)) {
    return inferDotAccess(st, expr.l, expr.obj, expr.field, undefined, undefined, ctx, scope, level, expectedTy);
  }
  if (A.isSGetBang(expr)) {
    const { iexpr: rawObjIr, ty: rawObjTy } = inferExpr(st, expr.obj, ctx, scope, level);
    const { ir: objIr, ty: objTy } = unwrapMuExpr(rawObjIr, rawObjTy, expr.l);
    let dObj = unfoldRefineAll(objTy);
    if (dObj.tag === 'uvar' && dObj.generalizedParamId === undefined) {
      const elemTy = freshUVar(st, dObj.level);
      const rTail = freshRUVar(st, dObj.level, [iklit(expr.field)]);
      unify(st, 
        dObj,
        ityOpenRec({ entries: [{ key: iklit(expr.field), ty: ityRef(elemTy) }], tail: rTail, ordered: false }),
        expr.l
      );
      dObj = deref(dObj);
    }
    if (dObj.tag === 'data') {
      const meta = st.adts[dObj.adtId];
      const map = new Map<number, ITy>();
      for (let i = 0; i < meta.paramIds.length; i++) {
        map.set(meta.paramIds[i], dObj.args[i].ty);
      }
      const matchingBranches: ICasesBranch[] = [];
      let joinedFieldTy: ITy | undefined = undefined;
      for (let vIdx = 0; vIdx < meta.variantFieldITys.length; vIdx++) {
        const vFields = meta.variantFieldITys[vIdx];
        const fPos = vFields.findIndex((vf) => vf.name === expr.field);
        if (fPos >= 0) {
          const instStoredFTy = substSkolemsITy(map, vFields[fPos].ty);
          const isMut = meta.variantFieldMutable[vIdx][fPos];
          const dStored = deref(instStoredFTy);
          let instElemTy: ITy;
          if (isMut) {
            instElemTy = substSkolemsITy(map, meta.variantElemITys[vIdx][fPos].ty);
          } else if (dStored.tag === 'ref') {
            instElemTy = dStored.ty;
          } else {
            throw new StaticTypeError(`Cannot access non-ref field '${expr.field}' with '!' on '${meta.name}'`, expr.l);
          }
          joinedFieldTy =
            joinedFieldTy === undefined ? instElemTy : joinInferTypes(st, joinedFieldTy, instElemTy, expr.l);
          matchingBranches.push({
            varIdx: vIdx,
            body: {
              tag: 'ideref',
              ref: { tag: 'ibvar', idx: fPos, ty: instStoredFTy, loc: expr.l },
              elemTy: instElemTy,
              loc: expr.l,
            },
          });
        }
      }
      if (matchingBranches.length === 0 || joinedFieldTy === undefined) {
        throw new StaticTypeError(`Type '${meta.name}' has no field '${expr.field}'`, expr.l);
      }
      if (expectedTy !== undefined && deref(expectedTy).tag !== 'refine') {
        constrainSub(st, joinedFieldTy, expectedTy, expr.l);
      }
      const allCovered = matchingBranches.length === meta.variants.length;
      const elseBr: IExpr | undefined = allCovered
        ? undefined
        : mkRaiseFieldNotFoundIExpr(expr.field, expr.l);
      return {
        iexpr: {
          tag: 'icases',
          adtId: dObj.adtId,
          tyArgs: dObj.args.map((a) => a.ty),
          scrutExpectedTy: dObj,
          retTy: joinedFieldTy,
          scrut: objIr,
          branches: matchingBranches,
          elseBranch: elseBr,
          loc: expr.l,
        },
        ty: joinedFieldTy,
      };
    }
    const dotRes = inferDotAccess(st, expr.l, expr.obj, expr.field, undefined, undefined, ctx, scope, level);
    const dDot = unfoldRefineAll(dotRes.ty);
    if (dDot.tag === 'ref') {
      if (expectedTy !== undefined && deref(expectedTy).tag !== 'refine') {
        constrainSub(st, dDot.ty, expectedTy, expr.l);
      }
      return {
        iexpr: { tag: 'ideref', ref: dotRes.iexpr, elemTy: dDot.ty, loc: expr.l },
        ty: dDot.ty,
      };
    }
    if (dDot.tag === 'uvar' && dDot.generalizedParamId === undefined) {
      const elemTy = freshUVar(st, dDot.level);
      unify(st, dDot, ityRef(elemTy), expr.l);
      if (expectedTy !== undefined) {
        constrainSub(st, elemTy, expectedTy, expr.l);
      }
      return {
        iexpr: { tag: 'ideref', ref: dotRes.iexpr, elemTy, loc: expr.l },
        ty: elemTy,
      };
    }
    throw new StaticTypeError(
      `Cannot access non-ref field '${expr.field}' with '!' (field has type ${formatITyForUser(st, dDot)})`,
      expr.l
    );
  }
  if (A.isSUpdate(expr)) {
    const seenUpd = new Set<string>();
    const updFields: A.SDataField[] = [];
    for (const f of expr.fields) {
      if (!A.isSDataField(f)) {
        throw new StaticCompileError('well-formed', 'Ref update !{ ... } only supports value fields', f.l);
      }
      if (seenUpd.has(f.name)) {
        throw new StaticCompileError('duplicate-field', `Duplicate field '${f.name}' in ref update`, f.l);
      }
      seenUpd.add(f.name);
      updFields.push(f);
    }
    const { iexpr: rawSupeIr, ty: rawSupeTy } = inferExpr(st, expr.supe, ctx, scope, level);
    const { ir: supeIr, ty: unwSupeTy } = unwrapMuExpr(rawSupeIr, rawSupeTy, expr.l);
    let dSupe = unfoldRefineAll(unwSupeTy);
    if (dSupe.tag === 'uvar' && dSupe.generalizedParamId === undefined) {
      const uLvl = dSupe.level;
      const rTail = freshRUVar(st, 
        uLvl,
        updFields.map((uf) => iklit(uf.name))
      );
      const entries: ISchemaEntry[] = updFields.map((uf) => ({
        key: iklit(uf.name),
        ty: ityRef(freshUVar(st, uLvl)),
      }));
      unify(st, dSupe, ityOpenRec({ entries, tail: rTail, ordered: false }), expr.l);
      dSupe = deref(dSupe);
    }
    if (dSupe.tag === 'record' || dSupe.tag === 'open_rec') {
      const recPlans: {
        field: string;
        valIr: IExpr;
        elemTy: ITy;
        storedRefTy: ITy;
        loc: Loc;
      }[] = [];
      for (const uf of updFields) {
        let fTy: ITy | undefined = undefined;
        if (dSupe.tag === 'record') {
          fTy = dSupe.fields.find((rf) => rf.name === uf.name)?.ty;
        } else {
          const ns = normalizeISchema(dSupe.schema);
          for (const se of ns.entries) {
            const dk = derefKey(se.key);
            if (dk.tag === 'klit' && dk.name === uf.name) {
              fTy = se.ty;
              break;
            }
          }
          if (fTy === undefined && ns.tail.tag === 'ruvar') {
            const newElem = freshUVar(st, ns.tail.level);
            const newRef = ityRef(newElem);
            const nextTail = freshRUVar(st, ns.tail.level, [...ns.tail.avoid, iklit(uf.name)]);
            ns.tail.linkSchema = {
              entries: [{ key: iklit(uf.name), ty: newRef }],
              tail: nextTail,
              ordered: false,
            };
            fTy = newRef;
          }
        }
        if (fTy === undefined) {
          throw new StaticTypeError(`Object has no mutable ref field '${uf.name}'`, uf.l);
        }
        const dfTy = deref(fTy);
        let elemTy: ITy;
        let storedRefTy: ITy;
        if (dfTy.tag === 'ref') {
          elemTy = dfTy.ty;
          storedRefTy = dfTy;
        } else if (dfTy.tag === 'uvar' && dfTy.generalizedParamId === undefined) {
          elemTy = freshUVar(st, dfTy.level);
          storedRefTy = ityRef(elemTy);
          unify(st, dfTy, storedRefTy, uf.l);
        } else {
          throw new StaticTypeError(`Cannot update non-ref field '${uf.name}'`, uf.l);
        }
        const { iexpr: vIr, ty: vTy } = inferExpr(st, 
          uf.value,
          ctx,
          scope,
          level,
          hasActiveUVar(elemTy) ? undefined : elemTy
        );
        constrainSub(st, vTy, elemTy, uf.value.l);
        recPlans.push({
          field: uf.name,
          valIr: vIr,
          elemTy,
          storedRefTy,
          loc: uf.l,
        });
      }
      const dRawSupe = deref(rawSupeTy);
      const retValTy = dRawSupe.tag === 'imu_obj' ? dRawSupe : dSupe;
      if (recPlans.length === 0) {
        return { iexpr: rawSupeIr, ty: retValTy };
      }
      const k = recPlans.length;
      const bBvarInInner: IExpr = { tag: 'ibvar', idx: k, ty: dSupe, loc: expr.l };
      let innerSeq: IExpr =
        dRawSupe.tag === 'imu_obj'
          ? { tag: 'ifold', muTy: dRawSupe, expr: bBvarInInner, loc: expr.l }
          : bBvarInInner;
      for (let i = k - 1; i >= 0; i--) {
        const up = recPlans[i];
        const valBvar: IExpr = { tag: 'ibvar', idx: k - 1 - i, ty: up.elemTy, loc: up.loc };
        const refProjIr: IExpr = {
          tag: 'iget_field',
          expr: bBvarInInner,
          recTy: dSupe,
          field: up.field,
          resTy: up.storedRefTy,
          eraseMeth: false,
          loc: up.loc,
        };
        const setIr: IExpr = {
          tag: 'iset_ref',
          ref: refProjIr,
          elemTy: up.elemTy,
          val: valBvar,
          loc: up.loc,
        };
        innerSeq = { tag: 'iseq', first: setIr, second: innerSeq, loc: up.loc };
      }
      let wrapped: IExpr = innerSeq;
      for (let i = k - 1; i >= 0; i--) {
        const up = recPlans[i];
        const shiftedVal = shiftIExprBvars(st, up.valIr, i + 1, 0);
        wrapped = {
          tag: 'ilet',
          ty: up.elemTy,
          val: shiftedVal,
          body: wrapped,
          loc: up.loc,
        };
      }
      return {
        iexpr: {
          tag: 'ilet',
          ty: dSupe,
          val: supeIr,
          body: wrapped,
          loc: expr.l,
        },
        ty: retValTy,
      };
    }
    if (dSupe.tag !== 'data') {
      throw new StaticTypeError('Ref update !{ ... } requires an object or data instance with mutable ref fields', expr.l);
    }
    const meta = st.adts[dSupe.adtId];
    const map = new Map<number, ITy>();
    for (let i = 0; i < meta.paramIds.length; i++) {
      map.set(meta.paramIds[i], dSupe.args[i].ty);
    }
    const updatePlans: {
      field: string;
      valIr: IExpr;
      elemTy: ITy;
      storedRefTy: ITy;
      branches: ICasesBranch[];
      allCovered: boolean;
      loc: Loc;
    }[] = [];
    for (const uf of updFields) {
      const branches: ICasesBranch[] = [];
      const variantElemTys: ITy[] = [];
      let storedRefTy: ITy | undefined = undefined;
      for (let vIdx = 0; vIdx < meta.variantFieldITys.length; vIdx++) {
        const vFields = meta.variantFieldITys[vIdx];
        const fPos = vFields.findIndex((vf) => vf.name === uf.name);
        if (fPos >= 0) {
          if (!meta.variantFieldMutable[vIdx][fPos]) {
            throw new StaticTypeError(`Cannot update non-ref field '${uf.name}' on '${meta.name}'`, uf.l);
          }
          const instStored = substSkolemsITy(map, vFields[fPos].ty);
          const instElem = substSkolemsITy(map, meta.variantElemITys[vIdx][fPos].ty);
          variantElemTys.push(instElem);
          if (storedRefTy === undefined) {
            storedRefTy = instStored;
          } else {
            unify(st, storedRefTy, instStored, uf.l);
          }
          branches.push({
            varIdx: vIdx,
            body: { tag: 'ibvar', idx: fPos, ty: instStored, loc: uf.l },
          });
        }
      }
      if (branches.length === 0 || storedRefTy === undefined) {
        throw new StaticTypeError(`Type '${meta.name}' has no mutable ref field '${uf.name}'`, uf.l);
      }
      const targetElemTy = variantElemTys[0];
      const { iexpr: vIr, ty: vTy } = inferExpr(st, uf.value, ctx, scope, level, targetElemTy);
      for (const vet of variantElemTys) {
        constrainSub(st, vTy, vet, uf.value.l);
      }
      updatePlans.push({
        field: uf.name,
        valIr: vIr,
        elemTy: targetElemTy,
        storedRefTy,
        branches,
        allCovered: branches.length === meta.variants.length,
        loc: uf.l,
      });
    }
    if (updatePlans.length === 0) {
      return { iexpr: supeIr, ty: dSupe };
    }
    const k = updatePlans.length;
    const bBvarInInner: IExpr = { tag: 'ibvar', idx: k, ty: dSupe, loc: expr.l };
    let innerSeq: IExpr = bBvarInInner;
    for (let i = k - 1; i >= 0; i--) {
      const up = updatePlans[i];
      const valBvar: IExpr = { tag: 'ibvar', idx: k - 1 - i, ty: up.elemTy, loc: up.loc };
      const elseBr: IExpr | undefined = up.allCovered
        ? undefined
        : mkRaiseFieldNotFoundIExpr(up.field, up.loc);
      const refProjIr: IExpr = {
        tag: 'icases',
        adtId: dSupe.adtId,
        tyArgs: dSupe.args.map((a) => a.ty),
        scrutExpectedTy: dSupe,
        retTy: up.storedRefTy,
        scrut: bBvarInInner,
        branches: up.branches,
        elseBranch: elseBr,
        loc: up.loc,
      };
      const setIr: IExpr = {
        tag: 'iset_ref',
        ref: refProjIr,
        elemTy: up.elemTy,
        val: valBvar,
        loc: up.loc,
      };
      innerSeq = { tag: 'iseq', first: setIr, second: innerSeq, loc: up.loc };
    }
    let wrapped: IExpr = innerSeq;
    for (let i = k - 1; i >= 0; i--) {
      const up = updatePlans[i];
      const shiftedVal = shiftIExprBvars(st, up.valIr, i + 1, 0);
      wrapped = {
        tag: 'ilet',
        ty: up.elemTy,
        val: shiftedVal,
        body: wrapped,
        loc: up.loc,
      };
    }
    return {
      iexpr: {
        tag: 'ilet',
        ty: dSupe,
        val: supeIr,
        body: wrapped,
        loc: expr.l,
      },
      ty: dSupe,
    };
  }
  if (A.isSAssign(expr)) {
    const name = expr.id.toname();
    const locHit = lookupLocal(name, ctx);
    if (locHit !== undefined) {
      if (locHit.refKind !== 'var') {
        throw new StaticTypeError(`Cannot assign ':=' to immutable binding '${name}'`, expr.l);
      }
      const elemTy = locHit.scheme.bodyTy;
      const { iexpr: valIr, ty: valTy } = inferExpr(st, expr.value, ctx, scope, level, elemTy);
      constrainSub(st, valTy, elemTy, expr.value.l);
      const refBvar: IExpr = { tag: 'ibvar', idx: locHit.idx, ty: ityRef(elemTy), loc: expr.l };
      return {
        iexpr: { tag: 'iset_ref', ref: refBvar, elemTy, val: valIr, loc: expr.l },
        ty: ityNothing,
      };
    }
    const gRef = scope.values.get(name);
    if (gRef !== undefined) {
      if (gRef.kind !== 'topref' || !gRef.mutable) {
        throw new StaticTypeError(`Cannot assign ':=' to immutable binding '${name}'`, expr.l);
      }
      const elemTy = gRef.elemTy;
      const { iexpr: valIr, ty: valTy } = inferExpr(st, expr.value, ctx, scope, level, elemTy);
      constrainSub(st, valTy, elemTy, expr.value.l);
      const refTl: IExpr = { tag: 'igvar', idx: gRef.defIdx, ty: ityRef(elemTy), capturedArity: 0, loc: expr.l };
      return {
        iexpr: { tag: 'iset_ref', ref: refTl, elemTy, val: valIr, loc: expr.l },
        ty: ityNothing,
      };
    }
    throw new StaticTypeError(`Unbound variable '${name}' in assignment`, expr.l);
  }
  if (A.isSArray(expr)) {
    let elemExpected: ITy | undefined = undefined;
    const isTopExpected = expectedTy !== undefined && deref(expectedTy).tag === 'top';
    if (expectedTy !== undefined) {
      const de = unfoldRefineAll(expectedTy);
      if (de.tag === 'raw_array') {
        elemExpected = de.ty;
      }
    }
    if (expr.values.length === 0) {
      const elemTy = elemExpected ?? freshUVar(st, level);
      return {
        iexpr: { tag: 'iraw_array_lit', elemTy, elems: [], loc: expr.l },
        ty: ityRawArray(elemTy),
      };
    }
    const elemHint =
      elemExpected !== undefined && deref(elemExpected).tag !== 'uvar'
        ? elemExpected
        : isTopExpected
          ? ityTop
          : undefined;
    const valIrs: IExpr[] = [];
    const elemItems: { ty: ITy; loc: Loc }[] = [];
    for (const vAst of expr.values) {
      const { iexpr: vIr, ty: vTy } = inferExpr(st, vAst, ctx, scope, level, elemHint);
      valIrs.push(vIr);
      elemItems.push({ ty: vTy, loc: vAst.l });
    }
    let elemTy: ITy = joinSurfaceBranchList(
      st,
      elemItems,
      scope,
      elemExpected !== undefined && deref(elemExpected).tag !== 'uvar'
        ? elemExpected
        : isTopExpected
          ? ityTop
          : undefined,
      expr.l
    );
    if (elemExpected !== undefined) {
      constrainSub(st, elemTy, elemExpected, expr.l);
      elemTy = elemExpected;
    }
    return {
      iexpr: { tag: 'iraw_array_lit', elemTy, elems: valIrs, loc: expr.l },
      ty: ityRawArray(elemTy),
    };
  }
  if (A.isSReactor(expr)) {
    const reactorsMod = compileTroveModule(st, 'reactors', expr.l);
    const imageMod = compileTroveModule(st, 'image', expr.l);
    const optionMod = compileTroveModule(st, 'option', expr.l);
    const listsMod = compileTroveModule(st, 'lists', expr.l);
    const getModAdtId = (mod: ModuleExports, nm: string): number => {
      const direct = mod.adts.get(nm);
      if (direct !== undefined) return direct;
      const tb = mod.types.get(nm);
      if (tb && tb.kind === 'adt') return tb.adtId;
      throw new Error(`Missing ADT '${nm}' in module`);
    };
    const reactorAdtId = getModAdtId(reactorsMod, 'Reactor');
    const eventSourceAdtId = getModAdtId(reactorsMod, 'EventSource');
    const eventSinkAdtId = getModAdtId(reactorsMod, 'EventSink');
    const eventHandlerAdtId = getModAdtId(reactorsMod, 'EventHandler');
    const imageAdtId = getModAdtId(imageMod, 'Image');
    const imageITy = makeAdtITy(st, imageAdtId, []);
    const optAdtId = optionMod.adts.get('Option')!;
    const noneRef = optionMod.values.get('none')!;
    const someRef = optionMod.values.get('some')!;
    const listAdtId = listsMod.adts.get('List')!;
    const emptyRef = listsMod.values.get('empty')!;
    const linkRef = listsMod.values.get('link')!;
    const onRef = reactorsMod.values.get('on')!;
    const toRef = reactorsMod.values.get('to')!;
    const onToRef = reactorsMod.values.get('on-to')!;
    const makeReactorEventsRef = reactorsMod.values.get('make-reactor-events')!;

    const allowedFields = new Set([
      'init',
      'on-tick',
      'seconds-per-tick',
      'to-draw',
      'on-key',
      'on-raw-key',
      'on-mouse',
      'on-event',
      'stop-when',
      'close-when-stop',
      'title',
    ]);
    const eventFormArity: Record<string, [string, number]> = {
      on: ['on(event-source)', 1],
      to: ['to(event-sink)', 1],
      'on-to': ['on-to(event-source, event-sink)', 2],
    };
    const byName = new Map<string, A.SDataField>();
    const eventFields: A.SEventField[] = [];
    for (const m of expr.fields) {
      if (A.isSEventField(m)) {
        const spec = Object.prototype.hasOwnProperty.call(eventFormArity, m.name)
          ? eventFormArity[m.name]
          : undefined;
        if (!spec) {
          throw new StaticCompileError(
            'well-formed',
            'A reactor option with arguments must be written `on(event-source)`, `to(event-sink)`, or `on-to(event-source, event-sink)`, but found one named `' +
              m.name +
              '`',
            m.l
          );
        }
        if (m.args.length !== spec[1]) {
          throw new StaticCompileError(
            'well-formed',
            'The reactor option `' +
              m.name +
              '` must be written `' +
              spec[0] +
              '`, but found ' +
              String(m.args.length) +
              ' arguments',
            m.l
          );
        }
        eventFields.push(m);
        continue;
      }
      if (A.isSMethodField(m)) {
        throw new StaticCompileError('well-formed', 'A reactor cannot contain method fields', m.l);
      }
      if (!A.isSDataField(m)) {
        throw new StaticCompileError('well-formed', 'Reactor specification only accepts field: value entries', m.l);
      }
      if (!allowedFields.has(m.name)) {
        throw new StaticTypeError(`Unknown reactor configuration field '${m.name}'`, m.l);
      }
      if (byName.has(m.name)) {
        throw new StaticCompileError('duplicate-field', `Duplicate reactor configuration field '${m.name}'`, m.l);
      }
      byName.set(m.name, m);
    }
    if (byName.has('on-key') && byName.has('on-raw-key')) {
      throw new StaticCompileError(
        'well-formed',
        'A reactor can only specify one of on-key and on-raw-key',
        expr.l
      );
    }
    const initField = byName.get('init');
    if (!initField) {
      throw new StaticTypeError("Reactor specification requires an 'init:' field", expr.l);
    }
    let expWTy: ITy | undefined = undefined;
    if (expectedTy !== undefined) {
      const de = unfoldRefineAll(expectedTy);
      if (de.tag === 'data' && de.adtId === reactorAdtId && de.args.length === 1) {
        expWTy = de.args[0].ty;
      }
    }
    const widenSingStrForReactorInit = (t0: ITy): ITy => {
      const dt = deref(t0);
      if (dt.tag === 'sing_str') return ityStr;
      if (dt.tag === 'record') {
        let changed = false;
        const nextFields = dt.fields.map((f) => {
          const wf = widenSingStrForReactorInit(f.ty);
          if (wf !== f.ty) changed = true;
          return { name: f.name, ty: wf };
        });
        return changed ? ityRecord(nextFields) : dt;
      }
      if (dt.tag === 'tuple') {
        let changed = false;
        const nextElems = dt.elems.map((el) => {
          const wel = widenSingStrForReactorInit(el);
          if (wel !== el) changed = true;
          return wel;
        });
        return changed ? ityTuple(nextElems) : dt;
      }
      if (dt.tag === 'data') {
        let changed = false;
        const nextArgs = dt.args.map((a) => {
          if (a.variance === 'cov' || a.variance === 'bivar') {
            const wa = widenSingStrForReactorInit(a.ty);
            if (wa !== a.ty) changed = true;
            return { variance: a.variance, ty: wa };
          }
          return a;
        });
        return changed ? { tag: 'data', adtId: dt.adtId, args: nextArgs } : dt;
      }
      return t0;
    };
    const { iexpr: initIr, ty: rawInitTy } = inferExpr(st, initField.value, ctx, scope, level, expWTy);
    const wTy: ITy = expWTy !== undefined ? expWTy : widenSingStrForReactorInit(rawInitTy);
    constrainSub(st, rawInitTy, wTy, initField.l);

    const buildHandlerOpt = (fieldName: string, handlerTy: ITy): { ir: IExpr; optTy: ITy } => {
      const optTy = makeAdtITy(st, optAdtId, [handlerTy]);
      const f = byName.get(fieldName);
      if (!f) {
        const { iexpr: nIr } = inferGlobalRefExpr(st, noneRef, level, expr.l, [handlerTy]);
        return { ir: nIr, optTy };
      }
      let hIr: IExpr;
      try {
        const inf = inferExpr(st, f.value, ctx, scope, level, handlerTy);
        hIr = inf.iexpr;
        constrainSub(st, inf.ty, handlerTy, f.value.l);
      } catch (subErr: any) {
        const sameHandlerLoc =
          subErr &&
          subErr.loc &&
          f.value.l &&
          (subErr.loc === f.value.l ||
            (typeof subErr.loc.format === 'function' &&
              typeof f.value.l.format === 'function' &&
              subErr.loc.format(true) === f.value.l.format(true)));
        if (subErr instanceof StaticTypeError && sameHandlerLoc) {
          const initLineNote =
            initField.l && 'startLine' in initField.l && typeof initField.l.startLine === 'number' && initField.l.startLine >= 1
              ? ` (from 'init' at line ${initField.l.startLine})`
              : ` (from 'init')`;
          throw new StaticTypeError(
            `Reactor '${fieldName}' handler is incompatible with state type ${formatITyForUser(st, wTy)}${initLineNote}: ${subErr.rawMessage}`,
            f.value.l
          );
        }
        throw subErr;
      }
      const { iexpr: someFnIr } = inferGlobalRefExpr(st, someRef, level, f.l, [handlerTy]);
      return {
        ir: {
          tag: 'iapp',
          fn: someFnIr,
          fnParamTys: [handlerTy],
          fnRetTy: optTy,
          args: [hIr],
          loc: f.l,
        },
        optTy,
      };
    };

    const onTickOpt = buildHandlerOpt('on-tick', ityArrow([wTy], wTy));
    const toDrawOpt = buildHandlerOpt('to-draw', ityArrow([wTy], imageITy));
    const onKeyOpt = buildHandlerOpt('on-key', ityArrow([wTy, ityStr], wTy));
    const modifiersTy = ityOpenRec({
      entries: [
        { key: iklit('alt'), ty: ityBool },
        { key: iklit('control'), ty: ityBool },
        { key: iklit('meta'), ty: ityBool },
        { key: iklit('shift'), ty: ityBool },
      ],
      tail: { tag: 'closed' },
      ordered: false,
    });
    const rawKeyEventTy = ityOpenRec({
      entries: [
        { key: iklit('action'), ty: ityStr },
        { key: iklit('code'), ty: ityNum },
        { key: iklit('key'), ty: ityStr },
        { key: iklit('modifiers'), ty: modifiersTy },
        { key: iklit('symbol'), ty: ityStr },
      ],
      tail: { tag: 'closed' },
      ordered: false,
    });
    const onRawKeyOpt = buildHandlerOpt('on-raw-key', ityArrow([wTy, rawKeyEventTy], wTy));
    const onMouseOpt = buildHandlerOpt('on-mouse', ityArrow([wTy, ityNum, ityNum, ityStr], wTy));
    const stopWhenOpt = buildHandlerOpt('stop-when', ityArrow([wTy], ityBool));

    const evHandlerTy = makeAdtITy(st, eventHandlerAdtId, [wTy]);
    const evHandlerListTy = makeAdtITy(st, listAdtId, [evHandlerTy]);
    const syntaxEventHandlerIrs: { ir: IExpr; loc: Loc }[] = [];
    for (const ef of eventFields) {
      if (ef.name === 'on') {
        const elemTy = freshUVar(st, level);
        const expSrcTy = makeAdtITy(st, eventSourceAdtId, [elemTy]);
        const srcInf = inferExpr(st, ef.args[0], ctx, scope, level, expSrcTy);
        constrainSub(st, srcInf.ty, expSrcTy, ef.args[0].l);
        const expHandlerTy = ityArrow([wTy, elemTy], wTy);
        const hInf = inferExpr(st, ef.value, ctx, scope, level, expHandlerTy);
        constrainSub(st, hInf.ty, expHandlerTy, ef.value.l);
        const { iexpr: onFnIr } = inferGlobalRefExpr(st, onRef, level, ef.l, [wTy, elemTy]);
        syntaxEventHandlerIrs.push({
          ir: {
            tag: 'iapp',
            fn: onFnIr,
            fnParamTys: [expSrcTy, expHandlerTy],
            fnRetTy: evHandlerTy,
            args: [srcInf.iexpr, hInf.iexpr],
            loc: ef.l,
          },
          loc: ef.l,
        });
      } else if (ef.name === 'to') {
        const msgTy = freshUVar(st, level);
        const expSinkTy = makeAdtITy(st, eventSinkAdtId, [msgTy]);
        const sinkInf = inferExpr(st, ef.args[0], ctx, scope, level, expSinkTy);
        constrainSub(st, sinkInf.ty, expSinkTy, ef.args[0].l);
        const expProjTy = ityArrow([wTy], msgTy);
        const pInf = inferExpr(st, ef.value, ctx, scope, level, expProjTy);
        constrainSub(st, pInf.ty, expProjTy, ef.value.l);
        const { iexpr: toFnIr } = inferGlobalRefExpr(st, toRef, level, ef.l, [wTy, msgTy]);
        syntaxEventHandlerIrs.push({
          ir: {
            tag: 'iapp',
            fn: toFnIr,
            fnParamTys: [expSinkTy, expProjTy],
            fnRetTy: evHandlerTy,
            args: [sinkInf.iexpr, pInf.iexpr],
            loc: ef.l,
          },
          loc: ef.l,
        });
      } else {
        const elemTy = freshUVar(st, level);
        const msgTy = freshUVar(st, level);
        const expSrcTy = makeAdtITy(st, eventSourceAdtId, [elemTy]);
        const expSinkTy = makeAdtITy(st, eventSinkAdtId, [msgTy]);
        const srcInf = inferExpr(st, ef.args[0], ctx, scope, level, expSrcTy);
        constrainSub(st, srcInf.ty, expSrcTy, ef.args[0].l);
        const sinkInf = inferExpr(st, ef.args[1], ctx, scope, level, expSinkTy);
        constrainSub(st, sinkInf.ty, expSinkTy, ef.args[1].l);
        const expReplyTy = ityArrow([wTy, elemTy], ityTuple([wTy, msgTy]));
        let rIr: IExpr;
        try {
          const rInf = inferExpr(st, ef.value, ctx, scope, level, expReplyTy);
          rIr = rInf.iexpr;
          constrainSub(st, rInf.ty, expReplyTy, ef.value.l);
        } catch (subErr: any) {
          if (subErr instanceof StaticTypeError) {
            throw new StaticTypeError(
              `The on-to handler must return a tuple {new-state; message}: ${subErr.rawMessage}`,
              subErr.loc || ef.value.l
            );
          }
          throw subErr;
        }
        const { iexpr: onToFnIr } = inferGlobalRefExpr(st, onToRef, level, ef.l, [wTy, elemTy, msgTy]);
        syntaxEventHandlerIrs.push({
          ir: {
            tag: 'iapp',
            fn: onToFnIr,
            fnParamTys: [expSrcTy, expSinkTy, expReplyTy],
            fnRetTy: evHandlerTy,
            args: [srcInf.iexpr, sinkInf.iexpr, rIr],
            loc: ef.l,
          },
          loc: ef.l,
        });
      }
    }

    let evHandlersListIr: IExpr;
    const onEventField = byName.get('on-event');
    if (onEventField) {
      const oeInf = inferExpr(st, onEventField.value, ctx, scope, level, evHandlerListTy);
      constrainSub(st, oeInf.ty, evHandlerListTy, onEventField.value.l);
      evHandlersListIr = oeInf.iexpr;
    } else {
      const { iexpr: empIr } = inferGlobalRefExpr(st, emptyRef, level, expr.l, [evHandlerTy]);
      evHandlersListIr = empIr;
    }
    for (let i = syntaxEventHandlerIrs.length - 1; i >= 0; i--) {
      const item = syntaxEventHandlerIrs[i];
      const { iexpr: lnkFnIr } = inferGlobalRefExpr(st, linkRef, level, item.loc, [evHandlerTy]);
      evHandlersListIr = {
        tag: 'iapp',
        fn: lnkFnIr,
        fnParamTys: [evHandlerTy, evHandlerListTy],
        fnRetTy: evHandlerListTy,
        args: [item.ir, evHandlersListIr],
        loc: item.loc,
      };
    }

    let secPerTickIr: IExpr;
    const sptField = byName.get('seconds-per-tick');
    if (sptField) {
      const { iexpr: sIr, ty: sTy } = inferExpr(st, sptField.value, ctx, scope, level, ityNum);
      constrainSub(st, sTy, ityNum, sptField.value.l);
      secPerTickIr = sIr;
    } else {
      secPerTickIr = {
        tag: 'ilit',
        lit: { tag: 'num', val: { tag: 'exact', num: 1n, den: 28n } },
        ty: tyNum,
        loc: expr.l,
      };
    }

    let closeWhenStopIr: IExpr;
    const cwsField = byName.get('close-when-stop');
    if (cwsField) {
      const { iexpr: cIr, ty: cTy } = inferExpr(st, cwsField.value, ctx, scope, level, ityBool);
      constrainSub(st, cTy, ityBool, cwsField.value.l);
      closeWhenStopIr = cIr;
    } else {
      closeWhenStopIr = {
        tag: 'ilit',
        lit: { tag: 'bool', val: false },
        ty: tyBool,
        loc: expr.l,
      };
    }

    let titleIr: IExpr;
    const titleField = byName.get('title');
    if (titleField) {
      const { iexpr: tIr, ty: tTy } = inferExpr(st, titleField.value, ctx, scope, level, ityStr);
      constrainSub(st, tTy, ityStr, titleField.value.l);
      titleIr = tIr;
    } else {
      titleIr = {
        tag: 'iascribe',
        expr: {
          tag: 'ilit',
          lit: { tag: 'str', val: 'pyret-reactor' },
          ty: tySingStr(colKeyLit('pyret-reactor')),
          loc: expr.l,
        },
        targetTy: ityStr,
        loc: expr.l,
      };
    }

    const reactorTy = makeAdtITy(st, reactorAdtId, [wTy]);
    const { iexpr: mkFnIr } = inferGlobalRefExpr(st, makeReactorEventsRef, level, expr.l, [wTy]);
    const paramTys: ITy[] = [
      wTy,
      onTickOpt.optTy,
      ityNum,
      toDrawOpt.optTy,
      onKeyOpt.optTy,
      onRawKeyOpt.optTy,
      onMouseOpt.optTy,
      stopWhenOpt.optTy,
      ityBool,
      ityStr,
      evHandlerListTy,
    ];
    const reactorAppIr: IExpr = {
      tag: 'iapp',
      fn: mkFnIr,
      fnParamTys: paramTys,
      fnRetTy: reactorTy,
      args: [
        initIr,
        onTickOpt.ir,
        secPerTickIr,
        toDrawOpt.ir,
        onKeyOpt.ir,
        onRawKeyOpt.ir,
        onMouseOpt.ir,
        stopWhenOpt.ir,
        closeWhenStopIr,
        titleIr,
        evHandlersListIr,
      ],
      loc: expr.l,
    };
    return {
      iexpr: reactorAppIr,
      ty: reactorTy,
    };
  }
  if (A.isSBracket(expr)) {
    const { iexpr: objIr, ty: objTy } = inferExpr(st, expr.obj, ctx, scope, level);
    let dObj = unfoldRefineAll(objTy);
    if (dObj.tag === 'uvar' && dObj.generalizedParamId === undefined) {
      const rTail = freshRUVar(st, dObj.level);
      const rowGuess = ityRow({ entries: [], tail: rTail, ordered: false });
      unify(st, dObj, rowGuess, expr.l);
      dObj = deref(dObj);
    }
    if (dObj.tag === 'row') {
      return inferRowLookup(st, expr.l, objIr, dObj, expr.key, ctx, scope, level);
    }
    throw new StaticTypeError('Bracket indexing r[col] requires a Row value in Phase 3', expr.l);
  }
  if (A.isSTuple(expr)) {
    const isTopExpected = expectedTy !== undefined && deref(expectedTy).tag === 'top';
    const expUnf = expectedTy !== undefined ? unfoldRefineAll(expectedTy) : undefined;
    const expElems =
      expUnf !== undefined && expUnf.tag === 'tuple' && expUnf.elems.length === expr.fields.length
        ? expUnf.elems
        : undefined;
    const elemIrs: IExpr[] = [];
    const elemTys: ITy[] = [];
    for (let i = 0; i < expr.fields.length; i++) {
      const { iexpr: eIr, ty: eTy } = inferExpr(st, 
        expr.fields[i],
        ctx,
        scope,
        level,
        expElems ? expElems[i] : isTopExpected ? ityTop : undefined
      );
      elemIrs.push(eIr);
      elemTys.push(eTy);
    }
    return {
      iexpr: { tag: 'ituple', elems: elemIrs, elemTys, loc: expr.l },
      ty: ityTuple(elemTys),
    };
  }
  if (A.isSTupleGet(expr)) {
    const { iexpr: tupIr, ty: tupTy } = inferExpr(st, expr.tup, ctx, scope, level);
    const dTup = unfoldRefineAll(tupTy);
    if (dTup.tag === 'tuple') {
      if (expr.index < 0 || expr.index >= dTup.elems.length) {
        throw new StaticTypeError(
          `Tuple index ${expr.index} out of bounds for tuple of length ${dTup.elems.length}`,
          expr.indexLoc ?? expr.l
        );
      }
      return {
        iexpr: {
          tag: 'ituple_get',
          tup: tupIr,
          tupTy: dTup,
          idx: expr.index,
          elemTy: dTup.elems[expr.index],
          loc: expr.l,
        },
        ty: dTup.elems[expr.index],
      };
    }
    throw new StaticTypeError('Tuple projection requires a tuple value', expr.l);
  }
  if (A.isSMethod(expr)) {
    if (expr.args.length < 1) {
      throw new StaticCompileError('well-formed', "Method must declare at least a 'self' parameter", expr.l);
    }
    const pKinds = inferTypeParamKinds(expr.params, [expr.ann], expr.args, expr.body);
    const { nextScope, binders: rawBinders } = withPolyTypeParams(st, expr.params, scope, pKinds);
    let expSelf: ITy | undefined = undefined;
    let expParams: readonly ITy[] | undefined = undefined;
    let expRet: ITy | undefined = undefined;
    if (expectedTy !== undefined && rawBinders.length === 0) {
      const de = unfoldRefineAll(expectedTy);
      if (de.tag === 'meth') {
        const dfn = deref(de.fnTy);
        if (dfn.tag === 'arrow' && dfn.params.length === expr.args.length - 1) {
          expSelf = de.selfTy;
          expParams = dfn.params;
          expRet = dfn.ret;
        }
      }
    }
    const selfBind = expr.args[0];
    const paramBinds = expr.args.slice(1);
    const selfTy = resolvePatternType(st, selfBind, nextScope, level, ctx, expSelf);
    const { paramTys, baseParamEntries, destructOps } = buildCallableParams(st, 
      paramBinds,
      nextScope,
      level,
      ctx,
      expParams
    );
    let selfEntryName: string | null = null;
    if (A.isSBind(selfBind)) {
      selfEntryName = A.isSUnderscore(selfBind.id) ? null : selfBind.id.toname();
    } else {
      const frameNames = new Map<string, boolean>();
      planDestructuringFromSlot(
        selfBind,
        (added) => added + paramBinds.length,
        selfTy,
        destructOps,
        frameNames
      );
    }
    const selfEntry: LocalEntry = {
      name: selfEntryName,
      scheme: { binders: [], bodyTy: selfTy },
      shadowedInFrame: baseParamEntries.some((e) => e.name !== null && e.name === selfEntryName),
    };
    const baseCtx = [...baseParamEntries, selfEntry, ...ctx];
    const declaredRet = A.isABlank(expr.ann)
      ? (expRet ?? freshUVar(st, level))
      : resolveAnn(st, expr.ann, nextScope, level, baseCtx, false, true);
    const { iexpr: bodyIr, ty: bodyTy } = applyDestructOps(baseCtx, destructOps, (innerCtx) =>
      inferExpr(st, expr.body, innerCtx, nextScope, level, declaredRet)
    );
    constrainSub(st, bodyTy, declaredRet, bodyReturnLoc(expr.body));
    const binders = finalizeBindersAvoids(st, rawBinders);
    const { methIr: outIr, methTy: outTy } = buildMethodExprAndTy(
      binders,
      selfTy,
      paramTys,
      bodyIr,
      declaredRet,
      expr.l,
      selfBind.l,
      baseParamEntries.map((pe) => ({ name: pe.name, symId: pe.symId }))
    );
    if (expr._check !== undefined && binders.length === 0) {
      const chkIr = inferCheckBlockExpr(st, expr._checkLoc ?? expr.l, 'method-where', expr._check, ctx, scope, level);
      return {
        iexpr: { tag: 'iseq', first: chkIr, second: outIr, loc: expr.l },
        ty: outTy,
      };
    }
    return { iexpr: outIr, ty: outTy };
  }
  if (A.isSExtend(expr)) {
    const seenNames = new Set<string>();
    for (const f of expr.fields) {
      if (seenNames.has(f.name)) {
        throw new StaticCompileError('duplicate-field', `Duplicate field '${f.name}' in object extension`, f.l);
      }
      seenNames.add(f.name);
      if (A.isSMethodField(f)) {
        if (f.args.length < 1) {
          throw new StaticCompileError('well-formed', `Method '${f.name}' must declare at least a 'self' parameter`, f.l);
        }
      }
    }

    const isDataFieldMeth = (f: A.Member): boolean =>
      A.isSDataField(f) && A.isSMethod(unwrapParens(f.value));

    const { iexpr: rawBaseIr, ty: rawBaseTy } = inferExpr(st, expr.supe, ctx, scope, level);
    const dRawBase = deref(rawBaseTy);
    let { ir: unwBaseIr, ty: unwBaseTy } = unwrapMuExpr(rawBaseIr, rawBaseTy, expr.l);
    let dBase = unfoldRefineAll(unwBaseTy);

    let preInferredPlainUpdates:
      | { name: string; expr: IExpr; ty: ITy; fieldLoc: Loc; valLoc: Loc }[]
      | undefined = undefined;

    if (dBase.tag === 'uvar' && dBase.generalizedParamId === undefined) {
      let anyAdtMatchesExtend = false;
      if (
        expr.fields.length > 0 &&
        expr.fields.every((f) => A.isSDataField(f) && !isDataFieldMeth(f))
      ) {
        for (const tEntry of scope.types.values()) {
          if (tEntry.kind === 'adt') {
            const m = st.adts[tEntry.adtId];
            if (
              m &&
              m.variantFieldITys.some((vfs, vIdx) =>
                expr.fields.every((ef) => {
                  const fp = vfs.findIndex((vf) => vf.name === ef.name);
                  return fp >= 0 && !m.variantFieldMutable[vIdx][fp];
                })
              )
            ) {
              anyAdtMatchesExtend = true;
              break;
            }
          }
        }
      }
      if (anyAdtMatchesExtend) {
        preInferredPlainUpdates = [];
        for (const f of expr.fields) {
          const sf = f as A.SDataField;
          const { iexpr: fIr, ty: fTy } = inferExpr(st, sf.value, ctx, scope, level);
          preInferredPlainUpdates.push({
            name: sf.name,
            expr: fIr,
            ty: fTy,
            fieldLoc: sf.l,
            valLoc: sf.value.l,
          });
        }
        const postUnw = unwrapMuExpr(unwBaseIr, unwBaseTy, expr.l);
        unwBaseIr = postUnw.ir;
        unwBaseTy = postUnw.ty;
        dBase = deref(unwBaseTy);
        if (dBase.tag === 'uvar' && dBase.generalizedParamId === undefined) {
          const resTy = freshUVar(st, dBase.level);
          if (!dBase.deferredExtends) {
            dBase.deferredExtends = [];
          }
          dBase.deferredExtends.push({
            updates: preInferredPlainUpdates.map((u) => ({
              name: u.name,
              ty: u.ty,
              fieldLoc: u.fieldLoc,
              valLoc: u.valLoc,
            })),
            resTy,
            loc: expr.l,
          });
          const deNode: Extract<IExpr, { tag: 'ideferred_extend' }> = {
            tag: 'ideferred_extend',
            base: unwBaseIr,
            baseTy: dBase,
            updates: preInferredPlainUpdates,
            resTy,
            loc: expr.l,
          };
          st.deferredExtendNodes.push(deNode);
          return { iexpr: deNode, ty: resTy };
        }
      } else {
        const uLvl = dBase.level;
        const entries: ISchemaEntry[] = expr.fields.map((f) => ({
          key: iklit(f.name),
          ty: freshUVar(st, uLvl),
        }));
        const rTail = freshRUVar(
          st,
          uLvl,
          entries.map((e) => e.key)
        );
        unify(st, dBase, ityOpenRec({ entries, tail: rTail, ordered: false }), expr.supe.l);
        dBase = deref(dBase);
      }
    }

    if (dBase.tag === 'data') {
      const meta = st.adts[dBase.adtId];
      for (const f of expr.fields) {
        if (A.isSMethodField(f) || isDataFieldMeth(f)) {
          throw new StaticTypeError(
            `Cannot add or override method '${f.name}' via .{ ... } on '${meta.name}' (a 'data' value)`,
            f.l
          );
        }
        if (A.isSMutableField(f)) {
          throw new StaticTypeError(
            `Cannot add mutable field '${f.name}' via .{ ... } on '${meta.name}' (a 'data' value)`,
            f.l
          );
        }
      }
      let adtUpdates: { name: string; expr: IExpr; ty: ITy; fieldLoc: Loc; valLoc: Loc }[];
      if (preInferredPlainUpdates !== undefined) {
        adtUpdates = preInferredPlainUpdates;
      } else {
        for (const f of expr.fields) {
          const existsAnywhere = meta.variantFieldITys.some((vfs) => vfs.some((vf) => vf.name === f.name));
          if (!existsAnywhere) {
            throw new StaticTypeError(formatMissingAdtFieldMsg(meta, f.name), f.l);
          }
        }
        const matchingVariants: number[] = [];
        for (let vIdx = 0; vIdx < meta.variantFieldITys.length; vIdx++) {
          const vfs = meta.variantFieldITys[vIdx];
          if (expr.fields.every((ef) => vfs.some((vf) => vf.name === ef.name))) {
            matchingVariants.push(vIdx);
          }
        }
        if (matchingVariants.length === 0 && expr.fields.length > 0) {
          throw new StaticTypeError(
            `No variant of '${meta.name}' has all updated fields (${expr.fields.map((f) => `'${f.name}'`).join(', ')})`,
            expr.l
          );
        }
        const substMap = new Map<number, ITy>();
        for (let i = 0; i < meta.paramIds.length; i++) {
          substMap.set(meta.paramIds[i], dBase.args[i].ty);
        }
        adtUpdates = [];
        for (const f of expr.fields) {
          const sf = f as A.SDataField;
          for (const vIdx of matchingVariants) {
            const fPos = meta.variantFieldITys[vIdx].findIndex((vf) => vf.name === sf.name);
            if (meta.variantFieldMutable[vIdx][fPos]) {
              throw new StaticTypeError(
                `Cannot update mutable 'ref' field '${sf.name}' on '${meta.name}' via .{ ... }; use !{ ${sf.name}: ... } instead`,
                sf.l
              );
            }
          }
          const instTys = matchingVariants.map((vIdx) =>
            substSkolemsITy(substMap, meta.variantFieldITys[vIdx].find((vf) => vf.name === sf.name)!.ty)
          );
          const expectedFTy =
            instTys.length === 1 && !hasActiveUVar(instTys[0]) ? instTys[0] : undefined;
          const { iexpr: fIr, ty: fTy } = inferExpr(st, sf.value, ctx, scope, level, expectedFTy);
          adtUpdates.push({
            name: sf.name,
            expr: fIr,
            ty: fTy,
            fieldLoc: sf.l,
            valLoc: sf.value.l,
          });
        }
      }
      const lowered = buildAdtFunctionalUpdateIExpr(st, unwBaseIr, dBase, adtUpdates, expr.l);
      return { iexpr: lowered, ty: dBase };
    }

    if (dBase.tag !== 'record' && dBase.tag !== 'open_rec') {
      throw new StaticTypeError(
        `Record extension .{ ... } requires an object/record value, got ${formatITyForUser(st, dBase)}`,
        expr.supe.l,
        'extend-non-object'
      );
    }
    for (const f of expr.fields) {
      if (f.name === '_equals') {
        throw new StaticTypeError(
          "Custom '_equals' is only supported on 'data' declarations, not on records/objects",
          f.l
        );
      }
    }

    if (dBase.tag === 'open_rec') {
      let ns = normalizeISchema(dBase.schema);
      for (const f of expr.fields) {
        let fEntry = lookupISchemaEntry(ns, iklit(f.name));
        if (!fEntry && ns.tail.tag === 'ruvar' && ns.tail.generalizedParamId === undefined) {
          for (const av of ns.tail.avoid) requireKeyApart(st, iklit(f.name), av, f.l);
          const fTy = freshUVar(st, ns.tail.level);
          const nextR = freshRUVar(st, ns.tail.level, [...ns.tail.avoid, iklit(f.name)]);
          ns.tail.linkSchema = {
            entries: [{ key: iklit(f.name), ty: fTy }],
            tail: nextR,
            ordered: false,
          };
          ns = normalizeISchema(dBase.schema);
          fEntry = lookupISchemaEntry(ns, iklit(f.name));
        }
        if (!fEntry) {
          throw new StaticTypeError(
            `Cannot extend undeclared field '${f.name}' on ${formatITyForUser(st, dBase)}`,
            f.l
          );
        }
      }
      const sObjTy = ityOpenRec({ entries: ns.entries, tail: ns.tail, ordered: false });
      const preMap = new Map<string, { expr: IExpr; ty: ITy; valLoc: Loc }>();
      if (preInferredPlainUpdates !== undefined) {
        for (const u of preInferredPlainUpdates) {
          preMap.set(u.name, { expr: u.expr, ty: u.ty, valLoc: u.valLoc });
        }
      }
      const updateExprs: IRecordFieldExpr[] = [];
      for (const f of expr.fields) {
        const declTy = lookupISchemaEntry(ns, iklit(f.name))!.ty;
        const dDecl = deref(declTy);
        if (preMap.has(f.name)) {
          const pu = preMap.get(f.name)!;
          const dpu = deref(pu.ty);
          if (dpu.tag === 'meth') {
            constrainSub(st, sObjTy, dpu.selfTy, pu.valLoc);
            constrainSub(st, dpu.fnTy, declTy, pu.valLoc);
          } else {
            constrainSub(st, pu.ty, declTy, pu.valLoc);
          }
          updateExprs.push({ name: f.name, expr: pu.expr });
        } else if (A.isSDataField(f) && !isDataFieldMeth(f)) {
          const { iexpr: fIr, ty: fTy } = inferExpr(
            st,
            f.value,
            ctx,
            scope,
            level,
            hasActiveUVar(declTy) ? undefined : declTy
          );
          const dfTy = deref(fTy);
          if (dfTy.tag === 'meth') {
            constrainSub(st, sObjTy, dfTy.selfTy, f.value.l);
            constrainSub(st, dfTy.fnTy, declTy, f.value.l);
          } else {
            constrainSub(st, fTy, declTy, f.value.l);
          }
          updateExprs.push({ name: f.name, expr: fIr });
        } else if (A.isSMutableField(f)) {
          const elemTy = !A.isABlank(f.ann)
            ? resolveAnn(st, f.ann, scope, level, ctx, false, true)
            : dDecl.tag === 'ref'
              ? dDecl.ty
              : freshUVar(st, level);
          const { iexpr: vIr, ty: vTy } = inferExpr(
            st,
            f.value,
            ctx,
            scope,
            level,
            hasActiveUVar(elemTy) ? undefined : elemTy
          );
          constrainSub(st, vTy, elemTy, f.value.l);
          constrainSub(st, ityRef(elemTy), declTy, f.l);
          updateExprs.push({
            name: f.name,
            expr: { tag: 'ialloc_ref', elemTy, init: vIr, loc: f.l },
          });
        } else if (A.isSDataField(f) && isDataFieldMeth(f)) {
          const mAst = unwrapParens(f.value) as A.SMethod;
          const expMeth =
            mAst.args.length >= 1
              ? ityMeth(
                  sObjTy,
                  ityArrow(
                    dDecl.tag === 'arrow' && dDecl.params.length === mAst.args.length - 1
                      ? dDecl.params
                      : mAst.args.slice(1).map(() => freshUVar(st, level)),
                    dDecl.tag === 'arrow' ? dDecl.ret : freshUVar(st, level)
                  )
                )
              : undefined;
          const { iexpr: mIr, ty: mTy } = inferExpr(st, f.value, ctx, scope, level, expMeth);
          const dmTy = deref(mTy);
          if (dmTy.tag === 'meth') {
            constrainSub(st, sObjTy, dmTy.selfTy, f.l);
            constrainSub(st, dmTy.fnTy, declTy, f.l);
          } else {
            constrainSub(st, mTy, declTy, f.l);
          }
          updateExprs.push({ name: f.name, expr: mIr });
        } else if (A.isSMethodField(f)) {
          const pKinds = inferTypeParamKinds(f.params, [f.ann], f.args, f.body);
          const { nextScope, binders: rawBinders } = withPolyTypeParams(st, f.params, scope, pKinds);
          const selfBind = f.args[0];
          const paramBinds = f.args.slice(1);
          const selfTy =
            A.isSBind(selfBind) && A.isABlank(selfBind.ann)
              ? sObjTy
              : resolvePatternType(st, selfBind, nextScope, level, ctx);
          const expParams =
            rawBinders.length === 0 && dDecl.tag === 'arrow' && dDecl.params.length === paramBinds.length
              ? dDecl.params
              : undefined;
          const { paramTys, baseParamEntries, destructOps } = buildCallableParams(
            st,
            paramBinds,
            nextScope,
            level,
            ctx,
            expParams,
            f.body
          );
          let selfEntryName: string | null = null;
          if (A.isSBind(selfBind)) {
            selfEntryName = A.isSUnderscore(selfBind.id) ? null : selfBind.id.toname();
          } else {
            const frameNames = new Map<string, boolean>();
            planDestructuringFromSlot(
              selfBind,
              (added) => added + paramBinds.length,
              selfTy,
              destructOps,
              frameNames
            );
          }
          const selfEntry: LocalEntry = {
            name: selfEntryName,
            scheme: { binders: [], bodyTy: selfTy },
            shadowedInFrame: baseParamEntries.some((e) => e.name !== null && e.name === selfEntryName),
          };
          const baseCtx = [...baseParamEntries, selfEntry, ...ctx];
          const declaredRet = !A.isABlank(f.ann)
            ? resolveAnn(st, f.ann, nextScope, level, baseCtx, false, true)
            : rawBinders.length === 0 && dDecl.tag === 'arrow'
              ? dDecl.ret
              : freshUVar(st, level);
          const { iexpr: bodyIr, ty: bodyTy } = applyDestructOps(baseCtx, destructOps, (innerCtx) =>
            inferExpr(st, f.body, innerCtx, nextScope, level, declaredRet)
          );
          constrainSub(st, bodyTy, declaredRet, bodyReturnLoc(f.body));
          const binders = finalizeBindersAvoids(st, rawBinders);
          const { methIr, methTy } = buildMethodExprAndTy(
            binders,
            selfTy,
            paramTys,
            bodyIr,
            declaredRet,
            f.l,
            selfBind.l
          );
          const dmTy = deref(methTy);
          if (dmTy.tag === 'meth') {
            constrainSub(st, sObjTy, dmTy.selfTy, selfBind.l);
            constrainSub(st, dmTy.fnTy, declTy, f.l);
          }
          updateExprs.push({ name: f.name, expr: methIr });
        }
      }
      return {
        iexpr: {
          tag: 'irec_extend',
          base: unwBaseIr,
          baseTy: sObjTy,
          updates: updateExprs,
          resTy: sObjTy,
          loc: expr.l,
        },
        ty: sObjTy,
      };
    }

    const dataUpdates = new Map<string, { ir: IExpr; ty: ITy }>();
    if (preInferredPlainUpdates !== undefined) {
      for (const u of preInferredPlainUpdates) {
        dataUpdates.set(u.name, { ir: u.expr, ty: u.ty });
      }
    } else {
      for (const f of expr.fields) {
        if (A.isSDataField(f) && !isDataFieldMeth(f)) {
          const { iexpr: fIr, ty: fTy } = inferExpr(st, f.value, ctx, scope, level);
          dataUpdates.set(f.name, { ir: fIr, ty: fTy });
        } else if (A.isSMutableField(f)) {
          const elemTy = A.isABlank(f.ann) ? freshUVar(st, level) : resolveAnn(st, f.ann, scope, level, ctx, false, true);
          const { iexpr: vIr, ty: vTy } = inferExpr(
            st,
            f.value,
            ctx,
            scope,
            level,
            hasActiveUVar(elemTy) ? undefined : elemTy
          );
          constrainSub(st, vTy, elemTy, f.value.l);
          dataUpdates.set(f.name, {
            ir: { tag: 'ialloc_ref', elemTy, init: vIr, loc: f.l },
            ty: ityRef(elemTy),
          });
        }
      }
    }

    const allKnownMethNames = new Set<string>();
    for (const bf of dBase.fields) {
      const dbf = deref(bf.ty);
      if (!dataUpdates.has(bf.name) && (dbf.tag === 'meth' || dbf.tag === 'arrow')) {
        allKnownMethNames.add(bf.name);
      }
    }
    for (const f of expr.fields) {
      if (A.isSMethodField(f) || isDataFieldMeth(f)) {
        allKnownMethNames.add(f.name);
      }
    }

    const extMethsNeedingMu = new Set<string>();
    const extMethUsages = new Map<
      string,
      { callsSelfMethod: boolean; escapesSelf: boolean; extendsSelf: boolean; usedFields: Set<string> }
    >();
    for (const f of expr.fields) {
      const mArgs = A.isSMethodField(f)
        ? f.args
        : isDataFieldMeth(f)
          ? (unwrapParens((f as A.SDataField).value) as A.SMethod).args
          : undefined;
      const mBody = A.isSMethodField(f)
        ? f.body
        : isDataFieldMeth(f)
          ? (unwrapParens((f as A.SDataField).value) as A.SMethod).body
          : undefined;
      if (mArgs && mBody && mArgs.length >= 1) {
        const sb = mArgs[0];
        if (A.isSBind(sb) && A.isABlank(sb.ann)) {
          if (A.isSUnderscore(sb.id)) {
            extMethUsages.set(f.name, {
              callsSelfMethod: false,
              escapesSelf: false,
              extendsSelf: false,
              usedFields: new Set(),
            });
          } else {
            const selfNm = sb.id.toname();
            const usage = {
              callsSelfMethod: false,
              escapesSelf: false,
              extendsSelf: false,
              usedFields: new Set<string>(),
            };
            const initSh = new Set<string>();
            for (let k = 1; k < mArgs.length; k++) bindNamesInPat(mArgs[k], initSh);
            analyzeSelfUsageInExpr(selfNm, allKnownMethNames, mBody, initSh, usage);
            extMethUsages.set(f.name, usage);
            if (usage.callsSelfMethod || usage.escapesSelf || usage.extendsSelf) {
              extMethsNeedingMu.add(f.name);
            }
          }
        }
      }
    }
    const extNeedsMu = extMethsNeedingMu.size > 0;

    const findBaseArrowSig = (
      fieldName: string,
      arity: number
    ): { params: readonly ITy[]; ret: ITy } | undefined => {
      const origBf = dBase.fields.find((bf) => bf.name === fieldName);
      if (!origBf) return undefined;
      const dbf = deref(origBf.ty);
      if (dbf.tag === 'meth') {
        const dfn = deref(dbf.fnTy);
        if (dfn.tag === 'arrow' && dfn.params.length === arity) {
          return { params: dfn.params, ret: dfn.ret };
        }
      }
      if (dbf.tag === 'arrow' && dbf.params.length === arity) {
        return { params: dbf.params, ret: dbf.ret };
      }
      return undefined;
    };

    const dataSelfEntries: ISchemaEntry[] = [];
    for (const bf of dBase.fields) {
      if (!seenNames.has(bf.name)) {
        const dbf = deref(bf.ty);
        dataSelfEntries.push({
          key: iklit(bf.name),
          ty: dbf.tag === 'meth' ? dbf.fnTy : bf.ty,
        });
      } else if (dataUpdates.has(bf.name)) {
        dataSelfEntries.push({ key: iklit(bf.name), ty: dataUpdates.get(bf.name)!.ty });
      }
    }
    for (const f of expr.fields) {
      if (dataUpdates.has(f.name) && !dataSelfEntries.some((e) => (e.key as Extract<IColKey, { tag: 'klit' }>).name === f.name)) {
        dataSelfEntries.push({ key: iklit(f.name), ty: dataUpdates.get(f.name)!.ty });
      }
    }
    const flatDefaultSelfTy = ityOpenRec({ entries: dataSelfEntries, tail: { tag: 'closed' }, ordered: false });
    const dataSelfEntryNames = new Set(
      dataSelfEntries.map((e) => (e.key as Extract<IColKey, { tag: 'klit' }>).name)
    );
    const pickExtFlatSelfTy = (mName: string): ITy => {
      const u = extMethUsages.get(mName);
      if (
        u !== undefined &&
        !u.callsSelfMethod &&
        !u.escapesSelf &&
        !u.extendsSelf &&
        Array.from(u.usedFields).every((uf) => dataSelfEntryNames.has(uf))
      ) {
        return ityOpenRec({
          entries: dataSelfEntries.filter((e) =>
            u.usedFields.has((e.key as Extract<IColKey, { tag: 'klit' }>).name)
          ),
          tail: { tag: 'closed' },
          ordered: false,
        });
      }
      return flatDefaultSelfTy;
    };

    const muExtObjTy: IMuObjNode | undefined = extNeedsMu
      ? { tag: 'imu_obj', paramId: -(freshSkolemId(st) + 1), fields: [] }
      : undefined;

    const preExtMethods = new Map<
      string,
      {
        nextScope: ScopeEnv;
        rawBinders: IPolyBinder[];
        selfBind: A.Bind;
        selfTy: ITy;
        paramTys: ITy[];
        baseParamEntries: LocalEntry[];
        destructOps: DestructOp[];
        retTy: ITy;
      }
    >();

    if (muExtObjTy !== undefined) {
      const preFieldMap = new Map<string, ITy>();
      for (const bf of dBase.fields) {
        if (!seenNames.has(bf.name)) {
          preFieldMap.set(bf.name, bf.ty);
        }
      }
      for (const [uk, du] of dataUpdates) {
        preFieldMap.set(uk, du.ty);
      }
      for (const f of expr.fields) {
        if (A.isSMethodField(f)) {
          const pKinds = inferTypeParamKinds(f.params, [f.ann], f.args, f.body);
          const { nextScope, binders: rawBinders } = withPolyTypeParams(st, f.params, scope, pKinds);
          const selfBind = f.args[0];
          const paramBinds = f.args.slice(1);
          const selfTy =
            A.isSBind(selfBind) && A.isABlank(selfBind.ann)
              ? (extMethsNeedingMu.has(f.name) ? muExtObjTy : pickExtFlatSelfTy(f.name))
              : resolvePatternType(st, selfBind, nextScope, level, ctx);
          const baseSig = rawBinders.length === 0 ? findBaseArrowSig(f.name, paramBinds.length) : undefined;
          const { paramTys, baseParamEntries, destructOps } = buildCallableParams(
            st,
            paramBinds,
            nextScope,
            level,
            ctx,
            baseSig?.params,
            f.body
          );
          const retTy = A.isABlank(f.ann)
            ? freshUVar(st, level)
            : resolveAnn(st, f.ann, nextScope, level, [...baseParamEntries, ...ctx], false, true);
          preExtMethods.set(f.name, {
            nextScope,
            rawBinders,
            selfBind,
            selfTy,
            paramTys,
            baseParamEntries,
            destructOps,
            retTy,
          });
          const preMethTy = ityMeth(selfTy, wrapPolyBindersITy(rawBinders, ityArrow(paramTys, retTy)));
          preFieldMap.set(f.name, preMethTy);
        } else if (A.isSDataField(f) && isDataFieldMeth(f)) {
          const mAst = unwrapParens(f.value) as A.SMethod;
          const paramBinds = mAst.args.slice(1);
          const baseSig = mAst.params.length === 0 ? findBaseArrowSig(f.name, paramBinds.length) : undefined;
          const preParams = baseSig ? [...baseSig.params] : paramBinds.map(() => freshUVar(st, level));
          const preRet = !A.isABlank(mAst.ann)
            ? resolveAnn(st, mAst.ann, scope, level, ctx, false, true)
            : freshUVar(st, level);
          const preSelf = extMethsNeedingMu.has(f.name) ? muExtObjTy : pickExtFlatSelfTy(f.name);
          preFieldMap.set(f.name, ityMeth(preSelf, ityArrow(preParams, preRet)));
        }
      }
      const orderedPreFields: IRecordField[] = [];
      for (const bf of dBase.fields) {
        orderedPreFields.push({ name: bf.name, ty: preFieldMap.get(bf.name)! });
      }
      for (const f of expr.fields) {
        if (!orderedPreFields.some((of) => of.name === f.name)) {
          orderedPreFields.push({ name: f.name, ty: preFieldMap.get(f.name)! });
        }
      }
      muExtObjTy.fields = orderedPreFields;
    }

    const updateExprs: IRecordFieldExpr[] = [];
    const updateTys = new Map<string, ITy>();
    for (const f of expr.fields) {
      if (dataUpdates.has(f.name)) {
        const du = dataUpdates.get(f.name)!;
        updateExprs.push({ name: f.name, expr: du.ir });
        updateTys.set(f.name, du.ty);
      } else if (A.isSDataField(f) && isDataFieldMeth(f)) {
        const mAst = unwrapParens(f.value) as A.SMethod;
        const preField = muExtObjTy?.fields.find((mf) => mf.name === f.name);
        const dPreField = preField ? deref(preField.ty) : undefined;
        const baseSig = mAst.params.length === 0 ? findBaseArrowSig(f.name, mAst.args.length - 1) : undefined;
        const expMeth =
          dPreField && dPreField.tag === 'meth'
            ? dPreField
            : mAst.args.length >= 1
              ? ityMeth(
                  extMethsNeedingMu.has(f.name) && muExtObjTy !== undefined ? muExtObjTy : pickExtFlatSelfTy(f.name),
                  ityArrow(
                    baseSig ? baseSig.params : mAst.args.slice(1).map(() => freshUVar(st, level)),
                    freshUVar(st, level)
                  )
                )
              : undefined;
        const { iexpr: mIr, ty: mTy } = inferExpr(st, f.value, ctx, scope, level, expMeth);
        updateExprs.push({ name: f.name, expr: mIr });
        updateTys.set(f.name, mTy);
        if (muExtObjTy !== undefined) {
          const idx = muExtObjTy.fields.findIndex((mf) => mf.name === f.name);
          if (idx >= 0) muExtObjTy.fields[idx] = { name: f.name, ty: mTy };
        }
      } else if (A.isSMethodField(f)) {
        const preM = preExtMethods.get(f.name);
        const pKinds = preM ? [] : inferTypeParamKinds(f.params, [f.ann], f.args, f.body);
        const nextScopeAndBinders = preM
          ? { nextScope: preM.nextScope, binders: preM.rawBinders }
          : withPolyTypeParams(st, f.params, scope, pKinds);
        const nextScope = nextScopeAndBinders.nextScope;
        const rawBinders = nextScopeAndBinders.binders;
        const selfBind = preM ? preM.selfBind : f.args[0];
        const paramBinds = f.args.slice(1);
        const selfTy = preM
          ? preM.selfTy
          : A.isSBind(selfBind) && A.isABlank(selfBind.ann)
            ? (extMethsNeedingMu.has(f.name) && muExtObjTy !== undefined ? muExtObjTy : pickExtFlatSelfTy(f.name))
            : resolvePatternType(st, selfBind, nextScope, level, ctx);
        const baseSig = rawBinders.length === 0 ? findBaseArrowSig(f.name, paramBinds.length) : undefined;
        const callableInfo = preM
          ? { paramTys: preM.paramTys, baseParamEntries: preM.baseParamEntries, destructOps: preM.destructOps }
          : buildCallableParams(st, paramBinds, nextScope, level, ctx, baseSig?.params, f.body);
        const { paramTys, baseParamEntries, destructOps } = callableInfo;
        let selfEntryName: string | null = null;
        if (A.isSBind(selfBind)) {
          selfEntryName = A.isSUnderscore(selfBind.id) ? null : selfBind.id.toname();
        } else {
          const frameNames = new Map<string, boolean>();
          planDestructuringFromSlot(
            selfBind,
            (added) => added + paramBinds.length,
            selfTy,
            destructOps,
            frameNames
          );
        }
        const selfEntry: LocalEntry = {
          name: selfEntryName,
          scheme: { binders: [], bodyTy: selfTy },
          shadowedInFrame: baseParamEntries.some((e) => e.name !== null && e.name === selfEntryName),
        };
        const baseCtx = [...baseParamEntries, selfEntry, ...ctx];
        const declaredRet = preM
          ? preM.retTy
          : A.isABlank(f.ann)
            ? freshUVar(st, level)
            : resolveAnn(st, f.ann, nextScope, level, baseCtx, false, true);
        const { iexpr: bodyIr, ty: bodyTy } = applyDestructOps(baseCtx, destructOps, (innerCtx) =>
          inferExpr(st, f.body, innerCtx, nextScope, level, declaredRet)
        );
        constrainSub(st, bodyTy, declaredRet, bodyReturnLoc(f.body));
        const binders = finalizeBindersAvoids(st, rawBinders);
        const { methIr, methTy } = buildMethodExprAndTy(
          binders,
          selfTy,
          paramTys,
          bodyIr,
          declaredRet,
          f.l,
          selfBind.l
        );
        updateExprs.push({ name: f.name, expr: methIr });
        updateTys.set(f.name, methTy);
        if (muExtObjTy !== undefined && binders.length > 0) {
          const idx = muExtObjTy.fields.findIndex((mf) => mf.name === f.name);
          if (idx >= 0) muExtObjTy.fields[idx] = { name: f.name, ty: methTy };
        }
      }
    }

    const mergedFields: IRecordField[] = dBase.fields.map((bf) =>
      updateTys.has(bf.name) ? { name: bf.name, ty: updateTys.get(bf.name)! } : bf
    );
    for (const [uName, uTy] of updateTys) {
      if (!mergedFields.some((mf) => mf.name === uName)) {
        mergedFields.push({ name: uName, ty: uTy });
      }
    }
    const resTy = ityRecord(mergedFields);

    return {
      iexpr: {
        tag: 'irec_extend',
        base: unwBaseIr,
        baseTy: dBase,
        updates: updateExprs,
        resTy,
        loc: expr.l,
      },
      ty: resTy,
    };
  }
  if (A.isSObj(expr)) {
    const seenNames = new Set<string>();
    const methodNames = new Set<string>();
    for (const f of expr.fields) {
      if (f.name === '_equals') {
        throw new StaticTypeError(
          "Custom '_equals' is only supported on 'data' declarations, not on records/objects",
          f.l
        );
      }
      if (seenNames.has(f.name)) {
        throw new StaticCompileError('duplicate-field', `Duplicate field '${f.name}' in object literal`, f.l);
      }
      seenNames.add(f.name);
      if (A.isSMethodField(f)) {
        if (f.args.length < 1) {
          throw new StaticCompileError('well-formed', `Method '${f.name}' must declare at least a 'self' parameter`, f.l);
        }
        methodNames.add(f.name);
      }
    }

    const isTopExpected = expectedTy !== undefined && deref(expectedTy).tag === 'top';
    let expRecFields: readonly IRecordField[] | undefined = undefined;
    if (expectedTy !== undefined) {
      const dExp = unfoldRefineAll(expectedTy);
      if (dExp.tag === 'record') {
        expRecFields = dExp.fields;
      } else if (dExp.tag === 'open_rec') {
        const nsExp = normalizeISchema(dExp.schema);
        const extracted: IRecordField[] = [];
        for (const e of nsExp.entries) {
          const dk = derefKey(e.key);
          if (dk.tag === 'klit') extracted.push({ name: dk.name, ty: e.ty });
        }
        expRecFields = extracted;
      }
    }

    const dataFieldMap = new Map<string, { ir: IExpr; ty: ITy }>();
    const dataFieldTys: IRecordField[] = [];
    for (const f of expr.fields) {
      if (A.isSDataField(f)) {
        const expF = expRecFields?.find((x) => x.name === f.name)?.ty ?? (isTopExpected ? ityTop : undefined);
        const { iexpr: fIr, ty: fTy } = inferExpr(st, f.value, ctx, scope, level, expF);
        dataFieldMap.set(f.name, { ir: fIr, ty: fTy });
        dataFieldTys.push({ name: f.name, ty: fTy });
      } else if (A.isSMutableField(f)) {
        const expFTy = expRecFields?.find((x) => x.name === f.name)?.ty;
        const dExpF = expFTy !== undefined ? deref(expFTy) : undefined;
        const elemTy = !A.isABlank(f.ann)
          ? resolveAnn(st, f.ann, scope, level, ctx, false, true)
          : dExpF !== undefined && dExpF.tag === 'ref'
            ? dExpF.ty
            : freshUVar(st, level);
        const { iexpr: vIr, ty: vTy } = inferExpr(st, 
          f.value,
          ctx,
          scope,
          level,
          hasActiveUVar(elemTy) ? undefined : elemTy
        );
        constrainSub(st, vTy, elemTy, f.value.l);
        const refTy = ityRef(elemTy);
        dataFieldMap.set(f.name, {
          ir: { tag: 'ialloc_ref', elemTy, init: vIr, loc: f.l },
          ty: refTy,
        });
        dataFieldTys.push({ name: f.name, ty: refTy });
      }
    }

    const methsNeedingMu = new Set<string>();
    const objMethUsages = new Map<
      string,
      { callsSelfMethod: boolean; escapesSelf: boolean; extendsSelf: boolean; usedFields: Set<string> }
    >();
    for (const f of expr.fields) {
      if (A.isSMethodField(f)) {
        const sb = f.args[0];
        if (A.isSBind(sb) && A.isABlank(sb.ann)) {
          if (A.isSUnderscore(sb.id)) {
            objMethUsages.set(f.name, {
              callsSelfMethod: false,
              escapesSelf: false,
              extendsSelf: false,
              usedFields: new Set(),
            });
          } else {
            const selfNm = sb.id.toname();
            const usage = {
              callsSelfMethod: false,
              escapesSelf: false,
              extendsSelf: false,
              usedFields: new Set<string>(),
            };
            const initSh = new Set<string>();
            for (let k = 1; k < f.args.length; k++) bindNamesInPat(f.args[k], initSh);
            analyzeSelfUsageInExpr(selfNm, methodNames, f.body, initSh, usage);
            objMethUsages.set(f.name, usage);
            if (usage.callsSelfMethod || usage.escapesSelf || usage.extendsSelf) {
              methsNeedingMu.add(f.name);
            }
          }
        }
      }
    }
    const needsMu = methsNeedingMu.size > 0;
    const dataOnlySelfTy = ityOpenRec({
      entries: dataFieldTys.map((df) => ({ key: iklit(df.name), ty: df.ty })),
      tail: { tag: 'closed' },
      ordered: false,
    });
    const pickObjFlatSelfTy = (mName: string): ITy => {
      const u = objMethUsages.get(mName);
      if (
        u !== undefined &&
        !u.callsSelfMethod &&
        !u.escapesSelf &&
        !u.extendsSelf &&
        Array.from(u.usedFields).every((uf) => dataFieldMap.has(uf))
      ) {
        return ityOpenRec({
          entries: dataFieldTys
            .filter((df) => u.usedFields.has(df.name))
            .map((df) => ({ key: iklit(df.name), ty: df.ty })),
          tail: { tag: 'closed' },
          ordered: false,
        });
      }
      return dataOnlySelfTy;
    };

    if (!needsMu) {
      const recFieldExprs: IRecordFieldExpr[] = [];
      const recFieldTys: IRecordField[] = [];
      for (const f of expr.fields) {
        if (A.isSDataField(f) || A.isSMutableField(f)) {
          const df = dataFieldMap.get(f.name)!;
          recFieldExprs.push({ name: f.name, expr: df.ir });
          recFieldTys.push({ name: f.name, ty: df.ty });
        } else if (A.isSMethodField(f)) {
          const pKinds = inferTypeParamKinds(f.params, [f.ann], f.args, f.body);
          const { nextScope, binders: rawBinders } = withPolyTypeParams(st, f.params, scope, pKinds);
          const selfBind = f.args[0];
          const paramBinds = f.args.slice(1);
          const selfTy =
            A.isSBind(selfBind) && A.isABlank(selfBind.ann)
              ? pickObjFlatSelfTy(f.name)
              : resolvePatternType(st, selfBind, nextScope, level, ctx);
          const expF = expRecFields?.find((x) => x.name === f.name)?.ty;
          const dExpF = expF !== undefined ? deref(expF) : undefined;
          const expParams =
            rawBinders.length === 0 && dExpF && dExpF.tag === 'arrow' && dExpF.params.length === paramBinds.length
              ? dExpF.params
              : undefined;
          const { paramTys, baseParamEntries, destructOps } = buildCallableParams(
            st,
            paramBinds,
            nextScope,
            level,
            ctx,
            expParams,
            f.body
          );
          let selfEntryName: string | null = null;
          if (A.isSBind(selfBind)) {
            selfEntryName = A.isSUnderscore(selfBind.id) ? null : selfBind.id.toname();
          } else {
            const frameNames = new Map<string, boolean>();
            planDestructuringFromSlot(
              selfBind,
              (added) => added + paramBinds.length,
              selfTy,
              destructOps,
              frameNames
            );
          }
          const selfEntry: LocalEntry = {
            name: selfEntryName,
            scheme: { binders: [], bodyTy: selfTy },
            shadowedInFrame: baseParamEntries.some((e) => e.name !== null && e.name === selfEntryName),
          };
          const baseCtx = [...baseParamEntries, selfEntry, ...ctx];
          const declaredRet = A.isABlank(f.ann)
            ? freshUVar(st, level)
            : resolveAnn(st, f.ann, nextScope, level, baseCtx, false, true);
          const { iexpr: bodyIr, ty: bodyTy } = applyDestructOps(baseCtx, destructOps, (innerCtx) =>
            inferExpr(st, f.body, innerCtx, nextScope, level, declaredRet)
          );
          constrainSub(st, bodyTy, declaredRet, f.l);
          const binders = finalizeBindersAvoids(st, rawBinders);
          const { methIr, methTy } = buildMethodExprAndTy(
            binders,
            selfTy,
            paramTys,
            bodyIr,
            declaredRet,
            f.l,
            selfBind.l
          );
          recFieldExprs.push({ name: f.name, expr: methIr });
          recFieldTys.push({ name: f.name, ty: methTy });
        }
      }
      return {
        iexpr: { tag: 'irecord', fields: recFieldExprs, fieldTys: recFieldTys, loc: expr.l },
        ty: ityRecord(recFieldTys),
      };
    }

    const muParamId = -(freshSkolemId(st) + 1);
    const muObjTy: IMuObjNode = { tag: 'imu_obj', paramId: muParamId, fields: [] };
    const preMethods = new Map<
      string,
      {
        nextScope: ScopeEnv;
        rawBinders: IPolyBinder[];
        selfBind: A.Bind;
        selfTy: ITy;
        paramTys: ITy[];
        baseParamEntries: LocalEntry[];
        destructOps: DestructOp[];
        retTy: ITy;
      }
    >();
    const recFieldTys: IRecordField[] = [];
    for (const f of expr.fields) {
      if (A.isSDataField(f) || A.isSMutableField(f)) {
        recFieldTys.push({ name: f.name, ty: dataFieldMap.get(f.name)!.ty });
      } else if (A.isSMethodField(f)) {
        const pKinds = inferTypeParamKinds(f.params, [f.ann], f.args, f.body);
        const { nextScope, binders: rawBinders } = withPolyTypeParams(st, f.params, scope, pKinds);
        const selfBind = f.args[0];
        const paramBinds = f.args.slice(1);
        const selfTy =
          A.isSBind(selfBind) && A.isABlank(selfBind.ann)
            ? (methsNeedingMu.has(f.name) ? muObjTy : pickObjFlatSelfTy(f.name))
            : resolvePatternType(st, selfBind, nextScope, level, ctx);
        const expF = expRecFields?.find((x) => x.name === f.name)?.ty;
        const dExpF = expF !== undefined ? deref(expF) : undefined;
        const expParams =
          rawBinders.length === 0 && dExpF && dExpF.tag === 'arrow' && dExpF.params.length === paramBinds.length
            ? dExpF.params
            : undefined;
        const { paramTys, baseParamEntries, destructOps } = buildCallableParams(
          st,
          paramBinds,
          nextScope,
          level,
          ctx,
          expParams,
          f.body
        );
        const retTy = A.isABlank(f.ann)
          ? freshUVar(st, level)
          : resolveAnn(st, f.ann, nextScope, level, [...baseParamEntries, ...ctx], false, true);
        preMethods.set(f.name, {
          nextScope,
          rawBinders,
          selfBind,
          selfTy,
          paramTys,
          baseParamEntries,
          destructOps,
          retTy,
        });
        const methTy = ityMeth(selfTy, wrapPolyBindersITy(rawBinders, ityArrow(paramTys, retTy)));
        recFieldTys.push({ name: f.name, ty: methTy });
      }
    }
    muObjTy.fields = recFieldTys;

    const recFieldExprs: IRecordFieldExpr[] = [];
    for (const f of expr.fields) {
      if (A.isSDataField(f) || A.isSMutableField(f)) {
        recFieldExprs.push({ name: f.name, expr: dataFieldMap.get(f.name)!.ir });
      } else if (A.isSMethodField(f)) {
        const pm = preMethods.get(f.name)!;
        let selfEntryName: string | null = null;
        if (A.isSBind(pm.selfBind)) {
          selfEntryName = A.isSUnderscore(pm.selfBind.id) ? null : pm.selfBind.id.toname();
        } else {
          const frameNames = new Map<string, boolean>();
          planDestructuringFromSlot(
            pm.selfBind,
            (added) => added + pm.paramTys.length,
            pm.selfTy,
            pm.destructOps,
            frameNames
          );
        }
        const selfEntry: LocalEntry = {
          name: selfEntryName,
          scheme: { binders: [], bodyTy: pm.selfTy },
          shadowedInFrame: pm.baseParamEntries.some((e) => e.name !== null && e.name === selfEntryName),
        };
        const baseCtx = [...pm.baseParamEntries, selfEntry, ...ctx];
        const { iexpr: bodyIr, ty: bodyTy } = applyDestructOps(baseCtx, pm.destructOps, (innerCtx) =>
          inferExpr(st, f.body, innerCtx, pm.nextScope, level, pm.retTy)
        );
        constrainSub(st, bodyTy, pm.retTy, f.l);
        const binders = finalizeBindersAvoids(st, pm.rawBinders);
        const { methIr, methTy: finalMethTy } = buildMethodExprAndTy(
          binders,
          pm.selfTy,
          pm.paramTys,
          bodyIr,
          pm.retTy,
          f.l,
          pm.selfBind.l,
          pm.baseParamEntries.map((pe) => ({ name: pe.name, symId: pe.symId }))
        );
        if (binders.length > 0) {
          const rfIdx = recFieldTys.findIndex((rf) => rf.name === f.name);
          if (rfIdx >= 0) recFieldTys[rfIdx] = { name: f.name, ty: finalMethTy };
        }
        recFieldExprs.push({ name: f.name, expr: methIr });
      }
    }

    const rawRecIr: IExpr = { tag: 'irecord', fields: recFieldExprs, fieldTys: recFieldTys, loc: expr.l };
    return {
      iexpr: rawRecIr,
      ty: ityRecord(recFieldTys, muObjTy),
    };
  }
  if (A.isSTable(expr)) {
    const seenHeaders = new Set<string>();
    const cols: string[] = [];
    const headerDeclaredTys: (ITy | undefined)[] = [];
    for (const h of expr.headers) {
      if (seenHeaders.has(h.name)) {
        throw new StaticCompileError('duplicate-column', `Duplicate column '${h.name}' in table header`, h.l);
      }
      seenHeaders.add(h.name);
      cols.push(h.name);
      headerDeclaredTys.push(
        A.isABlank(h.ann) ? undefined : resolveAnn(st, h.ann, scope, level, ctx, false, true)
      );
    }

    const colIrsGrid: IExpr[][] = [];
    const colInferredTys: (ITy | undefined)[] = headerDeclaredTys.slice();

    for (const rowAst of expr.rows) {
      if (rowAst.elems.length !== cols.length) {
        throw new StaticTypeError(
          `Table row has ${rowAst.elems.length} cell(s), expected ${cols.length}`,
          rowAst.l,
          'table-row-width-mismatch'
        );
      }
      const rIrs: IExpr[] = [];
      for (let c = 0; c < cols.length; c++) {
        const declTy = headerDeclaredTys[c];
        const { iexpr: cIr, ty: cTy } = inferExpr(st, rowAst.elems[c], ctx, scope, level, declTy);
        if (declTy !== undefined) {
          constrainSub(st, cTy, declTy, rowAst.elems[c].l);
        } else {
          colInferredTys[c] =
            colInferredTys[c] === undefined
              ? cTy
              : joinInferTypes(st, colInferredTys[c]!, cTy, rowAst.elems[c].l);
        }
        rIrs.push(cIr);
      }
      colIrsGrid.push(rIrs);
    }

    const finalColTys: ITy[] = cols.map((_, c) => colInferredTys[c] ?? ityBot);
    const coercedRows: IExpr[][] = colIrsGrid.map((rIrs) =>
      rIrs.map((cIr, c) => ({ tag: 'iascribe', expr: cIr, targetTy: finalColTys[c], loc: expr.l }))
    );
    const tblTy = ityTable({
      entries: cols.map((c, i) => ({ key: iklit(c), ty: finalColTys[i] })),
      tail: { tag: 'closed' },
      ordered: true,
    });
    return {
      iexpr: { tag: 'itable_lit', cols, colTys: finalColTys, rows: coercedRows, loc: expr.l },
      ty: tblTy,
    };
  }
  if (A.isSTableSelect(expr)) {
    if (expr.columns.length === 0) {
      throw new StaticTypeError('select requires at least one column', expr.l, 'empty-select');
    }
    const { iexpr: tblIr, ty: rawTblTy } = inferExpr(st, expr.table, ctx, scope, level);
    let dTbl = unfoldRefineAll(rawTblTy);
    if (dTbl.tag === 'uvar' && dTbl.generalizedParamId === undefined) {
      const rTail = freshRUVar(st, dTbl.level);
      unify(st, dTbl, ityTable({ entries: [], tail: rTail, ordered: false }), expr.table.l);
      dTbl = deref(dTbl);
    }
    if (dTbl.tag !== 'table') {
      throw new StaticTypeError('select ... from requires a Table value', expr.table.l);
    }
    const seenSel = new Set<string>();
    const selEntries: ISchemaEntry[] = [];
    const colIrs: IExpr[] = [];
    const colTys: ITy[] = [];
    let anySlushFallback = false;
    for (const cNameObj of expr.columns) {
      const cName = cNameObj.toname();
      const cLoc = (cNameObj as any).l ?? expr.l;
      if (seenSel.has(cName)) {
        throw new StaticCompileError('duplicate-column', `Duplicate column '${cName}' in select`, cLoc);
      }
      seenSel.add(cName);
      const spec = inferTableColLookupSpec(st, 
        cLoc,
        dTbl.schema,
        new A.SStr(cLoc, cName),
        ctx,
        scope,
        level,
        'select'
      );
      if (spec.isSlushFallback) anySlushFallback = true;
      selEntries.push({ key: iklit(cName), ty: spec.cellTy });
      colIrs.push({ tag: 'ilit', lit: { tag: 'str', val: cName }, ty: tySingStr(colKeyLit(cName)), loc: cLoc });
      colTys.push(itySingStr(iklit(cName)));
    }
    if (anySlushFallback) {
      const joinTy = schemaJoinAllCols(st, normalizeISchema(dTbl.schema), expr.l);
      const slushTblTy = ityTable({ entries: [], tail: { tag: 'slush', ty: joinTy }, ordered: false });
      return {
        iexpr: {
          tag: 'itable_select',
          tbl: tblIr,
          tblTy: slushTblTy,
          cols: colIrs,
          colTys: colIrs.map(() => ityStr),
          resTy: slushTblTy,
          loc: expr.l,
        },
        ty: slushTblTy,
      };
    }
    const resTy = ityTable({ entries: selEntries, tail: { tag: 'closed' }, ordered: true });
    return {
      iexpr: { tag: 'itable_select', tbl: tblIr, tblTy: dTbl, cols: colIrs, colTys, resTy, loc: expr.l },
      ty: resTy,
    };
  }
  if (A.isSTableFilter(expr)) {
    const { iexpr: tblIr, ty: rawTblTy } = inferExpr(st, expr.columnBinds.table, ctx, scope, level);
    let dTbl = unfoldRefineAll(rawTblTy);
    if (dTbl.tag === 'uvar' && dTbl.generalizedParamId === undefined) {
      const rTail = freshRUVar(st, dTbl.level);
      unify(st, dTbl, ityTable({ entries: [], tail: rTail, ordered: false }), expr.columnBinds.table.l);
      dTbl = deref(dTbl);
    }
    if (dTbl.tag !== 'table') {
      throw new StaticTypeError('sieve requires a Table value', expr.columnBinds.table.l);
    }
    const { lamIr, rowTy } = buildUsingRowLambda(st, 
      expr.l,
      dTbl.schema,
      expr.columnBinds.binds,
      expr.predicate,
      ctx,
      scope,
      level,
      ityBool
    );
    return {
      iexpr: {
        tag: 'itable_helper',
        op: { kind: 'tbl-filter', tbl: tblIr, tblTy: dTbl, rowTy, pred: lamIr },
        resTy: dTbl,
        loc: expr.l,
      },
      ty: dTbl,
    };
  }
  if (A.isSTableOrder(expr)) {
    const { iexpr: tblIr, ty: rawTblTy } = inferExpr(st, expr.table, ctx, scope, level);
    let dTbl = unfoldRefineAll(rawTblTy);
    if (dTbl.tag === 'uvar' && dTbl.generalizedParamId === undefined) {
      const rTail = freshRUVar(st, dTbl.level);
      unify(st, dTbl, ityTable({ entries: [], tail: rTail, ordered: false }), expr.table.l);
      dTbl = deref(dTbl);
    }
    if (dTbl.tag !== 'table') {
      throw new StaticTypeError('order requires a Table value', expr.table.l);
    }
    const listAdtId = ensureListAdtId(st, expr.l);
    const specs = expr.ordering.map((ord) => {
      const cName = ord.column.toname();
      const sp = inferTableColLookupSpec(st, 
        ord.l,
        (dTbl as Extract<ITy, { tag: 'table' }>).schema,
        new A.SStr(ord.l, cName),
        ctx,
        scope,
        level,
        'order',
        true
      );
      const isAsc = ord.direction.$name === 'ASCENDING';
      return {
        colIr: sp.colIr,
        colTy: sp.colTy,
        cellTy: sp.cellTy,
        isSlush: sp.isSlushFallback,
        ascIr: { tag: 'ilit', lit: { tag: 'bool', val: isAsc }, ty: tyBool, loc: ord.l } as IExpr,
      };
    });
    const cmpLam = buildOrderSortComparatorLam(st, expr.l, 0, dTbl, specs, ctx, scope, level);
    return {
      iexpr: {
        tag: 'ilet',
        ty: dTbl,
        val: tblIr,
        body: {
          tag: 'itable_helper',
          op: {
            kind: 'tbl-merge-sort',
            tbl: { tag: 'ibvar', idx: 0, ty: dTbl, loc: expr.l },
            tblTy: dTbl,
            cmp: cmpLam,
            listAdtId,
          },
          resTy: dTbl,
          loc: expr.l,
        },
        loc: expr.l,
      },
      ty: dTbl,
    };
  }
  if (A.isSTableExtract(expr)) {
    const { iexpr: tblIr, ty: rawTblTy } = inferExpr(st, expr.table, ctx, scope, level);
    let dTbl = unfoldRefineAll(rawTblTy);
    if (dTbl.tag === 'uvar' && dTbl.generalizedParamId === undefined) {
      const rTail = freshRUVar(st, dTbl.level);
      unify(st, dTbl, ityTable({ entries: [], tail: rTail, ordered: false }), expr.table.l);
      dTbl = deref(dTbl);
    }
    if (dTbl.tag !== 'table') {
      throw new StaticTypeError('extract requires a Table value', expr.table.l);
    }
    const listAdtId = ensureListAdtId(st, expr.l);
    const colName = expr.column.toname();
    const cLoc = (expr.column as any).l ?? expr.l;
    const spec = inferTableColLookupSpec(st, cLoc, dTbl.schema, new A.SStr(cLoc, colName), ctx, scope, level, 'extract', true);
    const effTblTy = spec.isSlushFallback
      ? ityTable({ entries: [], tail: { tag: 'slush', ty: spec.cellTy }, ordered: false })
      : dTbl;
    const effTblIr: IExpr = spec.isSlushFallback
      ? { tag: 'iascribe', expr: tblIr, targetTy: effTblTy, loc: expr.l }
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
        loc: expr.l,
      },
      ty: resTy,
    };
  }
  if (A.isSTableUpdate(expr)) {
    const { iexpr: tblIr, ty: rawTblTy } = inferExpr(st, expr.columnBinds.table, ctx, scope, level);
    let dTbl = unfoldRefineAll(rawTblTy);
    if (dTbl.tag === 'uvar' && dTbl.generalizedParamId === undefined) {
      const rTail = freshRUVar(st, dTbl.level);
      unify(st, dTbl, ityTable({ entries: [], tail: rTail, ordered: false }), expr.columnBinds.table.l);
      dTbl = deref(dTbl);
    }
    if (dTbl.tag !== 'table') {
      throw new StaticTypeError('transform requires a Table value', expr.columnBinds.table.l);
    }
    const origTblTy = dTbl;
    const seenUpd = new Set<string>();
    const updSpecs: { colName: string; newTy: ITy; lamIr: IExpr; rowTy: ITy; isSlush: boolean; loc: Loc }[] = [];
    for (const u of expr.updates) {
      if (!A.isSDataField(u)) {
        throw new StaticCompileError('well-formed', 'transform only supports column value updates', u.l);
      }
      if (seenUpd.has(u.name)) {
        throw new StaticCompileError('duplicate-column', `Duplicate updated column '${u.name}' in transform`, u.l);
      }
      seenUpd.add(u.name);
      const colCheck = inferTableColLookupSpec(st, u.l, origTblTy.schema, new A.SStr(u.l, u.name), ctx, scope, level, 'transform');
      const { lamIr, rowTy, bodyTy } = buildUsingRowLambda(st, 
        u.l,
        origTblTy.schema,
        expr.columnBinds.binds,
        u.value,
        [{ name: null, scheme: { binders: [], bodyTy: origTblTy }, shadowedInFrame: false }, ...ctx],
        scope,
        level
      );
      updSpecs.push({ colName: u.name, newTy: bodyTy, lamIr, rowTy, isSlush: colCheck.isSlushFallback, loc: u.l });
    }

    const bvarOrigTbl: IExpr = { tag: 'ibvar', idx: 0, ty: origTblTy, loc: expr.l };
    let curIr: IExpr = bvarOrigTbl;
    let curTblTy: Extract<ITy, { tag: 'table' }> = origTblTy;

    for (const us of updSpecs) {
      const nsCur = normalizeISchema(curTblTy.schema);
      if (!us.isSlush) {
        const oneColTy = ityTable({
          entries: [{ key: iklit(us.colName), ty: us.newTy }],
          tail: { tag: 'closed' },
          ordered: true,
        });
        const colSingIr: IExpr = {
          tag: 'ilit',
          lit: { tag: 'str', val: us.colName },
          ty: tySingStr(colKeyLit(us.colName)),
          loc: us.loc,
        };
        const valsIr: IExpr = {
          tag: 'itable_helper',
          op: {
            kind: 'build-col-vals',
            tbl: bvarOrigTbl,
            tblTy: origTblTy,
            rowTy: us.rowTy,
            col: colSingIr,
            colArgTy: itySingStr(iklit(us.colName)),
            valTy: us.newTy,
            oneColTblTy: oneColTy,
            fn: us.lamIr,
          },
          resTy: oneColTy,
          loc: us.loc,
        };
        const nextTblTy: Extract<ITy, { tag: 'table' }> = {
          tag: 'table',
          schema: {
            entries: nsCur.entries.map((e) =>
              iColKeySame(e.key, iklit(us.colName)) ? { key: e.key, ty: us.newTy } : e
            ),
            tail: nsCur.tail,
            ordered: nsCur.ordered,
          },
        };
        curIr = {
          tag: 'itable_replace_col',
          tbl: curIr,
          tblTy: curTblTy,
          col: colSingIr,
          colTy: itySingStr(iklit(us.colName)),
          valsTbl: valsIr,
          valsTblTy: oneColTy,
          resTy: nextTblTy,
          loc: us.loc,
        };
        curTblTy = nextTblTy;
      } else {
        const joinTy = joinInferTypes(st, schemaJoinAllCols(st, nsCur, us.loc), us.newTy, us.loc);
        const slushTblTy: Extract<ITy, { tag: 'table' }> = {
          tag: 'table',
          schema: { entries: [], tail: { tag: 'slush', ty: joinTy }, ordered: false },
        };
        const colStrIr: IExpr = {
          tag: 'iascribe',
          expr: { tag: 'ilit', lit: { tag: 'str', val: us.colName }, ty: tySingStr(colKeyLit(us.colName)), loc: us.loc },
          targetTy: ityStr,
          loc: us.loc,
        };
        const valsIr: IExpr = {
          tag: 'itable_helper',
          op: {
            kind: 'build-col-vals',
            tbl: bvarOrigTbl,
            tblTy: origTblTy,
            rowTy: us.rowTy,
            col: colStrIr,
            colArgTy: ityStr,
            valTy: joinTy,
            oneColTblTy: slushTblTy,
            fn: { tag: 'iascribe', expr: us.lamIr, targetTy: ityArrow([us.rowTy], joinTy), loc: us.loc },
          },
          resTy: slushTblTy,
          loc: us.loc,
        };
        curIr = {
          tag: 'itable_replace_col',
          tbl: curIr,
          tblTy: curTblTy,
          col: colStrIr,
          colTy: ityStr,
          valsTbl: valsIr,
          valsTblTy: slushTblTy,
          resTy: slushTblTy,
          slushJoinTy: joinTy,
          loc: us.loc,
        };
        curTblTy = slushTblTy;
      }
    }

    return {
      iexpr: { tag: 'ilet', ty: origTblTy, val: tblIr, body: curIr, loc: expr.l },
      ty: curTblTy,
    };
  }
  if (A.isSTableExtend(expr)) {
    const { iexpr: tblIr, ty: rawTblTy } = inferExpr(st, expr.columnBinds.table, ctx, scope, level);
    let dTbl = unfoldRefineAll(rawTblTy);
    if (dTbl.tag === 'uvar' && dTbl.generalizedParamId === undefined) {
      const rTail = freshRUVar(st, dTbl.level);
      unify(st, dTbl, ityTable({ entries: [], tail: rTail, ordered: false }), expr.columnBinds.table.l);
      dTbl = deref(dTbl);
    }
    if (dTbl.tag !== 'table') {
      throw new StaticTypeError('extend requires a Table value', expr.columnBinds.table.l);
    }
    const origTblTy = dTbl;
    const ctxWithTbl: LocalEntry[] = [
      { name: null, scheme: { binders: [], bodyTy: origTblTy }, shadowedInFrame: false },
      ...ctx,
    ];
    const bvarOrigTbl: IExpr = { tag: 'ibvar', idx: 0, ty: origTblTy, loc: expr.l };
    let curIr: IExpr = bvarOrigTbl;
    let curTblTy: Extract<ITy, { tag: 'table' }> = origTblTy;

    for (const ex of expr.extensions) {
      const nsCur = normalizeISchema(curTblTy.schema);
      const colSingIr: IExpr = {
        tag: 'ilit',
        lit: { tag: 'str', val: ex.name },
        ty: tySingStr(colKeyLit(ex.name)),
        loc: ex.l,
      };
      const colSingTy = itySingStr(iklit(ex.name));

      if (A.isSTableExtendField(ex)) {
        const declColTy = A.isABlank(ex.ann) ? undefined : resolveAnn(st, ex.ann, scope, level, ctx, false, true);
        const { lamIr, rowTy, bodyTy } = buildUsingRowLambda(st, 
          ex.l,
          origTblTy.schema,
          expr.columnBinds.binds,
          ex.value,
          ctxWithTbl,
          scope,
          level,
          declColTy
        );
        if (nsCur.tail.tag !== 'slush') {
          requireKeyApartFromSchema(st, iklit(ex.name), nsCur, ex.l);
          const oneColTy = ityTable({
            entries: [{ key: iklit(ex.name), ty: bodyTy }],
            tail: { tag: 'closed' },
            ordered: true,
          });
          const valsIr: IExpr = {
            tag: 'itable_helper',
            op: {
              kind: 'build-col-vals',
              tbl: bvarOrigTbl,
              tblTy: origTblTy,
              rowTy,
              col: colSingIr,
              colArgTy: colSingTy,
              valTy: bodyTy,
              oneColTblTy: oneColTy,
              fn: lamIr,
            },
            resTy: oneColTy,
            loc: ex.l,
          };
          const nextTblTy: Extract<ITy, { tag: 'table' }> = {
            tag: 'table',
            schema: {
              entries: [...nsCur.entries, { key: iklit(ex.name), ty: bodyTy }],
              tail: nsCur.tail,
              ordered: nsCur.ordered,
            },
          };
          curIr = {
            tag: 'itable_hconcat',
            t1: curIr,
            t1Ty: curTblTy,
            t2: valsIr,
            t2Ty: oneColTy,
            resTy: nextTblTy,
            loc: ex.l,
          };
          curTblTy = nextTblTy;
        } else {
          const joinTy = joinInferTypes(st, schemaJoinAllCols(st, nsCur, ex.l), bodyTy, ex.l);
          const slushTblTy: Extract<ITy, { tag: 'table' }> = {
            tag: 'table',
            schema: { entries: [], tail: { tag: 'slush', ty: joinTy }, ordered: false },
          };
          const colStrIr: IExpr = { tag: 'iascribe', expr: colSingIr, targetTy: ityStr, loc: ex.l };
          const valsIr: IExpr = {
            tag: 'itable_helper',
            op: {
              kind: 'build-col-vals',
              tbl: bvarOrigTbl,
              tblTy: origTblTy,
              rowTy,
              col: colStrIr,
              colArgTy: ityStr,
              valTy: joinTy,
              oneColTblTy: slushTblTy,
              fn: { tag: 'iascribe', expr: lamIr, targetTy: ityArrow([rowTy], joinTy), loc: ex.l },
            },
            resTy: slushTblTy,
            loc: ex.l,
          };
          curIr = {
            tag: 'itable_hconcat',
            t1: curIr,
            t1Ty: curTblTy,
            t2: valsIr,
            t2Ty: slushTblTy,
            resTy: slushTblTy,
            slushJoinTy: joinTy,
            loc: ex.l,
          };
          curTblTy = slushTblTy;
        }
      } else {
        const srcColName = ex.col.toname();
        const srcLoc = (ex.col as any).l ?? ex.l;
        const srcSpec = inferTableColLookupSpec(st, 
          srcLoc,
          origTblTy.schema,
          new A.SStr(srcLoc, srcColName),
          ctxWithTbl,
          scope,
          level,
          'extend reducer'
        );
        const redParts = inferReducerParts(st, ex.l, ex.reducer, srcSpec.cellTy, ctxWithTbl, scope, level);
        let finalOutTy = redParts.outTy;
        if (!A.isABlank(ex.ann)) {
          const declTy = resolveAnn(st, ex.ann, scope, level, ctx, false, true);
          constrainSub(st, redParts.outTy, declTy, ex.l);
          finalOutTy = declTy;
        }
        const effOrigTblTy = srcSpec.isSlushFallback
          ? ityTable({ entries: [], tail: { tag: 'slush', ty: srcSpec.cellTy }, ordered: false })
          : origTblTy;
        const effOrigTblInRed: IExpr = srcSpec.isSlushFallback
          ? { tag: 'iascribe', expr: { tag: 'ibvar', idx: 1, ty: origTblTy, loc: ex.l }, targetTy: effOrigTblTy, loc: ex.l }
          : { tag: 'ibvar', idx: 1, ty: origTblTy, loc: ex.l };

        if (nsCur.tail.tag !== 'slush') {
          requireKeyApartFromSchema(st, iklit(ex.name), nsCur, ex.l);
          const oneColTy = ityTable({
            entries: [{ key: iklit(ex.name), ty: finalOutTy }],
            tail: { tag: 'closed' },
            ordered: true,
          });
          const valsIr: IExpr = {
            tag: 'ilet',
            ty: redParts.reducerTy,
            val: redParts.reducerIr,
            body: {
              tag: 'itable_helper',
              op: {
                kind: 'reducer-vals',
                tbl: effOrigTblInRed,
                tblTy: effOrigTblTy,
                srcCol: shiftIExprBvars(st, srcSpec.colIr, 1, 0),
                srcColArgTy: srcSpec.colTy,
                outCol: colSingIr,
                outColArgTy: colSingTy,
                inTy: srcSpec.cellTy,
                accTy: redParts.accTy,
                outTy: finalOutTy,
                oneColTblTy: oneColTy,
                oneFn: redParts.oneProj(0),
                redFn: redParts.redProj(0),
              },
              resTy: oneColTy,
              loc: ex.l,
            },
            loc: ex.l,
          };
          const nextTblTy: Extract<ITy, { tag: 'table' }> = {
            tag: 'table',
            schema: {
              entries: [...nsCur.entries, { key: iklit(ex.name), ty: finalOutTy }],
              tail: nsCur.tail,
              ordered: nsCur.ordered,
            },
          };
          curIr = {
            tag: 'itable_hconcat',
            t1: curIr,
            t1Ty: curTblTy,
            t2: valsIr,
            t2Ty: oneColTy,
            resTy: nextTblTy,
            loc: ex.l,
          };
          curTblTy = nextTblTy;
        } else {
          const joinTy = joinInferTypes(st, schemaJoinAllCols(st, nsCur, ex.l), finalOutTy, ex.l);
          const slushTblTy: Extract<ITy, { tag: 'table' }> = {
            tag: 'table',
            schema: { entries: [], tail: { tag: 'slush', ty: joinTy }, ordered: false },
          };
          const colStrIr: IExpr = { tag: 'iascribe', expr: colSingIr, targetTy: ityStr, loc: ex.l };
          const valsIr: IExpr = {
            tag: 'ilet',
            ty: redParts.reducerTy,
            val: redParts.reducerIr,
            body: {
              tag: 'itable_helper',
              op: {
                kind: 'reducer-vals',
                tbl: effOrigTblInRed,
                tblTy: effOrigTblTy,
                srcCol: shiftIExprBvars(st, srcSpec.colIr, 1, 0),
                srcColArgTy: srcSpec.colTy,
                outCol: colStrIr,
                outColArgTy: ityStr,
                inTy: srcSpec.cellTy,
                accTy: redParts.accTy,
                outTy: joinTy,
                oneColTblTy: slushTblTy,
                oneFn: redParts.oneProj(0),
                redFn: redParts.redProj(0),
              },
              resTy: slushTblTy,
              loc: ex.l,
            },
            loc: ex.l,
          };
          curIr = {
            tag: 'itable_hconcat',
            t1: curIr,
            t1Ty: curTblTy,
            t2: valsIr,
            t2Ty: slushTblTy,
            resTy: slushTblTy,
            slushJoinTy: joinTy,
            loc: ex.l,
          };
          curTblTy = slushTblTy;
        }
      }
    }

    return {
      iexpr: { tag: 'ilet', ty: origTblTy, val: tblIr, body: curIr, loc: expr.l },
      ty: curTblTy,
    };
  }
  if (A.isSLoadTable(expr)) {
    if (expr.headers.length === 0) {
      throw new StaticCompileError('empty-load-table', 'load-table requires at least one column header', expr.l);
    }
    const seenHeaders = new Set<string>();
    for (const h of expr.headers) {
      if (seenHeaders.has(h.name)) {
        throw new StaticCompileError('duplicate-column', `Duplicate column '${h.name}' in load-table`, h.l);
      }
      seenHeaders.add(h.name);
    }

    let srcAst: A.Expr | undefined = undefined;
    let srcCount = 0;
    const sanitizeMap = new Map<string, { sanAst: A.Expr; loc: Loc }>();
    for (const sp of expr.spec) {
      if (A.isSTableSrc(sp)) {
        srcCount++;
        srcAst = sp.src;
      } else if (A.isSSanitize(sp)) {
        const cnm = sp.name.toname();
        if (!seenHeaders.has(cnm)) {
          throw new StaticTypeError(`sanitize column '${cnm}' is not in load-table headers`, sp.l, 'missing-column');
        }
        if (sanitizeMap.has(cnm)) {
          throw new StaticCompileError('duplicate-sanitize', `Duplicate sanitize clause for column '${cnm}'`, sp.l);
        }
        sanitizeMap.set(cnm, { sanAst: sp.sanitizer, loc: sp.l });
      }
    }
    if (srcCount !== 1 || srcAst === undefined) {
      throw new StaticCompileError('bad-load-table-src', 'load-table requires exactly one source: specification', expr.l);
    }

    const dsMod = compileTroveModule(st, 'data-source', expr.l);
    const listsMod = compileTroveModule(st, 'lists', expr.l);
    const optMod = compileTroveModule(st, 'option', expr.l);
    const listAdtId = listsMod.adts.get('List')!;
    const cellAdtId = dsMod.adts.get('CellContent')!;
    const loaderOptAdtId = dsMod.adts.get('DataSourceLoaderOption')!;
    const optAdtId = optMod.adts.get('Option')!;
    const cellAnyTy = makeAdtITy(st, cellAdtId, [ityTop]);
    const strListTy = makeAdtITy(st, listAdtId, [ityStr]);
    const loaderOptAnyTy = makeAdtITy(st, loaderOptAdtId, [ityTop, ityTop]);
    const loaderOptListTy = makeAdtITy(st, loaderOptAdtId === undefined ? listAdtId : listAdtId, [loaderOptAnyTy]);

    const { iexpr: rawSrcIr, ty: rawSrcTy } = inferExpr(st, srcAst, ctx, scope, level);
    const { ir: srcIr, ty: srcTy } = unwrapMuExpr(rawSrcIr, rawSrcTy, srcAst.l);
    const dSrc = deref(srcTy);

    if (dSrc.tag === 'table') {
      if (sanitizeMap.size === 0) {
        const selCols = expr.headers.map((h) => ({
          name: h.name,
          annTy: A.isABlank(h.ann) ? undefined : resolveAnn(st, h.ann, scope, level, ctx, false, true),
          loc: h.l,
        }));
        const specs = selCols.map((sc) =>
          inferTableColLookupSpec(st, sc.loc, dSrc.schema, new A.SStr(sc.loc, sc.name), ctx, scope, level, 'load-table')
        );
        if (specs.every((sp) => !sp.isSlushFallback)) {
          const selEntries: ISchemaEntry[] = [];
          const colIrs: IExpr[] = [];
          const colTys: ITy[] = [];
          for (let i = 0; i < selCols.length; i++) {
            const sc = selCols[i];
            let cTy = specs[i].cellTy;
            if (sc.annTy !== undefined) {
              constrainSub(st, cTy, sc.annTy, sc.loc);
              cTy = sc.annTy;
            }
            selEntries.push({ key: iklit(sc.name), ty: cTy });
            colIrs.push({ tag: 'ilit', lit: { tag: 'str', val: sc.name }, ty: tySingStr(colKeyLit(sc.name)), loc: sc.loc });
            colTys.push(itySingStr(iklit(sc.name)));
          }
          const resTy = ityTable({ entries: selEntries, tail: { tag: 'closed' }, ordered: true });
          return {
            iexpr: { tag: 'itable_select', tbl: srcIr, tblTy: dSrc, cols: colIrs, colTys, resTy, loc: expr.l },
            ty: resTy,
          };
        }
        for (let i = 0; i < selCols.length; i++) {
          if (selCols[i].annTy !== undefined) {
            constrainSub(st, specs[i].cellTy, selCols[i].annTy!, selCols[i].loc);
          }
        }
        const joinTy = schemaJoinAllCols(st, normalizeISchema(dSrc.schema), expr.l);
        const slushTblTy = ityTable({ entries: [], tail: { tag: 'slush', ty: joinTy }, ordered: false });
        const colIrs: IExpr[] = selCols.map((sc) => ({
          tag: 'ilit',
          lit: { tag: 'str', val: sc.name },
          ty: tySingStr(colKeyLit(sc.name)),
          loc: sc.loc,
        }));
        return {
          iexpr: {
            tag: 'itable_select',
            tbl: srcIr,
            tblTy: slushTblTy,
            cols: colIrs,
            colTys: colIrs.map(() => ityStr),
            resTy: slushTblTy,
            loc: expr.l,
          },
          ty: slushTblTy,
        };
      }
    }

    const titleElemIrs: IExpr[] = expr.headers.map((h) => ({
      tag: 'iascribe',
      expr: { tag: 'ilit', lit: { tag: 'str', val: h.name }, ty: tySingStr(colKeyLit(h.name)), loc: h.l },
      targetTy: ityStr,
      loc: h.l,
    }));
    const titlesListIr = buildStaticListLiteralIr(st, listsMod, ityStr, titleElemIrs, level, expr.l).iexpr;

    const sanColCtorRef = dsMod.values.get('sanitize-col')!;
    const defaultStrSanRef = dsMod.values.get('string-sanitizer')!;
    const idSanRef = dsMod.values.get('id-sanitizer')!;
    const hasInferContentField =
      (dSrc.tag === 'record' && dSrc.fields.some((f) => f.name === 'infer-content')) ||
      (dSrc.tag === 'open_rec' &&
        lookupISchemaEntry(normalizeISchema(dSrc.schema), iklit('infer-content')) !== undefined);
    const inferContentAuto = hasLiteralInferContentTrue(srcAst) || hasInferContentField;

    const colBuildInfos: { colName: string; colTy: ITy; sanIr: IExpr; loc: Loc }[] = [];
    const optItemIrs: IExpr[] = [];

    const resolveAutoSanIr = (targetTy: ITy, loc: Loc): IExpr | undefined => {
      const dt = deref(targetTy);
      if (dt.tag === 'num') {
        const ref = dsMod.values.get(hasInferContentField ? 'num-sanitizer' : 'strict-num-sanitizer') ?? defaultStrSanRef;
        return inferGlobalRefExpr(st, ref, level, loc).iexpr;
      }
      if (dt.tag === 'bool') {
        const ref = dsMod.values.get(hasInferContentField ? 'bool-sanitizer' : 'strict-bool-sanitizer') ?? defaultStrSanRef;
        return inferGlobalRefExpr(st, ref, level, loc).iexpr;
      }
      if (dt.tag === 'str' || dt.tag === 'sing_str') {
        return inferGlobalRefExpr(st, defaultStrSanRef, level, loc).iexpr;
      }
      if (dt.tag === 'data' && dt.adtId === optAdtId && dt.args.length === 1) {
        const innerTy = dt.args[0].ty;
        const innerSan = resolveAutoSanIr(innerTy, loc);
        const optSanRef = dsMod.values.get('option-sanitizer');
        if (innerSan !== undefined && optSanRef !== undefined) {
          const { iexpr: optSanFn } = inferGlobalRefExpr(st, optSanRef, level, loc, [ityTop, innerTy]);
          const innerSanTy = ityArrow([cellAnyTy, ityStr, ityNum], innerTy);
          const optOutTy = ityArrow([cellAnyTy, ityStr, ityNum], makeAdtITy(st, optAdtId, [innerTy]));
          return {
            tag: 'iapp',
            fn: optSanFn,
            fnParamTys: [innerSanTy],
            fnRetTy: optOutTy,
            args: [{ tag: 'iascribe', expr: innerSan, targetTy: innerSanTy, loc }],
            loc,
          };
        }
      }
      return undefined;
    };

    for (const h of expr.headers) {
      const explicitSan = sanitizeMap.get(h.name);
      if (explicitSan !== undefined) {
        const outUV = A.isABlank(h.ann)
          ? freshUVar(st, level)
          : resolveAnn(st, h.ann, scope, level, ctx, false, true);
        const sanExpected = ityArrow([cellAnyTy, ityStr, ityNum], outUV);
        const { iexpr: sanIr, ty: sanTy } = inferExpr(st, explicitSan.sanAst, ctx, scope, level, sanExpected);
        constrainSub(st, sanTy, sanExpected, explicitSan.loc);
        colBuildInfos.push({
          colName: h.name,
          colTy: outUV,
          sanIr: { tag: 'iascribe', expr: sanIr, targetTy: sanExpected, loc: explicitSan.loc },
          loc: explicitSan.loc,
        });

        const { iexpr: sanColFn } = inferGlobalRefExpr(st, sanColCtorRef, level, explicitSan.loc, [ityTop, ityTop]);
        const hStrIr: IExpr = {
          tag: 'iascribe',
          expr: { tag: 'ilit', lit: { tag: 'str', val: h.name }, ty: tySingStr(colKeyLit(h.name)), loc: h.l },
          targetTy: ityStr,
          loc: h.l,
        };
        const sanAsTop: IExpr = {
          tag: 'iascribe',
          expr: sanIr,
          targetTy: ityArrow([cellAnyTy, ityStr, ityNum], ityTop),
          loc: explicitSan.loc,
        };
        const optItemIr: IExpr = {
          tag: 'iapp',
          fn: sanColFn,
          fnParamTys: [ityStr, ityArrow([cellAnyTy, ityStr, ityNum], ityTop)],
          fnRetTy: loaderOptAnyTy,
          args: [hStrIr, sanAsTop],
          loc: explicitSan.loc,
        };
        optItemIrs.push(optItemIr);
      } else if (inferContentAuto && A.isABlank(h.ann)) {
        const idSanArgs = idSanRef.kind === 'def' && idSanRef.scheme.binders.length > 0 ? [ityTop] : undefined;
        const { iexpr: defIdSanIr } = inferGlobalRefExpr(st, idSanRef, level, h.l, idSanArgs);
        colBuildInfos.push({
          colName: h.name,
          colTy: ityTop,
          sanIr: { tag: 'iascribe', expr: defIdSanIr, targetTy: ityArrow([cellAnyTy, ityStr, ityNum], ityTop), loc: h.l },
          loc: h.l,
        });
      } else if (inferContentAuto && !A.isABlank(h.ann)) {
        const declTy = resolveAnn(st, h.ann, scope, level, ctx, false, true);
        const autoSan = resolveAutoSanIr(declTy, h.l);
        let chosenSanIr: IExpr;
        if (autoSan !== undefined) {
          chosenSanIr = autoSan;
        } else {
          const sanArgs = idSanRef.kind === 'def' && idSanRef.scheme.binders.length > 0 ? [declTy] : undefined;
          chosenSanIr = inferGlobalRefExpr(st, idSanRef, level, h.l, sanArgs).iexpr;
        }
        colBuildInfos.push({
          colName: h.name,
          colTy: declTy,
          sanIr: { tag: 'iascribe', expr: chosenSanIr, targetTy: ityArrow([cellAnyTy, ityStr, ityNum], declTy), loc: h.l },
          loc: h.l,
        });
      } else {
        const defSanArgs = defaultStrSanRef.kind === 'def' && defaultStrSanRef.scheme.binders.length > 0 ? [ityTop] : undefined;
        const { iexpr: defSanIr } = inferGlobalRefExpr(st, defaultStrSanRef, level, h.l, defSanArgs);
        let cTy: ITy = ityStr;
        if (!A.isABlank(h.ann)) {
          const declTy = resolveAnn(st, h.ann, scope, level, ctx, false, true);
          constrainSub(st, ityStr, declTy, h.l);
          cTy = declTy;
        }
        colBuildInfos.push({
          colName: h.name,
          colTy: cTy,
          sanIr: { tag: 'iascribe', expr: defSanIr, targetTy: ityArrow([cellAnyTy, ityStr, ityNum], cTy), loc: h.l },
          loc: h.l,
        });
      }
    }

    const optsListIr = buildStaticListLiteralIr(st, listsMod, loaderOptAnyTy, optItemIrs, level, expr.l).iexpr;
    const cellRowListTy = makeAdtITy(st, listAdtId, [cellAnyTy]);
    const contentsTy = makeAdtITy(st, listAdtId, [cellRowListTy]);
    const loadedHeadersElem = ityTuple([ityStr, ityArrow([cellAnyTy, ityStr, ityNum], ityTop)]);
    const loadedTupleTy = ityTuple([
      makeAdtITy(st, listAdtId, [loadedHeadersElem]),
      contentsTy,
      makeAdtITy(st, optAdtId, [strListTy]),
    ]);
    const loadFnExpected = ityArrow([strListTy, loaderOptListTy], loadedTupleTy);
    const loaderExpected = ityOpenRec({
      entries: [{ key: iklit('load'), ty: loadFnExpected }],
      tail: { tag: 'closed' },
      ordered: false,
    });
    constrainSub(st, dSrc, loaderExpected, srcAst.l);

    const coercedLoader: IExpr = { tag: 'iascribe', expr: srcIr, targetTy: loaderExpected, loc: srcAst.l };
    const loadFnProj: IExpr = {
      tag: 'iget_field',
      expr: coercedLoader,
      recTy: loaderExpected,
      field: 'load',
      resTy: loadFnExpected,
      eraseMeth: false,
      loc: expr.l,
    };
    const loadedCallIr: IExpr = {
      tag: 'iapp',
      fn: loadFnProj,
      fnParamTys: [strListTy, loaderOptListTy],
      fnRetTy: loadedTupleTy,
      args: [titlesListIr, optsListIr],
      loc: expr.l,
    };
    const contentsExtractIr: IExpr = {
      tag: 'ituple_get',
      tup: loadedCallIr,
      tupTy: loadedTupleTy,
      idx: 1,
      elemTy: contentsTy,
      loc: expr.l,
    };

    const bvarContents: IExpr = { tag: 'ibvar', idx: 0, ty: contentsTy, loc: expr.l };
    const colItems = colBuildInfos.map((info, k) => {
      const entry: ISchemaEntry = { key: iklit(info.colName), ty: info.colTy };
      const oneColTy = ityTable({
        entries: [entry],
        tail: { tag: 'closed' },
        ordered: true,
      });
      const oneColIr: IExpr = {
        tag: 'itable_helper',
        op: {
          kind: 'load-col-from-contents',
          contents: bvarContents,
          cellTy: cellAnyTy,
          colName: info.colName,
          colIdx: k,
          colTy: info.colTy,
          listAdtId,
          oneColTblTy: oneColTy,
          san: shiftIExprBvars(st, info.sanIr, 1, 0),
        },
        resTy: oneColTy,
        loc: info.loc,
      };
      return { entry, oneColIr, oneColTy, loc: info.loc };
    });
    const mergedCols = buildBalancedClosedTableHConcat(colItems);
    return {
      iexpr: {
        tag: 'ilet',
        ty: contentsTy,
        val: contentsExtractIr,
        body: mergedCols.ir,
        loc: expr.l,
      },
      ty: mergedCols.ty,
    };
  }
  if (A.isSCases(expr) || A.isSCasesElse(expr)) {
    const targetAdtTy = resolveAnn(st, expr.typ, scope, level, ctx, false, true);
    const { iexpr: scrutIr, ty: scrutTy } = inferExpr(st, expr.val, ctx, scope, level, targetAdtTy);
    constrainSub(st, scrutTy, targetAdtTy, expr.val.l);
    const dTarget = unfoldRefineAll(targetAdtTy);
    if (dTarget.tag !== 'data') {
      throw new StaticCompileError('bad-type-annotation', 'cases type annotation must be a data type', A.annLoc(expr.typ));
    }
    const meta = st.adts[dTarget.adtId];
    let baseCasesAnn: A.Ann = expr.typ;
    while (A.isAApp(baseCasesAnn) || isAValApp(baseCasesAnn)) {
      baseCasesAnn = baseCasesAnn.ann;
    }
    const baseCasesTarget = resolveTypeTarget(baseCasesAnn, scope);
    const isRefineCasesAnn =
      baseCasesTarget !== undefined && typeof baseCasesTarget === 'object' && baseCasesTarget.kind === 'refine';
    if (A.isADot(baseCasesAnn) && !isRefineCasesAnn) {
      const cMod = scope.modules.get(baseCasesAnn.obj.toname());
      if (!cMod || cMod.adts.get(baseCasesAnn.field) !== dTarget.adtId) {
        throw new StaticCompileError(
          'bad-type-annotation',
          `Type '${baseCasesAnn.obj.toname()}.${baseCasesAnn.field}' is abstract and cannot be deconstructed with cases`,
          A.annLoc(expr.typ)
        );
      }
      for (const br of expr.branches) {
        if (!cMod.values.has(br.name) && !cMod.values.has(A.makeCheckerName(br.name))) {
          throw new StaticTypeError(
            `Variant '${br.name}' is hidden or not exported by '${baseCasesAnn.obj.toname()}'`,
            br.patLoc
          );
        }
      }
    } else if (A.isAName(baseCasesAnn) || isRefineCasesAnn) {
      const casesTypeLabel = A.isAName(baseCasesAnn)
        ? baseCasesAnn.id.toname()
        : A.isADot(baseCasesAnn)
          ? `${baseCasesAnn.obj.toname()}.${baseCasesAnn.field}`
          : meta.name;
      const hasAdtInScope = Array.from(scope.types.values()).some(
        (tb) => tb.kind === 'adt' && tb.adtId === dTarget.adtId
      );
      let visibleMod: ModuleExports | undefined = undefined;
      if (!hasAdtInScope) {
        for (const m of scope.modules.values()) {
          if (Array.from(m.adts.values()).includes(dTarget.adtId)) {
            visibleMod = m;
            break;
          }
        }
        if (!visibleMod) {
          throw new StaticCompileError(
            'bad-type-annotation',
            `Type '${casesTypeLabel}' is abstract and cannot be deconstructed with cases`,
            A.annLoc(expr.typ)
          );
        }
      }
      for (const br of expr.branches) {
        const varVisible =
          (hasAdtInScope && (scope.values.has(br.name) || scope.values.has(A.makeCheckerName(br.name)))) ||
          (visibleMod !== undefined &&
            (visibleMod.values.has(br.name) || visibleMod.values.has(A.makeCheckerName(br.name))));
        if (!varVisible) {
          throw new StaticTypeError(
            `Variant '${br.name}' of '${meta.name}' is hidden or not in scope`,
            br.patLoc
          );
        }
      }
    }
    const map = new Map<number, ITy>();
    for (let i = 0; i < meta.paramIds.length; i++) {
      map.set(meta.paramIds[i], dTarget.args[i].ty);
    }
    const seenVars = new Set<number>();
    const outBranches: ICasesBranch[] = [];
    const branchTys: { ty: ITy; loc: Loc }[] = [];

    for (const br of expr.branches) {
      const varIdx = meta.variants.findIndex((v) => v.name === br.name);
      if (varIdx < 0) {
        throw new StaticTypeError(`'${br.name}' is not a variant of '${meta.name}'`, br.patLoc);
      }
      if (seenVars.has(varIdx)) {
        throw new StaticCompileError('duplicate-binding', `Duplicate branch for variant '${br.name}' in cases`, br.patLoc);
      }
      seenVars.add(varIdx);
      const vDecl = meta.variants[varIdx];
      const vFieldITys = meta.variantFieldITys[varIdx];

      if (vDecl.isSingleton) {
        if (!A.isSSingletonCasesBranch(br)) {
          throw new StaticTypeError(`Singleton variant '${br.name}' cannot have pattern arguments`, br.patLoc);
        }
        const res = inferExpr(st, br.body, ctx, scope, level, expectedTy);
        outBranches.push({ varIdx, body: res.iexpr, fieldBinders: [] });
        branchTys.push({ ty: res.ty, loc: br.l });
      } else {
        if (!A.isSCasesBranch(br)) {
          throw new StaticTypeError(
            `Variant '${br.name}' requires ${vFieldITys.length} pattern argument(s)`,
            br.patLoc
          );
        }
        if (br.args.length !== vFieldITys.length) {
          throw new StaticTypeError(
            `Variant '${br.name}' expects ${vFieldITys.length} field(s), got ${br.args.length}`,
            br.patLoc
          );
        }
        const baseEntries: LocalEntry[] = [];
        const destructOps: DestructOp[] = [];
        const frameNames = new Map<string, boolean>();
        for (let j = 0; j < br.args.length; j++) {
          const cb = br.args[j];
          const isFieldMut = meta.variantFieldMutable[varIdx][j];
          const isPatRef = A.isSCasesBindRef(cb.fieldType);
          if (isFieldMut && !isPatRef) {
            throw new StaticTypeError(
              `Mutable field '${vDecl.fields[j].name}' in variant '${br.name}' requires 'ref' in cases pattern`,
              cb.l
            );
          }
          if (!isFieldMut && isPatRef) {
            throw new StaticTypeError(
              `Immutable field '${vDecl.fields[j].name}' in variant '${br.name}' cannot use 'ref' in cases pattern`,
              cb.l
            );
          }
          const instFTy = substSkolemsITy(map, vFieldITys[j].ty);
          if (isFieldMut) {
            const instElemTy = substSkolemsITy(map, meta.variantElemITys[varIdx][j].ty);
            resolvePatternType(st, cb.bind, scope, level, [...baseEntries, ...ctx], instElemTy);
            baseEntries.push({
              name: null,
              scheme: { binders: [], bodyTy: instFTy },
              shadowedInFrame: false,
            });
            const fieldSlot = j;
            if (A.isSBind(cb.bind)) {
              const nm = A.isSUnderscore(cb.bind.id) ? null : cb.bind.id.toname();
              if (nm !== null) {
                if (frameNames.has(nm) && !cb.bind.shadows) {
                  throw new StaticCompileError('duplicate-binding', `Duplicate pattern variable '${nm}' without shadow`, cb.bind.l);
                }
                for (let k = 0; k < baseEntries.length; k++) {
                  if (baseEntries[k].name === nm && !baseEntries[k].shadowedInFrame) {
                    baseEntries[k].shadowedInFrame = true;
                  }
                }
                frameNames.set(nm, true);
                const curAdded = destructOps.length;
                destructOps.push({
                  slotName: nm,
                  slotScheme: { binders: [], bodyTy: instElemTy },
                  slotTy: instElemTy,
                  buildVal: () => ({
                    tag: 'ideref',
                    ref: { tag: 'ibvar', idx: curAdded + fieldSlot, ty: instFTy, loc: cb.l },
                    elemTy: instElemTy,
                    loc: cb.l,
                  }),
                  loc: cb.l,
                });
              }
            } else {
              const curAdded = destructOps.length;
              const nestedBaseAdded = curAdded + 1;
              destructOps.push({
                slotName: null,
                slotScheme: { binders: [], bodyTy: instElemTy },
                slotTy: instElemTy,
                buildVal: () => ({
                  tag: 'ideref',
                  ref: { tag: 'ibvar', idx: curAdded + fieldSlot, ty: instFTy, loc: cb.l },
                  elemTy: instElemTy,
                  loc: cb.l,
                }),
                loc: cb.l,
              });
              planDestructuringFromSlot(
                cb.bind,
                (laterAdded) => laterAdded - nestedBaseAdded,
                instElemTy,
                destructOps,
                frameNames
              );
            }
          } else {
            resolvePatternType(st, cb.bind, scope, level, [...baseEntries, ...ctx], instFTy);
            if (A.isSBind(cb.bind)) {
              const nm = A.isSUnderscore(cb.bind.id) ? null : cb.bind.id.toname();
              if (nm !== null) {
                if (frameNames.has(nm) && !cb.bind.shadows) {
                  throw new StaticCompileError('duplicate-binding', `Duplicate pattern variable '${nm}' without shadow`, cb.bind.l);
                }
                for (let k = 0; k < baseEntries.length; k++) {
                  if (baseEntries[k].name === nm && !baseEntries[k].shadowedInFrame) {
                    baseEntries[k].shadowedInFrame = true;
                  }
                }
                frameNames.set(nm, true);
              }
              baseEntries.push({
                name: nm,
                scheme: { binders: [], bodyTy: instFTy },
                symId: nm !== null ? freshSkolemId(st) : undefined,
                bindLevel: level,
                shadowedInFrame: false,
              });
            } else {
              baseEntries.push({
                name: null,
                scheme: { binders: [], bodyTy: instFTy },
                shadowedInFrame: false,
              });
              const fieldSlot = j;
              planDestructuringFromSlot(
                cb.bind,
                (added) => added + fieldSlot,
                instFTy,
                destructOps,
                frameNames
              );
            }
          }
        }
        const branchBaseCtx = [...baseEntries, ...ctx];
        const { iexpr: bIr, ty: bTy } = applyDestructOps(branchBaseCtx, destructOps, (innerCtx) =>
          inferExpr(st, br.body, innerCtx, scope, level, expectedTy)
        );
        outBranches.push({
          varIdx,
          body: bIr,
          fieldBinders: baseEntries.map((be) => ({
            name: be.name,
            symId: be.symId,
            ty: be.scheme.bodyTy,
          })),
        });
        branchTys.push({ ty: bTy, loc: bodyReturnLoc(br.body) });
      }
    }

    let elseIr: IExpr | undefined = undefined;
    if (A.isSCasesElse(expr)) {
      const { iexpr: eIr, ty: eTy } = inferExpr(st, expr._else, ctx, scope, level, expectedTy);
      elseIr = eIr;
      branchTys.push({ ty: eTy, loc: bodyReturnLoc(expr._else) });
    } else {
      for (let vIdx = 0; vIdx < meta.variants.length; vIdx++) {
        if (!seenVars.has(vIdx)) {
          throw new StaticTypeError(
            `Non-exhaustive cases on '${meta.name}': missing branch for '${meta.variants[vIdx].name}'`,
            expr.l
          );
        }
      }
    }

    let retTy: ITy = joinSurfaceBranchList(st, branchTys, scope, expectedTy, expr.l);
    if (expectedTy !== undefined && branchTys.length === 0) {
      retTy = expectedTy;
    }

    return {
      iexpr: {
        tag: 'icases',
        adtId: dTarget.adtId,
        tyArgs: dTarget.args.map((a) => a.ty),
        scrutExpectedTy: dTarget,
        retTy,
        scrut: scrutIr,
        branches: outBranches,
        elseBranch: elseIr,
        loc: expr.l,
      },
      ty: retTy,
    };
  }
  if (A.isSConstruct(expr)) {
    if (A.isSConstructLazy(expr.modifier)) {
      throw new StaticCompileError('well-formed', 'Lazy constructors are not supported in Phase 3', expr.l);
    }
    const ctorAst = unwrapParens(expr.constructorVal);
    let fallbackCtorAst: A.Expr = expr.constructorVal;
    let fallbackCtx: readonly LocalEntry[] = ctx;
    let wrapFallbackIr: ((inner: IExpr) => IExpr) | undefined = undefined;

    if (
      A.isSDot(ctorAst) &&
      ctorAst.field === 'new-row' &&
      tryResolveModuleExprChain(unwrapParens(ctorAst.obj), ctx, scope) === undefined
    ) {
      const { iexpr: rawObjIr, ty: rawObjTy } = inferExpr(st, ctorAst.obj, ctx, scope, level);
      const { ir: objIr, ty: objTy } = unwrapMuExpr(rawObjIr, rawObjTy, ctorAst.obj.l);
      const recvNm = `$nr_recv_${nextFreshCurryId()}`;
      const recvEntry: LocalEntry = {
        name: recvNm,
        scheme: { binders: [], bodyTy: objTy },
        shadowedInFrame: false,
      };
      const recvIdAst = new A.SId(ctorAst.obj.l, new A.SName(ctorAst.obj.l, recvNm));
      const recvCtx: readonly LocalEntry[] = [recvEntry, ...ctx];
      if (deref(objTy).tag === 'table') {
        const { iexpr: rowIr, ty: rowTy } = inferDotAccess(
          st,
          expr.l,
          recvIdAst,
          'row',
          undefined,
          expr.values,
          recvCtx,
          scope,
          level,
          expectedTy
        );
        return {
          iexpr: { tag: 'ilet', ty: objTy, val: objIr, body: rowIr, loc: expr.l },
          ty: rowTy,
        };
      }
      fallbackCtorAst = new A.SDot(ctorAst.l, recvIdAst, 'new-row');
      fallbackCtx = recvCtx;
      wrapFallbackIr = (inner: IExpr): IExpr => ({
        tag: 'ilet',
        ty: objTy,
        val: objIr,
        body: inner,
        loc: expr.l,
      });
    }

    if (
      A.isSId(ctorAst) &&
      !A.isSUnderscore(ctorAst.id) &&
      ctorAst.id.toname() === 'raw-array' &&
      isUnshadowedBuiltin(st, 'raw-array', ctx, scope) !== undefined
    ) {
      return inferExpr(st, new A.SArray(expr.l, expr.values), ctx, scope, level, expectedTy);
    }

    const ctorSpec = matchStaticCtorSpecialization(st, ctorAst, ctx, scope);

    if (ctorSpec?.kind === 'list') {
      const listsMod = st.compiledTroveModules.get('lists')!;
      const listAdtId = listsMod.adts.get('List')!;
      const emptyRef = listsMod.values.get('empty')!;
      const linkRef = listsMod.values.get('link')!;

      let elemExpected: ITy | undefined = undefined;
      if (expectedTy !== undefined) {
        const de = unfoldRefineAll(expectedTy);
        if (de.tag === 'data' && de.adtId === listAdtId && de.args.length === 1) {
          elemExpected = de.args[0].ty;
        }
      }

      if (expr.values.length === 0) {
        const elemTy = elemExpected ?? freshUVar(st, level);
        return inferGlobalRefExpr(st, emptyRef, level, expr.l, [elemTy]);
      }

      const isTopExpected = expectedTy !== undefined && deref(expectedTy).tag === 'top';
      const elemHint =
        elemExpected !== undefined && deref(elemExpected).tag !== 'uvar'
          ? elemExpected
          : isTopExpected
            ? ityTop
            : undefined;
      const valIrs: IExpr[] = [];
      const elemItems: { ty: ITy; loc: Loc }[] = [];
      for (const vAst of expr.values) {
        const { iexpr: vIr, ty: vTy } = inferExpr(st, vAst, ctx, scope, level, elemHint);
        valIrs.push(vIr);
        elemItems.push({ ty: vTy, loc: vAst.l });
      }
      let elemTy: ITy = joinSurfaceBranchList(st, 
        elemItems,
        scope,
        elemExpected ?? (isTopExpected ? ityTop : undefined),
        expr.l
      );
      if (elemExpected !== undefined) {
        constrainSub(st, elemTy, elemExpected, expr.l);
        elemTy = elemExpected;
      }
      const finalElemTy = elemTy!;
      return buildStaticListLiteralIr(st, listsMod, finalElemTy, valIrs, level, expr.l);
    }

    if (ctorSpec?.kind === 'raw-row') {
      if (expr.values.length === 0) {
        const emptyRowTy = ityRow({ entries: [], tail: { tag: 'closed' }, ordered: false });
        return {
          iexpr: { tag: 'irow_lit', fields: [], fieldTys: [], loc: expr.l },
          ty: emptyRowTy,
        };
      }
      let allLitPairs = true;
      const litPairs: { key: string; keyAst: A.Expr; valAst: A.Expr; loc: Loc }[] = [];
      for (const vAst of expr.values) {
        const vu = unwrapParens(vAst);
        if (A.isSTuple(vu) && vu.fields.length === 2 && A.isSStr(unwrapParens(vu.fields[0]))) {
          const ks = (unwrapParens(vu.fields[0]) as A.SStr).s;
          litPairs.push({ key: ks, keyAst: vu.fields[0], valAst: vu.fields[1], loc: vu.l });
        } else {
          allLitPairs = false;
          break;
        }
      }
      if (allLitPairs) {
        const seenKeys = new Set<string>();
        const fieldExprs: IRecordFieldExpr[] = [];
        const fieldTys: IRecordField[] = [];
        const expUnfRow = expectedTy !== undefined ? unfoldRefineAll(expectedTy) : undefined;
        const expRowSchema =
          expUnfRow !== undefined && expUnfRow.tag === 'row'
            ? normalizeISchema(expUnfRow.schema)
            : undefined;
        for (const lp of litPairs) {
          if (seenKeys.has(lp.key)) {
            throw new StaticCompileError('duplicate-column', `Duplicate column '${lp.key}' in [raw-row: ...]`, lp.loc);
          }
          seenKeys.add(lp.key);
          const expEntry = expRowSchema ? lookupISchemaEntry(expRowSchema, iklit(lp.key)) : undefined;
          const { iexpr: vIr, ty: vTy } = inferExpr(st, lp.valAst, ctx, scope, level, expEntry?.ty);
          fieldExprs.push({ name: lp.key, expr: vIr });
          fieldTys.push({ name: lp.key, ty: vTy });
        }
        const rowTy = ityRow({
          entries: fieldTys.map((f) => ({ key: iklit(f.name), ty: f.ty })),
          tail: { tag: 'closed' },
          ordered: false,
        });
        return {
          iexpr: { tag: 'irow_lit', fields: fieldExprs, fieldTys, loc: expr.l },
          ty: rowTy,
        };
      }
      const rawArrAst = new A.SArray(expr.l, expr.values);
      const desugaredRow = new A.SApp(
        expr.l,
        new A.SDot(expr.l, expr.constructorVal, 'make'),
        [rawArrAst]
      );
      return inferExpr(st, desugaredRow, ctx, scope, level, expectedTy);
    }

    if (ctorSpec?.kind === 'table-from-columns') {
      if (expr.values.length === 0) {
        return {
          iexpr: {
            tag: 'iraise',
            expr: mkStrLitAsStr('table-from-columns requires at least one column', expr.l),
            loc: expr.l,
          },
          ty: ityBot,
        };
      }
      let allTuples = true;
      const pairs: { colAst: A.Expr; lstAst: A.Expr; loc: Loc }[] = [];
      for (const vAst of expr.values) {
        const vu = unwrapParens(vAst);
        if (A.isSTuple(vu) && vu.fields.length === 2) {
          pairs.push({ colAst: vu.fields[0], lstAst: vu.fields[1], loc: vu.l });
        } else {
          allTuples = false;
          break;
        }
      }
      if (allTuples) {
        const colSpecs = pairs.map((p) => inferColKeyArg(st, p.colAst, ctx, scope, level, true));
        if (colSpecs.every((cs) => cs.ty.tag === 'sing_str')) {
          const listAdtId = ensureListAdtId(st, expr.l);
          const m = pairs.length;
          const totalLets = 2 * m;
          const inferredCols: {
            ck: IColKey;
            colIr: IExpr;
            colTy: ITy;
            valTy: ITy;
            lstIr: IExpr;
            lstTy: ITy;
            loc: Loc;
          }[] = [];
          let accEntries: ISchemaEntry[] = [];
          for (let i = 0; i < m; i++) {
            const ck = (colSpecs[i].ty as Extract<ITy, { tag: 'sing_str' }>).key;
            for (const prev of accEntries) {
              requireKeyApart(st, ck, prev.key, pairs[i].loc);
            }
            const valTy = freshUVar(st, level);
            const expLstTy = makeAdtITy(st, listAdtId, [valTy]);
            const { iexpr: lstIr, ty: lstTy } = inferExpr(st, pairs[i].lstAst, ctx, scope, level, expLstTy);
            constrainSub(st, lstTy, expLstTy, pairs[i].lstAst.l);
            accEntries = [...accEntries, { key: ck, ty: valTy }];
            inferredCols.push({
              ck,
              colIr: colSpecs[i].ir,
              colTy: colSpecs[i].ty,
              valTy,
              lstIr,
              lstTy,
              loc: pairs[i].loc,
            });
          }
          const colItems = inferredCols.map((ic, i) => {
            const bCol: IExpr = { tag: 'ibvar', idx: totalLets - 1 - 2 * i, ty: ic.colTy, loc: pairs[i].colAst.l };
            const bLst: IExpr = { tag: 'ibvar', idx: totalLets - 2 - 2 * i, ty: ic.lstTy, loc: pairs[i].lstAst.l };
            const entry: ISchemaEntry = { key: ic.ck, ty: ic.valTy };
            const oneColTy = ityTable({
              entries: [entry],
              tail: { tag: 'closed' },
              ordered: true,
            });
            const oneColIr: IExpr = {
              tag: 'itable_helper',
              op: {
                kind: 'one-col-from-list',
                col: bCol,
                colArgTy: ic.colTy,
                valTy: ic.valTy,
                listAdtId,
                oneColTblTy: oneColTy,
                lst: bLst,
              },
              resTy: oneColTy,
              loc: ic.loc,
            };
            return { entry, oneColIr, oneColTy, loc: ic.loc };
          });
          let outIr: IExpr = buildBalancedClosedTableHConcat(colItems).ir;
          for (let i = m - 1; i >= 0; i--) {
            const ic = inferredCols[i];
            outIr = {
              tag: 'ilet',
              ty: ic.lstTy,
              val: shiftIExprBvars(st, ic.lstIr, 2 * i + 1, 0),
              body: outIr,
              loc: ic.loc,
            };
            outIr = {
              tag: 'ilet',
              ty: ic.colTy,
              val: i === 0 ? ic.colIr : shiftIExprBvars(st, ic.colIr, 2 * i, 0),
              body: outIr,
              loc: ic.loc,
            };
          }
          const resTy = ityTable({ entries: accEntries, tail: { tag: 'closed' }, ordered: true });
          return { iexpr: outIr, ty: resTy };
        }
        const listAdtId = ensureListAdtId(st, expr.l);
        const anyListTy = makeAdtITy(st, listAdtId, [ityTop]);
        const pairElemTy = ityTuple([ityStr, anyListTy]);
        const pairIrs: IExpr[] = [];
        for (let i = 0; i < pairs.length; i++) {
          const colStrIr: IExpr =
            colSpecs[i].ty.tag === 'str'
              ? colSpecs[i].ir
              : { tag: 'iascribe', expr: colSpecs[i].ir, targetTy: ityStr, loc: pairs[i].colAst.l };
          const { iexpr: lstIr, ty: lstTy } = inferExpr(st, pairs[i].lstAst, ctx, scope, level, anyListTy);
          constrainSub(st, lstTy, anyListTy, pairs[i].lstAst.l);
          const lstAnyIr: IExpr = { tag: 'iascribe', expr: lstIr, targetTy: anyListTy, loc: pairs[i].lstAst.l };
          pairIrs.push({
            tag: 'ituple',
            elems: [colStrIr, lstAnyIr],
            elemTys: [ityStr, anyListTy],
            loc: pairs[i].loc,
          });
        }
        const rawArrTy = ityRawArray(pairElemTy);
        const rawArrIr: IExpr = {
          tag: 'iraw_array_lit',
          elemTy: pairElemTy,
          elems: pairIrs,
          loc: expr.l,
        };
        const arrNm = `$tfc_arr_${nextFreshCurryId()}`;
        const arrEntry: LocalEntry = {
          name: arrNm,
          scheme: { binders: [], bodyTy: rawArrTy },
          shadowedInFrame: false,
        };
        const desugaredCall = new A.SApp(
          expr.l,
          new A.SDot(expr.l, expr.constructorVal, 'make'),
          [new A.SId(expr.l, new A.SName(expr.l, arrNm))]
        );
        const { iexpr: callIr, ty: callTy } = inferExpr(st, desugaredCall, [arrEntry, ...ctx], scope, level, expectedTy);
        return {
          iexpr: { tag: 'ilet', ty: rawArrTy, val: rawArrIr, body: callIr, loc: expr.l },
          ty: callTy,
        };
      }
      const rawArrAst = new A.SArray(expr.l, expr.values);
      const desugaredCols = new A.SApp(
        expr.l,
        new A.SDot(expr.l, expr.constructorVal, 'make'),
        [rawArrAst]
      );
      return inferExpr(st, desugaredCols, ctx, scope, level, expectedTy);
    }

    if (ctorSpec?.kind === 'table-from-rows') {
      if (expr.values.length === 0) {
        const emptyTblTy = ityTable({ entries: [], tail: { tag: 'closed' }, ordered: true });
        return {
          iexpr: { tag: 'itable_lit', cols: [], colTys: [], rows: [], loc: expr.l },
          ty: emptyTblTy,
        };
      }
      const rowResults = expr.values.map((vAst) => inferExpr(st, vAst, ctx, scope, level));
      let joinedRowTy = rowResults[0].ty;
      for (let i = 1; i < rowResults.length; i++) {
        joinedRowTy = joinInferTypes(st, joinedRowTy, rowResults[i].ty, expr.values[i].l);
      }
      const dRow = deref(joinedRowTy);
      if (dRow.tag === 'row') {
        const nsRow = normalizeISchema(dRow.schema);
        const tblTy = ityTable({ entries: nsRow.entries, tail: nsRow.tail, ordered: false });
        const unorderedRowTy = ityRow({ entries: nsRow.entries, tail: nsRow.tail, ordered: false });
        const m = rowResults.length;
        const bRow = (idx: number): IExpr => ({
          tag: 'ibvar',
          idx: m - 1 - idx,
          ty: dRow,
          loc: expr.values[idx].l,
        });
        let bodyAcc: IExpr = {
          tag: 'itable_add_row',
          tbl: { tag: 'itable_empty_from_row', row: bRow(0), rowTy: dRow, resTy: tblTy, loc: expr.l },
          tblTy,
          row: bRow(0),
          expectedRowTy: unorderedRowTy,
          loc: expr.l,
        };
        for (let i = 1; i < m; i++) {
          bodyAcc = {
            tag: 'itable_add_row',
            tbl: bodyAcc,
            tblTy,
            row: bRow(i),
            expectedRowTy: unorderedRowTy,
            loc: expr.values[i].l,
          };
        }
        for (let i = m - 1; i >= 0; i--) {
          const valShifted = i === 0 ? rowResults[0].iexpr : shiftIExprBvars(st, rowResults[i].iexpr, i, 0);
          bodyAcc = {
            tag: 'ilet',
            ty: dRow,
            val: { tag: 'iascribe', expr: valShifted, targetTy: dRow, loc: expr.values[i].l },
            body: bodyAcc,
            loc: expr.l,
          };
        }
        return {
          iexpr: bodyAcc,
          ty: tblTy,
        };
      }
    }

    if (ctorSpec?.kind === 'alt-string-dict') {
      if (expr.values.length === 0) {
        const desugared0 = new A.SApp(
          expr.l,
          new A.SDot(expr.l, expr.constructorVal, 'make0'),
          []
        );
        return inferExpr(st, desugared0, ctx, scope, level, expectedTy);
      }
      if (expr.values.length % 2 !== 0) {
        throw new StaticTypeError(
          'String dictionary constructor requires an even number of alternating key and value arguments',
          expr.l
        );
      }
      const pairTuples: A.Expr[] = [];
      for (let i = 0; i < expr.values.length; i += 2) {
        pairTuples.push(new A.STuple(expr.values[i].l, [expr.values[i], expr.values[i + 1]]));
      }
      const pairsRawAst = new A.SArray(expr.l, pairTuples);
      const desugaredDict = new A.SApp(
        expr.l,
        new A.SDot(expr.l, expr.constructorVal, 'make-raw'),
        [pairsRawAst]
      );
      return inferExpr(st, desugaredDict, ctx, scope, level, expectedTy);
    }

    const { iexpr: ctorIr, ty: ctorTy } = inferExpr(st, fallbackCtorAst, fallbackCtx, scope, level);
    const ctorNm = `$ctor_self_${nextFreshCurryId()}`;
    const ctorEntry: LocalEntry = {
      name: ctorNm,
      scheme: { binders: [], bodyTy: ctorTy },
      shadowedInFrame: false,
    };
    const ctorIdAst = new A.SId(fallbackCtorAst.l, new A.SName(fallbackCtorAst.l, ctorNm));
    const innerCtx: readonly LocalEntry[] = [ctorEntry, ...fallbackCtx];
    const makeField = expr.values.length <= 5 ? `make${expr.values.length}` : 'make';

    if (expr.values.length <= 5) {
      let explicitTopArg: readonly ITy[] | undefined = undefined;
      if (expr.values.length >= 2 && expectedTy !== undefined && deref(expectedTy).tag === 'top') {
        const dp = deref(ctorTy);
        const mfTy =
          dp.tag === 'record'
            ? dp.fields.find((fld) => fld.name === makeField)?.ty
            : dp.tag === 'open_rec'
              ? lookupISchemaEntry(normalizeISchema(dp.schema), iklit(makeField))?.ty
              : undefined;
        if (mfTy !== undefined) {
          const mfInner = deref(mfTy);
          if (
            (mfInner.tag === 'forall_skolem' || mfInner.tag === 'forall_db') &&
            deref(mfInner.body).tag === 'arrow'
          ) {
            explicitTopArg = [ityTop];
          }
        }
      }
      const { iexpr: callIr, ty: callTy } = inferDotAccess(
        st,
        expr.l,
        ctorIdAst,
        makeField,
        explicitTopArg,
        expr.values,
        innerCtx,
        scope,
        level,
        expectedTy
      );
      const outIr: IExpr = { tag: 'ilet', ty: ctorTy, val: ctorIr, body: callIr, loc: expr.l };
      return {
        iexpr: wrapFallbackIr ? wrapFallbackIr(outIr) : outIr,
        ty: callTy,
      };
    }

    const rawArrAst = new A.SArray(expr.l, expr.values);
    const desugaredMake = new A.SApp(
      expr.l,
      new A.SDot(expr.l, ctorIdAst, 'make'),
      [rawArrAst]
    );
    const { iexpr: callIr, ty: callTy } = inferExpr(st, desugaredMake, innerCtx, scope, level, expectedTy);
    const outIr: IExpr = { tag: 'ilet', ty: ctorTy, val: ctorIr, body: callIr, loc: expr.l };
    return {
      iexpr: wrapFallbackIr ? wrapFallbackIr(outIr) : outIr,
      ty: callTy,
    };
  }
  if (A.isSFor(expr)) {
    const lamArg = new A.SLam(
      expr.l,
      '',
      [],
      expr.bindings.map((b) => b.bind),
      expr.ann,
      '',
      expr.body,
      undefined,
      undefined,
      expr.blocky
    );
    const desugared = new A.SApp(expr.l, expr.iterator, [
      lamArg,
      ...expr.bindings.map((b) => b.value),
    ]);
    return inferExpr(st, desugared, ctx, scope, level, expectedTy);
  }
  if (A.isSUserBlock(expr)) {
    return inferExpr(st, expr.body, ctx, scope, level, expectedTy);
  }
  if (A.isSBlock(expr)) {
    return inferBlock(st, expr.l, expr.stmts, ctx, scope, level, false, undefined, expectedTy);
  }
  if (A.isSLam(expr)) {
    const pKinds = inferTypeParamKinds(expr.params, [expr.ann], expr.args, expr.body);
    const { nextScope, binders: rawBinders } = withPolyTypeParams(st, expr.params, scope, pKinds);
    let expParams: readonly ITy[] | undefined = undefined;
    let expRet: ITy | undefined = undefined;
    if (expectedTy !== undefined && rawBinders.length === 0) {
      const de = unfoldRefineAll(expectedTy);
      if (de.tag === 'arrow' && de.params.length === expr.args.length) {
        expParams = de.params;
        expRet = de.ret;
      }
    }
    const { paramTys, baseParamEntries, destructOps } = buildCallableParams(st, 
      expr.args,
      nextScope,
      level,
      ctx,
      expParams,
      expr.body
    );
    const baseCtx = [...baseParamEntries, ...ctx];
    const declaredRet = A.isABlank(expr.ann)
      ? (expRet ?? freshUVar(st, level))
      : resolveAnn(st, expr.ann, nextScope, level, baseCtx, false, true);
    const { iexpr: bodyIr, ty: bodyTy } = applyDestructOps(baseCtx, destructOps, (innerCtx) =>
      inferExpr(st, expr.body, innerCtx, nextScope, level, declaredRet)
    );
    constrainSub(st, bodyTy, declaredRet, bodyReturnLoc(expr.body));
    const binders = finalizeBindersAvoids(st, rawBinders);
    const outIr = wrapIPolyLams(
      binders,
      {
        tag: 'ilam',
        params: paramTys,
        paramBinders: baseParamEntries.map((pe) => ({ name: pe.name, symId: pe.symId })),
        body: bodyIr,
        retTy: declaredRet,
        loc: expr.l,
      },
      expr.l
    );
    const outTy = wrapPolyBindersITy(
      binders,
      buildCallableArrowITy(baseParamEntries, paramTys, declaredRet, ctx)
    );
    if (expr._check !== undefined && binders.length === 0) {
      const chkIr = inferCheckBlockExpr(st, expr._checkLoc ?? expr.l, expr.name || 'lam-where', expr._check, ctx, scope, level);
      return {
        iexpr: { tag: 'iseq', first: chkIr, second: outIr, loc: expr.l },
        ty: outTy,
      };
    }
    return { iexpr: outIr, ty: outTy };
  }
  if (A.isSLetExpr(expr)) {
    let curCtx = ctx;
    const letWrappers: { slotTy: ITy; valIr: IExpr; loc: Loc }[] = [];
    for (const b of expr.binds) {
      if (A.isSVarBind(b)) {
        if (!A.isSBind(b.b)) {
          throw new StaticCompileError('well-formed', 'Mutable var binding cannot be a tuple pattern', b.b.l);
        }
        const nm = A.isSUnderscore(b.b.id) ? null : b.b.id.toname();
        const hasAnn = !A.isABlank(b.b.ann);
        let elemTy = hasAnn ? resolveAnn(st, b.b.ann, scope, level, curCtx, false, true) : freshUVar(st, level);
        const { iexpr: initIr, ty: initTy } = inferExpr(st, 
          b.value,
          curCtx,
          scope,
          level,
          hasAnn && !hasActiveUVar(elemTy) ? elemTy : undefined
        );
        if (!hasAnn && deref(initTy).tag === 'sing_str') {
          elemTy = ityStr;
        }
        constrainSub(st, initTy, elemTy, b.l);
        letWrappers.push({
          slotTy: ityRef(elemTy),
          valIr: { tag: 'ialloc_ref', elemTy, init: initIr, loc: b.l },
          loc: b.l,
        });
        curCtx = [
          {
            name: nm,
            scheme: { binders: [], bodyTy: elemTy },
            refKind: 'var',
            shadowedInFrame: false,
          },
          ...curCtx,
        ];
        continue;
      }
      if (A.isSBind(b.b)) {
        const nm = A.isSUnderscore(b.b.id) ? null : b.b.id.toname();
        const rhsLevel = level + 1;
        const boundTy = resolveAnn(st, b.b.ann, scope, rhsLevel, curCtx, true, true);
        const { iexpr: rawValIr, ty: valTy } = inferExpr(st, 
          b.value,
          curCtx,
          scope,
          rhsLevel,
          hasActiveUVar(boundTy) ? undefined : boundTy
        );
        constrainSub(st, valTy, boundTy, b.l);
        const canGen = A.isABlank(b.b.ann) && isPolySafeIExpr(rawValIr);
        const genBinders = defaultDirectionalAndGeneralize(st, [boundTy], level, curCtx, canGen);
        const valIr = wrapIPolyLams(genBinders, rawValIr, b.l);
        const slotTy = wrapPolyBindersITy(genBinders, boundTy);
        letWrappers.push({ slotTy, valIr, loc: b.l });
        curCtx = [
          {
            name: nm,
            scheme: { binders: genBinders, bodyTy: boundTy },
            ctorOrigin: detectCtorOrigin(st, b.value, curCtx, scope),
            symId: nm !== null ? freshSkolemId(st) : undefined,
            bindLevel: level,
            shadowedInFrame: false,
          },
          ...curCtx,
        ];
      } else {
        const patTy = resolvePatternType(st, b.b, scope, level, curCtx);
        const { iexpr: valIr, ty: valTy } = inferExpr(st, 
          b.value,
          curCtx,
          scope,
          level,
          hasActiveUVar(patTy) ? undefined : patTy
        );
        constrainSub(st, valTy, patTy, b.l);
        letWrappers.push({ slotTy: patTy, valIr, loc: b.l });
        curCtx = [{ name: null, scheme: { binders: [], bodyTy: patTy }, shadowedInFrame: false }, ...curCtx];
        const ops: DestructOp[] = [];
        const frameNames = new Map<string, boolean>();
        planDestructuringFromSlot(b.b, (added) => added, patTy, ops, frameNames);
        for (const op of ops) {
          const vIr = op.buildVal(curCtx);
          letWrappers.push({ slotTy: op.slotTy, valIr: vIr, loc: op.loc });
          curCtx = [{ name: op.slotName, scheme: op.slotScheme, shadowedInFrame: false }, ...curCtx];
        }
      }
    }
    const { iexpr: bodyIr, ty: bodyTy } = inferExpr(st, expr.body, curCtx, scope, level, expectedTy);
    let acc = bodyIr;
    for (let i = letWrappers.length - 1; i >= 0; i--) {
      acc = { tag: 'ilet', ty: letWrappers[i].slotTy, val: letWrappers[i].valIr, body: acc, loc: letWrappers[i].loc };
    }
    return { iexpr: acc, ty: bodyTy };
  }
  if (A.isSTypeLetExpr(expr)) {
    const nextTypes = new Map(scope.types);
    const nextScope: ScopeEnv = {
      values: scope.values,
      types: nextTypes,
      typeParams: scope.typeParams,
      modules: scope.modules,
    };
    for (const b of expr.binds) {
      if (A.isSNewtypeBind(b)) {
        throw new StaticCompileError(
          'unsupported-newtype',
          "'newtype' is not supported in Static Pyret; use a 'data' definition instead",
          b.l
        );
      }
      const pKinds = inferTypeParamKinds(b.params, [b.ann]);
      const { nextScope: aliasScope, binders: rawBinders } = withPolyTypeParams(st, b.params, nextScope, pKinds);
      const resolved = resolveAnn(st, b.ann, aliasScope, level, ctx, false, false);
      const binders = finalizeBindersAvoids(st, rawBinders);
      nextTypes.set(b.name.toname(), { kind: 'alias', binders, body: resolved });
    }
    return inferExpr(st, expr.body, ctx, nextScope, level, expectedTy);
  }
  if (A.isSLetrec(expr)) {
    if (expr.binds.length === 0) {
      return inferExpr(st, expr.body, ctx, scope, level, expectedTy);
    }
    const allLams = expr.binds.every((b) => A.isSLam(unwrapParens(b.value)));
    if (!allLams) {
      const seenValNames = new Set<string>();
      const valSpecs: { nm: string | null; elemTy: ITy; valueAst: A.Expr; loc: Loc }[] = [];
      const recValEntries: LocalEntry[] = [];
      for (const b of expr.binds) {
        if (!A.isSBind(b.b)) {
          throw new StaticCompileError('well-formed', 'letrec binding cannot be a tuple pattern', b.b.l);
        }
        const nm = A.isSUnderscore(b.b.id) ? null : b.b.id.toname();
        if (nm !== null) {
          if (seenValNames.has(nm)) {
            throw new StaticCompileError('duplicate-binding', `Duplicate binding '${nm}' in letrec`, b.l);
          }
          seenValNames.add(nm);
        }
        const elemTy = A.isABlank(b.b.ann)
          ? freshUVar(st, level)
          : resolveAnn(st, b.b.ann, scope, level, ctx, false, true);
        valSpecs.push({ nm, elemTy, valueAst: b.value, loc: b.l });
        recValEntries.push({
          name: nm,
          scheme: { binders: [], bodyTy: elemTy },
          refKind: 'forward',
          shadowedInFrame: false,
        });
      }
      const innerCtx: LocalEntry[] = [...recValEntries.slice().reverse(), ...ctx];
      const m = valSpecs.length;
      const setSteps: IExpr[] = [];
      for (let i = 0; i < m; i++) {
        const vs = valSpecs[i];
        const { iexpr: rhsIr, ty: rhsTy } = inferExpr(st, vs.valueAst, innerCtx, scope, level, vs.elemTy);
        constrainSub(st, rhsTy, vs.elemTy, vs.loc);
        const cellBvar: IExpr = { tag: 'ibvar', idx: m - 1 - i, ty: ityRef(vs.elemTy), loc: vs.loc };
        setSteps.push({
          tag: 'iset_ref',
          ref: cellBvar,
          elemTy: vs.elemTy,
          val: { tag: 'iascribe', expr: rhsIr, targetTy: vs.elemTy, loc: vs.loc },
          loc: vs.loc,
        });
      }
      const { iexpr: bodyIr, ty: bodyTy } = inferExpr(st, expr.body, innerCtx, scope, level, expectedTy);
      let seqChain = bodyIr;
      for (let i = setSteps.length - 1; i >= 0; i--) {
        seqChain = { tag: 'iseq', first: setSteps[i], second: seqChain, loc: valSpecs[i].loc };
      }
      for (let i = m - 1; i >= 0; i--) {
        const vs = valSpecs[i];
        seqChain = {
          tag: 'ilet',
          ty: ityRef(vs.elemTy),
          val: {
            tag: 'ialloc_uninit',
            elemTy: vs.elemTy,
            ...(vs.nm !== null ? { name: vs.nm } : {}),
            loc: vs.loc,
          },
          body: seqChain,
          loc: vs.loc,
        };
      }
      return { iexpr: seqChain, ty: bodyTy };
    }
    const seenNames = new Set<string>();
    const recLevel = level + 1;
    const funSpecs: {
      name: string | null;
      lam: A.SLam;
      fnScope: ScopeEnv;
      explicitBinders: IPolyBinder[];
      paramTys: ITy[];
      baseParamEntries: LocalEntry[];
      destructOps: DestructOp[];
      retTy: ITy;
      arrowTy: ITy;
      loc: Loc;
    }[] = [];
    for (const b of expr.binds) {
      const rhs = unwrapParens(b.value);
      if (!A.isSLam(rhs)) {
        throw new StaticCompileError('well-formed', 'letrec bindings in Phase 3 must be lambda functions', b.l);
      }
      if (!A.isSBind(b.b)) {
        throw new StaticCompileError('well-formed', 'letrec binding cannot be a tuple pattern', b.b.l);
      }
      const nm = A.isSUnderscore(b.b.id) ? null : b.b.id.toname();
      if (nm !== null) {
        if (seenNames.has(nm)) {
          throw new StaticCompileError('duplicate-binding', `Duplicate binding '${nm}' in letrec`, b.l);
        }
        seenNames.add(nm);
      }
      const pKinds = inferTypeParamKinds(rhs.params, [rhs.ann, b.b.ann], rhs.args, rhs.body);
      const { nextScope: fnScope, binders: explicitBinders } = withPolyTypeParams(st, rhs.params, scope, pKinds);
      let expectedParamTys: readonly ITy[] | undefined = undefined;
      let expectedRetTy: ITy | undefined = undefined;
      if (!A.isABlank(b.b.ann)) {
        const bindTy = resolveAnn(st, b.b.ann, fnScope, recLevel, ctx, false, true);
        const dBind = deref(bindTy);
        if (dBind.tag !== 'arrow' || dBind.params.length !== rhs.args.length) {
          throw new StaticCompileError(
            'bad-type-annotation',
            `letrec binding annotation for '${nm ?? '_'}' must be a function type of matching arity`,
            b.l
          );
        }
        expectedParamTys = dBind.params;
        expectedRetTy = dBind.ret;
      }
      const { paramTys, baseParamEntries, destructOps } = buildCallableParams(st, 
        rhs.args,
        fnScope,
        recLevel,
        ctx,
        expectedParamTys
      );
      const retTy = A.isABlank(rhs.ann)
        ? (expectedRetTy ?? freshUVar(st, recLevel))
        : resolveAnn(st, rhs.ann, fnScope, recLevel, [...baseParamEntries, ...ctx], false, true);
      if (expectedRetTy !== undefined) {
        constrainSub(st, retTy, expectedRetTy, rhs.l);
      }
      const finalizedExplicit = finalizeBindersAvoids(st, explicitBinders);
      const arrowTy = buildCallableArrowITy(baseParamEntries, paramTys, retTy);
      funSpecs.push({
        name: nm,
        lam: rhs,
        fnScope,
        explicitBinders: finalizedExplicit,
        paramTys,
        baseParamEntries,
        destructOps,
        retTy,
        arrowTy,
        loc: b.l,
      });
    }
    const recSelfSigs = funSpecs.map((s) =>
      funSpecs.length === 1 && s.explicitBinders.length === 0
        ? { binders: [] as IPolyBinder[], bodyTy: s.arrowTy }
        : undefined
    );
    const recEntries: LocalEntry[] = funSpecs.map((s, idx) => ({
      name: s.name,
      scheme: { binders: s.explicitBinders, bodyTy: s.arrowTy },
      recSelfSig: recSelfSigs[idx],
      shadowedInFrame: false,
    }));
    const bodies: IExpr[] = [];
    for (const s of funSpecs) {
      const fnBaseCtx = [...s.baseParamEntries, ...recEntries, ...ctx];
      const { iexpr: bIr, ty: bTy } = applyDestructOps(fnBaseCtx, s.destructOps, (innerCtx) =>
        inferExpr(st, s.lam.body, innerCtx, s.fnScope, recLevel, s.retTy)
      );
      constrainSub(st, bTy, s.retTy, bodyReturnLoc(s.lam.body));
      bodies.push(bIr);
    }
    flushDeferredPolyDots(st, false);
    const finalSigs: IFixSig[] = [];
    const postRecEntries: LocalEntry[] = [];
    for (let i = 0; i < funSpecs.length; i++) {
      const s = funSpecs[i];
      s.arrowTy = buildCallableArrowITy(s.baseParamEntries, s.paramTys, s.retTy, ctx);
      const canGenImplicit = funSpecs.length === 1 && s.explicitBinders.length === 0;
      const extraBinders = defaultDirectionalAndGeneralize(st, [s.arrowTy], level, ctx, canGenImplicit);
      const allBinders = finalizeBindersAvoids(st, [...s.explicitBinders, ...extraBinders]);
      if (recSelfSigs[i] !== undefined && allBinders.length > 0) {
        recSelfSigs[i]!.binders = allBinders;
      }
      finalSigs.push({
        name: s.name ?? undefined,
        binders: allBinders,
        params: s.paramTys,
        paramBinders: s.baseParamEntries.map((pe) => ({ name: pe.name, symId: pe.symId })),
        ret: s.retTy,
      });
      postRecEntries.push({
        name: s.name,
        scheme: { binders: allBinders, bodyTy: s.arrowTy },
        shadowedInFrame: false,
      });
    }
    const bodyCtx = [...postRecEntries, ...ctx];
    const { iexpr: mainBodyIr, ty: mainBodyTy } = inferExpr(st, expr.body, bodyCtx, scope, level, expectedTy);
    return {
      iexpr: { tag: 'iletrec', sigs: finalSigs, bodies, body: mainBodyIr, loc: expr.l },
      ty: mainBodyTy,
    };
  }
  if (A.isSTemplate(expr)) {
    const errMod = st.compiledTroveModules.get('error') ?? compileTroveModule(st, 'error', expr.l);
    const slMod = st.compiledTroveModules.get('srcloc') ?? compileTroveModule(st, 'srcloc', expr.l);
    const tmplRef = errMod.values.get('template-not-finished');
    const raiseRtRef = errMod.values.get('raise-runtime-error');
    const slRef = slMod.values.get('srcloc');
    if (tmplRef && raiseRtRef && slRef) {
      const mkNum = (n: number): IExpr => ({
        tag: 'ilit',
        lit: { tag: 'num', val: { tag: 'exact', num: BigInt(Math.max(0, Math.floor(n))), den: 1n } },
        ty: tyNum,
        loc: expr.l,
      });
      const l = expr.l;
      const { iexpr: slFn, ty: slFnTy } = inferGlobalRefExpr(st, slRef, level, l);
      const dSl = deref(slFnTy) as Extract<ITy, { tag: 'arrow' }>;
      const la = l as any;
      const slVal: IExpr = {
        tag: 'iapp',
        fn: slFn,
        fnParamTys: dSl.params,
        fnRetTy: dSl.ret,
        args: [
          mkStrLitAsStr(typeof la.source === 'string' ? la.source : '', l),
          mkNum(typeof la.startLine === 'number' ? la.startLine : 1),
          mkNum(typeof la.startColumn === 'number' ? la.startColumn : 0),
          mkNum(typeof la.startChar === 'number' ? la.startChar : 0),
          mkNum(typeof la.endLine === 'number' ? la.endLine : 1),
          mkNum(typeof la.endColumn === 'number' ? la.endColumn : 0),
          mkNum(typeof la.endChar === 'number' ? la.endChar : 0),
        ],
        loc: l,
      };
      const { iexpr: tmplFn, ty: tmplFnTy } = inferGlobalRefExpr(st, tmplRef, level, l);
      const dTmpl = deref(tmplFnTy) as Extract<ITy, { tag: 'arrow' }>;
      const exnVal: IExpr = {
        tag: 'iapp',
        fn: tmplFn,
        fnParamTys: dTmpl.params,
        fnRetTy: dTmpl.ret,
        args: [{ tag: 'iascribe', expr: slVal, targetTy: ityTop, loc: l }],
        loc: l,
      };
      const { iexpr: raiseRtFn, ty: raiseRtFnTy } = inferGlobalRefExpr(st, raiseRtRef, level, l);
      const dRaiseRt = deref(raiseRtFnTy) as Extract<ITy, { tag: 'arrow' }>;
      return {
        iexpr: {
          tag: 'iapp',
          fn: raiseRtFn,
          fnParamTys: dRaiseRt.params,
          fnRetTy: dRaiseRt.ret,
          args: [exnVal],
          loc: l,
        },
        ty: ityBot,
      };
    }
    return {
      iexpr: {
        tag: 'iraise',
        expr: mkStrLitAsStr('template-not-finished', expr.l),
        loc: expr.l,
      },
      ty: ityBot,
    };
  }
  if (A.isSSpyBlock(expr)) {
    let msgStrIr: IExpr = mkStrLitAsStr('', expr.l);
    if (expr.message) {
      const { iexpr: mIr } = inferExpr(st, expr.message, ctx, scope, level);
      msgStrIr = {
        tag: 'iprim',
        prim: 'to-string',
        paramTys: [tyTop],
        retTy: tyStr,
        args: [{ tag: 'iascribe', expr: mIr, targetTy: ityTop, loc: expr.l }],
        loc: expr.l,
      };
    }
    const itemTy = ityTuple([ityStr, ityStr, ityTop]);
    const itemIrs: IExpr[] = [];
    const itemTys: ITy[] = [];
    for (let i = 0; i < expr.contents.length; i++) {
      const sf = expr.contents[i];
      const { iexpr: vIr } = inferExpr(st, sf.value, ctx, scope, level);
      itemIrs.push({
        tag: 'ituple',
        elems: [
          mkStrLitAsStr(sf.name, sf.l),
          mkStrLitAsStr(formatCheckLocFull(sf.l), sf.l),
          { tag: 'iascribe', expr: vIr, targetTy: ityTop, loc: sf.l },
        ],
        elemTys: [ityStr, ityStr, ityTop],
        loc: sf.l,
      });
      itemTys.push(itemTy);
    }
    const itemsTupIr: IExpr = {
      tag: 'iascribe',
      expr: {
        tag: 'ituple',
        elems: itemIrs,
        elemTys: itemTys,
        loc: expr.l,
      },
      targetTy: ityTop,
      loc: expr.l,
    };
    return {
      iexpr: {
        tag: 'iprim',
        prim: 'spy-val',
        paramTys: [tyStr, tyTop],
        retTy: tyNothing,
        args: [msgStrIr, itemsTupIr],
        loc: expr.l,
      },
      ty: ityNothing,
    };
  }
  if (A.isSCheck(expr)) {
    const title =
      expr.name ??
      (expr.keywordCheck
        ? `check-block-${++st.anonCheckCounter}`
        : `examples-block-${++st.anonExamplesCounter}`);
    const chkIr = inferCheckBlockExpr(st, expr.l, title, expr.body, ctx, scope, level);
    return { iexpr: chkIr, ty: ityNothing };
  }
  if (A.isSCheckTest(expr)) {
    return inferCheckTestExpr(st, expr, ctx, scope, level);
  }
  if (A.isSCheckExpr(expr)) {
    if (A.isABlank(expr.ann)) {
      return inferExpr(st, expr.expr, ctx, scope, level, expectedTy);
    }
    const target = resolveAnn(st, expr.ann, scope, level, ctx, false, true);
    const { iexpr: inner, ty: innerTy } = inferExpr(st, expr.expr, ctx, scope, level, target);
    constrainSub(st, innerTy, target, expr.l);
    return {
      iexpr: { tag: 'iascribe', expr: inner, targetTy: target, loc: expr.l },
      ty: target,
    };
  }
  if (A.isSOp(expr)) {
    checkNoMixedBinops(expr.l, expr.opL, expr.op, expr.left);
    checkNoMixedBinops(expr.l, expr.opL, expr.op, expr.right);
    const op = expr.op;
    if (op === 'op^') {
      return inferExpr(st, new A.SApp(expr.l, expr.right, [expr.left]), ctx, scope, level, expectedTy);
    }
    if (op === 'opand' || op === 'opor') {
      const chainNodes: A.SOp[] = [];
      let curLeft: A.Expr = expr;
      while (A.isSOp(curLeft) && curLeft.op === op) {
        checkNoMixedBinops(curLeft.l, curLeft.opL, op, curLeft.right);
        chainNodes.push(curLeft);
        curLeft = curLeft.left;
      }
      checkNoMixedBinops(chainNodes[chainNodes.length - 1].l, chainNodes[chainNodes.length - 1].opL, op, curLeft);
      const shortLogical = op === 'opand' ? 'and' : 'or';
      const { iexpr: firstIr, ty: firstTy } = inferExpr(st, curLeft, ctx, scope, level, ityBool);
      withDiagContext(st, `in '${shortLogical}' left operand`, () => constrainSub(st, firstTy, ityBool, curLeft.l));
      const operandIrs: { ir: IExpr; loc: Loc }[] = [{ ir: firstIr, loc: curLeft.l }];
      for (let i = chainNodes.length - 1; i >= 0; i--) {
        const cn = chainNodes[i];
        const { iexpr: rIr, ty: rTy } = inferExpr(st, cn.right, ctx, scope, level, ityBool);
        withDiagContext(st, `in '${shortLogical}' right operand`, () => constrainSub(st, rTy, ityBool, cn.right.l));
        operandIrs.push({ ir: rIr, loc: cn.l });
      }
      let accIr = operandIrs[operandIrs.length - 1].ir;
      for (let i = operandIrs.length - 2; i >= 0; i--) {
        const stepLoc = operandIrs[i + 1].loc;
        if (op === 'opand') {
          const falseLit: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: false }, ty: tyBool, loc: stepLoc };
          accIr = { tag: 'iif', cond: operandIrs[i].ir, thenBranch: accIr, elseBranch: falseLit, joinTy: ityBool, loc: stepLoc };
        } else {
          const trueLit: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: true }, ty: tyBool, loc: stepLoc };
          accIr = { tag: 'iif', cond: operandIrs[i].ir, thenBranch: trueLit, elseBranch: accIr, joinTy: ityBool, loc: stepLoc };
        }
      }
      return { iexpr: accIr, ty: ityBool };
    }
    if (op === 'op==' || op === 'op<>') {
      const negate = op === 'op<>';
      const { iexpr: lIr, ty: lTy } = inferExpr(st, expr.left, ctx, scope, level);
      const { iexpr: rIr, ty: rTy } = inferExpr(st, expr.right, ctx, scope, level);
      const dl = unfoldRefineAll(lTy);
      const dr = unfoldRefineAll(rTy);
      if ((dl.tag === 'str' || dl.tag === 'sing_str') && (dr.tag === 'str' || dr.tag === 'sing_str')) {
        const eqIr: IExpr = {
          tag: 'iprim',
          prim: 'str-equal',
          paramTys: [tyStr, tyStr],
          retTy: tyBool,
          args: [lIr, rIr],
          loc: expr.l,
        };
        return {
          iexpr: negate
            ? { tag: 'iprim', prim: 'bool-not', paramTys: [tyBool], retTy: tyBool, args: [eqIr], loc: expr.l }
            : eqIr,
          ty: ityBool,
        };
      }
      if (dl.tag === 'num' && dr.tag === 'num') {
        const eqIr: IExpr = {
          tag: 'iprim',
          prim: 'num-equal',
          paramTys: [tyNum, tyNum],
          retTy: tyBool,
          args: [lIr, rIr],
          loc: expr.l,
        };
        return {
          iexpr: negate
            ? { tag: 'iprim', prim: 'bool-not', paramTys: [tyBool], retTy: tyBool, args: [eqIr], loc: expr.l }
            : eqIr,
          ty: ityBool,
        };
      }
      if (dl.tag === 'bool' && dr.tag === 'bool') {
        const rSh = shiftIExprBvars(st, rIr, 1, 0);
        const bvL: IExpr = { tag: 'ibvar', idx: 1, ty: ityBool, loc: expr.l };
        const bvR: IExpr = { tag: 'ibvar', idx: 0, ty: ityBool, loc: expr.l };
        const notR: IExpr = {
          tag: 'iprim',
          prim: 'bool-not',
          paramTys: [tyBool],
          retTy: tyBool,
          args: [bvR],
          loc: expr.l,
        };
        const cmp: IExpr = negate
          ? { tag: 'iif', cond: bvL, thenBranch: notR, elseBranch: bvR, joinTy: ityBool, loc: expr.l }
          : { tag: 'iif', cond: bvL, thenBranch: bvR, elseBranch: notR, joinTy: ityBool, loc: expr.l };
        return {
          iexpr: {
            tag: 'ilet',
            ty: ityBool,
            val: lIr,
            body: { tag: 'ilet', ty: ityBool, val: rSh, body: cmp, loc: expr.l },
            loc: expr.l,
          },
          ty: ityBool,
        };
      }
      if (dl.tag === 'nothing' && dr.tag === 'nothing') {
        const ans: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: !negate }, ty: tyBool, loc: expr.l };
        return {
          iexpr: {
            tag: 'iseq',
            first: lIr,
            second: { tag: 'iseq', first: rIr, second: ans, loc: expr.l },
            loc: expr.l,
          },
          ty: ityBool,
        };
      }
      constrainSub(st, lTy, ityTop, expr.left.l);
      constrainSub(st, rTy, ityTop, expr.right.l);
      return {
        iexpr: {
          tag: 'iprim',
          prim: negate ? 'not-equal-always' : 'equal-always',
          paramTys: [tyTop, tyTop],
          retTy: tyBool,
          args: [lIr, rIr],
          loc: expr.l,
        },
        ty: ityBool,
      };
    }
    if (op === 'op<=>') {
      const { iexpr: lIr, ty: lTy } = inferExpr(st, expr.left, ctx, scope, level);
      const { iexpr: rIr, ty: rTy } = inferExpr(st, expr.right, ctx, scope, level);
      constrainSub(st, lTy, ityTop, expr.left.l);
      constrainSub(st, rTy, ityTop, expr.right.l);
      return {
        iexpr: {
          tag: 'iprim',
          prim: 'identical',
          paramTys: [tyTop, tyTop],
          retTy: tyBool,
          args: [lIr, rIr],
          loc: expr.l,
        },
        ty: ityBool,
      };
    }
    if (op === 'op=~') {
      const { iexpr: lIr, ty: lTy } = inferExpr(st, expr.left, ctx, scope, level);
      const { iexpr: rIr, ty: rTy } = inferExpr(st, expr.right, ctx, scope, level);
      constrainSub(st, lTy, ityTop, expr.left.l);
      constrainSub(st, rTy, ityTop, expr.right.l);
      return {
        iexpr: {
          tag: 'iprim',
          prim: 'equal-now',
          paramTys: [tyTop, tyTop],
          retTy: tyBool,
          args: [lIr, rIr],
          loc: expr.l,
        },
        ty: ityBool,
      };
    }

    if (op === 'op+' || op === 'op-' || op === 'op*' || op === 'op/') {
      const shortArith = op.substring(2);
      const primMap: Record<string, PrimName> = {
        'op+': 'num-add',
        'op-': 'num-sub',
        'op*': 'num-mul',
        'op/': 'num-div',
      };
      const prim = primMap[op];
      const chainNodes: A.SOp[] = [];
      let curLeft: A.Expr = expr;
      while (A.isSOp(curLeft) && curLeft.op === op) {
        checkNoMixedBinops(curLeft.l, curLeft.opL, op, curLeft.right);
        chainNodes.push(curLeft);
        curLeft = curLeft.left;
      }
      checkNoMixedBinops(chainNodes[chainNodes.length - 1].l, chainNodes[chainNodes.length - 1].opL, op, curLeft);
      const { iexpr: firstIr, ty: firstTy } = inferExpr(st, curLeft, ctx, scope, level, ityNum);
      withDiagContext(st, `in '${shortArith}' left operand`, () => constrainSub(st, firstTy, ityNum, curLeft.l));
      let accIr = firstIr;
      for (let i = chainNodes.length - 1; i >= 0; i--) {
        const cn = chainNodes[i];
        const { iexpr: rIr, ty: rTy } = inferExpr(st, cn.right, ctx, scope, level, ityNum);
        withDiagContext(st, `in '${shortArith}' right operand`, () => constrainSub(st, rTy, ityNum, cn.right.l));
        accIr = {
          tag: 'iprim',
          prim,
          paramTys: [tyNum, tyNum],
          retTy: tyNum,
          args: [accIr, rIr],
          loc: cn.l,
        };
      }
      return { iexpr: accIr, ty: ityNum };
    }
    if (op === 'op<' || op === 'op<=' || op === 'op>' || op === 'op>=') {
      const shortCmp = op.substring(2) as '<' | '<=' | '>' | '>=';
      const { iexpr: lIr, ty: lTy } = inferExpr(st, expr.left, ctx, scope, level, ityNum);
      withDiagContext(st, `in '${shortCmp}' left operand`, () => constrainSub(st, lTy, ityNum, expr.left.l));
      const { iexpr: rIr, ty: rTy } = inferExpr(st, expr.right, ctx, scope, level, ityNum);
      withDiagContext(st, `in '${shortCmp}' right operand`, () => constrainSub(st, rTy, ityNum, expr.right.l));
      const numPrimMap: Record<'<' | '<=' | '>' | '>=', PrimName> = {
        '<': 'num-lt',
        '<=': 'num-le',
        '>': 'num-gt',
        '>=': 'num-ge',
      };
      return {
        iexpr: {
          tag: 'iprim',
          prim: numPrimMap[shortCmp],
          paramTys: [tyNum, tyNum],
          retTy: tyBool,
          args: [lIr, rIr],
          loc: expr.l,
        },
        ty: ityBool,
      };
    }
    throw new StaticCompileError('well-formed', `Unsupported operator '${op}' in Phase 3`, expr.l);
  }
  if (A.isSIf(expr)) {
    if (expr.branches.length < 2) {
      throw new StaticCompileError('well-formed', 'if expression requires an else: branch (use when for one-armed conditionals)', expr.l);
    }
    const noMatchElse: IExpr = {
      tag: 'iraise',
      expr: {
        tag: 'iascribe',
        expr: { tag: 'ilit', lit: { tag: 'str', val: 'if: no matching branch' }, ty: tySingStr(colKeyLit('if: no matching branch')), loc: expr.l },
        targetTy: ityStr,
        loc: expr.l,
      },
      loc: expr.l,
    };
    return inferBranchesWithIElse(st, expr.l, expr.branches, noMatchElse, ityBot, ctx, scope, level, expectedTy);
  }
  if (A.isSIfElse(expr)) {
    return inferBranches(st, expr.l, expr.branches, expr._else, ctx, scope, level, expectedTy);
  }
  if (A.isSIfPipe(expr)) {
    const noMatchElse: IExpr = {
      tag: 'iraise',
      expr: {
        tag: 'iascribe',
        expr: { tag: 'ilit', lit: { tag: 'str', val: 'ask: no matching branch' }, ty: tySingStr(colKeyLit('ask: no matching branch')), loc: expr.l },
        targetTy: ityStr,
        loc: expr.l,
      },
      loc: expr.l,
    };
    return inferBranchesWithIElse(st, expr.l, expr.branches, noMatchElse, ityBot, ctx, scope, level, expectedTy);
  }
  if (A.isSIfPipeElse(expr)) {
    return inferBranches(st, expr.l, expr.branches, expr._else, ctx, scope, level, expectedTy);
  }
  if (A.isSWhen(expr)) {
    const { iexpr: condIr, ty: condTy } = inferExpr(st, expr.test, ctx, scope, level, ityBool);
    withDiagContext(st, "in 'when' condition", () => constrainSub(st, condTy, ityBool, expr.test.l));
    const { iexpr: bodyIr } = inferExpr(st, expr.block, ctx, scope, level);
    const nothingIr: IExpr = { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc: expr.l };
    const thenSeq: IExpr = { tag: 'iseq', first: bodyIr, second: nothingIr, loc: expr.l };
    return {
      iexpr: { tag: 'iif', cond: condIr, thenBranch: thenSeq, elseBranch: nothingIr, joinTy: ityNothing, loc: expr.l },
      ty: ityNothing,
    };
  }
  if (A.isSApp(expr)) {
    const fnUnwrapped = unwrapParens(expr._fun);
    if (isTroveExportedCtor(st, fnUnwrapped, 'tables', 'table-from-column', ctx, scope) && expr.args.length === 2) {
      const maybeStatic = tryInferStaticTableFromColumn(st, expr.l, expr.args, ctx, scope, level);
      if (maybeStatic !== undefined) return maybeStatic;
    }
    if (A.isSApp(fnUnwrapped) && fnUnwrapped.args.length === 1 && expr.args.length === 2) {
      const innerFn = unwrapParens(fnUnwrapped._fun);
      if (A.isSId(innerFn) && !A.isSUnderscore(innerFn.id)) {
        const wb = isUnshadowedBuiltin(st, innerFn.id.toname(), ctx, scope);
        if (wb !== undefined && wb.kind === 'within' && wb.elemTy.tag === 'top') {
          const tolAst = fnUnwrapped.args[0];
          const { iexpr: tolIr, ty: tolTy } = inferExpr(st, tolAst, ctx, scope, level, ityNum);
          constrainSub(st, tolTy, ityNum, tolAst.l);
          const checkedTol: IExpr = {
            tag: 'iprim',
            prim: 'check-non-neg-tol',
            paramTys: [tyNum],
            retTy: tyNum,
            args: [tolIr],
            loc: fnUnwrapped.l,
          };
          const { iexpr: a0Ir, ty: a0Ty } = inferExpr(st, expr.args[0], ctx, scope, level);
          const { iexpr: a1Ir, ty: a1Ty } = inferExpr(st, expr.args[1], ctx, scope, level);
          constrainSub(st, a0Ty, ityTop, expr.args[0].l);
          constrainSub(st, a1Ty, ityTop, expr.args[1].l);
          return {
            iexpr: {
              tag: 'iprim',
              prim: wb.prim3,
              paramTys: [tyNum, tyTop, tyTop],
              retTy: tyBool,
              args: [checkedTol, a0Ir, a1Ir],
              loc: expr.l,
            },
            ty: ityBool,
          };
        }
      }
    }
    if (A.isSId(fnUnwrapped) && !A.isSUnderscore(fnUnwrapped.id)) {
      const bEntry = isUnshadowedBuiltin(st, fnUnwrapped.id.toname(), ctx, scope);
      if (bEntry !== undefined) {
        return inferBuiltinCall(st, expr.l, fnUnwrapped.id.toname(), bEntry, expr.args, ctx, scope, level);
      }
    }
    if (A.isSDot(fnUnwrapped)) {
      return inferDotAccess(st, 
        expr.l,
        fnUnwrapped.obj,
        fnUnwrapped.field,
        undefined,
        expr.args,
        ctx,
        scope,
        level,
        expectedTy
      );
    }
    if (A.isSInstantiate(fnUnwrapped)) {
      const inner = unwrapParens(fnUnwrapped.expr);
      if (A.isSDot(inner)) {
        const explicitTyArgs = fnUnwrapped.params.map((p) => resolveAnn(st, p, scope, level, ctx, false, false));
        return inferDotAccess(st, 
          expr.l,
          inner.obj,
          inner.field,
          explicitTyArgs,
          expr.args,
          ctx,
          scope,
          level,
          expectedTy
        );
      }
    }
    const { iexpr: fnIr, ty: fnTy } = inferExpr(st, expr._fun, ctx, scope, level);
    let directCalleeName: string | undefined = undefined;
    if (A.isSId(fnUnwrapped) && !A.isSUnderscore(fnUnwrapped.id)) {
      directCalleeName = fnUnwrapped.id.toname();
    } else if (A.isSInstantiate(fnUnwrapped)) {
      const instInner = unwrapParens(fnUnwrapped.expr);
      if (A.isSId(instInner) && !A.isSUnderscore(instInner.id)) {
        directCalleeName = instInner.id.toname();
      }
    }
    return finishAppOnInferredFn(st, expr.l, fnIr, fnTy, expr.args, ctx, scope, level, expectedTy, directCalleeName);
  }

  const uExprAs: unknown = expr;
  if (isSAs(uExprAs)) {
    const expr = uExprAs;
    const rawTarget = resolveAnn(st, expr.ann, scope, level, ctx, false, true);
    const targetTy = deref(rawTarget);
    if (targetTy.tag === 'skolem') {
      throw new StaticTypeError(
        `Cannot cast with 'as' to type parameter '${targetTy.name}'; 'as' requires a 'refine' type`,
        expr.l
      );
    }
    if (targetTy.tag !== 'refine') {
      if (ityContainsRefine(targetTy)) {
        throw new StaticTypeError(
          `'as' only checks a top-level 'refine' type, not container type ${formatITyForUser(st, targetTy)} (cast individual elements instead)`,
          expr.l
        );
      }
      throw new StaticTypeError(
        `'as' requires a 'refine' type, got ${formatITyForUser(st, targetTy)} (use ':: ${formatITyForUser(st, targetTy)}' for static type annotations)`,
        expr.l
      );
    }
    const { chain, rootBase } = collectRefineChainTopDown(targetTy);
    const inner = inferExpr(st, expr.expr, ctx, scope, level, rootBase);
    let curIr = inner.iexpr;
    let innerTy = deref(inner.ty);
    if (
      innerTy.tag === 'forall_skolem' ||
      innerTy.tag === 'forall_db' ||
      innerTy.tag === 'forall_key_skolem' ||
      innerTy.tag === 'forall_key_db' ||
      innerTy.tag === 'forall_row_skolem' ||
      innerTy.tag === 'forall_row_db'
    ) {
      const inst = instantiateFieldForallIfNeeded(st, curIr, innerTy, '<expr>', undefined, level, expr.expr.l);
      curIr = inst.ir;
      innerTy = deref(inst.ty);
    }
    if (innerTy.tag === 'bot') {
      return { iexpr: curIr, ty: targetTy };
    }
    const matchedAnc = findRefineAncestor(innerTy, targetTy.refineId);
    if (
      matchedAnc !== undefined &&
      matchedAnc.valArgs.length === targetTy.valArgs.length &&
      matchedAnc.valArgs.every((va, j) => sameValIndex(va, targetTy.valArgs[j]))
    ) {
      constrainSub(st, innerTy, targetTy, expr.l);
      st.recordedAsCasts.push({
        loc: expr.l,
        kind: 'elided',
        refineName: formatITyForUser(st, targetTy),
        fromTypeText: formatITyForUser(st, innerTy),
        toTypeText: formatITyForUser(st, targetTy),
      });
      return { iexpr: curIr, ty: targetTy };
    }

    let stepsBottomUp = chain.slice().reverse();
    let startBaseTy = rootBase;
    if (innerTy.tag === 'refine') {
      for (let i = 1; i < chain.length; i++) {
        const anc = findRefineAncestor(innerTy, chain[i].refineId);
        if (
          anc !== undefined &&
          chain[i].valArgs.length === anc.valArgs.length &&
          chain[i].valArgs.every((va, j) => sameValIndex(va, anc.valArgs[j]))
        ) {
          constrainSub(st, innerTy, chain[i], expr.expr.l);
          startBaseTy = chain[i];
          stepsBottomUp = chain.slice(0, i).reverse();
          break;
        }
      }
    }
    if (startBaseTy === rootBase) {
      constrainSub(st, innerTy, rootBase, expr.expr.l);
    }
    let prevStepTy: ITy = innerTy;
    for (const stepR of stepsBottomUp) {
      const castRecordIdx = st.recordedAsCasts.length;
      st.recordedAsCasts.push({
        loc: expr.l,
        kind: 'explicit',
        refineName: formatITyForUser(st, stepR),
        fromTypeText: formatITyForUser(st, prevStepTy),
        toTypeText: formatITyForUser(st, stepR),
      });
      curIr = buildRefineCheckIExpr(st, stepR, prevStepTy, curIr, ctx, level, expr.l, {
        castRecordIdx,
        stepCountForCast: 1,
      });
      prevStepTy = stepR;
    }
    return { iexpr: curIr, ty: targetTy };
  }

  if (A.isSNewtype(expr)) {
    throw new StaticCompileError(
      'unsupported-newtype',
      "'newtype' is not supported in Static Pyret; use a 'data' definition instead",
      expr.l
    );
  }

  throw new StaticCompileError('well-formed', `Unsupported construct '${expr.$name}' in Static Pyret Phase 3`, (expr as any).l ?? dummyLoc);
}

const EQUALITY_PRIM_TO_DRIVER: ReadonlyMap<string, string> = new Map([
  ['equal-always', '_sp-eq-always'],
  ['not-equal-always', '_sp-not-eq-always'],
  ['equal-now', '_sp-eq-now'],
  ['roughly-equal', '_sp-roughly-eq'],
  ['roughly-equal-now', '_sp-roughly-eq-now'],
]);

const WITHIN_PRIM3_TO_CURRIED_DRIVER: ReadonlyMap<string, string> = new Map([
  ['within3', '_sp-within'],
  ['within-now3', '_sp-within-now'],
  ['within-abs3', '_sp-within-abs'],
  ['within-abs-now3', '_sp-within-abs-now'],
  ['within-rel3', '_sp-within-rel'],
  ['within-rel-now3', '_sp-within-rel-now'],
]);

export function resolveEqualityCoreAdtIds(
  st: InferContext,
  loc: Loc
): { readonly eqStepAdtId: number; readonly eqResAdtId: number; readonly eqModeAdtId: number } {
  let eqStepAdtId: number | undefined = undefined;
  let eqResAdtId: number | undefined = undefined;
  let eqModeAdtId: number | undefined = undefined;
  const eqMod =
    getLoadedTroveWithDep(st, 'equality') ??
    (!st.compilingTroveSet.has('equality') ? compileTroveModule(st, 'equality', loc) : undefined);
  if (eqMod !== undefined) {
    eqStepAdtId = eqMod.adts.get('_EqStep');
    eqResAdtId = eqMod.adts.get('EqualityResult');
    eqModeAdtId = eqMod.adts.get('EqualityMode');
  }
  if (eqStepAdtId === undefined || eqResAdtId === undefined || eqModeAdtId === undefined) {
    for (let i = 0; i < st.adts.length; i++) {
      const am = st.adts[i];
      if (
        eqStepAdtId === undefined &&
        am.name === '_EqStep' &&
        am.paramIds.length === 0 &&
        am.variants.length === 3 &&
        am.variants[0].name === '_eq-step-done' &&
        am.variants[0].fields.length === 1 &&
        am.variants[1].name === '_eq-step-children' &&
        am.variants[1].fields.length === 4 &&
        am.variants[2].name === '_eq-step-hook' &&
        am.variants[2].fields.length === 1
      ) {
        eqStepAdtId = am.adtId;
      } else if (
        eqResAdtId === undefined &&
        am.name === 'EqualityResult' &&
        am.paramIds.length === 0 &&
        am.variants.length === 3 &&
        am.variants[0].name === 'Equal' &&
        am.variants[1].name === 'NotEqual' &&
        am.variants[2].name === 'Unknown'
      ) {
        eqResAdtId = am.adtId;
      } else if (
        eqModeAdtId === undefined &&
        am.name === 'EqualityMode' &&
        am.paramIds.length === 0 &&
        am.variants.length === 2 &&
        am.variants[0].name === 'EqualAlways' &&
        am.variants[1].name === 'EqualNow'
      ) {
        eqModeAdtId = am.adtId;
      }
    }
  }
  if (eqStepAdtId === undefined || eqResAdtId === undefined || eqModeAdtId === undefined) {
    throw new StaticTypeError(
      "Missing '_EqStep' / 'EqualityResult' / 'EqualityMode' from 'equality'",
      loc
    );
  }
  return { eqStepAdtId, eqResAdtId, eqModeAdtId };
}

export function lookupEqualityDriverDefIdx(st: InferContext, driverName: string, loc: Loc): number {
  const eqMod =
    getLoadedTroveWithDep(st, 'equality') ??
    (!st.compilingTroveSet.has('equality') ? compileTroveModule(st, 'equality', loc) : undefined);
  if (eqMod !== undefined) {
    const ref = eqMod.values.get(driverName);
    if (ref !== undefined && ref.kind !== 'internal-prim') {
      return ref.defIdx;
    }
  }
  for (let i = st.pendingDefs.length - 1; i >= 0; i--) {
    const slot = st.pendingDefs[i];
    if (
      (slot.slotKind === 'def' || slot.slotKind === 'val' || slot.slotKind === 'exact-val') &&
      slot.name === driverName
    ) {
      return i;
    }
  }
  throw new StaticTypeError(`Missing equality driver '${driverName}' from 'equality'`, loc);
}

export function elaborateBuiltinValueInContext(
  st: InferContext,
  entry: BuiltinEntry,
  loc: Loc
): { readonly iexpr: IExpr; readonly ty: ITy } {
  if (entry.kind === 'prim') {
    const driverName = EQUALITY_PRIM_TO_DRIVER.get(entry.prim);
    if (driverName !== undefined) {
      const defIdx = lookupEqualityDriverDefIdx(st, driverName, loc);
      const fnTy = ityArrow([ityTop, ityTop], ityBool);
      return {
        iexpr: { tag: 'igvar', idx: defIdx, ty: fnTy, capturedArity: 0, loc },
        ty: fnTy,
      };
    }
  } else if (entry.kind === 'within' && entry.elemTy.tag === 'top') {
    const driverName = WITHIN_PRIM3_TO_CURRIED_DRIVER.get(entry.prim3);
    if (driverName !== undefined) {
      const defIdx = lookupEqualityDriverDefIdx(st, driverName, loc);
      const fnTy = ityArrow([ityNum], ityArrow([ityTop, ityTop], ityBool));
      return {
        iexpr: { tag: 'igvar', idx: defIdx, ty: fnTy, capturedArity: 0, loc },
        ty: fnTy,
      };
    }
  }
  const elab = elaborateBuiltinValue(entry, loc);
  return {
    iexpr: { tag: 'iconst', expr: elab.expr, ty: elab.ty },
    ty: tyToITy(elab.ty),
  };
}

export function inferBuiltinCall(st: InferContext, 
  loc: Loc,
  name: string,
  entry: BuiltinEntry,
  args: readonly A.Expr[],
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number
): { iexpr: IExpr; ty: ITy } {
  switch (entry.kind) {
    case 'nothing':
    case 'raw-array-ctor':
      throw new StaticTypeError(`Cannot call non-function builtin '${name}'`, loc);
    case 'eq-step': {
      if (args.length !== 5) {
        throw new StaticTypeError(`Builtin '${name}' expects 5 arguments, got ${args.length}`, loc);
      }
      const paramITys: readonly ITy[] = [ityTop, ityTop, ityBool, ityNum, ityNum];
      const argIrs: IExpr[] = [];
      for (let i = 0; i < 5; i++) {
        const pITy = paramITys[i];
        const { iexpr: aIr, ty: aTy } = inferExpr(st, args[i], ctx, scope, level, pITy);
        constrainSub(st, aTy, pITy, args[i].l);
        argIrs.push(aIr);
      }
      const { eqStepAdtId, eqResAdtId, eqModeAdtId } = resolveEqualityCoreAdtIds(st, loc);
      return {
        iexpr: {
          tag: 'ieq_step',
          eqStepAdtId,
          eqResAdtId,
          eqModeAdtId,
          args: argIrs,
          loc,
        },
        ty: makeAdtITy(st, eqStepAdtId, []),
      };
    }
    case 'prim': {
      const expectedArity = entry.sig.params.length;
      if (args.length !== expectedArity) {
        throw new StaticTypeError(
          `Builtin '${name}' expects ${expectedArity} argument(s), got ${args.length}`,
          loc
        );
      }
      const argIrs: IExpr[] = [];
      for (let i = 0; i < args.length; i++) {
        const pITy = tyToITy(entry.sig.params[i]);
        const { iexpr: aIr, ty: aTy } = inferExpr(st, args[i], ctx, scope, level, pITy);
        constrainSub(st, aTy, pITy, args[i].l);
        argIrs.push(aIr);
      }
      return {
        iexpr: {
          tag: 'iprim',
          prim: entry.prim,
          paramTys: entry.sig.params,
          retTy: entry.sig.ret,
          args: argIrs,
          loc,
        },
        ty: tyToITy(entry.sig.ret),
      };
    }
    case 'try-catch': {
      if (args.length !== 2) {
        throw new StaticTypeError(`Builtin '${name}' expects 2 arguments, got ${args.length}`, loc);
      }
      const outTy = freshUVar(st, level);
      const expThunkTy = ityArrow([], outTy);
      const expHandlerTy = ityArrow([ityStr, ityTop], outTy);
      const { iexpr: thunkIr, ty: thunkTy } = inferExpr(st, args[0], ctx, scope, level, expThunkTy);
      constrainSub(st, thunkTy, expThunkTy, args[0].l);
      const { iexpr: handlerIr, ty: handlerTy } = inferExpr(st, args[1], ctx, scope, level, expHandlerTy);
      constrainSub(st, handlerTy, expHandlerTy, args[1].l);
      const bThunk: IExpr = { tag: 'ibvar', idx: 1, ty: expThunkTy, loc };
      const bHandler: IExpr = { tag: 'ibvar', idx: 0, ty: expHandlerTy, loc };
      const bodyCall: IExpr = {
        tag: 'iapp',
        fn: bThunk,
        fnParamTys: [],
        fnRetTy: outTy,
        args: [],
        loc,
      };
      const tryExpr: IExpr = {
        tag: 'itry_catch',
        body: bodyCall,
        handler: bHandler,
        resTy: outTy,
        loc,
      };
      return {
        iexpr: {
          tag: 'ilet',
          ty: expThunkTy,
          val: thunkIr,
          body: {
            tag: 'ilet',
            ty: expHandlerTy,
            val: shiftIExprBvars(st, handlerIr, 1, 0),
            body: tryExpr,
            loc,
          },
          loc,
        },
        ty: outTy,
      };
    }
    case 'table-empty-from-row': {
      if (args.length !== 1) {
        throw new StaticTypeError(`Builtin '${name}' expects 1 argument, got ${args.length}`, loc);
      }
      const { iexpr: rIr, ty: rTy } = inferExpr(st, args[0], ctx, scope, level);
      const dRow = deref(rTy);
      if (dRow.tag !== 'row') {
        throw new StaticTypeError(`Builtin '${name}' expects a Row argument`, args[0].l);
      }
      const nsRow = normalizeISchema(dRow.schema);
      const tblTy = ityTable({ entries: nsRow.entries, tail: nsRow.tail, ordered: false });
      return {
        iexpr: { tag: 'itable_empty_from_row', row: rIr, rowTy: dRow, resTy: tblTy, loc },
        ty: tblTy,
      };
    }
    case 'raise': {
      if (args.length !== 1) {
        throw new StaticTypeError(`Builtin 'raise' expects 1 argument, got ${args.length}`, loc);
      }
      const { iexpr: aIr, ty: aTy } = inferExpr(st, args[0], ctx, scope, level);
      constrainSub(st, aTy, ityTop, args[0].l);
      return {
        iexpr: { tag: 'iraise', expr: aIr, loc },
        ty: ityBot,
      };
    }
    case 'print':
    case 'display': {
      if (args.length !== 1) {
        throw new StaticTypeError(`Builtin '${name}' expects 1 argument, got ${args.length}`, loc);
      }
      const { iexpr: aIr, ty: aTy } = inferExpr(st, args[0], ctx, scope, level);
      constrainSub(st, aTy, ityTop, args[0].l);
      const bvar0: IExpr = { tag: 'ibvar', idx: 0, ty: aTy, loc };
      const printArg: IExpr = { tag: 'iascribe', expr: bvar0, targetTy: ityTop, loc };
      const printPrim: IExpr = {
        tag: 'iprim',
        prim: entry.kind === 'display' ? 'display-val' : 'print-val',
        paramTys: [tyTop],
        retTy: tyNothing,
        args: [printArg],
        loc,
      };
      return {
        iexpr: {
          tag: 'ilet',
          ty: aTy,
          val: aIr,
          body: { tag: 'iseq', first: printPrim, second: bvar0, loc },
          loc,
        },
        ty: aTy,
      };
    }
    case 'within': {
      if (args.length !== 1) {
        throw new StaticTypeError(`Builtin '${name}' expects 1 tolerance argument, got ${args.length}`, loc);
      }
      const { iexpr: tolIr, ty: tolTy } = inferExpr(st, args[0], ctx, scope, level, ityNum);
      constrainSub(st, tolTy, ityNum, args[0].l);
      if (entry.elemTy.tag === 'top') {
        const driverName = WITHIN_PRIM3_TO_CURRIED_DRIVER.get(entry.prim3);
        if (driverName !== undefined) {
          const defIdx = lookupEqualityDriverDefIdx(st, driverName, loc);
          const retITy = ityArrow([ityTop, ityTop], ityBool);
          const fnITy = ityArrow([ityNum], retITy);
          return {
            iexpr: {
              tag: 'iapp',
              fn: { tag: 'igvar', idx: defIdx, ty: fnITy, capturedArity: 0, loc },
              fnParamTys: [ityNum],
              fnRetTy: retITy,
              args: [tolIr],
              loc,
            },
            ty: retITy,
          };
        }
      }
      const checkedTol: IExpr = {
        tag: 'iprim',
        prim: 'check-non-neg-tol',
        paramTys: [tyNum],
        retTy: tyNum,
        args: [tolIr],
        loc,
      };
      const innerLam: Expr = {
        tag: 'lam',
        params: [entry.elemTy, entry.elemTy],
        body: {
          tag: 'prim',
          prim: entry.prim3,
          args: [
            { tag: 'bvar', idx: 2, loc },
            { tag: 'bvar', idx: 0, loc },
            { tag: 'bvar', idx: 1, loc },
          ],
          loc,
        },
        loc,
      };
      const retFnTy = tyArrow([entry.elemTy, entry.elemTy], tyBool);
      return {
        iexpr: {
          tag: 'ilet',
          ty: ityNum,
          val: checkedTol,
          body: { tag: 'iconst', expr: innerLam, ty: retFnTy },
          loc,
        },
        ty: tyToITy(retFnTy),
      };
    }
    case 'poly-cmp': {
      if (args.length !== 2) {
        throw new StaticTypeError(`Builtin '${name}' expects 2 arguments, got ${args.length}`, loc);
      }
      const { iexpr: lIr, ty: lTy } = inferExpr(st, args[0], ctx, scope, level);
      const rHint = deref(lTy).tag === 'sing_str' ? ityStr : deref(lTy).tag === 'uvar' ? undefined : lTy;
      const { iexpr: rIr, ty: rTy } = inferExpr(st, args[1], ctx, scope, level, rHint);
      joinSurfaceBranchList(
        st,
        [
          { ty: lTy, loc: args[0].l },
          { ty: rTy, loc: args[1].l },
        ],
        scope,
        undefined,
        loc
      );
      return {
        iexpr: {
          tag: 'iprim',
          prim: entry.prim,
          paramTys: [tyTop, tyTop],
          retTy: tyBool,
          args: [
            { tag: 'iascribe', expr: lIr, targetTy: ityTop, loc: args[0].l },
            { tag: 'iascribe', expr: rIr, targetTy: ityTop, loc: args[1].l },
          ],
          loc,
        },
        ty: ityBool,
      };
    }
    case 'poly-store': {
      switch (entry.op) {
        case 'ref-get': {
          if (args.length !== 1) {
            throw new StaticTypeError(`Builtin 'ref-get' expects 1 argument, got ${args.length}`, loc);
          }
          const elemTy = freshUVar(st, level);
          const expRefTy = ityRef(elemTy);
          const { iexpr: rIr, ty: rTy } = inferExpr(st, args[0], ctx, scope, level, expRefTy);
          constrainSub(st, rTy, expRefTy, args[0].l);
          return {
            iexpr: { tag: 'ideref', ref: rIr, elemTy, loc },
            ty: elemTy,
          };
        }
        case 'ref-set': {
          if (args.length !== 2) {
            throw new StaticTypeError(`Builtin 'ref-set' expects 2 arguments, got ${args.length}`, loc);
          }
          const elemTy = freshUVar(st, level);
          const expRefTy = ityRef(elemTy);
          const { iexpr: rIr, ty: rTy } = inferExpr(st, args[0], ctx, scope, level, expRefTy);
          constrainSub(st, rTy, expRefTy, args[0].l);
          const { iexpr: vIr, ty: vTy } = inferExpr(st, args[1], ctx, scope, level, elemTy);
          constrainSub(st, vTy, elemTy, args[1].l);
          return {
            iexpr: { tag: 'iset_ref', ref: rIr, elemTy, val: vIr, loc },
            ty: ityNothing,
          };
        }
        case 'raw-array-of': {
          if (args.length !== 2) {
            throw new StaticTypeError(`Builtin 'raw-array-of' expects 2 arguments, got ${args.length}`, loc);
          }
          const { iexpr: initIr, ty: initTy } = inferExpr(st, args[0], ctx, scope, level);
          const elemTy = deref(initTy).tag === 'sing_str' ? ityStr : initTy;
          const { iexpr: cntIr, ty: cntTy } = inferExpr(st, args[1], ctx, scope, level, ityNum);
          constrainSub(st, cntTy, ityNum, args[1].l);
          return {
            iexpr: { tag: 'iraw_array_of', elemTy, init: initIr, count: cntIr, loc },
            ty: ityRawArray(elemTy),
          };
        }
        case 'raw-array-get': {
          if (args.length !== 2) {
            throw new StaticTypeError(`Builtin 'raw-array-get' expects 2 arguments, got ${args.length}`, loc);
          }
          const elemTy = freshUVar(st, level);
          const expArrTy = ityRawArray(elemTy);
          const { iexpr: aIr, ty: aTy } = inferExpr(st, args[0], ctx, scope, level, expArrTy);
          constrainSub(st, aTy, expArrTy, args[0].l);
          const { iexpr: iIr, ty: iTy } = inferExpr(st, args[1], ctx, scope, level, ityNum);
          constrainSub(st, iTy, ityNum, args[1].l);
          return {
            iexpr: { tag: 'iraw_array_get', arr: aIr, elemTy, idx: iIr, loc },
            ty: elemTy,
          };
        }
        case 'raw-array-set': {
          if (args.length !== 3) {
            throw new StaticTypeError(`Builtin 'raw-array-set' expects 3 arguments, got ${args.length}`, loc);
          }
          const elemTy = freshUVar(st, level);
          const expArrTy = ityRawArray(elemTy);
          const { iexpr: aIr, ty: aTy } = inferExpr(st, args[0], ctx, scope, level, expArrTy);
          constrainSub(st, aTy, expArrTy, args[0].l);
          const { iexpr: iIr, ty: iTy } = inferExpr(st, args[1], ctx, scope, level, ityNum);
          constrainSub(st, iTy, ityNum, args[1].l);
          const { iexpr: vIr, ty: vTy } = inferExpr(st, args[2], ctx, scope, level, elemTy);
          constrainSub(st, vTy, elemTy, args[2].l);
          return {
            iexpr: { tag: 'iraw_array_set', arr: aIr, elemTy, idx: iIr, val: vIr, loc },
            ty: expArrTy,
          };
        }
        case 'raw-array-length': {
          if (args.length !== 1) {
            throw new StaticTypeError(`Builtin 'raw-array-length' expects 1 argument, got ${args.length}`, loc);
          }
          const elemTy = freshUVar(st, level);
          const expArrTy = ityRawArray(elemTy);
          const { iexpr: aIr, ty: aTy } = inferExpr(st, args[0], ctx, scope, level, expArrTy);
          constrainSub(st, aTy, expArrTy, args[0].l);
          return {
            iexpr: { tag: 'iraw_array_len', arr: aIr, elemTy, loc },
            ty: ityNum,
          };
        }
      }
    }
  }
}

export function groundTagKey(tag: GroundTag): string {
  return tag.kind === 'adt0' ? `adt0:${tag.adtId}` : tag.kind;
}

export function narrowTargetITy(st: InferContext, tag: GroundTag): ITy {
  if (tag.kind === 'num') return ityNum;
  if (tag.kind === 'str') return ityStr;
  if (tag.kind === 'bool') return ityBool;
  if (tag.kind === 'nothing') return ityNothing;
  return makeAdtITy(st, tag.adtId, []);
}

export function collectGroundUnionTags(t0: ITy, out: Map<string, GroundTag>): boolean {
  const t = deref(t0);
  if (t.tag === 'num') {
    out.set('num', { kind: 'num' });
    return true;
  }
  if (t.tag === 'str' || t.tag === 'sing_str') {
    out.set('str', { kind: 'str' });
    return true;
  }
  if (t.tag === 'bool') {
    out.set('bool', { kind: 'bool' });
    return true;
  }
  if (t.tag === 'nothing') {
    out.set('nothing', { kind: 'nothing' });
    return true;
  }
  if (t.tag === 'data') {
    if (t.args.length !== 0) return false;
    const g: GroundTag = { kind: 'adt0', adtId: t.adtId };
    out.set(groundTagKey(g), g);
    return true;
  }
  if (t.tag === 'bot') {
    return true;
  }
  if (t.tag === 'union') {
    return collectGroundUnionTags(t.left, out) && collectGroundUnionTags(t.right, out);
  }
  return false;
}

export function buildPureNarrowedIr(tag: GroundTag, locIdx: number, origTy: ITy, loc: Loc): IExpr {
  const origBvar: IExpr = { tag: 'ibvar', idx: locIdx, ty: origTy, loc };
  const unreachableElse: IExpr = {
    tag: 'iraise',
    expr: { tag: 'ilit', lit: { tag: 'str', val: 'unreachable ground tag narrowing' }, ty: tyStr, loc },
    loc,
  };
  return {
    tag: 'ias_tag',
    groundTag: tag,
    scrut: origBvar,
    elseBranch: unreachableElse,
    loc,
  };
}

export function resolveGroundAdtPredDefIdx(st: InferContext, 
  defIdx: number
): { readonly adtId: number; readonly excludesAll: boolean } | undefined {
  for (let i = 0; i < st.adts.length; i++) {
    const meta = st.adts[i];
    if (meta.paramIds.length !== 0 || meta.variants.length === 0) continue;
    if (meta.isAdtDefIdx === defIdx) {
      return { adtId: meta.adtId, excludesAll: true };
    }
    for (let v = 0; v < meta.variantPredDefIdxs.length; v++) {
      if (meta.variantPredDefIdxs[v] === defIdx) {
        return { adtId: meta.adtId, excludesAll: meta.variants.length === 1 };
      }
    }
  }
  return undefined;
}

export function tryDetectNarrowingTest(st: InferContext, 
  testAst: A.Expr,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv
): { varName: string; locIdx: number; origTy: ITy; kind: GroundTag; targetTy: ITy; excludesAll: boolean } | undefined {
  const u = unwrapParens(testAst);
  if (!A.isSApp(u) || u.args.length !== 1) return undefined;
  const argUnw = unwrapParens(u.args[0]);
  if (!A.isSId(argUnw) || A.isSUnderscore(argUnw.id)) return undefined;
  const varName = argUnw.id.toname();
  const locHit = lookupLocal(varName, ctx);
  if (!locHit || locHit.refKind !== undefined || locHit.scheme.binders.length > 0) return undefined;
  const dOrig = deref(locHit.scheme.bodyTy);
  if (dOrig.tag !== 'top' && dOrig.tag !== 'union') return undefined;

  const fnUnw = unwrapParens(u._fun);
  if (A.isSId(fnUnw) && !A.isSUnderscore(fnUnw.id)) {
    const fnName = fnUnw.id.toname();
    if (lookupLocal(fnName, ctx) !== undefined) return undefined;
    const bHit = isUnshadowedBuiltin(st, fnName, ctx, scope);
    if (bHit !== undefined) {
      if (fnName === 'is-number') {
        return { varName, locIdx: locHit.idx, origTy: locHit.scheme.bodyTy, kind: { kind: 'num' }, targetTy: ityNum, excludesAll: true };
      }
      if (fnName === 'is-string') {
        return { varName, locIdx: locHit.idx, origTy: locHit.scheme.bodyTy, kind: { kind: 'str' }, targetTy: ityStr, excludesAll: true };
      }
      if (fnName === 'is-boolean') {
        return { varName, locIdx: locHit.idx, origTy: locHit.scheme.bodyTy, kind: { kind: 'bool' }, targetTy: ityBool, excludesAll: true };
      }
      if (fnName === 'is-nothing') {
        return { varName, locIdx: locHit.idx, origTy: locHit.scheme.bodyTy, kind: { kind: 'nothing' }, targetTy: ityNothing, excludesAll: true };
      }
      return undefined;
    }
    const scopedVal = scope.values.get(fnName);
    if (scopedVal === undefined) {
      return undefined;
    }
    if (scopedVal.kind === 'def') {
      const adtHit = resolveGroundAdtPredDefIdx(st, scopedVal.defIdx);
      if (adtHit !== undefined) {
        const g: GroundTag = { kind: 'adt0', adtId: adtHit.adtId };
        return {
          varName,
          locIdx: locHit.idx,
          origTy: locHit.scheme.bodyTy,
          kind: g,
          targetTy: makeAdtITy(st, adtHit.adtId, []),
          excludesAll: adtHit.excludesAll,
        };
      }
    }
    return undefined;
  }
  if (A.isSDot(fnUnw)) {
    const objUnw = unwrapParens(fnUnw.obj);
    if (!A.isSId(objUnw) || A.isSUnderscore(objUnw.id)) return undefined;
    const modAlias = objUnw.id.toname();
    if (lookupLocal(modAlias, ctx) !== undefined || scope.values.has(modAlias)) return undefined;
    const modExp = scope.modules.get(modAlias);
    const scopedVal = modExp?.values.get(fnUnw.field);
    if (scopedVal && scopedVal.kind === 'def') {
      const adtHit = resolveGroundAdtPredDefIdx(st, scopedVal.defIdx);
      if (adtHit !== undefined) {
        const g: GroundTag = { kind: 'adt0', adtId: adtHit.adtId };
        return {
          varName,
          locIdx: locHit.idx,
          origTy: locHit.scheme.bodyTy,
          kind: g,
          targetTy: makeAdtITy(st, adtHit.adtId, []),
          excludesAll: adtHit.excludesAll,
        };
      }
    }
  }
  return undefined;
}

export function inferBranches(st: InferContext, 
  loc: Loc,
  branches: readonly (A.IfBranch | A.IfPipeBranch)[],
  elseAst: A.Expr,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number,
  expectedTy?: ITy
): { iexpr: IExpr; ty: ITy } {
  const excludedByVar = new Map<string, { locIdx: number; origTy: ITy; kinds: Set<string> }>();
  for (const br of branches) {
    const n = tryDetectNarrowingTest(st, br.test, ctx, scope);
    if (n !== undefined && n.excludesAll) {
      let ent = excludedByVar.get(n.varName);
      if (!ent) {
        ent = { locIdx: n.locIdx, origTy: n.origTy, kinds: new Set<string>() };
        excludedByVar.set(n.varName, ent);
      }
      ent.kinds.add(groundTagKey(n.kind));
    }
  }
  let elseNarrow: { varName: string; locIdx: number; origTy: ITy; remKind: GroundTag } | undefined;
  for (const [varName, ent] of excludedByVar.entries()) {
    const unionMembers = new Map<string, GroundTag>();
    if (deref(ent.origTy).tag === 'union' && collectGroundUnionTags(ent.origTy, unionMembers)) {
      for (const k of ent.kinds) unionMembers.delete(k);
      if (unionMembers.size === 1) {
        const remKind = Array.from(unionMembers.values())[0];
        elseNarrow = { varName, locIdx: ent.locIdx, origTy: ent.origTy, remKind };
        break;
      }
    }
  }
  return inferBranchesWithIElse(st, 
    loc,
    branches,
    () => {
      if (elseNarrow !== undefined) {
        const remTy = narrowTargetITy(st, elseNarrow.remKind);
        const elseCtx: LocalEntry[] = [
          { name: elseNarrow.varName, scheme: { binders: [], bodyTy: remTy }, shadowedInFrame: false },
          ...ctx,
        ];
        const innerElse = inferExpr(st, elseAst, elseCtx, scope, level, expectedTy);
        return {
          elseIr: {
            tag: 'ilet',
            ty: remTy,
            val: buildPureNarrowedIr(elseNarrow.remKind, elseNarrow.locIdx, elseNarrow.origTy, elseAst.l),
            body: innerElse.iexpr,
            loc: elseAst.l,
          },
          elseTy: innerElse.ty,
          elseLoc: bodyReturnLoc(elseAst),
        };
      }
      const rawElse = inferExpr(st, elseAst, ctx, scope, level, expectedTy);
      return {
        elseIr: rawElse.iexpr,
        elseTy: rawElse.ty,
        elseLoc: bodyReturnLoc(elseAst),
      };
    },
    ctx,
    scope,
    level,
    expectedTy
  );
}

export function inferBranchesWithIElse(st: InferContext, 
  loc: Loc,
  branches: readonly (A.IfBranch | A.IfPipeBranch)[],
  elseSpec: IExpr | (() => { elseIr: IExpr; elseTy: ITy; elseLoc: Loc }),
  elseTyOrCtx: ITy | readonly LocalEntry[],
  ctxOrScope: readonly LocalEntry[] | ScopeEnv,
  scopeOrLevel: ScopeEnv | number,
  levelOrExpected?: number | ITy,
  maybeExpectedTy?: ITy
): { iexpr: IExpr; ty: ITy } {
  const isThunk = typeof elseSpec === 'function';
  const ctx = (isThunk ? elseTyOrCtx : ctxOrScope) as readonly LocalEntry[];
  const scope = (isThunk ? ctxOrScope : scopeOrLevel) as ScopeEnv;
  const level = (isThunk ? scopeOrLevel : levelOrExpected) as number;
  const expectedTy = isThunk ? (levelOrExpected as ITy | undefined) : maybeExpectedTy;

  if (branches.length === 0) {
    throw new StaticCompileError('well-formed', 'Conditional requires at least one branch', loc);
  }
  const elabBranches: { condIr: IExpr; bodyIr: IExpr; bodyTy: ITy; bodyLoc: Loc; loc: Loc }[] = [];
  for (const br of branches) {
    const { iexpr: condIr, ty: condTy } = inferExpr(st, br.test, ctx, scope, level, ityBool);
    withDiagContext(st, 'in condition', () => constrainSub(st, condTy, ityBool, br.test.l));
    const narrow = tryDetectNarrowingTest(st, br.test, ctx, scope);
    if (narrow !== undefined) {
      const thenCtx: LocalEntry[] = [
        { name: narrow.varName, scheme: { binders: [], bodyTy: narrow.targetTy }, shadowedInFrame: false },
        ...ctx,
      ];
      const { iexpr: innerBodyIr, ty: bodyTy } = inferExpr(st, br.body, thenCtx, scope, level, expectedTy);
      const wrappedBodyIr: IExpr = {
        tag: 'ilet',
        ty: narrow.targetTy,
        val: buildPureNarrowedIr(narrow.kind, narrow.locIdx, narrow.origTy, br.l),
        body: innerBodyIr,
        loc: br.l,
        binderMeta: { name: narrow.varName },
      };
      elabBranches.push({ condIr, bodyIr: wrappedBodyIr, bodyTy, bodyLoc: bodyReturnLoc(br.body), loc: br.l });
    } else {
      const { iexpr: bodyIr, ty: bodyTy } = inferExpr(st, br.body, ctx, scope, level, expectedTy);
      elabBranches.push({ condIr, bodyIr, bodyTy, bodyLoc: bodyReturnLoc(br.body), loc: br.l });
    }
  }
  const resolvedElse = isThunk
    ? elseSpec()
    : { elseIr: elseSpec, elseTy: elseTyOrCtx as ITy, elseLoc: loc };
  const branchItems: { ty: ITy; loc: Loc }[] = elabBranches.map((b) => ({ ty: b.bodyTy, loc: b.bodyLoc }));
  branchItems.push({ ty: resolvedElse.elseTy, loc: resolvedElse.elseLoc });
  const joined = joinSurfaceBranchList(st, branchItems, scope, expectedTy, loc);
  let accIr = resolvedElse.elseIr;
  for (let i = elabBranches.length - 1; i >= 0; i--) {
    const b = elabBranches[i];
    accIr = { tag: 'iif', cond: b.condIr, thenBranch: b.bodyIr, elseBranch: accIr, joinTy: joined, loc: b.loc };
  }
  return { iexpr: accIr, ty: joined };
}
