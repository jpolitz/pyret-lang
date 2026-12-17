import * as A from '../ast';
import { Loc } from '../srcloc';
import { StaticCompileError } from './errors';
import { inferBlock } from './infer-block';
import { InferContext } from './infer-context';
import { inferExpr } from './infer-expr';
import { compileTroveModule } from './infer-modules';
import { inferGlobalRefExpr } from './infer-tables';
import {
  IExpr,
  ITy,
  LocalEntry,
  ScopeEnv,
  deref,
  ityArrow,
  ityBool,
  ityNothing,
  ityStr,
  ityTop,
  ityTuple,
  mkStrConcat,
  mkStrLitAsStr,
  shiftIExprBvars,
} from './infer-types';
import { constrainSub, joinInferTypes } from './infer-unify';
import {
  PrimName,
  tyBool,
  tyNothing,
  tyStr,
  tyTop,
} from './ir';

export function formatCheckLocShort(loc: Loc): string {
  const anyLoc = loc as any;
  if (anyLoc && typeof anyLoc.source === 'string' && typeof anyLoc.startLine === 'number') {
    return `${anyLoc.source}:${anyLoc.startLine}:${anyLoc.startColumn}`;
  }
  return 'unknown:0:0';
}

export function formatCheckLocFull(loc: Loc): string {
  const anyLoc = loc as any;
  if (anyLoc && typeof anyLoc.format === 'function') {
    return anyLoc.format(true);
  }
  return formatCheckLocShort(loc);
}

export function mkAppendTopOutput(valAsTopIr: IExpr, loc: Loc): IExpr {
  return {
    tag: 'iprim',
    prim: 'top-output',
    paramTys: [tyTop],
    retTy: tyNothing,
    args: [valAsTopIr],
    loc,
  };
}

export function mkCheckBlockMarker(blockTitle: string, loc: Loc): IExpr {
  const markerTup: IExpr = {
    tag: 'iascribe',
    expr: {
      tag: 'ituple',
      elems: [mkStrLitAsStr(blockTitle, loc)],
      elemTys: [ityStr],
      loc,
    },
    targetTy: ityTop,
    loc,
  };
  return {
    tag: 'iprim',
    prim: 'log-check',
    paramTys: [tyTop],
    retTy: tyNothing,
    args: [markerTup],
    loc,
  };
}

export function mkAppendCheckLog(st: InferContext, 
  blockTitle: string,
  locStr: string,
  passedIr: IExpr,
  msgIr: IExpr,
  opTagIr: IExpr,
  leftValIr: IExpr,
  rightValIr: IExpr,
  loc: Loc
): IExpr {
  st.currentUnitHasCheckLog = true;
  const entryTup: IExpr = {
    tag: 'iascribe',
    expr: {
      tag: 'ituple',
      elems: [mkStrLitAsStr(blockTitle, loc), mkStrLitAsStr(locStr, loc), passedIr, msgIr, opTagIr, leftValIr, rightValIr],
      elemTys: [ityStr, ityStr, ityBool, ityStr, ityStr, ityTop, ityTop],
      loc,
    },
    targetTy: ityTop,
    loc,
  };
  return {
    tag: 'iprim',
    prim: 'log-check',
    paramTys: [tyTop],
    retTy: tyNothing,
    args: [entryTup],
    loc,
  };
}

export function shouldExecuteCheckTitle(st: InferContext, title: string): boolean {
  if (!st.currentModuleRunChecks) return false;
  if (st.checksOpt.startsWith('only:')) {
    const needle = st.checksOpt.slice('only:'.length);
    return title.includes(needle);
  }
  return true;
}

export function inferCheckBlockExpr(st: InferContext, 
  loc: Loc,
  title: string,
  bodyAst: A.Expr,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number
): IExpr {
  const nothingIr: IExpr = { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc };
  if (!shouldExecuteCheckTitle(st, title)) {
    return nothingIr;
  }
  st.currentUnitHasCheckLog = true;
  const prevBlockName = st.currentCheckBlockName;
  st.currentCheckBlockName = title;
  let bodyIr: IExpr;
  try {
    const stmts = A.isSBlock(bodyAst) ? bodyAst.stmts : [bodyAst];
    bodyIr = inferBlock(st, loc, stmts, ctx, scope, level, false).iexpr;
  } finally {
    st.currentCheckBlockName = prevBlockName;
  }
  const okBody: IExpr = {
    tag: 'iseq',
    first: mkCheckBlockMarker(title, loc),
    second: { tag: 'iseq', first: bodyIr, second: nothingIr, loc },
    loc,
  };
  const bTag: IExpr = { tag: 'ibvar', idx: 0, ty: ityStr, loc };
  const bPayload: IExpr = { tag: 'ibvar', idx: 1, ty: ityTop, loc };
  const nothingAsTop: IExpr = { tag: 'iascribe', expr: nothingIr, targetTy: ityTop, loc };
  const failMsg = mkStrConcat(
    [
      mkStrLitAsStr('Unexpected exception in check block: ', loc),
      { tag: 'iprim', prim: 'to-string', paramTys: [tyTop], retTy: tyStr, args: [bPayload], loc },
      mkStrLitAsStr(' (', loc),
      bTag,
      mkStrLitAsStr(')', loc),
    ],
    loc
  );
  const handlerBody = mkAppendCheckLog(st, 
    title,
    formatCheckLocFull(loc),
    { tag: 'ilit', lit: { tag: 'bool', val: false }, ty: tyBool, loc },
    failMsg,
    mkStrLitAsStr('exn', loc),
    bPayload,
    nothingAsTop,
    loc
  );
  const handlerLam: IExpr = {
    tag: 'ilam',
    params: [ityStr, ityTop],
    body: handlerBody,
    retTy: ityNothing,
    loc,
  };
  return {
    tag: 'itry_catch',
    body: okBody,
    handler: handlerLam,
    resTy: ityNothing,
    loc,
  };
}

export function formatCheckOpDisplay(op: A.CheckOp, hasRefinement: boolean): string {
  if (A.isSOpIs(op)) return hasRefinement ? 'is%(...)' : 'is';
  if (A.isSOpIsNot(op)) return hasRefinement ? 'is-not%(...)' : 'is-not';
  if (A.isSOpIsRoughly(op)) return 'is-roughly';
  if (A.isSOpIsNotRoughly(op)) return 'is-not-roughly';
  if (A.isSOpIsOp(op)) {
    if (op.op === 'op=~') return 'is=~';
    if (op.op === 'op<=>') return 'is<=>';
    return 'is==';
  }
  if (A.isSOpIsNotOp(op)) {
    if (op.op === 'op=~') return 'is-not=~';
    if (op.op === 'op<=>') return 'is-not<=>';
    return 'is-not==';
  }
  return 'is';
}

export interface PreboundCheckArgs {
  readonly left?: { readonly ir: IExpr; readonly ty: ITy };
  readonly right?: { readonly ir: IExpr; readonly ty: ITy };
  readonly ref?: { readonly ir: IExpr; readonly ty: ITy };
}

export function buildCheckOutcomeIExpr(st: InferContext, 
  op: A.CheckOp,
  refinement: A.Expr | undefined,
  subjAst: A.Expr,
  rightAst: A.Expr | undefined,
  loc: Loc,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number,
  prebound?: PreboundCheckArgs
): IExpr {
  const outElemTys = [ityBool, ityStr, ityStr, ityTop, ityTop];
  const outTupleTy = ityTuple(outElemTys);
  const trueIr: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: true }, ty: tyBool, loc };
  const falseIr: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: false }, ty: tyBool, loc };
  const emptyStrIr = mkStrLitAsStr('', loc);
  const nothingAsTop: IExpr = {
    tag: 'iascribe',
    expr: { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc },
    targetTy: ityTop,
    loc,
  };
  const passOutTuple: IExpr = {
    tag: 'ituple',
    elems: [trueIr, emptyStrIr, emptyStrIr, nothingAsTop, nothingAsTop],
    elemTys: outElemTys,
    loc,
  };
  const mkFailOut = (msg: IExpr, opTagStr: string, leftTop: IExpr, rightTop: IExpr): IExpr => ({
    tag: 'ituple',
    elems: [falseIr, msg, mkStrLitAsStr(opTagStr, loc), leftTop, rightTop],
    elemTys: outElemTys,
    loc,
  });

  const mkUnexpectedCatch = (): IExpr => {
    const bTag: IExpr = { tag: 'ibvar', idx: 0, ty: ityStr, loc };
    const bPayload: IExpr = { tag: 'ibvar', idx: 1, ty: ityTop, loc };
    const msg = mkStrConcat(
      [
        mkStrLitAsStr('Test raised unexpected exception: ', loc),
        { tag: 'iprim', prim: 'to-repr', paramTys: [tyTop], retTy: tyStr, args: [bPayload], loc },
        mkStrLitAsStr(' (', loc),
        bTag,
        mkStrLitAsStr(')', loc),
      ],
      loc
    );
    return {
      tag: 'ilam',
      params: [ityStr, ityTop],
      body: mkFailOut(msg, 'exn', bPayload, nothingAsTop),
      retTy: outTupleTy,
      loc,
    };
  };

  if (A.isSOpRaisesNot(op)) {
    const { iexpr: sIr } = inferExpr(st, subjAst, ctx, scope, level);
    const okTuple: IExpr = {
      tag: 'iseq',
      first: sIr,
      second: passOutTuple,
      loc,
    };
    return {
      tag: 'itry_catch',
      body: okTuple,
      handler: mkUnexpectedCatch(),
      resTy: outTupleTy,
      loc,
    };
  }

  if (A.isSOpRaises(op) || A.isSOpRaisesOther(op)) {
    const isOther = A.isSOpRaisesOther(op);
    let rIr: IExpr;
    if (prebound?.right !== undefined) {
      rIr = prebound.right.ir;
    } else {
      const rInf = inferExpr(st, rightAst!, ctx, scope, level, ityStr);
      constrainSub(st, rInf.ty, ityStr, rightAst!.l);
      rIr = rInf.iexpr;
    }
    const snapUV = st.allUVars.length;
    const snapKUV = st.allKUVars.length;
    const snapRUV = st.allRUVars.length;
    const snapApart = st.apartPairs.length;
    const snapAvoid = st.rowAvoidConstraints.length;
    const snapOv = st.overloadNodes.length;
    let sIr: IExpr;
    try {
      sIr = inferExpr(st, subjAst, ctx, scope, level).iexpr;
    } catch (subErr) {
      if (
        st.contextName !== undefined &&
        st.contextName !== 'empty-context' &&
        subErr instanceof StaticCompileError &&
        (subErr.code === 'duplicate-column' ||
          subErr.code === 'missing-column' ||
          subErr.code === 'extra-column' ||
          subErr.code === 'row-width-mismatch' ||
          subErr.code === 'column-order-mismatch' ||
          subErr.code === 'empty-select')
      ) {
        st.allUVars.length = snapUV;
        st.allKUVars.length = snapKUV;
        st.allRUVars.length = snapRUV;
        st.apartPairs.length = snapApart;
        st.rowAvoidConstraints.length = snapAvoid;
        st.overloadNodes.length = snapOv;
        const mappedMsg =
          subErr.code === 'missing-column'
            ? `No such column in row: ${subErr.message}`
            : subErr.code === 'extra-column' || subErr.code === 'row-width-mismatch' || subErr.code === 'column-order-mismatch'
              ? `row-name mismatch: ${subErr.message}`
              : subErr.message;
        sIr = { tag: 'iraise', expr: mkStrLitAsStr(mappedMsg, loc), loc };
      } else {
        throw subErr;
      }
    }

    const bExpected: IExpr = { tag: 'ibvar', idx: 0, ty: ityStr, loc };
    const bExpectedInHandler: IExpr = { tag: 'ibvar', idx: 2, ty: ityStr, loc };
    const bTag: IExpr = { tag: 'ibvar', idx: 0, ty: ityStr, loc };
    const bPayload: IExpr = { tag: 'ibvar', idx: 1, ty: ityTop, loc };

    const noExnBody: IExpr = {
      tag: 'iseq',
      first: shiftIExprBvars(st, sIr, 1, 0),
      second: mkFailOut(mkStrLitAsStr('Expected an exception, but none was raised', loc), 'raises', nothingAsTop, nothingAsTop),
      loc,
    };

    const haystackIr: IExpr = {
      tag: 'iprim',
      prim: 'str-to-lower',
      paramTys: [tyStr],
      retTy: tyStr,
      args: [
        mkStrConcat(
          [
            { tag: 'iprim', prim: 'to-string', paramTys: [tyTop], retTy: tyStr, args: [bPayload], loc },
            mkStrLitAsStr(' ', loc),
            { tag: 'iprim', prim: 'to-repr', paramTys: [tyTop], retTy: tyStr, args: [bPayload], loc },
            mkStrLitAsStr(' ', loc),
            bTag,
          ],
          loc
        ),
      ],
      loc,
    };
    const needleIr: IExpr = {
      tag: 'iprim',
      prim: 'str-to-lower',
      paramTys: [tyStr],
      retTy: tyStr,
      args: [bExpectedInHandler],
      loc,
    };
    const containsIr: IExpr = {
      tag: 'iprim',
      prim: 'str-contains',
      paramTys: [tyStr, tyStr],
      retTy: tyBool,
      args: [haystackIr, needleIr],
      loc,
    };
    const passCond: IExpr = isOther
      ? { tag: 'iprim', prim: 'bool-not', paramTys: [tyBool], retTy: tyBool, args: [containsIr], loc }
      : containsIr;
    const mismatchMsg = mkStrConcat(
      [
        mkStrLitAsStr(isOther ? 'Got exception matching ' : 'Got unexpected exception: ', loc),
        { tag: 'iprim', prim: 'to-string', paramTys: [tyTop], retTy: tyStr, args: [bPayload], loc },
        mkStrLitAsStr(isOther ? ' vs ' : ', expected substring: ', loc),
        bExpectedInHandler,
      ],
      loc
    );
    const handlerBody: IExpr = {
      tag: 'iif',
      cond: passCond,
      thenBranch: passOutTuple,
      elseBranch: mkFailOut(mismatchMsg, 'raises', bPayload, nothingAsTop),
      joinTy: outTupleTy,
      loc,
    };
    const innerCatch: IExpr = {
      tag: 'itry_catch',
      body: noExnBody,
      handler: {
        tag: 'ilam',
        params: [ityStr, ityTop],
        body: handlerBody,
        retTy: outTupleTy,
        loc,
      },
      resTy: outTupleTy,
      loc,
    };
    const outerBody: IExpr = {
      tag: 'ilet',
      ty: ityStr,
      val: { tag: 'iascribe', expr: rIr, targetTy: ityStr, loc: rightAst!.l },
      body: innerCatch,
      loc,
    };
    void bExpected;
    return {
      tag: 'itry_catch',
      body: outerBody,
      handler: mkUnexpectedCatch(),
      resTy: outTupleTy,
      loc,
    };
  }

  if (A.isSOpRaisesSatisfies(op) || A.isSOpRaisesViolates(op)) {
    const isViolates = A.isSOpRaisesViolates(op);
    const expPredTy = ityArrow([ityTop], ityBool);
    let predIr: IExpr;
    if (prebound?.right !== undefined) {
      predIr = prebound.right.ir;
    } else {
      const pInf = inferExpr(st, rightAst!, ctx, scope, level, expPredTy);
      constrainSub(st, pInf.ty, expPredTy, rightAst!.l);
      predIr = pInf.iexpr;
    }
    const { iexpr: sIr } = inferExpr(st, subjAst, ctx, scope, level);

    const errMod = st.compiledTroveModules.get('error') ?? compileTroveModule(st, 'error', loc);
    const wrapCatchRef = errMod.values.get('raises-satisfies-from-catch')!;
    const wrapCatchFn = inferGlobalRefExpr(st, wrapCatchRef, 0, loc).iexpr;

    const noExnBody: IExpr = {
      tag: 'iseq',
      first: shiftIExprBvars(st, sIr, 1, 0),
      second: mkFailOut(mkStrLitAsStr('Expected an exception, but none was raised', loc), 'raises', nothingAsTop, nothingAsTop),
      loc,
    };

    const bPredInHandler: IExpr = { tag: 'ibvar', idx: 2, ty: expPredTy, loc };
    const bTag: IExpr = { tag: 'ibvar', idx: 0, ty: ityStr, loc };
    const bPayload: IExpr = { tag: 'ibvar', idx: 1, ty: ityTop, loc };
    const wrappedExn: IExpr = {
      tag: 'iapp',
      fn: shiftIExprBvars(st, wrapCatchFn, 3, 0),
      fnParamTys: [ityStr, ityTop],
      fnRetTy: ityTop,
      args: [bTag, bPayload],
      loc,
    };
    const predRes: IExpr = {
      tag: 'iapp',
      fn: bPredInHandler,
      fnParamTys: [ityTop],
      fnRetTy: ityBool,
      args: [wrappedExn],
      loc,
    };
    const passCond: IExpr = isViolates
      ? { tag: 'iprim', prim: 'bool-not', paramTys: [tyBool], retTy: tyBool, args: [predRes], loc }
      : predRes;
    const failMsg = mkStrConcat(
      [
        mkStrLitAsStr(isViolates ? 'Exception did not violate predicate: ' : 'Exception did not satisfy predicate: ', loc),
        { tag: 'iprim', prim: 'to-string', paramTys: [tyTop], retTy: tyStr, args: [bPayload], loc },
      ],
      loc
    );
    const handlerBody: IExpr = {
      tag: 'iif',
      cond: passCond,
      thenBranch: passOutTuple,
      elseBranch: mkFailOut(failMsg, 'raises', bPayload, nothingAsTop),
      joinTy: outTupleTy,
      loc,
    };
    const innerCatch: IExpr = {
      tag: 'itry_catch',
      body: noExnBody,
      handler: {
        tag: 'ilam',
        params: [ityStr, ityTop],
        body: handlerBody,
        retTy: outTupleTy,
        loc,
      },
      resTy: outTupleTy,
      loc,
    };
    const outerBody: IExpr = {
      tag: 'ilet',
      ty: expPredTy,
      val: { tag: 'iascribe', expr: predIr, targetTy: expPredTy, loc: rightAst!.l },
      body: innerCatch,
      loc,
    };
    return {
      tag: 'itry_catch',
      body: outerBody,
      handler: mkUnexpectedCatch(),
      resTy: outTupleTy,
      loc,
    };
  }

  if (A.isSOpSatisfies(op) || A.isSOpSatisfiesNot(op)) {
    const isViolates = A.isSOpSatisfiesNot(op);
    const { iexpr: sIr, ty: sTy } =
      prebound?.left !== undefined
        ? { iexpr: prebound.left.ir, ty: prebound.left.ty }
        : inferExpr(st, subjAst, ctx, scope, level);
    const expPredTy = ityArrow([sTy], ityBool);
    let predIr: IExpr;
    if (prebound?.right !== undefined) {
      predIr = prebound.right.ir;
    } else {
      const pInf = inferExpr(st, rightAst!, ctx, scope, level, expPredTy);
      constrainSub(st, pInf.ty, expPredTy, rightAst!.l);
      predIr = pInf.iexpr;
    }
    const bSubj: IExpr = { tag: 'ibvar', idx: 1, ty: sTy, loc };
    const bPred: IExpr = { tag: 'ibvar', idx: 0, ty: expPredTy, loc };
    const predCall: IExpr = {
      tag: 'iapp',
      fn: bPred,
      fnParamTys: [sTy],
      fnRetTy: ityBool,
      args: [bSubj],
      loc,
    };
    const passCond: IExpr = isViolates
      ? { tag: 'iprim', prim: 'bool-not', paramTys: [tyBool], retTy: tyBool, args: [predCall], loc }
      : predCall;
    const failMsg = mkStrConcat(
      [
        mkStrLitAsStr(isViolates ? 'Value did not violate predicate: ' : 'Value did not satisfy predicate: ', loc),
        { tag: 'iprim', prim: 'to-repr', paramTys: [tyTop], retTy: tyStr, args: [bSubj], loc },
      ],
      loc
    );
    const bSubjTop: IExpr = { tag: 'iascribe', expr: bSubj, targetTy: ityTop, loc };
    const predOpTag = isViolates ? 'pred:violates' : 'pred:satisfies';
    const cmpBody: IExpr = {
      tag: 'ilet',
      ty: sTy,
      val: sIr,
      body: {
        tag: 'ilet',
        ty: expPredTy,
        val: shiftIExprBvars(st, { tag: 'iascribe', expr: predIr, targetTy: expPredTy, loc: rightAst!.l }, 1, 0),
        body: {
          tag: 'iif',
          cond: passCond,
          thenBranch: passOutTuple,
          elseBranch: mkFailOut(failMsg, predOpTag, bSubjTop, nothingAsTop),
          joinTy: outTupleTy,
          loc,
        },
        loc,
      },
      loc,
    };
    return {
      tag: 'itry_catch',
      body: cmpBody,
      handler: mkUnexpectedCatch(),
      resTy: outTupleTy,
      loc,
    };
  }

  const hasTopJoinHint = (t0: ITy): boolean => {
    const t = deref(t0);
    if (t.tag === 'top') return true;
    if (t.tag === 'tuple') return t.elems.some((e) => hasTopJoinHint(e));
    if (t.tag === 'record') return t.fields.some((f) => hasTopJoinHint(f.ty));
    if (t.tag === 'raw_array') return hasTopJoinHint(t.ty);
    if (t.tag === 'data') return t.args.some((a) => hasTopJoinHint(a.ty));
    return false;
  };
  const { iexpr: lIr, ty: lTy } =
    prebound?.left !== undefined
      ? { iexpr: prebound.left.ir, ty: prebound.left.ty }
      : inferExpr(st, subjAst, ctx, scope, level);
  const { iexpr: rIr, ty: rTy } =
    prebound?.right !== undefined
      ? { iexpr: prebound.right.ir, ty: prebound.right.ty }
      : inferExpr(
          st,
          rightAst!,
          ctx,
          scope,
          level,
          hasTopJoinHint(lTy) ? lTy : undefined
        );
  const isNegated = A.isSOpIsNot(op) || A.isSOpIsNotRoughly(op) || A.isSOpIsNotOp(op);
  const binOpTag = `bin:${formatCheckOpDisplay(op, refinement !== undefined || prebound?.ref !== undefined)}`;

  let cmpBody: IExpr;
  if (refinement !== undefined || prebound?.ref !== undefined) {
    const expRefTy = ityArrow([lTy, rTy], ityBool);
    let refIr: IExpr;
    if (prebound?.ref !== undefined) {
      refIr = prebound.ref.ir;
    } else {
      const refInf = inferExpr(st, refinement!, ctx, scope, level, expRefTy);
      constrainSub(st, refInf.ty, expRefTy, refinement!.l);
      refIr = refInf.iexpr;
    }
    const bRef: IExpr = { tag: 'ibvar', idx: 2, ty: expRefTy, loc };
    const bL: IExpr = { tag: 'ibvar', idx: 1, ty: lTy, loc };
    const bR: IExpr = { tag: 'ibvar', idx: 0, ty: rTy, loc };
    const callIr: IExpr = {
      tag: 'iapp',
      fn: bRef,
      fnParamTys: [lTy, rTy],
      fnRetTy: ityBool,
      args: [bL, bR],
      loc,
    };
    const passCond: IExpr = isNegated
      ? { tag: 'iprim', prim: 'bool-not', paramTys: [tyBool], retTy: tyBool, args: [callIr], loc }
      : callIr;
    const failMsg = mkStrConcat(
      [
        mkStrLitAsStr(isNegated ? 'Values matched refinement unexpectedly: ' : 'Values did not match refinement: ', loc),
        { tag: 'iprim', prim: 'to-repr', paramTys: [tyTop], retTy: tyStr, args: [bL], loc },
        mkStrLitAsStr(' vs ', loc),
        { tag: 'iprim', prim: 'to-repr', paramTys: [tyTop], retTy: tyStr, args: [bR], loc },
      ],
      loc
    );
    const bLTop: IExpr = { tag: 'iascribe', expr: bL, targetTy: ityTop, loc };
    const bRTop: IExpr = { tag: 'iascribe', expr: bR, targetTy: ityTop, loc };
    const refLoc = refinement ? refinement.l : loc;
    cmpBody = {
      tag: 'ilet',
      ty: expRefTy,
      val: { tag: 'iascribe', expr: refIr, targetTy: expRefTy, loc: refLoc },
      body: {
        tag: 'ilet',
        ty: lTy,
        val: shiftIExprBvars(st, lIr, 1, 0),
        body: {
          tag: 'ilet',
          ty: rTy,
          val: shiftIExprBvars(st, rIr, 2, 0),
          body: {
            tag: 'iif',
            cond: passCond,
            thenBranch: passOutTuple,
            elseBranch: mkFailOut(failMsg, binOpTag, bLTop, bRTop),
            joinTy: outTupleTy,
            loc,
          },
          loc,
        },
        loc,
      },
      loc,
    };
  } else {
    let prim: PrimName = 'equal-always';
    if (A.isSOpIsRoughly(op) || A.isSOpIsNotRoughly(op)) {
      prim = 'roughly-equal';
    } else if (A.isSOpIsOp(op) || A.isSOpIsNotOp(op)) {
      if (op.op === 'op=~') prim = 'equal-now';
      else if (op.op === 'op<=>') prim = 'identical';
      else prim = 'equal-always';
    }
    const bL: IExpr = { tag: 'ibvar', idx: 1, ty: lTy, loc };
    const bR: IExpr = { tag: 'ibvar', idx: 0, ty: rTy, loc };
    const eqCall: IExpr = {
      tag: 'iprim',
      prim,
      paramTys: [tyTop, tyTop],
      retTy: tyBool,
      args: [bL, bR],
      loc,
    };
    const passCond: IExpr = isNegated
      ? { tag: 'iprim', prim: 'bool-not', paramTys: [tyBool], retTy: tyBool, args: [eqCall], loc }
      : eqCall;
    const failMsg = mkStrConcat(
      [
        mkStrLitAsStr(isNegated ? 'Values were equal: ' : 'Values not equal: ', loc),
        { tag: 'iprim', prim: 'to-repr', paramTys: [tyTop], retTy: tyStr, args: [bL], loc },
        mkStrLitAsStr(isNegated ? ' and ' : ' is not ', loc),
        { tag: 'iprim', prim: 'to-repr', paramTys: [tyTop], retTy: tyStr, args: [bR], loc },
      ],
      loc
    );
    const bLTop: IExpr = { tag: 'iascribe', expr: bL, targetTy: ityTop, loc };
    const bRTop: IExpr = { tag: 'iascribe', expr: bR, targetTy: ityTop, loc };
    const innerIf: IExpr = {
      tag: 'iif',
      cond: passCond,
      thenBranch: passOutTuple,
      elseBranch: mkFailOut(failMsg, binOpTag, bLTop, bRTop),
      joinTy: outTupleTy,
      loc,
    };
    const eqExnTag: IExpr = { tag: 'ibvar', idx: 0, ty: ityStr, loc };
    const eqExnPayload: IExpr = { tag: 'ibvar', idx: 1, ty: ityTop, loc };
    const eqExnR: IExpr = { tag: 'ibvar', idx: 2, ty: rTy, loc };
    const eqExnL: IExpr = { tag: 'ibvar', idx: 3, ty: lTy, loc };
    const eqExnMsg = mkStrConcat(
      [
        mkStrLitAsStr('Test operator failed (', loc),
        { tag: 'iprim', prim: 'to-string', paramTys: [tyTop], retTy: tyStr, args: [eqExnPayload], loc },
        mkStrLitAsStr(' / ', loc),
        eqExnTag,
        mkStrLitAsStr('): ', loc),
        { tag: 'iprim', prim: 'to-repr', paramTys: [tyTop], retTy: tyStr, args: [eqExnL], loc },
        mkStrLitAsStr(' vs ', loc),
        { tag: 'iprim', prim: 'to-repr', paramTys: [tyTop], retTy: tyStr, args: [eqExnR], loc },
      ],
      loc
    );
    const eqExnLTop: IExpr = { tag: 'iascribe', expr: eqExnL, targetTy: ityTop, loc };
    const eqExnRTop: IExpr = { tag: 'iascribe', expr: eqExnR, targetTy: ityTop, loc };
    cmpBody = {
      tag: 'ilet',
      ty: lTy,
      val: lIr,
      body: {
        tag: 'ilet',
        ty: rTy,
        val: shiftIExprBvars(st, rIr, 1, 0),
        body: {
          tag: 'itry_catch',
          body: innerIf,
          handler: {
            tag: 'ilam',
            params: [ityStr, ityTop],
            body: mkFailOut(eqExnMsg, `exn:eq:${formatCheckOpDisplay(op, false)}`, eqExnLTop, eqExnRTop),
            retTy: outTupleTy,
            loc,
          },
          resTy: outTupleTy,
          loc,
        },
        loc,
      },
      loc,
    };
  }

  return {
    tag: 'itry_catch',
    body: cmpBody,
    handler: mkUnexpectedCatch(),
    resTy: outTupleTy,
    loc,
  };
}

export function inferCheckTestExpr(st: InferContext, 
  expr: A.SCheckTest,
  ctx: readonly LocalEntry[],
  scope: ScopeEnv,
  level: number
): { iexpr: IExpr; ty: ITy } {
  if (st.currentCheckBlockName === undefined) {
    throw new StaticCompileError(
      'unwelcome-test',
      'Check test operators may only appear inside a check:, examples:, or where: block',
      expr.l
    );
  }
  const blockTitle = st.currentCheckBlockName;
  const locStr = formatCheckLocFull(expr.l);
  const outElemTys = [ityBool, ityStr, ityStr, ityTop, ityTop];
  const outTupleTy = ityTuple(outElemTys);
  const wrapBecausePair = (causeOutcome: IExpr, mainOutcome: IExpr): IExpr => {
    const bCause: IExpr = { tag: 'ibvar', idx: 0, ty: outTupleTy, loc: expr.l };
    const cPassed: IExpr = { tag: 'ituple_get', tup: bCause, tupTy: outTupleTy, idx: 0, elemTy: ityBool, loc: expr.l };
    const cMsg: IExpr = { tag: 'ituple_get', tup: bCause, tupTy: outTupleTy, idx: 1, elemTy: ityStr, loc: expr.l };
    const cOpTag: IExpr = { tag: 'ituple_get', tup: bCause, tupTy: outTupleTy, idx: 2, elemTy: ityStr, loc: expr.l };
    const cLeft: IExpr = { tag: 'ituple_get', tup: bCause, tupTy: outTupleTy, idx: 3, elemTy: ityTop, loc: expr.l };
    const cRight: IExpr = { tag: 'ituple_get', tup: bCause, tupTy: outTupleTy, idx: 4, elemTy: ityTop, loc: expr.l };
    const falseIr: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: false }, ty: tyBool, loc: expr.l };
    return {
      tag: 'ilet',
      ty: outTupleTy,
      val: causeOutcome,
      body: {
        tag: 'iif',
        cond: cPassed,
        thenBranch: shiftIExprBvars(st, mainOutcome, 1, 0),
        elseBranch: {
          tag: 'ituple',
          elems: [
            falseIr,
            mkStrConcat([mkStrLitAsStr('because clause failed: ', expr.l), cMsg], expr.l),
            mkStrConcat([mkStrLitAsStr('because-fail:', expr.l), cOpTag], expr.l),
            cLeft,
            cRight,
          ],
          elemTys: outElemTys,
          loc: expr.l,
        },
        joinTy: outTupleTy,
        loc: expr.l,
      },
      loc: expr.l,
    };
  };

  const mkUnexpectedOuterCatch = (loc: Loc): IExpr => {
    const bTag: IExpr = { tag: 'ibvar', idx: 0, ty: ityStr, loc };
    const bPayload: IExpr = { tag: 'ibvar', idx: 1, ty: ityTop, loc };
    const falseIr: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: false }, ty: tyBool, loc };
    const nothingAsTop: IExpr = {
      tag: 'iascribe',
      expr: { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc },
      targetTy: ityTop,
      loc,
    };
    const msg = mkStrConcat(
      [
        mkStrLitAsStr('Test raised unexpected exception: ', loc),
        { tag: 'iprim', prim: 'to-repr', paramTys: [tyTop], retTy: tyStr, args: [bPayload], loc },
        mkStrLitAsStr(' (', loc),
        bTag,
        mkStrLitAsStr(')', loc),
      ],
      loc
    );
    return {
      tag: 'ilam',
      params: [ityStr, ityTop],
      body: {
        tag: 'ituple',
        elems: [falseIr, msg, mkStrLitAsStr('exn', loc), bPayload, nothingAsTop],
        elemTys: outElemTys,
        loc,
      },
      retTy: outTupleTy,
      loc,
    };
  };

  let combinedOutcome: IExpr;
  if (expr.cause === undefined) {
    combinedOutcome = buildCheckOutcomeIExpr(
      st,
      expr.op,
      expr.refinement,
      expr.left,
      expr.right,
      expr.l,
      ctx,
      scope,
      level
    );
  } else if (A.isSOpRaisesNot(expr.op)) {
    const causeOut = buildCheckOutcomeIExpr(st, expr.op, undefined, expr.cause, undefined, expr.cause.l, ctx, scope, level);
    const mainOut = buildCheckOutcomeIExpr(st, expr.op, undefined, expr.left, undefined, expr.l, ctx, scope, level);
    combinedOutcome = wrapBecausePair(causeOut, mainOut);
  } else if (A.isSOpRaises(expr.op) || A.isSOpRaisesOther(expr.op)) {
    const rInf = inferExpr(st, expr.right!, ctx, scope, level, ityStr);
    constrainSub(st, rInf.ty, ityStr, expr.right!.l);
    const rSlotEntry: LocalEntry = { name: null, scheme: { binders: [], bodyTy: ityStr }, shadowedInFrame: false };
    const innerCtx = [rSlotEntry, ...ctx];
    const preR = { right: { ir: { tag: 'ibvar', idx: 0, ty: ityStr, loc: expr.right!.l } as IExpr, ty: ityStr } };
    const causeOut = buildCheckOutcomeIExpr(st, expr.op, undefined, expr.cause, expr.right, expr.cause.l, innerCtx, scope, level, preR);
    const mainOut = buildCheckOutcomeIExpr(st, expr.op, undefined, expr.left, expr.right, expr.l, innerCtx, scope, level, preR);
    combinedOutcome = {
      tag: 'itry_catch',
      body: {
        tag: 'ilet',
        ty: ityStr,
        val: { tag: 'iascribe', expr: rInf.iexpr, targetTy: ityStr, loc: expr.right!.l },
        body: wrapBecausePair(causeOut, mainOut),
        loc: expr.l,
      },
      handler: mkUnexpectedOuterCatch(expr.l),
      resTy: outTupleTy,
      loc: expr.l,
    };
  } else if (A.isSOpRaisesSatisfies(expr.op) || A.isSOpRaisesViolates(expr.op)) {
    const expPredTy = ityArrow([ityTop], ityBool);
    const pInf = inferExpr(st, expr.right!, ctx, scope, level, expPredTy);
    constrainSub(st, pInf.ty, expPredTy, expr.right!.l);
    const pSlotEntry: LocalEntry = { name: null, scheme: { binders: [], bodyTy: expPredTy }, shadowedInFrame: false };
    const innerCtx = [pSlotEntry, ...ctx];
    const preR = { right: { ir: { tag: 'ibvar', idx: 0, ty: expPredTy, loc: expr.right!.l } as IExpr, ty: expPredTy } };
    const causeOut = buildCheckOutcomeIExpr(st, expr.op, undefined, expr.cause, expr.right, expr.cause.l, innerCtx, scope, level, preR);
    const mainOut = buildCheckOutcomeIExpr(st, expr.op, undefined, expr.left, expr.right, expr.l, innerCtx, scope, level, preR);
    combinedOutcome = {
      tag: 'itry_catch',
      body: {
        tag: 'ilet',
        ty: expPredTy,
        val: { tag: 'iascribe', expr: pInf.iexpr, targetTy: expPredTy, loc: expr.right!.l },
        body: wrapBecausePair(causeOut, mainOut),
        loc: expr.l,
      },
      handler: mkUnexpectedOuterCatch(expr.l),
      resTy: outTupleTy,
      loc: expr.l,
    };
  } else if (A.isSOpSatisfies(expr.op) || A.isSOpSatisfiesNot(expr.op)) {
    const { iexpr: lIr, ty: lTy } = inferExpr(st, expr.left, ctx, scope, level);
    const { iexpr: cIr, ty: cTy } = inferExpr(st, expr.cause, ctx, scope, level);
    const subjJoinTy = joinInferTypes(st, lTy, cTy, expr.l);
    const expPredTy = ityArrow([subjJoinTy], ityBool);
    const pInf = inferExpr(st, expr.right!, ctx, scope, level, expPredTy);
    constrainSub(st, pInf.ty, expPredTy, expr.right!.l);

    const bLAt2: IExpr = { tag: 'iascribe', expr: { tag: 'ibvar', idx: 1, ty: lTy, loc: expr.left.l }, targetTy: subjJoinTy, loc: expr.left.l };
    const bPredAt2: IExpr = { tag: 'ibvar', idx: 0, ty: expPredTy, loc: expr.right!.l };
    const bPredAt3: IExpr = { tag: 'ibvar', idx: 1, ty: expPredTy, loc: expr.right!.l };
    const bCAt3: IExpr = { tag: 'iascribe', expr: { tag: 'ibvar', idx: 0, ty: cTy, loc: expr.cause.l }, targetTy: subjJoinTy, loc: expr.cause.l };

    const causeCmp = buildCheckOutcomeIExpr(
      st,
      expr.op,
      undefined,
      expr.cause,
      expr.right,
      expr.cause.l,
      ctx,
      scope,
      level,
      {
        left: { ir: bCAt3, ty: subjJoinTy },
        right: { ir: bPredAt3, ty: expPredTy },
      }
    );
    const causeOutAt2: IExpr = {
      tag: 'itry_catch',
      body: {
        tag: 'ilet',
        ty: cTy,
        val: shiftIExprBvars(st, cIr, 2, 0),
        body: causeCmp,
        loc: expr.cause.l,
      },
      handler: mkUnexpectedOuterCatch(expr.cause.l),
      resTy: outTupleTy,
      loc: expr.cause.l,
    };
    const mainOutAt2 = buildCheckOutcomeIExpr(
      st,
      expr.op,
      undefined,
      expr.left,
      expr.right,
      expr.l,
      ctx,
      scope,
      level,
      {
        left: { ir: bLAt2, ty: subjJoinTy },
        right: { ir: bPredAt2, ty: expPredTy },
      }
    );
    combinedOutcome = {
      tag: 'itry_catch',
      body: {
        tag: 'ilet',
        ty: lTy,
        val: lIr,
        body: {
          tag: 'ilet',
          ty: expPredTy,
          val: shiftIExprBvars(st, { tag: 'iascribe', expr: pInf.iexpr, targetTy: expPredTy, loc: expr.right!.l }, 1, 0),
          body: wrapBecausePair(causeOutAt2, mainOutAt2),
          loc: expr.l,
        },
        loc: expr.l,
      },
      handler: mkUnexpectedOuterCatch(expr.l),
      resTy: outTupleTy,
      loc: expr.l,
    };
  } else {
    const hasTopHint = (t0: ITy): boolean => {
      const t = deref(t0);
      if (t.tag === 'top') return true;
      if (t.tag === 'tuple') return t.elems.some((e) => hasTopHint(e));
      if (t.tag === 'record') return t.fields.some((f) => hasTopHint(f.ty));
      if (t.tag === 'raw_array') return hasTopHint(t.ty);
      if (t.tag === 'data') return t.args.some((a) => hasTopHint(a.ty));
      return false;
    };
    const { iexpr: lIr, ty: lTy } = inferExpr(st, expr.left, ctx, scope, level);
    const { iexpr: rIr, ty: rTy } = inferExpr(st, expr.right!, ctx, scope, level, hasTopHint(lTy) ? lTy : undefined);
    const { iexpr: cIr, ty: cTy } = inferExpr(st, expr.cause, ctx, scope, level);

    if (expr.refinement !== undefined) {
      const subjJoinTy = joinInferTypes(st, lTy, cTy, expr.l);
      const expRefTy = ityArrow([subjJoinTy, rTy], ityBool);
      const refInf = inferExpr(st, expr.refinement, ctx, scope, level, expRefTy);
      constrainSub(st, refInf.ty, expRefTy, expr.refinement.l);

      const bRefAt3: IExpr = { tag: 'ibvar', idx: 2, ty: expRefTy, loc: expr.refinement.l };
      const bLAt3: IExpr = { tag: 'iascribe', expr: { tag: 'ibvar', idx: 1, ty: lTy, loc: expr.left.l }, targetTy: subjJoinTy, loc: expr.left.l };
      const bRAt3: IExpr = { tag: 'ibvar', idx: 0, ty: rTy, loc: expr.right!.l };

      const bRefAt4: IExpr = { tag: 'ibvar', idx: 3, ty: expRefTy, loc: expr.refinement.l };
      const bRAt4: IExpr = { tag: 'ibvar', idx: 1, ty: rTy, loc: expr.right!.l };
      const bCAt4: IExpr = { tag: 'iascribe', expr: { tag: 'ibvar', idx: 0, ty: cTy, loc: expr.cause.l }, targetTy: subjJoinTy, loc: expr.cause.l };

      const causeCmp = buildCheckOutcomeIExpr(
        st,
        expr.op,
        undefined,
        expr.cause,
        expr.right,
        expr.cause.l,
        ctx,
        scope,
        level,
        {
          left: { ir: bCAt4, ty: subjJoinTy },
          right: { ir: bRAt4, ty: rTy },
          ref: { ir: bRefAt4, ty: expRefTy },
        }
      );
      const causeOutAt3: IExpr = {
        tag: 'itry_catch',
        body: {
          tag: 'ilet',
          ty: cTy,
          val: shiftIExprBvars(st, cIr, 3, 0),
          body: causeCmp,
          loc: expr.cause.l,
        },
        handler: mkUnexpectedOuterCatch(expr.cause.l),
        resTy: outTupleTy,
        loc: expr.cause.l,
      };
      const mainOutAt3 = buildCheckOutcomeIExpr(
        st,
        expr.op,
        undefined,
        expr.left,
        expr.right,
        expr.l,
        ctx,
        scope,
        level,
        {
          left: { ir: bLAt3, ty: subjJoinTy },
          right: { ir: bRAt3, ty: rTy },
          ref: { ir: bRefAt3, ty: expRefTy },
        }
      );
      combinedOutcome = {
        tag: 'itry_catch',
        body: {
          tag: 'ilet',
          ty: expRefTy,
          val: { tag: 'iascribe', expr: refInf.iexpr, targetTy: expRefTy, loc: expr.refinement.l },
          body: {
            tag: 'ilet',
            ty: lTy,
            val: shiftIExprBvars(st, lIr, 1, 0),
            body: {
              tag: 'ilet',
              ty: rTy,
              val: shiftIExprBvars(st, rIr, 2, 0),
              body: wrapBecausePair(causeOutAt3, mainOutAt3),
              loc: expr.l,
            },
            loc: expr.l,
          },
          loc: expr.l,
        },
        handler: mkUnexpectedOuterCatch(expr.l),
        resTy: outTupleTy,
        loc: expr.l,
      };
    } else {
      const bLAt2: IExpr = { tag: 'ibvar', idx: 1, ty: lTy, loc: expr.left.l };
      const bRAt2: IExpr = { tag: 'ibvar', idx: 0, ty: rTy, loc: expr.right!.l };
      const bRAt3: IExpr = { tag: 'ibvar', idx: 1, ty: rTy, loc: expr.right!.l };
      const bCAt3: IExpr = { tag: 'ibvar', idx: 0, ty: cTy, loc: expr.cause.l };

      const causeCmp = buildCheckOutcomeIExpr(
        st,
        expr.op,
        undefined,
        expr.cause,
        expr.right,
        expr.cause.l,
        ctx,
        scope,
        level,
        {
          left: { ir: bCAt3, ty: cTy },
          right: { ir: bRAt3, ty: rTy },
        }
      );
      const causeOutAt2: IExpr = {
        tag: 'itry_catch',
        body: {
          tag: 'ilet',
          ty: cTy,
          val: shiftIExprBvars(st, cIr, 2, 0),
          body: causeCmp,
          loc: expr.cause.l,
        },
        handler: mkUnexpectedOuterCatch(expr.cause.l),
        resTy: outTupleTy,
        loc: expr.cause.l,
      };
      const mainOutAt2 = buildCheckOutcomeIExpr(
        st,
        expr.op,
        undefined,
        expr.left,
        expr.right,
        expr.l,
        ctx,
        scope,
        level,
        {
          left: { ir: bLAt2, ty: lTy },
          right: { ir: bRAt2, ty: rTy },
        }
      );
      combinedOutcome = {
        tag: 'itry_catch',
        body: {
          tag: 'ilet',
          ty: lTy,
          val: lIr,
          body: {
            tag: 'ilet',
            ty: rTy,
            val: shiftIExprBvars(st, rIr, 1, 0),
            body: wrapBecausePair(causeOutAt2, mainOutAt2),
            loc: expr.l,
          },
          loc: expr.l,
        },
        handler: mkUnexpectedOuterCatch(expr.l),
        resTy: outTupleTy,
        loc: expr.l,
      };
    }
  }

  const bOut: IExpr = { tag: 'ibvar', idx: 0, ty: outTupleTy, loc: expr.l };
  const passedField: IExpr = { tag: 'ituple_get', tup: bOut, tupTy: outTupleTy, idx: 0, elemTy: ityBool, loc: expr.l };
  const msgField: IExpr = { tag: 'ituple_get', tup: bOut, tupTy: outTupleTy, idx: 1, elemTy: ityStr, loc: expr.l };
  const opTagField: IExpr = { tag: 'ituple_get', tup: bOut, tupTy: outTupleTy, idx: 2, elemTy: ityStr, loc: expr.l };
  const leftField: IExpr = { tag: 'ituple_get', tup: bOut, tupTy: outTupleTy, idx: 3, elemTy: ityTop, loc: expr.l };
  const rightField: IExpr = { tag: 'ituple_get', tup: bOut, tupTy: outTupleTy, idx: 4, elemTy: ityTop, loc: expr.l };
  const appendIr = mkAppendCheckLog(st, 
    blockTitle,
    locStr,
    passedField,
    msgField,
    opTagField,
    leftField,
    rightField,
    expr.l
  );
  return {
    iexpr: {
      tag: 'ilet',
      ty: outTupleTy,
      val: combinedOutcome,
      body: appendIr,
      loc: expr.l,
    },
    ty: ityNothing,
  };
}
