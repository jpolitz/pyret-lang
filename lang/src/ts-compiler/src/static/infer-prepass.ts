import * as A from '../ast';
import * as CS from '../compile-structs';
import * as RED from '../render-error-display';
import { Loc } from '../srcloc';
import { checkWellFormed } from '../well-formed';
import { StaticCompileError, StaticTypeError } from './errors';
import { ValueOriginInfo } from './infer-types';
import { isARecordRow, isASingStr } from './parse';

export function unwrapParens(e: A.Expr): A.Expr {
  let cur = e;
  while (A.isSParen(cur) || A.isSHintExp(cur)) {
    cur = A.isSParen(cur) ? cur.expr : cur.exp;
  }
  return cur;
}

export function checkNoMixedBinops(parentLoc: Loc, opL: Loc, op: string, child: A.Expr): void {
  if (A.isSOp(child)) {
    if (child.op !== op) {
      throw new StaticTypeError(
        `Cannot mix binary operators '${op.substring(2)}' and '${child.op.substring(2)}' without parentheses`,
        parentLoc
      );
    }
    checkNoMixedBinops(parentLoc, opL, op, child.left);
    checkNoMixedBinops(parentLoc, opL, op, child.right);
  }
}

export const OP_METHOD_NAMES: Readonly<Record<string, string>> = {
  'op+': '_plus',
  'op-': '_minus',
  'op*': '_times',
  'op/': '_divide',
  'op<': '_lessthan',
  'op<=': '_lessequal',
  'op>': '_greaterthan',
  'op>=': '_greaterequal',
};

export function bindNamesInPat(b: A.Bind, out: Set<string>): void {
  if (A.isSBind(b)) {
    if (!A.isSUnderscore(b.id)) out.add(b.id.toname());
  } else if (A.isSTupleBind(b)) {
    if (b.asName) bindNamesInPat(b.asName, out);
    for (const f of b.fields) bindNamesInPat(f, out);
  }
}

export function analyzeSelfUsageInExpr(
  selfName: string,
  methodNames: ReadonlySet<string>,
  expr: A.Expr,
  shadowed: ReadonlySet<string>,
  res: { callsSelfMethod: boolean; escapesSelf: boolean }
): void {
  if (shadowed.has(selfName)) return;
  if (A.isSParen(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.expr, shadowed, res);
    return;
  }
  if (A.isSHintExp(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.exp, shadowed, res);
    return;
  }
  if (A.isSId(expr) || A.isSIdLetrec(expr)) {
    if (!A.isSUnderscore(expr.id) && expr.id.toname() === selfName) {
      res.escapesSelf = true;
    }
    return;
  }
  if (A.isSDot(expr)) {
    const inner = unwrapParens(expr.obj);
    if ((A.isSId(inner) || A.isSIdLetrec(inner)) && !A.isSUnderscore(inner.id) && inner.id.toname() === selfName) {
      if (methodNames.has(expr.field)) {
        res.callsSelfMethod = true;
      }
      return;
    }
    analyzeSelfUsageInExpr(selfName, methodNames, expr.obj, shadowed, res);
    return;
  }
  if (A.isSApp(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr._fun, shadowed, res);
    for (const a of expr.args) analyzeSelfUsageInExpr(selfName, methodNames, a, shadowed, res);
    return;
  }
  if (A.isSInstantiate(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.expr, shadowed, res);
    return;
  }
  if (A.isSOp(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.left, shadowed, res);
    analyzeSelfUsageInExpr(selfName, methodNames, expr.right, shadowed, res);
    return;
  }
  if (A.isSUserBlock(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.body, shadowed, res);
    return;
  }
  if (A.isSBlock(expr)) {
    const nextSh = new Set(shadowed);
    for (const st of expr.stmts) {
      if (A.isSFun(st)) nextSh.add(st.name);
    }
    for (const st of expr.stmts) {
      if (A.isSLet(st) || A.isSVar(st)) {
        analyzeSelfUsageInExpr(selfName, methodNames, st.value, nextSh, res);
        bindNamesInPat(st.name, nextSh);
      } else if (A.isSRec(st)) {
        bindNamesInPat(st.name, nextSh);
        analyzeSelfUsageInExpr(selfName, methodNames, st.value, nextSh, res);
      } else if (A.isSFun(st)) {
        const fnSh = new Set(nextSh);
        for (const a of st.args) bindNamesInPat(a, fnSh);
        analyzeSelfUsageInExpr(selfName, methodNames, st.body, fnSh, res);
      } else {
        analyzeSelfUsageInExpr(selfName, methodNames, st, nextSh, res);
      }
    }
    return;
  }
  if (A.isSLam(expr) || A.isSMethod(expr)) {
    const fnSh = new Set(shadowed);
    for (const a of expr.args) bindNamesInPat(a, fnSh);
    analyzeSelfUsageInExpr(selfName, methodNames, expr.body, fnSh, res);
    return;
  }
  if (A.isSLetExpr(expr)) {
    const nextSh = new Set(shadowed);
    for (const b of expr.binds) {
      analyzeSelfUsageInExpr(selfName, methodNames, b.value, nextSh, res);
      bindNamesInPat(b.b, nextSh);
    }
    analyzeSelfUsageInExpr(selfName, methodNames, expr.body, nextSh, res);
    return;
  }
  if (A.isSLetrec(expr)) {
    const nextSh = new Set(shadowed);
    for (const b of expr.binds) bindNamesInPat(b.b, nextSh);
    for (const b of expr.binds) analyzeSelfUsageInExpr(selfName, methodNames, b.value, nextSh, res);
    analyzeSelfUsageInExpr(selfName, methodNames, expr.body, nextSh, res);
    return;
  }
  if (A.isSTypeLetExpr(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.body, shadowed, res);
    return;
  }
  if (A.isSIfElse(expr) || A.isSIfPipeElse(expr)) {
    for (const br of expr.branches) {
      analyzeSelfUsageInExpr(selfName, methodNames, br.test, shadowed, res);
      analyzeSelfUsageInExpr(selfName, methodNames, br.body, shadowed, res);
    }
    analyzeSelfUsageInExpr(selfName, methodNames, expr._else, shadowed, res);
    return;
  }
  if (A.isSIfPipe(expr) || A.isSIf(expr)) {
    for (const br of expr.branches) {
      analyzeSelfUsageInExpr(selfName, methodNames, br.test, shadowed, res);
      analyzeSelfUsageInExpr(selfName, methodNames, br.body, shadowed, res);
    }
    return;
  }
  if (A.isSWhen(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.test, shadowed, res);
    analyzeSelfUsageInExpr(selfName, methodNames, expr.block, shadowed, res);
    return;
  }
  if (A.isSCases(expr) || A.isSCasesElse(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.val, shadowed, res);
    for (const br of expr.branches) {
      const brSh = new Set(shadowed);
      if (A.isSCasesBranch(br)) {
        for (const cb of br.args) bindNamesInPat(cb.bind, brSh);
      }
      analyzeSelfUsageInExpr(selfName, methodNames, br.body, brSh, res);
    }
    if (A.isSCasesElse(expr)) {
      analyzeSelfUsageInExpr(selfName, methodNames, expr._else, shadowed, res);
    }
    return;
  }
  if (A.isSTuple(expr)) {
    for (const f of expr.fields) analyzeSelfUsageInExpr(selfName, methodNames, f, shadowed, res);
    return;
  }
  if (A.isSTupleGet(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.tup, shadowed, res);
    return;
  }
  if (A.isSObj(expr)) {
    for (const m of expr.fields) {
      if (A.isSDataField(m)) {
        analyzeSelfUsageInExpr(selfName, methodNames, m.value, shadowed, res);
      } else if (A.isSMethodField(m)) {
        const mSh = new Set(shadowed);
        for (const a of m.args) bindNamesInPat(a, mSh);
        analyzeSelfUsageInExpr(selfName, methodNames, m.body, mSh, res);
      }
    }
    return;
  }
  if (A.isSExtend(expr)) {
    const innerSupe = unwrapParens(expr.supe);
    if (!((A.isSId(innerSupe) || A.isSIdLetrec(innerSupe)) && !A.isSUnderscore(innerSupe.id) && innerSupe.id.toname() === selfName)) {
      analyzeSelfUsageInExpr(selfName, methodNames, expr.supe, shadowed, res);
    }
    for (const m of expr.fields) {
      if (A.isSDataField(m)) {
        analyzeSelfUsageInExpr(selfName, methodNames, m.value, shadowed, res);
      } else if (A.isSMethodField(m)) {
        const mSh = new Set(shadowed);
        for (const a of m.args) bindNamesInPat(a, mSh);
        analyzeSelfUsageInExpr(selfName, methodNames, m.body, mSh, res);
      }
    }
    return;
  }
  if (A.isSBracket(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.obj, shadowed, res);
    analyzeSelfUsageInExpr(selfName, methodNames, expr.key, shadowed, res);
    return;
  }
  if (A.isSConstruct(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.constructorVal, shadowed, res);
    for (const v of expr.values) analyzeSelfUsageInExpr(selfName, methodNames, v, shadowed, res);
    return;
  }
  if (A.isSFor(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.iterator, shadowed, res);
    const fSh = new Set(shadowed);
    for (const b of expr.bindings) {
      analyzeSelfUsageInExpr(selfName, methodNames, b.value, shadowed, res);
      bindNamesInPat(b.bind, fSh);
    }
    analyzeSelfUsageInExpr(selfName, methodNames, expr.body, fSh, res);
    return;
  }
  if (A.isSTable(expr)) {
    for (const r of expr.rows) {
      for (const el of r.elems) analyzeSelfUsageInExpr(selfName, methodNames, el, shadowed, res);
    }
    return;
  }
  if (A.isSTableSelect(expr) || A.isSTableOrder(expr) || A.isSTableExtract(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.table, shadowed, res);
    return;
  }
  if (A.isSTableFilter(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.columnBinds.table, shadowed, res);
    const tSh = new Set(shadowed);
    for (const b of expr.columnBinds.binds) bindNamesInPat(b, tSh);
    analyzeSelfUsageInExpr(selfName, methodNames, expr.predicate, tSh, res);
    return;
  }
  if (A.isSTableUpdate(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.columnBinds.table, shadowed, res);
    const tSh = new Set(shadowed);
    for (const b of expr.columnBinds.binds) bindNamesInPat(b, tSh);
    for (const u of expr.updates) {
      if (A.isSDataField(u)) analyzeSelfUsageInExpr(selfName, methodNames, u.value, tSh, res);
    }
    return;
  }
  if (A.isSTableExtend(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.columnBinds.table, shadowed, res);
    const tSh = new Set(shadowed);
    for (const b of expr.columnBinds.binds) bindNamesInPat(b, tSh);
    for (const ex of expr.extensions) {
      if (A.isSTableExtendField(ex)) analyzeSelfUsageInExpr(selfName, methodNames, ex.value, tSh, res);
      else if (A.isSTableExtendReducer(ex)) analyzeSelfUsageInExpr(selfName, methodNames, ex.reducer, shadowed, res);
    }
    return;
  }
  if (A.isSLoadTable(expr)) {
    for (const sp of expr.spec) {
      if (A.isSTableSrc(sp)) analyzeSelfUsageInExpr(selfName, methodNames, sp.src, shadowed, res);
      else if (A.isSSanitize(sp)) analyzeSelfUsageInExpr(selfName, methodNames, sp.sanitizer, shadowed, res);
    }
    return;
  }
  if (A.isSCheckExpr(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.expr, shadowed, res);
    return;
  }
  if (A.isSAssign(expr)) {
    if (expr.id.toname() === selfName && !shadowed.has(selfName)) {
      res.escapesSelf = true;
    }
    analyzeSelfUsageInExpr(selfName, methodNames, expr.value, shadowed, res);
    return;
  }
  if (A.isSUpdate(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.supe, shadowed, res);
    for (const m of expr.fields) {
      if (A.isSDataField(m)) analyzeSelfUsageInExpr(selfName, methodNames, m.value, shadowed, res);
    }
    return;
  }
  if (A.isSArray(expr)) {
    for (const v of expr.values) analyzeSelfUsageInExpr(selfName, methodNames, v, shadowed, res);
    return;
  }
  if (A.isSReactor(expr)) {
    for (const m of expr.fields) {
      if (A.isSDataField(m)) {
        analyzeSelfUsageInExpr(selfName, methodNames, m.value, shadowed, res);
      } else if (A.isSEventField(m)) {
        for (const a of m.args) analyzeSelfUsageInExpr(selfName, methodNames, a, shadowed, res);
        analyzeSelfUsageInExpr(selfName, methodNames, m.value, shadowed, res);
      }
    }
    return;
  }
  if (A.isSCheck(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.body, shadowed, res);
    return;
  }
  if (A.isSCheckTest(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.left, shadowed, res);
    if (expr.right) analyzeSelfUsageInExpr(selfName, methodNames, expr.right, shadowed, res);
    if (expr.refinement) analyzeSelfUsageInExpr(selfName, methodNames, expr.refinement, shadowed, res);
    if (expr.cause) analyzeSelfUsageInExpr(selfName, methodNames, expr.cause, shadowed, res);
    return;
  }
  if (A.isSSpyBlock(expr)) {
    if (expr.message) analyzeSelfUsageInExpr(selfName, methodNames, expr.message, shadowed, res);
    for (const f of expr.contents) {
      analyzeSelfUsageInExpr(selfName, methodNames, f.value, shadowed, res);
    }
    return;
  }
}

export function collectFreeTargetRefsInAnn(
  ann: A.Ann,
  targets: ReadonlySet<string>,
  shadowed: ReadonlySet<string>,
  out: Set<string>
): void {
  if (isASingStr(ann)) {
    return;
  }
  if (A.isAPred(ann)) {
    collectFreeTargetRefsInAnn(ann.ann, targets, shadowed, out);
    collectFreeTargetRefsInExpr(ann.exp, targets, shadowed, out);
    return;
  }
  if (A.isAApp(ann)) {
    collectFreeTargetRefsInAnn(ann.ann, targets, shadowed, out);
    for (const a of ann.args) collectFreeTargetRefsInAnn(a, targets, shadowed, out);
    return;
  }
  if (A.isAArrow(ann)) {
    for (const a of ann.args) collectFreeTargetRefsInAnn(a, targets, shadowed, out);
    collectFreeTargetRefsInAnn(ann.ret, targets, shadowed, out);
    return;
  }
  if (A.isAArrowArgnames(ann)) {
    for (const a of ann.args) collectFreeTargetRefsInAnn(a.ann, targets, shadowed, out);
    collectFreeTargetRefsInAnn(ann.ret, targets, shadowed, out);
    return;
  }
  if (A.isAMethod(ann)) {
    for (const a of ann.args) collectFreeTargetRefsInAnn(a, targets, shadowed, out);
    collectFreeTargetRefsInAnn(ann.ret, targets, shadowed, out);
    return;
  }
  if (isARecordRow(ann)) {
    for (const f of ann.fields) collectFreeTargetRefsInAnn(f.ann, targets, shadowed, out);
    for (const kf of ann.keyFields) collectFreeTargetRefsInAnn(kf.ann, targets, shadowed, out);
    if (ann.rowTail) {
      if (ann.rowTail.kind === 'slush' && ann.rowTail.ty) {
        collectFreeTargetRefsInAnn(ann.rowTail.ty, targets, shadowed, out);
      } else if (ann.rowTail.kind === 'row-var') {
        collectFreeTargetRefsInAnn(ann.rowTail.ann, targets, shadowed, out);
      }
    }
    return;
  }
  if (A.isARecord(ann)) {
    for (const f of ann.fields) collectFreeTargetRefsInAnn(f.ann, targets, shadowed, out);
    return;
  }
  if (A.isATuple(ann)) {
    for (const f of ann.fields) collectFreeTargetRefsInAnn(f, targets, shadowed, out);
    return;
  }
  if (A.isAChecked(ann)) {
    collectFreeTargetRefsInAnn(ann.residual, targets, shadowed, out);
  }
}

export function collectFreeTargetRefsInBind(
  b: A.Bind,
  targets: ReadonlySet<string>,
  shadowed: ReadonlySet<string>,
  out: Set<string>
): void {
  if (A.isSBind(b)) {
    collectFreeTargetRefsInAnn(b.ann, targets, shadowed, out);
  } else if (A.isSTupleBind(b)) {
    if (b.asName) collectFreeTargetRefsInBind(b.asName, targets, shadowed, out);
    for (const f of b.fields) collectFreeTargetRefsInBind(f, targets, shadowed, out);
  }
}

export function collectFreeTargetRefsInExpr(
  expr: A.Expr,
  targets: ReadonlySet<string>,
  shadowed: ReadonlySet<string>,
  out: Set<string>
): void {
  if (A.isSParen(expr)) {
    collectFreeTargetRefsInExpr(expr.expr, targets, shadowed, out);
    return;
  }
  if (A.isSHintExp(expr)) {
    collectFreeTargetRefsInExpr(expr.exp, targets, shadowed, out);
    return;
  }
  if (A.isSId(expr) || A.isSIdLetrec(expr)) {
    if (!A.isSUnderscore(expr.id)) {
      const nm = expr.id.toname();
      if (targets.has(nm) && !shadowed.has(nm)) {
        out.add(nm);
      }
    }
    return;
  }
  if (A.isSDot(expr) || A.isSGetBang(expr)) {
    collectFreeTargetRefsInExpr(expr.obj, targets, shadowed, out);
    return;
  }
  if (A.isSApp(expr)) {
    collectFreeTargetRefsInExpr(expr._fun, targets, shadowed, out);
    for (const a of expr.args) collectFreeTargetRefsInExpr(a, targets, shadowed, out);
    return;
  }
  if (A.isSInstantiate(expr)) {
    for (const p of expr.params) collectFreeTargetRefsInAnn(p, targets, shadowed, out);
    collectFreeTargetRefsInExpr(expr.expr, targets, shadowed, out);
    return;
  }
  if (A.isSOp(expr)) {
    collectFreeTargetRefsInExpr(expr.left, targets, shadowed, out);
    collectFreeTargetRefsInExpr(expr.right, targets, shadowed, out);
    return;
  }
  if (A.isSUserBlock(expr)) {
    collectFreeTargetRefsInExpr(expr.body, targets, shadowed, out);
    return;
  }
  if (A.isSBlock(expr)) {
    const curSh = new Set(shadowed);
    let i = 0;
    while (i < expr.stmts.length) {
      const st = expr.stmts[i];
      if (A.isSFun(st) || A.isSContract(st)) {
        let j = i;
        while (j < expr.stmts.length && (A.isSFun(expr.stmts[j]) || A.isSContract(expr.stmts[j]))) {
          const cur = expr.stmts[j];
          if (A.isSFun(cur)) curSh.add(cur.name);
          j++;
        }
        for (let k = i; k < j; k++) {
          const cur = expr.stmts[k];
          if (A.isSContract(cur)) {
            collectFreeTargetRefsInAnn(cur.ann, targets, curSh, out);
          } else if (A.isSFun(cur)) {
            const fnSh = new Set(curSh);
            for (const a of cur.args) {
              collectFreeTargetRefsInBind(a, targets, curSh, out);
              bindNamesInPat(a, fnSh);
            }
            collectFreeTargetRefsInAnn(cur.ann, targets, fnSh, out);
            collectFreeTargetRefsInExpr(cur.body, targets, fnSh, out);
          }
        }
        i = j;
        continue;
      }
      if (A.isSLet(st) || A.isSVar(st)) {
        collectFreeTargetRefsInBind(st.name, targets, curSh, out);
        collectFreeTargetRefsInExpr(st.value, targets, curSh, out);
        bindNamesInPat(st.name, curSh);
      } else if (A.isSRec(st)) {
        bindNamesInPat(st.name, curSh);
        collectFreeTargetRefsInBind(st.name, targets, curSh, out);
        collectFreeTargetRefsInExpr(st.value, targets, curSh, out);
      } else if (A.isSData(st)) {
        curSh.add(`is-${st.name}`);
        for (const v of st.variants) {
          curSh.add(v.name);
          curSh.add(`is-${v.name}`);
        }
      } else {
        collectFreeTargetRefsInExpr(st, targets, curSh, out);
      }
      i++;
    }
    return;
  }
  if (A.isSLam(expr) || A.isSMethod(expr)) {
    const fnSh = new Set(shadowed);
    for (const a of expr.args) {
      collectFreeTargetRefsInBind(a, targets, shadowed, out);
      bindNamesInPat(a, fnSh);
    }
    collectFreeTargetRefsInAnn(expr.ann, targets, fnSh, out);
    collectFreeTargetRefsInExpr(expr.body, targets, fnSh, out);
    return;
  }
  if (A.isSLetExpr(expr)) {
    const curSh = new Set(shadowed);
    for (const b of expr.binds) {
      collectFreeTargetRefsInBind(b.b, targets, curSh, out);
      collectFreeTargetRefsInExpr(b.value, targets, curSh, out);
      bindNamesInPat(b.b, curSh);
    }
    collectFreeTargetRefsInExpr(expr.body, targets, curSh, out);
    return;
  }
  if (A.isSLetrec(expr)) {
    const curSh = new Set(shadowed);
    for (const b of expr.binds) bindNamesInPat(b.b, curSh);
    for (const b of expr.binds) {
      collectFreeTargetRefsInBind(b.b, targets, curSh, out);
      collectFreeTargetRefsInExpr(b.value, targets, curSh, out);
    }
    collectFreeTargetRefsInExpr(expr.body, targets, curSh, out);
    return;
  }
  if (A.isSTypeLetExpr(expr)) {
    collectFreeTargetRefsInExpr(expr.body, targets, shadowed, out);
    return;
  }
  if (A.isSIfElse(expr) || A.isSIfPipeElse(expr)) {
    for (const br of expr.branches) {
      collectFreeTargetRefsInExpr(br.test, targets, shadowed, out);
      collectFreeTargetRefsInExpr(br.body, targets, shadowed, out);
    }
    collectFreeTargetRefsInExpr(expr._else, targets, shadowed, out);
    return;
  }
  if (A.isSIfPipe(expr) || A.isSIf(expr)) {
    for (const br of expr.branches) {
      collectFreeTargetRefsInExpr(br.test, targets, shadowed, out);
      collectFreeTargetRefsInExpr(br.body, targets, shadowed, out);
    }
    return;
  }
  if (A.isSWhen(expr)) {
    collectFreeTargetRefsInExpr(expr.test, targets, shadowed, out);
    collectFreeTargetRefsInExpr(expr.block, targets, shadowed, out);
    return;
  }
  if (A.isSCases(expr) || A.isSCasesElse(expr)) {
    collectFreeTargetRefsInAnn(expr.typ, targets, shadowed, out);
    collectFreeTargetRefsInExpr(expr.val, targets, shadowed, out);
    for (const br of expr.branches) {
      const brSh = new Set(shadowed);
      if (A.isSCasesBranch(br)) {
        for (const cb of br.args) {
          collectFreeTargetRefsInBind(cb.bind, targets, shadowed, out);
          bindNamesInPat(cb.bind, brSh);
        }
      }
      collectFreeTargetRefsInExpr(br.body, targets, brSh, out);
    }
    if (A.isSCasesElse(expr)) {
      collectFreeTargetRefsInExpr(expr._else, targets, shadowed, out);
    }
    return;
  }
  if (A.isSTuple(expr)) {
    for (const f of expr.fields) collectFreeTargetRefsInExpr(f, targets, shadowed, out);
    return;
  }
  if (A.isSTupleGet(expr)) {
    collectFreeTargetRefsInExpr(expr.tup, targets, shadowed, out);
    return;
  }
  if (A.isSObj(expr)) {
    for (const m of expr.fields) {
      if (A.isSDataField(m)) {
        collectFreeTargetRefsInExpr(m.value, targets, shadowed, out);
      } else if (A.isSMethodField(m)) {
        const mSh = new Set(shadowed);
        for (const a of m.args) {
          collectFreeTargetRefsInBind(a, targets, shadowed, out);
          bindNamesInPat(a, mSh);
        }
        collectFreeTargetRefsInAnn(m.ann, targets, mSh, out);
        collectFreeTargetRefsInExpr(m.body, targets, mSh, out);
      }
    }
    return;
  }
  if (A.isSExtend(expr)) {
    collectFreeTargetRefsInExpr(expr.supe, targets, shadowed, out);
    for (const m of expr.fields) {
      if (A.isSDataField(m)) {
        collectFreeTargetRefsInExpr(m.value, targets, shadowed, out);
      } else if (A.isSMethodField(m)) {
        const mSh = new Set(shadowed);
        for (const a of m.args) {
          collectFreeTargetRefsInBind(a, targets, shadowed, out);
          bindNamesInPat(a, mSh);
        }
        collectFreeTargetRefsInAnn(m.ann, targets, mSh, out);
        collectFreeTargetRefsInExpr(m.body, targets, mSh, out);
      }
    }
    return;
  }
  if (A.isSBracket(expr)) {
    collectFreeTargetRefsInExpr(expr.obj, targets, shadowed, out);
    collectFreeTargetRefsInExpr(expr.key, targets, shadowed, out);
    return;
  }
  if (A.isSConstruct(expr)) {
    collectFreeTargetRefsInExpr(expr.constructorVal, targets, shadowed, out);
    for (const v of expr.values) collectFreeTargetRefsInExpr(v, targets, shadowed, out);
    return;
  }
  if (A.isSFor(expr)) {
    collectFreeTargetRefsInExpr(expr.iterator, targets, shadowed, out);
    const fSh = new Set(shadowed);
    for (const b of expr.bindings) {
      collectFreeTargetRefsInBind(b.bind, targets, shadowed, out);
      collectFreeTargetRefsInExpr(b.value, targets, shadowed, out);
      bindNamesInPat(b.bind, fSh);
    }
    collectFreeTargetRefsInAnn(expr.ann, targets, fSh, out);
    collectFreeTargetRefsInExpr(expr.body, targets, fSh, out);
    return;
  }
  if (A.isSTable(expr)) {
    for (const h of expr.headers) collectFreeTargetRefsInAnn(h.ann, targets, shadowed, out);
    for (const r of expr.rows) {
      for (const el of r.elems) collectFreeTargetRefsInExpr(el, targets, shadowed, out);
    }
    return;
  }
  if (A.isSTableSelect(expr) || A.isSTableOrder(expr) || A.isSTableExtract(expr)) {
    collectFreeTargetRefsInExpr(expr.table, targets, shadowed, out);
    return;
  }
  if (A.isSTableFilter(expr)) {
    collectFreeTargetRefsInExpr(expr.columnBinds.table, targets, shadowed, out);
    const tSh = new Set(shadowed);
    for (const b of expr.columnBinds.binds) {
      collectFreeTargetRefsInBind(b, targets, shadowed, out);
      bindNamesInPat(b, tSh);
    }
    collectFreeTargetRefsInExpr(expr.predicate, targets, tSh, out);
    return;
  }
  if (A.isSTableUpdate(expr)) {
    collectFreeTargetRefsInExpr(expr.columnBinds.table, targets, shadowed, out);
    const tSh = new Set(shadowed);
    for (const b of expr.columnBinds.binds) {
      collectFreeTargetRefsInBind(b, targets, shadowed, out);
      bindNamesInPat(b, tSh);
    }
    for (const u of expr.updates) {
      if (A.isSDataField(u)) collectFreeTargetRefsInExpr(u.value, targets, tSh, out);
    }
    return;
  }
  if (A.isSTableExtend(expr)) {
    collectFreeTargetRefsInExpr(expr.columnBinds.table, targets, shadowed, out);
    const tSh = new Set(shadowed);
    for (const b of expr.columnBinds.binds) {
      collectFreeTargetRefsInBind(b, targets, shadowed, out);
      bindNamesInPat(b, tSh);
    }
    for (const ex of expr.extensions) {
      if (A.isSTableExtendField(ex)) {
        collectFreeTargetRefsInAnn(ex.ann, targets, shadowed, out);
        collectFreeTargetRefsInExpr(ex.value, targets, tSh, out);
      } else if (A.isSTableExtendReducer(ex)) {
        collectFreeTargetRefsInAnn(ex.ann, targets, shadowed, out);
        collectFreeTargetRefsInExpr(ex.reducer, targets, shadowed, out);
      }
    }
    return;
  }
  if (A.isSLoadTable(expr)) {
    for (const h of expr.headers) collectFreeTargetRefsInAnn(h.ann, targets, shadowed, out);
    for (const sp of expr.spec) {
      if (A.isSTableSrc(sp)) collectFreeTargetRefsInExpr(sp.src, targets, shadowed, out);
      else if (A.isSSanitize(sp)) collectFreeTargetRefsInExpr(sp.sanitizer, targets, shadowed, out);
    }
    return;
  }
  if (A.isSCheckExpr(expr)) {
    collectFreeTargetRefsInAnn(expr.ann, targets, shadowed, out);
    collectFreeTargetRefsInExpr(expr.expr, targets, shadowed, out);
    return;
  }
  if (A.isSAssign(expr)) {
    const nm = expr.id.toname();
    if (targets.has(nm) && !shadowed.has(nm)) {
      out.add(nm);
    }
    collectFreeTargetRefsInExpr(expr.value, targets, shadowed, out);
    return;
  }
  if (A.isSUpdate(expr)) {
    collectFreeTargetRefsInExpr(expr.supe, targets, shadowed, out);
    for (const m of expr.fields) {
      if (A.isSDataField(m)) collectFreeTargetRefsInExpr(m.value, targets, shadowed, out);
    }
    return;
  }
  if (A.isSArray(expr)) {
    for (const v of expr.values) collectFreeTargetRefsInExpr(v, targets, shadowed, out);
    return;
  }
  if (A.isSReactor(expr)) {
    for (const m of expr.fields) {
      if (A.isSDataField(m)) {
        collectFreeTargetRefsInExpr(m.value, targets, shadowed, out);
      } else if (A.isSEventField(m)) {
        for (const a of m.args) collectFreeTargetRefsInExpr(a, targets, shadowed, out);
        collectFreeTargetRefsInExpr(m.value, targets, shadowed, out);
      }
    }
    return;
  }
  if (A.isSCheck(expr)) {
    collectFreeTargetRefsInExpr(expr.body, targets, shadowed, out);
    return;
  }
  if (A.isSCheckTest(expr)) {
    collectFreeTargetRefsInExpr(expr.left, targets, shadowed, out);
    if (expr.right) collectFreeTargetRefsInExpr(expr.right, targets, shadowed, out);
    if (expr.refinement) collectFreeTargetRefsInExpr(expr.refinement, targets, shadowed, out);
    if (expr.cause) collectFreeTargetRefsInExpr(expr.cause, targets, shadowed, out);
    return;
  }
  if (A.isSSpyBlock(expr)) {
    if (expr.message) collectFreeTargetRefsInExpr(expr.message, targets, shadowed, out);
    for (const f of expr.contents) {
      collectFreeTargetRefsInExpr(f.value, targets, shadowed, out);
    }
    return;
  }
}

let nextCurryCounter = 0;

export function nextFreshCurryId(): number {
  return nextCurryCounter++;
}

export function isUnderscoreExpr(e0: A.Expr): boolean {
  const e = unwrapParens(e0);
  return A.isSId(e) && A.isSUnderscore(e.id);
}

function mkCurryParam(loc: Loc): { bind: A.SBind; ref: A.SId } {
  const nm = new A.SName(loc, `$uc_${nextCurryCounter++}`);
  return {
    bind: new A.SBind(loc, false, nm, new A.ABlank()),
    ref: new A.SId(loc, nm),
  };
}

export function curryUnderscoreExpr(expr: A.Expr): A.SLam | undefined {
  if (A.isSOp(expr)) {
    const lUnder = isUnderscoreExpr(expr.left);
    const rUnder = isUnderscoreExpr(expr.right);
    if (!lUnder && !rUnder) return undefined;
    const params: A.Bind[] = [];
    let newLeft = expr.left;
    let newRight = expr.right;
    if (lUnder) {
      const p = mkCurryParam(expr.left.l);
      params.push(p.bind);
      newLeft = p.ref;
    }
    if (rUnder) {
      const p = mkCurryParam(expr.right.l);
      params.push(p.bind);
      newRight = p.ref;
    }
    return new A.SLam(
      expr.l,
      '',
      [],
      params,
      new A.ABlank(),
      '',
      new A.SOp(expr.l, expr.opL, expr.op, newLeft, newRight),
      undefined,
      undefined,
      false
    );
  }
  if (A.isSApp(expr)) {
    const fnUnw = unwrapParens(expr._fun);
    if (A.isSDot(fnUnw) && isUnderscoreExpr(fnUnw.obj)) {
      const recvP = mkCurryParam(fnUnw.obj.l);
      const params: A.Bind[] = [recvP.bind];
      const newArgs = expr.args.map((a) => {
        if (isUnderscoreExpr(a)) {
          const ap = mkCurryParam(a.l);
          params.push(ap.bind);
          return ap.ref;
        }
        return a;
      });
      return new A.SLam(
        expr.l,
        '',
        [],
        params,
        new A.ABlank(),
        '',
        new A.SApp(expr.l, new A.SDot(fnUnw.l, recvP.ref, fnUnw.field), newArgs),
        undefined,
        undefined,
        false
      );
    }
    const fnUnder = isUnderscoreExpr(expr._fun);
    const anyArgUnder = expr.args.some(isUnderscoreExpr);
    if (!fnUnder && !anyArgUnder) return undefined;
    const params: A.Bind[] = [];
    let newFn = expr._fun;
    if (fnUnder) {
      const fp = mkCurryParam(expr._fun.l);
      params.push(fp.bind);
      newFn = fp.ref;
    }
    const newArgs = expr.args.map((a) => {
      if (isUnderscoreExpr(a)) {
        const ap = mkCurryParam(a.l);
        params.push(ap.bind);
        return ap.ref;
      }
      return a;
    });
    return new A.SLam(
      expr.l,
      '',
      [],
      params,
      new A.ABlank(),
      '',
      new A.SApp(expr.l, newFn, newArgs),
      undefined,
      undefined,
      false
    );
  }
  if (A.isSDot(expr) && isUnderscoreExpr(expr.obj)) {
    const p = mkCurryParam(expr.obj.l);
    return new A.SLam(
      expr.l,
      '',
      [],
      [p.bind],
      new A.ABlank(),
      '',
      new A.SDot(expr.l, p.ref, expr.field),
      undefined,
      undefined,
      false
    );
  }
  if (A.isSBracket(expr)) {
    const oUnder = isUnderscoreExpr(expr.obj);
    const kUnder = isUnderscoreExpr(expr.key);
    if (!oUnder && !kUnder) return undefined;
    const params: A.Bind[] = [];
    let newObj = expr.obj;
    let newKey = expr.key;
    if (oUnder) {
      const p = mkCurryParam(expr.obj.l);
      params.push(p.bind);
      newObj = p.ref;
    }
    if (kUnder) {
      const p = mkCurryParam(expr.key.l);
      params.push(p.bind);
      newKey = p.ref;
    }
    return new A.SLam(
      expr.l,
      '',
      [],
      params,
      new A.ABlank(),
      '',
      new A.SBracket(expr.l, newObj, newKey),
      undefined,
      undefined,
      false
    );
  }
  if (A.isSTupleGet(expr) && isUnderscoreExpr(expr.tup)) {
    const p = mkCurryParam(expr.tup.l);
    return new A.SLam(
      expr.l,
      '',
      [],
      [p.bind],
      new A.ABlank(),
      '',
      new A.STupleGet(expr.l, p.ref, expr.index, expr.indexLoc),
      undefined,
      undefined,
      false
    );
  }
  if (A.isSExtend(expr) && isUnderscoreExpr(expr.supe)) {
    const p = mkCurryParam(expr.supe.l);
    return new A.SLam(
      expr.l,
      '',
      [],
      [p.bind],
      new A.ABlank(),
      '',
      new A.SExtend(expr.l, p.ref, expr.fields),
      undefined,
      undefined,
      false
    );
  }
  if (A.isSGetBang(expr) && isUnderscoreExpr(expr.obj)) {
    const p = mkCurryParam(expr.obj.l);
    return new A.SLam(
      expr.l,
      '',
      [],
      [p.bind],
      new A.ABlank(),
      '',
      new A.SGetBang(expr.l, p.ref, expr.field),
      undefined,
      undefined,
      false
    );
  }
  if (A.isSUpdate(expr) && isUnderscoreExpr(expr.supe)) {
    const p = mkCurryParam(expr.supe.l);
    return new A.SLam(
      expr.l,
      '',
      [],
      [p.bind],
      new A.ABlank(),
      '',
      new A.SUpdate(expr.l, p.ref, expr.fields),
      undefined,
      undefined,
      false
    );
  }
  return undefined;
}

export const COL_KEY_METHOD_FIRST_ARG = new Set<string>([
  'column',
  'get-column',
  'get-value',
  'drop',
  'rename-column',
  'build-column',
  'add-column',
  'transform-column',
  'filter-by',
  'order-by',
  'reduce',
]);

export function scanAnnForParamKinds(
  ann: A.Ann,
  paramSet: ReadonlySet<string>,
  kinds: Map<string, 'ty' | 'key' | 'row'>
): void {
  if (isARecordRow(ann)) {
    for (const f of ann.fields) scanAnnForParamKinds(f.ann, paramSet, kinds);
    for (const kf of ann.keyFields) {
      const knm = kf.keyVar.toname();
      if (paramSet.has(knm)) kinds.set(knm, 'key');
      scanAnnForParamKinds(kf.ann, paramSet, kinds);
    }
    if (ann.rowTail) {
      if (ann.rowTail.kind === 'row-var') {
        const tAnn = ann.rowTail.ann;
        if (A.isAName(tAnn) || A.isATypeVar(tAnn)) {
          const rnm = tAnn.id.toname();
          if (paramSet.has(rnm)) kinds.set(rnm, 'row');
        } else {
          scanAnnForParamKinds(tAnn, paramSet, kinds);
        }
      } else if (ann.rowTail.ty) {
        scanAnnForParamKinds(ann.rowTail.ty, paramSet, kinds);
      }
    }
    return;
  }
  if (A.isARecord(ann)) {
    for (const f of ann.fields) scanAnnForParamKinds(f.ann, paramSet, kinds);
    return;
  }
  if (A.isAApp(ann)) {
    scanAnnForParamKinds(ann.ann, paramSet, kinds);
    for (const a of ann.args) scanAnnForParamKinds(a, paramSet, kinds);
    return;
  }
  if (A.isAArrow(ann)) {
    for (const a of ann.args) scanAnnForParamKinds(a, paramSet, kinds);
    scanAnnForParamKinds(ann.ret, paramSet, kinds);
    return;
  }
  if (A.isAArrowArgnames(ann)) {
    for (const a of ann.args) scanAnnForParamKinds(a.ann, paramSet, kinds);
    scanAnnForParamKinds(ann.ret, paramSet, kinds);
    return;
  }
  if (A.isAMethod(ann)) {
    for (const a of ann.args) scanAnnForParamKinds(a, paramSet, kinds);
    scanAnnForParamKinds(ann.ret, paramSet, kinds);
    return;
  }
  if (A.isATuple(ann)) {
    for (const f of ann.fields) scanAnnForParamKinds(f, paramSet, kinds);
    return;
  }
  if (A.isAPred(ann)) {
    scanAnnForParamKinds(ann.ann, paramSet, kinds);
    return;
  }
  if (A.isAChecked(ann)) {
    scanAnnForParamKinds(ann.residual, paramSet, kinds);
  }
}

export function scanBindForParamKinds(
  b: A.Bind,
  paramSet: ReadonlySet<string>,
  kinds: Map<string, 'ty' | 'key' | 'row'>,
  valVarToTypeParam: Map<string, string>
): void {
  if (A.isSBind(b)) {
    scanAnnForParamKinds(b.ann, paramSet, kinds);
    if (!A.isSUnderscore(b.id) && (A.isAName(b.ann) || A.isATypeVar(b.ann))) {
      const tnm = b.ann.id.toname();
      if (paramSet.has(tnm)) {
        valVarToTypeParam.set(b.id.toname(), tnm);
      }
    }
  } else if (A.isSTupleBind(b)) {
    if (b.asName) scanBindForParamKinds(b.asName, paramSet, kinds, valVarToTypeParam);
    for (const f of b.fields) scanBindForParamKinds(f, paramSet, kinds, valVarToTypeParam);
  }
}

export function scanExprForKeyParamUsages(
  expr: A.Expr,
  paramSet: ReadonlySet<string>,
  kinds: Map<string, 'ty' | 'key' | 'row'>,
  valVarToTypeParam: ReadonlyMap<string, string>
): void {
  const markIfVarIsParam = (e0: A.Expr): void => {
    const e = unwrapParens(e0);
    if (A.isSId(e) && !A.isSUnderscore(e.id)) {
      const tp = valVarToTypeParam.get(e.id.toname());
      if (tp !== undefined && !kinds.has(tp)) {
        kinds.set(tp, 'key');
      }
    }
  };

  if (A.isSParen(expr)) {
    scanExprForKeyParamUsages(expr.expr, paramSet, kinds, valVarToTypeParam);
    return;
  }
  if (A.isSHintExp(expr)) {
    scanExprForKeyParamUsages(expr.exp, paramSet, kinds, valVarToTypeParam);
    return;
  }
  if (A.isSBracket(expr)) {
    markIfVarIsParam(expr.key);
    scanExprForKeyParamUsages(expr.obj, paramSet, kinds, valVarToTypeParam);
    scanExprForKeyParamUsages(expr.key, paramSet, kinds, valVarToTypeParam);
    return;
  }
  if (A.isSApp(expr)) {
    const fnU = unwrapParens(expr._fun);
    if (A.isSDot(fnU)) {
      if (COL_KEY_METHOD_FIRST_ARG.has(fnU.field) && expr.args.length >= 1) {
        markIfVarIsParam(expr.args[0]);
      }
      if (fnU.field === 'rename-column' && expr.args.length >= 2) {
        markIfVarIsParam(expr.args[1]);
      }
    } else if (A.isSId(fnU) && !A.isSUnderscore(fnU.id) && fnU.id.toname() === 'table-from-column' && expr.args.length >= 1) {
      markIfVarIsParam(expr.args[0]);
    }
    scanExprForKeyParamUsages(expr._fun, paramSet, kinds, valVarToTypeParam);
    for (const a of expr.args) scanExprForKeyParamUsages(a, paramSet, kinds, valVarToTypeParam);
    return;
  }
  if (A.isSDot(expr)) {
    scanExprForKeyParamUsages(expr.obj, paramSet, kinds, valVarToTypeParam);
    return;
  }
  if (A.isSOp(expr)) {
    scanExprForKeyParamUsages(expr.left, paramSet, kinds, valVarToTypeParam);
    scanExprForKeyParamUsages(expr.right, paramSet, kinds, valVarToTypeParam);
    return;
  }
  if (A.isSBlock(expr)) {
    for (const st of expr.stmts) {
      if (A.isSLet(st)) {
        scanBindForParamKinds(st.name, paramSet, kinds, new Map());
        scanExprForKeyParamUsages(st.value, paramSet, kinds, valVarToTypeParam);
      } else if (A.isSFun(st)) {
        for (const a of st.args) scanBindForParamKinds(a, paramSet, kinds, new Map());
        scanAnnForParamKinds(st.ann, paramSet, kinds);
        scanExprForKeyParamUsages(st.body, paramSet, kinds, valVarToTypeParam);
      } else if (A.isSContract(st)) {
        scanAnnForParamKinds(st.ann, paramSet, kinds);
      } else {
        scanExprForKeyParamUsages(st, paramSet, kinds, valVarToTypeParam);
      }
    }
    return;
  }
  if (A.isSUserBlock(expr)) {
    scanExprForKeyParamUsages(expr.body, paramSet, kinds, valVarToTypeParam);
    return;
  }
  if (A.isSLam(expr) || A.isSMethod(expr)) {
    for (const a of expr.args) scanBindForParamKinds(a, paramSet, kinds, new Map());
    scanAnnForParamKinds(expr.ann, paramSet, kinds);
    scanExprForKeyParamUsages(expr.body, paramSet, kinds, valVarToTypeParam);
    return;
  }
  if (A.isSIfElse(expr) || A.isSIfPipeElse(expr)) {
    for (const br of expr.branches) {
      scanExprForKeyParamUsages(br.test, paramSet, kinds, valVarToTypeParam);
      scanExprForKeyParamUsages(br.body, paramSet, kinds, valVarToTypeParam);
    }
    scanExprForKeyParamUsages(expr._else, paramSet, kinds, valVarToTypeParam);
    return;
  }
  if (A.isSCheckExpr(expr)) {
    scanAnnForParamKinds(expr.ann, paramSet, kinds);
    scanExprForKeyParamUsages(expr.expr, paramSet, kinds, valVarToTypeParam);
    return;
  }
  if (A.isSCheck(expr)) {
    scanExprForKeyParamUsages(expr.body, paramSet, kinds, valVarToTypeParam);
    return;
  }
  if (A.isSCheckTest(expr)) {
    scanExprForKeyParamUsages(expr.left, paramSet, kinds, valVarToTypeParam);
    if (expr.right) scanExprForKeyParamUsages(expr.right, paramSet, kinds, valVarToTypeParam);
    if (expr.refinement) scanExprForKeyParamUsages(expr.refinement, paramSet, kinds, valVarToTypeParam);
    if (expr.cause) scanExprForKeyParamUsages(expr.cause, paramSet, kinds, valVarToTypeParam);
  }
}

export function inferTypeParamKinds(
  params: readonly A.Name[],
  anns: readonly A.Ann[],
  argBinds?: readonly A.Bind[],
  bodyAst?: A.Expr
): ('ty' | 'key' | 'row')[] {
  if (params.length === 0) return [];
  const paramSet = new Set(params.map((p) => p.toname()));
  const kinds = new Map<string, 'ty' | 'key' | 'row'>();
  const valVarToTypeParam = new Map<string, string>();
  if (argBinds) {
    for (const b of argBinds) {
      scanBindForParamKinds(b, paramSet, kinds, valVarToTypeParam);
    }
  }
  for (const a of anns) {
    scanAnnForParamKinds(a, paramSet, kinds);
  }
  if (bodyAst) {
    scanExprForKeyParamUsages(bodyAst, paramSet, kinds, valVarToTypeParam);
  }
  return params.map((p) => kinds.get(p.toname()) ?? 'ty');
}

export function inferTypeParamKindsForScc(funs: readonly A.SFun[]): ('ty' | 'key' | 'row')[][] {
  if (funs.length <= 1) {
    return funs.map((f) => inferTypeParamKinds(f.params, [f.ann], f.args, f.body));
  }
  const states = funs.map((f) => {
    const paramSet = new Set(f.params.map((p) => p.toname()));
    const kinds = new Map<string, 'ty' | 'key' | 'row'>();
    const valVarToTypeParam = new Map<string, string>();
    for (const b of f.args) {
      scanBindForParamKinds(b, paramSet, kinds, valVarToTypeParam);
    }
    scanAnnForParamKinds(f.ann, paramSet, kinds);
    scanExprForKeyParamUsages(f.body, paramSet, kinds, valVarToTypeParam);
    return { f, paramSet, kinds, valVarToTypeParam };
  });
  const nameToIdx = new Map<string, number>();
  for (let i = 0; i < funs.length; i++) nameToIdx.set(funs[i].name, i);

  const scanSiblingCalls = (callerIdx: number, node: any): boolean => {
    if (!node || typeof node !== 'object') return false;
    if (Array.isArray(node)) {
      let ch = false;
      for (const item of node) {
        if (scanSiblingCalls(callerIdx, item)) ch = true;
      }
      return ch;
    }
    let changed = false;
    if (A.isSApp(node)) {
      let fnU = unwrapParens(node._fun);
      if (A.isSInstantiate(fnU)) fnU = unwrapParens(fnU.expr);
      if ((A.isSId(fnU) || A.isSIdLetrec(fnU)) && !A.isSUnderscore(fnU.id)) {
        const calleeIdx = nameToIdx.get(fnU.id.toname());
        if (calleeIdx !== undefined) {
          const caller = states[callerIdx];
          const callee = states[calleeIdx];
          const lim = Math.min(node.args.length, callee.f.args.length);
          for (let k = 0; k < lim; k++) {
            const calleeBind = callee.f.args[k];
            const argU = unwrapParens(node.args[k]);
            if (A.isSBind(calleeBind) && !A.isSUnderscore(calleeBind.id) && A.isSId(argU) && !A.isSUnderscore(argU.id)) {
              const calleeTp = callee.valVarToTypeParam.get(calleeBind.id.toname());
              const callerTp = caller.valVarToTypeParam.get(argU.id.toname());
              if (calleeTp !== undefined && callerTp !== undefined) {
                if (callee.kinds.get(calleeTp) === 'key' && !caller.kinds.has(callerTp)) {
                  caller.kinds.set(callerTp, 'key');
                  changed = true;
                } else if (caller.kinds.get(callerTp) === 'key' && !callee.kinds.has(calleeTp)) {
                  callee.kinds.set(calleeTp, 'key');
                  changed = true;
                }
              }
            }
          }
        }
      }
    }
    for (const key of Object.keys(node)) {
      if (key === 'l' || key === '$name') continue;
      const child = node[key];
      if (child && typeof child === 'object') {
        if (scanSiblingCalls(callerIdx, child)) changed = true;
      }
    }
    return changed;
  };

  for (let pass = 0; pass < funs.length; pass++) {
    let anyChanged = false;
    for (let i = 0; i < funs.length; i++) {
      if (scanSiblingCalls(i, funs[i].body)) anyChanged = true;
    }
    if (!anyChanged) break;
  }

  return states.map((st) => st.f.params.map((p) => st.kinds.get(p.toname()) ?? 'ty'));
}

export type FunOrDataScc = {
  readonly funs: A.SFun[];
  readonly includeData: boolean;
};

export function collectFreeTargetRefsInDataMethods(
  datas: readonly A.SData[],
  targets: ReadonlySet<string>
): Set<string> {
  const refs = new Set<string>();
  if (targets.size === 0) return refs;
  for (const d of datas) {
    const methods: A.Member[] = [...d.sharedMembers];
    for (const v of d.variants) {
      for (const m of v.withMembers) methods.push(m);
    }
    for (const m of methods) {
      if (!A.isSMethodField(m)) continue;
      const mSh = new Set<string>();
      for (const a of m.args) {
        collectFreeTargetRefsInBind(a, targets, new Set(), refs);
        bindNamesInPat(a, mSh);
      }
      collectFreeTargetRefsInAnn(m.ann, targets, mSh, refs);
      collectFreeTargetRefsInExpr(m.body, targets, mSh, refs);
    }
  }
  return refs;
}

export function collectMethodNamesInDatas(datas: readonly A.SData[]): Set<string> {
  const names = new Set<string>();
  for (const d of datas) {
    for (const m of d.sharedMembers) {
      if (A.isSMethodField(m)) names.add(m.name);
    }
    for (const v of d.variants) {
      for (const m of v.withMembers) {
        if (A.isSMethodField(m)) names.add(m.name);
      }
    }
  }
  return names;
}

export function exprMayInvokeMethodFromSet(root: A.Expr, methodNames: ReadonlySet<string>): boolean {
  if (methodNames.size === 0) return false;
  const stack: any[] = [root];
  while (stack.length > 0) {
    const node = stack.pop();
    if (!node || typeof node !== 'object') continue;
    if (Array.isArray(node)) {
      for (let i = 0; i < node.length; i++) stack.push(node[i]);
      continue;
    }
    if (node.$name === 'srcloc') continue;
    if (A.isSDot(node) && methodNames.has(node.field)) return true;
    if (A.isSBracket(node)) {
      if (A.isSStr(node.key)) {
        if (methodNames.has(node.key.s)) return true;
      } else {
        return true;
      }
    }
    if (A.isSOp(node)) {
      const mapped = OP_METHOD_NAMES[node.op];
      if (mapped !== undefined && methodNames.has(mapped)) return true;
    }
    if (A.isSTableOrder(node) && methodNames.has('_lessthan')) return true;
    for (const k of Object.keys(node)) {
      if (k === 'l' || k === '$name' || k === '_check' || k === '_checkLoc') continue;
      const child = node[k];
      if (child && typeof child === 'object') {
        stack.push(child);
      }
    }
  }
  return false;
}

export function stratifyFunAndDataSCCs(
  funs: readonly A.SFun[],
  dataFunRefs: ReadonlySet<string>,
  dataMethodNames: ReadonlySet<string>
): FunOrDataScc[] {
  if (dataFunRefs.size === 0) {
    return stratifyFunGroupSCCs(funs).map((scc) => ({ funs: scc, includeData: false }));
  }
  const n = funs.length;
  const total = n + 1;
  const dataNode = n;
  const nameToIdx = new Map<string, number>();
  const targetNames = new Set<string>();
  for (let i = 0; i < n; i++) {
    nameToIdx.set(funs[i].name, i);
    targetNames.add(funs[i].name);
  }
  const adj: number[][] = Array.from({ length: total }, () => []);
  for (let i = 0; i < n; i++) {
    const f = funs[i];
    const refs = new Set<string>();
    const fnSh = new Set<string>();
    for (const a of f.args) {
      collectFreeTargetRefsInBind(a, targetNames, new Set(), refs);
      bindNamesInPat(a, fnSh);
    }
    collectFreeTargetRefsInAnn(f.ann, targetNames, fnSh, refs);
    collectFreeTargetRefsInExpr(f.body, targetNames, fnSh, refs);
    for (const rName of refs) {
      const targetIdx = nameToIdx.get(rName);
      if (targetIdx !== undefined && targetIdx !== i) {
        adj[i].push(targetIdx);
      }
    }
    if (exprMayInvokeMethodFromSet(f.body, dataMethodNames)) {
      adj[i].push(dataNode);
    }
  }
  for (const rName of dataFunRefs) {
    const targetIdx = nameToIdx.get(rName);
    if (targetIdx !== undefined) {
      adj[dataNode].push(targetIdx);
    }
  }
  let indexCounter = 0;
  const indices = new Int32Array(total).fill(-1);
  const lowlink = new Int32Array(total).fill(-1);
  const onStack = new Uint8Array(total);
  const stack: number[] = [];
  const sccs: FunOrDataScc[] = [];

  function strongConnect(v: number): void {
    indices[v] = indexCounter;
    lowlink[v] = indexCounter;
    indexCounter++;
    stack.push(v);
    onStack[v] = 1;

    for (const w of adj[v]) {
      if (indices[w] === -1) {
        strongConnect(w);
        if (lowlink[w] < lowlink[v]) lowlink[v] = lowlink[w];
      } else if (onStack[w] === 1) {
        if (indices[w] < lowlink[v]) lowlink[v] = indices[w];
      }
    }

    if (lowlink[v] === indices[v]) {
      const compIndices: number[] = [];
      while (true) {
        const w = stack.pop()!;
        onStack[w] = 0;
        compIndices.push(w);
        if (w === v) break;
      }
      compIndices.sort((a, b) => a - b);
      const includeData = compIndices.includes(dataNode);
      const compFuns = compIndices.filter((idx) => idx < n).map((idx) => funs[idx]);
      sccs.push({ funs: compFuns, includeData });
    }
  }

  for (let i = 0; i < total; i++) {
    if (indices[i] === -1) {
      strongConnect(i);
    }
  }

  return sccs;
}

export function stratifyFunGroupSCCs(funs: readonly A.SFun[]): A.SFun[][] {
  const n = funs.length;
  if (n <= 1) return n === 1 ? [[funs[0]]] : [];
  const nameToIdx = new Map<string, number>();
  const targetNames = new Set<string>();
  for (let i = 0; i < n; i++) {
    nameToIdx.set(funs[i].name, i);
    targetNames.add(funs[i].name);
  }
  const adj: number[][] = Array.from({ length: n }, () => []);
  for (let i = 0; i < n; i++) {
    const f = funs[i];
    const refs = new Set<string>();
    const fnSh = new Set<string>();
    for (const a of f.args) {
      collectFreeTargetRefsInBind(a, targetNames, new Set(), refs);
      bindNamesInPat(a, fnSh);
    }
    collectFreeTargetRefsInAnn(f.ann, targetNames, fnSh, refs);
    collectFreeTargetRefsInExpr(f.body, targetNames, fnSh, refs);
    for (const rName of refs) {
      const targetIdx = nameToIdx.get(rName);
      if (targetIdx !== undefined && targetIdx !== i) {
        adj[i].push(targetIdx);
      }
    }
  }
  let indexCounter = 0;
  const indices = new Int32Array(n).fill(-1);
  const lowlink = new Int32Array(n).fill(-1);
  const onStack = new Uint8Array(n);
  const stack: number[] = [];
  const sccs: A.SFun[][] = [];

  function strongConnect(v: number): void {
    indices[v] = indexCounter;
    lowlink[v] = indexCounter;
    indexCounter++;
    stack.push(v);
    onStack[v] = 1;

    for (const w of adj[v]) {
      if (indices[w] === -1) {
        strongConnect(w);
        if (lowlink[w] < lowlink[v]) lowlink[v] = lowlink[w];
      } else if (onStack[w] === 1) {
        if (indices[w] < lowlink[v]) lowlink[v] = indices[w];
      }
    }

    if (lowlink[v] === indices[v]) {
      const compIndices: number[] = [];
      while (true) {
        const w = stack.pop()!;
        onStack[w] = 0;
        compIndices.push(w);
        if (w === v) break;
      }
      compIndices.sort((a, b) => a - b);
      sccs.push(compIndices.map((idx) => funs[idx]));
    }
  }

  for (let i = 0; i < n; i++) {
    if (indices[i] === -1) {
      strongConnect(i);
    }
  }

  return sccs;
}

export function bodyReturnLoc(e0: A.Expr): Loc {
  const e = unwrapParens(e0);
  if (A.isSBlock(e) && e.stmts.length > 0) {
    return bodyReturnLoc(e.stmts[e.stmts.length - 1]);
  }
  return e.l;
}

export function levenshteinDistance(a: string, b: string): number {
  const m = a.length;
  const n = b.length;
  if (Math.abs(m - n) > 2) return 99;
  const prev = new Array<number>(n + 1);
  const cur = new Array<number>(n + 1);
  for (let j = 0; j <= n; j++) prev[j] = j;
  for (let i = 1; i <= m; i++) {
    cur[0] = i;
    for (let j = 1; j <= n; j++) {
      const cost = a.charCodeAt(i - 1) === b.charCodeAt(j - 1) ? 0 : 1;
      cur[j] = Math.min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + cost);
    }
    for (let j = 0; j <= n; j++) prev[j] = cur[j];
  }
  return prev[n];
}

export function suggestClosestIdentifier(target: string, candidates: Iterable<string>): string | undefined {
  if (target.length < 3) return undefined;
  const maxDist = target.length === 3 ? 1 : 2;
  let best: string | undefined = undefined;
  let bestDist = maxDist + 1;
  let bestLenDiff = 999;
  const seen = new Set<string>();
  for (const cand of candidates) {
    if (!cand || cand === target || seen.has(cand)) continue;
    if (cand.startsWith('$')) continue;
    seen.add(cand);
    const d = levenshteinDistance(target, cand);
    if (d <= maxDist) {
      const lenDiff = Math.abs(cand.length - target.length);
      if (
        d < bestDist ||
        (d === bestDist && lenDiff < bestLenDiff) ||
        (d === bestDist && lenDiff === bestLenDiff && best !== undefined && cand < best)
      ) {
        best = cand;
        bestDist = d;
        bestLenDiff = lenDiff;
      }
    }
  }
  return best;
}

export const TABLE_RECEIVER_METHODS = new Set<string>([
  'row-n',
  'build-column',
  'add-column',
  'transform-column',
  'rename-column',
  'select-columns',
  'column',
  'get-column',
  'column-n',
  'column-names',
  'all-rows',
  'all-columns',
  'filter-by',
  'order-by',
  'increasing-by',
  'decreasing-by',
  'order-by-columns',
]);

export function exprIndexesIdAsRow(e: A.Expr, rName: string): boolean {
  if (!e || typeof e !== 'object') return false;
  if (A.isSBracket(e)) {
    const obj = unwrapParens(e.obj);
    if (A.isSId(obj) && obj.id.toname() === rName) return true;
  }
  if (A.isSDot(e) && (e.field === 'get-value' || e.field === 'get-column-names')) {
    const obj = unwrapParens(e.obj);
    if (A.isSId(obj) && obj.id.toname() === rName) return true;
  }
  if (
    (A.isSLam(e) || A.isSMethod(e)) &&
    e.args.some((b) => A.isSBind(b) && !A.isSUnderscore(b.id) && b.id.toname() === rName)
  ) {
    return false;
  }
  for (const k of Object.keys(e as any)) {
    if (k === 'l' || k === 'ann' || k === 'params') continue;
    const v = (e as any)[k];
    if (Array.isArray(v)) {
      for (const item of v) {
        if (item && typeof item === 'object' && exprIndexesIdAsRow(item, rName)) return true;
      }
    } else if (v && typeof v === 'object' && typeof v.$name === 'string') {
      if (exprIndexesIdAsRow(v, rName)) return true;
    }
  }
  return false;
}

export function exprHasLiteralRowLookupAndNoDynamic(root: A.Expr, rName: string): boolean {
  let sawLit = false;
  let sawDynamic = false;
  const visit = (e: A.Expr): void => {
    if (!e || typeof e !== 'object' || sawDynamic) return;
    if (A.isSBracket(e)) {
      const obj = unwrapParens(e.obj);
      if (A.isSId(obj) && !A.isSUnderscore(obj.id) && obj.id.toname() === rName) {
        const uk = unwrapParens(e.key);
        if (A.isSStr(uk)) {
          sawLit = true;
        } else if (!A.isSTemplate(uk)) {
          sawDynamic = true;
          return;
        }
      }
    }
    if (A.isSDot(e) && (e.field === 'get-value' || e.field === 'get-column-names')) {
      const obj = unwrapParens(e.obj);
      if (A.isSId(obj) && !A.isSUnderscore(obj.id) && obj.id.toname() === rName) {
        sawDynamic = true;
        return;
      }
    }
    if (
      (A.isSLam(e) || A.isSMethod(e)) &&
      e.args.some((b) => A.isSBind(b) && !A.isSUnderscore(b.id) && b.id.toname() === rName)
    ) {
      return;
    }
    for (const k of Object.keys(e as any)) {
      if (k === 'l' || k === 'ann' || k === 'params') continue;
      const v = (e as any)[k];
      if (Array.isArray(v)) {
        for (const item of v) {
          if (item && typeof item === 'object') visit(item);
        }
      } else if (v && typeof v === 'object' && typeof v.$name === 'string') {
        visit(v);
      }
    }
  };
  visit(root);
  return sawLit && !sawDynamic;
}

export function isRowIndexingLam(argAst: A.Expr): boolean {
  const u = unwrapParens(argAst);
  if (!A.isSLam(u) || u.args.length !== 1) return false;
  const b = u.args[0];
  if (!A.isSBind(b) || !A.isABlank(b.ann) || A.isSUnderscore(b.id)) return false;
  return exprIndexesIdAsRow(u.body, b.id.toname());
}

export function exprUsesAsTableOnId(e: A.Expr, targetName: string): boolean {
  if (!e || typeof e !== 'object') return false;
  if (A.isSApp(e)) {
    const fnUnw = unwrapParens(e._fun);
    if (A.isSDot(fnUnw)) {
      const obj = unwrapParens(fnUnw.obj);
      if (A.isSId(obj) && obj.id.toname() === targetName) {
        if (TABLE_RECEIVER_METHODS.has(fnUnw.field)) return true;
        if (fnUnw.field === 'filter' && e.args.length === 1 && isRowIndexingLam(e.args[0])) return true;
      }
    }
  }
  if (A.isSTableFilter(e) || A.isSTableExtend(e) || A.isSTableUpdate(e)) {
    const tbl = unwrapParens(e.columnBinds.table);
    if (A.isSId(tbl) && tbl.id.toname() === targetName) return true;
  }
  if (A.isSTableOrder(e) || A.isSTableSelect(e) || A.isSTableExtract(e)) {
    const tbl = unwrapParens(e.table);
    if (A.isSId(tbl) && tbl.id.toname() === targetName) return true;
  }
  if (
    (A.isSLam(e) || A.isSMethod(e)) &&
    e.args.some((b) => A.isSBind(b) && !A.isSUnderscore(b.id) && b.id.toname() === targetName)
  ) {
    return false;
  }
  for (const k of Object.keys(e as any)) {
    if (k === 'l' || k === 'ann' || k === 'params') continue;
    const v = (e as any)[k];
    if (Array.isArray(v)) {
      for (const item of v) {
        if (item && typeof item === 'object' && exprUsesAsTableOnId(item, targetName)) return true;
      }
    } else if (v && typeof v === 'object' && typeof v.$name === 'string') {
      if (exprUsesAsTableOnId(v, targetName)) return true;
    }
  }
  return false;
}

export function exprAccessesSelfFieldOutside(
  e: A.Expr,
  selfName: string | null,
  allowedFields: ReadonlySet<string>
): boolean {
  if (!selfName || !e || typeof e !== 'object') return false;
  if (A.isSDot(e) || A.isSGetBang(e)) {
    const obj = unwrapParens(e.obj);
    if (A.isSId(obj) && obj.id.toname() === selfName && !allowedFields.has(e.field)) {
      return true;
    }
  }
  if (
    (A.isSLam(e) || A.isSMethod(e) || A.isSMethodField(e as any)) &&
    (e as any).args &&
    (e as any).args.some((b: A.Bind) => A.isSBind(b) && !A.isSUnderscore(b.id) && b.id.toname() === selfName)
  ) {
    return false;
  }
  for (const k of Object.keys(e as any)) {
    if (k === 'l' || k === 'ann' || k === 'params') continue;
    const v = (e as any)[k];
    if (Array.isArray(v)) {
      for (const item of v) {
        if (item && typeof item === 'object' && exprAccessesSelfFieldOutside(item, selfName, allowedFields)) {
          return true;
        }
      }
    } else if (v && typeof v === 'object' && typeof v.$name === 'string') {
      if (exprAccessesSelfFieldOutside(v, selfName, allowedFields)) return true;
    }
  }
  return false;
}

export function formatLocForShadow(l: Loc): string {
  return typeof (l as any).format === 'function' ? (l as any).format(true) : String(l);
}

export function throwShadowDiagnostic(nm: string, prev: ValueOriginInfo, curLoc: Loc): never {
  const curFmt = formatLocForShadow(curLoc);
  const definedPart = prev.defLoc
    ? formatLocForShadow(prev.defLoc)
    : (prev.defUri ?? 'global');
  const importedPart =
    !prev.defLoc && prev.importedAt
      ? ` and imported from ${formatLocForShadow(prev.importedAt)}`
      : '';
  throw new StaticCompileError(
    'shadow-id',
    `The declaration of \`${nm}\` at ${curFmt} shadows a previous declaration of \`${nm}\` defined at ${definedPart}${importedPart}`,
    curLoc
  );
}

function extractWfErrorLoc(err: any, fallback: Loc): Loc {
  if (!err || typeof err !== 'object') return fallback;
  if (err.loc) {
    if (Array.isArray(err.loc) && err.loc.length > 0 && err.loc[0]) return err.loc[0];
    if (!Array.isArray(err.loc)) return err.loc;
  }
  if (err.l) return err.l;
  if (Array.isArray(err.locs) && err.locs.length > 0 && err.locs[0]) return err.locs[0];
  if (err.expr && err.expr.l) return err.expr.l;
  if (err.block && err.block.l) return err.block.l;
  if (err.id && err.id.l) return err.id.l;
  return fallback;
}

export function enforceProgramWellFormed(prog: A.Program, allowShadow: boolean = false): void {
  const wfRes = checkWellFormed(prog, true, allowShadow);
  if (CS.isErr(wfRes)) {
    const first = wfRes.problems[0];
    const loc = extractWfErrorLoc(first, prog.l);
    const msg = RED.displayToString(first.renderReason(), String, []).trim();
    throw new StaticCompileError('well-formed', msg || 'Well-formedness error', loc);
  }
}

export const DEFAULT_PRELUDE_SHADOW_NAMES: ReadonlySet<string> = (() => {
  const s = new Set<string>();
  for (const [k] of CS.standardGlobals.values) {
    s.add(k);
  }
  for (const ei of CS.standardImports.imports) {
    for (const v of ei.values) {
      s.add(v);
    }
  }
  return s;
})();

export function checkUserLexicalShadowing(
  prog: A.Program,
  initialValOrigins?: ReadonlyMap<string, ValueOriginInfo>
): Map<string, ValueOriginInfo> {
  function bindName(env: Map<string, ValueOriginInfo>, nm: string, shadows: boolean, loc: Loc): void {
    if (!nm || nm === '_' || nm.startsWith('$')) return;
    if (!shadows && env.has(nm)) {
      throwShadowDiagnostic(nm, env.get(nm)!, loc);
    }
    env.set(nm, { defKey: `local:${formatLocForShadow(loc)}:${nm}`, defLoc: loc });
  }

  function bindPattern(env: Map<string, ValueOriginInfo>, pat: A.Bind): void {
    if (A.isSBind(pat)) {
      if (!A.isSUnderscore(pat.id)) {
        bindName(env, pat.id.toname(), pat.shadows, pat.l);
      }
    } else if (A.isSTupleBind(pat)) {
      for (const f of pat.fields) {
        bindPattern(env, f);
      }
      if (pat.asName) {
        bindPattern(env, pat.asName);
      }
    }
  }

  function isLetrecSegmentStmt(st: A.Expr): boolean {
    return (
      A.isSFun(st) ||
      A.isSContract(st) ||
      A.isSData(st) ||
      A.isSRec(st) ||
      A.isSType(st) ||
      A.isSNewtype(st)
    );
  }

  function walkBlock(
    stmts: readonly A.Expr[],
    outerEnv: ReadonlyMap<string, ValueOriginInfo>
  ): Map<string, ValueOriginInfo> {
    const env = new Map(outerEnv);
    let i = 0;
    while (i < stmts.length) {
      const st = stmts[i];
      if (isLetrecSegmentStmt(st)) {
        let j = i;
        while (j < stmts.length && isLetrecSegmentStmt(stmts[j])) {
          j++;
        }
        for (let k = i; k < j; k++) {
          const cur = stmts[k];
          if (A.isSFun(cur)) {
            bindName(env, cur.name, false, cur.l);
          } else if (A.isSData(cur)) {
            bindName(env, A.makeCheckerName(cur.name), false, cur.l);
            for (const v of cur.variants) {
              bindName(env, v.name, false, v.l);
              bindName(env, A.makeCheckerName(v.name), false, v.l);
            }
          } else if (A.isSRec(cur)) {
            bindPattern(env, cur.name);
          }
        }
        for (let k = i; k < j; k++) {
          const cur = stmts[k];
          if (A.isSFun(cur)) {
            const fnEnv = new Map(env);
            for (const a of cur.args) {
              bindPattern(fnEnv, a);
            }
            walkExpr(cur.body, fnEnv);
            if (cur._check) walkExpr(cur._check, env);
          } else if (A.isSData(cur)) {
            for (const m of cur.mixins) walkExpr(m, env);
            for (const v of cur.variants) {
              for (const wm of v.withMembers) walkMember(wm, env);
            }
            for (const sm of cur.sharedMembers) walkMember(sm, env);
            if (cur._check) walkExpr(cur._check, env);
          } else if (A.isSRec(cur)) {
            walkExpr(cur.value, env);
          }
        }
        i = j;
        continue;
      }
      if (A.isSLet(st) || A.isSVar(st)) {
        walkExpr(st.value, env);
        bindPattern(env, st.name);
        i++;
        continue;
      }
      walkExpr(st, env);
      i++;
    }
    return env;
  }

  function walkMember(m: A.Member, env: ReadonlyMap<string, ValueOriginInfo>): void {
    if (A.isSDataField(m) || A.isSMutableField(m)) {
      walkExpr(m.value, env);
    } else if (A.isSEventField(m)) {
      for (const a of m.args) walkExpr(a, env);
      walkExpr(m.value, env);
    } else if (A.isSMethodField(m)) {
      const mEnv = new Map(env);
      for (const a of m.args) bindPattern(mEnv, a);
      walkExpr(m.body, mEnv);
      if (m._check) walkExpr(m._check, env);
    }
  }

  function walkExpr(e: A.Expr, env: ReadonlyMap<string, ValueOriginInfo>): void {
    if (!e || typeof e !== 'object') return;
    if (A.isSParen(e)) {
      walkExpr(e.expr, env);
      return;
    }
    if (A.isSHintExp(e)) {
      walkExpr(e.exp, env);
      return;
    }
    if (A.isSBlock(e)) {
      walkBlock(e.stmts, env);
      return;
    }
    if (A.isSUserBlock(e)) {
      walkExpr(e.body, env);
      return;
    }
    if (A.isSLam(e) || A.isSMethod(e)) {
      const fnEnv = new Map(env);
      for (const a of e.args) bindPattern(fnEnv, a);
      walkExpr(e.body, fnEnv);
      if (e._check) walkExpr(e._check, env);
      return;
    }
    if (A.isSLetExpr(e)) {
      const curEnv = new Map(env);
      for (const b of e.binds) {
        walkExpr(b.value, curEnv);
        bindPattern(curEnv, b.b);
      }
      walkExpr(e.body, curEnv);
      return;
    }
    if (A.isSLetrec(e)) {
      const curEnv = new Map(env);
      for (const b of e.binds) {
        bindPattern(curEnv, b.b);
      }
      for (const b of e.binds) {
        walkExpr(b.value, curEnv);
      }
      walkExpr(e.body, curEnv);
      return;
    }
    if (A.isSTypeLetExpr(e)) {
      walkExpr(e.body, env);
      return;
    }
    if (A.isSCases(e) || A.isSCasesElse(e)) {
      walkExpr(e.val, env);
      for (const br of e.branches) {
        const brEnv = new Map(env);
        if (A.isSCasesBranch(br)) {
          for (const cb of br.args) bindPattern(brEnv, cb.bind);
        }
        walkExpr(br.body, brEnv);
      }
      if (A.isSCasesElse(e)) walkExpr(e._else, env);
      return;
    }
    if (A.isSFor(e)) {
      walkExpr(e.iterator, env);
      for (const fb of e.bindings) walkExpr(fb.value, env);
      const forEnv = new Map(env);
      for (const fb of e.bindings) bindPattern(forEnv, fb.bind);
      walkExpr(e.body, forEnv);
      return;
    }
    if (A.isSObj(e) || A.isSReactor(e)) {
      for (const f of e.fields) walkMember(f, env);
      return;
    }
    if (A.isSExtend(e) || A.isSUpdate(e)) {
      walkExpr(e.supe, env);
      for (const f of e.fields) walkMember(f, env);
      return;
    }
    if (A.isSTableFilter(e)) {
      walkExpr(e.columnBinds.table, env);
      const uEnv = new Map(env);
      for (const b of e.columnBinds.binds) bindPattern(uEnv, b);
      walkExpr(e.predicate, uEnv);
      return;
    }
    if (A.isSTableExtend(e)) {
      walkExpr(e.columnBinds.table, env);
      const uEnv = new Map(env);
      for (const b of e.columnBinds.binds) bindPattern(uEnv, b);
      for (const ext of e.extensions) {
        if (A.isSTableExtendReducer(ext)) walkExpr(ext.reducer, env);
        else if (A.isSTableExtendField(ext)) walkExpr(ext.value, uEnv);
      }
      return;
    }
    if (A.isSTableUpdate(e)) {
      walkExpr(e.columnBinds.table, env);
      const uEnv = new Map(env);
      for (const b of e.columnBinds.binds) bindPattern(uEnv, b);
      for (const ext of e.updates) {
        walkMember(ext, uEnv);
      }
      return;
    }
    if (A.isSCheck(e)) {
      walkExpr(e.body, env);
      return;
    }
    for (const k of Object.keys(e as any)) {
      if (k === 'l' || k === 'ann' || k === 'params') continue;
      const v = (e as any)[k];
      if (Array.isArray(v)) {
        for (const item of v) {
          if (item && typeof item === 'object' && typeof item.$name === 'string') {
            if (A.isSIfBranch(item) || A.isSIfPipeBranch(item)) {
              walkExpr(item.test, env);
              walkExpr(item.body, env);
            } else if (A.isSTableRow(item)) {
              for (const el of item.elems) walkExpr(el, env);
            } else if (A.isSSpyExpr(item)) {
              walkExpr(item.value, env);
            } else if (A.isSSanitize(item)) {
              walkExpr(item.sanitizer, env);
            } else if (A.isSTableSrc(item)) {
              walkExpr(item.src, env);
            } else {
              walkExpr(item as A.Expr, env);
            }
          }
        }
      } else if (v && typeof v === 'object' && typeof v.$name === 'string') {
        walkExpr(v as A.Expr, env);
      }
    }
  }

  const rootEnv = new Map<string, ValueOriginInfo>(initialValOrigins);
  const topStmts = A.isSBlock(prog.block) ? prog.block.stmts : [prog.block];
  return walkBlock(topStmts, rootEnv);
}

export function exprCallsListOnlyMethodOnId(e: A.Expr, targetName: string): boolean {
  if (!e || typeof e !== 'object') return false;
  if (A.isSDot(e) && (e.field === 'first' || e.field === 'rest')) {
    const inner = unwrapParens(e.obj);
    if (A.isSDot(inner) && inner.field === 'rest') {
      const root = unwrapParens(inner.obj);
      if (A.isSId(root) && root.id.toname() === targetName) return true;
    }
  }
  if (A.isSFor(e)) {
    for (const fb of e.bindings) {
      const fv = unwrapParens(fb.value);
      if (A.isSDot(fv) && fv.field === 'rest') {
        const root = unwrapParens(fv.obj);
        if (A.isSId(root) && root.id.toname() === targetName) return true;
      }
    }
  }
  if (A.isSApp(e)) {
    const fnUnw = unwrapParens(e._fun);
    if (A.isSId(fnUnw) && (fnUnw.id.toname() === 'is-empty' || fnUnw.id.toname() === 'is-link') && e.args.length === 1) {
      const a0 = unwrapParens(e.args[0]);
      if (A.isSId(a0) && a0.id.toname() === targetName) return true;
    }
  }
  if (A.isSApp(e) && A.isSDot(e._fun)) {
    const f = e._fun.field;
    const obj = unwrapParens(e._fun.obj);
    if (f === 'foldl' || f === 'foldr' || f === 'join-str' || f === 'join-str-last') {
      if (A.isSId(obj) && obj.id.toname() === targetName) return true;
      if (A.isSApp(obj) && A.isSDot(obj._fun)) {
        const innerObj = unwrapParens(obj._fun.obj);
        if (A.isSId(innerObj) && innerObj.id.toname() === targetName) return true;
      }
    }
  }
  if (A.isSLam(e) && e.args.some((b) => A.isSBind(b) && !A.isSUnderscore(b.id) && b.id.toname() === targetName)) {
    return false;
  }
  for (const k of Object.keys(e as any)) {
    if (k === 'l' || k === 'ann' || k === 'params') continue;
    const v = (e as any)[k];
    if (Array.isArray(v)) {
      for (const item of v) {
        if (item && typeof item === 'object' && exprCallsListOnlyMethodOnId(item, targetName)) return true;
      }
    } else if (v && typeof v === 'object' && typeof v.$name === 'string') {
      if (exprCallsListOnlyMethodOnId(v, targetName)) return true;
    }
  }
  return false;
}
