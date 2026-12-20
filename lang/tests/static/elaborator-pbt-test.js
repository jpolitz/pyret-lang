'use strict';

const assert = require('node:assert/strict');
const cp = require('node:child_process');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const util = require('node:util');

const LANG_DIR = path.resolve(__dirname, '../..');
const A = require(path.join(LANG_DIR, 'build/ts-compiler/ast.js'));
const AV = require(path.join(LANG_DIR, 'build/ts-compiler/ast-visitors.js'));
const SP = require(path.join(LANG_DIR, 'build/ts-compiler/static/index.js'));
const SParse = require(path.join(LANG_DIR, 'build/ts-compiler/static/parse.js'));
const PYRET_CLI = path.join(LANG_DIR, 'build/ts-compiler/pyret.js');
const { PREAMBLE, generateProgram, generateThrowingPrograms } = require('./elaborator-pbt-gen.js');

process.chdir(LANG_DIR);

const POISON_VAL = '__sp_poison_unbound_val_9973__';
const POISON_TYPE = '__SpPoisonUnboundType9973__';
const POISON_COL = '__sp_poison_unbound_col_9973__';

function makeTracePreamble(isEmptyContext, useBox) {
  if (!useBox) {
    return [
      'var __sp_last_rep :: Boolean = false',
      'fun __sp_tick(id :: Number) -> Nothing block:',
      '  __sp_last_rep := false',
      '  _ = display({"__sp_trace_ev__"; id})',
      '  nothing',
      'end',
      'fun __sp_tick_rep(id :: Number) -> Nothing:',
      '  if __sp_last_rep:',
      '    nothing',
      '  else:',
      '    block:',
      '      __sp_last_rep := true',
      '      _ = display({"__sp_trace_ev__"; id})',
      '      nothing',
      '    end',
      '  end',
      'end',
      'fun __sp_wrap(id :: Number, thunk) block:',
      '  _ = __sp_tick(id)',
      '  __sp_w_v = thunk()',
      '  _ = __sp_tick(0 - id)',
      '  __sp_w_v',
      'end',
      '',
    ].join('\n');
  }
  return [
    'data __SpTrace:',
    '  | __sp_tnil',
    '  | __sp_tcons(id :: Number, tl :: __SpTrace)',
    'end',
    'data __SpCell:',
    '  | __sp_cell(ref v :: __SpTrace)',
    'end',
    '__sp_box = __sp_cell(__sp_tnil)',
    'fun __sp_tick(id :: Number) -> Nothing block:',
    '  _ = __sp_box!{ v: __sp_tcons(id, __sp_box!v) }',
    ...(isEmptyContext ? [] : ['  _ = display({"__sp_trace_ev__"; id})']),
    '  nothing',
    'end',
    'fun __sp_wrap(id :: Number, thunk) block:',
    '  _ = __sp_tick(id)',
    '  __sp_w_v = thunk()',
    '  _ = __sp_tick(0 - id)',
    '  __sp_w_v',
    'end',
    '',
  ].join('\n');
}

function hasValidSpan(loc, srcLen) {
  return (
    loc &&
    typeof loc.startChar === 'number' &&
    typeof loc.endChar === 'number' &&
    loc.startChar >= 0 &&
    loc.endChar > loc.startChar &&
    loc.endChar <= srcLen
  );
}

function unwrapParens(e) {
  let cur = e;
  while (A.isSParen(cur)) {
    cur = cur.expr;
  }
  return cur;
}

class FullStaticIterVisitor extends AV.DefaultIterVisitor {
  sFieldName(node) {
    return node.ann.visit(this);
  }

  sMethodField(node) {
    return (
      node.params.every((p) => p.visit(this)) &&
      node.args.every((a) => a.visit(this)) &&
      node.ann.visit(this) &&
      node.body.visit(this) &&
      this.option(node._check)
    );
  }

  aSingStr(_node) {
    return true;
  }

  aKeyField(node) {
    return node.keyVar.visit(this) && node.ann.visit(this);
  }

  aRecord(node) {
    const baseOk = node.fields.every((f) => f.visit(this));
    if (!baseOk) return false;
    if (SParse.isARecordRow(node)) {
      if (!node.keyFields.every((kf) => kf.visit(this))) return false;
      if (node.rowTail) {
        if (node.rowTail.kind === 'slush' && node.rowTail.ty) {
          if (!node.rowTail.ty.visit(this)) return false;
        } else if (node.rowTail.kind === 'row-var' && node.rowTail.ann) {
          if (!node.rowTail.ann.visit(this)) return false;
        }
      }
    }
    return true;
  }

  sSection(_node) {
    return true;
  }
}

const SKIP_POISON_EXPR_NAMES = new Set([
  's-block',
  's-user-block',
  's-template',
  's-section',
  's-let',
  's-var',
  's-rec',
  's-fun',
  's-data',
  's-data-expr',
  's-type',
  's-newtype',
  's-contract',
  's-check',
  's-check-test',
  's-provide-block',
  's-paren',
]);

function collectPoisonSites(prog, src, skipChecks) {
  const sites = [];
  const seenKeys = new Set();
  const addSite = (kind, start, end, label, nodeName) => {
    const key = `${kind}:${start}:${end}`;
    if (seenKeys.has(key)) return;
    seenKeys.add(key);
    sites.push({ kind, start, end, label, nodeName });
  };

  class PoisonCollector extends FullStaticIterVisitor {
    constructor() {
      super();
      this.hasSection = false;
      this.hasTemplate = false;
    }

    sSection(_node) {
      this.hasSection = true;
      return true;
    }

    sTemplate(_node) {
      this.hasTemplate = true;
      return true;
    }

    sCheck(node) {
      if (skipChecks) return true;
      return super.sCheck(node);
    }

    sAssign(node) {
      if (hasValidSpan(node.id.l, src.length)) {
        addSite('ident', node.id.l.startChar, node.id.l.endChar, 's-assign.id', node.id.$name);
      }
      return super.sAssign(node);
    }

    sConstruct(node) {
      if (
        hasValidSpan(node.l, src.length) &&
        A.isSConstructNormal(node.modifier) &&
        src[node.l.startChar] === '['
      ) {
        addSite('construct-lazy', node.l.startChar + 1, node.l.startChar + 1, 's-construct.modifier', 's-construct');
      }
      if (hasValidSpan(node.l, src.length)) {
        addSite('expr', node.l.startChar, node.l.endChar, 's-construct', 's-construct');
      }
      return super.sConstruct(node);
    }

    sTableSelect(node) {
      if (hasValidSpan(node.l, src.length)) {
        addSite('expr', node.l.startChar, node.l.endChar, 's-table-select', 's-table-select');
      }
      return super.sTableSelect(node);
    }

    sTableExtract(node) {
      if (hasValidSpan(node.l, src.length)) {
        addSite('expr', node.l.startChar, node.l.endChar, 's-table-extract', 's-table-extract');
      }
      return super.sTableExtract(node);
    }
  }

  const collector = new PoisonCollector();
  const origProto = Object.getPrototypeOf(AV.DefaultIterVisitor.prototype);
  void origProto;

  const wrapExprMethod = (methodName) => {
    const baseFn = PoisonCollector.prototype[methodName] || AV.DefaultIterVisitor.prototype[methodName];
    if (typeof baseFn !== 'function') return;
    PoisonCollector.prototype[methodName] = function (node) {
      if (
        node &&
        A.isExpr(node) &&
        !SKIP_POISON_EXPR_NAMES.has(node.$name) &&
        hasValidSpan(node.l, src.length)
      ) {
        addSite('expr', node.l.startChar, node.l.endChar, node.$name, node.$name);
      }
      if (
        node &&
        (A.isAnn(node) || SParse.isASingStr(node)) &&
        !A.isABlank(node) &&
        hasValidSpan(node.l, src.length)
      ) {
        addSite('ann', node.l.startChar, node.l.endChar, node.$name, node.$name);
      }
      return baseFn.call(this, node);
    };
  };

  const allMethodNames = new Set([
    ...Object.getOwnPropertyNames(AV.DefaultIterVisitor.prototype),
    ...Object.getOwnPropertyNames(FullStaticIterVisitor.prototype),
    ...Object.getOwnPropertyNames(PoisonCollector.prototype),
  ]);
  for (const m of allMethodNames) {
    if (m === 'constructor' || m === 'option') continue;
    wrapExprMethod(m);
  }

  prog.visit(collector);
  return {
    sites,
    hasSection: collector.hasSection,
    hasTemplate: collector.hasTemplate,
  };
}

function buildPoisonMutants(src, uri, site) {
  const before = src.slice(0, site.start);
  const after = src.slice(site.end);
  const candidates = [];
  if (site.kind === 'construct-lazy') {
    candidates.push(before + 'lazy ' + after);
  } else if (site.kind === 'ann') {
    candidates.push(before + POISON_TYPE + after);
  } else if (site.kind === 'col' || site.kind === 'ident') {
    candidates.push(before + POISON_COL + after);
  } else {
    candidates.push(before + `(${POISON_VAL})` + after);
    candidates.push(before + POISON_VAL + after);
  }
  for (const cand of candidates) {
    const parsed = SP.maybeStaticSurfaceParse(cand, uri);
    if (parsed.$name === 'right') {
      return cand;
    }
  }
  return null;
}

function runPoisonPillOnProgram(name, src, opts = {}) {
  const uri = (opts.compile && opts.compile.uri) || path.join(LANG_DIR, `__pbt_${name}.arr`);
  const compileOpts = {
    uri,
    baseDir: LANG_DIR,
    noGas: true,
    ...(opts.compile || {}),
  };
  SP.compileStatic(src, compileOpts);
  const prog = SP.staticSurfaceParse(src, uri);
  const skipChecks = compileOpts.checks === 'none' || compileOpts.checkMode === false;
  const { sites: allSites, hasSection, hasTemplate } = collectPoisonSites(prog, src, skipChecks);
  if (hasSection || hasTemplate) {
    return { skipped: true, testedMutants: 0, findings: [] };
  }

  const minOffset = opts.minOffset || 0;
  let sites = minOffset > 0 ? allSites.filter((s) => s.start >= minOffset) : allSites;
  if (opts.maxExprMutants && sites.length > opts.maxExprMutants) {
    const priority = [];
    const generalExprs = [];
    for (const s of sites) {
      if (s.kind !== 'expr' || s.nodeName === 's-construct') priority.push(s);
      else generalExprs.push(s);
    }
    const budget = Math.max(20, opts.maxExprMutants - priority.length);
    if (generalExprs.length > budget) {
      const stride = generalExprs.length / budget;
      const sampled = [];
      for (let i = 0; i < budget; i++) {
        sampled.push(generalExprs[Math.floor(i * stride)]);
      }
      sites = [...priority, ...sampled];
    }
  }

  const findings = [];
  const testedSrcs = new Set();
  let testedMutants = 0;

  for (const site of sites) {
    const mutantSrc = buildPoisonMutants(src, uri, site);
    if (mutantSrc === null || testedSrcs.has(mutantSrc)) continue;
    testedSrcs.add(mutantSrc);
    testedMutants += 1;

    let err = null;
    try {
      SP.compileStatic(mutantSrc, compileOpts);
    } catch (e) {
      err = e;
    }
    if (err === null) {
      findings.push({
        pbt: 'poison-pill',
        bugKind: 'unvisited-ast',
        programName: name,
        site,
        origSnippet: src.slice(site.start, site.end),
        mutantSrc,
        origSrc: src,
      });
    } else if (!(err instanceof SP.StaticTypeError)) {
      findings.push({
        pbt: 'poison-pill',
        bugKind: 'non-static-type-error',
        programName: name,
        site,
        origSnippet: src.slice(site.start, site.end),
        errorMessage: String(err && err.stack ? err.stack : err),
        mutantSrc,
        origSrc: src,
      });
    }
  }

  return { skipped: false, testedMutants, findings };
}

const KNOWN_STATIC_CTORS = new Set([
  'list',
  'string',
  'array',
  'raw-array',
  'set',
  'list-set',
  'tree-set',
  'string-dict',
  'mutable-string-dict',
  'raw-row',
  'table-from-columns',
  'table-from-rows',
  'vector',
  'row-matrix',
  'col-matrix',
  'vector3d',
]);

function isStaticCtorSyntax(ctorExpr, moduleAliases) {
  const u = unwrapParens(ctorExpr);
  if (A.isSId(u) && !A.isSUnderscore(u.id)) {
    return KNOWN_STATIC_CTORS.has(u.id.toname());
  }
  if (A.isSDot(u)) {
    if (u.field === 'new-row') return true;
    const objU = unwrapParens(u.obj);
    if (A.isSId(objU) && !A.isSUnderscore(objU.id) && moduleAliases.has(objU.id.toname())) {
      return KNOWN_STATIC_CTORS.has(u.field);
    }
  }
  return false;
}

function isRawRowCtor(ctorExpr, moduleAliases) {
  const u = unwrapParens(ctorExpr);
  if (A.isSId(u) && !A.isSUnderscore(u.id)) return u.id.toname() === 'raw-row';
  if (A.isSDot(u)) {
    const objU = unwrapParens(u.obj);
    return (
      A.isSId(objU) &&
      !A.isSUnderscore(objU.id) &&
      moduleAliases.has(objU.id.toname()) &&
      u.field === 'raw-row'
    );
  }
  return false;
}

const NON_WRAPPABLE_EXPR_NAMES = new Set([
  's-block',
  's-let',
  's-var',
  's-rec',
  's-fun',
  's-data',
  's-data-expr',
  's-type',
  's-newtype',
  's-contract',
  's-check',
  's-check-test',
  's-provide-block',
  's-template',
  's-section',
  's-paren',
  's-method',
  's-assign',
  's-when',
  's-let-expr',
  's-letrec',
  's-type-let-expr',
]);

function collectTracePlan(prog, src, skipChecks, shallowRepeatable = false) {
  const moduleAliases = new Set();
  let hasProvideAll = false;
  let hasSectionOrTemplate = false;

  if (A.isSProvideAll(prog._provide)) {
    hasProvideAll = true;
  }
  for (const imp of prog.imports) {
    if (A.isSImport(imp) && !A.isSUnderscore(imp.name)) {
      moduleAliases.add(imp.name.toname());
    } else if (A.isSImportTypes(imp) && !A.isSUnderscore(imp.name)) {
      moduleAliases.add(imp.name.toname());
    }
  }

  const sites = [];
  const excludedObjs = new WeakSet();
  const rawRowLitKeys = new WeakSet();
  const methodValNames = new Set();
  const orderGroups = [];
  const adjGroups = [];
  let nextId = 1;

  const isUnder = (e) => {
    const u = unwrapParens(e);
    return A.isSId(u) && A.isSUnderscore(u.id);
  };

  const markNoWrap = (e) => {
    if (e && typeof e === 'object') {
      excludedObjs.add(e);
      const u = unwrapParens(e);
      if (u && typeof u === 'object') excludedObjs.add(u);
    }
  };

  const recordOrderGroup = (label, repeatable, exprList) => {
    const spans = [];
    for (const e of exprList) {
      if (e && hasValidSpan(e.l, src.length)) {
        spans.push({ start: e.l.startChar, end: e.l.endChar });
      }
    }
    if (spans.length >= 2) {
      orderGroups.push({ label, repeatable, spans });
    }
  };

  const recordAdjGroup = (label, repeatable, exprList) => {
    const spans = exprList.map((e) => {
      const u = unwrapParens(e);
      return u && hasValidSpan(u.l, src.length) ? { start: u.l.startChar, end: u.l.endChar } : null;
    });
    if (spans.length >= 2) {
      adjGroups.push({ label, repeatable, spans });
    }
  };

  const flattenArgForAdj = (arg, fieldName) => {
    if (
      (fieldName === 'select-columns' || fieldName === 'order-by-columns') &&
      A.isSConstruct(unwrapParens(arg))
    ) {
      const cu = unwrapParens(arg);
      const out = [];
      for (const v of cu.values) {
        const vu = unwrapParens(v);
        if (fieldName === 'order-by-columns' && A.isSTuple(vu) && vu.fields.length === 2) {
          const k0 = unwrapParens(vu.fields[0]);
          if (A.isSStr(k0)) {
            rawRowLitKeys.add(k0);
            out.push(vu.fields[1]);
          } else {
            out.push(vu.fields[0], vu.fields[1]);
          }
        } else {
          out.push(v);
        }
      }
      return out;
    }
    return [arg];
  };

  const walk = (node, state) => {
    if (!node || typeof node !== 'object') return;
    if (SParse.isSSection(node) || A.isSTemplate(node)) {
      hasSectionOrTemplate = true;
      return;
    }
    if (A.isSCheck(node)) {
      if (skipChecks) return;
      walk(node.body, { ...state, conditional: true });
      return;
    }
    if (A.isSParen(node)) {
      walk(node.expr, state);
      return;
    }

    let wrapThis = false;
    if (
      A.isExpr(node) &&
      !NON_WRAPPABLE_EXPR_NAMES.has(node.$name) &&
      !excludedObjs.has(node) &&
      !(shallowRepeatable && state.repeatable && state.repWrappedInBoundary) &&
      hasValidSpan(node.l, src.length)
    ) {
      if (
        A.isSId(node) &&
        (A.isSUnderscore(node.id) ||
          moduleAliases.has(node.id.toname()) ||
          methodValNames.has(node.id.toname()))
      ) {
        wrapThis = false;
      } else if (A.isSLam(node) && Array.isArray(node.params) && node.params.length > 0) {
        wrapThis = false;
      } else if (A.isSStr(node) && rawRowLitKeys.has(node)) {
        wrapThis = false;
      } else {
        wrapThis = true;
      }
    }

    let myId = null;
    if (wrapThis) {
      myId = nextId++;
      sites.push({
        id: myId,
        start: node.l.startChar,
        end: node.l.endChar,
        isStrLit: A.isSStr(node),
        repeatable: state.repeatable,
        conditional: state.conditional,
        boundaryDepth: state.boundaryDepth,
        nodeName: node.$name,
      });
      if (shallowRepeatable && state.repeatable) {
        state = { ...state, repWrappedInBoundary: true };
      }
    }

    if (A.isSProgram(node)) {
      walk(node.block, state);
      return;
    }
    if (A.isSBlock(node)) {
      const seqStmts = [];
      for (const s of node.stmts) {
        if (
          !A.isSFun(s) &&
          !A.isSData(s) &&
          !A.isSType(s) &&
          !A.isSNewtype(s) &&
          !A.isSContract(s) &&
          !A.isSCheck(s) &&
          !A.isSRec(s)
        ) {
          seqStmts.push(s);
        }
      }
      recordOrderGroup('block', state.repeatable, seqStmts);
      for (const s of node.stmts) {
        walk(s, state);
      }
      return;
    }
    if (A.isSUserBlock(node)) {
      walk(node.body, state);
      return;
    }
    if (A.isSLet(node)) {
      const uVal = unwrapParens(node.value);
      if (A.isSMethod(uVal) && node.name && !A.isSUnderscore(node.name.id)) {
        methodValNames.add(node.name.id.toname());
      }
      if (A.isSId(uVal) || A.isSLam(uVal) || A.isSMethod(uVal)) {
        markNoWrap(node.value);
      }
      walk(node.value, state);
      return;
    }
    if (A.isSVar(node) || A.isSAssign(node)) {
      walk(node.value, state);
      return;
    }
    if (A.isSRec(node)) {
      markNoWrap(node.value);
      walk(node.value, state);
      return;
    }
    if (A.isSFun(node)) {
      walk(node.body, { repeatable: true, conditional: true, boundaryDepth: state.boundaryDepth + 1, repWrappedInBoundary: false });
      if (node._check) walk(node._check, { ...state, conditional: true });
      return;
    }
    if (A.isSLam(node) || A.isSMethod(node)) {
      walk(node.body, { repeatable: true, conditional: true, boundaryDepth: state.boundaryDepth + 1, repWrappedInBoundary: false });
      if (node._check) walk(node._check, { ...state, conditional: true });
      return;
    }
    if (A.isSData(node) || A.isSDataExpr(node)) {
      for (const v of node.variants) {
        for (const wm of v.withMembers) walk(wm, state);
      }
      for (const sm of node.sharedMembers) walk(sm, state);
      if (node._check) walk(node._check, { ...state, conditional: true });
      return;
    }
    if (A.isSDataField(node) || A.isSMutableField(node)) {
      const uVal = unwrapParens(node.value);
      if (A.isSLam(uVal) || A.isSMethod(uVal)) markNoWrap(node.value);
      walk(node.value, state);
      return;
    }
    if (A.isSMethodField(node)) {
      walk(node.body, { repeatable: true, conditional: true, boundaryDepth: state.boundaryDepth + 1, repWrappedInBoundary: false });
      if (node._check) walk(node._check, { ...state, conditional: true });
      return;
    }
    if (A.isSWhen(node)) {
      walk(node.test, state);
      walk(node.block, { ...state, conditional: true });
      return;
    }
    if (A.isSIf(node) || A.isSIfElse(node) || A.isSIfPipe(node) || A.isSIfPipeElse(node)) {
      for (let i = 0; i < node.branches.length; i++) {
        const br = node.branches[i];
        walk(br.test, i === 0 ? state : { ...state, conditional: true });
        walk(br.body, { ...state, conditional: true });
      }
      if (node._else) {
        walk(node._else, { ...state, conditional: true });
      }
      return;
    }
    if (A.isSCases(node) || A.isSCasesElse(node)) {
      walk(node.val, state);
      for (const br of node.branches) {
        walk(br.body, { ...state, conditional: true });
      }
      if (node._else) {
        walk(node._else, { ...state, conditional: true });
      }
      return;
    }
    if (A.isSTryExcept && A.isSTryExcept(node)) {
      walk(node.body, state);
      walk(node._except, { ...state, conditional: true });
      return;
    }
    if (A.isSOp(node)) {
      if (isUnder(node.left) || isUnder(node.right)) {
        const curriedState = { repeatable: true, conditional: true, boundaryDepth: state.boundaryDepth + 1 };
        walk(node.left, curriedState);
        walk(node.right, curriedState);
        return;
      }
      if (node.op === 'opand' || node.op === 'opor') {
        walk(node.left, state);
        walk(node.right, { ...state, conditional: true });
      } else {
        if (node.op !== 'op^') {
          recordOrderGroup(`op:${node.op}`, state.repeatable, [node.left, node.right]);
          recordAdjGroup(`op:${node.op}`, state.repeatable, [node.left, node.right]);
        }
        walk(node.left, state);
        walk(node.right, state);
      }
      return;
    }
    if (A.isSApp(node)) {
      const fnU = unwrapParens(node._fun);
      const hasUnder =
        isUnder(node._fun) ||
        node.args.some(isUnder) ||
        (A.isSDot(fnU) && isUnder(fnU.obj));
      if (hasUnder) {
        const curriedState = { repeatable: true, conditional: true, boundaryDepth: state.boundaryDepth + 1 };
        if (A.isSDot(fnU)) {
          markNoWrap(node._fun);
          walk(fnU.obj, curriedState);
        } else {
          walk(node._fun, curriedState);
        }
        for (const a of node.args) walk(a, curriedState);
        return;
      }
      if (A.isSDot(fnU)) {
        markNoWrap(node._fun);
        if (fnU.field === 'filter' && node.args.length === 1 && A.isSLam(unwrapParens(node.args[0]))) {
          markNoWrap(node.args[0]);
        }
        const objU = unwrapParens(fnU.obj);
        const isModCall = A.isSId(objU) && !A.isSUnderscore(objU.id) && moduleAliases.has(objU.id.toname());
        const flatArgs = node.args.flatMap((a, ai) => (ai === 0 ? flattenArgForAdj(a, fnU.field) : [a]));
        if (isModCall) {
          markNoWrap(fnU.obj);
          recordOrderGroup(`mod-call:${fnU.field}`, state.repeatable, node.args);
          recordAdjGroup(`mod-call:${fnU.field}`, state.repeatable, flatArgs);
        } else {
          recordOrderGroup(`method-call:${fnU.field}`, state.repeatable, [fnU.obj, ...node.args]);
          recordAdjGroup(`method-call:${fnU.field}`, state.repeatable, [fnU.obj, ...flatArgs]);
          walk(fnU.obj, state);
        }
        for (let ai = 0; ai < node.args.length; ai++) {
          const arg = node.args[ai];
          if (
            ai === 0 &&
            (fnU.field === 'select-columns' || fnU.field === 'order-by-columns') &&
            A.isSConstruct(unwrapParens(arg))
          ) {
            markNoWrap(arg);
          }
          walk(arg, state);
        }
        return;
      }
      if (A.isSInstantiate(fnU)) {
        markNoWrap(node._fun);
        const inU = unwrapParens(fnU.expr);
        if (A.isSId(inU)) {
          markNoWrap(fnU.expr);
          recordOrderGroup('inst-call', state.repeatable, node.args);
          recordAdjGroup('inst-call', state.repeatable, node.args);
        } else if (A.isSDot(inU)) {
          markNoWrap(fnU.expr);
          const objU = unwrapParens(inU.obj);
          const isModCall = A.isSId(objU) && !A.isSUnderscore(objU.id) && moduleAliases.has(objU.id.toname());
          const flatArgs = node.args.flatMap((a, ai) => (ai === 0 ? flattenArgForAdj(a, inU.field) : [a]));
          if (!isModCall) {
            recordOrderGroup(`inst-method:${inU.field}`, state.repeatable, [inU.obj, ...node.args]);
            recordAdjGroup(`inst-method:${inU.field}`, state.repeatable, [inU.obj, ...flatArgs]);
            walk(inU.obj, state);
          } else {
            recordOrderGroup(`inst-mod:${inU.field}`, state.repeatable, node.args);
            recordAdjGroup(`inst-mod:${inU.field}`, state.repeatable, flatArgs);
          }
        } else {
          walk(fnU.expr, state);
        }
        for (let ai = 0; ai < node.args.length; ai++) {
          const arg = node.args[ai];
          if (
            ai === 0 &&
            (fnU.field === 'select-columns' || fnU.field === 'order-by-columns') &&
            A.isSConstruct(unwrapParens(arg))
          ) {
            markNoWrap(arg);
          }
          walk(arg, state);
        }
        return;
      }
      if (A.isSId(fnU)) {
        markNoWrap(node._fun);
        const callName = A.isSUnderscore(fnU.id) ? '_' : fnU.id.toname();
        recordOrderGroup(`id-call:${callName}`, state.repeatable, node.args);
        recordAdjGroup(`id-call:${callName}`, state.repeatable, node.args);
        for (let ai = 0; ai < node.args.length; ai++) {
          const arg = node.args[ai];
          walk(arg, state);
        }
        return;
      }
      recordOrderGroup('computed-call', state.repeatable, [node._fun, ...node.args]);
      recordAdjGroup('computed-call', state.repeatable, [node._fun, ...node.args]);
      walk(node._fun, state);
      for (const a of node.args) walk(a, state);
      return;
    }
    if (A.isSDot(node) || A.isSGetBang(node)) {
      if (A.isSDot(node) && isUnder(node.obj)) {
        markNoWrap(node.obj);
        return;
      }
      walk(node.obj, state);
      return;
    }
    if (A.isSBracket(node)) {
      recordOrderGroup('bracket', state.repeatable, [node.obj, node.key]);
      recordAdjGroup('bracket', state.repeatable, [node.obj, node.key]);
      walk(node.obj, state);
      walk(node.key, state);
      return;
    }
    if (A.isSTuple(node)) {
      recordOrderGroup('tuple', state.repeatable, node.fields);
      recordAdjGroup('tuple', state.repeatable, node.fields);
      for (const f of node.fields) walk(f, state);
      return;
    }
    if (A.isSTupleGet(node)) {
      walk(node.tup, state);
      return;
    }
    if (A.isSObj(node)) {
      const valFields = [];
      for (const f of node.fields) {
        if (A.isSDataField(f) || A.isSMutableField(f)) valFields.push(f.value);
      }
      recordOrderGroup('obj', state.repeatable, valFields);
      recordAdjGroup('obj', state.repeatable, valFields);
      for (const f of node.fields) walk(f, state);
      return;
    }
    if (A.isSExtend(node) || A.isSUpdate(node)) {
      const seq = [node.supe];
      for (const f of node.fields) {
        if (A.isSDataField(f) || A.isSMutableField(f)) seq.push(f.value);
      }
      recordOrderGroup(node.$name, state.repeatable, seq);
      recordAdjGroup(node.$name, state.repeatable, seq);
      walk(node.supe, state);
      for (const f of node.fields) walk(f, state);
      return;
    }
    if (A.isSArray(node)) {
      recordOrderGroup('raw-array', state.repeatable, node.values);
      recordAdjGroup('raw-array', state.repeatable, node.values);
      for (const v of node.values) walk(v, state);
      return;
    }
    if (A.isSConstruct(node)) {
      const ctorU = unwrapParens(node.constructorVal);
      const isRawRow = isRawRowCtor(ctorU, moduleAliases);
      const ordered = [];
      if (isStaticCtorSyntax(ctorU, moduleAliases)) {
        markNoWrap(node.constructorVal);
        if (A.isSDot(ctorU) && ctorU.field === 'new-row') {
          ordered.push(ctorU.obj);
          walk(ctorU.obj, state);
        }
      } else {
        ordered.push(node.constructorVal);
        walk(node.constructorVal, state);
      }
      for (const v of node.values) {
        const vu = unwrapParens(v);
        if (A.isSTuple(vu) && vu.fields.length === 2) {
          markNoWrap(v);
          const k0 = unwrapParens(vu.fields[0]);
          if (isRawRow) {
            if (A.isSStr(k0)) rawRowLitKeys.add(k0);
            ordered.push(vu.fields[1]);
          } else if (rawRowLitKeys.has(k0)) {
            ordered.push(vu.fields[1]);
          } else {
            ordered.push(vu.fields[0], vu.fields[1]);
          }
        } else {
          ordered.push(v);
        }
        walk(v, state);
      }
      recordOrderGroup('construct', state.repeatable, ordered);
      recordAdjGroup('construct', state.repeatable, ordered);
      return;
    }
    if (A.isSTable(node)) {
      const cells = [];
      for (const r of node.rows) {
        for (const el of r.elems) {
          cells.push(el);
          walk(el, state);
        }
      }
      recordOrderGroup('table-lit', state.repeatable, cells);
      recordAdjGroup('table-lit', state.repeatable, cells);
      return;
    }
    if (A.isSFor(node)) {
      const hdr = [node.iterator, ...node.bindings.map((b) => b.value)];
      recordOrderGroup('for-header', state.repeatable, hdr);
      recordAdjGroup('for-header', state.repeatable, hdr);
      walk(node.iterator, state);
      for (const b of node.bindings) walk(b.value, state);
      walk(node.body, { repeatable: true, conditional: true, boundaryDepth: state.boundaryDepth + 1, repWrappedInBoundary: false });
      return;
    }
    if (A.isSCheckTest(node)) {
      walk(node.left, { ...state, conditional: true });
      if (node.refinement) walk(node.refinement, { ...state, conditional: true });
      if (node.right) walk(node.right, { ...state, conditional: true });
      if (node.cause) walk(node.cause, { ...state, conditional: true });
      return;
    }
    if (A.isSCheckExpr(node)) {
      walk(node.expr, { ...state, conditional: true });
      return;
    }
    if (A.isSTableSelect(node) || A.isSTableExtract(node)) {
      walk(node.table, state);
      return;
    }
    if (A.isSTableOrder(node)) {
      walk(node.table, state);
      return;
    }
    if (A.isSTableFilter(node)) {
      walk(node.columnBinds.table, state);
      walk(node.predicate, { repeatable: true, conditional: true, boundaryDepth: state.boundaryDepth + 1 });
      return;
    }
    if (A.isSTableExtend(node)) {
      walk(node.columnBinds.table, state);
      for (const ext of node.extensions) {
        if (A.isSTableExtendField(ext)) {
          walk(ext.value, { repeatable: true, conditional: true, boundaryDepth: state.boundaryDepth + 1 });
        } else if (A.isSTableExtendReducer(ext)) {
          walk(ext.reducer, state);
        }
      }
      return;
    }
    if (A.isSLetExpr(node) || A.isSLetrec(node)) {
      const isRec = A.isSLetrec(node);
      for (const b of node.binds) {
        if (isRec) markNoWrap(b.value);
        walk(b.value, state);
      }
      walk(node.body, state);
      return;
    }
    if (A.isSTypeLetExpr(node)) {
      walk(node.body, state);
      return;
    }
    if (A.isSInstantiate(node)) {
      markNoWrap(node.expr);
      walk(node.expr, state);
    }
  };

  walk(prog, { repeatable: false, conditional: false, boundaryDepth: 0 });
  return {
    sites,
    orderGroups,
    adjGroups,
    hasProvideAll,
    hasSectionOrTemplate,
    bodyInsertPos: hasValidSpan(prog.block.l, src.length) ? prog.block.l.startChar : 0,
  };
}

function renderWrappedSource(src, sites, bodyInsertPos, useBox = false) {
  const isEmptyContext = /^\s*use\s+context\s+empty-context\b/m.test(src);
  const needBox = isEmptyContext || useBox;
  const dedupBySpan = new Map();
  for (const s of sites) {
    const key = `${s.start}:${s.end}`;
    dedupBySpan.set(key, s);
  }
  const uniqueSites = [...dedupBySpan.values()].sort((a, b) => {
    if (a.start !== b.start) return a.start - b.start;
    return b.end - a.end;
  });

  const root = { start: bodyInsertPos, end: src.length, site: null, children: [] };
  const stack = [root];
  for (const s of uniqueSites) {
    if (s.start < bodyInsertPos || s.end > src.length) continue;
    while (stack.length > 1 && s.start >= stack[stack.length - 1].end) {
      stack.pop();
    }
    const top = stack[stack.length - 1];
    if (s.start >= top.start && s.end <= top.end) {
      const node = { start: s.start, end: s.end, site: s, children: [] };
      top.children.push(node);
      stack.push(node);
    }
  }

  const renderNode = (n) => {
    let out = '';
    let cursor = n.start;
    for (const ch of n.children) {
      out += src.slice(cursor, ch.start);
      out += renderNode(ch);
      cursor = ch.end;
    }
    out += src.slice(cursor, n.end);
    if (!n.site) return out;
    if (!needBox && n.site.repeatable) {
      if (n.site.isStrLit) {
        const rawLit = src.slice(n.start, n.end);
        return `(block:\n  _ = __sp_tick_rep(${n.site.id})\n  __sp_s_${n.site.id} :: ${rawLit} = ${rawLit}\n  __sp_s_${n.site.id}\nend)`;
      }
      return `(block:\n  _ = __sp_tick_rep(${n.site.id})\n${out}\nend)`;
    }
    if (n.site.isStrLit) {
      const rawLit = src.slice(n.start, n.end);
      return `(block:\n  _ = __sp_tick(${n.site.id})\n  __sp_s_${n.site.id} :: ${rawLit} = ${rawLit}\n  _ = __sp_tick(${0 - n.site.id})\n  __sp_s_${n.site.id}\nend)`;
    }
    return `(__sp_wrap(${n.site.id}, lam() block:\n${out}\nend))`;
  };

  const renderedBody = renderNode(root);
  const tailExpr = needBox ? '\n__sp_box\n' : '\nnothing\n';
  return src.slice(0, bodyInsertPos) + makeTracePreamble(isEmptyContext, needBox) + renderedBody + tailExpr;
}

function decodeTraceFromRawBox(rawValue) {
  if (!rawValue || rawValue.$name !== '__sp_cell' || !rawValue.f0 || !rawValue.f0.hasVal) {
    return null;
  }
  const ids = [];
  let cur = rawValue.f0.val;
  while (cur && cur.$name === '__sp_tcons') {
    ids.push(Number(cur.f0));
    cur = cur.f1;
  }
  ids.reverse();
  return ids;
}

function eraseSingletonStrWrappersForDynamic(instrumentedSrc) {
  return instrumentedSrc.replace(/ :: "(?:[^"\\]|\\.)*"(?=\s*=)/g, '');
}

function runDynamicTrace(instrumentedSrc, tmpDir) {
  const dynBody = eraseSingletonStrWrappersForDynamic(instrumentedSrc).replace(
    /\n__sp_box\n$/,
    [
      '',
      'fun __sp_dump(t):',
      '  cases (__SpTrace) t:',
      '    | __sp_tnil => ""',
      '    | __sp_tcons(id, tl) => string-append(string-append(__sp_dump(tl), num-to-string(id)), ",")',
      '  end',
      'end',
      'check "__sp_final_dump":',
      '  _ = print(string-append(string-append("__SP_TRACE:", __sp_dump(__sp_box!v)), ":END"))',
      '  true is true',
      'end',
      '',
    ].join('\n')
  );

  const arrFile = path.join(tmpDir, 'dyn_trace.arr');
  const jarrFile = path.join(tmpDir, 'dyn_trace.jarr');
  const cacheDir = path.join(tmpDir, 'dyn-cache');
  fs.mkdirSync(cacheDir, { recursive: true });
  fs.writeFileSync(arrFile, dynBody, 'utf8');

  const buildRes = cp.spawnSync(
    process.execPath,
    [
      PYRET_CLI,
      '--builtin-js-dir',
      'src/js/trove/',
      '--builtin-arr-dir',
      'src/arr/trove/',
      '--require-config',
      'src/scripts/standalone-configA.json',
      '--compiled-dir',
      cacheDir,
      '--outfile',
      jarrFile,
      '--build-runnable',
      arrFile,
      '-check-all',
    ],
    { cwd: LANG_DIR, encoding: 'utf8', timeout: 120000 }
  );
  if (buildRes.status !== 0) {
    return { ok: false, stage: 'compile', stderr: buildRes.stderr || buildRes.stdout };
  }
  const runRes = cp.spawnSync(process.execPath, [jarrFile], {
    cwd: LANG_DIR,
    env: { ...process.env, NODE_PATH: path.join(LANG_DIR, 'node_modules') },
    encoding: 'utf8',
    timeout: 60000,
  });
  if (runRes.status !== 0) {
    return { ok: false, stage: 'run', stderr: runRes.stderr || runRes.stdout };
  }
  const m = /__SP_TRACE:([0-9,-]*):END/.exec(runRes.stdout);
  if (!m) {
    return { ok: false, stage: 'parse-output', stdout: runRes.stdout };
  }
  const trace = m[1]
    .split(',')
    .filter((x) => x.length > 0)
    .map((x) => Number(x));
  return { ok: true, trace };
}

async function runEffectTraceOnProgram(name, src, opts = {}, diffTmpDir = null) {
  const uri = (opts.compile && opts.compile.uri) || path.join(LANG_DIR, `__trace_${name}.arr`);
  const compileOpts = {
    uri,
    baseDir: LANG_DIR,
    noGas: true,
    ...(opts.compile || {}),
  };

  let baseCompiled;
  try {
    baseCompiled = SP.compileStatic(src, compileOpts);
  } catch (_e) {
    return { skipped: true, reason: 'baseline-compile-failed', findings: [] };
  }
  const isEmptyContext = /^\s*use\s+context\s+empty-context\b/m.test(src);
  const baseEval = await SP.evalStaticProgramAsync(baseCompiled.ir, { noGas: true }, baseCompiled.js);
  if (!baseEval.outcome || (isEmptyContext && baseEval.outcome.status !== 'val')) {
    return { skipped: true, reason: 'baseline-non-val', findings: [] };
  }
  const baseCompletedVal = baseEval.outcome.status === 'val';

  const prog = SP.staticSurfaceParse(src, uri);
  const skipChecks = compileOpts.checks === 'none' || compileOpts.checkMode === false;
  const plan = collectTracePlan(prog, src, skipChecks, Boolean(opts.shallowRepeatable));
  if (plan.hasProvideAll || plan.hasSectionOrTemplate || plan.sites.length === 0) {
    return { skipped: true, reason: 'unsupported-module-shape', findings: [] };
  }

  const needBox = isEmptyContext || diffTmpDir !== null;
  let activeSites = plan.sites;
  let instrumentedSrc = renderWrappedSource(src, activeSites, plan.bodyInsertPos, needBox);
  const findings = [];

  let instCompiled;
  try {
    instCompiled = SP.compileStatic(instrumentedSrc, compileOpts);
  } catch (e) {
    if (opts.allowPruneSyntacticSites) {
      const probeOpts = { ...compileOpts, skipLeanCheck: true };
      const canProbe = (cand) => {
        try {
          SP.compileStatic(
            renderWrappedSource(src, cand, plan.bodyInsertPos, needBox),
            probeOpts
          );
          return true;
        } catch (_err) {
          return false;
        }
      };
      if (!canProbe([])) {
        return { skipped: true, reason: 'corpus-syntactic-specialization', findings: [] };
      }
      const filterValid = (prefix, cand) => {
        if (cand.length === 0) return prefix;
        const combined = prefix.concat(cand);
        if (canProbe(combined)) return combined;
        if (cand.length === 1) return prefix;
        const mid = Math.floor(cand.length / 2);
        const withLeft = filterValid(prefix, cand.slice(0, mid));
        return filterValid(withLeft, cand.slice(mid));
      };
      const remaining = filterValid([], activeSites);
      if (remaining.length > 0) {
        try {
          instrumentedSrc = renderWrappedSource(src, remaining, plan.bodyInsertPos, needBox);
          instCompiled = SP.compileStatic(instrumentedSrc, compileOpts);
          activeSites = remaining;
        } catch (_err2) {
          return { skipped: true, reason: 'corpus-syntactic-specialization', findings: [] };
        }
      } else {
        return { skipped: true, reason: 'corpus-syntactic-specialization', findings: [] };
      }
    } else {
      findings.push({
        pbt: 'effect-trace',
        bugKind: 'instrumentation-compile-failed',
        programName: name,
        errorMessage: String(e && e.message ? e.message : e),
        instrumentedSrc,
        origSrc: src,
      });
      return { skipped: false, sitesCount: plan.sites.length, findings };
    }
  }

  const repeatableIds = new Set();
  for (const s of activeSites) {
    if (s.repeatable) repeatableIds.add(s.id);
  }
  const liveEvents = [];
  const collapseRepeatable = diffTmpDir === null;
  const traceRuntime = isEmptyContext
    ? undefined
    : SP.createRuntime({
        onDisplay: (v) => {
          if (v && Array.isArray(v.elems) && v.elems.length === 2 && v.elems[0] === '__sp_trace_ev__') {
            const ev = Number(v.elems[1]);
            if (
              collapseRepeatable &&
              repeatableIds.has(Math.abs(ev)) &&
              liveEvents.length > 0 &&
              repeatableIds.has(Math.abs(liveEvents[liveEvents.length - 1]))
            ) {
              return;
            }
            liveEvents.push(ev);
          }
        },
      });
  const instEval = await SP.evalStaticProgramAsync(
    instCompiled.ir,
    traceRuntime ? { noGas: true, runtime: traceRuntime } : { noGas: true },
    instCompiled.js
  );
  const trace = !isEmptyContext ? liveEvents : decodeTraceFromRawBox(instEval.rawValue);
  if (!trace || !instEval.outcome || instEval.outcome.status !== baseEval.outcome.status) {
    findings.push({
      pbt: 'effect-trace',
      bugKind: 'instrumentation-eval-failed',
      programName: name,
      baseStatus: baseEval.outcome && baseEval.outcome.status,
      outcome: util.inspect(instEval.outcome, { depth: 5 }),
      instrumentedSrc,
      origSrc: src,
    });
    return { skipped: false, sitesCount: plan.sites.length, findings };
  }

  if (baseEval.checkResults && instEval.checkResults) {
    const usesRandom = /\brandom\b|random-matrix/.test(src);
    if (
      baseEval.checkResults.failed !== instEval.checkResults.failed ||
      (!usesRandom && baseEval.checkResults.total !== instEval.checkResults.total)
    ) {
      findings.push({
        pbt: 'effect-trace',
        bugKind: 'check-results-changed',
        programName: name,
        baseChecks: baseEval.checkResults,
        instChecks: instEval.checkResults,
        origSrc: src,
      });
    }
  }

  const counts = new Map();
  const positionsById = new Map();
  const invocationsById = new Map();
  const openStack = [];
  for (let idx = 0; idx < trace.length; idx++) {
    const ev = trace[idx];
    if (ev > 0) {
      counts.set(ev, (counts.get(ev) || 0) + 1);
      if (!positionsById.has(ev)) positionsById.set(ev, []);
      positionsById.get(ev).push(idx);
      const inv = { id: ev, enterIdx: idx, exitIdx: -1 };
      openStack.push(inv);
      if (!invocationsById.has(ev)) invocationsById.set(ev, []);
      invocationsById.get(ev).push(inv);
    } else if (ev < 0) {
      const targetId = -ev;
      for (let s = openStack.length - 1; s >= 0; s--) {
        if (openStack[s].id === targetId) {
          openStack[s].exitIdx = idx;
          openStack.length = s;
          break;
        }
      }
    }
  }

  for (const site of activeSites) {
    const c = counts.get(site.id) || 0;
    if (!site.repeatable && c > 1) {
      findings.push({
        pbt: 'effect-trace',
        bugKind: 'duplicate-evaluation',
        programName: name,
        site,
        evalCount: c,
        origSnippet: src.slice(site.start, site.end),
        trace,
        origSrc: src,
        instrumentedSrc,
      });
    } else if (baseCompletedVal && !site.repeatable && !site.conditional && c === 0) {
      findings.push({
        pbt: 'effect-trace',
        bugKind: 'unexecuted-unconditional-expr',
        programName: name,
        site,
        evalCount: 0,
        origSnippet: src.slice(site.start, site.end),
        trace,
        origSrc: src,
      });
    }
  }

  const activeSiteBySpan = new Map();
  for (const s of activeSites) {
    activeSiteBySpan.set(`${s.start}:${s.end}`, s);
  }

  for (const grp of plan.adjGroups) {
    if (grp.repeatable) continue;
    for (let k = 0; k + 1 < grp.spans.length; k++) {
      const spA = grp.spans[k];
      const spB = grp.spans[k + 1];
      if (!spA || !spB) continue;
      const siteA = activeSiteBySpan.get(`${spA.start}:${spA.end}`);
      const siteB = activeSiteBySpan.get(`${spB.start}:${spB.end}`);
      if (!siteA || !siteB) continue;
      const invsA = invocationsById.get(siteA.id) || [];
      const invsB = invocationsById.get(siteB.id) || [];
      if (invsA.length !== 1) continue;
      const invA = invsA[0];
      const invB = invsB[0];
      if (invA.exitIdx >= 0) {
        if (!invB) {
          findings.push({
            pbt: 'effect-trace',
            bugKind: 'premature-callee-abort-before-arg',
            programName: name,
            groupLabel: grp.label,
            earlierSnippet: src.slice(spA.start, spA.end),
            laterSnippet: src.slice(spB.start, spB.end),
            trace,
            origSrc: src,
          });
          break;
        }
        if (invB.enterIdx !== invA.exitIdx + 1) {
          const midEv = trace[invA.exitIdx + 1];
          findings.push({
            pbt: 'effect-trace',
            bugKind: 'interleaved-effect-between-args',
            programName: name,
            groupLabel: grp.label,
            earlierSnippet: src.slice(spA.start, spA.end),
            laterSnippet: src.slice(spB.start, spB.end),
            exitIdxA: invA.exitIdx,
            enterIdxB: invB.enterIdx,
            interleavedEvent: midEv,
            trace,
            origSrc: src,
          });
          break;
        }
      } else if (invB) {
        findings.push({
          pbt: 'effect-trace',
          bugKind: 'sibling-evaluated-after-aborted-arg',
          programName: name,
          groupLabel: grp.label,
          earlierSnippet: src.slice(spA.start, spA.end),
          laterSnippet: src.slice(spB.start, spB.end),
          trace,
          origSrc: src,
        });
        break;
      }
    }
  }

  for (const grp of plan.orderGroups) {
    if (grp.repeatable) continue;
    let prevMaxPos = -1;
    let prevSpan = null;
    for (const sp of grp.spans) {
      const directSites = activeSites.filter(
        (s) => !s.repeatable && s.start >= sp.start && s.end <= sp.end
      );
      let minPos = Infinity;
      let maxPos = -1;
      for (const ds of directSites) {
        const posList = positionsById.get(ds.id);
        if (posList && posList.length > 0) {
          if (posList[0] < minPos) minPos = posList[0];
          if (posList[posList.length - 1] > maxPos) maxPos = posList[posList.length - 1];
        }
      }
      if (maxPos >= 0) {
        if (prevMaxPos >= 0 && minPos < prevMaxPos) {
          findings.push({
            pbt: 'effect-trace',
            bugKind: 'evaluation-order-inversion',
            programName: name,
            groupLabel: grp.label,
            earlierSnippet: src.slice(prevSpan.start, prevSpan.end),
            laterSnippet: src.slice(sp.start, sp.end),
            prevMaxPos,
            laterMinPos: minPos,
            trace,
            origSrc: src,
          });
          break;
        }
        prevMaxPos = maxPos;
        prevSpan = sp;
      }
    }
  }

  if (diffTmpDir !== null) {
    const dynRes = runDynamicTrace(instrumentedSrc, diffTmpDir);
    if (!dynRes.ok) {
      findings.push({
        pbt: 'effect-trace-diff',
        bugKind: `dynamic-${dynRes.stage}-failed`,
        programName: name,
        detail: dynRes.stderr || dynRes.stdout,
        origSrc: src,
      });
    } else if (
      dynRes.trace.length !== trace.length ||
      dynRes.trace.some((v, idx) => v !== trace[idx])
    ) {
      findings.push({
        pbt: 'effect-trace-diff',
        bugKind: 'dynamic-trace-mismatch',
        programName: name,
        staticTrace: trace,
        dynamicTrace: dynRes.trace,
        sites: activeSites.map((s) => ({
          id: s.id,
          nodeName: s.nodeName,
          snippet: src.slice(s.start, s.end),
        })),
        origSrc: src,
      });
    }
  }

  return { skipped: false, sitesCount: activeSites.length, findings };
}

function loadStaticSuiteArrCorpus() {
  const staticDir = path.join(LANG_DIR, 'tests/pyret/static-tests');
  const manifestPath = path.join(staticDir, 'manifest.json');
  if (!fs.existsSync(manifestPath)) return [];
  const manifest = JSON.parse(fs.readFileSync(manifestPath, 'utf8'));
  const items = [];
  for (const [rel, meta] of Object.entries(manifest.files || {})) {
    if (meta.status !== 'unchanged' && meta.status !== 'adapted') continue;
    const abs = path.join(staticDir, rel);
    const src = fs.readFileSync(abs, 'utf8');
    items.push({
      name: `static-suite/${rel}`,
      src,
      opts: {
        maxExprMutants: 120,
        allowPruneSyntacticSites: true,
        shallowRepeatable: true,
        compile: {
          uri: abs,
          filePath: abs,
          baseDir: path.dirname(abs),
          checks: 'main',
        },
      },
    });
  }
  return items;
}

function loadLanguageCorpus() {
  const topics = [
    'core',
    'records-objects',
    'data',
    'polymorphism',
    'tables',
    'mutation',
    'checks-errors',
    'libraries',
  ];
  const items = [];
  for (const t of topics) {
    const mod = require(path.join(__dirname, 'language', `${t}.js`));
    for (const [name, src, opts] of mod.accepts || []) {
      items.push({ name: `${t}/${name}`, src, opts: opts || {} });
    }
  }
  return items;
}

function parseCliArgs(argv) {
  const cfg = {
    seeds: 15,
    startSeed: 1,
    corpus: true,
    corpusMaxExprMutants: 25,
    staticSuite: false,
    generated: true,
    poison: true,
    trace: true,
    diffDynamicCount: 0,
    keepGoing: false,
    outJson: null,
    filter: null,
  };
  for (const arg of argv) {
    if (arg === '--keep-going') cfg.keepGoing = true;
    else if (arg === '--full') {
      cfg.seeds = 120;
      cfg.corpusMaxExprMutants = 0;
      cfg.staticSuite = true;
      cfg.diffDynamicCount = 15;
    }
    else if (arg === '--no-corpus') cfg.corpus = false;
    else if (arg === '--static-suite') cfg.staticSuite = true;
    else if (arg === '--no-gen') cfg.generated = false;
    else if (arg === '--no-poison') cfg.poison = false;
    else if (arg === '--no-trace') cfg.trace = false;
    else if (arg.startsWith('--seeds=')) cfg.seeds = Number(arg.slice('--seeds='.length));
    else if (arg.startsWith('--corpus-max-mutants=')) cfg.corpusMaxExprMutants = Number(arg.slice('--corpus-max-mutants='.length));
    else if (arg.startsWith('--start-seed=')) cfg.startSeed = Number(arg.slice('--start-seed='.length));
    else if (arg.startsWith('--diff-dynamic=')) cfg.diffDynamicCount = Number(arg.slice('--diff-dynamic='.length));
    else if (arg.startsWith('--out-json=')) cfg.outJson = arg.slice('--out-json='.length);
    else if (arg.startsWith('--filter=')) cfg.filter = arg.slice('--filter='.length);
  }
  return cfg;
}

async function main() {
  const cfg = parseCliArgs(process.argv.slice(2));
  await SP.initLeanWasm();

  const allFindings = [];
  let poisonMutantsTested = 0;
  let traceProgramsTested = 0;
  let traceSitesTested = 0;
  let diffProgramsTested = 0;

  const diffTmpDir =
    cfg.diffDynamicCount > 0 ? fs.mkdtempSync(path.join(os.tmpdir(), 'sp-elab-diff-')) : null;

  const recordFindings = (findings) => {
    if (findings.length === 0) return;
    allFindings.push(...findings);
    if (!cfg.keepGoing) {
      const f = findings[0];
      throw new Error(
        `Elaborator PBT failure [${f.pbt}:${f.bugKind}] in ${f.programName}:\n` +
          util.inspect(f, { depth: 5, maxStringLength: 1200 })
      );
    }
  };

  try {
    if (cfg.corpus) {
      const corpus = loadLanguageCorpus();
      for (const item of corpus) {
        if (cfg.filter && !item.name.includes(cfg.filter)) continue;
        const itemOpts = {
          ...item.opts,
          allowPruneSyntacticSites: true,
          ...(cfg.corpusMaxExprMutants > 0 ? { maxExprMutants: cfg.corpusMaxExprMutants } : {}),
        };
        if (cfg.poison) {
          const pr = runPoisonPillOnProgram(item.name, item.src, itemOpts);
          poisonMutantsTested += pr.testedMutants;
          recordFindings(pr.findings);
        }
        if (cfg.trace) {
          const tr = await runEffectTraceOnProgram(item.name, item.src, itemOpts, null);
          if (!tr.skipped) {
            traceProgramsTested += 1;
            traceSitesTested += tr.sitesCount;
          }
          recordFindings(tr.findings);
        }
      }
    }

    if (cfg.staticSuite) {
      const suiteItems = loadStaticSuiteArrCorpus();
      for (const item of suiteItems) {
        if (cfg.filter && !item.name.includes(cfg.filter)) continue;
        if (cfg.poison) {
          const pr = runPoisonPillOnProgram(item.name, item.src, item.opts);
          poisonMutantsTested += pr.testedMutants;
          recordFindings(pr.findings);
        }
        if (cfg.trace) {
          const tr = await runEffectTraceOnProgram(item.name, item.src, item.opts, null);
          if (!tr.skipped) {
            traceProgramsTested += 1;
            traceSitesTested += tr.sitesCount;
          }
          recordFindings(tr.findings);
        }
      }
    }

    if (cfg.generated) {
      for (let i = 0; i < cfg.seeds; i++) {
        const seed = cfg.startSeed + i;
        const name = `gen-seed-${seed}`;
        if (cfg.filter && !name.includes(cfg.filter)) continue;
        const useDiff = diffTmpDir !== null && diffProgramsTested < cfg.diffDynamicCount;
        const src = generateProgram(seed, {
          depth: 3,
          includeChecks: true,
          dynamicCompat: useDiff,
        });
        if (cfg.poison) {
          const pr = runPoisonPillOnProgram(name, src, {
            minOffset: i === 0 ? 0 : PREAMBLE.length,
          });
          poisonMutantsTested += pr.testedMutants;
          recordFindings(pr.findings);
        }
        if (cfg.trace) {
          const tr = await runEffectTraceOnProgram(name, src, {}, useDiff ? diffTmpDir : null);
          if (!tr.skipped) {
            traceProgramsTested += 1;
            traceSitesTested += tr.sitesCount;
            if (useDiff) diffProgramsTested += 1;
          }
          recordFindings(tr.findings);
        }
      }
      if (cfg.trace) {
        for (const [tName, tSrc] of generateThrowingPrograms()) {
          if (cfg.filter && !tName.includes(cfg.filter)) continue;
          const tr = await runEffectTraceOnProgram(tName, tSrc, {}, null);
          if (!tr.skipped) {
            traceProgramsTested += 1;
            traceSitesTested += tr.sitesCount;
          }
          recordFindings(tr.findings);
        }
      }
    }
  } finally {
    if (diffTmpDir) {
      fs.rmSync(diffTmpDir, { recursive: true, force: true });
    }
    if (cfg.outJson) {
      fs.writeFileSync(
        cfg.outJson,
        JSON.stringify(
          {
            poisonMutantsTested,
            traceProgramsTested,
            traceSitesTested,
            diffProgramsTested,
            findingsCount: allFindings.length,
            findings: allFindings,
          },
          null,
          2
        ),
        'utf8'
      );
    }
  }

  console.log(
    `ELAB_PBT_SUMMARY: poisonMutants=${poisonMutantsTested} tracePrograms=${traceProgramsTested} ` +
      `traceSites=${traceSitesTested} diffDynamic=${diffProgramsTested} findings=${allFindings.length}`
  );

  if (allFindings.length > 0) {
    const byKey = new Map();
    for (const f of allFindings) {
      const k = `${f.pbt}:${f.bugKind}:${f.site ? f.site.label || f.site.nodeName : f.groupLabel || ''}`;
      if (!byKey.has(k)) byKey.set(k, []);
      byKey.get(k).push(f);
    }
    console.log('FINDING_BUCKETS:');
    for (const [k, arr] of byKey) {
      const sample = arr[0];
      console.log(
        `  - ${k} (count=${arr.length}) sample=${sample.programName} snippet=${JSON.stringify(
          (sample.origSnippet || sample.earlierSnippet || '').slice(0, 80)
        )}`
      );
    }
    process.exit(1);
  }
}

module.exports = {
  runPoisonPillOnProgram,
  runEffectTraceOnProgram,
};

if (require.main === module) {
  main().catch((err) => {
    console.error(err);
    process.exit(1);
  });
}
