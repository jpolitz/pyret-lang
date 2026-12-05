import * as A from '../ast';
import { setModulePath } from '../interop/amd';
import { jsnums, throwingErrbacks } from '../interop/js-numbers';
import { maybeSurfaceParse } from '../parse-pyret';
import { Loc, dummyLoc } from '../srcloc';
import {
  BUILTIN_TYPE_NAMES,
  BuiltinEntry,
  elaborateBuiltinValue,
  lookupBuiltin,
} from './builtins';
import { StaticTypeError } from './errors';
import {
  AdtDecl,
  CasesBranchExpr,
  CoreProgram,
  DefEntry,
  Expr,
  FixSig,
  Lit,
  NumVal,
  PrimName,
  RecordFieldExpr,
  RecordFieldTy,
  Ty,
  Variance,
  VariantDecl,
  tyArrow,
  tyBool,
  tyBot,
  tyData,
  tyForall,
  tyMeth,
  tyMu,
  tyNothing,
  tyNum,
  tyRecord,
  tyStr,
  tyTop,
  tyTuple,
  tyUnion,
  tyVar,
} from './ir';
import { getStaticTroveSource, isStaticTroveModule } from './stdlib';
import {
  computeAdtVariances,
  formatTy,
  isSubtype,
  lookupRecordField,
  noSurfaceMeth,
  shiftTy,
  substTy0,
  substTyList,
  tyEq,
  unfoldMu,
  wrapForall,
} from './types';
import { floatToBits } from './wire';

export {
  computeAdtVariances,
  formatTy,
  isSubtype,
  shiftTy,
  substTy0,
  substTyList,
  tyEq,
  unfoldMu,
  wrapForall,
};

let parserPathConfigured = false;

function ensureParserModulePath(): void {
  if (parserPathConfigured) return;
  parserPathConfigured = true;
  if (typeof process !== 'undefined' && process.versions && process.versions.node) {
    try {
      const fsMod = require('fs');
      const pathMod = require('path');
      const rootCandidates = [
        pathMod.join(__dirname, '..', '..', '..'),
        pathMod.join(__dirname, '..', '..', '..', '..'),
      ];
      for (const langRoot of rootCandidates) {
        const defaultTarget = pathMod.join(langRoot, 'build', 'ts-compiler', 'js', 'pyret-parser.js');
        if (fsMod.existsSync(defaultTarget)) {
          return;
        }
        const candidates = [
          pathMod.join(langRoot, 'build', 'phaseA', 'js', 'pyret-parser.js'),
          pathMod.join(langRoot, 'build', 'phase0', 'js', 'pyret-parser.js'),
        ];
        for (const c of candidates) {
          if (fsMod.existsSync(c)) {
            setModulePath('pyret-base/js/pyret-parser', c);
            return;
          }
        }
      }
    } catch (_e) {
      void _e;
    }
  }
}

export function parseStaticSurface(src: string, uri: string = 'interactions'): A.Program {
  ensureParserModulePath();
  const parsed = maybeSurfaceParse(src, uri);
  if (parsed.$name === 'left') {
    throw parsed.v.exn;
  }
  return parsed.v;
}

const parsedTroveAstCache = new Map<string, A.Program>();

function getParsedTroveProgram(modName: string): A.Program {
  const cached = parsedTroveAstCache.get(modName);
  if (cached !== undefined) return cached;
  const src = getStaticTroveSource(modName);
  if (src === undefined) {
    throw new StaticTypeError(`Unknown static-trove module '${modName}'`, dummyLoc);
  }
  const prog = parseStaticSurface(src, `static-trove/${modName}.arr`);
  parsedTroveAstCache.set(modName, prog);
  return prog;
}

export function hasStaticUseHeaderInSource(src: string, uri: string = 'check-header'): boolean {
  try {
    const prog = parseStaticSurface(src, uri);
    if (!prog._use) return false;
    const kind = prog._use.n.toname();
    if ((kind === 'context' || kind === 'language') && A.isSConstImport(prog._use.mod)) {
      return prog._use.mod.mod === 'static-pyret';
    }
    return false;
  } catch (_e) {
    return false;
  }
}

function absBigInt(n: bigint): bigint {
  return n < 0n ? -n : n;
}

function gcdBigInt(a: bigint, b: bigint): bigint {
  let x = absBigInt(a);
  let y = absBigInt(b);
  while (y !== 0n) {
    const r = x % y;
    x = y;
    y = r;
  }
  return x === 0n ? 1n : x;
}

export function mkExactNumVal(num: bigint, den: bigint): NumVal {
  let n = num;
  let d = den;
  if (d < 0n) {
    n = -n;
    d = -d;
  }
  if (n === 0n) {
    return { tag: 'exact', num: 0n, den: 1n };
  }
  const g = gcdBigInt(n, d);
  return { tag: 'exact', num: n / g, den: d / g };
}

interface UVarNode {
  readonly tag: 'uvar';
  readonly id: number;
  level: number;
  link?: ITy;
  upperBounds: ITy[];
  generalizedParamId?: number;
}

interface IRecordField {
  readonly name: string;
  readonly ty: ITy;
}

interface IDataArg {
  readonly variance: Variance;
  readonly ty: ITy;
}

interface IMuObjNode {
  readonly tag: 'imu_obj';
  readonly paramId: number;
  fields: IRecordField[];
}

type ITy =
  | { readonly tag: 'num' }
  | { readonly tag: 'str' }
  | { readonly tag: 'bool' }
  | { readonly tag: 'nothing' }
  | { readonly tag: 'top' }
  | { readonly tag: 'bot' }
  | { readonly tag: 'skolem'; readonly id: number; readonly name: string }
  | { readonly tag: 'dbvar'; readonly idx: number }
  | { readonly tag: 'arrow'; readonly params: readonly ITy[]; readonly ret: ITy }
  | { readonly tag: 'meth'; readonly selfTy: ITy; readonly params: readonly ITy[]; readonly ret: ITy }
  | { readonly tag: 'forall_skolem'; readonly paramId: number; readonly body: ITy }
  | { readonly tag: 'forall_db'; readonly body: ITy }
  | { readonly tag: 'mu_db'; readonly body: ITy }
  | IMuObjNode
  | { readonly tag: 'tuple'; readonly elems: readonly ITy[] }
  | { readonly tag: 'record'; readonly fields: readonly IRecordField[] }
  | { readonly tag: 'data'; readonly adtId: number; readonly args: readonly IDataArg[] }
  | { readonly tag: 'union'; readonly left: ITy; readonly right: ITy }
  | UVarNode;

const ityNum: ITy = { tag: 'num' };
const ityStr: ITy = { tag: 'str' };
const ityBool: ITy = { tag: 'bool' };
const ityNothing: ITy = { tag: 'nothing' };
const ityTop: ITy = { tag: 'top' };
const ityBot: ITy = { tag: 'bot' };
const ityArrow = (params: readonly ITy[], ret: ITy): ITy => ({ tag: 'arrow', params, ret });
const ityMeth = (selfTy: ITy, params: readonly ITy[], ret: ITy): ITy => ({ tag: 'meth', selfTy, params, ret });
const ityTuple = (elems: readonly ITy[]): ITy => ({ tag: 'tuple', elems });
const ityRecord = (fields: readonly IRecordField[]): ITy => ({ tag: 'record', fields });
const ityData = (adtId: number, args: readonly IDataArg[]): ITy => ({ tag: 'data', adtId, args });
const ityUnion = (left: ITy, right: ITy): ITy => ({ tag: 'union', left, right });

function tyToITy(t: Ty): ITy {
  switch (t.tag) {
    case 'num': return ityNum;
    case 'str': return ityStr;
    case 'bool': return ityBool;
    case 'nothing': return ityNothing;
    case 'top': return ityTop;
    case 'bot': return ityBot;
    case 'tvar': return { tag: 'dbvar', idx: t.idx };
    case 'arrow': return ityArrow(t.params.map(tyToITy), tyToITy(t.ret));
    case 'meth': return ityMeth(tyToITy(t.selfTy), t.params.map(tyToITy), tyToITy(t.ret));
    case 'forall': return { tag: 'forall_db', body: tyToITy(t.body) };
    case 'mu': return { tag: 'mu_db', body: tyToITy(t.body) };
    case 'tuple': return ityTuple(t.elems.map(tyToITy));
    case 'record': return ityRecord(t.fields.map((f) => ({ name: f.name, ty: tyToITy(f.ty) })));
    case 'data': return ityData(t.adtId, t.args.map((a) => ({ variance: a.variance, ty: tyToITy(a.ty) })));
    case 'union': return ityUnion(tyToITy(t.left), tyToITy(t.right));
  }
}

function deref(t: ITy): ITy {
  let cur = t;
  while (cur.tag === 'uvar' && cur.link !== undefined) {
    cur = cur.link;
  }
  return cur;
}

function wrapForallSkolems(paramIds: readonly number[], body: ITy): ITy {
  let acc = body;
  for (let i = paramIds.length - 1; i >= 0; i--) {
    acc = { tag: 'forall_skolem', paramId: paramIds[i], body: acc };
  }
  return acc;
}

function substSkolemsITy(mapping: ReadonlyMap<number, ITy>, t: ITy, seenMu?: Set<number>): ITy {
  if (mapping.size === 0) return t;
  const d = deref(t);
  switch (d.tag) {
    case 'num':
    case 'str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
    case 'dbvar':
      return d;
    case 'uvar': {
      if (d.generalizedParamId !== undefined) {
        const hit = mapping.get(d.generalizedParamId);
        if (hit !== undefined) return hit;
      }
      return d;
    }
    case 'skolem': {
      const hit = mapping.get(d.id);
      return hit !== undefined ? hit : d;
    }
    case 'arrow':
      return ityArrow(
        d.params.map((p) => substSkolemsITy(mapping, p, seenMu)),
        substSkolemsITy(mapping, d.ret, seenMu)
      );
    case 'meth':
      return ityMeth(
        substSkolemsITy(mapping, d.selfTy, seenMu),
        d.params.map((p) => substSkolemsITy(mapping, p, seenMu)),
        substSkolemsITy(mapping, d.ret, seenMu)
      );
    case 'forall_skolem': {
      if (mapping.has(d.paramId)) {
        const nextMap = new Map(mapping);
        nextMap.delete(d.paramId);
        return { tag: 'forall_skolem', paramId: d.paramId, body: substSkolemsITy(nextMap, d.body, seenMu) };
      }
      return { tag: 'forall_skolem', paramId: d.paramId, body: substSkolemsITy(mapping, d.body, seenMu) };
    }
    case 'forall_db':
      return { tag: 'forall_db', body: substSkolemsITy(mapping, d.body, seenMu) };
    case 'mu_db':
      return { tag: 'mu_db', body: substSkolemsITy(mapping, d.body, seenMu) };
    case 'imu_obj': {
      const s = seenMu ?? new Set<number>();
      if (s.has(d.paramId)) return d;
      return d;
    }
    case 'tuple':
      return ityTuple(d.elems.map((e) => substSkolemsITy(mapping, e, seenMu)));
    case 'record':
      return ityRecord(d.fields.map((f) => ({ name: f.name, ty: substSkolemsITy(mapping, f.ty, seenMu) })));
    case 'data':
      return ityData(
        d.adtId,
        d.args.map((a) => ({ variance: a.variance, ty: substSkolemsITy(mapping, a.ty, seenMu) }))
      );
    case 'union':
      return ityUnion(substSkolemsITy(mapping, d.left, seenMu), substSkolemsITy(mapping, d.right, seenMu));
  }
}

function substITyDb0(replacement: ITy, body: ITy, depth: number = 0): ITy {
  const d = deref(body);
  switch (d.tag) {
    case 'num':
    case 'str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
    case 'skolem':
    case 'uvar':
    case 'imu_obj':
      return d;
    case 'dbvar':
      if (d.idx === depth) return shiftITyDb(depth, replacement, 0);
      if (d.idx > depth) return { tag: 'dbvar', idx: d.idx - 1 };
      return d;
    case 'arrow':
      return ityArrow(
        d.params.map((p) => substITyDb0(replacement, p, depth)),
        substITyDb0(replacement, d.ret, depth)
      );
    case 'meth':
      return ityMeth(
        substITyDb0(replacement, d.selfTy, depth),
        d.params.map((p) => substITyDb0(replacement, p, depth)),
        substITyDb0(replacement, d.ret, depth)
      );
    case 'forall_skolem':
      return { tag: 'forall_skolem', paramId: d.paramId, body: substITyDb0(replacement, d.body, depth + 1) };
    case 'forall_db':
      return { tag: 'forall_db', body: substITyDb0(replacement, d.body, depth + 1) };
    case 'mu_db':
      return { tag: 'mu_db', body: substITyDb0(replacement, d.body, depth + 1) };
    case 'tuple':
      return ityTuple(d.elems.map((e) => substITyDb0(replacement, e, depth)));
    case 'record':
      return ityRecord(d.fields.map((f) => ({ name: f.name, ty: substITyDb0(replacement, f.ty, depth) })));
    case 'data':
      return ityData(
        d.adtId,
        d.args.map((a) => ({ variance: a.variance, ty: substITyDb0(replacement, a.ty, depth) }))
      );
    case 'union':
      return ityUnion(
        substITyDb0(replacement, d.left, depth),
        substITyDb0(replacement, d.right, depth)
      );
  }
}

function shiftITyDb(amount: number, t: ITy, cutoff: number): ITy {
  if (amount === 0) return t;
  const d = deref(t);
  switch (d.tag) {
    case 'num':
    case 'str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
    case 'skolem':
    case 'uvar':
    case 'imu_obj':
      return d;
    case 'dbvar':
      return d.idx >= cutoff ? { tag: 'dbvar', idx: d.idx + amount } : d;
    case 'arrow':
      return ityArrow(
        d.params.map((p) => shiftITyDb(amount, p, cutoff)),
        shiftITyDb(amount, d.ret, cutoff)
      );
    case 'meth':
      return ityMeth(
        shiftITyDb(amount, d.selfTy, cutoff),
        d.params.map((p) => shiftITyDb(amount, p, cutoff)),
        shiftITyDb(amount, d.ret, cutoff)
      );
    case 'forall_skolem':
      return { tag: 'forall_skolem', paramId: d.paramId, body: shiftITyDb(amount, d.body, cutoff + 1) };
    case 'forall_db':
      return { tag: 'forall_db', body: shiftITyDb(amount, d.body, cutoff + 1) };
    case 'mu_db':
      return { tag: 'mu_db', body: shiftITyDb(amount, d.body, cutoff + 1) };
    case 'tuple':
      return ityTuple(d.elems.map((e) => shiftITyDb(amount, e, cutoff)));
    case 'record':
      return ityRecord(d.fields.map((f) => ({ name: f.name, ty: shiftITyDb(amount, f.ty, cutoff) })));
    case 'data':
      return ityData(
        d.adtId,
        d.args.map((a) => ({ variance: a.variance, ty: shiftITyDb(amount, a.ty, cutoff) }))
      );
    case 'union':
      return ityUnion(shiftITyDb(amount, d.left, cutoff), shiftITyDb(amount, d.right, cutoff));
  }
}

function hasActiveUVar(t: ITy, seenMu?: Set<number>): boolean {
  const d = deref(t);
  switch (d.tag) {
    case 'uvar':
      return d.generalizedParamId === undefined;
    case 'arrow':
      return d.params.some((p) => hasActiveUVar(p, seenMu)) || hasActiveUVar(d.ret, seenMu);
    case 'meth':
      return (
        hasActiveUVar(d.selfTy, seenMu) ||
        d.params.some((p) => hasActiveUVar(p, seenMu)) ||
        hasActiveUVar(d.ret, seenMu)
      );
    case 'forall_skolem':
    case 'forall_db':
    case 'mu_db':
      return hasActiveUVar(d.body, seenMu);
    case 'imu_obj': {
      const s = seenMu ?? new Set<number>();
      if (s.has(d.paramId)) return false;
      s.add(d.paramId);
      return d.fields.some((f) => hasActiveUVar(f.ty, s));
    }
    case 'tuple':
      return d.elems.some((e) => hasActiveUVar(e, seenMu));
    case 'record':
      return d.fields.some((f) => hasActiveUVar(f.ty, seenMu));
    case 'data':
      return d.args.some((a) => hasActiveUVar(a.ty, seenMu));
    case 'union':
      return hasActiveUVar(d.left, seenMu) || hasActiveUVar(d.right, seenMu);
    default:
      return false;
  }
}

function occursInAndAdjustLevel(uvarId: number, maxLevel: number, t: ITy): boolean {
  const d = deref(t);
  switch (d.tag) {
    case 'uvar':
      if (d.generalizedParamId !== undefined) return false;
      if (d.id === uvarId) return true;
      if (d.level > maxLevel) {
        d.level = maxLevel;
      }
      return false;
    case 'arrow': {
      let hit = false;
      for (const p of d.params) {
        if (occursInAndAdjustLevel(uvarId, maxLevel, p)) hit = true;
      }
      if (occursInAndAdjustLevel(uvarId, maxLevel, d.ret)) hit = true;
      return hit;
    }
    case 'meth': {
      let hit = occursInAndAdjustLevel(uvarId, maxLevel, d.selfTy);
      for (const p of d.params) {
        if (occursInAndAdjustLevel(uvarId, maxLevel, p)) hit = true;
      }
      if (occursInAndAdjustLevel(uvarId, maxLevel, d.ret)) hit = true;
      return hit;
    }
    case 'forall_skolem':
    case 'forall_db':
    case 'mu_db':
      return occursInAndAdjustLevel(uvarId, maxLevel, d.body);
    case 'imu_obj':
      return false;
    case 'tuple': {
      let hit = false;
      for (const e of d.elems) {
        if (occursInAndAdjustLevel(uvarId, maxLevel, e)) hit = true;
      }
      return hit;
    }
    case 'record': {
      let hit = false;
      for (const f of d.fields) {
        if (occursInAndAdjustLevel(uvarId, maxLevel, f.ty)) hit = true;
      }
      return hit;
    }
    case 'data': {
      let hit = false;
      for (const a of d.args) {
        if (occursInAndAdjustLevel(uvarId, maxLevel, a.ty)) hit = true;
      }
      return hit;
    }
    case 'union': {
      const l = occursInAndAdjustLevel(uvarId, maxLevel, d.left);
      const r = occursInAndAdjustLevel(uvarId, maxLevel, d.right);
      return l || r;
    }
    default:
      return false;
  }
}

function collectActiveUVars(t: ITy, out: UVarNode[], seenIds: Set<number>, seenMu?: Set<number>): void {
  const d = deref(t);
  switch (d.tag) {
    case 'uvar':
      if (d.generalizedParamId === undefined && !seenIds.has(d.id)) {
        seenIds.add(d.id);
        out.push(d);
        for (const ub of d.upperBounds) collectActiveUVars(ub, out, seenIds, seenMu);
      }
      return;
    case 'arrow':
      for (const p of d.params) collectActiveUVars(p, out, seenIds, seenMu);
      collectActiveUVars(d.ret, out, seenIds, seenMu);
      return;
    case 'meth':
      collectActiveUVars(d.selfTy, out, seenIds, seenMu);
      for (const p of d.params) collectActiveUVars(p, out, seenIds, seenMu);
      collectActiveUVars(d.ret, out, seenIds, seenMu);
      return;
    case 'forall_skolem':
    case 'forall_db':
    case 'mu_db':
      collectActiveUVars(d.body, out, seenIds, seenMu);
      return;
    case 'imu_obj': {
      const s = seenMu ?? new Set<number>();
      if (s.has(d.paramId)) return;
      s.add(d.paramId);
      for (const f of d.fields) collectActiveUVars(f.ty, out, seenIds, s);
      return;
    }
    case 'tuple':
      for (const e of d.elems) collectActiveUVars(e, out, seenIds, seenMu);
      return;
    case 'record':
      for (const f of d.fields) collectActiveUVars(f.ty, out, seenIds, seenMu);
      return;
    case 'data':
      for (const a of d.args) collectActiveUVars(a.ty, out, seenIds, seenMu);
      return;
    case 'union':
      collectActiveUVars(d.left, out, seenIds, seenMu);
      collectActiveUVars(d.right, out, seenIds, seenMu);
      return;
    default:
      return;
  }
}

function collectUVarVariance(
  t: ITy,
  pol: 1 | -1 | 0,
  cov: Set<number>,
  contra: Set<number>,
  seenMu?: Set<number>
): void {
  const d = deref(t);
  switch (d.tag) {
    case 'uvar':
      if (d.generalizedParamId !== undefined) return;
      if (pol === 1) cov.add(d.id);
      else if (pol === -1) contra.add(d.id);
      else {
        cov.add(d.id);
        contra.add(d.id);
      }
      return;
    case 'arrow': {
      const domPol: 1 | -1 | 0 = pol === 0 ? 0 : pol === 1 ? -1 : 1;
      for (const p of d.params) collectUVarVariance(p, domPol, cov, contra, seenMu);
      collectUVarVariance(d.ret, pol, cov, contra, seenMu);
      return;
    }
    case 'meth': {
      const domPol: 1 | -1 | 0 = pol === 0 ? 0 : pol === 1 ? -1 : 1;
      collectUVarVariance(d.selfTy, domPol, cov, contra, seenMu);
      for (const p of d.params) collectUVarVariance(p, domPol, cov, contra, seenMu);
      collectUVarVariance(d.ret, pol, cov, contra, seenMu);
      return;
    }
    case 'forall_skolem':
    case 'forall_db':
      collectUVarVariance(d.body, pol, cov, contra, seenMu);
      return;
    case 'mu_db':
      collectUVarVariance(d.body, 0, cov, contra, seenMu);
      return;
    case 'imu_obj': {
      const s = seenMu ?? new Set<number>();
      if (s.has(d.paramId)) return;
      s.add(d.paramId);
      for (const f of d.fields) collectUVarVariance(f.ty, 0, cov, contra, s);
      return;
    }
    case 'tuple':
      for (const e of d.elems) collectUVarVariance(e, pol, cov, contra, seenMu);
      return;
    case 'record':
      for (const f of d.fields) collectUVarVariance(f.ty, pol, cov, contra, seenMu);
      return;
    case 'data':
      for (const a of d.args) {
        if (a.variance === 'bivar') continue;
        const childPol: 1 | -1 | 0 =
          pol === 0 || a.variance === 'inv'
            ? 0
            : a.variance === 'cov'
            ? pol
            : pol === 1
            ? -1
            : 1;
        collectUVarVariance(a.ty, childPol, cov, contra, seenMu);
      }
      return;
    case 'union':
      collectUVarVariance(d.left, pol, cov, contra, seenMu);
      collectUVarVariance(d.right, pol, cov, contra, seenMu);
      return;
    default:
      return;
  }
}

type OverloadOp = '+' | '<' | '<=' | '>' | '>=';

interface IFixSig {
  readonly tyParamIds: readonly number[];
  readonly params: readonly ITy[];
  readonly ret: ITy;
}

interface IRecordFieldExpr {
  readonly name: string;
  readonly expr: IExpr;
}

interface ICasesBranch {
  readonly varIdx: number;
  readonly body: IExpr;
}

type IExpr =
  | { readonly tag: 'ibvar'; readonly idx: number; readonly ty: ITy; readonly recSelfSig?: { tyParamIds: number[]; bodyTy: ITy }; readonly loc?: Loc }
  | { readonly tag: 'igvar'; readonly idx: number; readonly ty: ITy; readonly capturedArity: number; readonly loc?: Loc }
  | { readonly tag: 'itoplet'; readonly topLetId: number; readonly ty: ITy; readonly loc?: Loc }
  | { readonly tag: 'ilit'; readonly lit: Lit; readonly ty: Ty; readonly loc?: Loc }
  | { readonly tag: 'ilam'; readonly params: readonly ITy[]; readonly body: IExpr; readonly retTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'imeth'; readonly selfTy: ITy; readonly params: readonly ITy[]; readonly body: IExpr; readonly retTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'itylam'; readonly paramId: number; readonly body: IExpr; readonly loc?: Loc }
  | { readonly tag: 'ityapp'; readonly expr: IExpr; readonly argTy: ITy; readonly resTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'ifold'; readonly muTy: ITy; readonly expr: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iunfold'; readonly muTy: ITy; readonly unfoldedTy: ITy; readonly expr: IExpr; readonly loc?: Loc }
  | { readonly tag: 'ituple'; readonly elems: readonly IExpr[]; readonly elemTys: readonly ITy[]; readonly loc?: Loc }
  | { readonly tag: 'ituple_get'; readonly tup: IExpr; readonly tupTy: ITy; readonly idx: number; readonly elemTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'irecord'; readonly fields: readonly IRecordFieldExpr[]; readonly fieldTys: readonly IRecordField[]; readonly loc?: Loc }
  | { readonly tag: 'iget_field'; readonly expr: IExpr; readonly recTy: ITy; readonly field: string; readonly resTy: ITy; readonly eraseMeth: boolean; readonly loc?: Loc }
  | { readonly tag: 'iadt_ctor'; readonly adtId: number; readonly varIdx: number; readonly tyArgs: readonly ITy[]; readonly fieldTys: readonly ITy[]; readonly resTy: ITy; readonly allocId?: number; readonly args: readonly IExpr[]; readonly loc?: Loc }
  | { readonly tag: 'icases'; readonly adtId: number; readonly tyArgs: readonly ITy[]; readonly scrutExpectedTy: ITy; readonly retTy: ITy; readonly scrut: IExpr; readonly branches: readonly ICasesBranch[]; readonly elseBranch?: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iis_adt'; readonly adtId: number; readonly expr: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iis_variant'; readonly adtId: number; readonly varIdx: number; readonly expr: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iletrec'; readonly sigs: readonly IFixSig[]; readonly bodies: readonly IExpr[]; readonly body: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iapp'; readonly fn: IExpr; readonly fnParamTys: readonly ITy[]; readonly fnRetTy: ITy; readonly args: readonly IExpr[]; readonly loc?: Loc }
  | { readonly tag: 'iprim'; readonly prim: PrimName; readonly paramTys: readonly Ty[]; readonly retTy: Ty; readonly args: readonly IExpr[]; readonly loc?: Loc }
  | { readonly tag: 'ilet'; readonly ty: ITy; readonly val: IExpr; readonly body: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iif'; readonly cond: IExpr; readonly thenBranch: IExpr; readonly elseBranch: IExpr; readonly joinTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'iseq'; readonly first: IExpr; readonly second: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iraise'; readonly expr: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iascribe'; readonly expr: IExpr; readonly targetTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'ioverload'; readonly op: OverloadOp; readonly operandTy: ITy; readonly left: IExpr; readonly right: IExpr; readonly loc: Loc }
  | { readonly tag: 'iconst'; readonly expr: Expr; readonly ty: Ty };

function isPolySafeIExpr(ie: IExpr): boolean {
  switch (ie.tag) {
    case 'ilit':
    case 'ilam':
    case 'imeth':
      return true;
    case 'itylam':
      return isPolySafeIExpr(ie.body);
    case 'ifold':
      return isPolySafeIExpr(ie.expr);
    case 'iascribe':
      return isPolySafeIExpr(ie.expr);
    case 'iadt_ctor':
      return ie.args.length === 0;
    case 'iconst':
      return (
        ie.expr.tag === 'lit' ||
        ie.expr.tag === 'lam' ||
        ie.expr.tag === 'rec-lam' ||
        ie.expr.tag === 'meth-val' ||
        ie.expr.tag === 'ty-lam'
      );
    default:
      return false;
  }
}

interface PolyScheme {
  readonly paramIds: readonly number[];
  readonly bodyTy: ITy;
}

interface LocalEntry {
  readonly name: string | null;
  readonly scheme: PolyScheme;
  readonly recSelfSig?: { tyParamIds: number[]; bodyTy: ITy };
  shadowedInFrame: boolean;
}

type GlobalValRef =
  | { readonly kind: 'def'; readonly defIdx: number; readonly scheme: PolyScheme }
  | { readonly kind: 'toplet'; readonly topLetId: number; readonly ty: ITy };

interface AdtMethodInfo {
  readonly name: string;
  readonly defIdx: number;
  readonly adtParamIds: readonly number[];
  readonly methodParamIds: readonly number[];
  readonly paramTys: readonly ITy[];
  readonly retTy: ITy;
}

interface AdtMeta {
  readonly adtId: number;
  readonly name: string;
  readonly paramIds: readonly number[];
  variances: Variance[];
  variants: VariantDecl[];
  variantFieldITys: IRecordField[][];
  readonly methods: Map<string, AdtMethodInfo>;
  isAdtDefIdx: number;
  variantCtorDefIdxs: number[];
  variantPredDefIdxs: number[];
}

type TypeBinding =
  | { readonly kind: 'alias'; readonly paramIds: readonly number[]; readonly body: ITy }
  | { readonly kind: 'adt'; readonly adtId: number };

interface ModuleExports {
  readonly values: Map<string, GlobalValRef>;
  readonly types: Map<string, TypeBinding>;
  readonly adts: Map<string, number>;
}

interface ScopeEnv {
  readonly values: Map<string, GlobalValRef>;
  readonly types: Map<string, TypeBinding>;
  readonly typeParams: ReadonlyMap<string, ITy>;
  readonly modules: Map<string, ModuleExports>;
}

interface PendingDef {
  readonly name: string;
  tyParamIds: readonly number[];
  kind:
    | { readonly tag: 'fun'; readonly paramTys: readonly ITy[]; readonly retTy: ITy; body?: IExpr }
    | { readonly tag: 'exact-ir'; readonly ty: Ty; readonly body: Expr };
  scheme: PolyScheme;
  readonly loc: Loc;
}

interface TopLetEntry {
  readonly id: number;
  readonly name: string;
  readonly ty: ITy;
  readonly val: IExpr;
  readonly loc: Loc;
}

export interface InferOptions {
  readonly uri?: string;
  readonly noPrelude?: boolean;
}

function unwrapParens(e: A.Expr): A.Expr {
  let cur = e;
  while (A.isSParen(cur) || A.isSHintExp(cur)) {
    cur = A.isSParen(cur) ? cur.expr : cur.exp;
  }
  return cur;
}

function checkNoMixedBinops(parentLoc: Loc, opL: Loc, op: string, child: A.Expr): void {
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

const OP_METHOD_NAMES: Readonly<Record<string, string>> = {
  'op+': '_plus',
  'op-': '_minus',
  'op*': '_times',
  'op/': '_divide',
  'op<': '_lessthan',
  'op<=': '_lessequal',
  'op>': '_greaterthan',
  'op>=': '_greaterequal',
};

function bindNamesInPat(b: A.Bind, out: Set<string>): void {
  if (A.isSBind(b)) {
    if (!A.isSUnderscore(b.id)) out.add(b.id.toname());
  } else if (A.isSTupleBind(b)) {
    if (b.asName) bindNamesInPat(b.asName, out);
    for (const f of b.fields) bindNamesInPat(f, out);
  }
}

function analyzeSelfUsageInExpr(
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
      if (A.isSLet(st)) {
        analyzeSelfUsageInExpr(selfName, methodNames, st.value, nextSh, res);
        bindNamesInPat(st.name, nextSh);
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
  if (A.isSCheckExpr(expr)) {
    analyzeSelfUsageInExpr(selfName, methodNames, expr.expr, shadowed, res);
    return;
  }
}

function collectFreeTargetRefsInAnn(
  ann: A.Ann,
  targets: ReadonlySet<string>,
  shadowed: ReadonlySet<string>,
  out: Set<string>
): void {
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

function collectFreeTargetRefsInBind(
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

function collectFreeTargetRefsInExpr(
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
      if (A.isSLet(st)) {
        collectFreeTargetRefsInBind(st.name, targets, curSh, out);
        collectFreeTargetRefsInExpr(st.value, targets, curSh, out);
        bindNamesInPat(st.name, curSh);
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
  if (A.isSCheckExpr(expr)) {
    collectFreeTargetRefsInAnn(expr.ann, targets, shadowed, out);
    collectFreeTargetRefsInExpr(expr.expr, targets, shadowed, out);
    return;
  }
}

function stratifyFunGroupSCCs(funs: readonly A.SFun[]): A.SFun[][] {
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

export function inferProgram(program: A.Program, opts?: InferOptions): CoreProgram {
  let contextName: string | undefined = undefined;
  if (program._use !== undefined) {
    const u = program._use;
    const kind = u.n.toname();
    if ((kind === 'context' || kind === 'language') && A.isSConstImport(u.mod)) {
      const modName = u.mod.mod;
      if (kind === 'language' && modName === 'static-pyret') {
        contextName = 'static-pyret';
      } else if (
        kind === 'context' &&
        (modName === 'static-pyret' || modName === 'essentials2020' || modName === 'starter2024')
      ) {
        contextName = modName;
      } else {
        throw new StaticTypeError(`Unsupported use ${kind} '${modName}' in Static Pyret`, u.l);
      }
    } else {
      throw new StaticTypeError('Unsupported use header in Static Pyret', u.l);
    }
  }

  const allUVars: UVarNode[] = [];
  let nextSkolemId = 1;
  const overloadNodes: Extract<IExpr, { tag: 'ioverload' }>[] = [];
  const adts: AdtMeta[] = [];
  const pendingDefs: PendingDef[] = [];
  const topLets: TopLetEntry[] = [];
  const compiledTroveModules = new Map<string, ModuleExports>();
  const compilingTroveSet = new Set<string>();

  function freshSkolemId(): number {
    return nextSkolemId++;
  }

  function freshUVar(level: number): UVarNode {
    const uv: UVarNode = { tag: 'uvar', id: allUVars.length, level, upperBounds: [] };
    allUVars.push(uv);
    return uv;
  }

  function instantiateScheme(
    scheme: PolyScheme,
    level: number,
    explicitArgs?: readonly ITy[],
    loc?: Loc
  ): { ty: ITy; tyArgs: ITy[] } {
    if (scheme.paramIds.length === 0) {
      if (explicitArgs && explicitArgs.length > 0) {
        throw new StaticTypeError(
          `Expected 0 type arguments, got ${explicitArgs.length}`,
          loc ?? dummyLoc
        );
      }
      return { ty: scheme.bodyTy, tyArgs: [] };
    }
    if (explicitArgs && explicitArgs.length !== scheme.paramIds.length) {
      throw new StaticTypeError(
        `Expected ${scheme.paramIds.length} type argument(s), got ${explicitArgs.length}`,
        loc ?? dummyLoc
      );
    }
    const tyArgs = explicitArgs ? [...explicitArgs] : scheme.paramIds.map(() => freshUVar(level));
    const map = new Map<number, ITy>();
    for (let i = 0; i < scheme.paramIds.length; i++) {
      map.set(scheme.paramIds[i], tyArgs[i]);
    }
    return { ty: substSkolemsITy(map, scheme.bodyTy), tyArgs };
  }

  function applyITyApps(base: IExpr, tyArgs: readonly ITy[], bodyTy: ITy, loc?: Loc): IExpr {
    let cur = base;
    for (let i = 0; i < tyArgs.length; i++) {
      const remTy = i === tyArgs.length - 1 ? bodyTy : ityTop;
      cur = { tag: 'ityapp', expr: cur, argTy: tyArgs[i], resTy: remTy, loc };
    }
    return cur;
  }

  function zonkTy(t: ITy, stack: readonly number[]): Ty {
    const d = deref(t);
    switch (d.tag) {
      case 'num': return tyNum;
      case 'str': return tyStr;
      case 'bool': return tyBool;
      case 'nothing': return tyNothing;
      case 'top': return tyTop;
      case 'bot': return tyBot;
      case 'dbvar':
        return tyVar(d.idx);
      case 'skolem': {
        const idx = stack.indexOf(d.id);
        return idx >= 0 ? tyVar(idx) : tyTop;
      }
      case 'uvar': {
        if (d.generalizedParamId !== undefined) {
          const idx = stack.indexOf(d.generalizedParamId);
          if (idx >= 0) return tyVar(idx);
        }
        return tyTop;
      }
      case 'arrow':
        return tyArrow(
          d.params.map((p) => zonkTy(p, stack)),
          zonkTy(d.ret, stack)
        );
      case 'meth':
        return tyMeth(
          zonkTy(d.selfTy, stack),
          d.params.map((p) => zonkTy(p, stack)),
          zonkTy(d.ret, stack)
        );
      case 'forall_skolem':
        return tyForall(zonkTy(d.body, [d.paramId, ...stack]));
      case 'forall_db': {
        const dummy = -1;
        return tyForall(zonkTy(d.body, [dummy, ...stack]));
      }
      case 'mu_db': {
        const dummy = -1;
        return tyMu(zonkTy(d.body, [dummy, ...stack]));
      }
      case 'imu_obj': {
        const idx = stack.indexOf(d.paramId);
        if (idx >= 0) {
          return tyVar(idx);
        }
        const innerStack = [d.paramId, ...stack];
        const fields: RecordFieldTy[] = d.fields.map((f) => ({
          name: f.name,
          ty: zonkTy(f.ty, innerStack),
        }));
        return tyMu(tyRecord(fields));
      }
      case 'tuple':
        return tyTuple(d.elems.map((e) => zonkTy(e, stack)));
      case 'record':
        return tyRecord(d.fields.map((f) => ({ name: f.name, ty: zonkTy(f.ty, stack) })));
      case 'data':
        return tyData(
          d.adtId,
          d.args.map((a) => ({ variance: a.variance, ty: zonkTy(a.ty, stack) }))
        );
      case 'union':
        return tyUnion(zonkTy(d.left, stack), zonkTy(d.right, stack));
    }
  }

  function toConcreteIfGround(t: ITy): Ty | undefined {
    if (hasActiveUVar(t)) return undefined;
    return zonkTy(t, []);
  }

  function unify(a: ITy, b: ITy, loc: Loc): void {
    const da = deref(a);
    const db = deref(b);
    if (da === db) return;
    if (da.tag === 'uvar' && da.generalizedParamId === undefined) {
      if (db.tag === 'uvar' && db.generalizedParamId === undefined) {
        if (da.level < db.level) db.level = da.level;
        else da.level = db.level;
      } else if (occursInAndAdjustLevel(da.id, da.level, db)) {
        throw new StaticTypeError('Cannot construct infinite recursive type during inference', loc);
      }
      const ubs = da.upperBounds.slice();
      da.link = db;
      for (const ub of ubs) {
        constrainSub(db, ub, loc);
      }
      return;
    }
    if (db.tag === 'uvar' && db.generalizedParamId === undefined) {
      if (occursInAndAdjustLevel(db.id, db.level, da)) {
        throw new StaticTypeError('Cannot construct infinite recursive type during inference', loc);
      }
      const ubs = db.upperBounds.slice();
      db.link = da;
      for (const ub of ubs) {
        constrainSub(da, ub, loc);
      }
      return;
    }
    if (da.tag === 'skolem' && db.tag === 'skolem' && da.id === db.id) return;
    if (da.tag === 'uvar' && db.tag === 'uvar' && da.generalizedParamId !== undefined && da.generalizedParamId === db.generalizedParamId) return;
    if (da.tag === 'dbvar' && db.tag === 'dbvar' && da.idx === db.idx) return;
    if (da.tag === 'imu_obj' && db.tag === 'imu_obj' && da.paramId === db.paramId) return;
    if (da.tag === 'arrow' && db.tag === 'arrow') {
      if (da.params.length !== db.params.length) {
        throw new StaticTypeError(`Function arity mismatch: ${da.params.length} vs ${db.params.length}`, loc);
      }
      for (let i = 0; i < da.params.length; i++) {
        unify(da.params[i], db.params[i], loc);
      }
      unify(da.ret, db.ret, loc);
      return;
    }
    if (da.tag === 'meth' && db.tag === 'meth') {
      if (da.params.length !== db.params.length) {
        throw new StaticTypeError(`Method arity mismatch: ${da.params.length} vs ${db.params.length}`, loc);
      }
      unify(da.selfTy, db.selfTy, loc);
      for (let i = 0; i < da.params.length; i++) {
        unify(da.params[i], db.params[i], loc);
      }
      unify(da.ret, db.ret, loc);
      return;
    }
    if (da.tag === 'tuple' && db.tag === 'tuple') {
      if (da.elems.length !== db.elems.length) {
        throw new StaticTypeError(`Tuple length mismatch: ${da.elems.length} vs ${db.elems.length}`, loc);
      }
      for (let i = 0; i < da.elems.length; i++) {
        unify(da.elems[i], db.elems[i], loc);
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
        unify(fa.ty, fb.ty, loc);
      }
      return;
    }
    if (da.tag === 'data' && db.tag === 'data' && da.adtId === db.adtId && da.args.length === db.args.length) {
      for (let i = 0; i < da.args.length; i++) {
        unify(da.args[i].ty, db.args[i].ty, loc);
      }
      return;
    }
    if (da.tag === 'union' && db.tag === 'union') {
      unify(da.left, db.left, loc);
      unify(da.right, db.right, loc);
      return;
    }
    if (
      (da.tag === 'num' || da.tag === 'str' || da.tag === 'bool' || da.tag === 'nothing' || da.tag === 'top' || da.tag === 'bot') &&
      da.tag === db.tag
    ) {
      return;
    }
    const ca = toConcreteIfGround(da);
    const cb = toConcreteIfGround(db);
    if (ca && cb) {
      throw new StaticTypeError(`Type mismatch: cannot unify ${formatTy(ca, adts)} with ${formatTy(cb, adts)}`, loc);
    }
    throw new StaticTypeError(`Type mismatch: cannot unify ${da.tag} with ${db.tag}`, loc);
  }

  function constrainSub(s: ITy, t: ITy, loc: Loc): void {
    const ds = deref(s);
    const dt = deref(t);
    if (ds === dt) return;
    if (dt.tag === 'top') return;
    if (ds.tag === 'bot') return;
    if (ds.tag === 'skolem' && dt.tag === 'skolem' && ds.id === dt.id) return;
    if (ds.tag === 'imu_obj' && dt.tag === 'imu_obj' && ds.paramId === dt.paramId) return;
    if (ds.tag === 'arrow' && dt.tag === 'arrow') {
      if (ds.params.length !== dt.params.length) {
        throw new StaticTypeError(
          `Function arity mismatch: expected ${dt.params.length} arguments, got ${ds.params.length}`,
          loc
        );
      }
      for (let i = 0; i < ds.params.length; i++) {
        constrainSub(dt.params[i], ds.params[i], loc);
      }
      constrainSub(ds.ret, dt.ret, loc);
      return;
    }
    if (ds.tag === 'meth' && dt.tag === 'meth') {
      if (ds.params.length !== dt.params.length) {
        throw new StaticTypeError(
          `Method arity mismatch: expected ${dt.params.length} arguments, got ${ds.params.length}`,
          loc
        );
      }
      constrainSub(dt.selfTy, ds.selfTy, loc);
      for (let i = 0; i < ds.params.length; i++) {
        constrainSub(dt.params[i], ds.params[i], loc);
      }
      constrainSub(ds.ret, dt.ret, loc);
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
        constrainSub(ds.elems[i], dt.elems[i], loc);
      }
      return;
    }
    if (ds.tag === 'data' && dt.tag === 'data' && ds.adtId === dt.adtId && ds.args.length === dt.args.length) {
      for (let i = 0; i < ds.args.length; i++) {
        const v = ds.args[i].variance;
        if (v === 'bivar') continue;
        if (v === 'cov') constrainSub(ds.args[i].ty, dt.args[i].ty, loc);
        else if (v === 'contra') constrainSub(dt.args[i].ty, ds.args[i].ty, loc);
        else unify(ds.args[i].ty, dt.args[i].ty, loc);
      }
      return;
    }
    if (ds.tag === 'imu_obj' && dt.tag === 'record') {
      constrainSub(ityRecord(ds.fields), dt, loc);
      return;
    }
    if (ds.tag === 'mu_db' && dt.tag === 'record') {
      constrainSub(substITyDb0(ds, ds.body, 0), dt, loc);
      return;
    }
    if (ds.tag === 'record' && dt.tag === 'imu_obj') {
      constrainSub(ds, ityRecord(dt.fields), loc);
      return;
    }
    if (ds.tag === 'record' && dt.tag === 'mu_db') {
      constrainSub(ds, substITyDb0(dt, dt.body, 0), loc);
      return;
    }
    if (ds.tag === 'record' && dt.tag === 'record') {
      for (const tf of dt.fields) {
        const sf = ds.fields.find((x) => x.name === tf.name);
        if (!sf) {
          throw new StaticTypeError(`Record is missing required field '${tf.name}'`, loc);
        }
        const dsf = deref(sf.ty);
        const dtf = deref(tf.ty);
        if (dsf.tag === 'meth' && dtf.tag !== 'meth') {
          constrainSub(ityArrow(dsf.params, dsf.ret), dtf, loc);
        } else {
          constrainSub(dsf, dtf, loc);
        }
      }
      return;
    }
    if (ds.tag === 'union' && !hasActiveUVar(dt)) {
      constrainSub(ds.left, dt, loc);
      constrainSub(ds.right, dt, loc);
      return;
    }
    if (ds.tag === 'uvar' && ds.generalizedParamId === undefined && dt.tag === 'union') {
      ds.upperBounds.push(dt);
      return;
    }
    if (
      (ds.tag === 'uvar' && ds.generalizedParamId === undefined) ||
      (dt.tag === 'uvar' && dt.generalizedParamId === undefined) ||
      hasActiveUVar(ds) ||
      hasActiveUVar(dt)
    ) {
      unify(ds, dt, loc);
      return;
    }
    const allSkolems: number[] = [];
    for (let i = 1; i < nextSkolemId; i++) allSkolems.push(i);
    const cs = zonkTy(ds, allSkolems);
    const ct = zonkTy(dt, allSkolems);
    if (!isSubtype(cs, ct)) {
      throw new StaticTypeError(`Type mismatch: ${formatTy(cs, adts)} is not a subtype of ${formatTy(ct, adts)}`, loc);
    }
  }

  function joinInferTypes(a: ITy, b: ITy, loc: Loc): ITy {
    const da = deref(a);
    const db = deref(b);
    if (da === db) return da;
    if (da.tag === 'bot') return db;
    if (db.tag === 'bot') return da;
    if (da.tag === 'top' || db.tag === 'top') return ityTop;
    if (da.tag === 'skolem' && db.tag === 'skolem' && da.id === db.id) return da;
    if (da.tag === 'imu_obj' && db.tag === 'imu_obj' && da.paramId === db.paramId) return da;
    if (da.tag === 'data' && db.tag === 'data' && da.adtId === db.adtId && da.args.length === db.args.length) {
      if (hasActiveUVar(da) || hasActiveUVar(db)) {
        const joinedArgs: IDataArg[] = [];
        for (let i = 0; i < da.args.length; i++) {
          const v = da.args[i].variance;
          if (v === 'cov') {
            joinedArgs.push({ variance: v, ty: joinInferTypes(da.args[i].ty, db.args[i].ty, loc) });
          } else {
            unify(da.args[i].ty, db.args[i].ty, loc);
            joinedArgs.push({ variance: v, ty: deref(da.args[i].ty) });
          }
        }
        return ityData(da.adtId, joinedArgs);
      }
    }
    if (hasActiveUVar(da) || hasActiveUVar(db)) {
      unify(da, db, loc);
      return deref(da);
    }
    const allSkolems: number[] = [];
    for (let i = 1; i < nextSkolemId; i++) allSkolems.push(i);
    const ca = zonkTy(da, allSkolems);
    const cb = zonkTy(db, allSkolems);
    if (isSubtype(ca, cb)) return db;
    if (isSubtype(cb, ca)) return da;
    return ityUnion(da, db);
  }

  function makeAdtITy(adtId: number, argTys: readonly ITy[]): ITy {
    const meta = adts[adtId];
    return ityData(
      adtId,
      argTys.map((t, i) => ({ variance: meta.variances[i] ?? 'inv', ty: t }))
    );
  }

  function resolveTypeTarget(
    ann: A.Ann,
    scope: ScopeEnv
  ): TypeBinding | 'Union' | undefined {
    if (A.isAName(ann)) {
      const nm = ann.id.toname();
      if (scope.typeParams.has(nm)) return undefined;
      const tb = scope.types.get(nm);
      if (tb !== undefined) return tb;
      if (nm === 'Union') return 'Union';
      return undefined;
    }
    if (A.isADot(ann)) {
      const mod = scope.modules.get(ann.obj.toname());
      if (!mod) {
        throw new StaticTypeError(`Unknown module '${ann.obj.toname()}' in type '${ann.obj.toname()}.${ann.field}'`, ann.l);
      }
      const tb = mod.types.get(ann.field);
      if (!tb) {
        throw new StaticTypeError(`Module '${ann.obj.toname()}' does not provide type '${ann.field}'`, ann.l);
      }
      return tb;
    }
    return undefined;
  }

  function resolveAnn(
    ann: A.Ann,
    scope: ScopeEnv,
    level: number,
    ctxForPred: readonly LocalEntry[],
    allowBlank: boolean,
    allowBareAdtWildcards: boolean
  ): ITy {
    if (A.isABlank(ann)) {
      if (!allowBlank) {
        throw new StaticTypeError('Unexpected blank annotation in concrete type position', dummyLoc);
      }
      return freshUVar(level);
    }
    if (A.isAAny(ann)) {
      return ityTop;
    }
    if (A.isATypeVar(ann)) {
      const nm = ann.id.toname();
      const sk = scope.typeParams.get(nm);
      if (sk !== undefined) return sk;
      throw new StaticTypeError(`Unbound type variable '${nm}'`, ann.l);
    }
    if (A.isAName(ann)) {
      const nm = ann.id.toname();
      const sk = scope.typeParams.get(nm);
      if (sk !== undefined) return sk;
      const tb = scope.types.get(nm);
      if (tb !== undefined) {
        if (tb.kind === 'alias') {
          if (tb.paramIds.length > 0) {
            if (allowBareAdtWildcards) {
              const map = new Map<number, ITy>();
              for (const pid of tb.paramIds) map.set(pid, freshUVar(level));
              return substSkolemsITy(map, tb.body);
            }
            throw new StaticTypeError(`Type '${nm}' expects ${tb.paramIds.length} type argument(s)`, ann.l);
          }
          return tb.body;
        }
        const meta = adts[tb.adtId];
        if (meta.paramIds.length > 0) {
          if (allowBareAdtWildcards) {
            return makeAdtITy(
              tb.adtId,
              meta.paramIds.map(() => freshUVar(level))
            );
          }
          throw new StaticTypeError(`Type '${nm}' expects ${meta.paramIds.length} type argument(s)`, ann.l);
        }
        return makeAdtITy(tb.adtId, []);
      }
      const builtinTy = BUILTIN_TYPE_NAMES.get(nm);
      if (builtinTy !== undefined) return tyToITy(builtinTy);
      throw new StaticTypeError(`Unknown type '${nm}'`, ann.l);
    }
    if (A.isADot(ann)) {
      const tb = resolveTypeTarget(ann, scope);
      if (!tb || tb === 'Union') {
        throw new StaticTypeError(`Unknown qualified type '${ann.obj.toname()}.${ann.field}'`, ann.l);
      }
      if (tb.kind === 'alias') {
        if (tb.paramIds.length > 0) {
          if (allowBareAdtWildcards) {
            const map = new Map<number, ITy>();
            for (const pid of tb.paramIds) map.set(pid, freshUVar(level));
            return substSkolemsITy(map, tb.body);
          }
          throw new StaticTypeError(
            `Type '${ann.obj.toname()}.${ann.field}' expects ${tb.paramIds.length} type argument(s)`,
            ann.l
          );
        }
        return tb.body;
      }
      const meta = adts[tb.adtId];
      if (meta.paramIds.length > 0) {
        if (allowBareAdtWildcards) {
          return makeAdtITy(
            tb.adtId,
            meta.paramIds.map(() => freshUVar(level))
          );
        }
        throw new StaticTypeError(
          `Type '${ann.obj.toname()}.${ann.field}' expects ${meta.paramIds.length} type argument(s)`,
          ann.l
        );
      }
      return makeAdtITy(tb.adtId, []);
    }
    if (A.isAApp(ann)) {
      const target = resolveTypeTarget(ann.ann, scope);
      if (target === 'Union') {
        if (ann.args.length < 2) {
          throw new StaticTypeError('Union<...> requires at least 2 type arguments', ann.l);
        }
        const resolved = ann.args.map((a) =>
          resolveAnn(a, scope, level, ctxForPred, false, allowBareAdtWildcards)
        );
        let acc = resolved[0];
        for (let i = 1; i < resolved.length; i++) {
          acc = ityUnion(acc, resolved[i]);
        }
        return acc;
      }
      if (target !== undefined) {
        if (target.kind === 'alias') {
          if (ann.args.length !== target.paramIds.length) {
            throw new StaticTypeError(
              `Type alias expects ${target.paramIds.length} type argument(s), got ${ann.args.length}`,
              ann.l
            );
          }
          const resolvedArgs = ann.args.map((a) =>
            resolveAnn(a, scope, level, ctxForPred, false, allowBareAdtWildcards)
          );
          const map = new Map<number, ITy>();
          for (let i = 0; i < target.paramIds.length; i++) {
            map.set(target.paramIds[i], resolvedArgs[i]);
          }
          return substSkolemsITy(map, target.body);
        }
        const meta = adts[target.adtId];
        if (ann.args.length !== meta.paramIds.length) {
          throw new StaticTypeError(
            `Type '${meta.name}' expects ${meta.paramIds.length} type argument(s), got ${ann.args.length}`,
            ann.l
          );
        }
        const resolvedArgs = ann.args.map((a) =>
          resolveAnn(a, scope, level, ctxForPred, false, allowBareAdtWildcards)
        );
        return makeAdtITy(target.adtId, resolvedArgs);
      }
      throw new StaticTypeError('Unknown parametric type constructor', ann.l);
    }
    if (A.isAArrow(ann)) {
      return ityArrow(
        ann.args.map((a) => resolveAnn(a, scope, level, ctxForPred, false, allowBareAdtWildcards)),
        resolveAnn(ann.ret, scope, level, ctxForPred, false, allowBareAdtWildcards)
      );
    }
    if (A.isAArrowArgnames(ann)) {
      return ityArrow(
        ann.args.map((f) => resolveAnn(f.ann, scope, level, ctxForPred, false, allowBareAdtWildcards)),
        resolveAnn(ann.ret, scope, level, ctxForPred, false, allowBareAdtWildcards)
      );
    }
    if (A.isAMethod(ann)) {
      if (ann.args.length < 1) {
        throw new StaticTypeError('Method type annotation must include a self type', ann.l);
      }
      const resolved = ann.args.map((a) =>
        resolveAnn(a, scope, level, ctxForPred, false, allowBareAdtWildcards)
      );
      const ret = resolveAnn(ann.ret, scope, level, ctxForPred, false, allowBareAdtWildcards);
      return ityMeth(resolved[0], resolved.slice(1), ret);
    }
    if (A.isATuple(ann)) {
      return ityTuple(
        ann.fields.map((f) => resolveAnn(f, scope, level, ctxForPred, false, allowBareAdtWildcards))
      );
    }
    if (A.isARecord(ann)) {
      const seen = new Set<string>();
      const fields: IRecordField[] = [];
      for (const f of ann.fields) {
        if (seen.has(f.name)) {
          throw new StaticTypeError(`Duplicate field '${f.name}' in record type annotation`, f.l);
        }
        seen.add(f.name);
        fields.push({
          name: f.name,
          ty: resolveAnn(f.ann, scope, level, ctxForPred, false, allowBareAdtWildcards),
        });
      }
      return ityRecord(fields);
    }
    if (A.isAPred(ann)) {
      const base = resolveAnn(ann.ann, scope, level, ctxForPred, allowBlank, allowBareAdtWildcards);
      const { ty: predTy } = inferExpr(ann.exp, ctxForPred, scope, level, ityArrow([base], ityBool));
      constrainSub(predTy, ityArrow([base], ityBool), ann.l);
      return base;
    }
    if (A.isAChecked(ann)) {
      return resolveAnn(ann.residual, scope, level, ctxForPred, allowBlank, allowBareAdtWildcards);
    }
    throw new StaticTypeError(`Unsupported type annotation '${(ann as any).$name}'`, A.annLoc(ann));
  }

  function withTypeParams(params: readonly A.Name[], scope: ScopeEnv): { nextScope: ScopeEnv; paramIds: number[] } {
    if (params.length === 0) return { nextScope: scope, paramIds: [] };
    const nextMap = new Map(scope.typeParams);
    const seen = new Set<string>();
    const paramIds: number[] = [];
    for (const p of params) {
      const nm = p.toname();
      if (seen.has(nm)) {
        throw new StaticTypeError(`Duplicate type parameter '${nm}'`, (p as any).l ?? dummyLoc);
      }
      seen.add(nm);
      const id = freshSkolemId();
      paramIds.push(id);
      nextMap.set(nm, { tag: 'skolem', id, name: nm });
    }
    return {
      nextScope: {
        values: scope.values,
        types: scope.types,
        typeParams: nextMap,
        modules: scope.modules,
      },
      paramIds,
    };
  }

  function resolvePatternType(
    b: A.Bind,
    scope: ScopeEnv,
    level: number,
    ctx: readonly LocalEntry[],
    expected?: ITy
  ): ITy {
    if (A.isSBind(b)) {
      if (A.isABlank(b.ann) && expected !== undefined) {
        return expected;
      }
      const annTy = resolveAnn(b.ann, scope, level, ctx, true, true);
      if (expected !== undefined) {
        constrainSub(expected, annTy, b.l);
      }
      return annTy;
    }
    const expElems =
      expected !== undefined && deref(expected).tag === 'tuple' && (deref(expected) as Extract<ITy, { tag: 'tuple' }>).elems.length === b.fields.length
        ? (deref(expected) as Extract<ITy, { tag: 'tuple' }>).elems
        : undefined;
    const elemTys = b.fields.map((fb, idx) =>
      resolvePatternType(fb, scope, level, ctx, expElems ? expElems[idx] : undefined)
    );
    const tupTy = ityTuple(elemTys);
    if (b.asName !== undefined) {
      if (!A.isSBind(b.asName)) {
        throw new StaticTypeError('Invalid as-binding in tuple pattern', b.asName.l);
      }
      if (!A.isABlank(b.asName.ann)) {
        const asAnnTy = resolveAnn(b.asName.ann, scope, level, ctx, false, true);
        constrainSub(tupTy, asAnnTy, b.asName.l);
      }
    }
    if (expected !== undefined) {
      constrainSub(expected, tupTy, b.l);
    }
    return tupTy;
  }

  interface DestructOp {
    readonly slotName: string | null;
    readonly slotScheme: PolyScheme;
    readonly slotTy: ITy;
    readonly buildVal: (curCtx: readonly LocalEntry[]) => IExpr;
    readonly loc: Loc;
  }

  function planDestructuringFromSlot(
    b: A.Bind,
    sourceOffsetFromCtxStart: (addedCount: number) => number,
    sourceTy: ITy,
    ops: DestructOp[],
    frameNames: Map<string, boolean>
  ): void {
    if (A.isSBind(b)) {
      const nm = A.isSUnderscore(b.id) ? null : b.id.toname();
      if (nm !== null) {
        if (frameNames.has(nm) && !b.shadows) {
          throw new StaticTypeError(`Duplicate binding '${nm}' without shadow`, b.l);
        }
        frameNames.set(nm, true);
      }
      return;
    }
    if (b.asName !== undefined && A.isSBind(b.asName)) {
      const asNm = A.isSUnderscore(b.asName.id) ? null : b.asName.id.toname();
      if (asNm !== null) {
        if (frameNames.has(asNm) && !b.asName.shadows) {
          throw new StaticTypeError(`Duplicate binding '${asNm}' without shadow`, b.asName.l);
        }
        frameNames.set(asNm, true);
        const curAdded = ops.length;
        ops.push({
          slotName: asNm,
          slotScheme: { paramIds: [], bodyTy: sourceTy },
          slotTy: sourceTy,
          buildVal: () => ({
            tag: 'ibvar',
            idx: sourceOffsetFromCtxStart(curAdded),
            ty: sourceTy,
            loc: b.asName!.l,
          }),
          loc: b.asName.l,
        });
      }
    }
    const dTup = deref(sourceTy);
    const elemTys =
      dTup.tag === 'tuple' && dTup.elems.length === b.fields.length
        ? dTup.elems
        : b.fields.map(() => ityTop);
    for (let i = 0; i < b.fields.length; i++) {
      const fb = b.fields[i];
      const elemTy = elemTys[i];
      if (A.isSBind(fb)) {
        const nm = A.isSUnderscore(fb.id) ? null : fb.id.toname();
        if (nm !== null) {
          if (frameNames.has(nm) && !fb.shadows) {
            throw new StaticTypeError(`Duplicate binding '${nm}' without shadow`, fb.l);
          }
          frameNames.set(nm, true);
          const curAdded = ops.length;
          ops.push({
            slotName: nm,
            slotScheme: { paramIds: [], bodyTy: elemTy },
            slotTy: elemTy,
            buildVal: () => ({
              tag: 'ituple_get',
              tup: { tag: 'ibvar', idx: sourceOffsetFromCtxStart(curAdded), ty: sourceTy, loc: fb.l },
              tupTy: sourceTy,
              idx: i,
              elemTy,
              loc: fb.l,
            }),
            loc: fb.l,
          });
        }
      } else {
        const curAdded = ops.length;
        const nestedBaseAdded = curAdded + 1;
        ops.push({
          slotName: null,
          slotScheme: { paramIds: [], bodyTy: elemTy },
          slotTy: elemTy,
          buildVal: () => ({
            tag: 'ituple_get',
            tup: { tag: 'ibvar', idx: sourceOffsetFromCtxStart(curAdded), ty: sourceTy, loc: fb.l },
            tupTy: sourceTy,
            idx: i,
            elemTy,
            loc: fb.l,
          }),
          loc: fb.l,
        });
        planDestructuringFromSlot(
          fb,
          (laterAdded) => laterAdded - nestedBaseAdded,
          elemTy,
          ops,
          frameNames
        );
      }
    }
  }

  function applyDestructOps(
    baseCtx: readonly LocalEntry[],
    ops: readonly DestructOp[],
    inferInner: (innerCtx: readonly LocalEntry[]) => { iexpr: IExpr; ty: ITy }
  ): { iexpr: IExpr; ty: ITy } {
    if (ops.length === 0) return inferInner(baseCtx);
    let curCtx = baseCtx.map((e) => ({ ...e }));
    const valIrs: IExpr[] = [];
    for (const op of ops) {
      const vIr = op.buildVal(curCtx);
      valIrs.push(vIr);
      curCtx = [{ name: op.slotName, scheme: op.slotScheme, shadowedInFrame: false }, ...curCtx];
    }
    const { iexpr: bodyIr, ty: bodyTy } = inferInner(curCtx);
    let acc = bodyIr;
    for (let i = ops.length - 1; i >= 0; i--) {
      acc = { tag: 'ilet', ty: ops[i].slotTy, val: valIrs[i], body: acc, loc: ops[i].loc };
    }
    return { iexpr: acc, ty: bodyTy };
  }

  function buildCallableParams(
    args: readonly A.Bind[],
    scope: ScopeEnv,
    level: number,
    outerCtx: readonly LocalEntry[],
    expectedParamTys?: readonly ITy[]
  ): {
    paramTys: ITy[];
    baseParamEntries: LocalEntry[];
    destructOps: DestructOp[];
  } {
    const paramTys: ITy[] = [];
    const baseParamEntries: LocalEntry[] = [];
    const destructOps: DestructOp[] = [];
    const frameNames = new Map<string, boolean>();
    for (let i = 0; i < args.length; i++) {
      const arg = args[i];
      const exp = expectedParamTys && i < expectedParamTys.length ? expectedParamTys[i] : undefined;
      const pTy = resolvePatternType(arg, scope, level, [...baseParamEntries, ...outerCtx], exp);
      paramTys.push(pTy);
      if (A.isSBind(arg)) {
        const nm = A.isSUnderscore(arg.id) ? null : arg.id.toname();
        if (nm !== null) {
          for (let j = 0; j < baseParamEntries.length; j++) {
            if (baseParamEntries[j].name === nm && !baseParamEntries[j].shadowedInFrame) {
              if (!arg.shadows) {
                throw new StaticTypeError(`Duplicate parameter name '${nm}' without shadow`, arg.l);
              }
              baseParamEntries[j].shadowedInFrame = true;
            }
          }
          frameNames.set(nm, true);
        }
        baseParamEntries.push({
          name: nm,
          scheme: { paramIds: [], bodyTy: pTy },
          shadowedInFrame: false,
        });
      } else {
        baseParamEntries.push({
          name: null,
          scheme: { paramIds: [], bodyTy: pTy },
          shadowedInFrame: false,
        });
        const paramSlot = i;
        planDestructuringFromSlot(
          arg,
          (added) => added + paramSlot,
          pTy,
          destructOps,
          frameNames
        );
      }
    }
    return { paramTys, baseParamEntries, destructOps };
  }

  function lookupLocal(
    name: string,
    ctx: readonly LocalEntry[]
  ): { idx: number; scheme: PolyScheme; recSelfSig?: { tyParamIds: number[]; bodyTy: ITy } } | undefined {
    for (let i = 0; i < ctx.length; i++) {
      if (!ctx[i].shadowedInFrame && ctx[i].name === name) {
        return { idx: i, scheme: ctx[i].scheme, recSelfSig: ctx[i].recSelfSig };
      }
    }
    return undefined;
  }

  function isUnshadowedBuiltin(name: string, ctx: readonly LocalEntry[], scope: ScopeEnv): BuiltinEntry | undefined {
    if (lookupLocal(name, ctx) !== undefined) return undefined;
    if (scope.values.has(name)) return undefined;
    if (scope.modules.has(name)) return undefined;
    return lookupBuiltin(name, contextName);
  }

  function collectOverloadProtectedIds(): Set<number> {
    const out = new Set<number>();
    const tmp: UVarNode[] = [];
    for (const ov of overloadNodes) {
      const d = deref(ov.operandTy);
      if (d.tag === 'uvar' && d.generalizedParamId === undefined) {
        out.add(d.id);
      } else {
        collectActiveUVars(d, tmp, out);
      }
    }
    return out;
  }

  function defaultDirectionalAndGeneralize(
    targetTys: readonly ITy[],
    outerLevel: number,
    outerCtx: readonly LocalEntry[],
    allowGeneralize: boolean
  ): number[] {
    const protectedIds = collectOverloadProtectedIds();
    const envUVars: UVarNode[] = [];
    for (const c of outerCtx) {
      collectActiveUVars(c.scheme.bodyTy, envUVars, protectedIds);
    }
    const cov = new Set<number>();
    const contra = new Set<number>();
    for (const t of targetTys) {
      collectUVarVariance(t, 1, cov, contra);
    }
    for (const id of contra) {
      if (!cov.has(id) && !protectedIds.has(id)) {
        const uv = allUVars[id];
        if (uv.link === undefined && uv.generalizedParamId === undefined && uv.level > outerLevel && uv.upperBounds.length === 0) {
          uv.link = ityTop;
        }
      }
    }
    for (const id of cov) {
      if (!contra.has(id) && !protectedIds.has(id)) {
        const uv = allUVars[id];
        if (uv.link === undefined && uv.generalizedParamId === undefined && uv.level > outerLevel && uv.upperBounds.length === 0) {
          uv.link = ityBot;
        }
      }
    }
    if (!allowGeneralize) return [];
    const found: UVarNode[] = [];
    const seen = new Set<number>();
    for (const t of targetTys) {
      collectActiveUVars(t, found, seen);
    }
    const genIds: number[] = [];
    for (const uv of found) {
      if (
        uv.link === undefined &&
        uv.generalizedParamId === undefined &&
        uv.level > outerLevel &&
        !protectedIds.has(uv.id) &&
        uv.upperBounds.length === 0
      ) {
        const pid = freshSkolemId();
        uv.generalizedParamId = pid;
        genIds.push(pid);
      }
    }
    return genIds;
  }

  function collectUnionArrowLeaves(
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

  function collectUnionRecordField(
    t: ITy,
    fieldName: string,
    loc: Loc
  ): ITy | undefined {
    const d = deref(t);
    if (d.tag === 'record') {
      const f = d.fields.find((x) => x.name === fieldName);
      if (!f) return undefined;
      const df = deref(f.ty);
      if (df.tag === 'meth') return ityArrow(df.params, df.ret);
      return df;
    }
    if (d.tag === 'union') {
      const l = collectUnionRecordField(d.left, fieldName, loc);
      if (!l) return undefined;
      const r = collectUnionRecordField(d.right, fieldName, loc);
      if (!r) return undefined;
      return joinInferTypes(l, r, loc);
    }
    return undefined;
  }

  function unwrapMuExpr(
    objIr: IExpr,
    objTy: ITy,
    loc: Loc
  ): { ir: IExpr; ty: ITy } {
    const d = deref(objTy);
    if (d.tag === 'imu_obj') {
      const unfolded = ityRecord(d.fields);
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

  function inferGlobalRefExpr(
    ref: GlobalValRef,
    level: number,
    loc: Loc,
    explicitTyArgs?: readonly ITy[]
  ): { iexpr: IExpr; ty: ITy } {
    if (ref.kind === 'toplet') {
      if (explicitTyArgs && explicitTyArgs.length > 0) {
        throw new StaticTypeError('Value does not accept type arguments', loc);
      }
      return {
        iexpr: { tag: 'itoplet', topLetId: ref.topLetId, ty: ref.ty, loc },
        ty: ref.ty,
      };
    }
    const fullTy = wrapForallSkolems(ref.scheme.paramIds, ref.scheme.bodyTy);
    const base: IExpr = { tag: 'igvar', idx: ref.defIdx, ty: fullTy, capturedArity: ref.scheme.paramIds.length, loc };
    const { ty, tyArgs } = instantiateScheme(ref.scheme, level, explicitTyArgs, loc);
    return {
      iexpr: applyITyApps(base, tyArgs, ty, loc),
      ty,
    };
  }

  function inferModuleRecordExpr(mod: ModuleExports, level: number, loc: Loc): { iexpr: IExpr; ty: ITy } {
    const fields: IRecordFieldExpr[] = [];
    const fieldTys: IRecordField[] = [];
    for (const [k, ref] of mod.values) {
      const { iexpr, ty } = inferGlobalRefExpr(ref, level, loc);
      fields.push({ name: k, expr: iexpr });
      fieldTys.push({ name: k, ty });
    }
    return {
      iexpr: { tag: 'irecord', fields, fieldTys, loc },
      ty: ityRecord(fieldTys),
    };
  }

  function inferAdtMethodProjection(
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
    if (explicitMethodTyArgs && explicitMethodTyArgs.length !== mInfo.methodParamIds.length) {
      throw new StaticTypeError(
        `Method '${mInfo.name}' expects ${mInfo.methodParamIds.length} type argument(s), got ${explicitMethodTyArgs.length}`,
        loc
      );
    }
    const methTyArgs = explicitMethodTyArgs
      ? [...explicitMethodTyArgs]
      : mInfo.methodParamIds.map(() => freshUVar(level));
    const allTyArgs = [...adtArgs.map((a) => a.ty), ...methTyArgs];
    const map = new Map<number, ITy>();
    for (let i = 0; i < mInfo.adtParamIds.length; i++) {
      map.set(mInfo.adtParamIds[i], adtArgs[i].ty);
    }
    for (let i = 0; i < mInfo.methodParamIds.length; i++) {
      map.set(mInfo.methodParamIds[i], methTyArgs[i]);
    }
    const instSelfAndParams = mInfo.paramTys.map((p) => substSkolemsITy(map, p));
    const instRet = substSkolemsITy(map, mInfo.retTy);
    const defScheme = pendingDefs[mInfo.defIdx].scheme;
    const gvarFullTy = wrapForallSkolems(defScheme.paramIds, defScheme.bodyTy);
    const fnAppTy = ityArrow(instSelfAndParams, instRet);
    const instFnIr = applyITyApps(
      { tag: 'igvar', idx: mInfo.defIdx, ty: gvarFullTy, capturedArity: defScheme.paramIds.length, loc },
      allTyArgs,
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
        constrainSub(instRet, expectedRet, loc);
      }
      const argIrs = inferCallArgsWithDeferredLams(callArgs, instParamOnly, ctx, scope, level);
      return {
        iexpr: {
          tag: 'iapp',
          fn: instFnIr,
          fnParamTys: instSelfAndParams,
          fnRetTy: instRet,
          args: [objIr, ...argIrs],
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

  function inferDotAccess(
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
    if (
      A.isSId(unwrappedObj) &&
      !A.isSUnderscore(unwrappedObj.id) &&
      lookupLocal(unwrappedObj.id.toname(), ctx) === undefined &&
      scope.modules.has(unwrappedObj.id.toname())
    ) {
      const modName = unwrappedObj.id.toname();
      const mod = scope.modules.get(modName)!;
      const valRef = mod.values.get(field);
      if (!valRef) {
        throw new StaticTypeError(`Module '${modName}' does not provide '${field}'`, loc);
      }
      const { iexpr: memberIr, ty: memberTy } = inferGlobalRefExpr(valRef, level, loc, explicitTyArgs);
      if (callArgs !== undefined) {
        return finishAppOnInferredFn(loc, memberIr, memberTy, callArgs, ctx, scope, level, expectedTy);
      }
      return { iexpr: memberIr, ty: memberTy };
    }

    const { iexpr: rawObjIr, ty: rawObjTy } = inferExpr(objAst, ctx, scope, level);
    const { ir: objIr, ty: objTy } = unwrapMuExpr(rawObjIr, rawObjTy, loc);
    const dObj = deref(objTy);

    if (dObj.tag === 'record') {
      const rf = dObj.fields.find((x) => x.name === field);
      if (!rf) {
        throw new StaticTypeError(`Object has no field or method '${field}'`, loc);
      }
      const drf = deref(rf.ty);
      if (drf.tag === 'forall_skolem' || drf.tag === 'forall_db') {
        let projIr: IExpr = {
          tag: 'iget_field',
          expr: objIr,
          recTy: dObj,
          field,
          resTy: drf,
          eraseMeth: false,
          loc,
        };
        let curTy: ITy = drf;
        if (explicitTyArgs) {
          for (const targ of explicitTyArgs) {
            const dc = deref(curTy);
            if (dc.tag === 'forall_skolem') {
              const m = new Map<number, ITy>([[dc.paramId, targ]]);
              curTy = substSkolemsITy(m, dc.body);
            } else if (dc.tag === 'forall_db') {
              curTy = substITyDb0(targ, dc.body, 0);
            } else {
              throw new StaticTypeError(`Field '${field}' expects fewer type arguments`, loc);
            }
            projIr = { tag: 'ityapp', expr: projIr, argTy: targ, resTy: curTy, loc };
          }
        } else {
          while (true) {
            const dc = deref(curTy);
            if (dc.tag === 'forall_skolem') {
              const uv = freshUVar(level);
              curTy = substSkolemsITy(new Map([[dc.paramId, uv]]), dc.body);
              projIr = { tag: 'ityapp', expr: projIr, argTy: uv, resTy: curTy, loc };
            } else if (dc.tag === 'forall_db') {
              const uv = freshUVar(level);
              curTy = substITyDb0(uv, dc.body, 0);
              projIr = { tag: 'ityapp', expr: projIr, argTy: uv, resTy: curTy, loc };
            } else {
              break;
            }
          }
        }
        if (callArgs !== undefined) {
          return finishAppOnInferredFn(loc, projIr, curTy, callArgs, ctx, scope, level, expectedTy);
        }
        return { iexpr: projIr, ty: curTy };
      }
      if (explicitTyArgs && explicitTyArgs.length > 0) {
        throw new StaticTypeError(`Field '${field}' is not polymorphic`, loc);
      }
      const isMeth = drf.tag === 'meth';
      const projectedTy = isMeth ? ityArrow(drf.params, drf.ret) : drf;
      const projIr: IExpr = {
        tag: 'iget_field',
        expr: objIr,
        recTy: dObj,
        field,
        resTy: projectedTy,
        eraseMeth: isMeth,
        loc,
      };
      if (callArgs !== undefined) {
        return finishAppOnInferredFn(loc, projIr, projectedTy, callArgs, ctx, scope, level, expectedTy);
      }
      return { iexpr: projIr, ty: projectedTy };
    }

    if (dObj.tag === 'data') {
      const meta = adts[dObj.adtId];
      if (meta.name === 'List' && (field === 'sort' || field === 'stable-sort') && dObj.args.length === 1) {
        const elemTy = deref(dObj.args[0].ty);
        const helperName = elemTy.tag === 'num' ? 'sort-nums' : elemTy.tag === 'str' ? 'sort-strs' : undefined;
        if (helperName !== undefined) {
          const listsMod = compiledTroveModules.get('lists');
          const sortRef = listsMod?.values.get(helperName);
          if (sortRef && sortRef.kind === 'def') {
            if (callArgs !== undefined) {
              if (callArgs.length !== 0) {
                throw new StaticTypeError(`Method '${field}' expects 0 arguments, got ${callArgs.length}`, loc);
              }
              const { iexpr: fnIr } = inferGlobalRefExpr(sortRef, level, loc);
              return {
                iexpr: {
                  tag: 'iapp',
                  fn: fnIr,
                  fnParamTys: [dObj],
                  fnRetTy: dObj,
                  args: [objIr],
                  loc,
                },
                ty: dObj,
              };
            }
            const { iexpr: fnIr } = inferGlobalRefExpr(sortRef, level, loc);
            return {
              iexpr: {
                tag: 'ilet',
                ty: dObj,
                val: objIr,
                body: {
                  tag: 'ilam',
                  params: [],
                  retTy: dObj,
                  body: {
                    tag: 'iapp',
                    fn: fnIr,
                    fnParamTys: [dObj],
                    fnRetTy: dObj,
                    args: [{ tag: 'ibvar', idx: 0, ty: dObj, loc }],
                    loc,
                  },
                  loc,
                },
                loc,
              },
              ty: ityArrow([], dObj),
            };
          }
        }
      }

      const mInfo = meta.methods.get(field);
      if (mInfo !== undefined) {
        return inferAdtMethodProjection(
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
          joinedFieldTy = joinedFieldTy === undefined ? instFTy : joinInferTypes(joinedFieldTy, instFTy, loc);
          matchingBranches.push({
            varIdx: vIdx,
            body: { tag: 'ibvar', idx: fPos, ty: instFTy, loc },
          });
        }
      }
      if (matchingBranches.length === 0 || joinedFieldTy === undefined) {
        throw new StaticTypeError(`Type '${meta.name}' has no field or method '${field}'`, loc);
      }
      const allCovered = matchingBranches.length === meta.variants.length;
      const elseBr: IExpr | undefined = allCovered
        ? undefined
        : {
            tag: 'iraise',
            expr: { tag: 'ilit', lit: { tag: 'str', val: `field '${field}' not found` }, ty: tyStr, loc },
            loc,
          };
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
        return finishAppOnInferredFn(loc, projIr, joinedFieldTy, callArgs, ctx, scope, level, expectedTy);
      }
      return { iexpr: projIr, ty: joinedFieldTy };
    }

    if (dObj.tag === 'union') {
      const uFieldTy = collectUnionRecordField(dObj, field, loc);
      if (uFieldTy !== undefined) {
        const coercedRecTy = ityRecord([{ name: field, ty: uFieldTy }]);
        const projIr: IExpr = {
          tag: 'iget_field',
          expr: { tag: 'iascribe', expr: objIr, targetTy: coercedRecTy, loc },
          recTy: coercedRecTy,
          field,
          resTy: uFieldTy,
          eraseMeth: false,
          loc,
        };
        if (callArgs !== undefined) {
          return finishAppOnInferredFn(loc, projIr, uFieldTy, callArgs, ctx, scope, level, expectedTy);
        }
        return { iexpr: projIr, ty: uFieldTy };
      }
    }

    throw new StaticTypeError(`Cannot access field '${field}' on non-object value`, loc);
  }

  function isDeferredLamArg(arg: A.Expr): boolean {
    const u = unwrapParens(arg);
    if (!A.isSLam(u)) return false;
    return u.args.some((b) => A.isSBind(b) && A.isABlank(b.ann));
  }

  function inferCallArgsWithDeferredLams(
    args: readonly A.Expr[],
    paramTys: readonly ITy[],
    ctx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number
  ): IExpr[] {
    const out: IExpr[] = new Array(args.length);
    const deferred: number[] = [];
    for (let i = 0; i < args.length; i++) {
      if (isDeferredLamArg(args[i])) {
        deferred.push(i);
      } else {
        const { iexpr, ty } = inferExpr(args[i], ctx, scope, level, paramTys[i]);
        constrainSub(ty, paramTys[i], args[i].l);
        out[i] = iexpr;
      }
    }
    for (const i of deferred) {
      const { iexpr, ty } = inferExpr(args[i], ctx, scope, level, paramTys[i]);
      constrainSub(ty, paramTys[i], args[i].l);
      out[i] = iexpr;
    }
    return out;
  }

  function finishAppOnInferredFn(
    loc: Loc,
    fnIr: IExpr,
    fnTy: ITy,
    args: readonly A.Expr[],
    ctx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number,
    expectedTy?: ITy
  ): { iexpr: IExpr; ty: ITy } {
    const dFn = deref(fnTy);
    if (dFn.tag === 'arrow') {
      if (dFn.params.length !== args.length) {
        throw new StaticTypeError(
          `Function expects ${dFn.params.length} arguments, got ${args.length}`,
          loc
        );
      }
      if (expectedTy !== undefined && hasActiveUVar(dFn.ret)) {
        constrainSub(dFn.ret, expectedTy, loc);
      }
      const argIrs = inferCallArgsWithDeferredLams(args, dFn.params, ctx, scope, level);
      return {
        iexpr: { tag: 'iapp', fn: fnIr, fnParamTys: dFn.params, fnRetTy: dFn.ret, args: argIrs, loc },
        ty: dFn.ret,
      };
    }
    if (dFn.tag === 'uvar' && dFn.generalizedParamId === undefined) {
      const paramTys: ITy[] = args.map(() => freshUVar(level));
      const retTy: ITy = expectedTy ?? freshUVar(level);
      unify(dFn, ityArrow(paramTys, retTy), loc);
      const argIrs = inferCallArgsWithDeferredLams(args, paramTys, ctx, scope, level);
      return {
        iexpr: { tag: 'iapp', fn: fnIr, fnParamTys: paramTys, fnRetTy: retTy, args: argIrs, loc },
        ty: retTy,
      };
    }
    if (dFn.tag === 'bot') {
      const argIrs: IExpr[] = [];
      const paramTys: ITy[] = [];
      for (let i = 0; i < args.length; i++) {
        const { iexpr: aIr, ty: aTy } = inferExpr(args[i], ctx, scope, level);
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
          const { iexpr: aIr, ty: aTy } = inferExpr(args[i], ctx, scope, level);
          for (const lf of leaves) {
            constrainSub(aTy, tyToITy(lf.params[i]), args[i].l);
          }
          argIrs.push(aIr);
          argTys.push(aTy);
        }
        let retJoin = tyToITy(leaves[0].ret);
        for (let j = 1; j < leaves.length; j++) {
          retJoin = joinInferTypes(retJoin, tyToITy(leaves[j].ret), loc);
        }
        return {
          iexpr: { tag: 'iapp', fn: fnIr, fnParamTys: argTys, fnRetTy: retJoin, args: argIrs, loc },
          ty: retJoin,
        };
      }
    }
    throw new StaticTypeError('Attempted to call a non-function value', loc);
  }

  function inferExpr(
    expr: A.Expr,
    ctx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number,
    expectedTy?: ITy
  ): { iexpr: IExpr; ty: ITy } {
    if (A.isSParen(expr)) {
      return inferExpr(expr.expr, ctx, scope, level, expectedTy);
    }
    if (A.isSHintExp(expr)) {
      return inferExpr(expr.exp, ctx, scope, level, expectedTy);
    }
    if (A.isSNum(expr)) {
      const n = expr.n;
      let nv: NumVal;
      if (jsnums.isRoughnum(n)) {
        const f = jsnums.toFixnum(n);
        if (!Number.isFinite(f)) {
          throw new StaticTypeError('Roughnum literal overflow', expr.l);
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
        throw new StaticTypeError('Fraction literal cannot have zero denominator', expr.l);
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
        throw new StaticTypeError('Rough fraction literal cannot have zero denominator', expr.l);
      }
      let roughVal: any;
      try {
        roughVal = jsnums.toRoughnum(jsnums.divide(expr.num, expr.den, throwingErrbacks), throwingErrbacks);
      } catch (e: any) {
        throw new StaticTypeError(e && e.message ? e.message : 'Invalid rough fraction literal', expr.l);
      }
      const f = jsnums.toFixnum(roughVal);
      if (!Number.isFinite(f)) {
        throw new StaticTypeError('Rough fraction literal overflow', expr.l);
      }
      return {
        iexpr: { tag: 'ilit', lit: { tag: 'num', val: { tag: 'rough', bits: floatToBits(f) } }, ty: tyNum, loc: expr.l },
        ty: ityNum,
      };
    }
    if (A.isSStr(expr)) {
      return {
        iexpr: { tag: 'ilit', lit: { tag: 'str', val: expr.s }, ty: tyStr, loc: expr.l },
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
        throw new StaticTypeError("Underscore '_' cannot be used as an expression", expr.l);
      }
      const name = expr.id.toname();
      const locHit = lookupLocal(name, ctx);
      if (locHit !== undefined) {
        const fullTy = wrapForallSkolems(locHit.scheme.paramIds, locHit.scheme.bodyTy);
        const base: IExpr = { tag: 'ibvar', idx: locHit.idx, ty: fullTy, recSelfSig: locHit.recSelfSig, loc: expr.l };
        const { ty, tyArgs } = instantiateScheme(locHit.scheme, level, undefined, expr.l);
        return {
          iexpr: applyITyApps(base, tyArgs, ty, expr.l),
          ty,
        };
      }
      const gRef = scope.values.get(name);
      if (gRef !== undefined) {
        return inferGlobalRefExpr(gRef, level, expr.l);
      }
      const modHit = scope.modules.get(name);
      if (modHit !== undefined) {
        return inferModuleRecordExpr(modHit, level, expr.l);
      }
      const bEntry = lookupBuiltin(name, contextName);
      if (bEntry !== undefined) {
        const elab = elaborateBuiltinValue(bEntry, expr.l);
        return {
          iexpr: { tag: 'iconst', expr: elab.expr, ty: elab.ty },
          ty: tyToITy(elab.ty),
        };
      }
      throw new StaticTypeError(`Unbound identifier '${name}'`, expr.l);
    }
    if (A.isSInstantiate(expr)) {
      const explicitTyArgs = expr.params.map((p) => resolveAnn(p, scope, level, ctx, false, false));
      const inner = unwrapParens(expr.expr);
      if (A.isSDot(inner)) {
        return inferDotAccess(expr.l, inner.obj, inner.field, explicitTyArgs, undefined, ctx, scope, level, expectedTy);
      }
      if (A.isSId(inner) || A.isSIdLetrec(inner)) {
        const name = inner.id.toname();
        const locHit = lookupLocal(name, ctx);
        if (locHit !== undefined) {
          const fullTy = wrapForallSkolems(locHit.scheme.paramIds, locHit.scheme.bodyTy);
          const base: IExpr = { tag: 'ibvar', idx: locHit.idx, ty: fullTy, recSelfSig: locHit.recSelfSig, loc: expr.l };
          const { ty, tyArgs } = instantiateScheme(locHit.scheme, level, explicitTyArgs, expr.l);
          return { iexpr: applyITyApps(base, tyArgs, ty, expr.l), ty };
        }
        const gRef = scope.values.get(name);
        if (gRef !== undefined) {
          return inferGlobalRefExpr(gRef, level, expr.l, explicitTyArgs);
        }
      }
      const { iexpr: baseIr, ty: baseTy } = inferExpr(expr.expr, ctx, scope, level);
      let curIr = baseIr;
      let curTy = baseTy;
      for (const targ of explicitTyArgs) {
        const dc = deref(curTy);
        if (dc.tag === 'forall_skolem') {
          curTy = substSkolemsITy(new Map([[dc.paramId, targ]]), dc.body);
          curIr = { tag: 'ityapp', expr: curIr, argTy: targ, resTy: curTy, loc: expr.l };
        } else if (dc.tag === 'forall_db') {
          curTy = substITyDb0(targ, dc.body, 0);
          curIr = { tag: 'ityapp', expr: curIr, argTy: targ, resTy: curTy, loc: expr.l };
        } else {
          throw new StaticTypeError('Cannot apply type arguments to non-polymorphic expression', expr.l);
        }
      }
      return { iexpr: curIr, ty: curTy };
    }
    if (A.isSDot(expr)) {
      return inferDotAccess(expr.l, expr.obj, expr.field, undefined, undefined, ctx, scope, level, expectedTy);
    }
    if (A.isSTuple(expr)) {
      const expElems =
        expectedTy !== undefined && deref(expectedTy).tag === 'tuple' && (deref(expectedTy) as Extract<ITy, { tag: 'tuple' }>).elems.length === expr.fields.length
          ? (deref(expectedTy) as Extract<ITy, { tag: 'tuple' }>).elems
          : undefined;
      const elemIrs: IExpr[] = [];
      const elemTys: ITy[] = [];
      for (let i = 0; i < expr.fields.length; i++) {
        const { iexpr: eIr, ty: eTy } = inferExpr(
          expr.fields[i],
          ctx,
          scope,
          level,
          expElems ? expElems[i] : undefined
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
      const { iexpr: tupIr, ty: tupTy } = inferExpr(expr.tup, ctx, scope, level);
      const dTup = deref(tupTy);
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
      if (expr._check !== undefined) {
        throw new StaticTypeError('where: blocks are not supported in Phase 2', expr._checkLoc ?? expr.l);
      }
      if (expr.args.length < 1) {
        throw new StaticTypeError("Method must declare at least a 'self' parameter", expr.l);
      }
      const { nextScope, paramIds } = withTypeParams(expr.params, scope);
      let expSelf: ITy | undefined = undefined;
      let expParams: readonly ITy[] | undefined = undefined;
      let expRet: ITy | undefined = undefined;
      if (expectedTy !== undefined && paramIds.length === 0) {
        const de = deref(expectedTy);
        if (de.tag === 'meth' && de.params.length === expr.args.length - 1) {
          expSelf = de.selfTy;
          expParams = de.params;
          expRet = de.ret;
        }
      }
      const selfBind = expr.args[0];
      const paramBinds = expr.args.slice(1);
      const selfTy = resolvePatternType(selfBind, nextScope, level, ctx, expSelf);
      const { paramTys, baseParamEntries, destructOps } = buildCallableParams(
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
        scheme: { paramIds: [], bodyTy: selfTy },
        shadowedInFrame: baseParamEntries.some((e) => e.name !== null && e.name === selfEntryName),
      };
      const baseCtx = [...baseParamEntries, selfEntry, ...ctx];
      const declaredRet = A.isABlank(expr.ann)
        ? (expRet ?? freshUVar(level))
        : resolveAnn(expr.ann, nextScope, level, baseCtx, false, true);
      const { iexpr: bodyIr, ty: bodyTy } = applyDestructOps(baseCtx, destructOps, (innerCtx) =>
        inferExpr(expr.body, innerCtx, nextScope, level, declaredRet)
      );
      constrainSub(bodyTy, declaredRet, expr.l);
      let outIr: IExpr = { tag: 'imeth', selfTy, params: paramTys, body: bodyIr, retTy: declaredRet, loc: expr.l };
      for (let i = paramIds.length - 1; i >= 0; i--) {
        outIr = { tag: 'itylam', paramId: paramIds[i], body: outIr, loc: expr.l };
      }
      const outTy = wrapForallSkolems(paramIds, ityMeth(selfTy, paramTys, declaredRet));
      return { iexpr: outIr, ty: outTy };
    }
    if (A.isSObj(expr)) {
      const seenNames = new Set<string>();
      const methodNames = new Set<string>();
      for (const f of expr.fields) {
        if (A.isSMutableField(f)) {
          throw new StaticTypeError('Mutable object fields are not supported until Phase 4', f.l);
        }
        if (seenNames.has(f.name)) {
          throw new StaticTypeError(`Duplicate field '${f.name}' in object literal`, f.l);
        }
        seenNames.add(f.name);
        if (A.isSMethodField(f)) {
          if (f._check !== undefined) {
            throw new StaticTypeError('where: blocks are not supported in Phase 2', f._checkLoc ?? f.l);
          }
          if (f.args.length < 1) {
            throw new StaticTypeError(`Method '${f.name}' must declare at least a 'self' parameter`, f.l);
          }
          methodNames.add(f.name);
        }
      }

      const expRecFields =
        expectedTy !== undefined && deref(expectedTy).tag === 'record'
          ? (deref(expectedTy) as Extract<ITy, { tag: 'record' }>).fields
          : undefined;

      const dataFieldMap = new Map<string, { ir: IExpr; ty: ITy }>();
      const dataFieldTys: IRecordField[] = [];
      for (const f of expr.fields) {
        if (A.isSDataField(f)) {
          const expF = expRecFields?.find((x) => x.name === f.name)?.ty;
          const { iexpr: fIr, ty: fTy } = inferExpr(f.value, ctx, scope, level, expF);
          dataFieldMap.set(f.name, { ir: fIr, ty: fTy });
          dataFieldTys.push({ name: f.name, ty: fTy });
        }
      }

      let needsMu = false;
      for (const f of expr.fields) {
        if (A.isSMethodField(f) && f.params.length === 0) {
          const sb = f.args[0];
          if (A.isSBind(sb) && A.isABlank(sb.ann) && !A.isSUnderscore(sb.id)) {
            const selfNm = sb.id.toname();
            const usage = { callsSelfMethod: false, escapesSelf: false };
            const initSh = new Set<string>();
            for (let k = 1; k < f.args.length; k++) bindNamesInPat(f.args[k], initSh);
            analyzeSelfUsageInExpr(selfNm, methodNames, f.body, initSh, usage);
            if (usage.callsSelfMethod || usage.escapesSelf) {
              needsMu = true;
              break;
            }
          }
        }
      }

      if (!needsMu) {
        const defaultSelfTy = ityRecord(dataFieldTys);
        const recFieldExprs: IRecordFieldExpr[] = [];
        const recFieldTys: IRecordField[] = [];
        for (const f of expr.fields) {
          if (A.isSDataField(f)) {
            const df = dataFieldMap.get(f.name)!;
            recFieldExprs.push({ name: f.name, expr: df.ir });
            recFieldTys.push({ name: f.name, ty: df.ty });
          } else if (A.isSMethodField(f)) {
            const { nextScope, paramIds } = withTypeParams(f.params, scope);
            const selfBind = f.args[0];
            const paramBinds = f.args.slice(1);
            const selfTy =
              A.isSBind(selfBind) && A.isABlank(selfBind.ann)
                ? defaultSelfTy
                : resolvePatternType(selfBind, nextScope, level, ctx);
            const { paramTys, baseParamEntries, destructOps } = buildCallableParams(
              paramBinds,
              nextScope,
              level,
              ctx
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
              scheme: { paramIds: [], bodyTy: selfTy },
              shadowedInFrame: baseParamEntries.some((e) => e.name !== null && e.name === selfEntryName),
            };
            const baseCtx = [...baseParamEntries, selfEntry, ...ctx];
            const declaredRet = A.isABlank(f.ann)
              ? freshUVar(level)
              : resolveAnn(f.ann, nextScope, level, baseCtx, false, true);
            const { iexpr: bodyIr, ty: bodyTy } = applyDestructOps(baseCtx, destructOps, (innerCtx) =>
              inferExpr(f.body, innerCtx, nextScope, level, declaredRet)
            );
            constrainSub(bodyTy, declaredRet, f.l);
            let methIr: IExpr = {
              tag: 'imeth',
              selfTy,
              params: paramTys,
              body: bodyIr,
              retTy: declaredRet,
              loc: f.l,
            };
            for (let i = paramIds.length - 1; i >= 0; i--) {
              methIr = { tag: 'itylam', paramId: paramIds[i], body: methIr, loc: f.l };
            }
            const methTy = wrapForallSkolems(paramIds, ityMeth(selfTy, paramTys, declaredRet));
            recFieldExprs.push({ name: f.name, expr: methIr });
            recFieldTys.push({ name: f.name, ty: methTy });
          }
        }
        return {
          iexpr: { tag: 'irecord', fields: recFieldExprs, fieldTys: recFieldTys, loc: expr.l },
          ty: ityRecord(recFieldTys),
        };
      }

      const muParamId = freshSkolemId();
      const muObjTy: IMuObjNode = { tag: 'imu_obj', paramId: muParamId, fields: [] };
      const preMethods = new Map<
        string,
        {
          nextScope: ScopeEnv;
          paramIds: number[];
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
        if (A.isSDataField(f)) {
          recFieldTys.push({ name: f.name, ty: dataFieldMap.get(f.name)!.ty });
        } else if (A.isSMethodField(f)) {
          const { nextScope, paramIds } = withTypeParams(f.params, scope);
          const selfBind = f.args[0];
          const paramBinds = f.args.slice(1);
          const selfTy =
            A.isSBind(selfBind) && A.isABlank(selfBind.ann)
              ? muObjTy
              : resolvePatternType(selfBind, nextScope, level, ctx);
          const { paramTys, baseParamEntries, destructOps } = buildCallableParams(
            paramBinds,
            nextScope,
            level,
            ctx
          );
          const retTy = A.isABlank(f.ann)
            ? freshUVar(level)
            : resolveAnn(f.ann, nextScope, level, [...baseParamEntries, ...ctx], false, true);
          preMethods.set(f.name, {
            nextScope,
            paramIds,
            selfBind,
            selfTy,
            paramTys,
            baseParamEntries,
            destructOps,
            retTy,
          });
          const methTy = wrapForallSkolems(paramIds, ityMeth(selfTy, paramTys, retTy));
          recFieldTys.push({ name: f.name, ty: methTy });
        }
      }
      muObjTy.fields = recFieldTys;

      const recFieldExprs: IRecordFieldExpr[] = [];
      for (const f of expr.fields) {
        if (A.isSDataField(f)) {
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
            scheme: { paramIds: [], bodyTy: pm.selfTy },
            shadowedInFrame: pm.baseParamEntries.some((e) => e.name !== null && e.name === selfEntryName),
          };
          const baseCtx = [...pm.baseParamEntries, selfEntry, ...ctx];
          const { iexpr: bodyIr, ty: bodyTy } = applyDestructOps(baseCtx, pm.destructOps, (innerCtx) =>
            inferExpr(f.body, innerCtx, pm.nextScope, level, pm.retTy)
          );
          constrainSub(bodyTy, pm.retTy, f.l);
          let methIr: IExpr = {
            tag: 'imeth',
            selfTy: pm.selfTy,
            params: pm.paramTys,
            body: bodyIr,
            retTy: pm.retTy,
            loc: f.l,
          };
          for (let i = pm.paramIds.length - 1; i >= 0; i--) {
            methIr = { tag: 'itylam', paramId: pm.paramIds[i], body: methIr, loc: f.l };
          }
          recFieldExprs.push({ name: f.name, expr: methIr });
        }
      }

      const rawRecIr: IExpr = { tag: 'irecord', fields: recFieldExprs, fieldTys: recFieldTys, loc: expr.l };
      return {
        iexpr: { tag: 'ifold', muTy: muObjTy, expr: rawRecIr, loc: expr.l },
        ty: muObjTy,
      };
    }
    if (A.isSCases(expr) || A.isSCasesElse(expr)) {
      const targetAdtTy = resolveAnn(expr.typ, scope, level, ctx, false, true);
      const { iexpr: scrutIr, ty: scrutTy } = inferExpr(expr.val, ctx, scope, level, targetAdtTy);
      constrainSub(scrutTy, targetAdtTy, expr.val.l);
      const dTarget = deref(targetAdtTy);
      if (dTarget.tag !== 'data') {
        throw new StaticTypeError('cases type annotation must be a data type', A.annLoc(expr.typ));
      }
      const meta = adts[dTarget.adtId];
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
          throw new StaticTypeError(`Duplicate branch for variant '${br.name}' in cases`, br.patLoc);
        }
        seenVars.add(varIdx);
        const vDecl = meta.variants[varIdx];
        const vFieldITys = meta.variantFieldITys[varIdx];

        if (vDecl.isSingleton) {
          if (!A.isSSingletonCasesBranch(br)) {
            throw new StaticTypeError(`Singleton variant '${br.name}' cannot have pattern arguments`, br.patLoc);
          }
          const { iexpr: bIr, ty: bTy } = inferExpr(br.body, ctx, scope, level, expectedTy);
          outBranches.push({ varIdx, body: bIr });
          branchTys.push({ ty: bTy, loc: br.l });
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
            if (A.isSCasesBindRef(cb.fieldType)) {
              throw new StaticTypeError('ref bindings in cases are not supported until Phase 4', cb.l);
            }
            const instFTy = substSkolemsITy(map, vFieldITys[j].ty);
            resolvePatternType(cb.bind, scope, level, [...baseEntries, ...ctx], instFTy);
            if (A.isSBind(cb.bind)) {
              const nm = A.isSUnderscore(cb.bind.id) ? null : cb.bind.id.toname();
              if (nm !== null) {
                for (let k = 0; k < baseEntries.length; k++) {
                  if (baseEntries[k].name === nm && !baseEntries[k].shadowedInFrame) {
                    if (!cb.bind.shadows) {
                      throw new StaticTypeError(`Duplicate pattern variable '${nm}' without shadow`, cb.bind.l);
                    }
                    baseEntries[k].shadowedInFrame = true;
                  }
                }
                frameNames.set(nm, true);
              }
              baseEntries.push({
                name: nm,
                scheme: { paramIds: [], bodyTy: instFTy },
                shadowedInFrame: false,
              });
            } else {
              baseEntries.push({
                name: null,
                scheme: { paramIds: [], bodyTy: instFTy },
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
          const branchBaseCtx = [...baseEntries, ...ctx];
          const { iexpr: bIr, ty: bTy } = applyDestructOps(branchBaseCtx, destructOps, (innerCtx) =>
            inferExpr(br.body, innerCtx, scope, level, expectedTy)
          );
          outBranches.push({ varIdx, body: bIr });
          branchTys.push({ ty: bTy, loc: br.l });
        }
      }

      let elseIr: IExpr | undefined = undefined;
      if (A.isSCasesElse(expr)) {
        const { iexpr: eIr, ty: eTy } = inferExpr(expr._else, ctx, scope, level, expectedTy);
        elseIr = eIr;
        branchTys.push({ ty: eTy, loc: expr._else.l });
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

      let retTy: ITy = branchTys.length > 0 ? branchTys[0].ty : ityBot;
      for (let i = 1; i < branchTys.length; i++) {
        retTy = joinInferTypes(retTy, branchTys[i].ty, branchTys[i].loc);
      }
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
        throw new StaticTypeError('Lazy constructors are not supported in Phase 2', expr.l);
      }
      const ctorAst = unwrapParens(expr.constructorVal);
      let isStdList = false;
      if (
        A.isSId(ctorAst) &&
        !A.isSUnderscore(ctorAst.id) &&
        ctorAst.id.toname() === 'list' &&
        lookupLocal('list', ctx) === undefined
      ) {
        isStdList = compiledTroveModules.has('lists') && scope.values.has('list');
      } else if (
        A.isSDot(ctorAst) &&
        ctorAst.field === 'list' &&
        A.isSId(unwrapParens(ctorAst.obj))
      ) {
        const mAlias = (unwrapParens(ctorAst.obj) as A.SId).id.toname();
        const mod = scope.modules.get(mAlias);
        const listsMod = compiledTroveModules.get('lists');
        if (mod && listsMod && mod === listsMod) {
          isStdList = true;
        }
      }

      if (isStdList) {
        const listsMod = compiledTroveModules.get('lists')!;
        const listAdtId = listsMod.adts.get('List')!;
        const emptyRef = listsMod.values.get('empty')!;
        const linkRef = listsMod.values.get('link')!;

        let elemExpected: ITy | undefined = undefined;
        if (expectedTy !== undefined) {
          const de = deref(expectedTy);
          if (de.tag === 'data' && de.adtId === listAdtId && de.args.length === 1) {
            elemExpected = de.args[0].ty;
          }
        }

        if (expr.values.length === 0) {
          const elemTy = elemExpected ?? freshUVar(level);
          return inferGlobalRefExpr(emptyRef, level, expr.l, [elemTy]);
        }

        const valIrs: IExpr[] = [];
        let elemTy: ITy | undefined = undefined;
        for (const vAst of expr.values) {
          const { iexpr: vIr, ty: vTy } = inferExpr(vAst, ctx, scope, level, elemExpected);
          valIrs.push(vIr);
          elemTy = elemTy === undefined ? vTy : joinInferTypes(elemTy, vTy, vAst.l);
        }
        if (elemExpected !== undefined) {
          constrainSub(elemTy!, elemExpected, expr.l);
          elemTy = elemExpected;
        }
        const finalElemTy = elemTy!;
        const listTy = makeAdtITy(listAdtId, [finalElemTy]);
        const { iexpr: emptyIr } = inferGlobalRefExpr(emptyRef, level, expr.l, [finalElemTy]);
        const { iexpr: linkFnIr } = inferGlobalRefExpr(linkRef, level, expr.l, [finalElemTy]);
        let accIr = emptyIr;
        for (let i = valIrs.length - 1; i >= 0; i--) {
          accIr = {
            tag: 'iapp',
            fn: linkFnIr,
            fnParamTys: [finalElemTy, listTy],
            fnRetTy: listTy,
            args: [valIrs[i], accIr],
            loc: expr.l,
          };
        }
        return { iexpr: accIr, ty: listTy };
      }

      if (expr.values.length <= 5) {
        const makeField = `make${expr.values.length}`;
        const desugared = new A.SApp(
          expr.l,
          new A.SDot(expr.l, expr.constructorVal, makeField),
          expr.values
        );
        return inferExpr(desugared, ctx, scope, level, expectedTy);
      }
      throw new StaticTypeError('Constructor expression exceeds make5 without built-in list constructor', expr.l);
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
      return inferExpr(desugared, ctx, scope, level, expectedTy);
    }
    if (A.isSUserBlock(expr)) {
      return inferExpr(expr.body, ctx, scope, level, expectedTy);
    }
    if (A.isSBlock(expr)) {
      return inferBlock(expr.l, expr.stmts, ctx, scope, level, false, undefined, expectedTy);
    }
    if (A.isSLam(expr)) {
      if (expr._check !== undefined) {
        throw new StaticTypeError('where: blocks are not supported in Phase 2', expr._checkLoc ?? expr.l);
      }
      const { nextScope, paramIds } = withTypeParams(expr.params, scope);
      let expParams: readonly ITy[] | undefined = undefined;
      let expRet: ITy | undefined = undefined;
      if (expectedTy !== undefined && paramIds.length === 0) {
        const de = deref(expectedTy);
        if (de.tag === 'arrow' && de.params.length === expr.args.length) {
          expParams = de.params;
          expRet = de.ret;
        }
      }
      const { paramTys, baseParamEntries, destructOps } = buildCallableParams(
        expr.args,
        nextScope,
        level,
        ctx,
        expParams
      );
      const baseCtx = [...baseParamEntries, ...ctx];
      const declaredRet = A.isABlank(expr.ann)
        ? (expRet ?? freshUVar(level))
        : resolveAnn(expr.ann, nextScope, level, baseCtx, false, true);
      const { iexpr: bodyIr, ty: bodyTy } = applyDestructOps(baseCtx, destructOps, (innerCtx) =>
        inferExpr(expr.body, innerCtx, nextScope, level, declaredRet)
      );
      constrainSub(bodyTy, declaredRet, expr.l);
      let outIr: IExpr = { tag: 'ilam', params: paramTys, body: bodyIr, retTy: declaredRet, loc: expr.l };
      for (let i = paramIds.length - 1; i >= 0; i--) {
        outIr = { tag: 'itylam', paramId: paramIds[i], body: outIr, loc: expr.l };
      }
      const outTy = wrapForallSkolems(paramIds, ityArrow(paramTys, declaredRet));
      return { iexpr: outIr, ty: outTy };
    }
    if (A.isSLetExpr(expr)) {
      let curCtx = ctx;
      const letWrappers: { slotTy: ITy; valIr: IExpr; loc: Loc }[] = [];
      for (const b of expr.binds) {
        if (A.isSVarBind(b)) {
          throw new StaticTypeError('Mutable var bindings are not supported until Phase 4', b.l);
        }
        if (A.isSBind(b.b)) {
          const nm = A.isSUnderscore(b.b.id) ? null : b.b.id.toname();
          const rhsLevel = level + 1;
          const boundTy = resolveAnn(b.b.ann, scope, rhsLevel, curCtx, true, true);
          const { iexpr: rawValIr, ty: valTy } = inferExpr(
            b.value,
            curCtx,
            scope,
            rhsLevel,
            hasActiveUVar(boundTy) ? undefined : boundTy
          );
          constrainSub(valTy, boundTy, b.l);
          const canGen = A.isABlank(b.b.ann) && isPolySafeIExpr(rawValIr);
          const genIds = defaultDirectionalAndGeneralize([boundTy], level, curCtx, canGen);
          let valIr = rawValIr;
          for (let i = genIds.length - 1; i >= 0; i--) {
            valIr = { tag: 'itylam', paramId: genIds[i], body: valIr, loc: b.l };
          }
          const slotTy = wrapForallSkolems(genIds, boundTy);
          letWrappers.push({ slotTy, valIr, loc: b.l });
          curCtx = [
            { name: nm, scheme: { paramIds: genIds, bodyTy: boundTy }, shadowedInFrame: false },
            ...curCtx,
          ];
        } else {
          const patTy = resolvePatternType(b.b, scope, level, curCtx);
          const { iexpr: valIr, ty: valTy } = inferExpr(
            b.value,
            curCtx,
            scope,
            level,
            hasActiveUVar(patTy) ? undefined : patTy
          );
          constrainSub(valTy, patTy, b.l);
          letWrappers.push({ slotTy: patTy, valIr, loc: b.l });
          curCtx = [{ name: null, scheme: { paramIds: [], bodyTy: patTy }, shadowedInFrame: false }, ...curCtx];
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
      const { iexpr: bodyIr, ty: bodyTy } = inferExpr(expr.body, curCtx, scope, level, expectedTy);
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
          throw new StaticTypeError('newtype is not supported in Phase 2', b.l);
        }
        const { nextScope: aliasScope, paramIds } = withTypeParams(b.params, nextScope);
        const resolved = resolveAnn(b.ann, aliasScope, level, ctx, false, false);
        nextTypes.set(b.name.toname(), { kind: 'alias', paramIds, body: resolved });
      }
      return inferExpr(expr.body, ctx, nextScope, level, expectedTy);
    }
    if (A.isSLetrec(expr)) {
      if (expr.binds.length === 0) {
        return inferExpr(expr.body, ctx, scope, level, expectedTy);
      }
      const seenNames = new Set<string>();
      const recLevel = level + 1;
      const funSpecs: {
        name: string | null;
        lam: A.SLam;
        fnScope: ScopeEnv;
        explicitParamIds: number[];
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
          throw new StaticTypeError('letrec bindings in Phase 2 must be lambda functions', b.l);
        }
        if (rhs._check !== undefined) {
          throw new StaticTypeError('where: blocks are not supported in Phase 2', rhs._checkLoc ?? rhs.l);
        }
        if (!A.isSBind(b.b)) {
          throw new StaticTypeError('letrec binding cannot be a tuple pattern', b.b.l);
        }
        const nm = A.isSUnderscore(b.b.id) ? null : b.b.id.toname();
        if (nm !== null) {
          if (seenNames.has(nm)) {
            throw new StaticTypeError(`Duplicate binding '${nm}' in letrec`, b.l);
          }
          seenNames.add(nm);
        }
        const { nextScope: fnScope, paramIds: explicitParamIds } = withTypeParams(rhs.params, scope);
        let expectedParamTys: readonly ITy[] | undefined = undefined;
        let expectedRetTy: ITy | undefined = undefined;
        if (!A.isABlank(b.b.ann)) {
          const bindTy = resolveAnn(b.b.ann, fnScope, recLevel, ctx, false, true);
          const dBind = deref(bindTy);
          if (dBind.tag !== 'arrow' || dBind.params.length !== rhs.args.length) {
            throw new StaticTypeError(
              `letrec binding annotation for '${nm ?? '_'}' must be a function type of matching arity`,
              b.l
            );
          }
          expectedParamTys = dBind.params;
          expectedRetTy = dBind.ret;
        }
        const { paramTys, baseParamEntries, destructOps } = buildCallableParams(
          rhs.args,
          fnScope,
          recLevel,
          ctx,
          expectedParamTys
        );
        const retTy = A.isABlank(rhs.ann)
          ? (expectedRetTy ?? freshUVar(recLevel))
          : resolveAnn(rhs.ann, fnScope, recLevel, [...baseParamEntries, ...ctx], false, true);
        if (expectedRetTy !== undefined) {
          constrainSub(retTy, expectedRetTy, rhs.l);
        }
        const arrowTy = ityArrow(paramTys, retTy);
        funSpecs.push({
          name: nm,
          lam: rhs,
          fnScope,
          explicitParamIds,
          paramTys,
          baseParamEntries,
          destructOps,
          retTy,
          arrowTy,
          loc: b.l,
        });
      }
      const recSelfSigs = funSpecs.map((s) =>
        funSpecs.length === 1 && s.explicitParamIds.length === 0
          ? { tyParamIds: [] as number[], bodyTy: s.arrowTy }
          : undefined
      );
      const recEntries: LocalEntry[] = funSpecs.map((s, idx) => ({
        name: s.name,
        scheme: { paramIds: s.explicitParamIds, bodyTy: s.arrowTy },
        recSelfSig: recSelfSigs[idx],
        shadowedInFrame: false,
      }));
      const bodies: IExpr[] = [];
      for (const s of funSpecs) {
        const fnBaseCtx = [...s.baseParamEntries, ...recEntries, ...ctx];
        const { iexpr: bIr, ty: bTy } = applyDestructOps(fnBaseCtx, s.destructOps, (innerCtx) =>
          inferExpr(s.lam.body, innerCtx, s.fnScope, recLevel, s.retTy)
        );
        constrainSub(bTy, s.retTy, s.lam.l);
        bodies.push(bIr);
      }
      const finalSigs: IFixSig[] = [];
      const postRecEntries: LocalEntry[] = [];
      for (let i = 0; i < funSpecs.length; i++) {
        const s = funSpecs[i];
        const canGenImplicit = funSpecs.length === 1 && s.explicitParamIds.length === 0;
        const extraIds = defaultDirectionalAndGeneralize([s.arrowTy], level, ctx, canGenImplicit);
        if (recSelfSigs[i] !== undefined && extraIds.length > 0) {
          recSelfSigs[i]!.tyParamIds = extraIds;
        }
        const allIds = [...s.explicitParamIds, ...extraIds];
        finalSigs.push({ tyParamIds: allIds, params: s.paramTys, ret: s.retTy });
        postRecEntries.push({
          name: s.name,
          scheme: { paramIds: allIds, bodyTy: s.arrowTy },
          shadowedInFrame: false,
        });
      }
      const bodyCtx = [...postRecEntries, ...ctx];
      const { iexpr: mainBodyIr, ty: mainBodyTy } = inferExpr(expr.body, bodyCtx, scope, level, expectedTy);
      return {
        iexpr: { tag: 'iletrec', sigs: finalSigs, bodies, body: mainBodyIr, loc: expr.l },
        ty: mainBodyTy,
      };
    }
    if (A.isSCheckExpr(expr)) {
      if (A.isABlank(expr.ann)) {
        return inferExpr(expr.expr, ctx, scope, level, expectedTy);
      }
      const target = resolveAnn(expr.ann, scope, level, ctx, false, true);
      const { iexpr: inner, ty: innerTy } = inferExpr(expr.expr, ctx, scope, level, target);
      constrainSub(innerTy, target, expr.l);
      return {
        iexpr: { tag: 'iascribe', expr: inner, targetTy: target, loc: expr.l },
        ty: target,
      };
    }
    if (A.isSOp(expr)) {
      checkNoMixedBinops(expr.l, expr.opL, expr.op, expr.left);
      checkNoMixedBinops(expr.l, expr.opL, expr.op, expr.right);
      const op = expr.op;
      if (op === 'opand') {
        const { iexpr: lIr, ty: lTy } = inferExpr(expr.left, ctx, scope, level, ityBool);
        constrainSub(lTy, ityBool, expr.left.l);
        const { iexpr: rIr, ty: rTy } = inferExpr(expr.right, ctx, scope, level, ityBool);
        constrainSub(rTy, ityBool, expr.right.l);
        const falseLit: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: false }, ty: tyBool, loc: expr.l };
        return {
          iexpr: { tag: 'iif', cond: lIr, thenBranch: rIr, elseBranch: falseLit, joinTy: ityBool, loc: expr.l },
          ty: ityBool,
        };
      }
      if (op === 'opor') {
        const { iexpr: lIr, ty: lTy } = inferExpr(expr.left, ctx, scope, level, ityBool);
        constrainSub(lTy, ityBool, expr.left.l);
        const { iexpr: rIr, ty: rTy } = inferExpr(expr.right, ctx, scope, level, ityBool);
        constrainSub(rTy, ityBool, expr.right.l);
        const trueLit: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: true }, ty: tyBool, loc: expr.l };
        return {
          iexpr: { tag: 'iif', cond: lIr, thenBranch: trueLit, elseBranch: rIr, joinTy: ityBool, loc: expr.l },
          ty: ityBool,
        };
      }
      if (op === 'op==') {
        const { iexpr: lIr } = inferExpr(expr.left, ctx, scope, level);
        const { iexpr: rIr } = inferExpr(expr.right, ctx, scope, level);
        return {
          iexpr: {
            tag: 'iprim',
            prim: 'equal-always',
            paramTys: [tyTop, tyTop],
            retTy: tyBool,
            args: [lIr, rIr],
            loc: expr.l,
          },
          ty: ityBool,
        };
      }
      if (op === 'op<>') {
        const { iexpr: lIr } = inferExpr(expr.left, ctx, scope, level);
        const { iexpr: rIr } = inferExpr(expr.right, ctx, scope, level);
        return {
          iexpr: {
            tag: 'iprim',
            prim: 'not-equal-always',
            paramTys: [tyTop, tyTop],
            retTy: tyBool,
            args: [lIr, rIr],
            loc: expr.l,
          },
          ty: ityBool,
        };
      }
      if (op === 'op<=>') {
        const { iexpr: lIr } = inferExpr(expr.left, ctx, scope, level);
        const { iexpr: rIr } = inferExpr(expr.right, ctx, scope, level);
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
        const { iexpr: lIr } = inferExpr(expr.left, ctx, scope, level);
        const { iexpr: rIr } = inferExpr(expr.right, ctx, scope, level);
        return {
          iexpr: {
            tag: 'iprim',
            prim: 'roughly-equal',
            paramTys: [tyTop, tyTop],
            retTy: tyBool,
            args: [lIr, rIr],
            loc: expr.l,
          },
          ty: ityBool,
        };
      }

      const methodDispatchName = OP_METHOD_NAMES[op];
      if (methodDispatchName !== undefined) {
        const { iexpr: lRawIr, ty: lRawTy } = inferExpr(
          expr.left,
          ctx,
          scope,
          level,
          op === 'op+' ? expectedTy : undefined
        );
        const { ir: lUnwrappedIr, ty: lUnwrappedTy } = unwrapMuExpr(lRawIr, lRawTy, expr.l);
        const dl = deref(lUnwrappedTy);
        if (dl.tag === 'data' && adts[dl.adtId].methods.has(methodDispatchName)) {
          return inferAdtMethodProjection(
            lRawIr,
            dl.adtId,
            dl.args,
            adts[dl.adtId].methods.get(methodDispatchName)!,
            undefined,
            [expr.right],
            ctx,
            scope,
            level,
            expr.l,
            expectedTy
          );
        }
        if (dl.tag === 'record') {
          const mf = dl.fields.find((x) => x.name === methodDispatchName);
          if (mf !== undefined) {
            const dmf = deref(mf.ty);
            const isMeth = dmf.tag === 'meth';
            const projTy = isMeth ? ityArrow(dmf.params, dmf.ret) : dmf;
            const projIr: IExpr = {
              tag: 'iget_field',
              expr: lUnwrappedIr,
              recTy: dl,
              field: methodDispatchName,
              resTy: projTy,
              eraseMeth: isMeth,
              loc: expr.l,
            };
            return finishAppOnInferredFn(expr.l, projIr, projTy, [expr.right], ctx, scope, level, expectedTy);
          }
        }

        if (op === 'op-' || op === 'op*' || op === 'op/') {
          constrainSub(lRawTy, ityNum, expr.left.l);
          const { iexpr: rIr, ty: rTy } = inferExpr(expr.right, ctx, scope, level, ityNum);
          constrainSub(rTy, ityNum, expr.right.l);
          const primMap: Record<string, PrimName> = {
            'op-': 'num-sub',
            'op*': 'num-mul',
            'op/': 'num-div',
          };
          return {
            iexpr: {
              tag: 'iprim',
              prim: primMap[op],
              paramTys: [tyNum, tyNum],
              retTy: tyNum,
              args: [lRawIr, rIr],
              loc: expr.l,
            },
            ty: ityNum,
          };
        }
        if (op === 'op+') {
          const { iexpr: rIr, ty: rTy } = inferExpr(expr.right, ctx, scope, level, lRawTy);
          unify(lRawTy, rTy, expr.l);
          const dlResolved = deref(lRawTy);
          if (dlResolved.tag === 'num') {
            return {
              iexpr: { tag: 'iprim', prim: 'num-add', paramTys: [tyNum, tyNum], retTy: tyNum, args: [lRawIr, rIr], loc: expr.l },
              ty: ityNum,
            };
          }
          if (dlResolved.tag === 'str') {
            return {
              iexpr: { tag: 'iprim', prim: 'str-append', paramTys: [tyStr, tyStr], retTy: tyStr, args: [lRawIr, rIr], loc: expr.l },
              ty: ityStr,
            };
          }
          if (dlResolved.tag === 'uvar' && dlResolved.generalizedParamId === undefined) {
            const ovNode: Extract<IExpr, { tag: 'ioverload' }> = {
              tag: 'ioverload',
              op: '+',
              operandTy: dlResolved,
              left: lRawIr,
              right: rIr,
              loc: expr.l,
            };
            overloadNodes.push(ovNode);
            return { iexpr: ovNode, ty: dlResolved };
          }
          throw new StaticTypeError("Operator '+' requires Number, String, or a type with _plus", expr.l);
        }
        if (op === 'op<' || op === 'op<=' || op === 'op>' || op === 'op>=') {
          const { iexpr: rIr, ty: rTy } = inferExpr(expr.right, ctx, scope, level, lRawTy);
          unify(lRawTy, rTy, expr.l);
          const dlResolved = deref(lRawTy);
          const shortOp = op.substring(2) as '<' | '<=' | '>' | '>=';
          if (dlResolved.tag === 'num') {
            const numPrimMap: Record<'<' | '<=' | '>' | '>=', PrimName> = {
              '<': 'num-lt',
              '<=': 'num-le',
              '>': 'num-gt',
              '>=': 'num-ge',
            };
            return {
              iexpr: {
                tag: 'iprim',
                prim: numPrimMap[shortOp],
                paramTys: [tyNum, tyNum],
                retTy: tyBool,
                args: [lRawIr, rIr],
                loc: expr.l,
              },
              ty: ityBool,
            };
          }
          if (dlResolved.tag === 'str') {
            const strPrimMap: Record<'<' | '<=' | '>' | '>=', PrimName> = {
              '<': 'str-lt',
              '<=': 'str-le',
              '>': 'str-gt',
              '>=': 'str-ge',
            };
            return {
              iexpr: {
                tag: 'iprim',
                prim: strPrimMap[shortOp],
                paramTys: [tyStr, tyStr],
                retTy: tyBool,
                args: [lRawIr, rIr],
                loc: expr.l,
              },
              ty: ityBool,
            };
          }
          if (dlResolved.tag === 'uvar' && dlResolved.generalizedParamId === undefined) {
            const ovNode: Extract<IExpr, { tag: 'ioverload' }> = {
              tag: 'ioverload',
              op: shortOp,
              operandTy: dlResolved,
              left: lRawIr,
              right: rIr,
              loc: expr.l,
            };
            overloadNodes.push(ovNode);
            return { iexpr: ovNode, ty: ityBool };
          }
          throw new StaticTypeError(
            `Operator '${shortOp}' requires both operands to be Number or both to be String`,
            expr.l
          );
        }
      }
      throw new StaticTypeError(`Unsupported operator '${op}' in Phase 2`, expr.l);
    }
    if (A.isSIf(expr)) {
      throw new StaticTypeError('if expression requires an else: branch (use when for one-armed conditionals)', expr.l);
    }
    if (A.isSIfElse(expr)) {
      return inferBranches(expr.l, expr.branches, expr._else, ctx, scope, level, expectedTy);
    }
    if (A.isSIfPipe(expr)) {
      const noMatchElse: IExpr = {
        tag: 'iraise',
        expr: { tag: 'ilit', lit: { tag: 'str', val: 'ask: no matching branch' }, ty: tyStr, loc: expr.l },
        loc: expr.l,
      };
      return inferBranchesWithIElse(expr.l, expr.branches, noMatchElse, ityBot, ctx, scope, level, expectedTy);
    }
    if (A.isSIfPipeElse(expr)) {
      return inferBranches(expr.l, expr.branches, expr._else, ctx, scope, level, expectedTy);
    }
    if (A.isSWhen(expr)) {
      const { iexpr: condIr, ty: condTy } = inferExpr(expr.test, ctx, scope, level, ityBool);
      constrainSub(condTy, ityBool, expr.test.l);
      const { iexpr: bodyIr } = inferExpr(expr.block, ctx, scope, level);
      const nothingIr: IExpr = { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc: expr.l };
      const thenSeq: IExpr = { tag: 'iseq', first: bodyIr, second: nothingIr, loc: expr.l };
      return {
        iexpr: { tag: 'iif', cond: condIr, thenBranch: thenSeq, elseBranch: nothingIr, joinTy: ityNothing, loc: expr.l },
        ty: ityNothing,
      };
    }
    if (A.isSApp(expr)) {
      const fnUnwrapped = unwrapParens(expr._fun);
      if (A.isSId(fnUnwrapped) && !A.isSUnderscore(fnUnwrapped.id)) {
        const bEntry = isUnshadowedBuiltin(fnUnwrapped.id.toname(), ctx, scope);
        if (bEntry !== undefined) {
          return inferBuiltinCall(expr.l, fnUnwrapped.id.toname(), bEntry, expr.args, ctx, scope, level);
        }
      }
      if (A.isSDot(fnUnwrapped)) {
        return inferDotAccess(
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
          const explicitTyArgs = fnUnwrapped.params.map((p) => resolveAnn(p, scope, level, ctx, false, false));
          return inferDotAccess(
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
      const { iexpr: fnIr, ty: fnTy } = inferExpr(expr._fun, ctx, scope, level);
      return finishAppOnInferredFn(expr.l, fnIr, fnTy, expr.args, ctx, scope, level, expectedTy);
    }

    throw new StaticTypeError(`Unsupported construct '${expr.$name}' in Static Pyret Phase 2`, (expr as any).l ?? dummyLoc);
  }

  function inferBuiltinCall(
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
      case 'const-rough':
        throw new StaticTypeError(`Cannot call non-function builtin '${name}'`, loc);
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
          const { iexpr: aIr, ty: aTy } = inferExpr(args[i], ctx, scope, level, pITy);
          constrainSub(aTy, pITy, args[i].l);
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
      case 'raise': {
        if (args.length !== 1) {
          throw new StaticTypeError(`Builtin 'raise' expects 1 argument, got ${args.length}`, loc);
        }
        const { iexpr: aIr } = inferExpr(args[0], ctx, scope, level);
        return {
          iexpr: { tag: 'iraise', expr: aIr, loc },
          ty: ityBot,
        };
      }
      case 'print': {
        if (args.length !== 1) {
          throw new StaticTypeError(`Builtin '${name}' expects 1 argument, got ${args.length}`, loc);
        }
        const { iexpr: aIr, ty: aTy } = inferExpr(args[0], ctx, scope, level);
        const bvar0: IExpr = { tag: 'ibvar', idx: 0, ty: aTy, loc };
        const printPrim: IExpr = {
          tag: 'iprim',
          prim: 'print-val',
          paramTys: [tyTop],
          retTy: tyNothing,
          args: [bvar0],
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
      case 'negate': {
        if (args.length !== 1) {
          throw new StaticTypeError(`Builtin 'negate' expects 1 argument, got ${args.length}`, loc);
        }
        const { iexpr: aIr, ty: aTy } = inferExpr(args[0], ctx, scope, level, ityNum);
        constrainSub(aTy, ityNum, args[0].l);
        const zeroLit: IExpr = {
          tag: 'ilit',
          lit: { tag: 'num', val: { tag: 'exact', num: 0n, den: 1n } },
          ty: tyNum,
          loc,
        };
        return {
          iexpr: {
            tag: 'iprim',
            prim: 'num-sub',
            paramTys: [tyNum, tyNum],
            retTy: tyNum,
            args: [zeroLit, aIr],
            loc,
          },
          ty: ityNum,
        };
      }
      case 'within': {
        if (args.length !== 1) {
          throw new StaticTypeError(`Builtin '${name}' expects 1 tolerance argument, got ${args.length}`, loc);
        }
        const { iexpr: tolIr, ty: tolTy } = inferExpr(args[0], ctx, scope, level, ityNum);
        constrainSub(tolTy, ityNum, args[0].l);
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
    }
  }

  function inferBranches(
    loc: Loc,
    branches: readonly (A.IfBranch | A.IfPipeBranch)[],
    elseAst: A.Expr,
    ctx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number,
    expectedTy?: ITy
  ): { iexpr: IExpr; ty: ITy } {
    const { iexpr: elseIr, ty: elseTy } = inferExpr(elseAst, ctx, scope, level, expectedTy);
    return inferBranchesWithIElse(loc, branches, elseIr, elseTy, ctx, scope, level, expectedTy);
  }

  function inferBranchesWithIElse(
    loc: Loc,
    branches: readonly (A.IfBranch | A.IfPipeBranch)[],
    elseIr: IExpr,
    elseTy: ITy,
    ctx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number,
    expectedTy?: ITy
  ): { iexpr: IExpr; ty: ITy } {
    if (branches.length === 0) {
      throw new StaticTypeError('Conditional requires at least one branch', loc);
    }
    const elabBranches: { condIr: IExpr; bodyIr: IExpr; bodyTy: ITy; loc: Loc }[] = [];
    for (const br of branches) {
      const { iexpr: condIr, ty: condTy } = inferExpr(br.test, ctx, scope, level, ityBool);
      constrainSub(condTy, ityBool, br.test.l);
      const { iexpr: bodyIr, ty: bodyTy } = inferExpr(br.body, ctx, scope, level, expectedTy);
      elabBranches.push({ condIr, bodyIr, bodyTy, loc: br.l });
    }
    let accIr = elseIr;
    let accTy = elseTy;
    for (let i = elabBranches.length - 1; i >= 0; i--) {
      const b = elabBranches[i];
      const joined = joinInferTypes(b.bodyTy, accTy, b.loc);
      accIr = { tag: 'iif', cond: b.condIr, thenBranch: b.bodyIr, elseBranch: accIr, joinTy: joined, loc: b.loc };
      accTy = joined;
    }
    return { iexpr: accIr, ty: accTy };
  }

  function addExactDef(name: string, ty: Ty, body: Expr, paramIds: readonly number[], bodyITy: ITy, loc: Loc): number {
    const idx = pendingDefs.length;
    pendingDefs.push({
      name,
      tyParamIds: paramIds,
      kind: { tag: 'exact-ir', ty, body },
      scheme: { paramIds, bodyTy: bodyITy },
      loc,
    });
    return idx;
  }

  function elaborateSData(
    stmt: A.SData,
    scope: ScopeEnv,
    level: number,
    ctx: readonly LocalEntry[],
    localModuleExports?: ModuleExports
  ): void {
    if (stmt.mixins.length > 0) {
      throw new StaticTypeError('data deriving/mixins are not supported in Phase 2', stmt.l);
    }
    if (stmt._check !== undefined) {
      throw new StaticTypeError('where: blocks on data are not supported in Phase 2', stmt._checkLoc ?? stmt.l);
    }
    const adtId = adts.length;
    const { nextScope: adtScope, paramIds: adtParamIds } = withTypeParams(stmt.params, scope);
    const k = adtParamIds.length;
    const meta: AdtMeta = {
      adtId,
      name: stmt.name,
      paramIds: adtParamIds,
      variances: new Array(k).fill('bivar'),
      variants: [],
      variantFieldITys: [],
      methods: new Map(),
      isAdtDefIdx: -1,
      variantCtorDefIdxs: [],
      variantPredDefIdxs: [],
    };
    adts.push(meta);
    scope.types.set(stmt.name, { kind: 'adt', adtId });
    if (localModuleExports) {
      localModuleExports.types.set(stmt.name, { kind: 'adt', adtId });
      localModuleExports.adts.set(stmt.name, adtId);
    }

    const isAdtName = A.makeCheckerName(stmt.name);
    const isAdtIdx = addExactDef(
      isAdtName,
      tyArrow([tyTop], tyBool),
      {
        tag: 'lam',
        params: [tyTop],
        body: { tag: 'is-adt', adtId, expr: { tag: 'bvar', idx: 0, loc: stmt.l }, loc: stmt.l },
        loc: stmt.l,
      },
      [],
      ityArrow([ityTop], ityBool),
      stmt.l
    );
    meta.isAdtDefIdx = isAdtIdx;
    const isAdtRef: GlobalValRef = {
      kind: 'def',
      defIdx: isAdtIdx,
      scheme: pendingDefs[isAdtIdx].scheme,
    };
    scope.values.set(isAdtName, isAdtRef);
    if (localModuleExports) localModuleExports.values.set(isAdtName, isAdtRef);

    const seenVariants = new Set<string>();
    const rawVariantFieldTysForVariance: Ty[] = [];

    for (let vIdx = 0; vIdx < stmt.variants.length; vIdx++) {
      const v = stmt.variants[vIdx];
      if (seenVariants.has(v.name)) {
        throw new StaticTypeError(`Duplicate variant '${v.name}' in data '${stmt.name}'`, v.l);
      }
      seenVariants.add(v.name);
      const isPredName = A.makeCheckerName(v.name);
      const predIdx = addExactDef(
        isPredName,
        tyArrow([tyTop], tyBool),
        {
          tag: 'lam',
          params: [tyTop],
          body: {
            tag: 'is-variant',
            adtId,
            varIdx: vIdx,
            expr: { tag: 'bvar', idx: 0, loc: v.l },
            loc: v.l,
          },
          loc: v.l,
        },
        [],
        ityArrow([ityTop], ityBool),
        v.l
      );
      meta.variantPredDefIdxs.push(predIdx);
      const predRef: GlobalValRef = {
        kind: 'def',
        defIdx: predIdx,
        scheme: pendingDefs[predIdx].scheme,
      };
      scope.values.set(isPredName, predRef);
      if (localModuleExports) localModuleExports.values.set(isPredName, predRef);
    }

    for (let vIdx = 0; vIdx < stmt.variants.length; vIdx++) {
      const v = stmt.variants[vIdx];
      if (A.isSSingletonVariant(v)) {
        meta.variantFieldITys.push([]);
        meta.variants.push({ name: v.name, isSingleton: true, fields: [] });
      } else {
        const seenFields = new Set<string>();
        const fieldITys: IRecordField[] = [];
        const fieldConcrete: RecordFieldTy[] = [];
        for (const m of v.members) {
          if (A.isSMutable(m.memberType)) {
            throw new StaticTypeError('Mutable ref fields in data are not supported until Phase 4', m.l);
          }
          if (!A.isSBind(m.bind) || A.isSUnderscore(m.bind.id)) {
            throw new StaticTypeError(`Variant '${v.name}' fields must be named identifiers`, m.l);
          }
          const fnm = m.bind.id.toname();
          if (seenFields.has(fnm)) {
            throw new StaticTypeError(`Duplicate field '${fnm}' in variant '${v.name}'`, m.l);
          }
          seenFields.add(fnm);
          const fITy = A.isABlank(m.bind.ann)
            ? ityTop
            : resolveAnn(m.bind.ann, adtScope, level, ctx, false, false);
          fieldITys.push({ name: fnm, ty: fITy });
          const fConcrete = zonkTy(fITy, adtParamIds);
          if (!noSurfaceMeth(fConcrete)) {
            throw new StaticTypeError('Bare method types cannot appear directly in ADT variant fields', m.l);
          }
          fieldConcrete.push({ name: fnm, ty: fConcrete });
          rawVariantFieldTysForVariance.push(fConcrete);
        }
        meta.variantFieldITys.push(fieldITys);
        meta.variants.push({ name: v.name, isSingleton: false, fields: fieldConcrete });
      }
    }

    const knownAdtDecls: AdtDecl[] = adts.map((am) => ({
      name: am.name,
      variances: am.variances,
      variants: am.variants,
    }));
    const computedVars = computeAdtVariances(adtId, k, rawVariantFieldTysForVariance, knownAdtDecls);
    meta.variances = computedVars;

    const updateRecursiveAdtVariance = (t: Ty): Ty => {
      switch (t.tag) {
        case 'num':
        case 'str':
        case 'bool':
        case 'nothing':
        case 'top':
        case 'bot':
        case 'tvar':
          return t;
        case 'arrow':
          return tyArrow(t.params.map(updateRecursiveAdtVariance), updateRecursiveAdtVariance(t.ret));
        case 'meth':
          return tyMeth(
            updateRecursiveAdtVariance(t.selfTy),
            t.params.map(updateRecursiveAdtVariance),
            updateRecursiveAdtVariance(t.ret)
          );
        case 'forall':
          return tyForall(updateRecursiveAdtVariance(t.body));
        case 'mu':
          return tyMu(updateRecursiveAdtVariance(t.body));
        case 'tuple':
          return tyTuple(t.elems.map(updateRecursiveAdtVariance));
        case 'record':
          return tyRecord(t.fields.map((f) => ({ name: f.name, ty: updateRecursiveAdtVariance(f.ty) })));
        case 'union':
          return tyUnion(updateRecursiveAdtVariance(t.left), updateRecursiveAdtVariance(t.right));
        case 'data':
          return tyData(
            t.adtId,
            t.args.map((a, idx) => ({
              variance: t.adtId === adtId ? computedVars[idx] : a.variance,
              ty: updateRecursiveAdtVariance(a.ty),
            }))
          );
      }
    };

    const updateRecursiveITyVariance = (t: ITy): ITy => {
      const d = deref(t);
      switch (d.tag) {
        case 'data':
          return ityData(
            d.adtId,
            d.args.map((a, idx) => ({
              variance: d.adtId === adtId ? computedVars[idx] : a.variance,
              ty: updateRecursiveITyVariance(a.ty),
            }))
          );
        case 'arrow':
          return ityArrow(d.params.map(updateRecursiveITyVariance), updateRecursiveITyVariance(d.ret));
        case 'meth':
          return ityMeth(
            updateRecursiveITyVariance(d.selfTy),
            d.params.map(updateRecursiveITyVariance),
            updateRecursiveITyVariance(d.ret)
          );
        case 'tuple':
          return ityTuple(d.elems.map(updateRecursiveITyVariance));
        case 'record':
          return ityRecord(d.fields.map((f) => ({ name: f.name, ty: updateRecursiveITyVariance(f.ty) })));
        case 'union':
          return ityUnion(updateRecursiveITyVariance(d.left), updateRecursiveITyVariance(d.right));
        default:
          return d;
      }
    };

    meta.variants = meta.variants.map((vd) => ({
      name: vd.name,
      isSingleton: vd.isSingleton,
      fields: vd.fields.map((f) => ({ name: f.name, ty: updateRecursiveAdtVariance(f.ty) })),
    }));
    meta.variantFieldITys = meta.variantFieldITys.map((vfs) =>
      vfs.map((f) => ({ name: f.name, ty: updateRecursiveITyVariance(f.ty) }))
    );

    const adtSkolems: ITy[] = adtParamIds.map((pid, idx) => ({
      tag: 'skolem',
      id: pid,
      name: stmt.params[idx].toname(),
    }));
    const selfAdtITy = makeAdtITy(adtId, adtSkolems);

    const ctorTyArgsInForall = Array.from({ length: k }, (_, i) => tyVar(k - 1 - i));
    const ctorDataTyInForall = tyData(
      adtId,
      computedVars.map((vr, i) => ({ variance: vr, ty: ctorTyArgsInForall[i] }))
    );

    for (let vIdx = 0; vIdx < stmt.variants.length; vIdx++) {
      const vd = meta.variants[vIdx];
      const vfITys = meta.variantFieldITys[vIdx];
      const vAst = stmt.variants[vIdx];
      let ctorExpr: Expr;
      let ctorTy: Ty;
      let ctorBodyITy: ITy;

      if (vd.isSingleton) {
        let inner: Expr = {
          tag: 'adt-ctor',
          adtId,
          varIdx: vIdx,
          tyArgs: ctorTyArgsInForall,
          allocId: 0,
          args: [],
          loc: vAst.l,
        };
        for (let i = 0; i < k; i++) {
          inner = { tag: 'ty-lam', body: inner, loc: vAst.l };
        }
        ctorExpr = inner;
        ctorTy = wrapForall(k, ctorDataTyInForall);
        ctorBodyITy = selfAdtITy;
      } else {
        const instFieldTys = vd.fields.map((f) => substTyList(ctorTyArgsInForall, f.ty));
        const bvarArgs: Expr[] = instFieldTys.map((_, i) => ({ tag: 'bvar', idx: i, loc: vAst.l }));
        let inner: Expr = {
          tag: 'lam',
          params: instFieldTys,
          body: {
            tag: 'adt-ctor',
            adtId,
            varIdx: vIdx,
            tyArgs: ctorTyArgsInForall,
            allocId: undefined,
            args: bvarArgs,
            loc: vAst.l,
          },
          loc: vAst.l,
        };
        for (let i = 0; i < k; i++) {
          inner = { tag: 'ty-lam', body: inner, loc: vAst.l };
        }
        ctorExpr = inner;
        ctorTy = wrapForall(k, tyArrow(instFieldTys, ctorDataTyInForall));
        ctorBodyITy = ityArrow(vfITys.map((f) => f.ty), selfAdtITy);
      }

      const cIdx = addExactDef(vd.name, ctorTy, ctorExpr, adtParamIds, ctorBodyITy, vAst.l);
      meta.variantCtorDefIdxs.push(cIdx);
      const cRef: GlobalValRef = {
        kind: 'def',
        defIdx: cIdx,
        scheme: pendingDefs[cIdx].scheme,
      };
      scope.values.set(vd.name, cRef);
      if (localModuleExports) localModuleExports.values.set(vd.name, cRef);
    }

    const allMethodNames: string[] = [];
    const sharedByName = new Map<string, A.SMethodField>();
    const withByVariantAndName: Map<string, A.SMethodField>[] = stmt.variants.map(() => new Map());

    for (let vIdx = 0; vIdx < stmt.variants.length; vIdx++) {
      const v = stmt.variants[vIdx];
      for (const m of v.withMembers) {
        if (!A.isSMethodField(m)) {
          throw new StaticTypeError('Only method members are supported in with: blocks in Phase 2', m.l);
        }
        if (m.args.length < 1) {
          throw new StaticTypeError(`Method '${m.name}' must declare at least a 'self' parameter`, m.l);
        }
        if (withByVariantAndName[vIdx].has(m.name)) {
          throw new StaticTypeError(`Duplicate method '${m.name}' on variant '${v.name}'`, m.l);
        }
        withByVariantAndName[vIdx].set(m.name, m);
        if (!allMethodNames.includes(m.name)) allMethodNames.push(m.name);
      }
    }
    for (const m of stmt.sharedMembers) {
      if (!A.isSMethodField(m)) {
        throw new StaticTypeError('Only method members are supported in sharing: blocks in Phase 2', m.l);
      }
      if (m.args.length < 1) {
        throw new StaticTypeError(`Method '${m.name}' must declare at least a 'self' parameter`, m.l);
      }
      if (sharedByName.has(m.name)) {
        throw new StaticTypeError(`Duplicate method '${m.name}' in sharing:`, m.l);
      }
      sharedByName.set(m.name, m);
      if (!allMethodNames.includes(m.name)) allMethodNames.push(m.name);
    }

    const methodBuildSpecs: {
      mName: string;
      defIdx: number;
      methodParamIds: number[];
      canonicalScope: ScopeEnv;
      paramTys: ITy[];
      retTy: ITy;
      repMethod: A.SMethodField;
    }[] = [];

    for (const mName of allMethodNames) {
      const rep =
        sharedByName.get(mName) ??
        withByVariantAndName.find((mp) => mp.has(mName))!.get(mName)!;
      const { nextScope: mScope, paramIds: mParamIds } = withTypeParams(rep.params, adtScope);
      const nonSelfBinds = rep.args.slice(1);
      const paramOnlyTys = nonSelfBinds.map((b) => resolvePatternType(b, mScope, level + 1, []));
      const retTy = A.isABlank(rep.ann)
        ? freshUVar(level + 1)
        : resolveAnn(rep.ann, mScope, level + 1, [], false, true);
      const fullParamTys = [selfAdtITy, ...paramOnlyTys];
      const allIds = [...adtParamIds, ...mParamIds];
      const arrowITy = ityArrow(fullParamTys, retTy);
      const defIdx = pendingDefs.length;
      pendingDefs.push({
        name: `${stmt.name}.${mName}`,
        tyParamIds: allIds,
        kind: { tag: 'fun', paramTys: fullParamTys, retTy },
        scheme: { paramIds: allIds, bodyTy: arrowITy },
        loc: rep.l,
      });
      meta.methods.set(mName, {
        name: mName,
        defIdx,
        adtParamIds,
        methodParamIds: mParamIds,
        paramTys: fullParamTys,
        retTy,
      });
      methodBuildSpecs.push({
        mName,
        defIdx,
        methodParamIds: mParamIds,
        canonicalScope: mScope,
        paramTys: fullParamTys,
        retTy,
        repMethod: rep,
      });
    }

    for (const spec of methodBuildSpecs) {
      const { mName, defIdx, methodParamIds, paramTys, retTy, repMethod } = spec;
      const hasAnyVariantOverride = withByVariantAndName.some((mp) => mp.has(mName));
      const sharedImpl = sharedByName.get(mName);

      const inferOneMethodBody = (
        impl: A.SMethodField,
        extraInnerFieldCount: number
      ): IExpr => {
        if (impl.params.length !== methodParamIds.length) {
          throw new StaticTypeError(
            `Method '${mName}' type parameter count mismatch across variants`,
            impl.l
          );
        }
        if (impl.args.length !== paramTys.length) {
          throw new StaticTypeError(
            `Method '${mName}' parameter count mismatch across variants`,
            impl.l
          );
        }
        const implTypeMap = new Map(adtScope.typeParams);
        for (let i = 0; i < impl.params.length; i++) {
          implTypeMap.set(impl.params[i].toname(), {
            tag: 'skolem',
            id: methodParamIds[i],
            name: impl.params[i].toname(),
          });
        }
        const implScope: ScopeEnv = {
          values: adtScope.values,
          types: adtScope.types,
          typeParams: implTypeMap,
          modules: adtScope.modules,
        };

        const dummyVariantEntries: LocalEntry[] = Array.from(
          { length: extraInnerFieldCount },
          () => ({ name: null, scheme: { paramIds: [], bodyTy: ityTop }, shadowedInFrame: false })
        );
        const lamEntries: LocalEntry[] = [];
        const destructOps: DestructOp[] = [];
        const frameNames = new Map<string, boolean>();

        for (let i = 0; i < impl.args.length; i++) {
          const b = impl.args[i];
          const expectedPTy = paramTys[i];
          const resolvedPTy = resolvePatternType(b, implScope, level + 1, [], expectedPTy);
          constrainSub(expectedPTy, resolvedPTy, b.l);
          if (A.isSBind(b)) {
            const nm = A.isSUnderscore(b.id) ? null : b.id.toname();
            if (nm !== null) {
              for (let j = 0; j < lamEntries.length; j++) {
                if (lamEntries[j].name === nm && !lamEntries[j].shadowedInFrame) {
                  if (!b.shadows) {
                    throw new StaticTypeError(`Duplicate parameter '${nm}' without shadow`, b.l);
                  }
                  lamEntries[j].shadowedInFrame = true;
                }
              }
              frameNames.set(nm, true);
            }
            lamEntries.push({
              name: nm,
              scheme: { paramIds: [], bodyTy: expectedPTy },
              shadowedInFrame: false,
            });
          } else {
            lamEntries.push({
              name: null,
              scheme: { paramIds: [], bodyTy: expectedPTy },
              shadowedInFrame: false,
            });
            const slotIdx = extraInnerFieldCount + i;
            planDestructuringFromSlot(
              b,
              (added) => added + slotIdx,
              expectedPTy,
              destructOps,
              frameNames
            );
          }
        }

        const baseCtx = [...dummyVariantEntries, ...lamEntries];
        if (!A.isABlank(impl.ann)) {
          const implRet = resolveAnn(impl.ann, implScope, level + 1, baseCtx, false, true);
          constrainSub(implRet, retTy, impl.l);
        }
        const { iexpr: bIr, ty: bTy } = applyDestructOps(baseCtx, destructOps, (innerCtx) =>
          inferExpr(impl.body, innerCtx, implScope, level + 1, retTy)
        );
        constrainSub(bTy, retTy, impl.l);
        return bIr;
      };

      let finalBodyIr: IExpr;
      if (!hasAnyVariantOverride && sharedImpl !== undefined) {
        finalBodyIr = inferOneMethodBody(sharedImpl, 0);
      } else {
        const branches: ICasesBranch[] = [];
        for (let vIdx = 0; vIdx < stmt.variants.length; vIdx++) {
          const vImpl = withByVariantAndName[vIdx].get(mName);
          if (vImpl !== undefined) {
            const fCount = meta.variants[vIdx].fields.length;
            branches.push({
              varIdx: vIdx,
              body: inferOneMethodBody(vImpl, fCount),
            });
          }
        }
        const allCovered = branches.length === stmt.variants.length;
        let elseBr: IExpr | undefined = undefined;
        if (!allCovered) {
          if (sharedImpl !== undefined) {
            elseBr = inferOneMethodBody(sharedImpl, 0);
          } else {
            elseBr = {
              tag: 'iraise',
              expr: {
                tag: 'ilit',
                lit: { tag: 'str', val: `method '${mName}' not found` },
                ty: tyStr,
                loc: repMethod.l,
              },
              loc: repMethod.l,
            };
          }
        }
        finalBodyIr = {
          tag: 'icases',
          adtId,
          tyArgs: adtSkolems,
          scrutExpectedTy: selfAdtITy,
          retTy,
          scrut: { tag: 'ibvar', idx: 0, ty: selfAdtITy, loc: repMethod.l },
          branches,
          elseBranch: elseBr,
          loc: repMethod.l,
        };
      }

      const def = pendingDefs[defIdx];
      if (def.kind.tag === 'fun') {
        def.kind.body = finalBodyIr;
      }
      defaultDirectionalAndGeneralize([def.scheme.bodyTy], level, [], false);
    }
  }

  function resolveImportModuleName(impType: A.ImportType, loc: Loc): string {
    if (A.isSConstImport(impType)) {
      return impType.mod;
    }
    throw new StaticTypeError('Only built-in static-trove module imports are supported in Phase 2', loc);
  }

  function mergeModuleIntoScope(mod: ModuleExports, scope: ScopeEnv, localExports?: ModuleExports): void {
    for (const [k, v] of mod.values) {
      scope.values.set(k, v);
      if (localExports) localExports.values.set(k, v);
    }
    for (const [k, t] of mod.types) {
      scope.types.set(k, t);
      if (localExports) localExports.types.set(k, t);
    }
    if (localExports) {
      for (const [k, a] of mod.adts) {
        localExports.adts.set(k, a);
      }
    }
  }

  function processImportStmt(imp: A.Import, scope: ScopeEnv, localExports?: ModuleExports): void {
    if (A.isSInclude(imp)) {
      const modName = resolveImportModuleName(imp.mod, imp.l);
      if (modName === 'global') return;
      const mod = compileTroveModule(modName, imp.l);
      mergeModuleIntoScope(mod, scope, localExports);
      return;
    }
    if (A.isSImport(imp)) {
      const modName = resolveImportModuleName(imp.file, imp.l);
      if (modName === 'global') return;
      const mod = compileTroveModule(modName, imp.l);
      scope.modules.set(imp.name.toname(), mod);
      return;
    }
    if (A.isSImportTypes(imp)) {
      const modName = resolveImportModuleName(imp.file, imp.l);
      if (modName === 'global') return;
      const mod = compileTroveModule(modName, imp.l);
      scope.modules.set(imp.name.toname(), mod);
      scope.modules.set(imp.types.toname(), mod);
      return;
    }
    if (A.isSImportFields(imp)) {
      const modName = resolveImportModuleName(imp.file, imp.l);
      const mod = compileTroveModule(modName, imp.l);
      for (const f of imp.fields) {
        const fnm = f.toname();
        const v = mod.values.get(fnm);
        if (!v) {
          throw new StaticTypeError(`Module '${modName}' does not provide '${fnm}'`, (f as any).l ?? imp.l);
        }
        scope.values.set(fnm, v);
      }
      return;
    }
    if (A.isSIncludeFrom(imp)) {
      if (imp.mod.length !== 1) {
        throw new StaticTypeError('Nested module paths in include from are not supported in Phase 2', imp.l);
      }
      const modAlias = imp.mod[0].toname();
      const mod = scope.modules.get(modAlias);
      if (!mod) {
        throw new StaticTypeError(`Unknown module '${modAlias}' in include from`, imp.l);
      }
      for (const sp of imp.specs) {
        if (A.isSIncludeName(sp) && A.isSModuleRef(sp.nameSpec) && sp.nameSpec.path.length === 1) {
          const orig = sp.nameSpec.path[0].toname();
          const target = sp.nameSpec.asName ? sp.nameSpec.asName.toname() : orig;
          const v = mod.values.get(orig);
          if (!v) throw new StaticTypeError(`Module '${modAlias}' does not provide '${orig}'`, sp.l);
          scope.values.set(target, v);
        } else if (A.isSIncludeType(sp) && A.isSModuleRef(sp.nameSpec) && sp.nameSpec.path.length === 1) {
          const orig = sp.nameSpec.path[0].toname();
          const target = sp.nameSpec.asName ? sp.nameSpec.asName.toname() : orig;
          const t = mod.types.get(orig);
          if (!t) throw new StaticTypeError(`Module '${modAlias}' does not provide type '${orig}'`, sp.l);
          scope.types.set(target, t);
        } else if (A.isSIncludeData(sp) && A.isSModuleRef(sp.nameSpec) && sp.nameSpec.path.length === 1) {
          const orig = sp.nameSpec.path[0].toname();
          const target = sp.nameSpec.asName ? sp.nameSpec.asName.toname() : orig;
          const aId = mod.adts.get(orig);
          if (aId === undefined) throw new StaticTypeError(`Module '${modAlias}' does not provide data '${orig}'`, sp.l);
          scope.types.set(target, { kind: 'adt', adtId: aId });
          const hiddenSet = new Set(sp.hidden.map((h) => h.toname()));
          const meta = adts[aId];
          const isAdtNm = A.makeCheckerName(meta.name);
          if (!hiddenSet.has(isAdtNm) && mod.values.has(isAdtNm)) {
            scope.values.set(isAdtNm, mod.values.get(isAdtNm)!);
          }
          for (const vd of meta.variants) {
            if (!hiddenSet.has(vd.name) && mod.values.has(vd.name)) {
              scope.values.set(vd.name, mod.values.get(vd.name)!);
            }
            const vp = A.makeCheckerName(vd.name);
            if (!hiddenSet.has(vp) && mod.values.has(vp)) {
              scope.values.set(vp, mod.values.get(vp)!);
            }
          }
        } else {
          throw new StaticTypeError('Unsupported include-from specification in Phase 2', sp.l);
        }
      }
      return;
    }
  }

  function compileTroveModule(modName: string, errLoc: Loc): ModuleExports {
    const existing = compiledTroveModules.get(modName);
    if (existing !== undefined) return existing;
    if (!isStaticTroveModule(modName)) {
      throw new StaticTypeError(`Unknown module '${modName}' in Static Pyret Phase 2`, errLoc);
    }
    if (compilingTroveSet.has(modName)) {
      throw new StaticTypeError(`Cyclic static-trove module dependency involving '${modName}'`, errLoc);
    }
    compilingTroveSet.add(modName);
    const modProg = getParsedTroveProgram(modName);
    const modScope: ScopeEnv = {
      values: new Map(),
      types: new Map(),
      typeParams: new Map(),
      modules: new Map(),
    };
    const modExports: ModuleExports = {
      values: new Map(),
      types: new Map(),
      adts: new Map(),
    };
    for (const imp of modProg.imports) {
      processImportStmt(imp, modScope, undefined);
    }
    const stmts = A.isSBlock(modProg.block) ? modProg.block.stmts : [modProg.block];
    inferBlock(modProg.l, stmts, [], modScope, 0, true, modExports);
    for (const imp of modProg.imports) {
      if (A.isSInclude(imp)) {
        const incName = resolveImportModuleName(imp.mod, imp.l);
        if (incName !== 'global') {
          const incMod = compiledTroveModules.get(incName)!;
          for (const [k, v] of incMod.values) {
            if (!modExports.values.has(k)) modExports.values.set(k, v);
          }
          for (const [k, t] of incMod.types) {
            if (!modExports.types.has(k)) modExports.types.set(k, t);
          }
          for (const [k, a] of incMod.adts) {
            if (!modExports.adts.has(k)) modExports.adts.set(k, a);
          }
        }
      }
    }
    compilingTroveSet.delete(modName);
    compiledTroveModules.set(modName, modExports);
    return modExports;
  }

  function inferBlock(
    blockLoc: Loc,
    stmts: readonly A.Expr[],
    ctx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number,
    isTopLevel: boolean,
    moduleExports?: ModuleExports,
    expectedTy?: ITy
  ): { iexpr: IExpr; ty: ITy } {
    const pendingContracts = new Map<string, { paramIds: number[]; ty: ITy; loc: Loc }>();

    function step(
      idx: number,
      curCtx: readonly LocalEntry[],
      curScope: ScopeEnv
    ): { iexpr: IExpr; ty: ITy } {
      if (idx >= stmts.length) {
        if (!isTopLevel) {
          throw new StaticTypeError('Block must end with an expression', blockLoc);
        }
        for (const [cName, cInfo] of pendingContracts) {
          throw new StaticTypeError(`Contract for '${cName}' has no matching definition`, cInfo.loc);
        }
        return {
          iexpr: { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc: blockLoc },
          ty: ityNothing,
        };
      }

      const stmt = stmts[idx];

      if (A.isSType(stmt)) {
        if (!isTopLevel && idx === stmts.length - 1) {
          throw new StaticTypeError('Block cannot end with a type definition', stmt.l);
        }
        const nextTypes = new Map(curScope.types);
        const nextScope: ScopeEnv = {
          values: curScope.values,
          types: nextTypes,
          typeParams: curScope.typeParams,
          modules: curScope.modules,
        };
        const { nextScope: aliasScope, paramIds } = withTypeParams(stmt.params, nextScope);
        const resolved = resolveAnn(stmt.ann, aliasScope, level, curCtx, false, false);
        const tb: TypeBinding = { kind: 'alias', paramIds, body: resolved };
        nextTypes.set(stmt.name.toname(), tb);
        if (isTopLevel && moduleExports) {
          moduleExports.types.set(stmt.name.toname(), tb);
        }
        return step(idx + 1, curCtx, nextScope);
      }

      if (A.isSData(stmt)) {
        if (!isTopLevel && idx === stmts.length - 1) {
          throw new StaticTypeError('Block cannot end with a data definition', stmt.l);
        }
        const nextScope: ScopeEnv = {
          values: new Map(curScope.values),
          types: new Map(curScope.types),
          typeParams: curScope.typeParams,
          modules: curScope.modules,
        };
        elaborateSData(stmt, nextScope, level, curCtx, isTopLevel ? moduleExports : undefined);
        return step(idx + 1, curCtx, nextScope);
      }

      if (A.isSContract(stmt) || A.isSFun(stmt)) {
        let scan = idx;
        const groupFuns: A.SFun[] = [];
        const nextScope: ScopeEnv = {
          values: new Map(curScope.values),
          types: new Map(curScope.types),
          typeParams: curScope.typeParams,
          modules: curScope.modules,
        };
        while (scan < stmts.length) {
          const cur = stmts[scan];
          if (A.isSContract(cur)) {
            const { nextScope: cScope, paramIds } = withTypeParams(cur.params, nextScope);
            const cTy = resolveAnn(cur.ann, cScope, level + 1, curCtx, false, true);
            pendingContracts.set(cur.name.toname(), { paramIds, ty: cTy, loc: cur.l });
            scan++;
          } else if (A.isSFun(cur)) {
            groupFuns.push(cur);
            scan++;
          } else {
            break;
          }
        }

        if (groupFuns.length === 0) {
          if (!isTopLevel && scan >= stmts.length) {
            throw new StaticTypeError('Block cannot end with a standalone contract', stmt.l);
          }
          return step(scan, curCtx, nextScope);
        }

        if (!isTopLevel && scan >= stmts.length) {
          throw new StaticTypeError('Block cannot end with a function definition', groupFuns[groupFuns.length - 1].l);
        }

        const seenInGroup = new Set<string>();
        for (const f of groupFuns) {
          if (f._check !== undefined) {
            throw new StaticTypeError('where: blocks are not supported in Phase 2', f._checkLoc ?? f.l);
          }
          if (seenInGroup.has(f.name)) {
            throw new StaticTypeError(`Duplicate function definition '${f.name}' in mutual block`, f.l);
          }
          seenInGroup.add(f.name);
        }

        const sccs = stratifyFunGroupSCCs(groupFuns);
        const groupLevel = level + 1;

        if (isTopLevel && curCtx.length === 0) {
          for (const sccFuns of sccs) {
            const groupSpecs: {
              f: A.SFun;
              defIdx: number;
              fnScope: ScopeEnv;
              explicitParamIds: number[];
              paramTys: ITy[];
              baseParamEntries: LocalEntry[];
              destructOps: DestructOp[];
              retTy: ITy;
              arrowTy: ITy;
            }[] = [];

            for (const f of sccFuns) {
              const { nextScope: fnScope, paramIds: explicitParamIds } = withTypeParams(f.params, nextScope);
              const contract = pendingContracts.get(f.name);
              let expParams: readonly ITy[] | undefined = undefined;
              let expRet: ITy | undefined = undefined;
              let finalExplicitIds = explicitParamIds;
              let finalFnScope = fnScope;

              if (contract !== undefined) {
                pendingContracts.delete(f.name);
                let contractTy = contract.ty;
                if (contract.paramIds.length > 0 && explicitParamIds.length === 0) {
                  finalExplicitIds = contract.paramIds;
                } else if (contract.paramIds.length > 0 && contract.paramIds.length === explicitParamIds.length) {
                  const remap = new Map<number, ITy>();
                  for (let k = 0; k < contract.paramIds.length; k++) {
                    remap.set(contract.paramIds[k], { tag: 'skolem', id: explicitParamIds[k], name: f.params[k].toname() });
                  }
                  contractTy = substSkolemsITy(remap, contract.ty);
                } else if (contract.paramIds.length !== explicitParamIds.length) {
                  throw new StaticTypeError(`Contract type parameter arity mismatch for '${f.name}'`, contract.loc);
                }
                const dc = deref(contractTy);
                if (dc.tag !== 'arrow' || dc.params.length !== f.args.length) {
                  throw new StaticTypeError(
                    `Contract for '${f.name}' must be a function type with ${f.args.length} parameter(s)`,
                    contract.loc
                  );
                }
                expParams = dc.params;
                expRet = dc.ret;
              }

              const { paramTys, baseParamEntries, destructOps } = buildCallableParams(
                f.args,
                finalFnScope,
                groupLevel,
                [],
                expParams
              );
              const retTy = A.isABlank(f.ann)
                ? (expRet ?? freshUVar(groupLevel))
                : resolveAnn(f.ann, finalFnScope, groupLevel, baseParamEntries, false, true);
              if (expRet !== undefined) {
                constrainSub(retTy, expRet, f.l);
              }
              const arrowTy = ityArrow(paramTys, retTy);
              const defIdx = pendingDefs.length;
              const scheme: PolyScheme = { paramIds: finalExplicitIds, bodyTy: arrowTy };
              pendingDefs.push({
                name: f.name,
                tyParamIds: finalExplicitIds,
                kind: { tag: 'fun', paramTys, retTy },
                scheme,
                loc: f.l,
              });
              const gRef: GlobalValRef = { kind: 'def', defIdx, scheme };
              nextScope.values.set(f.name, gRef);
              if (moduleExports) moduleExports.values.set(f.name, gRef);
              groupSpecs.push({
                f,
                defIdx,
                fnScope: finalFnScope,
                explicitParamIds: finalExplicitIds,
                paramTys,
                baseParamEntries,
                destructOps,
                retTy,
                arrowTy,
              });
            }

            for (const gs of groupSpecs) {
              const { iexpr: bIr, ty: bTy } = applyDestructOps(gs.baseParamEntries, gs.destructOps, (innerCtx) =>
                inferExpr(gs.f.body, innerCtx, gs.fnScope, groupLevel, gs.retTy)
              );
              constrainSub(bTy, gs.retTy, gs.f.l);
              const d = pendingDefs[gs.defIdx];
              if (d.kind.tag === 'fun') {
                d.kind.body = bIr;
              }
            }

            if (groupSpecs.length === 1 && groupSpecs[0].explicitParamIds.length === 0) {
              const gs = groupSpecs[0];
              const extraIds = defaultDirectionalAndGeneralize([gs.arrowTy], level, [], true);
              if (extraIds.length > 0) {
                const d = pendingDefs[gs.defIdx];
                d.tyParamIds = extraIds;
                d.scheme = { paramIds: extraIds, bodyTy: gs.arrowTy };
                const updatedRef: GlobalValRef = { kind: 'def', defIdx: gs.defIdx, scheme: d.scheme };
                nextScope.values.set(gs.f.name, updatedRef);
                if (moduleExports) moduleExports.values.set(gs.f.name, updatedRef);
              }
            } else {
              defaultDirectionalAndGeneralize(
                groupSpecs.map((gs) => gs.arrowTy),
                level,
                [],
                false
              );
            }
          }

          return step(scan, curCtx, nextScope);
        } else {
          const stepScc = (sccIdx: number, sccCtx: readonly LocalEntry[]): { iexpr: IExpr; ty: ITy } => {
            if (sccIdx >= sccs.length) {
              return step(scan, sccCtx, nextScope);
            }
            const sccFuns = sccs[sccIdx];
            const specs: {
              f: A.SFun;
              fnScope: ScopeEnv;
              explicitParamIds: number[];
              paramTys: ITy[];
              baseParamEntries: LocalEntry[];
              destructOps: DestructOp[];
              retTy: ITy;
              arrowTy: ITy;
            }[] = [];

            for (const f of sccFuns) {
              const { nextScope: fnScope, paramIds: explicitParamIds } = withTypeParams(f.params, nextScope);
              const contract = pendingContracts.get(f.name);
              let expParams: readonly ITy[] | undefined = undefined;
              let expRet: ITy | undefined = undefined;
              let finalExplicitIds = explicitParamIds;
              if (contract !== undefined) {
                pendingContracts.delete(f.name);
                let contractTy = contract.ty;
                if (contract.paramIds.length > 0 && explicitParamIds.length === 0) {
                  finalExplicitIds = contract.paramIds;
                } else if (contract.paramIds.length > 0 && contract.paramIds.length === explicitParamIds.length) {
                  const remap = new Map<number, ITy>();
                  for (let k = 0; k < contract.paramIds.length; k++) {
                    remap.set(contract.paramIds[k], { tag: 'skolem', id: explicitParamIds[k], name: f.params[k].toname() });
                  }
                  contractTy = substSkolemsITy(remap, contract.ty);
                }
                const dc = deref(contractTy);
                if (dc.tag !== 'arrow' || dc.params.length !== f.args.length) {
                  throw new StaticTypeError(
                    `Contract for '${f.name}' must be a function type with ${f.args.length} parameter(s)`,
                    contract.loc
                  );
                }
                expParams = dc.params;
                expRet = dc.ret;
              }
              const { paramTys, baseParamEntries, destructOps } = buildCallableParams(
                f.args,
                fnScope,
                groupLevel,
                sccCtx,
                expParams
              );
              const retTy = A.isABlank(f.ann)
                ? (expRet ?? freshUVar(groupLevel))
                : resolveAnn(f.ann, fnScope, groupLevel, [...baseParamEntries, ...sccCtx], false, true);
              if (expRet !== undefined) {
                constrainSub(retTy, expRet, f.l);
              }
              const arrowTy = ityArrow(paramTys, retTy);
              specs.push({
                f,
                fnScope,
                explicitParamIds: finalExplicitIds,
                paramTys,
                baseParamEntries,
                destructOps,
                retTy,
                arrowTy,
              });
            }

            const recSelfSigs = specs.map((s) =>
              specs.length === 1 && s.explicitParamIds.length === 0
                ? { tyParamIds: [] as number[], bodyTy: s.arrowTy }
                : undefined
            );
            const recEntries: LocalEntry[] = specs.map((s, rIdx) => ({
              name: s.f.name,
              scheme: { paramIds: s.explicitParamIds, bodyTy: s.arrowTy },
              recSelfSig: recSelfSigs[rIdx],
              shadowedInFrame: false,
            }));
            const bodies: IExpr[] = [];
            for (const s of specs) {
              const fnBaseCtx = [...s.baseParamEntries, ...recEntries, ...sccCtx];
              const { iexpr: bIr, ty: bTy } = applyDestructOps(fnBaseCtx, s.destructOps, (innerCtx) =>
                inferExpr(s.f.body, innerCtx, s.fnScope, groupLevel, s.retTy)
              );
              constrainSub(bTy, s.retTy, s.f.l);
              bodies.push(bIr);
            }

            const sigs: IFixSig[] = [];
            const postRecEntries: LocalEntry[] = [];
            for (let rIdx = 0; rIdx < specs.length; rIdx++) {
              const s = specs[rIdx];
              const canGen = specs.length === 1 && s.explicitParamIds.length === 0;
              const extraIds = defaultDirectionalAndGeneralize([s.arrowTy], level, sccCtx, canGen);
              if (recSelfSigs[rIdx] !== undefined && extraIds.length > 0) {
                recSelfSigs[rIdx]!.tyParamIds = extraIds;
              }
              const allIds = [...s.explicitParamIds, ...extraIds];
              sigs.push({ tyParamIds: allIds, params: s.paramTys, ret: s.retTy });
              postRecEntries.push({
                name: s.f.name,
                scheme: { paramIds: allIds, bodyTy: s.arrowTy },
                shadowedInFrame: false,
              });
            }

            const nextCtx = [...postRecEntries, ...sccCtx];
            const { iexpr: restIr, ty: restTy } = stepScc(sccIdx + 1, nextCtx);
            return {
              iexpr: { tag: 'iletrec', sigs, bodies, body: restIr, loc: sccFuns[0].l },
              ty: restTy,
            };
          };

          return stepScc(0, curCtx);
        }
      }

      if (A.isSLet(stmt)) {
        if (!isTopLevel && idx === stmts.length - 1) {
          throw new StaticTypeError('Block cannot end with a let binding', stmt.l);
        }
        if (A.isSBind(stmt.name)) {
          const nm = A.isSUnderscore(stmt.name.id) ? null : stmt.name.id.toname();
          const rhsLevel = level + 1;
          let boundTy = resolveAnn(stmt.name.ann, curScope, rhsLevel, curCtx, true, true);
          let explicitIds: number[] = [];
          if (nm !== null) {
            const contract = pendingContracts.get(nm);
            if (contract !== undefined) {
              pendingContracts.delete(nm);
              explicitIds = contract.paramIds;
              if (A.isABlank(stmt.name.ann)) {
                boundTy = contract.ty;
              } else {
                unify(boundTy, contract.ty, stmt.l);
              }
            }
          }
          const { iexpr: rawValIr, ty: valTy } = inferExpr(
            stmt.value,
            curCtx,
            curScope,
            rhsLevel,
            hasActiveUVar(boundTy) ? undefined : boundTy
          );
          constrainSub(valTy, boundTy, stmt.l);
          if (explicitIds.length > 0 && !isPolySafeIExpr(rawValIr)) {
            throw new StaticTypeError('Polymorphic let binding must be a syntactic value', stmt.l);
          }
          const canGen = explicitIds.length === 0 && A.isABlank(stmt.name.ann) && isPolySafeIExpr(rawValIr);
          const extraIds = defaultDirectionalAndGeneralize([boundTy], level, curCtx, canGen);
          const allGenIds = [...explicitIds, ...extraIds];

          if (isTopLevel && moduleExports && curCtx.length === 0 && nm !== null) {
            if (rawValIr.tag === 'ilit' && allGenIds.length === 0) {
              const cTy = zonkTy(boundTy, []);
              const defIdx = addExactDef(
                nm,
                cTy,
                { tag: 'lit', lit: rawValIr.lit, loc: stmt.l },
                [],
                boundTy,
                stmt.l
              );
              const gRef: GlobalValRef = { kind: 'def', defIdx, scheme: pendingDefs[defIdx].scheme };
              const nextScope: ScopeEnv = {
                values: new Map(curScope.values),
                types: curScope.types,
                typeParams: curScope.typeParams,
                modules: curScope.modules,
              };
              nextScope.values.set(nm, gRef);
              moduleExports.values.set(nm, gRef);
              return step(idx + 1, curCtx, nextScope);
            }
            let valIr = rawValIr;
            for (let i = allGenIds.length - 1; i >= 0; i--) {
              valIr = { tag: 'itylam', paramId: allGenIds[i], body: valIr, loc: stmt.l };
            }
            const slotTy = wrapForallSkolems(allGenIds, boundTy);
            const tlId = topLets.length;
            topLets.push({ id: tlId, name: nm, ty: slotTy, val: valIr, loc: stmt.l });
            const tlRef: GlobalValRef = { kind: 'toplet', topLetId: tlId, ty: slotTy };
            const nextScope: ScopeEnv = {
              values: new Map(curScope.values),
              types: curScope.types,
              typeParams: curScope.typeParams,
              modules: curScope.modules,
            };
            nextScope.values.set(nm, tlRef);
            moduleExports.values.set(nm, tlRef);
            return step(idx + 1, curCtx, nextScope);
          }

          let valIr = rawValIr;
          for (let i = allGenIds.length - 1; i >= 0; i--) {
            valIr = { tag: 'itylam', paramId: allGenIds[i], body: valIr, loc: stmt.l };
          }
          const slotTy = wrapForallSkolems(allGenIds, boundTy);
          const nextCtx = [
            { name: nm, scheme: { paramIds: allGenIds, bodyTy: boundTy }, shadowedInFrame: false },
            ...curCtx,
          ];
          const { iexpr: restIr, ty: restTy } = step(idx + 1, nextCtx, curScope);
          return {
            iexpr: { tag: 'ilet', ty: slotTy, val: valIr, body: restIr, loc: stmt.l },
            ty: restTy,
          };
        } else {
          const patTy = resolvePatternType(stmt.name, curScope, level, curCtx);
          const { iexpr: valIr, ty: valTy } = inferExpr(
            stmt.value,
            curCtx,
            curScope,
            level,
            hasActiveUVar(patTy) ? undefined : patTy
          );
          constrainSub(valTy, patTy, stmt.l);
          const ops: DestructOp[] = [];
          const frameNames = new Map<string, boolean>();
          planDestructuringFromSlot(stmt.name, (added) => added, patTy, ops, frameNames);
          const ctxWithTmp: LocalEntry[] = [
            { name: null, scheme: { paramIds: [], bodyTy: patTy }, shadowedInFrame: false },
            ...curCtx,
          ];
          const innerRes = applyDestructOps(ctxWithTmp, ops, (innerCtx) =>
            step(idx + 1, innerCtx, curScope)
          );
          return {
            iexpr: { tag: 'ilet', ty: patTy, val: valIr, body: innerRes.iexpr, loc: stmt.l },
            ty: innerRes.ty,
          };
        }
      }

      if (idx === stmts.length - 1) {
        for (const [cName, cInfo] of pendingContracts) {
          throw new StaticTypeError(`Contract for '${cName}' has no matching definition`, cInfo.loc);
        }
        return inferExpr(stmt, curCtx, curScope, level, expectedTy);
      }

      const { iexpr: firstIr } = inferExpr(stmt, curCtx, curScope, level);
      const { iexpr: restIr, ty: restTy } = step(idx + 1, curCtx, curScope);
      return {
        iexpr: { tag: 'iseq', first: firstIr, second: restIr, loc: stmt.l },
        ty: restTy,
      };
    }

    return step(0, ctx, scope);
  }

  const rootScope: ScopeEnv = {
    values: new Map(),
    types: new Map(),
    typeParams: new Map(),
    modules: new Map(),
  };

  if (opts?.noPrelude !== true) {
    const preludeMod = compileTroveModule('prelude', program.l);
    mergeModuleIntoScope(preludeMod, rootScope);
    if (contextName === 'starter2024') {
      const constMod = compileTroveModule('constants', program.l);
      mergeModuleIntoScope(constMod, rootScope);
    }
  }

  for (const imp of program.imports) {
    processImportStmt(imp, rootScope);
  }

  const topBlock = A.isSBlock(program.block) ? program.block.stmts : [program.block];
  const { iexpr: rawMainIExpr, ty: mainITy } = inferBlock(program.l, topBlock, [], rootScope, 0, true);

  for (const ov of overloadNodes) {
    const resolved = deref(ov.operandTy);
    if (resolved.tag !== 'num' && resolved.tag !== 'str') {
      throw new StaticTypeError(
        `Ambiguous or invalid operand type for '${ov.op}': expected Number or String`,
        ov.loc
      );
    }
  }

  const globalCov = new Set<number>();
  const globalContra = new Set<number>();
  for (const d of pendingDefs) {
    collectUVarVariance(d.scheme.bodyTy, 1, globalCov, globalContra);
  }
  for (const tl of topLets) {
    collectUVarVariance(tl.ty, 1, globalCov, globalContra);
  }
  collectUVarVariance(mainITy, 1, globalCov, globalContra);

  for (const uv of allUVars) {
    if (uv.link === undefined && uv.generalizedParamId === undefined && uv.upperBounds.length > 0) {
      let chosen = uv.upperBounds[0];
      for (let i = 1; i < uv.upperBounds.length; i++) {
        constrainSub(chosen, uv.upperBounds[i], dummyLoc);
      }
      const dc = deref(chosen);
      if (dc.tag !== 'uvar') {
        uv.link = dc;
      }
    }
  }

  for (const uv of allUVars) {
    if (uv.link === undefined && uv.generalizedParamId === undefined) {
      const inCov = globalCov.has(uv.id);
      const inContra = globalContra.has(uv.id);
      if (inContra && !inCov) {
        uv.link = ityTop;
      } else if (inCov && !inContra) {
        uv.link = ityBot;
      } else {
        uv.link = ityTop;
      }
    }
  }

  const usedTopLetIds = new Set<number>();
  function markUsedTopLets(ie: IExpr): void {
    switch (ie.tag) {
      case 'itoplet':
        if (!usedTopLetIds.has(ie.topLetId)) {
          usedTopLetIds.add(ie.topLetId);
          markUsedTopLets(topLets[ie.topLetId].val);
        }
        return;
      case 'ilam':
      case 'imeth':
        markUsedTopLets(ie.body);
        return;
      case 'itylam':
        markUsedTopLets(ie.body);
        return;
      case 'ityapp':
      case 'ifold':
      case 'iunfold':
      case 'iget_field':
      case 'iis_adt':
      case 'iis_variant':
      case 'iraise':
      case 'iascribe':
        markUsedTopLets(ie.expr);
        return;
      case 'ituple':
        for (const e of ie.elems) markUsedTopLets(e);
        return;
      case 'ituple_get':
        markUsedTopLets(ie.tup);
        return;
      case 'irecord':
        for (const f of ie.fields) markUsedTopLets(f.expr);
        return;
      case 'iadt_ctor':
      case 'iprim':
        for (const a of ie.args) markUsedTopLets(a);
        return;
      case 'icases':
        markUsedTopLets(ie.scrut);
        for (const br of ie.branches) markUsedTopLets(br.body);
        if (ie.elseBranch) markUsedTopLets(ie.elseBranch);
        return;
      case 'iletrec':
        for (const b of ie.bodies) markUsedTopLets(b);
        markUsedTopLets(ie.body);
        return;
      case 'iapp':
        markUsedTopLets(ie.fn);
        for (const a of ie.args) markUsedTopLets(a);
        return;
      case 'ilet':
        markUsedTopLets(ie.val);
        markUsedTopLets(ie.body);
        return;
      case 'iif':
        markUsedTopLets(ie.cond);
        markUsedTopLets(ie.thenBranch);
        markUsedTopLets(ie.elseBranch);
        return;
      case 'iseq':
        markUsedTopLets(ie.first);
        markUsedTopLets(ie.second);
        return;
      case 'ioverload':
        markUsedTopLets(ie.left);
        markUsedTopLets(ie.right);
        return;
      default:
        return;
    }
  }
  markUsedTopLets(rawMainIExpr);

  const activeTopLets = topLets.filter((tl) => usedTopLetIds.has(tl.id));
  const topLetPosById = new Map<number, number>();
  activeTopLets.forEach((tl, pos) => {
    topLetPosById.set(tl.id, pos);
  });

  function zonkCheck(
    ie: IExpr,
    expected: Ty,
    tyStack: readonly number[],
    valDepth: number,
    activeTopLetCount: number,
    fallbackLoc?: Loc
  ): Expr {
    let { expr, ty } = zonkExpr(ie, tyStack, valDepth, activeTopLetCount);
    if (tyEq(ty, expected)) {
      return expr;
    }
    const loc = expr.loc ?? fallbackLoc;
    if (ty.tag === 'mu' && !isSubtype(ty, expected)) {
      const unfolded = unfoldMu(ty);
      if (isSubtype(unfolded, expected)) {
        expr = { tag: 'unfold', expr, loc };
        ty = unfolded;
        if (tyEq(ty, expected)) {
          return expr;
        }
      }
    }
    if (expected.tag === 'mu' && !isSubtype(ty, expected)) {
      const unfoldedExp = unfoldMu(expected);
      if (isSubtype(ty, unfoldedExp)) {
        const inner: Expr = tyEq(ty, unfoldedExp)
          ? expr
          : expr.tag === 'sub'
            ? { tag: 'sub', expr: expr.expr, ty: unfoldedExp, loc }
            : { tag: 'sub', expr, ty: unfoldedExp, loc };
        return { tag: 'fold', ty: expected, expr: inner, loc };
      }
    }
    if (!isSubtype(ty, expected)) {
      throw new StaticTypeError(
        `Type mismatch: ${formatTy(ty, adts)} is not a subtype of ${formatTy(expected, adts)}`,
        loc ?? dummyLoc
      );
    }
    if (expr.tag === 'sub') {
      return { tag: 'sub', expr: expr.expr, ty: expected, loc };
    }
    return { tag: 'sub', expr, ty: expected, loc };
  }

  function zonkExpr(
    ie: IExpr,
    tyStack: readonly number[],
    valDepth: number,
    activeTopLetCount: number
  ): { expr: Expr; ty: Ty } {
    switch (ie.tag) {
      case 'iconst':
        return { expr: ie.expr, ty: shiftTy(tyStack.length, ie.ty) };
      case 'ibvar': {
        if (ie.recSelfSig && ie.recSelfSig.tyParamIds.length > 0) {
          let curExpr: Expr = { tag: 'bvar', idx: ie.idx, loc: ie.loc };
          let curTy = zonkTy(wrapForallSkolems(ie.recSelfSig.tyParamIds, ie.recSelfSig.bodyTy), tyStack);
          for (const pid of ie.recSelfSig.tyParamIds) {
            const pos = tyStack.indexOf(pid);
            const cArg = pos >= 0 ? tyVar(pos) : tyTop;
            if (curTy.tag !== 'forall') {
              throw new StaticTypeError('Internal recursive polymorphic self-application mismatch', ie.loc ?? dummyLoc);
            }
            curExpr = { tag: 'ty-app', expr: curExpr, ty: cArg, loc: ie.loc };
            curTy = substTy0(cArg, curTy.body);
          }
          return { expr: curExpr, ty: curTy };
        }
        return { expr: { tag: 'bvar', idx: ie.idx, loc: ie.loc }, ty: zonkTy(ie.ty, tyStack) };
      }
      case 'igvar': {
        const def = pendingDefs[ie.idx];
        const closedDefTy =
          def.kind.tag === 'exact-ir'
            ? def.kind.ty
            : wrapForall(
                def.tyParamIds.length,
                tyArrow(
                  def.kind.paramTys.map((p) => zonkTy(p, [...def.tyParamIds].reverse())),
                  zonkTy(def.kind.retTy, [...def.tyParamIds].reverse())
                )
              );
        let curExpr: Expr = { tag: 'gvar', idx: ie.idx, loc: ie.loc };
        let curTy: Ty = shiftTy(tyStack.length, closedDefTy);
        if (ie.capturedArity === 0 && def.tyParamIds.length > 0) {
          for (const pid of def.tyParamIds) {
            const pos = tyStack.indexOf(pid);
            const cArg = pos >= 0 ? tyVar(pos) : tyTop;
            if (curTy.tag !== 'forall') {
              throw new StaticTypeError('Internal global polymorphic self-application mismatch', ie.loc ?? dummyLoc);
            }
            curExpr = { tag: 'ty-app', expr: curExpr, ty: cArg, loc: ie.loc };
            curTy = substTy0(cArg, curTy.body);
          }
        }
        return {
          expr: curExpr,
          ty: curTy,
        };
      }
      case 'itoplet': {
        const pos = topLetPosById.get(ie.topLetId)!;
        const bvarIdx = valDepth + (activeTopLetCount - 1 - pos);
        const closedTy = zonkTy(ie.ty, []);
        return {
          expr: { tag: 'bvar', idx: bvarIdx, loc: ie.loc },
          ty: shiftTy(tyStack.length, closedTy),
        };
      }
      case 'ilit':
        return { expr: { tag: 'lit', lit: ie.lit, loc: ie.loc }, ty: ie.ty };
      case 'ilam': {
        const cParams = ie.params.map((p) => zonkTy(p, tyStack));
        const cRet = zonkTy(ie.retTy, tyStack);
        const cBody = zonkCheck(ie.body, cRet, tyStack, valDepth + cParams.length, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'lam', params: cParams, body: cBody, loc: ie.loc },
          ty: tyArrow(cParams, cRet),
        };
      }
      case 'imeth': {
        const cSelf = zonkTy(ie.selfTy, tyStack);
        const cParams = ie.params.map((p) => zonkTy(p, tyStack));
        const cRet = zonkTy(ie.retTy, tyStack);
        const cBody = zonkCheck(ie.body, cRet, tyStack, valDepth + cParams.length + 1, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'meth-val', selfTy: cSelf, params: cParams, body: cBody, loc: ie.loc },
          ty: tyMeth(cSelf, cParams, cRet),
        };
      }
      case 'itylam': {
        const nextStack = [ie.paramId, ...tyStack];
        const { expr: cBody, ty: cBodyTy } = zonkExpr(ie.body, nextStack, valDepth, activeTopLetCount);
        return {
          expr: { tag: 'ty-lam', body: cBody, loc: ie.loc },
          ty: tyForall(cBodyTy),
        };
      }
      case 'ityapp': {
        const { expr: cBase, ty: cBaseTy } = zonkExpr(ie.expr, tyStack, valDepth, activeTopLetCount);
        const cArg = zonkTy(ie.argTy, tyStack);
        if (!noSurfaceMeth(cArg)) {
          throw new StaticTypeError('Bare method types cannot instantiate type parameters', ie.loc ?? dummyLoc);
        }
        if (cBaseTy.tag !== 'forall') {
          throw new StaticTypeError('Internal type application on non-forall type', ie.loc ?? dummyLoc);
        }
        return {
          expr: { tag: 'ty-app', expr: cBase, ty: cArg, loc: ie.loc },
          ty: substTy0(cArg, cBaseTy.body),
        };
      }
      case 'ifold': {
        const cMu = zonkTy(ie.muTy, tyStack);
        const expectedUnfolded = unfoldMu(cMu);
        const cInner = zonkCheck(ie.expr, expectedUnfolded, tyStack, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'fold', ty: cMu, expr: cInner, loc: ie.loc },
          ty: cMu,
        };
      }
      case 'iunfold': {
        const cMu = zonkTy(ie.muTy, tyStack);
        const cInner = zonkCheck(ie.expr, cMu, tyStack, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'unfold', expr: cInner, loc: ie.loc },
          ty: unfoldMu(cMu),
        };
      }
      case 'ituple': {
        const cElems: Expr[] = [];
        const cElemTys: Ty[] = [];
        for (const e of ie.elems) {
          const { expr: ce, ty: ct } = zonkExpr(e, tyStack, valDepth, activeTopLetCount);
          cElems.push(ce);
          cElemTys.push(ct);
        }
        return {
          expr: { tag: 'tuple', elems: cElems, loc: ie.loc },
          ty: tyTuple(cElemTys),
        };
      }
      case 'ituple_get': {
        const cTupExpected = zonkTy(ie.tupTy, tyStack);
        const cTup = zonkCheck(ie.tup, cTupExpected, tyStack, valDepth, activeTopLetCount, ie.loc);
        if (cTupExpected.tag !== 'tuple' || ie.idx < 0 || ie.idx >= cTupExpected.elems.length) {
          throw new StaticTypeError('Invalid tuple projection', ie.loc ?? dummyLoc);
        }
        return {
          expr: { tag: 'tuple-get', tup: cTup, idx: ie.idx, loc: ie.loc },
          ty: cTupExpected.elems[ie.idx],
        };
      }
      case 'irecord': {
        const cFields: RecordFieldExpr[] = [];
        const cFieldTys: RecordFieldTy[] = [];
        for (const f of ie.fields) {
          const { expr: cf, ty: cft } = zonkExpr(f.expr, tyStack, valDepth, activeTopLetCount);
          cFields.push({ name: f.name, expr: cf });
          cFieldTys.push({ name: f.name, ty: cft });
        }
        return {
          expr: { tag: 'record', fields: cFields, loc: ie.loc },
          ty: tyRecord(cFieldTys),
        };
      }
      case 'iget_field': {
        const { expr: rawRec, ty: rawRecTy } = zonkExpr(ie.expr, tyStack, valDepth, activeTopLetCount);
        const cResTy = zonkTy(ie.resTy, tyStack);
        if (ie.eraseMeth || rawRecTy.tag !== 'record') {
          const targetRec = tyRecord([{ name: ie.field, ty: cResTy }]);
          if (!isSubtype(rawRecTy, targetRec)) {
            throw new StaticTypeError(
              `Cannot project '${ie.field}' from ${formatTy(rawRecTy, adts)}`,
              ie.loc ?? dummyLoc
            );
          }
          const coerced: Expr = tyEq(rawRecTy, targetRec)
            ? rawRec
            : { tag: 'sub', expr: rawRec, ty: targetRec, loc: ie.loc };
          return {
            expr: { tag: 'get-field', expr: coerced, field: ie.field, loc: ie.loc },
            ty: cResTy,
          };
        }
        const fTy = lookupRecordField(rawRecTy.fields, ie.field);
        if (!fTy) {
          throw new StaticTypeError(`Missing field '${ie.field}'`, ie.loc ?? dummyLoc);
        }
        if (fTy.tag === 'meth') {
          const erasedFnTy = tyArrow(fTy.params, fTy.ret);
          const targetRec = tyRecord([{ name: ie.field, ty: erasedFnTy }]);
          if (!isSubtype(rawRecTy, targetRec)) {
            throw new StaticTypeError(
              `Invalid self type when projecting method '${ie.field}'`,
              ie.loc ?? dummyLoc
            );
          }
          return {
            expr: {
              tag: 'get-field',
              expr: { tag: 'sub', expr: rawRec, ty: targetRec, loc: ie.loc },
              field: ie.field,
              loc: ie.loc,
            },
            ty: erasedFnTy,
          };
        }
        return {
          expr: { tag: 'get-field', expr: rawRec, field: ie.field, loc: ie.loc },
          ty: fTy,
        };
      }
      case 'iadt_ctor': {
        const cTyArgs = ie.tyArgs.map((t) => zonkTy(t, tyStack));
        for (const ta of cTyArgs) {
          if (!noSurfaceMeth(ta)) {
            throw new StaticTypeError('Bare method types cannot instantiate ADT type parameters', ie.loc ?? dummyLoc);
          }
        }
        const vd = adts[ie.adtId].variants[ie.varIdx];
        const expectedFieldTys = vd.fields.map((f) => substTyList(cTyArgs, f.ty));
        const cArgs = ie.args.map((a, idx) =>
          zonkCheck(a, expectedFieldTys[idx], tyStack, valDepth, activeTopLetCount, ie.loc)
        );
        const resTy = tyData(
          ie.adtId,
          adts[ie.adtId].variances.map((vr, idx) => ({ variance: vr, ty: cTyArgs[idx] }))
        );
        return {
          expr: {
            tag: 'adt-ctor',
            adtId: ie.adtId,
            varIdx: ie.varIdx,
            tyArgs: cTyArgs,
            allocId: ie.allocId,
            args: cArgs,
            loc: ie.loc,
          },
          ty: resTy,
        };
      }
      case 'icases': {
        const cTyArgs = ie.tyArgs.map((t) => zonkTy(t, tyStack));
        for (const ta of cTyArgs) {
          if (!noSurfaceMeth(ta)) {
            throw new StaticTypeError('Bare method types cannot instantiate ADT type parameters', ie.loc ?? dummyLoc);
          }
        }
        const cScrutTy = tyData(
          ie.adtId,
          adts[ie.adtId].variances.map((vr, idx) => ({ variance: vr, ty: cTyArgs[idx] }))
        );
        const cScrut = zonkCheck(ie.scrut, cScrutTy, tyStack, valDepth, activeTopLetCount, ie.loc);
        const cRet = zonkTy(ie.retTy, tyStack);
        const cBranches: CasesBranchExpr[] = ie.branches.map((br) => {
          const fCount = adts[ie.adtId].variants[br.varIdx].fields.length;
          return {
            varIdx: br.varIdx,
            body: zonkCheck(br.body, cRet, tyStack, valDepth + fCount, activeTopLetCount, ie.loc),
          };
        });
        const cElse = ie.elseBranch
          ? zonkCheck(ie.elseBranch, cRet, tyStack, valDepth, activeTopLetCount, ie.loc)
          : undefined;
        return {
          expr: {
            tag: 'cases',
            adtId: ie.adtId,
            tyArgs: cTyArgs,
            retTy: cRet,
            scrut: cScrut,
            branches: cBranches,
            elseBranch: cElse,
            loc: ie.loc,
          },
          ty: cRet,
        };
      }
      case 'iis_adt': {
        const cArg = zonkCheck(ie.expr, tyTop, tyStack, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'is-adt', adtId: ie.adtId, expr: cArg, loc: ie.loc },
          ty: tyBool,
        };
      }
      case 'iis_variant': {
        const cArg = zonkCheck(ie.expr, tyTop, tyStack, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'is-variant', adtId: ie.adtId, varIdx: ie.varIdx, expr: cArg, loc: ie.loc },
          ty: tyBool,
        };
      }
      case 'iletrec': {
        const k = ie.sigs.length;
        const cSigs: FixSig[] = ie.sigs.map((s) => {
          const sigStack = [...[...s.tyParamIds].reverse(), ...tyStack];
          return {
            tyArity: s.tyParamIds.length > 0 ? s.tyParamIds.length : undefined,
            params: s.params.map((p) => zonkTy(p, sigStack)),
            ret: zonkTy(s.ret, sigStack),
          };
        });
        const cBodies: Expr[] = ie.bodies.map((b, j) => {
          const s = ie.sigs[j];
          const sigStack = [...[...s.tyParamIds].reverse(), ...tyStack];
          return zonkCheck(
            b,
            cSigs[j].ret,
            sigStack,
            valDepth + k + s.params.length,
            activeTopLetCount,
            ie.loc
          );
        });
        const { expr: cBody, ty: cBodyTy } = zonkExpr(ie.body, tyStack, valDepth + k, activeTopLetCount);
        return {
          expr: { tag: 'letrec', sigs: cSigs, bodies: cBodies, body: cBody, loc: ie.loc },
          ty: cBodyTy,
        };
      }
      case 'iapp': {
        const cParams = ie.fnParamTys.map((p) => zonkTy(p, tyStack));
        const cRet = zonkTy(ie.fnRetTy, tyStack);
        const expectedFnTy = tyArrow(cParams, cRet);
        const cFn = zonkCheck(ie.fn, expectedFnTy, tyStack, valDepth, activeTopLetCount, ie.loc);
        const cArgs = ie.args.map((a, i) =>
          zonkCheck(a, cParams[i], tyStack, valDepth, activeTopLetCount, ie.loc)
        );
        return {
          expr: { tag: 'app', fn: cFn, args: cArgs, loc: ie.loc },
          ty: cRet,
        };
      }
      case 'iprim': {
        const cArgs = ie.args.map((a, i) =>
          zonkCheck(a, shiftTy(tyStack.length, ie.paramTys[i]), tyStack, valDepth, activeTopLetCount, ie.loc)
        );
        return {
          expr: { tag: 'prim', prim: ie.prim, args: cArgs, loc: ie.loc },
          ty: shiftTy(tyStack.length, ie.retTy),
        };
      }
      case 'ilet': {
        const cTy = zonkTy(ie.ty, tyStack);
        const cVal = zonkCheck(ie.val, cTy, tyStack, valDepth, activeTopLetCount, ie.loc);
        const { expr: cBody, ty: cBodyTy } = zonkExpr(ie.body, tyStack, valDepth + 1, activeTopLetCount);
        return {
          expr: { tag: 'let', ty: cTy, val: cVal, body: cBody, loc: ie.loc },
          ty: cBodyTy,
        };
      }
      case 'iif': {
        const cCond = zonkCheck(ie.cond, tyBool, tyStack, valDepth, activeTopLetCount, ie.loc);
        const cJoin = zonkTy(ie.joinTy, tyStack);
        const cThen = zonkCheck(ie.thenBranch, cJoin, tyStack, valDepth, activeTopLetCount, ie.loc);
        const cElse = zonkCheck(ie.elseBranch, cJoin, tyStack, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'if', cond: cCond, thenBranch: cThen, elseBranch: cElse, loc: ie.loc },
          ty: cJoin,
        };
      }
      case 'iseq': {
        const { expr: cFirst } = zonkExpr(ie.first, tyStack, valDepth, activeTopLetCount);
        const { expr: cSecond, ty: cSecondTy } = zonkExpr(ie.second, tyStack, valDepth, activeTopLetCount);
        return {
          expr: { tag: 'seq', first: cFirst, second: cSecond, loc: ie.loc },
          ty: cSecondTy,
        };
      }
      case 'iraise': {
        const cArg = zonkCheck(ie.expr, tyTop, tyStack, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'raise', expr: cArg, loc: ie.loc },
          ty: tyBot,
        };
      }
      case 'iascribe': {
        const cTarget = zonkTy(ie.targetTy, tyStack);
        const cExpr = zonkCheck(ie.expr, cTarget, tyStack, valDepth, activeTopLetCount, ie.loc);
        return { expr: cExpr, ty: cTarget };
      }
      case 'ioverload': {
        const cOpTy = zonkTy(ie.operandTy, tyStack);
        if (cOpTy.tag !== 'num' && cOpTy.tag !== 'str') {
          throw new StaticTypeError(
            `Operator '${ie.op}' requires both operands to be Number or both to be String`,
            ie.loc
          );
        }
        const cLeft = zonkCheck(ie.left, cOpTy, tyStack, valDepth, activeTopLetCount, ie.loc);
        const cRight = zonkCheck(ie.right, cOpTy, tyStack, valDepth, activeTopLetCount, ie.loc);
        if (ie.op === '+') {
          const prim: PrimName = cOpTy.tag === 'num' ? 'num-add' : 'str-append';
          return {
            expr: { tag: 'prim', prim, args: [cLeft, cRight], loc: ie.loc },
            ty: cOpTy,
          };
        }
        const numPrims: Record<'<' | '<=' | '>' | '>=', PrimName> = {
          '<': 'num-lt',
          '<=': 'num-le',
          '>': 'num-gt',
          '>=': 'num-ge',
        };
        const strPrims: Record<'<' | '<=' | '>' | '>=', PrimName> = {
          '<': 'str-lt',
          '<=': 'str-le',
          '>': 'str-gt',
          '>=': 'str-ge',
        };
        const prim = cOpTy.tag === 'num' ? numPrims[ie.op] : strPrims[ie.op];
        return {
          expr: { tag: 'prim', prim, args: [cLeft, cRight], loc: ie.loc },
          ty: tyBool,
        };
      }
    }
  }

  const allDefs: DefEntry[] = pendingDefs.map((d) => {
    if (d.kind.tag === 'exact-ir') {
      return { name: d.name, ty: d.kind.ty, body: d.kind.body };
    }
    const innerStack = [...d.tyParamIds].reverse();
    const cParams = d.kind.paramTys.map((p) => zonkTy(p, innerStack));
    const cRet = zonkTy(d.kind.retTy, innerStack);
    const cBody = zonkCheck(d.kind.body!, cRet, innerStack, cParams.length, 0, d.loc);
    let fnExpr: Expr = { tag: 'lam', params: cParams, body: cBody, loc: d.loc };
    for (let i = 0; i < d.tyParamIds.length; i++) {
      fnExpr = { tag: 'ty-lam', body: fnExpr, loc: d.loc };
    }
    return {
      name: d.name,
      ty: wrapForall(d.tyParamIds.length, tyArrow(cParams, cRet)),
      body: fnExpr,
    };
  });

  const mainTy = zonkTy(mainITy, []);
  let mainExpr = zonkCheck(rawMainIExpr, mainTy, [], 0, activeTopLets.length, program.l);

  for (let pos = activeTopLets.length - 1; pos >= 0; pos--) {
    const tl = activeTopLets[pos];
    const cTlTy = zonkTy(tl.ty, []);
    const cTlVal = zonkCheck(tl.val, cTlTy, [], 0, pos, tl.loc);
    mainExpr = {
      tag: 'let',
      ty: cTlTy,
      val: cTlVal,
      body: mainExpr,
      loc: tl.loc,
    };
  }

  const allAdtDecls: AdtDecl[] = adts.map((am) => ({
    name: am.name,
    variances: am.variances,
    variants: am.variants,
  }));

  return pruneUnreachableProgram(allAdtDecls, allDefs, mainExpr, mainTy);
}

function pruneUnreachableProgram(
  adts: readonly AdtDecl[],
  defs: readonly DefEntry[],
  main: Expr,
  mainTy: Ty
): CoreProgram {
  const reachDefs = new Set<number>();
  const reachAdts = new Set<number>();
  const defQueue: number[] = [];
  const adtQueue: number[] = [];

  function scanTyForAdts(t: Ty): void {
    switch (t.tag) {
      case 'arrow':
        for (const p of t.params) scanTyForAdts(p);
        scanTyForAdts(t.ret);
        return;
      case 'meth':
        scanTyForAdts(t.selfTy);
        for (const p of t.params) scanTyForAdts(p);
        scanTyForAdts(t.ret);
        return;
      case 'forall':
      case 'mu':
        scanTyForAdts(t.body);
        return;
      case 'tuple':
        for (const e of t.elems) scanTyForAdts(e);
        return;
      case 'record':
        for (const f of t.fields) scanTyForAdts(f.ty);
        return;
      case 'union':
        scanTyForAdts(t.left);
        scanTyForAdts(t.right);
        return;
      case 'data':
        if (!reachAdts.has(t.adtId)) {
          reachAdts.add(t.adtId);
          adtQueue.push(t.adtId);
        }
        for (const a of t.args) scanTyForAdts(a.ty);
        return;
      default:
        return;
    }
  }

  function scanExpr(e: Expr): void {
    switch (e.tag) {
      case 'bvar':
      case 'lit':
        return;
      case 'gvar':
        if (!reachDefs.has(e.idx)) {
          reachDefs.add(e.idx);
          defQueue.push(e.idx);
        }
        return;
      case 'lam':
        for (const p of e.params) scanTyForAdts(p);
        scanExpr(e.body);
        return;
      case 'rec-lam':
        for (const s of e.sigs) {
          for (const p of s.params) scanTyForAdts(p);
          scanTyForAdts(s.ret);
        }
        if (e.tyArgs) {
          for (const ta of e.tyArgs) scanTyForAdts(ta);
        }
        for (const b of e.bodies) scanExpr(b);
        return;
      case 'letrec':
        for (const s of e.sigs) {
          for (const p of s.params) scanTyForAdts(p);
          scanTyForAdts(s.ret);
        }
        for (const b of e.bodies) scanExpr(b);
        scanExpr(e.body);
        return;
      case 'meth-val':
        scanTyForAdts(e.selfTy);
        for (const p of e.params) scanTyForAdts(p);
        scanExpr(e.body);
        return;
      case 'ty-lam':
        scanExpr(e.body);
        return;
      case 'ty-app':
        scanExpr(e.expr);
        scanTyForAdts(e.ty);
        return;
      case 'fold':
        scanTyForAdts(e.ty);
        scanExpr(e.expr);
        return;
      case 'unfold':
      case 'get-field':
      case 'raise':
        scanExpr(e.expr);
        return;
      case 'tuple':
        for (const el of e.elems) scanExpr(el);
        return;
      case 'tuple-get':
        scanExpr(e.tup);
        return;
      case 'record':
        for (const f of e.fields) scanExpr(f.expr);
        return;
      case 'adt-ctor':
        if (!reachAdts.has(e.adtId)) {
          reachAdts.add(e.adtId);
          adtQueue.push(e.adtId);
        }
        for (const ta of e.tyArgs) scanTyForAdts(ta);
        for (const a of e.args) scanExpr(a);
        return;
      case 'cases':
        if (!reachAdts.has(e.adtId)) {
          reachAdts.add(e.adtId);
          adtQueue.push(e.adtId);
        }
        for (const ta of e.tyArgs) scanTyForAdts(ta);
        scanTyForAdts(e.retTy);
        scanExpr(e.scrut);
        for (const br of e.branches) scanExpr(br.body);
        if (e.elseBranch) scanExpr(e.elseBranch);
        return;
      case 'is-adt':
      case 'is-variant':
        if (!reachAdts.has(e.adtId)) {
          reachAdts.add(e.adtId);
          adtQueue.push(e.adtId);
        }
        scanExpr(e.expr);
        return;
      case 'app':
        scanExpr(e.fn);
        for (const a of e.args) scanExpr(a);
        return;
      case 'prim':
        for (const a of e.args) scanExpr(a);
        return;
      case 'let':
        scanTyForAdts(e.ty);
        scanExpr(e.val);
        scanExpr(e.body);
        return;
      case 'if':
        scanExpr(e.cond);
        scanExpr(e.thenBranch);
        scanExpr(e.elseBranch);
        return;
      case 'seq':
        scanExpr(e.first);
        scanExpr(e.second);
        return;
      case 'sub':
        scanExpr(e.expr);
        scanTyForAdts(e.ty);
        return;
    }
  }

  scanTyForAdts(mainTy);
  scanExpr(main);

  while (defQueue.length > 0 || adtQueue.length > 0) {
    while (defQueue.length > 0) {
      const dIdx = defQueue.pop()!;
      const d = defs[dIdx];
      scanTyForAdts(d.ty);
      scanExpr(d.body);
    }
    while (adtQueue.length > 0) {
      const aIdx = adtQueue.pop()!;
      const a = adts[aIdx];
      for (const v of a.variants) {
        for (const f of v.fields) {
          scanTyForAdts(f.ty);
        }
      }
    }
  }

  if (reachDefs.size === defs.length && reachAdts.size === adts.length) {
    return { adts, defs, main, mainTy };
  }

  const adtRemap = new Map<number, number>();
  const newAdts: AdtDecl[] = [];
  for (let i = 0; i < adts.length; i++) {
    if (reachAdts.has(i)) {
      adtRemap.set(i, newAdts.length);
      newAdts.push(adts[i]);
    }
  }

  const defRemap = new Map<number, number>();
  const keptDefsRaw: DefEntry[] = [];
  for (let i = 0; i < defs.length; i++) {
    if (reachDefs.has(i)) {
      defRemap.set(i, keptDefsRaw.length);
      keptDefsRaw.push(defs[i]);
    }
  }

  function remapTy(t: Ty): Ty {
    switch (t.tag) {
      case 'num':
      case 'str':
      case 'bool':
      case 'nothing':
      case 'top':
      case 'bot':
      case 'tvar':
        return t;
      case 'arrow':
        return tyArrow(t.params.map(remapTy), remapTy(t.ret));
      case 'meth':
        return tyMeth(remapTy(t.selfTy), t.params.map(remapTy), remapTy(t.ret));
      case 'forall':
        return tyForall(remapTy(t.body));
      case 'mu':
        return tyMu(remapTy(t.body));
      case 'tuple':
        return tyTuple(t.elems.map(remapTy));
      case 'record':
        return tyRecord(t.fields.map((f) => ({ name: f.name, ty: remapTy(f.ty) })));
      case 'union':
        return tyUnion(remapTy(t.left), remapTy(t.right));
      case 'data':
        return tyData(
          adtRemap.get(t.adtId)!,
          t.args.map((a) => ({ variance: a.variance, ty: remapTy(a.ty) }))
        );
    }
  }

  function remapExpr(e: Expr): Expr {
    switch (e.tag) {
      case 'bvar':
      case 'lit':
        return e;
      case 'gvar':
        return { tag: 'gvar', idx: defRemap.get(e.idx)!, loc: e.loc };
      case 'lam':
        return { tag: 'lam', params: e.params.map(remapTy), body: remapExpr(e.body), loc: e.loc };
      case 'rec-lam':
        return {
          tag: 'rec-lam',
          sigs: e.sigs.map((s) => ({
            tyArity: s.tyArity,
            params: s.params.map(remapTy),
            ret: remapTy(s.ret),
          })),
          bodies: e.bodies.map(remapExpr),
          idx: e.idx,
          tyArgs: e.tyArgs?.map(remapTy),
          loc: e.loc,
        };
      case 'letrec':
        return {
          tag: 'letrec',
          sigs: e.sigs.map((s) => ({
            tyArity: s.tyArity,
            params: s.params.map(remapTy),
            ret: remapTy(s.ret),
          })),
          bodies: e.bodies.map(remapExpr),
          body: remapExpr(e.body),
          loc: e.loc,
        };
      case 'meth-val':
        return {
          tag: 'meth-val',
          selfTy: remapTy(e.selfTy),
          params: e.params.map(remapTy),
          body: remapExpr(e.body),
          loc: e.loc,
        };
      case 'ty-lam':
        return { tag: 'ty-lam', body: remapExpr(e.body), loc: e.loc };
      case 'ty-app':
        return { tag: 'ty-app', expr: remapExpr(e.expr), ty: remapTy(e.ty), loc: e.loc };
      case 'fold':
        return { tag: 'fold', ty: remapTy(e.ty), expr: remapExpr(e.expr), loc: e.loc };
      case 'unfold':
        return { tag: 'unfold', expr: remapExpr(e.expr), loc: e.loc };
      case 'tuple':
        return { tag: 'tuple', allocId: e.allocId, elems: e.elems.map(remapExpr), loc: e.loc };
      case 'tuple-get':
        return { tag: 'tuple-get', tup: remapExpr(e.tup), idx: e.idx, loc: e.loc };
      case 'record':
        return {
          tag: 'record',
          allocId: e.allocId,
          fields: e.fields.map((f) => ({ name: f.name, expr: remapExpr(f.expr) })),
          loc: e.loc,
        };
      case 'get-field':
        return { tag: 'get-field', expr: remapExpr(e.expr), field: e.field, loc: e.loc };
      case 'adt-ctor':
        return {
          tag: 'adt-ctor',
          adtId: adtRemap.get(e.adtId)!,
          varIdx: e.varIdx,
          tyArgs: e.tyArgs.map(remapTy),
          allocId: e.allocId,
          args: e.args.map(remapExpr),
          loc: e.loc,
        };
      case 'cases':
        return {
          tag: 'cases',
          adtId: adtRemap.get(e.adtId)!,
          tyArgs: e.tyArgs.map(remapTy),
          retTy: remapTy(e.retTy),
          scrut: remapExpr(e.scrut),
          branches: e.branches.map((br) => ({ varIdx: br.varIdx, body: remapExpr(br.body) })),
          elseBranch: e.elseBranch ? remapExpr(e.elseBranch) : undefined,
          loc: e.loc,
        };
      case 'is-adt':
        return { tag: 'is-adt', adtId: adtRemap.get(e.adtId)!, expr: remapExpr(e.expr), loc: e.loc };
      case 'is-variant':
        return {
          tag: 'is-variant',
          adtId: adtRemap.get(e.adtId)!,
          varIdx: e.varIdx,
          expr: remapExpr(e.expr),
          loc: e.loc,
        };
      case 'app':
        return { tag: 'app', fn: remapExpr(e.fn), args: e.args.map(remapExpr), loc: e.loc };
      case 'prim':
        return { tag: 'prim', prim: e.prim, args: e.args.map(remapExpr), loc: e.loc };
      case 'let':
        return { tag: 'let', ty: remapTy(e.ty), val: remapExpr(e.val), body: remapExpr(e.body), loc: e.loc };
      case 'if':
        return {
          tag: 'if',
          cond: remapExpr(e.cond),
          thenBranch: remapExpr(e.thenBranch),
          elseBranch: remapExpr(e.elseBranch),
          loc: e.loc,
        };
      case 'seq':
        return { tag: 'seq', first: remapExpr(e.first), second: remapExpr(e.second), loc: e.loc };
      case 'sub':
        return { tag: 'sub', expr: remapExpr(e.expr), ty: remapTy(e.ty), loc: e.loc };
      case 'raise':
        return { tag: 'raise', expr: remapExpr(e.expr), loc: e.loc };
    }
  }

  const finalAdts: AdtDecl[] = newAdts.map((a) => ({
    name: a.name,
    variances: a.variances,
    variants: a.variants.map((v) => ({
      name: v.name,
      isSingleton: v.isSingleton,
      fields: v.fields.map((f) => ({ name: f.name, ty: remapTy(f.ty) })),
    })),
  }));

  const finalDefs: DefEntry[] = keptDefsRaw.map((d) => ({
    name: d.name,
    ty: remapTy(d.ty),
    body: remapExpr(d.body),
  }));

  return {
    adts: finalAdts,
    defs: finalDefs,
    main: remapExpr(main),
    mainTy: remapTy(mainTy),
  };
}

export function elaborateSource(src: string, opts?: InferOptions): CoreProgram {
  const prog = parseStaticSurface(src, opts?.uri ?? 'interactions');
  return inferProgram(prog, opts);
}
