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
  CoreProgram,
  DefEntry,
  Expr,
  Lit,
  NumVal,
  PrimName,
  Ty,
  tyArrow,
  tyBool,
  tyBot,
  tyNothing,
  tyNum,
  tyStr,
  tyTop,
  tyUnion,
} from './ir';
import { floatToBits } from './wire';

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
    case 'arrow': {
      const ba = b as Extract<Ty, { tag: 'arrow' }>;
      if (a.params.length !== ba.params.length) return false;
      for (let i = 0; i < a.params.length; i++) {
        if (!tyEq(a.params[i], ba.params[i])) return false;
      }
      return tyEq(a.ret, ba.ret);
    }
    case 'union': {
      const bu = b as Extract<Ty, { tag: 'union' }>;
      return tyEq(a.left, bu.left) && tyEq(a.right, bu.right);
    }
  }
}

export function isSubtype(s: Ty, t: Ty): boolean {
  if (s.tag === 'bot') return true;
  if (t.tag === 'top') return true;
  if (s.tag === 'union') {
    return isSubtype(s.left, t) && isSubtype(s.right, t);
  }
  if (t.tag === 'union') {
    return isSubtype(s, t.left) || isSubtype(s, t.right);
  }
  if (s.tag === 'arrow' && t.tag === 'arrow') {
    if (s.params.length !== t.params.length) return false;
    for (let i = 0; i < s.params.length; i++) {
      if (!isSubtype(t.params[i], s.params[i])) return false;
    }
    return isSubtype(s.ret, t.ret);
  }
  return s.tag === t.tag;
}

export function formatTy(t: Ty): string {
  switch (t.tag) {
    case 'num': return 'Number';
    case 'str': return 'String';
    case 'bool': return 'Boolean';
    case 'nothing': return 'Nothing';
    case 'top': return 'Any';
    case 'bot': return 'Bot';
    case 'arrow':
      return `(${t.params.map(formatTy).join(', ')} -> ${formatTy(t.ret)})`;
    case 'union':
      return `Union<${formatTy(t.left)}, ${formatTy(t.right)}>`;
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

interface TVarNode {
  readonly tag: 'tvar';
  readonly id: number;
  link?: ITy;
  upperBounds: ITy[];
}

type ITy =
  | { readonly tag: 'num' }
  | { readonly tag: 'str' }
  | { readonly tag: 'bool' }
  | { readonly tag: 'nothing' }
  | { readonly tag: 'top' }
  | { readonly tag: 'bot' }
  | { readonly tag: 'arrow'; readonly params: readonly ITy[]; readonly ret: ITy }
  | { readonly tag: 'union'; readonly left: ITy; readonly right: ITy }
  | TVarNode;

const ityNum: ITy = { tag: 'num' };
const ityStr: ITy = { tag: 'str' };
const ityBool: ITy = { tag: 'bool' };
const ityNothing: ITy = { tag: 'nothing' };
const ityTop: ITy = { tag: 'top' };
const ityBot: ITy = { tag: 'bot' };
const ityArrow = (params: readonly ITy[], ret: ITy): ITy => ({ tag: 'arrow', params, ret });
const ityUnion = (left: ITy, right: ITy): ITy => ({ tag: 'union', left, right });

function tyToITy(t: Ty): ITy {
  switch (t.tag) {
    case 'num': return ityNum;
    case 'str': return ityStr;
    case 'bool': return ityBool;
    case 'nothing': return ityNothing;
    case 'top': return ityTop;
    case 'bot': return ityBot;
    case 'arrow': return ityArrow(t.params.map(tyToITy), tyToITy(t.ret));
    case 'union': return ityUnion(tyToITy(t.left), tyToITy(t.right));
  }
}

function deref(t: ITy): ITy {
  let cur = t;
  while (cur.tag === 'tvar' && cur.link !== undefined) {
    cur = cur.link;
  }
  return cur;
}

function hasTVar(t: ITy): boolean {
  const d = deref(t);
  switch (d.tag) {
    case 'tvar':
      return true;
    case 'arrow':
      return d.params.some(hasTVar) || hasTVar(d.ret);
    case 'union':
      return hasTVar(d.left) || hasTVar(d.right);
    default:
      return false;
  }
}

function occursIn(id: number, t: ITy): boolean {
  const d = deref(t);
  switch (d.tag) {
    case 'tvar':
      return d.id === id;
    case 'arrow':
      return d.params.some((p) => occursIn(id, p)) || occursIn(id, d.ret);
    case 'union':
      return occursIn(id, d.left) || occursIn(id, d.right);
    default:
      return false;
  }
}

function collectTVars(t: ITy, out: Set<number>): void {
  const d = deref(t);
  switch (d.tag) {
    case 'tvar':
      out.add(d.id);
      for (const ub of d.upperBounds) collectTVars(ub, out);
      break;
    case 'arrow':
      for (const p of d.params) collectTVars(p, out);
      collectTVars(d.ret, out);
      break;
    case 'union':
      collectTVars(d.left, out);
      collectTVars(d.right, out);
      break;
    default:
      break;
  }
}

function collectVariance(t: ITy, pol: 1 | -1, cov: Set<number>, contra: Set<number>): void {
  const d = deref(t);
  switch (d.tag) {
    case 'tvar':
      if (pol === 1) cov.add(d.id);
      else contra.add(d.id);
      break;
    case 'arrow': {
      const domPol: 1 | -1 = pol === 1 ? -1 : 1;
      for (const p of d.params) collectVariance(p, domPol, cov, contra);
      collectVariance(d.ret, pol, cov, contra);
      break;
    }
    case 'union':
      collectVariance(d.left, pol, cov, contra);
      collectVariance(d.right, pol, cov, contra);
      break;
    default:
      break;
  }
}

type OverloadOp = '+' | '<' | '<=' | '>' | '>=';

interface IFixSig {
  readonly params: readonly ITy[];
  readonly ret: ITy;
}

type IExpr =
  | { readonly tag: 'ibvar'; readonly idx: number; readonly ty: ITy; readonly loc?: Loc }
  | { readonly tag: 'igvar'; readonly idx: number; readonly ty: ITy; readonly loc?: Loc }
  | { readonly tag: 'ilit'; readonly lit: Lit; readonly ty: Ty; readonly loc?: Loc }
  | { readonly tag: 'ilam'; readonly params: readonly ITy[]; readonly body: IExpr; readonly retTy: ITy; readonly loc?: Loc }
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

interface LocalEntry {
  readonly name: string | null;
  readonly ty: ITy;
  shadowedInFrame: boolean;
}

interface PendingDef {
  readonly name: string;
  readonly paramTys: readonly ITy[];
  readonly retTy: ITy;
  readonly fnTy: ITy;
  body?: IExpr;
  readonly loc: Loc;
}

type TypeEnv = ReadonlyMap<string, Ty>;

export interface InferOptions {
  readonly uri?: string;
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

export function inferProgram(program: A.Program, _opts?: InferOptions): CoreProgram {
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
        throw new StaticTypeError(`Unsupported use ${kind} '${modName}' in Static Pyret Phase 1`, u.l);
      }
    } else {
      throw new StaticTypeError('Unsupported use header in Static Pyret Phase 1', u.l);
    }
  }

  if (program.imports.length > 0) {
    throw new StaticTypeError('Imports and includes are not supported in Phase 1', program.imports[0].l);
  }
  if (A.isSProvide(program._provide) || program.provides.length > 0 || A.isSProvideTypes(program.providedTypes)) {
    const loc = A.isSProvide(program._provide)
      ? program._provide.l
      : program.provides.length > 0
      ? program.provides[0].l
      : program.providedTypes.l;
    throw new StaticTypeError('Structured provide blocks are not supported in Phase 1', loc);
  }

  const allTVars: TVarNode[] = [];
  const overloadNodes: Extract<IExpr, { tag: 'ioverload' }>[] = [];
  const pendingDefs: PendingDef[] = [];
  const defsByName = new Map<string, number>();

  function freshTVar(): TVarNode {
    const tv: TVarNode = { tag: 'tvar', id: allTVars.length, upperBounds: [] };
    allTVars.push(tv);
    return tv;
  }

  function toConcreteNoDefault(t: ITy): Ty | undefined {
    const d = deref(t);
    switch (d.tag) {
      case 'tvar': return undefined;
      case 'num': return tyNum;
      case 'str': return tyStr;
      case 'bool': return tyBool;
      case 'nothing': return tyNothing;
      case 'top': return tyTop;
      case 'bot': return tyBot;
      case 'arrow': {
        const ps: Ty[] = [];
        for (const p of d.params) {
          const cp = toConcreteNoDefault(p);
          if (!cp) return undefined;
          ps.push(cp);
        }
        const cr = toConcreteNoDefault(d.ret);
        if (!cr) return undefined;
        return tyArrow(ps, cr);
      }
      case 'union': {
        const cl = toConcreteNoDefault(d.left);
        const cr = toConcreteNoDefault(d.right);
        if (!cl || !cr) return undefined;
        return tyUnion(cl, cr);
      }
    }
  }

  function unify(a: ITy, b: ITy, loc: Loc): void {
    const da = deref(a);
    const db = deref(b);
    if (da === db) return;
    if (da.tag === 'tvar') {
      if (occursIn(da.id, db)) {
        throw new StaticTypeError('Cannot construct infinite recursive type during inference', loc);
      }
      const ubs = da.upperBounds.slice();
      da.link = db;
      for (const ub of ubs) {
        constrainSub(db, ub, loc);
      }
      return;
    }
    if (db.tag === 'tvar') {
      if (occursIn(db.id, da)) {
        throw new StaticTypeError('Cannot construct infinite recursive type during inference', loc);
      }
      const ubs = db.upperBounds.slice();
      db.link = da;
      for (const ub of ubs) {
        constrainSub(da, ub, loc);
      }
      return;
    }
    if (da.tag === 'arrow' && db.tag === 'arrow') {
      if (da.params.length !== db.params.length) {
        throw new StaticTypeError(
          `Function arity mismatch: ${da.params.length} vs ${db.params.length}`,
          loc
        );
      }
      for (let i = 0; i < da.params.length; i++) {
        unify(da.params[i], db.params[i], loc);
      }
      unify(da.ret, db.ret, loc);
      return;
    }
    if (da.tag === 'union' && db.tag === 'union') {
      unify(da.left, db.left, loc);
      unify(da.right, db.right, loc);
      return;
    }
    if (da.tag === db.tag) return;
    const ca = toConcreteNoDefault(da);
    const cb = toConcreteNoDefault(db);
    if (ca && cb) {
      throw new StaticTypeError(`Type mismatch: cannot unify ${formatTy(ca)} with ${formatTy(cb)}`, loc);
    }
    throw new StaticTypeError(`Type mismatch: cannot unify ${da.tag} with ${db.tag}`, loc);
  }

  function constrainSub(s: ITy, t: ITy, loc: Loc): void {
    const ds = deref(s);
    const dt = deref(t);
    if (ds === dt) return;
    if (dt.tag === 'top') return;
    if (ds.tag === 'bot') return;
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
    if (ds.tag === 'union' && !hasTVar(dt)) {
      constrainSub(ds.left, dt, loc);
      constrainSub(ds.right, dt, loc);
      return;
    }
    if (ds.tag === 'tvar' && dt.tag === 'union') {
      ds.upperBounds.push(dt);
      return;
    }
    if (ds.tag === 'tvar' || dt.tag === 'tvar' || hasTVar(ds) || hasTVar(dt)) {
      unify(ds, dt, loc);
      return;
    }
    const cs = toConcreteNoDefault(ds)!;
    const ct = toConcreteNoDefault(dt)!;
    if (!isSubtype(cs, ct)) {
      throw new StaticTypeError(`Type mismatch: ${formatTy(cs)} is not a subtype of ${formatTy(ct)}`, loc);
    }
  }

  function joinInferTypes(a: ITy, b: ITy, loc: Loc): ITy {
    const da = deref(a);
    const db = deref(b);
    if (da === db) return da;
    if (da.tag === 'bot') return db;
    if (db.tag === 'bot') return da;
    if (da.tag === 'top' || db.tag === 'top') return ityTop;
    if (hasTVar(da) || hasTVar(db)) {
      unify(da, db, loc);
      return deref(da);
    }
    const ca = toConcreteNoDefault(da)!;
    const cb = toConcreteNoDefault(db)!;
    if (isSubtype(ca, cb)) return db;
    if (isSubtype(cb, ca)) return da;
    return ityUnion(da, db);
  }

  function resolveAnnConcrete(ann: A.Ann, typeEnv: TypeEnv): Ty {
    if (A.isABlank(ann)) {
      throw new StaticTypeError('Unexpected blank annotation in concrete type position', dummyLoc);
    }
    if (A.isAAny(ann)) {
      return tyTop;
    }
    if (A.isAName(ann)) {
      const name = ann.id.toname();
      const alias = typeEnv.get(name);
      if (alias !== undefined) return alias;
      const builtinTy = BUILTIN_TYPE_NAMES.get(name);
      if (builtinTy !== undefined) return builtinTy;
      throw new StaticTypeError(`Unknown type '${name}'`, ann.l);
    }
    if (A.isAApp(ann)) {
      if (A.isAName(ann.ann)) {
        const baseName = ann.ann.id.toname();
        if (!typeEnv.has(baseName) && baseName === 'Union') {
          if (ann.args.length < 2) {
            throw new StaticTypeError('Union<...> requires at least 2 type arguments', ann.l);
          }
          const resolvedArgs = ann.args.map((a) => resolveAnnConcrete(a, typeEnv));
          let acc = resolvedArgs[0];
          for (let i = 1; i < resolvedArgs.length; i++) {
            acc = tyUnion(acc, resolvedArgs[i]);
          }
          return acc;
        }
      }
      throw new StaticTypeError('Parametric type applications other than Union<...> are not supported in Phase 1', ann.l);
    }
    if (A.isAArrow(ann)) {
      return tyArrow(
        ann.args.map((a) => resolveAnnConcrete(a, typeEnv)),
        resolveAnnConcrete(ann.ret, typeEnv)
      );
    }
    if (A.isAArrowArgnames(ann)) {
      return tyArrow(
        ann.args.map((f) => resolveAnnConcrete(f.ann, typeEnv)),
        resolveAnnConcrete(ann.ret, typeEnv)
      );
    }
    if (A.isAChecked(ann)) {
      return resolveAnnConcrete(ann.residual, typeEnv);
    }
    throw new StaticTypeError(`Unsupported type annotation '${ann.$name}' in Phase 1`, A.annLoc(ann));
  }

  function resolveBindAnn(ann: A.Ann, typeEnv: TypeEnv): ITy {
    if (A.isABlank(ann)) {
      return freshTVar();
    }
    return tyToITy(resolveAnnConcrete(ann, typeEnv));
  }

  function extractSBind(b: A.Bind): { name: string | null; shadows: boolean; ann: A.Ann; loc: Loc } {
    if (A.isSTupleBind(b)) {
      throw new StaticTypeError('Tuple destructuring bindings are not supported in Phase 1', b.l);
    }
    const name = A.isSUnderscore(b.id) ? null : b.id.toname();
    return { name, shadows: b.shadows, ann: b.ann, loc: b.l };
  }

  function buildParamFrame(
    args: readonly A.Bind[],
    typeEnv: TypeEnv,
    expectedParamTys?: readonly ITy[]
  ): { entries: LocalEntry[]; paramTys: ITy[] } {
    const entries: LocalEntry[] = [];
    const paramTys: ITy[] = [];
    for (let i = 0; i < args.length; i++) {
      const info = extractSBind(args[i]);
      if (info.name !== null) {
        for (let j = 0; j < entries.length; j++) {
          if (entries[j].name === info.name && !entries[j].shadowedInFrame) {
            if (!info.shadows) {
              throw new StaticTypeError(`Duplicate parameter name '${info.name}' without shadow`, info.loc);
            }
            entries[j].shadowedInFrame = true;
          }
        }
      }
      let pTy: ITy;
      if (A.isABlank(info.ann) && expectedParamTys && i < expectedParamTys.length) {
        pTy = expectedParamTys[i];
      } else {
        pTy = resolveBindAnn(info.ann, typeEnv);
        if (expectedParamTys && i < expectedParamTys.length) {
          constrainSub(expectedParamTys[i], pTy, info.loc);
        }
      }
      paramTys.push(pTy);
      entries.push({ name: info.name, ty: pTy, shadowedInFrame: false });
    }
    return { entries, paramTys };
  }

  function lookupLocal(name: string, ctx: readonly LocalEntry[]): { idx: number; ty: ITy } | undefined {
    for (let i = 0; i < ctx.length; i++) {
      if (!ctx[i].shadowedInFrame && ctx[i].name === name) {
        return { idx: i, ty: ctx[i].ty };
      }
    }
    return undefined;
  }

  function isUnshadowedBuiltin(name: string, ctx: readonly LocalEntry[]): BuiltinEntry | undefined {
    if (lookupLocal(name, ctx) !== undefined) return undefined;
    if (defsByName.has(name)) return undefined;
    return lookupBuiltin(name, contextName);
  }

  function defaultStrictlyDirectionalTVars(
    targetTys: readonly ITy[],
    outerCtx: readonly LocalEntry[]
  ): void {
    const protectedIds = new Set<number>();
    for (const c of outerCtx) {
      collectTVars(c.ty, protectedIds);
    }
    for (const ov of overloadNodes) {
      const d = deref(ov.operandTy);
      if (d.tag === 'tvar') {
        protectedIds.add(d.id);
      } else {
        collectTVars(d, protectedIds);
      }
    }
    const cov = new Set<number>();
    const contra = new Set<number>();
    for (const t of targetTys) {
      collectVariance(t, 1, cov, contra);
    }
    for (const id of contra) {
      if (!cov.has(id) && !protectedIds.has(id)) {
        const tv = allTVars[id];
        if (tv.link === undefined && tv.upperBounds.length === 0) {
          tv.link = ityTop;
        }
      }
    }
    for (const id of cov) {
      if (!contra.has(id) && !protectedIds.has(id)) {
        const tv = allTVars[id];
        if (tv.link === undefined && tv.upperBounds.length === 0) {
          tv.link = ityBot;
        }
      }
    }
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

  function inferExpr(
    expr: A.Expr,
    ctx: readonly LocalEntry[],
    typeEnv: TypeEnv,
    expectedTy?: ITy
  ): { iexpr: IExpr; ty: ITy } {
    if (A.isSParen(expr)) {
      return inferExpr(expr.expr, ctx, typeEnv, expectedTy);
    }
    if (A.isSHintExp(expr)) {
      return inferExpr(expr.exp, ctx, typeEnv, expectedTy);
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
        return {
          iexpr: { tag: 'ibvar', idx: locHit.idx, ty: locHit.ty, loc: expr.l },
          ty: locHit.ty,
        };
      }
      const defIdx = defsByName.get(name);
      if (defIdx !== undefined) {
        const d = pendingDefs[defIdx];
        return {
          iexpr: { tag: 'igvar', idx: defIdx, ty: d.fnTy, loc: expr.l },
          ty: d.fnTy,
        };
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
    if (A.isSUserBlock(expr)) {
      return inferExpr(expr.body, ctx, typeEnv, expectedTy);
    }
    if (A.isSBlock(expr)) {
      return inferBlock(expr.l, expr.stmts, ctx, typeEnv, false, expectedTy);
    }
    if (A.isSLam(expr)) {
      if (expr.params.length > 0) {
        throw new StaticTypeError('Polymorphic lambdas are not supported in Phase 1', expr.l);
      }
      if (expr._check !== undefined) {
        throw new StaticTypeError('where: blocks are not supported in Phase 1', expr._checkLoc ?? expr.l);
      }
      let expParams: readonly ITy[] | undefined = undefined;
      let expRet: ITy | undefined = undefined;
      if (expectedTy !== undefined) {
        const de = deref(expectedTy);
        if (de.tag === 'arrow' && de.params.length === expr.args.length) {
          expParams = de.params;
          expRet = de.ret;
        }
      }
      const { entries, paramTys } = buildParamFrame(expr.args, typeEnv, expParams);
      const declaredRet = A.isABlank(expr.ann) ? (expRet ?? freshTVar()) : resolveBindAnn(expr.ann, typeEnv);
      const bodyCtx = [...entries, ...ctx];
      const { iexpr: bodyIr, ty: bodyTy } = inferExpr(expr.body, bodyCtx, typeEnv, declaredRet);
      constrainSub(bodyTy, declaredRet, expr.l);
      const fnTy = ityArrow(paramTys, declaredRet);
      return {
        iexpr: { tag: 'ilam', params: paramTys, body: bodyIr, retTy: declaredRet, loc: expr.l },
        ty: fnTy,
      };
    }
    if (A.isSLetExpr(expr)) {
      let curCtx = ctx;
      const bindings: { slotTy: ITy; valIr: IExpr; loc: Loc }[] = [];
      for (const b of expr.binds) {
        if (A.isSVarBind(b)) {
          throw new StaticTypeError('Mutable var bindings are not supported in Phase 1', b.l);
        }
        const info = extractSBind(b.b);
        const boundTy = resolveBindAnn(info.ann, typeEnv);
        const { iexpr: valIr, ty: valTy } = inferExpr(b.value, curCtx, typeEnv, A.isABlank(info.ann) ? undefined : boundTy);
        constrainSub(valTy, boundTy, b.l);
        bindings.push({ slotTy: boundTy, valIr, loc: b.l });
        curCtx = [{ name: info.name, ty: boundTy, shadowedInFrame: false }, ...curCtx];
      }
      const { iexpr: bodyIr, ty: bodyTy } = inferExpr(expr.body, curCtx, typeEnv, expectedTy);
      let acc = bodyIr;
      for (let i = bindings.length - 1; i >= 0; i--) {
        acc = { tag: 'ilet', ty: bindings[i].slotTy, val: bindings[i].valIr, body: acc, loc: bindings[i].loc };
      }
      return { iexpr: acc, ty: bodyTy };
    }
    if (A.isSTypeLetExpr(expr)) {
      const nextTypes = new Map<string, Ty>(typeEnv);
      for (const b of expr.binds) {
        if (A.isSNewtypeBind(b)) {
          throw new StaticTypeError('newtype is not supported in Phase 1', b.l);
        }
        if (b.params.length > 0) {
          throw new StaticTypeError('Parameterized type aliases are not supported in Phase 1', b.l);
        }
        const resolved = resolveAnnConcrete(b.ann, nextTypes);
        nextTypes.set(b.name.toname(), resolved);
      }
      return inferExpr(expr.body, ctx, nextTypes, expectedTy);
    }
    if (A.isSLetrec(expr)) {
      if (expr.binds.length === 0) {
        return inferExpr(expr.body, ctx, typeEnv, expectedTy);
      }
      const seenNames = new Set<string>();
      const funSpecs: {
        name: string | null;
        lam: A.SLam;
        paramEntries: LocalEntry[];
        paramTys: ITy[];
        retTy: ITy;
        fnTy: ITy;
        loc: Loc;
      }[] = [];
      for (const b of expr.binds) {
        const rhs = unwrapParens(b.value);
        if (!A.isSLam(rhs)) {
          throw new StaticTypeError('letrec bindings in Phase 1 must be lambda functions', b.l);
        }
        if (rhs.params.length > 0) {
          throw new StaticTypeError('Polymorphic functions are not supported in Phase 1', rhs.l);
        }
        if (rhs._check !== undefined) {
          throw new StaticTypeError('where: blocks are not supported in Phase 1', rhs._checkLoc ?? rhs.l);
        }
        const info = extractSBind(b.b);
        if (info.name !== null) {
          if (seenNames.has(info.name)) {
            throw new StaticTypeError(`Duplicate binding '${info.name}' in letrec`, b.l);
          }
          seenNames.add(info.name);
        }
        let expectedParamTys: readonly ITy[] | undefined = undefined;
        let expectedRetTy: ITy | undefined = undefined;
        if (!A.isABlank(info.ann)) {
          const bindTy = resolveBindAnn(info.ann, typeEnv);
          const dBind = deref(bindTy);
          if (dBind.tag !== 'arrow' || dBind.params.length !== rhs.args.length) {
            throw new StaticTypeError(
              `letrec binding annotation for '${info.name ?? '_'}' must be a function type of matching arity`,
              b.l
            );
          }
          expectedParamTys = dBind.params;
          expectedRetTy = dBind.ret;
        }
        const { entries: paramEntries, paramTys } = buildParamFrame(rhs.args, typeEnv, expectedParamTys);
        const retTy = A.isABlank(rhs.ann) ? (expectedRetTy ?? freshTVar()) : resolveBindAnn(rhs.ann, typeEnv);
        if (expectedRetTy !== undefined) {
          constrainSub(retTy, expectedRetTy, rhs.l);
        }
        const fnTy = ityArrow(paramTys, retTy);
        funSpecs.push({ name: info.name, lam: rhs, paramEntries, paramTys, retTy, fnTy, loc: b.l });
      }
      const recEntries: LocalEntry[] = funSpecs.map((s) => ({
        name: s.name,
        ty: s.fnTy,
        shadowedInFrame: false,
      }));
      const bodies: IExpr[] = [];
      const sigs: IFixSig[] = [];
      for (const s of funSpecs) {
        const fnCtx = [...s.paramEntries, ...recEntries, ...ctx];
        const { iexpr: bIr, ty: bTy } = inferExpr(s.lam.body, fnCtx, typeEnv, s.retTy);
        constrainSub(bTy, s.retTy, s.lam.l);
        bodies.push(bIr);
        sigs.push({ params: s.paramTys, ret: s.retTy });
      }
      defaultStrictlyDirectionalTVars(funSpecs.map((s) => s.fnTy), ctx);
      const bodyCtx = [...recEntries, ...ctx];
      const { iexpr: mainBodyIr, ty: mainBodyTy } = inferExpr(expr.body, bodyCtx, typeEnv, expectedTy);
      return {
        iexpr: { tag: 'iletrec', sigs, bodies, body: mainBodyIr, loc: expr.l },
        ty: mainBodyTy,
      };
    }
    if (A.isSCheckExpr(expr)) {
      if (A.isABlank(expr.ann)) {
        return inferExpr(expr.expr, ctx, typeEnv, expectedTy);
      }
      const target = tyToITy(resolveAnnConcrete(expr.ann, typeEnv));
      const { iexpr: inner, ty: innerTy } = inferExpr(expr.expr, ctx, typeEnv, target);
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
        const { iexpr: lIr, ty: lTy } = inferExpr(expr.left, ctx, typeEnv, ityBool);
        constrainSub(lTy, ityBool, expr.left.l);
        const { iexpr: rIr, ty: rTy } = inferExpr(expr.right, ctx, typeEnv, ityBool);
        constrainSub(rTy, ityBool, expr.right.l);
        const falseLit: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: false }, ty: tyBool, loc: expr.l };
        return {
          iexpr: { tag: 'iif', cond: lIr, thenBranch: rIr, elseBranch: falseLit, joinTy: ityBool, loc: expr.l },
          ty: ityBool,
        };
      }
      if (op === 'opor') {
        const { iexpr: lIr, ty: lTy } = inferExpr(expr.left, ctx, typeEnv, ityBool);
        constrainSub(lTy, ityBool, expr.left.l);
        const { iexpr: rIr, ty: rTy } = inferExpr(expr.right, ctx, typeEnv, ityBool);
        constrainSub(rTy, ityBool, expr.right.l);
        const trueLit: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: true }, ty: tyBool, loc: expr.l };
        return {
          iexpr: { tag: 'iif', cond: lIr, thenBranch: trueLit, elseBranch: rIr, joinTy: ityBool, loc: expr.l },
          ty: ityBool,
        };
      }
      if (op === 'op-' || op === 'op*' || op === 'op/') {
        const { iexpr: lIr, ty: lTy } = inferExpr(expr.left, ctx, typeEnv, ityNum);
        constrainSub(lTy, ityNum, expr.left.l);
        const { iexpr: rIr, ty: rTy } = inferExpr(expr.right, ctx, typeEnv, ityNum);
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
            args: [lIr, rIr],
            loc: expr.l,
          },
          ty: ityNum,
        };
      }
      if (op === 'op==') {
        const { iexpr: lIr } = inferExpr(expr.left, ctx, typeEnv);
        const { iexpr: rIr } = inferExpr(expr.right, ctx, typeEnv);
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
        const { iexpr: lIr } = inferExpr(expr.left, ctx, typeEnv);
        const { iexpr: rIr } = inferExpr(expr.right, ctx, typeEnv);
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
        const { iexpr: lIr } = inferExpr(expr.left, ctx, typeEnv);
        const { iexpr: rIr } = inferExpr(expr.right, ctx, typeEnv);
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
        const { iexpr: lIr } = inferExpr(expr.left, ctx, typeEnv);
        const { iexpr: rIr } = inferExpr(expr.right, ctx, typeEnv);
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
      if (op === 'op+') {
        const { iexpr: lIr, ty: lTy } = inferExpr(expr.left, ctx, typeEnv, expectedTy);
        const { iexpr: rIr, ty: rTy } = inferExpr(expr.right, ctx, typeEnv, lTy);
        unify(lTy, rTy, expr.l);
        const dl = deref(lTy);
        if (dl.tag === 'num') {
          return {
            iexpr: { tag: 'iprim', prim: 'num-add', paramTys: [tyNum, tyNum], retTy: tyNum, args: [lIr, rIr], loc: expr.l },
            ty: ityNum,
          };
        }
        if (dl.tag === 'str') {
          return {
            iexpr: { tag: 'iprim', prim: 'str-append', paramTys: [tyStr, tyStr], retTy: tyStr, args: [lIr, rIr], loc: expr.l },
            ty: ityStr,
          };
        }
        if (dl.tag === 'tvar') {
          const ovNode: Extract<IExpr, { tag: 'ioverload' }> = {
            tag: 'ioverload',
            op: '+',
            operandTy: dl,
            left: lIr,
            right: rIr,
            loc: expr.l,
          };
          overloadNodes.push(ovNode);
          return { iexpr: ovNode, ty: dl };
        }
        throw new StaticTypeError("Operator '+' requires both operands to be Number or both to be String", expr.l);
      }
      if (op === 'op<' || op === 'op<=' || op === 'op>' || op === 'op>=') {
        const { iexpr: lIr, ty: lTy } = inferExpr(expr.left, ctx, typeEnv);
        const { iexpr: rIr, ty: rTy } = inferExpr(expr.right, ctx, typeEnv, lTy);
        unify(lTy, rTy, expr.l);
        const dl = deref(lTy);
        const shortOp = op.substring(2) as '<' | '<=' | '>' | '>=';
        if (dl.tag === 'num') {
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
              args: [lIr, rIr],
              loc: expr.l,
            },
            ty: ityBool,
          };
        }
        if (dl.tag === 'str') {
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
              args: [lIr, rIr],
              loc: expr.l,
            },
            ty: ityBool,
          };
        }
        if (dl.tag === 'tvar') {
          const ovNode: Extract<IExpr, { tag: 'ioverload' }> = {
            tag: 'ioverload',
            op: shortOp,
            operandTy: dl,
            left: lIr,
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
      throw new StaticTypeError(`Unsupported operator '${op}' in Phase 1`, expr.l);
    }
    if (A.isSIf(expr)) {
      throw new StaticTypeError('if expression requires an else: branch (use when for one-armed conditionals)', expr.l);
    }
    if (A.isSIfElse(expr)) {
      return inferBranches(expr.l, expr.branches, expr._else, ctx, typeEnv, expectedTy);
    }
    if (A.isSIfPipe(expr)) {
      const noMatchElse: IExpr = {
        tag: 'iraise',
        expr: { tag: 'ilit', lit: { tag: 'str', val: 'ask: no matching branch' }, ty: tyStr, loc: expr.l },
        loc: expr.l,
      };
      return inferBranchesWithIElse(expr.l, expr.branches, noMatchElse, ityBot, ctx, typeEnv, expectedTy);
    }
    if (A.isSIfPipeElse(expr)) {
      return inferBranches(expr.l, expr.branches, expr._else, ctx, typeEnv, expectedTy);
    }
    if (A.isSWhen(expr)) {
      const { iexpr: condIr, ty: condTy } = inferExpr(expr.test, ctx, typeEnv, ityBool);
      constrainSub(condTy, ityBool, expr.test.l);
      const { iexpr: bodyIr } = inferExpr(expr.block, ctx, typeEnv);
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
        const bEntry = isUnshadowedBuiltin(fnUnwrapped.id.toname(), ctx);
        if (bEntry !== undefined) {
          return inferBuiltinCall(expr.l, fnUnwrapped.id.toname(), bEntry, expr.args, ctx, typeEnv);
        }
      }
      const { iexpr: fnIr, ty: fnTy } = inferExpr(expr._fun, ctx, typeEnv);
      const dFn = deref(fnTy);
      if (dFn.tag === 'arrow') {
        if (dFn.params.length !== expr.args.length) {
          throw new StaticTypeError(
            `Function expects ${dFn.params.length} arguments, got ${expr.args.length}`,
            expr.l
          );
        }
        const argIrs: IExpr[] = [];
        for (let i = 0; i < expr.args.length; i++) {
          const { iexpr: aIr, ty: aTy } = inferExpr(expr.args[i], ctx, typeEnv, dFn.params[i]);
          constrainSub(aTy, dFn.params[i], expr.args[i].l);
          argIrs.push(aIr);
        }
        return {
          iexpr: { tag: 'iapp', fn: fnIr, fnParamTys: dFn.params, fnRetTy: dFn.ret, args: argIrs, loc: expr.l },
          ty: dFn.ret,
        };
      }
      if (dFn.tag === 'tvar') {
        const paramTys: ITy[] = expr.args.map(() => freshTVar());
        const retTy: ITy = expectedTy ?? freshTVar();
        unify(dFn, ityArrow(paramTys, retTy), expr.l);
        const argIrs: IExpr[] = [];
        for (let i = 0; i < expr.args.length; i++) {
          const { iexpr: aIr, ty: aTy } = inferExpr(expr.args[i], ctx, typeEnv, paramTys[i]);
          constrainSub(aTy, paramTys[i], expr.args[i].l);
          argIrs.push(aIr);
        }
        return {
          iexpr: { tag: 'iapp', fn: fnIr, fnParamTys: paramTys, fnRetTy: retTy, args: argIrs, loc: expr.l },
          ty: retTy,
        };
      }
      if (dFn.tag === 'bot') {
        const argIrs: IExpr[] = [];
        const paramTys: ITy[] = [];
        for (let i = 0; i < expr.args.length; i++) {
          const { iexpr: aIr, ty: aTy } = inferExpr(expr.args[i], ctx, typeEnv);
          argIrs.push(aIr);
          paramTys.push(aTy);
        }
        return {
          iexpr: { tag: 'iapp', fn: fnIr, fnParamTys: paramTys, fnRetTy: ityBot, args: argIrs, loc: expr.l },
          ty: ityBot,
        };
      }
      const cFn = toConcreteNoDefault(dFn);
      if (cFn) {
        const leaves = collectUnionArrowLeaves(cFn, expr.args.length);
        if (leaves !== null && leaves.length > 0) {
          const argIrs: IExpr[] = [];
          const argTys: ITy[] = [];
          for (let i = 0; i < expr.args.length; i++) {
            const { iexpr: aIr, ty: aTy } = inferExpr(expr.args[i], ctx, typeEnv);
            for (const lf of leaves) {
              constrainSub(aTy, tyToITy(lf.params[i]), expr.args[i].l);
            }
            argIrs.push(aIr);
            argTys.push(aTy);
          }
          let retJoin = tyToITy(leaves[0].ret);
          for (let j = 1; j < leaves.length; j++) {
            retJoin = joinInferTypes(retJoin, tyToITy(leaves[j].ret), expr.l);
          }
          return {
            iexpr: { tag: 'iapp', fn: fnIr, fnParamTys: argTys, fnRetTy: retJoin, args: argIrs, loc: expr.l },
            ty: retJoin,
          };
        }
      }
      throw new StaticTypeError('Attempted to call a non-function value', expr.l);
    }

    throw new StaticTypeError(`Unsupported construct '${expr.$name}' in Static Pyret Phase 1`, (expr as any).l ?? dummyLoc);
  }

  function inferBuiltinCall(
    loc: Loc,
    name: string,
    entry: BuiltinEntry,
    args: readonly A.Expr[],
    ctx: readonly LocalEntry[],
    typeEnv: TypeEnv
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
          const { iexpr: aIr, ty: aTy } = inferExpr(args[i], ctx, typeEnv, pITy);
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
        const { iexpr: aIr } = inferExpr(args[0], ctx, typeEnv);
        return {
          iexpr: { tag: 'iraise', expr: aIr, loc },
          ty: ityBot,
        };
      }
      case 'print': {
        if (args.length !== 1) {
          throw new StaticTypeError(`Builtin '${name}' expects 1 argument, got ${args.length}`, loc);
        }
        const { iexpr: aIr, ty: aTy } = inferExpr(args[0], ctx, typeEnv);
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
        const { iexpr: aIr, ty: aTy } = inferExpr(args[0], ctx, typeEnv, ityNum);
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
        const { iexpr: tolIr, ty: tolTy } = inferExpr(args[0], ctx, typeEnv, ityNum);
        constrainSub(tolTy, ityNum, args[0].l);
        const checkedTol: IExpr = {
          tag: 'iprim',
          prim: 'check-non-neg-tol',
          paramTys: [tyNum],
          retTy: tyNum,
          args: [tolIr],
          loc,
        };
        const elemITy = tyToITy(entry.elemTy);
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
    typeEnv: TypeEnv,
    expectedTy?: ITy
  ): { iexpr: IExpr; ty: ITy } {
    const { iexpr: elseIr, ty: elseTy } = inferExpr(elseAst, ctx, typeEnv, expectedTy);
    return inferBranchesWithIElse(loc, branches, elseIr, elseTy, ctx, typeEnv, expectedTy);
  }

  function inferBranchesWithIElse(
    loc: Loc,
    branches: readonly (A.IfBranch | A.IfPipeBranch)[],
    elseIr: IExpr,
    elseTy: ITy,
    ctx: readonly LocalEntry[],
    typeEnv: TypeEnv,
    expectedTy?: ITy
  ): { iexpr: IExpr; ty: ITy } {
    if (branches.length === 0) {
      throw new StaticTypeError('Conditional requires at least one branch', loc);
    }
    const elabBranches: { condIr: IExpr; bodyIr: IExpr; bodyTy: ITy; loc: Loc }[] = [];
    for (const br of branches) {
      const { iexpr: condIr, ty: condTy } = inferExpr(br.test, ctx, typeEnv, ityBool);
      constrainSub(condTy, ityBool, br.test.l);
      const { iexpr: bodyIr, ty: bodyTy } = inferExpr(br.body, ctx, typeEnv, expectedTy);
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

  function inferBlock(
    blockLoc: Loc,
    stmts: readonly A.Expr[],
    ctx: readonly LocalEntry[],
    typeEnv: TypeEnv,
    isTopLevel: boolean,
    expectedTy?: ITy
  ): { iexpr: IExpr; ty: ITy } {
    const pendingContracts = new Map<string, { ty: Ty; loc: Loc }>();

    function step(
      idx: number,
      curCtx: readonly LocalEntry[],
      curTypes: TypeEnv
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
        if (stmt.params.length > 0) {
          throw new StaticTypeError('Parameterized type aliases are not supported in Phase 1', stmt.l);
        }
        const resolved = resolveAnnConcrete(stmt.ann, curTypes);
        const nextTypes = new Map<string, Ty>(curTypes);
        nextTypes.set(stmt.name.toname(), resolved);
        return step(idx + 1, curCtx, nextTypes);
      }

      if (A.isSContract(stmt) || A.isSFun(stmt)) {
        let scan = idx;
        const groupFuns: A.SFun[] = [];
        let curGroupTypes = new Map<string, Ty>(curTypes);
        while (scan < stmts.length) {
          const cur = stmts[scan];
          if (A.isSContract(cur)) {
            if (cur.params.length > 0) {
              throw new StaticTypeError('Polymorphic contracts are not supported in Phase 1', cur.l);
            }
            const cTy = resolveAnnConcrete(cur.ann, curGroupTypes);
            pendingContracts.set(cur.name.toname(), { ty: cTy, loc: cur.l });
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
          return step(scan, curCtx, curGroupTypes);
        }

        if (!isTopLevel && scan >= stmts.length) {
          throw new StaticTypeError('Block cannot end with a function definition', groupFuns[groupFuns.length - 1].l);
        }

        const seenInGroup = new Set<string>();
        for (const f of groupFuns) {
          if (f.params.length > 0) {
            throw new StaticTypeError('Polymorphic functions are not supported in Phase 1', f.l);
          }
          if (f._check !== undefined) {
            throw new StaticTypeError('where: blocks are not supported in Phase 1', f._checkLoc ?? f.l);
          }
          if (seenInGroup.has(f.name)) {
            throw new StaticTypeError(`Duplicate function definition '${f.name}' in mutual block`, f.l);
          }
          seenInGroup.add(f.name);
        }

        if (isTopLevel && curCtx.length === 0) {
          const groupIndices: number[] = [];
          const groupParamFrames: LocalEntry[][] = [];
          for (const f of groupFuns) {
            const contract = pendingContracts.get(f.name);
            let expParams: readonly ITy[] | undefined = undefined;
            let expRet: ITy | undefined = undefined;
            if (contract !== undefined) {
              pendingContracts.delete(f.name);
              if (contract.ty.tag !== 'arrow' || contract.ty.params.length !== f.args.length) {
                throw new StaticTypeError(
                  `Contract for '${f.name}' must be a function type with ${f.args.length} parameter(s)`,
                  contract.loc
                );
              }
              expParams = contract.ty.params.map(tyToITy);
              expRet = tyToITy(contract.ty.ret);
            }
            const { entries, paramTys } = buildParamFrame(f.args, curGroupTypes, expParams);
            const retTy = A.isABlank(f.ann) ? (expRet ?? freshTVar()) : resolveBindAnn(f.ann, curGroupTypes);
            if (expRet !== undefined) {
              constrainSub(retTy, expRet, f.l);
            }
            const fnTy = ityArrow(paramTys, retTy);
            const defIdx = pendingDefs.length;
            pendingDefs.push({ name: f.name, paramTys, retTy, fnTy, loc: f.l });
            defsByName.set(f.name, defIdx);
            groupIndices.push(defIdx);
            groupParamFrames.push(entries);
          }
          for (let j = 0; j < groupFuns.length; j++) {
            const f = groupFuns[j];
            const def = pendingDefs[groupIndices[j]];
            const fnCtx = [...groupParamFrames[j]];
            const { iexpr: bIr, ty: bTy } = inferExpr(f.body, fnCtx, curGroupTypes, def.retTy);
            constrainSub(bTy, def.retTy, f.l);
            def.body = bIr;
          }
          defaultStrictlyDirectionalTVars(
            groupIndices.map((idx2) => pendingDefs[idx2].fnTy),
            []
          );
          return step(scan, curCtx, curGroupTypes);
        } else {
          const specs: {
            f: A.SFun;
            entries: LocalEntry[];
            paramTys: ITy[];
            retTy: ITy;
            fnTy: ITy;
          }[] = [];
          for (const f of groupFuns) {
            const contract = pendingContracts.get(f.name);
            let expParams: readonly ITy[] | undefined = undefined;
            let expRet: ITy | undefined = undefined;
            if (contract !== undefined) {
              pendingContracts.delete(f.name);
              if (contract.ty.tag !== 'arrow' || contract.ty.params.length !== f.args.length) {
                throw new StaticTypeError(
                  `Contract for '${f.name}' must be a function type with ${f.args.length} parameter(s)`,
                  contract.loc
                );
              }
              expParams = contract.ty.params.map(tyToITy);
              expRet = tyToITy(contract.ty.ret);
            }
            const { entries, paramTys } = buildParamFrame(f.args, curGroupTypes, expParams);
            const retTy = A.isABlank(f.ann) ? (expRet ?? freshTVar()) : resolveBindAnn(f.ann, curGroupTypes);
            if (expRet !== undefined) {
              constrainSub(retTy, expRet, f.l);
            }
            const fnTy = ityArrow(paramTys, retTy);
            specs.push({ f, entries, paramTys, retTy, fnTy });
          }
          const recEntries: LocalEntry[] = specs.map((s) => ({
            name: s.f.name,
            ty: s.fnTy,
            shadowedInFrame: false,
          }));
          const bodies: IExpr[] = [];
          const sigs: IFixSig[] = [];
          for (const s of specs) {
            const fnCtx = [...s.entries, ...recEntries, ...curCtx];
            const { iexpr: bIr, ty: bTy } = inferExpr(s.f.body, fnCtx, curGroupTypes, s.retTy);
            constrainSub(bTy, s.retTy, s.f.l);
            bodies.push(bIr);
            sigs.push({ params: s.paramTys, ret: s.retTy });
          }
          defaultStrictlyDirectionalTVars(
            specs.map((s) => s.fnTy),
            curCtx
          );
          const nextCtx = [...recEntries, ...curCtx];
          const { iexpr: restIr, ty: restTy } = step(scan, nextCtx, curGroupTypes);
          return {
            iexpr: { tag: 'iletrec', sigs, bodies, body: restIr, loc: groupFuns[0].l },
            ty: restTy,
          };
        }
      }

      if (A.isSLet(stmt)) {
        if (!isTopLevel && idx === stmts.length - 1) {
          throw new StaticTypeError('Block cannot end with a let binding', stmt.l);
        }
        const info = extractSBind(stmt.name);
        let boundTy = resolveBindAnn(info.ann, curTypes);
        if (info.name !== null) {
          const contract = pendingContracts.get(info.name);
          if (contract !== undefined) {
            pendingContracts.delete(info.name);
            const cITy = tyToITy(contract.ty);
            if (A.isABlank(info.ann)) {
              boundTy = cITy;
            } else {
              unify(boundTy, cITy, stmt.l);
            }
          }
        }
        const { iexpr: valIr, ty: valTy } = inferExpr(
          stmt.value,
          curCtx,
          curTypes,
          hasTVar(boundTy) ? undefined : boundTy
        );
        constrainSub(valTy, boundTy, stmt.l);
        const nextCtx = [{ name: info.name, ty: boundTy, shadowedInFrame: false }, ...curCtx];
        const { iexpr: restIr, ty: restTy } = step(idx + 1, nextCtx, curTypes);
        return {
          iexpr: { tag: 'ilet', ty: boundTy, val: valIr, body: restIr, loc: stmt.l },
          ty: restTy,
        };
      }

      if (idx === stmts.length - 1) {
        for (const [cName, cInfo] of pendingContracts) {
          throw new StaticTypeError(`Contract for '${cName}' has no matching definition`, cInfo.loc);
        }
        return inferExpr(stmt, curCtx, curTypes, expectedTy);
      }

      const { iexpr: firstIr } = inferExpr(stmt, curCtx, curTypes);
      const { iexpr: restIr, ty: restTy } = step(idx + 1, curCtx, curTypes);
      return {
        iexpr: { tag: 'iseq', first: firstIr, second: restIr, loc: stmt.l },
        ty: restTy,
      };
    }

    return step(0, ctx, typeEnv);
  }

  const topBlock = A.isSBlock(program.block) ? program.block.stmts : [program.block];
  const { iexpr: mainIExpr, ty: mainITy } = inferBlock(program.l, topBlock, [], new Map(), true);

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
    collectVariance(d.fnTy, 1, globalCov, globalContra);
  }
  collectVariance(mainITy, 1, globalCov, globalContra);

  for (const tv of allTVars) {
    if (tv.link === undefined && tv.upperBounds.length > 0) {
      let chosen = tv.upperBounds[0];
      for (let i = 1; i < tv.upperBounds.length; i++) {
        constrainSub(chosen, tv.upperBounds[i], dummyLoc);
      }
      if (deref(chosen).tag !== 'tvar') {
        tv.link = chosen;
      }
    }
  }

  for (const tv of allTVars) {
    if (tv.link === undefined) {
      const inCov = globalCov.has(tv.id);
      const inContra = globalContra.has(tv.id);
      if (inContra && !inCov) {
        tv.link = ityTop;
      } else if (inCov && !inContra) {
        tv.link = ityBot;
      } else {
        tv.link = ityTop;
      }
    }
  }

  function zonkTy(t: ITy): Ty {
    const d = deref(t);
    switch (d.tag) {
      case 'tvar':
        return tyTop;
      case 'num':
        return tyNum;
      case 'str':
        return tyStr;
      case 'bool':
        return tyBool;
      case 'nothing':
        return tyNothing;
      case 'top':
        return tyTop;
      case 'bot':
        return tyBot;
      case 'arrow':
        return tyArrow(d.params.map(zonkTy), zonkTy(d.ret));
      case 'union':
        return tyUnion(zonkTy(d.left), zonkTy(d.right));
    }
  }

  function zonkCheck(ie: IExpr, expected: Ty, fallbackLoc?: Loc): Expr {
    const { expr, ty } = zonkExpr(ie);
    if (tyEq(ty, expected)) {
      return expr;
    }
    const loc = expr.loc ?? fallbackLoc;
    if (!isSubtype(ty, expected)) {
      throw new StaticTypeError(
        `Type mismatch: ${formatTy(ty)} is not a subtype of ${formatTy(expected)}`,
        loc ?? dummyLoc
      );
    }
    if (expr.tag === 'sub') {
      return { tag: 'sub', expr: expr.expr, ty: expected, loc };
    }
    return { tag: 'sub', expr, ty: expected, loc };
  }

  function zonkExpr(ie: IExpr): { expr: Expr; ty: Ty } {
    switch (ie.tag) {
      case 'iconst':
        return { expr: ie.expr, ty: ie.ty };
      case 'ibvar':
        return { expr: { tag: 'bvar', idx: ie.idx, loc: ie.loc }, ty: zonkTy(ie.ty) };
      case 'igvar':
        return { expr: { tag: 'gvar', idx: ie.idx, loc: ie.loc }, ty: zonkTy(ie.ty) };
      case 'ilit':
        return { expr: { tag: 'lit', lit: ie.lit, loc: ie.loc }, ty: ie.ty };
      case 'ilam': {
        const cParams = ie.params.map(zonkTy);
        const cRet = zonkTy(ie.retTy);
        const cBody = zonkCheck(ie.body, cRet, ie.loc);
        return {
          expr: { tag: 'lam', params: cParams, body: cBody, loc: ie.loc },
          ty: tyArrow(cParams, cRet),
        };
      }
      case 'iletrec': {
        const cSigs = ie.sigs.map((s) => ({
          params: s.params.map(zonkTy),
          ret: zonkTy(s.ret),
        }));
        const cBodies = ie.bodies.map((b, j) => zonkCheck(b, cSigs[j].ret, ie.loc));
        const { expr: cBody, ty: cBodyTy } = zonkExpr(ie.body);
        return {
          expr: { tag: 'letrec', sigs: cSigs, bodies: cBodies, body: cBody, loc: ie.loc },
          ty: cBodyTy,
        };
      }
      case 'iapp': {
        const cParams = ie.fnParamTys.map(zonkTy);
        const cRet = zonkTy(ie.fnRetTy);
        const expectedFnTy = tyArrow(cParams, cRet);
        const cFn = zonkCheck(ie.fn, expectedFnTy, ie.loc);
        const cArgs = ie.args.map((a, i) => zonkCheck(a, cParams[i], ie.loc));
        return {
          expr: { tag: 'app', fn: cFn, args: cArgs, loc: ie.loc },
          ty: cRet,
        };
      }
      case 'iprim': {
        const cArgs = ie.args.map((a, i) => zonkCheck(a, ie.paramTys[i], ie.loc));
        return {
          expr: { tag: 'prim', prim: ie.prim, args: cArgs, loc: ie.loc },
          ty: ie.retTy,
        };
      }
      case 'ilet': {
        const cTy = zonkTy(ie.ty);
        const cVal = zonkCheck(ie.val, cTy, ie.loc);
        const { expr: cBody, ty: cBodyTy } = zonkExpr(ie.body);
        return {
          expr: { tag: 'let', ty: cTy, val: cVal, body: cBody, loc: ie.loc },
          ty: cBodyTy,
        };
      }
      case 'iif': {
        const cCond = zonkCheck(ie.cond, tyBool, ie.loc);
        const cJoin = zonkTy(ie.joinTy);
        const cThen = zonkCheck(ie.thenBranch, cJoin, ie.loc);
        const cElse = zonkCheck(ie.elseBranch, cJoin, ie.loc);
        return {
          expr: { tag: 'if', cond: cCond, thenBranch: cThen, elseBranch: cElse, loc: ie.loc },
          ty: cJoin,
        };
      }
      case 'iseq': {
        const { expr: cFirst } = zonkExpr(ie.first);
        const { expr: cSecond, ty: cSecondTy } = zonkExpr(ie.second);
        return {
          expr: { tag: 'seq', first: cFirst, second: cSecond, loc: ie.loc },
          ty: cSecondTy,
        };
      }
      case 'iraise': {
        const cArg = zonkCheck(ie.expr, tyTop, ie.loc);
        return {
          expr: { tag: 'raise', expr: cArg, loc: ie.loc },
          ty: tyBot,
        };
      }
      case 'iascribe': {
        const cTarget = zonkTy(ie.targetTy);
        const cExpr = zonkCheck(ie.expr, cTarget, ie.loc);
        return { expr: cExpr, ty: cTarget };
      }
      case 'ioverload': {
        const cOpTy = zonkTy(ie.operandTy);
        if (cOpTy.tag !== 'num' && cOpTy.tag !== 'str') {
          throw new StaticTypeError(
            `Operator '${ie.op}' requires both operands to be Number or both to be String`,
            ie.loc
          );
        }
        const cLeft = zonkCheck(ie.left, cOpTy, ie.loc);
        const cRight = zonkCheck(ie.right, cOpTy, ie.loc);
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

  const defs: DefEntry[] = pendingDefs.map((d) => {
    const cParams = d.paramTys.map(zonkTy);
    const cRet = zonkTy(d.retTy);
    const cBody = zonkCheck(d.body!, cRet, d.loc);
    return {
      name: d.name,
      ty: tyArrow(cParams, cRet),
      body: { tag: 'lam', params: cParams, body: cBody, loc: d.loc },
    };
  });

  const mainTy = zonkTy(mainITy);
  const mainExpr = zonkCheck(mainIExpr, mainTy, program.l);

  return {
    defs,
    main: mainExpr,
    mainTy,
  };
}

export function elaborateSource(src: string, opts?: InferOptions): CoreProgram {
  const prog = parseStaticSurface(src, opts?.uri ?? 'interactions');
  return inferProgram(prog, opts);
}
