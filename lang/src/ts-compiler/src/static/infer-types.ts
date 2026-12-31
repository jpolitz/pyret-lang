import * as A from '../ast';
import { Loc, dummyLoc } from '../srcloc';
import { StaticCompileError, StaticTypeError } from './errors';
import { InferContext } from './infer-context';
import { zonkColKey } from './infer-unify';
import {
  AdtDecl,
  ColKey,
  CoreModuleDAG,
  CoreModuleUnit,
  DefEntry,
  Expr,
  GroundTag,
  Lit,
  NumVal,
  PolyBinder,
  PrimName,
  Schema,
  Ty,
  Variance,
  VariantDecl,
  colKeyLit,
  tyBot,
  tySingStr,
  tyStr,
} from './ir';
import { ModuleStoreStats, StaticModuleStore } from './module-store';
import { staticSurfaceParse } from './parse';
import { UrlFileMode } from './resource-loader';
import { getStaticTroveSource } from './stdlib';
import { SurfaceUnionAlias, shiftKey } from './types';
import type { WireVcBinderEntry, WireVcPathFact } from './wire';

export function parseStaticSurface(src: string, uri: string = 'interactions'): A.Program {
  return staticSurfaceParse(src, uri);
}

const parsedTroveAstCache = new Map<string, A.Program>();

export function getParsedTroveProgram(modName: string): A.Program {
  const cached = parsedTroveAstCache.get(modName);
  if (cached !== undefined) return cached;
  const src = getStaticTroveSource(modName);
  if (src === undefined) {
    throw new StaticCompileError('module-load-error', `Unknown static-trove module '${modName}'`, dummyLoc);
  }
  const prog = parseStaticSurface(src, `static-trove/${modName}.arr`);
  parsedTroveAstCache.set(modName, prog);
  return prog;
}

export function hasStaticUseHeaderInSource(src: string, uri: string = 'check-header'): boolean {
  try {
    const prog = parseStaticSurface(src, uri);
    return prog._use !== undefined && prog._use.n.toname() === 'static';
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

export interface DeferredExtendInfo {
  readonly updates: readonly { readonly name: string; readonly ty: ITy; readonly fieldLoc: Loc; readonly valLoc: Loc }[];
  readonly resTy: ITy;
  readonly loc: Loc;
}

export interface UVarNode {
  readonly tag: 'uvar';
  readonly id: number;
  level: number;
  link?: ITy;
  upperBounds: ITy[];
  noSurfaceMethLoc?: Loc;
  generalizedParamId?: number;
  deferredDotFields?: Map<string, { ty: ITy; loc: Loc }>;
  deferredExtends?: DeferredExtendInfo[];
}

export interface KUVarNode {
  readonly tag: 'kuvar';
  readonly id: number;
  level: number;
  link?: IColKey;
  generalizedParamId?: number;
  avoid: IColKey[];
}

export interface RUVarNode {
  readonly tag: 'ruvar';
  readonly id: number;
  level: number;
  linkSchema?: ISchema;
  generalizedParamId?: number;
  avoid: IColKey[];
  defaultToSlushTop?: boolean;
  requiresNonSlush?: boolean;
}

export type IColKey =
  | { readonly tag: 'klit'; readonly name: string }
  | { readonly tag: 'kskolem'; readonly id: number; readonly name: string }
  | { readonly tag: 'kdb'; readonly idx: number }
  | KUVarNode;

export interface ISchemaEntry {
  readonly key: IColKey;
  readonly ty: ITy;
}

export type IRowTail =
  | { readonly tag: 'closed' }
  | { readonly tag: 'slush'; readonly ty: ITy }
  | { readonly tag: 'rskolem'; readonly id: number; readonly name: string }
  | { readonly tag: 'rdb'; readonly idx: number }
  | RUVarNode;

export interface ISchema {
  readonly entries: readonly ISchemaEntry[];
  readonly tail: IRowTail;
  readonly ordered: boolean;
}

export type IPolyBinder =
  | { readonly kind: 'ty'; readonly id: number; readonly name?: string; surfaceIdx?: number }
  | { readonly kind: 'key'; readonly id: number; readonly name?: string; avoid: IColKey[]; surfaceIdx?: number }
  | { readonly kind: 'row'; readonly id: number; readonly name?: string; avoid: IColKey[]; surfaceIdx?: number };

export type IPolyArg =
  | { readonly kind: 'ty'; readonly ty: ITy }
  | { readonly kind: 'key'; readonly key: IColKey; readonly avoid: readonly IColKey[] }
  | { readonly kind: 'row'; readonly schema: ISchema; readonly avoid: readonly IColKey[] };

export interface IRecordField {
  readonly name: string;
  readonly ty: ITy;
}

export interface IDataArg {
  readonly variance: Variance;
  readonly ty: ITy;
}

export type IValIndex =
  | {
      readonly kind: 'global';
      readonly defIdx: number;
      readonly derefTopRef: boolean;
      readonly label: string;
    }
  | {
      readonly kind: 'local';
      readonly symId: number;
      readonly level: number;
      readonly label: string;
    }
  | {
      readonly kind: 'param';
      readonly arrowDepth: number;
      readonly paramIdx: number;
      readonly label: string;
    };

export interface RefineValParam {
  readonly name: string;
  readonly ty: ITy;
}

export interface RefineMeta {
  readonly refineId: number;
  readonly name: string;
  readonly isInlinePred: boolean;
  readonly inlinePredKey?: string;
  readonly binders: readonly IPolyBinder[];
  variances: Variance[];
  readonly valParams: readonly RefineValParam[];
  readonly baseTy: ITy;
  readonly hasPredicate: boolean;
  predDefIdx: number;
  coreDecl?: import('./ir').RefineDecl;
}

export interface RecordedAsCast {
  readonly loc: Loc;
  readonly kind: 'inferred' | 'explicit' | 'elided' | 'verified';
  readonly origKind?: 'inferred' | 'explicit';
  readonly refineName: string;
  readonly fromTypeText: string;
  readonly toTypeText: string;
  readonly vcHash?: string;
  readonly leanModuleName?: string;
  readonly leanVcSource?: string;
  readonly isPredicateStoreFree?: boolean;
}

export interface ExtractedCoreVc {
  readonly siteId: number;
  readonly loc: Loc;
  readonly castKind: 'inferred' | 'explicit';
  readonly refineName: string;
  readonly fromTypeText: string;
  readonly toTypeText: string;
  readonly vcHash: string;
  readonly leanModuleName: string;
  readonly leanVcSource: string;
  readonly isPredicateStoreFree: boolean;
  readonly binders: readonly WireVcBinderEntry[];
  readonly pathFacts: readonly WireVcPathFact[];
  readonly valExpr: Expr;
  readonly condOnBvar0Expr: Expr;
}

export interface VcSolverContext {
  readonly adts: readonly AdtDecl[];
  readonly defs: readonly DefEntry[];
  readonly leafUri: string;
}

export type VcSolverDecision =
  | 'proved'
  | 'unknown'
  | { readonly status: 'proved' }
  | { readonly status: 'unknown' }
  | { readonly status: 'counterexample'; readonly message?: string };

export type VcSolverFn = (
  vcs: readonly ExtractedCoreVc[],
  context: VcSolverContext
) => ReadonlyMap<string, VcSolverDecision> | Readonly<Record<string, VcSolverDecision>> | undefined | void;

export interface ExtractedCoreVcsResult {
  readonly vcs: readonly ExtractedCoreVc[];
  readonly context: VcSolverContext;
  readonly recordedAsCasts: readonly RecordedAsCast[];
}

export interface ParamBinderHint {
  readonly name: string | null;
  readonly symId?: number;
}

export interface LetBinderHint {
  readonly name: string | null;
  readonly symId?: number;
  readonly isPolyOrRef?: boolean;
}

export interface CastSiteHintMeta {
  readonly castRecordIdx: number;
  readonly stepCountForCast: number;
}

export interface CasesFieldBinderHint {
  readonly name: string | null;
  readonly symId?: number;
  readonly ty: ITy;
}

export interface IMuObjNode {
  readonly tag: 'imu_obj';
  readonly paramId: number;
  fields: IRecordField[];
}

export type ITy =
  | { readonly tag: 'num' }
  | { readonly tag: 'str' }
  | { readonly tag: 'sing_str'; readonly key: IColKey }
  | { readonly tag: 'bool' }
  | { readonly tag: 'nothing' }
  | { readonly tag: 'top' }
  | { readonly tag: 'bot' }
  | { readonly tag: 'skolem'; readonly id: number; readonly name: string }
  | { readonly tag: 'dbvar'; readonly idx: number }
  | { readonly tag: 'arrow'; readonly params: readonly ITy[]; readonly ret: ITy }
  | { readonly tag: 'meth'; readonly selfTy: ITy; readonly fnTy: ITy }
  | { readonly tag: 'forall_skolem'; readonly paramId: number; readonly surfaceIdx?: number; readonly body: ITy }
  | { readonly tag: 'forall_db'; readonly body: ITy }
  | { readonly tag: 'forall_key_skolem'; readonly paramId: number; readonly surfaceIdx?: number; readonly avoid: readonly IColKey[]; readonly body: ITy }
  | { readonly tag: 'forall_key_db'; readonly avoid: readonly IColKey[]; readonly body: ITy }
  | { readonly tag: 'forall_row_skolem'; readonly paramId: number; readonly surfaceIdx?: number; readonly avoid: readonly IColKey[]; readonly body: ITy }
  | { readonly tag: 'forall_row_db'; readonly avoid: readonly IColKey[]; readonly body: ITy }
  | { readonly tag: 'mu_db'; readonly body: ITy }
  | IMuObjNode
  | { readonly tag: 'tuple'; readonly elems: readonly ITy[] }
  | { readonly tag: 'record'; readonly fields: readonly IRecordField[]; readonly selfMu?: IMuObjNode }
  | { readonly tag: 'open_rec'; readonly schema: ISchema }
  | { readonly tag: 'table'; readonly schema: ISchema }
  | { readonly tag: 'row'; readonly schema: ISchema }
  | { readonly tag: 'ref'; readonly ty: ITy }
  | { readonly tag: 'raw_array'; readonly ty: ITy }
  | { readonly tag: 'data'; readonly adtId: number; readonly args: readonly IDataArg[] }
  | {
      readonly tag: 'refine';
      readonly refineId: number;
      readonly args: readonly IDataArg[];
      readonly valArgs: readonly IValIndex[];
      readonly unfolded: ITy;
    }
  | { readonly tag: 'union'; readonly left: ITy; readonly right: ITy }
  | UVarNode;

export const ityNum: ITy = { tag: 'num' };

export const ityStr: ITy = { tag: 'str' };

export const itySingStr = (key: IColKey): ITy => ({ tag: 'sing_str', key });

export const iklit = (name: string): IColKey => ({ tag: 'klit', name });

export const ityBool: ITy = { tag: 'bool' };

export const ityNothing: ITy = { tag: 'nothing' };

export const ityTop: ITy = { tag: 'top' };

export const ityBot: ITy = { tag: 'bot' };

export const ityArrow = (params: readonly ITy[], ret: ITy): ITy => ({ tag: 'arrow', params, ret });

export const ityMeth = (selfTy: ITy, fnTy: ITy): ITy => ({ tag: 'meth', selfTy, fnTy });

let nextClonedMuParamId = -1000000;

export function freshClonedMuParamId(): number {
  nextClonedMuParamId -= 1;
  return nextClonedMuParamId;
}

export const ityTuple = (elems: readonly ITy[]): ITy => ({ tag: 'tuple', elems });

export const ityRecord = (fields: readonly IRecordField[], selfMu?: IMuObjNode): ITy =>
  selfMu ? { tag: 'record', fields, selfMu } : { tag: 'record', fields };

export const ityOpenRec = (schema: ISchema): ITy => ({ tag: 'open_rec', schema });

export const ityTable = (schema: ISchema): ITy => ({ tag: 'table', schema });

export const ityRow = (schema: ISchema): ITy => ({ tag: 'row', schema });

export const ityRef = (ty: ITy): ITy => ({ tag: 'ref', ty });

export const ityRawArray = (ty: ITy): ITy => ({ tag: 'raw_array', ty });

export const ityData = (adtId: number, args: readonly IDataArg[]): ITy => ({ tag: 'data', adtId, args });

export const ityRefine = (
  refineId: number,
  args: readonly IDataArg[],
  valArgs: readonly IValIndex[],
  unfolded: ITy
): ITy => ({
  tag: 'refine',
  refineId,
  args,
  valArgs,
  unfolded,
});

export function unfoldRefineOnce(t: ITy): ITy {
  const d = deref(t);
  return d.tag === 'refine' ? d.unfolded : d;
}

export function unfoldRefineAll(t: ITy): ITy {
  let cur = deref(t);
  while (cur.tag === 'refine') {
    cur = deref(cur.unfolded);
  }
  return cur;
}

export function sameValIndex(a: IValIndex, b: IValIndex): boolean {
  if (a.kind !== b.kind) return false;
  if (a.kind === 'global' && b.kind === 'global') {
    return a.defIdx === b.defIdx && a.derefTopRef === b.derefTopRef;
  }
  if (a.kind === 'local' && b.kind === 'local') return a.symId === b.symId;
  if (a.kind === 'param' && b.kind === 'param') {
    return a.arrowDepth === b.arrowDepth && a.paramIdx === b.paramIdx;
  }
  return false;
}

export function ityContainsRefine(t0: ITy, seenMu?: Set<number>): boolean {
  const d = deref(t0);
  switch (d.tag) {
    case 'refine':
      return true;
    case 'arrow':
      return d.params.some((p) => ityContainsRefine(p, seenMu)) || ityContainsRefine(d.ret, seenMu);
    case 'meth':
      return ityContainsRefine(d.selfTy, seenMu) || ityContainsRefine(d.fnTy, seenMu);
    case 'forall_skolem':
    case 'forall_db':
    case 'forall_key_skolem':
    case 'forall_key_db':
    case 'forall_row_skolem':
    case 'forall_row_db':
    case 'mu_db':
      return ityContainsRefine(d.body, seenMu);
    case 'imu_obj': {
      const s = seenMu ?? new Set<number>();
      if (s.has(d.paramId)) return false;
      s.add(d.paramId);
      return d.fields.some((f) => ityContainsRefine(f.ty, s));
    }
    case 'tuple':
      return d.elems.some((e) => ityContainsRefine(e, seenMu));
    case 'record':
      return d.fields.some((f) => ityContainsRefine(f.ty, seenMu));
    case 'open_rec':
    case 'table':
    case 'row': {
      const s = normalizeISchema(d.schema);
      if (s.entries.some((e) => ityContainsRefine(e.ty, seenMu))) return true;
      return s.tail.tag === 'slush' && ityContainsRefine(s.tail.ty, seenMu);
    }
    case 'ref':
    case 'raw_array':
      return ityContainsRefine(d.ty, seenMu);
    case 'data':
      return d.args.some((a) => ityContainsRefine(a.ty, seenMu));
    case 'union':
      return ityContainsRefine(d.left, seenMu) || ityContainsRefine(d.right, seenMu);
    default:
      return false;
  }
}

export function ityContainsParamValIndex(t0: ITy, targetDepth?: number, seenMu?: Set<number>): boolean {
  const d = deref(t0);
  switch (d.tag) {
    case 'refine':
      if (
        d.valArgs.some(
          (v) => v.kind === 'param' && (targetDepth === undefined || v.arrowDepth === targetDepth)
        )
      ) {
        return true;
      }
      return d.args.some((a) => ityContainsParamValIndex(a.ty, targetDepth, seenMu));
    case 'arrow': {
      const nextDepth = targetDepth !== undefined ? targetDepth + 1 : undefined;
      return (
        d.params.some((p) => ityContainsParamValIndex(p, nextDepth, seenMu)) ||
        ityContainsParamValIndex(d.ret, nextDepth, seenMu)
      );
    }
    case 'meth':
      return (
        ityContainsParamValIndex(d.selfTy, targetDepth, seenMu) ||
        ityContainsParamValIndex(d.fnTy, targetDepth, seenMu)
      );
    case 'forall_skolem':
    case 'forall_db':
    case 'forall_key_skolem':
    case 'forall_key_db':
    case 'forall_row_skolem':
    case 'forall_row_db':
    case 'mu_db':
      return ityContainsParamValIndex(d.body, targetDepth, seenMu);
    case 'imu_obj': {
      const s = seenMu ?? new Set<number>();
      if (s.has(d.paramId)) return false;
      s.add(d.paramId);
      return d.fields.some((f) => ityContainsParamValIndex(f.ty, targetDepth, s));
    }
    case 'tuple':
      return d.elems.some((e) => ityContainsParamValIndex(e, targetDepth, seenMu));
    case 'record':
      return d.fields.some((f) => ityContainsParamValIndex(f.ty, targetDepth, seenMu));
    case 'open_rec':
    case 'table':
    case 'row': {
      const s = normalizeISchema(d.schema);
      if (s.entries.some((e) => ityContainsParamValIndex(e.ty, targetDepth, seenMu))) return true;
      return s.tail.tag === 'slush' && ityContainsParamValIndex(s.tail.ty, targetDepth, seenMu);
    }
    case 'ref':
    case 'raw_array':
      return ityContainsParamValIndex(d.ty, targetDepth, seenMu);
    case 'data':
      return d.args.some((a) => ityContainsParamValIndex(a.ty, targetDepth, seenMu));
    case 'union':
      return (
        ityContainsParamValIndex(d.left, targetDepth, seenMu) ||
        ityContainsParamValIndex(d.right, targetDepth, seenMu)
      );
    default:
      return false;
  }
}

export function abstractLocalSymsToArrowParams(
  t0: ITy,
  paramSymToIdx: ReadonlyMap<number, number>,
  arrowDepth: number = 0,
  seenMu?: Map<number, IMuObjNode>
): ITy {
  if (paramSymToIdx.size === 0) return t0;
  const d = deref(t0);
  switch (d.tag) {
    case 'refine': {
      const nextValArgs: IValIndex[] = d.valArgs.map((va) => {
        if (va.kind === 'local') {
          const pIdx = paramSymToIdx.get(va.symId);
          if (pIdx !== undefined) {
            return { kind: 'param', arrowDepth, paramIdx: pIdx, label: va.label };
          }
        }
        return va;
      });
      return ityRefine(
        d.refineId,
        d.args.map((a) => ({
          variance: a.variance,
          ty: abstractLocalSymsToArrowParams(a.ty, paramSymToIdx, arrowDepth, seenMu),
        })),
        nextValArgs,
        abstractLocalSymsToArrowParams(d.unfolded, paramSymToIdx, arrowDepth, seenMu)
      );
    }
    case 'arrow':
      return ityArrow(
        d.params.map((p) => abstractLocalSymsToArrowParams(p, paramSymToIdx, arrowDepth + 1, seenMu)),
        abstractLocalSymsToArrowParams(d.ret, paramSymToIdx, arrowDepth + 1, seenMu)
      );
    case 'meth':
      return ityMeth(
        abstractLocalSymsToArrowParams(d.selfTy, paramSymToIdx, arrowDepth, seenMu),
        abstractLocalSymsToArrowParams(d.fnTy, paramSymToIdx, arrowDepth, seenMu)
      );
    case 'forall_skolem':
      return {
        ...d,
        body: abstractLocalSymsToArrowParams(d.body, paramSymToIdx, arrowDepth, seenMu),
      };
    case 'forall_db':
      return { tag: 'forall_db', body: abstractLocalSymsToArrowParams(d.body, paramSymToIdx, arrowDepth, seenMu) };
    case 'forall_key_skolem':
      return {
        ...d,
        body: abstractLocalSymsToArrowParams(d.body, paramSymToIdx, arrowDepth, seenMu),
      };
    case 'forall_key_db':
      return {
        ...d,
        body: abstractLocalSymsToArrowParams(d.body, paramSymToIdx, arrowDepth, seenMu),
      };
    case 'forall_row_skolem':
      return {
        ...d,
        body: abstractLocalSymsToArrowParams(d.body, paramSymToIdx, arrowDepth, seenMu),
      };
    case 'forall_row_db':
      return {
        ...d,
        body: abstractLocalSymsToArrowParams(d.body, paramSymToIdx, arrowDepth, seenMu),
      };
    case 'mu_db':
      return { tag: 'mu_db', body: abstractLocalSymsToArrowParams(d.body, paramSymToIdx, arrowDepth, seenMu) };
    case 'imu_obj': {
      const muMap = seenMu ?? new Map<number, IMuObjNode>();
      const existing = muMap.get(d.paramId);
      if (existing !== undefined) return existing;
      const cloned: IMuObjNode = { tag: 'imu_obj', paramId: freshClonedMuParamId(), fields: [] };
      muMap.set(d.paramId, cloned);
      cloned.fields = d.fields.map((f) => ({
        name: f.name,
        ty: abstractLocalSymsToArrowParams(f.ty, paramSymToIdx, arrowDepth, muMap),
      }));
      return cloned;
    }
    case 'tuple':
      return ityTuple(d.elems.map((e) => abstractLocalSymsToArrowParams(e, paramSymToIdx, arrowDepth, seenMu)));
    case 'record':
      return ityRecord(
        d.fields.map((f) => ({
          name: f.name,
          ty: abstractLocalSymsToArrowParams(f.ty, paramSymToIdx, arrowDepth, seenMu),
        }))
      );
    case 'open_rec':
    case 'table':
    case 'row': {
      const s = normalizeISchema(d.schema);
      const entries = s.entries.map((e) => ({
        key: e.key,
        ty: abstractLocalSymsToArrowParams(e.ty, paramSymToIdx, arrowDepth, seenMu),
      }));
      const tail: IRowTail =
        s.tail.tag === 'slush'
          ? { tag: 'slush', ty: abstractLocalSymsToArrowParams(s.tail.ty, paramSymToIdx, arrowDepth, seenMu) }
          : s.tail;
      const ns: ISchema = { entries, tail, ordered: s.ordered };
      return d.tag === 'open_rec' ? ityOpenRec(ns) : d.tag === 'table' ? ityTable(ns) : ityRow(ns);
    }
    case 'ref':
      return ityRef(abstractLocalSymsToArrowParams(d.ty, paramSymToIdx, arrowDepth, seenMu));
    case 'raw_array':
      return ityRawArray(abstractLocalSymsToArrowParams(d.ty, paramSymToIdx, arrowDepth, seenMu));
    case 'data':
      return ityData(
        d.adtId,
        d.args.map((a) => ({
          variance: a.variance,
          ty: abstractLocalSymsToArrowParams(a.ty, paramSymToIdx, arrowDepth, seenMu),
        }))
      );
    case 'union':
      return ityUnion(
        abstractLocalSymsToArrowParams(d.left, paramSymToIdx, arrowDepth, seenMu),
        abstractLocalSymsToArrowParams(d.right, paramSymToIdx, arrowDepth, seenMu)
      );
    default:
      return d;
  }
}

export function substArrowParamsInITy(
  t0: ITy,
  actuals: readonly (IValIndex | null)[],
  targetDepth: number = 0,
  seenMu?: Map<number, IMuObjNode>
): ITy {
  const d = deref(t0);
  switch (d.tag) {
    case 'refine': {
      let dropRefine = false;
      const nextValArgs: IValIndex[] = [];
      for (const va of d.valArgs) {
        if (va.kind === 'param') {
          if (va.arrowDepth === targetDepth) {
            const repl = va.paramIdx >= 0 && va.paramIdx < actuals.length ? actuals[va.paramIdx] : null;
            if (repl === null || repl === undefined) {
              dropRefine = true;
            } else if (repl.kind === 'param' && targetDepth > 0) {
              nextValArgs.push({ ...repl, arrowDepth: repl.arrowDepth + targetDepth });
            } else {
              nextValArgs.push(repl);
            }
          } else if (va.arrowDepth > targetDepth) {
            nextValArgs.push({ ...va, arrowDepth: va.arrowDepth - 1 });
          } else {
            nextValArgs.push(va);
          }
        } else {
          nextValArgs.push(va);
        }
      }
      const nextUnfolded = substArrowParamsInITy(d.unfolded, actuals, targetDepth, seenMu);
      if (dropRefine) {
        return nextUnfolded;
      }
      return ityRefine(
        d.refineId,
        d.args.map((a) => ({
          variance: a.variance,
          ty: substArrowParamsInITy(a.ty, actuals, targetDepth, seenMu),
        })),
        nextValArgs,
        nextUnfolded
      );
    }
    case 'arrow':
      return ityArrow(
        d.params.map((p) => substArrowParamsInITy(p, actuals, targetDepth + 1, seenMu)),
        substArrowParamsInITy(d.ret, actuals, targetDepth + 1, seenMu)
      );
    case 'meth':
      return ityMeth(
        substArrowParamsInITy(d.selfTy, actuals, targetDepth, seenMu),
        substArrowParamsInITy(d.fnTy, actuals, targetDepth, seenMu)
      );
    case 'forall_skolem':
      return { ...d, body: substArrowParamsInITy(d.body, actuals, targetDepth, seenMu) };
    case 'forall_db':
      return { tag: 'forall_db', body: substArrowParamsInITy(d.body, actuals, targetDepth, seenMu) };
    case 'forall_key_skolem':
    case 'forall_key_db':
    case 'forall_row_skolem':
    case 'forall_row_db':
      return { ...d, body: substArrowParamsInITy(d.body, actuals, targetDepth, seenMu) };
    case 'mu_db':
      return { tag: 'mu_db', body: substArrowParamsInITy(d.body, actuals, targetDepth, seenMu) };
    case 'imu_obj': {
      const muMap = seenMu ?? new Map<number, IMuObjNode>();
      const existing = muMap.get(d.paramId);
      if (existing !== undefined) return existing;
      const cloned: IMuObjNode = { tag: 'imu_obj', paramId: freshClonedMuParamId(), fields: [] };
      muMap.set(d.paramId, cloned);
      cloned.fields = d.fields.map((f) => ({
        name: f.name,
        ty: substArrowParamsInITy(f.ty, actuals, targetDepth, muMap),
      }));
      return cloned;
    }
    case 'tuple':
      return ityTuple(d.elems.map((e) => substArrowParamsInITy(e, actuals, targetDepth, seenMu)));
    case 'record':
      return ityRecord(
        d.fields.map((f) => ({ name: f.name, ty: substArrowParamsInITy(f.ty, actuals, targetDepth, seenMu) }))
      );
    case 'open_rec':
    case 'table':
    case 'row': {
      const s = normalizeISchema(d.schema);
      const entries = s.entries.map((e) => ({
        key: e.key,
        ty: substArrowParamsInITy(e.ty, actuals, targetDepth, seenMu),
      }));
      const tail: IRowTail =
        s.tail.tag === 'slush'
          ? { tag: 'slush', ty: substArrowParamsInITy(s.tail.ty, actuals, targetDepth, seenMu) }
          : s.tail;
      const ns: ISchema = { entries, tail, ordered: s.ordered };
      return d.tag === 'open_rec' ? ityOpenRec(ns) : d.tag === 'table' ? ityTable(ns) : ityRow(ns);
    }
    case 'ref':
      return ityRef(substArrowParamsInITy(d.ty, actuals, targetDepth, seenMu));
    case 'raw_array':
      return ityRawArray(substArrowParamsInITy(d.ty, actuals, targetDepth, seenMu));
    case 'data':
      return ityData(
        d.adtId,
        d.args.map((a) => ({ variance: a.variance, ty: substArrowParamsInITy(a.ty, actuals, targetDepth, seenMu) }))
      );
    case 'union':
      return ityUnion(
        substArrowParamsInITy(d.left, actuals, targetDepth, seenMu),
        substArrowParamsInITy(d.right, actuals, targetDepth, seenMu)
      );
    default:
      return d;
  }
}

type RefinementEscapePolarity = 'cov' | 'contra' | 'inv';

function flipEscapePolarity(p: RefinementEscapePolarity): RefinementEscapePolarity {
  return p === 'cov' ? 'contra' : p === 'contra' ? 'cov' : 'inv';
}

function combineEscapePolarity(
  outer: RefinementEscapePolarity,
  v: Variance
): RefinementEscapePolarity {
  if (outer === 'inv') return 'inv';
  if (v === 'bivar' || v === 'cov') return outer;
  if (v === 'contra') return flipEscapePolarity(outer);
  return 'inv';
}

export function collectReferencedParamIndicesAtDepth0(
  t0: ITy,
  out: Set<number>,
  targetDepth: number = 0,
  seenMu?: Set<number>
): void {
  const d = deref(t0);
  switch (d.tag) {
    case 'refine':
      for (const va of d.valArgs) {
        if (va.kind === 'param' && va.arrowDepth === targetDepth) {
          out.add(va.paramIdx);
        }
      }
      for (const a of d.args) collectReferencedParamIndicesAtDepth0(a.ty, out, targetDepth, seenMu);
      return;
    case 'arrow':
      for (const p of d.params) collectReferencedParamIndicesAtDepth0(p, out, targetDepth + 1, seenMu);
      collectReferencedParamIndicesAtDepth0(d.ret, out, targetDepth + 1, seenMu);
      return;
    case 'meth':
      collectReferencedParamIndicesAtDepth0(d.selfTy, out, targetDepth, seenMu);
      collectReferencedParamIndicesAtDepth0(d.fnTy, out, targetDepth, seenMu);
      return;
    case 'forall_skolem':
    case 'forall_db':
    case 'forall_key_skolem':
    case 'forall_key_db':
    case 'forall_row_skolem':
    case 'forall_row_db':
    case 'mu_db':
      collectReferencedParamIndicesAtDepth0(d.body, out, targetDepth, seenMu);
      return;
    case 'imu_obj': {
      const s = seenMu ?? new Set<number>();
      if (s.has(d.paramId)) return;
      s.add(d.paramId);
      for (const f of d.fields) collectReferencedParamIndicesAtDepth0(f.ty, out, targetDepth, s);
      return;
    }
    case 'tuple':
      for (const e of d.elems) collectReferencedParamIndicesAtDepth0(e, out, targetDepth, seenMu);
      return;
    case 'record':
      for (const f of d.fields) collectReferencedParamIndicesAtDepth0(f.ty, out, targetDepth, seenMu);
      return;
    case 'open_rec':
    case 'table':
    case 'row': {
      const s = normalizeISchema(d.schema);
      for (const e of s.entries) collectReferencedParamIndicesAtDepth0(e.ty, out, targetDepth, seenMu);
      if (s.tail.tag === 'slush') collectReferencedParamIndicesAtDepth0(s.tail.ty, out, targetDepth, seenMu);
      return;
    }
    case 'ref':
    case 'raw_array':
      collectReferencedParamIndicesAtDepth0(d.ty, out, targetDepth, seenMu);
      return;
    case 'data':
      for (const a of d.args) collectReferencedParamIndicesAtDepth0(a.ty, out, targetDepth, seenMu);
      return;
    case 'union':
      collectReferencedParamIndicesAtDepth0(d.left, out, targetDepth, seenMu);
      collectReferencedParamIndicesAtDepth0(d.right, out, targetDepth, seenMu);
      return;
    default:
      return;
  }
}

export function stripEscapingLocalValIndices(
  t0: ITy,
  maxAllowedLevel: number,
  disallowedSymIds?: ReadonlySet<number>,
  polarity: RefinementEscapePolarity = 'cov',
  seenMu?: Map<number, IMuObjNode>,
  loc?: Loc
): ITy {
  const d = deref(t0);
  switch (d.tag) {
    case 'refine': {
      const escapingVa = d.valArgs.find(
        (va): va is Extract<IValIndex, { kind: 'local' }> =>
          va.kind === 'local' &&
          (va.level > maxAllowedLevel || (disallowedSymIds !== undefined && disallowedSymIds.has(va.symId)))
      );
      const nextUnfolded = stripEscapingLocalValIndices(
        d.unfolded,
        maxAllowedLevel,
        disallowedSymIds,
        polarity,
        seenMu,
        loc
      );
      if (escapingVa !== undefined) {
        if (polarity === 'cov') {
          return nextUnfolded;
        }
        if (polarity === 'inv') {
          throw new StaticTypeError(
            `Dependent refinement value parameter '${escapingVa.label}' cannot escape its scope inside an invariant type`,
            loc ?? dummyLoc
          );
        }
      }
      return ityRefine(
        d.refineId,
        d.args.map((a) => ({
          variance: a.variance,
          ty: stripEscapingLocalValIndices(
            a.ty,
            maxAllowedLevel,
            disallowedSymIds,
            combineEscapePolarity(polarity, a.variance),
            seenMu,
            loc
          ),
        })),
        d.valArgs,
        nextUnfolded
      );
    }
    case 'arrow': {
      const domPol = flipEscapePolarity(polarity);
      return ityArrow(
        d.params.map((p) => stripEscapingLocalValIndices(p, maxAllowedLevel, disallowedSymIds, domPol, seenMu, loc)),
        stripEscapingLocalValIndices(d.ret, maxAllowedLevel, disallowedSymIds, polarity, seenMu, loc)
      );
    }
    case 'meth': {
      const selfPol = flipEscapePolarity(polarity);
      return ityMeth(
        stripEscapingLocalValIndices(d.selfTy, maxAllowedLevel, disallowedSymIds, selfPol, seenMu, loc),
        stripEscapingLocalValIndices(d.fnTy, maxAllowedLevel, disallowedSymIds, polarity, seenMu, loc)
      );
    }
    case 'forall_skolem':
    case 'forall_db':
    case 'forall_key_skolem':
    case 'forall_key_db':
    case 'forall_row_skolem':
    case 'forall_row_db':
      return { ...d, body: stripEscapingLocalValIndices(d.body, maxAllowedLevel, disallowedSymIds, polarity, seenMu, loc) };
    case 'mu_db':
      return { ...d, body: stripEscapingLocalValIndices(d.body, maxAllowedLevel, disallowedSymIds, 'inv', seenMu, loc) };
    case 'imu_obj': {
      const muMap = seenMu ?? new Map<number, IMuObjNode>();
      const existing = muMap.get(d.paramId);
      if (existing !== undefined) return existing;
      const cloned: IMuObjNode = { tag: 'imu_obj', paramId: freshClonedMuParamId(), fields: [] };
      muMap.set(d.paramId, cloned);
      cloned.fields = d.fields.map((f) => ({
        name: f.name,
        ty: stripEscapingLocalValIndices(f.ty, maxAllowedLevel, disallowedSymIds, 'inv', muMap, loc),
      }));
      return cloned;
    }
    case 'tuple':
      return ityTuple(
        d.elems.map((e) => stripEscapingLocalValIndices(e, maxAllowedLevel, disallowedSymIds, polarity, seenMu, loc))
      );
    case 'record':
      return ityRecord(
        d.fields.map((f) => ({
          name: f.name,
          ty: stripEscapingLocalValIndices(f.ty, maxAllowedLevel, disallowedSymIds, polarity, seenMu, loc),
        }))
      );
    case 'open_rec':
    case 'table':
    case 'row': {
      const s = normalizeISchema(d.schema);
      const schPol: RefinementEscapePolarity = d.tag === 'open_rec' ? 'inv' : polarity;
      const entries = s.entries.map((e) => ({
        key: e.key,
        ty: stripEscapingLocalValIndices(e.ty, maxAllowedLevel, disallowedSymIds, schPol, seenMu, loc),
      }));
      const tail: IRowTail =
        s.tail.tag === 'slush'
          ? { tag: 'slush', ty: stripEscapingLocalValIndices(s.tail.ty, maxAllowedLevel, disallowedSymIds, schPol, seenMu, loc) }
          : s.tail;
      const ns: ISchema = { entries, tail, ordered: s.ordered };
      return d.tag === 'open_rec' ? ityOpenRec(ns) : d.tag === 'table' ? ityTable(ns) : ityRow(ns);
    }
    case 'ref':
      return ityRef(stripEscapingLocalValIndices(d.ty, maxAllowedLevel, disallowedSymIds, 'inv', seenMu, loc));
    case 'raw_array':
      return ityRawArray(stripEscapingLocalValIndices(d.ty, maxAllowedLevel, disallowedSymIds, 'inv', seenMu, loc));
    case 'data':
      return ityData(
        d.adtId,
        d.args.map((a) => ({
          variance: a.variance,
          ty: stripEscapingLocalValIndices(
            a.ty,
            maxAllowedLevel,
            disallowedSymIds,
            combineEscapePolarity(polarity, a.variance),
            seenMu,
            loc
          ),
        }))
      );
    case 'union':
      return ityUnion(
        stripEscapingLocalValIndices(d.left, maxAllowedLevel, disallowedSymIds, polarity, seenMu, loc),
        stripEscapingLocalValIndices(d.right, maxAllowedLevel, disallowedSymIds, polarity, seenMu, loc)
      );
    default:
      return d;
  }
}

export function exitToOuterCtxITy(t0: ITy, outerCtx: readonly LocalEntry[], loc?: Loc): ITy {
  if (!ityContainsRefine(t0)) return t0;
  const outerSymSet = new Set<number>();
  for (const oe of outerCtx) {
    if (oe.symId !== undefined) outerSymSet.add(oe.symId);
  }
  const disallowed = new Set<number>();
  const collectLocalSyms = (cur: ITy, seenMu = new Set<number>()): void => {
    const d = deref(cur);
    switch (d.tag) {
      case 'refine':
        for (const va of d.valArgs) {
          if (va.kind === 'local' && !outerSymSet.has(va.symId)) {
            disallowed.add(va.symId);
          }
        }
        for (const a of d.args) collectLocalSyms(a.ty, seenMu);
        collectLocalSyms(d.unfolded, seenMu);
        return;
      case 'arrow':
        for (const p of d.params) collectLocalSyms(p, seenMu);
        collectLocalSyms(d.ret, seenMu);
        return;
      case 'meth':
        collectLocalSyms(d.selfTy, seenMu);
        collectLocalSyms(d.fnTy, seenMu);
        return;
      case 'forall_skolem':
      case 'forall_db':
      case 'forall_key_skolem':
      case 'forall_key_db':
      case 'forall_row_skolem':
      case 'forall_row_db':
      case 'mu_db':
        collectLocalSyms(d.body, seenMu);
        return;
      case 'imu_obj':
        if (seenMu.has(d.paramId)) return;
        seenMu.add(d.paramId);
        for (const f of d.fields) collectLocalSyms(f.ty, seenMu);
        return;
      case 'tuple':
        for (const e of d.elems) collectLocalSyms(e, seenMu);
        return;
      case 'record':
        for (const f of d.fields) collectLocalSyms(f.ty, seenMu);
        return;
      case 'open_rec':
      case 'table':
      case 'row': {
        const s = normalizeISchema(d.schema);
        for (const e of s.entries) collectLocalSyms(e.ty, seenMu);
        if (s.tail.tag === 'slush') collectLocalSyms(s.tail.ty, seenMu);
        return;
      }
      case 'ref':
      case 'raw_array':
        collectLocalSyms(d.ty, seenMu);
        return;
      case 'data':
        for (const a of d.args) collectLocalSyms(a.ty, seenMu);
        return;
      case 'union':
        collectLocalSyms(d.left, seenMu);
        collectLocalSyms(d.right, seenMu);
        return;
      default:
        return;
    }
  };
  collectLocalSyms(t0);
  return disallowed.size > 0 ? stripEscapingLocalValIndices(t0, Infinity, disallowed, 'cov', undefined, loc) : t0;
}

function collectSkolemPolarity(
  t0: ITy,
  pol: 1 | -1 | 0,
  cov: Set<number>,
  contra: Set<number>,
  seenMu?: Set<number>
): void {
  const d = deref(t0);
  switch (d.tag) {
    case 'skolem':
      if (pol === 1) cov.add(d.id);
      else if (pol === -1) contra.add(d.id);
      else {
        cov.add(d.id);
        contra.add(d.id);
      }
      return;
    case 'sing_str': {
      const k = derefKey(d.key);
      if (k.tag === 'kskolem') {
        cov.add(k.id);
        contra.add(k.id);
      }
      return;
    }
    case 'arrow': {
      const domPol: 1 | -1 | 0 = pol === 0 ? 0 : pol === 1 ? -1 : 1;
      for (const p of d.params) collectSkolemPolarity(p, domPol, cov, contra, seenMu);
      collectSkolemPolarity(d.ret, pol, cov, contra, seenMu);
      return;
    }
    case 'meth': {
      const domPol: 1 | -1 | 0 = pol === 0 ? 0 : pol === 1 ? -1 : 1;
      collectSkolemPolarity(d.selfTy, domPol, cov, contra, seenMu);
      collectSkolemPolarity(d.fnTy, pol, cov, contra, seenMu);
      return;
    }
    case 'forall_skolem':
    case 'forall_db':
    case 'forall_key_skolem':
    case 'forall_key_db':
    case 'forall_row_skolem':
    case 'forall_row_db':
      collectSkolemPolarity(d.body, pol, cov, contra, seenMu);
      return;
    case 'mu_db':
      collectSkolemPolarity(d.body, 0, cov, contra, seenMu);
      return;
    case 'imu_obj': {
      const s = seenMu ?? new Set<number>();
      if (s.has(d.paramId)) return;
      s.add(d.paramId);
      for (const f of d.fields) collectSkolemPolarity(f.ty, 0, cov, contra, s);
      return;
    }
    case 'ref':
    case 'raw_array':
      collectSkolemPolarity(d.ty, 0, cov, contra, seenMu);
      return;
    case 'tuple':
      for (const e of d.elems) collectSkolemPolarity(e, pol, cov, contra, seenMu);
      return;
    case 'record':
      for (const f of d.fields) collectSkolemPolarity(f.ty, pol, cov, contra, seenMu);
      return;
    case 'open_rec': {
      const s = normalizeISchema(d.schema);
      for (const e of s.entries) collectSkolemPolarity(e.ty, 0, cov, contra, seenMu);
      if (s.tail.tag === 'slush') collectSkolemPolarity(s.tail.ty, 0, cov, contra, seenMu);
      else if (s.tail.tag === 'rskolem') {
        cov.add(s.tail.id);
        contra.add(s.tail.id);
      }
      return;
    }
    case 'table':
    case 'row': {
      const s = normalizeISchema(d.schema);
      for (const e of s.entries) {
        const k = derefKey(e.key);
        if (k.tag === 'kskolem') {
          cov.add(k.id);
          contra.add(k.id);
        }
        collectSkolemPolarity(e.ty, pol, cov, contra, seenMu);
      }
      if (s.tail.tag === 'slush') collectSkolemPolarity(s.tail.ty, pol, cov, contra, seenMu);
      else if (s.tail.tag === 'rskolem') {
        cov.add(s.tail.id);
        contra.add(s.tail.id);
      }
      return;
    }
    case 'data':
    case 'refine':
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
        collectSkolemPolarity(a.ty, childPol, cov, contra, seenMu);
      }
      return;
    case 'union':
      collectSkolemPolarity(d.left, pol, cov, contra, seenMu);
      collectSkolemPolarity(d.right, pol, cov, contra, seenMu);
      return;
    default:
      return;
  }
}

export function computeRefineVariances(
  binders: readonly IPolyBinder[],
  baseTy: ITy,
  valParamTys: readonly ITy[]
): Variance[] {
  const cov = new Set<number>();
  const contra = new Set<number>();
  collectSkolemPolarity(baseTy, 1, cov, contra);
  for (const vp of valParamTys) {
    collectSkolemPolarity(vp, 0, cov, contra);
  }
  return binders.map((b): Variance => {
    if (b.kind !== 'ty') return 'inv';
    const inCov = cov.has(b.id);
    const inContra = contra.has(b.id);
    if (inCov && inContra) return 'inv';
    if (inCov) return 'cov';
    if (inContra) return 'contra';
    return 'bivar';
  });
}

export const ityUnion = (left: ITy, right: ITy): ITy => ({ tag: 'union', left, right });

export function colKeyToIColKey(k: ColKey): IColKey {
  if (k.tag === 'lit') return iklit(k.name);
  return { tag: 'kdb', idx: k.idx };
}

export function schemaToISchema(s: Schema): ISchema {
  const entries: ISchemaEntry[] = s.entries.map((e) => ({
    key: colKeyToIColKey(e.key),
    ty: tyToITy(e.ty),
  }));
  let tail: IRowTail;
  if (s.tail.tag === 'closed') tail = { tag: 'closed' };
  else if (s.tail.tag === 'slush') tail = { tag: 'slush', ty: tyToITy(s.tail.ty) };
  else tail = { tag: 'rdb', idx: s.tail.idx };
  return { entries, tail, ordered: s.ordered };
}

export function tyToITy(t: Ty): ITy {
  switch (t.tag) {
    case 'num': return ityNum;
    case 'str': return ityStr;
    case 'sing-str': return itySingStr(colKeyToIColKey(t.key));
    case 'bool': return ityBool;
    case 'nothing': return ityNothing;
    case 'top': return ityTop;
    case 'bot': return ityBot;
    case 'tvar': return { tag: 'dbvar', idx: t.idx };
    case 'arrow': return ityArrow(t.params.map(tyToITy), tyToITy(t.ret));
    case 'meth': return ityMeth(tyToITy(t.selfTy), tyToITy(t.fnTy));
    case 'forall': return { tag: 'forall_db', body: tyToITy(t.body) };
    case 'forall-key': return { tag: 'forall_key_db', avoid: t.avoid.map(colKeyToIColKey), body: tyToITy(t.body) };
    case 'forall-row': return { tag: 'forall_row_db', avoid: t.avoid.map(colKeyToIColKey), body: tyToITy(t.body) };
    case 'mu': return { tag: 'mu_db', body: tyToITy(t.body) };
    case 'tuple': return ityTuple(t.elems.map(tyToITy));
    case 'record': return ityRecord(t.fields.map((f) => ({ name: f.name, ty: tyToITy(f.ty) })));
    case 'open-rec': return ityOpenRec(schemaToISchema(t.schema));
    case 'table': return ityTable(schemaToISchema(t.schema));
    case 'row': return ityRow(schemaToISchema(t.schema));
    case 'ref': return ityRef(tyToITy(t.ty));
    case 'raw-array': return ityRawArray(tyToITy(t.ty));
    case 'data': return ityData(t.adtId, t.args.map((a) => ({ variance: a.variance, ty: tyToITy(a.ty) })));
    case 'refine': {
      const valArgs: IValIndex[] = t.valArgs.map((va): IValIndex => {
        if (va.kind === 'global') {
          return { kind: 'global', defIdx: va.defIdx, derefTopRef: va.derefTopRef, label: `$g${va.defIdx}` };
        }
        if (va.kind === 'param') {
          return { kind: 'param', arrowDepth: va.arrowDepth, paramIdx: va.paramIdx, label: `$p${va.paramIdx}` };
        }
        return { kind: 'local', symId: -1, level: 0, label: '_' };
      });
      return ityRefine(
        t.refineId,
        t.args.map((a) => ({ variance: a.variance, ty: tyToITy(a.ty) })),
        valArgs,
        tyToITy(t.unfolded)
      );
    }
    case 'union': return ityUnion(tyToITy(t.left), tyToITy(t.right));
  }
}

export function deref(t: ITy): ITy {
  let cur = t;
  while (cur.tag === 'uvar' && cur.link !== undefined) {
    cur = cur.link;
  }
  return cur;
}

export function noISurfaceMeth(t0: ITy): boolean {
  const t = deref(t0);
  if (t.tag === 'meth') return false;
  if (
    t.tag === 'forall_skolem' ||
    t.tag === 'forall_db' ||
    t.tag === 'forall_key_skolem' ||
    t.tag === 'forall_key_db' ||
    t.tag === 'forall_row_skolem' ||
    t.tag === 'forall_row_db'
  ) {
    return noISurfaceMeth(t.body);
  }
  if (t.tag === 'refine') return noISurfaceMeth(t.unfolded);
  if (t.tag === 'union') return noISurfaceMeth(t.left) && noISurfaceMeth(t.right);
  return true;
}

function noIMuOrSkolemOnUnionSpine(t0: ITy): boolean {
  const t = deref(t0);
  if (t.tag === 'imu_obj' || t.tag === 'mu_db' || t.tag === 'skolem' || t.tag === 'dbvar') return false;
  if (t.tag === 'uvar' && t.generalizedParamId !== undefined) return false;
  if (t.tag === 'union') return noIMuOrSkolemOnUnionSpine(t.left) && noIMuOrSkolemOnUnionSpine(t.right);
  return true;
}

export function checkValidIMethSelfTy(t0: ITy): boolean {
  const t = deref(t0);
  if (t.tag === 'imu_obj' || t.tag === 'mu_db') return true;
  return noIMuOrSkolemOnUnionSpine(t);
}

export function derefKey(k: IColKey): IColKey {
  let cur = k;
  while (cur.tag === 'kuvar' && cur.link !== undefined) {
    cur = cur.link;
  }
  return cur;
}

export function normalizeISchema(s: ISchema): ISchema {
  const entries: ISchemaEntry[] = s.entries.map((e) => ({
    key: derefKey(e.key),
    ty: e.ty,
  }));
  let curTail = s.tail;
  while (curTail.tag === 'ruvar' && curTail.linkSchema !== undefined) {
    const linked = curTail.linkSchema;
    for (const le of linked.entries) {
      entries.push({ key: derefKey(le.key), ty: le.ty });
    }
    curTail = linked.tail;
  }
  return { entries, tail: curTail, ordered: s.ordered };
}

export function iColKeySame(a0: IColKey, b0: IColKey): boolean {
  const a = derefKey(a0);
  const b = derefKey(b0);
  if (a.tag !== b.tag) return false;
  switch (a.tag) {
    case 'klit': return a.name === (b as Extract<IColKey, { tag: 'klit' }>).name;
    case 'kskolem': return a.id === (b as Extract<IColKey, { tag: 'kskolem' }>).id;
    case 'kdb': return a.idx === (b as Extract<IColKey, { tag: 'kdb' }>).idx;
    case 'kuvar': return a.id === (b as KUVarNode).id;
  }
}

export function wrapPolyBindersITy(binders: readonly IPolyBinder[], body: ITy): ITy {
  let acc = body;
  for (let i = binders.length - 1; i >= 0; i--) {
    const b = binders[i];
    if (b.kind === 'ty') {
      acc = {
        tag: 'forall_skolem',
        paramId: b.id,
        ...(b.surfaceIdx !== undefined ? { surfaceIdx: b.surfaceIdx } : {}),
        body: acc,
      };
    } else if (b.kind === 'key') {
      acc = {
        tag: 'forall_key_skolem',
        paramId: b.id,
        ...(b.surfaceIdx !== undefined ? { surfaceIdx: b.surfaceIdx } : {}),
        avoid: b.avoid,
        body: acc,
      };
    } else {
      acc = {
        tag: 'forall_row_skolem',
        paramId: b.id,
        ...(b.surfaceIdx !== undefined ? { surfaceIdx: b.surfaceIdx } : {}),
        avoid: b.avoid,
        body: acc,
      };
    }
  }
  return acc;
}

export function wrapForallSkolems(paramIds: readonly number[], body: ITy): ITy {
  return wrapPolyBindersITy(
    paramIds.map((id) => ({ kind: 'ty' as const, id })),
    body
  );
}

export interface SkolemSubstMaps {
  readonly ty: ReadonlyMap<number, ITy>;
  readonly key: ReadonlyMap<number, IColKey>;
  readonly row: ReadonlyMap<number, ISchema>;
}

export function substSkolemsColKey(maps: SkolemSubstMaps, k0: IColKey): IColKey {
  const k = derefKey(k0);
  if (k.tag === 'kskolem') {
    const hit = maps.key.get(k.id);
    if (hit !== undefined) return hit;
  } else if (k.tag === 'kuvar' && k.generalizedParamId !== undefined) {
    const hit = maps.key.get(k.generalizedParamId);
    if (hit !== undefined) return hit;
  }
  return k;
}

export function substSkolemsSchema(maps: SkolemSubstMaps, s0: ISchema, seenMu?: Map<number, IMuObjNode>): ISchema {
  const s = normalizeISchema(s0);
  const entries: ISchemaEntry[] = s.entries.map((e) => ({
    key: substSkolemsColKey(maps, e.key),
    ty: substSkolemsAll(maps, e.ty, seenMu),
  }));
  switch (s.tail.tag) {
    case 'closed':
      return { entries, tail: { tag: 'closed' }, ordered: s.ordered };
    case 'slush':
      return { entries, tail: { tag: 'slush', ty: substSkolemsAll(maps, s.tail.ty, seenMu) }, ordered: s.ordered };
    case 'rdb':
      return { entries, tail: s.tail, ordered: s.ordered };
    case 'rskolem': {
      const repl = maps.row.get(s.tail.id);
      if (repl !== undefined) {
        const nr = normalizeISchema(repl);
        return { entries: [...entries, ...nr.entries], tail: nr.tail, ordered: s.ordered };
      }
      return { entries, tail: s.tail, ordered: s.ordered };
    }
    case 'ruvar': {
      if (s.tail.generalizedParamId !== undefined) {
        const repl = maps.row.get(s.tail.generalizedParamId);
        if (repl !== undefined) {
          const nr = normalizeISchema(repl);
          return { entries: [...entries, ...nr.entries], tail: nr.tail, ordered: s.ordered };
        }
      }
      return { entries, tail: s.tail, ordered: s.ordered };
    }
  }
}

export function substSkolemsAll(maps: SkolemSubstMaps, t: ITy, seenMu?: Map<number, IMuObjNode>): ITy {
  if (maps.ty.size === 0 && maps.key.size === 0 && maps.row.size === 0) return t;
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
    case 'sing_str':
      return itySingStr(substSkolemsColKey(maps, d.key));
    case 'uvar': {
      if (d.generalizedParamId !== undefined) {
        const hit = maps.ty.get(d.generalizedParamId);
        if (hit !== undefined) return hit;
      }
      return d;
    }
    case 'skolem': {
      const hit = maps.ty.get(d.id);
      return hit !== undefined ? hit : d;
    }
    case 'arrow':
      return ityArrow(
        d.params.map((p) => substSkolemsAll(maps, p, seenMu)),
        substSkolemsAll(maps, d.ret, seenMu)
      );
    case 'meth':
      return ityMeth(
        substSkolemsAll(maps, d.selfTy, seenMu),
        substSkolemsAll(maps, d.fnTy, seenMu)
      );
    case 'forall_skolem': {
      const sOpt = d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {};
      if (maps.ty.has(d.paramId)) {
        const nextTy = new Map(maps.ty);
        nextTy.delete(d.paramId);
        return { tag: 'forall_skolem', paramId: d.paramId, ...sOpt, body: substSkolemsAll({ ...maps, ty: nextTy }, d.body, seenMu) };
      }
      return { tag: 'forall_skolem', paramId: d.paramId, ...sOpt, body: substSkolemsAll(maps, d.body, seenMu) };
    }
    case 'forall_key_skolem': {
      const sOpt = d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {};
      const nextAvoid = d.avoid.map((av) => substSkolemsColKey(maps, av));
      if (maps.key.has(d.paramId)) {
        const nextKey = new Map(maps.key);
        nextKey.delete(d.paramId);
        return {
          tag: 'forall_key_skolem',
          paramId: d.paramId,
          ...sOpt,
          avoid: nextAvoid,
          body: substSkolemsAll({ ...maps, key: nextKey }, d.body, seenMu),
        };
      }
      return {
        tag: 'forall_key_skolem',
        paramId: d.paramId,
        ...sOpt,
        avoid: nextAvoid,
        body: substSkolemsAll(maps, d.body, seenMu),
      };
    }
    case 'forall_row_skolem': {
      const sOpt = d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {};
      const nextAvoid = d.avoid.map((av) => substSkolemsColKey(maps, av));
      if (maps.row.has(d.paramId)) {
        const nextRow = new Map(maps.row);
        nextRow.delete(d.paramId);
        return {
          tag: 'forall_row_skolem',
          paramId: d.paramId,
          ...sOpt,
          avoid: nextAvoid,
          body: substSkolemsAll({ ...maps, row: nextRow }, d.body, seenMu),
        };
      }
      return {
        tag: 'forall_row_skolem',
        paramId: d.paramId,
        ...sOpt,
        avoid: nextAvoid,
        body: substSkolemsAll(maps, d.body, seenMu),
      };
    }
    case 'forall_db':
      return { tag: 'forall_db', body: substSkolemsAll(maps, d.body, seenMu) };
    case 'forall_key_db':
      return {
        tag: 'forall_key_db',
        avoid: d.avoid.map((av) => substSkolemsColKey(maps, av)),
        body: substSkolemsAll(maps, d.body, seenMu),
      };
    case 'forall_row_db':
      return {
        tag: 'forall_row_db',
        avoid: d.avoid.map((av) => substSkolemsColKey(maps, av)),
        body: substSkolemsAll(maps, d.body, seenMu),
      };
    case 'mu_db':
      return { tag: 'mu_db', body: substSkolemsAll(maps, d.body, seenMu) };
    case 'imu_obj': {
      const muMap = seenMu ?? new Map<number, IMuObjNode>();
      const existing = muMap.get(d.paramId);
      if (existing !== undefined) return existing;
      const cloned: IMuObjNode = { tag: 'imu_obj', paramId: freshClonedMuParamId(), fields: [] };
      muMap.set(d.paramId, cloned);
      cloned.fields = d.fields.map((f) => ({ name: f.name, ty: substSkolemsAll(maps, f.ty, muMap) }));
      return cloned;
    }
    case 'tuple':
      return ityTuple(d.elems.map((e) => substSkolemsAll(maps, e, seenMu)));
    case 'record': {
      const muMap = seenMu ?? new Map<number, IMuObjNode>();
      const newSelfMu = d.selfMu ? (substSkolemsAll(maps, d.selfMu, muMap) as IMuObjNode) : undefined;
      return ityRecord(
        d.fields.map((f) => ({ name: f.name, ty: substSkolemsAll(maps, f.ty, muMap) })),
        newSelfMu
      );
    }
    case 'open_rec':
      return ityOpenRec(substSkolemsSchema(maps, d.schema, seenMu));
    case 'table':
      return ityTable(substSkolemsSchema(maps, d.schema, seenMu));
    case 'row':
      return ityRow(substSkolemsSchema(maps, d.schema, seenMu));
    case 'ref':
      return ityRef(substSkolemsAll(maps, d.ty, seenMu));
    case 'raw_array':
      return ityRawArray(substSkolemsAll(maps, d.ty, seenMu));
    case 'data':
      return ityData(
        d.adtId,
        d.args.map((a) => ({ variance: a.variance, ty: substSkolemsAll(maps, a.ty, seenMu) }))
      );
    case 'refine':
      return ityRefine(
        d.refineId,
        d.args.map((a) => ({ variance: a.variance, ty: substSkolemsAll(maps, a.ty, seenMu) })),
        d.valArgs,
        substSkolemsAll(maps, d.unfolded, seenMu)
      );
    case 'union':
      return ityUnion(substSkolemsAll(maps, d.left, seenMu), substSkolemsAll(maps, d.right, seenMu));
  }
}

export function substSkolemsITy(mapping: ReadonlyMap<number, ITy>, t: ITy, seenMu?: Map<number, IMuObjNode>): ITy {
  return substSkolemsAll({ ty: mapping, key: new Map(), row: new Map() }, t, seenMu);
}

export function shiftIKeyDb(amount: number, k0: IColKey, cutoff: number): IColKey {
  if (amount === 0) return k0;
  const k = derefKey(k0);
  if (k.tag === 'kdb' && k.idx >= cutoff) {
    return { tag: 'kdb', idx: k.idx + amount };
  }
  return k;
}

export function shiftISchemaDb(
  dt: number,
  dk: number,
  dr: number,
  s0: ISchema,
  ct: number,
  ck: number,
  cr: number,
  seenMu?: Map<number, IMuObjNode>
): ISchema {
  const s = normalizeISchema(s0);
  const entries = s.entries.map((e) => ({
    key: shiftIKeyDb(dk, e.key, ck),
    ty: shiftITyAllDb(dt, dk, dr, e.ty, ct, ck, cr, seenMu),
  }));
  let tail: IRowTail = s.tail;
  if (s.tail.tag === 'slush') {
    tail = { tag: 'slush', ty: shiftITyAllDb(dt, dk, dr, s.tail.ty, ct, ck, cr, seenMu) };
  } else if (s.tail.tag === 'rdb' && s.tail.idx >= cr) {
    tail = { tag: 'rdb', idx: s.tail.idx + dr };
  }
  return { entries, tail, ordered: s.ordered };
}

export function shiftITyAllDb(
  dt: number,
  dk: number,
  dr: number,
  t: ITy,
  ct: number = 0,
  ck: number = 0,
  cr: number = 0,
  seenMu?: Map<number, IMuObjNode>
): ITy {
  if (dt === 0 && dk === 0 && dr === 0) return t;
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
      return d;
    case 'imu_obj': {
      const muMap = seenMu ?? new Map<number, IMuObjNode>();
      const existing = muMap.get(d.paramId);
      if (existing !== undefined) return existing;
      const cloned: IMuObjNode = { tag: 'imu_obj', paramId: freshClonedMuParamId(), fields: [] };
      muMap.set(d.paramId, cloned);
      cloned.fields = d.fields.map((f) => ({ name: f.name, ty: shiftITyAllDb(dt, dk, dr, f.ty, ct + 1, ck, cr, muMap) }));
      return cloned;
    }
    case 'sing_str':
      return itySingStr(shiftIKeyDb(dk, d.key, ck));
    case 'dbvar':
      return d.idx >= ct ? { tag: 'dbvar', idx: d.idx + dt } : d;
    case 'arrow':
      return ityArrow(
        d.params.map((p) => shiftITyAllDb(dt, dk, dr, p, ct, ck, cr, seenMu)),
        shiftITyAllDb(dt, dk, dr, d.ret, ct, ck, cr, seenMu)
      );
    case 'meth':
      return ityMeth(
        shiftITyAllDb(dt, dk, dr, d.selfTy, ct, ck, cr, seenMu),
        shiftITyAllDb(dt, dk, dr, d.fnTy, ct, ck, cr, seenMu)
      );
    case 'forall_skolem':
      return {
        tag: 'forall_skolem',
        paramId: d.paramId,
        ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
        body: shiftITyAllDb(dt, dk, dr, d.body, ct + 1, ck, cr, seenMu),
      };
    case 'forall_db':
      return { tag: 'forall_db', body: shiftITyAllDb(dt, dk, dr, d.body, ct + 1, ck, cr, seenMu) };
    case 'forall_key_skolem':
      return {
        tag: 'forall_key_skolem',
        paramId: d.paramId,
        ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
        avoid: d.avoid.map((av) => shiftIKeyDb(dk, av, ck)),
        body: shiftITyAllDb(dt, dk, dr, d.body, ct, ck + 1, cr, seenMu),
      };
    case 'forall_key_db':
      return {
        tag: 'forall_key_db',
        avoid: d.avoid.map((av) => shiftIKeyDb(dk, av, ck)),
        body: shiftITyAllDb(dt, dk, dr, d.body, ct, ck + 1, cr, seenMu),
      };
    case 'forall_row_skolem':
      return {
        tag: 'forall_row_skolem',
        paramId: d.paramId,
        ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
        avoid: d.avoid.map((av) => shiftIKeyDb(dk, av, ck)),
        body: shiftITyAllDb(dt, dk, dr, d.body, ct, ck, cr + 1, seenMu),
      };
    case 'forall_row_db':
      return {
        tag: 'forall_row_db',
        avoid: d.avoid.map((av) => shiftIKeyDb(dk, av, ck)),
        body: shiftITyAllDb(dt, dk, dr, d.body, ct, ck, cr + 1, seenMu),
      };
    case 'mu_db':
      return { tag: 'mu_db', body: shiftITyAllDb(dt, dk, dr, d.body, ct + 1, ck, cr, seenMu) };
    case 'tuple':
      return ityTuple(d.elems.map((e) => shiftITyAllDb(dt, dk, dr, e, ct, ck, cr, seenMu)));
    case 'record':
      return ityRecord(d.fields.map((f) => ({ name: f.name, ty: shiftITyAllDb(dt, dk, dr, f.ty, ct, ck, cr, seenMu) })));
    case 'open_rec':
      return ityOpenRec(shiftISchemaDb(dt, dk, dr, d.schema, ct, ck, cr, seenMu));
    case 'table':
      return ityTable(shiftISchemaDb(dt, dk, dr, d.schema, ct, ck, cr, seenMu));
    case 'row':
      return ityRow(shiftISchemaDb(dt, dk, dr, d.schema, ct, ck, cr, seenMu));
    case 'ref':
      return ityRef(shiftITyAllDb(dt, dk, dr, d.ty, ct, ck, cr, seenMu));
    case 'raw_array':
      return ityRawArray(shiftITyAllDb(dt, dk, dr, d.ty, ct, ck, cr, seenMu));
    case 'data':
      return ityData(
        d.adtId,
        d.args.map((a) => ({ variance: a.variance, ty: shiftITyAllDb(dt, dk, dr, a.ty, ct, ck, cr, seenMu) }))
      );
    case 'refine':
      return ityRefine(
        d.refineId,
        d.args.map((a) => ({ variance: a.variance, ty: shiftITyAllDb(dt, dk, dr, a.ty, ct, ck, cr, seenMu) })),
        d.valArgs,
        shiftITyAllDb(dt, dk, dr, d.unfolded, ct, ck, cr, seenMu)
      );
    case 'union':
      return ityUnion(
        shiftITyAllDb(dt, dk, dr, d.left, ct, ck, cr, seenMu),
        shiftITyAllDb(dt, dk, dr, d.right, ct, ck, cr, seenMu)
      );
  }
}

export function shiftITyDb(amount: number, t: ITy, cutoff: number): ITy {
  return shiftITyAllDb(amount, 0, 0, t, cutoff, 0, 0);
}

export function substISchemaDb0(
  replacement: ITy,
  s0: ISchema,
  dt: number,
  dk: number,
  dr: number,
  seenMu?: Map<number, IMuObjNode>
): ISchema {
  const s = normalizeISchema(s0);
  const entries = s.entries.map((e) => ({
    key: e.key,
    ty: substITyDb0(replacement, e.ty, dt, dk, dr, seenMu),
  }));
  let tail: IRowTail = s.tail;
  if (s.tail.tag === 'slush') {
    tail = { tag: 'slush', ty: substITyDb0(replacement, s.tail.ty, dt, dk, dr, seenMu) };
  }
  return { entries, tail, ordered: s.ordered };
}

export function substITyDb0(
  replacement: ITy,
  body: ITy,
  depth: number = 0,
  dk: number = 0,
  dr: number = 0,
  seenMu?: Map<number, IMuObjNode>
): ITy {
  const d = deref(body);
  switch (d.tag) {
    case 'num':
    case 'str':
    case 'sing_str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
    case 'skolem':
    case 'uvar':
      return d;
    case 'imu_obj': {
      const muMap = seenMu ?? new Map<number, IMuObjNode>();
      const existing = muMap.get(d.paramId);
      if (existing !== undefined) return existing;
      const cloned: IMuObjNode = { tag: 'imu_obj', paramId: freshClonedMuParamId(), fields: [] };
      muMap.set(d.paramId, cloned);
      cloned.fields = d.fields.map((f) => ({ name: f.name, ty: substITyDb0(replacement, f.ty, depth + 1, dk, dr, muMap) }));
      return cloned;
    }
    case 'dbvar':
      if (d.idx === depth) return shiftITyAllDb(depth, dk, dr, replacement);
      if (d.idx > depth) return { tag: 'dbvar', idx: d.idx - 1 };
      return d;
    case 'arrow':
      return ityArrow(
        d.params.map((p) => substITyDb0(replacement, p, depth, dk, dr, seenMu)),
        substITyDb0(replacement, d.ret, depth, dk, dr, seenMu)
      );
    case 'meth':
      return ityMeth(
        substITyDb0(replacement, d.selfTy, depth, dk, dr, seenMu),
        substITyDb0(replacement, d.fnTy, depth, dk, dr, seenMu)
      );
    case 'forall_skolem':
      return {
        tag: 'forall_skolem',
        paramId: d.paramId,
        ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
        body: substITyDb0(replacement, d.body, depth + 1, dk, dr, seenMu),
      };
    case 'forall_db':
      return { tag: 'forall_db', body: substITyDb0(replacement, d.body, depth + 1, dk, dr, seenMu) };
    case 'forall_key_skolem':
      return {
        tag: 'forall_key_skolem',
        paramId: d.paramId,
        ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
        avoid: d.avoid,
        body: substITyDb0(replacement, d.body, depth, dk + 1, dr, seenMu),
      };
    case 'forall_key_db':
      return {
        tag: 'forall_key_db',
        avoid: d.avoid,
        body: substITyDb0(replacement, d.body, depth, dk + 1, dr, seenMu),
      };
    case 'forall_row_skolem':
      return {
        tag: 'forall_row_skolem',
        paramId: d.paramId,
        ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
        avoid: d.avoid,
        body: substITyDb0(replacement, d.body, depth, dk, dr + 1, seenMu),
      };
    case 'forall_row_db':
      return {
        tag: 'forall_row_db',
        avoid: d.avoid,
        body: substITyDb0(replacement, d.body, depth, dk, dr + 1, seenMu),
      };
    case 'mu_db':
      return { tag: 'mu_db', body: substITyDb0(replacement, d.body, depth + 1, dk, dr, seenMu) };
    case 'tuple':
      return ityTuple(d.elems.map((e) => substITyDb0(replacement, e, depth, dk, dr, seenMu)));
    case 'record':
      return ityRecord(d.fields.map((f) => ({ name: f.name, ty: substITyDb0(replacement, f.ty, depth, dk, dr, seenMu) })));
    case 'open_rec':
      return ityOpenRec(substISchemaDb0(replacement, d.schema, depth, dk, dr, seenMu));
    case 'table':
      return ityTable(substISchemaDb0(replacement, d.schema, depth, dk, dr, seenMu));
    case 'row':
      return ityRow(substISchemaDb0(replacement, d.schema, depth, dk, dr, seenMu));
    case 'ref':
      return ityRef(substITyDb0(replacement, d.ty, depth, dk, dr, seenMu));
    case 'raw_array':
      return ityRawArray(substITyDb0(replacement, d.ty, depth, dk, dr, seenMu));
    case 'data':
      return ityData(
        d.adtId,
        d.args.map((a) => ({ variance: a.variance, ty: substITyDb0(replacement, a.ty, depth, dk, dr, seenMu) }))
      );
    case 'refine':
      return ityRefine(
        d.refineId,
        d.args.map((a) => ({ variance: a.variance, ty: substITyDb0(replacement, a.ty, depth, dk, dr, seenMu) })),
        d.valArgs,
        substITyDb0(replacement, d.unfolded, depth, dk, dr, seenMu)
      );
    case 'union':
      return ityUnion(
        substITyDb0(replacement, d.left, depth, dk, dr, seenMu),
        substITyDb0(replacement, d.right, depth, dk, dr, seenMu)
      );
  }
}

export function substIKeyColDb0(repl: IColKey, k0: IColKey, dk: number): IColKey {
  const k = derefKey(k0);
  if (k.tag === 'kdb') {
    if (k.idx === dk) return shiftIKeyDb(dk, repl, 0);
    if (k.idx > dk) return { tag: 'kdb', idx: k.idx - 1 };
  }
  return k;
}

export function substIKeyDb0(repl: IColKey, body: ITy, dk: number = 0, seenMu?: Map<number, IMuObjNode>): ITy {
  const d = deref(body);
  switch (d.tag) {
    case 'num':
    case 'str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
    case 'dbvar':
    case 'skolem':
    case 'uvar':
      return d;
    case 'imu_obj': {
      const muMap = seenMu ?? new Map<number, IMuObjNode>();
      const existing = muMap.get(d.paramId);
      if (existing !== undefined) return existing;
      const cloned: IMuObjNode = { tag: 'imu_obj', paramId: freshClonedMuParamId(), fields: [] };
      muMap.set(d.paramId, cloned);
      cloned.fields = d.fields.map((f) => ({ name: f.name, ty: substIKeyDb0(repl, f.ty, dk, muMap) }));
      return cloned;
    }
    case 'sing_str':
      return itySingStr(substIKeyColDb0(repl, d.key, dk));
    case 'arrow':
      return ityArrow(d.params.map((p) => substIKeyDb0(repl, p, dk, seenMu)), substIKeyDb0(repl, d.ret, dk, seenMu));
    case 'meth':
      return ityMeth(
        substIKeyDb0(repl, d.selfTy, dk, seenMu),
        substIKeyDb0(repl, d.fnTy, dk, seenMu)
      );
    case 'forall_skolem':
      return {
        tag: 'forall_skolem',
        paramId: d.paramId,
        ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
        body: substIKeyDb0(repl, d.body, dk, seenMu),
      };
    case 'forall_db':
      return { tag: 'forall_db', body: substIKeyDb0(repl, d.body, dk, seenMu) };
    case 'forall_key_skolem':
      return {
        tag: 'forall_key_skolem',
        paramId: d.paramId,
        ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
        avoid: d.avoid.map((av) => substIKeyColDb0(repl, av, dk)),
        body: substIKeyDb0(repl, d.body, dk + 1, seenMu),
      };
    case 'forall_key_db':
      return {
        tag: 'forall_key_db',
        avoid: d.avoid.map((av) => substIKeyColDb0(repl, av, dk)),
        body: substIKeyDb0(repl, d.body, dk + 1, seenMu),
      };
    case 'forall_row_skolem':
      return {
        tag: 'forall_row_skolem',
        paramId: d.paramId,
        ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
        avoid: d.avoid.map((av) => substIKeyColDb0(repl, av, dk)),
        body: substIKeyDb0(repl, d.body, dk, seenMu),
      };
    case 'forall_row_db':
      return {
        tag: 'forall_row_db',
        avoid: d.avoid.map((av) => substIKeyColDb0(repl, av, dk)),
        body: substIKeyDb0(repl, d.body, dk, seenMu),
      };
    case 'mu_db':
      return { tag: 'mu_db', body: substIKeyDb0(repl, d.body, dk, seenMu) };
    case 'tuple':
      return ityTuple(d.elems.map((e) => substIKeyDb0(repl, e, dk, seenMu)));
    case 'record':
      return ityRecord(d.fields.map((f) => ({ name: f.name, ty: substIKeyDb0(repl, f.ty, dk, seenMu) })));
    case 'open_rec':
    case 'table':
    case 'row': {
      const s = normalizeISchema(d.schema);
      const entries = s.entries.map((e) => ({
        key: substIKeyColDb0(repl, e.key, dk),
        ty: substIKeyDb0(repl, e.ty, dk, seenMu),
      }));
      const tail: IRowTail =
        s.tail.tag === 'slush' ? { tag: 'slush', ty: substIKeyDb0(repl, s.tail.ty, dk, seenMu) } : s.tail;
      const ns: ISchema = { entries, tail, ordered: s.ordered };
      return d.tag === 'open_rec' ? ityOpenRec(ns) : d.tag === 'table' ? ityTable(ns) : ityRow(ns);
    }
    case 'data':
      return ityData(d.adtId, d.args.map((a) => ({ variance: a.variance, ty: substIKeyDb0(repl, a.ty, dk, seenMu) })));
    case 'refine':
      return ityRefine(
        d.refineId,
        d.args.map((a) => ({ variance: a.variance, ty: substIKeyDb0(repl, a.ty, dk, seenMu) })),
        d.valArgs,
        substIKeyDb0(repl, d.unfolded, dk, seenMu)
      );
    case 'ref':
      return ityRef(substIKeyDb0(repl, d.ty, dk, seenMu));
    case 'raw_array':
      return ityRawArray(substIKeyDb0(repl, d.ty, dk, seenMu));
    case 'union':
      return ityUnion(substIKeyDb0(repl, d.left, dk, seenMu), substIKeyDb0(repl, d.right, dk, seenMu));
  }
}

export function substIRowDb0(
  repl: ISchema,
  body: ITy,
  dt: number = 0,
  dk: number = 0,
  dr: number = 0,
  seenMu?: Map<number, IMuObjNode>
): ITy {
  const d = deref(body);
  switch (d.tag) {
    case 'num':
    case 'str':
    case 'sing_str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
    case 'dbvar':
    case 'skolem':
    case 'uvar':
      return d;
    case 'imu_obj': {
      const muMap = seenMu ?? new Map<number, IMuObjNode>();
      const existing = muMap.get(d.paramId);
      if (existing !== undefined) return existing;
      const cloned: IMuObjNode = { tag: 'imu_obj', paramId: freshClonedMuParamId(), fields: [] };
      muMap.set(d.paramId, cloned);
      cloned.fields = d.fields.map((f) => ({ name: f.name, ty: substIRowDb0(repl, f.ty, dt + 1, dk, dr, muMap) }));
      return cloned;
    }
    case 'arrow':
      return ityArrow(
        d.params.map((p) => substIRowDb0(repl, p, dt, dk, dr, seenMu)),
        substIRowDb0(repl, d.ret, dt, dk, dr, seenMu)
      );
    case 'meth':
      return ityMeth(
        substIRowDb0(repl, d.selfTy, dt, dk, dr, seenMu),
        substIRowDb0(repl, d.fnTy, dt, dk, dr, seenMu)
      );
    case 'forall_skolem':
      return {
        tag: 'forall_skolem',
        paramId: d.paramId,
        ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
        body: substIRowDb0(repl, d.body, dt + 1, dk, dr, seenMu),
      };
    case 'forall_db':
      return { tag: 'forall_db', body: substIRowDb0(repl, d.body, dt + 1, dk, dr, seenMu) };
    case 'forall_key_skolem':
      return {
        tag: 'forall_key_skolem',
        paramId: d.paramId,
        ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
        avoid: d.avoid,
        body: substIRowDb0(repl, d.body, dt, dk + 1, dr, seenMu),
      };
    case 'forall_key_db':
      return { tag: 'forall_key_db', avoid: d.avoid, body: substIRowDb0(repl, d.body, dt, dk + 1, dr, seenMu) };
    case 'forall_row_skolem':
      return {
        tag: 'forall_row_skolem',
        paramId: d.paramId,
        ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
        avoid: d.avoid,
        body: substIRowDb0(repl, d.body, dt, dk, dr + 1, seenMu),
      };
    case 'forall_row_db':
      return { tag: 'forall_row_db', avoid: d.avoid, body: substIRowDb0(repl, d.body, dt, dk, dr + 1, seenMu) };
    case 'mu_db':
      return { tag: 'mu_db', body: substIRowDb0(repl, d.body, dt + 1, dk, dr, seenMu) };
    case 'tuple':
      return ityTuple(d.elems.map((e) => substIRowDb0(repl, e, dt, dk, dr, seenMu)));
    case 'record':
      return ityRecord(d.fields.map((f) => ({ name: f.name, ty: substIRowDb0(repl, f.ty, dt, dk, dr, seenMu) })));
    case 'open_rec':
    case 'table':
    case 'row': {
      const s = normalizeISchema(d.schema);
      const entries = s.entries.map((e) => ({
        key: e.key,
        ty: substIRowDb0(repl, e.ty, dt, dk, dr, seenMu),
      }));
      let finalEntries = entries;
      let finalTail: IRowTail = s.tail;
      if (s.tail.tag === 'slush') {
        finalTail = { tag: 'slush', ty: substIRowDb0(repl, s.tail.ty, dt, dk, dr, seenMu) };
      } else if (s.tail.tag === 'rdb') {
        if (s.tail.idx === dr) {
          const shifted = shiftISchemaDb(dt, dk, dr, repl, 0, 0, 0);
          finalEntries = [...entries, ...shifted.entries];
          finalTail = shifted.tail;
        } else if (s.tail.idx > dr) {
          finalTail = { tag: 'rdb', idx: s.tail.idx - 1 };
        }
      }
      const ns: ISchema = { entries: finalEntries, tail: finalTail, ordered: s.ordered };
      return d.tag === 'open_rec' ? ityOpenRec(ns) : d.tag === 'table' ? ityTable(ns) : ityRow(ns);
    }
    case 'data':
      return ityData(
        d.adtId,
        d.args.map((a) => ({ variance: a.variance, ty: substIRowDb0(repl, a.ty, dt, dk, dr, seenMu) }))
      );
    case 'refine':
      return ityRefine(
        d.refineId,
        d.args.map((a) => ({ variance: a.variance, ty: substIRowDb0(repl, a.ty, dt, dk, dr, seenMu) })),
        d.valArgs,
        substIRowDb0(repl, d.unfolded, dt, dk, dr, seenMu)
      );
    case 'ref':
      return ityRef(substIRowDb0(repl, d.ty, dt, dk, dr, seenMu));
    case 'raw_array':
      return ityRawArray(substIRowDb0(repl, d.ty, dt, dk, dr, seenMu));
    case 'union':
      return ityUnion(substIRowDb0(repl, d.left, dt, dk, dr, seenMu), substIRowDb0(repl, d.right, dt, dk, dr, seenMu));
  }
}

export function hasActiveKeyUVar(k0: IColKey): boolean {
  const k = derefKey(k0);
  return k.tag === 'kuvar' && k.generalizedParamId === undefined;
}

export function hasActiveSchemaUVar(s0: ISchema, seenMu?: Set<number>): boolean {
  const s = normalizeISchema(s0);
  for (const e of s.entries) {
    if (hasActiveKeyUVar(e.key) || hasActiveUVar(e.ty, seenMu)) return true;
  }
  if (s.tail.tag === 'slush') return hasActiveUVar(s.tail.ty, seenMu);
  if (s.tail.tag === 'ruvar') return s.tail.generalizedParamId === undefined;
  return false;
}

export function hasActiveUVar(t: ITy, seenMu?: Set<number>): boolean {
  const d = deref(t);
  switch (d.tag) {
    case 'uvar':
      return d.generalizedParamId === undefined;
    case 'sing_str':
      return hasActiveKeyUVar(d.key);
    case 'arrow':
      return d.params.some((p) => hasActiveUVar(p, seenMu)) || hasActiveUVar(d.ret, seenMu);
    case 'meth':
      return hasActiveUVar(d.selfTy, seenMu) || hasActiveUVar(d.fnTy, seenMu);
    case 'forall_skolem':
    case 'forall_db':
    case 'mu_db':
      return hasActiveUVar(d.body, seenMu);
    case 'forall_key_skolem':
    case 'forall_key_db':
    case 'forall_row_skolem':
    case 'forall_row_db':
      return d.avoid.some(hasActiveKeyUVar) || hasActiveUVar(d.body, seenMu);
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
    case 'open_rec':
    case 'table':
    case 'row':
      return hasActiveSchemaUVar(d.schema, seenMu);
    case 'ref':
    case 'raw_array':
      return hasActiveUVar(d.ty, seenMu);
    case 'data':
      return d.args.some((a) => hasActiveUVar(a.ty, seenMu));
    case 'refine':
      return d.args.some((a) => hasActiveUVar(a.ty, seenMu)) || hasActiveUVar(d.unfolded, seenMu);
    case 'union':
      return hasActiveUVar(d.left, seenMu) || hasActiveUVar(d.right, seenMu);
    default:
      return false;
  }
}

export function adjustKeyLevel(k0: IColKey, maxLevel: number): void {
  const k = derefKey(k0);
  if (k.tag === 'kuvar' && k.generalizedParamId === undefined && k.level > maxLevel) {
    k.level = maxLevel;
  }
}

export function occursInAndAdjustSchemaLevel(
  uvarId: number,
  maxLevel: number,
  s0: ISchema,
  seenMu?: Set<number>
): boolean {
  const s = normalizeISchema(s0);
  let hit = false;
  for (const e of s.entries) {
    adjustKeyLevel(e.key, maxLevel);
    if (occursInAndAdjustLevel(uvarId, maxLevel, e.ty, seenMu)) hit = true;
  }
  if (s.tail.tag === 'slush') {
    if (occursInAndAdjustLevel(uvarId, maxLevel, s.tail.ty, seenMu)) hit = true;
  } else if (s.tail.tag === 'ruvar' && s.tail.generalizedParamId === undefined && s.tail.level > maxLevel) {
    s.tail.level = maxLevel;
  }
  return hit;
}

export function occursInAndAdjustLevel(uvarId: number, maxLevel: number, t: ITy, seenMu?: Set<number>): boolean {
  const d = deref(t);
  switch (d.tag) {
    case 'uvar':
      if (d.generalizedParamId !== undefined) return false;
      if (d.id === uvarId) return true;
      if (d.level > maxLevel) {
        d.level = maxLevel;
      }
      return false;
    case 'sing_str':
      adjustKeyLevel(d.key, maxLevel);
      return false;
    case 'arrow': {
      let hit = false;
      for (const p of d.params) {
        if (occursInAndAdjustLevel(uvarId, maxLevel, p, seenMu)) hit = true;
      }
      if (occursInAndAdjustLevel(uvarId, maxLevel, d.ret, seenMu)) hit = true;
      return hit;
    }
    case 'meth': {
      const l = occursInAndAdjustLevel(uvarId, maxLevel, d.selfTy, seenMu);
      const r = occursInAndAdjustLevel(uvarId, maxLevel, d.fnTy, seenMu);
      return l || r;
    }
    case 'forall_skolem':
    case 'forall_db':
    case 'mu_db':
      return occursInAndAdjustLevel(uvarId, maxLevel, d.body, seenMu);
    case 'forall_key_skolem':
    case 'forall_key_db':
    case 'forall_row_skolem':
    case 'forall_row_db':
      for (const av of d.avoid) adjustKeyLevel(av, maxLevel);
      return occursInAndAdjustLevel(uvarId, maxLevel, d.body, seenMu);
    case 'imu_obj': {
      const s = seenMu ?? new Set<number>();
      if (s.has(d.paramId)) return false;
      s.add(d.paramId);
      let hit = false;
      for (const f of d.fields) {
        if (occursInAndAdjustLevel(uvarId, maxLevel, f.ty, s)) hit = true;
      }
      return hit;
    }
    case 'tuple': {
      let hit = false;
      for (const e of d.elems) {
        if (occursInAndAdjustLevel(uvarId, maxLevel, e, seenMu)) hit = true;
      }
      return hit;
    }
    case 'record': {
      let hit = false;
      for (const f of d.fields) {
        if (occursInAndAdjustLevel(uvarId, maxLevel, f.ty, seenMu)) hit = true;
      }
      return hit;
    }
    case 'open_rec':
    case 'table':
    case 'row':
      return occursInAndAdjustSchemaLevel(uvarId, maxLevel, d.schema, seenMu);
    case 'ref':
    case 'raw_array':
      return occursInAndAdjustLevel(uvarId, maxLevel, d.ty, seenMu);
    case 'data': {
      let hit = false;
      for (const a of d.args) {
        if (occursInAndAdjustLevel(uvarId, maxLevel, a.ty, seenMu)) hit = true;
      }
      return hit;
    }
    case 'refine': {
      let hit = false;
      for (const a of d.args) {
        if (occursInAndAdjustLevel(uvarId, maxLevel, a.ty, seenMu)) hit = true;
      }
      if (occursInAndAdjustLevel(uvarId, maxLevel, d.unfolded, seenMu)) hit = true;
      return hit;
    }
    case 'union': {
      const l = occursInAndAdjustLevel(uvarId, maxLevel, d.left, seenMu);
      const r = occursInAndAdjustLevel(uvarId, maxLevel, d.right, seenMu);
      return l || r;
    }
    default:
      return false;
  }
}

export interface ActiveVarBuckets {
  readonly ty: UVarNode[];
  readonly key: KUVarNode[];
  readonly row: RUVarNode[];
  readonly seenTy: Set<number>;
  readonly seenKey: Set<number>;
  readonly seenRow: Set<number>;
}

export function collectActiveKeyUVar(k0: IColKey, buckets: ActiveVarBuckets): void {
  const k = derefKey(k0);
  if (k.tag === 'kuvar' && k.generalizedParamId === undefined && !buckets.seenKey.has(k.id)) {
    buckets.seenKey.add(k.id);
    buckets.key.push(k);
    for (const av of k.avoid) collectActiveKeyUVar(av, buckets);
  }
}

export function collectActiveSchemaVars(s0: ISchema, buckets: ActiveVarBuckets, seenMu?: Set<number>): void {
  const s = normalizeISchema(s0);
  for (const e of s.entries) {
    collectActiveKeyUVar(e.key, buckets);
    collectActiveVarsAll(e.ty, buckets, seenMu);
  }
  if (s.tail.tag === 'slush') {
    collectActiveVarsAll(s.tail.ty, buckets, seenMu);
  } else if (s.tail.tag === 'ruvar' && s.tail.generalizedParamId === undefined && !buckets.seenRow.has(s.tail.id)) {
    buckets.seenRow.add(s.tail.id);
    buckets.row.push(s.tail);
    for (const av of s.tail.avoid) collectActiveKeyUVar(av, buckets);
  }
}

export function collectActiveVarsAll(t: ITy, buckets: ActiveVarBuckets, seenMu?: Set<number>): void {
  const d = deref(t);
  switch (d.tag) {
    case 'uvar':
      if (d.generalizedParamId === undefined && !buckets.seenTy.has(d.id)) {
        buckets.seenTy.add(d.id);
        buckets.ty.push(d);
        for (const ub of d.upperBounds) collectActiveVarsAll(ub, buckets, seenMu);
      }
      return;
    case 'sing_str':
      collectActiveKeyUVar(d.key, buckets);
      return;
    case 'arrow':
      for (const p of d.params) collectActiveVarsAll(p, buckets, seenMu);
      collectActiveVarsAll(d.ret, buckets, seenMu);
      return;
    case 'meth':
      collectActiveVarsAll(d.selfTy, buckets, seenMu);
      collectActiveVarsAll(d.fnTy, buckets, seenMu);
      return;
    case 'forall_skolem':
    case 'forall_db':
    case 'mu_db':
      collectActiveVarsAll(d.body, buckets, seenMu);
      return;
    case 'forall_key_skolem':
    case 'forall_key_db':
    case 'forall_row_skolem':
    case 'forall_row_db':
      for (const av of d.avoid) collectActiveKeyUVar(av, buckets);
      collectActiveVarsAll(d.body, buckets, seenMu);
      return;
    case 'imu_obj': {
      const s = seenMu ?? new Set<number>();
      if (s.has(d.paramId)) return;
      s.add(d.paramId);
      for (const f of d.fields) collectActiveVarsAll(f.ty, buckets, s);
      return;
    }
    case 'tuple':
      for (const e of d.elems) collectActiveVarsAll(e, buckets, seenMu);
      return;
    case 'record':
      for (const f of d.fields) collectActiveVarsAll(f.ty, buckets, seenMu);
      return;
    case 'open_rec':
    case 'table':
    case 'row':
      collectActiveSchemaVars(d.schema, buckets, seenMu);
      return;
    case 'ref':
    case 'raw_array':
      collectActiveVarsAll(d.ty, buckets, seenMu);
      return;
    case 'data':
      for (const a of d.args) collectActiveVarsAll(a.ty, buckets, seenMu);
      return;
    case 'refine':
      for (const a of d.args) collectActiveVarsAll(a.ty, buckets, seenMu);
      collectActiveVarsAll(d.unfolded, buckets, seenMu);
      return;
    case 'union':
      collectActiveVarsAll(d.left, buckets, seenMu);
      collectActiveVarsAll(d.right, buckets, seenMu);
      return;
    default:
      return;
  }
}

export function collectActiveUVars(t: ITy, out: UVarNode[], seenIds: Set<number>, seenMu?: Set<number>): void {
  collectActiveVarsAll(
    t,
    { ty: out, key: [], row: [], seenTy: seenIds, seenKey: new Set(), seenRow: new Set() },
    seenMu
  );
}

export function collectUVarVariance(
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
      collectUVarVariance(d.fnTy, pol, cov, contra, seenMu);
      return;
    }
    case 'forall_skolem':
    case 'forall_db':
    case 'forall_key_skolem':
    case 'forall_key_db':
    case 'forall_row_skolem':
    case 'forall_row_db':
      collectUVarVariance(d.body, pol, cov, contra, seenMu);
      return;
    case 'mu_db':
      collectUVarVariance(d.body, 0, cov, contra, seenMu);
      return;
    case 'ref':
    case 'raw_array':
      collectUVarVariance(d.ty, 0, cov, contra, seenMu);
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
    case 'open_rec': {
      const s = normalizeISchema(d.schema);
      for (const e of s.entries) collectUVarVariance(e.ty, 0, cov, contra, seenMu);
      if (s.tail.tag === 'slush') collectUVarVariance(s.tail.ty, 0, cov, contra, seenMu);
      return;
    }
    case 'table':
    case 'row': {
      const s = normalizeISchema(d.schema);
      for (const e of s.entries) collectUVarVariance(e.ty, pol, cov, contra, seenMu);
      if (s.tail.tag === 'slush') collectUVarVariance(s.tail.ty, pol, cov, contra, seenMu);
      return;
    }
    case 'data':
    case 'refine':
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

export interface IFixSig {
  readonly name?: string;
  readonly symId?: number;
  readonly binders: readonly IPolyBinder[];
  readonly params: readonly ITy[];
  readonly paramBinders?: readonly ParamBinderHint[];
  readonly ret: ITy;
}

export interface IRecordFieldExpr {
  readonly name: string;
  readonly expr: IExpr;
}

export interface ICasesBranch {
  readonly varIdx: number;
  readonly body: IExpr;
  readonly fieldBinders?: readonly CasesFieldBinderHint[];
}

export type ITableHelperOp =
  | { readonly kind: 'row-col-names'; readonly row: IExpr; readonly rowTy: ITy; readonly listAdtId: number }
  | { readonly kind: 'tbl-col-names'; readonly tbl: IExpr; readonly tblTy: ITy; readonly listAdtId: number }
  | { readonly kind: 'tbl-all-rows'; readonly tbl: IExpr; readonly tblTy: ITy; readonly rowTy: ITy; readonly listAdtId: number }
  | { readonly kind: 'tbl-extract-col'; readonly tbl: IExpr; readonly tblTy: ITy; readonly col: IExpr; readonly colArgTy: ITy; readonly elemTy: ITy; readonly listAdtId: number }
  | { readonly kind: 'tbl-col-n'; readonly tbl: IExpr; readonly elemTy: ITy; readonly colIdx: IExpr; readonly listAdtId: number }
  | { readonly kind: 'tbl-all-columns'; readonly tbl: IExpr; readonly elemTy: ITy; readonly listAdtId: number }
  | { readonly kind: 'tbl-filter'; readonly tbl: IExpr; readonly tblTy: ITy; readonly rowTy: ITy; readonly pred: IExpr }
  | { readonly kind: 'tbl-filter-by'; readonly tbl: IExpr; readonly tblTy: ITy; readonly col: IExpr; readonly colArgTy: ITy; readonly cellTy: ITy; readonly pred: IExpr }
  | { readonly kind: 'build-col-vals'; readonly tbl: IExpr; readonly tblTy: ITy; readonly rowTy: ITy; readonly col: IExpr; readonly colArgTy: ITy; readonly valTy: ITy; readonly oneColTblTy: ITy; readonly fn: IExpr }
  | { readonly kind: 'transform-col-vals'; readonly tbl: IExpr; readonly tblTy: ITy; readonly col: IExpr; readonly colArgTy: ITy; readonly oldTy: ITy; readonly newTy: ITy; readonly oneColTblTy: ITy; readonly fn: IExpr }
  | { readonly kind: 'one-col-from-list'; readonly col: IExpr; readonly colArgTy: ITy; readonly valTy: ITy; readonly listAdtId: number; readonly oneColTblTy: ITy; readonly lst: IExpr }
  | { readonly kind: 'reducer-vals'; readonly tbl: IExpr; readonly tblTy: ITy; readonly srcCol: IExpr; readonly srcColArgTy: ITy; readonly outCol: IExpr; readonly outColArgTy: ITy; readonly inTy: ITy; readonly accTy: ITy; readonly outTy: ITy; readonly oneColTblTy: ITy; readonly oneFn: IExpr; readonly redFn: IExpr }
  | { readonly kind: 'tbl-reduce'; readonly tbl: IExpr; readonly tblTy: ITy; readonly col: IExpr; readonly colArgTy: ITy; readonly inTy: ITy; readonly accTy: ITy; readonly outTy: ITy; readonly oneFn: IExpr; readonly redFn: IExpr }
  | { readonly kind: 'tbl-merge-sort'; readonly tbl: IExpr; readonly tblTy: ITy; readonly cmp: IExpr; readonly listAdtId: number }
  | { readonly kind: 'dyn-select-cols'; readonly tbl: IExpr; readonly elemTy: ITy; readonly cols: IExpr; readonly listAdtId: number }
  | { readonly kind: 'load-col-from-contents'; readonly contents: IExpr; readonly cellTy: ITy; readonly colName: string; readonly colIdx: number; readonly colTy: ITy; readonly listAdtId: number; readonly oneColTblTy: ITy; readonly san: IExpr };

export type IExpr =
  | { readonly tag: 'ibvar'; readonly idx: number; readonly ty: ITy; readonly recSelfSig?: { binders: IPolyBinder[]; bodyTy: ITy }; readonly loc?: Loc }
  | { readonly tag: 'igvar'; readonly idx: number; readonly ty: ITy; readonly capturedArity: number; readonly loc?: Loc }
  | { readonly tag: 'ilit'; readonly lit: Lit; readonly ty: Ty; readonly loc?: Loc }
  | { readonly tag: 'ilam'; readonly params: readonly ITy[]; readonly paramBinders?: readonly ParamBinderHint[]; readonly body: IExpr; readonly retTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'imeth'; readonly selfTy: ITy; readonly fnBody: IExpr; readonly fnTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'itylam'; readonly paramId: number; readonly body: IExpr; readonly loc?: Loc }
  | { readonly tag: 'ityapp'; readonly expr: IExpr; readonly argTy: ITy; readonly resTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'ikeylam'; readonly paramId: number; readonly avoid: readonly IColKey[]; readonly body: IExpr; readonly loc?: Loc }
  | { readonly tag: 'ikeyapp'; readonly expr: IExpr; readonly argKey: IColKey; readonly avoid: readonly IColKey[]; readonly resTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'irowlam'; readonly paramId: number; readonly avoid: readonly IColKey[]; readonly body: IExpr; readonly loc?: Loc }
  | { readonly tag: 'irowapp'; readonly expr: IExpr; readonly argSchema: ISchema; readonly avoid: readonly IColKey[]; readonly resTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'ifold'; readonly muTy: ITy; readonly expr: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iunfold'; readonly muTy: ITy; readonly unfoldedTy: ITy; readonly expr: IExpr; readonly loc?: Loc }
  | { readonly tag: 'ituple'; readonly elems: readonly IExpr[]; readonly elemTys: readonly ITy[]; readonly loc?: Loc }
  | { readonly tag: 'ituple_get'; readonly tup: IExpr; readonly tupTy: ITy; readonly idx: number; readonly elemTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'irecord'; readonly fields: readonly IRecordFieldExpr[]; readonly fieldTys: readonly IRecordField[]; readonly loc?: Loc }
  | { readonly tag: 'irec_extend'; readonly base: IExpr; readonly baseTy: ITy; readonly updates: readonly IRecordFieldExpr[]; readonly resTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'iget_field'; readonly expr: IExpr; readonly recTy: ITy; readonly field: string; readonly resTy: ITy; readonly eraseMeth: boolean; readonly loc?: Loc }
  | { readonly tag: 'irow_lit'; readonly fields: readonly IRecordFieldExpr[]; readonly fieldTys: readonly IRecordField[]; readonly loc?: Loc }
  | { readonly tag: 'irow_get'; readonly row: IExpr; readonly rowTy: ITy; readonly col: IExpr; readonly colTy: ITy; readonly resTy: ITy; readonly slushJoinTy?: ITy; readonly loc?: Loc }
  | { readonly tag: 'irow_get_opt'; readonly row: IExpr; readonly rowTy: ITy; readonly col: IExpr; readonly knownColTy?: ITy; readonly elemJoinTy: ITy; readonly optAdtId: number; readonly loc?: Loc }
  | { readonly tag: 'itable_lit'; readonly cols: readonly string[]; readonly colTys: readonly ITy[]; readonly rows: readonly (readonly IExpr[])[]; readonly loc?: Loc }
  | { readonly tag: 'itable_row'; readonly tbl: IExpr; readonly tblTy: ITy; readonly args: readonly IExpr[]; readonly resTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'itable_empty'; readonly tbl: IExpr; readonly tblTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'itable_empty_from_row'; readonly row: IExpr; readonly rowTy: ITy; readonly resTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'itable_len'; readonly tbl: IExpr; readonly tblTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'itable_row_n'; readonly tbl: IExpr; readonly tblTy: ITy; readonly idx: IExpr; readonly resTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'itable_add_row'; readonly tbl: IExpr; readonly tblTy: ITy; readonly row: IExpr; readonly expectedRowTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'itable_stack'; readonly t1: IExpr; readonly t1Ty: ITy; readonly t2: IExpr; readonly expectedT2Ty: ITy; readonly loc?: Loc }
  | { readonly tag: 'itable_hconcat'; readonly t1: IExpr; readonly t1Ty: ITy; readonly t2: IExpr; readonly t2Ty: ITy; readonly resTy: ITy; readonly slushJoinTy?: ITy; readonly slushKeepEntries?: boolean; readonly loc?: Loc }
  | { readonly tag: 'itable_replace_col'; readonly tbl: IExpr; readonly tblTy: ITy; readonly col: IExpr; readonly colTy: ITy; readonly valsTbl: IExpr; readonly valsTblTy: ITy; readonly resTy: ITy; readonly slushJoinTy?: ITy; readonly loc?: Loc }
  | { readonly tag: 'itable_drop'; readonly tbl: IExpr; readonly tblTy: ITy; readonly col: IExpr; readonly colTy: ITy; readonly resTy: ITy; readonly slushJoinTy?: ITy; readonly loc?: Loc }
  | { readonly tag: 'itable_rename'; readonly tbl: IExpr; readonly tblTy: ITy; readonly oldCol: IExpr; readonly oldColTy: ITy; readonly newCol: IExpr; readonly newColTy: ITy; readonly resTy: ITy; readonly slushJoinTy?: ITy; readonly loc?: Loc }
  | { readonly tag: 'itable_select'; readonly tbl: IExpr; readonly tblTy: ITy; readonly cols: readonly IExpr[]; readonly colTys: readonly ITy[]; readonly resTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'itable_helper'; readonly op: ITableHelperOp; readonly resTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'ialloc_ref'; readonly elemTy: ITy; readonly init: IExpr; readonly loc?: Loc }
  | { readonly tag: 'ialloc_uninit'; readonly elemTy: ITy; readonly name?: string; readonly loc?: Loc }
  | { readonly tag: 'ideref'; readonly ref: IExpr; readonly elemTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'iset_ref'; readonly ref: IExpr; readonly elemTy: ITy; readonly val: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iraw_array_lit'; readonly elemTy: ITy; readonly elems: readonly IExpr[]; readonly loc?: Loc }
  | { readonly tag: 'iraw_array_of'; readonly elemTy: ITy; readonly init: IExpr; readonly count: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iraw_array_get'; readonly arr: IExpr; readonly elemTy: ITy; readonly idx: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iraw_array_set'; readonly arr: IExpr; readonly elemTy: ITy; readonly idx: IExpr; readonly val: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iraw_array_len'; readonly arr: IExpr; readonly elemTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'iadt_ctor'; readonly adtId: number; readonly varIdx: number; readonly tyArgs: readonly ITy[]; readonly fieldTys: readonly ITy[]; readonly resTy: ITy; readonly allocId?: number; readonly args: readonly IExpr[]; readonly loc?: Loc }
  | { readonly tag: 'icases'; readonly adtId: number; readonly tyArgs: readonly ITy[]; readonly scrutExpectedTy: ITy; readonly retTy: ITy; readonly scrut: IExpr; readonly branches: readonly ICasesBranch[]; readonly elseBranch?: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iis_adt'; readonly adtId: number; readonly expr: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iis_variant'; readonly adtId: number; readonly varIdx: number; readonly expr: IExpr; readonly loc?: Loc }
  | { readonly tag: 'ias_tag'; readonly groundTag: GroundTag; readonly scrut: IExpr; readonly elseBranch: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iletrec'; readonly sigs: readonly IFixSig[]; readonly bodies: readonly IExpr[]; readonly body: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iapp'; readonly fn: IExpr; readonly fnParamTys: readonly ITy[]; readonly fnRetTy: ITy; readonly rawFnTy?: ITy; readonly args: readonly IExpr[]; readonly loc?: Loc }
  | { readonly tag: 'iprim'; readonly prim: PrimName; readonly paramTys: readonly Ty[]; readonly retTy: Ty; readonly args: readonly IExpr[]; readonly loc?: Loc }
  | { readonly tag: 'ieq_step'; readonly eqStepAdtId: number; readonly eqResAdtId: number; readonly eqModeAdtId: number; readonly args: readonly IExpr[]; readonly loc?: Loc }
  | { readonly tag: 'ilet'; readonly ty: ITy; readonly val: IExpr; readonly body: IExpr; readonly loc?: Loc; readonly binderMeta?: LetBinderHint }
  | { readonly tag: 'irefine_cast'; readonly baseTy: ITy; readonly targetTy: ITy; readonly label: string; readonly val: IExpr; readonly cond: IExpr; readonly loc?: Loc; readonly castMeta?: CastSiteHintMeta }
  | { readonly tag: 'iif'; readonly cond: IExpr; readonly thenBranch: IExpr; readonly elseBranch: IExpr; readonly joinTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'iseq'; readonly first: IExpr; readonly second: IExpr; readonly loc?: Loc }
  | { readonly tag: 'itry_catch'; readonly body: IExpr; readonly handler: IExpr; readonly resTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'iraise'; readonly expr: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iascribe'; readonly expr: IExpr; readonly targetTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'ideferred_dot'; readonly expr: IExpr; readonly objTy: ITy; readonly field: string; readonly resTy: ITy; readonly loc: Loc }
  | {
      readonly tag: 'ideferred_extend';
      readonly base: IExpr;
      readonly baseTy: ITy;
      readonly updates: readonly { readonly name: string; readonly expr: IExpr; readonly ty: ITy; readonly fieldLoc: Loc; readonly valLoc: Loc }[];
      readonly resTy: ITy;
      readonly loc: Loc;
    }
  | {
      readonly tag: 'ideferred_poly_dot';
      readonly expr: IExpr;
      readonly objTy: ITy;
      readonly field: string;
      readonly explicitTyArgs: readonly ITy[];
      readonly callArgs?: readonly { readonly ir: IExpr; readonly ty: ITy; readonly loc: Loc }[];
      readonly resTy: ITy;
      readonly level: number;
      resolvedIr?: IExpr;
      readonly loc: Loc;
    }
  | { readonly tag: 'iconst'; readonly expr: Expr; readonly ty: Ty };

export function isPolySafeIExpr(ie: IExpr): boolean {
  switch (ie.tag) {
    case 'ilit':
    case 'ilam':
    case 'imeth':
      return true;
    case 'itylam':
    case 'ikeylam':
    case 'irowlam':
      return isPolySafeIExpr(ie.body);
    case 'ifold':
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
        ie.expr.tag === 'ty-lam' ||
        ie.expr.tag === 'key-lam' ||
        ie.expr.tag === 'row-lam'
      );
    default:
      return false;
  }
}

export interface PolyScheme {
  readonly binders: readonly IPolyBinder[];
  readonly bodyTy: ITy;
}

export interface LocalEntry {
  readonly name: string | null;
  readonly scheme: PolyScheme;
  readonly recSelfSig?: { binders: IPolyBinder[]; bodyTy: ITy };
  readonly ctorOrigin?: { readonly modName: string; readonly exportName: string };
  readonly refKind?: 'var' | 'forward';
  symId?: number;
  bindLevel?: number;
  shadowedInFrame: boolean;
}

export type GlobalValRef =
  | {
      readonly kind: 'def';
      readonly defIdx: number;
      readonly scheme: PolyScheme;
      readonly ctorOrigin?: { readonly modName: string; readonly exportName: string };
    }
  | {
      readonly kind: 'val';
      readonly defIdx: number;
      readonly ty: ITy;
      readonly scheme?: PolyScheme;
      readonly ctorOrigin?: { readonly modName: string; readonly exportName: string };
      readonly builtinName?: string;
    }
  | { readonly kind: 'topref'; readonly defIdx: number; readonly elemTy: ITy; readonly mutable: boolean }
  | { readonly kind: 'internal-prim'; readonly primName: string };

export interface AdtMethodInfo {
  readonly name: string;
  readonly defIdx: number;
  readonly adtParamIds: readonly number[];
  readonly methodBinders: readonly IPolyBinder[];
  readonly paramTys: readonly ITy[];
  readonly retTy: ITy;
}

export interface AdtMeta {
  readonly adtId: number;
  readonly name: string;
  readonly paramIds: readonly number[];
  variances: Variance[];
  variants: VariantDecl[];
  variantFieldITys: IRecordField[][];
  variantElemITys: IRecordField[][];
  variantFieldMutable: boolean[][];
  readonly methods: Map<string, AdtMethodInfo>;
  isAdtDefIdx: number;
  variantCtorDefIdxs: number[];
  variantPredDefIdxs: number[];
}

export type TypeParamBinding =
  | { readonly kind: 'ty'; readonly id: number; readonly name: string }
  | { readonly kind: 'key'; readonly id: number; readonly name: string }
  | { readonly kind: 'row'; readonly id: number; readonly name: string };

export type TypeBinding =
  | { readonly kind: 'alias'; readonly binders: readonly IPolyBinder[]; readonly body: ITy }
  | { readonly kind: 'adt'; readonly adtId: number }
  | { readonly kind: 'refine'; readonly refineId: number };

export interface ModuleExports {
  readonly values: Map<string, GlobalValRef>;
  readonly types: Map<string, TypeBinding>;
  readonly adts: Map<string, number>;
  readonly modules: Map<string, ModuleExports>;
}

export interface ScopeEnv {
  readonly values: Map<string, GlobalValRef>;
  readonly types: Map<string, TypeBinding>;
  readonly typeParams: ReadonlyMap<string, TypeParamBinding>;
  readonly modules: Map<string, ModuleExports>;
}

export interface PendingDef {
  readonly slotKind: 'def';
  readonly name: string;
  binders: readonly IPolyBinder[];
  kind:
    | { readonly tag: 'fun'; readonly paramTys: readonly ITy[]; readonly paramBinders?: readonly ParamBinderHint[]; readonly retTy: ITy; body?: IExpr; bodyLoc?: Loc }
    | { readonly tag: 'exact-ir'; readonly ty: Ty; readonly body: Expr };
  scheme: PolyScheme;
  closedTy?: Ty;
  readonly loc: Loc;
}

export type GlobalSlot =
  | PendingDef
  | {
      readonly slotKind: 'val';
      readonly name: string;
      readonly binders: readonly IPolyBinder[];
      readonly ty: ITy;
      readonly val: IExpr;
      readonly scheme: PolyScheme;
      closedTy?: Ty;
      readonly loc: Loc;
    }
  | {
      readonly slotKind: 'exact-val';
      readonly name: string;
      readonly binders: readonly IPolyBinder[];
      closedTy: Ty;
      readonly init: Expr;
      readonly scheme: PolyScheme;
      readonly loc: Loc;
    }
  | {
      readonly slotKind: 'imported';
      readonly name: string;
      readonly binders: readonly IPolyBinder[];
      readonly closedTy: Ty;
      readonly scheme: PolyScheme;
    };

export interface SessionSlotSig {
  readonly name: string;
  readonly binders: readonly IPolyBinder[];
  readonly closedTy: Ty;
  readonly scheme: PolyScheme;
}

export interface SessionCachedModule {
  readonly key: string;
  readonly contentHash: string;
  readonly unit: CoreModuleUnit;
  readonly exports: ModuleExports;
  readonly adtMetas: readonly AdtMeta[];
  readonly baseRefines?: number;
  readonly refineMetas?: readonly RefineMeta[];
  readonly slotSigs: readonly SessionSlotSig[];
  readonly maxSkolemId: number;
  readonly depKeys: readonly string[];
  readonly hasCheckLog?: boolean;
  readonly depSpecs?: {
    readonly useSpec?: A.ImportType;
    readonly imports: readonly A.Import[];
    readonly loc: Loc;
  };
  readonly jsDepSpecs?: readonly A.ImportType[];
  jsCode?: string;
  jsFactory?: (rt: any, link?: any) => any;
  jsLinkMeta?: any;
  flatEntries?: readonly [number, number][];
  jsNoGas?: boolean;
  jsTierKey?: string;
  wasmRegistered: boolean;
}

export class StaticModuleSession {
  readonly modules: SessionCachedModule[] = [];
  private readonly byKey = new Map<string, number>();

  get(key: string): SessionCachedModule | undefined {
    const idx = this.byKey.get(key);
    return idx !== undefined ? this.modules[idx] : undefined;
  }

  indexOf(key: string): number | undefined {
    return this.byKey.get(key);
  }

  truncate(count: number): boolean {
    if (count >= this.modules.length) return false;
    for (let i = count; i < this.modules.length; i++) {
      this.byKey.delete(this.modules[i].key);
    }
    this.modules.length = count;
    return true;
  }

  reset(): void {
    this.modules.length = 0;
    this.byKey.clear();
  }

  push(mod: SessionCachedModule): number {
    const idx = this.modules.length;
    this.modules.push(mod);
    this.byKey.set(mod.key, idx);
    return idx;
  }
}

let defaultModuleSession = new StaticModuleSession();

export function getDefaultModuleSession(): StaticModuleSession {
  return defaultModuleSession;
}

export function resetDefaultModuleSession(): void {
  defaultModuleSession.reset();
}

export function fastContentHash(s: string): string {
  let h1 = 0x811c9dc5;
  let h2 = 0x01000193;
  for (let i = 0; i < s.length; i++) {
    const c = s.charCodeAt(i);
    h1 = Math.imul(h1 ^ c, 0x01000193) >>> 0;
    h2 = Math.imul(h2 ^ (c + i), 0x85ebca6b) >>> 0;
  }
  return `${s.length}:${h1.toString(16)}:${h2.toString(16)}`;
}

export class SessionTruncatedRetry extends Error {
  constructor() {
    super('SESSION_TRUNCATED_RETRY');
  }
}

export interface ValueOriginInfo {
  readonly defKey: string;
  readonly defUri?: string;
  readonly defLoc?: Loc;
  readonly importedAt?: Loc;
}

export interface ReplScopeState {
  readonly contextName?: string;
  readonly values: ReadonlyMap<string, any>;
  readonly types: ReadonlyMap<string, any>;
  readonly adts: ReadonlyMap<string, number>;
  readonly modules: ReadonlyMap<string, any>;
  readonly valOrigins: ReadonlyMap<string, ValueOriginInfo>;
  readonly modOrigins: ReadonlyMap<string, ValueOriginInfo>;
}

export interface ReplTurnOptions {
  readonly turnKey: string;
  readonly priorScope?: ReplScopeState;
  readonly replModules?: ReadonlyMap<string, any>;
}

export interface InferOptions {
  readonly uri?: string;
  readonly baseDir?: string;
  readonly projectDir?: string;
  readonly compiledDir?: string;
  readonly compiledReadOnlyDirs?: readonly string[];
  readonly moduleStore?: StaticModuleStore;
  readonly storeStats?: ModuleStoreStats;
  readonly rawSource?: string;
  readonly noPrelude?: boolean;
  readonly resources?: Readonly<Record<string, string>>;
  readonly csvResources?: Readonly<Record<string, string>>;
  readonly modules?: Readonly<Record<string, string>>;
  readonly moduleAliases?: Readonly<Record<string, { readonly canonicalUri: string; readonly baseDir: string }>>;
  readonly jsModules?: Readonly<Record<string, unknown>>;
  readonly jsSources?: Readonly<Record<string, string>>;
  readonly hermeticModules?: boolean;
  readonly parsedAstCache?: Map<string, A.Program>;
  readonly urlFileMode?: UrlFileMode;
  readonly checks?: string;
  readonly checkAll?: boolean;
  readonly checkMode?: boolean;
  readonly allowShadow?: boolean;
  readonly skipWellFormed?: boolean;
  readonly disallowPrelude?: boolean;
  readonly emitTopLevelOutputs?: boolean;
  readonly requireContextHeader?: boolean;
  readonly staticFlagEnabled?: boolean;
  readonly queryTailType?: boolean;
  readonly session?: StaticModuleSession | null;
  readonly replTurn?: ReplTurnOptions;
  readonly verifiedVcs?: ReadonlySet<string> | readonly string[];
  readonly vcSolver?: VcSolverFn;
  readonly onResolvedLocalPath?: (absPath: string) => void;
  readonly onResolvedRemoteUrl?: (url: string, contentHash: string) => void;
}

export type LegacyCompatIr = CoreModuleDAG & {
  readonly main: Expr;
  readonly mainTy: Ty;
};

export interface InferResultMeta {
  readonly dag: CoreModuleDAG;
  readonly unelidedDag?: CoreModuleDAG;
  readonly session: StaticModuleSession;
  readonly program: LegacyCompatIr;
  readonly hasCheckLog: boolean;
  readonly queriedTy?: Ty;
  readonly queriedTypeDef?: string;
  readonly allAdts?: readonly AdtDecl[];
  readonly allRefines?: readonly { readonly name: string; readonly isInlinePred?: boolean }[];
  readonly unionAliases?: readonly SurfaceUnionAlias[];
  readonly replNextScope?: ReplScopeState;
  readonly replTurnExports?: any;
  readonly replCacheEntry?: SessionCachedModule;
  readonly replDefinedFunctions?: readonly {
    readonly name: string;
    readonly typeText: string;
    readonly multilineTypeText: string;
  }[];
  readonly replDefinedBindingTypes?: ReadonlyMap<
    string,
    { readonly typeText: string; readonly multilineTypeText: string }
  >;
  readonly replDefinedTypes?: readonly {
    readonly name: string;
    readonly defText: string;
  }[];
  readonly recordedAsCasts?: readonly RecordedAsCast[];
}

export interface ZonkStacks {
  readonly ty: readonly number[];
  readonly key: readonly number[];
  readonly row: readonly number[];
  readonly keyAvoids: readonly (readonly ColKey[])[];
  readonly rowAvoids: readonly (readonly ColKey[])[];
  readonly valSyms?: readonly (number | undefined)[];
  readonly coreRefines?: readonly import('./ir').RefineDecl[];
}

export const EMPTY_ZONK_STACKS: ZonkStacks = {
  ty: [],
  key: [],
  row: [],
  keyAvoids: [],
  rowAvoids: [],
};

export function pushTyToStacks(paramId: number, s: ZonkStacks): ZonkStacks {
  return { ...s, ty: [paramId, ...s.ty] };
}

export function pushKeyToStacks(paramId: number, cAvoidOuter: readonly ColKey[], s: ZonkStacks): ZonkStacks {
  const shiftedNewAvoid = cAvoidOuter.map((k) => shiftKey(1, k));
  const shiftedExistingKeyAvoids = s.keyAvoids.map((av) => av.map((k) => shiftKey(1, k)));
  const shiftedExistingRowAvoids = s.rowAvoids.map((av) => av.map((k) => shiftKey(1, k)));
  return {
    ...s,
    key: [paramId, ...s.key],
    keyAvoids: [shiftedNewAvoid, ...shiftedExistingKeyAvoids],
    rowAvoids: shiftedExistingRowAvoids,
  };
}

export function pushRowToStacks(paramId: number, cAvoid: readonly ColKey[], s: ZonkStacks): ZonkStacks {
  return {
    ...s,
    row: [paramId, ...s.row],
    rowAvoids: [cAvoid, ...s.rowAvoids],
  };
}

export function pushBindersToZonkStacks(
  binders: readonly IPolyBinder[],
  baseStacks: ZonkStacks
): { cBinders: PolyBinder[]; innerStacks: ZonkStacks } {
  let cur = baseStacks;
  const cBinders: PolyBinder[] = [];
  for (const b of binders) {
    if (b.kind === 'ty') {
      cBinders.push({ tag: 'ty' });
      cur = pushTyToStacks(b.id, cur);
    } else if (b.kind === 'key') {
      const cAvoid = b.avoid.map((av) => zonkColKey(av, cur.key));
      cBinders.push({ tag: 'key', avoid: cAvoid });
      cur = pushKeyToStacks(b.id, cAvoid, cur);
    } else {
      const cAvoid = b.avoid.map((av) => zonkColKey(av, cur.key));
      cBinders.push({ tag: 'row', avoid: cAvoid });
      cur = pushRowToStacks(b.id, cAvoid, cur);
    }
  }
  return { cBinders, innerStacks: cur };
}

export function pickDefaultKeyName(id: number, avoid: readonly IColKey[]): string {
  let cand = `$__sp_k${id}`;
  let suffix = 0;
  while (
    avoid.some((av) => {
      const d = derefKey(av);
      return d.tag === 'klit' && d.name === cand;
    })
  ) {
    suffix++;
    cand = `$__sp_k${id}_${suffix}`;
  }
  return cand;
}

export interface DestructOp {
  readonly slotName: string | null;
  readonly slotScheme: PolyScheme;
  readonly slotTy: ITy;
  readonly buildVal: (curCtx: readonly LocalEntry[]) => IExpr;
  readonly loc: Loc;
}

export function shiftIExprBvars(st: InferContext, ie: IExpr, delta: number, cutoff: number): IExpr {
  if (delta === 0) return ie;
  const sh = (e: IExpr, cut: number): IExpr => {
    switch (e.tag) {
      case 'ibvar':
        return e.idx >= cut ? { ...e, idx: e.idx + delta } : e;
      case 'igvar':
      case 'ilit':
      case 'iconst':
        return e;
      case 'ilam':
        return { ...e, body: sh(e.body, cut + e.params.length) };
      case 'imeth':
        return { ...e, fnBody: sh(e.fnBody, cut + 1) };
      case 'itylam':
      case 'ikeylam':
      case 'irowlam':
        return { ...e, body: sh(e.body, cut) };
      case 'ityapp':
      case 'ikeyapp':
      case 'irowapp':
      case 'ifold':
      case 'iunfold':
      case 'iget_field':
      case 'iis_adt':
      case 'iis_variant':
      case 'iraise':
      case 'iascribe':
        return { ...e, expr: sh(e.expr, cut) };
      case 'ias_tag':
        return { ...e, scrut: sh(e.scrut, cut), elseBranch: sh(e.elseBranch, cut) };
      case 'ituple':
        return { ...e, elems: e.elems.map((x) => sh(x, cut)) };
      case 'ituple_get':
        return { ...e, tup: sh(e.tup, cut) };
      case 'irecord':
      case 'irow_lit':
        return { ...e, fields: e.fields.map((f) => ({ name: f.name, expr: sh(f.expr, cut) })) };
      case 'irec_extend':
        return {
          ...e,
          base: sh(e.base, cut),
          updates: e.updates.map((f) => ({ name: f.name, expr: sh(f.expr, cut) })),
        };
      case 'irow_get':
        return { ...e, row: sh(e.row, cut), col: sh(e.col, cut) };
      case 'irow_get_opt':
        return { ...e, row: sh(e.row, cut), col: sh(e.col, cut) };
      case 'itable_lit':
        return { ...e, rows: e.rows.map((r) => r.map((x) => sh(x, cut))) };
      case 'itable_row':
        return { ...e, tbl: sh(e.tbl, cut), args: e.args.map((a) => sh(a, cut)) };
      case 'itable_empty':
      case 'itable_len':
        return { ...e, tbl: sh(e.tbl, cut) };
      case 'itable_empty_from_row':
        return { ...e, row: sh(e.row, cut) };
      case 'itable_row_n':
        return { ...e, tbl: sh(e.tbl, cut), idx: sh(e.idx, cut) };
      case 'itable_add_row':
        return { ...e, tbl: sh(e.tbl, cut), row: sh(e.row, cut) };
      case 'itable_stack':
      case 'itable_hconcat':
        return { ...e, t1: sh(e.t1, cut), t2: sh(e.t2, cut) };
      case 'itable_replace_col':
        return { ...e, tbl: sh(e.tbl, cut), col: sh(e.col, cut), valsTbl: sh(e.valsTbl, cut) };
      case 'itable_drop':
        return { ...e, tbl: sh(e.tbl, cut), col: sh(e.col, cut) };
      case 'itable_rename':
        return {
          ...e,
          tbl: sh(e.tbl, cut),
          oldCol: sh(e.oldCol, cut),
          newCol: sh(e.newCol, cut),
        };
      case 'itable_select':
        return { ...e, tbl: sh(e.tbl, cut), cols: e.cols.map((c) => sh(c, cut)) };
      case 'itable_helper': {
        const op = e.op;
        switch (op.kind) {
          case 'row-col-names':
            return { ...e, op: { ...op, row: sh(op.row, cut) } };
          case 'tbl-col-names':
          case 'tbl-all-rows':
          case 'tbl-all-columns':
            return { ...e, op: { ...op, tbl: sh(op.tbl, cut) } };
          case 'tbl-extract-col':
            return { ...e, op: { ...op, tbl: sh(op.tbl, cut), col: sh(op.col, cut) } };
          case 'tbl-col-n':
            return { ...e, op: { ...op, tbl: sh(op.tbl, cut), colIdx: sh(op.colIdx, cut) } };
          case 'tbl-filter':
            return { ...e, op: { ...op, tbl: sh(op.tbl, cut), pred: sh(op.pred, cut) } };
          case 'tbl-filter-by':
            return { ...e, op: { ...op, tbl: sh(op.tbl, cut), col: sh(op.col, cut), pred: sh(op.pred, cut) } };
          case 'build-col-vals':
          case 'transform-col-vals':
            return { ...e, op: { ...op, tbl: sh(op.tbl, cut), col: sh(op.col, cut), fn: sh(op.fn, cut) } };
          case 'one-col-from-list':
            return { ...e, op: { ...op, col: sh(op.col, cut), lst: sh(op.lst, cut) } };
          case 'reducer-vals':
            return {
              ...e,
              op: {
                ...op,
                tbl: sh(op.tbl, cut),
                srcCol: sh(op.srcCol, cut),
                outCol: sh(op.outCol, cut),
                oneFn: sh(op.oneFn, cut),
                redFn: sh(op.redFn, cut),
              },
            };
          case 'tbl-reduce':
            return {
              ...e,
              op: {
                ...op,
                tbl: sh(op.tbl, cut),
                col: sh(op.col, cut),
                oneFn: sh(op.oneFn, cut),
                redFn: sh(op.redFn, cut),
              },
            };
          case 'tbl-merge-sort':
            return { ...e, op: { ...op, tbl: sh(op.tbl, cut), cmp: sh(op.cmp, cut) } };
          case 'dyn-select-cols':
            return { ...e, op: { ...op, tbl: sh(op.tbl, cut), cols: sh(op.cols, cut) } };
          case 'load-col-from-contents':
            return { ...e, op: { ...op, contents: sh(op.contents, cut), san: sh(op.san, cut) } };
        }
      }
      case 'iadt_ctor':
      case 'iprim':
      case 'ieq_step':
        return { ...e, args: e.args.map((a) => sh(a, cut)) };
      case 'ialloc_ref':
        return { ...e, init: sh(e.init, cut) };
      case 'ialloc_uninit':
        return e;
      case 'ideref':
        return { ...e, ref: sh(e.ref, cut) };
      case 'iset_ref':
        return { ...e, ref: sh(e.ref, cut), val: sh(e.val, cut) };
      case 'iraw_array_lit':
        return { ...e, elems: e.elems.map((x) => sh(x, cut)) };
      case 'iraw_array_of':
        return { ...e, init: sh(e.init, cut), count: sh(e.count, cut) };
      case 'iraw_array_get':
        return { ...e, arr: sh(e.arr, cut), idx: sh(e.idx, cut) };
      case 'iraw_array_set':
        return { ...e, arr: sh(e.arr, cut), idx: sh(e.idx, cut), val: sh(e.val, cut) };
      case 'iraw_array_len':
        return { ...e, arr: sh(e.arr, cut) };
      case 'icases':
        return {
          ...e,
          scrut: sh(e.scrut, cut),
          branches: e.branches.map((br) => ({
            varIdx: br.varIdx,
            body: sh(br.body, cut + st.adts[e.adtId].variants[br.varIdx].fields.length),
          })),
          elseBranch: e.elseBranch ? sh(e.elseBranch, cut) : undefined,
        };
      case 'iletrec': {
        const k = e.sigs.length;
        return {
          ...e,
          bodies: e.bodies.map((b, j) => sh(b, cut + k + e.sigs[j].params.length)),
          body: sh(e.body, cut + k),
        };
      }
      case 'iapp':
        return { ...e, fn: sh(e.fn, cut), args: e.args.map((a) => sh(a, cut)) };
      case 'iprim': {
        if (e.args.length === 2 && e.args[0].tag === 'iprim') {
          const frames: Extract<IExpr, { tag: 'iprim' }>[] = [];
          let cur: IExpr = e;
          while (cur.tag === 'iprim' && cur.args.length === 2) {
            frames.push(cur);
            cur = cur.args[0];
          }
          let acc = sh(cur, cut);
          for (let i = frames.length - 1; i >= 0; i--) {
            const f = frames[i];
            acc = { ...f, args: [acc, sh(f.args[1], cut)] };
          }
          return acc;
        }
        return { ...e, args: e.args.map((a) => sh(a, cut)) };
      }
      case 'ilet': {
        const frames: { node: Extract<IExpr, { tag: 'ilet' }>; val: IExpr }[] = [];
        let cur: IExpr = e;
        let curCut = cut;
        while (cur.tag === 'ilet') {
          frames.push({ node: cur, val: sh(cur.val, curCut) });
          cur = cur.body;
          curCut++;
        }
        let acc = sh(cur, curCut);
        for (let i = frames.length - 1; i >= 0; i--) {
          acc = { ...frames[i].node, val: frames[i].val, body: acc };
        }
        return acc;
      }
      case 'iif': {
        const frames: { node: Extract<IExpr, { tag: 'iif' }>; cond: IExpr; thenBranch: IExpr }[] = [];
        let cur: IExpr = e;
        while (cur.tag === 'iif') {
          frames.push({ node: cur, cond: sh(cur.cond, cut), thenBranch: sh(cur.thenBranch, cut) });
          cur = cur.elseBranch;
        }
        let acc = sh(cur, cut);
        for (let i = frames.length - 1; i >= 0; i--) {
          acc = { ...frames[i].node, cond: frames[i].cond, thenBranch: frames[i].thenBranch, elseBranch: acc };
        }
        return acc;
      }
      case 'iseq': {
        const frames: { node: Extract<IExpr, { tag: 'iseq' }>; first: IExpr }[] = [];
        let cur: IExpr = e;
        while (cur.tag === 'iseq') {
          frames.push({ node: cur, first: sh(cur.first, cut) });
          cur = cur.second;
        }
        let acc = sh(cur, cut);
        for (let i = frames.length - 1; i >= 0; i--) {
          acc = { ...frames[i].node, first: frames[i].first, second: acc };
        }
        return acc;
      }
      case 'itry_catch':
        return { ...e, body: sh(e.body, cut), handler: sh(e.handler, cut) };
      case 'irefine_cast':
        return { ...e, val: sh(e.val, cut), cond: sh(e.cond, cut + 1) };
      case 'ideferred_dot':
        return { ...e, expr: sh(e.expr, cut) };
      case 'ideferred_extend':
        return {
          ...e,
          base: sh(e.base, cut),
          updates: e.updates.map((u) => ({ ...u, expr: sh(u.expr, cut) })),
        };
      case 'ideferred_poly_dot':
        return {
          ...e,
          expr: sh(e.expr, cut),
          callArgs: e.callArgs ? e.callArgs.map((ca) => ({ ...ca, ir: sh(ca.ir, cut) })) : undefined,
          resolvedIr: e.resolvedIr ? sh(e.resolvedIr, cut) : undefined,
        };
    }
  };
  return sh(ie, cutoff);
}

export function mkStrLitAsStr(s: string, loc: Loc): IExpr {
  return {
    tag: 'iascribe',
    expr: { tag: 'ilit', lit: { tag: 'str', val: s }, ty: tySingStr(colKeyLit(s)), loc },
    targetTy: ityStr,
    loc,
  };
}

export function mkStrConcat(parts: readonly IExpr[], loc: Loc): IExpr {
  if (parts.length === 0) return mkStrLitAsStr('', loc);
  let acc = parts[0];
  for (let i = 1; i < parts.length; i++) {
    acc = {
      tag: 'iprim',
      prim: 'str-append',
      paramTys: [tyStr, tyStr],
      retTy: tyStr,
      args: [acc, parts[i]],
      loc,
    };
  }
  return acc;
}

export function isNonMethFieldTy(t: Ty): boolean {
  switch (t.tag) {
    case 'top':
    case 'tvar':
    case 'arrow':
    case 'meth':
    case 'forall':
    case 'forall-key':
    case 'forall-row':
      return false;
    case 'refine':
      return isNonMethFieldTy(t.unfolded);
    case 'union':
      return isNonMethFieldTy(t.left) && isNonMethFieldTy(t.right);
    default:
      return true;
  }
}

export function mkRaiseFieldNotFoundIExpr(field: string, loc?: Loc): IExpr {
  const l = loc ?? dummyLoc;
  return {
    tag: 'iprim',
    prim: 'raise-field-not-found',
    paramTys: [tyStr],
    retTy: tyBot,
    args: [mkStrLitAsStr(field, l)],
    loc: l,
  };
}
