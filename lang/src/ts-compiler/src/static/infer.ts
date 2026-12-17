import * as A from '../ast';
import * as CS from '../compile-structs';
import { jsnums, throwingErrbacks } from '../interop/js-numbers';
import * as RED from '../render-error-display';
import { Loc, dummyLoc } from '../srcloc';
import { checkWellFormed } from '../well-formed';
import {
  BUILTIN_TYPE_NAMES,
  BuiltinEntry,
  elaborateBuiltinValue,
  getBuiltinValueNames,
  lookupBuiltin,
} from './builtins';
import { StaticCompileError, StaticTypeError } from './errors';
import { FfiImportOrigin, FfiTypeDesc, isFfiTypeDesc } from './ffi';
import {
  AdtDecl,
  CasesBranchExpr,
  ColKey,
  CoreModuleDAG,
  CoreModuleUnit,
  CoreProgram,
  DefEntry,
  Expr,
  FixSig,
  GroundTag,
  JsFfiDepBinding,
  JsFfiExportSlot,
  Lit,
  NumVal,
  PolyArg,
  PolyBinder,
  PrimName,
  RecordFieldExpr,
  RecordFieldTy,
  RowTail,
  Schema,
  SchemaEntry,
  TopDecl,
  Ty,
  Variance,
  VariantDecl,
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
  ASingStr,
  SSection,
  isAKeyField,
  isARecordRow,
  isASingStr,
  isSSection,
  staticSurfaceParse,
} from './parse';
import { loadJsModuleDescriptor, originToImportType, parseLegacyOrigin } from './js-ffi-loader';
import {
  fetchCsvSourceSync,
  loadCsvResourceFromText,
  ParsedCsvCell,
  resolveCsvFileTarget,
  ResourceCsvOptions,
  UrlFileMode,
} from './resource-loader';
import {
  checkStaticModeGate,
  ModuleResolverOptions,
  resolveModuleImport,
} from './module-loader';
import {
  computeModuleBuildKey,
  computeModuleSourceKey,
  createDiskModuleStore,
  deserializeImportType,
  ensureModuleSymbolsAndHash,
  ModuleStoreStats,
  saveLeafToStore,
  saveModuleHeaderToStore,
  saveModuleToStore,
  SerializedDepStep,
  serializeImportType,
  sha256Hex,
  StaticModuleStore,
  tryLoadLeafFromStore,
  tryLoadModuleFromStore,
  tryLoadModuleHeaderFromStore,
} from './module-store';
import { getStaticTroveSource, isStaticTroveModule } from './stdlib';
import {
  buildColValsTableFn,
  buildDynamicSelectColumnsFn,
  buildOneColTableFromListFn,
  buildReducerValsTableFn,
  buildRowColNamesFn,
  buildSanitizedColFromContentsFn,
  buildTableAllColumnsFn,
  buildTableAllRowsFn,
  buildTableColNFn,
  buildTableColNamesFn,
  buildTableExtractColFn,
  buildTableFilterByFn,
  buildTableFilterFn,
  buildTableMergeSortFn,
  buildTableReduceFn,
  buildTransformColValsFn,
} from './table-lower';
import {
  colKeyEq,
  computeAdtVariances,
  computeUnionLeafKey,
  formatSurfaceTy,
  formatTy,
  isSubtype,
  keyApart,
  keyApartFromSchema,
  lookupRecordField,
  lookupSchemaEntry,
  noSurfaceMeth,
  shiftAll,
  shiftKey,
  shiftTy,
  substKey0,
  substRow0,
  substTy0,
  substTyList,
  SurfaceUnionAlias,
  tyEq,
  unfoldMu,
  validSelfCheck,
  wrapForall,
  wrapPolyBinders,
} from './types';
import { floatToBits } from './wire';

export {
  computeAdtVariances,
  formatSurfaceTy,
  formatTy,
  isSubtype,
  shiftTy,
  substTy0,
  substTyList,
  tyEq,
  unfoldMu,
  wrapForall,
};

export function parseStaticSurface(src: string, uri: string = 'interactions'): A.Program {
  return staticSurfaceParse(src, uri);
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

interface DeferredExtendInfo {
  readonly updates: readonly { readonly name: string; readonly ty: ITy; readonly fieldLoc: Loc; readonly valLoc: Loc }[];
  readonly resTy: ITy;
  readonly loc: Loc;
}

interface UVarNode {
  readonly tag: 'uvar';
  readonly id: number;
  level: number;
  link?: ITy;
  upperBounds: ITy[];
  generalizedParamId?: number;
  deferredDotFields?: Map<string, { ty: ITy; loc: Loc }>;
  deferredExtends?: DeferredExtendInfo[];
}

interface KUVarNode {
  readonly tag: 'kuvar';
  readonly id: number;
  level: number;
  link?: IColKey;
  generalizedParamId?: number;
  avoid: IColKey[];
}

interface RUVarNode {
  readonly tag: 'ruvar';
  readonly id: number;
  level: number;
  linkSchema?: ISchema;
  generalizedParamId?: number;
  avoid: IColKey[];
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

type IPolyArg =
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
  | { readonly tag: 'arrow'; readonly params: readonly ITy[]; readonly ret: ITy; readonly isPolyMeth?: boolean }
  | { readonly tag: 'meth'; readonly selfTy: ITy; readonly params: readonly ITy[]; readonly ret: ITy; readonly isPolyMeth?: boolean }
  | { readonly tag: 'forall_skolem'; readonly paramId: number; readonly surfaceIdx?: number; readonly body: ITy }
  | { readonly tag: 'forall_db'; readonly body: ITy }
  | { readonly tag: 'forall_key_skolem'; readonly paramId: number; readonly surfaceIdx?: number; readonly avoid: readonly IColKey[]; readonly body: ITy }
  | { readonly tag: 'forall_key_db'; readonly avoid: readonly IColKey[]; readonly body: ITy }
  | { readonly tag: 'forall_row_skolem'; readonly paramId: number; readonly surfaceIdx?: number; readonly avoid: readonly IColKey[]; readonly body: ITy }
  | { readonly tag: 'forall_row_db'; readonly avoid: readonly IColKey[]; readonly body: ITy }
  | { readonly tag: 'mu_db'; readonly body: ITy }
  | IMuObjNode
  | { readonly tag: 'tuple'; readonly elems: readonly ITy[] }
  | { readonly tag: 'record'; readonly fields: readonly IRecordField[] }
  | { readonly tag: 'open_rec'; readonly schema: ISchema }
  | { readonly tag: 'table'; readonly schema: ISchema }
  | { readonly tag: 'row'; readonly schema: ISchema }
  | { readonly tag: 'ref'; readonly ty: ITy }
  | { readonly tag: 'raw_array'; readonly ty: ITy }
  | { readonly tag: 'data'; readonly adtId: number; readonly args: readonly IDataArg[] }
  | { readonly tag: 'union'; readonly left: ITy; readonly right: ITy }
  | UVarNode;

const ityNum: ITy = { tag: 'num' };
const ityStr: ITy = { tag: 'str' };
const itySingStr = (key: IColKey): ITy => ({ tag: 'sing_str', key });
const iklit = (name: string): IColKey => ({ tag: 'klit', name });
const ityBool: ITy = { tag: 'bool' };
const ityNothing: ITy = { tag: 'nothing' };
const ityTop: ITy = { tag: 'top' };
const ityBot: ITy = { tag: 'bot' };
const ityArrow = (params: readonly ITy[], ret: ITy, isPolyMeth?: boolean): ITy =>
  isPolyMeth ? { tag: 'arrow', params, ret, isPolyMeth: true } : { tag: 'arrow', params, ret };
const ityMeth = (selfTy: ITy, params: readonly ITy[], ret: ITy, isPolyMeth?: boolean): ITy =>
  isPolyMeth ? { tag: 'meth', selfTy, params, ret, isPolyMeth: true } : { tag: 'meth', selfTy, params, ret };

let nextClonedMuParamId = -1000000;
export function freshClonedMuParamId(): number {
  nextClonedMuParamId -= 1;
  return nextClonedMuParamId;
}
const ityTuple = (elems: readonly ITy[]): ITy => ({ tag: 'tuple', elems });
const ityRecord = (fields: readonly IRecordField[]): ITy => ({ tag: 'record', fields });
const ityOpenRec = (schema: ISchema): ITy => ({ tag: 'open_rec', schema });
const ityTable = (schema: ISchema): ITy => ({ tag: 'table', schema });
const ityRow = (schema: ISchema): ITy => ({ tag: 'row', schema });
const ityRef = (ty: ITy): ITy => ({ tag: 'ref', ty });
const ityRawArray = (ty: ITy): ITy => ({ tag: 'raw_array', ty });
const ityData = (adtId: number, args: readonly IDataArg[]): ITy => ({ tag: 'data', adtId, args });
const ityUnion = (left: ITy, right: ITy): ITy => ({ tag: 'union', left, right });

function colKeyToIColKey(k: ColKey): IColKey {
  if (k.tag === 'lit') return iklit(k.name);
  return { tag: 'kdb', idx: k.idx };
}

function schemaToISchema(s: Schema): ISchema {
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

function tyToITy(t: Ty): ITy {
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
    case 'meth': return ityMeth(tyToITy(t.selfTy), t.params.map(tyToITy), tyToITy(t.ret));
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

function iColKeySame(a0: IColKey, b0: IColKey): boolean {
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

function wrapPolyBindersITy(binders: readonly IPolyBinder[], body: ITy): ITy {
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

function wrapForallSkolems(paramIds: readonly number[], body: ITy): ITy {
  return wrapPolyBindersITy(
    paramIds.map((id) => ({ kind: 'ty' as const, id })),
    body
  );
}

interface SkolemSubstMaps {
  readonly ty: ReadonlyMap<number, ITy>;
  readonly key: ReadonlyMap<number, IColKey>;
  readonly row: ReadonlyMap<number, ISchema>;
}

function substSkolemsColKey(maps: SkolemSubstMaps, k0: IColKey): IColKey {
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

function substSkolemsSchema(maps: SkolemSubstMaps, s0: ISchema, seenMu?: Map<number, IMuObjNode>): ISchema {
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

function substSkolemsAll(maps: SkolemSubstMaps, t: ITy, seenMu?: Map<number, IMuObjNode>): ITy {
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
        substSkolemsAll(maps, d.ret, seenMu),
        d.isPolyMeth
      );
    case 'meth':
      return ityMeth(
        substSkolemsAll(maps, d.selfTy, seenMu),
        d.params.map((p) => substSkolemsAll(maps, p, seenMu)),
        substSkolemsAll(maps, d.ret, seenMu),
        d.isPolyMeth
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
    case 'record':
      return ityRecord(d.fields.map((f) => ({ name: f.name, ty: substSkolemsAll(maps, f.ty, seenMu) })));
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
    case 'union':
      return ityUnion(substSkolemsAll(maps, d.left, seenMu), substSkolemsAll(maps, d.right, seenMu));
  }
}

function substSkolemsITy(mapping: ReadonlyMap<number, ITy>, t: ITy, seenMu?: Map<number, IMuObjNode>): ITy {
  return substSkolemsAll({ ty: mapping, key: new Map(), row: new Map() }, t, seenMu);
}

function shiftIKeyDb(amount: number, k0: IColKey, cutoff: number): IColKey {
  if (amount === 0) return k0;
  const k = derefKey(k0);
  if (k.tag === 'kdb' && k.idx >= cutoff) {
    return { tag: 'kdb', idx: k.idx + amount };
  }
  return k;
}

function shiftISchemaDb(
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

function shiftITyAllDb(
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
        shiftITyAllDb(dt, dk, dr, d.ret, ct, ck, cr, seenMu),
        d.isPolyMeth
      );
    case 'meth':
      return ityMeth(
        shiftITyAllDb(dt, dk, dr, d.selfTy, ct, ck, cr, seenMu),
        d.params.map((p) => shiftITyAllDb(dt, dk, dr, p, ct, ck, cr, seenMu)),
        shiftITyAllDb(dt, dk, dr, d.ret, ct, ck, cr, seenMu),
        d.isPolyMeth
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
    case 'union':
      return ityUnion(
        shiftITyAllDb(dt, dk, dr, d.left, ct, ck, cr, seenMu),
        shiftITyAllDb(dt, dk, dr, d.right, ct, ck, cr, seenMu)
      );
  }
}

function shiftITyDb(amount: number, t: ITy, cutoff: number): ITy {
  return shiftITyAllDb(amount, 0, 0, t, cutoff, 0, 0);
}

function substISchemaDb0(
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

function substITyDb0(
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
        substITyDb0(replacement, d.ret, depth, dk, dr, seenMu),
        d.isPolyMeth
      );
    case 'meth':
      return ityMeth(
        substITyDb0(replacement, d.selfTy, depth, dk, dr, seenMu),
        d.params.map((p) => substITyDb0(replacement, p, depth, dk, dr, seenMu)),
        substITyDb0(replacement, d.ret, depth, dk, dr, seenMu),
        d.isPolyMeth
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
    case 'union':
      return ityUnion(
        substITyDb0(replacement, d.left, depth, dk, dr, seenMu),
        substITyDb0(replacement, d.right, depth, dk, dr, seenMu)
      );
  }
}

function substIKeyColDb0(repl: IColKey, k0: IColKey, dk: number): IColKey {
  const k = derefKey(k0);
  if (k.tag === 'kdb') {
    if (k.idx === dk) return shiftIKeyDb(dk, repl, 0);
    if (k.idx > dk) return { tag: 'kdb', idx: k.idx - 1 };
  }
  return k;
}

function substIKeyDb0(repl: IColKey, body: ITy, dk: number = 0, seenMu?: Map<number, IMuObjNode>): ITy {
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
      return ityArrow(d.params.map((p) => substIKeyDb0(repl, p, dk, seenMu)), substIKeyDb0(repl, d.ret, dk, seenMu), d.isPolyMeth);
    case 'meth':
      return ityMeth(
        substIKeyDb0(repl, d.selfTy, dk, seenMu),
        d.params.map((p) => substIKeyDb0(repl, p, dk, seenMu)),
        substIKeyDb0(repl, d.ret, dk, seenMu),
        d.isPolyMeth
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
    case 'ref':
      return ityRef(substIKeyDb0(repl, d.ty, dk, seenMu));
    case 'raw_array':
      return ityRawArray(substIKeyDb0(repl, d.ty, dk, seenMu));
    case 'union':
      return ityUnion(substIKeyDb0(repl, d.left, dk, seenMu), substIKeyDb0(repl, d.right, dk, seenMu));
  }
}

function substIRowDb0(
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
        substIRowDb0(repl, d.ret, dt, dk, dr, seenMu),
        d.isPolyMeth
      );
    case 'meth':
      return ityMeth(
        substIRowDb0(repl, d.selfTy, dt, dk, dr, seenMu),
        d.params.map((p) => substIRowDb0(repl, p, dt, dk, dr, seenMu)),
        substIRowDb0(repl, d.ret, dt, dk, dr, seenMu),
        d.isPolyMeth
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
    case 'ref':
      return ityRef(substIRowDb0(repl, d.ty, dt, dk, dr, seenMu));
    case 'raw_array':
      return ityRawArray(substIRowDb0(repl, d.ty, dt, dk, dr, seenMu));
    case 'union':
      return ityUnion(substIRowDb0(repl, d.left, dt, dk, dr, seenMu), substIRowDb0(repl, d.right, dt, dk, dr, seenMu));
  }
}

function hasActiveKeyUVar(k0: IColKey): boolean {
  const k = derefKey(k0);
  return k.tag === 'kuvar' && k.generalizedParamId === undefined;
}

function hasActiveSchemaUVar(s0: ISchema, seenMu?: Set<number>): boolean {
  const s = normalizeISchema(s0);
  for (const e of s.entries) {
    if (hasActiveKeyUVar(e.key) || hasActiveUVar(e.ty, seenMu)) return true;
  }
  if (s.tail.tag === 'slush') return hasActiveUVar(s.tail.ty, seenMu);
  if (s.tail.tag === 'ruvar') return s.tail.generalizedParamId === undefined;
  return false;
}

function hasActiveUVar(t: ITy, seenMu?: Set<number>): boolean {
  const d = deref(t);
  switch (d.tag) {
    case 'uvar':
      return d.generalizedParamId === undefined;
    case 'sing_str':
      return hasActiveKeyUVar(d.key);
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
    case 'union':
      return hasActiveUVar(d.left, seenMu) || hasActiveUVar(d.right, seenMu);
    default:
      return false;
  }
}

function adjustKeyLevel(k0: IColKey, maxLevel: number): void {
  const k = derefKey(k0);
  if (k.tag === 'kuvar' && k.generalizedParamId === undefined && k.level > maxLevel) {
    k.level = maxLevel;
  }
}

function occursInAndAdjustSchemaLevel(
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

function occursInAndAdjustLevel(uvarId: number, maxLevel: number, t: ITy, seenMu?: Set<number>): boolean {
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
      let hit = occursInAndAdjustLevel(uvarId, maxLevel, d.selfTy, seenMu);
      for (const p of d.params) {
        if (occursInAndAdjustLevel(uvarId, maxLevel, p, seenMu)) hit = true;
      }
      if (occursInAndAdjustLevel(uvarId, maxLevel, d.ret, seenMu)) hit = true;
      return hit;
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
    case 'union': {
      const l = occursInAndAdjustLevel(uvarId, maxLevel, d.left, seenMu);
      const r = occursInAndAdjustLevel(uvarId, maxLevel, d.right, seenMu);
      return l || r;
    }
    default:
      return false;
  }
}

interface ActiveVarBuckets {
  readonly ty: UVarNode[];
  readonly key: KUVarNode[];
  readonly row: RUVarNode[];
  readonly seenTy: Set<number>;
  readonly seenKey: Set<number>;
  readonly seenRow: Set<number>;
}

function collectActiveKeyUVar(k0: IColKey, buckets: ActiveVarBuckets): void {
  const k = derefKey(k0);
  if (k.tag === 'kuvar' && k.generalizedParamId === undefined && !buckets.seenKey.has(k.id)) {
    buckets.seenKey.add(k.id);
    buckets.key.push(k);
    for (const av of k.avoid) collectActiveKeyUVar(av, buckets);
  }
}

function collectActiveSchemaVars(s0: ISchema, buckets: ActiveVarBuckets, seenMu?: Set<number>): void {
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

function collectActiveVarsAll(t: ITy, buckets: ActiveVarBuckets, seenMu?: Set<number>): void {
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
      for (const p of d.params) collectActiveVarsAll(p, buckets, seenMu);
      collectActiveVarsAll(d.ret, buckets, seenMu);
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
    case 'union':
      collectActiveVarsAll(d.left, buckets, seenMu);
      collectActiveVarsAll(d.right, buckets, seenMu);
      return;
    default:
      return;
  }
}

function collectActiveUVars(t: ITy, out: UVarNode[], seenIds: Set<number>, seenMu?: Set<number>): void {
  collectActiveVarsAll(
    t,
    { ty: out, key: [], row: [], seenTy: seenIds, seenKey: new Set(), seenRow: new Set() },
    seenMu
  );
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
    case 'open_rec':
    case 'table':
    case 'row': {
      const s = normalizeISchema(d.schema);
      for (const e of s.entries) collectUVarVariance(e.ty, pol, cov, contra, seenMu);
      if (s.tail.tag === 'slush') collectUVarVariance(s.tail.ty, pol, cov, contra, seenMu);
      return;
    }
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
  readonly name?: string;
  readonly binders: readonly IPolyBinder[];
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

type ITableHelperOp =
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

type IExpr =
  | { readonly tag: 'ibvar'; readonly idx: number; readonly ty: ITy; readonly recSelfSig?: { binders: IPolyBinder[]; bodyTy: ITy }; readonly loc?: Loc }
  | { readonly tag: 'igvar'; readonly idx: number; readonly ty: ITy; readonly capturedArity: number; readonly loc?: Loc }
  | { readonly tag: 'ilit'; readonly lit: Lit; readonly ty: Ty; readonly loc?: Loc }
  | { readonly tag: 'ilam'; readonly params: readonly ITy[]; readonly body: IExpr; readonly retTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'imeth'; readonly selfTy: ITy; readonly params: readonly ITy[]; readonly body: IExpr; readonly retTy: ITy; readonly loc?: Loc }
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
  | { readonly tag: 'ialloc_uninit'; readonly elemTy: ITy; readonly loc?: Loc }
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
  | { readonly tag: 'iapp'; readonly fn: IExpr; readonly fnParamTys: readonly ITy[]; readonly fnRetTy: ITy; readonly args: readonly IExpr[]; readonly loc?: Loc }
  | { readonly tag: 'iprim'; readonly prim: PrimName; readonly paramTys: readonly Ty[]; readonly retTy: Ty; readonly args: readonly IExpr[]; readonly loc?: Loc }
  | { readonly tag: 'ilet'; readonly ty: ITy; readonly val: IExpr; readonly body: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iif'; readonly cond: IExpr; readonly thenBranch: IExpr; readonly elseBranch: IExpr; readonly joinTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'iseq'; readonly first: IExpr; readonly second: IExpr; readonly loc?: Loc }
  | { readonly tag: 'itry_catch'; readonly body: IExpr; readonly handler: IExpr; readonly resTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'iraise'; readonly expr: IExpr; readonly loc?: Loc }
  | { readonly tag: 'iascribe'; readonly expr: IExpr; readonly targetTy: ITy; readonly loc?: Loc }
  | { readonly tag: 'ioverload'; readonly op: OverloadOp; readonly operandTy: ITy; readonly left: IExpr; readonly right: IExpr; readonly loc: Loc }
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

function isPolySafeIExpr(ie: IExpr): boolean {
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

interface LocalEntry {
  readonly name: string | null;
  readonly scheme: PolyScheme;
  readonly recSelfSig?: { binders: IPolyBinder[]; bodyTy: ITy };
  readonly ctorOrigin?: { readonly modName: string; readonly exportName: string };
  readonly refKind?: 'var' | 'forward' | 'letrec-uninit';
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
    }
  | { readonly kind: 'topref'; readonly defIdx: number; readonly elemTy: ITy; readonly mutable: boolean };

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

type TypeParamBinding =
  | { readonly kind: 'ty'; readonly id: number; readonly name: string }
  | { readonly kind: 'key'; readonly id: number; readonly name: string }
  | { readonly kind: 'row'; readonly id: number; readonly name: string };

export type TypeBinding =
  | { readonly kind: 'alias'; readonly binders: readonly IPolyBinder[]; readonly body: ITy }
  | { readonly kind: 'adt'; readonly adtId: number };

export interface ModuleExports {
  readonly values: Map<string, GlobalValRef>;
  readonly types: Map<string, TypeBinding>;
  readonly adts: Map<string, number>;
  readonly modules: Map<string, ModuleExports>;
}

interface ScopeEnv {
  readonly values: Map<string, GlobalValRef>;
  readonly types: Map<string, TypeBinding>;
  readonly typeParams: ReadonlyMap<string, TypeParamBinding>;
  readonly modules: Map<string, ModuleExports>;
}

interface PendingDef {
  readonly slotKind: 'def';
  readonly name: string;
  binders: readonly IPolyBinder[];
  kind:
    | { readonly tag: 'fun'; readonly paramTys: readonly ITy[]; readonly retTy: ITy; body?: IExpr; bodyLoc?: Loc }
    | { readonly tag: 'exact-ir'; readonly ty: Ty; readonly body: Expr };
  scheme: PolyScheme;
  closedTy?: Ty;
  readonly loc: Loc;
}

type GlobalSlot =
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
      readonly slotKind: 'adt-hook';
      readonly name: string;
      readonly adtId: number;
      readonly hookName: '_output' | '_equals';
      readonly methodDefIdx: number;
      readonly binders: readonly IPolyBinder[];
      readonly scheme: PolyScheme;
      closedTy?: Ty;
      readonly loc: Loc;
    }
  | {
      readonly slotKind: 'eq-ctors-hook';
      readonly name: string;
      readonly ctorIdxs: readonly [number, number, number];
      readonly binders: readonly IPolyBinder[];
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
  readonly slotSigs: readonly SessionSlotSig[];
  readonly maxSkolemId: number;
  readonly depKeys: readonly string[];
  readonly checkLogDefIdx?: number;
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

function fastContentHash(s: string): string {
  let h1 = 0x811c9dc5;
  let h2 = 0x01000193;
  for (let i = 0; i < s.length; i++) {
    const c = s.charCodeAt(i);
    h1 = Math.imul(h1 ^ c, 0x01000193) >>> 0;
    h2 = Math.imul(h2 ^ (c + i), 0x85ebca6b) >>> 0;
  }
  return `${s.length}:${h1.toString(16)}:${h2.toString(16)}`;
}

class SessionTruncatedRetry extends Error {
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
  readonly onResolvedLocalPath?: (absPath: string) => void;
  readonly onResolvedRemoteUrl?: (url: string, contentHash: string) => void;
}

export type LegacyCompatIr = CoreModuleDAG & {
  readonly main: Expr;
  readonly mainTy: Ty;
};

export interface InferResultMeta {
  readonly dag: CoreModuleDAG;
  readonly session: StaticModuleSession;
  readonly program: LegacyCompatIr;
  readonly hasCheckLog: boolean;
  readonly queriedTy?: Ty;
  readonly queriedTypeDef?: string;
  readonly allAdts?: readonly AdtDecl[];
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

function collectFreeTargetRefsInAnn(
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

function isUnderscoreExpr(e0: A.Expr): boolean {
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

function curryUnderscoreExpr(expr: A.Expr): A.SLam | undefined {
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

const COL_KEY_METHOD_FIRST_ARG = new Set<string>([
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

function scanAnnForParamKinds(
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

function scanBindForParamKinds(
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

function scanExprForKeyParamUsages(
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

function inferTypeParamKinds(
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

function inferTypeParamKindsForScc(funs: readonly A.SFun[]): ('ty' | 'key' | 'row')[][] {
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

type FunOrDataScc = {
  readonly funs: A.SFun[];
  readonly includeData: boolean;
};

function collectFreeTargetRefsInDataMethods(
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

function collectMethodNamesInDatas(datas: readonly A.SData[]): Set<string> {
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

function exprMayInvokeMethodFromSet(root: A.Expr, methodNames: ReadonlySet<string>): boolean {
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

function stratifyFunAndDataSCCs(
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

export function inferProgram(program: A.Program, opts?: InferOptions): LegacyCompatIr {
  return inferProgramWithMeta(program, opts).program;
}

function bodyReturnLoc(e0: A.Expr): Loc {
  const e = unwrapParens(e0);
  if (A.isSBlock(e) && e.stmts.length > 0) {
    return bodyReturnLoc(e.stmts[e.stmts.length - 1]);
  }
  return e.l;
}

function levenshteinDistance(a: string, b: string): number {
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

function suggestClosestIdentifier(target: string, candidates: Iterable<string>): string | undefined {
  if (target.length < 3) return undefined;
  const maxDist = target.length === 3 ? 1 : 2;
  let best: string | undefined = undefined;
  let bestDist = maxDist + 1;
  let bestLenDiff = 999;
  const seen = new Set<string>();
  for (const cand of candidates) {
    if (!cand || cand === target || seen.has(cand)) continue;
    if (cand.startsWith('$') || cand.startsWith('__pyret_')) continue;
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

const TABLE_RECEIVER_METHODS = new Set<string>([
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

function exprIndexesIdAsRow(e: A.Expr, rName: string): boolean {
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

function exprHasLiteralRowLookupAndNoDynamic(root: A.Expr, rName: string): boolean {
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

function isRowIndexingLam(argAst: A.Expr): boolean {
  const u = unwrapParens(argAst);
  if (!A.isSLam(u) || u.args.length !== 1) return false;
  const b = u.args[0];
  if (!A.isSBind(b) || !A.isABlank(b.ann) || A.isSUnderscore(b.id)) return false;
  return exprIndexesIdAsRow(u.body, b.id.toname());
}

function exprUsesAsTableOnId(e: A.Expr, targetName: string): boolean {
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

function exprAccessesSelfFieldOutside(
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

function formatLocForShadow(l: Loc): string {
  return typeof (l as any).format === 'function' ? (l as any).format(true) : String(l);
}

function throwShadowDiagnostic(nm: string, prev: ValueOriginInfo, curLoc: Loc): never {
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

function enforceProgramWellFormed(prog: A.Program, allowShadow: boolean = false): void {
  const wfRes = checkWellFormed(prog, true, allowShadow);
  if (CS.isErr(wfRes)) {
    const first = wfRes.problems[0];
    const loc = extractWfErrorLoc(first, prog.l);
    const msg = RED.displayToString(first.renderReason(), String, []).trim();
    throw new StaticCompileError('well-formed', msg || 'Well-formedness error', loc);
  }
}

const DEFAULT_PRELUDE_SHADOW_NAMES: ReadonlySet<string> = (() => {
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

function checkUserLexicalShadowing(
  prog: A.Program,
  initialValOrigins?: ReadonlyMap<string, ValueOriginInfo>
): Map<string, ValueOriginInfo> {
  function bindName(env: Map<string, ValueOriginInfo>, nm: string, shadows: boolean, loc: Loc): void {
    if (!nm || nm === '_' || nm.startsWith('$') || nm.startsWith('__pyret_')) return;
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

export function inferProgramWithMeta(program: A.Program, opts?: InferOptions): InferResultMeta {
  const session = opts?.session === null ? new StaticModuleSession() : (opts?.session ?? defaultModuleSession);
  for (;;) {
    try {
      return inferProgramWithSessionAttempt(program, opts, session);
    } catch (e) {
      if (e instanceof SessionTruncatedRetry) {
        continue;
      }
      throw e;
    }
  }
}

function inferProgramWithSessionAttempt(
  program: A.Program,
  opts: InferOptions | undefined,
  session: StaticModuleSession
): InferResultMeta {
  checkStaticModeGate(program, opts?.staticFlagEnabled !== false, opts?.requireContextHeader === true);
  if (!opts?.skipWellFormed) {
    enforceProgramWellFormed(program, opts?.allowShadow === true);
  }
  if (opts?.disallowPrelude) {
    if (program._use !== undefined) {
      throw new StaticCompileError(
        'well-formed',
        "'use' header is only allowed in the top definitions area",
        program._use.l
      );
    }
    if (program.imports.length > 0) {
      throw new StaticCompileError(
        'well-formed',
        "'import' and 'include' are only allowed in the top definitions area",
        program.imports[0].l
      );
    }
    if (!A.isSProvideNone(program._provide) || (program.provides && program.provides.length > 0)) {
      const pLoc = program.provides && program.provides.length > 0 ? program.provides[0].l : program._provide.l;
      throw new StaticCompileError(
        'well-formed',
        "'provide' is only allowed in the top definitions area",
        pLoc
      );
    }
    if (!A.isSProvideTypesNone(program.providedTypes)) {
      throw new StaticCompileError(
        'well-formed',
        "'provide-types' is only allowed in the top definitions area",
        program.providedTypes.l
      );
    }
  }
  let contextName: string | undefined = opts?.replTurn?.priorScope?.contextName;
  let customContextImport: A.ImportType | undefined = undefined;
  let isEssentials2020 = false;
  if (program._use !== undefined) {
    const u = program._use;
    const kind = u.n.toname();
    if ((kind === 'context' || kind === 'language') && A.isSConstImport(u.mod)) {
      const modName = u.mod.mod;
      if (kind === 'language' && modName === 'static-pyret') {
        contextName = 'static-pyret';
      } else if (
        kind === 'context' &&
        (modName === 'static-pyret' ||
          modName === 'essentials2020' ||
          modName === 'essentials2021' ||
          modName === 'starter2024' ||
          modName === 'global' ||
          modName === 'empty-context')
      ) {
        isEssentials2020 = modName === 'essentials2020';
        contextName = modName === 'essentials2020' || modName === 'essentials2021' ? 'starter2024' : modName;
      } else if (kind === 'context' && modName === 'empty-context') {
        contextName = 'empty-context';
      } else if (kind === 'context' && isStaticTroveModule(modName)) {
        contextName = modName;
        customContextImport = u.mod;
      } else {
        throw new StaticTypeError(`Unsupported use ${kind} '${modName}' in Static Pyret`, u.l);
      }
    } else if (kind === 'context' && A.isSSpecialImport(u.mod)) {
      contextName = 'starter2024';
      customContextImport = u.mod;
    } else {
      throw new StaticTypeError('Unsupported use header in Static Pyret', u.l);
    }
  }

  for (let i = 0; i < session.modules.length; i++) {
    const cm = session.modules[i];
    if (cm.key.startsWith('trove:')) {
      const tName = cm.key.slice('trove:'.length);
      const curSrc = getStaticTroveSource(tName) ?? '';
      if (cm.contentHash !== fastContentHash(curSrc)) {
        session.truncate(i);
        break;
      }
    }
  }

  const allUVars: UVarNode[] = [];
  const allKUVars: KUVarNode[] = [];
  const allRUVars: RUVarNode[] = [];
  let nextSkolemId = 1;
  const apartPairs: { a: IColKey; b: IColKey; loc: Loc }[] = [];
  const rowAvoidConstraints: { rowId: number; key: IColKey; loc: Loc }[] = [];
  const overloadNodes: Extract<IExpr, { tag: 'ioverload' }>[] = [];
  const deferredDotNodes: Extract<IExpr, { tag: 'ideferred_dot' }>[] = [];
  const deferredExtendNodes: Extract<IExpr, { tag: 'ideferred_extend' }>[] = [];
  const deferredPolyDotNodes: Extract<IExpr, { tag: 'ideferred_poly_dot' }>[] = [];
  const pendingBlankAdtUVars: UVarNode[] = [];
  const pendingBlankAdtFinalizers: (() => void)[] = [];
  const adts: AdtMeta[] = [];
  const pendingDefs: GlobalSlot[] = [];
  const compiledTroveModules = new Map<string, ModuleExports>();
  const compilingTroveSet = new Set<string>();
  const compiledJsTroveModules = new Map<string, ModuleExports>();
  const compilingJsTroveSet = new Set<string>();
  const compiledUserModules = new Map<string, ModuleExports>();
  const compilingUserSet = new Set<string>();
  const visitedSessionKeys = new Set<string>();
  const activeDepCollectors: Set<string>[] = [];
  const activeStore: StaticModuleStore | undefined =
    opts?.moduleStore ?? createDiskModuleStore(opts?.compiledDir, opts?.compiledReadOnlyDirs);
  const activeStepCollectors: { steps: SerializedDepStep[]; enabled: boolean; pausedDepth: number }[] = [];

  function recordDepEdge(key: string): void {
    if (activeDepCollectors.length > 0) {
      activeDepCollectors[activeDepCollectors.length - 1].add(key);
    }
  }

  function recordDepStep(step: SerializedDepStep): void {
    if (activeStepCollectors.length > 0) {
      const top = activeStepCollectors[activeStepCollectors.length - 1];
      if (top.enabled && top.pausedDepth === 0) {
        top.steps.push(step);
      }
    }
  }

  function markSessionVisited(key: string): void {
    if (visitedSessionKeys.has(key)) return;
    visitedSessionKeys.add(key);
    const cm = session.get(key);
    if (cm !== undefined) {
      if (key.startsWith('trove:')) {
        compiledTroveModules.set(key.slice('trove:'.length), cm.exports);
      } else if (key.startsWith('trove-js:')) {
        compiledJsTroveModules.set(key.slice('trove-js:'.length), cm.exports);
      } else if (key.startsWith('user:')) {
        compiledUserModules.set(key.slice('user:'.length), cm.exports);
      }
      for (const dk of cm.depKeys) {
        markSessionVisited(dk);
      }
    }
  }

  function getLoadedTroveWithDep(modName: string): ModuleExports | undefined {
    const hit = compiledTroveModules.get(modName);
    if (hit !== undefined && !compilingTroveSet.has(modName)) {
      const sk = `trove:${modName}`;
      recordDepEdge(sk);
      markSessionVisited(sk);
    }
    return hit;
  }

  let funOrMethodNesting = 0;
  const deferredAdtHookSlots: GlobalSlot[] = [];

  const checksOpt = opts?.checks ?? (opts?.checkMode === false ? 'none' : opts?.checkAll ? 'all' : 'main');
  let currentModuleRunChecks = checksOpt !== 'none' && opts?.checkMode !== false;
  let currentCheckBlockName: string | undefined = undefined;
  let checkLogTopLetId: number | undefined = undefined;

  function hydrateLoadedModuleIntoElaborator(loadedCm: SessionCachedModule): void {
    if (loadedCm.maxSkolemId >= nextSkolemId) {
      nextSkolemId = loadedCm.maxSkolemId + 1;
    }
    for (const am of loadedCm.adtMetas) {
      adts.push(am);
    }
    for (const sig of loadedCm.slotSigs) {
      pendingDefs.push({
        slotKind: 'imported',
        name: sig.name,
        binders: sig.binders,
        closedTy: sig.closedTy,
        scheme: sig.scheme,
      });
    }
    session.push(loadedCm);
    visitedSessionKeys.add(loadedCm.key);
  }

  function collectDepIfacePairs(depKeys: ReadonlySet<string>): [string, string][] {
    const sorted = Array.from(depKeys).sort();
    return sorted.map((dk) => {
      const depCm = session.get(dk);
      if (!depCm) {
        throw new Error(`Missing dependency '${dk}' in session while computing module key`);
      }
      return [dk, ensureModuleSymbolsAndHash(session, depCm).ifaceHash];
    });
  }

  for (const cm of session.modules) {
    if (cm.maxSkolemId >= nextSkolemId) {
      nextSkolemId = cm.maxSkolemId + 1;
    }
    for (const am of cm.adtMetas) {
      adts.push(am);
    }
    for (const sig of cm.slotSigs) {
      pendingDefs.push({
        slotKind: 'imported',
        name: sig.name,
        binders: sig.binders,
        closedTy: sig.closedTy,
        scheme: sig.scheme,
      });
    }
  }

  function addValSlot(
    name: string,
    ty: ITy,
    val: IExpr,
    loc: Loc,
    binders: readonly IPolyBinder[] = [],
    bodyTy?: ITy
  ): number {
    const idx = pendingDefs.length;
    pendingDefs.push({
      slotKind: 'val',
      name,
      binders,
      ty,
      val,
      scheme: { binders, bodyTy: bodyTy ?? ty },
      loc,
    });
    return idx;
  }

  function flushDeferredAdtHooks(): void {
    if (funOrMethodNesting === 0 && deferredAdtHookSlots.length > 0) {
      for (const hs of deferredAdtHookSlots) {
        pendingDefs.push(hs);
      }
      deferredAdtHookSlots.length = 0;
    }
  }
  let currentModuleBaseDir: string | undefined = opts?.baseDir ?? (
    opts?.uri && opts.uri !== 'interactions' && !opts.uri.startsWith('builtin://') && typeof process !== 'undefined' && process.versions?.node
      ? require('path').dirname(opts.uri)
      : undefined
  );

  if (
    opts?.uri &&
    opts.uri !== 'interactions' &&
    !opts.uri.startsWith('builtin://') &&
    !/^https?:\/\//i.test(opts.uri) &&
    typeof process !== 'undefined' &&
    process.versions?.node
  ) {
    try {
      const fsMod = require('fs');
      if (fsMod.existsSync(opts.uri)) {
        opts.onResolvedLocalPath?.(fsMod.realpathSync(opts.uri));
      }
    } catch (_e) {}
  }

  function freshSkolemId(): number {
    return nextSkolemId++;
  }

  function freshUVar(level: number): UVarNode {
    const uv: UVarNode = { tag: 'uvar', id: allUVars.length, level, upperBounds: [] };
    allUVars.push(uv);
    return uv;
  }

  function freshKUVar(level: number, avoid: readonly IColKey[] = []): KUVarNode {
    const kv: KUVarNode = { tag: 'kuvar', id: allKUVars.length, level, avoid: [...avoid] };
    allKUVars.push(kv);
    return kv;
  }

  function freshRUVar(level: number, avoid: readonly IColKey[] = []): RUVarNode {
    const rv: RUVarNode = { tag: 'ruvar', id: allRUVars.length, level, avoid: [...avoid] };
    allRUVars.push(rv);
    return rv;
  }

  function formatIColKey(k0: IColKey): string {
    const k = derefKey(k0);
    switch (k.tag) {
      case 'klit': return `'${k.name}'`;
      case 'kskolem': return k.name;
      case 'kdb': return `K#${k.idx}`;
      case 'kuvar': return `?K${k.id}`;
    }
  }

  const queryState: { scheme?: PolyScheme; typeDef?: string } = {};

  const diagContextStack: string[] = [];
  function withDiagContext<T>(label: string, fn: () => T): T {
    diagContextStack.push(label);
    try {
      return fn();
    } finally {
      diagContextStack.pop();
    }
  }
  function currentDiagContextSuffix(): string {
    return diagContextStack.length > 0 ? ` ${diagContextStack[diagContextStack.length - 1]}` : '';
  }

  function collectAdtMemberNames(meta: AdtMeta): string[] {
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

  function formatMissingAdtFieldMsg(meta: AdtMeta, field: string): string {
    const avail = collectAdtMemberNames(meta);
    const hint = suggestClosestIdentifier(field, avail);
    const hintStr = hint !== undefined ? ` — did you mean '${hint}'?` : '';
    const availStr = avail.length > 0 && avail.length <= 12 ? ` (available: ${avail.join(', ')})` : '';
    return `Type '${meta.name}' has no field or method '${field}'${hintStr}${availStr}`;
  }

  function formatMissingRecordFieldMsg(availNames: readonly string[], field: string): string {
    const clean = availNames.filter((n) => !n.startsWith('$') && !n.startsWith('_'));
    const hint = suggestClosestIdentifier(field, clean);
    const hintStr = hint !== undefined ? ` — did you mean '${hint}'?` : '';
    const availStr = clean.length > 0 && clean.length <= 12 ? ` (available: ${clean.join(', ')})` : '';
    return `Object has no field or method '${field}'${hintStr}${availStr}`;
  }

  function describeStructuralMismatch(expTy: Ty, gotTy: Ty): string {
    if ((expTy.tag === 'table' && gotTy.tag === 'table') || (expTy.tag === 'row' && gotTy.tag === 'row')) {
      const noun = 'column';
      for (const ee of expTy.schema.entries) {
        if (ee.key.tag !== 'lit' || ee.key.name.startsWith('$')) continue;
        const ge = lookupSchemaEntry(gotTy.schema.entries, ee.key);
        if (ge === undefined && gotTy.schema.tail.tag === 'closed') {
          return `(missing ${noun} '${ee.key.name}')`;
        }
        if (ge !== undefined && !isSubtype(ge, ee.ty)) {
          return `(${noun} '${ee.key.name}' has type ${formatTy(ge, adts)}, expected ${formatTy(ee.ty, adts)})`;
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
          return `(field '${ef.name}' has type ${formatTy(gf, adts)}, expected ${formatTy(ef.ty, adts)})`;
        }
      }
    }
    return '';
  }

  function indentLinesAfterFirst(s: string, spaces: number): string {
    const pad = ' '.repeat(spaces);
    return s
      .split('\n')
      .map((line, idx) => (idx === 0 ? line : pad + line))
      .join('\n');
  }

  function formatTypeMismatchMsg(expTy: Ty, gotTy0: Ty, scopeForAliases?: ScopeEnv): string {
    const gotTy = expTy.tag !== 'sing-str' && gotTy0.tag === 'sing-str' ? tyStr : gotTy0;
    const ctxSuffix = currentDiagContextSuffix();
    const uAliases = buildFormatUnionAliasesForTypes(
      scopeForAliases ? scopeForAliases.types : activeFormatTypesMap
    );
    const expSingle = formatSurfaceTy(expTy, adts, { unionAliases: uAliases });
    const gotSingle = formatSurfaceTy(gotTy, adts, { unionAliases: uAliases });
    const detail = describeStructuralMismatch(expTy, gotTy);
    if (expSingle.length + gotSingle.length <= 68 && !expSingle.includes('\n') && !gotSingle.includes('\n')) {
      return `Type mismatch${ctxSuffix}: expected ${expSingle}, got ${gotSingle}${detail ? ' ' + detail : ''}`;
    }
    const expMulti = indentLinesAfterFirst(
      formatSurfaceTy(expTy, adts, { multiline: true, maxWidth: 64, unionAliases: uAliases }),
      12
    );
    const gotMulti = indentLinesAfterFirst(
      formatSurfaceTy(gotTy, adts, { multiline: true, maxWidth: 64, unionAliases: uAliases }),
      12
    );
    const detailLine = detail ? `\n      note: ${detail.replace(/^\(|\)$/g, '')}` : '';
    return `Type mismatch${ctxSuffix}:\n  expected: ${expMulti}\n       got: ${gotMulti}${detailLine}`;
  }

  function canKeysBeApart(a0: IColKey, b0: IColKey): boolean {
    const a = derefKey(a0);
    const b = derefKey(b0);
    if (iColKeySame(a, b)) return false;
    if (a.tag === 'klit' && b.tag === 'klit') return a.name !== b.name;
    return true;
  }

  function addUniqueIColKey(list: IColKey[], item: IColKey): void {
    const di = derefKey(item);
    if (!list.some((x) => iColKeySame(x, di))) {
      list.push(di);
    }
  }

  function requireKeyApart(k1: IColKey, k2: IColKey, loc: Loc): void {
    const dk1 = derefKey(k1);
    const dk2 = derefKey(k2);
    if (iColKeySame(dk1, dk2)) {
      throw new StaticCompileError(
        'apartness-violation',
        `Duplicate or aliasing column/field key ${formatIColKey(dk1)}`,
        loc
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
    apartPairs.push({ a: dk1, b: dk2, loc });
  }

  function requireKeyApartFromSchema(k0: IColKey, s0: ISchema, loc: Loc): void {
    const k = derefKey(k0);
    const s = normalizeISchema(s0);
    for (const e of s.entries) {
      requireKeyApart(k, e.key, loc);
    }
    switch (s.tail.tag) {
      case 'closed':
        return;
      case 'slush':
        throw new StaticCompileError(
          'apartness-violation',
          `Cannot guarantee column ${formatIColKey(k)} is absent from open slush schema`,
          loc
        );
      case 'rskolem':
        rowAvoidConstraints.push({ rowId: s.tail.id, key: k, loc });
        return;
      case 'ruvar':
        if (s.tail.generalizedParamId !== undefined) {
          rowAvoidConstraints.push({ rowId: s.tail.generalizedParamId, key: k, loc });
        } else {
          addUniqueIColKey(s.tail.avoid, k);
        }
        return;
      case 'rdb':
        return;
    }
  }

  function unifyKey(a0: IColKey, b0: IColKey, loc: Loc): void {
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
        requireKeyApart(b, av, loc);
      }
      return;
    }
    if (b.tag === 'kuvar' && b.generalizedParamId === undefined) {
      const avs = b.avoid.slice();
      b.link = a;
      for (const av of avs) {
        requireKeyApart(a, av, loc);
      }
      return;
    }
    throw new StaticCompileError(
      'type-error',
      `Column/field key mismatch: expected ${formatIColKey(b)}, got ${formatIColKey(a)}`,
      loc
    );
  }

  function canonicalizeBinderKeyRef(k0: IColKey): IColKey {
    const k = derefKey(k0);
    if (k.tag === 'kuvar' && k.generalizedParamId !== undefined) {
      return { tag: 'kskolem', id: k.generalizedParamId, name: `K${k.generalizedParamId}` };
    }
    return k;
  }

  function finalizeBindersAvoids(rawBinders: readonly IPolyBinder[]): IPolyBinder[] {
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
        const collected: IColKey[] = [];
        for (const existing of b.avoid) {
          const ce = canonicalizeBinderKeyRef(existing);
          if (isKeyAllowedInAvoid(ce)) addUniqueIColKey(collected, ce);
        }
        for (const kv of allKUVars) {
          if (kv.generalizedParamId === b.id) {
            for (const av of kv.avoid) {
              const ce = canonicalizeBinderKeyRef(av);
              if (isKeyAllowedInAvoid(ce)) addUniqueIColKey(collected, ce);
            }
          }
        }
        for (const pair of apartPairs) {
          const ca = canonicalizeBinderKeyRef(pair.a);
          const cb = canonicalizeBinderKeyRef(pair.b);
          if (ca.tag === 'kskolem' && ca.id === b.id && isKeyAllowedInAvoid(cb)) {
            addUniqueIColKey(collected, cb);
          } else if (cb.tag === 'kskolem' && cb.id === b.id && isKeyAllowedInAvoid(ca)) {
            addUniqueIColKey(collected, ca);
          }
        }
        b.avoid = collected;
      } else if (b.kind === 'row') {
        const collected: IColKey[] = [];
        for (const existing of b.avoid) {
          const ce = canonicalizeBinderKeyRef(existing);
          if (isKeyAllowedInAvoid(ce)) addUniqueIColKey(collected, ce);
        }
        for (const rv of allRUVars) {
          if (rv.generalizedParamId === b.id) {
            for (const av of rv.avoid) {
              const ce = canonicalizeBinderKeyRef(av);
              if (isKeyAllowedInAvoid(ce)) addUniqueIColKey(collected, ce);
            }
          }
        }
        for (const rc of rowAvoidConstraints) {
          if (rc.rowId === b.id) {
            const ce = canonicalizeBinderKeyRef(rc.key);
            if (isKeyAllowedInAvoid(ce)) addUniqueIColKey(collected, ce);
          }
        }
        b.avoid = collected;
      }
    }
    return ordered;
  }

  function explicitITyToPolyArg(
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
        for (const av of instAvoid) requireKeyApart(dt.key, av, loc);
        return { kind: 'key', key: dt.key, avoid: instAvoid };
      }
      throw new StaticCompileError('type-error', 'Expected singleton string key argument for key type parameter', loc);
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
      throw new StaticCompileError('type-error', 'Expected record/row schema argument for row type parameter', loc);
    }
    for (const av of instAvoid) requireKeyApartFromSchema(av, sch, loc);
    return { kind: 'row', schema: sch, avoid: instAvoid };
  }

  function instantiateScheme(
    scheme: PolyScheme,
    level: number,
    explicitArgs?: readonly ITy[],
    loc?: Loc
  ): { ty: ITy; polyArgs: IPolyArg[] } {
    const errLoc = loc ?? dummyLoc;
    if (scheme.binders.length === 0) {
      if (explicitArgs && explicitArgs.length > 0) {
        throw new StaticTypeError(
          `Expected 0 type arguments, got ${explicitArgs.length}`,
          errLoc
        );
      }
      return { ty: scheme.bodyTy, polyArgs: [] };
    }
    if (explicitArgs && explicitArgs.length !== scheme.binders.length) {
      throw new StaticTypeError(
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
        const pa = explicitITyToPolyArg(b, explicitArgs[surfIdx], maps, errLoc);
        polyArgs.push(pa);
        if (pa.kind === 'ty') tyMap.set(b.id, pa.ty);
        else if (pa.kind === 'key') keyMap.set(b.id, pa.key);
        else rowMap.set(b.id, pa.schema);
      } else if (b.kind === 'ty') {
        const uv = freshUVar(level);
        tyMap.set(b.id, uv);
        polyArgs.push({ kind: 'ty', ty: uv });
      } else if (b.kind === 'key') {
        const instAvoid = b.avoid.map((av) => substSkolemsColKey(maps, av));
        const kv = freshKUVar(level, instAvoid);
        keyMap.set(b.id, kv);
        polyArgs.push({ kind: 'key', key: kv, avoid: instAvoid });
      } else {
        const instAvoid = b.avoid.map((av) => substSkolemsColKey(maps, av));
        const rv = freshRUVar(level, instAvoid);
        const rSchema: ISchema = { entries: [], tail: rv, ordered: false };
        rowMap.set(b.id, rSchema);
        polyArgs.push({ kind: 'row', schema: rSchema, avoid: instAvoid });
      }
    }

    return { ty: substSkolemsAll(maps, scheme.bodyTy), polyArgs };
  }

  function applyIPolyApps(base: IExpr, polyArgs: readonly IPolyArg[], bodyTy: ITy, loc?: Loc): IExpr {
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

  function wrapIPolyLams(binders: readonly IPolyBinder[], body: IExpr, loc?: Loc): IExpr {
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

  interface ZonkStacks {
    readonly ty: readonly number[];
    readonly key: readonly number[];
    readonly row: readonly number[];
    readonly keyAvoids: readonly (readonly ColKey[])[];
    readonly rowAvoids: readonly (readonly ColKey[])[];
  }

  const EMPTY_ZONK_STACKS: ZonkStacks = {
    ty: [],
    key: [],
    row: [],
    keyAvoids: [],
    rowAvoids: [],
  };

  function pushTyToStacks(paramId: number, s: ZonkStacks): ZonkStacks {
    return { ...s, ty: [paramId, ...s.ty] };
  }

  function pushKeyToStacks(paramId: number, cAvoidOuter: readonly ColKey[], s: ZonkStacks): ZonkStacks {
    const shiftedNewAvoid = cAvoidOuter.map((k) => shiftKey(1, k));
    const shiftedExistingKeyAvoids = s.keyAvoids.map((av) => av.map((k) => shiftKey(1, k)));
    const shiftedExistingRowAvoids = s.rowAvoids.map((av) => av.map((k) => shiftKey(1, k)));
    return {
      ty: s.ty,
      key: [paramId, ...s.key],
      row: s.row,
      keyAvoids: [shiftedNewAvoid, ...shiftedExistingKeyAvoids],
      rowAvoids: shiftedExistingRowAvoids,
    };
  }

  function pushRowToStacks(paramId: number, cAvoid: readonly ColKey[], s: ZonkStacks): ZonkStacks {
    return {
      ...s,
      row: [paramId, ...s.row],
      rowAvoids: [cAvoid, ...s.rowAvoids],
    };
  }

  function pushBindersToZonkStacks(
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

  function pickDefaultKeyName(id: number, avoid: readonly IColKey[]): string {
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

  function zonkColKey(k0: IColKey, keyStack: readonly number[]): ColKey {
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

  function zonkSchema(s0: ISchema, stacks: ZonkStacks): Schema {
    const s = normalizeISchema(s0);
    const entries: SchemaEntry[] = s.entries.map((e) => ({
      key: zonkColKey(e.key, stacks.key),
      ty: zonkTy(e.ty, stacks),
    }));
    let tail: RowTail;
    switch (s.tail.tag) {
      case 'closed':
        tail = { tag: 'closed' };
        break;
      case 'slush':
        tail = { tag: 'slush', ty: zonkTy(s.tail.ty, stacks) };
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

  function zonkTy(t: ITy, stacks: ZonkStacks): Ty {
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
          d.params.map((p) => zonkTy(p, stacks)),
          zonkTy(d.ret, stacks)
        );
      case 'meth':
        return tyMeth(
          zonkTy(d.selfTy, stacks),
          d.params.map((p) => zonkTy(p, stacks)),
          zonkTy(d.ret, stacks)
        );
      case 'forall_skolem':
        return tyForall(zonkTy(d.body, pushTyToStacks(d.paramId, stacks)));
      case 'forall_db':
        return tyForall(zonkTy(d.body, pushTyToStacks(-1, stacks)));
      case 'forall_key_skolem': {
        const cAvoid = d.avoid.map((av) => zonkColKey(av, stacks.key));
        return tyForallKey(cAvoid, zonkTy(d.body, pushKeyToStacks(d.paramId, cAvoid, stacks)));
      }
      case 'forall_key_db': {
        const cAvoid = d.avoid.map((av) => zonkColKey(av, stacks.key));
        return tyForallKey(cAvoid, zonkTy(d.body, pushKeyToStacks(-1, cAvoid, stacks)));
      }
      case 'forall_row_skolem': {
        const cAvoid = d.avoid.map((av) => zonkColKey(av, stacks.key));
        return tyForallRow(cAvoid, zonkTy(d.body, pushRowToStacks(d.paramId, cAvoid, stacks)));
      }
      case 'forall_row_db': {
        const cAvoid = d.avoid.map((av) => zonkColKey(av, stacks.key));
        return tyForallRow(cAvoid, zonkTy(d.body, pushRowToStacks(-1, cAvoid, stacks)));
      }
      case 'mu_db':
        return tyMu(zonkTy(d.body, pushTyToStacks(-1, stacks)));
      case 'imu_obj': {
        const idx = stacks.ty.indexOf(d.paramId);
        if (idx >= 0) {
          return tyVar(idx);
        }
        const innerStacks = pushTyToStacks(d.paramId, stacks);
        const fields: RecordFieldTy[] = d.fields.map((f) => ({
          name: f.name,
          ty: zonkTy(f.ty, innerStacks),
        }));
        return tyMu(tyRecord(fields));
      }
      case 'tuple':
        return tyTuple(d.elems.map((e) => zonkTy(e, stacks)));
      case 'record':
        return tyRecord(d.fields.map((f) => ({ name: f.name, ty: zonkTy(f.ty, stacks) })));
      case 'open_rec':
        return tyOpenRec({ ...zonkSchema(d.schema, stacks), ordered: false });
      case 'table':
        return tyTable(zonkSchema(d.schema, stacks));
      case 'row':
        return tyRow({ ...zonkSchema(d.schema, stacks), ordered: false });
      case 'ref':
        return tyRef(zonkTy(d.ty, stacks));
      case 'raw_array':
        return tyRawArray(zonkTy(d.ty, stacks));
      case 'data':
        return tyData(
          d.adtId,
          d.args.map((a) => ({ variance: a.variance, ty: zonkTy(a.ty, stacks) }))
        );
      case 'union':
        return tyUnion(zonkTy(d.left, stacks), zonkTy(d.right, stacks));
    }
  }

  function makeAllSkolemsZonkStacks(): ZonkStacks {
    const allIds: number[] = [];
    for (let i = 1; i < nextSkolemId; i++) allIds.push(i);
    return {
      ty: allIds,
      key: allIds,
      row: allIds,
      keyAvoids: allIds.map(() => []),
      rowAvoids: allIds.map(() => []),
    };
  }

  function toConcreteIfGround(t: ITy): Ty | undefined {
    if (hasActiveUVar(t)) return undefined;
    return zonkTy(t, EMPTY_ZONK_STACKS);
  }

  function unifySchema(s1: ISchema, s2: ISchema, loc: Loc, entryKind: 'column' | 'field' = 'column'): void {
    constrainSchemaSub(s1, s2, false, loc, entryKind);
    constrainSchemaSub(s2, s1, false, loc, entryKind);
  }

  function applyDeferredDotFieldsToResolvedTy(
    targetTy: ITy,
    fields: ReadonlyMap<string, { ty: ITy; loc: Loc }>
  ): void {
    const dt = deref(targetTy);
    if (dt.tag === 'data') {
      const meta = adts[dt.adtId];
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
            joined = joined === undefined ? instFTy : joinInferTypes(joined, instFTy, info.loc);
          }
        }
        if (joined === undefined) {
          throw new StaticTypeError(formatMissingAdtFieldMsg(meta, fName), info.loc);
        }
        if (deref(info.ty).tag === 'uvar' && (deref(info.ty) as UVarNode).generalizedParamId === undefined) {
          unify(info.ty, joined, info.loc);
        } else {
          constrainSub(joined, info.ty, info.loc);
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
        const baseResTy = drf.tag === 'meth' ? ityArrow(drf.params, drf.ret) : drf;
        constrainSub(baseResTy, info.ty, info.loc);
      }
      return;
    }
    if (dt.tag === 'open_rec') {
      for (const [fName, info] of fields) {
        const ns = normalizeISchema(dt.schema);
        let fEntry = lookupISchemaEntry(ns, iklit(fName));
        if (!fEntry && ns.tail.tag === 'ruvar' && ns.tail.generalizedParamId === undefined) {
          for (const av of ns.tail.avoid) requireKeyApart(iklit(fName), av, info.loc);
          const fTy = freshUVar(ns.tail.level);
          const nextR = freshRUVar(ns.tail.level, [...ns.tail.avoid, iklit(fName)]);
          ns.tail.linkSchema = {
            entries: [{ key: iklit(fName), ty: fTy }],
            tail: nextR,
            ordered: false,
          };
          fEntry = { key: iklit(fName), ty: fTy };
        }
        if (!fEntry && ns.tail.tag === 'slush') {
          fEntry = { key: iklit(fName), ty: schemaJoinAllCols(ns, info.loc) };
        }
        if (!fEntry) {
          const openNames = ns.entries
            .map((e) => derefKey(e.key))
            .filter((k): k is Extract<IColKey, { tag: 'klit' }> => k.tag === 'klit')
            .map((k) => k.name);
          throw new StaticTypeError(formatMissingRecordFieldMsg(openNames, fName), info.loc);
        }
        const drf = deref(fEntry.ty);
        const baseResTy = drf.tag === 'meth' ? ityArrow(drf.params, drf.ret) : drf;
        constrainSub(baseResTy, info.ty, info.loc);
      }
      return;
    }
    const firstEntry = fields.entries().next().value as [string, { ty: ITy; loc: Loc }] | undefined;
    if (firstEntry !== undefined) {
      throw new StaticTypeError(
        `Cannot access field '${firstEntry[0]}' on non-object value of type ${formatITyForUser(dt)}`,
        firstEntry[1].loc
      );
    }
  }

  const activeMuUnifyStack = new Set<string>();

  function checkAdtFunctionalUpdateTypes(
    dBase: Extract<ITy, { tag: 'data' }>,
    updates: readonly { readonly name: string; readonly ty: ITy; readonly fieldLoc: Loc; readonly valLoc: Loc }[],
    extLoc: Loc
  ): number[] {
    const meta = adts[dBase.adtId];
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
        constrainSub(u.ty, instFTy, u.valLoc);
      }
    }
    return matchingVariants;
  }

  function buildAdtFunctionalUpdateIExpr(
    baseIr: IExpr,
    dBase: Extract<ITy, { tag: 'data' }>,
    updates: readonly { readonly name: string; readonly expr: IExpr; readonly ty: ITy; readonly fieldLoc: Loc; readonly valLoc: Loc }[],
    extLoc: Loc
  ): IExpr {
    const m = updates.length;
    if (m === 0) return baseIr;
    const meta = adts[dBase.adtId];
    const tyArgs = dBase.args.map((a) => a.ty);
    const map = new Map<number, ITy>();
    for (let i = 0; i < meta.paramIds.length; i++) {
      map.set(meta.paramIds[i], tyArgs[i]);
    }
    const matchingSet = new Set(checkAdtFunctionalUpdateTypes(dBase, updates, extLoc));
    const updIdxByName = new Map<string, number>();
    for (let k = 0; k < m; k++) {
      updIdxByName.set(updates[k].name, k);
    }
    const mkMissingFieldRaise = (fieldName: string): IExpr => {
      const msg = `field '${fieldName}' not found`;
      return {
        tag: 'iraise',
        expr: {
          tag: 'iascribe',
          expr: {
            tag: 'ilit',
            lit: { tag: 'str', val: msg },
            ty: tySingStr(colKeyLit(msg)),
            loc: extLoc,
          },
          targetTy: ityStr,
          loc: extLoc,
        },
        loc: extLoc,
      };
    };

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
        val: shiftIExprBvars(updates[k].expr, k + 1, 0),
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

  function applyDeferredExtendsToResolvedTy(
    targetTy: ITy,
    exts: readonly DeferredExtendInfo[]
  ): void {
    let dt = deref(targetTy);
    if (dt.tag === 'data') {
      for (const ext of exts) {
        checkAdtFunctionalUpdateTypes(dt, ext.updates, ext.loc);
        unify(ext.resTy, dt, ext.loc);
      }
      return;
    }
    if (dt.tag === 'imu_obj') {
      dt = ityRecord(dt.fields);
    } else if (dt.tag === 'mu_db') {
      dt = substITyDb0(dt, dt.body, 0);
    }
    if (dt.tag === 'record') {
      for (const ext of exts) {
        const updateMap = new Map<string, { ty: ITy; valLoc: Loc }>();
        for (const u of ext.updates) {
          updateMap.set(u.name, { ty: u.ty, valLoc: u.valLoc });
        }
        for (const bf of dt.fields) {
          if (updateMap.has(bf.name)) continue;
          const dbf = deref(bf.ty);
          if (dbf.tag === 'meth') {
            const dSelf = deref(dbf.selfTy);
            if (dSelf.tag === 'record') {
              for (const sf of dSelf.fields) {
                if (updateMap.has(sf.name)) {
                  const du = updateMap.get(sf.name)!;
                  const uConc = toConcreteIfGround(du.ty);
                  const sfConc = toConcreteIfGround(sf.ty);
                  if (uConc && sfConc && !isSubtype(uConc, sfConc)) {
                    throw new StaticTypeError(
                      `Cannot extend field '${sf.name}' with type ${formatITyForUser(du.ty)}: method '${bf.name}' requires '${sf.name}' to have type ${formatITyForUser(sf.ty)} on 'self'`,
                      ext.loc
                    );
                  }
                }
              }
            }
          }
        }
        const mergedFields: IRecordField[] = dt.fields.map((bf) =>
          updateMap.has(bf.name) ? { name: bf.name, ty: updateMap.get(bf.name)!.ty } : bf
        );
        for (const u of ext.updates) {
          if (!mergedFields.some((mf) => mf.name === u.name)) {
            mergedFields.push({ name: u.name, ty: u.ty });
          }
        }
        unify(ext.resTy, ityRecord(mergedFields), ext.loc);
      }
      return;
    }
    if (dt.tag === 'open_rec') {
      for (const ext of exts) {
        const updateMap = new Map<string, ITy>();
        for (const u of ext.updates) {
          updateMap.set(u.name, u.ty);
        }
        const ns = normalizeISchema(dt.schema);
        const mergedEntries: ISchemaEntry[] = ns.entries.map((be) => {
          const bk = derefKey(be.key);
          if (bk.tag === 'klit' && updateMap.has(bk.name)) {
            return { key: be.key, ty: updateMap.get(bk.name)! };
          }
          const dbe = deref(be.ty);
          if (dbe.tag === 'meth') {
            return { key: be.key, ty: ityArrow(dbe.params, dbe.ret) };
          }
          return be;
        });
        for (const u of ext.updates) {
          const alreadyPresent = mergedEntries.some((me) => {
            const mk = derefKey(me.key);
            return mk.tag === 'klit' && mk.name === u.name;
          });
          if (!alreadyPresent) {
            requireKeyApartFromSchema(iklit(u.name), ns, ext.loc);
            mergedEntries.push({ key: iklit(u.name), ty: u.ty });
          }
        }
        unify(ext.resTy, ityOpenRec({ entries: mergedEntries, tail: ns.tail, ordered: false }), ext.loc);
      }
      return;
    }
    if (exts.length > 0) {
      throw new StaticCompileError(
        'extend-non-object',
        `Record extension .{ ... } requires an object/record value, got ${formatITyForUser(dt)}`,
        exts[0].loc
      );
    }
  }

  function mergeUVarDeferredDotFields(src: UVarNode, dst: UVarNode): void {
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
        unify(existing.ty, info.ty, info.loc);
      } else {
        dst.deferredDotFields.set(fName, info);
      }
    }
  }

  function unify(a: ITy, b: ITy, loc: Loc): void {
    const da = deref(a);
    const db = deref(b);
    if (da === db) return;
    if (da.tag === 'uvar' && da.generalizedParamId === undefined) {
      if (db.tag === 'uvar' && db.generalizedParamId === undefined) {
        if (da.level < db.level) db.level = da.level;
        else da.level = db.level;
        const ubs = da.upperBounds.slice();
        da.link = db;
        mergeUVarDeferredDotFields(da, db);
        for (const ub of ubs) {
          constrainSub(db, ub, loc);
        }
        return;
      }
      if (db.tag === 'imu_obj') {
        occursInAndAdjustLevel(-1, da.level, db);
      } else if (occursInAndAdjustLevel(da.id, da.level, db)) {
        throw new StaticTypeError('Cannot construct infinite recursive type during inference', loc);
      }
      const ubs = da.upperBounds.slice();
      const dFields = da.deferredDotFields;
      const dExts = da.deferredExtends;
      da.deferredDotFields = undefined;
      da.deferredExtends = undefined;
      da.link = db;
      if (dFields !== undefined) {
        applyDeferredDotFieldsToResolvedTy(db, dFields);
      }
      if (dExts !== undefined) {
        applyDeferredExtendsToResolvedTy(db, dExts);
      }
      for (const ub of ubs) {
        constrainSub(db, ub, loc);
      }
      return;
    }
    if (db.tag === 'uvar' && db.generalizedParamId === undefined) {
      if (da.tag === 'imu_obj') {
        occursInAndAdjustLevel(-1, db.level, da);
      } else if (occursInAndAdjustLevel(db.id, db.level, da)) {
        throw new StaticTypeError('Cannot construct infinite recursive type during inference', loc);
      }
      const ubs = db.upperBounds.slice();
      const dFields = db.deferredDotFields;
      const dExts = db.deferredExtends;
      db.deferredDotFields = undefined;
      db.deferredExtends = undefined;
      db.link = da;
      if (dFields !== undefined) {
        applyDeferredDotFieldsToResolvedTy(da, dFields);
      }
      if (dExts !== undefined) {
        applyDeferredExtendsToResolvedTy(da, dExts);
      }
      for (const ub of ubs) {
        constrainSub(da, ub, loc);
      }
      return;
    }
    if (da.tag === 'sing_str' && db.tag === 'sing_str') {
      unifyKey(da.key, db.key, loc);
      return;
    }
    if (da.tag === 'skolem' && db.tag === 'skolem' && da.id === db.id) return;
    if (da.tag === 'uvar' && db.tag === 'uvar' && da.generalizedParamId !== undefined && da.generalizedParamId === db.generalizedParamId) return;
    if (da.tag === 'dbvar' && db.tag === 'dbvar' && da.idx === db.idx) return;
    if (da.tag === 'imu_obj' && db.tag === 'imu_obj') {
      if (da.paramId === db.paramId) return;
      const pairKey = `${da.paramId}==${db.paramId}`;
      if (activeMuUnifyStack.has(pairKey)) return;
      if (da.fields.length !== db.fields.length) {
        throw new StaticTypeError(`Record field count mismatch: ${da.fields.length} vs ${db.fields.length}`, loc);
      }
      activeMuUnifyStack.add(pairKey);
      try {
        for (const fa of da.fields) {
          const fb = db.fields.find((x) => x.name === fa.name);
          if (!fb) {
            throw new StaticTypeError(`Record missing field '${fa.name}'`, loc);
          }
          unify(fa.ty, fb.ty, loc);
        }
      } finally {
        activeMuUnifyStack.delete(pairKey);
      }
      return;
    }
    if (da.tag === 'arrow' && db.tag === 'arrow') {
      if (da.params.length !== db.params.length) {
        throw new StaticTypeError(`Function arity mismatch: ${da.params.length} vs ${db.params.length}`, loc);
      }
      for (let i = 0; i < da.params.length; i++) {
        if (deref(da.params[i]).tag === 'sing_str' || deref(db.params[i]).tag === 'sing_str') {
          unify(da.params[i], db.params[i], loc);
        }
      }
      for (let i = 0; i < da.params.length; i++) {
        if (deref(da.params[i]).tag !== 'sing_str' && deref(db.params[i]).tag !== 'sing_str') {
          unify(da.params[i], db.params[i], loc);
        }
      }
      unify(da.ret, db.ret, loc);
      return;
    }
    if (da.tag === 'meth' && db.tag === 'meth') {
      if (da.params.length !== db.params.length) {
        throw new StaticTypeError(`Method arity mismatch: ${da.params.length} vs ${db.params.length}`, loc);
      }
      for (let i = 0; i < da.params.length; i++) {
        if (deref(da.params[i]).tag === 'sing_str' || deref(db.params[i]).tag === 'sing_str') {
          unify(da.params[i], db.params[i], loc);
        }
      }
      unify(da.selfTy, db.selfTy, loc);
      for (let i = 0; i < da.params.length; i++) {
        if (deref(da.params[i]).tag !== 'sing_str' && deref(db.params[i]).tag !== 'sing_str') {
          unify(da.params[i], db.params[i], loc);
        }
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
    if (da.tag === 'open_rec' && db.tag === 'open_rec') {
      unifySchema(da.schema, db.schema, loc, 'field');
      return;
    }
    if ((da.tag === 'record' || da.tag === 'imu_obj' || da.tag === 'mu_db') && db.tag === 'open_rec') {
      constrainSub(da, db, loc);
      return;
    }
    if (da.tag === 'open_rec' && (db.tag === 'record' || db.tag === 'imu_obj' || db.tag === 'mu_db')) {
      constrainSub(db, da, loc);
      return;
    }
    if (da.tag === 'table' && db.tag === 'table') {
      unifySchema(da.schema, db.schema, loc);
      return;
    }
    if (da.tag === 'row' && db.tag === 'row') {
      unifySchema(da.schema, db.schema, loc);
      return;
    }
    if (da.tag === 'ref' && db.tag === 'ref') {
      unify(da.ty, db.ty, loc);
      return;
    }
    if (da.tag === 'raw_array' && db.tag === 'raw_array') {
      unify(da.ty, db.ty, loc);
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
    if ((da.tag === 'data' && db.tag === 'open_rec') || (da.tag === 'open_rec' && db.tag === 'data')) {
      const adtNode = da.tag === 'data' ? da : (db as Extract<ITy, { tag: 'data' }>);
      const openNode = da.tag === 'open_rec' ? da : (db as Extract<ITy, { tag: 'open_rec' }>);
      const meta = adts[adtNode.adtId];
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
    const ca = toConcreteIfGround(dispA);
    const cb = toConcreteIfGround(dispB);
    const ctxSuffix = currentDiagContextSuffix();
    if (ca && cb) {
      throw new StaticTypeError(
        `Type mismatch${ctxSuffix}: incompatible types ${formatTy(ca, adts)} and ${formatTy(cb, adts)}`,
        loc
      );
    }
    throw new StaticTypeError(
      `Type mismatch${ctxSuffix}: incompatible types ${formatITyForUser(dispA)} and ${formatITyForUser(dispB)}`,
      loc
    );
  }

  function formatISchemaForUser(s: ISchema, depth: number): string {
    const ns = normalizeISchema(s);
    const parts: string[] = [];
    for (const e of ns.entries) {
      const k = derefKey(e.key);
      if (k.tag === 'klit' && !k.name.startsWith('$__sp_k')) {
        parts.push(`${k.name} :: ${formatITyForUser(e.ty, depth + 1)}`);
      }
    }
    const tailStr = ns.tail.tag === 'closed' ? '' : (parts.length > 0 ? ', ...' : '...');
    return `{ ${parts.join(', ')}${tailStr} }`;
  }

  function formatITyForUser(ty: ITy, depth: number = 0): string {
    if (depth > 4) return '...';
    const d = deref(ty);
    const c = toConcreteIfGround(d);
    if (c && !formatTy(c, adts).includes('$__sp_k')) {
      return formatTy(c, adts);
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
        return `(${d.params.map((p) => formatITyForUser(p, depth + 1)).join(', ')} -> ${formatITyForUser(d.ret, depth + 1)})`;
      case 'meth':
        return `method(${[d.selfTy, ...d.params].map((p) => formatITyForUser(p, depth + 1)).join(', ')} -> ${formatITyForUser(d.ret, depth + 1)})`;
      case 'forall_db':
      case 'forall_skolem':
      case 'forall_key_db':
      case 'forall_key_skolem':
      case 'forall_row_db':
      case 'forall_row_skolem':
        return formatITyForUser(d.body, depth + 1);
      case 'imu_obj':
        return `{ ${d.fields.map((f) => `${f.name} :: ${formatITyForUser(f.ty, depth + 1)}`).join(', ')} }`;
      case 'mu_db':
        return formatITyForUser(d.body, depth + 1);
      case 'tuple':
        return `{ ${d.elems.map((e) => formatITyForUser(e, depth + 1)).join('; ')} }`;
      case 'record':
        return `{ ${d.fields.map((f) => `${f.name} :: ${formatITyForUser(f.ty, depth + 1)}`).join(', ')} }`;
      case 'open_rec':
        return formatISchemaForUser(d.schema, depth + 1);
      case 'table':
        return `Table<${formatISchemaForUser(d.schema, depth + 1)}>`;
      case 'row':
        return `Row<${formatISchemaForUser(d.schema, depth + 1)}>`;
      case 'ref':
        return `Ref<${formatITyForUser(d.ty, depth + 1)}>`;
      case 'raw_array':
        return `RawArray<${formatITyForUser(d.ty, depth + 1)}>`;
      case 'data': {
        const nm = adts[d.adtId]?.name ?? `ADT#${d.adtId}`;
        if (d.args.length === 0) return nm;
        return `${nm}<${d.args.map((a) => formatITyForUser(a.ty, depth + 1)).join(', ')}>`;
      }
      case 'union':
        return `${formatITyForUser(d.left, depth + 1)} | ${formatITyForUser(d.right, depth + 1)}`;
      default:
        return '_';
    }
  }

  function formatAvailableColsSuffix(ns: ISchema, targetKey?: IColKey): string {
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

  const activeMuSubStack = new Set<string>();
  const muObjIdentityIds = new WeakMap<object, number>();
  let nextMuSubObjId = 1;
  function getMuSubNodeId(o: object): number {
    let id = muObjIdentityIds.get(o);
    if (id === undefined) {
      id = nextMuSubObjId++;
      muObjIdentityIds.set(o, id);
    }
    return id;
  }

  function constrainFieldSub(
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
        constrainSub(srcObjForSelf, dsf.selfTy, loc);
      }
      dsf = ityArrow(dsf.params, dsf.ret, dsf.isPolyMeth);
    }
    if (
      allowMethErase &&
      dsf.tag === 'arrow' &&
      dsf.isPolyMeth &&
      dsf.params.length === 0 &&
      !(dtf.tag === 'arrow' && dtf.isPolyMeth && dtf.params.length === 0)
    ) {
      dsf = deref(dsf.ret);
    }
    while (
      (dsf.tag === 'forall_db' && dtf.tag !== 'forall_db') ||
      (dsf.tag === 'forall_skolem' && dtf.tag !== 'forall_skolem' && dtf.tag !== 'forall_db')
    ) {
      if (dsf.tag === 'forall_db') {
        dsf = deref(substITyDb0(freshUVar(0), dsf.body, 0));
      } else {
        dsf = deref(substSkolemsITy(new Map([[dsf.paramId, freshUVar(0)]]), dsf.body));
      }
    }
    if (
      dsf.tag === 'arrow' &&
      dsf.isPolyMeth &&
      dsf.params.length === 0 &&
      dtf.tag === 'arrow' &&
      dtf.isPolyMeth &&
      dtf.params.length === 0
    ) {
      constrainFieldSub(dsf.ret, dtf.ret, false, loc);
      return;
    }
    constrainSub(dsf, dtf, loc);
  }

  function sameFixedRowTail(t1: IRowTail, t2: IRowTail): boolean {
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

  function constrainSchemaSub(
    s1Raw: ISchema,
    s2Raw: ISchema,
    allowWidthForget: boolean,
    loc: Loc,
    entryKind: 'column' | 'field' = 'column'
  ): void {
    const s1 = normalizeISchema(s1Raw);
    const s2 = normalizeISchema(s2Raw);
    if (s2.ordered && !s1.ordered) {
      throw new StaticCompileError('type-error', 'Expected an OrderedTable, got an unordered Table', loc);
    }

    const s1Entries = [...s1.entries];
    let curTail1 = s1.tail;

    if (s2.ordered) {
      while (s1Entries.length < s2.entries.length && curTail1.tag === 'ruvar' && curTail1.generalizedParamId === undefined) {
        const nextE2 = s2.entries[s1Entries.length];
        for (const av of curTail1.avoid) requireKeyApart(nextE2.key, av, loc);
        const freshFieldTy = freshUVar(curTail1.level);
        const nextR = freshRUVar(curTail1.level, [...curTail1.avoid, nextE2.key]);
        curTail1.linkSchema = {
          entries: [{ key: nextE2.key, ty: freshFieldTy }],
          tail: nextR,
          ordered: false,
        };
        s1Entries.push({ key: derefKey(nextE2.key), ty: freshFieldTy });
        curTail1 = nextR;
      }
      if (s1Entries.length < s2.entries.length) {
        throw new StaticCompileError(
          'missing-column',
          `Schema has ${s1Entries.length} column(s), expected at least ${s2.entries.length}`,
          loc
        );
      }
      for (let i = 0; i < s2.entries.length; i++) {
        unifyKey(s1Entries[i].key, s2.entries[i].key, loc);
        constrainFieldSub(s1Entries[i].ty, s2.entries[i].ty, allowWidthForget, loc);
      }
      const unmatchedOrdered = s1Entries.slice(s2.entries.length);
      constrainSchemaTailSub(unmatchedOrdered, curTail1, s2.tail, allowWidthForget, loc, entryKind);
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
              unifyKey(k1, k2, loc);
              break;
            }
          }
        }
      }
      if (foundIdx >= 0) {
        matchedS1[foundIdx] = 1;
        constrainFieldSub(s1Entries[foundIdx].ty, e2.ty, allowWidthForget, loc);
      } else if (curTail1.tag === 'ruvar' && curTail1.generalizedParamId === undefined) {
        for (const av of curTail1.avoid) requireKeyApart(k2, av, loc);
        const freshFieldTy = freshUVar(curTail1.level);
        const nextR = freshRUVar(curTail1.level, [...curTail1.avoid, k2]);
        curTail1.linkSchema = {
          entries: [{ key: k2, ty: freshFieldTy }],
          tail: nextR,
          ordered: false,
        };
        curTail1 = nextR;
        constrainFieldSub(freshFieldTy, e2.ty, allowWidthForget, loc);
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
        throw new StaticCompileError(
          'missing-column',
          `Missing required column ${formatIColKey(k2)}${hintStr}${availSuffix}`,
          loc
        );
      }
    }

    const unmatchedUnordered: ISchemaEntry[] = [];
    for (let i = 0; i < s1Entries.length; i++) {
      if (!matchedS1[i]) unmatchedUnordered.push(s1Entries[i]);
    }
    constrainSchemaTailSub(unmatchedUnordered, curTail1, s2.tail, allowWidthForget, loc, entryKind);
  }

  function constrainSchemaTailSub(
    unmatchedS1: readonly ISchemaEntry[],
    tail1Raw: IRowTail,
    tail2Raw: IRowTail,
    allowWidthForget: boolean,
    loc: Loc,
    entryKind: 'column' | 'field' = 'column'
  ): void {
    const norm1 = normalizeISchema({ entries: unmatchedS1, tail: tail1Raw, ordered: false });
    const norm2 = normalizeISchema({ entries: [], tail: tail2Raw, ordered: false });
    if (norm2.entries.length > 0) {
      constrainSchemaSub(norm1, norm2, allowWidthForget, loc, entryKind);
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
              d.params.some((p) => ruvarOccursInITy(ruvarId, p, seenMu)) ||
              ruvarOccursInITy(ruvarId, d.ret, seenMu)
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
        throw new StaticCompileError('type-error', 'Cannot construct infinite recursive row schema', loc);
      }
      let chosenEntries: ISchemaEntry[];
      if (allowWidthForget) {
        chosenEntries = extra1.filter(
          (e) => t2.avoid.every((av) => canKeysBeApart(e.key, av)) && !ruvarOccursInITy(t2.id, e.ty)
        );
      } else {
        if (extra1.some((e) => ruvarOccursInITy(t2.id, e.ty))) {
          throw new StaticCompileError('type-error', 'Cannot construct infinite recursive row schema', loc);
        }
        chosenEntries = [...extra1];
      }
      let chosenTail: IRowTail = t1;
      if (allowWidthForget && t1.tag === 'slush') {
        chosenTail = { tag: 'closed' };
      } else if (chosenTail.tag === 'slush' && ruvarOccursInITy(t2.id, chosenTail.ty)) {
        throw new StaticCompileError('type-error', 'Cannot construct infinite recursive row schema', loc);
      }
      const candidate: ISchema = { entries: chosenEntries, tail: chosenTail, ordered: false };
      for (const av of t2.avoid) {
        requireKeyApartFromSchema(av, candidate, loc);
      }
      if (chosenTail.tag === 'ruvar' && chosenTail.generalizedParamId === undefined && chosenTail.level > t2.level) {
        chosenTail.level = t2.level;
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
        throw new StaticCompileError(
          'extra-column',
          `Unexpected extra column ${formatIColKey(extra1[0].key)} for closed schema`,
          loc
        );
      }
      if (t1.tag === 'closed') return;
      if (t1.tag === 'ruvar' && t1.generalizedParamId === undefined) {
        t1.linkSchema = { entries: [], tail: { tag: 'closed' }, ordered: false };
        return;
      }
      throw new StaticCompileError('type-error', 'Expected closed schema, got open schema', loc);
    }

    if (t2.tag === 'slush') {
      for (const ex of extra1) {
        constrainSub(ex.ty, t2.ty, loc);
      }
      if (t1.tag === 'closed') return;
      if (t1.tag === 'slush') {
        constrainSub(t1.ty, t2.ty, loc);
        return;
      }
      if (deref(t2.ty).tag === 'top') return;
      if (t1.tag === 'ruvar' && t1.generalizedParamId === undefined) {
        t1.linkSchema = { entries: [], tail: { tag: 'closed' }, ordered: false };
        return;
      }
      throw new StaticCompileError('type-error', 'Open row variable does not subtype typed slush schema', loc);
    }

    if (extra1.length === 0) {
      if (sameFixedRowTail(t1, t2)) return;
      if (t1.tag === 'ruvar' && t1.generalizedParamId === undefined) {
        t1.linkSchema = { entries: [], tail: t2, ordered: false };
        return;
      }
    } else if (allowWidthForget && sameFixedRowTail(t1, t2)) {
      return;
    }
    throw new StaticCompileError('type-error', 'Incompatible row variable tails', loc);
  }

  function constrainSub(s: ITy, t: ITy, loc: Loc): void {
    const ds = deref(s);
    const dt = deref(t);
    if (ds === dt) return;
    if (dt.tag === 'top') return;
    if (ds.tag === 'bot') return;
    if (ds.tag === 'sing_str') {
      if (dt.tag === 'str') return;
      if (dt.tag === 'sing_str') {
        unifyKey(ds.key, dt.key, loc);
        return;
      }
    }
    if (ds.tag === 'skolem' && dt.tag === 'skolem' && ds.id === dt.id) return;
    if (ds.tag === 'imu_obj' && dt.tag === 'imu_obj') {
      if (ds.paramId === dt.paramId) return;
      const pairKey = `mu:${ds.paramId}<:mu:${dt.paramId}`;
      if (activeMuSubStack.has(pairKey)) return;
      activeMuSubStack.add(pairKey);
      try {
        constrainSub(ityRecord(ds.fields), ityRecord(dt.fields), loc);
      } finally {
        activeMuSubStack.delete(pairKey);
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
          constrainSub(dt.params[i], ds.params[i], loc);
        }
      }
      for (let i = 0; i < ds.params.length; i++) {
        if (!keyIdx.has(i)) {
          constrainSub(dt.params[i], ds.params[i], loc);
        }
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
      const keyIdx = new Set<number>();
      for (let i = 0; i < ds.params.length; i++) {
        if (deref(ds.params[i]).tag === 'sing_str' || deref(dt.params[i]).tag === 'sing_str') {
          keyIdx.add(i);
          constrainSub(dt.params[i], ds.params[i], loc);
        }
      }
      constrainSub(dt.selfTy, ds.selfTy, loc);
      for (let i = 0; i < ds.params.length; i++) {
        if (!keyIdx.has(i)) {
          constrainSub(dt.params[i], ds.params[i], loc);
        }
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
        else if (hasActiveUVar(ds.args[i].ty) || hasActiveUVar(dt.args[i].ty)) {
          unify(ds.args[i].ty, dt.args[i].ty, loc);
        } else {
          constrainSub(ds.args[i].ty, dt.args[i].ty, loc);
          constrainSub(dt.args[i].ty, ds.args[i].ty, loc);
        }
      }
      return;
    }
    if (ds.tag === 'ref' && dt.tag === 'ref') {
      if (hasActiveUVar(ds.ty) || hasActiveUVar(dt.ty)) {
        unify(ds.ty, dt.ty, loc);
      } else {
        constrainSub(ds.ty, dt.ty, loc);
        constrainSub(dt.ty, ds.ty, loc);
      }
      return;
    }
    if (ds.tag === 'raw_array' && dt.tag === 'raw_array') {
      if (hasActiveUVar(ds.ty) || hasActiveUVar(dt.ty)) {
        unify(ds.ty, dt.ty, loc);
      } else {
        constrainSub(ds.ty, dt.ty, loc);
        constrainSub(dt.ty, ds.ty, loc);
      }
      return;
    }
    if (ds.tag === 'imu_obj' && (dt.tag === 'record' || dt.tag === 'open_rec')) {
      const pairKey = `mu:${ds.paramId}<:${getMuSubNodeId(dt)}`;
      if (activeMuSubStack.has(pairKey)) {
        throw new StaticTypeError('Infinite recursive subtype constraint', loc);
      }
      activeMuSubStack.add(pairKey);
      try {
        constrainSub(ityRecord(ds.fields), dt, loc);
      } finally {
        activeMuSubStack.delete(pairKey);
      }
      return;
    }
    if (ds.tag === 'mu_db' && (dt.tag === 'record' || dt.tag === 'open_rec')) {
      const pairKey = `mudb:${getMuSubNodeId(ds)}<:${getMuSubNodeId(dt)}`;
      if (activeMuSubStack.has(pairKey)) {
        throw new StaticTypeError('Infinite recursive subtype constraint', loc);
      }
      activeMuSubStack.add(pairKey);
      try {
        constrainSub(substITyDb0(ds, ds.body, 0), dt, loc);
      } finally {
        activeMuSubStack.delete(pairKey);
      }
      return;
    }
    if ((ds.tag === 'record' || ds.tag === 'open_rec') && dt.tag === 'imu_obj') {
      const pairKey = `${getMuSubNodeId(ds)}<:mu:${dt.paramId}`;
      if (activeMuSubStack.has(pairKey)) {
        throw new StaticTypeError('Infinite recursive subtype constraint', loc);
      }
      activeMuSubStack.add(pairKey);
      try {
        constrainSub(ds, ityRecord(dt.fields), loc);
      } finally {
        activeMuSubStack.delete(pairKey);
      }
      return;
    }
    if ((ds.tag === 'record' || ds.tag === 'open_rec') && dt.tag === 'mu_db') {
      const pairKey = `${getMuSubNodeId(ds)}<:mudb:${getMuSubNodeId(dt)}`;
      if (activeMuSubStack.has(pairKey)) {
        throw new StaticTypeError('Infinite recursive subtype constraint', loc);
      }
      activeMuSubStack.add(pairKey);
      try {
        constrainSub(ds, substITyDb0(dt, dt.body, 0), loc);
      } finally {
        activeMuSubStack.delete(pairKey);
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
        constrainFieldSub(sf.ty, tf.ty, true, loc, ds);
      }
      return;
    }
    if (ds.tag === 'record' && dt.tag === 'open_rec') {
      const recAsEntries: ISchemaEntry[] = ds.fields.map((f) => {
        const df = deref(f.ty);
        if (df.tag === 'meth') {
          constrainSub(ds, df.selfTy, loc);
          return { key: iklit(f.name), ty: ityArrow(df.params, df.ret, df.isPolyMeth) };
        }
        return { key: iklit(f.name), ty: f.ty };
      });
      constrainSchemaSub(
        { entries: recAsEntries, tail: { tag: 'closed' }, ordered: false },
        { ...dt.schema, ordered: false },
        true,
        loc,
        'field'
      );
      return;
    }
    if (ds.tag === 'open_rec' && dt.tag === 'record') {
      constrainSchemaSub(
        { ...ds.schema, ordered: false },
        { entries: dt.fields.map((f) => ({ key: iklit(f.name), ty: f.ty })), tail: { tag: 'closed' }, ordered: false },
        true,
        loc,
        'field'
      );
      return;
    }
    if (ds.tag === 'open_rec' && dt.tag === 'open_rec') {
      constrainSchemaSub({ ...ds.schema, ordered: false }, { ...dt.schema, ordered: false }, true, loc, 'field');
      return;
    }
    if (ds.tag === 'table' && dt.tag === 'table') {
      constrainSchemaSub(ds.schema, dt.schema, false, loc);
      return;
    }
    if (ds.tag === 'row' && dt.tag === 'row') {
      constrainSchemaSub({ ...ds.schema, ordered: false }, { ...dt.schema, ordered: false }, false, loc);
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
    if (ds.tag === 'sing_str' && dt.tag === 'uvar' && dt.generalizedParamId === undefined) {
      unify(ityStr, dt, loc);
      return;
    }
    if (
      (ds.tag === 'record' || ds.tag === 'open_rec' || ds.tag === 'imu_obj' || ds.tag === 'mu_db') &&
      dt.tag === 'uvar' &&
      dt.generalizedParamId === undefined &&
      dt.deferredDotFields !== undefined &&
      dt.deferredExtends === undefined
    ) {
      const recFields = Array.from(dt.deferredDotFields.entries()).map(([name, info]) => ({ name, ty: info.ty }));
      dt.deferredDotFields = undefined;
      const targetRec = ityRecord(recFields);
      unify(dt, targetRec, loc);
      constrainSub(ds, targetRec, loc);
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
    const allStacks = makeAllSkolemsZonkStacks();
    const cs = zonkTy(ds, allStacks);
    const ct = zonkTy(dt, allStacks);
    if (!isSubtype(cs, ct)) {
      throw new StaticTypeError(formatTypeMismatchMsg(ct, cs), loc);
    }
  }

  function joinInferTypes(a: ITy, b: ITy, loc: Loc): ITy {
    const da = deref(a);
    const db = deref(b);
    if (da === db) return da;
    if (da.tag === 'bot') return db;
    if (db.tag === 'bot') return da;
    if (da.tag === 'top' || db.tag === 'top') return ityTop;
    if (da.tag === 'sing_str' && db.tag === 'sing_str') {
      return iColKeySame(da.key, db.key) ? da : ityStr;
    }
    if ((da.tag === 'sing_str' && db.tag === 'str') || (da.tag === 'str' && db.tag === 'sing_str')) {
      return ityStr;
    }
    if (da.tag === 'skolem' && db.tag === 'skolem' && da.id === db.id) return da;
    if (da.tag === 'imu_obj' && db.tag === 'imu_obj' && da.paramId === db.paramId) return da;
    if (da.tag === 'ref' && db.tag === 'ref' && (hasActiveUVar(da.ty) || hasActiveUVar(db.ty))) {
      unify(da.ty, db.ty, loc);
      return ityRef(deref(da.ty));
    }
    if (da.tag === 'raw_array' && db.tag === 'raw_array' && (hasActiveUVar(da.ty) || hasActiveUVar(db.ty))) {
      unify(da.ty, db.ty, loc);
      return ityRawArray(deref(da.ty));
    }
    if (da.tag === 'data' && db.tag === 'data' && da.adtId === db.adtId && da.args.length === db.args.length) {
      if (hasActiveUVar(da) || hasActiveUVar(db) || da.args.every((ag) => ag.variance === 'cov' || ag.variance === 'bivar')) {
        const joinedArgs: IDataArg[] = [];
        for (let i = 0; i < da.args.length; i++) {
          const v = da.args[i].variance;
          if (v === 'cov' || v === 'bivar') {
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
      if (da.tag === 'open_rec' && (db.tag === 'record' || db.tag === 'imu_obj' || db.tag === 'mu_db')) {
        constrainSub(db, da, loc);
        return deref(da);
      }
      if (db.tag === 'open_rec' && (da.tag === 'record' || da.tag === 'imu_obj' || da.tag === 'mu_db')) {
        constrainSub(da, db, loc);
        return deref(db);
      }
      unify(da, db, loc);
      return deref(da);
    }
    const allStacks = makeAllSkolemsZonkStacks();
    const ca = zonkTy(da, allStacks);
    const cb = zonkTy(db, allStacks);
    if (isSubtype(ca, cb)) return db;
    if (isSubtype(cb, ca)) return da;
    return ityUnion(da, db);
  }

  let activeFormatTypesMap: ReadonlyMap<string, TypeBinding> | undefined = undefined;

  function collectInScopeUnionAliasesFromTypes(
    typesMap: ReadonlyMap<string, TypeBinding> | undefined
  ): { readonly name: string; readonly ity: ITy; readonly closedTy: Ty }[] {
    if (!typesMap || typesMap.size === 0) return [];
    const allStacks = makeAllSkolemsZonkStacks();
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

  function buildFormatUnionAliasesForTypes(
    typesMap: ReadonlyMap<string, TypeBinding> | undefined
  ): SurfaceUnionAlias[] {
    const entries = collectInScopeUnionAliasesFromTypes(typesMap);
    if (entries.length === 0) return [];
    const out: SurfaceUnionAlias[] = [];
    for (const ent of entries) {
      const leafKey = computeUnionLeafKey(ent.closedTy, adts);
      if (leafKey !== undefined) {
        out.push({ name: ent.name, leafKey });
      }
    }
    return out;
  }

  function closedTyContainsUnion(t: Ty): boolean {
    switch (t.tag) {
      case 'union':
        return true;
      case 'data':
        return t.args.some((a) => (a.variance === 'cov' || a.variance === 'bivar') && closedTyContainsUnion(a.ty));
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

  function ityMentionsImuParam(t0: ITy, targetParamId: number, seen = new Set<number>()): boolean {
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
          t.params.some((p) => ityMentionsImuParam(p, targetParamId, seen)) ||
          ityMentionsImuParam(t.ret, targetParamId, seen)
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
      case 'union':
        return ityMentionsImuParam(t.left, targetParamId, seen) || ityMentionsImuParam(t.right, targetParamId, seen);
      default:
        return false;
    }
  }

  function extractErasedRecordFieldsForJoin(t0: ITy): Map<string, ITy> | undefined {
    const t = deref(t0);
    if (t.tag === 'record') {
      const m = new Map<string, ITy>();
      for (const f of t.fields) {
        const df = deref(f.ty);
        m.set(f.name, df.tag === 'meth' ? ityArrow(df.params, df.ret, df.isPolyMeth) : df);
      }
      return m;
    }
    if (t.tag === 'imu_obj') {
      const m = new Map<string, ITy>();
      for (const f of t.fields) {
        const df = deref(f.ty);
        const erased = df.tag === 'meth' ? ityArrow(df.params, df.ret, df.isPolyMeth) : df;
        if (!ityMentionsImuParam(erased, t.paramId)) {
          m.set(f.name, erased);
        }
      }
      return m;
    }
    if (t.tag === 'mu_db') {
      const unf = deref(substITyDb0(t, t.body, 0));
      if (unf.tag === 'record') {
        const m = new Map<string, ITy>();
        for (const f of unf.fields) {
          const df = deref(f.ty);
          const erased = df.tag === 'meth' ? ityArrow(df.params, df.ret, df.isPolyMeth) : df;
          m.set(f.name, erased);
        }
        return m;
      }
    }
    return undefined;
  }

  function joinSurfaceBranchList(
    items: readonly { readonly ty: ITy; readonly loc: Loc }[],
    scope: ScopeEnv,
    expectedTy: ITy | undefined,
    fallbackLoc: Loc
  ): ITy {
    if (items.length === 0) return expectedTy ?? ityBot;
    const alts: { ity: ITy; loc: Loc }[] = [];
    const allStacks = makeAllSkolemsZonkStacks();

    for (const item of items) {
      const dn = deref(item.ty);
      if (dn.tag === 'bot') continue;
      if (dn.tag === 'top') {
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
          merged = true;
          break;
        }
        if (da.tag === 'sing_str' && dn.tag === 'sing_str') {
          alts[ai].ity = iColKeySame(da.key, dn.key) ? da : ityStr;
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
          unify(da.ty, dn.ty, item.loc);
          alts[ai].ity = ityRef(deref(da.ty));
          merged = true;
          break;
        }
        if (da.tag === 'raw_array' && dn.tag === 'raw_array' && (hasActiveUVar(da.ty) || hasActiveUVar(dn.ty))) {
          unify(da.ty, dn.ty, item.loc);
          alts[ai].ity = ityRawArray(deref(da.ty));
          merged = true;
          break;
        }
        if (da.tag === 'data' && dn.tag === 'data' && da.adtId === dn.adtId && da.args.length === dn.args.length) {
          if (hasActiveUVar(da) || hasActiveUVar(dn) || da.args.every((ag) => ag.variance === 'cov' || ag.variance === 'bivar')) {
            const canTryPure = !hasActiveUVar(da) && !hasActiveUVar(dn);
            let adtJoinFailed = false;
            const joinedArgs: IDataArg[] = [];
            try {
              for (let k = 0; k < da.args.length; k++) {
                const v = da.args[k].variance;
                if (v === 'cov' || v === 'bivar') {
                  joinedArgs.push({
                    variance: v,
                    ty: joinSurfaceBranchList(
                      [
                        { ty: da.args[k].ty, loc: alts[ai].loc },
                        { ty: dn.args[k].ty, loc: item.loc },
                      ],
                      scope,
                      undefined,
                      item.loc
                    ),
                  });
                } else {
                  unify(da.args[k].ty, dn.args[k].ty, item.loc);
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
                const jTy = joinSurfaceBranchList(
                  [
                    { ty: fa, loc: alts[ai].loc },
                    { ty: fn, loc: item.loc },
                  ],
                  scope,
                  undefined,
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
              const candRec = ityRecord(joinedFields);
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
        if (alts.length === 1 && (hasActiveUVar(da) || hasActiveUVar(dn))) {
          if (da.tag === 'open_rec' && (dn.tag === 'record' || dn.tag === 'imu_obj' || dn.tag === 'mu_db')) {
            constrainSub(dn, da, item.loc);
            alts[ai].ity = deref(da);
          } else if (dn.tag === 'open_rec' && (da.tag === 'record' || da.tag === 'imu_obj' || da.tag === 'mu_db')) {
            constrainSub(da, dn, item.loc);
            alts[ai].ity = deref(dn);
          } else {
            unify(da, dn, item.loc);
            alts[ai].ity = deref(da);
          }
          merged = true;
          break;
        }
        if (!hasActiveUVar(da) && !hasActiveUVar(dn)) {
          const ca = zonkTy(da, allStacks);
          const cn = zonkTy(dn, allStacks);
          if (isSubtype(cn, ca)) {
            merged = true;
            break;
          }
          if (isSubtype(ca, cn)) {
            alts[ai] = { ity: dn, loc: item.loc };
            for (let rj = alts.length - 1; rj >= 0; rj--) {
              if (rj === ai) continue;
              const dr = deref(alts[rj].ity);
              if (!hasActiveUVar(dr) && isSubtype(zonkTy(dr, allStacks), cn)) {
                alts.splice(rj, 1);
                if (rj < ai) ai--;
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

    if (alts.length === 0) return expectedTy ?? ityBot;
    if (alts.length === 1) return deref(alts[0].ity);

    if (alts.some((a) => hasActiveUVar(a.ity))) {
      let acc = alts[0].ity;
      for (let i = 1; i < alts.length; i++) {
        unify(acc, alts[i].ity, alts[i].loc);
        acc = deref(acc);
      }
      return acc;
    }

    const closedAlts = alts.map((a) => zonkTy(deref(a.ity), allStacks));
    const uClosed = closedAlts.reduce((acc, cur) => tyUnion(acc, cur));

    if (expectedTy !== undefined && !hasActiveUVar(expectedTy)) {
      const ce = zonkTy(deref(expectedTy), allStacks);
      if (isSubtype(uClosed, ce)) {
        return deref(expectedTy);
      }
    }

    const inScopeAliases = collectInScopeUnionAliasesFromTypes(scope.types);
    for (const cand of inScopeAliases) {
      if (isSubtype(uClosed, cand.closedTy) && isSubtype(cand.closedTy, uClosed)) {
        return cand.ity;
      }
    }

    const firstClosed = closedAlts[0].tag === 'sing-str' ? tyStr : closedAlts[0];
    throw new StaticTypeError(
      formatTypeMismatchMsg(firstClosed, closedAlts[1], scope),
      alts[1].loc ?? fallbackLoc
    );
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
  ): TypeBinding | 'Union' | 'Table' | 'OrderedTable' | 'Row' | 'Ref' | 'RawArray' | undefined {
    if (A.isAName(ann)) {
      const nm = ann.id.toname();
      if (scope.typeParams.has(nm)) return undefined;
      const tb = scope.types.get(nm);
      if (tb !== undefined) return tb;
      if (nm === 'Union') return 'Union';
      if (nm === 'Table') return 'Table';
      if (nm === 'OrderedTable') return 'OrderedTable';
      if (nm === 'Row') return 'Row';
      if (nm === 'Ref') return 'Ref';
      if (nm === 'RawArray') return 'RawArray';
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

  function resolveSchemaAnn(
    recAnn: A.Ann,
    ordered: boolean,
    scope: ScopeEnv,
    level: number,
    ctxForPred: readonly LocalEntry[],
    allowBareAdtWildcards: boolean,
    loc: Loc
  ): ISchema {
    if (!A.isARecord(recAnn)) {
      throw new StaticCompileError('type-error', 'Schema type argument must be a record/row specification { ... }', loc);
    }
    const entries: ISchemaEntry[] = [];
    const seenLits = new Set<string>();
    for (const f of recAnn.fields) {
      if (seenLits.has(f.name)) {
        throw new StaticCompileError('duplicate-column', `Duplicate column/field '${f.name}' in schema annotation`, f.l);
      }
      seenLits.add(f.name);
      const fTy = resolveAnn(f.ann, scope, level, ctxForPred, false, allowBareAdtWildcards);
      entries.push({ key: iklit(f.name), ty: fTy });
    }
    let tail: IRowTail = { tag: 'closed' };
    if (isARecordRow(recAnn)) {
      for (const kf of recAnn.keyFields) {
        const knm = kf.keyVar.toname();
        const tp = scope.typeParams.get(knm);
        if (!tp || tp.kind !== 'key') {
          throw new StaticCompileError('unbound-key-var', `Unbound or non-key type variable '${knm}' in [${knm}]`, kf.l);
        }
        const fTy = resolveAnn(kf.ann, scope, level, ctxForPred, false, allowBareAdtWildcards);
        entries.push({ key: { tag: 'kskolem', id: tp.id, name: tp.name }, ty: fTy });
      }
      if (recAnn.rowTail !== undefined) {
        if (ordered) {
          throw new StaticCompileError('type-error', 'OrderedTable schema must be closed (cannot have a row tail)', recAnn.l);
        }
        if (recAnn.rowTail.kind === 'slush') {
          const slushTy = recAnn.rowTail.ty
            ? resolveAnn(recAnn.rowTail.ty, scope, level, ctxForPred, false, allowBareAdtWildcards)
            : ityTop;
          tail = { tag: 'slush', ty: slushTy };
        } else {
          const rAnn = recAnn.rowTail.ann;
          if (!A.isAName(rAnn) && !A.isATypeVar(rAnn)) {
            throw new StaticCompileError('type-error', 'Row tail variable after | must be a row type parameter', A.annLoc(rAnn));
          }
          const rnm = rAnn.id.toname();
          const tp = scope.typeParams.get(rnm);
          if (!tp || tp.kind !== 'row') {
            throw new StaticCompileError('unbound-row-var', `Unbound or non-row type variable '${rnm}' after |`, rAnn.l);
          }
          tail = { tag: 'rskolem', id: tp.id, name: tp.name };
        }
      }
    }

    for (let i = 0; i < entries.length; i++) {
      for (let j = i + 1; j < entries.length; j++) {
        requireKeyApart(entries[i].key, entries[j].key, recAnn.l);
      }
      if (tail.tag === 'rskolem') {
        rowAvoidConstraints.push({ rowId: tail.id, key: entries[i].key, loc: recAnn.l });
      }
    }

    return { entries, tail, ordered };
  }

  function resolveTypeParamRef(tp: TypeParamBinding, loc: Loc): ITy {
    if (tp.kind === 'ty') return { tag: 'skolem', id: tp.id, name: tp.name };
    if (tp.kind === 'key') return itySingStr({ tag: 'kskolem', id: tp.id, name: tp.name });
    throw new StaticCompileError(
      'type-error',
      `Row variable '${tp.name}' can only appear in a schema tail '| ${tp.name}'`,
      loc
    );
  }

  function instantiateTypeAlias(
    tb: Extract<TypeBinding, { kind: 'alias' }>,
    explicitArgs: readonly ITy[] | undefined,
    allowWildcards: boolean,
    level: number,
    loc: Loc
  ): ITy {
    if (tb.binders.length === 0) {
      if (explicitArgs && explicitArgs.length > 0) {
        throw new StaticTypeError(`Type expects 0 type arguments, got ${explicitArgs.length}`, loc);
      }
      return tb.body;
    }
    if (!explicitArgs) {
      if (!allowWildcards) {
        throw new StaticTypeError(`Type expects ${tb.binders.length} type argument(s)`, loc);
      }
      return instantiateScheme({ binders: tb.binders, bodyTy: tb.body }, level, undefined, loc).ty;
    }
    return instantiateScheme({ binders: tb.binders, bodyTy: tb.body }, level, explicitArgs, loc).ty;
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
    const uAnn: unknown = ann;
    if (isASingStr(uAnn)) {
      return itySingStr(iklit(uAnn.value));
    }
    if (A.isATypeVar(ann)) {
      const nm = ann.id.toname();
      const tp = scope.typeParams.get(nm);
      if (tp !== undefined) return resolveTypeParamRef(tp, ann.l);
      throw new StaticTypeError(`Unbound type variable '${nm}'`, ann.l);
    }
    if (A.isAName(ann)) {
      const nm = ann.id.toname();
      const tp = scope.typeParams.get(nm);
      if (tp !== undefined) return resolveTypeParamRef(tp, ann.l);
      const tb = scope.types.get(nm);
      if (tb !== undefined) {
        if (tb.kind === 'alias') {
          return instantiateTypeAlias(tb, undefined, allowBareAdtWildcards, level, ann.l);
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
      if (nm === 'OrderedTable') {
        throw new StaticCompileError('type-error', "OrderedTable requires a schema argument 'OrderedTable<{ ... }>'", ann.l);
      }
      if (nm === 'Ref' || nm === 'RawArray') {
        if (allowBareAdtWildcards) {
          const w = freshUVar(level);
          return nm === 'Ref' ? ityRef(w) : ityRawArray(w);
        }
        return nm === 'Ref' ? ityRef(ityTop) : ityRawArray(ityTop);
      }
      const builtinTy = BUILTIN_TYPE_NAMES.get(nm);
      if (builtinTy !== undefined) return tyToITy(builtinTy);
      throw new StaticTypeError(`Unknown type '${nm}'`, ann.l);
    }
    if (A.isADot(ann)) {
      const tb = resolveTypeTarget(ann, scope);
      if (
        !tb ||
        tb === 'Union' ||
        tb === 'Table' ||
        tb === 'OrderedTable' ||
        tb === 'Row' ||
        tb === 'Ref' ||
        tb === 'RawArray'
      ) {
        throw new StaticTypeError(`Unknown qualified type '${ann.obj.toname()}.${ann.field}'`, ann.l);
      }
      if (tb.kind === 'alias') {
        return instantiateTypeAlias(tb, undefined, allowBareAdtWildcards, level, ann.l);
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
      if (target === 'Table' || target === 'OrderedTable' || target === 'Row') {
        if (ann.args.length !== 1) {
          throw new StaticCompileError('type-error', `${target}<...> expects exactly 1 schema argument`, ann.l);
        }
        const isOrd = target === 'OrderedTable';
        const sch = resolveSchemaAnn(ann.args[0], isOrd, scope, level, ctxForPred, allowBareAdtWildcards, ann.l);
        return target === 'Row' ? ityRow(sch) : ityTable(sch);
      }
      if (target === 'Ref' || target === 'RawArray') {
        if (ann.args.length !== 1) {
          throw new StaticTypeError(`Type '${target}' expects 1 type argument, got ${ann.args.length}`, ann.l);
        }
        const elem = resolveAnn(ann.args[0], scope, level, ctxForPred, false, allowBareAdtWildcards);
        return target === 'Ref' ? ityRef(elem) : ityRawArray(elem);
      }
      if (target !== undefined) {
        const resolvedArgs = ann.args.map((a) =>
          resolveAnn(a, scope, level, ctxForPred, false, allowBareAdtWildcards)
        );
        if (target.kind === 'alias') {
          return instantiateTypeAlias(target, resolvedArgs, false, level, ann.l);
        }
        const meta = adts[target.adtId];
        if (ann.args.length !== meta.paramIds.length) {
          throw new StaticTypeError(
            `Type '${meta.name}' expects ${meta.paramIds.length} type argument(s), got ${ann.args.length}`,
            ann.l
          );
        }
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
    if (isARecordRow(ann)) {
      const sch = resolveSchemaAnn(ann, false, scope, level, ctxForPred, allowBareAdtWildcards, ann.l);
      return ityOpenRec(sch);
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

  function withPolyTypeParams(
    params: readonly A.Name[],
    scope: ScopeEnv,
    kinds?: readonly ('ty' | 'key' | 'row')[]
  ): { nextScope: ScopeEnv; binders: IPolyBinder[]; paramIds: number[] } {
    if (params.length === 0) return { nextScope: scope, binders: [], paramIds: [] };
    const nextMap = new Map(scope.typeParams);
    const seen = new Set<string>();
    const binders: IPolyBinder[] = [];
    const paramIds: number[] = [];
    for (let i = 0; i < params.length; i++) {
      const p = params[i];
      const nm = p.toname();
      if (seen.has(nm)) {
        throw new StaticTypeError(`Duplicate type parameter '${nm}'`, (p as any).l ?? dummyLoc);
      }
      seen.add(nm);
      const id = freshSkolemId();
      const knd = kinds ? kinds[i] : 'ty';
      paramIds.push(id);
      nextMap.set(nm, { kind: knd, id, name: nm });
      if (knd === 'ty') binders.push({ kind: 'ty', id, name: nm });
      else if (knd === 'key') binders.push({ kind: 'key', id, name: nm, avoid: [] });
      else binders.push({ kind: 'row', id, name: nm, avoid: [] });
    }
    return {
      nextScope: {
        values: scope.values,
        types: scope.types,
        typeParams: nextMap,
        modules: scope.modules,
      },
      binders,
      paramIds,
    };
  }

  function withTypeParams(params: readonly A.Name[], scope: ScopeEnv): { nextScope: ScopeEnv; paramIds: number[] } {
    const res = withPolyTypeParams(params, scope);
    return { nextScope: res.nextScope, paramIds: res.paramIds };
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
          slotScheme: { binders: [], bodyTy: sourceTy },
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
            slotScheme: { binders: [], bodyTy: elemTy },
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
          slotScheme: { binders: [], bodyTy: elemTy },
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

  function exprCallsListOnlyMethodOnId(e: A.Expr, targetName: string): boolean {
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

  function buildCallableParams(
    args: readonly A.Bind[],
    scope: ScopeEnv,
    level: number,
    outerCtx: readonly LocalEntry[],
    expectedParamTys?: readonly ITy[],
    bodyAst?: A.Expr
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
      let pTy = resolvePatternType(arg, scope, level, [...baseParamEntries, ...outerCtx], exp);
      if (
        exp === undefined &&
        bodyAst !== undefined &&
        A.isSBind(arg) &&
        !A.isSUnderscore(arg.id) &&
        A.isAName(arg.ann) &&
        arg.ann.id.toname() === 'Row' &&
        !scope.typeParams.has('Row') &&
        !scope.types.has('Row') &&
        opts?.noPrelude !== true &&
        exprHasLiteralRowLookupAndNoDynamic(bodyAst, arg.id.toname())
      ) {
        pTy = ityRow({ entries: [], tail: freshRUVar(level), ordered: false });
      }
      if (
        exp === undefined &&
        bodyAst !== undefined &&
        A.isSBind(arg) &&
        A.isABlank(arg.ann) &&
        !A.isSUnderscore(arg.id)
      ) {
        const paramName = arg.id.toname();
        if (exprUsesAsTableOnId(bodyAst, paramName)) {
          unify(pTy, ityTable({ entries: [], tail: freshRUVar(level), ordered: false }), arg.l);
          pTy = deref(pTy);
        } else if (exprCallsListOnlyMethodOnId(bodyAst, paramName)) {
          for (let ai = 0; ai < adts.length; ai++) {
            if (adts[ai].name === 'List' && adts[ai].paramIds.length === 1) {
              unify(pTy, makeAdtITy(ai, [freshUVar(level)]), arg.l);
              pTy = deref(pTy);
              break;
            }
          }
        }
      }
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
          scheme: { binders: [], bodyTy: pTy },
          shadowedInFrame: false,
        });
      } else {
        baseParamEntries.push({
          name: null,
          scheme: { binders: [], bodyTy: pTy },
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
  ): {
    idx: number;
    scheme: PolyScheme;
    recSelfSig?: { binders: IPolyBinder[]; bodyTy: ITy };
    ctorOrigin?: { readonly modName: string; readonly exportName: string };
    refKind?: 'var' | 'forward' | 'letrec-uninit';
  } | undefined {
    for (let i = 0; i < ctx.length; i++) {
      if (!ctx[i].shadowedInFrame && ctx[i].name === name) {
        return {
          idx: i,
          scheme: ctx[i].scheme,
          recSelfSig: ctx[i].recSelfSig,
          ctorOrigin: ctx[i].ctorOrigin,
          refKind: ctx[i].refKind,
        };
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
    for (const dd of deferredDotNodes) {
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
    for (const de of deferredExtendNodes) {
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
    for (const dpd of deferredPolyDotNodes) {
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
    for (const buv of pendingBlankAdtUVars) {
      const d = deref(buv);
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
  ): IPolyBinder[] {
    const protectedTyIds = collectOverloadProtectedIds();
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
        const uv = allUVars[id];
        if (uv.link === undefined && uv.generalizedParamId === undefined && uv.level > outerLevel && uv.upperBounds.length === 0) {
          uv.link = ityTop;
        }
      }
    }
    for (const id of cov) {
      if (!contra.has(id) && !protectedTyIds.has(id)) {
        const uv = allUVars[id];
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
        const pid = freshSkolemId();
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
        const pid = freshSkolemId();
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
        const pid = freshSkolemId();
        rv.generalizedParamId = pid;
        genBinders.push({ kind: 'row', id: pid, avoid: [...rv.avoid] });
      }
    }

    return finalizeBindersAvoids(genBinders);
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
      if (df.tag === 'meth') return ityArrow(df.params, df.ret, df.isPolyMeth);
      return df;
    }
    if (d.tag === 'open_rec') {
      const ns = normalizeISchema(d.schema);
      const hit = ns.entries.find((e) => derefKey(e.key).tag === 'klit' && (derefKey(e.key) as Extract<IColKey, { tag: 'klit' }>).name === fieldName);
      if (!hit) return undefined;
      const df = deref(hit.ty);
      if (df.tag === 'meth') return ityArrow(df.params, df.ret, df.isPolyMeth);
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
    if (ref.kind === 'val') {
      if (ref.scheme && ref.scheme.binders.length > 0) {
        const base: IExpr = {
          tag: 'igvar',
          idx: ref.defIdx,
          ty: ref.ty,
          capturedArity: ref.scheme.binders.length,
          loc,
        };
        const { ty, polyArgs } = instantiateScheme(ref.scheme, level, explicitTyArgs, loc);
        return {
          iexpr: applyIPolyApps(base, polyArgs, ty, loc),
          ty,
        };
      }
      if (explicitTyArgs && explicitTyArgs.length > 0) {
        const base: IExpr = { tag: 'igvar', idx: ref.defIdx, ty: ref.ty, capturedArity: 0, loc };
        const inst = instantiateFieldForallIfNeeded(base, ref.ty, '<val>', explicitTyArgs, level, loc);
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
        const inst = instantiateFieldForallIfNeeded(derefIr, ref.elemTy, '<ref>', explicitTyArgs, level, loc);
        return { iexpr: inst.ir, ty: inst.ty };
      }
      return { iexpr: derefIr, ty: ref.elemTy };
    }
    const fullTy = wrapPolyBindersITy(ref.scheme.binders, ref.scheme.bodyTy);
    const base: IExpr = { tag: 'igvar', idx: ref.defIdx, ty: fullTy, capturedArity: ref.scheme.binders.length, loc };
    const { ty, polyArgs } = instantiateScheme(ref.scheme, level, explicitTyArgs, loc);
    return {
      iexpr: applyIPolyApps(base, polyArgs, ty, loc),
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
    if (explicitMethodTyArgs && explicitMethodTyArgs.length !== mInfo.methodBinders.length) {
      throw new StaticTypeError(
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
        if (d.tag === 'meth') return visit(d.selfTy) || d.params.some(visit) || visit(d.ret);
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
        const uv = freshUVar(level);
        constrainSub(adtArgs[i].ty, uv, loc);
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
        const pa = explicitITyToPolyArg(mb, explicitMethodTyArgs[surfIdx], maps, loc);
        allPolyArgs.push(pa);
        if (pa.kind === 'ty') tyMap.set(mb.id, pa.ty);
        else if (pa.kind === 'key') keyMap.set(mb.id, pa.key);
        else rowMap.set(mb.id, pa.schema);
      } else if (mb.kind === 'ty') {
        const uv = freshUVar(level);
        tyMap.set(mb.id, uv);
        allPolyArgs.push({ kind: 'ty', ty: uv });
      } else if (mb.kind === 'key') {
        const instAvoid = mb.avoid.map((av) => substSkolemsColKey(maps, av));
        const kv = freshKUVar(level, instAvoid);
        keyMap.set(mb.id, kv);
        allPolyArgs.push({ kind: 'key', key: kv, avoid: instAvoid });
      } else {
        const instAvoid = mb.avoid.map((av) => substSkolemsColKey(maps, av));
        const rv = freshRUVar(level, instAvoid);
        const rSch: ISchema = { entries: [], tail: rv, ordered: false };
        rowMap.set(mb.id, rSch);
        allPolyArgs.push({ kind: 'row', schema: rSch, avoid: instAvoid });
      }
    }

    const instSelfAndParams = mInfo.paramTys.map((p) => substSkolemsAll(maps, p));
    const instRet = substSkolemsAll(maps, mInfo.retTy);
    const defScheme = pendingDefs[mInfo.defIdx].scheme;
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
        constrainSub(instRet, expectedRet, loc);
      }
      const argIrs = inferCallArgsWithDeferredLams(callArgs, instParamOnly, ctx, scope, level);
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

  function ensureListAdtId(loc: Loc): number {
    const listsMod = compileTroveModule('lists', loc);
    return listsMod.adts.get('List')!;
  }

  function ensureOptionAdtId(loc: Loc): number {
    const optMod = compileTroveModule('option', loc);
    return optMod.adts.get('Option')!;
  }

  function inferColKeyArg(
    argAst: A.Expr,
    ctx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number
  ): { ir: IExpr; ty: ITy } {
    const unw = unwrapParens(argAst);
    if (A.isSStr(unw)) {
      return {
        ir: { tag: 'ilit', lit: { tag: 'str', val: unw.s }, ty: tySingStr(colKeyLit(unw.s)), loc: unw.l },
        ty: itySingStr(iklit(unw.s)),
      };
    }
    const { iexpr, ty } = inferExpr(argAst, ctx, scope, level);
    constrainSub(ty, ityStr, argAst.l);
    const dt = deref(ty);
    if (dt.tag === 'sing_str') {
      return { ir: iexpr, ty: dt };
    }
    return { ir: { tag: 'iascribe', expr: iexpr, targetTy: ityStr, loc: argAst.l }, ty: ityStr };
  }

  function schemaJoinAllCols(s0: ISchema, loc: Loc): ITy {
    const s = normalizeISchema(s0);
    if (s.tail.tag === 'rskolem' || s.tail.tag === 'rdb' || s.tail.tag === 'ruvar') {
      return ityTop;
    }
    let acc: ITy = s.tail.tag === 'slush' ? s.tail.ty : ityBot;
    for (const e of s.entries) {
      acc = joinInferTypes(acc, e.ty, loc);
    }
    return acc;
  }

  function lookupISchemaEntry(s0: ISchema, key: IColKey): ISchemaEntry | undefined {
    const s = normalizeISchema(s0);
    const dk = derefKey(key);
    for (const e of s.entries) {
      if (iColKeySame(e.key, dk)) return e;
    }
    return undefined;
  }

  function instantiateFieldForallIfNeeded(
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
            throw new StaticCompileError('type-error', 'Expected singleton string key type argument', loc);
          }
          for (const av of dc.avoid) requireKeyApart(dt.key, av, loc);
          curTy = substSkolemsAll({ ty: new Map(), key: new Map([[dc.paramId, dt.key]]), row: new Map() }, dc.body);
          projIr = { tag: 'ikeyapp', expr: projIr, argKey: dt.key, avoid: dc.avoid, resTy: curTy, loc };
        } else if (dc.tag === 'forall_key_db') {
          const dt = deref(targ);
          if (dt.tag !== 'sing_str') {
            throw new StaticCompileError('type-error', 'Expected singleton string key type argument', loc);
          }
          for (const av of dc.avoid) requireKeyApart(dt.key, av, loc);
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
            throw new StaticCompileError('type-error', 'Expected record/row schema argument for row type parameter', loc);
          }
          for (const av of dc.avoid) requireKeyApartFromSchema(av, sch, loc);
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
            throw new StaticCompileError('type-error', 'Expected record/row schema argument for row type parameter', loc);
          }
          for (const av of dc.avoid) requireKeyApartFromSchema(av, sch, loc);
          curTy = substIRowDb0(sch, dc.body, 0, 0, 0);
          projIr = { tag: 'irowapp', expr: projIr, argSchema: sch, avoid: dc.avoid, resTy: curTy, loc };
        } else {
          throw new StaticTypeError(`Field '${field}' expects fewer type arguments`, loc);
        }
      }
      const dcAfter = deref(curTy);
      if (
        (dcAfter.tag === 'forall_skolem' ||
          dcAfter.tag === 'forall_key_skolem' ||
          dcAfter.tag === 'forall_row_skolem') &&
        dcAfter.surfaceIdx !== undefined
      ) {
        throw new StaticTypeError(`Field '${field}' expects more type arguments`, loc);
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
        } else if (dc.tag === 'forall_key_skolem') {
          const kv = freshKUVar(level, dc.avoid);
          curTy = substSkolemsAll({ ty: new Map(), key: new Map([[dc.paramId, kv]]), row: new Map() }, dc.body);
          projIr = { tag: 'ikeyapp', expr: projIr, argKey: kv, avoid: dc.avoid, resTy: curTy, loc };
        } else if (dc.tag === 'forall_key_db') {
          const kv = freshKUVar(level, dc.avoid);
          curTy = substIKeyDb0(kv, dc.body, 0);
          projIr = { tag: 'ikeyapp', expr: projIr, argKey: kv, avoid: dc.avoid, resTy: curTy, loc };
        } else if (dc.tag === 'forall_row_skolem') {
          const rv = freshRUVar(level, dc.avoid);
          const rSch: ISchema = { entries: [], tail: rv, ordered: false };
          curTy = substSkolemsAll({ ty: new Map(), key: new Map(), row: new Map([[dc.paramId, rSch]]) }, dc.body);
          projIr = { tag: 'irowapp', expr: projIr, argSchema: rSch, avoid: dc.avoid, resTy: curTy, loc };
        } else if (dc.tag === 'forall_row_db') {
          const rv = freshRUVar(level, dc.avoid);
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

  function inferRowLookup(
    loc: Loc,
    rowIr: IExpr,
    rowTy: Extract<ITy, { tag: 'row' }>,
    keyAst: A.Expr,
    ctx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number
  ): { iexpr: IExpr; ty: ITy } {
    if (A.isSTemplate(unwrapParens(keyAst))) {
      const { iexpr: keyIr } = inferExpr(keyAst, ctx, scope, level);
      return {
        iexpr: { tag: 'iseq', first: rowIr, second: keyIr, loc },
        ty: ityBot,
      };
    }
    const { ir: colIr, ty: colTy } = inferColKeyArg(keyAst, ctx, scope, level);
    const ns = normalizeISchema(rowTy.schema);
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
        for (const av of ns.tail.avoid) requireKeyApart(colTy.key, av, loc);
        const fTy = freshUVar(ns.tail.level);
        const nextR = freshRUVar(ns.tail.level, [...ns.tail.avoid, colTy.key]);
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
        const joinTy = schemaJoinAllCols(ns, loc);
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
      throw new StaticCompileError(
        'missing-column',
        `Row does not have column ${formatIColKey(colTy.key)}${formatAvailableColsSuffix(ns, colTy.key)}`,
        loc
      );
    }

    if (ns.tail.tag === 'slush') {
      const joinTy = schemaJoinAllCols(ns, loc);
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

    throw new StaticCompileError(
      'dynamic-column-on-closed-row',
      'Dynamic String column lookup on a closed Row requires Row<{ | ...T }> or r.get(col)',
      loc
    );
  }

  function inferRowMethodAccess(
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
      const arityMap: Record<string, number> = {
        'get-value': 1,
        'get': 1,
        'get-column-names': 0,
      };
      const ar = arityMap[field];
      if (ar === undefined) {
        throw new StaticCompileError('unknown-method', `Row has no method '${field}'`, loc);
      }
      const pNames = Array.from({ length: ar }, (_, idx) => new A.SName(loc, `$rm_${idx}`));
      const pBinds = pNames.map((n) => new A.SBind(loc, false, n, new A.ABlank()));
      const pRefs = pNames.map((n) => new A.SId(loc, n));
      const recvNm = `$row_self_${nextCurryCounter++}`;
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
      const { iexpr: lamIr, ty: lamTy } = inferExpr(lamAst, [recvEntry, ...ctx], scope, level);
      return {
        iexpr: { tag: 'ilet', ty: rowTy, val: rowIr, body: lamIr, loc },
        ty: lamTy,
      };
    }

    if (field === 'get-value') {
      if (callArgs.length !== 1) {
        throw new StaticTypeError(`Row.get-value expects 1 argument, got ${callArgs.length}`, loc);
      }
      return inferRowLookup(loc, rowIr, rowTy, callArgs[0], ctx, scope, level);
    }

    if (field === 'get') {
      if (callArgs.length !== 1) {
        throw new StaticTypeError(`Row.get expects 1 argument, got ${callArgs.length}`, loc);
      }
      const optAdtId = ensureOptionAdtId(loc);
      const { ir: colIr, ty: colTy } = inferColKeyArg(callArgs[0], ctx, scope, level);
      const ns = normalizeISchema(rowTy.schema);
      let elemJoin: ITy;
      let knownColTy: ITy | undefined = undefined;
      if (colTy.tag === 'sing_str') {
        const hit = lookupISchemaEntry(ns, colTy.key);
        if (hit !== undefined) {
          elemJoin = hit.ty;
          knownColTy = colTy;
        } else {
          elemJoin = schemaJoinAllCols(ns, loc);
        }
      } else {
        elemJoin = schemaJoinAllCols(ns, loc);
      }
      const optTy = makeAdtITy(optAdtId, [elemJoin]);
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
      const listAdtId = ensureListAdtId(loc);
      const resTy = makeAdtITy(listAdtId, [ityStr]);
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

    throw new StaticCompileError('unknown-method', `Row has no method '${field}'`, loc);
  }

  function wrapAddColLengthCheck(
    t1Ir: IExpr,
    t1Ty: ITy,
    t2Ir: IExpr,
    t2Ty: ITy,
    colStrIr: IExpr,
    resTy: ITy,
    slushJoinTy: ITy | undefined,
    loc: Loc,
    slushKeepEntries?: boolean
  ): IExpr {
    const errMod = getLoadedTroveWithDep('error');
    const colMismatchRef = errMod?.values.get('col-length-mismatch');
    const raiseRtErrRef = errMod?.values.get('raise-runtime-error');
    const rtErrAdtId = errMod?.adts.get('RuntimeError');
    if (colMismatchRef === undefined || raiseRtErrRef === undefined || rtErrAdtId === undefined) {
      return { tag: 'itable_hconcat', t1: t1Ir, t1Ty, t2: t2Ir, t2Ty, resTy, slushJoinTy, slushKeepEntries, loc };
    }
    const rtErrTy = makeAdtITy(rtErrAdtId, []);
    const bT1: IExpr = { tag: 'ibvar', idx: 2, ty: t1Ty, loc };
    const bT2: IExpr = { tag: 'ibvar', idx: 1, ty: t2Ty, loc };
    const bCol: IExpr = { tag: 'ibvar', idx: 0, ty: ityStr, loc };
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
    const ctorFn = inferGlobalRefExpr(colMismatchRef, 0, loc).iexpr;
    const raiseRtFn = inferGlobalRefExpr(raiseRtErrRef, 0, loc).iexpr;
    const errVal: IExpr = {
      tag: 'iapp',
      fn: shiftIExprBvars(ctorFn, 3, 0),
      fnParamTys: [ityStr, ityNum, ityNum, ityTop],
      fnRetTy: rtErrTy,
      args: [
        bCol,
        len1,
        len2,
        { tag: 'iascribe', expr: { tag: 'ilit', lit: { tag: 'bool', val: false }, ty: tyBool, loc }, targetTy: ityTop, loc },
      ],
      loc,
    };
    const raiseCall: IExpr = {
      tag: 'iapp',
      fn: shiftIExprBvars(raiseRtFn, 3, 0),
      fnParamTys: [rtErrTy],
      fnRetTy: ityBot,
      args: [errVal],
      loc,
    };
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
    const bodyIr: IExpr = {
      tag: 'iif',
      cond: eqCond,
      thenBranch: hcatIr,
      elseBranch: raiseCall,
      joinTy: resTy,
      loc,
    };
    return {
      tag: 'ilet',
      ty: t1Ty,
      val: t1Ir,
      body: {
        tag: 'ilet',
        ty: t2Ty,
        val: shiftIExprBvars(t2Ir, 1, 0),
        body: {
          tag: 'ilet',
          ty: ityStr,
          val: shiftIExprBvars(colStrIr, 2, 0),
          body: bodyIr,
          loc,
        },
        loc,
      },
      loc,
    };
  }

  function slushApartCellTy(s0: ISchema, colTy: ITy): ITy | undefined {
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

  function inferTableColLookupSpec(
    loc: Loc,
    tblSchema: ISchema,
    colAst: A.Expr,
    ctx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number,
    methodName: string,
    allowSlushApart: boolean = false
  ): { colIr: IExpr; colTy: ITy; cellTy: ITy; isSlushFallback: boolean } {
    const { ir: colIr, ty: colTy } = inferColKeyArg(colAst, ctx, scope, level);
    const ns = normalizeISchema(tblSchema);
    if (colTy.tag === 'sing_str') {
      const hit = lookupISchemaEntry(ns, colTy.key);
      if (hit !== undefined) {
        return { colIr, colTy, cellTy: hit.ty, isSlushFallback: false };
      }
      if (ns.tail.tag === 'ruvar' && ns.tail.generalizedParamId === undefined) {
        for (const av of ns.tail.avoid) requireKeyApart(colTy.key, av, loc);
        const fTy = freshUVar(ns.tail.level);
        const nextR = freshRUVar(ns.tail.level, [...ns.tail.avoid, colTy.key]);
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
        const joinTy = schemaJoinAllCols(ns, loc);
        return {
          colIr: { tag: 'iascribe', expr: colIr, targetTy: ityStr, loc },
          colTy: ityStr,
          cellTy: joinTy,
          isSlushFallback: true,
        };
      }
      throw new StaticCompileError(
        'missing-column',
        `${methodName}: Table does not have column ${formatIColKey(colTy.key)}${formatAvailableColsSuffix(ns, colTy.key)}`,
        loc
      );
    }

    if (ns.tail.tag === 'slush') {
      const joinTy = schemaJoinAllCols(ns, loc);
      return { colIr, colTy: ityStr, cellTy: joinTy, isSlushFallback: true };
    }

    throw new StaticCompileError(
      'dynamic-column-on-closed-table',
      `${methodName}: Dynamic String column name requires Table<{ | ...T }>`,
      loc
    );
  }

  function buildOrderSortComparatorLam(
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

    const buildLessExpr = (lhs: IExpr, rhs: IExpr, cellTy: ITy): IExpr => {
      const dc = deref(cellTy);
      const { ir: lUnw, ty: lUnwTy } = unwrapMuExpr(lhs, dc, loc);
      const dl = deref(lUnwTy);
      if (dl.tag === 'num') {
        return { tag: 'iprim', prim: 'num-lt', paramTys: [tyNum, tyNum], retTy: tyBool, args: [lhs, rhs], loc };
      }
      if (dl.tag === 'str' || dl.tag === 'sing_str') {
        const lStr: IExpr = dl.tag === 'str' ? lhs : { tag: 'iascribe', expr: lhs, targetTy: ityStr, loc };
        const rStr: IExpr = dl.tag === 'str' ? rhs : { tag: 'iascribe', expr: rhs, targetTy: ityStr, loc };
        return { tag: 'iprim', prim: 'str-lt', paramTys: [tyStr, tyStr], retTy: tyBool, args: [lStr, rStr], loc };
      }
      if (dl.tag === 'data' && adts[dl.adtId].methods.has('_lessthan')) {
        const mInfo = adts[dl.adtId].methods.get('_lessthan')!;
        const defScheme = pendingDefs[mInfo.defIdx].scheme;
        const gvarFullTy = wrapPolyBindersITy(defScheme.binders, defScheme.bodyTy);
        const tyMap = new Map<number, ITy>();
        const keyMap = new Map<number, IColKey>();
        const rowMap = new Map<number, ISchema>();
        const maps: SkolemSubstMaps = { ty: tyMap, key: keyMap, row: rowMap };
        const allArgs: IPolyArg[] = [];
        for (let i = 0; i < mInfo.adtParamIds.length; i++) {
          tyMap.set(mInfo.adtParamIds[i], dl.args[i].ty);
          allArgs.push({ kind: 'ty', ty: dl.args[i].ty });
        }
        for (const mb of mInfo.methodBinders) {
          if (mb.kind === 'ty') {
            const uv = freshUVar(level);
            tyMap.set(mb.id, uv);
            allArgs.push({ kind: 'ty', ty: uv });
          } else if (mb.kind === 'key') {
            const instAvoid = mb.avoid.map((av) => substSkolemsColKey(maps, av));
            const kv = freshKUVar(level, instAvoid);
            keyMap.set(mb.id, kv);
            allArgs.push({ kind: 'key', key: kv, avoid: instAvoid });
          } else {
            const instAvoid = mb.avoid.map((av) => substSkolemsColKey(maps, av));
            const rv = freshRUVar(level, instAvoid);
            const rSch: ISchema = { entries: [], tail: rv, ordered: false };
            rowMap.set(mb.id, rSch);
            allArgs.push({ kind: 'row', schema: rSch, avoid: instAvoid });
          }
        }
        const instParams = mInfo.paramTys.map((p) => substSkolemsAll(maps, p));
        const instRet = substSkolemsAll(maps, mInfo.retTy);
        if (instParams.length !== 2) {
          throw new StaticCompileError('type-error', 'Order column _lessthan must accept 1 comparison argument', loc);
        }
        constrainSub(dl, instParams[0], loc);
        constrainSub(dc, instParams[1], loc);
        constrainSub(instRet, ityBool, loc);
        const fnTy = ityArrow(instParams, instRet);
        const fnIr = applyIPolyApps(
          { tag: 'igvar', idx: mInfo.defIdx, ty: gvarFullTy, capturedArity: defScheme.binders.length, loc },
          allArgs,
          fnTy,
          loc
        );
        const lArg: IExpr = { tag: 'iascribe', expr: lhs, targetTy: instParams[0], loc };
        const rArg: IExpr = { tag: 'iascribe', expr: rhs, targetTy: instParams[1], loc };
        const callIr: IExpr = { tag: 'iapp', fn: fnIr, fnParamTys: instParams, fnRetTy: instRet, args: [lArg, rArg], loc };
        return { tag: 'iascribe', expr: callIr, targetTy: ityBool, loc };
      }
      if (dl.tag === 'record' || dl.tag === 'open_rec') {
        const mfTy =
          dl.tag === 'record'
            ? dl.fields.find((x) => x.name === '_lessthan')?.ty
            : lookupISchemaEntry(dl.schema, iklit('_lessthan'))?.ty;
        if (mfTy !== undefined) {
          const dmf = deref(mfTy);
          const isMeth = dmf.tag === 'meth';
          if (isMeth) {
            constrainSub(dl, dmf.selfTy, loc);
          }
          const projTy = deref(isMeth ? ityArrow(dmf.params, dmf.ret, dmf.isPolyMeth) : dmf);
          let callFnIr: IExpr = {
            tag: 'iget_field',
            expr: lUnw,
            recTy: dl,
            field: '_lessthan',
            resTy: projTy,
            eraseMeth: isMeth,
            loc,
          };
          let callFnTy: ITy = projTy;
          if (callFnTy.tag === 'arrow' && callFnTy.isPolyMeth && callFnTy.params.length === 0) {
            callFnIr = { tag: 'iapp', fn: callFnIr, fnParamTys: [], fnRetTy: callFnTy.ret, args: [], loc };
            callFnTy = deref(callFnTy.ret);
          }
          const { ir: instFnIr, ty: instFnTy } = instantiateFieldForallIfNeeded(
            callFnIr,
            callFnTy,
            '_lessthan',
            undefined,
            level,
            loc
          );
          const dFn = deref(instFnTy);
          if (dFn.tag !== 'arrow' || dFn.params.length !== 1) {
            throw new StaticCompileError(
              'type-error',
              'Order column _lessthan must accept 1 comparison argument',
              loc
            );
          }
          const expRhsTy = deref(dFn.params[0]);
          const rhsArg =
            (dc.tag === 'imu_obj' || dc.tag === 'mu_db') && (expRhsTy.tag === 'record' || expRhsTy.tag === 'open_rec')
              ? unwrapMuExpr(rhs, dc, loc)
              : { ir: rhs, ty: dc };
          constrainSub(rhsArg.ty, expRhsTy, loc);
          constrainSub(dFn.ret, ityBool, loc);
          const appIr: IExpr = {
            tag: 'iapp',
            fn: instFnIr,
            fnParamTys: [expRhsTy],
            fnRetTy: dFn.ret,
            args: [rhsArg.ir],
            loc,
          };
          return deref(dFn.ret).tag === 'bool' ? appIr : { tag: 'iascribe', expr: appIr, targetTy: ityBool, loc };
        }
      }
      if (dl.tag === 'uvar' && dl.generalizedParamId === undefined) {
        const ovNode: Extract<IExpr, { tag: 'ioverload' }> = {
          tag: 'ioverload',
          op: '<',
          operandTy: dl,
          left: lhs,
          right: rhs,
          loc,
        };
        overloadNodes.push(ovNode);
        return ovNode;
      }
      if (dl.tag === 'bot') {
        return { tag: 'ilit', lit: { tag: 'bool', val: true }, ty: tyBool, loc };
      }
      if (dl.tag === 'top') {
        const listsMod = compiledTroveModules.get('lists') ?? compileTroveModule('lists', loc);
        const ltRef = listsMod.values.get('_sort-elem-lt');
        if (ltRef !== undefined) {
          const { iexpr: ltFnIr } = inferGlobalRefExpr(ltRef, 0, loc, [ityTop]);
          return { tag: 'iapp', fn: ltFnIr, fnParamTys: [ityTop, ityTop], fnRetTy: ityBool, args: [lhs, rhs], loc };
        }
      }
      throw new StaticCompileError(
        'type-error',
        'Order column type must be Number, String, or define _lessthan',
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

  function inferReducerParts(
    loc: Loc,
    reducerAst: A.Expr,
    inTy: ITy,
    ctx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number
  ): { reducerIr: IExpr; reducerTy: ITy; accTy: ITy; outTy: ITy; oneProj: (bvarIdx: number) => IExpr; redProj: (bvarIdx: number) => IExpr } {
    const accTy = freshUVar(level);
    const outTy = freshUVar(level);
    const pairTy = ityTuple([accTy, outTy]);
    const oneExpected = ityArrow([inTy], pairTy);
    const redExpected = ityArrow([accTy, inTy], pairTy);
    const expectedRec = ityRecord([
      { name: 'one', ty: oneExpected },
      { name: 'reduce', ty: redExpected },
    ]);
    const { iexpr: rawRedIr, ty: rawRedTy } = inferExpr(reducerAst, ctx, scope, level, expectedRec);
    const { ir: unwRedIr, ty: unwRedTy } = unwrapMuExpr(rawRedIr, rawRedTy, loc);
    constrainSub(unwRedTy, expectedRec, reducerAst.l);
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

  function inferTableMethodAccess(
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
      const fixedArities: Record<string, number> = {
        'length': 0,
        'empty': 0,
        'row-n': 1,
        'add-row': 1,
        'stack': 1,
        'adjoin': 1,
        'drop': 1,
        'rename-column': 2,
        'select-columns': 1,
        'column': 1,
        'get-column': 1,
        'column-n': 1,
        'column-names': 0,
        'all-rows': 0,
        'all-columns': 0,
        'filter': 1,
        'filter-by': 2,
        'build-column': 2,
        'add-column': 2,
        'transform-column': 2,
        'order-by': 2,
        'increasing-by': 1,
        'decreasing-by': 1,
        'order-by-columns': 1,
        'reduce': 2,
      };
      let ar: number | undefined = fixedArities[field];
      if (field === 'row') {
        if (!ns.ordered || ns.tail.tag !== 'closed') {
          throw new StaticCompileError('unordered-table-row', "Table.row requires an OrderedTable with closed schema", loc);
        }
        ar = ns.entries.length;
      }
      if (ar === undefined) {
        throw new StaticCompileError('unknown-method', `Table has no method '${field}'`, loc);
      }
      const pNames = Array.from({ length: ar }, (_, idx) => new A.SName(loc, `$tm_${idx}`));
      const pBinds = pNames.map((n) => new A.SBind(loc, false, n, new A.ABlank()));
      const pRefs = pNames.map((n) => new A.SId(loc, n));
      const recvNm = `$tbl_self_${nextCurryCounter++}`;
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
      const { iexpr: lamIr, ty: lamTy } = inferExpr(lamAst, [recvEntry, ...ctx], scope, level);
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

    if (field === 'row') {
      if (!ns.ordered || ns.tail.tag !== 'closed') {
        throw new StaticCompileError(
          'unordered-table-row',
          'Table.row(...) is only allowed on an OrderedTable with closed schema',
          loc
        );
      }
      if (callArgs.length !== ns.entries.length) {
        throw new StaticCompileError(
          'row-arity-mismatch',
          `Table.row expects ${ns.entries.length} argument(s), got ${callArgs.length}`,
          loc
        );
      }
      const argIrs = inferCallArgsWithDeferredLams(
        callArgs,
        ns.entries.map((e) => e.ty),
        ctx,
        scope,
        level
      );
      const resRowTy = ityRow({ entries: ns.entries, tail: { tag: 'closed' }, ordered: false });
      return {
        iexpr: { tag: 'itable_row', tbl: tblIr, tblTy, args: argIrs, resTy: resRowTy, loc },
        ty: resRowTy,
      };
    }

    if (field === 'row-n') {
      if (callArgs.length !== 1) {
        throw new StaticTypeError(`Table.row-n expects 1 argument, got ${callArgs.length}`, loc);
      }
      const { iexpr: idxIr, ty: idxTy } = inferExpr(callArgs[0], ctx, scope, level, ityNum);
      constrainSub(idxTy, ityNum, callArgs[0].l);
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
      const expectedRowTy = ityRow({ entries: ns.entries, tail: ns.tail, ordered: false });
      const { iexpr: rIr, ty: rTy } = inferExpr(callArgs[0], ctx, scope, level, expectedRowTy);
      constrainSub(rTy, expectedRowTy, callArgs[0].l);
      return {
        iexpr: { tag: 'itable_add_row', tbl: tblIr, tblTy, row: rIr, expectedRowTy, loc },
        ty: tblTy,
      };
    }

    if (field === 'stack') {
      if (callArgs.length !== 1) {
        throw new StaticTypeError(`Table.stack expects 1 argument, got ${callArgs.length}`, loc);
      }
      const expectedT2Ty = ityTable({ entries: ns.entries, tail: ns.tail, ordered: false });
      const { iexpr: t2Ir, ty: t2Ty } = inferExpr(callArgs[0], ctx, scope, level, expectedT2Ty);
      constrainSub(t2Ty, expectedT2Ty, callArgs[0].l);
      let outOrdered = ns.ordered && ns.tail.tag === 'closed';
      if (outOrdered) {
        const dt2 = deref(t2Ty);
        if (dt2.tag !== 'table') {
          outOrdered = false;
        } else {
          const ns2 = normalizeISchema(dt2.schema);
          if (
            !ns2.ordered ||
            ns2.tail.tag !== 'closed' ||
            ns2.entries.length !== ns.entries.length ||
            ns2.entries.some((e2, idx) => !iColKeySame(e2.key, ns.entries[idx].key))
          ) {
            outOrdered = false;
          }
        }
      }
      const stackTblTy = outOrdered ? tblTy : expectedT2Ty;
      return {
        iexpr: { tag: 'itable_stack', t1: tblIr, t1Ty: stackTblTy, t2: t2Ir, expectedT2Ty: stackTblTy, loc },
        ty: stackTblTy,
      };
    }

    if (field === 'drop') {
      if (callArgs.length !== 1) {
        throw new StaticTypeError(`Table.drop expects 1 argument, got ${callArgs.length}`, loc);
      }
      const spec = inferTableColLookupSpec(loc, ns, callArgs[0], ctx, scope, level, 'Table.drop');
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
      const oldSpec = inferTableColLookupSpec(loc, ns, callArgs[0], ctx, scope, level, 'Table.rename-column');
      const { ir: newColIr, ty: newColTy } = inferColKeyArg(callArgs[1], ctx, scope, level);
      const nsAfter = normalizeISchema(tblTy.schema);
      if (!oldSpec.isSlushFallback && oldSpec.colTy.tag === 'sing_str' && newColTy.tag === 'sing_str') {
        const oldK = derefKey(oldSpec.colTy.key);
        const newK = derefKey(newColTy.key);
        requireKeyApartFromSchema(newK, nsAfter, callArgs[1].l);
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
      if (nsAfter.tail.tag === 'slush') {
        const joinTy = schemaJoinAllCols(nsAfter, loc);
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
      throw new StaticCompileError(
        'dynamic-column-on-closed-table',
        'Table.rename-column with dynamic String column requires slush Table',
        loc
      );
    }

    if (field === 'select-columns') {
      if (callArgs.length !== 1) {
        throw new StaticTypeError(`Table.select-columns expects 1 argument, got ${callArgs.length}`, loc);
      }
      const listAdtId = ensureListAdtId(loc);
      const argUnw = unwrapParens(callArgs[0]);
      if (A.isSConstruct(argUnw)) {
        if (argUnw.values.length === 0) {
          throw new StaticCompileError('empty-select', 'Table.select-columns requires at least 1 column', loc);
        }
        const colResults = argUnw.values.map((vAst) => inferColKeyArg(vAst, ctx, scope, level));
        if (colResults.every((cr) => cr.ty.tag === 'sing_str')) {
          const specs = argUnw.values.map((vAst) =>
            inferTableColLookupSpec(vAst.l, tblTy.schema, vAst, ctx, scope, level, 'Table.select-columns')
          );
          if (specs.every((sp) => !sp.isSlushFallback)) {
            const selEntries: ISchemaEntry[] = [];
            const colIrs: IExpr[] = [];
            const colTys: ITy[] = [];
            for (let i = 0; i < colResults.length; i++) {
              const k = (colResults[i].ty as Extract<ITy, { tag: 'sing_str' }>).key;
              for (let j = 0; j < selEntries.length; j++) {
                requireKeyApart(k, selEntries[j].key, argUnw.values[i].l);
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
      }
      const strListTy = makeAdtITy(listAdtId, [ityStr]);
      const { iexpr: colsIr, ty: colsTy } = inferExpr(callArgs[0], ctx, scope, level, strListTy);
      constrainSub(colsTy, strListTy, callArgs[0].l);
      const joinTy = schemaJoinAllCols(ns, loc);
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
      const listAdtId = ensureListAdtId(loc);
      const spec = inferTableColLookupSpec(loc, ns, callArgs[0], ctx, scope, level, `Table.${field}`, true);
      const effTblTy = spec.isSlushFallback
        ? ityTable({ entries: [], tail: { tag: 'slush', ty: spec.cellTy }, ordered: false })
        : tblTy;
      const effTblIr: IExpr = spec.isSlushFallback
        ? { tag: 'iascribe', expr: tblIr, targetTy: effTblTy, loc }
        : tblIr;
      const resTy = makeAdtITy(listAdtId, [spec.cellTy]);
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
      const listAdtId = ensureListAdtId(loc);
      const { iexpr: idxIr, ty: idxTy } = inferExpr(callArgs[0], ctx, scope, level, ityNum);
      constrainSub(idxTy, ityNum, callArgs[0].l);
      const joinTy = schemaJoinAllCols(ns, loc);
      const resTy = makeAdtITy(listAdtId, [joinTy]);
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
      const listAdtId = ensureListAdtId(loc);
      const resTy = makeAdtITy(listAdtId, [ityStr]);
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
      const listAdtId = ensureListAdtId(loc);
      const rowTy = ityRow({ entries: ns.entries, tail: ns.tail, ordered: false });
      const resTy = makeAdtITy(listAdtId, [rowTy]);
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
      const listAdtId = ensureListAdtId(loc);
      const joinTy = schemaJoinAllCols(ns, loc);
      const resTy = makeAdtITy(listAdtId, [makeAdtITy(listAdtId, [joinTy])]);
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
      const { iexpr: predIr, ty: predTy } = inferExpr(callArgs[0], ctx, scope, level, predExpected);
      constrainSub(predTy, predExpected, callArgs[0].l);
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
      const spec = inferTableColLookupSpec(loc, ns, callArgs[0], ctx, scope, level, 'Table.filter-by', true);
      const predExpected = ityArrow([spec.cellTy], ityBool);
      const { iexpr: predIr, ty: predTy } = inferExpr(callArgs[1], ctx, scope, level, predExpected);
      constrainSub(predTy, predExpected, callArgs[1].l);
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
      const { ir: colIr, ty: colTy } = inferColKeyArg(callArgs[0], ctx, scope, level);
      const rowTy = ityRow({ entries: ns.entries, tail: ns.tail, ordered: false });
      const valTy = freshUVar(level);
      const fnExpected = ityArrow([rowTy], valTy);
      const { iexpr: fnIr, ty: fnTy } = inferExpr(callArgs[1], ctx, scope, level, fnExpected);
      constrainSub(fnTy, fnExpected, callArgs[1].l);

      const nsAfter = normalizeISchema(tblTy.schema);
      if (colTy.tag === 'sing_str' && nsAfter.tail.tag !== 'slush') {
        requireKeyApartFromSchema(colTy.key, nsAfter, callArgs[0].l);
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
              fn: shiftIExprBvars(fnIr, 1, 0),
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
            fn: shiftIExprBvars(fnIr, 2, 0),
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
              val: shiftIExprBvars(colIr, 1, 0),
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

      const joinTy = joinInferTypes(schemaJoinAllCols(nsAfter, loc), valTy, loc);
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
            expr: shiftIExprBvars(fnIr, 2, 0),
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
            val: { tag: 'iascribe', expr: shiftIExprBvars(colIr, 1, 0), targetTy: ityStr, loc },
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
      const listAdtId = ensureListAdtId(loc);
      const { ir: colIr, ty: colTy } = inferColKeyArg(callArgs[0], ctx, scope, level);
      const valTy = freshUVar(level);
      const expectedLstTy = makeAdtITy(listAdtId, [valTy]);
      const { iexpr: lstIr, ty: lstTy } = inferExpr(callArgs[1], ctx, scope, level, expectedLstTy);
      constrainSub(lstTy, expectedLstTy, callArgs[1].l);

      const nsAfter = normalizeISchema(tblTy.schema);
      if (colTy.tag === 'sing_str' && nsAfter.tail.tag !== 'slush') {
        requireKeyApartFromSchema(colTy.key, nsAfter, callArgs[0].l);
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
        const valsIr: IExpr = {
          tag: 'itable_helper',
          op: {
            kind: 'one-col-from-list',
            col: colIr,
            colArgTy: colTy,
            valTy,
            listAdtId,
            oneColTblTy: oneColTy,
            lst: lstIr,
          },
          resTy: oneColTy,
          loc,
        };
        return {
          iexpr: wrapAddColLengthCheck(
            tblIr,
            tblTy,
            valsIr,
            oneColTy,
            { tag: 'iascribe', expr: colIr, targetTy: ityStr, loc },
            resTy,
            undefined,
            loc
          ),
          ty: resTy,
        };
      }

      const keepEntries = nsAfter.tail.tag === 'closed' || nsAfter.tail.tag === 'slush';
      const joinTy = keepEntries
        ? joinInferTypes(nsAfter.tail.tag === 'slush' ? nsAfter.tail.ty : ityBot, valTy, loc)
        : joinInferTypes(schemaJoinAllCols(nsAfter, loc), valTy, loc);
      const slushTblTy = ityTable({ entries: [], tail: { tag: 'slush', ty: joinTy }, ordered: false });
      const addColResTy = keepEntries
        ? ityTable({ entries: nsAfter.entries, tail: { tag: 'slush', ty: joinTy }, ordered: false })
        : slushTblTy;
      const valsIr: IExpr = {
        tag: 'itable_helper',
        op: {
          kind: 'one-col-from-list',
          col: { tag: 'iascribe', expr: colIr, targetTy: ityStr, loc },
          colArgTy: ityStr,
          valTy: joinTy,
          listAdtId,
          oneColTblTy: slushTblTy,
          lst: { tag: 'iascribe', expr: lstIr, targetTy: makeAdtITy(listAdtId, [joinTy]), loc },
        },
        resTy: slushTblTy,
        loc,
      };
      return {
        iexpr: wrapAddColLengthCheck(
          tblIr,
          tblTy,
          valsIr,
          slushTblTy,
          { tag: 'iascribe', expr: colIr, targetTy: ityStr, loc },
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
      const { iexpr: t2Ir, ty: t2RawTy } = inferExpr(callArgs[0], ctx, scope, level);
      const t2Ty = deref(t2RawTy);
      if (t2Ty.tag !== 'table') {
        throw new StaticTypeError('Table.adjoin expects a Table argument', callArgs[0].l);
      }
      const ns1 = normalizeISchema(tblTy.schema);
      const ns2 = normalizeISchema(t2Ty.schema);
      if (ns2.tail.tag === 'closed' && ns1.tail.tag !== 'slush') {
        for (const e2 of ns2.entries) {
          requireKeyApartFromSchema(e2.key, ns1, callArgs[0].l);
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
      const tailOk = (t: ISchema['tail']): boolean => t.tag === 'closed' || t.tag === 'slush';
      if (!tailOk(ns1.tail) || !tailOk(ns2.tail)) {
        throw new StaticTypeError('Table.adjoin requires tables with closed or slush schemas', loc);
      }
      const joinTy = joinInferTypes(
        ns1.tail.tag === 'slush' ? ns1.tail.ty : ityBot,
        schemaJoinAllCols(ns2, loc),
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
      const spec = inferTableColLookupSpec(loc, ns, callArgs[0], ctx, scope, level, 'Table.transform-column');
      const newTy = freshUVar(level);
      const fnExpected = ityArrow([spec.cellTy], newTy);
      const { iexpr: fnIr, ty: fnTy } = inferExpr(callArgs[1], ctx, scope, level, fnExpected);
      constrainSub(fnTy, fnExpected, callArgs[1].l);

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
            fn: shiftIExprBvars(fnIr, 2, 0),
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
              val: shiftIExprBvars(spec.colIr, 1, 0),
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

      const joinTy = joinInferTypes(spec.cellTy, newTy, loc);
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
            expr: shiftIExprBvars(fnIr, 2, 0),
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
            val: shiftIExprBvars(spec.colIr, 1, 0),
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
      const listAdtId = ensureListAdtId(loc);
      const spec = inferTableColLookupSpec(loc, ns, callArgs[0], ctx, scope, level, 'Table.order-by', true);
      const { iexpr: ascIr, ty: ascTy } = inferExpr(callArgs[1], ctx, scope, level, ityBool);
      constrainSub(ascTy, ityBool, callArgs[1].l);
      const bvarTbl: IExpr = { tag: 'ibvar', idx: 2, ty: tblTy, loc };
      const bvarCol: IExpr = { tag: 'ibvar', idx: 1, ty: spec.colTy, loc };
      const bvarAsc: IExpr = { tag: 'ibvar', idx: 0, ty: ityBool, loc };
      const cmpLam = buildOrderSortComparatorLam(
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
            val: shiftIExprBvars(spec.colIr, 1, 0),
            body: {
              tag: 'ilet',
              ty: ityBool,
              val: shiftIExprBvars(ascIr, 2, 0),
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
      return inferTableMethodAccess(loc, tblIr, tblTy, 'order-by', [callArgs[0], new A.SBool(loc, true)], ctx, scope, level);
    }

    if (field === 'decreasing-by') {
      if (callArgs.length !== 1) {
        throw new StaticTypeError(`Table.decreasing-by expects 1 argument, got ${callArgs.length}`, loc);
      }
      return inferTableMethodAccess(loc, tblIr, tblTy, 'order-by', [callArgs[0], new A.SBool(loc, false)], ctx, scope, level);
    }

    if (field === 'order-by-columns') {
      if (callArgs.length !== 1) {
        throw new StaticTypeError(`Table.order-by-columns expects 1 argument, got ${callArgs.length}`, loc);
      }
      const listAdtId = ensureListAdtId(loc);
      const argUnw = unwrapParens(callArgs[0]);
      if (A.isSConstruct(argUnw)) {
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
          const rawSpecs: { spec: ReturnType<typeof inferTableColLookupSpec>; ascIr: IExpr }[] = [];
          for (const tp of tuplePairs) {
            const { iexpr: ascIr, ty: ascTy } = inferExpr(tp.ascAst, ctx, scope, level, ityBool);
            constrainSub(ascTy, ityBool, tp.ascAst.l);
            try {
              const spec = inferTableColLookupSpec(tp.colAst.l, tblTy.schema, tp.colAst, ctx, scope, level, 'Table.order-by-columns', true);
              rawSpecs.push({ spec, ascIr });
            } catch (colErr: any) {
              const cu = unwrapParens(tp.colAst);
              if (colErr instanceof StaticCompileError && colErr.code === 'missing-column' && A.isSStr(cu)) {
                const nsOrd = normalizeISchema(tblTy.schema);
                missingColMsg = `The table does not have a column named \`${cu.s}\`${formatAvailableColsSuffix(nsOrd)}`;
              } else {
                throw colErr;
              }
            }
          }
          if (missingColMsg !== undefined) {
            const raiseMissing: IExpr = {
              tag: 'iascribe',
              expr: { tag: 'iraise', expr: mkStrLitAsStr(missingColMsg, loc), loc },
              targetTy: tblTy,
              loc,
            };
            return {
              iexpr: { tag: 'iseq', first: tblIr, second: raiseMissing, loc },
              ty: tblTy,
            };
          }
          const m = rawSpecs.length;
          const totalLets = 1 + 2 * m;
          const bvarTbl: IExpr = { tag: 'ibvar', idx: totalLets - 1, ty: tblTy, loc };
          const boundSpecs = rawSpecs.map((rs, idx) => {
            const colSlot = totalLets - 2 - 2 * idx;
            const ascSlot = totalLets - 3 - 2 * idx;
            return {
              colIr: { tag: 'ibvar', idx: colSlot, ty: rs.spec.colTy, loc } as IExpr,
              colTy: rs.spec.colTy,
              cellTy: rs.spec.cellTy,
              isSlush: rs.spec.isSlushFallback,
              ascIr: { tag: 'ibvar', idx: ascSlot, ty: ityBool, loc } as IExpr,
            };
          });
          const cmpLam = buildOrderSortComparatorLam(loc, totalLets - 1, tblTy, boundSpecs, ctx, scope, level);
          let innerBody: IExpr = {
            tag: 'itable_helper',
            op: { kind: 'tbl-merge-sort', tbl: bvarTbl, tblTy, cmp: cmpLam, listAdtId },
            resTy: tblTy,
            loc,
          };
          for (let idx = m - 1; idx >= 0; idx--) {
            const depthBeforeAsc = 1 + 2 * idx + 1;
            const depthBeforeCol = 1 + 2 * idx;
            innerBody = {
              tag: 'ilet',
              ty: ityBool,
              val: shiftIExprBvars(rawSpecs[idx].ascIr, depthBeforeAsc, 0),
              body: innerBody,
              loc,
            };
            innerBody = {
              tag: 'ilet',
              ty: rawSpecs[idx].spec.colTy,
              val: shiftIExprBvars(rawSpecs[idx].spec.colIr, depthBeforeCol, 0),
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
      throw new StaticCompileError(
        'order-by-columns-static',
        'Table.order-by-columns requires a [list: {col; isAsc}, ...] specification in Static Pyret',
        loc
      );
    }

    if (field === 'reduce') {
      if (callArgs.length !== 2) {
        throw new StaticTypeError(`Table.reduce expects 2 arguments, got ${callArgs.length}`, loc);
      }
      const spec = inferTableColLookupSpec(loc, ns, callArgs[0], ctx, scope, level, 'Table.reduce', true);
      const redParts = inferReducerParts(loc, callArgs[1], spec.cellTy, ctx, scope, level);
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
            val: shiftIExprBvars(spec.colIr, 1, 0),
            body: {
              tag: 'ilet',
              ty: redParts.reducerTy,
              val: shiftIExprBvars(redParts.reducerIr, 2, 0),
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

    throw new StaticCompileError('unknown-method', `Table has no method '${field}'`, loc);
  }

  function shiftIExprBvars(ie: IExpr, delta: number, cutoff: number): IExpr {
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
          return { ...e, body: sh(e.body, cut + e.params.length + 1) };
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
              body: sh(br.body, cut + adts[e.adtId].variants[br.varIdx].fields.length),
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
        case 'ilet':
          return { ...e, val: sh(e.val, cut), body: sh(e.body, cut + 1) };
        case 'iif':
          return {
            ...e,
            cond: sh(e.cond, cut),
            thenBranch: sh(e.thenBranch, cut),
            elseBranch: sh(e.elseBranch, cut),
          };
        case 'iseq':
          return { ...e, first: sh(e.first, cut), second: sh(e.second, cut) };
        case 'itry_catch':
          return { ...e, body: sh(e.body, cut), handler: sh(e.handler, cut) };
        case 'ioverload':
          return { ...e, left: sh(e.left, cut), right: sh(e.right, cut) };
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

  function mkStrLitAsStr(s: string, loc: Loc): IExpr {
    return {
      tag: 'iascribe',
      expr: { tag: 'ilit', lit: { tag: 'str', val: s }, ty: tySingStr(colKeyLit(s)), loc },
      targetTy: ityStr,
      loc,
    };
  }

  function mkStrConcat(parts: readonly IExpr[], loc: Loc): IExpr {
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

  function formatCheckLocShort(loc: Loc): string {
    const anyLoc = loc as any;
    if (anyLoc && typeof anyLoc.source === 'string' && typeof anyLoc.startLine === 'number') {
      return `${anyLoc.source}:${anyLoc.startLine}:${anyLoc.startColumn}`;
    }
    return 'unknown:0:0';
  }

  function ensureCheckLogRef(): number {
    if (checkLogTopLetId !== undefined) return checkLogTopLetId;
    const sentinel: IExpr = {
      tag: 'iascribe',
      expr: {
        tag: 'ituple',
        elems: [mkStrLitAsStr('__pyret_check_log_sentinel__', dummyLoc)],
        elemTys: [ityStr],
        loc: dummyLoc,
      },
      targetTy: ityTop,
      loc: dummyLoc,
    };
    const tlId = addValSlot(
      '__check_log',
      ityRef(ityTop),
      { tag: 'ialloc_ref', elemTy: ityTop, init: sentinel, loc: dummyLoc },
      dummyLoc
    );
    checkLogTopLetId = tlId;
    return tlId;
  }

  let anonCheckCounter = 0;
  let anonExamplesCounter = 0;
  let topOutputsLogTopLetId: number | undefined = undefined;

  function formatCheckLocFull(loc: Loc): string {
    const anyLoc = loc as any;
    if (anyLoc && typeof anyLoc.format === 'function') {
      return anyLoc.format(true);
    }
    return formatCheckLocShort(loc);
  }

  function ensureTopOutputsLogRef(): number {
    if (topOutputsLogTopLetId !== undefined) return topOutputsLogTopLetId;
    const sentinel: IExpr = {
      tag: 'iascribe',
      expr: {
        tag: 'ituple',
        elems: [mkStrLitAsStr('__pyret_top_outputs_sentinel__', dummyLoc)],
        elemTys: [ityStr],
        loc: dummyLoc,
      },
      targetTy: ityTop,
      loc: dummyLoc,
    };
    const tlId = addValSlot(
      '__top_outputs_log',
      ityRef(ityTop),
      { tag: 'ialloc_ref', elemTy: ityTop, init: sentinel, loc: dummyLoc },
      dummyLoc
    );
    topOutputsLogTopLetId = tlId;
    return tlId;
  }

  function mkAppendTopOutput(valAsTopIr: IExpr, loc: Loc): IExpr {
    const logId = ensureTopOutputsLogRef();
    const refTl: IExpr = { tag: 'igvar', idx: logId, ty: ityRef(ityTop), capturedArity: 0, loc };
    const pairTup: IExpr = {
      tag: 'iascribe',
      expr: {
        tag: 'ituple',
        elems: [valAsTopIr, { tag: 'ideref', ref: refTl, elemTy: ityTop, loc }],
        elemTys: [ityTop, ityTop],
        loc,
      },
      targetTy: ityTop,
      loc,
    };
    return {
      tag: 'iset_ref',
      ref: refTl,
      elemTy: ityTop,
      val: pairTup,
      loc,
    };
  }

  function mkAppendCheckLog(
    blockTitle: string,
    locStr: string,
    passedIr: IExpr,
    msgIr: IExpr,
    opTagIr: IExpr,
    leftValIr: IExpr,
    rightValIr: IExpr,
    loc: Loc
  ): IExpr {
    const logId = ensureCheckLogRef();
    const refTl: IExpr = { tag: 'igvar', idx: logId, ty: ityRef(ityTop), capturedArity: 0, loc };
    const entryTy = ityTuple([ityStr, ityStr, ityBool, ityStr, ityStr, ityTop, ityTop]);
    const entryTup: IExpr = {
      tag: 'ituple',
      elems: [mkStrLitAsStr(blockTitle, loc), mkStrLitAsStr(locStr, loc), passedIr, msgIr, opTagIr, leftValIr, rightValIr],
      elemTys: [ityStr, ityStr, ityBool, ityStr, ityStr, ityTop, ityTop],
      loc,
    };
    const pairTup: IExpr = {
      tag: 'iascribe',
      expr: {
        tag: 'ituple',
        elems: [entryTup, { tag: 'ideref', ref: refTl, elemTy: ityTop, loc }],
        elemTys: [entryTy, ityTop],
        loc,
      },
      targetTy: ityTop,
      loc,
    };
    return {
      tag: 'iset_ref',
      ref: refTl,
      elemTy: ityTop,
      val: pairTup,
      loc,
    };
  }

  function shouldExecuteCheckTitle(title: string): boolean {
    if (!currentModuleRunChecks) return false;
    if (checksOpt.startsWith('only:')) {
      const needle = checksOpt.slice('only:'.length);
      return title.includes(needle);
    }
    return true;
  }

  function inferCheckBlockExpr(
    loc: Loc,
    title: string,
    bodyAst: A.Expr,
    ctx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number
  ): IExpr {
    const nothingIr: IExpr = { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc };
    if (!shouldExecuteCheckTitle(title)) {
      return nothingIr;
    }
    ensureCheckLogRef();
    const prevBlockName = currentCheckBlockName;
    currentCheckBlockName = title;
    let bodyIr: IExpr;
    try {
      const stmts = A.isSBlock(bodyAst) ? bodyAst.stmts : [bodyAst];
      bodyIr = inferBlock(loc, stmts, ctx, scope, level, false).iexpr;
    } finally {
      currentCheckBlockName = prevBlockName;
    }
    const okBody: IExpr = { tag: 'iseq', first: bodyIr, second: nothingIr, loc };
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
    const handlerBody = mkAppendCheckLog(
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

  function formatCheckOpDisplay(op: A.CheckOp, hasRefinement: boolean): string {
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

  function buildCheckOutcomeIExpr(
    op: A.CheckOp,
    refinement: A.Expr | undefined,
    subjAst: A.Expr,
    rightAst: A.Expr | undefined,
    loc: Loc,
    ctx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number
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
      const { iexpr: sIr } = inferExpr(subjAst, ctx, scope, level);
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
      const { iexpr: rIr, ty: rTy } = inferExpr(rightAst!, ctx, scope, level, ityStr);
      constrainSub(rTy, ityStr, rightAst!.l);
      const snapUV = allUVars.length;
      const snapKUV = allKUVars.length;
      const snapRUV = allRUVars.length;
      const snapApart = apartPairs.length;
      const snapAvoid = rowAvoidConstraints.length;
      const snapOv = overloadNodes.length;
      let sIr: IExpr;
      try {
        sIr = inferExpr(subjAst, ctx, scope, level).iexpr;
      } catch (subErr) {
        if (
          contextName !== undefined &&
          contextName !== 'empty-context' &&
          subErr instanceof StaticCompileError &&
          (subErr.code === 'duplicate-column' ||
            subErr.code === 'missing-column' ||
            subErr.code === 'extra-column' ||
            subErr.code === 'row-width-mismatch' ||
            subErr.code === 'column-order-mismatch' ||
            subErr.code === 'empty-select')
        ) {
          allUVars.length = snapUV;
          allKUVars.length = snapKUV;
          allRUVars.length = snapRUV;
          apartPairs.length = snapApart;
          rowAvoidConstraints.length = snapAvoid;
          overloadNodes.length = snapOv;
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
        first: shiftIExprBvars(sIr, 1, 0),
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
      const { iexpr: predIr, ty: predTy } = inferExpr(rightAst!, ctx, scope, level, expPredTy);
      constrainSub(predTy, expPredTy, rightAst!.l);
      const { iexpr: sIr } = inferExpr(subjAst, ctx, scope, level);

      const errMod = compiledTroveModules.get('error') ?? compileTroveModule('error', loc);
      const wrapCatchRef = errMod.values.get('raises-satisfies-from-catch')!;
      const wrapCatchFn = inferGlobalRefExpr(wrapCatchRef, 0, loc).iexpr;

      const noExnBody: IExpr = {
        tag: 'iseq',
        first: shiftIExprBvars(sIr, 1, 0),
        second: mkFailOut(mkStrLitAsStr('Expected an exception, but none was raised', loc), 'raises', nothingAsTop, nothingAsTop),
        loc,
      };

      const bPredInHandler: IExpr = { tag: 'ibvar', idx: 2, ty: expPredTy, loc };
      const bTag: IExpr = { tag: 'ibvar', idx: 0, ty: ityStr, loc };
      const bPayload: IExpr = { tag: 'ibvar', idx: 1, ty: ityTop, loc };
      const wrappedExn: IExpr = {
        tag: 'iapp',
        fn: shiftIExprBvars(wrapCatchFn, 3, 0),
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
      const { iexpr: sIr, ty: sTy } = inferExpr(subjAst, ctx, scope, level);
      const expPredTy = ityArrow([sTy], ityBool);
      const { iexpr: predIr, ty: predTy } = inferExpr(rightAst!, ctx, scope, level, expPredTy);
      constrainSub(predTy, expPredTy, rightAst!.l);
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
          val: shiftIExprBvars({ tag: 'iascribe', expr: predIr, targetTy: expPredTy, loc: rightAst!.l }, 1, 0),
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

    const { iexpr: lIr, ty: lTy } = inferExpr(subjAst, ctx, scope, level);
    const { iexpr: rIr, ty: rTy } = inferExpr(rightAst!, ctx, scope, level);
    const isNegated = A.isSOpIsNot(op) || A.isSOpIsNotRoughly(op) || A.isSOpIsNotOp(op);
    const binOpTag = `bin:${formatCheckOpDisplay(op, refinement !== undefined)}`;

    let cmpBody: IExpr;
    if (refinement !== undefined) {
      const expRefTy = ityArrow([lTy, rTy], ityBool);
      const { iexpr: refIr, ty: refTy } = inferExpr(refinement, ctx, scope, level, expRefTy);
      constrainSub(refTy, expRefTy, refinement.l);
      const bL: IExpr = { tag: 'ibvar', idx: 2, ty: lTy, loc };
      const bR: IExpr = { tag: 'ibvar', idx: 1, ty: rTy, loc };
      const bRef: IExpr = { tag: 'ibvar', idx: 0, ty: expRefTy, loc };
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
      cmpBody = {
        tag: 'ilet',
        ty: lTy,
        val: lIr,
        body: {
          tag: 'ilet',
          ty: rTy,
          val: shiftIExprBvars(rIr, 1, 0),
          body: {
            tag: 'ilet',
            ty: expRefTy,
            val: shiftIExprBvars({ tag: 'iascribe', expr: refIr, targetTy: expRefTy, loc: refinement.l }, 2, 0),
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
          val: shiftIExprBvars(rIr, 1, 0),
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

  function inferCheckTestExpr(
    expr: A.SCheckTest,
    ctx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number
  ): { iexpr: IExpr; ty: ITy } {
    if (currentCheckBlockName === undefined) {
      throw new StaticCompileError(
        'unwelcome-test',
        'Check test operators may only appear inside a check:, examples:, or where: block',
        expr.l
      );
    }
    const blockTitle = currentCheckBlockName;
    const locStr = formatCheckLocFull(expr.l);
    const outElemTys = [ityBool, ityStr, ityStr, ityTop, ityTop];
    const outTupleTy = ityTuple(outElemTys);
    const mainOutcome = buildCheckOutcomeIExpr(
      expr.op,
      expr.refinement,
      expr.left,
      expr.right,
      expr.l,
      ctx,
      scope,
      level
    );

    let combinedOutcome = mainOutcome;
    if (expr.cause !== undefined) {
      const causeOutcome = buildCheckOutcomeIExpr(
        expr.op,
        expr.refinement,
        expr.cause,
        expr.right,
        expr.cause.l,
        ctx,
        scope,
        level
      );
      const bCause: IExpr = { tag: 'ibvar', idx: 0, ty: outTupleTy, loc: expr.l };
      const cPassed: IExpr = { tag: 'ituple_get', tup: bCause, tupTy: outTupleTy, idx: 0, elemTy: ityBool, loc: expr.l };
      const cMsg: IExpr = { tag: 'ituple_get', tup: bCause, tupTy: outTupleTy, idx: 1, elemTy: ityStr, loc: expr.l };
      const cOpTag: IExpr = { tag: 'ituple_get', tup: bCause, tupTy: outTupleTy, idx: 2, elemTy: ityStr, loc: expr.l };
      const cLeft: IExpr = { tag: 'ituple_get', tup: bCause, tupTy: outTupleTy, idx: 3, elemTy: ityTop, loc: expr.l };
      const cRight: IExpr = { tag: 'ituple_get', tup: bCause, tupTy: outTupleTy, idx: 4, elemTy: ityTop, loc: expr.l };
      const falseIr: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: false }, ty: tyBool, loc: expr.l };
      combinedOutcome = {
        tag: 'ilet',
        ty: outTupleTy,
        val: causeOutcome,
        body: {
          tag: 'iif',
          cond: cPassed,
          thenBranch: shiftIExprBvars(mainOutcome, 1, 0),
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
    }

    const bOut: IExpr = { tag: 'ibvar', idx: 0, ty: outTupleTy, loc: expr.l };
    const passedField: IExpr = { tag: 'ituple_get', tup: bOut, tupTy: outTupleTy, idx: 0, elemTy: ityBool, loc: expr.l };
    const msgField: IExpr = { tag: 'ituple_get', tup: bOut, tupTy: outTupleTy, idx: 1, elemTy: ityStr, loc: expr.l };
    const opTagField: IExpr = { tag: 'ituple_get', tup: bOut, tupTy: outTupleTy, idx: 2, elemTy: ityStr, loc: expr.l };
    const leftField: IExpr = { tag: 'ituple_get', tup: bOut, tupTy: outTupleTy, idx: 3, elemTy: ityTop, loc: expr.l };
    const rightField: IExpr = { tag: 'ituple_get', tup: bOut, tupTy: outTupleTy, idx: 4, elemTy: ityTop, loc: expr.l };
    const appendIr = mkAppendCheckLog(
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

  function tryResolveModuleExprChain(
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

  function hasLiteralInferContentTrue(srcAst: A.Expr): boolean {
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
    const modChain = tryResolveModuleExprChain(unwrappedObj, ctx, scope);
    if (modChain !== undefined) {
      const { modName, mod } = modChain;
      const subMod = mod.modules.get(field);
      if (subMod !== undefined && callArgs === undefined && (explicitTyArgs === undefined || explicitTyArgs.length === 0)) {
        return inferModuleRecordExpr(subMod, level, loc);
      }
      const valRef = mod.values.get(field);
      if (valRef) {
        if (
          field === 'table-from-column' &&
          callArgs !== undefined &&
          callArgs.length === 2 &&
          (explicitTyArgs === undefined || explicitTyArgs.length === 0)
        ) {
          const maybeStatic = tryInferStaticTableFromColumn(loc, callArgs, ctx, scope, level);
          if (maybeStatic !== undefined) return maybeStatic;
        }
        const { iexpr: memberIr, ty: memberTy } = inferGlobalRefExpr(valRef, level, loc, explicitTyArgs);
        if (callArgs !== undefined) {
          return finishAppOnInferredFn(loc, memberIr, memberTy, callArgs, ctx, scope, level, expectedTy, `${modName}.${field}`);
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

    const { iexpr: rawObjIr, ty: rawObjTy } = inferExpr(objAst, ctx, scope, level);
    const { ir: objIr, ty: objTy } = unwrapMuExpr(rawObjIr, rawObjTy, loc);
    let dObj = deref(objTy);

    if (dObj.tag === 'uvar' && dObj.generalizedParamId === undefined) {
      if (
        callArgs !== undefined &&
        (TABLE_RECEIVER_METHODS.has(field) ||
          (field === 'filter' && callArgs.length === 1 && isRowIndexingLam(callArgs[0])))
      ) {
        unify(dObj, ityTable({ entries: [], tail: freshRUVar(dObj.level), ordered: false }), loc);
        dObj = deref(dObj);
      }
    }

    if (dObj.tag === 'uvar' && dObj.generalizedParamId === undefined) {
      let dictAdtId = -1;
      let colorAdtId = -1;
      if (field === 'keys-list' || field === 'keys-list-now' || field === 'get-value-now' || field === 'items') {
        for (let ai = 0; ai < adts.length; ai++) {
          if (adts[ai].name === 'AnyStringDict' && adts[ai].methods.has(field)) {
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
            const m = adts[tEntry.adtId];
            if (m && (m.methods.has(field) || (m.name === 'Array' && field === 'sort-nums'))) {
              matchedMethodAdts.add(tEntry.adtId);
            }
          }
        }
        if (matchedMethodAdts.size === 1) {
          const aid = [...matchedMethodAdts][0];
          const uLvl = dObj.level;
          const pArgs = adts[aid].paramIds.map(() => freshUVar(uLvl));
          unify(dObj, makeAdtITy(aid, pArgs), loc);
          dObj = deref(dObj);
        }
      }
      if (dObj.tag === 'uvar' && dObj.generalizedParamId === undefined) {
        if (dictAdtId >= 0) {
          unify(dObj, makeAdtITy(dictAdtId, [freshUVar(dObj.level)]), loc);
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
              const m = adts[tEntry.adtId];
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
            for (let ai = 0; ai < adts.length; ai++) {
              if (adts[ai].name === 'Color' && adts[ai].variants.length === 1 && adts[ai].paramIds.length === 0) {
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
            unify(dObj, makeAdtITy(colorAdtId, []), loc);
            dObj = deref(dObj);
          } else {
            let anyAdtHasField = false;
            if (callArgs === undefined && (explicitTyArgs === undefined || explicitTyArgs.length === 0)) {
              for (const tEntry of scope.types.values()) {
                if (tEntry.kind === 'adt') {
                  const m = adts[tEntry.adtId];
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
                existing = { ty: freshUVar(dObj.level), loc };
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
              deferredDotNodes.push(ddNode);
              return { iexpr: ddNode, ty: existing.ty };
            }
            if (explicitTyArgs && explicitTyArgs.length > 0) {
              const inferredCallArgs = callArgs
                ? callArgs.map((ca) => {
                    const r = inferExpr(ca, ctx, scope, level);
                    return { ir: r.iexpr, ty: r.ty, loc: ca.l };
                  })
                : undefined;
              const resTy = freshUVar(level);
              if (expectedTy !== undefined && callArgs !== undefined) {
                constrainSub(resTy, expectedTy, loc);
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
              deferredPolyDotNodes.push(dpdNode);
              return { iexpr: dpdNode, ty: resTy };
            }
            const fTy = freshUVar(dObj.level);
            const rTail = freshRUVar(dObj.level, [iklit(field)]);
            const openTy = ityOpenRec({
              entries: [{ key: iklit(field), ty: fTy }],
              tail: rTail,
              ordered: false,
            });
            unify(dObj, openTy, loc);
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
      const baseResTy = isMeth ? ityArrow(drf.params, drf.ret, drf.isPolyMeth) : drf;
      const baseProjIr: IExpr = {
        tag: 'iget_field',
        expr: objIr,
        recTy: dObj,
        field,
        resTy: baseResTy,
        eraseMeth: isMeth,
        loc,
      };
      const unwrappedPolyMethIr: IExpr =
        baseResTy.tag === 'arrow' && baseResTy.isPolyMeth && baseResTy.params.length === 0
          ? { tag: 'iapp', fn: baseProjIr, fnParamTys: [], fnRetTy: baseResTy.ret, args: [], loc }
          : baseProjIr;
      const unwrappedPolyMethTy: ITy =
        baseResTy.tag === 'arrow' && baseResTy.isPolyMeth && baseResTy.params.length === 0
          ? baseResTy.ret
          : baseResTy;
      const { ir: projIr, ty: curTy } = instantiateFieldForallIfNeeded(
        unwrappedPolyMethIr,
        unwrappedPolyMethTy,
        field,
        explicitTyArgs,
        level,
        loc
      );
      if (callArgs !== undefined) {
        return finishAppOnInferredFn(loc, projIr, curTy, callArgs, ctx, scope, level, expectedTy, field);
      }
      return { iexpr: projIr, ty: curTy };
    }

    if (dObj.tag === 'open_rec') {
      const ns = normalizeISchema(dObj.schema);
      let fEntry = lookupISchemaEntry(ns, iklit(field));
      if (!fEntry && ns.tail.tag === 'ruvar' && ns.tail.generalizedParamId === undefined) {
        for (const av of ns.tail.avoid) requireKeyApart(iklit(field), av, loc);
        const fTy = freshUVar(ns.tail.level);
        const nextR = freshRUVar(ns.tail.level, [...ns.tail.avoid, iklit(field)]);
        ns.tail.linkSchema = {
          entries: [{ key: iklit(field), ty: fTy }],
          tail: nextR,
          ordered: false,
        };
        fEntry = { key: iklit(field), ty: fTy };
      }
      if (!fEntry && ns.tail.tag === 'slush') {
        fEntry = { key: iklit(field), ty: schemaJoinAllCols(ns, loc) };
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
      const baseResTy = isMeth ? ityArrow(drf.params, drf.ret, drf.isPolyMeth) : drf;
      const baseProjIr: IExpr = {
        tag: 'iget_field',
        expr: objIr,
        recTy: dObj,
        field,
        resTy: baseResTy,
        eraseMeth: isMeth,
        loc,
      };
      const unwrappedOpenPolyIr: IExpr =
        baseResTy.tag === 'arrow' && baseResTy.isPolyMeth && baseResTy.params.length === 0
          ? { tag: 'iapp', fn: baseProjIr, fnParamTys: [], fnRetTy: baseResTy.ret, args: [], loc }
          : baseProjIr;
      const unwrappedOpenPolyTy: ITy =
        baseResTy.tag === 'arrow' && baseResTy.isPolyMeth && baseResTy.params.length === 0
          ? baseResTy.ret
          : baseResTy;
      const { ir: projIr, ty: curTy } = instantiateFieldForallIfNeeded(
        unwrappedOpenPolyIr,
        unwrappedOpenPolyTy,
        field,
        explicitTyArgs,
        level,
        loc
      );
      if (callArgs !== undefined) {
        return finishAppOnInferredFn(loc, projIr, curTy, callArgs, ctx, scope, level, expectedTy, field);
      }
      return { iexpr: projIr, ty: curTy };
    }

    if (dObj.tag === 'row') {
      if (explicitTyArgs && explicitTyArgs.length > 0) {
        throw new StaticTypeError(`Row method '${field}' does not take type arguments`, loc);
      }
      return inferRowMethodAccess(loc, objIr, dObj, field, callArgs, ctx, scope, level);
    }

    if (dObj.tag === 'table') {
      if (explicitTyArgs && explicitTyArgs.length > 0) {
        throw new StaticTypeError(`Table method '${field}' does not take type arguments`, loc);
      }
      return inferTableMethodAccess(loc, objIr, dObj, field, callArgs, ctx, scope, level);
    }

    if (dObj.tag === 'data') {
      const meta = adts[dObj.adtId];
      if (meta.name === 'List' && (field === 'sort' || field === 'stable-sort') && dObj.args.length === 1) {
        const elemTy = deref(dObj.args[0].ty);
        const helperName = elemTy.tag === 'num' ? 'sort-nums' : (elemTy.tag === 'str' || elemTy.tag === 'sing_str') ? 'sort-strs' : undefined;
        if (helperName !== undefined) {
          const listsMod = getLoadedTroveWithDep('lists');
          const sortRef = listsMod?.values.get(helperName);
          if (sortRef && sortRef.kind === 'def') {
            const targetListTy = makeAdtITy(dObj.adtId, [elemTy.tag === 'num' ? ityNum : ityStr]);
            const coercedObj: IExpr = { tag: 'iascribe', expr: objIr, targetTy: targetListTy, loc };
            if (callArgs !== undefined) {
              if (callArgs.length !== 0) {
                throw new StaticTypeError(`Method '${field}' expects 0 arguments, got ${callArgs.length}`, loc);
              }
              const { iexpr: fnIr } = inferGlobalRefExpr(sortRef, level, loc);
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
            const { iexpr: fnIr } = inferGlobalRefExpr(sortRef, level, loc);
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
        const arraysMod = getLoadedTroveWithDep('arrays');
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
          unify(dObj.args[0].ty, ityNum, loc);
          const targetArrTy = makeAdtITy(dObj.adtId, [ityNum]);
          const coercedObj: IExpr = { tag: 'iascribe', expr: objIr, targetTy: targetArrTy, loc };
          const { iexpr: fnIr } = inferGlobalRefExpr(sortRef, level, loc);
          if (callArgs !== undefined) {
            if (callArgs.length !== 1) {
              throw new StaticTypeError(`Method 'sort-nums' expects 1 argument, got ${callArgs.length}`, loc);
            }
            const { iexpr: ascRaw, ty: ascTy } = inferExpr(callArgs[0], ctx, scope, level, ityBool);
            constrainSub(ascTy, ityBool, callArgs[0].l);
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
        throw new StaticTypeError(formatMissingAdtFieldMsg(meta, field), loc);
      }
      const allCovered = matchingBranches.length === meta.variants.length;
      const elseBr: IExpr | undefined = allCovered
        ? undefined
        : {
            tag: 'iraise',
            expr: {
              tag: 'iascribe',
              expr: { tag: 'ilit', lit: { tag: 'str', val: `field '${field}' not found` }, ty: tySingStr(colKeyLit(`field '${field}' not found`)), loc },
              targetTy: ityStr,
              loc,
            },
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
        const duField = deref(uFieldTy);
        const coercedRecTy = ityRecord([{ name: field, ty: duField }]);
        const baseProjIr: IExpr = {
          tag: 'iget_field',
          expr: { tag: 'iascribe', expr: objIr, targetTy: coercedRecTy, loc },
          recTy: coercedRecTy,
          field,
          resTy: duField,
          eraseMeth: false,
          loc,
        };
        const unwUnionIr: IExpr =
          duField.tag === 'arrow' && duField.isPolyMeth && duField.params.length === 0
            ? { tag: 'iapp', fn: baseProjIr, fnParamTys: [], fnRetTy: duField.ret, args: [], loc }
            : baseProjIr;
        const unwUnionTy: ITy =
          duField.tag === 'arrow' && duField.isPolyMeth && duField.params.length === 0
            ? duField.ret
            : duField;
        const { ir: projIr, ty: curTy } = instantiateFieldForallIfNeeded(
          unwUnionIr,
          unwUnionTy,
          field,
          explicitTyArgs,
          level,
          loc
        );
        if (callArgs !== undefined) {
          return finishAppOnInferredFn(loc, projIr, curTy, callArgs, ctx, scope, level, expectedTy, field);
        }
        return { iexpr: projIr, ty: curTy };
      }
    }

    throw new StaticTypeError(
      `Cannot access field '${field}' on non-object value of type ${formatITyForUser(dObj)}`,
      loc
    );
  }

  function isDeferredLamArg(arg: A.Expr): boolean {
    const u = unwrapParens(arg);
    if (curryUnderscoreExpr(u) !== undefined) return true;
    if (!A.isSLam(u)) return false;
    return u.args.some((b) => A.isSBind(b) && A.isABlank(b.ann));
  }

  function inferCallArgsWithDeferredLams(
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
      } else if (deref(paramTys[i]).tag === 'sing_str') {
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
      let { iexpr, ty } = inferExpr(args[i], ctx, scope, level, paramTys[i]);
      if (!pIsForall) {
        const inst = instantiateFieldForallIfNeeded(iexpr, ty, '<arg>', undefined, level, args[i].l);
        iexpr = inst.ir;
        ty = inst.ty;
      }
      const argCtxLabel = calleeName
        ? `in argument ${i + 1} of '${calleeName}'`
        : `in argument ${i + 1}`;
      withDiagContext(argCtxLabel, () => {
        constrainSub(ty, paramTys[i], args[i].l);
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

  function finishAppOnInferredFn(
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
        const uv = freshUVar(level);
        fnTy = substSkolemsITy(new Map([[dc.paramId, uv]]), dc.body);
        fnIr = { tag: 'ityapp', expr: fnIr, argTy: uv, resTy: fnTy, loc };
      } else if (dc.tag === 'forall_db') {
        const uv = freshUVar(level);
        fnTy = substITyDb0(uv, dc.body, 0);
        fnIr = { tag: 'ityapp', expr: fnIr, argTy: uv, resTy: fnTy, loc };
      } else if (dc.tag === 'forall_key_skolem') {
        const kv = freshKUVar(level, dc.avoid);
        fnTy = substSkolemsAll({ ty: new Map(), key: new Map([[dc.paramId, kv]]), row: new Map() }, dc.body);
        fnIr = { tag: 'ikeyapp', expr: fnIr, argKey: kv, avoid: dc.avoid, resTy: fnTy, loc };
      } else if (dc.tag === 'forall_key_db') {
        const kv = freshKUVar(level, dc.avoid);
        fnTy = substIKeyDb0(kv, dc.body, 0);
        fnIr = { tag: 'ikeyapp', expr: fnIr, argKey: kv, avoid: dc.avoid, resTy: fnTy, loc };
      } else if (dc.tag === 'forall_row_skolem') {
        const rv = freshRUVar(level, dc.avoid);
        const rSch: ISchema = { entries: [], tail: rv, ordered: false };
        fnTy = substSkolemsAll({ ty: new Map(), key: new Map(), row: new Map([[dc.paramId, rSch]]) }, dc.body);
        fnIr = { tag: 'irowapp', expr: fnIr, argSchema: rSch, avoid: dc.avoid, resTy: fnTy, loc };
      } else if (dc.tag === 'forall_row_db') {
        const rv = freshRUVar(level, dc.avoid);
        const rSch: ISchema = { entries: [], tail: rv, ordered: false };
        fnTy = substIRowDb0(rSch, dc.body, 0, 0, 0);
        fnIr = { tag: 'irowapp', expr: fnIr, argSchema: rSch, avoid: dc.avoid, resTy: fnTy, loc };
      } else {
        break;
      }
    }
    const dFn = deref(fnTy);
    if (dFn.tag === 'arrow') {
      if (dFn.params.length !== args.length) {
        const fnLabel = calleeName ? `Function '${calleeName}'` : 'Function';
        const expWords = dFn.params.length === 1 ? '1 argument' : `${dFn.params.length} arguments`;
        throw new StaticTypeError(
          `${fnLabel} expects ${expWords}, got ${args.length}`,
          loc
        );
      }
      const argIrs = inferCallArgsWithDeferredLams(
        args,
        dFn.params,
        ctx,
        scope,
        level,
        () => {
          if (expectedTy !== undefined && hasActiveUVar(dFn.ret)) {
            constrainSub(dFn.ret, expectedTy, loc);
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
    throw new StaticTypeError(
      `Attempted to call a non-function value of type ${formatITyForUser(dFn)}`,
      loc
    );
  }

  function tryInferStaticTableFromColumn(
    loc: Loc,
    args: readonly A.Expr[],
    ctx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number
  ): { iexpr: IExpr; ty: ITy } | undefined {
    if (args.length !== 2) return undefined;
    const { ir: colIr, ty: colTy } = inferColKeyArg(args[0], ctx, scope, level);
    if (colTy.tag !== 'sing_str') return undefined;
    const listAdtId = ensureListAdtId(loc);
    const valTy = freshUVar(level);
    const expLstTy = makeAdtITy(listAdtId, [valTy]);
    const { iexpr: lstIr, ty: lstTy } = inferExpr(args[1], ctx, scope, level, expLstTy);
    constrainSub(lstTy, expLstTy, args[1].l);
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

  function detectCtorOrigin(
    rhsAst: A.Expr,
    ctx: readonly LocalEntry[],
    scope: ScopeEnv
  ): { readonly modName: string; readonly exportName: string } | undefined {
    const u = unwrapParens(rhsAst);
    const known: readonly [string, string][] = [
      ['lists', 'list'],
      ['arrays', 'array'],
      ['sets', 'set'],
      ['sets', 'list-set'],
      ['sets', 'tree-set'],
      ['string-dict', 'string-dict'],
      ['string-dict', 'mutable-string-dict'],
      ['str-dict', 'string-dict'],
      ['str-dict', 'mutable-string-dict'],
      ['tables', 'raw-row'],
      ['tables', 'table-from-columns'],
      ['tables', 'table-from-rows'],
      ['matrices', 'vector'],
      ['matrices', 'row-matrix'],
      ['matrices', 'col-matrix'],
      ['matrices', 'vector3d'],
    ];
    for (const [mName, eName] of known) {
      if (isTroveExportedCtor(u, mName, eName, ctx, scope)) {
        return { modName: mName, exportName: eName };
      }
    }
    return undefined;
  }

  function isTroveExportedCtor(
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
        const mod = compiledTroveModules.get(modName);
        return mod !== undefined && scopeHit === mod.values.get(exportName);
      }
    }
    if (A.isSDot(ctorAst) && ctorAst.field === exportName && A.isSId(unwrapParens(ctorAst.obj))) {
      const mAlias = (unwrapParens(ctorAst.obj) as A.SId).id.toname();
      if (lookupLocal(mAlias, ctx) !== undefined) return false;
      const mod = scope.modules.get(mAlias);
      const targetMod = compiledTroveModules.get(modName);
      return mod !== undefined && targetMod !== undefined && mod === targetMod;
    }
    return false;
  }

  function buildUsingRowLambda(
    loc: Loc,
    tblSchema: ISchema,
    binds: readonly A.Bind[],
    bodyAst: A.Expr,
    outerCtx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number,
    expectedBodyTy?: ITy
  ): { lamIr: IExpr; rowTy: ITy; bodyTy: ITy } {
    const ns = normalizeISchema(tblSchema);
    const rowTy = ityRow({ entries: ns.entries, tail: ns.tail, ordered: false });
    const rowEntry: LocalEntry = { name: null, scheme: { binders: [], bodyTy: rowTy }, shadowedInFrame: false };
    let curCtx: LocalEntry[] = [rowEntry, ...outerCtx];
    const colBindings: { colName: string; colTy: ITy; loc: Loc }[] = [];
    const seenCols = new Set<string>();

    for (let i = 0; i < binds.length; i++) {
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
        for (const av of ns.tail.avoid) requireKeyApart(iklit(colName), av, b.l);
        const fTy = freshUVar(ns.tail.level);
        const nextR = freshRUVar(ns.tail.level, [...ns.tail.avoid, iklit(colName)]);
        ns.tail.linkSchema = {
          entries: [{ key: iklit(colName), ty: fTy }],
          tail: nextR,
          ordered: false,
        };
        cellTy = fTy;
      } else if (ns.tail.tag === 'slush') {
        cellTy = schemaJoinAllCols(ns, b.l);
      } else {
        throw new StaticCompileError('missing-column', `Table does not have column '${colName}'${formatAvailableColsSuffix(ns)}`, b.l);
      }
      if (!A.isABlank(b.ann)) {
        const annTy = resolveAnn(b.ann, scope, level, curCtx, false, true);
        constrainSub(cellTy, annTy, b.l);
        cellTy = annTy;
      }
      colBindings.push({ colName, colTy: cellTy, loc: b.l });
      curCtx = [{ name: colName, scheme: { binders: [], bodyTy: cellTy }, shadowedInFrame: false }, ...curCtx];
    }

    const { iexpr: rawBodyIr, ty: rawBodyTy } = inferExpr(bodyAst, curCtx, scope, level, expectedBodyTy);
    let finalBodyTy = rawBodyTy;
    if (expectedBodyTy !== undefined) {
      constrainSub(rawBodyTy, expectedBodyTy, bodyAst.l);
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
    const curried = curryUnderscoreExpr(expr);
    if (curried !== undefined) {
      return inferExpr(curried, ctx, scope, level, expectedTy);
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
      const rawLit: IExpr = {
        tag: 'ilit',
        lit: { tag: 'str', val: expr.s },
        ty: tySingStr(colKeyLit(expr.s)),
        loc: expr.l,
      };
      if (expectedTy !== undefined && deref(expectedTy).tag === 'sing_str') {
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
        throw new StaticTypeError("Underscore '_' cannot be used as an expression", expr.l);
      }
      const name = expr.id.toname();
      const locHit = lookupLocal(name, ctx);
      if (locHit !== undefined) {
        if (locHit.refKind !== undefined) {
          const elemTy = locHit.scheme.bodyTy;
          const refBvar: IExpr = { tag: 'ibvar', idx: locHit.idx, ty: ityRef(elemTy), loc: expr.l };
          const rawDeref: IExpr = { tag: 'ideref', ref: refBvar, elemTy, loc: expr.l };
          if (locHit.refKind === 'letrec-uninit') {
            const errMod = compiledTroveModules.get('error') ?? compileTroveModule('error', expr.l);
            const uninitCtor = errMod.values.get('uninitialized-id');
            const raiseRtRef = errMod.values.get('raise-runtime-error');
            if (uninitCtor && raiseRtRef) {
              const { iexpr: ctorFn, ty: ctorFnTy } = inferGlobalRefExpr(uninitCtor, level, expr.l);
              const { iexpr: raiseRtFn, ty: raiseRtFnTy } = inferGlobalRefExpr(raiseRtRef, level, expr.l);
              const dCtor = deref(ctorFnTy) as Extract<ITy, { tag: 'arrow' }>;
              const dRaiseRt = deref(raiseRtFnTy) as Extract<ITy, { tag: 'arrow' }>;
              const bTag: IExpr = { tag: 'ibvar', idx: 0, ty: ityStr, loc: expr.l };
              const bPayload: IExpr = { tag: 'ibvar', idx: 1, ty: ityTop, loc: expr.l };
              const uninitVal: IExpr = {
                tag: 'iapp',
                fn: shiftIExprBvars(ctorFn, 2, 0),
                fnParamTys: dCtor.params,
                fnRetTy: dCtor.ret,
                args: [
                  { tag: 'iascribe', expr: { tag: 'ilit', lit: { tag: 'bool', val: false }, ty: tyBool, loc: expr.l }, targetTy: ityTop, loc: expr.l },
                  mkStrLitAsStr(name, expr.l),
                ],
                loc: expr.l,
              };
              const callRaiseRt: IExpr = {
                tag: 'iapp',
                fn: shiftIExprBvars(raiseRtFn, 2, 0),
                fnParamTys: dRaiseRt.params,
                fnRetTy: dRaiseRt.ret,
                args: [uninitVal],
                loc: expr.l,
              };
              const isUninit: IExpr = {
                tag: 'iprim',
                prim: 'str-equal',
                paramTys: [tyStr, tyStr],
                retTy: tyBool,
                args: [bTag, mkStrLitAsStr('uninitialized', expr.l)],
                loc: expr.l,
              };
              const hBody: IExpr = {
                tag: 'iif',
                cond: isUninit,
                thenBranch: callRaiseRt,
                elseBranch: { tag: 'iraise', expr: bPayload, loc: expr.l },
                joinTy: elemTy,
                loc: expr.l,
              };
              return {
                iexpr: {
                  tag: 'itry_catch',
                  body: rawDeref,
                  handler: { tag: 'ilam', params: [ityStr, ityTop], body: hBody, retTy: elemTy, loc: expr.l },
                  resTy: elemTy,
                  loc: expr.l,
                },
                ty: elemTy,
              };
            }
          }
          return {
            iexpr: rawDeref,
            ty: elemTy,
          };
        }
        const fullTy = wrapPolyBindersITy(locHit.scheme.binders, locHit.scheme.bodyTy);
        const base: IExpr = { tag: 'ibvar', idx: locHit.idx, ty: fullTy, recSelfSig: locHit.recSelfSig, loc: expr.l };
        const { ty, polyArgs } = instantiateScheme(locHit.scheme, level, undefined, expr.l);
        return {
          iexpr: applyIPolyApps(base, polyArgs, ty, expr.l),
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
      const builtinTypeNames = new Set([
        'Number', 'String', 'Boolean', 'Nothing', 'Any',
        'Table', 'OrderedTable', 'Row', 'Ref', 'RawArray', 'Union',
      ]);
      if (scope.types.has(name) || builtinTypeNames.has(name)) {
        throw new StaticTypeError(`Unbound identifier '${name}' ('${name}' is a type, not a value)`, expr.l);
      }
      const candidates: string[] = [];
      for (const le of ctx) {
        if (le.name !== null) candidates.push(le.name);
      }
      for (const vk of scope.values.keys()) candidates.push(vk);
      for (const mk of scope.modules.keys()) candidates.push(mk);
      for (const bk of getBuiltinValueNames(contextName)) candidates.push(bk);
      const hint = suggestClosestIdentifier(name, candidates);
      const suffix = hint !== undefined ? ` — did you mean '${hint}'?` : '';
      throw new StaticTypeError(`Unbound identifier '${name}'${suffix}`, expr.l);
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
          if (locHit.refKind !== undefined) {
            const elemTy = deref(locHit.scheme.bodyTy);
            const refBvar: IExpr = { tag: 'ibvar', idx: locHit.idx, ty: ityRef(elemTy), loc: expr.l };
            const derefIr: IExpr = { tag: 'ideref', ref: refBvar, elemTy, loc: expr.l };
            const unwIr: IExpr =
              elemTy.tag === 'arrow' && elemTy.isPolyMeth && elemTy.params.length === 0
                ? { tag: 'iapp', fn: derefIr, fnParamTys: [], fnRetTy: elemTy.ret, args: [], loc: expr.l }
                : derefIr;
            const unwTy: ITy =
              elemTy.tag === 'arrow' && elemTy.isPolyMeth && elemTy.params.length === 0 ? elemTy.ret : elemTy;
            const inst = instantiateFieldForallIfNeeded(unwIr, unwTy, name, explicitTyArgs, level, expr.l);
            return { iexpr: inst.ir, ty: inst.ty };
          }
          const fullTy = wrapPolyBindersITy(locHit.scheme.binders, locHit.scheme.bodyTy);
          const base: IExpr = { tag: 'ibvar', idx: locHit.idx, ty: fullTy, recSelfSig: locHit.recSelfSig, loc: expr.l };
          const { ty, polyArgs } = instantiateScheme(locHit.scheme, level, explicitTyArgs, expr.l);
          return { iexpr: applyIPolyApps(base, polyArgs, ty, expr.l), ty };
        }
        const gRef = scope.values.get(name);
        if (gRef !== undefined) {
          return inferGlobalRefExpr(gRef, level, expr.l, explicitTyArgs);
        }
      }
      const { iexpr: baseIr, ty: baseTy } = inferExpr(expr.expr, ctx, scope, level);
      const dBase = deref(baseTy);
      const unwBaseIr: IExpr =
        dBase.tag === 'arrow' && dBase.isPolyMeth && dBase.params.length === 0
          ? { tag: 'iapp', fn: baseIr, fnParamTys: [], fnRetTy: dBase.ret, args: [], loc: expr.l }
          : baseIr;
      const unwBaseTy: ITy =
        dBase.tag === 'arrow' && dBase.isPolyMeth && dBase.params.length === 0 ? dBase.ret : dBase;
      const inst = instantiateFieldForallIfNeeded(unwBaseIr, unwBaseTy, '<expr>', explicitTyArgs, level, expr.l);
      return { iexpr: inst.ir, ty: inst.ty };
    }
    if (A.isSDot(expr)) {
      return inferDotAccess(expr.l, expr.obj, expr.field, undefined, undefined, ctx, scope, level, expectedTy);
    }
    if (A.isSGetBang(expr)) {
      const { iexpr: rawObjIr, ty: rawObjTy } = inferExpr(expr.obj, ctx, scope, level);
      const { ir: objIr, ty: objTy } = unwrapMuExpr(rawObjIr, rawObjTy, expr.l);
      let dObj = deref(objTy);
      if (dObj.tag === 'uvar' && dObj.generalizedParamId === undefined) {
        const elemTy = freshUVar(dObj.level);
        const rTail = freshRUVar(dObj.level, [iklit(expr.field)]);
        unify(
          dObj,
          ityOpenRec({ entries: [{ key: iklit(expr.field), ty: ityRef(elemTy) }], tail: rTail, ordered: false }),
          expr.l
        );
        dObj = deref(dObj);
      }
      if (dObj.tag === 'data') {
        const meta = adts[dObj.adtId];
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
            if (isMut) {
              const instElemTy = substSkolemsITy(map, meta.variantElemITys[vIdx][fPos].ty);
              joinedFieldTy = joinedFieldTy === undefined ? instElemTy : joinInferTypes(joinedFieldTy, instElemTy, expr.l);
              matchingBranches.push({
                varIdx: vIdx,
                body: {
                  tag: 'ideref',
                  ref: { tag: 'ibvar', idx: fPos, ty: instStoredFTy, loc: expr.l },
                  elemTy: instElemTy,
                  loc: expr.l,
                },
              });
            } else {
              joinedFieldTy =
                joinedFieldTy === undefined ? instStoredFTy : joinInferTypes(joinedFieldTy, instStoredFTy, expr.l);
              matchingBranches.push({
                varIdx: vIdx,
                body: { tag: 'ibvar', idx: fPos, ty: instStoredFTy, loc: expr.l },
              });
            }
          }
        }
        if (matchingBranches.length === 0 || joinedFieldTy === undefined) {
          throw new StaticTypeError(`Type '${meta.name}' has no field '${expr.field}'`, expr.l);
        }
        const allCovered = matchingBranches.length === meta.variants.length;
        const elseBr: IExpr | undefined = allCovered
          ? undefined
          : {
              tag: 'iraise',
              expr: {
                tag: 'iascribe',
                expr: {
                  tag: 'ilit',
                  lit: { tag: 'str', val: `field '${expr.field}' not found` },
                  ty: tySingStr(colKeyLit(`field '${expr.field}' not found`)),
                  loc: expr.l,
                },
                targetTy: ityStr,
                loc: expr.l,
              },
              loc: expr.l,
            };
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
      const dotRes = inferDotAccess(expr.l, expr.obj, expr.field, undefined, undefined, ctx, scope, level);
      const dDot = deref(dotRes.ty);
      if (dDot.tag === 'ref') {
        if (expectedTy !== undefined) {
          constrainSub(dDot.ty, expectedTy, expr.l);
        }
        return {
          iexpr: { tag: 'ideref', ref: dotRes.iexpr, elemTy: dDot.ty, loc: expr.l },
          ty: dDot.ty,
        };
      }
      if (dDot.tag === 'uvar' && dDot.generalizedParamId === undefined) {
        const elemTy = freshUVar(dDot.level);
        unify(dDot, ityRef(elemTy), expr.l);
        if (expectedTy !== undefined) {
          constrainSub(elemTy, expectedTy, expr.l);
        }
        return {
          iexpr: { tag: 'ideref', ref: dotRes.iexpr, elemTy, loc: expr.l },
          ty: elemTy,
        };
      }
      if (expectedTy !== undefined) {
        constrainSub(dotRes.ty, expectedTy, expr.l);
      }
      return dotRes;
    }
    if (A.isSUpdate(expr)) {
      const seenUpd = new Set<string>();
      const updFields: A.SDataField[] = [];
      for (const f of expr.fields) {
        if (!A.isSDataField(f)) {
          throw new StaticTypeError('Ref update !{ ... } only supports value fields', f.l);
        }
        if (seenUpd.has(f.name)) {
          throw new StaticTypeError(`Duplicate field '${f.name}' in ref update`, f.l);
        }
        seenUpd.add(f.name);
        updFields.push(f);
      }
      const { iexpr: rawSupeIr, ty: rawSupeTy } = inferExpr(expr.supe, ctx, scope, level);
      const { ir: supeIr, ty: unwSupeTy } = unwrapMuExpr(rawSupeIr, rawSupeTy, expr.l);
      let dSupe = deref(unwSupeTy);
      if (dSupe.tag === 'uvar' && dSupe.generalizedParamId === undefined) {
        const uLvl = dSupe.level;
        const rTail = freshRUVar(
          uLvl,
          updFields.map((uf) => iklit(uf.name))
        );
        const entries: ISchemaEntry[] = updFields.map((uf) => ({
          key: iklit(uf.name),
          ty: ityRef(freshUVar(uLvl)),
        }));
        unify(dSupe, ityOpenRec({ entries, tail: rTail, ordered: false }), expr.l);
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
              const newElem = freshUVar(ns.tail.level);
              const newRef = ityRef(newElem);
              const nextTail = freshRUVar(ns.tail.level, [...ns.tail.avoid, iklit(uf.name)]);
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
            elemTy = freshUVar(dfTy.level);
            storedRefTy = ityRef(elemTy);
            unify(dfTy, storedRefTy, uf.l);
          } else {
            throw new StaticTypeError(`Cannot update non-ref field '${uf.name}'`, uf.l);
          }
          const { iexpr: vIr, ty: vTy } = inferExpr(
            uf.value,
            ctx,
            scope,
            level,
            hasActiveUVar(elemTy) ? undefined : elemTy
          );
          constrainSub(vTy, elemTy, uf.value.l);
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
          const shiftedVal = shiftIExprBvars(up.valIr, i + 1, 0);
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
      const meta = adts[dSupe.adtId];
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
              unify(storedRefTy, instStored, uf.l);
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
        const { iexpr: vIr, ty: vTy } = inferExpr(uf.value, ctx, scope, level, targetElemTy);
        for (const vet of variantElemTys) {
          constrainSub(vTy, vet, uf.value.l);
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
          : {
              tag: 'iraise',
              expr: {
                tag: 'iascribe',
                expr: {
                  tag: 'ilit',
                  lit: { tag: 'str', val: `field '${up.field}' not found` },
                  ty: tySingStr(colKeyLit(`field '${up.field}' not found`)),
                  loc: up.loc,
                },
                targetTy: ityStr,
                loc: up.loc,
              },
              loc: up.loc,
            };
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
        const shiftedVal = shiftIExprBvars(up.valIr, i + 1, 0);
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
        const { iexpr: valIr, ty: valTy } = inferExpr(expr.value, ctx, scope, level, elemTy);
        constrainSub(valTy, elemTy, expr.value.l);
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
        const { iexpr: valIr, ty: valTy } = inferExpr(expr.value, ctx, scope, level, elemTy);
        constrainSub(valTy, elemTy, expr.value.l);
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
      if (expectedTy !== undefined) {
        const de = deref(expectedTy);
        if (de.tag === 'raw_array') {
          elemExpected = de.ty;
        }
      }
      if (expr.values.length === 0) {
        const elemTy = elemExpected ?? freshUVar(level);
        return {
          iexpr: { tag: 'iraw_array_lit', elemTy, elems: [], loc: expr.l },
          ty: ityRawArray(elemTy),
        };
      }
      const elemHint = elemExpected !== undefined && deref(elemExpected).tag !== 'uvar' ? elemExpected : undefined;
      const valIrs: IExpr[] = [];
      let elemTy: ITy | undefined = undefined;
      for (const vAst of expr.values) {
        const { iexpr: vIr, ty: vTy } = inferExpr(vAst, ctx, scope, level, elemHint);
        valIrs.push(vIr);
        elemTy = elemTy === undefined ? vTy : joinInferTypes(elemTy, vTy, vAst.l);
      }
      if (elemExpected === undefined && deref(elemTy!).tag === 'sing_str') {
        elemTy = ityStr;
      }
      if (elemExpected !== undefined) {
        constrainSub(elemTy!, elemExpected, expr.l);
        elemTy = elemExpected;
      }
      return {
        iexpr: { tag: 'iraw_array_lit', elemTy: elemTy!, elems: valIrs, loc: expr.l },
        ty: ityRawArray(elemTy!),
      };
    }
    if (A.isSReactor(expr)) {
      const reactorsMod = compileTroveModule('reactors', expr.l);
      const imageMod = compileTroveModule('image', expr.l);
      const optionMod = compileTroveModule('option', expr.l);
      const listsMod = compileTroveModule('lists', expr.l);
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
      const imageITy = makeAdtITy(imageAdtId, []);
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
              'well-formed-error',
              'A reactor option with arguments must be written `on(event-source)`, `to(event-sink)`, or `on-to(event-source, event-sink)`, but found one named `' +
                m.name +
                '`',
              m.l
            );
          }
          if (m.args.length !== spec[1]) {
            throw new StaticCompileError(
              'well-formed-error',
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
          throw new StaticCompileError('well-formed-error', 'A reactor cannot contain method fields', m.l);
        }
        if (!A.isSDataField(m)) {
          throw new StaticTypeError('Reactor specification only accepts field: value entries', m.l);
        }
        if (!allowedFields.has(m.name)) {
          throw new StaticTypeError(`Unknown reactor configuration field '${m.name}'`, m.l);
        }
        if (byName.has(m.name)) {
          throw new StaticTypeError(`Duplicate reactor configuration field '${m.name}'`, m.l);
        }
        byName.set(m.name, m);
      }
      if (byName.has('on-key') && byName.has('on-raw-key')) {
        throw new StaticCompileError(
          'well-formed-error',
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
        const de = deref(expectedTy);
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
      const { iexpr: initIr, ty: rawInitTy } = inferExpr(initField.value, ctx, scope, level, expWTy);
      const wTy: ITy = expWTy !== undefined ? expWTy : widenSingStrForReactorInit(rawInitTy);
      constrainSub(rawInitTy, wTy, initField.l);

      const buildHandlerOpt = (fieldName: string, handlerTy: ITy): { ir: IExpr; optTy: ITy } => {
        const optTy = makeAdtITy(optAdtId, [handlerTy]);
        const f = byName.get(fieldName);
        if (!f) {
          const { iexpr: nIr } = inferGlobalRefExpr(noneRef, level, expr.l, [handlerTy]);
          return { ir: nIr, optTy };
        }
        let hIr: IExpr;
        try {
          const inf = inferExpr(f.value, ctx, scope, level, handlerTy);
          hIr = inf.iexpr;
          constrainSub(inf.ty, handlerTy, f.value.l);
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
              `Reactor '${fieldName}' handler is incompatible with state type ${formatITyForUser(wTy)}${initLineNote}: ${subErr.rawMessage}`,
              f.value.l
            );
          }
          throw subErr;
        }
        const { iexpr: someFnIr } = inferGlobalRefExpr(someRef, level, f.l, [handlerTy]);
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
      const modifiersTy = ityRecord([
        { name: 'alt', ty: ityBool },
        { name: 'control', ty: ityBool },
        { name: 'meta', ty: ityBool },
        { name: 'shift', ty: ityBool },
      ]);
      const rawKeyEventTy = ityRecord([
        { name: 'action', ty: ityStr },
        { name: 'code', ty: ityNum },
        { name: 'key', ty: ityStr },
        { name: 'modifiers', ty: modifiersTy },
        { name: 'symbol', ty: ityStr },
      ]);
      const onRawKeyOpt = buildHandlerOpt('on-raw-key', ityArrow([wTy, rawKeyEventTy], wTy));
      const onMouseOpt = buildHandlerOpt('on-mouse', ityArrow([wTy, ityNum, ityNum, ityStr], wTy));
      const stopWhenOpt = buildHandlerOpt('stop-when', ityArrow([wTy], ityBool));

      const evHandlerTy = makeAdtITy(eventHandlerAdtId, [wTy]);
      const evHandlerListTy = makeAdtITy(listAdtId, [evHandlerTy]);
      const syntaxEventHandlerIrs: { ir: IExpr; loc: Loc }[] = [];
      for (const ef of eventFields) {
        if (ef.name === 'on') {
          const elemTy = freshUVar(level);
          const expSrcTy = makeAdtITy(eventSourceAdtId, [elemTy]);
          const srcInf = inferExpr(ef.args[0], ctx, scope, level, expSrcTy);
          constrainSub(srcInf.ty, expSrcTy, ef.args[0].l);
          const expHandlerTy = ityArrow([wTy, elemTy], wTy);
          const hInf = inferExpr(ef.value, ctx, scope, level, expHandlerTy);
          constrainSub(hInf.ty, expHandlerTy, ef.value.l);
          const { iexpr: onFnIr } = inferGlobalRefExpr(onRef, level, ef.l, [wTy, elemTy]);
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
          const msgTy = freshUVar(level);
          const expSinkTy = makeAdtITy(eventSinkAdtId, [msgTy]);
          const sinkInf = inferExpr(ef.args[0], ctx, scope, level, expSinkTy);
          constrainSub(sinkInf.ty, expSinkTy, ef.args[0].l);
          const expProjTy = ityArrow([wTy], msgTy);
          const pInf = inferExpr(ef.value, ctx, scope, level, expProjTy);
          constrainSub(pInf.ty, expProjTy, ef.value.l);
          const { iexpr: toFnIr } = inferGlobalRefExpr(toRef, level, ef.l, [wTy, msgTy]);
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
          const elemTy = freshUVar(level);
          const msgTy = freshUVar(level);
          const expSrcTy = makeAdtITy(eventSourceAdtId, [elemTy]);
          const expSinkTy = makeAdtITy(eventSinkAdtId, [msgTy]);
          const srcInf = inferExpr(ef.args[0], ctx, scope, level, expSrcTy);
          constrainSub(srcInf.ty, expSrcTy, ef.args[0].l);
          const sinkInf = inferExpr(ef.args[1], ctx, scope, level, expSinkTy);
          constrainSub(sinkInf.ty, expSinkTy, ef.args[1].l);
          const expReplyTy = ityArrow([wTy, elemTy], ityTuple([wTy, msgTy]));
          let rIr: IExpr;
          try {
            const rInf = inferExpr(ef.value, ctx, scope, level, expReplyTy);
            rIr = rInf.iexpr;
            constrainSub(rInf.ty, expReplyTy, ef.value.l);
          } catch (subErr: any) {
            if (subErr instanceof StaticTypeError) {
              throw new StaticTypeError(
                `The on-to handler must return a tuple {new-state; message}: ${subErr.rawMessage}`,
                subErr.loc || ef.value.l
              );
            }
            throw subErr;
          }
          const { iexpr: onToFnIr } = inferGlobalRefExpr(onToRef, level, ef.l, [wTy, elemTy, msgTy]);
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
        const oeInf = inferExpr(onEventField.value, ctx, scope, level, evHandlerListTy);
        constrainSub(oeInf.ty, evHandlerListTy, onEventField.value.l);
        evHandlersListIr = oeInf.iexpr;
      } else {
        const { iexpr: empIr } = inferGlobalRefExpr(emptyRef, level, expr.l, [evHandlerTy]);
        evHandlersListIr = empIr;
      }
      for (let i = syntaxEventHandlerIrs.length - 1; i >= 0; i--) {
        const item = syntaxEventHandlerIrs[i];
        const { iexpr: lnkFnIr } = inferGlobalRefExpr(linkRef, level, item.loc, [evHandlerTy]);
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
        const { iexpr: sIr, ty: sTy } = inferExpr(sptField.value, ctx, scope, level, ityNum);
        constrainSub(sTy, ityNum, sptField.value.l);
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
        const { iexpr: cIr, ty: cTy } = inferExpr(cwsField.value, ctx, scope, level, ityBool);
        constrainSub(cTy, ityBool, cwsField.value.l);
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
        const { iexpr: tIr, ty: tTy } = inferExpr(titleField.value, ctx, scope, level, ityStr);
        constrainSub(tTy, ityStr, titleField.value.l);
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

      const reactorTy = makeAdtITy(reactorAdtId, [wTy]);
      const { iexpr: mkFnIr } = inferGlobalRefExpr(makeReactorEventsRef, level, expr.l, [wTy]);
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
      const { iexpr: objIr, ty: objTy } = inferExpr(expr.obj, ctx, scope, level);
      let dObj = deref(objTy);
      if (dObj.tag === 'uvar' && dObj.generalizedParamId === undefined) {
        const rTail = freshRUVar(dObj.level);
        const rowGuess = ityRow({ entries: [], tail: rTail, ordered: false });
        unify(dObj, rowGuess, expr.l);
        dObj = deref(dObj);
      }
      if (dObj.tag === 'row') {
        return inferRowLookup(expr.l, objIr, dObj, expr.key, ctx, scope, level);
      }
      throw new StaticCompileError('type-error', 'Bracket indexing r[col] requires a Row value in Phase 3', expr.l);
    }
    if (A.isSTuple(expr)) {
      const isTopExpected = expectedTy !== undefined && deref(expectedTy).tag === 'top';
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
      if (expr.args.length < 1) {
        throw new StaticTypeError("Method must declare at least a 'self' parameter", expr.l);
      }
      const pKinds = inferTypeParamKinds(expr.params, [expr.ann], expr.args, expr.body);
      const { nextScope, binders: rawBinders } = withPolyTypeParams(expr.params, scope, pKinds);
      let expSelf: ITy | undefined = undefined;
      let expParams: readonly ITy[] | undefined = undefined;
      let expRet: ITy | undefined = undefined;
      if (expectedTy !== undefined && rawBinders.length === 0) {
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
        scheme: { binders: [], bodyTy: selfTy },
        shadowedInFrame: baseParamEntries.some((e) => e.name !== null && e.name === selfEntryName),
      };
      const baseCtx = [...baseParamEntries, selfEntry, ...ctx];
      const declaredRet = A.isABlank(expr.ann)
        ? (expRet ?? freshUVar(level))
        : resolveAnn(expr.ann, nextScope, level, baseCtx, false, true);
      const { iexpr: bodyIr, ty: bodyTy } = applyDestructOps(baseCtx, destructOps, (innerCtx) =>
        inferExpr(expr.body, innerCtx, nextScope, level, declaredRet)
      );
      constrainSub(bodyTy, declaredRet, bodyReturnLoc(expr.body));
      const binders = finalizeBindersAvoids(rawBinders);
      const { methIr: outIr, methTy: outTy } = buildMethodExprAndTy(
        binders,
        selfTy,
        paramTys,
        bodyIr,
        declaredRet,
        expr.l,
        selfBind.l
      );
      if (expr._check !== undefined && binders.length === 0) {
        const chkIr = inferCheckBlockExpr(expr._checkLoc ?? expr.l, 'method-where', expr._check, ctx, scope, level);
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
            throw new StaticTypeError(`Method '${f.name}' must declare at least a 'self' parameter`, f.l);
          }
        }
      }

      const isDataFieldMeth = (f: A.Member): boolean =>
        A.isSDataField(f) && A.isSMethod(unwrapParens(f.value));

      const { iexpr: rawBaseIr, ty: rawBaseTy } = inferExpr(expr.supe, ctx, scope, level);
      const dRawBase = deref(rawBaseTy);
      let { ir: unwBaseIr, ty: unwBaseTy } = unwrapMuExpr(rawBaseIr, rawBaseTy, expr.l);
      let dBase = deref(unwBaseTy);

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
              const m = adts[tEntry.adtId];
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
            const { iexpr: fIr, ty: fTy } = inferExpr(sf.value, ctx, scope, level);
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
            const resTy = freshUVar(dBase.level);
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
            deferredExtendNodes.push(deNode);
            return { iexpr: deNode, ty: resTy };
          }
        } else {
          const rTail = freshRUVar(dBase.level);
          unify(dBase, ityOpenRec({ entries: [], tail: rTail, ordered: false }), expr.supe.l);
          dBase = deref(dBase);
        }
      }

      if (dBase.tag === 'data') {
        const meta = adts[dBase.adtId];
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
            const { iexpr: fIr, ty: fTy } = inferExpr(sf.value, ctx, scope, level, expectedFTy);
            adtUpdates.push({
              name: sf.name,
              expr: fIr,
              ty: fTy,
              fieldLoc: sf.l,
              valLoc: sf.value.l,
            });
          }
        }
        const lowered = buildAdtFunctionalUpdateIExpr(unwBaseIr, dBase, adtUpdates, expr.l);
        return { iexpr: lowered, ty: dBase };
      }

      if (dBase.tag !== 'record' && dBase.tag !== 'open_rec') {
        throw new StaticCompileError(
          'extend-non-object',
          `Record extension .{ ... } requires an object/record value, got ${formatITyForUser(dBase)}`,
          expr.supe.l
        );
      }

      const dataUpdates = new Map<string, { ir: IExpr; ty: ITy }>();
      if (preInferredPlainUpdates !== undefined) {
        for (const u of preInferredPlainUpdates) {
          dataUpdates.set(u.name, { ir: u.expr, ty: u.ty });
        }
      } else {
        for (const f of expr.fields) {
          if (A.isSDataField(f) && !isDataFieldMeth(f)) {
            const { iexpr: fIr, ty: fTy } = inferExpr(f.value, ctx, scope, level);
            dataUpdates.set(f.name, { ir: fIr, ty: fTy });
          } else if (A.isSMutableField(f)) {
            const elemTy = A.isABlank(f.ann) ? freshUVar(level) : resolveAnn(f.ann, scope, level, ctx, false, true);
            const { iexpr: vIr, ty: vTy } = inferExpr(
              f.value,
              ctx,
              scope,
              level,
              hasActiveUVar(elemTy) ? undefined : elemTy
            );
            constrainSub(vTy, elemTy, f.value.l);
            dataUpdates.set(f.name, {
              ir: { tag: 'ialloc_ref', elemTy, init: vIr, loc: f.l },
              ty: ityRef(elemTy),
            });
          }
        }
      }

      let coercedBaseIr = unwBaseIr;
      let effectiveBaseTy: ITy = dBase;
      if (dBase.tag === 'record') {
        for (const bf of dBase.fields) {
          if (seenNames.has(bf.name)) continue;
          const dbf = deref(bf.ty);
          if (dbf.tag === 'meth') {
            const dSelf = deref(dbf.selfTy);
            if (dSelf.tag === 'record') {
              for (const sf of dSelf.fields) {
                if (dataUpdates.has(sf.name)) {
                  const du = dataUpdates.get(sf.name)!;
                  const uConc = toConcreteIfGround(du.ty);
                  const sfConc = toConcreteIfGround(sf.ty);
                  if (uConc && sfConc && !isSubtype(uConc, sfConc)) {
                    throw new StaticTypeError(
                      `Cannot extend field '${sf.name}' with type ${formatITyForUser(du.ty)}: method '${bf.name}' requires '${sf.name}' to have type ${formatITyForUser(sf.ty)} on 'self'`,
                      expr.l
                    );
                  }
                }
              }
            }
          }
        }
      } else {
        const ns = normalizeISchema(dBase.schema);
        let erasedAnyMeth = false;
        const cleanedEntries: ISchemaEntry[] = ns.entries.map((be) => {
          const bk = derefKey(be.key);
          if (bk.tag === 'klit' && seenNames.has(bk.name)) return be;
          const dbe = deref(be.ty);
          if (dbe.tag === 'meth') {
            erasedAnyMeth = true;
            return { key: be.key, ty: ityArrow(dbe.params, dbe.ret) };
          }
          return be;
        });
        if (erasedAnyMeth) {
          effectiveBaseTy = ityOpenRec({ entries: cleanedEntries, tail: ns.tail, ordered: false });
          coercedBaseIr = { tag: 'iascribe', expr: unwBaseIr, targetTy: effectiveBaseTy, loc: expr.supe.l };
        }
      }

      const dataSelfFields: IRecordField[] = [];
      if (effectiveBaseTy.tag === 'record') {
        for (const bf of effectiveBaseTy.fields) {
          if (!seenNames.has(bf.name)) {
            const dbf = deref(bf.ty);
            dataSelfFields.push(
              dbf.tag === 'meth' ? { name: bf.name, ty: ityArrow(dbf.params, dbf.ret) } : bf
            );
          } else if (dataUpdates.has(bf.name)) {
            dataSelfFields.push({ name: bf.name, ty: dataUpdates.get(bf.name)!.ty });
          }
        }
      } else {
        const ns = normalizeISchema((effectiveBaseTy as Extract<ITy, { tag: 'open_rec' }>).schema);
        for (const be of ns.entries) {
          const bk = derefKey(be.key);
          if (bk.tag === 'klit') {
            if (!seenNames.has(bk.name)) {
              dataSelfFields.push({ name: bk.name, ty: be.ty });
            } else if (dataUpdates.has(bk.name)) {
              dataSelfFields.push({ name: bk.name, ty: dataUpdates.get(bk.name)!.ty });
            }
          }
        }
      }
      for (const f of expr.fields) {
        if (dataUpdates.has(f.name) && !dataSelfFields.some((x) => x.name === f.name)) {
          dataSelfFields.push({ name: f.name, ty: dataUpdates.get(f.name)!.ty });
        }
      }
      const defaultSelfTy = ityRecord(dataSelfFields);

      const muFieldSet =
        dRawBase.tag === 'imu_obj' && dBase.tag === 'record'
          ? new Set(dBase.fields.map((bf) => bf.name))
          : undefined;
      let muDataFieldsCompatible = dRawBase.tag === 'imu_obj' && dBase.tag === 'record';
      if (muDataFieldsCompatible && dBase.tag === 'record') {
        for (const [uk, du] of dataUpdates) {
          const origBf = dBase.fields.find((bf) => bf.name === uk);
          if (origBf) {
            const uConc = toConcreteIfGround(du.ty);
            const oConc = toConcreteIfGround(origBf.ty);
            if (!uConc || !oConc || !isSubtype(uConc, oConc)) {
              muDataFieldsCompatible = false;
              break;
            }
          }
        }
      }

      const pickMuOverrideInfo = (
        fieldName: string,
        mParams: readonly A.Name[],
        mArgs: readonly A.Bind[],
        mBody: A.Expr
      ): Extract<ITy, { tag: 'meth' }> | undefined => {
        if (!muDataFieldsCompatible || dRawBase.tag !== 'imu_obj' || dBase.tag !== 'record' || !muFieldSet) {
          return undefined;
        }
        if (mParams.length > 0 || mArgs.length < 1) return undefined;
        const sb = mArgs[0];
        if (!A.isSBind(sb) || !A.isABlank(sb.ann)) return undefined;
        const origBf = dBase.fields.find((bf) => bf.name === fieldName);
        if (!origBf) return undefined;
        const origDbf = deref(origBf.ty);
        if (origDbf.tag !== 'meth' || origDbf.params.length !== mArgs.length - 1) return undefined;
        const origSelf = deref(origDbf.selfTy);
        if (origSelf.tag !== 'imu_obj' || origSelf.paramId !== dRawBase.paramId) return undefined;
        const sNm = A.isSUnderscore(sb.id) ? null : sb.id.toname();
        if (exprAccessesSelfFieldOutside(mBody, sNm, muFieldSet)) return undefined;
        return origDbf;
      };

      const updateExprs: IRecordFieldExpr[] = [];
      const updateTys = new Map<string, ITy>();
      for (const f of expr.fields) {
        if (dataUpdates.has(f.name)) {
          const du = dataUpdates.get(f.name)!;
          updateExprs.push({ name: f.name, expr: du.ir });
          updateTys.set(f.name, du.ty);
        } else if (A.isSDataField(f) && isDataFieldMeth(f)) {
          if (effectiveBaseTy.tag === 'open_rec') {
            throw new StaticCompileError(
              'type-error',
              'Cannot extend an open record with a method without a closed record base',
              f.l
            );
          }
          const mAst = unwrapParens(f.value) as A.SMethod;
          const muOrig = pickMuOverrideInfo(f.name, mAst.params, mAst.args, mAst.body);
          const expMeth =
            muOrig !== undefined
              ? ityMeth(dRawBase, muOrig.params, freshUVar(level))
              : mAst.args.length >= 1
                ? ityMeth(
                    defaultSelfTy,
                    mAst.args.slice(1).map(() => freshUVar(level)),
                    freshUVar(level)
                  )
                : undefined;
          const { iexpr: mIr, ty: mTy } = inferExpr(f.value, ctx, scope, level, expMeth);
          updateExprs.push({ name: f.name, expr: mIr });
          updateTys.set(f.name, mTy);
        } else if (A.isSMethodField(f)) {
          if (effectiveBaseTy.tag === 'open_rec') {
            throw new StaticCompileError(
              'type-error',
              'Cannot extend an open record with a method without a closed record base',
              f.l
            );
          }
          const muOrig = pickMuOverrideInfo(f.name, f.params, f.args, f.body);
          const pKinds = inferTypeParamKinds(f.params, [f.ann], f.args, f.body);
          const { nextScope, binders: rawBinders } = withPolyTypeParams(f.params, scope, pKinds);
          const selfBind = f.args[0];
          const paramBinds = f.args.slice(1);
          const selfTy =
            A.isSBind(selfBind) && A.isABlank(selfBind.ann)
              ? (muOrig !== undefined ? dRawBase : defaultSelfTy)
              : resolvePatternType(selfBind, nextScope, level, ctx);
          const { paramTys, baseParamEntries, destructOps } = buildCallableParams(
            paramBinds,
            nextScope,
            level,
            ctx,
            muOrig?.params,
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
            ? freshUVar(level)
            : resolveAnn(f.ann, nextScope, level, baseCtx, false, true);
          const { iexpr: bodyIr, ty: bodyTy } = applyDestructOps(baseCtx, destructOps, (innerCtx) =>
            inferExpr(f.body, innerCtx, nextScope, level, declaredRet)
          );
          constrainSub(bodyTy, declaredRet, bodyReturnLoc(f.body));
          const binders = finalizeBindersAvoids(rawBinders);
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
        }
      }

      let resTy: ITy;
      if (effectiveBaseTy.tag === 'record') {
        const mergedFields: IRecordField[] = effectiveBaseTy.fields.map((bf) =>
          updateTys.has(bf.name) ? { name: bf.name, ty: updateTys.get(bf.name)! } : bf
        );
        for (const [uName, uTy] of updateTys) {
          if (!mergedFields.some((mf) => mf.name === uName)) {
            mergedFields.push({ name: uName, ty: uTy });
          }
        }
        resTy = ityRecord(mergedFields);
      } else {
        const ns = normalizeISchema((effectiveBaseTy as Extract<ITy, { tag: 'open_rec' }>).schema);
        const mergedEntries: ISchemaEntry[] = ns.entries.map((be) => {
          const bk = derefKey(be.key);
          if (bk.tag === 'klit' && updateTys.has(bk.name)) {
            return { key: be.key, ty: updateTys.get(bk.name)! };
          }
          return be;
        });
        for (const [uName, uTy] of updateTys) {
          const alreadyPresent = mergedEntries.some((me) => {
            const mk = derefKey(me.key);
            return mk.tag === 'klit' && mk.name === uName;
          });
          if (!alreadyPresent) {
            requireKeyApartFromSchema(iklit(uName), ns, expr.l);
            mergedEntries.push({ key: iklit(uName), ty: uTy });
          }
        }
        resTy = ityOpenRec({ entries: mergedEntries, tail: ns.tail, ordered: false });
      }

      return {
        iexpr: {
          tag: 'irec_extend',
          base: coercedBaseIr,
          baseTy: effectiveBaseTy,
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
        if (seenNames.has(f.name)) {
          throw new StaticTypeError(`Duplicate field '${f.name}' in object literal`, f.l);
        }
        seenNames.add(f.name);
        if (A.isSMethodField(f)) {
          if (f.args.length < 1) {
            throw new StaticTypeError(`Method '${f.name}' must declare at least a 'self' parameter`, f.l);
          }
          methodNames.add(f.name);
        }
      }

      const isTopExpected = expectedTy !== undefined && deref(expectedTy).tag === 'top';
      const expRecFields =
        expectedTy !== undefined && deref(expectedTy).tag === 'record'
          ? (deref(expectedTy) as Extract<ITy, { tag: 'record' }>).fields
          : undefined;

      const dataFieldMap = new Map<string, { ir: IExpr; ty: ITy }>();
      const dataFieldTys: IRecordField[] = [];
      for (const f of expr.fields) {
        if (A.isSDataField(f)) {
          const expF = expRecFields?.find((x) => x.name === f.name)?.ty ?? (isTopExpected ? ityTop : undefined);
          const { iexpr: fIr, ty: fTy } = inferExpr(f.value, ctx, scope, level, expF);
          dataFieldMap.set(f.name, { ir: fIr, ty: fTy });
          dataFieldTys.push({ name: f.name, ty: fTy });
        } else if (A.isSMutableField(f)) {
          const expFTy = expRecFields?.find((x) => x.name === f.name)?.ty;
          const dExpF = expFTy !== undefined ? deref(expFTy) : undefined;
          const elemTy = !A.isABlank(f.ann)
            ? resolveAnn(f.ann, scope, level, ctx, false, true)
            : dExpF !== undefined && dExpF.tag === 'ref'
              ? dExpF.ty
              : freshUVar(level);
          const { iexpr: vIr, ty: vTy } = inferExpr(
            f.value,
            ctx,
            scope,
            level,
            hasActiveUVar(elemTy) ? undefined : elemTy
          );
          constrainSub(vTy, elemTy, f.value.l);
          const refTy = ityRef(elemTy);
          dataFieldMap.set(f.name, {
            ir: { tag: 'ialloc_ref', elemTy, init: vIr, loc: f.l },
            ty: refTy,
          });
          dataFieldTys.push({ name: f.name, ty: refTy });
        }
      }

      let needsMu = false;
      for (const f of expr.fields) {
        if (A.isSMethodField(f)) {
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
          if (A.isSDataField(f) || A.isSMutableField(f)) {
            const df = dataFieldMap.get(f.name)!;
            recFieldExprs.push({ name: f.name, expr: df.ir });
            recFieldTys.push({ name: f.name, ty: df.ty });
          } else if (A.isSMethodField(f)) {
            const pKinds = inferTypeParamKinds(f.params, [f.ann], f.args, f.body);
            const { nextScope, binders: rawBinders } = withPolyTypeParams(f.params, scope, pKinds);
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
              scheme: { binders: [], bodyTy: selfTy },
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
            const binders = finalizeBindersAvoids(rawBinders);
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

      const muParamId = freshSkolemId();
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
          const { nextScope, binders: rawBinders } = withPolyTypeParams(f.params, scope, pKinds);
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
            rawBinders,
            selfBind,
            selfTy,
            paramTys,
            baseParamEntries,
            destructOps,
            retTy,
          });
          const methTy =
            rawBinders.length === 0
              ? ityMeth(selfTy, paramTys, retTy)
              : ityMeth(selfTy, [], wrapPolyBindersITy(rawBinders, ityArrow(paramTys, retTy)), true);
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
            inferExpr(f.body, innerCtx, pm.nextScope, level, pm.retTy)
          );
          constrainSub(bodyTy, pm.retTy, f.l);
          const binders = finalizeBindersAvoids(pm.rawBinders);
          const { methIr, methTy: finalMethTy } = buildMethodExprAndTy(
            binders,
            pm.selfTy,
            pm.paramTys,
            bodyIr,
            pm.retTy,
            f.l,
            pm.selfBind.l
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
        iexpr: { tag: 'ifold', muTy: muObjTy, expr: rawRecIr, loc: expr.l },
        ty: muObjTy,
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
          A.isABlank(h.ann) ? undefined : resolveAnn(h.ann, scope, level, ctx, false, true)
        );
      }

      const colIrsGrid: IExpr[][] = [];
      const colInferredTys: (ITy | undefined)[] = headerDeclaredTys.slice();

      for (const rowAst of expr.rows) {
        if (rowAst.elems.length !== cols.length) {
          throw new StaticCompileError(
            'table-row-width-mismatch',
            `Table row has ${rowAst.elems.length} cell(s), expected ${cols.length}`,
            rowAst.l
          );
        }
        const rIrs: IExpr[] = [];
        for (let c = 0; c < cols.length; c++) {
          const declTy = headerDeclaredTys[c];
          const { iexpr: cIr, ty: cTy } = inferExpr(rowAst.elems[c], ctx, scope, level, declTy);
          if (declTy !== undefined) {
            constrainSub(cTy, declTy, rowAst.elems[c].l);
          } else {
            colInferredTys[c] =
              colInferredTys[c] === undefined
                ? cTy
                : joinInferTypes(colInferredTys[c]!, cTy, rowAst.elems[c].l);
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
        throw new StaticCompileError('empty-select', 'select requires at least one column', expr.l);
      }
      const { iexpr: tblIr, ty: rawTblTy } = inferExpr(expr.table, ctx, scope, level);
      let dTbl = deref(rawTblTy);
      if (dTbl.tag === 'uvar' && dTbl.generalizedParamId === undefined) {
        const rTail = freshRUVar(dTbl.level);
        unify(dTbl, ityTable({ entries: [], tail: rTail, ordered: false }), expr.table.l);
        dTbl = deref(dTbl);
      }
      if (dTbl.tag !== 'table') {
        throw new StaticCompileError('type-error', 'select ... from requires a Table value', expr.table.l);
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
        const spec = inferTableColLookupSpec(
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
        const joinTy = schemaJoinAllCols(normalizeISchema(dTbl.schema), expr.l);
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
      const { iexpr: tblIr, ty: rawTblTy } = inferExpr(expr.columnBinds.table, ctx, scope, level);
      let dTbl = deref(rawTblTy);
      if (dTbl.tag === 'uvar' && dTbl.generalizedParamId === undefined) {
        const rTail = freshRUVar(dTbl.level);
        unify(dTbl, ityTable({ entries: [], tail: rTail, ordered: false }), expr.columnBinds.table.l);
        dTbl = deref(dTbl);
      }
      if (dTbl.tag !== 'table') {
        throw new StaticCompileError('type-error', 'sieve requires a Table value', expr.columnBinds.table.l);
      }
      const { lamIr, rowTy } = buildUsingRowLambda(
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
      const { iexpr: tblIr, ty: rawTblTy } = inferExpr(expr.table, ctx, scope, level);
      let dTbl = deref(rawTblTy);
      if (dTbl.tag === 'uvar' && dTbl.generalizedParamId === undefined) {
        const rTail = freshRUVar(dTbl.level);
        unify(dTbl, ityTable({ entries: [], tail: rTail, ordered: false }), expr.table.l);
        dTbl = deref(dTbl);
      }
      if (dTbl.tag !== 'table') {
        throw new StaticCompileError('type-error', 'order requires a Table value', expr.table.l);
      }
      const listAdtId = ensureListAdtId(expr.l);
      const specs = expr.ordering.map((ord) => {
        const cName = ord.column.toname();
        const sp = inferTableColLookupSpec(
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
      const cmpLam = buildOrderSortComparatorLam(expr.l, 0, dTbl, specs, ctx, scope, level);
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
      const { iexpr: tblIr, ty: rawTblTy } = inferExpr(expr.table, ctx, scope, level);
      let dTbl = deref(rawTblTy);
      if (dTbl.tag === 'uvar' && dTbl.generalizedParamId === undefined) {
        const rTail = freshRUVar(dTbl.level);
        unify(dTbl, ityTable({ entries: [], tail: rTail, ordered: false }), expr.table.l);
        dTbl = deref(dTbl);
      }
      if (dTbl.tag !== 'table') {
        throw new StaticCompileError('type-error', 'extract requires a Table value', expr.table.l);
      }
      const listAdtId = ensureListAdtId(expr.l);
      const colName = expr.column.toname();
      const cLoc = (expr.column as any).l ?? expr.l;
      const spec = inferTableColLookupSpec(cLoc, dTbl.schema, new A.SStr(cLoc, colName), ctx, scope, level, 'extract', true);
      const effTblTy = spec.isSlushFallback
        ? ityTable({ entries: [], tail: { tag: 'slush', ty: spec.cellTy }, ordered: false })
        : dTbl;
      const effTblIr: IExpr = spec.isSlushFallback
        ? { tag: 'iascribe', expr: tblIr, targetTy: effTblTy, loc: expr.l }
        : tblIr;
      const resTy = makeAdtITy(listAdtId, [spec.cellTy]);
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
      const { iexpr: tblIr, ty: rawTblTy } = inferExpr(expr.columnBinds.table, ctx, scope, level);
      let dTbl = deref(rawTblTy);
      if (dTbl.tag === 'uvar' && dTbl.generalizedParamId === undefined) {
        const rTail = freshRUVar(dTbl.level);
        unify(dTbl, ityTable({ entries: [], tail: rTail, ordered: false }), expr.columnBinds.table.l);
        dTbl = deref(dTbl);
      }
      if (dTbl.tag !== 'table') {
        throw new StaticCompileError('type-error', 'transform requires a Table value', expr.columnBinds.table.l);
      }
      const origTblTy = dTbl;
      const seenUpd = new Set<string>();
      const updSpecs: { colName: string; newTy: ITy; lamIr: IExpr; rowTy: ITy; isSlush: boolean; loc: Loc }[] = [];
      for (const u of expr.updates) {
        if (!A.isSDataField(u)) {
          throw new StaticCompileError('type-error', 'transform only supports column value updates', u.l);
        }
        if (seenUpd.has(u.name)) {
          throw new StaticCompileError('duplicate-column', `Duplicate updated column '${u.name}' in transform`, u.l);
        }
        seenUpd.add(u.name);
        const colCheck = inferTableColLookupSpec(u.l, origTblTy.schema, new A.SStr(u.l, u.name), ctx, scope, level, 'transform');
        const { lamIr, rowTy, bodyTy } = buildUsingRowLambda(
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
          const joinTy = joinInferTypes(schemaJoinAllCols(nsCur, us.loc), us.newTy, us.loc);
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
      const { iexpr: tblIr, ty: rawTblTy } = inferExpr(expr.columnBinds.table, ctx, scope, level);
      let dTbl = deref(rawTblTy);
      if (dTbl.tag === 'uvar' && dTbl.generalizedParamId === undefined) {
        const rTail = freshRUVar(dTbl.level);
        unify(dTbl, ityTable({ entries: [], tail: rTail, ordered: false }), expr.columnBinds.table.l);
        dTbl = deref(dTbl);
      }
      if (dTbl.tag !== 'table') {
        throw new StaticCompileError('type-error', 'extend requires a Table value', expr.columnBinds.table.l);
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
          const declColTy = A.isABlank(ex.ann) ? undefined : resolveAnn(ex.ann, scope, level, ctx, false, true);
          const { lamIr, rowTy, bodyTy } = buildUsingRowLambda(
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
            requireKeyApartFromSchema(iklit(ex.name), nsCur, ex.l);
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
            const joinTy = joinInferTypes(schemaJoinAllCols(nsCur, ex.l), bodyTy, ex.l);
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
          const srcSpec = inferTableColLookupSpec(
            srcLoc,
            origTblTy.schema,
            new A.SStr(srcLoc, srcColName),
            ctxWithTbl,
            scope,
            level,
            'extend reducer'
          );
          const redParts = inferReducerParts(ex.l, ex.reducer, srcSpec.cellTy, ctxWithTbl, scope, level);
          let finalOutTy = redParts.outTy;
          if (!A.isABlank(ex.ann)) {
            const declTy = resolveAnn(ex.ann, scope, level, ctx, false, true);
            constrainSub(redParts.outTy, declTy, ex.l);
            finalOutTy = declTy;
          }
          const effOrigTblTy = srcSpec.isSlushFallback
            ? ityTable({ entries: [], tail: { tag: 'slush', ty: srcSpec.cellTy }, ordered: false })
            : origTblTy;
          const effOrigTblInRed: IExpr = srcSpec.isSlushFallback
            ? { tag: 'iascribe', expr: { tag: 'ibvar', idx: 1, ty: origTblTy, loc: ex.l }, targetTy: effOrigTblTy, loc: ex.l }
            : { tag: 'ibvar', idx: 1, ty: origTblTy, loc: ex.l };

          if (nsCur.tail.tag !== 'slush') {
            requireKeyApartFromSchema(iklit(ex.name), nsCur, ex.l);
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
                  srcCol: shiftIExprBvars(srcSpec.colIr, 1, 0),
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
            const joinTy = joinInferTypes(schemaJoinAllCols(nsCur, ex.l), finalOutTy, ex.l);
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
                  srcCol: shiftIExprBvars(srcSpec.colIr, 1, 0),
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
            throw new StaticCompileError('missing-column', `sanitize column '${cnm}' is not in load-table headers`, sp.l);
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

      const dsMod = compileTroveModule('data-source', expr.l);
      const listsMod = compileTroveModule('lists', expr.l);
      const optMod = compileTroveModule('option', expr.l);
      const listAdtId = listsMod.adts.get('List')!;
      const cellAdtId = dsMod.adts.get('CellContent')!;
      const loaderOptAdtId = dsMod.adts.get('DataSourceLoaderOption')!;
      const optAdtId = optMod.adts.get('Option')!;
      const cellAnyTy = makeAdtITy(cellAdtId, [ityTop]);
      const strListTy = makeAdtITy(listAdtId, [ityStr]);
      const loaderOptAnyTy = makeAdtITy(loaderOptAdtId, [ityTop, ityTop]);
      const loaderOptListTy = makeAdtITy(loaderOptAdtId === undefined ? listAdtId : listAdtId, [loaderOptAnyTy]);

      const { iexpr: rawSrcIr, ty: rawSrcTy } = inferExpr(srcAst, ctx, scope, level);
      const { ir: srcIr, ty: srcTy } = unwrapMuExpr(rawSrcIr, rawSrcTy, srcAst.l);
      const dSrc = deref(srcTy);

      if (dSrc.tag === 'table') {
        if (sanitizeMap.size === 0) {
          const selCols = expr.headers.map((h) => ({
            name: h.name,
            annTy: A.isABlank(h.ann) ? undefined : resolveAnn(h.ann, scope, level, ctx, false, true),
            loc: h.l,
          }));
          const specs = selCols.map((sc) =>
            inferTableColLookupSpec(sc.loc, dSrc.schema, new A.SStr(sc.loc, sc.name), ctx, scope, level, 'load-table')
          );
          if (specs.every((sp) => !sp.isSlushFallback)) {
            const selEntries: ISchemaEntry[] = [];
            const colIrs: IExpr[] = [];
            const colTys: ITy[] = [];
            for (let i = 0; i < selCols.length; i++) {
              const sc = selCols[i];
              let cTy = specs[i].cellTy;
              if (sc.annTy !== undefined) {
                constrainSub(cTy, sc.annTy, sc.loc);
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
              constrainSub(specs[i].cellTy, selCols[i].annTy!, selCols[i].loc);
            }
          }
          const joinTy = schemaJoinAllCols(normalizeISchema(dSrc.schema), expr.l);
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

      const emptyStrList = inferGlobalRefExpr(listsMod.values.get('empty')!, level, expr.l, [ityStr]).iexpr;
      const linkStrFn = inferGlobalRefExpr(listsMod.values.get('link')!, level, expr.l, [ityStr]).iexpr;
      let titlesListIr = emptyStrList;
      for (let i = expr.headers.length - 1; i >= 0; i--) {
        const h = expr.headers[i];
        const hStrIr: IExpr = {
          tag: 'iascribe',
          expr: { tag: 'ilit', lit: { tag: 'str', val: h.name }, ty: tySingStr(colKeyLit(h.name)), loc: h.l },
          targetTy: ityStr,
          loc: h.l,
        };
        titlesListIr = {
          tag: 'iapp',
          fn: linkStrFn,
          fnParamTys: [ityStr, strListTy],
          fnRetTy: strListTy,
          args: [hStrIr, titlesListIr],
          loc: h.l,
        };
      }

      const sanColCtorRef = dsMod.values.get('sanitize-col')!;
      const defaultStrSanRef = dsMod.values.get('string-sanitizer')!;
      const idSanRef = dsMod.values.get('id-sanitizer')!;
      const hasInferContentField =
        dSrc.tag === 'record' && dSrc.fields.some((f) => f.name === 'infer-content');
      const inferContentAuto = hasLiteralInferContentTrue(srcAst) || hasInferContentField;
      const emptyOptList = inferGlobalRefExpr(listsMod.values.get('empty')!, level, expr.l, [loaderOptAnyTy]).iexpr;
      const linkOptFn = inferGlobalRefExpr(listsMod.values.get('link')!, level, expr.l, [loaderOptAnyTy]).iexpr;

      const colBuildInfos: { colName: string; colTy: ITy; sanIr: IExpr; loc: Loc }[] = [];
      let optsListIr = emptyOptList;

      const resolveAutoSanIr = (targetTy: ITy, loc: Loc): IExpr | undefined => {
        const dt = deref(targetTy);
        if (dt.tag === 'num') {
          const ref = dsMod.values.get(hasInferContentField ? 'num-sanitizer' : 'strict-num-sanitizer') ?? defaultStrSanRef;
          return inferGlobalRefExpr(ref, level, loc).iexpr;
        }
        if (dt.tag === 'bool') {
          const ref = dsMod.values.get(hasInferContentField ? 'bool-sanitizer' : 'strict-bool-sanitizer') ?? defaultStrSanRef;
          return inferGlobalRefExpr(ref, level, loc).iexpr;
        }
        if (dt.tag === 'str' || dt.tag === 'sing_str') {
          return inferGlobalRefExpr(defaultStrSanRef, level, loc).iexpr;
        }
        if (dt.tag === 'data' && dt.adtId === optAdtId && dt.args.length === 1) {
          const innerTy = dt.args[0].ty;
          const innerSan = resolveAutoSanIr(innerTy, loc);
          const optSanRef = dsMod.values.get('option-sanitizer');
          if (innerSan !== undefined && optSanRef !== undefined) {
            const { iexpr: optSanFn } = inferGlobalRefExpr(optSanRef, level, loc, [ityTop, innerTy]);
            const innerSanTy = ityArrow([cellAnyTy, ityStr, ityNum], innerTy);
            const optOutTy = ityArrow([cellAnyTy, ityStr, ityNum], makeAdtITy(optAdtId, [innerTy]));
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
            ? freshUVar(level)
            : resolveAnn(h.ann, scope, level, ctx, false, true);
          const sanExpected = ityArrow([cellAnyTy, ityStr, ityNum], outUV);
          const { iexpr: sanIr, ty: sanTy } = inferExpr(explicitSan.sanAst, ctx, scope, level, sanExpected);
          constrainSub(sanTy, sanExpected, explicitSan.loc);
          colBuildInfos.push({
            colName: h.name,
            colTy: outUV,
            sanIr: { tag: 'iascribe', expr: sanIr, targetTy: sanExpected, loc: explicitSan.loc },
            loc: explicitSan.loc,
          });

          const { iexpr: sanColFn } = inferGlobalRefExpr(sanColCtorRef, level, explicitSan.loc, [ityTop, ityTop]);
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
          optsListIr = {
            tag: 'iapp',
            fn: linkOptFn,
            fnParamTys: [loaderOptAnyTy, loaderOptListTy],
            fnRetTy: loaderOptListTy,
            args: [optItemIr, optsListIr],
            loc: explicitSan.loc,
          };
        } else if (inferContentAuto && A.isABlank(h.ann)) {
          const idSanArgs = idSanRef.kind === 'def' && idSanRef.scheme.binders.length > 0 ? [ityTop] : undefined;
          const { iexpr: defIdSanIr } = inferGlobalRefExpr(idSanRef, level, h.l, idSanArgs);
          colBuildInfos.push({
            colName: h.name,
            colTy: ityTop,
            sanIr: { tag: 'iascribe', expr: defIdSanIr, targetTy: ityArrow([cellAnyTy, ityStr, ityNum], ityTop), loc: h.l },
            loc: h.l,
          });
        } else if (inferContentAuto && !A.isABlank(h.ann)) {
          const declTy = resolveAnn(h.ann, scope, level, ctx, false, true);
          const autoSan = resolveAutoSanIr(declTy, h.l);
          let chosenSanIr: IExpr;
          if (autoSan !== undefined) {
            chosenSanIr = autoSan;
          } else {
            const sanArgs = idSanRef.kind === 'def' && idSanRef.scheme.binders.length > 0 ? [declTy] : undefined;
            chosenSanIr = inferGlobalRefExpr(idSanRef, level, h.l, sanArgs).iexpr;
          }
          colBuildInfos.push({
            colName: h.name,
            colTy: declTy,
            sanIr: { tag: 'iascribe', expr: chosenSanIr, targetTy: ityArrow([cellAnyTy, ityStr, ityNum], declTy), loc: h.l },
            loc: h.l,
          });
        } else {
          const defSanArgs = defaultStrSanRef.kind === 'def' && defaultStrSanRef.scheme.binders.length > 0 ? [ityTop] : undefined;
          const { iexpr: defSanIr } = inferGlobalRefExpr(defaultStrSanRef, level, h.l, defSanArgs);
          let cTy: ITy = ityStr;
          if (!A.isABlank(h.ann)) {
            const declTy = resolveAnn(h.ann, scope, level, ctx, false, true);
            constrainSub(ityStr, declTy, h.l);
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

      const cellRowListTy = makeAdtITy(listAdtId, [cellAnyTy]);
      const contentsTy = makeAdtITy(listAdtId, [cellRowListTy]);
      const loadedHeadersElem = ityTuple([ityStr, ityArrow([cellAnyTy, ityStr, ityNum], ityTop)]);
      const loadedTupleTy = ityTuple([
        makeAdtITy(listAdtId, [loadedHeadersElem]),
        contentsTy,
        makeAdtITy(optAdtId, [strListTy]),
      ]);
      const loadFnExpected = ityArrow([strListTy, loaderOptListTy], loadedTupleTy);
      const loaderExpected = ityRecord([{ name: 'load', ty: loadFnExpected }]);
      constrainSub(dSrc, loaderExpected, srcAst.l);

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
      let accTblIr: IExpr | undefined = undefined;
      let accEntries: ISchemaEntry[] = [];

      for (let k = 0; k < colBuildInfos.length; k++) {
        const info = colBuildInfos[k];
        const oneColTy = ityTable({
          entries: [{ key: iklit(info.colName), ty: info.colTy }],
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
            san: shiftIExprBvars(info.sanIr, 1, 0),
          },
          resTy: oneColTy,
          loc: info.loc,
        };
        if (accTblIr === undefined) {
          accTblIr = oneColIr;
          accEntries = [{ key: iklit(info.colName), ty: info.colTy }];
        } else {
          const prevTy = ityTable({ entries: accEntries, tail: { tag: 'closed' }, ordered: true });
          accEntries = [...accEntries, { key: iklit(info.colName), ty: info.colTy }];
          const nextTy = ityTable({ entries: accEntries, tail: { tag: 'closed' }, ordered: true });
          accTblIr = {
            tag: 'itable_hconcat',
            t1: accTblIr,
            t1Ty: prevTy,
            t2: oneColIr,
            t2Ty: oneColTy,
            resTy: nextTy,
            loc: info.loc,
          };
        }
      }

      const finalTblTy = ityTable({ entries: accEntries, tail: { tag: 'closed' }, ordered: true });
      return {
        iexpr: {
          tag: 'ilet',
          ty: contentsTy,
          val: contentsExtractIr,
          body: accTblIr!,
          loc: expr.l,
        },
        ty: finalTblTy,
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
      let baseCasesAnn: A.Ann = expr.typ;
      while (A.isAApp(baseCasesAnn)) {
        baseCasesAnn = baseCasesAnn.ann;
      }
      if (A.isADot(baseCasesAnn)) {
        const cMod = scope.modules.get(baseCasesAnn.obj.toname());
        if (!cMod || cMod.adts.get(baseCasesAnn.field) !== dTarget.adtId) {
          throw new StaticTypeError(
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
      } else if (A.isAName(baseCasesAnn)) {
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
            throw new StaticTypeError(
              `Type '${baseCasesAnn.id.toname()}' is abstract and cannot be deconstructed with cases`,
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
              resolvePatternType(cb.bind, scope, level, [...baseEntries, ...ctx], instElemTy);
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
                    throw new StaticTypeError(`Duplicate pattern variable '${nm}' without shadow`, cb.bind.l);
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
              resolvePatternType(cb.bind, scope, level, [...baseEntries, ...ctx], instFTy);
              if (A.isSBind(cb.bind)) {
                const nm = A.isSUnderscore(cb.bind.id) ? null : cb.bind.id.toname();
                if (nm !== null) {
                  if (frameNames.has(nm) && !cb.bind.shadows) {
                    throw new StaticTypeError(`Duplicate pattern variable '${nm}' without shadow`, cb.bind.l);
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
            inferExpr(br.body, innerCtx, scope, level, expectedTy)
          );
          outBranches.push({ varIdx, body: bIr });
          branchTys.push({ ty: bTy, loc: bodyReturnLoc(br.body) });
        }
      }

      let elseIr: IExpr | undefined = undefined;
      if (A.isSCasesElse(expr)) {
        const { iexpr: eIr, ty: eTy } = inferExpr(expr._else, ctx, scope, level, expectedTy);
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

      let retTy: ITy = joinSurfaceBranchList(branchTys, scope, expectedTy, expr.l);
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
        throw new StaticTypeError('Lazy constructors are not supported in Phase 3', expr.l);
      }
      const ctorAst = unwrapParens(expr.constructorVal);

      if (A.isSDot(ctorAst) && ctorAst.field === 'new-row') {
        return inferDotAccess(
          expr.l,
          ctorAst.obj,
          'row',
          undefined,
          expr.values,
          ctx,
          scope,
          level,
          expectedTy
        );
      }

      if (isTroveExportedCtor(ctorAst, 'lists', 'list', ctx, scope)) {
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
          const { iexpr: vIr, ty: vTy } = inferExpr(vAst, ctx, scope, level, elemHint);
          valIrs.push(vIr);
          elemItems.push({ ty: vTy, loc: vAst.l });
        }
        let elemTy: ITy = joinSurfaceBranchList(
          elemItems,
          scope,
          elemExpected ?? (isTopExpected ? ityTop : undefined),
          expr.l
        );
        if (elemExpected !== undefined) {
          constrainSub(elemTy, elemExpected, expr.l);
          elemTy = elemExpected;
        }
        const finalElemTy = elemTy!;
        const listTy = makeAdtITy(listAdtId, [finalElemTy]);
        const litHelperRef = listsMod.values.get('_raw-array-to-list-lit');
        if (valIrs.length > 32 && litHelperRef !== undefined) {
          const { iexpr: helperFnIr } = inferGlobalRefExpr(litHelperRef, level, expr.l, [finalElemTy]);
          const rawArrTy = ityRawArray(finalElemTy);
          const rawArrIr: IExpr = {
            tag: 'iraw_array_lit',
            elemTy: finalElemTy,
            elems: valIrs,
            loc: expr.l,
          };
          return {
            iexpr: {
              tag: 'iapp',
              fn: helperFnIr,
              fnParamTys: [rawArrTy],
              fnRetTy: listTy,
              args: [rawArrIr],
              loc: expr.l,
            },
            ty: listTy,
          };
        }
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

      if (isTroveExportedCtor(ctorAst, 'tables', 'raw-row', ctx, scope)) {
        if (expr.values.length === 0) {
          const emptyRowTy = ityRow({ entries: [], tail: { tag: 'closed' }, ordered: false });
          return {
            iexpr: { tag: 'irow_lit', fields: [], fieldTys: [], loc: expr.l },
            ty: emptyRowTy,
          };
        }
        let allLitPairs = true;
        const litPairs: { key: string; valAst: A.Expr; loc: Loc }[] = [];
        for (const vAst of expr.values) {
          const vu = unwrapParens(vAst);
          if (A.isSTuple(vu) && vu.fields.length === 2 && A.isSStr(unwrapParens(vu.fields[0]))) {
            const ks = (unwrapParens(vu.fields[0]) as A.SStr).s;
            litPairs.push({ key: ks, valAst: vu.fields[1], loc: vu.l });
          } else {
            allLitPairs = false;
            break;
          }
        }
        if (allLitPairs) {
          const seenKeys = new Set<string>();
          const fieldExprs: IRecordFieldExpr[] = [];
          const fieldTys: IRecordField[] = [];
          const expRowSchema =
            expectedTy !== undefined && deref(expectedTy).tag === 'row'
              ? normalizeISchema((deref(expectedTy) as Extract<ITy, { tag: 'row' }>).schema)
              : undefined;
          for (const lp of litPairs) {
            if (seenKeys.has(lp.key)) {
              throw new StaticCompileError('duplicate-column', `Duplicate column '${lp.key}' in [raw-row: ...]`, lp.loc);
            }
            seenKeys.add(lp.key);
            const expEntry = expRowSchema ? lookupISchemaEntry(expRowSchema, iklit(lp.key)) : undefined;
            const { iexpr: vIr, ty: vTy } = inferExpr(lp.valAst, ctx, scope, level, expEntry?.ty);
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
      }

      if (isTroveExportedCtor(ctorAst, 'tables', 'table-from-columns', ctx, scope)) {
        if (expr.values.length === 0) {
          if (contextName !== undefined && contextName !== 'empty-context') {
            return {
              iexpr: {
                tag: 'iraise',
                expr: mkStrLitAsStr('table-from-columns requires at least one column', expr.l),
                loc: expr.l,
              },
              ty: ityBot,
            };
          }
          const emptyTblTy = ityTable({ entries: [], tail: { tag: 'closed' }, ordered: true });
          return {
            iexpr: { tag: 'itable_lit', cols: [], colTys: [], rows: [], loc: expr.l },
            ty: emptyTblTy,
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
          const colSpecs = pairs.map((p) => inferColKeyArg(p.colAst, ctx, scope, level));
          if (colSpecs.every((cs) => cs.ty.tag === 'sing_str')) {
            const listAdtId = ensureListAdtId(expr.l);
            let accIr: IExpr | undefined = undefined;
            let accEntries: ISchemaEntry[] = [];
            for (let i = 0; i < pairs.length; i++) {
              const ck = (colSpecs[i].ty as Extract<ITy, { tag: 'sing_str' }>).key;
              for (const prev of accEntries) {
                requireKeyApart(ck, prev.key, pairs[i].loc);
              }
              const valTy = freshUVar(level);
              const expLstTy = makeAdtITy(listAdtId, [valTy]);
              const { iexpr: lstIr, ty: lstTy } = inferExpr(pairs[i].lstAst, ctx, scope, level, expLstTy);
              constrainSub(lstTy, expLstTy, pairs[i].lstAst.l);
              const oneColTy = ityTable({
                entries: [{ key: ck, ty: valTy }],
                tail: { tag: 'closed' },
                ordered: true,
              });
              const oneColIr: IExpr = {
                tag: 'itable_helper',
                op: {
                  kind: 'one-col-from-list',
                  col: colSpecs[i].ir,
                  colArgTy: colSpecs[i].ty,
                  valTy,
                  listAdtId,
                  oneColTblTy: oneColTy,
                  lst: lstIr,
                },
                resTy: oneColTy,
                loc: pairs[i].loc,
              };
              if (accIr === undefined) {
                accIr = oneColIr;
                accEntries = [{ key: ck, ty: valTy }];
              } else {
                const prevTy = ityTable({ entries: accEntries, tail: { tag: 'closed' }, ordered: true });
                accEntries = [...accEntries, { key: ck, ty: valTy }];
                const nextTy = ityTable({ entries: accEntries, tail: { tag: 'closed' }, ordered: true });
                accIr = {
                  tag: 'itable_hconcat',
                  t1: accIr,
                  t1Ty: prevTy,
                  t2: oneColIr,
                  t2Ty: oneColTy,
                  resTy: nextTy,
                  loc: pairs[i].loc,
                };
              }
            }
            const resTy = ityTable({ entries: accEntries, tail: { tag: 'closed' }, ordered: true });
            return { iexpr: accIr!, ty: resTy };
          }
        }
      }

      if (isTroveExportedCtor(ctorAst, 'tables', 'table-from-rows', ctx, scope)) {
        if (expr.values.length === 0) {
          const emptyTblTy = ityTable({ entries: [], tail: { tag: 'closed' }, ordered: true });
          return {
            iexpr: { tag: 'itable_lit', cols: [], colTys: [], rows: [], loc: expr.l },
            ty: emptyTblTy,
          };
        }
        const rowResults = expr.values.map((vAst) => inferExpr(vAst, ctx, scope, level));
        let joinedRowTy = rowResults[0].ty;
        for (let i = 1; i < rowResults.length; i++) {
          joinedRowTy = joinInferTypes(joinedRowTy, rowResults[i].ty, expr.values[i].l);
        }
        const dRow = deref(joinedRowTy);
        if (dRow.tag === 'row') {
          const nsRow = normalizeISchema(dRow.schema);
          const tblTy = ityTable({ entries: nsRow.entries, tail: nsRow.tail, ordered: false });
          const unorderedRowTy = ityRow({ entries: nsRow.entries, tail: nsRow.tail, ordered: false });
          const r0Bvar: IExpr = { tag: 'ibvar', idx: 0, ty: dRow, loc: expr.l };
          let bodyAcc: IExpr = {
            tag: 'itable_add_row',
            tbl: { tag: 'itable_empty_from_row', row: r0Bvar, rowTy: dRow, resTy: tblTy, loc: expr.l },
            tblTy,
            row: r0Bvar,
            expectedRowTy: unorderedRowTy,
            loc: expr.l,
          };
          for (let i = 1; i < rowResults.length; i++) {
            bodyAcc = {
              tag: 'itable_add_row',
              tbl: bodyAcc,
              tblTy,
              row: shiftIExprBvars(rowResults[i].iexpr, 1, 0),
              expectedRowTy: unorderedRowTy,
              loc: expr.values[i].l,
            };
          }
          return {
            iexpr: {
              tag: 'ilet',
              ty: dRow,
              val: { tag: 'iascribe', expr: rowResults[0].iexpr, targetTy: dRow, loc: expr.values[0].l },
              body: bodyAcc,
              loc: expr.l,
            },
            ty: tblTy,
          };
        }
      }

      if (
        isTroveExportedCtor(ctorAst, 'matrices', 'vector', ctx, scope) ||
        isTroveExportedCtor(ctorAst, 'matrices', 'row-matrix', ctx, scope) ||
        isTroveExportedCtor(ctorAst, 'matrices', 'col-matrix', ctx, scope)
      ) {
        ensureListAdtId(expr.l);
        const listAst = new A.SConstruct(
          expr.l,
          new A.SConstructNormal(),
          new A.SId(expr.l, new A.SName(expr.l, 'list')),
          expr.values
        );
        return inferExpr(new A.SApp(expr.l, expr.constructorVal, [listAst]), ctx, scope, level, expectedTy);
      }

      if (isTroveExportedCtor(ctorAst, 'matrices', 'vector3d', ctx, scope)) {
        return inferExpr(new A.SApp(expr.l, expr.constructorVal, expr.values), ctx, scope, level, expectedTy);
      }

      if (
        A.isSId(ctorAst) &&
        !A.isSUnderscore(ctorAst.id) &&
        ctorAst.id.toname() === 'raw-array' &&
        lookupLocal('raw-array', ctx) === undefined &&
        !scope.values.has('raw-array')
      ) {
        return inferExpr(new A.SArray(expr.l, expr.values), ctx, scope, level, expectedTy);
      }

      if (
        isTroveExportedCtor(ctorAst, 'arrays', 'array', ctx, scope) ||
        isTroveExportedCtor(ctorAst, 'tables', 'raw-row', ctx, scope) ||
        isTroveExportedCtor(ctorAst, 'tables', 'table-from-columns', ctx, scope)
      ) {
        const rawArrAst = new A.SArray(expr.l, expr.values);
        const desugaredArr = new A.SApp(
          expr.l,
          new A.SDot(expr.l, expr.constructorVal, 'make'),
          [rawArrAst]
        );
        return inferExpr(desugaredArr, ctx, scope, level, expectedTy);
      }

      if (
        isTroveExportedCtor(ctorAst, 'string-dict', 'string-dict', ctx, scope) ||
        isTroveExportedCtor(ctorAst, 'string-dict', 'mutable-string-dict', ctx, scope)
      ) {
        if (expr.values.length === 0) {
          const desugared0 = new A.SApp(
            expr.l,
            new A.SDot(expr.l, expr.constructorVal, 'make0'),
            []
          );
          return inferExpr(desugared0, ctx, scope, level, expectedTy);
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
        return inferExpr(desugaredDict, ctx, scope, level, expectedTy);
      }

      if (
        isTroveExportedCtor(ctorAst, 'str-dict', 'string-dict', ctx, scope) ||
        isTroveExportedCtor(ctorAst, 'str-dict', 'mutable-string-dict', ctx, scope)
      ) {
        if (expr.values.length === 0) {
          const desugared0 = new A.SApp(
            expr.l,
            new A.SDot(expr.l, expr.constructorVal, 'make0'),
            []
          );
          return inferExpr(desugared0, ctx, scope, level, expectedTy);
        }
        const pairsRawAst = new A.SArray(expr.l, expr.values);
        const desugaredDict = new A.SApp(
          expr.l,
          new A.SDot(expr.l, expr.constructorVal, 'make-raw'),
          [pairsRawAst]
        );
        return inferExpr(desugaredDict, ctx, scope, level, expectedTy);
      }

      if (expr.values.length <= 5) {
        const makeField = `make${expr.values.length}`;
        if (expr.values.length > 0 && expr.values.length % 2 === 0) {
          let ctorNeedsAltPairs = false;
          try {
            const { ty: peekTy } = inferExpr(expr.constructorVal, ctx, scope, level);
            const dp = deref(peekTy);
            if (
              dp.tag === 'record' &&
              !dp.fields.some((f) => f.name === makeField) &&
              dp.fields.some((f) => f.name === 'make') &&
              dp.fields.some((f) => f.name === 'make0') &&
              !A.isSTuple(unwrapParens(expr.values[0]))
            ) {
              ctorNeedsAltPairs = true;
            }
          } catch (_e) {}
          if (ctorNeedsAltPairs) {
            ensureListAdtId(expr.l);
            const pairTuples: A.Expr[] = [];
            for (let i = 0; i < expr.values.length; i += 2) {
              pairTuples.push(new A.STuple(expr.values[i].l, [expr.values[i], expr.values[i + 1]]));
            }
            const pairsListAst = new A.SConstruct(
              expr.l,
              new A.SConstructNormal(),
              new A.SId(expr.l, new A.SName(expr.l, 'list')),
              pairTuples
            );
            const desugaredDict = new A.SApp(
              expr.l,
              new A.SDot(expr.l, expr.constructorVal, 'make'),
              [pairsListAst]
            );
            return inferExpr(desugaredDict, ctx, scope, level, expectedTy);
          }
        }
        const desugared = new A.SApp(
          expr.l,
          new A.SDot(expr.l, expr.constructorVal, makeField),
          expr.values
        );
        return inferExpr(desugared, ctx, scope, level, expectedTy);
      }

      ensureListAdtId(expr.l);
      const listAst = new A.SConstruct(
        expr.l,
        new A.SConstructNormal(),
        new A.SId(expr.l, new A.SName(expr.l, 'list')),
        expr.values
      );
      const desugaredMake = new A.SApp(
        expr.l,
        new A.SDot(expr.l, expr.constructorVal, 'make'),
        [listAst]
      );
      return inferExpr(desugaredMake, ctx, scope, level, expectedTy);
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
      const pKinds = inferTypeParamKinds(expr.params, [expr.ann], expr.args, expr.body);
      const { nextScope, binders: rawBinders } = withPolyTypeParams(expr.params, scope, pKinds);
      let expParams: readonly ITy[] | undefined = undefined;
      let expRet: ITy | undefined = undefined;
      if (expectedTy !== undefined && rawBinders.length === 0) {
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
        expParams,
        expr.body
      );
      const baseCtx = [...baseParamEntries, ...ctx];
      const declaredRet = A.isABlank(expr.ann)
        ? (expRet ?? freshUVar(level))
        : resolveAnn(expr.ann, nextScope, level, baseCtx, false, true);
      const { iexpr: bodyIr, ty: bodyTy } = applyDestructOps(baseCtx, destructOps, (innerCtx) =>
        inferExpr(expr.body, innerCtx, nextScope, level, declaredRet)
      );
      constrainSub(bodyTy, declaredRet, bodyReturnLoc(expr.body));
      const binders = finalizeBindersAvoids(rawBinders);
      const outIr = wrapIPolyLams(
        binders,
        { tag: 'ilam', params: paramTys, body: bodyIr, retTy: declaredRet, loc: expr.l },
        expr.l
      );
      const outTy = wrapPolyBindersITy(binders, ityArrow(paramTys, declaredRet));
      if (expr._check !== undefined && binders.length === 0) {
        const chkIr = inferCheckBlockExpr(expr._checkLoc ?? expr.l, expr.name || 'lam-where', expr._check, ctx, scope, level);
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
            throw new StaticTypeError('Mutable var binding cannot be a tuple pattern', b.b.l);
          }
          const nm = A.isSUnderscore(b.b.id) ? null : b.b.id.toname();
          const hasAnn = !A.isABlank(b.b.ann);
          let elemTy = hasAnn ? resolveAnn(b.b.ann, scope, level, curCtx, false, true) : freshUVar(level);
          const { iexpr: initIr, ty: initTy } = inferExpr(
            b.value,
            curCtx,
            scope,
            level,
            hasAnn && !hasActiveUVar(elemTy) ? elemTy : undefined
          );
          if (!hasAnn && deref(initTy).tag === 'sing_str') {
            elemTy = ityStr;
          }
          constrainSub(initTy, elemTy, b.l);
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
          const genBinders = defaultDirectionalAndGeneralize([boundTy], level, curCtx, canGen);
          const valIr = wrapIPolyLams(genBinders, rawValIr, b.l);
          const slotTy = wrapPolyBindersITy(genBinders, boundTy);
          letWrappers.push({ slotTy, valIr, loc: b.l });
          curCtx = [
            {
              name: nm,
              scheme: { binders: genBinders, bodyTy: boundTy },
              ctorOrigin: detectCtorOrigin(b.value, curCtx, scope),
              shadowedInFrame: false,
            },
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
          throw new StaticTypeError('newtype is not supported in Phase 3', b.l);
        }
        const pKinds = inferTypeParamKinds(b.params, [b.ann]);
        const { nextScope: aliasScope, binders: rawBinders } = withPolyTypeParams(b.params, nextScope, pKinds);
        const resolved = resolveAnn(b.ann, aliasScope, level, ctx, false, false);
        const binders = finalizeBindersAvoids(rawBinders);
        nextTypes.set(b.name.toname(), { kind: 'alias', binders, body: resolved });
      }
      return inferExpr(expr.body, ctx, nextScope, level, expectedTy);
    }
    if (A.isSLetrec(expr)) {
      if (expr.binds.length === 0) {
        return inferExpr(expr.body, ctx, scope, level, expectedTy);
      }
      const allLams = expr.binds.every((b) => A.isSLam(unwrapParens(b.value)));
      if (!allLams) {
        if (contextName === undefined || contextName === 'empty-context') {
          throw new StaticTypeError('letrec bindings in empty-context must be lambda expressions', expr.l);
        }
        const seenValNames = new Set<string>();
        const valSpecs: { nm: string | null; elemTy: ITy; valueAst: A.Expr; loc: Loc }[] = [];
        const recValEntries: LocalEntry[] = [];
        for (const b of expr.binds) {
          if (!A.isSBind(b.b)) {
            throw new StaticTypeError('letrec binding cannot be a tuple pattern', b.b.l);
          }
          const nm = A.isSUnderscore(b.b.id) ? null : b.b.id.toname();
          if (nm !== null) {
            if (seenValNames.has(nm)) {
              throw new StaticTypeError(`Duplicate binding '${nm}' in letrec`, b.l);
            }
            seenValNames.add(nm);
          }
          const elemTy = A.isABlank(b.b.ann)
            ? freshUVar(level)
            : resolveAnn(b.b.ann, scope, level, ctx, false, true);
          valSpecs.push({ nm, elemTy, valueAst: b.value, loc: b.l });
          recValEntries.push({
            name: nm,
            scheme: { binders: [], bodyTy: elemTy },
            refKind: 'letrec-uninit',
            shadowedInFrame: false,
          });
        }
        const innerCtx: LocalEntry[] = [...recValEntries.slice().reverse(), ...ctx];
        const m = valSpecs.length;
        const setSteps: IExpr[] = [];
        for (let i = 0; i < m; i++) {
          const vs = valSpecs[i];
          const { iexpr: rhsIr, ty: rhsTy } = inferExpr(vs.valueAst, innerCtx, scope, level, vs.elemTy);
          constrainSub(rhsTy, vs.elemTy, vs.loc);
          const cellBvar: IExpr = { tag: 'ibvar', idx: m - 1 - i, ty: ityRef(vs.elemTy), loc: vs.loc };
          setSteps.push({
            tag: 'iset_ref',
            ref: cellBvar,
            elemTy: vs.elemTy,
            val: { tag: 'iascribe', expr: rhsIr, targetTy: vs.elemTy, loc: vs.loc },
            loc: vs.loc,
          });
        }
        const { iexpr: bodyIr, ty: bodyTy } = inferExpr(expr.body, innerCtx, scope, level, expectedTy);
        let seqChain = bodyIr;
        for (let i = setSteps.length - 1; i >= 0; i--) {
          seqChain = { tag: 'iseq', first: setSteps[i], second: seqChain, loc: valSpecs[i].loc };
        }
        for (let i = m - 1; i >= 0; i--) {
          const vs = valSpecs[i];
          seqChain = {
            tag: 'ilet',
            ty: ityRef(vs.elemTy),
            val: { tag: 'ialloc_uninit', elemTy: vs.elemTy, loc: vs.loc },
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
          throw new StaticTypeError('letrec bindings in Phase 3 must be lambda functions', b.l);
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
        const pKinds = inferTypeParamKinds(rhs.params, [rhs.ann, b.b.ann], rhs.args, rhs.body);
        const { nextScope: fnScope, binders: explicitBinders } = withPolyTypeParams(rhs.params, scope, pKinds);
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
        const finalizedExplicit = finalizeBindersAvoids(explicitBinders);
        const arrowTy = ityArrow(paramTys, retTy);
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
          inferExpr(s.lam.body, innerCtx, s.fnScope, recLevel, s.retTy)
        );
        constrainSub(bTy, s.retTy, bodyReturnLoc(s.lam.body));
        bodies.push(bIr);
      }
      flushDeferredPolyDots(false);
      const finalSigs: IFixSig[] = [];
      const postRecEntries: LocalEntry[] = [];
      for (let i = 0; i < funSpecs.length; i++) {
        const s = funSpecs[i];
        const canGenImplicit = funSpecs.length === 1 && s.explicitBinders.length === 0;
        const extraBinders = defaultDirectionalAndGeneralize([s.arrowTy], level, ctx, canGenImplicit);
        const allBinders = finalizeBindersAvoids([...s.explicitBinders, ...extraBinders]);
        if (recSelfSigs[i] !== undefined && allBinders.length > 0) {
          recSelfSigs[i]!.binders = allBinders;
        }
        finalSigs.push({ name: s.name ?? undefined, binders: allBinders, params: s.paramTys, ret: s.retTy });
        postRecEntries.push({
          name: s.name,
          scheme: { binders: allBinders, bodyTy: s.arrowTy },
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
    if (A.isSTemplate(expr)) {
      const errMod = compiledTroveModules.get('error') ?? compileTroveModule('error', expr.l);
      const slMod = compiledTroveModules.get('srcloc') ?? compileTroveModule('srcloc', expr.l);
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
        const { iexpr: slFn, ty: slFnTy } = inferGlobalRefExpr(slRef, level, l);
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
        const { iexpr: tmplFn, ty: tmplFnTy } = inferGlobalRefExpr(tmplRef, level, l);
        const dTmpl = deref(tmplFnTy) as Extract<ITy, { tag: 'arrow' }>;
        const exnVal: IExpr = {
          tag: 'iapp',
          fn: tmplFn,
          fnParamTys: dTmpl.params,
          fnRetTy: dTmpl.ret,
          args: [{ tag: 'iascribe', expr: slVal, targetTy: ityTop, loc: l }],
          loc: l,
        };
        const { iexpr: raiseRtFn, ty: raiseRtFnTy } = inferGlobalRefExpr(raiseRtRef, level, l);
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
        const { iexpr: mIr } = inferExpr(expr.message, ctx, scope, level);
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
        const { iexpr: vIr } = inferExpr(sf.value, ctx, scope, level);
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
        tag: 'ituple',
        elems: itemIrs,
        elemTys: itemTys,
        loc: expr.l,
      };
      const itemsTupTy = ityTuple(itemTys);
      const spyPayloadIr: IExpr = {
        tag: 'iascribe',
        expr: {
          tag: 'ituple',
          elems: [mkStrLitAsStr('__pyret_spy__', expr.l), msgStrIr, itemsTupIr],
          elemTys: [ityStr, ityStr, itemsTupTy],
          loc: expr.l,
        },
        targetTy: ityTop,
        loc: expr.l,
      };
      return {
        iexpr: {
          tag: 'iprim',
          prim: 'print-val',
          paramTys: [tyTop],
          retTy: tyNothing,
          args: [spyPayloadIr],
          loc: expr.l,
        },
        ty: ityNothing,
      };
    }
    if (A.isSCheck(expr)) {
      const title =
        expr.name ??
        (expr.keywordCheck
          ? `check-block-${++anonCheckCounter}`
          : `examples-block-${++anonExamplesCounter}`);
      const chkIr = inferCheckBlockExpr(expr.l, title, expr.body, ctx, scope, level);
      return { iexpr: chkIr, ty: ityNothing };
    }
    if (A.isSCheckTest(expr)) {
      return inferCheckTestExpr(expr, ctx, scope, level);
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
      if (op === 'op^') {
        return inferExpr(new A.SApp(expr.l, expr.right, [expr.left]), ctx, scope, level, expectedTy);
      }
      if (op === 'opand') {
        const { iexpr: lIr, ty: lTy } = inferExpr(expr.left, ctx, scope, level, ityBool);
        withDiagContext("in 'and' left operand", () => constrainSub(lTy, ityBool, expr.left.l));
        const { iexpr: rIr, ty: rTy } = inferExpr(expr.right, ctx, scope, level, ityBool);
        withDiagContext("in 'and' right operand", () => constrainSub(rTy, ityBool, expr.right.l));
        const falseLit: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: false }, ty: tyBool, loc: expr.l };
        return {
          iexpr: { tag: 'iif', cond: lIr, thenBranch: rIr, elseBranch: falseLit, joinTy: ityBool, loc: expr.l },
          ty: ityBool,
        };
      }
      if (op === 'opor') {
        const { iexpr: lIr, ty: lTy } = inferExpr(expr.left, ctx, scope, level, ityBool);
        withDiagContext("in 'or' left operand", () => constrainSub(lTy, ityBool, expr.left.l));
        const { iexpr: rIr, ty: rTy } = inferExpr(expr.right, ctx, scope, level, ityBool);
        withDiagContext("in 'or' right operand", () => constrainSub(rTy, ityBool, expr.right.l));
        const trueLit: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: true }, ty: tyBool, loc: expr.l };
        return {
          iexpr: { tag: 'iif', cond: lIr, thenBranch: trueLit, elseBranch: rIr, joinTy: ityBool, loc: expr.l },
          ty: ityBool,
        };
      }
      if (op === 'op==' || op === 'op<>') {
        const negate = op === 'op<>';
        const { iexpr: lIr, ty: lTy } = inferExpr(expr.left, ctx, scope, level);
        const { iexpr: rIr, ty: rTy } = inferExpr(expr.right, ctx, scope, level);
        const dl = deref(lTy);
        const dr = deref(rTy);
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
          const rSh = shiftIExprBvars(rIr, 1, 0);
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
          op === 'op+' && expectedTy !== undefined && deref(expectedTy).tag !== 'sing_str' ? expectedTy : undefined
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
        if (dl.tag === 'record' || dl.tag === 'open_rec') {
          const mfTy =
            dl.tag === 'record'
              ? dl.fields.find((x) => x.name === methodDispatchName)?.ty
              : lookupISchemaEntry(dl.schema, iklit(methodDispatchName))?.ty;
          if (mfTy !== undefined) {
            const dmf = deref(mfTy);
            const isMeth = dmf.tag === 'meth';
            if (isMeth) {
              constrainSub(dl, dmf.selfTy, expr.l);
            }
            const projTy = deref(isMeth ? ityArrow(dmf.params, dmf.ret, dmf.isPolyMeth) : dmf);
            const baseProjIr: IExpr = {
              tag: 'iget_field',
              expr: lUnwrappedIr,
              recTy: dl,
              field: methodDispatchName,
              resTy: projTy,
              eraseMeth: isMeth,
              loc: expr.l,
            };
            const unwIr: IExpr =
              projTy.tag === 'arrow' && projTy.isPolyMeth && projTy.params.length === 0
                ? { tag: 'iapp', fn: baseProjIr, fnParamTys: [], fnRetTy: projTy.ret, args: [], loc: expr.l }
                : baseProjIr;
            const unwTy: ITy =
              projTy.tag === 'arrow' && projTy.isPolyMeth && projTy.params.length === 0 ? projTy.ret : projTy;
            const { ir: instIr, ty: instTy } = instantiateFieldForallIfNeeded(
              unwIr,
              unwTy,
              methodDispatchName,
              undefined,
              level,
              expr.l
            );
            return finishAppOnInferredFn(expr.l, instIr, instTy, [expr.right], ctx, scope, level, expectedTy);
          }
        }

        if (op === 'op-' || op === 'op*' || op === 'op/') {
          const shortArith = op.substring(2);
          withDiagContext(`in '${shortArith}' left operand`, () => constrainSub(lRawTy, ityNum, expr.left.l));
          const { iexpr: rIr, ty: rTy } = inferExpr(expr.right, ctx, scope, level, ityNum);
          withDiagContext(`in '${shortArith}' right operand`, () => constrainSub(rTy, ityNum, expr.right.l));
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
        const dL0 = deref(lRawTy);
        const effectiveLTy = dL0.tag === 'sing_str' ? ityStr : dL0.tag === 'bot' ? freshUVar(level) : lRawTy;
        if (op === 'op+') {
          const { iexpr: rIr, ty: rRawTy } = inferExpr(expr.right, ctx, scope, level, effectiveLTy);
          const dR0 = deref(rRawTy);
          const effectiveRTy = dR0.tag === 'sing_str' ? ityStr : dR0.tag === 'bot' ? effectiveLTy : rRawTy;
          withDiagContext("in '+' operands", () => unify(effectiveLTy, effectiveRTy, expr.l));
          const dlResolved = deref(effectiveLTy);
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
          const shortCmp = op.substring(2);
          const { iexpr: rIr, ty: rRawTy } = inferExpr(expr.right, ctx, scope, level, effectiveLTy);
          const dR0 = deref(rRawTy);
          const effectiveRTy = dR0.tag === 'sing_str' ? ityStr : dR0.tag === 'bot' ? effectiveLTy : rRawTy;
          withDiagContext(`in '${shortCmp}' operands`, () => unify(effectiveLTy, effectiveRTy, expr.l));
          const dlResolved = deref(effectiveLTy);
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
      throw new StaticTypeError(`Unsupported operator '${op}' in Phase 3`, expr.l);
    }
    if (A.isSIf(expr)) {
      if (expr.branches.length < 2) {
        throw new StaticTypeError('if expression requires an else: branch (use when for one-armed conditionals)', expr.l);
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
      return inferBranchesWithIElse(expr.l, expr.branches, noMatchElse, ityBot, ctx, scope, level, expectedTy);
    }
    if (A.isSIfElse(expr)) {
      return inferBranches(expr.l, expr.branches, expr._else, ctx, scope, level, expectedTy);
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
      return inferBranchesWithIElse(expr.l, expr.branches, noMatchElse, ityBot, ctx, scope, level, expectedTy);
    }
    if (A.isSIfPipeElse(expr)) {
      return inferBranches(expr.l, expr.branches, expr._else, ctx, scope, level, expectedTy);
    }
    if (A.isSWhen(expr)) {
      const { iexpr: condIr, ty: condTy } = inferExpr(expr.test, ctx, scope, level, ityBool);
      withDiagContext("in 'when' condition", () => constrainSub(condTy, ityBool, expr.test.l));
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
      if (isTroveExportedCtor(fnUnwrapped, 'tables', 'table-from-column', ctx, scope) && expr.args.length === 2) {
        const maybeStatic = tryInferStaticTableFromColumn(expr.l, expr.args, ctx, scope, level);
        if (maybeStatic !== undefined) return maybeStatic;
      }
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
      let directCalleeName: string | undefined = undefined;
      if (A.isSId(fnUnwrapped) && !A.isSUnderscore(fnUnwrapped.id)) {
        directCalleeName = fnUnwrapped.id.toname();
      } else if (A.isSInstantiate(fnUnwrapped)) {
        const instInner = unwrapParens(fnUnwrapped.expr);
        if (A.isSId(instInner) && !A.isSUnderscore(instInner.id)) {
          directCalleeName = instInner.id.toname();
        }
      }
      return finishAppOnInferredFn(expr.l, fnIr, fnTy, expr.args, ctx, scope, level, expectedTy, directCalleeName);
    }

    throw new StaticTypeError(`Unsupported construct '${expr.$name}' in Static Pyret Phase 3`, (expr as any).l ?? dummyLoc);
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
      case 'try-catch': {
        if (args.length !== 2) {
          throw new StaticTypeError(`Builtin '${name}' expects 2 arguments, got ${args.length}`, loc);
        }
        const outTy = freshUVar(level);
        const expThunkTy = ityArrow([], outTy);
        const expHandlerTy = ityArrow([ityStr, ityTop], outTy);
        const { iexpr: thunkIr, ty: thunkTy } = inferExpr(args[0], ctx, scope, level, expThunkTy);
        constrainSub(thunkTy, expThunkTy, args[0].l);
        const { iexpr: handlerIr, ty: handlerTy } = inferExpr(args[1], ctx, scope, level, expHandlerTy);
        constrainSub(handlerTy, expHandlerTy, args[1].l);
        const bodyCall: IExpr = {
          tag: 'iapp',
          fn: thunkIr,
          fnParamTys: [],
          fnRetTy: outTy,
          args: [],
          loc,
        };
        return {
          iexpr: { tag: 'itry_catch', body: bodyCall, handler: handlerIr, resTy: outTy, loc },
          ty: outTy,
        };
      }
      case 'table-empty-from-row': {
        if (args.length !== 1) {
          throw new StaticTypeError(`Builtin '${name}' expects 1 argument, got ${args.length}`, loc);
        }
        const { iexpr: rIr, ty: rTy } = inferExpr(args[0], ctx, scope, level);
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
        const { iexpr: aIr } = inferExpr(args[0], ctx, scope, level);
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
        const { iexpr: aIr, ty: aTy } = inferExpr(args[0], ctx, scope, level);
        const bvar0: IExpr = { tag: 'ibvar', idx: 0, ty: aTy, loc };
        const printArg: IExpr =
          entry.kind === 'display'
            ? {
                tag: 'iascribe',
                expr: {
                  tag: 'ituple',
                  elems: [
                    mkStrLitAsStr('__pyret_display__', loc),
                    { tag: 'iascribe', expr: bvar0, targetTy: ityTop, loc },
                  ],
                  elemTys: [ityStr, ityTop],
                  loc,
                },
                targetTy: ityTop,
                loc,
              }
            : bvar0;
        const printPrim: IExpr = {
          tag: 'iprim',
          prim: 'print-val',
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
      case 'poly-store': {
        switch (entry.op) {
          case 'ref-get': {
            if (args.length !== 1) {
              throw new StaticTypeError(`Builtin 'ref-get' expects 1 argument, got ${args.length}`, loc);
            }
            const elemTy = freshUVar(level);
            const expRefTy = ityRef(elemTy);
            const { iexpr: rIr, ty: rTy } = inferExpr(args[0], ctx, scope, level, expRefTy);
            constrainSub(rTy, expRefTy, args[0].l);
            return {
              iexpr: { tag: 'ideref', ref: rIr, elemTy, loc },
              ty: elemTy,
            };
          }
          case 'ref-set': {
            if (args.length !== 2) {
              throw new StaticTypeError(`Builtin 'ref-set' expects 2 arguments, got ${args.length}`, loc);
            }
            const elemTy = freshUVar(level);
            const expRefTy = ityRef(elemTy);
            const { iexpr: rIr, ty: rTy } = inferExpr(args[0], ctx, scope, level, expRefTy);
            constrainSub(rTy, expRefTy, args[0].l);
            const { iexpr: vIr, ty: vTy } = inferExpr(args[1], ctx, scope, level, elemTy);
            constrainSub(vTy, elemTy, args[1].l);
            return {
              iexpr: { tag: 'iset_ref', ref: rIr, elemTy, val: vIr, loc },
              ty: ityNothing,
            };
          }
          case 'raw-array-of': {
            if (args.length !== 2) {
              throw new StaticTypeError(`Builtin 'raw-array-of' expects 2 arguments, got ${args.length}`, loc);
            }
            const { iexpr: initIr, ty: initTy } = inferExpr(args[0], ctx, scope, level);
            const elemTy = deref(initTy).tag === 'sing_str' ? ityStr : initTy;
            const { iexpr: cntIr, ty: cntTy } = inferExpr(args[1], ctx, scope, level, ityNum);
            constrainSub(cntTy, ityNum, args[1].l);
            return {
              iexpr: { tag: 'iraw_array_of', elemTy, init: initIr, count: cntIr, loc },
              ty: ityRawArray(elemTy),
            };
          }
          case 'raw-array-get': {
            if (args.length !== 2) {
              throw new StaticTypeError(`Builtin 'raw-array-get' expects 2 arguments, got ${args.length}`, loc);
            }
            const elemTy = freshUVar(level);
            const expArrTy = ityRawArray(elemTy);
            const { iexpr: aIr, ty: aTy } = inferExpr(args[0], ctx, scope, level, expArrTy);
            constrainSub(aTy, expArrTy, args[0].l);
            const { iexpr: iIr, ty: iTy } = inferExpr(args[1], ctx, scope, level, ityNum);
            constrainSub(iTy, ityNum, args[1].l);
            return {
              iexpr: { tag: 'iraw_array_get', arr: aIr, elemTy, idx: iIr, loc },
              ty: elemTy,
            };
          }
          case 'raw-array-set': {
            if (args.length !== 3) {
              throw new StaticTypeError(`Builtin 'raw-array-set' expects 3 arguments, got ${args.length}`, loc);
            }
            const elemTy = freshUVar(level);
            const expArrTy = ityRawArray(elemTy);
            const { iexpr: aIr, ty: aTy } = inferExpr(args[0], ctx, scope, level, expArrTy);
            constrainSub(aTy, expArrTy, args[0].l);
            const { iexpr: iIr, ty: iTy } = inferExpr(args[1], ctx, scope, level, ityNum);
            constrainSub(iTy, ityNum, args[1].l);
            const { iexpr: vIr, ty: vTy } = inferExpr(args[2], ctx, scope, level, elemTy);
            constrainSub(vTy, elemTy, args[2].l);
            return {
              iexpr: { tag: 'iraw_array_set', arr: aIr, elemTy, idx: iIr, val: vIr, loc },
              ty: expArrTy,
            };
          }
          case 'raw-array-length': {
            if (args.length !== 1) {
              throw new StaticTypeError(`Builtin 'raw-array-length' expects 1 argument, got ${args.length}`, loc);
            }
            const elemTy = freshUVar(level);
            const expArrTy = ityRawArray(elemTy);
            const { iexpr: aIr, ty: aTy } = inferExpr(args[0], ctx, scope, level, expArrTy);
            constrainSub(aTy, expArrTy, args[0].l);
            return {
              iexpr: { tag: 'iraw_array_len', arr: aIr, elemTy, loc },
              ty: ityNum,
            };
          }
        }
      }
    }
  }

  function groundTagKey(tag: GroundTag): string {
    return tag.kind === 'adt0' ? `adt0:${tag.adtId}` : tag.kind;
  }

  function narrowTargetITy(tag: GroundTag): ITy {
    if (tag.kind === 'num') return ityNum;
    if (tag.kind === 'str') return ityStr;
    if (tag.kind === 'bool') return ityBool;
    if (tag.kind === 'nothing') return ityNothing;
    return makeAdtITy(tag.adtId, []);
  }

  function collectGroundUnionTags(t0: ITy, out: Map<string, GroundTag>): boolean {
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

  function buildPureNarrowedIr(tag: GroundTag, locIdx: number, origTy: ITy, loc: Loc): IExpr {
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

  function resolveGroundAdtPredDefIdx(
    defIdx: number
  ): { readonly adtId: number; readonly excludesAll: boolean } | undefined {
    for (let i = 0; i < adts.length; i++) {
      const meta = adts[i];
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

  function tryDetectNarrowingTest(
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
      const scopedVal = scope.values.get(fnName);
      if (scopedVal === undefined) {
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
      if (scopedVal.kind === 'def') {
        const adtHit = resolveGroundAdtPredDefIdx(scopedVal.defIdx);
        if (adtHit !== undefined) {
          const g: GroundTag = { kind: 'adt0', adtId: adtHit.adtId };
          return {
            varName,
            locIdx: locHit.idx,
            origTy: locHit.scheme.bodyTy,
            kind: g,
            targetTy: makeAdtITy(adtHit.adtId, []),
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
        const adtHit = resolveGroundAdtPredDefIdx(scopedVal.defIdx);
        if (adtHit !== undefined) {
          const g: GroundTag = { kind: 'adt0', adtId: adtHit.adtId };
          return {
            varName,
            locIdx: locHit.idx,
            origTy: locHit.scheme.bodyTy,
            kind: g,
            targetTy: makeAdtITy(adtHit.adtId, []),
            excludesAll: adtHit.excludesAll,
          };
        }
      }
    }
    return undefined;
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
    const excludedByVar = new Map<string, { locIdx: number; origTy: ITy; kinds: Set<string> }>();
    for (const br of branches) {
      const n = tryDetectNarrowingTest(br.test, ctx, scope);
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
    return inferBranchesWithIElse(
      loc,
      branches,
      () => {
        if (elseNarrow !== undefined) {
          const remTy = narrowTargetITy(elseNarrow.remKind);
          const elseCtx: LocalEntry[] = [
            { name: elseNarrow.varName, scheme: { binders: [], bodyTy: remTy }, shadowedInFrame: false },
            ...ctx,
          ];
          const innerElse = inferExpr(elseAst, elseCtx, scope, level, expectedTy);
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
        const rawElse = inferExpr(elseAst, ctx, scope, level, expectedTy);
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

  function inferBranchesWithIElse(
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
      throw new StaticTypeError('Conditional requires at least one branch', loc);
    }
    const elabBranches: { condIr: IExpr; bodyIr: IExpr; bodyTy: ITy; bodyLoc: Loc; loc: Loc }[] = [];
    for (const br of branches) {
      const { iexpr: condIr, ty: condTy } = inferExpr(br.test, ctx, scope, level, ityBool);
      withDiagContext('in condition', () => constrainSub(condTy, ityBool, br.test.l));
      const narrow = tryDetectNarrowingTest(br.test, ctx, scope);
      if (narrow !== undefined) {
        const thenCtx: LocalEntry[] = [
          { name: narrow.varName, scheme: { binders: [], bodyTy: narrow.targetTy }, shadowedInFrame: false },
          ...ctx,
        ];
        const { iexpr: innerBodyIr, ty: bodyTy } = inferExpr(br.body, thenCtx, scope, level, expectedTy);
        const wrappedBodyIr: IExpr = {
          tag: 'ilet',
          ty: narrow.targetTy,
          val: buildPureNarrowedIr(narrow.kind, narrow.locIdx, narrow.origTy, br.l),
          body: innerBodyIr,
          loc: br.l,
        };
        elabBranches.push({ condIr, bodyIr: wrappedBodyIr, bodyTy, bodyLoc: bodyReturnLoc(br.body), loc: br.l });
      } else {
        const { iexpr: bodyIr, ty: bodyTy } = inferExpr(br.body, ctx, scope, level, expectedTy);
        elabBranches.push({ condIr, bodyIr, bodyTy, bodyLoc: bodyReturnLoc(br.body), loc: br.l });
      }
    }
    const resolvedElse = isThunk
      ? elseSpec()
      : { elseIr: elseSpec, elseTy: elseTyOrCtx as ITy, elseLoc: loc };
    const branchItems: { ty: ITy; loc: Loc }[] = elabBranches.map((b) => ({ ty: b.bodyTy, loc: b.bodyLoc }));
    branchItems.push({ ty: resolvedElse.elseTy, loc: resolvedElse.elseLoc });
    const joined = joinSurfaceBranchList(branchItems, scope, expectedTy, loc);
    let accIr = resolvedElse.elseIr;
    for (let i = elabBranches.length - 1; i >= 0; i--) {
      const b = elabBranches[i];
      accIr = { tag: 'iif', cond: b.condIr, thenBranch: b.bodyIr, elseBranch: accIr, joinTy: joined, loc: b.loc };
    }
    return { iexpr: accIr, ty: joined };
  }

  function addExactDef(name: string, ty: Ty, body: Expr, paramIds: readonly number[], bodyITy: ITy, loc: Loc): number {
    const binders: IPolyBinder[] = paramIds.map((id) => ({ kind: 'ty' as const, id }));
    const idx = pendingDefs.length;
    pendingDefs.push({
      slotKind: 'def',
      name,
      binders,
      kind: { tag: 'exact-ir', ty, body },
      scheme: { binders, bodyTy: bodyITy },
      closedTy: ty,
      loc,
    });
    return idx;
  }

  function ityMentionsBinderIds(
    t: ITy,
    tyIds: ReadonlySet<number>,
    keyIds: ReadonlySet<number>,
    rowIds: ReadonlySet<number>,
    seenMu?: Set<number>
  ): string | undefined {
    const d = deref(t);
    switch (d.tag) {
      case 'skolem':
        return tyIds.has(d.id) ? d.name : undefined;
      case 'uvar':
        return d.generalizedParamId !== undefined && tyIds.has(d.generalizedParamId) ? `T${d.generalizedParamId}` : undefined;
      case 'sing_str': {
        const k = derefKey(d.key);
        if (k.tag === 'kskolem' && keyIds.has(k.id)) return k.name;
        if (k.tag === 'kuvar' && k.generalizedParamId !== undefined && keyIds.has(k.generalizedParamId)) return `K${k.generalizedParamId}`;
        return undefined;
      }
      case 'arrow':
        for (const p of d.params) {
          const h = ityMentionsBinderIds(p, tyIds, keyIds, rowIds, seenMu);
          if (h !== undefined) return h;
        }
        return ityMentionsBinderIds(d.ret, tyIds, keyIds, rowIds, seenMu);
      case 'meth': {
        const hs = ityMentionsBinderIds(d.selfTy, tyIds, keyIds, rowIds, seenMu);
        if (hs !== undefined) return hs;
        for (const p of d.params) {
          const h = ityMentionsBinderIds(p, tyIds, keyIds, rowIds, seenMu);
          if (h !== undefined) return h;
        }
        return ityMentionsBinderIds(d.ret, tyIds, keyIds, rowIds, seenMu);
      }
      case 'forall_skolem': {
        if (!tyIds.has(d.paramId)) return ityMentionsBinderIds(d.body, tyIds, keyIds, rowIds, seenMu);
        const nextTy = new Set(tyIds);
        nextTy.delete(d.paramId);
        return ityMentionsBinderIds(d.body, nextTy, keyIds, rowIds, seenMu);
      }
      case 'forall_key_skolem': {
        if (!keyIds.has(d.paramId)) return ityMentionsBinderIds(d.body, tyIds, keyIds, rowIds, seenMu);
        const nextKey = new Set(keyIds);
        nextKey.delete(d.paramId);
        return ityMentionsBinderIds(d.body, tyIds, nextKey, rowIds, seenMu);
      }
      case 'forall_row_skolem': {
        if (!rowIds.has(d.paramId)) return ityMentionsBinderIds(d.body, tyIds, keyIds, rowIds, seenMu);
        const nextRow = new Set(rowIds);
        nextRow.delete(d.paramId);
        return ityMentionsBinderIds(d.body, tyIds, keyIds, nextRow, seenMu);
      }
      case 'forall_db':
      case 'forall_key_db':
      case 'forall_row_db':
      case 'mu_db':
        return ityMentionsBinderIds(d.body, tyIds, keyIds, rowIds, seenMu);
      case 'imu_obj': {
        const s = seenMu ?? new Set<number>();
        if (s.has(d.paramId)) return undefined;
        s.add(d.paramId);
        for (const f of d.fields) {
          const h = ityMentionsBinderIds(f.ty, tyIds, keyIds, rowIds, s);
          if (h !== undefined) return h;
        }
        return undefined;
      }
      case 'tuple':
        for (const e of d.elems) {
          const h = ityMentionsBinderIds(e, tyIds, keyIds, rowIds, seenMu);
          if (h !== undefined) return h;
        }
        return undefined;
      case 'record':
        for (const f of d.fields) {
          const h = ityMentionsBinderIds(f.ty, tyIds, keyIds, rowIds, seenMu);
          if (h !== undefined) return h;
        }
        return undefined;
      case 'open_rec':
      case 'table':
      case 'row': {
        const s = normalizeISchema(d.schema);
        for (const e of s.entries) {
          const k = derefKey(e.key);
          if (k.tag === 'kskolem' && keyIds.has(k.id)) return k.name;
          if (k.tag === 'kuvar' && k.generalizedParamId !== undefined && keyIds.has(k.generalizedParamId)) return `K${k.generalizedParamId}`;
          const h = ityMentionsBinderIds(e.ty, tyIds, keyIds, rowIds, seenMu);
          if (h !== undefined) return h;
        }
        if (s.tail.tag === 'slush') return ityMentionsBinderIds(s.tail.ty, tyIds, keyIds, rowIds, seenMu);
        if (s.tail.tag === 'rskolem' && rowIds.has(s.tail.id)) return s.tail.name;
        if (s.tail.tag === 'ruvar' && s.tail.generalizedParamId !== undefined && rowIds.has(s.tail.generalizedParamId)) return `R${s.tail.generalizedParamId}`;
        return undefined;
      }
      case 'ref':
      case 'raw_array':
        return ityMentionsBinderIds(d.ty, tyIds, keyIds, rowIds, seenMu);
      case 'data':
        for (const a of d.args) {
          const h = ityMentionsBinderIds(a.ty, tyIds, keyIds, rowIds, seenMu);
          if (h !== undefined) return h;
        }
        return undefined;
      case 'union':
        return (
          ityMentionsBinderIds(d.left, tyIds, keyIds, rowIds, seenMu) ??
          ityMentionsBinderIds(d.right, tyIds, keyIds, rowIds, seenMu)
        );
      default:
        return undefined;
    }
  }

  function ityMentionsDisallowedSkolem(t: ITy, allowedTyIds: ReadonlySet<number>, seenMu?: Set<number>): string | undefined {
    const d = deref(t);
    switch (d.tag) {
      case 'skolem':
        return allowedTyIds.has(d.id) ? undefined : d.name;
      case 'uvar':
        return d.generalizedParamId !== undefined && !allowedTyIds.has(d.generalizedParamId)
          ? `T${d.generalizedParamId}`
          : undefined;
      case 'sing_str': {
        const k = derefKey(d.key);
        if (k.tag === 'kskolem') return k.name;
        if (k.tag === 'kuvar' && k.generalizedParamId !== undefined) return `K${k.generalizedParamId}`;
        return undefined;
      }
      case 'arrow':
        for (const p of d.params) {
          const h = ityMentionsDisallowedSkolem(p, allowedTyIds, seenMu);
          if (h !== undefined) return h;
        }
        return ityMentionsDisallowedSkolem(d.ret, allowedTyIds, seenMu);
      case 'meth': {
        const hs = ityMentionsDisallowedSkolem(d.selfTy, allowedTyIds, seenMu);
        if (hs !== undefined) return hs;
        for (const p of d.params) {
          const h = ityMentionsDisallowedSkolem(p, allowedTyIds, seenMu);
          if (h !== undefined) return h;
        }
        return ityMentionsDisallowedSkolem(d.ret, allowedTyIds, seenMu);
      }
      case 'forall_skolem': {
        const nextAllowed = new Set(allowedTyIds);
        nextAllowed.add(d.paramId);
        return ityMentionsDisallowedSkolem(d.body, nextAllowed, seenMu);
      }
      case 'forall_db':
      case 'forall_key_db':
      case 'forall_row_db':
      case 'mu_db':
        return ityMentionsDisallowedSkolem(d.body, allowedTyIds, seenMu);
      case 'forall_key_skolem':
      case 'forall_row_skolem':
        return ityMentionsDisallowedSkolem(d.body, allowedTyIds, seenMu);
      case 'imu_obj': {
        const s = seenMu ?? new Set<number>();
        if (s.has(d.paramId)) return undefined;
        s.add(d.paramId);
        for (const f of d.fields) {
          const h = ityMentionsDisallowedSkolem(f.ty, allowedTyIds, s);
          if (h !== undefined) return h;
        }
        return undefined;
      }
      case 'tuple':
        for (const e of d.elems) {
          const h = ityMentionsDisallowedSkolem(e, allowedTyIds, seenMu);
          if (h !== undefined) return h;
        }
        return undefined;
      case 'record':
        for (const f of d.fields) {
          const h = ityMentionsDisallowedSkolem(f.ty, allowedTyIds, seenMu);
          if (h !== undefined) return h;
        }
        return undefined;
      case 'open_rec':
      case 'table':
      case 'row': {
        const s = normalizeISchema(d.schema);
        for (const e of s.entries) {
          const k = derefKey(e.key);
          if (k.tag === 'kskolem') return k.name;
          if (k.tag === 'kuvar' && k.generalizedParamId !== undefined) return `K${k.generalizedParamId}`;
          const h = ityMentionsDisallowedSkolem(e.ty, allowedTyIds, seenMu);
          if (h !== undefined) return h;
        }
        if (s.tail.tag === 'slush') return ityMentionsDisallowedSkolem(s.tail.ty, allowedTyIds, seenMu);
        if (s.tail.tag === 'rskolem') return s.tail.name;
        if (s.tail.tag === 'ruvar' && s.tail.generalizedParamId !== undefined) return `R${s.tail.generalizedParamId}`;
        return undefined;
      }
      case 'ref':
      case 'raw_array':
        return ityMentionsDisallowedSkolem(d.ty, allowedTyIds, seenMu);
      case 'data':
        for (const a of d.args) {
          const h = ityMentionsDisallowedSkolem(a.ty, allowedTyIds, seenMu);
          if (h !== undefined) return h;
        }
        return undefined;
      case 'union':
        return (
          ityMentionsDisallowedSkolem(d.left, allowedTyIds, seenMu) ??
          ityMentionsDisallowedSkolem(d.right, allowedTyIds, seenMu)
        );
      default:
        return undefined;
    }
  }

  function buildMethodExprAndTy(
    binders: readonly IPolyBinder[],
    selfTy: ITy,
    paramTys: readonly ITy[],
    bodyIr: IExpr,
    retTy: ITy,
    loc: Loc,
    selfLoc: Loc
  ): { methIr: IExpr; methTy: ITy } {
    if (binders.length === 0) {
      return {
        methIr: { tag: 'imeth', selfTy, params: paramTys, body: bodyIr, retTy, loc },
        methTy: ityMeth(selfTy, paramTys, retTy),
      };
    }
    const tyIds = new Set<number>();
    const keyIds = new Set<number>();
    const rowIds = new Set<number>();
    for (const b of binders) {
      if (b.kind === 'ty') tyIds.add(b.id);
      else if (b.kind === 'key') keyIds.add(b.id);
      else rowIds.add(b.id);
    }
    const selfHit = ityMentionsBinderIds(selfTy, tyIds, keyIds, rowIds);
    if (selfHit !== undefined) {
      throw new StaticTypeError(
        `Method 'self' annotation cannot reference method type parameter '${selfHit}'`,
        selfLoc
      );
    }
    const polyFnTy = wrapPolyBindersITy(binders, ityArrow(paramTys, retTy));
    const polyFnIr = wrapIPolyLams(binders, { tag: 'ilam', params: paramTys, body: bodyIr, retTy, loc }, loc);
    return {
      methIr: { tag: 'imeth', selfTy, params: [], body: polyFnIr, retTy: polyFnTy, loc },
      methTy: ityMeth(selfTy, [], polyFnTy, true),
    };
  }

  function elaborateSDataGroup(
    groupDatas: readonly A.SData[],
    scope: ScopeEnv,
    level: number,
    ctx: readonly LocalEntry[],
    localModuleExports?: ModuleExports,
    deferredMethodSink?: ((
      extraValues?: ReadonlyMap<string, GlobalValRef>,
      skipDirectionalDefault?: boolean
    ) => readonly ITy[])[]
  ): void {
    const entries = groupDatas.map((stmt) => {
      if (stmt.mixins.length > 0) {
        throw new StaticTypeError('data deriving/mixins are not supported in Phase 3', stmt.l);
      }
      const adtId = adts.length;
      const { nextScope: adtScope, paramIds: adtParamIds } = withTypeParams(
        stmt.params,
        scope.typeParams.size > 0 ? { ...scope, typeParams: new Map() } : scope
      );
      const k = adtParamIds.length;
      const meta: AdtMeta = {
        adtId,
        name: stmt.name,
        paramIds: adtParamIds,
        variances: new Array(k).fill('bivar'),
        variants: [],
        variantFieldITys: [],
        variantElemITys: [],
        variantFieldMutable: [],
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
      return {
        stmt,
        adtId,
        adtScope,
        adtParamIds,
        k,
        meta,
        rawVariantFieldTysForVariance: [] as Ty[],
        rawVariantElemConcreteTys: [] as Ty[][],
        blankFieldUVars: [] as Extract<ITy, { tag: 'uvar' }>[],
      };
    });

    for (const ent of entries) {
      const { stmt, adtId, adtScope, adtParamIds, meta, rawVariantFieldTysForVariance, rawVariantElemConcreteTys } = ent;
      const seenVariants = new Set<string>();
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
          meta.variantElemITys.push([]);
          meta.variantFieldMutable.push([]);
          rawVariantElemConcreteTys.push([]);
          meta.variants.push({ name: v.name, isSingleton: true, fields: [] });
        } else {
          const seenFields = new Set<string>();
          const fieldITys: IRecordField[] = [];
          const elemITys: IRecordField[] = [];
          const fieldMuts: boolean[] = [];
          const elemConcretes: Ty[] = [];
          const fieldConcrete: RecordFieldTy[] = [];
          for (const m of v.members) {
            const isMut = A.isSMutable(m.memberType);
            if (!A.isSBind(m.bind) || A.isSUnderscore(m.bind.id)) {
              throw new StaticTypeError(`Variant '${v.name}' fields must be named identifiers`, m.l);
            }
            const fnm = m.bind.id.toname();
            if (seenFields.has(fnm)) {
              throw new StaticTypeError(`Duplicate field '${fnm}' in variant '${v.name}'`, m.l);
            }
            seenFields.add(fnm);
            const hasAnyMethods =
              stmt.sharedMembers.length > 0 || stmt.variants.some((vv) => vv.withMembers.length > 0);
            let elemITy: ITy;
            let isBlankUVar = false;
            if (A.isABlank(m.bind.ann)) {
              if (ent.k === 0) {
                const uv = freshUVar(0);
                ent.blankFieldUVars.push(uv);
                pendingBlankAdtUVars.push(uv);
                elemITy = uv;
                isBlankUVar = true;
              } else {
                elemITy = ityTop;
              }
            } else {
              elemITy = resolveAnn(m.bind.ann, adtScope, level, ctx, false, false);
              const badCapture = ityMentionsDisallowedSkolem(elemITy, new Set(adtParamIds));
              if (badCapture !== undefined) {
                throw new StaticTypeError(
                  `Data declaration '${stmt.name}' cannot capture outer type parameter '${badCapture}'`,
                  m.l
                );
              }
            }
            const storedITy = isMut ? ityRef(elemITy) : elemITy;
            elemITys.push({ name: fnm, ty: elemITy });
            fieldITys.push({ name: fnm, ty: storedITy });
            fieldMuts.push(isMut);
            const elemConcrete = isBlankUVar ? tyTop : zonkTy(elemITy, { ...EMPTY_ZONK_STACKS, ty: adtParamIds });
            if (!noSurfaceMeth(elemConcrete)) {
              throw new StaticTypeError('Bare method types cannot appear directly in ADT variant fields', m.l);
            }
            const storedConcrete = isMut ? tyRef(elemConcrete) : elemConcrete;
            elemConcretes.push(elemConcrete);
            fieldConcrete.push({ name: fnm, ty: storedConcrete });
            rawVariantFieldTysForVariance.push(storedConcrete);
          }
          meta.variantFieldITys.push(fieldITys);
          meta.variantElemITys.push(elemITys);
          meta.variantFieldMutable.push(fieldMuts);
          rawVariantElemConcreteTys.push(elemConcretes);
          meta.variants.push({ name: v.name, isSingleton: false, fields: fieldConcrete });
        }
      }
    }

    const groupIds = new Set<number>(entries.map((e) => e.adtId));
    const refreshGroupVariancesInTy = (t: Ty): Ty => {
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
          return tyArrow(t.params.map(refreshGroupVariancesInTy), refreshGroupVariancesInTy(t.ret));
        case 'meth':
          return tyMeth(
            refreshGroupVariancesInTy(t.selfTy),
            t.params.map(refreshGroupVariancesInTy),
            refreshGroupVariancesInTy(t.ret)
          );
        case 'forall':
          return tyForall(refreshGroupVariancesInTy(t.body));
        case 'forall-key':
          return tyForallKey(t.avoid, refreshGroupVariancesInTy(t.body));
        case 'forall-row':
          return tyForallRow(t.avoid, refreshGroupVariancesInTy(t.body));
        case 'mu':
          return tyMu(refreshGroupVariancesInTy(t.body));
        case 'tuple':
          return tyTuple(t.elems.map(refreshGroupVariancesInTy));
        case 'record':
          return tyRecord(t.fields.map((f) => ({ name: f.name, ty: refreshGroupVariancesInTy(f.ty) })));
        case 'open-rec':
          return tyOpenRec(refreshGroupVariancesInSchema(t.schema));
        case 'table':
          return tyTable(refreshGroupVariancesInSchema(t.schema));
        case 'row':
          return tyRow(refreshGroupVariancesInSchema(t.schema));
        case 'ref':
          return tyRef(refreshGroupVariancesInTy(t.ty));
        case 'raw-array':
          return tyRawArray(refreshGroupVariancesInTy(t.ty));
        case 'union':
          return tyUnion(refreshGroupVariancesInTy(t.left), refreshGroupVariancesInTy(t.right));
        case 'data':
          return tyData(
            t.adtId,
            t.args.map((a, idx) => ({
              variance: groupIds.has(t.adtId) ? adts[t.adtId].variances[idx] : a.variance,
              ty: refreshGroupVariancesInTy(a.ty),
            }))
          );
      }
    };
    const refreshGroupVariancesInSchema = (s: Schema): Schema => ({
      entries: s.entries.map((e) => ({ key: e.key, ty: refreshGroupVariancesInTy(e.ty) })),
      tail: s.tail.tag === 'slush' ? { tag: 'slush', ty: refreshGroupVariancesInTy(s.tail.ty) } : s.tail,
      ordered: s.ordered,
    });
    const refreshGroupVariancesInITy = (t: ITy): ITy => {
      const d = deref(t);
      switch (d.tag) {
        case 'data':
          return ityData(
            d.adtId,
            d.args.map((a, idx) => ({
              variance: groupIds.has(d.adtId) ? adts[d.adtId].variances[idx] : a.variance,
              ty: refreshGroupVariancesInITy(a.ty),
            }))
          );
        case 'arrow':
          return ityArrow(d.params.map(refreshGroupVariancesInITy), refreshGroupVariancesInITy(d.ret), d.isPolyMeth);
        case 'meth':
          return ityMeth(
            refreshGroupVariancesInITy(d.selfTy),
            d.params.map(refreshGroupVariancesInITy),
            refreshGroupVariancesInITy(d.ret),
            d.isPolyMeth
          );
        case 'forall_skolem':
          return {
            tag: 'forall_skolem',
            paramId: d.paramId,
            ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
            body: refreshGroupVariancesInITy(d.body),
          };
        case 'forall_db':
          return { tag: 'forall_db', body: refreshGroupVariancesInITy(d.body) };
        case 'forall_key_skolem':
          return {
            tag: 'forall_key_skolem',
            paramId: d.paramId,
            ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
            avoid: d.avoid,
            body: refreshGroupVariancesInITy(d.body),
          };
        case 'forall_key_db':
          return { tag: 'forall_key_db', avoid: d.avoid, body: refreshGroupVariancesInITy(d.body) };
        case 'forall_row_skolem':
          return {
            tag: 'forall_row_skolem',
            paramId: d.paramId,
            ...(d.surfaceIdx !== undefined ? { surfaceIdx: d.surfaceIdx } : {}),
            avoid: d.avoid,
            body: refreshGroupVariancesInITy(d.body),
          };
        case 'forall_row_db':
          return { tag: 'forall_row_db', avoid: d.avoid, body: refreshGroupVariancesInITy(d.body) };
        case 'mu_db':
          return { tag: 'mu_db', body: refreshGroupVariancesInITy(d.body) };
        case 'tuple':
          return ityTuple(d.elems.map(refreshGroupVariancesInITy));
        case 'record':
          return ityRecord(d.fields.map((f) => ({ name: f.name, ty: refreshGroupVariancesInITy(f.ty) })));
        case 'open_rec':
          return ityOpenRec(refreshGroupVariancesInISchema(d.schema));
        case 'table':
          return ityTable(refreshGroupVariancesInISchema(d.schema));
        case 'row':
          return ityRow(refreshGroupVariancesInISchema(d.schema));
        case 'ref':
          return ityRef(refreshGroupVariancesInITy(d.ty));
        case 'raw_array':
          return ityRawArray(refreshGroupVariancesInITy(d.ty));
        case 'union':
          return ityUnion(refreshGroupVariancesInITy(d.left), refreshGroupVariancesInITy(d.right));
        default:
          return d;
      }
    };
    const refreshGroupVariancesInISchema = (s0: ISchema): ISchema => {
      const s = normalizeISchema(s0);
      return {
        entries: s.entries.map((e) => ({ key: e.key, ty: refreshGroupVariancesInITy(e.ty) })),
        tail: s.tail.tag === 'slush' ? { tag: 'slush', ty: refreshGroupVariancesInITy(s.tail.ty) } : s.tail,
        ordered: s.ordered,
      };
    };

    for (let pass = 0; pass < entries.length + 1; pass++) {
      for (const ent of entries) {
        const knownAdtDecls: AdtDecl[] = adts.map((am) => ({
          name: am.name,
          variances: am.variances,
          variants: am.variants,
        }));
        const refreshedFields = ent.rawVariantFieldTysForVariance.map(refreshGroupVariancesInTy);
        ent.meta.variances = computeAdtVariances(ent.adtId, ent.k, refreshedFields, knownAdtDecls);
      }
    }

    const methodPhases: ((extraValues?: ReadonlyMap<string, GlobalValRef>) => void)[] = [];
    const allGroupMethodBodyTys: ITy[] = [];

    for (const ent of entries) {
      const { stmt, adtId, adtScope, adtParamIds, k, meta, rawVariantElemConcreteTys } = ent;
      const computedVars = meta.variances;
      meta.variants = meta.variants.map((vd) => ({
        name: vd.name,
        isSingleton: vd.isSingleton,
        fields: vd.fields.map((f) => ({ name: f.name, ty: refreshGroupVariancesInTy(f.ty) })),
      }));
      meta.variantFieldITys = meta.variantFieldITys.map((vfs) =>
        vfs.map((f) => ({ name: f.name, ty: refreshGroupVariancesInITy(f.ty) }))
      );
      meta.variantElemITys = meta.variantElemITys.map((vfs) =>
        vfs.map((f) => ({ name: f.name, ty: refreshGroupVariancesInITy(f.ty) }))
      );
      const updatedVariantElemConcreteTys: Ty[][] = rawVariantElemConcreteTys.map((ec) =>
        ec.map((t) => refreshGroupVariancesInTy(t))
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
          const vfElemITys = meta.variantElemITys[vIdx];
          const vfMuts = meta.variantFieldMutable[vIdx];
          const instParamTys = updatedVariantElemConcreteTys[vIdx].map((t) => substTyList(ctorTyArgsInForall, t));
          const ctorArgs: Expr[] = instParamTys.map((pTy, i) =>
            vfMuts[i]
              ? {
                  tag: 'alloc-ref',
                  ty: pTy,
                  init: { tag: 'bvar', idx: i, loc: vAst.l },
                  loc: vAst.l,
                }
              : { tag: 'bvar', idx: i, loc: vAst.l }
          );
          let inner: Expr = {
            tag: 'lam',
            params: instParamTys,
            body: {
              tag: 'adt-ctor',
              adtId,
              varIdx: vIdx,
              tyArgs: ctorTyArgsInForall,
              allocId: undefined,
              args: ctorArgs,
              loc: vAst.l,
            },
            loc: vAst.l,
          };
          for (let i = 0; i < k; i++) {
            inner = { tag: 'ty-lam', body: inner, loc: vAst.l };
          }
          ctorExpr = inner;
          ctorTy = wrapForall(k, tyArrow(instParamTys, ctorDataTyInForall));
          ctorBodyITy = ityArrow(vfElemITys.map((f) => f.ty), selfAdtITy);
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
            throw new StaticTypeError('Only method members are supported in with: blocks in Phase 3', m.l);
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
          throw new StaticTypeError('Only method members are supported in sharing: blocks in Phase 3', m.l);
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

      const adtTyBinders: IPolyBinder[] = adtParamIds.map((id) => ({ kind: 'ty' as const, id }));

      const methodBuildSpecs: {
        mName: string;
        defIdx: number;
        methodBinders: IPolyBinder[];
        canonicalScope: ScopeEnv;
        paramTys: ITy[];
        retTy: ITy;
        repMethod: A.SMethodField;
      }[] = [];

      for (const mName of allMethodNames) {
        const rep =
          sharedByName.get(mName) ??
          withByVariantAndName.find((mp) => mp.has(mName))!.get(mName)!;
        const nonSelfBinds = rep.args.slice(1);
        const mKinds = inferTypeParamKinds(rep.params, [rep.ann], nonSelfBinds, rep.body);
        const { nextScope: mScope, binders: mBinders } = withPolyTypeParams(rep.params, adtScope, mKinds);
        const paramOnlyTys = nonSelfBinds.map((b) => resolvePatternType(b, mScope, level + 1, []));
        const retTy = A.isABlank(rep.ann)
          ? freshUVar(level + 1)
          : resolveAnn(rep.ann, mScope, level + 1, [], false, true);
        const fullParamTys = [selfAdtITy, ...paramOnlyTys];
        const allBinders: IPolyBinder[] = [...adtTyBinders, ...mBinders];
        const arrowITy = ityArrow(fullParamTys, retTy);
        const defIdx = pendingDefs.length;
        pendingDefs.push({
          slotKind: 'def',
          name: `${stmt.name}.${mName}`,
          binders: allBinders,
          kind: { tag: 'fun', paramTys: fullParamTys, retTy },
          scheme: { binders: allBinders, bodyTy: arrowITy },
          loc: rep.l,
        });
        meta.methods.set(mName, {
          name: mName,
          defIdx,
          adtParamIds,
          methodBinders: mBinders,
          paramTys: fullParamTys,
          retTy,
        });
        methodBuildSpecs.push({
          mName,
          defIdx,
          methodBinders: mBinders,
          canonicalScope: mScope,
          paramTys: fullParamTys,
          retTy,
          repMethod: rep,
        });
      }

      methodPhases.push((extraValues) => {
        for (const spec of methodBuildSpecs) {
          const { mName, defIdx, methodBinders, paramTys, retTy, repMethod } = spec;
          const hasAnyVariantOverride = withByVariantAndName.some((mp) => mp.has(mName));
          const sharedImpl = sharedByName.get(mName);

          const inferOneMethodBody = (
            impl: A.SMethodField,
            extraInnerFieldCount: number
          ): IExpr => {
            if (impl.params.length !== methodBinders.length) {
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
                kind: methodBinders[i].kind,
                id: methodBinders[i].id,
                name: impl.params[i].toname(),
              });
            }
            const implScope: ScopeEnv = {
              values: (extraValues as Map<string, GlobalValRef> | undefined) ?? scope.values,
              types: scope.types,
              typeParams: implTypeMap,
              modules: scope.modules,
            };

            const dummyVariantEntries: LocalEntry[] = Array.from(
              { length: extraInnerFieldCount },
              () => ({ name: null, scheme: { binders: [], bodyTy: ityTop }, shadowedInFrame: false })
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
                  scheme: { binders: [], bodyTy: expectedPTy },
                  shadowedInFrame: false,
                });
              } else {
                lamEntries.push({
                  name: null,
                  scheme: { binders: [], bodyTy: expectedPTy },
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
                const msg = `method '${mName}' not found`;
                elseBr = {
                  tag: 'iraise',
                  expr: {
                    tag: 'iascribe',
                    expr: {
                      tag: 'ilit',
                      lit: { tag: 'str', val: msg },
                      ty: tySingStr(colKeyLit(msg)),
                      loc: repMethod.l,
                    },
                    targetTy: ityStr,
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

          const finalizedMethodBinders = finalizeBindersAvoids(methodBinders);
          const finalizedAllBinders: IPolyBinder[] = [...adtTyBinders, ...finalizedMethodBinders];
          const def = pendingDefs[defIdx] as PendingDef;
          def.binders = finalizedAllBinders;
          def.scheme = { binders: finalizedAllBinders, bodyTy: def.scheme.bodyTy };
          meta.methods.set(mName, {
            name: mName,
            defIdx,
            adtParamIds,
            methodBinders: finalizedMethodBinders,
            paramTys,
            retTy,
          });
          if (def.kind.tag === 'fun') {
            def.kind.body = finalBodyIr;
          }
          allGroupMethodBodyTys.push(def.scheme.bodyTy);
        }
      });
    }

    const runMethodsAndHooks = (
      extraValues?: ReadonlyMap<string, GlobalValRef>,
      skipDirectionalDefault: boolean = false
    ): readonly ITy[] => {
      funOrMethodNesting++;
      try {
        for (const runMethods of methodPhases) {
          runMethods(extraValues);
        }
        flushDeferredPolyDots(false);
        if (!skipDirectionalDefault && allGroupMethodBodyTys.length > 0) {
          defaultDirectionalAndGeneralize(allGroupMethodBodyTys, level, [], false);
        }
      } finally {
        funOrMethodNesting--;
      }

      for (const ent of entries) {
        if (ent.blankFieldUVars.length === 0) continue;
        pendingBlankAdtFinalizers.push(() => {
          for (const uv of ent.blankFieldUVars) {
            if (deref(uv).tag === 'uvar') {
              unify(uv, ityTop, ent.stmt.l);
            }
          }
          const { stmt, adtId, meta } = ent;
          const ctorDataTy = tyData(adtId, []);
          for (let vIdx = 0; vIdx < stmt.variants.length; vIdx++) {
            const vd = meta.variants[vIdx];
            if (vd.isSingleton) continue;
            const vAst = stmt.variants[vIdx];
            const vfElemITys = meta.variantElemITys[vIdx];
            const vfMuts = meta.variantFieldMutable[vIdx];
            for (const f of vfElemITys) {
              const badCapture = ityMentionsDisallowedSkolem(f.ty, new Set());
              if (badCapture !== undefined) {
                throw new StaticTypeError(
                  `Local data declaration '${stmt.name}' cannot capture outer type parameter '${badCapture}'`,
                  vAst.l
                );
              }
            }
            const instParamTys = vfElemITys.map((f) => zonkTy(f.ty, EMPTY_ZONK_STACKS));
            for (const pTy of instParamTys) {
              if (!noSurfaceMeth(pTy)) {
                throw new StaticTypeError('Bare method types cannot appear directly in ADT variant fields', vAst.l);
              }
            }
            meta.variants[vIdx] = {
              ...vd,
              fields: instParamTys.map((pTy, i) => ({
                name: vfElemITys[i].name,
                ty: vfMuts[i] ? tyRef(pTy) : pTy,
              })),
            };
            const ctorArgs: Expr[] = instParamTys.map((pTy, i) =>
              vfMuts[i]
                ? {
                    tag: 'alloc-ref',
                    ty: pTy,
                    init: { tag: 'bvar', idx: i, loc: vAst.l },
                    loc: vAst.l,
                  }
                : { tag: 'bvar', idx: i, loc: vAst.l }
            );
            const cIdx = meta.variantCtorDefIdxs[vIdx];
            const cSlot = pendingDefs[cIdx] as PendingDef;
            const newCtorTy = tyArrow(instParamTys, ctorDataTy);
            cSlot.closedTy = newCtorTy;
            cSlot.kind = {
              tag: 'exact-ir',
              ty: newCtorTy,
              body: {
                tag: 'lam',
                params: instParamTys,
                body: {
                  tag: 'adt-ctor',
                  adtId,
                  varIdx: vIdx,
                  tyArgs: [],
                  allocId: undefined,
                  args: ctorArgs,
                  loc: vAst.l,
                },
                loc: vAst.l,
              },
            };
          }
        });
      }

      for (const ent of entries) {
        const { meta, stmt } = ent;
        if (
          meta.name === 'EqualityResult' &&
          meta.variants.length === 3 &&
          meta.variants[0].name === 'Equal' &&
          meta.variants[1].name === 'NotEqual' &&
          meta.variants[2].name === 'Unknown'
        ) {
          const eqHookSlot: GlobalSlot = {
            slotKind: 'eq-ctors-hook',
            name: '__eq_ctors_hook',
            ctorIdxs: [
              meta.variantCtorDefIdxs[0],
              meta.variantCtorDefIdxs[1],
              meta.variantCtorDefIdxs[2],
            ],
            binders: [],
            scheme: { binders: [], bodyTy: ityRef(ityTop) },
            closedTy: tyRef(tyTop),
            loc: stmt.l,
          };
          if (funOrMethodNesting > 0) deferredAdtHookSlots.push(eqHookSlot);
          else pendingDefs.push(eqHookSlot);
        }
        if (opts?.noPrelude !== true) {
          for (const hkName of ['_output', '_equals'] as const) {
            const mInfo = meta.methods.get(hkName);
            if (mInfo !== undefined) {
              const adtHookSlot: GlobalSlot = {
                slotKind: 'adt-hook',
                name: `__adt_hook_${meta.adtId}_${hkName}`,
                adtId: meta.adtId,
                hookName: hkName,
                methodDefIdx: mInfo.defIdx,
                binders: [],
                scheme: { binders: [], bodyTy: ityRef(ityTop) },
                closedTy: tyRef(tyTop),
                loc: stmt.l,
              };
              if (funOrMethodNesting > 0) deferredAdtHookSlots.push(adtHookSlot);
              else pendingDefs.push(adtHookSlot);
            }
          }
        }
      }
      flushDeferredAdtHooks();
      return allGroupMethodBodyTys;
    };

    if (deferredMethodSink !== undefined) {
      deferredMethodSink.push(runMethodsAndHooks);
    } else {
      runMethodsAndHooks();
    }
  }

  function originUriForDefIdx(defIdx: number): string {
    for (let i = 0; i < session.modules.length; i++) {
      const cm = session.modules[i];
      const start = cm.unit.baseDefs;
      const end = start + cm.slotSigs.length;
      if (defIdx >= start && defIdx < end) {
        return cm.unit.name === 'builtin://prelude' ? 'builtin://global' : cm.unit.name;
      }
    }
    return 'local';
  }

  function originForValRef(vRef: GlobalValRef, importedAt?: Loc): ValueOriginInfo {
    const defUri = originUriForDefIdx(vRef.defIdx);
    return {
      defKey: `slot:${vRef.defIdx}`,
      defUri,
      importedAt,
    };
  }

  function seedContextOrigins(
    scope: ScopeEnv,
    effCtx: string | undefined,
    essentials2020Mode: boolean
  ): { valOrigins: Map<string, ValueOriginInfo>; modOrigins: Map<string, ValueOriginInfo> } {
    const valOrigins = new Map<string, ValueOriginInfo>();
    const modOrigins = new Map<string, ValueOriginInfo>();
    if (effCtx === 'empty-context') {
      return { valOrigins, modOrigins };
    }
    if (effCtx === 'global') {
      for (const [nm] of CS.standardGlobals.values) {
        if (lookupBuiltin(nm, effCtx) !== undefined) {
          valOrigins.set(nm, { defKey: `builtin:${nm}`, defUri: 'builtin://global' });
        }
      }
      return { valOrigins, modOrigins };
    }
    if (effCtx === undefined || effCtx === 'static-pyret' || essentials2020Mode) {
      for (const nm of DEFAULT_PRELUDE_SHADOW_NAMES) {
        if (essentials2020Mode && (nm === 'PI' || nm === 'E')) continue;
        const vRef = scope.values.get(nm);
        if (vRef !== undefined) {
          valOrigins.set(nm, originForValRef(vRef));
        } else if (lookupBuiltin(nm, effCtx) !== undefined) {
          valOrigins.set(nm, { defKey: `builtin:${nm}`, defUri: 'builtin://global' });
        }
      }
      return { valOrigins, modOrigins };
    }
    for (const [nm, vRef] of scope.values) {
      if (nm.startsWith('_') || nm.startsWith('$') || nm.startsWith('prim-')) continue;
      valOrigins.set(nm, originForValRef(vRef));
    }
    for (const [nm] of CS.standardGlobals.values) {
      if (!valOrigins.has(nm) && lookupBuiltin(nm, effCtx) !== undefined) {
        valOrigins.set(nm, { defKey: `builtin:${nm}`, defUri: 'builtin://global' });
      }
    }
    return { valOrigins, modOrigins };
  }

  function bindImportedValue(
    nm: string,
    vRef: GlobalValRef,
    impLoc: Loc,
    targetValues: Map<string, GlobalValRef>,
    valOrigins: Map<string, ValueOriginInfo> | undefined,
    enforceShadow: boolean
  ): void {
    const nextOrig = originForValRef(vRef, impLoc);
    if (valOrigins) {
      const prev = valOrigins.get(nm);
      if (prev !== undefined && enforceShadow && prev.defUri !== nextOrig.defUri) {
        throwShadowDiagnostic(nm, prev, impLoc);
      }
      valOrigins.set(nm, nextOrig);
    }
    targetValues.set(nm, vRef);
  }

  function bindImportedModule(
    nm: string,
    mod: ModuleExports,
    modIdentity: string,
    impLoc: Loc,
    targetModules: Map<string, ModuleExports>,
    modOrigins: Map<string, ValueOriginInfo> | undefined,
    enforceShadow: boolean,
    isDirectAlias: boolean
  ): void {
    if (nm === '_') return;
    if (modOrigins) {
      const prev = modOrigins.get(nm);
      if (prev !== undefined && enforceShadow && (isDirectAlias || prev.defKey !== modIdentity)) {
        throwShadowDiagnostic(nm, prev, impLoc);
      }
      modOrigins.set(nm, {
        defKey: modIdentity,
        defUri: modIdentity,
        defLoc: isDirectAlias ? impLoc : undefined,
        importedAt: isDirectAlias ? undefined : impLoc,
      });
    }
    targetModules.set(nm, mod);
  }

  function mergeModuleIntoScope(
    mod: ModuleExports,
    scope: ScopeEnv,
    localExports?: ModuleExports,
    impLoc?: Loc,
    valOrigins?: Map<string, ValueOriginInfo>,
    modOrigins?: Map<string, ValueOriginInfo>,
    enforceShadow: boolean = false
  ): void {
    for (const [k, v] of mod.values) {
      if (impLoc && valOrigins) {
        bindImportedValue(k, v, impLoc, scope.values, valOrigins, enforceShadow);
      } else {
        scope.values.set(k, v);
      }
      if (localExports) localExports.values.set(k, v);
    }
    for (const [k, t] of mod.types) {
      scope.types.set(k, t);
      if (localExports) localExports.types.set(k, t);
    }
    for (const [k, sub] of mod.modules) {
      if (impLoc && modOrigins) {
        bindImportedModule(k, sub, `submod:${k}`, impLoc, scope.modules, modOrigins, enforceShadow, false);
      } else {
        scope.modules.set(k, sub);
      }
      if (localExports) localExports.modules.set(k, sub);
    }
    if (localExports) {
      for (const [k, a] of mod.adts) {
        localExports.adts.set(k, a);
      }
    }
  }

  function resolverOptsForCurrentModule(): ModuleResolverOptions {
    return {
      baseDir: currentModuleBaseDir ?? opts?.baseDir,
      projectDir: opts?.projectDir,
      compiledDir: opts?.compiledDir,
      compiledReadOnlyDirs: opts?.compiledReadOnlyDirs,
      urlFileMode: opts?.urlFileMode ?? 'local-if-present',
      modules: opts?.modules,
      resources: opts?.resources ?? opts?.csvResources,
      onResolvedLocalPath: opts?.onResolvedLocalPath,
      onResolvedRemoteUrl: opts?.onResolvedRemoteUrl,
    };
  }

  function resolveAndCompileModule(
    impType: A.ImportType,
    loc: Loc
  ): { readonly mod: ModuleExports | 'global'; readonly modKey: string } {
    recordDepStep({ step: 'import', spec: serializeImportType(impType) });
    const topCollector =
      activeStepCollectors.length > 0 ? activeStepCollectors[activeStepCollectors.length - 1] : undefined;
    if (topCollector) topCollector.pausedDepth++;
    try {
      if (A.isSSpecialImport(impType) && impType.kind === 'repl') {
        if (impType.args.length !== 1) {
          throw new StaticCompileError('module-load-error', 'repl(...) import expects 1 argument', loc);
        }
        const replKey = impType.args[0];
        const replMod = opts?.replTurn?.replModules?.get(replKey) as ModuleExports | undefined;
        if (!replMod) {
          throw new StaticCompileError('module-load-error', `Unknown REPL module '${replKey}'`, loc);
        }
        return { mod: replMod, modKey: `repl:${replKey}` };
      }
      const resolved = resolveModuleImport(impType, currentModuleBaseDir, resolverOptsForCurrentModule(), loc);
      if (resolved.kind === 'global') {
        return { mod: 'global', modKey: 'builtin://global' };
      }
      if (resolved.kind === 'trove') {
        return { mod: compileTroveModule(resolved.modName, loc), modKey: `builtin://${resolved.modName}` };
      }
      if (resolved.kind === 'resource-csv') {
        throw new StaticCompileError('module-load-error', 'CSV resource cannot be used in this module position', loc);
      }
      if (resolved.kind === 'js-file') {
        return {
          mod: compileJsFileModule(
            resolved.canonicalKey,
            resolved.uri,
            resolved.baseDir,
            resolved.source,
            resolved.builtinJsName,
            loc
          ),
          modKey: resolved.canonicalKey,
        };
      }
      return {
        mod: compileUserModule(resolved.canonicalKey, resolved.uri, resolved.baseDir, resolved.source, loc),
        modKey: resolved.canonicalKey,
      };
    } finally {
      if (topCollector) topCollector.pausedDepth--;
    }
  }

  function lookupNestedModulePath(scope: ScopeEnv, pathNames: readonly A.Name[], loc: Loc): ModuleExports {
    if (pathNames.length === 0) {
      throw new StaticTypeError('Empty module path', loc);
    }
    const first = scope.modules.get(pathNames[0].toname());
    if (!first) {
      throw new StaticTypeError(`Unknown module '${pathNames[0].toname()}'`, loc);
    }
    let cur: ModuleExports = first;
    for (let i = 1; i < pathNames.length; i++) {
      const stepName = pathNames[i].toname();
      const next = cur.modules.get(stepName);
      if (!next) {
        throw new StaticTypeError(`Module '${pathNames[i - 1].toname()}' does not provide module '${stepName}'`, loc);
      }
      cur = next;
    }
    return cur;
  }

  function includeDataIntoTarget(
    srcMod: ModuleExports,
    adtName: string,
    targetTypeName: string,
    hiddenSet: ReadonlySet<string>,
    outValues: Map<string, GlobalValRef>,
    outTypes: Map<string, TypeBinding>,
    outAdts: Map<string, number> | undefined,
    loc: Loc,
    matchedHidden?: Set<string>,
    requireComplete: boolean = false,
    valOrigins?: Map<string, ValueOriginInfo>,
    enforceShadow: boolean = false
  ): void {
    let resolvedAdtId = srcMod.adts.get(adtName);
    if (resolvedAdtId === undefined) {
      const tbFallback = srcMod.types.get(adtName);
      if (tbFallback && tbFallback.kind === 'adt') {
        resolvedAdtId = tbFallback.adtId;
      }
    }
    if (resolvedAdtId === undefined) {
      throw new StaticTypeError(`Module does not provide data '${adtName}'`, loc);
    }
    if (hiddenSet.has(adtName)) {
      matchedHidden?.add(adtName);
    } else {
      if (requireComplete && !srcMod.types.has(adtName) && !srcMod.adts.has(adtName)) {
        throw new StaticTypeError(`Module does not provide type '${adtName}'`, loc);
      }
      outTypes.set(targetTypeName, { kind: 'adt', adtId: resolvedAdtId });
      if (outAdts) outAdts.set(targetTypeName, resolvedAdtId);
    }
    const meta = adts[resolvedAdtId];
    const aliasCheckerNm = A.makeCheckerName(adtName);
    const isAdtNm = A.makeCheckerName(meta.name);
    const checkerRef = srcMod.values.get(aliasCheckerNm) ?? srcMod.values.get(isAdtNm);
    if (hiddenSet.has(aliasCheckerNm) || hiddenSet.has(isAdtNm)) {
      if (checkerRef !== undefined || !requireComplete) {
        if (hiddenSet.has(aliasCheckerNm)) matchedHidden?.add(aliasCheckerNm);
        if (hiddenSet.has(isAdtNm)) matchedHidden?.add(isAdtNm);
      }
    } else if (checkerRef !== undefined) {
      const targetChecker = A.makeCheckerName(targetTypeName);
      if (valOrigins) {
        bindImportedValue(targetChecker, checkerRef, loc, outValues, valOrigins, enforceShadow);
      } else {
        outValues.set(targetChecker, checkerRef);
      }
    }
    for (const vd of meta.variants) {
      const hasCtor = srcMod.values.has(vd.name);
      if (hiddenSet.has(vd.name)) {
        if (hasCtor || !requireComplete) matchedHidden?.add(vd.name);
      } else if (hasCtor) {
        const cRef = srcMod.values.get(vd.name)!;
        if (valOrigins) {
          bindImportedValue(vd.name, cRef, loc, outValues, valOrigins, enforceShadow);
        } else {
          outValues.set(vd.name, cRef);
        }
      } else if (requireComplete) {
        throw new StaticTypeError(`Module does not provide '${vd.name}' required by data '${adtName}'`, loc);
      }
      const vp = A.makeCheckerName(vd.name);
      const hasPred = srcMod.values.has(vp);
      if (hiddenSet.has(vp)) {
        if (hasPred || !requireComplete) matchedHidden?.add(vp);
      } else if (hasPred) {
        const pRef = srcMod.values.get(vp)!;
        if (valOrigins) {
          bindImportedValue(vp, pRef, loc, outValues, valOrigins, enforceShadow);
        } else {
          outValues.set(vp, pRef);
        }
      } else if (requireComplete) {
        throw new StaticTypeError(`Module does not provide '${vp}' required by data '${adtName}'`, loc);
      }
    }
  }

  function buildCsvCellIExpr(
    cell: ParsedCsvCell,
    baseTy: ITy,
    optional: boolean,
    optNoneRef: GlobalValRef | undefined,
    optSomeRef: GlobalValRef | undefined,
    optAdtId: number,
    loc: Loc
  ): IExpr {
    const buildBase = (c: ParsedCsvCell): IExpr => {
      if (c.kind === 'num') {
        const numIr: IExpr = { tag: 'ilit', lit: { tag: 'num', val: c.val }, ty: tyNum, loc };
        return baseTy.tag === 'top' ? { tag: 'iascribe', expr: numIr, targetTy: ityTop, loc } : numIr;
      }
      if (c.kind === 'bool') {
        const boolIr: IExpr = { tag: 'ilit', lit: { tag: 'bool', val: c.val }, ty: tyBool, loc };
        return baseTy.tag === 'top' ? { tag: 'iascribe', expr: boolIr, targetTy: ityTop, loc } : boolIr;
      }
      if (c.kind === 'str') {
        return {
          tag: 'iascribe',
          expr: { tag: 'ilit', lit: { tag: 'str', val: c.val }, ty: tySingStr(colKeyLit(c.val)), loc },
          targetTy: baseTy,
          loc,
        };
      }
      throw new StaticCompileError('csv-type-error', 'Unexpected nested option cell in CSV resource', loc);
    };

    if (!optional) {
      return buildBase(cell);
    }
    const optTy = makeAdtITy(optAdtId, [baseTy]);
    if (cell.kind === 'none') {
      return inferGlobalRefExpr(optNoneRef!, 0, loc, [baseTy]).iexpr;
    }
    if (cell.kind === 'some') {
      const someFnIr = inferGlobalRefExpr(optSomeRef!, 0, loc, [baseTy]).iexpr;
      const innerIr = buildBase(cell.inner);
      return {
        tag: 'iapp',
        fn: someFnIr,
        fnParamTys: [baseTy],
        fnRetTy: optTy,
        args: [innerIr],
        loc,
      };
    }
    const someFnIr = inferGlobalRefExpr(optSomeRef!, 0, loc, [baseTy]).iexpr;
    const innerIr = buildBase(cell);
    return {
      tag: 'iapp',
      fn: someFnIr,
      fnParamTys: [baseTy],
      fnRetTy: optTy,
      args: [innerIr],
      loc,
    };
  }

  function resolveCsvResourceText(
    isUrl: boolean,
    args: readonly string[],
    modUri: string | undefined,
    loc: Loc
  ): { readonly targetUri: string; readonly csvText: string } {
    const resMap = opts?.resources ?? opts?.csvResources;
    const urlMode: UrlFileMode = opts?.urlFileMode ?? 'local-if-present';
    const effBaseDir = currentModuleBaseDir ?? opts?.baseDir;
    if (isUrl) {
      const targetUri = args[0];
      const csvText = fetchCsvSourceSync(targetUri, resMap, loc, urlMode, effBaseDir, opts?.onResolvedLocalPath);
      return { targetUri, csvText };
    }
    const joinedKey = `${args[0].replace(/\/+$/, '')}/${args[1]}`;
    const resolvedPath = resolveCsvFileTarget(args[0], args[1], modUri ?? opts?.uri, effBaseDir);
    if (resMap && Object.prototype.hasOwnProperty.call(resMap, joinedKey)) {
      return { targetUri: joinedKey, csvText: resMap[joinedKey] };
    }
    if (resMap && Object.prototype.hasOwnProperty.call(resMap, args[1])) {
      return { targetUri: args[1], csvText: resMap[args[1]] };
    }
    const csvText = fetchCsvSourceSync(resolvedPath, resMap, loc, urlMode, effBaseDir, opts?.onResolvedLocalPath);
    return { targetUri: resolvedPath, csvText };
  }

  function replaySerializedDepSteps(
    depSteps: readonly SerializedDepStep[],
    modUri: string | undefined,
    loc: Loc
  ): string[] {
    const csvDigests: string[] = [];
    for (const st of depSteps) {
      if (st.step === 'trove') {
        compileTroveModule(st.modName, loc);
      } else if (st.step === 'import') {
        const { mod: m } = resolveAndCompileModule(deserializeImportType(st.spec, loc), loc);
        if (m === 'global') {
          tryWarmTrove('prelude', loc);
        }
      } else if (st.step === 'csv-resource') {
        const { csvText } = resolveCsvResourceText(st.isUrl, st.args, modUri, loc);
        csvDigests.push(sha256Hex(csvText));
      }
    }
    return csvDigests;
  }

  function processResourceCsvImport(
    loc: Loc,
    specImp: A.SSpecialImport,
    aliasName: string,
    scope: ScopeEnv,
    localExports?: ModuleExports
  ): void {
    const isUrl = specImp.kind === 'resource-csv-url';
    const rawOptsJson = isUrl ? specImp.args[1] : specImp.args[2];
    let resOpts: ResourceCsvOptions = {};
    if (rawOptsJson) {
      try {
        resOpts = JSON.parse(rawOptsJson) as ResourceCsvOptions;
      } catch (_e) {
        throw new StaticCompileError('malformed-resource', 'Invalid resource options JSON', loc);
      }
    }
    const { targetUri, csvText } = resolveCsvResourceText(isUrl, specImp.args, undefined, loc);
    const loaded = loadCsvResourceFromText(targetUri, csvText, resOpts, loc);

    const anyOptional = loaded.colSpecs.some((cs) => Boolean(cs.optional));
    let optAdtId = -1;
    let optNoneRef: GlobalValRef | undefined;
    let optSomeRef: GlobalValRef | undefined;
    if (anyOptional) {
      optAdtId = ensureOptionAdtId(loc);
      const optMod = compiledTroveModules.get('option')!;
      optNoneRef = optMod.values.get('none')!;
      optSomeRef = optMod.values.get('some')!;
    }

    const baseITys: ITy[] = loaded.colSpecs.map((cs) => {
      switch (cs.base) {
        case 'Number': return ityNum;
        case 'Boolean': return ityBool;
        case 'Any': return ityTop;
        default: return ityStr;
      }
    });
    const colITys: ITy[] = loaded.colSpecs.map((cs, idx) =>
      cs.optional ? makeAdtITy(optAdtId, [baseITys[idx]]) : baseITys[idx]
    );
    const schemaEntries: ISchemaEntry[] = loaded.headers.map((h, idx) => ({
      key: iklit(h),
      ty: colITys[idx],
    }));

    const rowIrs: IExpr[][] = loaded.typedRows.map((row) =>
      row.map((cell, cIdx) =>
        buildCsvCellIExpr(
          cell,
          baseITys[cIdx],
          Boolean(loaded.colSpecs[cIdx].optional),
          optNoneRef,
          optSomeRef,
          optAdtId,
          loc
        )
      )
    );

    const tblITy = ityTable({ entries: schemaEntries, tail: { tag: 'closed' }, ordered: true });
    const rowITy = ityRow({ entries: schemaEntries, tail: { tag: 'closed' }, ordered: false });
    const tblIr: IExpr = {
      tag: 'itable_lit',
      cols: loaded.headers,
      colTys: colITys,
      rows: rowIrs,
      loc,
    };

    const listAdtId = ensureListAdtId(loc);
    const listsMod = compiledTroveModules.get('lists')!;
    const emptyRef = listsMod.values.get('empty')!;
    const linkRef = listsMod.values.get('link')!;
    const fullOptAdtId = ensureOptionAdtId(loc);
    const optMod = compiledTroveModules.get('option')!;
    const someStrListRef = optMod.values.get('some')!;
    const dsMod = compileTroveModule('data-source', loc);
    const cellAdtId = dsMod.adts.get('CellContent')!;
    const loaderOptAdtId = dsMod.adts.get('DataSourceLoaderOption')!;
    const cEmptyRef = dsMod.values.get('c-empty')!;
    const cStrRef = dsMod.values.get('c-str')!;
    const cNumRef = dsMod.values.get('c-num')!;
    const cBoolRef = dsMod.values.get('c-bool')!;

    const tlId = addValSlot(aliasName, tblITy, tblIr, loc);
    const tblRef: GlobalValRef = { kind: 'val', defIdx: tlId, ty: tblITy };
    scope.values.set(aliasName, tblRef);
    if (localExports) localExports.values.set(aliasName, tblRef);

    const cellAnyTy = makeAdtITy(cellAdtId, [ityTop]);
    const cellRowListTy = makeAdtITy(listAdtId, [cellAnyTy]);
    const contentsTy = makeAdtITy(listAdtId, [cellRowListTy]);
    const strListTy = makeAdtITy(listAdtId, [ityStr]);
    const loaderOptAnyTy = makeAdtITy(loaderOptAdtId, [ityTop, ityTop]);
    const loaderOptListTy = makeAdtITy(listAdtId, [loaderOptAnyTy]);
    const loadedHeadersElem = ityTuple([ityStr, ityArrow([cellAnyTy, ityStr, ityNum], ityTop)]);
    const loadedHeadersListTy = makeAdtITy(listAdtId, [loadedHeadersElem]);
    const optStrListTy = makeAdtITy(fullOptAdtId, [strListTy]);
    const loadedTupleTy = ityTuple([loadedHeadersListTy, contentsTy, optStrListTy]);
    const loadFnTy = ityArrow([strListTy, loaderOptListTy], loadedTupleTy);
    const loaderRecTy = ityRecord([{ name: 'load', ty: loadFnTy }]);

    let rawHeadersListIr = inferGlobalRefExpr(emptyRef, 0, loc, [ityStr]).iexpr;
    const linkStrFn = inferGlobalRefExpr(linkRef, 0, loc, [ityStr]).iexpr;
    for (let i = loaded.headers.length - 1; i >= 0; i--) {
      const hVal = loaded.headers[i];
      const hIr: IExpr = {
        tag: 'iascribe',
        expr: { tag: 'ilit', lit: { tag: 'str', val: hVal }, ty: tySingStr(colKeyLit(hVal)), loc },
        targetTy: ityStr,
        loc,
      };
      rawHeadersListIr = {
        tag: 'iapp',
        fn: linkStrFn,
        fnParamTys: [ityStr, strListTy],
        fnRetTy: strListTy,
        args: [hIr, rawHeadersListIr],
        loc,
      };
    }

    const someStrListFn = inferGlobalRefExpr(someStrListRef, 0, loc, [strListTy]).iexpr;
    const optHeadersIr: IExpr = {
      tag: 'iapp',
      fn: someStrListFn,
      fnParamTys: [strListTy],
      fnRetTy: optStrListTy,
      args: [rawHeadersListIr],
      loc,
    };

    const linkCellFn = inferGlobalRefExpr(linkRef, 0, loc, [cellAnyTy]).iexpr;
    const emptyCellRowIr = inferGlobalRefExpr(emptyRef, 0, loc, [cellAnyTy]).iexpr;
    const linkRowListFn = inferGlobalRefExpr(linkRef, 0, loc, [cellRowListTy]).iexpr;
    let contentsListIr = inferGlobalRefExpr(emptyRef, 0, loc, [cellRowListTy]).iexpr;

    const cEmptyIr = inferGlobalRefExpr(cEmptyRef, 0, loc, [ityTop]).iexpr;
    const cStrFn = inferGlobalRefExpr(cStrRef, 0, loc, [ityTop]).iexpr;
    const cNumFn = inferGlobalRefExpr(cNumRef, 0, loc, [ityTop]).iexpr;
    const cBoolFn = inferGlobalRefExpr(cBoolRef, 0, loc, [ityTop]).iexpr;

    const rowCellLists: IExpr[] = [];
    for (let r = 0; r < loaded.rawDataRows.length; r++) {
      const rawRow = loaded.rawDataRows[r];
      const typedRow = loaded.typedRows[r];
      let rowCellList = emptyCellRowIr;
      for (let c = rawRow.length - 1; c >= 0; c--) {
        const rawStr = rawRow[c] ?? '';
        const tc = typedRow[c];
        let cellIr: IExpr;
        if (rawStr.trim() === '') {
          cellIr = cEmptyIr;
        } else {
          const innerTc = tc.kind === 'some' ? tc.inner : tc;
          if (innerTc.kind === 'num') {
            cellIr = {
              tag: 'iapp',
              fn: cNumFn,
              fnParamTys: [ityNum],
              fnRetTy: cellAnyTy,
              args: [{ tag: 'ilit', lit: { tag: 'num', val: innerTc.val }, ty: tyNum, loc }],
              loc,
            };
          } else if (innerTc.kind === 'bool') {
            cellIr = {
              tag: 'iapp',
              fn: cBoolFn,
              fnParamTys: [ityBool],
              fnRetTy: cellAnyTy,
              args: [{ tag: 'ilit', lit: { tag: 'bool', val: innerTc.val }, ty: tyBool, loc }],
              loc,
            };
          } else {
            cellIr = {
              tag: 'iapp',
              fn: cStrFn,
              fnParamTys: [ityStr],
              fnRetTy: cellAnyTy,
              args: [
                {
                  tag: 'iascribe',
                  expr: { tag: 'ilit', lit: { tag: 'str', val: rawStr }, ty: tySingStr(colKeyLit(rawStr)), loc },
                  targetTy: ityStr,
                  loc,
                },
              ],
              loc,
            };
          }
        }
        rowCellList = {
          tag: 'iapp',
          fn: linkCellFn,
          fnParamTys: [cellAnyTy, cellRowListTy],
          fnRetTy: cellRowListTy,
          args: [cellIr, rowCellList],
          loc,
        };
      }
      rowCellLists.push(rowCellList);
    }
    const litHelperRef = listsMod.values.get('_raw-array-to-list-lit');
    if (rowCellLists.length > 32 && litHelperRef !== undefined) {
      const helperFnIr = inferGlobalRefExpr(litHelperRef, 0, loc, [cellRowListTy]).iexpr;
      const rawArrTy = ityRawArray(cellRowListTy);
      contentsListIr = {
        tag: 'iapp',
        fn: helperFnIr,
        fnParamTys: [rawArrTy],
        fnRetTy: contentsTy,
        args: [{ tag: 'iraw_array_lit', elemTy: cellRowListTy, elems: rowCellLists, loc }],
        loc,
      };
    } else {
      for (let r = rowCellLists.length - 1; r >= 0; r--) {
        contentsListIr = {
          tag: 'iapp',
          fn: linkRowListFn,
          fnParamTys: [cellRowListTy, contentsTy],
          fnRetTy: contentsTy,
          args: [rowCellLists[r], contentsListIr],
          loc,
        };
      }
    }

    const emptyLoadedHeadersIr = inferGlobalRefExpr(emptyRef, 0, loc, [loadedHeadersElem]).iexpr;
    const loaderBodyTuple: IExpr = {
      tag: 'ituple',
      elems: [
        shiftIExprBvars(emptyLoadedHeadersIr, 2, 0),
        shiftIExprBvars(contentsListIr, 2, 0),
        shiftIExprBvars(optHeadersIr, 2, 0),
      ],
      elemTys: [loadedHeadersListTy, contentsTy, optStrListTy],
      loc,
    };
    const loaderIr: IExpr = {
      tag: 'irecord',
      fields: [
        {
          name: 'load',
          expr: {
            tag: 'ilam',
            params: [strListTy, loaderOptListTy],
            body: loaderBodyTuple,
            retTy: loadedTupleTy,
            loc,
          },
        },
      ],
      fieldTys: [{ name: 'load', ty: loadFnTy }],
      loc,
    };
    const srcTlId = addValSlot(`${aliasName}.source`, loaderRecTy, loaderIr, loc);
    const srcRef: GlobalValRef = { kind: 'val', defIdx: srcTlId, ty: loaderRecTy };

    const resMod: ModuleExports = {
      values: new Map<string, GlobalValRef>([
        ['as-table', tblRef],
        ['source', srcRef],
      ]),
      types: new Map<string, TypeBinding>([
        ['TableType', { kind: 'alias', binders: [], body: tblITy }],
        ['RowType', { kind: 'alias', binders: [], body: rowITy }],
      ]),
      adts: new Map(),
      modules: new Map(),
    };
    scope.modules.set(aliasName, resMod);
  }

  function validateHiddenNamesExist(
    hiddenList: readonly A.Name[],
    hasKey: (nm: string) => boolean,
    verb: 'provided' | 'included',
    fallbackLoc: Loc
  ): void {
    for (const h of hiddenList) {
      const hNm = h.toname();
      if (!hasKey(hNm)) {
        const hLoc = (h as any).l ?? fallbackLoc;
        throw new StaticCompileError(
          'provide-error',
          `The name '${hNm}' is listed as hidden but was not ${verb}`,
          hLoc
        );
      }
    }
  }

  function processImportStmt(
    imp: A.Import,
    scope: ScopeEnv,
    localExports?: ModuleExports,
    valOrigins?: Map<string, ValueOriginInfo>,
    modOrigins?: Map<string, ValueOriginInfo>,
    enforceShadow: boolean = false
  ): void {
    if (A.isSInclude(imp)) {
      const { mod } = resolveAndCompileModule(imp.mod, imp.l);
      if (mod === 'global') return;
      mergeModuleIntoScope(mod, scope, localExports, imp.l, valOrigins, modOrigins, enforceShadow);
      return;
    }
    if (A.isSImport(imp)) {
      if (
        A.isSSpecialImport(imp.file) &&
        (imp.file.kind === 'resource-csv-url' || imp.file.kind === 'resource-csv-file')
      ) {
        processResourceCsvImport(imp.l, imp.file, imp.name.toname(), scope, localExports);
        const resMod = scope.modules.get(imp.name.toname());
        if (resMod && !A.isSUnderscore(imp.name)) {
          bindImportedModule(
            imp.name.toname(),
            resMod,
            `resource:${imp.file.args.join('|')}`,
            imp.l,
            scope.modules,
            modOrigins,
            enforceShadow,
            true
          );
        }
        return;
      }
      const { mod, modKey } = resolveAndCompileModule(imp.file, imp.l);
      if (mod === 'global') {
        const globVals = new Map<string, GlobalValRef>();
        const globTypes = new Map<string, TypeBinding>();
        const globAdts = new Map<string, number>();
        const globMods = new Map<string, ModuleExports>();
        const prel = compiledTroveModules.get('prelude') ?? compileTroveModule('prelude', imp.l);
        for (const [k, v] of prel.values) globVals.set(k, v);
        for (const [k, t] of prel.types) globTypes.set(k, t);
        for (const [k, a] of prel.adts) globAdts.set(k, a);
        for (const [k, m] of prel.modules) globMods.set(k, m);
        const globMod: ModuleExports = {
          values: globVals,
          types: globTypes,
          adts: globAdts,
          modules: globMods,
        };
        if (!A.isSUnderscore(imp.name)) {
          bindImportedModule(imp.name.toname(), globMod, modKey, imp.l, scope.modules, modOrigins, enforceShadow, true);
        }
        return;
      }
      if (!A.isSUnderscore(imp.name)) {
        bindImportedModule(imp.name.toname(), mod, modKey, imp.l, scope.modules, modOrigins, enforceShadow, true);
      }
      return;
    }
    if (A.isSImportTypes(imp)) {
      const { mod, modKey } = resolveAndCompileModule(imp.file, imp.l);
      if (mod === 'global') return;
      if (!A.isSUnderscore(imp.name)) {
        bindImportedModule(imp.name.toname(), mod, modKey, imp.l, scope.modules, modOrigins, enforceShadow, true);
      }
      if (!A.isSUnderscore(imp.types) && imp.types.toname() !== imp.name.toname()) {
        bindImportedModule(imp.types.toname(), mod, modKey, imp.l, scope.modules, modOrigins, enforceShadow, true);
      } else if (!A.isSUnderscore(imp.types)) {
        scope.modules.set(imp.types.toname(), mod);
      }
      return;
    }
    if (A.isSImportFields(imp)) {
      const { mod } = resolveAndCompileModule(imp.file, imp.l);
      if (mod === 'global') return;
      for (const f of imp.fields) {
        const fnm = f.toname();
        const fLoc = (f as any).l ?? imp.l;
        const v = mod.values.get(fnm);
        if (!v) {
          throw new StaticTypeError(`Module does not provide '${fnm}'`, fLoc);
        }
        bindImportedValue(fnm, v, fLoc, scope.values, valOrigins, enforceShadow);
      }
      return;
    }
    if (A.isSIncludeFrom(imp)) {
      const mod = lookupNestedModulePath(scope, imp.mod, imp.l);
      for (const sp of imp.specs) {
        if (A.isSIncludeName(sp)) {
          if (A.isSStar(sp.nameSpec)) {
            validateHiddenNamesExist(sp.nameSpec.hidden, (nm) => mod.values.has(nm), 'included', sp.l);
            const hiddenSet = new Set(sp.nameSpec.hidden.map((h) => h.toname()));
            for (const [k, v] of mod.values) {
              if (!hiddenSet.has(k)) {
                bindImportedValue(k, v, sp.l, scope.values, valOrigins, enforceShadow);
              }
            }
          } else if (A.isSModuleRef(sp.nameSpec)) {
            const targetMod = sp.nameSpec.path.length > 1
              ? lookupNestedModulePath({ ...scope, modules: mod.modules }, sp.nameSpec.path.slice(0, -1), sp.l)
              : mod;
            const orig = sp.nameSpec.path[sp.nameSpec.path.length - 1].toname();
            const target = sp.nameSpec.asName ? sp.nameSpec.asName.toname() : orig;
            const v = targetMod.values.get(orig);
            if (!v) throw new StaticTypeError(`Module does not provide '${orig}'`, sp.l);
            bindImportedValue(target, v, sp.l, scope.values, valOrigins, enforceShadow);
          }
        } else if (A.isSIncludeType(sp)) {
          if (A.isSStar(sp.nameSpec)) {
            validateHiddenNamesExist(sp.nameSpec.hidden, (nm) => mod.types.has(nm), 'included', sp.l);
            const hiddenSet = new Set(sp.nameSpec.hidden.map((h) => h.toname()));
            for (const [k, t] of mod.types) {
              if (!hiddenSet.has(k)) scope.types.set(k, t);
            }
          } else if (A.isSModuleRef(sp.nameSpec)) {
            const targetMod = sp.nameSpec.path.length > 1
              ? lookupNestedModulePath({ ...scope, modules: mod.modules }, sp.nameSpec.path.slice(0, -1), sp.l)
              : mod;
            const orig = sp.nameSpec.path[sp.nameSpec.path.length - 1].toname();
            const target = sp.nameSpec.asName ? sp.nameSpec.asName.toname() : orig;
            const t = targetMod.types.get(orig);
            if (!t) throw new StaticTypeError(`Module does not provide type '${orig}'`, sp.l);
            scope.types.set(target, t);
          }
        } else if (A.isSIncludeData(sp)) {
          const allHiddenNodes = A.isSStar(sp.nameSpec) ? [...sp.hidden, ...sp.nameSpec.hidden] : sp.hidden;
          const hiddenSet = new Set(allHiddenNodes.map((h) => h.toname()));
          const matchedHidden = new Set<string>();
          if (A.isSStar(sp.nameSpec)) {
            for (const [dName] of mod.adts) {
              includeDataIntoTarget(
                mod,
                dName,
                dName,
                hiddenSet,
                scope.values,
                scope.types,
                undefined,
                sp.l,
                matchedHidden,
                true,
                valOrigins,
                enforceShadow
              );
            }
          } else if (A.isSModuleRef(sp.nameSpec)) {
            const targetMod = sp.nameSpec.path.length > 1
              ? lookupNestedModulePath({ ...scope, modules: mod.modules }, sp.nameSpec.path.slice(0, -1), sp.l)
              : mod;
            const orig = sp.nameSpec.path[sp.nameSpec.path.length - 1].toname();
            const target = sp.nameSpec.asName ? sp.nameSpec.asName.toname() : orig;
            includeDataIntoTarget(
              targetMod,
              orig,
              target,
              hiddenSet,
              scope.values,
              scope.types,
              undefined,
              sp.l,
              matchedHidden,
              true,
              valOrigins,
              enforceShadow
            );
          }
          validateHiddenNamesExist(allHiddenNodes, (nm) => matchedHidden.has(nm), 'included', sp.l);
        } else if (A.isSIncludeModule(sp)) {
          if (A.isSStar(sp.nameSpec)) {
            validateHiddenNamesExist(sp.nameSpec.hidden, (nm) => mod.modules.has(nm), 'included', sp.l);
            const hiddenSet = new Set(sp.nameSpec.hidden.map((h) => h.toname()));
            for (const [k, m] of mod.modules) {
              if (!hiddenSet.has(k)) {
                bindImportedModule(k, m, `submod:${k}`, sp.l, scope.modules, modOrigins, enforceShadow, false);
              }
            }
          } else if (A.isSModuleRef(sp.nameSpec)) {
            const sub = lookupNestedModulePath({ ...scope, modules: mod.modules }, sp.nameSpec.path, sp.l);
            const target = sp.nameSpec.asName
              ? sp.nameSpec.asName.toname()
              : sp.nameSpec.path[sp.nameSpec.path.length - 1].toname();
            bindImportedModule(target, sub, `submod:${target}`, sp.l, scope.modules, modOrigins, enforceShadow, false);
          }
        } else {
          throw new StaticTypeError('Unsupported include-from specification', (sp as any).l);
        }
      }
      return;
    }
  }

  function sanitizeExportedValRef(vRef: GlobalValRef, exportName: string, loc: Loc): GlobalValRef {
    if (vRef.kind === 'topref') {
      if (hasActiveUVar(vRef.elemTy)) {
        throw new StaticTypeError(
          `Cannot export binding '${exportName}' with unresolved type across module boundary; add an explicit type annotation`,
          loc
        );
      }
      return { kind: 'topref', defIdx: vRef.defIdx, elemTy: vRef.elemTy, mutable: vRef.mutable };
    }
    if (vRef.kind === 'val') {
      const checkTy = vRef.scheme ? vRef.scheme.bodyTy : vRef.ty;
      if (hasActiveUVar(checkTy)) {
        throw new StaticTypeError(
          `Cannot export binding '${exportName}' with unresolved type across module boundary; add an explicit type annotation`,
          loc
        );
      }
      return vRef;
    }
    if (hasActiveUVar(vRef.scheme.bodyTy)) {
      throw new StaticTypeError(
        `Cannot export binding '${exportName}' with unresolved type across module boundary; add an explicit type annotation`,
        loc
      );
    }
    return vRef;
  }

  function computeUserModuleExports(
    modProg: A.Program,
    rootModScope: ScopeEnv,
    localDefs: ModuleExports
  ): ModuleExports {
    const out: ModuleExports = {
      values: new Map(),
      types: new Map(),
      adts: new Map(),
      modules: new Map(),
    };
    const fullScope: ScopeEnv = {
      values: new Map(rootModScope.values),
      types: new Map(rootModScope.types),
      typeParams: new Map(),
      modules: new Map(rootModScope.modules),
    };
    for (const [k, v] of localDefs.values) fullScope.values.set(k, v);
    for (const [k, t] of localDefs.types) fullScope.types.set(k, t);

    const exportValue = (inName: string, outName: string, loc: Loc): void => {
      const v = localDefs.values.get(inName) ?? fullScope.values.get(inName);
      if (!v) {
        const bEntry = lookupBuiltin(inName, contextName);
        if (bEntry !== undefined) {
          const elab = elaborateBuiltinValue(bEntry, loc);
          const expTy = tyToITy(elab.ty);
          const tlId = addValSlot(outName, expTy, { tag: 'iconst', expr: elab.expr, ty: elab.ty }, loc);
          out.values.set(outName, { kind: 'val', defIdx: tlId, ty: expTy });
          return;
        }
        throw new StaticTypeError(`Cannot provide unbound value '${inName}'`, loc);
      }
      out.values.set(outName, sanitizeExportedValRef(v, outName, loc));
    };

    if (A.isSProvideAll(modProg._provide)) {
      for (const [k, v] of localDefs.values) {
        out.values.set(k, sanitizeExportedValRef(v, k, modProg._provide.l));
      }
      for (const [k, t] of localDefs.types) out.types.set(k, t);
      for (const [k, a] of localDefs.adts) out.adts.set(k, a);
    } else if (A.isSProvide(modProg._provide)) {
      let inner = unwrapParens(modProg._provide.block);
      if (A.isSBlock(inner) && inner.stmts.length === 1) {
        inner = unwrapParens(inner.stmts[0]);
      }
      if (A.isSObj(inner)) {
        for (const f of inner.fields) {
          if (A.isSDataField(f)) {
            const fVal = unwrapParens(f.value);
            const candRef =
              A.isSId(fVal) && !A.isSUnderscore(fVal.id)
                ? (localDefs.values.get(fVal.id.toname()) ?? fullScope.values.get(fVal.id.toname()))
                : undefined;
            if (A.isSId(fVal) && !A.isSUnderscore(fVal.id) && candRef?.kind !== 'topref') {
              exportValue(fVal.id.toname(), f.name, f.l);
            } else {
              const { iexpr: expIr, ty: expTy } = inferExpr(f.value, [], fullScope, 0);
              if (hasActiveUVar(expTy)) {
                throw new StaticTypeError(
                  `Cannot export field '${f.name}' with unresolved type across module boundary`,
                  f.l
                );
              }
              const tlId = addValSlot(f.name, expTy, expIr, f.l);
              out.values.set(f.name, { kind: 'val', defIdx: tlId, ty: expTy });
            }
          }
        }
      }
    }

    if (A.isSProvideTypesAll(modProg.providedTypes)) {
      for (const [k, t] of localDefs.types) out.types.set(k, t);
      for (const [k, a] of localDefs.adts) out.adts.set(k, a);
    } else if (A.isSProvideTypes(modProg.providedTypes)) {
      for (const af of modProg.providedTypes.ann) {
        const resolved = resolveAnn(af.ann, fullScope, 0, [], false, false);
        out.types.set(af.name, { kind: 'alias', binders: [], body: resolved });
      }
    }

    for (const pb of modProg.provides) {
      const fromMod = pb.path.length > 0 ? lookupNestedModulePath(fullScope, pb.path, pb.l) : undefined;
      for (const sp of pb.specs) {
        if (A.isSProvideName(sp)) {
          if (A.isSStar(sp.nameSpec)) {
            const hiddenSet = new Set(sp.nameSpec.hidden.map((h) => h.toname()));
            if (fromMod) {
              validateHiddenNamesExist(sp.nameSpec.hidden, (nm) => fromMod.values.has(nm), 'provided', sp.l);
              for (const [k, v] of fromMod.values) {
                if (!hiddenSet.has(k)) out.values.set(k, sanitizeExportedValRef(v, k, sp.l));
              }
            } else {
              validateHiddenNamesExist(
                sp.nameSpec.hidden,
                (nm) => localDefs.values.has(nm) || fullScope.values.has(nm) || lookupBuiltin(nm, contextName) !== undefined,
                'provided',
                sp.l
              );
              for (const [k, v] of localDefs.values) {
                if (!hiddenSet.has(k)) out.values.set(k, sanitizeExportedValRef(v, k, sp.l));
              }
            }
          } else if (A.isSModuleRef(sp.nameSpec)) {
            const baseMod = fromMod
              ? (sp.nameSpec.path.length > 1
                  ? lookupNestedModulePath({ ...fullScope, modules: fromMod.modules }, sp.nameSpec.path.slice(0, -1), sp.l)
                  : fromMod)
              : (sp.nameSpec.path.length > 1
                  ? lookupNestedModulePath(fullScope, sp.nameSpec.path.slice(0, -1), sp.l)
                  : undefined);
            const orig = sp.nameSpec.path[sp.nameSpec.path.length - 1].toname();
            const target = sp.nameSpec.asName ? sp.nameSpec.asName.toname() : orig;
            if (baseMod) {
              const v = baseMod.values.get(orig);
              if (!v) throw new StaticTypeError(`Module does not provide '${orig}'`, sp.l);
              out.values.set(target, sanitizeExportedValRef(v, target, sp.l));
            } else {
              exportValue(orig, target, sp.l);
            }
          }
        } else if (A.isSProvideType(sp)) {
          if (A.isSStar(sp.nameSpec)) {
            const hiddenSet = new Set(sp.nameSpec.hidden.map((h) => h.toname()));
            const srcTypes = fromMod ? fromMod.types : localDefs.types;
            const srcAdts = fromMod ? fromMod.adts : localDefs.adts;
            validateHiddenNamesExist(
              sp.nameSpec.hidden,
              (nm) => srcTypes.has(nm) || srcAdts.has(nm) || (!fromMod && fullScope.types.has(nm)),
              'provided',
              sp.l
            );
            for (const [k, t] of srcTypes) {
              if (!hiddenSet.has(k)) out.types.set(k, t);
            }
          } else if (A.isSModuleRef(sp.nameSpec)) {
            const baseMod = fromMod
              ? (sp.nameSpec.path.length > 1
                  ? lookupNestedModulePath({ ...fullScope, modules: fromMod.modules }, sp.nameSpec.path.slice(0, -1), sp.l)
                  : fromMod)
              : (sp.nameSpec.path.length > 1
                  ? lookupNestedModulePath(fullScope, sp.nameSpec.path.slice(0, -1), sp.l)
                  : undefined);
            const orig = sp.nameSpec.path[sp.nameSpec.path.length - 1].toname();
            const target = sp.nameSpec.asName ? sp.nameSpec.asName.toname() : orig;
            const t = baseMod
              ? baseMod.types.get(orig)
              : (localDefs.types.get(orig) ?? fullScope.types.get(orig));
            if (!t) throw new StaticTypeError(`Cannot provide unknown type '${orig}'`, sp.l);
            out.types.set(target, t);
          }
        } else if (A.isSProvideData(sp)) {
          const allHiddenNodes = A.isSStar(sp.nameSpec) ? [...sp.hidden, ...sp.nameSpec.hidden] : sp.hidden;
          const hiddenSet = new Set(allHiddenNodes.map((h) => h.toname()));
          const matchedHidden = new Set<string>();
          if (A.isSStar(sp.nameSpec)) {
            const starSrcMod: ModuleExports = fromMod ?? {
              values: fullScope.values,
              types: localDefs.types,
              adts: localDefs.adts,
              modules: fullScope.modules,
            };
            for (const [dName] of starSrcMod.adts) {
              includeDataIntoTarget(starSrcMod, dName, dName, hiddenSet, out.values, out.types, out.adts, sp.l, matchedHidden, false);
            }
          } else if (A.isSModuleRef(sp.nameSpec)) {
            const namedSrcMod: ModuleExports = fromMod ?? {
              values: fullScope.values,
              types: fullScope.types,
              adts: localDefs.adts,
              modules: fullScope.modules,
            };
            const targetSrc = sp.nameSpec.path.length > 1
              ? lookupNestedModulePath({ ...fullScope, modules: namedSrcMod.modules }, sp.nameSpec.path.slice(0, -1), sp.l)
              : namedSrcMod;
            const orig = sp.nameSpec.path[sp.nameSpec.path.length - 1].toname();
            const target = sp.nameSpec.asName ? sp.nameSpec.asName.toname() : orig;
            includeDataIntoTarget(targetSrc, orig, target, hiddenSet, out.values, out.types, out.adts, sp.l, matchedHidden, false);
          }
          validateHiddenNamesExist(allHiddenNodes, (nm) => matchedHidden.has(nm), 'provided', sp.l);
        } else if (A.isSProvideModule(sp)) {
          const baseMods = fromMod ? fromMod.modules : fullScope.modules;
          if (A.isSStar(sp.nameSpec)) {
            validateHiddenNamesExist(sp.nameSpec.hidden, (nm) => baseMods.has(nm), 'provided', sp.l);
            const hiddenSet = new Set(sp.nameSpec.hidden.map((h) => h.toname()));
            for (const [k, m] of baseMods) {
              if (!hiddenSet.has(k)) out.modules.set(k, m);
            }
          } else if (A.isSModuleRef(sp.nameSpec)) {
            const sub = lookupNestedModulePath({ ...fullScope, modules: baseMods }, sp.nameSpec.path, sp.l);
            const target = sp.nameSpec.asName
              ? sp.nameSpec.asName.toname()
              : sp.nameSpec.path[sp.nameSpec.path.length - 1].toname();
            out.modules.set(target, sub);
          }
        }
      }
    }

    return out;
  }

  function resolveOneDeferredPolyDot(
    dpd: Extract<IExpr, { tag: 'ideferred_poly_dot' }>,
    requireResolved: boolean
  ): boolean {
    if (dpd.resolvedIr !== undefined) return true;
    const rawObjTy = deref(dpd.objTy);
    if (rawObjTy.tag === 'uvar' && rawObjTy.generalizedParamId === undefined) {
      if (requireResolved) {
        throw new StaticTypeError(`Field '${dpd.field}' is not polymorphic`, dpd.loc);
      }
      return false;
    }
    const { ir: objIr, ty: unwObjTy } = unwrapMuExpr(dpd.expr, rawObjTy, dpd.loc);
    const dObj = deref(unwObjTy);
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
        constrainSub(dObj, drf.selfTy, dpd.loc);
      }
      const baseResTy = isMeth ? ityArrow(drf.params, drf.ret, drf.isPolyMeth) : drf;
      const baseProjIr: IExpr = {
        tag: 'iget_field',
        expr: objIr,
        recTy: dObj,
        field: dpd.field,
        resTy: baseResTy,
        eraseMeth: isMeth,
        loc: dpd.loc,
      };
      const unwPolyIr: IExpr =
        baseResTy.tag === 'arrow' && baseResTy.isPolyMeth && baseResTy.params.length === 0
          ? { tag: 'iapp', fn: baseProjIr, fnParamTys: [], fnRetTy: baseResTy.ret, args: [], loc: dpd.loc }
          : baseProjIr;
      const unwPolyTy: ITy =
        baseResTy.tag === 'arrow' && baseResTy.isPolyMeth && baseResTy.params.length === 0
          ? baseResTy.ret
          : baseResTy;
      const inst = instantiateFieldForallIfNeeded(
        unwPolyIr,
        unwPolyTy,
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
      const baseResTy = isMeth ? ityArrow(drf.params, drf.ret, drf.isPolyMeth) : drf;
      const baseProjIr: IExpr = {
        tag: 'iget_field',
        expr: objIr,
        recTy: dObj,
        field: dpd.field,
        resTy: baseResTy,
        eraseMeth: isMeth,
        loc: dpd.loc,
      };
      const unwPolyIr: IExpr =
        baseResTy.tag === 'arrow' && baseResTy.isPolyMeth && baseResTy.params.length === 0
          ? { tag: 'iapp', fn: baseProjIr, fnParamTys: [], fnRetTy: baseResTy.ret, args: [], loc: dpd.loc }
          : baseProjIr;
      const unwPolyTy: ITy =
        baseResTy.tag === 'arrow' && baseResTy.isPolyMeth && baseResTy.params.length === 0
          ? baseResTy.ret
          : baseResTy;
      const inst = instantiateFieldForallIfNeeded(
        unwPolyIr,
        unwPolyTy,
        dpd.field,
        dpd.explicitTyArgs,
        dpd.level,
        dpd.loc
      );
      projIr = inst.ir;
      curTy = inst.ty;
    } else if (dObj.tag === 'data') {
      const meta = adts[dObj.adtId];
      const mInfo = meta.methods.get(dpd.field);
      if (!mInfo) {
        throw new StaticTypeError(`Data type '${meta.name}' has no method '${dpd.field}'`, dpd.loc);
      }
      const emptyScopeEnv: ScopeEnv = {
        values: new Map(),
        types: new Map(),
        typeParams: new Map(),
        modules: new Map(),
      };
      const adtProj = inferAdtMethodProjection(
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
    } else {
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
        constrainSub(dpd.callArgs[i].ty, dFn.params[i], dpd.callArgs[i].loc);
        coercedArgs.push({
          tag: 'iascribe',
          expr: dpd.callArgs[i].ir,
          targetTy: dFn.params[i],
          loc: dpd.callArgs[i].loc,
        });
      }
      const dRes = deref(dpd.resTy);
      if (dRes.tag === 'uvar' && dRes.generalizedParamId === undefined && dRes.upperBounds.length === 0) {
        unify(dRes, dFn.ret, dpd.loc);
      } else {
        constrainSub(dFn.ret, dpd.resTy, dpd.loc);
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
        unify(dRes, curTy, dpd.loc);
      } else {
        constrainSub(curTy, dpd.resTy, dpd.loc);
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

  function flushDeferredPolyDots(requireResolved: boolean): void {
    let progress = true;
    while (progress) {
      progress = false;
      for (const dpd of deferredPolyDotNodes) {
        if (dpd.resolvedIr === undefined && resolveOneDeferredPolyDot(dpd, false)) {
          progress = true;
        }
      }
    }
    if (requireResolved) {
      for (const dpd of deferredPolyDotNodes) {
        if (dpd.resolvedIr === undefined) {
          resolveOneDeferredPolyDot(dpd, true);
        }
      }
    }
  }

  function resolveModuleDeferredDotsAndBlankAdts(
    dotStart: number,
    blankFinalizerStart: number,
    extStart: number = 0
  ): void {
    flushDeferredPolyDots(false);
    for (let i = dotStart; i < deferredDotNodes.length; i++) {
      const dd = deferredDotNodes[i];
      const dObj = deref(dd.objTy);
      if (dObj.tag === 'uvar' && dObj.generalizedParamId === undefined && dObj.deferredDotFields !== undefined) {
        const recFields = Array.from(dObj.deferredDotFields.entries()).map(([name, info]) => ({ name, ty: info.ty }));
        dObj.deferredDotFields = undefined;
        unify(dObj, ityRecord(recFields), dd.loc);
      }
    }
    for (let i = extStart; i < deferredExtendNodes.length; i++) {
      const de = deferredExtendNodes[i];
      const dObj = deref(de.baseTy);
      if (dObj.tag === 'uvar' && dObj.generalizedParamId === undefined) {
        const rTail = freshRUVar(dObj.level);
        unify(dObj, ityOpenRec({ entries: [], tail: rTail, ordered: false }), de.loc);
      }
    }
    while (pendingBlankAdtFinalizers.length > blankFinalizerStart) {
      const fn = pendingBlankAdtFinalizers.pop()!;
      fn();
    }
  }

  function closeModuleInternalUVars(
    uvStart: number,
    kuvStart: number,
    ruvStart: number,
    ovStart: number,
    modBodyTy: ITy
  ): void {
    for (let i = ovStart; i < overloadNodes.length; i++) {
      const ov = overloadNodes[i];
      let resolved = deref(ov.operandTy);
      if (resolved.tag === 'uvar' && resolved.generalizedParamId === undefined && resolved.upperBounds.length === 0) {
        unify(resolved, ityNum, ov.loc);
        resolved = deref(ov.operandTy);
      }
      if (resolved.tag !== 'num' && resolved.tag !== 'str') {
        throw new StaticTypeError(
          `Ambiguous or invalid operand type for '${ov.op}': expected Number or String`,
          ov.loc
        );
      }
    }
    const modCov = new Set<number>();
    const modContra = new Set<number>();
    for (let sIdx = 0; sIdx < pendingDefs.length; sIdx++) {
      const d = pendingDefs[sIdx];
      if (d.slotKind !== 'imported') {
        collectUVarVariance(d.scheme.bodyTy, 1, modCov, modContra);
      }
    }
    collectUVarVariance(modBodyTy, 1, modCov, modContra);

    for (let i = uvStart; i < allUVars.length; i++) {
      const uv = allUVars[i];
      if (uv.link === undefined && uv.generalizedParamId === undefined && uv.upperBounds.length > 0) {
        let chosen = uv.upperBounds[0];
        for (let k = 1; k < uv.upperBounds.length; k++) {
          constrainSub(chosen, uv.upperBounds[k], dummyLoc);
        }
        const dc = deref(chosen);
        if (dc.tag !== 'uvar') {
          uv.link = dc;
        }
      }
    }
    for (let i = uvStart; i < allUVars.length; i++) {
      const uv = allUVars[i];
      if (uv.link === undefined && uv.generalizedParamId === undefined) {
        const inCov = modCov.has(uv.id);
        const inContra = modContra.has(uv.id);
        if (inContra && !inCov) uv.link = ityTop;
        else if (inCov && !inContra) uv.link = ityBot;
        else uv.link = ityTop;
      }
    }
    for (let i = kuvStart; i < allKUVars.length; i++) {
      const kv = allKUVars[i];
      if (kv.link === undefined && kv.generalizedParamId === undefined) {
        kv.link = iklit(pickDefaultKeyName(kv.id, kv.avoid));
      }
    }
    for (let i = ruvStart; i < allRUVars.length; i++) {
      const rv = allRUVars[i];
      if (rv.linkSchema === undefined && rv.generalizedParamId === undefined) {
        rv.linkSchema = { entries: [], tail: { tag: 'closed' }, ordered: false };
      }
    }
  }

  function populateDefaultContextScope(targetScope: ScopeEnv, useContextMod: A.ImportType | undefined, loc: Loc): string | undefined {
    const defaultNamedMods = ['lists', 'option', 'either', 'arrays', 'sets', 'equality', 'error'];
    if (useContextMod === undefined) {
      if (opts?.noPrelude !== true) {
        const preludeMod = compileTroveModule('prelude', loc);
        mergeModuleIntoScope(preludeMod, targetScope);
        for (const nm of defaultNamedMods) {
          if (!targetScope.modules.has(nm)) {
            targetScope.modules.set(nm, compileTroveModule(nm, loc));
          }
        }
      }
      return 'static-pyret';
    }
    if (A.isSConstImport(useContextMod)) {
      const m = useContextMod.mod;
      if (m === 'empty-context') {
        return 'empty-context';
      }
      if (m === 'global') {
        return 'global';
      }
      if (m === 'static-pyret') {
        if (opts?.noPrelude !== true) {
          const preludeMod = compileTroveModule('prelude', loc);
          mergeModuleIntoScope(preludeMod, targetScope);
          for (const nm of defaultNamedMods) {
            if (!targetScope.modules.has(nm)) {
              targetScope.modules.set(nm, compileTroveModule(nm, loc));
            }
          }
        }
        return 'static-pyret';
      }
      if (m === 'starter2024' || m === 'essentials2020' || m === 'essentials2021') {
        const stMod = compileTroveModule('starter2024', loc);
        mergeModuleIntoScope(stMod, targetScope);
        if (m === 'essentials2020') {
          targetScope.values.delete('PI');
          targetScope.values.delete('E');
        }
        for (const nm of defaultNamedMods) {
          if (!targetScope.modules.has(nm)) {
            targetScope.modules.set(nm, compileTroveModule(nm, loc));
          }
        }
        return 'starter2024';
      }
      if (isStaticTroveModule(m)) {
        const trMod = compileTroveModule(m, loc);
        mergeModuleIntoScope(trMod, targetScope);
        if (m === 'essentials2024' || m === 'dcic2024') {
          for (const nm of defaultNamedMods) {
            if (!targetScope.modules.has(nm)) {
              targetScope.modules.set(nm, compileTroveModule(nm, loc));
            }
          }
        }
        return m;
      }
    }
    if (opts?.noPrelude !== true) {
      const stMod = compileTroveModule('starter2024', loc);
      mergeModuleIntoScope(stMod, targetScope);
      for (const nm of defaultNamedMods) {
        if (!targetScope.modules.has(nm)) {
          targetScope.modules.set(nm, compileTroveModule(nm, loc));
        }
      }
    }
    const { mod: ctxMod } = resolveAndCompileModule(useContextMod, loc);
    if (ctxMod !== 'global') {
      mergeModuleIntoScope(ctxMod, targetScope);
    }
    return 'starter2024';
  }

  function tryWarmTrove(nm: string, loc: Loc): void {
    if (!compilingTroveSet.has(nm)) {
      compileTroveModule(nm, loc);
    }
  }

  function scanAndWarmAstPredeps(prog: A.Program, runChecks: boolean, loc: Loc): boolean {
    let hasChecks = false;
    let needsSrcloc = false;
    let needsError = false;
    let needsOption = false;
    let needsLists = false;
    let needsDataSource = false;
    let needsReactors = false;
    const stack: any[] = [prog.block, prog._provide, prog.providedTypes, prog.provides];
    const tableRowLazyMethods = new Set([
      'column',
      'all-rows',
      'all-columns',
      'get-column-names',
      'get',
      'row-n',
      'build-column',
      'add-column',
      'select-columns',
      'filter',
      'filter-by',
      'order-by',
      'sort',
      'stable-sort',
      'decrease-by',
      'increase-by',
      'transform-column',
      'drop',
      'rename-column',
      'empty',
      'stack',
    ]);
    while (stack.length > 0) {
      const node = stack.pop();
      if (!node || typeof node !== 'object') continue;
      if (Array.isArray(node)) {
        for (let i = 0; i < node.length; i++) stack.push(node[i]);
        continue;
      }
      const tag = node.$name;
      if (tag === 'srcloc') continue;
      if (!runChecks && tag === 's-check') continue;
      if (runChecks && (tag === 's-check' || tag === 's-check-test' || node._check !== undefined)) {
        hasChecks = true;
        needsError = true;
      }
      if (tag === 's-template') {
        needsSrcloc = true;
        needsError = true;
      } else if (tag === 's-letrec') {
        needsError = true;
      } else if (tag === 's-reactor') {
        needsReactors = true;
      } else if (tag === 's-load-table') {
        needsDataSource = true;
        needsLists = true;
        needsOption = true;
      } else if (
        tag === 's-table' ||
        tag === 's-table-extend' ||
        tag === 's-table-update' ||
        tag === 's-table-select' ||
        tag === 's-table-filter' ||
        tag === 's-table-order' ||
        tag === 's-table-extract' ||
        tag === 's-construct' ||
        tag === 's-for' ||
        tag === 's-spy-block'
      ) {
        needsLists = true;
        needsOption = true;
      } else if (tag === 's-dot' && typeof node.field === 'string' && tableRowLazyMethods.has(node.field)) {
        needsLists = true;
        needsOption = true;
      } else if (tag === 's-id' && node.id && typeof node.id.toname === 'function') {
        const idNm = node.id.toname();
        if (idNm === 'string-to-number') {
          needsOption = true;
        } else if (idNm === 'string-explode' || idNm === 'string-to-code-points' || idNm === 'raw-array-to-list') {
          needsLists = true;
        }
      }
      for (const k of Object.keys(node)) {
        if (k === 'l' || k === '$name') continue;
        if (!runChecks && k === '_check') continue;
        const child = node[k];
        if (child && typeof child === 'object') {
          stack.push(child);
        }
      }
    }
    if (needsSrcloc) tryWarmTrove('srcloc', loc);
    if (needsError) tryWarmTrove('error', loc);
    if (needsOption) tryWarmTrove('option', loc);
    if (needsLists) tryWarmTrove('lists', loc);
    if (needsDataSource) tryWarmTrove('data-source', loc);
    if (needsReactors) {
      tryWarmTrove('option', loc);
      tryWarmTrove('image', loc);
      tryWarmTrove('reactors', loc);
    }
    return hasChecks;
  }

  function precompileImportDeps(imports: readonly A.Import[], loc: Loc): void {
    for (const imp of imports) {
      if (A.isSInclude(imp)) {
        resolveAndCompileModule(imp.mod, imp.l);
      } else if (A.isSImport(imp)) {
        if (
          A.isSSpecialImport(imp.file) &&
          (imp.file.kind === 'resource-csv-url' || imp.file.kind === 'resource-csv-file')
        ) {
          recordDepStep({
            step: 'csv-resource',
            isUrl: imp.file.kind === 'resource-csv-url',
            args: imp.file.args.slice(),
          });
          tryWarmTrove('option', imp.l);
          tryWarmTrove('lists', imp.l);
          tryWarmTrove('data-source', imp.l);
        } else {
          const { mod: m } = resolveAndCompileModule(imp.file, imp.l);
          if (m === 'global') {
            tryWarmTrove('prelude', imp.l);
          }
        }
      } else if (A.isSImportTypes(imp)) {
        resolveAndCompileModule(imp.file, imp.l);
      } else if (A.isSImportFields(imp)) {
        resolveAndCompileModule(imp.file, imp.l);
      }
    }
    void loc;
  }

  function instantiateClosedSlotWithTop(slotIdx: number): Expr {
    let curExpr: Expr = { tag: 'gvar', idx: slotIdx };
    let curTy: Ty = pendingDefs[slotIdx].closedTy!;
    while (curTy.tag === 'forall' || curTy.tag === 'forall-key' || curTy.tag === 'forall-row') {
      if (curTy.tag === 'forall') {
        curExpr = { tag: 'ty-app', expr: curExpr, ty: tyTop };
        curTy = curTy.body;
      } else if (curTy.tag === 'forall-key') {
        curExpr = { tag: 'key-app', expr: curExpr, key: colKeyLit('_') };
        curTy = curTy.body;
      } else {
        curExpr = {
          tag: 'row-app',
          expr: curExpr,
          schema: { entries: [], tail: { tag: 'closed' }, ordered: false },
        };
        curTy = curTy.body;
      }
    }
    return { tag: 'sub', expr: curExpr, ty: tyTop };
  }

  function finalizeModuleUnit(
    unitName: string,
    modBaseAdts: number,
    modBaseDefs: number,
    endBodyIr: IExpr,
    endBodyTy: ITy,
    isLeaf: boolean,
    fallbackLoc: Loc
  ): CoreModuleUnit {
    flushDeferredAdtHooks();
    if (!isLeaf && !(endBodyIr.tag === 'ilit' && endBodyIr.lit.tag === 'nothing')) {
      addValSlot(`$mod_body_${unitName}`, endBodyTy, endBodyIr, fallbackLoc);
    }

    const unitAdts: AdtDecl[] = adts.slice(modBaseAdts).map((am) => ({
      name: am.name,
      variances: am.variances,
      variants: am.variants,
    }));

    for (let sIdx = modBaseDefs; sIdx < pendingDefs.length; sIdx++) {
      const slot = pendingDefs[sIdx];
      if (slot.closedTy !== undefined) continue;
      if (slot.slotKind === 'def') {
        if (slot.kind.tag === 'exact-ir') {
          slot.closedTy = slot.kind.ty;
        } else {
          const { cBinders, innerStacks } = pushBindersToZonkStacks(slot.binders, EMPTY_ZONK_STACKS);
          slot.closedTy = wrapPolyBinders(
            cBinders,
            tyArrow(
              slot.kind.paramTys.map((p) => zonkTy(p, innerStacks)),
              zonkTy(slot.kind.retTy, innerStacks)
            )
          );
        }
      } else if (slot.slotKind === 'val') {
        slot.closedTy = zonkTy(slot.ty, EMPTY_ZONK_STACKS);
      }
    }

    const unitDecls: TopDecl[] = [];
    let curFunGroup: DefEntry[] = [];
    const flushGroup = (): void => {
      if (curFunGroup.length > 0) {
        unitDecls.push({ tag: 'fun-group', defs: curFunGroup });
        curFunGroup = [];
      }
    };

    for (let sIdx = modBaseDefs; sIdx < pendingDefs.length; sIdx++) {
      const slot = pendingDefs[sIdx];
      if (slot.slotKind === 'def') {
        let entry: DefEntry;
        if (slot.kind.tag === 'exact-ir') {
          entry = { name: slot.name, ty: slot.kind.ty, body: slot.kind.body };
        } else {
          const { cBinders, innerStacks } = pushBindersToZonkStacks(slot.binders, EMPTY_ZONK_STACKS);
          const cParams = slot.kind.paramTys.map((p) => zonkTy(p, innerStacks));
          const cRet = zonkTy(slot.kind.retTy, innerStacks);
          const cBody = zonkCheck(
            slot.kind.body!,
            cRet,
            innerStacks,
            cParams.length,
            0,
            slot.kind.bodyLoc ?? slot.loc
          );
          let fnExpr: Expr = { tag: 'lam', params: cParams, body: cBody, loc: slot.loc };
          for (let i = cBinders.length - 1; i >= 0; i--) {
            const cb = cBinders[i];
            if (cb.tag === 'ty') fnExpr = { tag: 'ty-lam', body: fnExpr, loc: slot.loc };
            else if (cb.tag === 'key') fnExpr = { tag: 'key-lam', avoid: cb.avoid, body: fnExpr, loc: slot.loc };
            else fnExpr = { tag: 'row-lam', avoid: cb.avoid, body: fnExpr, loc: slot.loc };
          }
          entry = {
            name: slot.name,
            ty: slot.closedTy!,
            body: fnExpr,
          };
        }
        curFunGroup.push(entry);
      } else if (slot.slotKind === 'val') {
        flushGroup();
        const cTy = slot.closedTy!;
        const cInit = zonkCheck(slot.val, cTy, EMPTY_ZONK_STACKS, 0, 0, slot.loc);
        unitDecls.push({ tag: 'val-decl', name: slot.name, ty: cTy, init: cInit });
      } else if (slot.slotKind === 'exact-val') {
        flushGroup();
        unitDecls.push({ tag: 'val-decl', name: slot.name, ty: slot.closedTy, init: slot.init });
      } else if (slot.slotKind === 'eq-ctors-hook') {
        flushGroup();
        const [c0, c1, c2] = slot.ctorIdxs;
        const initExpr: Expr = {
          tag: 'alloc-ref',
          ty: tyTop,
          init: {
            tag: 'sub',
            expr: {
              tag: 'tuple',
              elems: [
                { tag: 'lit', lit: { tag: 'str', val: '__pyret_eq_ctors__' } },
                instantiateClosedSlotWithTop(c0),
                instantiateClosedSlotWithTop(c1),
                instantiateClosedSlotWithTop(c2),
              ],
            },
            ty: tyTop,
          },
          loc: slot.loc,
        };
        unitDecls.push({ tag: 'val-decl', name: slot.name, ty: tyRef(tyTop), init: initExpr });
      } else if (slot.slotKind === 'adt-hook') {
        flushGroup();
        const initExpr: Expr = {
          tag: 'alloc-ref',
          ty: tyTop,
          init: {
            tag: 'sub',
            expr: {
              tag: 'tuple',
              elems: [
                { tag: 'lit', lit: { tag: 'str', val: '__pyret_adt_hook__' } },
                { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: BigInt(slot.adtId), den: 1n } } },
                { tag: 'lit', lit: { tag: 'str', val: slot.hookName } },
                instantiateClosedSlotWithTop(slot.methodDefIdx),
              ],
            },
            ty: tyTop,
          },
          loc: slot.loc,
        };
        unitDecls.push({ tag: 'val-decl', name: slot.name, ty: tyRef(tyTop), init: initExpr });
      } else {
        throw new Error(`Unexpected imported slot inside finalizeModuleUnit for ${unitName}`);
      }
    }
    flushGroup();

    if (isLeaf) {
      const mainTy = zonkTy(endBodyTy, EMPTY_ZONK_STACKS);
      const main = zonkCheck(endBodyIr, mainTy, EMPTY_ZONK_STACKS, 0, 0, fallbackLoc);
      return {
        name: unitName,
        baseAdts: modBaseAdts,
        baseDefs: modBaseDefs,
        adts: unitAdts,
        decls: unitDecls,
        main,
        mainTy,
      };
    }
    return {
      name: unitName,
      baseAdts: modBaseAdts,
      baseDefs: modBaseDefs,
      adts: unitAdts,
      decls: unitDecls,
    };
  }

  function extractSessionSlotSigs(modBaseDefs: number): SessionSlotSig[] {
    const out: SessionSlotSig[] = [];
    for (let i = modBaseDefs; i < pendingDefs.length; i++) {
      const s = pendingDefs[i];
      out.push({
        name: s.name,
        binders: s.binders,
        closedTy: s.closedTy!,
        scheme: s.scheme,
      });
    }
    return out;
  }

  function computeUserModuleHash(source: string, runChecks: boolean): string {
    const resMap = opts?.resources ?? opts?.csvResources;
    let resPart = '';
    if (resMap) {
      const keys = Object.keys(resMap).sort();
      for (const k of keys) {
        resPart += `|${k}=${fastContentHash(resMap[k])}`;
      }
    }
    return fastContentHash(
      `${source}|chk:${runChecks}|sh:${Boolean(opts?.allowShadow)}|np:${Boolean(opts?.noPrelude)}${resPart}`
    );
  }

  function compileUserModule(
    canonicalKey: string,
    uri: string,
    modBaseDir: string,
    source: string,
    errLoc: Loc
  ): ModuleExports {
    const sessionKey = `user:${canonicalKey}`;
    recordDepEdge(sessionKey);
    const existing = compiledUserModules.get(canonicalKey);
    if (existing !== undefined) {
      markSessionVisited(sessionKey);
      return existing;
    }
    if (compilingUserSet.has(canonicalKey)) {
      throw new StaticCompileError('cyclic-import', `Cyclic module dependency involving '${uri}'`, errLoc);
    }

    const modRunChecks = opts?.checkMode !== false && (opts?.checkAll === true || checksOpt === 'all');
    const curHash = computeUserModuleHash(source, modRunChecks);
    const cachedMod = session.get(sessionKey);
    if (cachedMod !== undefined) {
      if (cachedMod.contentHash === curHash) {
        const prevBaseDirQ = currentModuleBaseDir;
        currentModuleBaseDir = modBaseDir;
        try {
          const ds = cachedMod.depSpecs;
          const hdrSteps = (cachedMod as any).hdrDepSteps as readonly SerializedDepStep[] | undefined;
          if (ds !== undefined) {
            if (ds.useSpec !== undefined && !A.isSConstImport(ds.useSpec)) {
              resolveAndCompileModule(ds.useSpec, ds.loc);
            }
            precompileImportDeps(ds.imports, ds.loc);
          } else if (hdrSteps !== undefined) {
            replaySerializedDepSteps(hdrSteps, uri, errLoc);
          }
        } finally {
          currentModuleBaseDir = prevBaseDirQ;
        }
        markSessionVisited(sessionKey);
        compiledUserModules.set(canonicalKey, cachedMod.exports);
        return cachedMod.exports;
      }
      const staleIdx = session.indexOf(sessionKey)!;
      session.truncate(staleIdx);
      throw new SessionTruncatedRetry();
    }

    compilingUserSet.add(canonicalKey);
    const myDeps = new Set<string>();
    const myStepCollector = { steps: [] as SerializedDepStep[], enabled: true, pausedDepth: 0 };
    activeDepCollectors.push(myDeps);
    activeStepCollectors.push(myStepCollector);
    const prevBaseDir = currentModuleBaseDir;
    const prevRunChecks = currentModuleRunChecks;
    const prevContextName = contextName;
    const savedCheckLogId = checkLogTopLetId;
    currentModuleBaseDir = modBaseDir;
    currentModuleRunChecks = modRunChecks;
    checkLogTopLetId = undefined;

    const userNormOptsJson = JSON.stringify({
      kind: 'user-arr',
      runChecks: modRunChecks,
      allowShadow: Boolean(opts?.allowShadow),
      noPrelude: Boolean(opts?.noPrelude),
      urlFileMode: opts?.urlFileMode ?? 'local-if-present',
    });
    const userSrcKey = activeStore
      ? computeModuleSourceKey(activeStore, sessionKey, source, userNormOptsJson)
      : undefined;

    let finalExports: ModuleExports;
    try {
      if (activeStore && userSrcKey !== undefined) {
        const hdr = tryLoadModuleHeaderFromStore(activeStore, sessionKey, userSrcKey, opts?.storeStats);
        if (hdr !== undefined) {
          myStepCollector.enabled = false;
          const csvDigests = replaySerializedDepSteps(hdr.depSteps, uri, errLoc);
          const depIfacePairs = collectDepIfacePairs(myDeps);
          const modKey = computeModuleBuildKey(userSrcKey, depIfacePairs, csvDigests);
          const loadedCm = tryLoadModuleFromStore(
            activeStore,
            session,
            sessionKey,
            uri,
            curHash,
            modKey,
            pendingDefs.length,
            adts.length,
            nextSkolemId,
            opts?.storeStats
          );
          if (loadedCm !== undefined) {
            (loadedCm as any).hdrDepSteps = hdr.depSteps;
            hydrateLoadedModuleIntoElaborator(loadedCm);
            compiledUserModules.set(canonicalKey, loadedCm.exports);
            return loadedCm.exports;
          }
          myDeps.clear();
          myStepCollector.steps.length = 0;
          myStepCollector.enabled = true;
        }
      }

      const modProg = staticSurfaceParse(source, uri);
      checkStaticModeGate(modProg, true, false);
      if (!opts?.skipWellFormed) {
        enforceProgramWellFormed(modProg, opts?.allowShadow === true);
      }
      const modScope: ScopeEnv = {
        values: new Map(),
        types: new Map(),
        typeParams: new Map(),
        modules: new Map(),
      };
      const localDefs: ModuleExports = {
        values: new Map(),
        types: new Map(),
        adts: new Map(),
        modules: new Map(),
      };
      const modUseSpec = modProg._use ? modProg._use.mod : undefined;
      const modIsEss2020 = Boolean(modUseSpec && A.isSConstImport(modUseSpec) && modUseSpec.mod === 'essentials2020');
      contextName = populateDefaultContextScope(modScope, modUseSpec, modProg.l);
      precompileImportDeps(modProg.imports, modProg.l);
      const hasChecks = scanAndWarmAstPredeps(modProg, currentModuleRunChecks, modProg.l);
      myStepCollector.enabled = false;

      const startSessionCount = session.modules.length;
      const modBaseAdts = adts.length;
      const modBaseDefs = pendingDefs.length;

      if (currentModuleRunChecks && hasChecks) {
        ensureCheckLogRef();
      }

      const enforceModShadow = opts?.allowShadow !== true;
      const { valOrigins: modValOrigins, modOrigins: modModOrigins } = seedContextOrigins(
        modScope,
        contextName,
        modIsEss2020
      );
      const freshCsvDigests: string[] = [];
      for (const imp of modProg.imports) {
        if (
          activeStore &&
          A.isSImport(imp) &&
          A.isSSpecialImport(imp.file) &&
          (imp.file.kind === 'resource-csv-url' || imp.file.kind === 'resource-csv-file')
        ) {
          const { csvText } = resolveCsvResourceText(imp.file.kind === 'resource-csv-url', imp.file.args, uri, imp.l);
          freshCsvDigests.push(sha256Hex(csvText));
        }
        processImportStmt(imp, modScope, undefined, modValOrigins, modModOrigins, enforceModShadow);
      }
      if (enforceModShadow) {
        checkUserLexicalShadowing(modProg, modValOrigins);
      }

      const uvStart = allUVars.length;
      const kuvStart = allKUVars.length;
      const ruvStart = allRUVars.length;
      const ovStart = overloadNodes.length;
      const dotStart = deferredDotNodes.length;
      const extStart = deferredExtendNodes.length;
      const blankStart = pendingBlankAdtFinalizers.length;

      const stmts = A.isSBlock(modProg.block) ? modProg.block.stmts : [modProg.block];
      const { iexpr: modBodyIr, ty: modBodyTy } = inferBlock(modProg.l, stmts, [], modScope, 0, true, localDefs);

      resolveModuleDeferredDotsAndBlankAdts(dotStart, blankStart, extStart);
      const postExportDotStart = deferredDotNodes.length;
      const postExportExtStart = deferredExtendNodes.length;
      const postExportBlankStart = pendingBlankAdtFinalizers.length;
      finalExports = computeUserModuleExports(modProg, modScope, localDefs);
      resolveModuleDeferredDotsAndBlankAdts(postExportDotStart, postExportBlankStart, postExportExtStart);
      closeModuleInternalUVars(uvStart, kuvStart, ruvStart, ovStart, modBodyTy);

      if (session.modules.length !== startSessionCount) {
        throw new Error(`Interleaved module compilation inside user module '${uri}'`);
      }

      const unit = finalizeModuleUnit(uri, modBaseAdts, modBaseDefs, modBodyIr, modBodyTy, false, modProg.l);
      const newCm: SessionCachedModule = {
        key: sessionKey,
        contentHash: curHash,
        unit,
        exports: finalExports,
        adtMetas: adts.slice(modBaseAdts),
        slotSigs: extractSessionSlotSigs(modBaseDefs),
        maxSkolemId: nextSkolemId,
        depKeys: Array.from(myDeps),
        checkLogDefIdx: checkLogTopLetId,
        depSpecs: {
          useSpec: modUseSpec,
          imports: modProg.imports,
          loc: modProg.l,
        },
        wasmRegistered: false,
      };
      (newCm as any).hasCheckLog = checkLogTopLetId !== undefined;
      session.push(newCm);
      visitedSessionKeys.add(sessionKey);
      ensureModuleSymbolsAndHash(session, newCm);
      if (activeStore && userSrcKey !== undefined) {
        const depIfacePairs = collectDepIfacePairs(myDeps);
        const modKey = computeModuleBuildKey(userSrcKey, depIfacePairs, freshCsvDigests);
        saveModuleHeaderToStore(activeStore, sessionKey, userSrcKey, myStepCollector.steps);
        saveModuleToStore(activeStore, session, newCm, modKey, opts?.storeStats);
      }
    } finally {
      activeStepCollectors.pop();
      activeDepCollectors.pop();
      currentModuleBaseDir = prevBaseDir;
      currentModuleRunChecks = prevRunChecks;
      contextName = prevContextName;
      checkLogTopLetId = savedCheckLogId;
      compilingUserSet.delete(canonicalKey);
    }

    compiledUserModules.set(canonicalKey, finalExports);
    return finalExports;
  }

  function compileJsFileModule(
    canonicalKey: string,
    uri: string,
    modBaseDir: string,
    source: string,
    builtinJsName: string | undefined,
    errLoc: Loc
  ): ModuleExports {
    const isBuiltinJs = builtinJsName !== undefined;
    const sessionKey = isBuiltinJs ? `trove-js:${builtinJsName}` : `user:${canonicalKey}`;
    recordDepEdge(sessionKey);
    if (isBuiltinJs) {
      const existingBuiltin = compiledJsTroveModules.get(builtinJsName);
      if (existingBuiltin !== undefined) {
        markSessionVisited(sessionKey);
        return existingBuiltin;
      }
      if (compilingJsTroveSet.has(builtinJsName)) {
        throw new StaticCompileError('cyclic-import', `Cyclic JS module dependency involving '${uri}'`, errLoc);
      }
    } else {
      const existingUser = compiledUserModules.get(canonicalKey);
      if (existingUser !== undefined) {
        markSessionVisited(sessionKey);
        return existingUser;
      }
      if (compilingUserSet.has(canonicalKey)) {
        throw new StaticCompileError('cyclic-import', `Cyclic JS module dependency involving '${uri}'`, errLoc);
      }
    }

    const curHash = isBuiltinJs ? fastContentHash(source) : computeUserModuleHash(source, false);
    const cachedMod = session.get(sessionKey);
    if (cachedMod !== undefined) {
      if (cachedMod.contentHash === curHash) {
        const hdrSteps = (cachedMod as any).hdrDepSteps as readonly SerializedDepStep[] | undefined;
        if (!isBuiltinJs && cachedMod.jsDepSpecs !== undefined) {
          const prevBaseDirQ = currentModuleBaseDir;
          currentModuleBaseDir = modBaseDir;
          try {
            for (const depSpec of cachedMod.jsDepSpecs) {
              resolveAndCompileModule(depSpec, errLoc);
            }
          } finally {
            currentModuleBaseDir = prevBaseDirQ;
          }
        } else if (!isBuiltinJs && hdrSteps !== undefined) {
          const prevBaseDirQ = currentModuleBaseDir;
          currentModuleBaseDir = modBaseDir;
          try {
            replaySerializedDepSteps(hdrSteps, uri, errLoc);
          } finally {
            currentModuleBaseDir = prevBaseDirQ;
          }
        }
        markSessionVisited(sessionKey);
        if (isBuiltinJs) {
          compiledJsTroveModules.set(builtinJsName, cachedMod.exports);
        } else {
          compiledUserModules.set(canonicalKey, cachedMod.exports);
        }
        return cachedMod.exports;
      }
      const staleIdx = session.indexOf(sessionKey)!;
      session.truncate(staleIdx);
      throw new SessionTruncatedRetry();
    }

    if (isBuiltinJs) {
      compilingJsTroveSet.add(builtinJsName);
    } else {
      compilingUserSet.add(canonicalKey);
    }
    const myDeps = new Set<string>();
    const myStepCollector = { steps: [] as SerializedDepStep[], enabled: true, pausedDepth: 0 };
    activeDepCollectors.push(myDeps);
    activeStepCollectors.push(myStepCollector);
    const prevBaseDir = currentModuleBaseDir;
    const prevRunChecks = currentModuleRunChecks;
    currentModuleBaseDir = modBaseDir;
    currentModuleRunChecks = false;

    const jsNormOptsJson = JSON.stringify({
      kind: isBuiltinJs ? 'trove-js' : 'user-js',
      name: isBuiltinJs ? builtinJsName : undefined,
      urlFileMode: isBuiltinJs ? undefined : opts?.urlFileMode ?? 'local-if-present',
    });
    const jsSrcKey = activeStore ? computeModuleSourceKey(activeStore, sessionKey, source, jsNormOptsJson) : undefined;

    let finalExports: ModuleExports;
    try {
      if (activeStore && jsSrcKey !== undefined) {
        const hdr = tryLoadModuleHeaderFromStore(activeStore, sessionKey, jsSrcKey, opts?.storeStats);
        if (hdr !== undefined) {
          myStepCollector.enabled = false;
          replaySerializedDepSteps(hdr.depSteps, uri, errLoc);
          const depIfacePairs = collectDepIfacePairs(myDeps);
          const modKey = computeModuleBuildKey(jsSrcKey, depIfacePairs);
          const loadedCm = tryLoadModuleFromStore(
            activeStore,
            session,
            sessionKey,
            uri,
            curHash,
            modKey,
            pendingDefs.length,
            adts.length,
            nextSkolemId,
            opts?.storeStats
          );
          if (loadedCm !== undefined) {
            (loadedCm as any).hdrDepSteps = hdr.depSteps;
            hydrateLoadedModuleIntoElaborator(loadedCm);
            if (isBuiltinJs) {
              compiledJsTroveModules.set(builtinJsName, loadedCm.exports);
            } else {
              compiledUserModules.set(canonicalKey, loadedCm.exports);
            }
            return loadedCm.exports;
          }
          myDeps.clear();
          myStepCollector.steps.length = 0;
          myStepCollector.enabled = true;
        }
      }
      const desc = loadJsModuleDescriptor(source, uri, errLoc);
      const jsDepSpecs: A.ImportType[] = [];
      const reqModules = new Map<string, ModuleExports>();
      const originModules = new Map<string, ModuleExports>();

      for (const req of desc.requires) {
        const impSpec = originToImportType(req.origin, errLoc);
        jsDepSpecs.push(impSpec);
        const { mod: depMod } = resolveAndCompileModule(impSpec, errLoc);
        if (depMod !== 'global') {
          reqModules.set(req.key, depMod);
          originModules.set(JSON.stringify(req.origin), depMod);
        }
      }
      for (const orig of desc.importedTypeOrigins) {
        const oKey = JSON.stringify(orig);
        if (!originModules.has(oKey)) {
          const impSpec = originToImportType(orig, errLoc);
          jsDepSpecs.push(impSpec);
          const { mod: depMod } = resolveAndCompileModule(impSpec, errLoc);
          if (depMod !== 'global') {
            originModules.set(oKey, depMod);
          }
        }
      }

      const pyretAnnScope: ScopeEnv = {
        values: new Map(),
        types: new Map(),
        typeParams: new Map(),
        modules: new Map(),
      };
      populateDefaultContextScope(pyretAnnScope, undefined, errLoc);
      compileTroveModule('lists', errLoc);
      compileTroveModule('option', errLoc);
      compileTroveModule('either', errLoc);
      myStepCollector.enabled = false;
      for (const [rk, rm] of reqModules) {
        pyretAnnScope.modules.set(rk, rm);
      }

      const startSessionCount = session.modules.length;
      const modBaseAdts = adts.length;
      const modBaseDefs = pendingDefs.length;

      finalExports = {
        values: new Map(),
        types: new Map(),
        adts: new Map(),
        modules: new Map(),
      };

      const localOpaqueAdts = new Map<string, number>();
      const getOrCreateOpaqueAdt = (tagName: string): number => {
        const hit = localOpaqueAdts.get(tagName);
        if (hit !== undefined) return hit;
        const adtId = adts.length;
        adts.push({
          adtId,
          name: tagName,
          paramIds: [],
          variances: [],
          variants: [],
          variantFieldITys: [],
          variantElemITys: [],
          variantFieldMutable: [],
          methods: new Map(),
          isAdtDefIdx: -1,
          variantCtorDefIdxs: [],
          variantPredDefIdxs: [],
        });
        localOpaqueAdts.set(tagName, adtId);
        return adtId;
      };

      const instantiateBoundType = (
        tb: TypeBinding,
        argTys: readonly ITy[],
        tName: string
      ): ITy => {
        if (tb.kind === 'alias') {
          return instantiateTypeAlias(tb, argTys.length > 0 ? argTys : undefined, false, 0, errLoc);
        }
        const meta = adts[tb.adtId];
        if (argTys.length !== meta.paramIds.length) {
          throw new StaticTypeError(
            `FFI type '${tName}' expects ${meta.paramIds.length} type argument(s), got ${argTys.length}`,
            errLoc
          );
        }
        return makeAdtITy(tb.adtId, argTys);
      };

      const parsePyretTypeString = (
        rawStr: string,
        tvarEnv: ReadonlyMap<string, { readonly id: number; readonly name: string }>
      ): ITy => {
        const trimmed = rawStr.trim();
        if (tvarEnv.size === 0) {
          if (trimmed === 'Number') return ityNum;
          if (trimmed === 'String') return ityStr;
          if (trimmed === 'Boolean') return ityBool;
          if (trimmed === 'Nothing') return ityNothing;
          if (trimmed === 'Any' || trimmed === 'tany') return ityTop;
          if (trimmed === 'RawArray') return ityRawArray(ityTop);
          const builtinDirect = BUILTIN_TYPE_NAMES.get(trimmed);
          if (builtinDirect !== undefined) return tyToITy(builtinDirect);
        }
        let bodySrc = trimmed;
        const nextTpMap = new Map(pyretAnnScope.typeParams);
        for (const [tnm, tv] of tvarEnv) {
          nextTpMap.set(tnm, { kind: 'ty', id: tv.id, name: tv.name });
        }
        const outerBinders: { readonly id: number; readonly surfaceIdx: number }[] = [];
        const polyMatch = /^\s*<([A-Za-z_][A-Za-z0-9_-]*(?:\s*,\s*[A-Za-z_][A-Za-z0-9_-]*)*)>\s*([\s\S]+)$/.exec(trimmed);
        if (polyMatch) {
          const pNames = polyMatch[1].split(',').map((s) => s.trim()).filter(Boolean);
          bodySrc = polyMatch[2].trim();
          if (bodySrc.startsWith('(') && bodySrc.endsWith(')')) {
            bodySrc = bodySrc.slice(1, -1).trim();
          }
          for (let i = 0; i < pNames.length; i++) {
            const pnm = pNames[i];
            const pid = freshSkolemId();
            nextTpMap.set(pnm, { kind: 'ty', id: pid, name: pnm });
            outerBinders.push({ id: pid, surfaceIdx: i });
          }
        }
        const scopedEnv: ScopeEnv = {
          values: pyretAnnScope.values,
          types: pyretAnnScope.types,
          typeParams: nextTpMap,
          modules: pyretAnnScope.modules,
        };
        let parsedAnn: A.Ann;
        try {
          const stubProg = staticSurfaceParse(`type __FfiTy = ${bodySrc}`, `${uri}#ffi-type`);
          const stmts = A.isSBlock(stubProg.block) ? stubProg.block.stmts : [stubProg.block];
          const firstStmt = stmts[0];
          if (!firstStmt || !A.isSType(firstStmt)) {
            throw new Error('Expected type alias');
          }
          parsedAnn = firstStmt.ann;
        } catch (e: any) {
          throw new StaticTypeError(
            `Invalid Pyret type annotation '${rawStr}' in JS FFI module '${uri}'`,
            errLoc
          );
        }
        let res = resolveAnn(parsedAnn, scopedEnv, 0, [], false, false);
        for (let i = outerBinders.length - 1; i >= 0; i--) {
          res = {
            tag: 'forall_skolem',
            paramId: outerBinders[i].id,
            surfaceIdx: outerBinders[i].surfaceIdx,
            body: res,
          };
        }
        return res;
      };

      const shorthandsMap: Readonly<Record<string, unknown>> = desc.shorthands ?? {};
      const activeShorthands = new Set<string>();

      const resolveLegacyTypeBinding = (
        headSpec: unknown,
        tvarEnv: ReadonlyMap<string, { readonly id: number; readonly name: string }>
      ): { tb: TypeBinding; name: string } | undefined => {
        if (typeof headSpec === 'string') {
          if (Object.prototype.hasOwnProperty.call(shorthandsMap, headSpec) && !activeShorthands.has(headSpec)) {
            activeShorthands.add(headSpec);
            try {
              return resolveLegacyTypeBinding(shorthandsMap[headSpec], tvarEnv);
            } finally {
              activeShorthands.delete(headSpec);
            }
          }
          const localTb = finalExports.types.get(headSpec) ?? pyretAnnScope.types.get(headSpec);
          if (localTb) return { tb: localTb, name: headSpec };
          return undefined;
        }
        if (Array.isArray(headSpec) && headSpec[0] === 'local' && typeof headSpec[1] === 'string') {
          const tb = finalExports.types.get(headSpec[1]);
          return tb ? { tb, name: headSpec[1] } : undefined;
        }
        if (headSpec && typeof headSpec === 'object' && (headSpec as any).tag === 'name' && typeof (headSpec as any).name === 'string') {
          const nm = (headSpec as any).name as string;
          const origRaw = (headSpec as any).origin;
          if (origRaw && origRaw['import-type'] === '$ELF') {
            const tb = finalExports.types.get(nm);
            return tb ? { tb, name: nm } : undefined;
          }
          if (origRaw) {
            try {
              const orig = parseLegacyOrigin(origRaw, uri, errLoc);
              const srcMod = originModules.get(JSON.stringify(orig));
              const tb = srcMod?.types.get(nm);
              if (tb) return { tb, name: nm };
            } catch (_e) {}
          }
          const fallbackTb = pyretAnnScope.types.get(nm);
          return fallbackTb ? { tb: fallbackTb, name: nm } : undefined;
        }
        return undefined;
      };

      const elaborateFfiSpec = (
        spec: unknown,
        tvarEnv: ReadonlyMap<string, { readonly id: number; readonly name: string }>
      ): ITy => {
        if (typeof spec === 'string') {
          if (Object.prototype.hasOwnProperty.call(shorthandsMap, spec) && !activeShorthands.has(spec)) {
            activeShorthands.add(spec);
            try {
              return elaborateFfiSpec(shorthandsMap[spec], tvarEnv);
            } finally {
              activeShorthands.delete(spec);
            }
          }
          return parsePyretTypeString(spec, tvarEnv);
        }
        if (isFfiTypeDesc(spec)) {
          const d = (spec as FfiTypeDesc<any>).desc;
          switch (d.tag) {
            case 'num': return ityNum;
            case 'str': return ityStr;
            case 'bool': return ityBool;
            case 'nothing': return ityNothing;
            case 'any': return ityTop;
            case 'tvar': {
              const hit = tvarEnv.get(d.name);
              if (!hit) {
                throw new StaticTypeError(`Unbound FFI type variable '${d.name}' in '${uri}'`, errLoc);
              }
              return { tag: 'skolem', id: hit.id, name: hit.name };
            }
            case 'list': {
              const listAdtId = ensureListAdtId(errLoc);
              return makeAdtITy(listAdtId, [elaborateFfiSpec(d.elem, tvarEnv)]);
            }
            case 'option': {
              const optAdtId = ensureOptionAdtId(errLoc);
              return makeAdtITy(optAdtId, [elaborateFfiSpec(d.elem, tvarEnv)]);
            }
            case 'either': {
              const eitherMod = compiledTroveModules.get('either') ?? compileTroveModule('either', errLoc);
              const eitherAdtId = eitherMod.adts.get('Either')!;
              return makeAdtITy(eitherAdtId, [
                elaborateFfiSpec(d.left, tvarEnv),
                elaborateFfiSpec(d.right, tvarEnv),
              ]);
            }
            case 'raw-array':
              return ityRawArray(elaborateFfiSpec(d.elem, tvarEnv));
            case 'ref':
              return ityRef(elaborateFfiSpec(d.elem, tvarEnv));
            case 'tuple':
              return ityTuple(d.elems.map((e) => elaborateFfiSpec(e, tvarEnv)));
            case 'record':
              return ityRecord(
                Object.keys(d.fields).map((k) => ({
                  name: k,
                  ty: elaborateFfiSpec(d.fields[k], tvarEnv),
                }))
              );
            case 'table': {
              if (d.columns && Object.keys(d.columns).length > 0) {
                return ityTable({
                  entries: Object.keys(d.columns).map((k) => ({
                    key: iklit(k),
                    ty: elaborateFfiSpec(d.columns![k], tvarEnv),
                  })),
                  tail: { tag: 'closed' },
                  ordered: true,
                });
              }
              return tyToITy(BUILTIN_TYPE_NAMES.get('Table')!);
            }
            case 'row': {
              if (d.columns && Object.keys(d.columns).length > 0) {
                return ityRow({
                  entries: Object.keys(d.columns).map((k) => ({
                    key: iklit(k),
                    ty: elaborateFfiSpec(d.columns![k], tvarEnv),
                  })),
                  tail: { tag: 'closed' },
                  ordered: false,
                });
              }
              return tyToITy(BUILTIN_TYPE_NAMES.get('Row')!);
            }
            case 'fn':
              return ityArrow(
                d.params.map((p) => elaborateFfiSpec(p, tvarEnv)),
                elaborateFfiSpec(d.ret, tvarEnv)
              );
            case 'forall': {
              const nextEnv = new Map(tvarEnv);
              const ids: number[] = [];
              for (const pnm of d.params) {
                const pid = freshSkolemId();
                ids.push(pid);
                nextEnv.set(pnm, { id: pid, name: pnm });
              }
              let inner = elaborateFfiSpec(d.body, nextEnv);
              for (let i = ids.length - 1; i >= 0; i--) {
                inner = {
                  tag: 'forall_skolem',
                  paramId: ids[i],
                  surfaceIdx: i,
                  body: inner,
                };
              }
              return inner;
            }
            case 'opaque': {
              const adtId = getOrCreateOpaqueAdt(d.name);
              return makeAdtITy(adtId, []);
            }
            case 'local': {
              const tb = finalExports.types.get(d.name);
              if (!tb) {
                throw new StaticTypeError(`Unknown local FFI type '${d.name}' in '${uri}'`, errLoc);
              }
              const argTys = (d.args ?? []).map((a) => elaborateFfiSpec(a, tvarEnv));
              return instantiateBoundType(tb, argTys, d.name);
            }
            case 'imported': {
              const oKey = JSON.stringify(d.from);
              const srcMod = originModules.get(oKey);
              if (!srcMod) {
                throw new StaticTypeError(`Unresolved imported FFI module for type '${d.name}' in '${uri}'`, errLoc);
              }
              const tb = srcMod.types.get(d.name);
              if (!tb) {
                throw new StaticTypeError(`Imported module does not provide type '${d.name}'`, errLoc);
              }
              const argTys = (d.args ?? []).map((a) => elaborateFfiSpec(a, tvarEnv));
              return instantiateBoundType(tb, argTys, d.name);
            }
            case 'pyret':
              return parsePyretTypeString(d.source, tvarEnv);
          }
        }
        if (Array.isArray(spec)) {
          const tag = spec[0];
          if (tag === 'arrow' && Array.isArray(spec[1])) {
            return ityArrow(
              spec[1].map((p: unknown) => elaborateFfiSpec(p, tvarEnv)),
              elaborateFfiSpec(spec[2], tvarEnv)
            );
          }
          if (tag === 'tid' && typeof spec[1] === 'string') {
            const hit = tvarEnv.get(spec[1]);
            if (hit) return { tag: 'skolem', id: hit.id, name: hit.name };
            return ityTop;
          }
          if (tag === 'local' && typeof spec[1] === 'string') {
            const tb = finalExports.types.get(spec[1]);
            if (tb) return instantiateBoundType(tb, [], spec[1]);
            return ityTop;
          }
          if (tag === 'tuple' && Array.isArray(spec[1])) {
            return ityTuple(spec[1].map((e: unknown) => elaborateFfiSpec(e, tvarEnv)));
          }
          if (tag === 'record' && spec[1] && typeof spec[1] === 'object') {
            const fObj = spec[1] as Record<string, unknown>;
            return ityRecord(
              Object.keys(fObj).map((k) => ({
                name: k,
                ty: elaborateFfiSpec(fObj[k], tvarEnv),
              }))
            );
          }
          if (tag === 'forall' && Array.isArray(spec[1])) {
            const nextEnv = new Map(tvarEnv);
            const ids: number[] = [];
            for (const pnm of spec[1]) {
              const pid = freshSkolemId();
              ids.push(pid);
              nextEnv.set(String(pnm), { id: pid, name: String(pnm) });
            }
            let inner = elaborateFfiSpec(spec[2], nextEnv);
            for (let i = ids.length - 1; i >= 0; i--) {
              inner = {
                tag: 'forall_skolem',
                paramId: ids[i],
                surfaceIdx: i,
                body: inner,
              };
            }
            return inner;
          }
          if (tag === 'tyapp' && Array.isArray(spec[2])) {
            const argTys = spec[2].map((a: unknown) => elaborateFfiSpec(a, tvarEnv));
            const resolved = resolveLegacyTypeBinding(spec[1], tvarEnv);
            if (resolved) {
              return instantiateBoundType(resolved.tb, argTys, resolved.name);
            }
            return ityTop;
          }
          if (tag === 'List' && spec.length === 2) {
            return makeAdtITy(ensureListAdtId(errLoc), [elaborateFfiSpec(spec[1], tvarEnv)]);
          }
          if (tag === 'Option' && spec.length === 2) {
            return makeAdtITy(ensureOptionAdtId(errLoc), [elaborateFfiSpec(spec[1], tvarEnv)]);
          }
        }
        if (spec && typeof spec === 'object') {
          const obj = spec as Record<string, any>;
          if (obj.tag === 'arrow' && Array.isArray(obj.args)) {
            return ityArrow(
              obj.args.map((p: unknown) => elaborateFfiSpec(p, tvarEnv)),
              elaborateFfiSpec(obj.ret, tvarEnv)
            );
          }
          if (obj.tag === 'any') return ityTop;
          if (obj.tag === 'record' && obj.fields && typeof obj.fields === 'object') {
            return ityRecord(
              Object.keys(obj.fields).map((k) => ({
                name: k,
                ty: elaborateFfiSpec(obj.fields[k], tvarEnv),
              }))
            );
          }
          if (obj.tag === 'name' && typeof obj.name === 'string') {
            if (obj.origin && obj.origin['import-type'] === '$ELF') {
              const adtId = getOrCreateOpaqueAdt(obj.name);
              return makeAdtITy(adtId, []);
            }
            const resolved = resolveLegacyTypeBinding(obj, tvarEnv);
            if (resolved) {
              return instantiateBoundType(resolved.tb, [], resolved.name);
            }
            return parsePyretTypeString(obj.name, tvarEnv);
          }
        }
        return ityTop;
      };

      const emptyTvarEnv = new Map<string, { readonly id: number; readonly name: string }>();
      const aliasTypeEntries: [string, unknown][] = [];
      for (const [tName, tSpec] of Object.entries(desc.types)) {
        if (isFfiTypeDesc(tSpec) && tSpec.desc.tag === 'opaque') {
          const adtId = getOrCreateOpaqueAdt(tSpec.desc.name);
          const tb: TypeBinding = { kind: 'adt', adtId };
          finalExports.types.set(tName, tb);
          finalExports.adts.set(tName, adtId);
          pyretAnnScope.types.set(tName, tb);
        } else if (
          tSpec === 'tany' ||
          (tSpec && typeof tSpec === 'object' && (tSpec as any).tag === 'data') ||
          (tSpec &&
            typeof tSpec === 'object' &&
            (tSpec as any).tag === 'name' &&
            (tSpec as any).origin &&
            (tSpec as any).origin['import-type'] === '$ELF')
        ) {
          const adtId = getOrCreateOpaqueAdt(tName);
          const tb: TypeBinding = { kind: 'adt', adtId };
          finalExports.types.set(tName, tb);
          finalExports.adts.set(tName, adtId);
          pyretAnnScope.types.set(tName, tb);
        } else {
          aliasTypeEntries.push([tName, tSpec]);
        }
      }

      for (const [tName, tSpec] of aliasTypeEntries) {
        const rawAliasITy = elaborateFfiSpec(tSpec, emptyTvarEnv);
        const aliasBinders: IPolyBinder[] = [];
        let aliasBody = deref(rawAliasITy);
        while (aliasBody.tag === 'forall_skolem') {
          aliasBinders.push({ kind: 'ty', id: aliasBody.paramId, surfaceIdx: aliasBody.surfaceIdx });
          aliasBody = deref(aliasBody.body);
        }
        const tb: TypeBinding = { kind: 'alias', binders: aliasBinders, body: aliasBody };
        finalExports.types.set(tName, tb);
        pyretAnnScope.types.set(tName, tb);
      }

      const jsExportSlots: JsFfiExportSlot[] = [];
      for (const [vName, vSpec] of Object.entries(desc.values)) {
        const rawValITy = elaborateFfiSpec(vSpec, emptyTvarEnv);
        const binders: IPolyBinder[] = [];
        let bodyITy = deref(rawValITy);
        while (true) {
          if (bodyITy.tag === 'forall_skolem') {
            binders.push({ kind: 'ty', id: bodyITy.paramId, surfaceIdx: bodyITy.surfaceIdx });
            bodyITy = deref(bodyITy.body);
          } else if (bodyITy.tag === 'forall_key_skolem') {
            binders.push({
              kind: 'key',
              id: bodyITy.paramId,
              avoid: [...bodyITy.avoid],
              surfaceIdx: bodyITy.surfaceIdx,
            });
            bodyITy = deref(bodyITy.body);
          } else if (bodyITy.tag === 'forall_row_skolem') {
            binders.push({
              kind: 'row',
              id: bodyITy.paramId,
              avoid: [...bodyITy.avoid],
              surfaceIdx: bodyITy.surfaceIdx,
            });
            bodyITy = deref(bodyITy.body);
          } else {
            break;
          }
        }

        const { cBinders, innerStacks } = pushBindersToZonkStacks(binders, EMPTY_ZONK_STACKS);
        const defIdx = pendingDefs.length;
        const scheme: PolyScheme = { binders, bodyTy: bodyITy };

        if (bodyITy.tag === 'arrow') {
          const cParams = bodyITy.params.map((p) => zonkTy(p, innerStacks));
          const cRet = zonkTy(bodyITy.ret, innerStacks);
          const closedTy = wrapPolyBinders(cBinders, tyArrow(cParams, cRet));
          let stubExpr: Expr = {
            tag: 'lam',
            params: cParams,
            body: {
              tag: 'sub',
              expr: { tag: 'prim', prim: 'unmodeled-host', args: [], loc: errLoc },
              ty: cRet,
              loc: errLoc,
            },
            loc: errLoc,
          };
          for (let i = cBinders.length - 1; i >= 0; i--) {
            const cb = cBinders[i];
            if (cb.tag === 'ty') stubExpr = { tag: 'ty-lam', body: stubExpr, loc: errLoc };
            else if (cb.tag === 'key') stubExpr = { tag: 'key-lam', avoid: cb.avoid, body: stubExpr, loc: errLoc };
            else stubExpr = { tag: 'row-lam', avoid: cb.avoid, body: stubExpr, loc: errLoc };
          }
          pendingDefs.push({
            slotKind: 'def',
            name: vName,
            binders,
            kind: { tag: 'exact-ir', ty: closedTy, body: stubExpr },
            scheme,
            closedTy,
            loc: errLoc,
          });
          finalExports.values.set(vName, { kind: 'def', defIdx, scheme });
        } else {
          const cBody = zonkTy(bodyITy, innerStacks);
          const closedTy = wrapPolyBinders(cBinders, cBody);
          const stubInit: Expr = { tag: 'prim', prim: 'unmodeled-host', args: [], loc: errLoc };
          pendingDefs.push({
            slotKind: 'exact-val',
            name: vName,
            binders,
            closedTy,
            init: stubInit,
            scheme,
            loc: errLoc,
          });
          finalExports.values.set(vName, {
            kind: 'val',
            defIdx,
            ty: rawValITy,
            scheme: binders.length > 0 ? scheme : undefined,
          });
        }
        jsExportSlots.push({ name: vName, defIdx });
      }

      if (session.modules.length !== startSessionCount) {
        throw new Error(`Interleaved module compilation inside JS FFI module '${uri}'`);
      }

      const jsDeps: JsFfiDepBinding[] = [];
      for (const req of desc.requires) {
        const depMod = reqModules.get(req.key);
        const vals: { name: string; defIdx: number; derefRef?: boolean }[] = [];
        if (depMod) {
          for (const [vn, vref] of depMod.values) {
            vals.push({
              name: vn,
              defIdx: vref.defIdx,
              derefRef: vref.kind === 'topref' ? true : undefined,
            });
          }
        }
        jsDeps.push({ key: req.key, values: vals });
      }

      const baseUnit = finalizeModuleUnit(
        uri,
        modBaseAdts,
        modBaseDefs,
        { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc: errLoc },
        ityNothing,
        false,
        errLoc
      );
      const unit: CoreModuleUnit = {
        ...baseUnit,
        jsFfi: {
          uri,
          source,
          deps: jsDeps,
          exports: jsExportSlots,
        },
      };
      const newJsCm: SessionCachedModule = {
        key: sessionKey,
        contentHash: curHash,
        unit,
        exports: finalExports,
        adtMetas: adts.slice(modBaseAdts),
        slotSigs: extractSessionSlotSigs(modBaseDefs),
        maxSkolemId: nextSkolemId,
        depKeys: Array.from(myDeps),
        jsDepSpecs,
        wasmRegistered: false,
      };
      session.push(newJsCm);
      visitedSessionKeys.add(sessionKey);
      ensureModuleSymbolsAndHash(session, newJsCm);
      if (activeStore && jsSrcKey !== undefined) {
        const depIfacePairs = collectDepIfacePairs(myDeps);
        const modKey = computeModuleBuildKey(jsSrcKey, depIfacePairs);
        saveModuleHeaderToStore(activeStore, sessionKey, jsSrcKey, myStepCollector.steps);
        saveModuleToStore(activeStore, session, newJsCm, modKey, opts?.storeStats);
      }
    } finally {
      activeStepCollectors.pop();
      activeDepCollectors.pop();
      currentModuleBaseDir = prevBaseDir;
      currentModuleRunChecks = prevRunChecks;
      if (isBuiltinJs) {
        compilingJsTroveSet.delete(builtinJsName);
      } else {
        compilingUserSet.delete(canonicalKey);
      }
    }

    if (isBuiltinJs) {
      compiledJsTroveModules.set(builtinJsName, finalExports);
    } else {
      compiledUserModules.set(canonicalKey, finalExports);
    }
    return finalExports;
  }

  function compileTroveModule(modName: string, errLoc: Loc): ModuleExports {
    if (!isStaticTroveModule(modName)) {
      throw new StaticTypeError(`Unknown module '${modName}'`, errLoc);
    }
    const sessionKey = `trove:${modName}`;
    recordDepStep({ step: 'trove', modName });
    recordDepEdge(sessionKey);
    const existing = compiledTroveModules.get(modName);
    if (existing !== undefined) {
      markSessionVisited(sessionKey);
      return existing;
    }
    const cachedTrove = session.get(sessionKey);
    if (cachedTrove !== undefined) {
      markSessionVisited(sessionKey);
      compiledTroveModules.set(modName, cachedTrove.exports);
      return cachedTrove.exports;
    }
    if (compilingTroveSet.has(modName)) {
      throw new StaticTypeError(`Cyclic static-trove module dependency involving '${modName}'`, errLoc);
    }
    compilingTroveSet.add(modName);
    const myDeps = new Set<string>();
    const myStepCollector = { steps: [] as SerializedDepStep[], enabled: true, pausedDepth: 0 };
    activeDepCollectors.push(myDeps);
    activeStepCollectors.push(myStepCollector);
    const prevBaseDir = currentModuleBaseDir;
    const prevRunChecks = currentModuleRunChecks;
    const prevContextName = contextName;
    const savedCheckLogId = checkLogTopLetId;
    currentModuleBaseDir = 'builtin-trove://';
    currentModuleRunChecks = false;
    contextName = 'static-pyret';
    checkLogTopLetId = undefined;

    const rawSrc = getStaticTroveSource(modName) ?? '';
    const curTroveHash = fastContentHash(rawSrc);
    const troveSrcKey = activeStore
      ? computeModuleSourceKey(activeStore, sessionKey, rawSrc, JSON.stringify({ kind: 'trove', modName }))
      : undefined;

    let modExports: ModuleExports;
    try {
      if (activeStore && troveSrcKey !== undefined) {
        const hdr = tryLoadModuleHeaderFromStore(activeStore, sessionKey, troveSrcKey, opts?.storeStats);
        if (hdr !== undefined) {
          myStepCollector.enabled = false;
          replaySerializedDepSteps(hdr.depSteps, `builtin://${modName}`, errLoc);
          const depIfacePairs = collectDepIfacePairs(myDeps);
          const modKey = computeModuleBuildKey(troveSrcKey, depIfacePairs);
          const loadedCm = tryLoadModuleFromStore(
            activeStore,
            session,
            sessionKey,
            `builtin://${modName}`,
            curTroveHash,
            modKey,
            pendingDefs.length,
            adts.length,
            nextSkolemId,
            opts?.storeStats
          );
          if (loadedCm !== undefined) {
            (loadedCm as any).hdrDepSteps = hdr.depSteps;
            hydrateLoadedModuleIntoElaborator(loadedCm);
            compiledTroveModules.set(modName, loadedCm.exports);
            return loadedCm.exports;
          }
          myDeps.clear();
          myStepCollector.steps.length = 0;
          myStepCollector.enabled = true;
        }
      }

      const modProg = getParsedTroveProgram(modName);
      const modScope: ScopeEnv = {
        values: new Map(),
        types: new Map(),
        typeParams: new Map(),
        modules: new Map(),
      };
      const localDefs: ModuleExports = {
        values: new Map(),
        types: new Map(),
        adts: new Map(),
        modules: new Map(),
      };

      precompileImportDeps(modProg.imports, modProg.l);
      scanAndWarmAstPredeps(modProg, false, modProg.l);
      myStepCollector.enabled = false;

      const startSessionCount = session.modules.length;
      const modBaseAdts = adts.length;
      const modBaseDefs = pendingDefs.length;
      const uvStart = allUVars.length;
      const kuvStart = allKUVars.length;
      const ruvStart = allRUVars.length;
      const ovStart = overloadNodes.length;
      const dotStart = deferredDotNodes.length;
      const extStart = deferredExtendNodes.length;
      const blankStart = pendingBlankAdtFinalizers.length;

      for (const imp of modProg.imports) {
        processImportStmt(imp, modScope, undefined);
      }
      const stmts = A.isSBlock(modProg.block) ? modProg.block.stmts : [modProg.block];
      const { iexpr: modBodyIr, ty: modBodyTy } = inferBlock(modProg.l, stmts, [], modScope, 0, true, localDefs);
      resolveModuleDeferredDotsAndBlankAdts(dotStart, blankStart, extStart);
      const postExportDotStart = deferredDotNodes.length;
      const postExportExtStart = deferredExtendNodes.length;
      const postExportBlankStart = pendingBlankAdtFinalizers.length;
      modExports = computeUserModuleExports(modProg, modScope, localDefs);
      resolveModuleDeferredDotsAndBlankAdts(postExportDotStart, postExportBlankStart, postExportExtStart);

      closeModuleInternalUVars(uvStart, kuvStart, ruvStart, ovStart, modBodyTy);

      if (session.modules.length !== startSessionCount) {
        throw new Error(`Interleaved module compilation inside static-trove module '${modName}'`);
      }

      const unit = finalizeModuleUnit(
        `builtin://${modName}`,
        modBaseAdts,
        modBaseDefs,
        modBodyIr,
        modBodyTy,
        false,
        modProg.l
      );
      const newTroveCm: SessionCachedModule = {
        key: sessionKey,
        contentHash: curTroveHash,
        unit,
        exports: modExports,
        adtMetas: adts.slice(modBaseAdts),
        slotSigs: extractSessionSlotSigs(modBaseDefs),
        maxSkolemId: nextSkolemId,
        depKeys: Array.from(myDeps),
        wasmRegistered: false,
      };
      session.push(newTroveCm);
      visitedSessionKeys.add(sessionKey);
      ensureModuleSymbolsAndHash(session, newTroveCm);
      if (activeStore && troveSrcKey !== undefined) {
        const depIfacePairs = collectDepIfacePairs(myDeps);
        const modKey = computeModuleBuildKey(troveSrcKey, depIfacePairs);
        saveModuleHeaderToStore(activeStore, sessionKey, troveSrcKey, myStepCollector.steps);
        saveModuleToStore(activeStore, session, newTroveCm, modKey, opts?.storeStats);
      }
    } finally {
      activeStepCollectors.pop();
      activeDepCollectors.pop();
      currentModuleBaseDir = prevBaseDir;
      currentModuleRunChecks = prevRunChecks;
      contextName = prevContextName;
      checkLogTopLetId = savedCheckLogId;
      compilingTroveSet.delete(modName);
    }
    compiledTroveModules.set(modName, modExports);
    return modExports;
  }

  function describeTypeBinding(label: string, tb: TypeBinding | undefined): string {
    if (!tb) return `type ${label}`;
    if (tb.kind === 'alias') {
      const { cBinders, innerStacks } = pushBindersToZonkStacks(tb.binders, EMPTY_ZONK_STACKS);
      const zTy = wrapPolyBinders(cBinders, zonkTy(tb.body, innerStacks));
      const fmtStr = formatSurfaceTy(zTy, adts, { multiline: true, maxWidth: 72 });
      return `type ${label} = ${fmtStr}`;
    }
    const meta = adts[tb.adtId];
    if (!meta) return `type ${label}`;
    const arity = Math.max(meta.paramIds.length, meta.variances.length);
    const adtStacks: ZonkStacks = {
      ty: [...meta.paramIds].reverse(),
      key: [],
      row: [],
      keyAvoids: [],
      rowAvoids: [],
    };
    const formatWithParamHeader = (innerTy: Ty): string => {
      const wrapped = wrapForall(arity, innerTy);
      const full = formatSurfaceTy(wrapped, adts);
      const closeIdx = arity > 0 ? full.indexOf('>') : -1;
      return closeIdx >= 0 ? full.slice(closeIdx + 1) : full;
    };
    const sampleHdr = arity > 0 ? formatSurfaceTy(wrapForall(arity, tyNum), adts).slice(0, -'Number'.length) : '';
    const vStrs = meta.variants.map((v, vi) => {
      const vfs = meta.variantFieldITys[vi] ?? [];
      if (v.isSingleton || vfs.length === 0) return v.name;
      const fParts = vfs.map((vf, fi) => {
        const fTy: Ty = v.fields && v.fields[fi] !== undefined
          ? v.fields[fi].ty
          : zonkTy(vf.ty, adtStacks);
        return `${vf.name} :: ${formatWithParamHeader(fTy)}`;
      });
      return `${v.name}(${fParts.join(', ')})`;
    });
    return `data ${meta.name}${sampleHdr}: ${vStrs.join(' | ')}`;
  }

  function inferBlock(
    blockLoc: Loc,
    stmts0: readonly A.Expr[],
    ctx: readonly LocalEntry[],
    scope: ScopeEnv,
    level: number,
    isTopLevel: boolean,
    moduleExports?: ModuleExports,
    expectedTy?: ITy,
    logTopOutputs: boolean = false,
    isQueryRootBlock: boolean = false
  ): { iexpr: IExpr; ty: ITy } {
    if (!isTopLevel) {
      const badSec = stmts0.find(isSSection);
      if (badSec !== undefined) {
        throw new StaticCompileError(
          'well-formed',
          'Non-top-level section declaration is not allowed',
          badSec.l
        );
      }
    }
    let stmts = stmts0.some(isSSection) ? stmts0.filter((s) => !isSSection(s)) : stmts0;
    const deferredTopChecks: A.SCheck[] = [];
    if (isTopLevel && stmts.length > 1) {
      const boundCounts = new Map<string, number>();
      const bump = (nm: string): void => {
        boundCounts.set(nm, (boundCounts.get(nm) ?? 0) + 1);
      };
      for (const st of stmts) {
        if (A.isSType(st)) {
          bump(st.name.toname());
        } else if (A.isSData(st)) {
          bump(st.name);
          bump(A.makeCheckerName(st.name));
          for (const v of st.variants) {
            bump(v.name);
            bump(A.makeCheckerName(v.name));
          }
        } else if (A.isSFun(st)) {
          bump(st.name);
        } else if ((A.isSLet(st) || A.isSVar(st) || A.isSRec(st)) && A.isSBind(st.name) && !A.isSUnderscore(st.name.id)) {
          bump(st.name.id.toname());
        }
      }
      const knownTypes = new Set<string>([
        ...scope.types.keys(),
        'Number',
        'String',
        'Boolean',
        'Nothing',
        'Any',
        'RawArray',
        'Table',
        'Row',
        'Union',
      ]);
      const annRefsOnlyKnownTypes = (ann: A.Ann): boolean => {
        if (A.isABlank(ann) || A.isAAny(ann)) return true;
        if (A.isAName(ann)) return knownTypes.has(ann.id.toname());
        if (A.isATypeVar(ann)) return true;
        if (A.isAApp(ann)) {
          return annRefsOnlyKnownTypes(ann.ann) && ann.args.every(annRefsOnlyKnownTypes);
        }
        if (A.isAArrow(ann)) {
          return ann.args.every(annRefsOnlyKnownTypes) && annRefsOnlyKnownTypes(ann.ret);
        }
        if (A.isATuple(ann)) {
          return ann.fields.every(annRefsOnlyKnownTypes);
        }
        if (A.isARecord(ann)) {
          return ann.fields.every((f) => annRefsOnlyKnownTypes(f.ann));
        }
        return false;
      };
      const hoisted: A.Expr[] = [];
      const rest: A.Expr[] = [];
      for (const st of stmts0) {
        if (
          A.isSData(st) &&
          st.params.length === 0 &&
          st.sharedMembers.length === 0 &&
          st._check === undefined &&
          st.mixins.length === 0 &&
          st.variants.every(
            (v) =>
              v.withMembers.length === 0 &&
              (A.isSSingletonVariant(v) ||
                v.members.every((m) => A.isSBind(m.bind) && annRefsOnlyKnownTypes(m.bind.ann)))
          ) &&
          (boundCounts.get(st.name) ?? 0) === 1 &&
          (boundCounts.get(A.makeCheckerName(st.name)) ?? 0) === 1 &&
          st.variants.every(
            (v) => (boundCounts.get(v.name) ?? 0) === 1 && (boundCounts.get(A.makeCheckerName(v.name)) ?? 0) === 1
          )
        ) {
          knownTypes.add(st.name);
          hoisted.push(st);
        } else {
          rest.push(st);
        }
      }
      if (hoisted.length > 0 && rest.length > 0) {
        stmts = [...hoisted, ...rest];
      }
      if (
        !stmts.some((s) => A.isSVar(s) || A.isSRec(s)) &&
        [...boundCounts.values()].every((c) => c <= 1)
      ) {
        let seenCheck = false;
        let hasCheckBeforeNonCheck = false;
        for (const s of stmts) {
          if (A.isSCheck(s)) seenCheck = true;
          else if (seenCheck) {
            hasCheckBeforeNonCheck = true;
            break;
          }
        }
        if (hasCheckBeforeNonCheck) {
          const nonChk: A.Expr[] = [];
          for (const s of stmts) {
            if (A.isSCheck(s)) deferredTopChecks.push(s);
            else nonChk.push(s);
          }
          if (nonChk.length > 0) {
            stmts = nonChk;
          } else {
            deferredTopChecks.length = 0;
          }
        }
      }
    }
    const isLetrecGroupMember = (s: A.Expr): boolean =>
      A.isSRec(s) ||
      A.isSFun(s) ||
      A.isSData(s) ||
      A.isSType(s) ||
      A.isSNewtype(s) ||
      A.isSContract(s) ||
      A.isSCheck(s);

    if (stmts.some((s) => A.isSRec(s))) {
      const reordered: A.Expr[] = [];
      let si = 0;
      while (si < stmts.length) {
        if (!isLetrecGroupMember(stmts[si])) {
          reordered.push(stmts[si]);
          si++;
          continue;
        }
        let sj = si;
        let segHasRec = false;
        let segHasTypeOrData = false;
        while (sj < stmts.length && isLetrecGroupMember(stmts[sj])) {
          if (A.isSRec(stmts[sj])) segHasRec = true;
          if (A.isSType(stmts[sj]) || A.isSNewtype(stmts[sj]) || A.isSData(stmts[sj])) segHasTypeOrData = true;
          sj++;
        }
        if (segHasRec && segHasTypeOrData) {
          const early: A.Expr[] = [];
          const late: A.Expr[] = [];
          for (let k = si; k < sj; k++) {
            const cur = stmts[k];
            if (
              A.isSType(cur) ||
              A.isSNewtype(cur) ||
              (A.isSData(cur) &&
                cur.sharedMembers.length === 0 &&
                cur._check === undefined &&
                cur.mixins.length === 0 &&
                cur.variants.every((v) => v.withMembers.length === 0))
            ) {
              early.push(cur);
            } else {
              late.push(cur);
            }
          }
          reordered.push(...early, ...late);
        } else {
          for (let k = si; k < sj; k++) reordered.push(stmts[k]);
        }
        si = sj;
      }
      stmts = reordered;
    }

    interface PendingTopDataMethodGroup {
      readonly run: (
        extraValues?: ReadonlyMap<string, GlobalValRef>,
        skipDirectionalDefault?: boolean
      ) => readonly ITy[];
      readonly funRefs: ReadonlySet<string>;
      readonly methodNames: ReadonlySet<string>;
    }
    const pendingContracts = new Map<string, { binders: IPolyBinder[]; ty: ITy; loc: Loc }>();
    const pendingTopDataMethods: PendingTopDataMethodGroup[] = [];

    interface ForwardSlotPlan {
      readonly stmtIdx: number;
      readonly segStart: number;
      readonly name: string;
      readonly isFun: boolean;
      elemTy: ITy;
      readonly refKind: 'var' | 'forward';
      readonly loc: Loc;
      topDefIdx?: number;
    }

    const forwardByStmtIdx = new Map<number, ForwardSlotPlan>();
    const forwardFunsBySeg = new Map<number, Map<string, ForwardSlotPlan>>();
    const forwardPlansBySegStart = new Map<number, ForwardSlotPlan[]>();
    const stmtToSegStart = new Map<number, number>();
    const enteredSegments = new Set<number>();

    if (stmts.length > 0) {
      let si = 0;
      while (si < stmts.length) {
        if (!isLetrecGroupMember(stmts[si])) {
          const single = stmts[si];
          if (
            !moduleExports &&
            (A.isSLet(single) || A.isSVar(single)) &&
            A.isSBind(single.name) &&
            !A.isSUnderscore(single.name.id) &&
            !single.name.shadows
          ) {
            const nm = single.name.id.toname();
            if (lookupLocal(nm, ctx) === undefined && !scope.values.has(nm)) {
              const selfFree = new Set<string>();
              const selfTargets = new Set<string>([nm]);
              const emptySh = new Set<string>();
              collectFreeTargetRefsInBind(single.name, selfTargets, emptySh, selfFree);
              collectFreeTargetRefsInExpr(single.value, selfTargets, emptySh, selfFree);
              if (selfFree.has(nm)) {
                const plan: ForwardSlotPlan = {
                  stmtIdx: si,
                  segStart: si,
                  name: nm,
                  isFun: false,
                  elemTy: freshUVar(level),
                  refKind: A.isSVar(single) ? 'var' : 'forward',
                  loc: single.l,
                };
                forwardByStmtIdx.set(si, plan);
                forwardPlansBySegStart.set(si, [plan]);
                stmtToSegStart.set(si, si);
              }
            }
          }
          si++;
          continue;
        }
        let sj = si;
        let segHasRec = false;
        while (sj < stmts.length && isLetrecGroupMember(stmts[sj])) {
          if (A.isSRec(stmts[sj])) segHasRec = true;
          stmtToSegStart.set(sj, si);
          sj++;
        }
        if (segHasRec) {
          const segPlans: ForwardSlotPlan[] = [];
          const segFunMap = new Map<string, ForwardSlotPlan>();
          const funNamesInSeg = new Map<string, { idx: number; loc: Loc }>();
          for (let k = si; k < sj; k++) {
            const cur = stmts[k];
            if (A.isSFun(cur) && !funNamesInSeg.has(cur.name)) {
              funNamesInSeg.set(cur.name, { idx: k, loc: cur.l });
            }
          }
          const neededFuns = new Set<string>();
          const allFunTargets = new Set<string>(funNamesInSeg.keys());
          const seenNames = new Set<string>();
          for (let k = si; k < sj; k++) {
            const cur = stmts[k];
            if (A.isSRec(cur) && A.isSBind(cur.name) && !A.isSUnderscore(cur.name.id)) {
              const nm = cur.name.id.toname();
              if (!seenNames.has(nm)) {
                seenNames.add(nm);
                const plan: ForwardSlotPlan = {
                  stmtIdx: k,
                  segStart: si,
                  name: nm,
                  isFun: false,
                  elemTy: freshUVar(level),
                  refKind: 'forward',
                  loc: cur.l,
                };
                forwardByStmtIdx.set(k, plan);
                segPlans.push(plan);
              }
              if (allFunTargets.size > 0) {
                const recFree = new Set<string>();
                collectFreeTargetRefsInExpr(cur.value, allFunTargets, new Set<string>(), recFree);
                for (const fnm of recFree) {
                  const fInfo = funNamesInSeg.get(fnm);
                  if (fInfo && fInfo.idx > k) {
                    neededFuns.add(fnm);
                  }
                }
              }
            }
          }
          for (const fnm of neededFuns) {
            if (seenNames.has(fnm)) continue;
            const fInfo = funNamesInSeg.get(fnm)!;
            const fPlan: ForwardSlotPlan = {
              stmtIdx: fInfo.idx,
              segStart: si,
              name: fnm,
              isFun: true,
              elemTy: freshUVar(level),
              refKind: 'forward',
              loc: fInfo.loc,
            };
            segFunMap.set(fnm, fPlan);
            segPlans.push(fPlan);
          }
          if (segPlans.length > 0) {
            forwardPlansBySegStart.set(si, segPlans);
          }
          if (segFunMap.size > 0) {
            forwardFunsBySeg.set(si, segFunMap);
          }
        }
        si = sj;
      }
    }

    function runDeferredTopChecksAfter(
      baseRes: { iexpr: IExpr; ty: ITy },
      curCtx: readonly LocalEntry[],
      curScope: ScopeEnv
    ): { iexpr: IExpr; ty: ITy } {
      if (deferredTopChecks.length === 0) return baseRes;
      const innerCtx: LocalEntry[] = [
        { name: null, scheme: { binders: [], bodyTy: baseRes.ty }, shadowedInFrame: false },
        ...curCtx,
      ];
      let tail: IExpr = { tag: 'ibvar', idx: 0, ty: baseRes.ty, loc: blockLoc };
      for (let ci = deferredTopChecks.length - 1; ci >= 0; ci--) {
        const chk = deferredTopChecks[ci];
        const { iexpr: chkIr } = inferExpr(chk, innerCtx, curScope, level);
        tail = { tag: 'iseq', first: chkIr, second: tail, loc: chk.l };
      }
      return {
        iexpr: { tag: 'ilet', ty: baseRes.ty, val: baseRes.iexpr, body: tail, loc: blockLoc },
        ty: baseRes.ty,
      };
    }

    function step(
      idx: number,
      curCtx: readonly LocalEntry[],
      curScope: ScopeEnv
    ): { iexpr: IExpr; ty: ITy } {
      if (idx >= stmts.length) {
        if (!isTopLevel) {
          throw new StaticTypeError('Block must end with an expression', blockLoc);
        }
        if (isQueryRootBlock && queryState.scheme === undefined && queryState.typeDef === undefined) {
          const errLoc = stmts.length > 0 ? stmts[stmts.length - 1].l : blockLoc;
          throw new StaticTypeError('Type query expects an expression, not a definition', errLoc);
        }
        for (const [cName, cInfo] of pendingContracts) {
          throw new StaticTypeError(`Contract for '${cName}' has no matching definition`, cInfo.loc);
        }
        return runDeferredTopChecksAfter(
          {
            iexpr: { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc: blockLoc },
            ty: ityNothing,
          },
          curCtx,
          curScope
        );
      }

      const segPlans = !enteredSegments.has(idx) ? forwardPlansBySegStart.get(idx) : undefined;
      if (segPlans && segPlans.length > 0) {
        enteredSegments.add(idx);
        if (isTopLevel && moduleExports && curCtx.length === 0) {
          const nextValues = new Map(curScope.values);
          for (const fwd of segPlans) {
            const tlId = addValSlot(
              fwd.name,
              ityRef(fwd.elemTy),
              { tag: 'ialloc_uninit', elemTy: fwd.elemTy, loc: fwd.loc },
              fwd.loc
            );
            fwd.topDefIdx = tlId;
            const tlRef: GlobalValRef = { kind: 'topref', defIdx: tlId, elemTy: fwd.elemTy, mutable: false };
            nextValues.set(fwd.name, tlRef);
            moduleExports.values.set(fwd.name, tlRef);
          }
          const segScope: ScopeEnv = {
            values: nextValues,
            types: curScope.types,
            typeParams: curScope.typeParams,
            modules: curScope.modules,
          };
          return step(idx, curCtx, segScope);
        }
        let segCtx = curCtx;
        for (const fwd of segPlans) {
          segCtx = [
            {
              name: fwd.name,
              scheme: { binders: [], bodyTy: fwd.elemTy },
              refKind: fwd.refKind,
              shadowedInFrame: false,
            },
            ...segCtx,
          ];
        }
        const segRes = step(idx, segCtx, curScope);
        let wrappedIr = segRes.iexpr;
        for (let i = segPlans.length - 1; i >= 0; i--) {
          const fwd = segPlans[i];
          wrappedIr = {
            tag: 'ilet',
            ty: ityRef(fwd.elemTy),
            val: { tag: 'ialloc_uninit', elemTy: fwd.elemTy, loc: fwd.loc },
            body: wrappedIr,
            loc: fwd.loc,
          };
        }
        return { iexpr: wrappedIr, ty: segRes.ty };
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
        const pKinds = inferTypeParamKinds(stmt.params, [stmt.ann]);
        const { nextScope: aliasScope, binders: rawBinders } = withPolyTypeParams(stmt.params, nextScope, pKinds);
        const resolved = resolveAnn(stmt.ann, aliasScope, level, curCtx, false, false);
        const binders = finalizeBindersAvoids(rawBinders);
        const tb: TypeBinding = { kind: 'alias', binders, body: resolved };
        nextTypes.set(stmt.name.toname(), tb);
        if (isTopLevel && moduleExports) {
          moduleExports.types.set(stmt.name.toname(), tb);
        }
        return step(idx + 1, curCtx, nextScope);
      }

      if (A.isSData(stmt)) {
        let scan = idx;
        const groupDatas: A.SData[] = [];
        while (scan < stmts.length && A.isSData(stmts[scan])) {
          groupDatas.push(stmts[scan] as A.SData);
          scan++;
        }
        if (!isTopLevel && scan === stmts.length) {
          throw new StaticTypeError('Block cannot end with a data definition', groupDatas[groupDatas.length - 1].l);
        }
        const nextScope: ScopeEnv = {
          values: new Map(curScope.values),
          types: new Map(curScope.types),
          typeParams: curScope.typeParams,
          modules: curScope.modules,
        };
        const hasAnyDataMethods = groupDatas.some(
          (d) => d.sharedMembers.length > 0 || d.variants.some((v) => v.withMembers.length > 0)
        );
        let dataFunRefs = new Set<string>();
        let dataMethodNames = new Set<string>();
        let upcomingFunNames = new Set<string>();
        if (isTopLevel && curCtx.length === 0 && hasAnyDataMethods) {
          let probe = scan;
          while (
            probe < stmts.length &&
            (A.isSType(stmts[probe]) || A.isSNewtype(stmts[probe]) || A.isSData(stmts[probe]))
          ) {
            probe++;
          }
          while (probe < stmts.length && (A.isSContract(stmts[probe]) || A.isSFun(stmts[probe]))) {
            const stProbe = stmts[probe];
            if (A.isSFun(stProbe)) upcomingFunNames.add(stProbe.name);
            probe++;
          }
          if (upcomingFunNames.size > 0) {
            dataFunRefs = collectFreeTargetRefsInDataMethods(groupDatas, upcomingFunNames);
            dataMethodNames = collectMethodNamesInDatas(groupDatas);
          }
        }
        const deferDataMethodsToAdjacentFun =
          isTopLevel &&
          curCtx.length === 0 &&
          hasAnyDataMethods &&
          upcomingFunNames.size > 0 &&
          (dataFunRefs.size > 0 || pendingTopDataMethods.length > 0);
        if (deferDataMethodsToAdjacentFun) {
          funOrMethodNesting++;
          try {
            const localMethodSinks: ((
              extraValues?: ReadonlyMap<string, GlobalValRef>,
              skipDirectionalDefault?: boolean
            ) => readonly ITy[])[] = [];
            elaborateSDataGroup(
              groupDatas,
              nextScope,
              level,
              curCtx,
              isTopLevel ? moduleExports : undefined,
              localMethodSinks
            );
            for (const runFn of localMethodSinks) {
              pendingTopDataMethods.push({
                run: runFn,
                funRefs: dataFunRefs,
                methodNames: dataMethodNames,
              });
            }
            const dataWhereChecks: IExpr[] = [];
            const contRes = step(scan, curCtx, nextScope);
            for (const gd of groupDatas) {
              if (gd._check !== undefined) {
                dataWhereChecks.push(
                  inferCheckBlockExpr(gd._checkLoc ?? gd.l, gd.name, gd._check, curCtx, nextScope, level)
                );
              }
            }
            if (isTopLevel && moduleExports && curCtx.length === 0 && dataWhereChecks.length > 0) {
              for (let ci = 0; ci < dataWhereChecks.length; ci++) {
                addValSlot(`$data_where_${pendingDefs.length}`, ityNothing, dataWhereChecks[ci], groupDatas[0].l);
              }
              return contRes;
            }
            if (dataWhereChecks.length === 0) {
              return contRes;
            }
            let seqOut = contRes.iexpr;
            for (let ci = dataWhereChecks.length - 1; ci >= 0; ci--) {
              seqOut = { tag: 'iseq', first: dataWhereChecks[ci], second: seqOut, loc: groupDatas[0].l };
            }
            return { iexpr: seqOut, ty: contRes.ty };
          } finally {
            funOrMethodNesting--;
            flushDeferredAdtHooks();
          }
        }
        elaborateSDataGroup(groupDatas, nextScope, level, curCtx, isTopLevel ? moduleExports : undefined);
        const dataWhereChecks: IExpr[] = [];
        for (const gd of groupDatas) {
          if (gd._check !== undefined) {
            dataWhereChecks.push(
              inferCheckBlockExpr(gd._checkLoc ?? gd.l, gd.name, gd._check, curCtx, nextScope, level)
            );
          }
        }
        if (isTopLevel && moduleExports && curCtx.length === 0 && dataWhereChecks.length > 0) {
          for (let ci = 0; ci < dataWhereChecks.length; ci++) {
            addValSlot(`$data_where_${pendingDefs.length}`, ityNothing, dataWhereChecks[ci], groupDatas[0].l);
          }
          return step(scan, curCtx, nextScope);
        }
        const restRes = step(scan, curCtx, nextScope);
        if (dataWhereChecks.length === 0) {
          return restRes;
        }
        let seqOut = restRes.iexpr;
        for (let ci = dataWhereChecks.length - 1; ci >= 0; ci--) {
          seqOut = { tag: 'iseq', first: dataWhereChecks[ci], second: seqOut, loc: groupDatas[0].l };
        }
        return { iexpr: seqOut, ty: restRes.ty };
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
            const cKinds = inferTypeParamKinds(cur.params, [cur.ann]);
            const { nextScope: cScope, binders: rawCBinders } = withPolyTypeParams(cur.params, nextScope, cKinds);
            const cTy = resolveAnn(cur.ann, cScope, level + 1, curCtx, false, true);
            pendingContracts.set(cur.name.toname(), {
              binders: finalizeBindersAvoids(rawCBinders),
              ty: cTy,
              loc: cur.l,
            });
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
          if (seenInGroup.has(f.name)) {
            throw new StaticTypeError(`Duplicate function definition '${f.name}' in mutual block`, f.l);
          }
          seenInGroup.add(f.name);
        }

        const sccs = stratifyFunGroupSCCs(groupFuns);
        const groupLevel = level + 1;

        const remapContractToExplicitBinders = (
          contract: { binders: IPolyBinder[]; ty: ITy; loc: Loc },
          explicitBinders: IPolyBinder[],
          fParams: readonly A.Name[],
          fName: string,
          fnScope: ScopeEnv
        ): { finalBinders: IPolyBinder[]; contractTy: ITy } => {
          if (contract.binders.length > 0 && explicitBinders.length === 0) {
            return { finalBinders: contract.binders, contractTy: contract.ty };
          }
          if (contract.binders.length > 0 && contract.binders.length === explicitBinders.length) {
            const tyMap = new Map<number, ITy>();
            const keyMap = new Map<number, IColKey>();
            const rowMap = new Map<number, ISchema>();
            for (let k = 0; k < contract.binders.length; k++) {
              const cb = contract.binders[k];
              const surfIdx =
                cb.surfaceIdx !== undefined && cb.surfaceIdx >= 0 && cb.surfaceIdx < explicitBinders.length
                  ? cb.surfaceIdx
                  : k;
              const eb = explicitBinders[surfIdx];
              const nm = fParams[surfIdx].toname();
              if (cb.kind === 'ty') {
                tyMap.set(cb.id, { tag: 'skolem', id: eb.id, name: nm });
              } else if (cb.kind === 'key') {
                keyMap.set(cb.id, { tag: 'kskolem', id: eb.id, name: nm });
              } else {
                rowMap.set(cb.id, { entries: [], tail: { tag: 'rskolem', id: eb.id, name: nm }, ordered: false });
              }
            }
            const substMaps: SkolemSubstMaps = { ty: tyMap, key: keyMap, row: rowMap };
            for (let k = 0; k < contract.binders.length; k++) {
              const cb = contract.binders[k];
              const surfIdx =
                cb.surfaceIdx !== undefined && cb.surfaceIdx >= 0 && cb.surfaceIdx < explicitBinders.length
                  ? cb.surfaceIdx
                  : k;
              const eb = explicitBinders[surfIdx];
              const nm = fParams[surfIdx].toname();
              if (eb.kind !== 'ty' && eb.kind !== cb.kind) {
                throw new StaticTypeError(
                  `Type parameter '${nm}' kind mismatch between contract and definition`,
                  contract.loc
                );
              }
              if (cb.kind === 'key') {
                const mergedAvoid = [...(eb.kind === 'key' ? eb.avoid : [])];
                for (const av of cb.avoid) {
                  addUniqueIColKey(mergedAvoid, substSkolemsColKey(substMaps, av));
                }
                explicitBinders[surfIdx] = { kind: 'key', id: eb.id, name: eb.name, avoid: mergedAvoid, surfaceIdx: surfIdx };
                (fnScope.typeParams as Map<string, TypeParamBinding>).set(nm, { kind: 'key', id: eb.id, name: nm });
              } else if (cb.kind === 'row') {
                const mergedAvoid = [...(eb.kind === 'row' ? eb.avoid : [])];
                for (const av of cb.avoid) {
                  addUniqueIColKey(mergedAvoid, substSkolemsColKey(substMaps, av));
                }
                explicitBinders[surfIdx] = { kind: 'row', id: eb.id, name: eb.name, avoid: mergedAvoid, surfaceIdx: surfIdx };
                (fnScope.typeParams as Map<string, TypeParamBinding>).set(nm, { kind: 'row', id: eb.id, name: nm });
              }
            }
            const remapped = substSkolemsAll(substMaps, contract.ty);
            return { finalBinders: explicitBinders, contractTy: remapped };
          }
          if (contract.binders.length !== explicitBinders.length) {
            throw new StaticTypeError(`Contract type parameter arity mismatch for '${fName}'`, contract.loc);
          }
          return { finalBinders: explicitBinders, contractTy: contract.ty };
        };

        const wrapFunWhereChecks = (
          whereCtx: readonly LocalEntry[],
          whereScope: ScopeEnv,
          cont: () => { iexpr: IExpr; ty: ITy }
        ): { iexpr: IExpr; ty: ITy } => {
          const funChecks: IExpr[] = [];
          for (const f of groupFuns) {
            if (f._check !== undefined) {
              funChecks.push(
                inferCheckBlockExpr(f._checkLoc ?? f.l, f.name, f._check, whereCtx, whereScope, level)
              );
            }
          }
          if (funChecks.length === 0) return cont();
          if (isTopLevel && moduleExports && whereCtx.length === 0) {
            for (let ci = 0; ci < funChecks.length; ci++) {
              addValSlot(`$fun_where_${pendingDefs.length}`, ityNothing, funChecks[ci], groupFuns[0].l);
            }
            return cont();
          }
          const innerRes = cont();
          let seqOut = innerRes.iexpr;
          for (let ci = funChecks.length - 1; ci >= 0; ci--) {
            seqOut = { tag: 'iseq', first: funChecks[ci], second: seqOut, loc: groupFuns[0].l };
          }
          return { iexpr: seqOut, ty: innerRes.ty };
        };

        const itMentionsForeignSccSkolem = (
          t0: ITy,
          ownIds: ReadonlySet<number>,
          allIds: ReadonlySet<number>,
          seenMu?: Set<number>
        ): boolean => {
          const d = deref(t0);
          switch (d.tag) {
            case 'skolem':
              return allIds.has(d.id) && !ownIds.has(d.id);
            case 'sing_str': {
              const dk = derefKey(d.key);
              return dk.tag === 'kskolem' && allIds.has(dk.id) && !ownIds.has(dk.id);
            }
            case 'arrow':
              return (
                d.params.some((p) => itMentionsForeignSccSkolem(p, ownIds, allIds, seenMu)) ||
                itMentionsForeignSccSkolem(d.ret, ownIds, allIds, seenMu)
              );
            case 'meth':
              return (
                itMentionsForeignSccSkolem(d.selfTy, ownIds, allIds, seenMu) ||
                d.params.some((p) => itMentionsForeignSccSkolem(p, ownIds, allIds, seenMu)) ||
                itMentionsForeignSccSkolem(d.ret, ownIds, allIds, seenMu)
              );
            case 'forall_skolem':
            case 'forall_db':
            case 'forall_key_skolem':
            case 'forall_key_db':
            case 'forall_row_skolem':
            case 'forall_row_db':
            case 'mu_db':
              return itMentionsForeignSccSkolem(d.body, ownIds, allIds, seenMu);
            case 'imu_obj': {
              const s = seenMu ?? new Set<number>();
              if (s.has(d.paramId)) return false;
              s.add(d.paramId);
              return d.fields.some((f) => itMentionsForeignSccSkolem(f.ty, ownIds, allIds, s));
            }
            case 'tuple':
              return d.elems.some((e) => itMentionsForeignSccSkolem(e, ownIds, allIds, seenMu));
            case 'record':
              return d.fields.some((f) => itMentionsForeignSccSkolem(f.ty, ownIds, allIds, seenMu));
            case 'open_rec':
            case 'table':
            case 'row': {
              const ns = normalizeISchema(d.schema);
              if (ns.tail.tag === 'rskolem' && allIds.has(ns.tail.id) && !ownIds.has(ns.tail.id)) {
                return true;
              }
              if (ns.tail.tag === 'slush' && itMentionsForeignSccSkolem(ns.tail.ty, ownIds, allIds, seenMu)) {
                return true;
              }
              return ns.entries.some((e) => {
                const dk = derefKey(e.key);
                if (dk.tag === 'kskolem' && allIds.has(dk.id) && !ownIds.has(dk.id)) return true;
                return itMentionsForeignSccSkolem(e.ty, ownIds, allIds, seenMu);
              });
            }
            case 'ref':
            case 'raw_array':
              return itMentionsForeignSccSkolem(d.ty, ownIds, allIds, seenMu);
            case 'data':
              return d.args.some((a) => itMentionsForeignSccSkolem(a.ty, ownIds, allIds, seenMu));
            case 'union':
              return (
                itMentionsForeignSccSkolem(d.left, ownIds, allIds, seenMu) ||
                itMentionsForeignSccSkolem(d.right, ownIds, allIds, seenMu)
              );
            default:
              return false;
          }
        };

        if (isTopLevel && curCtx.length === 0) {
          funOrMethodNesting++;
          try {
            const allDataFunRefs = new Set<string>();
            const allDataMethodNames = new Set<string>();
            for (const pdm of pendingTopDataMethods) {
              for (const r of pdm.funRefs) allDataFunRefs.add(r);
              for (const m of pdm.methodNames) allDataMethodNames.add(m);
            }
            const topSccs =
              pendingTopDataMethods.length > 0
                ? stratifyFunAndDataSCCs(groupFuns, allDataFunRefs, allDataMethodNames)
                : sccs.map((scc) => ({ funs: scc, includeData: false }));
            for (const topScc of topSccs) {
              const sccFuns = topScc.funs;
              if (sccFuns.length === 0) {
                if (topScc.includeData) {
                  const deferredDataBodyTys: ITy[] = [];
                  while (pendingTopDataMethods.length > 0) {
                    const ent = pendingTopDataMethods.shift()!;
                    deferredDataBodyTys.push(...ent.run(nextScope.values, true));
                  }
                  flushDeferredPolyDots(false);
                  if (deferredDataBodyTys.length > 0) {
                    defaultDirectionalAndGeneralize(deferredDataBodyTys, level, [], false);
                  }
                }
                continue;
              }
              const sccParamKinds = inferTypeParamKindsForScc(sccFuns);
              const groupSpecs: {
                f: A.SFun;
                defIdx: number;
                fnScope: ScopeEnv;
                explicitBinders: IPolyBinder[];
                ownSkolemIds: ReadonlySet<number>;
                blankUnconstrainedRet: boolean;
                paramTys: ITy[];
                baseParamEntries: LocalEntry[];
                destructOps: DestructOp[];
                retTy: ITy;
                arrowTy: ITy;
              }[] = [];

              for (let fIdx = 0; fIdx < sccFuns.length; fIdx++) {
                const f = sccFuns[fIdx];
                const fKinds = sccParamKinds[fIdx];
                const { nextScope: fnScope, binders: explicitBinders } = withPolyTypeParams(f.params, nextScope, fKinds);
                const contract = pendingContracts.get(f.name);
                let expParams: readonly ITy[] | undefined = undefined;
                let expRet: ITy | undefined = undefined;
                let finalBinders = explicitBinders;
                const finalFnScope = fnScope;

                if (contract !== undefined) {
                  pendingContracts.delete(f.name);
                  const remapped = remapContractToExplicitBinders(contract, explicitBinders, f.params, f.name, fnScope);
                  finalBinders = remapped.finalBinders;
                  const dc = deref(remapped.contractTy);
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
                  expParams,
                  f.body
                );
                const blankUnconstrainedRet = A.isABlank(f.ann) && expRet === undefined;
                const retTy = A.isABlank(f.ann)
                  ? (expRet ?? freshUVar(groupLevel))
                  : resolveAnn(f.ann, finalFnScope, groupLevel, baseParamEntries, false, true);
                if (expRet !== undefined) {
                  constrainSub(retTy, expRet, f.l);
                }
                finalBinders = finalizeBindersAvoids(finalBinders);
                const ownSkolemIds = new Set(finalBinders.map((b) => b.id));
                const arrowTy = ityArrow(paramTys, retTy);
                const defIdx = pendingDefs.length;
                const scheme: PolyScheme = { binders: finalBinders, bodyTy: arrowTy };
                pendingDefs.push({
                  slotKind: 'def',
                  name: f.name,
                  binders: finalBinders,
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
                  explicitBinders: finalBinders,
                  ownSkolemIds,
                  blankUnconstrainedRet,
                  paramTys,
                  baseParamEntries,
                  destructOps,
                  retTy,
                  arrowTy,
                });
              }

              const hasPolyRowOrKey =
                groupSpecs.length > 1 &&
                groupSpecs.some((gs) => gs.explicitBinders.some((b) => b.kind === 'row' || b.kind === 'key'));
              const allSccIds = new Set<number>();
              for (const gs of groupSpecs) {
                for (const b of gs.explicitBinders) allSccIds.add(b.id);
              }
              const maxPasses = hasPolyRowOrKey ? groupSpecs.length + 2 : 1;
              for (let pass = 0; pass < maxPasses; pass++) {
                const prevAvoidSnap = groupSpecs.map((gs) =>
                  gs.explicitBinders.map((b) => (b.kind === 'ty' ? '' : `${b.kind}:${b.id}:${b.avoid.length}`)).join('|')
                );
                for (const gs of groupSpecs) {
                  const { iexpr: bIr, ty: bTy } = applyDestructOps(gs.baseParamEntries, gs.destructOps, (innerCtx) =>
                    inferExpr(gs.f.body, innerCtx, gs.fnScope, groupLevel, gs.retTy)
                  );
                  const retLoc = bodyReturnLoc(gs.f.body);
                  withDiagContext(`in return value of '${gs.f.name}'`, () => {
                    constrainSub(bTy, gs.retTy, retLoc);
                  });
                  const d = pendingDefs[gs.defIdx] as PendingDef;
                  if (d.kind.tag === 'fun') {
                    d.kind.body = bIr;
                    d.kind.bodyLoc = retLoc;
                  }
                }
                flushDeferredPolyDots(false);
                if (!hasPolyRowOrKey) break;
                let anyChanged = false;
                for (let gi = 0; gi < groupSpecs.length; gi++) {
                  const gs = groupSpecs[gi];
                  if (gs.blankUnconstrainedRet && itMentionsForeignSccSkolem(gs.retTy, gs.ownSkolemIds, allSccIds)) {
                    gs.retTy = freshUVar(groupLevel);
                    gs.arrowTy = ityArrow(gs.paramTys, gs.retTy);
                    const d = pendingDefs[gs.defIdx] as PendingDef;
                    if (d.kind.tag === 'fun') {
                      d.kind = { ...d.kind, retTy: gs.retTy };
                    }
                    anyChanged = true;
                  }
                  if (gs.explicitBinders.length > 0) {
                    const finalized = finalizeBindersAvoids(gs.explicitBinders);
                    gs.explicitBinders = finalized;
                    const nextSnap = finalized
                      .map((b) => (b.kind === 'ty' ? '' : `${b.kind}:${b.id}:${b.avoid.length}`))
                      .join('|');
                    if (nextSnap !== prevAvoidSnap[gi]) anyChanged = true;
                    const d = pendingDefs[gs.defIdx] as PendingDef;
                    d.binders = finalized;
                    d.scheme = { binders: finalized, bodyTy: gs.arrowTy };
                    const updatedRef: GlobalValRef = { kind: 'def', defIdx: gs.defIdx, scheme: d.scheme };
                    nextScope.values.set(gs.f.name, updatedRef);
                    if (moduleExports) moduleExports.values.set(gs.f.name, updatedRef);
                  }
                }
                if (!anyChanged) break;
              }

              const deferredDataBodyTys: ITy[] = [];
              if (topScc.includeData) {
                while (pendingTopDataMethods.length > 0) {
                  const ent = pendingTopDataMethods.shift()!;
                  deferredDataBodyTys.push(...ent.run(nextScope.values, true));
                }
                flushDeferredPolyDots(false);
              }

              if (!topScc.includeData && groupSpecs.length === 1 && groupSpecs[0].explicitBinders.length === 0) {
                const gs = groupSpecs[0];
                const extraBinders = defaultDirectionalAndGeneralize([gs.arrowTy], level, [], true);
                if (extraBinders.length > 0) {
                  const d = pendingDefs[gs.defIdx] as PendingDef;
                  d.binders = extraBinders;
                  d.scheme = { binders: extraBinders, bodyTy: gs.arrowTy };
                  const updatedRef: GlobalValRef = { kind: 'def', defIdx: gs.defIdx, scheme: d.scheme };
                  nextScope.values.set(gs.f.name, updatedRef);
                  if (moduleExports) moduleExports.values.set(gs.f.name, updatedRef);
                }
              } else {
                for (const gs of groupSpecs) {
                  if (gs.explicitBinders.length > 0) {
                    const finalized = finalizeBindersAvoids(gs.explicitBinders);
                    const d = pendingDefs[gs.defIdx] as PendingDef;
                    d.binders = finalized;
                    d.scheme = { binders: finalized, bodyTy: gs.arrowTy };
                    const updatedRef: GlobalValRef = { kind: 'def', defIdx: gs.defIdx, scheme: d.scheme };
                    nextScope.values.set(gs.f.name, updatedRef);
                    if (moduleExports) moduleExports.values.set(gs.f.name, updatedRef);
                  }
                }
                defaultDirectionalAndGeneralize(
                  [...groupSpecs.map((gs) => gs.arrowTy), ...deferredDataBodyTys],
                  level,
                  [],
                  false
                );
              }
            }
            if (pendingTopDataMethods.length > 0) {
              const leftoverDataBodyTys: ITy[] = [];
              while (pendingTopDataMethods.length > 0) {
                const ent = pendingTopDataMethods.shift()!;
                leftoverDataBodyTys.push(...ent.run(nextScope.values, true));
              }
              flushDeferredPolyDots(false);
              if (leftoverDataBodyTys.length > 0) {
                defaultDirectionalAndGeneralize(leftoverDataBodyTys, level, [], false);
              }
            }
          } finally {
            funOrMethodNesting--;
          }
          flushDeferredAdtHooks();
          const curSegStart = stmtToSegStart.get(idx);
          const segFuns = curSegStart !== undefined ? forwardFunsBySeg.get(curSegStart) : undefined;
          if (segFuns) {
            for (const gf of groupFuns) {
              const fPlan = segFuns.get(gf.name);
              if (fPlan && fPlan.topDefIdx !== undefined) {
                const gRef = nextScope.values.get(gf.name);
                if (gRef) {
                  const { iexpr: fValIr, ty: fValTy } = inferGlobalRefExpr(gRef, level, gf.l);
                  constrainSub(fValTy, fPlan.elemTy, gf.l);
                  addValSlot(
                    `$fun_fwd_init_${pendingDefs.length}`,
                    ityNothing,
                    {
                      tag: 'iset_ref',
                      ref: { tag: 'igvar', idx: fPlan.topDefIdx, ty: ityRef(fPlan.elemTy), capturedArity: 0, loc: gf.l },
                      elemTy: fPlan.elemTy,
                      val: fValIr,
                      loc: gf.l,
                    },
                    gf.l
                  );
                }
              }
            }
          }
          return wrapFunWhereChecks(curCtx, nextScope, () => step(scan, curCtx, nextScope));
        } else {
          const stepScc = (sccIdx: number, sccCtx: readonly LocalEntry[]): { iexpr: IExpr; ty: ITy } => {
            if (sccIdx >= sccs.length) {
              const afterFunsRes = wrapFunWhereChecks(sccCtx, nextScope, () => step(scan, sccCtx, nextScope));
              const curSegStart = stmtToSegStart.get(idx);
              const segFuns = curSegStart !== undefined ? forwardFunsBySeg.get(curSegStart) : undefined;
              if (!segFuns) return afterFunsRes;
              let bodyIr = afterFunsRes.iexpr;
              for (let fi = groupFuns.length - 1; fi >= 0; fi--) {
                const gf = groupFuns[fi];
                const fPlan = segFuns.get(gf.name);
                if (!fPlan) continue;
                let valSlotIdx = -1;
                let valScheme: PolyScheme | undefined = undefined;
                let refSlotIdx = -1;
                for (let ci = 0; ci < sccCtx.length; ci++) {
                  const ce = sccCtx[ci];
                  if (ce.name === gf.name) {
                    if (valSlotIdx < 0 && ce.refKind === undefined) {
                      valSlotIdx = ci;
                      valScheme = ce.scheme;
                    } else if (refSlotIdx < 0 && ce.refKind === 'forward') {
                      refSlotIdx = ci;
                    }
                  }
                }
                if (valSlotIdx >= 0 && refSlotIdx >= 0 && valScheme) {
                  const rawBvar: IExpr = {
                    tag: 'ibvar',
                    idx: valSlotIdx,
                    ty: wrapPolyBindersITy(valScheme.binders, valScheme.bodyTy),
                    loc: gf.l,
                  };
                  let fnValIr: IExpr = rawBvar;
                  let fnValTy = valScheme.bodyTy;
                  if (valScheme.binders.length > 0) {
                    const inst = instantiateScheme(valScheme, level, undefined, gf.l);
                    fnValIr = applyIPolyApps(rawBvar, inst.polyArgs, inst.ty, gf.l);
                    fnValTy = inst.ty;
                  }
                  constrainSub(fnValTy, fPlan.elemTy, gf.l);
                  const setIr: IExpr = {
                    tag: 'iset_ref',
                    ref: { tag: 'ibvar', idx: refSlotIdx, ty: ityRef(fPlan.elemTy), loc: gf.l },
                    elemTy: fPlan.elemTy,
                    val: fnValIr,
                    loc: gf.l,
                  };
                  bodyIr = { tag: 'iseq', first: setIr, second: bodyIr, loc: gf.l };
                }
              }
              return { iexpr: bodyIr, ty: afterFunsRes.ty };
            }
            const sccFuns = sccs[sccIdx];
            const sccParamKinds = inferTypeParamKindsForScc(sccFuns);
            const specs: {
              f: A.SFun;
              fnScope: ScopeEnv;
              explicitBinders: IPolyBinder[];
              ownSkolemIds: ReadonlySet<number>;
              blankUnconstrainedRet: boolean;
              paramTys: ITy[];
              baseParamEntries: LocalEntry[];
              destructOps: DestructOp[];
              retTy: ITy;
              arrowTy: ITy;
            }[] = [];

            for (let fIdx = 0; fIdx < sccFuns.length; fIdx++) {
              const f = sccFuns[fIdx];
              const fKinds = sccParamKinds[fIdx];
              const { nextScope: fnScope, binders: explicitBinders } = withPolyTypeParams(f.params, nextScope, fKinds);
              const contract = pendingContracts.get(f.name);
              let expParams: readonly ITy[] | undefined = undefined;
              let expRet: ITy | undefined = undefined;
              let finalBinders = explicitBinders;
              if (contract !== undefined) {
                pendingContracts.delete(f.name);
                const remapped = remapContractToExplicitBinders(contract, explicitBinders, f.params, f.name, fnScope);
                finalBinders = remapped.finalBinders;
                const dc = deref(remapped.contractTy);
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
                expParams,
                f.body
              );
              const blankUnconstrainedRet = A.isABlank(f.ann) && expRet === undefined;
              const retTy = A.isABlank(f.ann)
                ? (expRet ?? freshUVar(groupLevel))
                : resolveAnn(f.ann, fnScope, groupLevel, [...baseParamEntries, ...sccCtx], false, true);
              if (expRet !== undefined) {
                constrainSub(retTy, expRet, f.l);
              }
              finalBinders = finalizeBindersAvoids(finalBinders);
              const ownSkolemIds = new Set(finalBinders.map((b) => b.id));
              const arrowTy = ityArrow(paramTys, retTy);
              specs.push({
                f,
                fnScope,
                explicitBinders: finalBinders,
                ownSkolemIds,
                blankUnconstrainedRet,
                paramTys,
                baseParamEntries,
                destructOps,
                retTy,
                arrowTy,
              });
            }

            const recSelfSigs = specs.map((s) =>
              specs.length === 1 && s.explicitBinders.length === 0
                ? { binders: [] as IPolyBinder[], bodyTy: s.arrowTy }
                : undefined
            );
            const recEntries: LocalEntry[] = specs.map((s, rIdx) => ({
              name: s.f.name,
              scheme: { binders: s.explicitBinders, bodyTy: s.arrowTy },
              recSelfSig: recSelfSigs[rIdx],
              shadowedInFrame: false,
            }));
            const bodies: IExpr[] = [];
            const hasPolyRowOrKey =
              specs.length > 1 &&
              specs.some((s) => s.explicitBinders.some((b) => b.kind === 'row' || b.kind === 'key'));
            const allSccIds = new Set<number>();
            for (const s of specs) {
              for (const b of s.explicitBinders) allSccIds.add(b.id);
            }
            const maxPasses = hasPolyRowOrKey ? specs.length + 2 : 1;
            for (let pass = 0; pass < maxPasses; pass++) {
              bodies.length = 0;
              const prevAvoidSnap = specs.map((s) =>
                s.explicitBinders.map((b) => (b.kind === 'ty' ? '' : `${b.kind}:${b.id}:${b.avoid.length}`)).join('|')
              );
              for (const s of specs) {
                const fnBaseCtx = [...s.baseParamEntries, ...recEntries, ...sccCtx];
                const { iexpr: bIr, ty: bTy } = applyDestructOps(fnBaseCtx, s.destructOps, (innerCtx) =>
                  inferExpr(s.f.body, innerCtx, s.fnScope, groupLevel, s.retTy)
                );
                withDiagContext(`in return value of '${s.f.name}'`, () => {
                  constrainSub(bTy, s.retTy, bodyReturnLoc(s.f.body));
                });
                bodies.push(bIr);
              }
              flushDeferredPolyDots(false);
              if (!hasPolyRowOrKey) break;
              let anyChanged = false;
              for (let si = 0; si < specs.length; si++) {
                const s = specs[si];
                if (s.blankUnconstrainedRet && itMentionsForeignSccSkolem(s.retTy, s.ownSkolemIds, allSccIds)) {
                  s.retTy = freshUVar(groupLevel);
                  s.arrowTy = ityArrow(s.paramTys, s.retTy);
                  anyChanged = true;
                }
                if (s.explicitBinders.length > 0) {
                  const finalized = finalizeBindersAvoids(s.explicitBinders);
                  s.explicitBinders = finalized;
                  const nextSnap = finalized
                    .map((b) => (b.kind === 'ty' ? '' : `${b.kind}:${b.id}:${b.avoid.length}`))
                    .join('|');
                  if (nextSnap !== prevAvoidSnap[si]) anyChanged = true;
                }
                recEntries[si] = {
                  ...recEntries[si],
                  scheme: { binders: s.explicitBinders, bodyTy: s.arrowTy },
                };
              }
              if (!anyChanged) break;
            }

            const sigs: IFixSig[] = [];
            const postRecEntries: LocalEntry[] = [];
            for (let rIdx = 0; rIdx < specs.length; rIdx++) {
              const s = specs[rIdx];
              const canGen = specs.length === 1 && s.explicitBinders.length === 0;
              const extraBinders = defaultDirectionalAndGeneralize([s.arrowTy], level, sccCtx, canGen);
              if (recSelfSigs[rIdx] !== undefined && extraBinders.length > 0) {
                recSelfSigs[rIdx]!.binders = extraBinders;
              }
              const allBinders = finalizeBindersAvoids([...s.explicitBinders, ...extraBinders]);
              sigs.push({ name: s.f.name, binders: allBinders, params: s.paramTys, ret: s.retTy });
              postRecEntries.push({
                name: s.f.name,
                scheme: { binders: allBinders, bodyTy: s.arrowTy },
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

      if (A.isSVar(stmt)) {
        if (!isTopLevel && idx === stmts.length - 1) {
          throw new StaticTypeError('Block cannot end with a var binding', stmt.l);
        }
        if (!A.isSBind(stmt.name)) {
          throw new StaticTypeError('Mutable var binding cannot be a tuple pattern', stmt.name.l);
        }
        const nm = A.isSUnderscore(stmt.name.id) ? null : stmt.name.id.toname();
        const fwdPlan = forwardByStmtIdx.get(idx);
        let hasAnn = !A.isABlank(stmt.name.ann);
        let elemTy = hasAnn ? resolveAnn(stmt.name.ann, curScope, level, curCtx, false, true) : (fwdPlan ? fwdPlan.elemTy : freshUVar(level));
        if (nm !== null) {
          const contract = pendingContracts.get(nm);
          if (contract !== undefined) {
            pendingContracts.delete(nm);
            if (contract.binders.length > 0) {
              throw new StaticTypeError('Mutable var binding cannot have a polymorphic contract', contract.loc);
            }
            hasAnn = true;
            if (A.isABlank(stmt.name.ann)) {
              elemTy = contract.ty;
            } else {
              unify(elemTy, contract.ty, stmt.l);
            }
          }
        }
        if (fwdPlan !== undefined) {
          unify(fwdPlan.elemTy, elemTy, stmt.l);
          elemTy = fwdPlan.elemTy;
        }
        const { iexpr: initIr, ty: initTy } = inferExpr(
          stmt.value,
          curCtx,
          curScope,
          level,
          hasAnn && !hasActiveUVar(elemTy) ? elemTy : undefined
        );
        if (!hasAnn && deref(initTy).tag === 'sing_str') {
          unify(elemTy, ityStr, stmt.l);
        }
        if (nm !== null) {
          withDiagContext(`for '${nm}'`, () => constrainSub(initTy, elemTy, stmt.l));
        } else {
          constrainSub(initTy, elemTy, stmt.l);
        }

        if (fwdPlan !== undefined) {
          const slotHit = lookupLocal(fwdPlan.name, curCtx)!;
          const setIr: IExpr = {
            tag: 'iset_ref',
            ref: { tag: 'ibvar', idx: slotHit.idx, ty: ityRef(elemTy), loc: stmt.l },
            elemTy,
            val: initIr,
            loc: stmt.l,
          };
          const { iexpr: restIr, ty: restTy } = step(idx + 1, curCtx, curScope);
          return {
            iexpr: { tag: 'iseq', first: setIr, second: restIr, loc: stmt.l },
            ty: restTy,
          };
        }

        if (isTopLevel && moduleExports && curCtx.length === 0 && nm !== null) {
          const tlId = addValSlot(
            nm,
            ityRef(elemTy),
            { tag: 'ialloc_ref', elemTy, init: initIr, loc: stmt.l },
            stmt.l
          );
          const tlRef: GlobalValRef = { kind: 'topref', defIdx: tlId, elemTy, mutable: true };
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

        const nextCtx: LocalEntry[] = [
          {
            name: nm,
            scheme: { binders: [], bodyTy: elemTy },
            refKind: 'var',
            shadowedInFrame: false,
          },
          ...curCtx,
        ];
        const { iexpr: restIr, ty: restTy } = step(idx + 1, nextCtx, curScope);
        return {
          iexpr: {
            tag: 'ilet',
            ty: ityRef(elemTy),
            val: { tag: 'ialloc_ref', elemTy, init: initIr, loc: stmt.l },
            body: restIr,
            loc: stmt.l,
          },
          ty: restTy,
        };
      }

      if (A.isSRec(stmt)) {
        if (!isTopLevel && idx === stmts.length - 1) {
          throw new StaticTypeError('Block cannot end with a rec binding', stmt.l);
        }
        if (!A.isSBind(stmt.name)) {
          throw new StaticTypeError('Recursive rec binding cannot be a tuple pattern', stmt.name.l);
        }
        const nm = A.isSUnderscore(stmt.name.id) ? null : stmt.name.id.toname();
        const fwdPlan = forwardByStmtIdx.get(idx);
        let boundTy = A.isABlank(stmt.name.ann)
          ? (fwdPlan ? fwdPlan.elemTy : freshUVar(level))
          : resolveAnn(stmt.name.ann, curScope, level, curCtx, false, true);
        let explicitBinders: IPolyBinder[] = [];
        if (nm !== null) {
          const contract = pendingContracts.get(nm);
          if (contract !== undefined) {
            pendingContracts.delete(nm);
            explicitBinders = contract.binders;
            if (A.isABlank(stmt.name.ann)) {
              boundTy = contract.ty;
            } else {
              unify(boundTy, contract.ty, stmt.l);
            }
          }
        }
        const slotElemTy = wrapPolyBindersITy(explicitBinders, boundTy);
        if (fwdPlan !== undefined) {
          unify(fwdPlan.elemTy, slotElemTy, stmt.l);
        }
        const { iexpr: rawValIr, ty: valTy } = inferExpr(
          stmt.value,
          curCtx,
          curScope,
          level + 1,
          hasActiveUVar(boundTy) ? undefined : boundTy
        );
        if (nm !== null) {
          withDiagContext(`for '${nm}'`, () => constrainSub(valTy, boundTy, stmt.l));
        } else {
          constrainSub(valTy, boundTy, stmt.l);
        }
        if (explicitBinders.length > 0 && !isPolySafeIExpr(rawValIr)) {
          throw new StaticTypeError('Polymorphic rec binding must be a syntactic value', stmt.l);
        }
        const valIr = wrapIPolyLams(explicitBinders, rawValIr, stmt.l);
        if (fwdPlan !== undefined) {
          if (fwdPlan.topDefIdx !== undefined) {
            addValSlot(
              `$rec_init_${pendingDefs.length}`,
              ityNothing,
              {
                tag: 'iset_ref',
                ref: { tag: 'igvar', idx: fwdPlan.topDefIdx, ty: ityRef(slotElemTy), capturedArity: 0, loc: stmt.l },
                elemTy: slotElemTy,
                val: valIr,
                loc: stmt.l,
              },
              stmt.l
            );
            return step(idx + 1, curCtx, curScope);
          }
          const slotHit = lookupLocal(fwdPlan.name, curCtx)!;
          const setIr: IExpr = {
            tag: 'iset_ref',
            ref: { tag: 'ibvar', idx: slotHit.idx, ty: ityRef(slotElemTy), loc: stmt.l },
            elemTy: slotElemTy,
            val: valIr,
            loc: stmt.l,
          };
          const { iexpr: restIr, ty: restTy } = step(idx + 1, curCtx, curScope);
          return {
            iexpr: { tag: 'iseq', first: setIr, second: restIr, loc: stmt.l },
            ty: restTy,
          };
        }
        if (isTopLevel && moduleExports && curCtx.length === 0 && nm !== null) {
          const tlId = addValSlot(
            nm,
            ityRef(slotElemTy),
            { tag: 'ialloc_ref', elemTy: slotElemTy, init: valIr, loc: stmt.l },
            stmt.l
          );
          const tlRef: GlobalValRef = { kind: 'topref', defIdx: tlId, elemTy: slotElemTy, mutable: false };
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
        const nextCtx: LocalEntry[] = [
          {
            name: nm,
            scheme: { binders: [], bodyTy: slotElemTy },
            refKind: 'forward',
            shadowedInFrame: false,
          },
          ...curCtx,
        ];
        const { iexpr: restIr, ty: restTy } = step(idx + 1, nextCtx, curScope);
        return {
          iexpr: {
            tag: 'ilet',
            ty: ityRef(slotElemTy),
            val: { tag: 'ialloc_ref', elemTy: slotElemTy, init: valIr, loc: stmt.l },
            body: restIr,
            loc: stmt.l,
          },
          ty: restTy,
        };
      }

      if (A.isSLet(stmt)) {
        if (!isTopLevel && idx === stmts.length - 1) {
          throw new StaticTypeError('Block cannot end with a let binding', stmt.l);
        }
        if (A.isSBind(stmt.name)) {
          const fwdPlan = forwardByStmtIdx.get(idx);
          if (fwdPlan !== undefined) {
            const nm = fwdPlan.name;
            let boundTy = A.isABlank(stmt.name.ann)
              ? fwdPlan.elemTy
              : resolveAnn(stmt.name.ann, curScope, level, curCtx, false, true);
            let explicitBinders: IPolyBinder[] = [];
            const contract = pendingContracts.get(nm);
            if (contract !== undefined) {
              pendingContracts.delete(nm);
              explicitBinders = contract.binders;
              if (A.isABlank(stmt.name.ann)) {
                boundTy = contract.ty;
              } else {
                unify(boundTy, contract.ty, stmt.l);
              }
            }
            const slotElemTy = wrapPolyBindersITy(explicitBinders, boundTy);
            unify(fwdPlan.elemTy, slotElemTy, stmt.l);
            const { iexpr: rawValIr, ty: valTy } = inferExpr(
              stmt.value,
              curCtx,
              curScope,
              level + 1,
              hasActiveUVar(boundTy) ? undefined : boundTy
            );
            withDiagContext(`for '${nm}'`, () => constrainSub(valTy, boundTy, stmt.l));
            if (explicitBinders.length > 0 && !isPolySafeIExpr(rawValIr)) {
              throw new StaticTypeError('Polymorphic let binding must be a syntactic value', stmt.l);
            }
            const valIr = wrapIPolyLams(explicitBinders, rawValIr, stmt.l);
            const slotHit = lookupLocal(fwdPlan.name, curCtx)!;
            const setIr: IExpr = {
              tag: 'iset_ref',
              ref: { tag: 'ibvar', idx: slotHit.idx, ty: ityRef(slotElemTy), loc: stmt.l },
              elemTy: slotElemTy,
              val: valIr,
              loc: stmt.l,
            };
            const { iexpr: restIr, ty: restTy } = step(idx + 1, curCtx, curScope);
            return {
              iexpr: { tag: 'iseq', first: setIr, second: restIr, loc: stmt.l },
              ty: restTy,
            };
          }
          const nm = A.isSUnderscore(stmt.name.id) ? null : stmt.name.id.toname();
          const rhsLevel = level + 1;
          let boundTy = resolveAnn(stmt.name.ann, curScope, rhsLevel, curCtx, true, true);
          let explicitBinders: IPolyBinder[] = [];
          if (nm !== null) {
            const contract = pendingContracts.get(nm);
            if (contract !== undefined) {
              pendingContracts.delete(nm);
              explicitBinders = contract.binders;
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
          if (nm !== null) {
            withDiagContext(`for '${nm}'`, () => constrainSub(valTy, boundTy, stmt.l));
          } else {
            constrainSub(valTy, boundTy, stmt.l);
          }
          if (explicitBinders.length > 0 && !isPolySafeIExpr(rawValIr)) {
            throw new StaticTypeError('Polymorphic let binding must be a syntactic value', stmt.l);
          }
          const canGen = explicitBinders.length === 0 && A.isABlank(stmt.name.ann) && isPolySafeIExpr(rawValIr);
          const extraBinders = defaultDirectionalAndGeneralize([boundTy], level, curCtx, canGen);
          const allGenBinders = finalizeBindersAvoids([...explicitBinders, ...extraBinders]);

          const extractDirectLit = (ie0: IExpr): Lit | undefined => {
            if (ie0.tag === 'ilit') return ie0.lit;
            if (ie0.tag === 'iascribe' && ie0.expr.tag === 'ilit') return ie0.expr.lit;
            return undefined;
          };

          if (isTopLevel && moduleExports && curCtx.length === 0 && nm !== null) {
            const rhsCtorOrigin = detectCtorOrigin(stmt.value, curCtx, curScope);
            const unwRhs = unwrapParens(stmt.value);
            if (A.isABlank(stmt.name.ann) && explicitBinders.length === 0) {
              let aliased: GlobalValRef | undefined = undefined;
              if (A.isSId(unwRhs) && !A.isSUnderscore(unwRhs.id)) {
                aliased = curScope.values.get(unwRhs.id.toname());
              } else if (A.isSDot(unwRhs) && A.isSId(unwrapParens(unwRhs.obj))) {
                const mNm = (unwrapParens(unwRhs.obj) as A.SId).id.toname();
                const mExp = curScope.modules.get(mNm);
                if (mExp !== undefined) {
                  aliased = mExp.values.get(unwRhs.field);
                }
              }
              if (aliased !== undefined && (aliased.kind === 'def' || aliased.kind === 'val')) {
                const aliasedWithOrigin: GlobalValRef = rhsCtorOrigin
                  ? { ...aliased, ctorOrigin: rhsCtorOrigin }
                  : aliased;
                const nextScope: ScopeEnv = {
                  values: new Map(curScope.values),
                  types: curScope.types,
                  typeParams: curScope.typeParams,
                  modules: curScope.modules,
                };
                nextScope.values.set(nm, aliasedWithOrigin);
                moduleExports.values.set(nm, aliasedWithOrigin);
                return step(idx + 1, curCtx, nextScope);
              }
            }
            const directLit = extractDirectLit(rawValIr);
            if (directLit !== undefined && allGenBinders.length === 0) {
              const cTy = zonkTy(boundTy, EMPTY_ZONK_STACKS);
              const defIdx = addExactDef(
                nm,
                cTy,
                { tag: 'lit', lit: directLit, loc: stmt.l },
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
            const valIr = wrapIPolyLams(allGenBinders, rawValIr, stmt.l);
            const slotTy = wrapPolyBindersITy(allGenBinders, boundTy);
            const tlId = addValSlot(nm, slotTy, valIr, stmt.l, allGenBinders, boundTy);
            const tlRef: GlobalValRef = {
              kind: 'val',
              defIdx: tlId,
              ty: slotTy,
              scheme: { binders: allGenBinders, bodyTy: boundTy },
              ctorOrigin: rhsCtorOrigin,
            };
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

          const valIr = wrapIPolyLams(allGenBinders, rawValIr, stmt.l);
          const slotTy = wrapPolyBindersITy(allGenBinders, boundTy);
          const nextCtx = [
            {
              name: nm,
              scheme: { binders: allGenBinders, bodyTy: boundTy },
              ctorOrigin: detectCtorOrigin(stmt.value, curCtx, curScope),
              shadowedInFrame: false,
            },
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
          if (isTopLevel && moduleExports && curCtx.length === 0) {
            const rootTupSlot = addValSlot(`$tup_${pendingDefs.length}`, patTy, valIr, stmt.l);
            const nextValues = new Map(curScope.values);
            const bindTopTuplePat = (pat: A.Bind, srcIr: IExpr, srcTy: ITy): void => {
              if (A.isSBind(pat)) {
                if (!A.isSUnderscore(pat.id)) {
                  const nm = pat.id.toname();
                  const sId = addValSlot(nm, srcTy, srcIr, pat.l);
                  const ref: GlobalValRef = {
                    kind: 'val',
                    defIdx: sId,
                    ty: srcTy,
                    scheme: { binders: [], bodyTy: srcTy },
                  };
                  nextValues.set(nm, ref);
                  moduleExports.values.set(nm, ref);
                }
                return;
              }
              if (A.isSTupleBind(pat)) {
                if (pat.asName && A.isSBind(pat.asName) && !A.isSUnderscore(pat.asName.id)) {
                  const asNm = pat.asName.id.toname();
                  const sId = addValSlot(asNm, srcTy, srcIr, pat.asName.l);
                  const ref: GlobalValRef = {
                    kind: 'val',
                    defIdx: sId,
                    ty: srcTy,
                    scheme: { binders: [], bodyTy: srcTy },
                  };
                  nextValues.set(asNm, ref);
                  moduleExports.values.set(asNm, ref);
                }
                const dSrc = deref(srcTy);
                const elemTys: ITy[] =
                  dSrc.tag === 'tuple' && dSrc.elems.length === pat.fields.length
                    ? [...dSrc.elems]
                    : pat.fields.map(() => freshUVar(level));
                const canonTupTy = ityTuple(elemTys);
                if (!(dSrc.tag === 'tuple' && dSrc.elems.length === pat.fields.length)) {
                  unify(srcTy, canonTupTy, pat.l);
                }
                for (let fi = 0; fi < pat.fields.length; fi++) {
                  const fPat = pat.fields[fi];
                  const eTy = elemTys[fi];
                  const projIr: IExpr = {
                    tag: 'ituple_get',
                    tup: srcIr,
                    tupTy: canonTupTy,
                    idx: fi,
                    elemTy: eTy,
                    loc: fPat.l,
                  };
                  if (A.isSTupleBind(fPat)) {
                    const subSlot = addValSlot(`$tup_${pendingDefs.length}`, eTy, projIr, fPat.l);
                    bindTopTuplePat(
                      fPat,
                      { tag: 'igvar', idx: subSlot, ty: eTy, capturedArity: 0, loc: fPat.l },
                      eTy
                    );
                  } else {
                    bindTopTuplePat(fPat, projIr, eTy);
                  }
                }
              }
            };
            bindTopTuplePat(
              stmt.name,
              { tag: 'igvar', idx: rootTupSlot, ty: patTy, capturedArity: 0, loc: stmt.l },
              patTy
            );
            const nextScope: ScopeEnv = {
              values: nextValues,
              types: curScope.types,
              typeParams: curScope.typeParams,
              modules: curScope.modules,
            };
            return step(idx + 1, curCtx, nextScope);
          }
          const ops: DestructOp[] = [];
          const frameNames = new Map<string, boolean>();
          planDestructuringFromSlot(stmt.name, (added) => added, patTy, ops, frameNames);
          const ctxWithTmp: LocalEntry[] = [
            { name: null, scheme: { binders: [], bodyTy: patTy }, shadowedInFrame: false },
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
        if (isQueryRootBlock) {
          if (A.isSCheck(stmt) || A.isSCheckTest(stmt)) {
            throw new StaticTypeError('Type query expects an expression, not a check block', stmt.l);
          }

          const unw = unwrapParens(stmt);
          const primTypes = new Set(['Number', 'String', 'Boolean', 'Nothing', 'Any']);
          if (A.isSId(unw) && !A.isSUnderscore(unw.id)) {
            const nm = unw.id.toname();
            const locHit = lookupLocal(nm, curCtx);
            if (locHit !== undefined) {
              queryState.scheme = locHit.scheme;
            } else {
              const gRef = curScope.values.get(nm);
              if (gRef !== undefined) {
                if (gRef.kind === 'def') queryState.scheme = gRef.scheme;
                else if (gRef.kind === 'val') queryState.scheme = gRef.scheme ?? { binders: [], bodyTy: gRef.ty };
                else queryState.scheme = { binders: [], bodyTy: gRef.elemTy };
              } else if (!lookupBuiltin(nm, contextName)) {
                if (curScope.types.has(nm)) {
                  queryState.typeDef = describeTypeBinding(nm, curScope.types.get(nm));
                  return runDeferredTopChecksAfter(
                    { iexpr: { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc: stmt.l }, ty: ityNothing },
                    curCtx,
                    curScope
                  );
                }
                if (primTypes.has(nm)) {
                  queryState.typeDef = `type ${nm}`;
                  return runDeferredTopChecksAfter(
                    { iexpr: { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc: stmt.l }, ty: ityNothing },
                    curCtx,
                    curScope
                  );
                }
              }
            }
          } else if (A.isSDot(unw)) {
            const modChain = tryResolveModuleExprChain(unwrapParens(unw.obj), curCtx, curScope);
            if (modChain !== undefined) {
              const vRef = modChain.mod.values.get(unw.field);
              if (vRef !== undefined) {
                if (vRef.kind === 'def') queryState.scheme = vRef.scheme;
                else if (vRef.kind === 'val') queryState.scheme = vRef.scheme ?? { binders: [], bodyTy: vRef.ty };
                else queryState.scheme = { binders: [], bodyTy: vRef.elemTy };
              } else if (!modChain.mod.modules.has(unw.field) && modChain.mod.types.has(unw.field)) {
                queryState.typeDef = describeTypeBinding(
                  `${modChain.modName}.${unw.field}`,
                  modChain.mod.types.get(unw.field)
                );
                return runDeferredTopChecksAfter(
                  { iexpr: { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc: stmt.l }, ty: ityNothing },
                  curCtx,
                  curScope
                );
              }
            }
          }

          if (queryState.scheme !== undefined) {
            const lastRes = inferExpr(stmt, curCtx, curScope, level, expectedTy);
            return runDeferredTopChecksAfter(lastRes, curCtx, curScope);
          }

          const qDotStart = deferredDotNodes.length;
          const qExtStart = deferredExtendNodes.length;
          const qBlankStart = pendingBlankAdtFinalizers.length;
          const rhsLevel = level + 1;
          const qRes = inferExpr(stmt, curCtx, curScope, rhsLevel, expectedTy);
          resolveModuleDeferredDotsAndBlankAdts(qDotStart, qBlankStart, qExtStart);
          const canGen = isPolySafeIExpr(qRes.iexpr);
          const genBinders = finalizeBindersAvoids(
            defaultDirectionalAndGeneralize([qRes.ty], level, curCtx, canGen)
          );
          queryState.scheme = { binders: genBinders, bodyTy: qRes.ty };
          const valIr = wrapIPolyLams(genBinders, qRes.iexpr, stmt.l);
          const slotTy = wrapPolyBindersITy(genBinders, qRes.ty);
          const nothingIr: IExpr = { tag: 'ilit', lit: { tag: 'nothing' }, ty: tyNothing, loc: stmt.l };
          return runDeferredTopChecksAfter(
            {
              iexpr: { tag: 'ilet', ty: slotTy, val: valIr, body: nothingIr, loc: stmt.l },
              ty: ityNothing,
            },
            curCtx,
            curScope
          );
        }
        const lastRes = inferExpr(stmt, curCtx, curScope, level, expectedTy);
        if (logTopOutputs && !A.isSCheck(stmt) && !A.isSCheckTest(stmt) && deref(lastRes.ty).tag !== 'nothing') {
          const bLast: IExpr = { tag: 'ibvar', idx: 0, ty: lastRes.ty, loc: stmt.l };
          const appendIr = mkAppendTopOutput({ tag: 'iascribe', expr: bLast, targetTy: ityTop, loc: stmt.l }, stmt.l);
          const loggedRes = {
            iexpr: {
              tag: 'ilet',
              ty: lastRes.ty,
              val: lastRes.iexpr,
              body: { tag: 'iseq', first: appendIr, second: bLast, loc: stmt.l },
              loc: stmt.l,
            } as IExpr,
            ty: lastRes.ty,
          };
          return runDeferredTopChecksAfter(loggedRes, curCtx, curScope);
        }
        return runDeferredTopChecksAfter(lastRes, curCtx, curScope);
      }

      const { iexpr: firstIr, ty: firstTy } = inferExpr(stmt, curCtx, curScope, level);
      let effectiveFirstIr = firstIr;
      if (logTopOutputs && !A.isSCheck(stmt) && !A.isSCheckTest(stmt) && deref(firstTy).tag !== 'nothing') {
        const bFirst: IExpr = { tag: 'ibvar', idx: 0, ty: firstTy, loc: stmt.l };
        const appendIr = mkAppendTopOutput({ tag: 'iascribe', expr: bFirst, targetTy: ityTop, loc: stmt.l }, stmt.l);
        effectiveFirstIr = {
          tag: 'ilet',
          ty: firstTy,
          val: firstIr,
          body: { tag: 'iseq', first: appendIr, second: bFirst, loc: stmt.l },
          loc: stmt.l,
        };
      }
      if (isTopLevel && moduleExports && curCtx.length === 0) {
        addValSlot(`$stmt_${pendingDefs.length}`, firstTy, effectiveFirstIr, stmt.l);
        return step(idx + 1, curCtx, curScope);
      }
      const { iexpr: restIr, ty: restTy } = step(idx + 1, curCtx, curScope);
      return {
        iexpr: { tag: 'iseq', first: effectiveFirstIr, second: restIr, loc: stmt.l },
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

  let rootAdts = new Map<string, number>();
  const priorRepl = opts?.replTurn?.priorScope;
  if (opts?.replTurn) {
    for (let i = 0; i < session.modules.length; i++) {
      const cm = session.modules[i];
      markSessionVisited(cm.key);
      if (cm.key.startsWith('user:')) {
        compiledUserModules.set(cm.key.slice('user:'.length), cm.exports);
      }
    }
  }
  if (priorRepl) {
    for (const [k, v] of priorRepl.values) rootScope.values.set(k, v as GlobalValRef);
    for (const [k, t] of priorRepl.types) rootScope.types.set(k, t as TypeBinding);
    for (const [k, a] of priorRepl.adts) rootAdts.set(k, a);
    for (const [k, m] of priorRepl.modules) rootScope.modules.set(k, m as ModuleExports);
  } else if (customContextImport !== undefined) {
    populateDefaultContextScope(rootScope, customContextImport, program.l);
  } else {
    populateDefaultContextScope(rootScope, program._use?.mod, program.l);
  }

  precompileImportDeps(program.imports, program.l);
  const mainHasChecks = scanAndWarmAstPredeps(program, currentModuleRunChecks, program.l);

  for (let i = 0; i < session.modules.length; i++) {
    const cm = session.modules[i];
    if (!visitedSessionKeys.has(cm.key)) {
      session.truncate(i);
      throw new SessionTruncatedRetry();
    }
  }

  const leafStartSessionCount = session.modules.length;
  const leafBaseAdts = adts.length;
  const leafBaseDefs = pendingDefs.length;
  const prevLeafCheckLogId = checkLogTopLetId;

  const leafUri = opts?.uri ?? 'interactions';
  let leafBuildKey: string | undefined = undefined;
  if (activeStore && !opts?.replTurn && !opts?.queryTailType && typeof opts?.rawSource === 'string') {
    const leafNormOpts = JSON.stringify({
      kind: 'leaf',
      uri: leafUri,
      runChecks: currentModuleRunChecks,
      checks: checksOpt,
      allowShadow: Boolean(opts?.allowShadow),
      noPrelude: Boolean(opts?.noPrelude),
      emitTopLevelOutputs: Boolean(opts?.emitTopLevelOutputs),
      urlFileMode: opts?.urlFileMode ?? 'local-if-present',
    });
    const leafSrcKey = computeModuleSourceKey(activeStore, 'leaf', opts.rawSource, leafNormOpts);
    const leafDepPairs: [string, string][] = session.modules.map((cm) => [
      cm.key,
      ensureModuleSymbolsAndHash(session, cm).ifaceHash,
    ]);
    const leafCsvDigests: string[] = [];
    for (const imp of program.imports) {
      if (
        A.isSImport(imp) &&
        A.isSSpecialImport(imp.file) &&
        (imp.file.kind === 'resource-csv-url' || imp.file.kind === 'resource-csv-file')
      ) {
        const { csvText } = resolveCsvResourceText(imp.file.kind === 'resource-csv-url', imp.file.args, leafUri, imp.l);
        leafCsvDigests.push(sha256Hex(csvText));
      }
    }
    leafBuildKey = computeModuleBuildKey(leafSrcKey, leafDepPairs, leafCsvDigests);
    const cachedLeaf = tryLoadLeafFromStore(
      activeStore,
      session,
      leafUri,
      leafBuildKey,
      leafBaseDefs,
      leafBaseAdts
    );
    if (cachedLeaf !== undefined) {
      const cachedDag: CoreModuleDAG = {
        modules: session.modules.map((cm) => cm.unit),
        leaf: cachedLeaf.unit,
      };
      const cachedCompatIr: LegacyCompatIr = {
        modules: cachedDag.modules,
        leaf: cachedDag.leaf,
        main: cachedLeaf.unit.main!,
        mainTy: cachedLeaf.unit.mainTy!,
      };
      const hasChk =
        cachedLeaf.hasCheckLog ||
        session.modules.some((m) => Boolean((m as any).hasCheckLog || m.checkLogDefIdx !== undefined));
      return {
        dag: cachedDag,
        session,
        program: cachedCompatIr,
        hasCheckLog: hasChk,
      };
    }
  }

  if (currentModuleRunChecks && mainHasChecks) {
    ensureCheckLogRef();
  }
  if (opts?.emitTopLevelOutputs) {
    ensureTopOutputsLogRef();
  }

  const mainLocalDefs: ModuleExports = {
    values: new Map(),
    types: new Map(),
    adts: new Map(),
    modules: new Map(),
  };

  const enforceMainShadow = opts?.allowShadow !== true;
  let rootValOrigins: Map<string, ValueOriginInfo>;
  let rootModOrigins: Map<string, ValueOriginInfo>;
  if (priorRepl) {
    rootValOrigins = new Map(priorRepl.valOrigins);
    rootModOrigins = new Map(priorRepl.modOrigins);
  } else {
    const seeded = seedContextOrigins(rootScope, contextName, isEssentials2020);
    rootValOrigins = seeded.valOrigins;
    rootModOrigins = seeded.modOrigins;
  }

  for (const imp of program.imports) {
    processImportStmt(imp, rootScope, undefined, rootValOrigins, rootModOrigins, enforceMainShadow);
  }
  let postTopValOrigins = rootValOrigins;
  if (enforceMainShadow) {
    postTopValOrigins = checkUserLexicalShadowing(program, rootValOrigins);
  }

  const mainUvStart = allUVars.length;
  const mainKuvStart = allKUVars.length;
  const mainRuvStart = allRUVars.length;
  const mainOvStart = overloadNodes.length;
  const mainDotStart = deferredDotNodes.length;
  const mainExtStart = deferredExtendNodes.length;
  const mainBlankStart = pendingBlankAdtFinalizers.length;

  const topBlock = A.isSBlock(program.block) ? program.block.stmts : [program.block];
  activeFormatTypesMap = rootScope.types;
  const { iexpr: rawMainIExpr, ty: mainITy } = inferBlock(
    program.l,
    topBlock,
    [],
    rootScope,
    0,
    true,
    mainLocalDefs,
    undefined,
    Boolean(opts?.emitTopLevelOutputs),
    Boolean(opts?.queryTailType)
  );

  resolveModuleDeferredDotsAndBlankAdts(mainDotStart, mainBlankStart, mainExtStart);
  const postMainExportDotStart = deferredDotNodes.length;
  const postMainExportExtStart = deferredExtendNodes.length;
  const postMainExportBlankStart = pendingBlankAdtFinalizers.length;
  computeUserModuleExports(program, rootScope, mainLocalDefs);
  resolveModuleDeferredDotsAndBlankAdts(postMainExportDotStart, postMainExportBlankStart, postMainExportExtStart);
  closeModuleInternalUVars(mainUvStart, mainKuvStart, mainRuvStart, mainOvStart, mainITy);

  if (session.modules.length !== leafStartSessionCount) {
    throw new Error('Interleaved module compilation during leaf elaboration');
  }

  function matchClosedTyVars(pat: Ty, actual: Ty, depth: number, solved: (Ty | undefined)[]): void {
    if (pat.tag === 'tvar') {
      const slot = pat.idx - depth;
      if (slot >= 0 && slot < solved.length && solved[slot] === undefined) {
        solved[slot] = actual;
      }
      return;
    }
    if (pat.tag === 'arrow' && actual.tag === 'arrow' && pat.params.length === actual.params.length) {
      for (let i = 0; i < pat.params.length; i++) {
        matchClosedTyVars(pat.params[i], actual.params[i], depth, solved);
      }
      matchClosedTyVars(pat.ret, actual.ret, depth, solved);
      return;
    }
    if (pat.tag === 'data' && actual.tag === 'data' && pat.adtId === actual.adtId && pat.args.length === actual.args.length) {
      for (let i = 0; i < pat.args.length; i++) {
        matchClosedTyVars(pat.args[i].ty, actual.args[i].ty, depth, solved);
      }
      return;
    }
    if (pat.tag === 'tuple' && actual.tag === 'tuple' && pat.elems.length === actual.elems.length) {
      for (let i = 0; i < pat.elems.length; i++) {
        matchClosedTyVars(pat.elems[i], actual.elems[i], depth, solved);
      }
      return;
    }
    if (pat.tag === 'raw-array' && actual.tag === 'raw-array') {
      matchClosedTyVars(pat.ty, actual.ty, depth, solved);
      return;
    }
    if (pat.tag === 'ref' && actual.tag === 'ref') {
      matchClosedTyVars(pat.ty, actual.ty, depth, solved);
      return;
    }
    if (pat.tag === 'forall' && actual.tag === 'forall') {
      matchClosedTyVars(pat.body, actual.body, depth + 1, solved);
    }
  }

  function tryCoercePolyRecordToMono(
    expr: Expr,
    srcRec: Extract<Ty, { tag: 'record' }>,
    expRec: Extract<Ty, { tag: 'record' }>,
    loc?: Loc
  ): Expr | undefined {
    let usedPoly = false;
    const outFields: { name: string; expr: Expr }[] = [];
    for (const ef of expRec.fields) {
      const sf = srcRec.fields.find((x) => x.name === ef.name);
      if (!sf) return undefined;
      let fExpr: Expr = { tag: 'get-field', expr: { tag: 'bvar', idx: 0, loc }, field: ef.name, loc };
      let fTy: Ty = sf.ty;
      if (fTy.tag === 'meth') {
        if (ef.ty.tag === 'meth') return undefined;
        if (!validSelfCheck(srcRec, fTy.selfTy)) return undefined;
        const mParams = fTy.params;
        const mRet = fTy.ret;
        const erasedRecTy = tyRecord([{ name: ef.name, ty: tyArrow(mParams, mRet) }]);
        fExpr = {
          tag: 'get-field',
          expr: { tag: 'sub', expr: { tag: 'bvar', idx: 0, loc }, ty: erasedRecTy, loc },
          field: ef.name,
          loc,
        };
        if (
          mParams.length === 0 &&
          (mRet.tag === 'forall' || mRet.tag === 'forall-key' || mRet.tag === 'forall-row') &&
          !(ef.ty.tag === 'arrow' && ef.ty.params.length === 0 && isSubtype(mRet, ef.ty.ret))
        ) {
          fExpr = { tag: 'app', fn: fExpr, args: [], loc };
          fTy = mRet;
          usedPoly = true;
        } else {
          fTy = tyArrow(mParams, mRet);
        }
      }
      if (fTy.tag === 'forall' && ef.ty.tag !== 'forall') {
        const bodies: Ty[] = [];
        let cur: Ty = fTy;
        while (cur.tag === 'forall') {
          bodies.push(cur.body);
          cur = cur.body;
        }
        const k = bodies.length;
        const solved: (Ty | undefined)[] = new Array(k).fill(undefined);
        matchClosedTyVars(cur, ef.ty, 0, solved);
        let instTy: Ty = fTy;
        for (let i = k - 1; i >= 0; i--) {
          const arg = solved[i] ?? tyBot;
          if (!noSurfaceMeth(arg)) return undefined;
          fExpr = { tag: 'ty-app', expr: fExpr, ty: arg, loc };
          instTy = substTy0(arg, (instTy as Extract<Ty, { tag: 'forall' }>).body);
        }
        fTy = instTy;
        usedPoly = true;
      }
      if (!isSubtype(fTy, ef.ty)) return undefined;
      if (!tyEq(fTy, ef.ty)) {
        fExpr = { tag: 'sub', expr: fExpr, ty: ef.ty, loc };
      }
      outFields.push({ name: ef.name, expr: fExpr });
    }
    if (!usedPoly) return undefined;
    return {
      tag: 'let',
      ty: srcRec,
      val: expr,
      body: { tag: 'record', fields: outFields, loc },
      loc,
    };
  }

  function zonkCoerce(
    expr0: Expr,
    ty0: Ty,
    expected: Ty,
    fallbackLoc?: Loc
  ): Expr {
    let expr = expr0;
    let ty = ty0;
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
      let polySrcExpr = expr;
      let polySrcTy = ty;
      if (polySrcTy.tag === 'mu') {
        const unf = unfoldMu(polySrcTy);
        if (unf.tag === 'record') {
          polySrcExpr = { tag: 'unfold', expr: polySrcExpr, loc };
          polySrcTy = unf;
        }
      }
      if (polySrcTy.tag === 'record') {
        if (expected.tag === 'record') {
          const polyRecCoerced = tryCoercePolyRecordToMono(polySrcExpr, polySrcTy, expected, loc);
          if (polyRecCoerced !== undefined) {
            return polyRecCoerced;
          }
        } else if (
          expected.tag === 'open-rec' &&
          expected.schema.tail.tag === 'closed' &&
          expected.schema.entries.every((e) => e.key.tag === 'lit')
        ) {
          const midRec: Extract<Ty, { tag: 'record' }> = {
            tag: 'record',
            fields: expected.schema.entries.map((e) => ({ name: (e.key as Extract<ColKey, { tag: 'lit' }>).name, ty: e.ty })),
          };
          const polyRecCoerced = tryCoercePolyRecordToMono(polySrcExpr, polySrcTy, midRec, loc);
          if (polyRecCoerced !== undefined) {
            return { tag: 'sub', expr: polyRecCoerced, ty: expected, loc };
          }
        }
      }
      if (!tyEq(ty, expected) && !isSubtype(ty, expected)) {
        throw new StaticTypeError(formatTypeMismatchMsg(expected, ty), loc ?? dummyLoc);
      }
    }
    if (
      ty.tag === 'record' &&
      expected.tag === 'open-rec' &&
      expected.schema.tail.tag === 'closed' &&
      expected.schema.entries.every((e) => e.key.tag === 'lit') &&
      (ty.fields.length > expected.schema.entries.length || !ty.fields.every((f) => noSurfaceMeth(f.ty)))
    ) {
      const midRec = tyRecord(
        expected.schema.entries.map((e) => ({ name: (e.key as Extract<ColKey, { tag: 'lit' }>).name, ty: e.ty }))
      );
      if (!tyEq(ty, midRec) && isSubtype(ty, midRec)) {
        const step1: Expr = expr.tag === 'sub' ? { tag: 'sub', expr: expr.expr, ty: midRec, loc } : { tag: 'sub', expr, ty: midRec, loc };
        return { tag: 'sub', expr: step1, ty: expected, loc };
      }
    }
    if (
      ty.tag === 'open-rec' &&
      expected.tag === 'open-rec' &&
      expected.schema.tail.tag === 'closed' &&
      expected.schema.entries.every((e) => e.key.tag === 'lit') &&
      (ty.schema.tail.tag !== 'closed' || ty.schema.entries.length > expected.schema.entries.length)
    ) {
      const midRec = tyRecord(
        expected.schema.entries.map((e) => ({ name: (e.key as Extract<ColKey, { tag: 'lit' }>).name, ty: e.ty }))
      );
      const step1: Expr = expr.tag === 'sub' ? { tag: 'sub', expr: expr.expr, ty: midRec, loc } : { tag: 'sub', expr, ty: midRec, loc };
      return { tag: 'sub', expr: step1, ty: expected, loc };
    }
    if (expr.tag === 'sub') {
      return { tag: 'sub', expr: expr.expr, ty: expected, loc };
    }
    return { tag: 'sub', expr, ty: expected, loc };
  }

  function zonkCheck(
    ie: IExpr,
    expected: Ty,
    stacks: ZonkStacks,
    valDepth: number,
    activeTopLetCount: number,
    fallbackLoc?: Loc
  ): Expr {
    const { expr, ty } = zonkExpr(ie, stacks, valDepth, activeTopLetCount);
    return zonkCoerce(expr, ty, expected, fallbackLoc);
  }

  function applySelfPolyBindersInZonk(
    baseExpr: Expr,
    basePolyTy: Ty,
    binders: readonly IPolyBinder[],
    stacks: ZonkStacks,
    loc?: Loc
  ): { expr: Expr; ty: Ty } {
    let curExpr = baseExpr;
    let curTy = basePolyTy;
    for (const b of binders) {
      if (b.kind === 'ty') {
        const pos = stacks.ty.indexOf(b.id);
        const cArg = pos >= 0 ? tyVar(pos) : tyTop;
        if (curTy.tag !== 'forall') {
          throw new StaticTypeError('Internal polymorphic self-application mismatch', loc ?? dummyLoc);
        }
        curExpr = { tag: 'ty-app', expr: curExpr, ty: cArg, loc };
        curTy = substTy0(cArg, curTy.body);
      } else if (b.kind === 'key') {
        const pos = stacks.key.indexOf(b.id);
        const cArg = pos >= 0 ? colKeyVar(pos) : colKeyLit(pickDefaultKeyName(b.id, b.avoid));
        if (curTy.tag !== 'forall-key') {
          throw new StaticTypeError('Internal key-polymorphic self-application mismatch', loc ?? dummyLoc);
        }
        curExpr = { tag: 'key-app', expr: curExpr, key: cArg, loc };
        curTy = substKey0(cArg, curTy.body);
      } else {
        const pos = stacks.row.indexOf(b.id);
        const cArg: Schema =
          pos >= 0
            ? { entries: [], tail: { tag: 'rvar', idx: pos }, ordered: false }
            : { entries: [], tail: { tag: 'closed' }, ordered: false };
        if (curTy.tag !== 'forall-row') {
          throw new StaticTypeError('Internal row-polymorphic self-application mismatch', loc ?? dummyLoc);
        }
        curExpr = { tag: 'row-app', expr: curExpr, schema: cArg, loc };
        curTy = substRow0(cArg, curTy.body);
      }
    }
    return { expr: curExpr, ty: curTy };
  }

  function zonkExpr(
    ie: IExpr,
    stacks: ZonkStacks,
    valDepth: number,
    activeTopLetCount: number
  ): { expr: Expr; ty: Ty } {
    switch (ie.tag) {
      case 'iconst':
        return {
          expr: ie.expr,
          ty: shiftAll(stacks.ty.length, stacks.key.length, stacks.row.length, ie.ty),
        };
      case 'ibvar': {
        if (ie.recSelfSig && ie.recSelfSig.binders.length > 0) {
          const polySelfTy = zonkTy(wrapPolyBindersITy(ie.recSelfSig.binders, ie.recSelfSig.bodyTy), stacks);
          return applySelfPolyBindersInZonk(
            { tag: 'bvar', idx: ie.idx, loc: ie.loc },
            polySelfTy,
            ie.recSelfSig.binders,
            stacks,
            ie.loc
          );
        }
        return { expr: { tag: 'bvar', idx: ie.idx, loc: ie.loc }, ty: zonkTy(ie.ty, stacks) };
      }
      case 'igvar': {
        const def = pendingDefs[ie.idx];
        let closedDefTy: Ty;
        if (def.closedTy !== undefined) {
          closedDefTy = def.closedTy;
        } else if (def.slotKind === 'imported') {
          closedDefTy = def.closedTy;
        } else if (def.slotKind === 'def') {
          if (def.kind.tag === 'exact-ir') {
            closedDefTy = def.kind.ty;
          } else {
            const { cBinders, innerStacks } = pushBindersToZonkStacks(def.binders, EMPTY_ZONK_STACKS);
            closedDefTy = wrapPolyBinders(
              cBinders,
              tyArrow(
                def.kind.paramTys.map((p) => zonkTy(p, innerStacks)),
                zonkTy(def.kind.retTy, innerStacks)
              )
            );
          }
          def.closedTy = closedDefTy;
        } else if (def.slotKind === 'val') {
          closedDefTy = zonkTy(def.ty, EMPTY_ZONK_STACKS);
          def.closedTy = closedDefTy;
        } else {
          closedDefTy = tyRef(tyTop);
          def.closedTy = closedDefTy;
        }
        const shiftedDefTy = shiftAll(stacks.ty.length, stacks.key.length, stacks.row.length, closedDefTy);
        const baseGvar: Expr = { tag: 'gvar', idx: ie.idx, loc: ie.loc };
        if (ie.capturedArity === 0 && def.binders.length > 0) {
          return applySelfPolyBindersInZonk(baseGvar, shiftedDefTy, def.binders, stacks, ie.loc);
        }
        return { expr: baseGvar, ty: shiftedDefTy };
      }
      case 'ilit':
        return {
          expr: { tag: 'lit', lit: ie.lit, loc: ie.loc },
          ty: ie.lit.tag === 'str' ? tySingStr(colKeyLit(ie.lit.val)) : ie.ty,
        };
      case 'ilam': {
        const cParams = ie.params.map((p) => zonkTy(p, stacks));
        const cRet = zonkTy(ie.retTy, stacks);
        const cBody = zonkCheck(ie.body, cRet, stacks, valDepth + cParams.length, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'lam', params: cParams, body: cBody, loc: ie.loc },
          ty: tyArrow(cParams, cRet),
        };
      }
      case 'imeth': {
        const cSelf = zonkTy(ie.selfTy, stacks);
        const cParams = ie.params.map((p) => zonkTy(p, stacks));
        const cRet = zonkTy(ie.retTy, stacks);
        const cBody = zonkCheck(ie.body, cRet, stacks, valDepth + cParams.length + 1, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'meth-val', selfTy: cSelf, params: cParams, body: cBody, loc: ie.loc },
          ty: tyMeth(cSelf, cParams, cRet),
        };
      }
      case 'itylam': {
        const nextStacks = pushTyToStacks(ie.paramId, stacks);
        const { expr: cBody, ty: cBodyTy } = zonkExpr(ie.body, nextStacks, valDepth, activeTopLetCount);
        return {
          expr: { tag: 'ty-lam', body: cBody, loc: ie.loc },
          ty: tyForall(cBodyTy),
        };
      }
      case 'ityapp': {
        const { expr: cBase, ty: cBaseTy } = zonkExpr(ie.expr, stacks, valDepth, activeTopLetCount);
        const cArg = zonkTy(ie.argTy, stacks);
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
      case 'ikeylam': {
        const cAvoid = ie.avoid.map((av) => zonkColKey(av, stacks.key));
        const nextStacks = pushKeyToStacks(ie.paramId, cAvoid, stacks);
        const { expr: cBody, ty: cBodyTy } = zonkExpr(ie.body, nextStacks, valDepth, activeTopLetCount);
        return {
          expr: { tag: 'key-lam', avoid: cAvoid, body: cBody, loc: ie.loc },
          ty: tyForallKey(cAvoid, cBodyTy),
        };
      }
      case 'ikeyapp': {
        const { expr: cBase, ty: cBaseTy } = zonkExpr(ie.expr, stacks, valDepth, activeTopLetCount);
        const cKey = zonkColKey(ie.argKey, stacks.key);
        if (cBaseTy.tag !== 'forall-key') {
          throw new StaticTypeError('Internal key application on non-forall-key type', ie.loc ?? dummyLoc);
        }
        for (const av of cBaseTy.avoid) {
          if (!keyApart(cKey, av, stacks.keyAvoids)) {
            throw new StaticCompileError(
              'apartness-violation',
              `Key argument ${cKey.tag === 'lit' ? `'${cKey.name}'` : `K#${cKey.idx}`} violates apartness constraint against ${av.tag === 'lit' ? `'${av.name}'` : `K#${av.idx}`}`,
              ie.loc ?? dummyLoc
            );
          }
        }
        return {
          expr: { tag: 'key-app', expr: cBase, key: cKey, loc: ie.loc },
          ty: substKey0(cKey, cBaseTy.body),
        };
      }
      case 'irowlam': {
        const cAvoid = ie.avoid.map((av) => zonkColKey(av, stacks.key));
        const nextStacks = pushRowToStacks(ie.paramId, cAvoid, stacks);
        const { expr: cBody, ty: cBodyTy } = zonkExpr(ie.body, nextStacks, valDepth, activeTopLetCount);
        return {
          expr: { tag: 'row-lam', avoid: cAvoid, body: cBody, loc: ie.loc },
          ty: tyForallRow(cAvoid, cBodyTy),
        };
      }
      case 'irowapp': {
        const { expr: cBase, ty: cBaseTy } = zonkExpr(ie.expr, stacks, valDepth, activeTopLetCount);
        const cSchema: Schema = { ...zonkSchema(ie.argSchema, stacks), ordered: false };
        if (cBaseTy.tag !== 'forall-row') {
          throw new StaticTypeError('Internal row application on non-forall-row type', ie.loc ?? dummyLoc);
        }
        for (let i = 0; i < cSchema.entries.length; i++) {
          if (!noSurfaceMeth(cSchema.entries[i].ty)) {
            throw new StaticTypeError('Bare method types cannot instantiate row type parameters', ie.loc ?? dummyLoc);
          }
          for (let j = i + 1; j < cSchema.entries.length; j++) {
            if (!keyApart(cSchema.entries[i].key, cSchema.entries[j].key, stacks.keyAvoids)) {
              throw new StaticCompileError(
                'apartness-violation',
                'Duplicate or aliasing keys in row argument schema',
                ie.loc ?? dummyLoc
              );
            }
          }
        }
        if (cSchema.tail.tag === 'slush' && !noSurfaceMeth(cSchema.tail.ty)) {
          throw new StaticTypeError('Bare method types cannot instantiate row type parameters', ie.loc ?? dummyLoc);
        }
        for (const av of cBaseTy.avoid) {
          if (!keyApartFromSchema(av, cSchema, stacks.keyAvoids, stacks.rowAvoids)) {
            throw new StaticCompileError(
              'apartness-violation',
              `Schema argument violates row apartness constraint for column/field ${av.tag === 'lit' ? `'${av.name}'` : `K#${av.idx}`}`,
              ie.loc ?? dummyLoc
            );
          }
        }
        return {
          expr: { tag: 'row-app', expr: cBase, schema: cSchema, loc: ie.loc },
          ty: substRow0(cSchema, cBaseTy.body),
        };
      }
      case 'ifold': {
        const cMu = zonkTy(ie.muTy, stacks);
        const expectedUnfolded = unfoldMu(cMu);
        const cInner = zonkCheck(ie.expr, expectedUnfolded, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'fold', ty: cMu, expr: cInner, loc: ie.loc },
          ty: cMu,
        };
      }
      case 'iunfold': {
        const cMu = zonkTy(ie.muTy, stacks);
        const cInner = zonkCheck(ie.expr, cMu, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'unfold', expr: cInner, loc: ie.loc },
          ty: unfoldMu(cMu),
        };
      }
      case 'ituple': {
        const cElems: Expr[] = [];
        const cElemTys: Ty[] = [];
        for (const e of ie.elems) {
          const { expr: ce, ty: ct } = zonkExpr(e, stacks, valDepth, activeTopLetCount);
          cElems.push(ce);
          cElemTys.push(ct);
        }
        return {
          expr: { tag: 'tuple', elems: cElems, loc: ie.loc },
          ty: tyTuple(cElemTys),
        };
      }
      case 'ituple_get': {
        const cTupExpected = zonkTy(ie.tupTy, stacks);
        const cTup = zonkCheck(ie.tup, cTupExpected, stacks, valDepth, activeTopLetCount, ie.loc);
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
          const { expr: cf, ty: cft } = zonkExpr(f.expr, stacks, valDepth, activeTopLetCount);
          cFields.push({ name: f.name, expr: cf });
          cFieldTys.push({ name: f.name, ty: cft });
        }
        return {
          expr: { tag: 'record', fields: cFields, loc: ie.loc },
          ty: tyRecord(cFieldTys),
        };
      }
      case 'irec_extend': {
        const cBaseExpected = zonkTy(ie.baseTy, stacks);
        const cBase = zonkCheck(ie.base, cBaseExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        const cUpdates: RecordFieldExpr[] = [];
        const cUpdateMap = new Map<string, Ty>();
        for (const u of ie.updates) {
          const { expr: cu, ty: cut } = zonkExpr(u.expr, stacks, valDepth, activeTopLetCount);
          cUpdates.push({ name: u.name, expr: cu });
          cUpdateMap.set(u.name, cut);
        }
        let cBaseFinal: Expr = cBase;
        const lateMeths: string[] = [];
        let synthResTy: Ty;
        if (cBaseExpected.tag === 'record') {
          const candMerged: RecordFieldTy[] = cBaseExpected.fields.map((bf) =>
            cUpdateMap.has(bf.name) ? { name: bf.name, ty: cUpdateMap.get(bf.name)! } : bf
          );
          for (const u of cUpdates) {
            if (!candMerged.some((mf) => mf.name === u.name)) {
              candMerged.push({ name: u.name, ty: cUpdateMap.get(u.name)! });
            }
          }
          const candResTy = tyRecord(candMerged);
          for (const bf of cBaseExpected.fields) {
            if (cUpdateMap.has(bf.name)) continue;
            if (bf.ty.tag === 'meth') {
              if (!validSelfCheck(candResTy, bf.ty.selfTy)) {
                throw new StaticTypeError(
                  `Cannot extend object incompatibly with method '${bf.name}': extended object does not satisfy 'self' type`,
                  ie.loc ?? dummyLoc
                );
              }
              lateMeths.push(bf.name);
            }
          }
          synthResTy = candResTy;
        } else if (cBaseExpected.tag === 'open-rec') {
          const s = cBaseExpected.schema;
          const mergedEntries: SchemaEntry[] = s.entries.map((be) =>
            be.key.tag === 'lit' && cUpdateMap.has(be.key.name)
              ? { key: be.key, ty: cUpdateMap.get(be.key.name)! }
              : be
          );
          for (const u of cUpdates) {
            const uTy = cUpdateMap.get(u.name)!;
            if (!noSurfaceMeth(uTy)) {
              throw new StaticCompileError('type-error', 'Cannot extend an open record with a bare method value', ie.loc ?? dummyLoc);
            }
            if (!mergedEntries.some((me) => me.key.tag === 'lit' && me.key.name === u.name)) {
              const uk = colKeyLit(u.name);
              if (!keyApartFromSchema(uk, s, stacks.keyAvoids, stacks.rowAvoids)) {
                throw new StaticCompileError(
                  'apartness-violation',
                  `Cannot guarantee extended field '${u.name}' is apart from open record tail`,
                  ie.loc ?? dummyLoc
                );
              }
              mergedEntries.push({ key: uk, ty: uTy });
            }
          }
          synthResTy = tyOpenRec({ entries: mergedEntries, tail: s.tail, ordered: false });
        } else {
          throw new StaticCompileError('type-error', 'Record extension requires a record or open-record base', ie.loc ?? dummyLoc);
        }
        return {
          expr: { tag: 'rec-extend', lateMeths, base: cBaseFinal, updates: cUpdates, loc: ie.loc },
          ty: synthResTy,
        };
      }
      case 'iget_field': {
        const { expr: rawRec, ty: rawRecTy } = zonkExpr(ie.expr, stacks, valDepth, activeTopLetCount);
        const cResTy = zonkTy(ie.resTy, stacks);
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
      case 'irow_lit': {
        const cFields: RecordFieldExpr[] = [];
        const cEntries: SchemaEntry[] = [];
        for (const f of ie.fields) {
          const { expr: cf, ty: cft } = zonkExpr(f.expr, stacks, valDepth, activeTopLetCount);
          if (!noSurfaceMeth(cft)) {
            throw new StaticCompileError('type-error', 'Bare method values cannot be stored directly in table rows', ie.loc ?? dummyLoc);
          }
          cFields.push({ name: f.name, expr: cf });
          cEntries.push({ key: colKeyLit(f.name), ty: cft });
        }
        return {
          expr: { tag: 'row-lit', fields: cFields, loc: ie.loc },
          ty: tyRow({ entries: cEntries, tail: { tag: 'closed' }, ordered: false }),
        };
      }
      case 'irow_get': {
        const cColExpected = zonkTy(ie.colTy, stacks);
        const cCol = zonkCheck(ie.col, cColExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        const cResTy = zonkTy(ie.resTy, stacks);
        if (ie.slushJoinTy !== undefined) {
          const cJoin = zonkTy(ie.slushJoinTy, stacks);
          const slushRowTy = tyRow({ entries: [], tail: { tag: 'slush', ty: cJoin }, ordered: false });
          const cRow = zonkCheck(ie.row, slushRowTy, stacks, valDepth, activeTopLetCount, ie.loc);
          return {
            expr: { tag: 'row-get', row: cRow, col: cCol, loc: ie.loc },
            ty: cJoin,
          };
        }
        const cRowExpected = zonkTy(ie.rowTy, stacks);
        const cRow = zonkCheck(ie.row, cRowExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'row-get', row: cRow, col: cCol, loc: ie.loc },
          ty: cResTy,
        };
      }
      case 'irow_get_opt': {
        const cRowExpected = zonkTy(ie.rowTy, stacks);
        const cRow = zonkCheck(ie.row, cRowExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        const cColSlotTy = ie.knownColTy !== undefined ? zonkTy(ie.knownColTy, stacks) : tyStr;
        const cColInR0 = zonkCheck(shiftIExprBvars(ie.col, 1, 0), cColSlotTy, stacks, valDepth + 1, activeTopLetCount, ie.loc);
        const cJoin = zonkTy(ie.elemJoinTy, stacks);
        const optMeta = adts[ie.optAdtId];
        const noneVarIdx = optMeta.variants.findIndex((v) => v.name === 'none');
        const someVarIdx = optMeta.variants.findIndex((v) => v.name === 'some');
        const optResTy = tyData(
          ie.optAdtId,
          optMeta.variances.map((vr) => ({ variance: vr, ty: cJoin }))
        );
        const bvarR0: Expr = { tag: 'bvar', idx: 1, loc: ie.loc };
        const bvarK0: Expr = { tag: 'bvar', idx: 0, loc: ie.loc };
        const hasColArg: Expr = tyEq(cColSlotTy, tyStr)
          ? bvarK0
          : { tag: 'sub', expr: bvarK0, ty: tyStr, loc: ie.loc };
        let rowForGet: Expr;
        if (ie.knownColTy !== undefined) {
          rowForGet = bvarR0;
        } else {
          const slushRowTy = tyRow({ entries: [], tail: { tag: 'slush', ty: cJoin }, ordered: false });
          rowForGet = tyEq(cRowExpected, slushRowTy)
            ? bvarR0
            : { tag: 'sub', expr: bvarR0, ty: slushRowTy, loc: ie.loc };
        }
        const ifExpr: Expr = {
          tag: 'if',
          cond: { tag: 'row-has', row: bvarR0, col: hasColArg, loc: ie.loc },
          thenBranch: {
            tag: 'adt-ctor',
            adtId: ie.optAdtId,
            varIdx: someVarIdx,
            tyArgs: [cJoin],
            args: [{ tag: 'row-get', row: rowForGet, col: bvarK0, loc: ie.loc }],
            loc: ie.loc,
          },
          elseBranch: {
            tag: 'adt-ctor',
            adtId: ie.optAdtId,
            varIdx: noneVarIdx,
            tyArgs: [cJoin],
            allocId: 0,
            args: [],
            loc: ie.loc,
          },
          loc: ie.loc,
        };
        return {
          expr: {
            tag: 'let',
            ty: cRowExpected,
            val: cRow,
            body: {
              tag: 'let',
              ty: cColSlotTy,
              val: cColInR0,
              body: ifExpr,
              loc: ie.loc,
            },
            loc: ie.loc,
          },
          ty: optResTy,
        };
      }
      case 'itable_lit': {
        const cColTys = ie.colTys.map((t) => zonkTy(t, stacks));
        for (const ct of cColTys) {
          if (!noSurfaceMeth(ct)) {
            throw new StaticCompileError('type-error', 'Bare method values cannot be stored directly in table columns', ie.loc ?? dummyLoc);
          }
        }
        const cRows: Expr[][] = ie.rows.map((r) =>
          r.map((cell, cIdx) => zonkCheck(cell, cColTys[cIdx], stacks, valDepth, activeTopLetCount, ie.loc))
        );
        const cEntries: SchemaEntry[] = ie.cols.map((c, idx) => ({ key: colKeyLit(c), ty: cColTys[idx] }));
        return {
          expr: { tag: 'table-lit', cols: ie.cols, colTys: cColTys, rows: cRows, loc: ie.loc },
          ty: tyTable({ entries: cEntries, tail: { tag: 'closed' }, ordered: true }),
        };
      }
      case 'itable_row': {
        const cTblExpected = zonkTy(ie.tblTy, stacks);
        if (
          cTblExpected.tag !== 'table' ||
          !cTblExpected.schema.ordered ||
          cTblExpected.schema.tail.tag !== 'closed'
        ) {
          throw new StaticCompileError(
            'unordered-table-row',
            '.row(...) requires an OrderedTable with a closed static column order',
            ie.loc ?? dummyLoc
          );
        }
        const cTbl = zonkCheck(ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        const entries = cTblExpected.schema.entries;
        if (ie.args.length !== entries.length) {
          throw new StaticCompileError(
            'row-arity-mismatch',
            `Expected ${entries.length} column value(s) in .row(...), got ${ie.args.length}`,
            ie.loc ?? dummyLoc
          );
        }
        const cArgs = ie.args.map((a, i) =>
          zonkCheck(a, entries[i].ty, stacks, valDepth, activeTopLetCount, ie.loc)
        );
        return {
          expr: { tag: 'table-row', tbl: cTbl, args: cArgs, loc: ie.loc },
          ty: tyRow({ ...cTblExpected.schema, ordered: false }),
        };
      }
      case 'itable_empty': {
        const cTblExpected = zonkTy(ie.tblTy, stacks);
        const cTbl = zonkCheck(ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'table-empty', tbl: cTbl, loc: ie.loc },
          ty: cTblExpected,
        };
      }
      case 'itable_empty_from_row': {
        const cRowExpected = zonkTy(ie.rowTy, stacks);
        const cRow = zonkCheck(ie.row, cRowExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        const resTy =
          cRowExpected.tag === 'row'
            ? tyTable({ ...cRowExpected.schema, ordered: false })
            : zonkTy(ie.resTy, stacks);
        return {
          expr: { tag: 'table-empty-from-row', row: cRow, loc: ie.loc },
          ty: resTy,
        };
      }
      case 'itable_len': {
        const cTblExpected = zonkTy(ie.tblTy, stacks);
        const cTbl = zonkCheck(ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'table-len', tbl: cTbl, loc: ie.loc },
          ty: tyNum,
        };
      }
      case 'itable_row_n': {
        const cTblExpected = zonkTy(ie.tblTy, stacks);
        const cTbl = zonkCheck(ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        const cIdx = zonkCheck(ie.idx, tyNum, stacks, valDepth, activeTopLetCount, ie.loc);
        const resTy =
          cTblExpected.tag === 'table'
            ? tyRow({ ...cTblExpected.schema, ordered: false })
            : zonkTy(ie.resTy, stacks);
        return {
          expr: { tag: 'table-row-n', tbl: cTbl, idx: cIdx, loc: ie.loc },
          ty: resTy,
        };
      }
      case 'itable_add_row': {
        const cTblExpected = zonkTy(ie.tblTy, stacks);
        const cRowExpected = zonkTy(ie.expectedRowTy, stacks);
        const cTbl = zonkCheck(ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        const cRow = zonkCheck(ie.row, cRowExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'table-add-row', tbl: cTbl, row: cRow, loc: ie.loc },
          ty: cTblExpected,
        };
      }
      case 'itable_stack': {
        const cT1Init = zonkTy(ie.t1Ty, stacks);
        let effTblTy = cT1Init;
        if (cT1Init.tag === 'table' && cT1Init.schema.ordered) {
          const { ty: t2RawTy } = zonkExpr(ie.t2, stacks, valDepth, activeTopLetCount);
          if (!isSubtype(t2RawTy, cT1Init)) {
            effTblTy = tyTable({ ...cT1Init.schema, ordered: false });
          }
        }
        const cT1 = zonkCheck(ie.t1, effTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
        const cT2 = zonkCheck(ie.t2, effTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'table-stack', t1: cT1, t2: cT2, loc: ie.loc },
          ty: effTblTy,
        };
      }
      case 'itable_hconcat': {
        if (ie.slushJoinTy !== undefined) {
          const cJoin = zonkTy(ie.slushJoinTy, stacks);
          const slushTblTy = tyTable({ entries: [], tail: { tag: 'slush', ty: cJoin }, ordered: false });
          const cT1Ty = ie.slushKeepEntries ? zonkTy(ie.resTy, stacks) : slushTblTy;
          const cT1 = zonkCheck(ie.t1, cT1Ty, stacks, valDepth, activeTopLetCount, ie.loc);
          const cT2 = zonkCheck(ie.t2, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          return {
            expr: { tag: 'table-hconcat', t1: cT1, t2: cT2, loc: ie.loc },
            ty: cT1Ty,
          };
        }
        const cT1Expected = zonkTy(ie.t1Ty, stacks);
        const cT2Expected = zonkTy(ie.t2Ty, stacks);
        const cResTy = zonkTy(ie.resTy, stacks);
        if (cT1Expected.tag === 'table' && cT2Expected.tag === 'table') {
          for (const e2 of cT2Expected.schema.entries) {
            if (!keyApartFromSchema(e2.key, cT1Expected.schema, stacks.keyAvoids, stacks.rowAvoids)) {
              throw new StaticCompileError(
                'apartness-violation',
                `Duplicate or aliasing column ${e2.key.tag === 'lit' ? `'${e2.key.name}'` : `K#${e2.key.idx}`} when extending table`,
                ie.loc ?? dummyLoc
              );
            }
          }
        }
        const cT1 = zonkCheck(ie.t1, cT1Expected, stacks, valDepth, activeTopLetCount, ie.loc);
        const cT2 = zonkCheck(ie.t2, cT2Expected, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'table-hconcat', t1: cT1, t2: cT2, loc: ie.loc },
          ty: cResTy,
        };
      }
      case 'itable_replace_col': {
        if (ie.slushJoinTy !== undefined) {
          const cJoin = zonkTy(ie.slushJoinTy, stacks);
          const slushTblTy = tyTable({ entries: [], tail: { tag: 'slush', ty: cJoin }, ordered: false });
          const cTbl = zonkCheck(ie.tbl, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cCol = zonkCheck(ie.col, tyStr, stacks, valDepth, activeTopLetCount, ie.loc);
          const cVals = zonkCheck(ie.valsTbl, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          return {
            expr: { tag: 'table-replace-col', tbl: cTbl, col: cCol, valsTbl: cVals, loc: ie.loc },
            ty: slushTblTy,
          };
        }
        const cTblExpected = zonkTy(ie.tblTy, stacks);
        const cColExpected = zonkTy(ie.colTy, stacks);
        const cValsExpected = zonkTy(ie.valsTblTy, stacks);
        const cResTy = zonkTy(ie.resTy, stacks);
        const cTbl = zonkCheck(ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        const cCol = zonkCheck(ie.col, cColExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        const cVals = zonkCheck(ie.valsTbl, cValsExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'table-replace-col', tbl: cTbl, col: cCol, valsTbl: cVals, loc: ie.loc },
          ty: cResTy,
        };
      }
      case 'itable_drop': {
        if (ie.slushJoinTy !== undefined) {
          const cJoin = zonkTy(ie.slushJoinTy, stacks);
          const slushTblTy = tyTable({ entries: [], tail: { tag: 'slush', ty: cJoin }, ordered: false });
          const cTbl = zonkCheck(ie.tbl, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cCol = zonkCheck(ie.col, tyStr, stacks, valDepth, activeTopLetCount, ie.loc);
          return {
            expr: { tag: 'table-drop', tbl: cTbl, col: cCol, loc: ie.loc },
            ty: slushTblTy,
          };
        }
        const cTblExpected = zonkTy(ie.tblTy, stacks);
        const cColExpected = zonkTy(ie.colTy, stacks);
        const cResTy = zonkTy(ie.resTy, stacks);
        const cTbl = zonkCheck(ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        const cCol = zonkCheck(ie.col, cColExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'table-drop', tbl: cTbl, col: cCol, loc: ie.loc },
          ty: cResTy,
        };
      }
      case 'itable_rename': {
        if (ie.slushJoinTy !== undefined) {
          const cJoin = zonkTy(ie.slushJoinTy, stacks);
          const slushTblTy = tyTable({ entries: [], tail: { tag: 'slush', ty: cJoin }, ordered: false });
          const cTbl = zonkCheck(ie.tbl, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
          const cOld = zonkCheck(ie.oldCol, tyStr, stacks, valDepth, activeTopLetCount, ie.loc);
          const cNew = zonkCheck(ie.newCol, tyStr, stacks, valDepth, activeTopLetCount, ie.loc);
          return {
            expr: { tag: 'table-rename', tbl: cTbl, oldCol: cOld, newCol: cNew, loc: ie.loc },
            ty: slushTblTy,
          };
        }
        const cTblExpected = zonkTy(ie.tblTy, stacks);
        const cOldExpected = zonkTy(ie.oldColTy, stacks);
        const cNewExpected = zonkTy(ie.newColTy, stacks);
        const cResTy = zonkTy(ie.resTy, stacks);
        if (cTblExpected.tag === 'table' && cNewExpected.tag === 'sing-str') {
          if (!keyApartFromSchema(cNewExpected.key, cTblExpected.schema, stacks.keyAvoids, stacks.rowAvoids)) {
            throw new StaticCompileError(
              'apartness-violation',
              `Target column ${cNewExpected.key.tag === 'lit' ? `'${cNewExpected.key.name}'` : `K#${cNewExpected.key.idx}`} already exists or aliases in Table.rename-column`,
              ie.loc ?? dummyLoc
            );
          }
        }
        const cTbl = zonkCheck(ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        const cOld = zonkCheck(ie.oldCol, cOldExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        const cNew = zonkCheck(ie.newCol, cNewExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'table-rename', tbl: cTbl, oldCol: cOld, newCol: cNew, loc: ie.loc },
          ty: cResTy,
        };
      }
      case 'itable_select': {
        const cTblExpected = zonkTy(ie.tblTy, stacks);
        const cColExpected = ie.colTys.map((t) => zonkTy(t, stacks));
        const cResTy = zonkTy(ie.resTy, stacks);
        for (let i = 0; i < cColExpected.length; i++) {
          const ci = cColExpected[i];
          if (ci.tag === 'sing-str') {
            for (let j = i + 1; j < cColExpected.length; j++) {
              const cj = cColExpected[j];
              if (cj.tag === 'sing-str' && !keyApart(ci.key, cj.key, stacks.keyAvoids)) {
                throw new StaticCompileError(
                  'duplicate-column',
                  `Duplicate or aliasing selected column ${ci.key.tag === 'lit' ? `'${ci.key.name}'` : `K#${ci.key.idx}`}`,
                  ie.loc ?? dummyLoc
                );
              }
            }
          }
        }
        const cTbl = zonkCheck(ie.tbl, cTblExpected, stacks, valDepth, activeTopLetCount, ie.loc);
        const cCols = ie.cols.map((c, idx) =>
          zonkCheck(c, cColExpected[idx], stacks, valDepth, activeTopLetCount, ie.loc)
        );
        return {
          expr: { tag: 'table-select', tbl: cTbl, cols: cCols, loc: ie.loc },
          ty: cResTy,
        };
      }
      case 'itable_helper': {
        const op = ie.op;
        const cResTy = zonkTy(ie.resTy, stacks);
        switch (op.kind) {
          case 'row-col-names': {
            const cRowTy = zonkTy(op.rowTy, stacks);
            const cRow = zonkCheck(op.row, cRowTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildRowColNamesFn(cRowTy, op.listAdtId, ie.loc);
            return {
              expr: { tag: 'app', fn, args: [cRow], loc: ie.loc },
              ty: cResTy,
            };
          }
          case 'tbl-col-names': {
            const cTblTy = zonkTy(op.tblTy, stacks);
            const cTbl = zonkCheck(op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildTableColNamesFn(cTblTy, op.listAdtId, ie.loc);
            return {
              expr: { tag: 'app', fn, args: [cTbl], loc: ie.loc },
              ty: cResTy,
            };
          }
          case 'tbl-all-rows': {
            const cTblTy = zonkTy(op.tblTy, stacks);
            const cRowTy = zonkTy(op.rowTy, stacks);
            const cTbl = zonkCheck(op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildTableAllRowsFn(cTblTy, cRowTy, op.listAdtId, ie.loc);
            return {
              expr: { tag: 'app', fn, args: [cTbl], loc: ie.loc },
              ty: cResTy,
            };
          }
          case 'tbl-extract-col': {
            const cTblTy = zonkTy(op.tblTy, stacks);
            const cColArgTy = zonkTy(op.colArgTy, stacks);
            const cElemTy = zonkTy(op.elemTy, stacks);
            const cTbl = zonkCheck(op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cCol = zonkCheck(op.col, cColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildTableExtractColFn(cTblTy, cColArgTy, cElemTy, op.listAdtId, ie.loc);
            return {
              expr: { tag: 'app', fn, args: [cTbl, cCol], loc: ie.loc },
              ty: cResTy,
            };
          }
          case 'tbl-col-n': {
            const cElemTy = zonkTy(op.elemTy, stacks);
            const slushTblTy = tyTable({ entries: [], tail: { tag: 'slush', ty: cElemTy }, ordered: false });
            const cTbl = zonkCheck(op.tbl, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cIdx = zonkCheck(op.colIdx, tyNum, stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildTableColNFn(slushTblTy, cElemTy, op.listAdtId, ie.loc);
            return {
              expr: { tag: 'app', fn, args: [cTbl, cIdx], loc: ie.loc },
              ty: cResTy,
            };
          }
          case 'tbl-all-columns': {
            const cElemTy = zonkTy(op.elemTy, stacks);
            const slushTblTy = tyTable({ entries: [], tail: { tag: 'slush', ty: cElemTy }, ordered: false });
            const cTbl = zonkCheck(op.tbl, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildTableAllColumnsFn(slushTblTy, cElemTy, op.listAdtId, ie.loc);
            return {
              expr: { tag: 'app', fn, args: [cTbl], loc: ie.loc },
              ty: cResTy,
            };
          }
          case 'tbl-filter': {
            const cTblTy = zonkTy(op.tblTy, stacks);
            const cRowTy = zonkTy(op.rowTy, stacks);
            const unorderedRowTy =
              cTblTy.tag === 'table'
                ? tyRow({ ...cTblTy.schema, ordered: false })
                : cRowTy;
            const cTbl = zonkCheck(op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cPred = zonkCheck(op.pred, tyArrow([cRowTy], tyBool), stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildTableFilterFn(cTblTy, cRowTy, unorderedRowTy, ie.loc);
            return {
              expr: { tag: 'app', fn, args: [cTbl, cPred], loc: ie.loc },
              ty: cResTy,
            };
          }
          case 'tbl-filter-by': {
            const cTblTy = zonkTy(op.tblTy, stacks);
            const cColArgTy = zonkTy(op.colArgTy, stacks);
            const cCellTy = zonkTy(op.cellTy, stacks);
            const cellTblTy =
              cColArgTy.tag === 'sing-str'
                ? cTblTy
                : tyTable({ entries: [], tail: { tag: 'slush', ty: cCellTy }, ordered: false });
            const unorderedRowTy =
              cTblTy.tag === 'table'
                ? tyRow({ ...cTblTy.schema, ordered: false })
                : tyRow({ entries: [], tail: { tag: 'slush', ty: cCellTy }, ordered: false });
            const cTbl = zonkCheck(op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cCol = zonkCheck(op.col, cColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cPred = zonkCheck(op.pred, tyArrow([cCellTy], tyBool), stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildTableFilterByFn(cTblTy, cellTblTy, unorderedRowTy, cColArgTy, cCellTy, ie.loc);
            return {
              expr: { tag: 'app', fn, args: [cTbl, cCol, cPred], loc: ie.loc },
              ty: cResTy,
            };
          }
          case 'build-col-vals': {
            const cTblTy = zonkTy(op.tblTy, stacks);
            const cRowTy = zonkTy(op.rowTy, stacks);
            const cColArgTy = zonkTy(op.colArgTy, stacks);
            const cValTy = zonkTy(op.valTy, stacks);
            if (!noSurfaceMeth(cValTy)) {
              throw new StaticCompileError('type-error', 'Bare method values cannot be stored in table columns', ie.loc ?? dummyLoc);
            }
            const cOneColTblTy = zonkTy(op.oneColTblTy, stacks);
            const oneColUnorderedRowTy =
              cOneColTblTy.tag === 'table'
                ? tyRow({ ...cOneColTblTy.schema, ordered: false })
                : tyRow({ entries: [], tail: { tag: 'slush', ty: cValTy }, ordered: false });
            const cTbl = zonkCheck(op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cCol = zonkCheck(op.col, cColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cFn = zonkCheck(op.fn, tyArrow([cRowTy], cValTy), stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildColValsTableFn(cTblTy, cRowTy, cColArgTy, cValTy, cOneColTblTy, oneColUnorderedRowTy, ie.loc);
            return {
              expr: { tag: 'app', fn, args: [cTbl, cCol, cFn], loc: ie.loc },
              ty: cResTy,
            };
          }
          case 'transform-col-vals': {
            const cTblTy = zonkTy(op.tblTy, stacks);
            const cColArgTy = zonkTy(op.colArgTy, stacks);
            const cOldTy = zonkTy(op.oldTy, stacks);
            const cNewTy = zonkTy(op.newTy, stacks);
            if (!noSurfaceMeth(cNewTy)) {
              throw new StaticCompileError('type-error', 'Bare method values cannot be stored in table columns', ie.loc ?? dummyLoc);
            }
            const cOneColTblTy = zonkTy(op.oneColTblTy, stacks);
            const oneColUnorderedRowTy =
              cOneColTblTy.tag === 'table'
                ? tyRow({ ...cOneColTblTy.schema, ordered: false })
                : tyRow({ entries: [], tail: { tag: 'slush', ty: cNewTy }, ordered: false });
            const cTbl = zonkCheck(op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cCol = zonkCheck(op.col, cColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cFn = zonkCheck(op.fn, tyArrow([cOldTy], cNewTy), stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildTransformColValsFn(cTblTy, cColArgTy, cOldTy, cNewTy, cOneColTblTy, oneColUnorderedRowTy, ie.loc);
            return {
              expr: { tag: 'app', fn, args: [cTbl, cCol, cFn], loc: ie.loc },
              ty: cResTy,
            };
          }
          case 'one-col-from-list': {
            const cColArgTy = zonkTy(op.colArgTy, stacks);
            const cValTy = zonkTy(op.valTy, stacks);
            if (!noSurfaceMeth(cValTy)) {
              throw new StaticCompileError('type-error', 'Bare method values cannot be stored in table columns', ie.loc ?? dummyLoc);
            }
            const cOneColTblTy = zonkTy(op.oneColTblTy, stacks);
            const oneColUnorderedRowTy =
              cOneColTblTy.tag === 'table'
                ? tyRow({ ...cOneColTblTy.schema, ordered: false })
                : tyRow({ entries: [], tail: { tag: 'slush', ty: cValTy }, ordered: false });
            const lstExpectedTy = tyData(op.listAdtId, [{ variance: 'cov', ty: cValTy }]);
            const cCol = zonkCheck(op.col, cColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cLst = zonkCheck(op.lst, lstExpectedTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildOneColTableFromListFn(cColArgTy, cValTy, op.listAdtId, cOneColTblTy, oneColUnorderedRowTy, ie.loc);
            return {
              expr: { tag: 'app', fn, args: [cCol, cLst], loc: ie.loc },
              ty: cResTy,
            };
          }
          case 'reducer-vals': {
            const cTblTy = zonkTy(op.tblTy, stacks);
            const cSrcColArgTy = zonkTy(op.srcColArgTy, stacks);
            const cOutColArgTy = zonkTy(op.outColArgTy, stacks);
            const cInTy = zonkTy(op.inTy, stacks);
            const cAccTy = zonkTy(op.accTy, stacks);
            const cOutTy = zonkTy(op.outTy, stacks);
            if (!noSurfaceMeth(cOutTy)) {
              throw new StaticCompileError('type-error', 'Bare method values cannot be stored in table columns', ie.loc ?? dummyLoc);
            }
            const cOneColTblTy = zonkTy(op.oneColTblTy, stacks);
            const oneColUnorderedRowTy =
              cOneColTblTy.tag === 'table'
                ? tyRow({ ...cOneColTblTy.schema, ordered: false })
                : tyRow({ entries: [], tail: { tag: 'slush', ty: cOutTy }, ordered: false });
            const pairTy = tyTuple([cAccTy, cOutTy]);
            const cTbl = zonkCheck(op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cSrcCol = zonkCheck(op.srcCol, cSrcColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cOutCol = zonkCheck(op.outCol, cOutColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cOneFn = zonkCheck(op.oneFn, tyArrow([cInTy], pairTy), stacks, valDepth, activeTopLetCount, ie.loc);
            const cRedFn = zonkCheck(op.redFn, tyArrow([cAccTy, cInTy], pairTy), stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildReducerValsTableFn(
              cTblTy,
              cSrcColArgTy,
              cOutColArgTy,
              cInTy,
              cAccTy,
              cOutTy,
              cOneColTblTy,
              oneColUnorderedRowTy,
              ie.loc
            );
            return {
              expr: { tag: 'app', fn, args: [cTbl, cSrcCol, cOutCol, cOneFn, cRedFn], loc: ie.loc },
              ty: cResTy,
            };
          }
          case 'tbl-reduce': {
            const cTblTy = zonkTy(op.tblTy, stacks);
            const cColArgTy = zonkTy(op.colArgTy, stacks);
            const cInTy = zonkTy(op.inTy, stacks);
            const cAccTy = zonkTy(op.accTy, stacks);
            const cOutTy = zonkTy(op.outTy, stacks);
            const pairTy = tyTuple([cAccTy, cOutTy]);
            const cTbl = zonkCheck(op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cCol = zonkCheck(op.col, cColArgTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cOneFn = zonkCheck(op.oneFn, tyArrow([cInTy], pairTy), stacks, valDepth, activeTopLetCount, ie.loc);
            const cRedFn = zonkCheck(op.redFn, tyArrow([cAccTy, cInTy], pairTy), stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildTableReduceFn(cTblTy, cColArgTy, cInTy, cAccTy, cOutTy, ie.loc);
            return {
              expr: { tag: 'app', fn, args: [cTbl, cCol, cOneFn, cRedFn], loc: ie.loc },
              ty: cResTy,
            };
          }
          case 'tbl-merge-sort': {
            const cTblTy = zonkTy(op.tblTy, stacks);
            const unorderedRowTy =
              cTblTy.tag === 'table'
                ? tyRow({ ...cTblTy.schema, ordered: false })
                : tyRow({ entries: [], tail: { tag: 'slush', ty: tyTop }, ordered: false });
            const cTbl = zonkCheck(op.tbl, cTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cCmp = zonkCheck(op.cmp, tyArrow([tyNum, tyNum], tyBool), stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildTableMergeSortFn(cTblTy, unorderedRowTy, op.listAdtId, ie.loc);
            return {
              expr: { tag: 'app', fn, args: [cTbl, cCmp], loc: ie.loc },
              ty: cResTy,
            };
          }
          case 'dyn-select-cols': {
            const cElemTy = zonkTy(op.elemTy, stacks);
            const slushTblTy = tyTable({ entries: [], tail: { tag: 'slush', ty: cElemTy }, ordered: false });
            const strListTy = tyData(op.listAdtId, [{ variance: 'cov', ty: tyStr }]);
            const cTbl = zonkCheck(op.tbl, slushTblTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cCols = zonkCheck(op.cols, strListTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildDynamicSelectColumnsFn(slushTblTy, cElemTy, op.listAdtId, ie.loc);
            return {
              expr: { tag: 'app', fn, args: [cTbl, cCols], loc: ie.loc },
              ty: cResTy,
            };
          }
          case 'load-col-from-contents': {
            const cCellTy = zonkTy(op.cellTy, stacks);
            const cColTy = zonkTy(op.colTy, stacks);
            if (!noSurfaceMeth(cColTy)) {
              throw new StaticCompileError('type-error', 'Bare method values cannot be stored in table columns', ie.loc ?? dummyLoc);
            }
            const cOneColTblTy = zonkTy(op.oneColTblTy, stacks);
            const oneColUnorderedRowTy =
              cOneColTblTy.tag === 'table'
                ? tyRow({ ...cOneColTblTy.schema, ordered: false })
                : tyRow({ entries: [{ key: colKeyLit(op.colName), ty: cColTy }], tail: { tag: 'closed' }, ordered: false });
            const cellListTy = tyData(op.listAdtId, [{ variance: 'cov', ty: cCellTy }]);
            const rowsListTy = tyData(op.listAdtId, [{ variance: 'cov', ty: cellListTy }]);
            const sanExpected = tyArrow([cCellTy, tyStr, tyNum], cColTy);
            const cRows = zonkCheck(op.contents, rowsListTy, stacks, valDepth, activeTopLetCount, ie.loc);
            const cSan = zonkCheck(op.san, sanExpected, stacks, valDepth, activeTopLetCount, ie.loc);
            const fn = buildSanitizedColFromContentsFn(
              cCellTy,
              op.colName,
              op.colIdx,
              cColTy,
              op.listAdtId,
              cOneColTblTy,
              oneColUnorderedRowTy,
              ie.loc
            );
            return {
              expr: { tag: 'app', fn, args: [cRows, cSan], loc: ie.loc },
              ty: cResTy,
            };
          }
        }
      }
      case 'iadt_ctor': {
        const cTyArgs = ie.tyArgs.map((t) => zonkTy(t, stacks));
        for (const ta of cTyArgs) {
          if (!noSurfaceMeth(ta)) {
            throw new StaticTypeError('Bare method types cannot instantiate ADT type parameters', ie.loc ?? dummyLoc);
          }
        }
        const vd = adts[ie.adtId].variants[ie.varIdx];
        const expectedFieldTys = vd.fields.map((f) => substTyList(cTyArgs, f.ty));
        const cArgs = ie.args.map((a, idx) =>
          zonkCheck(a, expectedFieldTys[idx], stacks, valDepth, activeTopLetCount, ie.loc)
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
        const cTyArgs = ie.tyArgs.map((t) => zonkTy(t, stacks));
        for (const ta of cTyArgs) {
          if (!noSurfaceMeth(ta)) {
            throw new StaticTypeError('Bare method types cannot instantiate ADT type parameters', ie.loc ?? dummyLoc);
          }
        }
        const cScrutTy = tyData(
          ie.adtId,
          adts[ie.adtId].variances.map((vr, idx) => ({ variance: vr, ty: cTyArgs[idx] }))
        );
        const cScrut = zonkCheck(ie.scrut, cScrutTy, stacks, valDepth, activeTopLetCount, ie.loc);
        const cRet = zonkTy(ie.retTy, stacks);
        const cBranches: CasesBranchExpr[] = ie.branches.map((br) => {
          const fCount = adts[ie.adtId].variants[br.varIdx].fields.length;
          return {
            varIdx: br.varIdx,
            body: zonkCheck(br.body, cRet, stacks, valDepth + fCount, activeTopLetCount, ie.loc),
          };
        });
        const cElse = ie.elseBranch
          ? zonkCheck(ie.elseBranch, cRet, stacks, valDepth, activeTopLetCount, ie.loc)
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
        const cArg = zonkCheck(ie.expr, tyTop, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'is-adt', adtId: ie.adtId, expr: cArg, loc: ie.loc },
          ty: tyBool,
        };
      }
      case 'iis_variant': {
        const cArg = zonkCheck(ie.expr, tyTop, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'is-variant', adtId: ie.adtId, varIdx: ie.varIdx, expr: cArg, loc: ie.loc },
          ty: tyBool,
        };
      }
      case 'ias_tag': {
        const cScrut = zonkCheck(ie.scrut, tyTop, stacks, valDepth, activeTopLetCount, ie.loc);
        const targetTy: Ty =
          ie.groundTag.kind === 'num'
            ? tyNum
            : ie.groundTag.kind === 'str'
              ? tyStr
              : ie.groundTag.kind === 'bool'
                ? tyBool
                : ie.groundTag.kind === 'nothing'
                  ? tyNothing
                  : tyData(ie.groundTag.adtId, []);
        const cElse = zonkCheck(ie.elseBranch, targetTy, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'as-tag', groundTag: ie.groundTag, scrut: cScrut, elseBranch: cElse, loc: ie.loc },
          ty: targetTy,
        };
      }
      case 'iletrec': {
        const k = ie.sigs.length;
        const sigZonkInfos = ie.sigs.map((s) => pushBindersToZonkStacks(s.binders, stacks));
        const cSigs: FixSig[] = ie.sigs.map((s, j) => {
          const { cBinders, innerStacks } = sigZonkInfos[j];
          const allTyOnly = cBinders.every((cb) => cb.tag === 'ty');
          return {
            name: s.name,
            tyArity: allTyOnly && cBinders.length > 0 ? cBinders.length : undefined,
            binders: !allTyOnly && cBinders.length > 0 ? cBinders : undefined,
            params: s.params.map((p) => zonkTy(p, innerStacks)),
            ret: zonkTy(s.ret, innerStacks),
          };
        });
        const cBodies: Expr[] = ie.bodies.map((b, j) => {
          const s = ie.sigs[j];
          const { innerStacks } = sigZonkInfos[j];
          return zonkCheck(
            b,
            cSigs[j].ret,
            innerStacks,
            valDepth + k + s.params.length,
            activeTopLetCount,
            ie.loc
          );
        });
        const { expr: cBody, ty: cBodyTy } = zonkExpr(ie.body, stacks, valDepth + k, activeTopLetCount);
        return {
          expr: { tag: 'letrec', sigs: cSigs, bodies: cBodies, body: cBody, loc: ie.loc },
          ty: cBodyTy,
        };
      }
      case 'iapp': {
        const cParams = ie.fnParamTys.map((p) => zonkTy(p, stacks));
        const cRet = zonkTy(ie.fnRetTy, stacks);
        const expectedFnTy = tyArrow(cParams, cRet);
        const cFn = zonkCheck(ie.fn, expectedFnTy, stacks, valDepth, activeTopLetCount, ie.loc);
        const cArgs = ie.args.map((a, i) =>
          zonkCheck(a, cParams[i], stacks, valDepth, activeTopLetCount, ie.loc)
        );
        return {
          expr: { tag: 'app', fn: cFn, args: cArgs, loc: ie.loc },
          ty: cRet,
        };
      }
      case 'iprim': {
        if ((ie.prim === 'equal-always' || ie.prim === 'not-equal-always') && ie.args.length === 2) {
          const negate = ie.prim === 'not-equal-always';
          const z0 = zonkExpr(ie.args[0], stacks, valDepth, activeTopLetCount);
          const z1 = zonkExpr(ie.args[1], stacks, valDepth, activeTopLetCount);
          const t0 = z0.ty;
          const t1 = z1.ty;
          if (t0.tag === 'num' && t1.tag === 'num') {
            const eqE: Expr = { tag: 'prim', prim: 'num-equal', args: [z0.expr, z1.expr], loc: ie.loc };
            return {
              expr: negate ? { tag: 'prim', prim: 'bool-not', args: [eqE], loc: ie.loc } : eqE,
              ty: tyBool,
            };
          }
          if ((t0.tag === 'str' || t0.tag === 'sing-str') && (t1.tag === 'str' || t1.tag === 'sing-str')) {
            const s0: Expr = t0.tag === 'str' ? z0.expr : { tag: 'sub', expr: z0.expr, ty: tyStr, loc: ie.loc };
            const s1: Expr = t1.tag === 'str' ? z1.expr : { tag: 'sub', expr: z1.expr, ty: tyStr, loc: ie.loc };
            const eqE: Expr = { tag: 'prim', prim: 'str-equal', args: [s0, s1], loc: ie.loc };
            return {
              expr: negate ? { tag: 'prim', prim: 'bool-not', args: [eqE], loc: ie.loc } : eqE,
              ty: tyBool,
            };
          }
          if (t0.tag === 'bool' && t1.tag === 'bool') {
            const cRSh = zonkCheck(
              shiftIExprBvars(ie.args[1], 1, 0),
              tyBool,
              stacks,
              valDepth + 1,
              activeTopLetCount,
              ie.loc
            );
            const bvL: Expr = { tag: 'bvar', idx: 1, loc: ie.loc };
            const bvR: Expr = { tag: 'bvar', idx: 0, loc: ie.loc };
            const notR: Expr = { tag: 'prim', prim: 'bool-not', args: [bvR], loc: ie.loc };
            const cmp: Expr = negate
              ? { tag: 'if', cond: bvL, thenBranch: notR, elseBranch: bvR, loc: ie.loc }
              : { tag: 'if', cond: bvL, thenBranch: bvR, elseBranch: notR, loc: ie.loc };
            return {
              expr: {
                tag: 'let',
                ty: tyBool,
                val: z0.expr,
                body: { tag: 'let', ty: tyBool, val: cRSh, body: cmp, loc: ie.loc },
                loc: ie.loc,
              },
              ty: tyBool,
            };
          }
          if (t0.tag === 'nothing' && t1.tag === 'nothing') {
            const ans: Expr = { tag: 'lit', lit: { tag: 'bool', val: !negate }, loc: ie.loc };
            return {
              expr: {
                tag: 'seq',
                first: z0.expr,
                second: { tag: 'seq', first: z1.expr, second: ans, loc: ie.loc },
                loc: ie.loc,
              },
              ty: tyBool,
            };
          }
          const c0 = zonkCoerce(z0.expr, t0, tyTop, ie.loc);
          const c1 = zonkCoerce(z1.expr, t1, tyTop, ie.loc);
          return {
            expr: { tag: 'prim', prim: ie.prim, args: [c0, c1], loc: ie.loc },
            ty: tyBool,
          };
        }
        const cArgs = ie.args.map((a, i) =>
          zonkCheck(
            a,
            shiftAll(stacks.ty.length, stacks.key.length, stacks.row.length, ie.paramTys[i]),
            stacks,
            valDepth,
            activeTopLetCount,
            ie.loc
          )
        );
        return {
          expr: { tag: 'prim', prim: ie.prim, args: cArgs, loc: ie.loc },
          ty: shiftAll(stacks.ty.length, stacks.key.length, stacks.row.length, ie.retTy),
        };
      }
      case 'ilet': {
        const frames: { ty: Ty; val: Expr; loc?: Loc }[] = [];
        let cur: IExpr = ie;
        let curValDepth = valDepth;
        while (cur.tag === 'ilet') {
          const cTy = zonkTy(cur.ty, stacks);
          const cVal = zonkCheck(cur.val, cTy, stacks, curValDepth, activeTopLetCount, cur.loc);
          frames.push({ ty: cTy, val: cVal, loc: cur.loc });
          cur = cur.body;
          curValDepth++;
        }
        const { expr: cTail, ty: cTailTy } = zonkExpr(cur, stacks, curValDepth, activeTopLetCount);
        let acc = cTail;
        for (let i = frames.length - 1; i >= 0; i--) {
          acc = { tag: 'let', ty: frames[i].ty, val: frames[i].val, body: acc, loc: frames[i].loc };
        }
        return { expr: acc, ty: cTailTy };
      }
      case 'iif': {
        const frames: { cond: Expr; thenBranch: Expr; joinTy: Ty; loc?: Loc }[] = [];
        let cur: IExpr = ie;
        let outerJoin: Ty | undefined = undefined;
        while (cur.tag === 'iif') {
          const cCond = zonkCheck(cur.cond, tyBool, stacks, valDepth, activeTopLetCount, cur.loc);
          const cJoin = zonkTy(cur.joinTy, stacks);
          if (outerJoin === undefined) outerJoin = cJoin;
          const cThen = zonkCheck(cur.thenBranch, cJoin, stacks, valDepth, activeTopLetCount, cur.loc);
          frames.push({ cond: cCond, thenBranch: cThen, joinTy: cJoin, loc: cur.loc });
          cur = cur.elseBranch;
        }
        const lastJoin = frames[frames.length - 1].joinTy;
        let acc: Expr = zonkCheck(cur, lastJoin, stacks, valDepth, activeTopLetCount, frames[frames.length - 1].loc);
        for (let i = frames.length - 1; i >= 0; i--) {
          const f = frames[i];
          acc = { tag: 'if', cond: f.cond, thenBranch: f.thenBranch, elseBranch: acc, loc: f.loc };
          if (i > 0) {
            const parentJoin = frames[i - 1].joinTy;
            if (!tyEq(f.joinTy, parentJoin)) {
              acc = { tag: 'sub', expr: acc, ty: parentJoin, loc: f.loc };
            }
          }
        }
        return { expr: acc, ty: outerJoin! };
      }
      case 'iseq': {
        const firsts: { expr: Expr; loc?: Loc }[] = [];
        let cur: IExpr = ie;
        while (cur.tag === 'iseq') {
          const { expr: cFirst } = zonkExpr(cur.first, stacks, valDepth, activeTopLetCount);
          firsts.push({ expr: cFirst, loc: cur.loc });
          cur = cur.second;
        }
        const { expr: cTail, ty: cTailTy } = zonkExpr(cur, stacks, valDepth, activeTopLetCount);
        let acc = cTail;
        for (let i = firsts.length - 1; i >= 0; i--) {
          acc = { tag: 'seq', first: firsts[i].expr, second: acc, loc: firsts[i].loc };
        }
        return { expr: acc, ty: cTailTy };
      }
      case 'itry_catch': {
        const cRes = zonkTy(ie.resTy, stacks);
        const cBody = zonkCheck(ie.body, cRes, stacks, valDepth, activeTopLetCount, ie.loc);
        const cHandler = zonkCheck(
          ie.handler,
          tyArrow([tyStr, tyTop], cRes),
          stacks,
          valDepth,
          activeTopLetCount,
          ie.loc
        );
        return {
          expr: { tag: 'try-catch', body: cBody, handler: cHandler, loc: ie.loc },
          ty: cRes,
        };
      }
      case 'iraise': {
        const cArg = zonkCheck(ie.expr, tyTop, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'raise', expr: cArg, loc: ie.loc },
          ty: tyBot,
        };
      }
      case 'ialloc_ref': {
        const cElem = zonkTy(ie.elemTy, stacks);
        if (!noSurfaceMeth(cElem)) {
          throw new StaticTypeError('Bare method values cannot be stored in mutable refs', ie.loc ?? dummyLoc);
        }
        const cInit = zonkCheck(ie.init, cElem, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'alloc-ref', ty: cElem, init: cInit, loc: ie.loc },
          ty: tyRef(cElem),
        };
      }
      case 'ialloc_uninit': {
        const cElem = zonkTy(ie.elemTy, stacks);
        if (!noSurfaceMeth(cElem)) {
          throw new StaticTypeError('Bare method values cannot be stored in uninitialized refs', ie.loc ?? dummyLoc);
        }
        return {
          expr: { tag: 'alloc-uninit', ty: cElem, loc: ie.loc },
          ty: tyRef(cElem),
        };
      }
      case 'ideref': {
        const cElem = zonkTy(ie.elemTy, stacks);
        const cRef = zonkCheck(ie.ref, tyRef(cElem), stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'deref', refExpr: cRef, loc: ie.loc },
          ty: cElem,
        };
      }
      case 'iset_ref': {
        const cElem = zonkTy(ie.elemTy, stacks);
        const cRef = zonkCheck(ie.ref, tyRef(cElem), stacks, valDepth, activeTopLetCount, ie.loc);
        const cVal = zonkCheck(ie.val, cElem, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'set-ref', refExpr: cRef, val: cVal, loc: ie.loc },
          ty: tyNothing,
        };
      }
      case 'iraw_array_lit': {
        const cElem = zonkTy(ie.elemTy, stacks);
        if (!noSurfaceMeth(cElem)) {
          throw new StaticTypeError('Bare method values cannot be stored in RawArray', ie.loc ?? dummyLoc);
        }
        const cElems = ie.elems.map((el) =>
          zonkCheck(el, cElem, stacks, valDepth, activeTopLetCount, ie.loc)
        );
        return {
          expr: { tag: 'raw-array-lit', elemTy: cElem, elems: cElems, loc: ie.loc },
          ty: tyRawArray(cElem),
        };
      }
      case 'iraw_array_of': {
        const cElem = zonkTy(ie.elemTy, stacks);
        if (!noSurfaceMeth(cElem)) {
          throw new StaticTypeError('Bare method values cannot be stored in RawArray', ie.loc ?? dummyLoc);
        }
        const cInit = zonkCheck(ie.init, cElem, stacks, valDepth, activeTopLetCount, ie.loc);
        const cCount = zonkCheck(ie.count, tyNum, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'raw-array-of', elemTy: cElem, init: cInit, count: cCount, loc: ie.loc },
          ty: tyRawArray(cElem),
        };
      }
      case 'iraw_array_get': {
        const cElem = zonkTy(ie.elemTy, stacks);
        const cArr = zonkCheck(ie.arr, tyRawArray(cElem), stacks, valDepth, activeTopLetCount, ie.loc);
        const cIdx = zonkCheck(ie.idx, tyNum, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'raw-array-get', arr: cArr, idx: cIdx, loc: ie.loc },
          ty: cElem,
        };
      }
      case 'iraw_array_set': {
        const cElem = zonkTy(ie.elemTy, stacks);
        const cArr = zonkCheck(ie.arr, tyRawArray(cElem), stacks, valDepth, activeTopLetCount, ie.loc);
        const cIdx = zonkCheck(ie.idx, tyNum, stacks, valDepth, activeTopLetCount, ie.loc);
        const cVal = zonkCheck(ie.val, cElem, stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'raw-array-set', arr: cArr, idx: cIdx, val: cVal, loc: ie.loc },
          ty: tyRawArray(cElem),
        };
      }
      case 'iraw_array_len': {
        const cElem = zonkTy(ie.elemTy, stacks);
        const cArr = zonkCheck(ie.arr, tyRawArray(cElem), stacks, valDepth, activeTopLetCount, ie.loc);
        return {
          expr: { tag: 'raw-array-len', arr: cArr, loc: ie.loc },
          ty: tyNum,
        };
      }
      case 'iascribe': {
        const cTarget = zonkTy(ie.targetTy, stacks);
        const cExpr = zonkCheck(ie.expr, cTarget, stacks, valDepth, activeTopLetCount, ie.loc);
        return { expr: cExpr, ty: cTarget };
      }
      case 'ioverload': {
        const cOpTy = zonkTy(ie.operandTy, stacks);
        if (cOpTy.tag !== 'num' && cOpTy.tag !== 'str') {
          throw new StaticTypeError(
            `Operator '${ie.op}' requires both operands to be Number or both to be String`,
            ie.loc
          );
        }
        const cLeft = zonkCheck(ie.left, cOpTy, stacks, valDepth, activeTopLetCount, ie.loc);
        const cRight = zonkCheck(ie.right, cOpTy, stacks, valDepth, activeTopLetCount, ie.loc);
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
      case 'ideferred_dot': {
        const dObj = deref(ie.objTy);
        if (dObj.tag === 'data') {
          const meta = adts[dObj.adtId];
          const map = new Map<number, ITy>();
          for (let i = 0; i < meta.paramIds.length; i++) {
            map.set(meta.paramIds[i], dObj.args[i].ty);
          }
          const matchingBranches: ICasesBranch[] = [];
          let joinedFieldTy: ITy | undefined = undefined;
          for (let vIdx = 0; vIdx < meta.variantFieldITys.length; vIdx++) {
            const vFields = meta.variantFieldITys[vIdx];
            const fPos = vFields.findIndex((vf) => vf.name === ie.field);
            if (fPos >= 0) {
              const instFTy = substSkolemsITy(map, vFields[fPos].ty);
              joinedFieldTy = joinedFieldTy === undefined ? instFTy : joinInferTypes(joinedFieldTy, instFTy, ie.loc);
              matchingBranches.push({
                varIdx: vIdx,
                body: { tag: 'ibvar', idx: fPos, ty: instFTy, loc: ie.loc },
              });
            }
          }
          if (matchingBranches.length === 0 || joinedFieldTy === undefined) {
            throw new StaticTypeError(formatMissingAdtFieldMsg(meta, ie.field), ie.loc);
          }
          const allCovered = matchingBranches.length === meta.variants.length;
          const elseBr: IExpr | undefined = allCovered
            ? undefined
            : {
                tag: 'iraise',
                expr: {
                  tag: 'iascribe',
                  expr: {
                    tag: 'ilit',
                    lit: { tag: 'str', val: `field '${ie.field}' not found` },
                    ty: tySingStr(colKeyLit(`field '${ie.field}' not found`)),
                    loc: ie.loc,
                  },
                  targetTy: ityStr,
                  loc: ie.loc,
                },
                loc: ie.loc,
              };
          return zonkExpr(
            {
              tag: 'icases',
              adtId: dObj.adtId,
              tyArgs: dObj.args.map((a) => a.ty),
              scrutExpectedTy: dObj,
              retTy: ie.resTy,
              scrut: ie.expr,
              branches: matchingBranches,
              elseBranch: elseBr,
              loc: ie.loc,
            },
            stacks,
            valDepth,
            activeTopLetCount
          );
        }
        let isMeth = false;
        if (dObj.tag === 'record') {
          const rf = dObj.fields.find((x) => x.name === ie.field);
          if (rf && deref(rf.ty).tag === 'meth') isMeth = true;
        } else if (dObj.tag === 'open_rec') {
          const fEntry = lookupISchemaEntry(normalizeISchema(dObj.schema), iklit(ie.field));
          if (fEntry && deref(fEntry.ty).tag === 'meth') isMeth = true;
        }
        return zonkExpr(
          {
            tag: 'iget_field',
            expr: ie.expr,
            recTy: dObj,
            field: ie.field,
            resTy: ie.resTy,
            eraseMeth: isMeth,
            loc: ie.loc,
          },
          stacks,
          valDepth,
          activeTopLetCount
        );
      }
      case 'ideferred_extend': {
        const dBase0 = deref(ie.baseTy);
        if (dBase0.tag === 'data') {
          const lowered = buildAdtFunctionalUpdateIExpr(ie.base, dBase0, ie.updates, ie.loc);
          return zonkExpr(lowered, stacks, valDepth, activeTopLetCount);
        }
        const { ir: unwBaseIr, ty: unwBaseTy } = unwrapMuExpr(ie.base, dBase0, ie.loc);
        const dBase = deref(unwBaseTy);
        let coercedBaseIr = unwBaseIr;
        let effectiveBaseTy: ITy = dBase;
        if (dBase.tag === 'open_rec') {
          const updNames = new Set(ie.updates.map((u) => u.name));
          const ns = normalizeISchema(dBase.schema);
          let erasedAnyMeth = false;
          const cleanedEntries: ISchemaEntry[] = ns.entries.map((be) => {
            const bk = derefKey(be.key);
            if (bk.tag === 'klit' && updNames.has(bk.name)) return be;
            const dbe = deref(be.ty);
            if (dbe.tag === 'meth') {
              erasedAnyMeth = true;
              return { key: be.key, ty: ityArrow(dbe.params, dbe.ret) };
            }
            return be;
          });
          if (erasedAnyMeth) {
            effectiveBaseTy = ityOpenRec({ entries: cleanedEntries, tail: ns.tail, ordered: false });
            coercedBaseIr = { tag: 'iascribe', expr: unwBaseIr, targetTy: effectiveBaseTy, loc: ie.loc };
          }
        }
        return zonkExpr(
          {
            tag: 'irec_extend',
            base: coercedBaseIr,
            baseTy: effectiveBaseTy,
            updates: ie.updates.map((u) => ({ name: u.name, expr: u.expr })),
            resTy: ie.resTy,
            loc: ie.loc,
          },
          stacks,
          valDepth,
          activeTopLetCount
        );
      }
      case 'ideferred_poly_dot': {
        resolveOneDeferredPolyDot(ie, true);
        return zonkExpr(ie.resolvedIr!, stacks, valDepth, activeTopLetCount);
      }
    }
  }

  const leafUnit = finalizeModuleUnit(
    leafUri,
    leafBaseAdts,
    leafBaseDefs,
    rawMainIExpr,
    mainITy,
    true,
    program.l
  );
  if (activeStore && leafBuildKey !== undefined) {
    saveLeafToStore(
      activeStore,
      session,
      leafUri,
      leafBuildKey,
      leafUnit,
      checkLogTopLetId !== prevLeafCheckLogId
    );
  }

  const dag: CoreModuleDAG = {
    modules: session.modules.map((cm) => cm.unit),
    leaf: leafUnit,
  };

  const compatIr: LegacyCompatIr = {
    modules: dag.modules,
    leaf: dag.leaf,
    main: leafUnit.main!,
    mainTy: leafUnit.mainTy!,
  };

  let queriedTy: Ty | undefined = undefined;
  if (queryState.scheme !== undefined) {
    const { cBinders, innerStacks } = pushBindersToZonkStacks(queryState.scheme.binders, EMPTY_ZONK_STACKS);
    let qBody = zonkTy(queryState.scheme.bodyTy, innerStacks);
    if (cBinders.length === 0 && qBody.tag === 'sing-str' && qBody.key.tag === 'lit') {
      qBody = tyStr;
    }
    queriedTy = wrapPolyBinders(cBinders, qBody);
  }
  const allAdts: AdtDecl[] | undefined = opts?.queryTailType
    ? adts.map((am) => ({ name: am.name, variances: am.variances, variants: am.variants }))
    : undefined;
  const combinedEndTypes = new Map<string, TypeBinding>([...rootScope.types, ...mainLocalDefs.types]);
  activeFormatTypesMap = combinedEndTypes;
  const unionAliases: SurfaceUnionAlias[] | undefined =
    opts?.queryTailType || opts?.replTurn ? buildFormatUnionAliasesForTypes(combinedEndTypes) : undefined;

  let replNextScope: ReplScopeState | undefined = undefined;
  let replTurnExports: ModuleExports | undefined = undefined;
  let replCacheEntry: SessionCachedModule | undefined = undefined;
  let replDefinedFunctions:
    | { readonly name: string; readonly typeText: string; readonly multilineTypeText: string }[]
    | undefined = undefined;
  let replDefinedBindingTypes:
    | Map<string, { readonly typeText: string; readonly multilineTypeText: string }>
    | undefined = undefined;
  let replDefinedTypes: { readonly name: string; readonly defText: string }[] | undefined = undefined;
  if (opts?.replTurn) {
    const turnUri = opts.uri ?? opts.replTurn.turnKey;
    const nextValues = new Map(rootScope.values);
    const nextTypes = new Map(rootScope.types);
    const nextAdts = new Map(rootAdts);
    const nextModules = new Map(rootScope.modules);
    const nextValOrigins = new Map(postTopValOrigins);
    const turnExports: ModuleExports = {
      values: new Map(),
      types: new Map(),
      adts: new Map(),
      modules: new Map(),
    };
    for (const [k, v] of mainLocalDefs.values) {
      const sv = sanitizeExportedValRef(v, k, program.l);
      nextValues.set(k, sv);
      turnExports.values.set(k, sv);
      nextValOrigins.set(k, {
        defKey: `slot:${sv.defIdx}`,
        defUri: turnUri,
        defLoc: postTopValOrigins.get(k)?.defLoc,
      });
    }
    for (const [k, t] of mainLocalDefs.types) {
      nextTypes.set(k, t);
      turnExports.types.set(k, t);
    }
    for (const [k, a] of mainLocalDefs.adts) {
      nextAdts.set(k, a);
      turnExports.adts.set(k, a);
    }
    for (const [k, m] of mainLocalDefs.modules) {
      nextModules.set(k, m);
      turnExports.modules.set(k, m);
    }
    replTurnExports = turnExports;
    replNextScope = {
      contextName,
      values: nextValues,
      types: nextTypes,
      adts: nextAdts,
      modules: nextModules,
      valOrigins: nextValOrigins,
      modOrigins: new Map(rootModOrigins),
    };
    const replModUnit: CoreModuleUnit = {
      name: leafUnit.name,
      baseAdts: leafUnit.baseAdts,
      baseDefs: leafUnit.baseDefs,
      adts: leafUnit.adts,
      decls: leafUnit.decls,
    };
    replCacheEntry = {
      key: `repl:${opts.replTurn.turnKey}`,
      contentHash: fastContentHash(turnUri),
      unit: replModUnit,
      exports: turnExports,
      adtMetas: adts.slice(leafBaseAdts),
      slotSigs: extractSessionSlotSigs(leafBaseDefs),
      maxSkolemId: nextSkolemId,
      depKeys: [],
      checkLogDefIdx: checkLogTopLetId !== prevLeafCheckLogId ? checkLogTopLetId : undefined,
      wasmRegistered: false,
    };
    (replCacheEntry as any).hasCheckLog = checkLogTopLetId !== prevLeafCheckLogId;

    const topFunNames = new Set<string>();
    for (const st of topBlock) {
      if (A.isSFun(st)) topFunNames.add(st.name);
    }
    const adtHelperDefs = new Set<number>();
    for (const am of replCacheEntry.adtMetas) {
      if (am.isAdtDefIdx >= 0) adtHelperDefs.add(am.isAdtDefIdx);
      for (const c of am.variantCtorDefIdxs) adtHelperDefs.add(c);
      for (const p of am.variantPredDefIdxs) adtHelperDefs.add(p);
      for (const m of am.methods.values()) adtHelperDefs.add(m.defIdx);
    }
    const allAdtsForFmt: AdtDecl[] = adts.map((am) => ({
      name: am.name,
      variances: am.variances,
      variants: am.variants,
    }));
    replDefinedFunctions = [];
    replDefinedBindingTypes = new Map();
    for (const [bName, vRef] of turnExports.values) {
      if (bName.startsWith('$') || bName.startsWith('__')) continue;
      if (adtHelperDefs.has(vRef.defIdx)) continue;
      const localSlotIdx = vRef.defIdx - leafBaseDefs;
      let rawTy: Ty;
      if (localSlotIdx >= 0 && localSlotIdx < replCacheEntry.slotSigs.length) {
        const sig = replCacheEntry.slotSigs[localSlotIdx];
        rawTy = vRef.kind === 'topref' && sig.closedTy.tag === 'ref' ? sig.closedTy.ty : sig.closedTy;
      } else {
        const vScheme: PolyScheme =
          vRef.kind === 'def'
            ? vRef.scheme
            : vRef.kind === 'val'
            ? vRef.scheme ?? { binders: [], bodyTy: vRef.ty }
            : { binders: [], bodyTy: vRef.elemTy };
        const { cBinders, innerStacks } = pushBindersToZonkStacks(vScheme.binders, EMPTY_ZONK_STACKS);
        rawTy = wrapPolyBinders(cBinders, zonkTy(vScheme.bodyTy, innerStacks));
      }
      const fmt = {
        typeText: formatSurfaceTy(rawTy, allAdtsForFmt, {
          multiline: false,
          botAsWildcard: true,
          unionAliases,
        }),
        multilineTypeText: formatSurfaceTy(rawTy, allAdtsForFmt, {
          multiline: true,
          maxWidth: 72,
          botAsWildcard: true,
          unionAliases,
        }),
      };
      replDefinedBindingTypes.set(bName, fmt);
      let innerTy = rawTy;
      while (innerTy.tag === 'forall' || innerTy.tag === 'forall-key' || innerTy.tag === 'forall-row') {
        innerTy = innerTy.body;
      }
      if (innerTy.tag !== 'arrow' && !topFunNames.has(bName)) continue;
      replDefinedFunctions.push({
        name: bName,
        typeText: fmt.typeText,
        multilineTypeText: fmt.multilineTypeText,
      });
    }
    replDefinedTypes = [];
    for (const [tName, tb] of turnExports.types) {
      if (tName.startsWith('$') || tName.startsWith('__')) continue;
      replDefinedTypes.push({
        name: tName,
        defText: describeTypeBinding(tName, tb),
      });
    }
  }

  const anyHasCheckLog =
    checkLogTopLetId !== undefined ||
    session.modules.some((m) => Boolean((m as any).hasCheckLog || m.checkLogDefIdx !== undefined));

  return {
    dag,
    session,
    program: compatIr,
    hasCheckLog: anyHasCheckLog,
    queriedTy,
    queriedTypeDef: queryState.typeDef,
    allAdts,
    unionAliases,
    replNextScope,
    replTurnExports,
    replCacheEntry,
    replDefinedFunctions,
    replDefinedBindingTypes,
    replDefinedTypes,
  };
}

export function elaborateSourceWithMeta(src: string, opts?: InferOptions): InferResultMeta {
  const prog = parseStaticSurface(src, opts?.uri ?? 'interactions');
  return inferProgramWithMeta(prog, opts?.rawSource !== undefined ? opts : { ...opts, rawSource: src });
}

export function elaborateSource(src: string, opts?: InferOptions): LegacyCompatIr {
  return elaborateSourceWithMeta(src, opts).program;
}
