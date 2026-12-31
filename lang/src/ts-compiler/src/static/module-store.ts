import * as A from '../ast';
import { Builtin, Loc, Srcloc } from '../srcloc';
import type { JsUnitLinkMeta } from './codegen';
import {
  AdtMeta,
  AdtMethodInfo,
  deref,
  derefKey,
  freshClonedMuParamId,
  GlobalValRef,
  IColKey,
  IDataArg,
  IMuObjNode,
  IPolyBinder,
  IRecordField,
  IRowTail,
  ISchema,
  ISchemaEntry,
  ITy,
  IValIndex,
  ityRefine,
  ModuleExports,
  normalizeISchema,
  PolyScheme,
  RefineMeta,
  RefineValParam,
  SessionCachedModule,
  SessionSlotSig,
  StaticModuleSession,
  TypeBinding,
} from './infer';
import {
  AdtDecl,
  CasesBranchExpr,
  ColKey,
  CoreModuleUnit,
  DataTypeArg,
  DefEntry,
  Expr,
  FixSig,
  GroundTag,
  JsAdtHookEntry,
  Lit,
  MODULE_STORE_FORMAT,
  PolyArg,
  PolyBinder,
  RecordFieldExpr,
  RecordFieldTy,
  RefineDecl,
  RowTail,
  Schema,
  SchemaEntry,
  TopDecl,
  Ty,
  ValIndex,
  VariantDecl,
} from './ir';

export { MODULE_STORE_FORMAT };

export interface ModuleStoreStats {
  hdrHits: number;
  hdrMisses: number;
  ifaceHits: number;
  ifaceMisses: number;
  ifaceSaves: number;
  jsHits: number;
  jsMisses: number;
  jsSaves: number;
}

export function createModuleStoreStats(): ModuleStoreStats {
  return {
    hdrHits: 0,
    hdrMisses: 0,
    ifaceHits: 0,
    ifaceMisses: 0,
    ifaceSaves: 0,
    jsHits: 0,
    jsMisses: 0,
    jsSaves: 0,
  };
}

export interface StaticModuleStoreReadResult {
  readonly content: string;
  readonly isReadOnly: boolean;
}

export interface StaticModuleStore {
  readonly compilerId: string;
  readText(fileName: string): string | undefined;
  readTextWithSource?(fileName: string): StaticModuleStoreReadResult | undefined;
  writeText(fileName: string, content: string): void;
}

function isNodeEnv(): boolean {
  return typeof process !== 'undefined' && Boolean(process.versions && process.versions.node);
}

export function sha256Hex(input: string): string {
  if (isNodeEnv()) {
    const cryptoMod = require('crypto');
    return cryptoMod.createHash('sha256').update(input, 'utf8').digest('hex');
  }
  let h1 = 0x811c9dc5;
  let h2 = 0x01000193;
  let h3 = 0x9e3779b9;
  let h4 = 0x85ebca6b;
  for (let i = 0; i < input.length; i++) {
    const c = input.charCodeAt(i);
    h1 = Math.imul(h1 ^ c, 0x01000193) >>> 0;
    h2 = Math.imul(h2 ^ (c + i), 0x85ebca6b) >>> 0;
    h3 = Math.imul(h3 ^ (c ^ (i & 0xff)), 0xc2b2ae35) >>> 0;
    h4 = Math.imul(h4 ^ ((c << 3) ^ i), 0x27d4eb2f) >>> 0;
  }
  return (
    h1.toString(16).padStart(8, '0') +
    h2.toString(16).padStart(8, '0') +
    h3.toString(16).padStart(8, '0') +
    h4.toString(16).padStart(8, '0')
  );
}

let cachedCompilerId: string | undefined = undefined;

export function getCompilerStoreId(): string {
  if (cachedCompilerId !== undefined) return cachedCompilerId;
  if (!isNodeEnv()) {
    cachedCompilerId = MODULE_STORE_FORMAT;
    return cachedCompilerId;
  }
  try {
    const fsMod = require('fs');
    const pathMod = require('path');
    const cryptoMod = require('crypto');
    const hasher = cryptoMod.createHash('sha256');
    hasher.update(MODULE_STORE_FORMAT, 'utf8');
    const dirJsFiles = (fsMod.readdirSync(__dirname) as string[])
      .filter((f) => f.endsWith('.js'))
      .sort();
    for (const f of dirJsFiles) {
      const p = pathMod.join(__dirname, f);
      if (fsMod.statSync(p).isFile()) {
        hasher.update(`|file:${f}|`, 'utf8');
        hasher.update(fsMod.readFileSync(p));
      }
    }
    const wasmCandidates = [
      pathMod.join(__dirname, '..', '..', '..', 'formal', 'wasm', 'dist', 'checker.wasm'),
      pathMod.join(__dirname, '..', '..', '..', '..', 'formal', 'wasm', 'dist', 'checker.wasm'),
      pathMod.join(__dirname, '..', '..', '..', 'formal', 'StaticPyret', '.lake', 'build', 'wasm', 'checker.wasm'),
      pathMod.join(__dirname, '..', '..', '..', '..', 'formal', 'StaticPyret', '.lake', 'build', 'wasm', 'checker.wasm'),
    ];
    for (const wp of wasmCandidates) {
      if (fsMod.existsSync(wp)) {
        hasher.update('|checker.wasm|', 'utf8');
        hasher.update(fsMod.readFileSync(wp));
        break;
      }
    }
    const id = String(hasher.digest('hex')).slice(0, 32);
    cachedCompilerId = id;
    return id;
  } catch (_e) {
    cachedCompilerId = MODULE_STORE_FORMAT;
    return MODULE_STORE_FORMAT;
  }
}

export function createMemoryModuleStore(compilerId?: string): StaticModuleStore {
  const files = new Map<string, string>();
  return {
    compilerId: compilerId ?? getCompilerStoreId(),
    readText(fileName: string): string | undefined {
      return files.get(fileName);
    },
    writeText(fileName: string, content: string): void {
      files.set(fileName, content);
    },
  };
}

let tmpWriteSeq = 0;

export function createDiskModuleStore(
  writeDir: string | undefined,
  readOnlyDirs?: readonly string[],
  compilerId?: string
): StaticModuleStore | undefined {
  if (!isNodeEnv()) return undefined;
  const roSet = new Set<string>();
  const searchDirs: string[] = [];
  if (readOnlyDirs) {
    for (const d of readOnlyDirs) {
      if (d && !searchDirs.includes(d)) {
        searchDirs.push(d);
        roSet.add(d);
      }
    }
  }
  if (writeDir && !searchDirs.includes(writeDir)) {
    searchDirs.push(writeDir);
  }
  if (searchDirs.length === 0) return undefined;
  const fsMod = require('fs');
  const pathMod = require('path');
  let ensuredWriteDir = false;
  const readWithSource = (fileName: string): StaticModuleStoreReadResult | undefined => {
    for (const dir of searchDirs) {
      const p = pathMod.join(dir, fileName);
      try {
        if (fsMod.existsSync(p)) {
          return {
            content: fsMod.readFileSync(p, 'utf8'),
            isReadOnly: roSet.has(dir),
          };
        }
      } catch (_e) {}
    }
    return undefined;
  };
  return {
    compilerId: compilerId ?? getCompilerStoreId(),
    readText(fileName: string): string | undefined {
      const r = readWithSource(fileName);
      return r ? r.content : undefined;
    },
    readTextWithSource: readWithSource,
    writeText(fileName: string, content: string): void {
      if (!writeDir) return;
      try {
        if (!ensuredWriteDir) {
          fsMod.mkdirSync(writeDir, { recursive: true });
          ensuredWriteDir = true;
        }
        const target = pathMod.join(writeDir, fileName);
        const tmp = `${target}.tmp.${process.pid}.${++tmpWriteSeq}`;
        fsMod.writeFileSync(tmp, content, 'utf8');
        fsMod.renameSync(tmp, target);
      } catch (_e) {}
    },
  };
}

export function sanitizeModuleFilePrefix(sessionKey: string): string {
  let raw = sessionKey;
  if (raw.startsWith('user:')) {
    const p = raw.slice('user:'.length);
    const slash = Math.max(p.lastIndexOf('/'), p.lastIndexOf('\\'));
    const base = slash >= 0 ? p.slice(slash + 1) : p;
    raw = `user_${base}`;
  }
  const clean = raw.replace(/[^A-Za-z0-9._-]+/g, '_').slice(0, 48);
  return clean || 'mod';
}

export type SerializedImportSpec =
  | { readonly impKind: 'const'; readonly mod: string }
  | { readonly impKind: 'special'; readonly kind: string; readonly args: readonly string[] };

export type SerializedDepStep =
  | { readonly step: 'trove'; readonly modName: string }
  | { readonly step: 'import'; readonly spec: SerializedImportSpec }
  | { readonly step: 'csv-resource'; readonly isUrl: boolean; readonly args: readonly string[] };

export interface SerializedModuleHeader {
  readonly version: string;
  readonly srcKey: string;
  readonly depSteps: readonly SerializedDepStep[];
}

export function serializeImportType(imp: A.ImportType): SerializedImportSpec {
  if (A.isSConstImport(imp)) {
    return { impKind: 'const', mod: imp.mod };
  }
  return { impKind: 'special', kind: imp.kind, args: imp.args.slice() };
}

export function deserializeImportType(spec: SerializedImportSpec, loc: Loc): A.ImportType {
  if (spec.impKind === 'const') {
    return new A.SConstImport(loc, spec.mod);
  }
  return new A.SSpecialImport(loc, spec.kind, spec.args.slice());
}

export function computeModuleSourceKey(
  store: StaticModuleStore,
  sessionKey: string,
  source: string,
  normOptsJson: string
): string {
  const kindTag = sessionKey.startsWith('trove:') || sessionKey.startsWith('trove-js:') ? sessionKey : 'user';
  return sha256Hex(`${MODULE_STORE_FORMAT}|${store.compilerId}|${kindTag}|${sha256Hex(source)}|${normOptsJson}`).slice(
    0,
    32
  );
}

export function computeModuleBuildKey(
  srcKey: string,
  depIfacePairs: readonly (readonly [string, string])[],
  extraDigests?: readonly string[]
): string {
  const depPart = JSON.stringify(depIfacePairs);
  const extraPart = extraDigests && extraDigests.length > 0 ? JSON.stringify(extraDigests) : '';
  return sha256Hex(`${MODULE_STORE_FORMAT}|${srcKey}|${depPart}|${extraPart}`).slice(0, 32);
}

export function saveModuleHeaderToStore(
  store: StaticModuleStore,
  sessionKey: string,
  srcKey: string,
  depSteps: readonly SerializedDepStep[]
): void {
  const prefix = sanitizeModuleFilePrefix(sessionKey);
  const payload: SerializedModuleHeader = {
    version: MODULE_STORE_FORMAT,
    srcKey,
    depSteps,
  };
  store.writeText(`${prefix}-${srcKey}.hdr.json`, JSON.stringify(payload));
}

export function tryLoadModuleHeaderFromStore(
  store: StaticModuleStore,
  sessionKey: string,
  srcKey: string,
  stats?: ModuleStoreStats
): SerializedModuleHeader | undefined {
  const prefix = sanitizeModuleFilePrefix(sessionKey);
  const raw = store.readText(`${prefix}-${srcKey}.hdr.json`);
  if (raw === undefined) {
    if (stats) stats.hdrMisses++;
    return undefined;
  }
  try {
    const parsed = JSON.parse(raw) as SerializedModuleHeader;
    if (parsed.version !== MODULE_STORE_FORMAT || parsed.srcKey !== srcKey || !Array.isArray(parsed.depSteps)) {
      if (stats) stats.hdrMisses++;
      return undefined;
    }
    if (stats) stats.hdrHits++;
    return parsed;
  } catch (_e) {
    if (stats) stats.hdrMisses++;
    return undefined;
  }
}

export interface ModuleOwnSymbols {
  readonly defOffsetToSym: ReadonlyMap<number, string>;
  readonly defSymToOffset: ReadonlyMap<string, number>;
  readonly adtOffsetToSym: ReadonlyMap<number, string>;
  readonly adtSymToOffset: ReadonlyMap<string, number>;
  readonly refineOffsetToSym: ReadonlyMap<number, string>;
  readonly refineSymToOffset: ReadonlyMap<string, number>;
  readonly freeSkolemIdToSym: ReadonlyMap<number, string>;
  readonly freeSkolemSymToId: ReadonlyMap<string, number>;
  readonly freeSkolemOrderedSyms: readonly string[];
}

export type RelSymRef = readonly [0, number] | readonly [number, string];

type RelLoc = readonly [0, string] | readonly [1, string | 0, number, number, number, number, number, number];

type RelIColKey =
  | { readonly t: 'lit'; readonly n: string }
  | { readonly t: 'db'; readonly i: number }
  | { readonly t: 'bnd'; readonly b: number; readonly n: string }
  | { readonly t: 'free'; readonly r: RelSymRef; readonly n: string };

type RelIRowTail =
  | { readonly t: 'closed' }
  | { readonly t: 'slush'; readonly ty: RelITy }
  | { readonly t: 'db'; readonly i: number }
  | { readonly t: 'bnd'; readonly b: number; readonly n: string }
  | { readonly t: 'free'; readonly r: RelSymRef; readonly n: string };

interface RelISchema {
  readonly entries: readonly { readonly k: RelIColKey; readonly ty: RelITy }[];
  readonly tail: RelIRowTail;
  readonly ordered: boolean;
}

type RelIPolyBinder =
  | { readonly k: 'ty'; readonly b: number; readonly n?: string; readonly s?: number }
  | { readonly k: 'key'; readonly b: number; readonly n?: string; readonly s?: number; readonly av: readonly RelIColKey[] }
  | { readonly k: 'row'; readonly b: number; readonly n?: string; readonly s?: number; readonly av: readonly RelIColKey[] };

type RelIValIndex =
  | { readonly k: 'g'; readonly d: RelSymRef; readonly dr: boolean; readonly l: string }
  | { readonly k: 'p'; readonly ad: number; readonly i: number; readonly l: string };

type RelITy =
  | { readonly t: 'num' | 'str' | 'bool' | 'nothing' | 'top' | 'bot' }
  | { readonly t: 'sing_str'; readonly k: RelIColKey }
  | { readonly t: 'db'; readonly i: number }
  | { readonly t: 'bnd'; readonly b: number; readonly n: string }
  | { readonly t: 'free'; readonly r: RelSymRef; readonly n: string }
  | { readonly t: 'arrow'; readonly p: readonly RelITy[]; readonly r: RelITy }
  | { readonly t: 'meth'; readonly s: RelITy; readonly f: RelITy }
  | { readonly t: 'fa_sk'; readonly b: number; readonly s?: number; readonly body: RelITy }
  | { readonly t: 'fa_db'; readonly body: RelITy }
  | { readonly t: 'fak_sk'; readonly b: number; readonly s?: number; readonly av: readonly RelIColKey[]; readonly body: RelITy }
  | { readonly t: 'fak_db'; readonly av: readonly RelIColKey[]; readonly body: RelITy }
  | { readonly t: 'far_sk'; readonly b: number; readonly s?: number; readonly av: readonly RelIColKey[]; readonly body: RelITy }
  | { readonly t: 'far_db'; readonly av: readonly RelIColKey[]; readonly body: RelITy }
  | { readonly t: 'mu_db'; readonly body: RelITy }
  | { readonly t: 'mu_obj'; readonly m: number; readonly f: readonly { readonly n: string; readonly ty: RelITy }[] }
  | { readonly t: 'mu_ref'; readonly m: number }
  | { readonly t: 'tup'; readonly e: readonly RelITy[] }
  | { readonly t: 'rec'; readonly f: readonly { readonly n: string; readonly ty: RelITy }[] }
  | { readonly t: 'orec' | 'tbl' | 'row'; readonly sc: RelISchema }
  | { readonly t: 'ref' | 'arr'; readonly ty: RelITy }
  | { readonly t: 'data'; readonly a: RelSymRef; readonly args: readonly { readonly v: AdtDecl['variances'][number]; readonly ty: RelITy }[] }
  | {
      readonly t: 'refine';
      readonly rf: RelSymRef;
      readonly args: readonly { readonly v: AdtDecl['variances'][number]; readonly ty: RelITy }[];
      readonly vargs: readonly RelIValIndex[];
      readonly unf: RelITy;
    }
  | { readonly t: 'union'; readonly l: RelITy; readonly r: RelITy };

interface RelPolyScheme {
  readonly binders: readonly RelIPolyBinder[];
  readonly body: RelITy;
}

type RelGlobalValRef =
  | {
      readonly kind: 'def';
      readonly def: RelSymRef;
      readonly scheme: RelPolyScheme;
      readonly ctorOrigin?: { readonly modName: string; readonly exportName: string };
    }
  | {
      readonly kind: 'val';
      readonly def: RelSymRef;
      readonly ty: RelITy;
      readonly scheme?: RelPolyScheme;
      readonly ctorOrigin?: { readonly modName: string; readonly exportName: string };
      readonly builtinName?: string;
    }
  | {
      readonly kind: 'topref';
      readonly def: RelSymRef;
      readonly elemTy: RelITy;
      readonly mutable: boolean;
    };

type RelTypeBinding =
  | { readonly kind: 'alias'; readonly binders: readonly RelIPolyBinder[]; readonly body: RelITy }
  | { readonly kind: 'adt'; readonly adt: RelSymRef }
  | { readonly kind: 'refine'; readonly rf: RelSymRef };

interface RelModuleExports {
  readonly values: readonly (readonly [string, RelGlobalValRef])[];
  readonly types: readonly (readonly [string, RelTypeBinding])[];
  readonly adts: readonly (readonly [string, RelSymRef])[];
  readonly modules: readonly (readonly [string, RelModuleExports])[];
}

interface RelAdtMethodInfo {
  readonly name: string;
  readonly def: RelSymRef;
  readonly adtParamBnds: readonly number[];
  readonly methodBinders: readonly RelIPolyBinder[];
  readonly paramTys: readonly RelITy[];
  readonly retTy: RelITy;
}

interface RelAdtMeta {
  readonly name: string;
  readonly paramBnds: readonly number[];
  readonly variances: AdtDecl['variances'][number][];
  readonly variants: readonly any[];
  readonly variantFieldITys: readonly (readonly { readonly n: string; readonly ty: RelITy }[])[];
  readonly variantElemITys: readonly (readonly { readonly n: string; readonly ty: RelITy }[])[];
  readonly variantFieldMutable: readonly (readonly boolean[])[];
  readonly methods: readonly RelAdtMethodInfo[];
  readonly isAdtDef: RelSymRef | null;
  readonly variantCtorDefs: readonly RelSymRef[];
  readonly variantPredDefs: readonly RelSymRef[];
}

interface RelRefineMeta {
  readonly name: string;
  readonly isInlinePred: boolean;
  readonly inlinePredKey?: string;
  readonly binders: readonly RelIPolyBinder[];
  readonly variances: AdtDecl['variances'][number][];
  readonly valParams: readonly { readonly n: string; readonly ty: RelITy }[];
  readonly baseTy: RelITy;
  readonly hasPredicate: boolean;
  readonly predDef: RelSymRef | null;
}

interface RelSlotSig {
  readonly name: string;
  readonly binders: readonly RelIPolyBinder[];
  readonly closedTy: any;
  readonly scheme: RelPolyScheme;
}

interface StoredJsFfiPayload {
  readonly uri: string;
  readonly source: string;
  readonly deps: readonly {
    readonly key: string;
    readonly values: readonly { readonly name: string; readonly def: RelSymRef; readonly derefRef?: boolean }[];
  }[];
  readonly exports: readonly { readonly name: string; readonly def: RelSymRef }[];
}

interface StoredIfaceFile {
  readonly version: string;
  readonly modKey: string;
  readonly ifaceHash: string;
  readonly origins: readonly string[];
  readonly metaOrigins: readonly string[];
  readonly depKeys: readonly string[];
  readonly numOwnDefs: number;
  readonly numOwnAdts: number;
  readonly freeSkolemOrderedSyms: readonly string[];
  readonly ownDefSyms: readonly (readonly [string, number])[];
  readonly ownAdtSyms: readonly (readonly [string, number])[];
  readonly ownRefineSyms?: readonly (readonly [string, number])[];
  readonly exports: RelModuleExports;
  readonly adtMetas: readonly RelAdtMeta[];
  readonly refineMetas?: readonly RelRefineMeta[];
  readonly slotSigs: readonly RelSlotSig[];
  readonly adts: readonly any[];
  readonly refines?: readonly any[];
  readonly jsFfi?: StoredJsFfiPayload;
  readonly jsAdtHooks?: readonly JsAdtHookEntry[];
  readonly usedExternalDefs: readonly (readonly [string, string])[];
  readonly hasCheckLog: boolean;
}

interface StoredIrFile {
  readonly version: string;
  readonly modKey: string;
  readonly origins: readonly string[];
  readonly decls: readonly any[];
}

interface StoredJsMetaFile {
  readonly version: string;
  readonly jsKey: string;
  readonly noGas: boolean;
  readonly origins: readonly string[];
  readonly numDefs: number;
  readonly numAdts: number;
  readonly importGvars: readonly RelSymRef[];
  readonly importAdts: readonly RelSymRef[];
  readonly localFlatEntries: readonly (readonly [number, number])[];
}

function countUnitOwnDefs(unit: CoreModuleUnit): number {
  if (unit.jsFfi !== undefined) {
    return unit.jsFfi.exports.length;
  }
  let n = 0;
  for (const d of unit.decls) {
    if (d.tag === 'fun-group') n += d.defs.length;
    else n += 1;
  }
  return n;
}

function findDefOwner(session: StaticModuleSession, selfCm: SessionCachedModule, defIdx: number): SessionCachedModule {
  const selfNumDefs = countUnitOwnDefs(selfCm.unit);
  if (defIdx >= selfCm.unit.baseDefs && defIdx < selfCm.unit.baseDefs + selfNumDefs) {
    return selfCm;
  }
  for (let i = session.modules.length - 1; i >= 0; i--) {
    const cm = session.modules[i];
    const n = countUnitOwnDefs(cm.unit);
    if (defIdx >= cm.unit.baseDefs && defIdx < cm.unit.baseDefs + n) {
      return cm;
    }
  }
  throw new Error(`Module store: unowned defIdx ${defIdx} while serializing ${selfCm.key}`);
}

function findAdtOwner(session: StaticModuleSession, selfCm: SessionCachedModule, adtId: number): SessionCachedModule {
  const selfNumAdts = selfCm.unit.adts.length;
  if (adtId >= selfCm.unit.baseAdts && adtId < selfCm.unit.baseAdts + selfNumAdts) {
    return selfCm;
  }
  for (let i = session.modules.length - 1; i >= 0; i--) {
    const cm = session.modules[i];
    const n = cm.unit.adts.length;
    if (adtId >= cm.unit.baseAdts && adtId < cm.unit.baseAdts + n) {
      return cm;
    }
  }
  throw new Error(`Module store: unowned adtId ${adtId} while serializing ${selfCm.key}`);
}

function findRefineOwner(session: StaticModuleSession, selfCm: SessionCachedModule, refineId: number): SessionCachedModule {
  const selfBase = selfCm.baseRefines ?? selfCm.unit.baseRefines ?? 0;
  const selfNum = selfCm.refineMetas?.length ?? selfCm.unit.refines?.length ?? 0;
  if (refineId >= selfBase && refineId < selfBase + selfNum) {
    return selfCm;
  }
  for (let i = session.modules.length - 1; i >= 0; i--) {
    const cm = session.modules[i];
    const base = cm.baseRefines ?? cm.unit.baseRefines ?? 0;
    const n = cm.refineMetas?.length ?? cm.unit.refines?.length ?? 0;
    if (refineId >= base && refineId < base + n) {
      return cm;
    }
  }
  throw new Error(`Module store: unowned refineId ${refineId} while serializing ${selfCm.key}`);
}

function findFreeSkolemOwner(
  session: StaticModuleSession,
  selfCm: SessionCachedModule,
  skolemId: number
): SessionCachedModule {
  for (let i = 0; i < session.modules.length; i++) {
    const cm = session.modules[i];
    const tbl = (cm as any).ownSymbolTable as ModuleOwnSymbols | undefined;
    if (tbl && tbl.freeSkolemIdToSym.has(skolemId)) {
      return cm;
    }
  }
  return selfCm;
}

function collectITyOwnRefs(
  t0: ITy,
  boundIds: ReadonlySet<number>,
  baseAdts: number,
  numAdts: number,
  onOwnAdt: (offset: number) => void,
  onOwnFreeSkolem: (id: number) => void,
  seenMu?: Set<number>,
  ownRefineInfo?: { readonly baseRefines: number; readonly numRefines: number; readonly onOwnRefine: (offset: number) => void }
): void {
  const t = deref(t0);
  switch (t.tag) {
    case 'num':
    case 'str':
    case 'bool':
    case 'nothing':
    case 'top':
    case 'bot':
    case 'dbvar':
      return;
    case 'sing_str':
      collectIColKeyOwnRefs(t.key, boundIds, onOwnFreeSkolem);
      return;
    case 'skolem':
      if (!boundIds.has(t.id)) onOwnFreeSkolem(t.id);
      return;
    case 'uvar':
      if (t.generalizedParamId !== undefined && !boundIds.has(t.generalizedParamId)) {
        onOwnFreeSkolem(t.generalizedParamId);
      }
      return;
    case 'arrow':
      for (const p of t.params) collectITyOwnRefs(p, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      collectITyOwnRefs(t.ret, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      return;
    case 'meth':
      collectITyOwnRefs(t.selfTy, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      collectITyOwnRefs(t.fnTy, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      return;
    case 'forall_skolem': {
      const next = new Set(boundIds);
      next.add(t.paramId);
      collectITyOwnRefs(t.body, next, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      return;
    }
    case 'forall_key_skolem':
    case 'forall_row_skolem': {
      for (const av of t.avoid) collectIColKeyOwnRefs(av, boundIds, onOwnFreeSkolem);
      const next = new Set(boundIds);
      next.add(t.paramId);
      collectITyOwnRefs(t.body, next, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      return;
    }
    case 'forall_db':
    case 'mu_db':
      collectITyOwnRefs(t.body, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      return;
    case 'forall_key_db':
    case 'forall_row_db':
      for (const av of t.avoid) collectIColKeyOwnRefs(av, boundIds, onOwnFreeSkolem);
      collectITyOwnRefs(t.body, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      return;
    case 'imu_obj': {
      const s = seenMu ?? new Set<number>();
      if (s.has(t.paramId)) return;
      s.add(t.paramId);
      for (const f of t.fields) collectITyOwnRefs(f.ty, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, s, ownRefineInfo);
      return;
    }
    case 'tuple':
      for (const e of t.elems) collectITyOwnRefs(e, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      return;
    case 'record':
      for (const f of t.fields) collectITyOwnRefs(f.ty, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      return;
    case 'open_rec':
    case 'table':
    case 'row': {
      const sc = normalizeISchema(t.schema);
      for (const e of sc.entries) {
        collectIColKeyOwnRefs(e.key, boundIds, onOwnFreeSkolem);
        collectITyOwnRefs(e.ty, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      }
      if (sc.tail.tag === 'slush') {
        collectITyOwnRefs(sc.tail.ty, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      } else if (sc.tail.tag === 'rskolem' && !boundIds.has(sc.tail.id)) {
        onOwnFreeSkolem(sc.tail.id);
      } else if (
        sc.tail.tag === 'ruvar' &&
        sc.tail.generalizedParamId !== undefined &&
        !boundIds.has(sc.tail.generalizedParamId)
      ) {
        onOwnFreeSkolem(sc.tail.generalizedParamId);
      }
      return;
    }
    case 'ref':
    case 'raw_array':
      collectITyOwnRefs(t.ty, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      return;
    case 'data':
      if (t.adtId >= baseAdts && t.adtId < baseAdts + numAdts) {
        onOwnAdt(t.adtId - baseAdts);
      }
      for (const a of t.args) collectITyOwnRefs(a.ty, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      return;
    case 'refine':
      if (
        ownRefineInfo !== undefined &&
        t.refineId >= ownRefineInfo.baseRefines &&
        t.refineId < ownRefineInfo.baseRefines + ownRefineInfo.numRefines
      ) {
        ownRefineInfo.onOwnRefine(t.refineId - ownRefineInfo.baseRefines);
      }
      for (const a of t.args) collectITyOwnRefs(a.ty, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      collectITyOwnRefs(t.unfolded, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      return;
    case 'union':
      collectITyOwnRefs(t.left, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      collectITyOwnRefs(t.right, boundIds, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, seenMu, ownRefineInfo);
      return;
  }
}

function collectIColKeyOwnRefs(k0: IColKey, boundIds: ReadonlySet<number>, onOwnFreeSkolem: (id: number) => void): void {
  const k = derefKey(k0);
  if (k.tag === 'kskolem' && !boundIds.has(k.id)) {
    onOwnFreeSkolem(k.id);
  } else if (k.tag === 'kuvar' && k.generalizedParamId !== undefined && !boundIds.has(k.generalizedParamId)) {
    onOwnFreeSkolem(k.generalizedParamId);
  }
}

function collectSchemeOwnRefs(
  scheme: PolyScheme,
  baseAdts: number,
  numAdts: number,
  onOwnAdt: (offset: number) => void,
  onOwnFreeSkolem: (id: number) => void,
  ownRefineInfo?: { readonly baseRefines: number; readonly numRefines: number; readonly onOwnRefine: (offset: number) => void }
): void {
  const bound = new Set<number>();
  for (const b of scheme.binders) {
    if (b.kind === 'key' || b.kind === 'row') {
      for (const av of b.avoid) collectIColKeyOwnRefs(av, bound, onOwnFreeSkolem);
    }
    bound.add(b.id);
  }
  collectITyOwnRefs(scheme.bodyTy, bound, baseAdts, numAdts, onOwnAdt, onOwnFreeSkolem, undefined, ownRefineInfo);
}

class RelEncoder {
  readonly origins: string[] = ['self'];
  private readonly originMap = new Map<string, number>([['self', 0]]);
  private readonly bndMap = new Map<number, number>();
  private nextBnd = 0;

  constructor(
    private readonly session: StaticModuleSession,
    private readonly selfCm: SessionCachedModule,
    private readonly selfSymbols: ModuleOwnSymbols,
    private readonly symbolicSelfForHash: boolean
  ) {}

  private originIdx(cm: SessionCachedModule): number {
    if (cm === this.selfCm) return 0;
    let idx = this.originMap.get(cm.key);
    if (idx === undefined) {
      idx = this.origins.length;
      this.origins.push(cm.key);
      this.originMap.set(cm.key, idx);
    }
    return idx;
  }

  encodeDefRef(defIdx: number): RelSymRef {
    const owner = findDefOwner(this.session, this.selfCm, defIdx);
    const localOffset = defIdx - owner.unit.baseDefs;
    if (owner === this.selfCm && !this.symbolicSelfForHash) {
      return [0, localOffset];
    }
    const tbl = owner === this.selfCm ? this.selfSymbols : ensureModuleSymbolsAndHash(this.session, owner).symbols;
    const sym = tbl.defOffsetToSym.get(localOffset);
    if (sym === undefined) {
      if (owner === this.selfCm) return [0, localOffset];
      throw new Error(`Module store: external defIdx ${defIdx} (offset ${localOffset}) has no export symbol in ${owner.key}`);
    }
    const oIdx = owner === this.selfCm ? 0 : this.originIdx(owner);
    return oIdx === 0 && !this.symbolicSelfForHash ? [0, localOffset] : [oIdx === 0 ? -1 : oIdx, sym] as any;
  }

  encodeAdtRef(adtId: number): RelSymRef {
    const owner = findAdtOwner(this.session, this.selfCm, adtId);
    const localOffset = adtId - owner.unit.baseAdts;
    if (owner === this.selfCm && !this.symbolicSelfForHash) {
      return [0, localOffset];
    }
    const tbl = owner === this.selfCm ? this.selfSymbols : ensureModuleSymbolsAndHash(this.session, owner).symbols;
    const sym = tbl.adtOffsetToSym.get(localOffset);
    if (sym === undefined) {
      if (owner === this.selfCm) return [0, localOffset];
      throw new Error(`Module store: external adtId ${adtId} (offset ${localOffset}) has no export symbol in ${owner.key}`);
    }
    const oIdx = owner === this.selfCm ? 0 : this.originIdx(owner);
    return oIdx === 0 && !this.symbolicSelfForHash ? [0, localOffset] : [oIdx === 0 ? -1 : oIdx, sym] as any;
  }

  encodeRefineRef(refineId: number): RelSymRef {
    const owner = findRefineOwner(this.session, this.selfCm, refineId);
    const localOffset = refineId - (owner.baseRefines ?? 0);
    if (owner === this.selfCm && !this.symbolicSelfForHash) {
      return [0, localOffset];
    }
    const tbl = owner === this.selfCm ? this.selfSymbols : ensureModuleSymbolsAndHash(this.session, owner).symbols;
    const sym = tbl.refineOffsetToSym.get(localOffset);
    if (sym === undefined) {
      if (owner === this.selfCm) return [0, localOffset];
      throw new Error(`Module store: external refineId ${refineId} (offset ${localOffset}) has no export symbol in ${owner.key}`);
    }
    const oIdx = owner === this.selfCm ? 0 : this.originIdx(owner);
    return oIdx === 0 && !this.symbolicSelfForHash ? [0, localOffset] : [oIdx === 0 ? -1 : oIdx, sym] as any;
  }

  encodeValIndex(vi: IValIndex): RelIValIndex {
    if (vi.kind === 'global') {
      return { k: 'g', d: this.encodeDefRef(vi.defIdx), dr: vi.derefTopRef, l: vi.label };
    }
    if (vi.kind === 'param') {
      return { k: 'p', ad: vi.arrowDepth, i: vi.paramIdx, l: vi.label };
    }
    throw new Error(`Module store: local value index '${vi.label}' cannot escape into module exports`);
  }

  encodeFreeSkolemRef(skolemId: number): RelSymRef {
    const owner = findFreeSkolemOwner(this.session, this.selfCm, skolemId);
    const tbl = owner === this.selfCm ? this.selfSymbols : ensureModuleSymbolsAndHash(this.session, owner).symbols;
    const sym = tbl.freeSkolemIdToSym.get(skolemId);
    if (sym === undefined) {
      throw new Error(`Module store: unbound skolemId ${skolemId} in ${this.selfCm.key}`);
    }
    if (owner === this.selfCm && !this.symbolicSelfForHash) {
      const idx = tbl.freeSkolemOrderedSyms.indexOf(sym);
      return [0, idx];
    }
    const oIdx = owner === this.selfCm ? -1 : this.originIdx(owner);
    return [oIdx, sym] as any;
  }

  withFreshBinderScope<T>(fn: () => T): T {
    const savedKeys = new Map(this.bndMap);
    const savedNext = this.nextBnd;
    try {
      return fn();
    } finally {
      this.bndMap.clear();
      for (const [k, v] of savedKeys) this.bndMap.set(k, v);
      this.nextBnd = savedNext;
    }
  }

  bindId(rawId: number): number {
    const b = this.nextBnd++;
    this.bndMap.set(rawId, b);
    return b;
  }

  encodeColKey(k0: IColKey): RelIColKey {
    const k = derefKey(k0);
    switch (k.tag) {
      case 'klit':
        return { t: 'lit', n: k.name };
      case 'kdb':
        return { t: 'db', i: k.idx };
      case 'kskolem': {
        const b = this.bndMap.get(k.id);
        if (b !== undefined) return { t: 'bnd', b, n: this.symbolicSelfForHash ? '' : k.name };
        return { t: 'free', r: this.encodeFreeSkolemRef(k.id), n: k.name };
      }
      case 'kuvar': {
        if (k.generalizedParamId !== undefined) {
          const b = this.bndMap.get(k.generalizedParamId);
          if (b !== undefined) return { t: 'bnd', b, n: '' };
          return { t: 'free', r: this.encodeFreeSkolemRef(k.generalizedParamId), n: 'K' };
        }
        throw new Error(`Module store: unsolved kuvar ${k.id}`);
      }
    }
  }

  encodeSchema(s0: ISchema, seenMu: Map<number, number>): RelISchema {
    const s = normalizeISchema(s0);
    const entries = s.entries.map((e) => ({ k: this.encodeColKey(e.key), ty: this.encodeITyInner(e.ty, seenMu) }));
    let tail: RelIRowTail;
    switch (s.tail.tag) {
      case 'closed':
        tail = { t: 'closed' };
        break;
      case 'slush':
        tail = { t: 'slush', ty: this.encodeITyInner(s.tail.ty, seenMu) };
        break;
      case 'rdb':
        tail = { t: 'db', i: s.tail.idx };
        break;
      case 'rskolem': {
        const b = this.bndMap.get(s.tail.id);
        tail =
          b !== undefined
            ? { t: 'bnd', b, n: this.symbolicSelfForHash ? '' : s.tail.name }
            : { t: 'free', r: this.encodeFreeSkolemRef(s.tail.id), n: s.tail.name };
        break;
      }
      case 'ruvar': {
        if (s.tail.generalizedParamId !== undefined) {
          const b = this.bndMap.get(s.tail.generalizedParamId);
          tail =
            b !== undefined
              ? { t: 'bnd', b, n: '' }
              : { t: 'free', r: this.encodeFreeSkolemRef(s.tail.generalizedParamId), n: 'R' };
          break;
        }
        throw new Error(`Module store: unsolved ruvar ${s.tail.id}`);
      }
    }
    return { entries, tail, ordered: s.ordered };
  }

  encodeBinders(binders: readonly IPolyBinder[]): RelIPolyBinder[] {
    const out: RelIPolyBinder[] = [];
    for (const b of binders) {
      if (b.kind === 'ty') {
        const bi = this.bindId(b.id);
        out.push({
          k: 'ty',
          b: bi,
          ...(!this.symbolicSelfForHash && b.name !== undefined ? { n: b.name } : {}),
          ...(b.surfaceIdx !== undefined ? { s: b.surfaceIdx } : {}),
        });
      } else if (b.kind === 'key') {
        const av = b.avoid.map((a) => this.encodeColKey(a));
        const bi = this.bindId(b.id);
        out.push({
          k: 'key',
          b: bi,
          ...(!this.symbolicSelfForHash && b.name !== undefined ? { n: b.name } : {}),
          ...(b.surfaceIdx !== undefined ? { s: b.surfaceIdx } : {}),
          av,
        });
      } else {
        const av = b.avoid.map((a) => this.encodeColKey(a));
        const bi = this.bindId(b.id);
        out.push({
          k: 'row',
          b: bi,
          ...(!this.symbolicSelfForHash && b.name !== undefined ? { n: b.name } : {}),
          ...(b.surfaceIdx !== undefined ? { s: b.surfaceIdx } : {}),
          av,
        });
      }
    }
    return out;
  }

  encodeITy(t0: ITy): RelITy {
    return this.encodeITyInner(t0, new Map<number, number>());
  }

  private encodeITyInner(t0: ITy, seenMu: Map<number, number>): RelITy {
    const t = deref(t0);
    switch (t.tag) {
      case 'num':
      case 'str':
      case 'bool':
      case 'nothing':
      case 'top':
      case 'bot':
        return { t: t.tag };
      case 'sing_str':
        return { t: 'sing_str', k: this.encodeColKey(t.key) };
      case 'dbvar':
        return { t: 'db', i: t.idx };
      case 'skolem': {
        const b = this.bndMap.get(t.id);
        if (b !== undefined) return { t: 'bnd', b, n: this.symbolicSelfForHash ? '' : t.name };
        return { t: 'free', r: this.encodeFreeSkolemRef(t.id), n: t.name };
      }
      case 'uvar': {
        if (t.generalizedParamId !== undefined) {
          const b = this.bndMap.get(t.generalizedParamId);
          if (b !== undefined) return { t: 'bnd', b, n: '' };
          return { t: 'free', r: this.encodeFreeSkolemRef(t.generalizedParamId), n: 'T' };
        }
        throw new Error(`Module store: unsolved uvar ${t.id}`);
      }
      case 'arrow':
        return {
          t: 'arrow',
          p: t.params.map((p) => this.encodeITyInner(p, seenMu)),
          r: this.encodeITyInner(t.ret, seenMu),
        };
      case 'meth':
        return {
          t: 'meth',
          s: this.encodeITyInner(t.selfTy, seenMu),
          f: this.encodeITyInner(t.fnTy, seenMu),
        };
      case 'forall_skolem':
        return this.withFreshBinderScope(() => {
          const b = this.bindId(t.paramId);
          return {
            t: 'fa_sk',
            b,
            ...(t.surfaceIdx !== undefined ? { s: t.surfaceIdx } : {}),
            body: this.encodeITyInner(t.body, seenMu),
          };
        });
      case 'forall_db':
        return { t: 'fa_db', body: this.encodeITyInner(t.body, seenMu) };
      case 'forall_key_skolem':
        return this.withFreshBinderScope(() => {
          const av = t.avoid.map((a) => this.encodeColKey(a));
          const b = this.bindId(t.paramId);
          return {
            t: 'fak_sk',
            b,
            ...(t.surfaceIdx !== undefined ? { s: t.surfaceIdx } : {}),
            av,
            body: this.encodeITyInner(t.body, seenMu),
          };
        });
      case 'forall_key_db':
        return {
          t: 'fak_db',
          av: t.avoid.map((a) => this.encodeColKey(a)),
          body: this.encodeITyInner(t.body, seenMu),
        };
      case 'forall_row_skolem':
        return this.withFreshBinderScope(() => {
          const av = t.avoid.map((a) => this.encodeColKey(a));
          const b = this.bindId(t.paramId);
          return {
            t: 'far_sk',
            b,
            ...(t.surfaceIdx !== undefined ? { s: t.surfaceIdx } : {}),
            av,
            body: this.encodeITyInner(t.body, seenMu),
          };
        });
      case 'forall_row_db':
        return {
          t: 'far_db',
          av: t.avoid.map((a) => this.encodeColKey(a)),
          body: this.encodeITyInner(t.body, seenMu),
        };
      case 'mu_db':
        return { t: 'mu_db', body: this.encodeITyInner(t.body, seenMu) };
      case 'imu_obj': {
        const hit = seenMu.get(t.paramId);
        if (hit !== undefined) return { t: 'mu_ref', m: hit };
        const m = seenMu.size;
        seenMu.set(t.paramId, m);
        return {
          t: 'mu_obj',
          m,
          f: t.fields.map((f) => ({ n: f.name, ty: this.encodeITyInner(f.ty, seenMu) })),
        };
      }
      case 'tuple':
        return { t: 'tup', e: t.elems.map((e) => this.encodeITyInner(e, seenMu)) };
      case 'record':
        return { t: 'rec', f: t.fields.map((f) => ({ n: f.name, ty: this.encodeITyInner(f.ty, seenMu) })) };
      case 'open_rec':
        return { t: 'orec', sc: this.encodeSchema(t.schema, seenMu) };
      case 'table':
        return { t: 'tbl', sc: this.encodeSchema(t.schema, seenMu) };
      case 'row':
        return { t: 'row', sc: this.encodeSchema(t.schema, seenMu) };
      case 'ref':
        return { t: 'ref', ty: this.encodeITyInner(t.ty, seenMu) };
      case 'raw_array':
        return { t: 'arr', ty: this.encodeITyInner(t.ty, seenMu) };
      case 'data':
        return {
          t: 'data',
          a: this.encodeAdtRef(t.adtId),
          args: t.args.map((a) => ({ v: a.variance, ty: this.encodeITyInner(a.ty, seenMu) })),
        };
      case 'refine':
        return {
          t: 'refine',
          rf: this.encodeRefineRef(t.refineId),
          args: t.args.map((a) => ({ v: a.variance, ty: this.encodeITyInner(a.ty, seenMu) })),
          vargs: t.valArgs.map((va) => this.encodeValIndex(va)),
          unf: this.encodeITyInner(t.unfolded, seenMu),
        };
      case 'union':
        return { t: 'union', l: this.encodeITyInner(t.left, seenMu), r: this.encodeITyInner(t.right, seenMu) };
    }
  }

  encodeScheme(scheme: PolyScheme): RelPolyScheme {
    return this.withFreshBinderScope(() => {
      const binders = this.encodeBinders(scheme.binders);
      const body = this.encodeITy(scheme.bodyTy);
      return { binders, body };
    });
  }

  encodeValRef(v: GlobalValRef): RelGlobalValRef {
    if (v.kind === 'internal-prim') {
      throw new Error(`Internal primitive '${v.primName}' cannot be serialized in module exports`);
    }
    if (v.kind === 'def') {
      return {
        kind: 'def',
        def: this.encodeDefRef(v.defIdx),
        scheme: this.encodeScheme(v.scheme),
        ...(v.ctorOrigin ? { ctorOrigin: v.ctorOrigin } : {}),
      };
    }
    if (v.kind === 'val') {
      return {
        kind: 'val',
        def: this.encodeDefRef(v.defIdx),
        ty: this.encodeITy(v.ty),
        ...(v.scheme ? { scheme: this.encodeScheme(v.scheme) } : {}),
        ...(v.ctorOrigin ? { ctorOrigin: v.ctorOrigin } : {}),
        ...(v.builtinName ? { builtinName: v.builtinName } : {}),
      };
    }
    return {
      kind: 'topref',
      def: this.encodeDefRef(v.defIdx),
      elemTy: this.encodeITy(v.elemTy),
      mutable: v.mutable,
    };
  }

  encodeTypeBinding(tb: TypeBinding): RelTypeBinding {
    if (tb.kind === 'adt') {
      return { kind: 'adt', adt: this.encodeAdtRef(tb.adtId) };
    }
    if (tb.kind === 'refine') {
      return { kind: 'refine', rf: this.encodeRefineRef(tb.refineId) };
    }
    return this.withFreshBinderScope(() => {
      const binders = this.encodeBinders(tb.binders);
      const body = this.encodeITy(tb.body);
      return { kind: 'alias', binders, body };
    });
  }

  encodeModuleExports(exp: ModuleExports): RelModuleExports {
    const valKeys = Array.from(exp.values.keys()).sort();
    const tyKeys = Array.from(exp.types.keys()).sort();
    const adtKeys = Array.from(exp.adts.keys()).sort();
    const modKeys = Array.from(exp.modules.keys()).sort();
    return {
      values: valKeys.map((k) => [k, this.encodeValRef(exp.values.get(k)!)]),
      types: tyKeys.map((k) => [k, this.encodeTypeBinding(exp.types.get(k)!)]),
      adts: adtKeys.map((k) => [k, this.encodeAdtRef(exp.adts.get(k)!)]),
      modules: modKeys.map((k) => [k, this.encodeModuleExports(exp.modules.get(k)!)]),
    };
  }

  encodeCoreValIndex(vi: ValIndex): any {
    switch (vi.kind) {
      case 'global':
        return { k: 'g', d: this.encodeDefRef(vi.defIdx), dr: vi.derefTopRef };
      case 'local':
        return { k: 'l', i: vi.idx };
      case 'param':
        return { k: 'p', ad: vi.arrowDepth, i: vi.paramIdx };
      case 'unres':
        return { k: 'u' };
    }
  }

  encodeCoreTy(ty: Ty): any {
    switch (ty.tag) {
      case 'num':
      case 'str':
      case 'bool':
      case 'nothing':
      case 'top':
      case 'bot':
      case 'tvar':
      case 'sing-str':
        return ty;
      case 'arrow':
        return { tag: 'arrow', params: ty.params.map((p) => this.encodeCoreTy(p)), ret: this.encodeCoreTy(ty.ret) };
      case 'meth':
        return {
          tag: 'meth',
          selfTy: this.encodeCoreTy(ty.selfTy),
          fnTy: this.encodeCoreTy(ty.fnTy),
        };
      case 'forall':
      case 'mu':
        return { tag: ty.tag, body: this.encodeCoreTy(ty.body) };
      case 'forall-key':
      case 'forall-row':
        return { tag: ty.tag, avoid: ty.avoid, body: this.encodeCoreTy(ty.body) };
      case 'tuple':
        return { tag: 'tuple', elems: ty.elems.map((e) => this.encodeCoreTy(e)) };
      case 'record':
        return {
          tag: 'record',
          fields: ty.fields.map((f) => ({ name: f.name, ty: this.encodeCoreTy(f.ty) })),
        };
      case 'open-rec':
      case 'table':
      case 'row':
        return { tag: ty.tag, schema: this.encodeCoreSchema(ty.schema) };
      case 'ref':
      case 'raw-array':
        return { tag: ty.tag, ty: this.encodeCoreTy(ty.ty) };
      case 'data':
        return {
          tag: 'data',
          adtRef: this.encodeAdtRef(ty.adtId),
          args: ty.args.map((a) => ({ variance: a.variance, ty: this.encodeCoreTy(a.ty) })),
        };
      case 'refine':
        return {
          tag: 'refine',
          refineRef: this.encodeRefineRef(ty.refineId),
          args: ty.args.map((a) => ({ variance: a.variance, ty: this.encodeCoreTy(a.ty) })),
          valArgs: ty.valArgs.map((va) => this.encodeCoreValIndex(va)),
          unfolded: this.encodeCoreTy(ty.unfolded),
        };
      case 'union':
        return { tag: 'union', left: this.encodeCoreTy(ty.left), right: this.encodeCoreTy(ty.right) };
    }
  }

  encodeCoreSchema(s: Schema): any {
    return {
      entries: s.entries.map((e) => ({ key: e.key, ty: this.encodeCoreTy(e.ty) })),
      tail: s.tail.tag === 'slush' ? { tag: 'slush', ty: this.encodeCoreTy(s.tail.ty) } : s.tail,
      ordered: s.ordered,
    };
  }

  encodeAdtDecl(a: AdtDecl): any {
    return {
      name: a.name,
      variances: a.variances,
      variants: a.variants.map((v) => ({
        name: v.name,
        isSingleton: v.isSingleton,
        fields: v.fields.map((f) => ({ name: f.name, ty: this.encodeCoreTy(f.ty) })),
      })),
      ...(a.equalsHook !== undefined
        ? {
            equalsHook: {
              def: this.encodeDefRef(a.equalsHook.defIdx),
              eqResAdt: this.encodeAdtRef(a.equalsHook.eqResAdtId),
              eqModeAdt: this.encodeAdtRef(a.equalsHook.eqModeAdtId),
            },
          }
        : {}),
    };
  }

  encodeRefineDecl(r: RefineDecl): any {
    return {
      name: r.name,
      ...(r.isInlinePred ? { isInlinePred: true } : {}),
      variances: r.variances,
      valParamTys: r.valParamTys.map((t) => this.encodeCoreTy(t)),
      baseTy: this.encodeCoreTy(r.baseTy),
      ...(r.predDefIdx !== undefined ? { predDef: this.encodeDefRef(r.predDefIdx) } : {}),
    };
  }

  encodeAdtMeta(am: AdtMeta): RelAdtMeta {
    return this.withFreshBinderScope(() => {
      const paramBnds = am.paramIds.map((pid) => this.bindId(pid));
      const variantFieldITys = am.variantFieldITys.map((vf) =>
        vf.map((f) => ({ n: f.name, ty: this.encodeITy(f.ty) }))
      );
      const variantElemITys = am.variantElemITys.map((vf) =>
        vf.map((f) => ({ n: f.name, ty: this.encodeITy(f.ty) }))
      );
      const methNames = Array.from(am.methods.keys()).sort();
      const methods: RelAdtMethodInfo[] = methNames.map((mName) => {
        const m = am.methods.get(mName)!;
        return this.withFreshBinderScope(() => {
          const adtParamBnds = m.adtParamIds.map((pid) => this.bindId(pid));
          const methodBinders = this.encodeBinders(m.methodBinders);
          const paramTys = m.paramTys.map((p) => this.encodeITy(p));
          const retTy = this.encodeITy(m.retTy);
          return {
            name: m.name,
            def: this.encodeDefRef(m.defIdx),
            adtParamBnds,
            methodBinders,
            paramTys,
            retTy,
          };
        });
      });
      return {
        name: am.name,
        paramBnds,
        variances: am.variances.slice(),
        variants: am.variants.map((v) => ({
          name: v.name,
          isSingleton: v.isSingleton,
          fields: v.fields.map((f) => ({ name: f.name, ty: this.encodeCoreTy(f.ty) })),
        })),
        variantFieldITys,
        variantElemITys,
        variantFieldMutable: am.variantFieldMutable.map((r) => r.slice()),
        methods,
        isAdtDef: am.isAdtDefIdx >= 0 ? this.encodeDefRef(am.isAdtDefIdx) : null,
        variantCtorDefs: am.variantCtorDefIdxs.map((d) => this.encodeDefRef(d)),
        variantPredDefs: am.variantPredDefIdxs.map((d) => this.encodeDefRef(d)),
      };
    });
  }

  encodeSlotSig(sig: SessionSlotSig): RelSlotSig {
    const closedTy = this.encodeCoreTy(sig.closedTy);
    const scheme = this.withFreshBinderScope(() => {
      const binders = this.encodeBinders(sig.binders);
      const body = this.encodeITy(sig.scheme.bodyTy);
      return { binders, body };
    });
    return {
      name: sig.name,
      binders: scheme.binders,
      closedTy,
      scheme,
    };
  }

  encodeRefineMeta(rm: RefineMeta): RelRefineMeta {
    return this.withFreshBinderScope(() => {
      const binders = this.encodeBinders(rm.binders);
      const valParams = rm.valParams.map((vp) => ({ n: vp.name, ty: this.encodeITy(vp.ty) }));
      const baseTy = this.encodeITy(rm.baseTy);
      return {
        name: rm.name,
        isInlinePred: rm.isInlinePred,
        ...(rm.inlinePredKey !== undefined ? { inlinePredKey: rm.inlinePredKey } : {}),
        binders,
        variances: rm.variances.slice(),
        valParams,
        baseTy,
        hasPredicate: rm.hasPredicate,
        predDef: rm.predDefIdx >= 0 ? this.encodeDefRef(rm.predDefIdx) : null,
      };
    });
  }

  encodeLoc(loc: Loc | undefined, ownUri: string): RelLoc | undefined {
    if (!loc) return undefined;
    if (loc.$name === 'builtin') {
      return [0, (loc as Builtin).moduleName];
    }
    const sl = loc as Srcloc;
    return [1, sl.source === ownUri ? 0 : sl.source, sl.startLine, sl.startColumn, sl.startChar, sl.endLine, sl.endColumn, sl.endChar];
  }

  encodeFixSig(s: FixSig): any {
    return {
      ...(s.name !== undefined ? { name: s.name } : {}),
      ...(s.tyArity !== undefined ? { tyArity: s.tyArity } : {}),
      ...(s.binders !== undefined ? { binders: s.binders } : {}),
      params: s.params.map((p) => this.encodeCoreTy(p)),
      ret: this.encodeCoreTy(s.ret),
    };
  }

  encodePolyArg(pa: PolyArg): any {
    if (pa.tag === 'ty') return { tag: 'ty', ty: this.encodeCoreTy(pa.ty) };
    if (pa.tag === 'key') return pa;
    return { tag: 'row', schema: this.encodeCoreSchema(pa.schema) };
  }

  encodeLit(lit: Lit): any {
    if (lit.tag !== 'num') return lit;
    if (lit.val.tag === 'exact') {
      return { tag: 'num', val: { tag: 'exact', num: lit.val.num.toString(), den: lit.val.den.toString() } };
    }
    return { tag: 'num', val: { tag: 'rough', bits: lit.val.bits.toString() } };
  }

  encodeExpr(e: Expr, ownUri: string, usedExtDefs: Map<string, [string, string]>): any {
    const loc = this.encodeLoc(e.loc, ownUri);
    const withLoc = (obj: any): any => (loc !== undefined ? { ...obj, loc } : obj);
    switch (e.tag) {
      case 'bvar':
      case 'ref-val':
      case 'arr-val':
        return withLoc({ ...e, loc: undefined });
      case 'gvar': {
        const ref = this.encodeDefRef(e.idx);
        if (ref[0] > 0) {
          const originKey = this.origins[ref[0]];
          usedExtDefs.set(`${originKey}\0${ref[1]}`, [originKey, String(ref[1])]);
        }
        return withLoc({ tag: 'gvar', defRef: ref });
      }
      case 'lit':
        return withLoc({ tag: 'lit', lit: this.encodeLit(e.lit) });
      case 'lam':
        return withLoc({
          tag: 'lam',
          params: e.params.map((p) => this.encodeCoreTy(p)),
          body: this.encodeExpr(e.body, ownUri, usedExtDefs),
        });
      case 'rec-lam':
        return withLoc({
          tag: 'rec-lam',
          sigs: e.sigs.map((s) => this.encodeFixSig(s)),
          bodies: e.bodies.map((b) => this.encodeExpr(b, ownUri, usedExtDefs)),
          idx: e.idx,
          ...(e.tyArgs ? { tyArgs: e.tyArgs.map((t) => this.encodeCoreTy(t)) } : {}),
          ...(e.polyArgs ? { polyArgs: e.polyArgs.map((p) => this.encodePolyArg(p)) } : {}),
        });
      case 'letrec':
        return withLoc({
          tag: 'letrec',
          sigs: e.sigs.map((s) => this.encodeFixSig(s)),
          bodies: e.bodies.map((b) => this.encodeExpr(b, ownUri, usedExtDefs)),
          body: this.encodeExpr(e.body, ownUri, usedExtDefs),
        });
      case 'meth-val':
        return withLoc({
          tag: 'meth-val',
          selfTy: this.encodeCoreTy(e.selfTy),
          fnBody: this.encodeExpr(e.fnBody, ownUri, usedExtDefs),
        });
      case 'inst-fields':
        return withLoc({
          tag: 'inst-fields',
          expr: this.encodeExpr(e.expr, ownUri, usedExtDefs),
          insts: e.insts.map((fi) => ({
            name: fi.name,
            polyArgs: fi.polyArgs.map((pa) => this.encodePolyArg(pa)),
            params: fi.params.map((p) => this.encodeCoreTy(p)),
          })),
        });
      case 'ty-lam':
      case 'unfold':
      case 'raise':
        return withLoc({ tag: e.tag, ...('body' in e ? { body: this.encodeExpr(e.body, ownUri, usedExtDefs) } : { expr: this.encodeExpr((e as any).expr, ownUri, usedExtDefs) }) });
      case 'ty-app':
      case 'fold':
      case 'sub':
        return withLoc({
          tag: e.tag,
          expr: this.encodeExpr(e.expr, ownUri, usedExtDefs),
          ty: this.encodeCoreTy(e.ty),
        });
      case 'key-lam':
      case 'row-lam':
        return withLoc({
          tag: e.tag,
          avoid: e.avoid,
          body: this.encodeExpr(e.body, ownUri, usedExtDefs),
        });
      case 'key-app':
        return withLoc({ tag: 'key-app', expr: this.encodeExpr(e.expr, ownUri, usedExtDefs), key: e.key });
      case 'row-app':
        return withLoc({
          tag: 'row-app',
          expr: this.encodeExpr(e.expr, ownUri, usedExtDefs),
          schema: this.encodeCoreSchema(e.schema),
        });
      case 'tuple':
        return withLoc({
          tag: 'tuple',
          ...(e.allocId !== undefined ? { allocId: e.allocId } : {}),
          elems: e.elems.map((el) => this.encodeExpr(el, ownUri, usedExtDefs)),
        });
      case 'tuple-get':
        return withLoc({ tag: 'tuple-get', tup: this.encodeExpr(e.tup, ownUri, usedExtDefs), idx: e.idx });
      case 'record':
      case 'row-lit':
        return withLoc({
          tag: e.tag,
          ...(e.allocId !== undefined ? { allocId: e.allocId } : {}),
          fields: e.fields.map((f) => ({ name: f.name, expr: this.encodeExpr(f.expr, ownUri, usedExtDefs) })),
        });
      case 'rec-extend':
        return withLoc({
          tag: 'rec-extend',
          base: this.encodeExpr(e.base, ownUri, usedExtDefs),
          updates: e.updates.map((u) => ({ name: u.name, expr: this.encodeExpr(u.expr, ownUri, usedExtDefs) })),
        });
      case 'get-field':
      case 'get-field-direct':
        return withLoc({ tag: e.tag, expr: this.encodeExpr(e.expr, ownUri, usedExtDefs), field: e.field });
      case 'row-lit1':
        return withLoc({
          tag: 'row-lit1',
          col: this.encodeExpr(e.col, ownUri, usedExtDefs),
          val: this.encodeExpr(e.val, ownUri, usedExtDefs),
        });
      case 'row-get':
      case 'row-has':
        return withLoc({
          tag: e.tag,
          row: this.encodeExpr(e.row, ownUri, usedExtDefs),
          col: this.encodeExpr(e.col, ownUri, usedExtDefs),
        });
      case 'row-col-count':
      case 'table-empty-from-row':
        return withLoc({ tag: e.tag, row: this.encodeExpr(e.row, ownUri, usedExtDefs) });
      case 'row-col-name-n':
        return withLoc({
          tag: 'row-col-name-n',
          row: this.encodeExpr(e.row, ownUri, usedExtDefs),
          idx: this.encodeExpr(e.idx, ownUri, usedExtDefs),
        });
      case 'table-lit':
        return withLoc({
          tag: 'table-lit',
          ...(e.allocId !== undefined ? { allocId: e.allocId } : {}),
          cols: e.cols,
          colTys: e.colTys.map((t) => this.encodeCoreTy(t)),
          rows: e.rows.map((r) => r.map((c) => this.encodeExpr(c, ownUri, usedExtDefs))),
        });
      case 'table-empty1':
        return withLoc({
          tag: 'table-empty1',
          col: this.encodeExpr(e.col, ownUri, usedExtDefs),
          valTy: this.encodeCoreTy(e.valTy),
        });
      case 'table-len':
      case 'table-col-count':
      case 'table-empty':
        return withLoc({ tag: e.tag, tbl: this.encodeExpr(e.tbl, ownUri, usedExtDefs) });
      case 'table-col-name-n':
      case 'table-row-n':
        return withLoc({
          tag: e.tag,
          tbl: this.encodeExpr(e.tbl, ownUri, usedExtDefs),
          idx: this.encodeExpr(e.idx, ownUri, usedExtDefs),
        });
      case 'table-cell':
        return withLoc({
          tag: 'table-cell',
          tbl: this.encodeExpr(e.tbl, ownUri, usedExtDefs),
          rowIdx: this.encodeExpr(e.rowIdx, ownUri, usedExtDefs),
          col: this.encodeExpr(e.col, ownUri, usedExtDefs),
        });
      case 'table-cell-index':
        return withLoc({
          tag: 'table-cell-index',
          tbl: this.encodeExpr(e.tbl, ownUri, usedExtDefs),
          rowIdx: this.encodeExpr(e.rowIdx, ownUri, usedExtDefs),
          colIdx: this.encodeExpr(e.colIdx, ownUri, usedExtDefs),
        });
      case 'table-row':
        return withLoc({
          tag: 'table-row',
          tbl: this.encodeExpr(e.tbl, ownUri, usedExtDefs),
          args: e.args.map((a) => this.encodeExpr(a, ownUri, usedExtDefs)),
        });
      case 'table-add-row':
        return withLoc({
          tag: 'table-add-row',
          tbl: this.encodeExpr(e.tbl, ownUri, usedExtDefs),
          row: this.encodeExpr(e.row, ownUri, usedExtDefs),
        });
      case 'table-stack':
      case 'table-hconcat':
        return withLoc({
          tag: e.tag,
          t1: this.encodeExpr(e.t1, ownUri, usedExtDefs),
          t2: this.encodeExpr(e.t2, ownUri, usedExtDefs),
        });
      case 'table-replace-col':
        return withLoc({
          tag: 'table-replace-col',
          tbl: this.encodeExpr(e.tbl, ownUri, usedExtDefs),
          col: this.encodeExpr(e.col, ownUri, usedExtDefs),
          valsTbl: this.encodeExpr(e.valsTbl, ownUri, usedExtDefs),
        });
      case 'table-drop':
        return withLoc({
          tag: 'table-drop',
          tbl: this.encodeExpr(e.tbl, ownUri, usedExtDefs),
          col: this.encodeExpr(e.col, ownUri, usedExtDefs),
        });
      case 'table-rename':
        return withLoc({
          tag: 'table-rename',
          tbl: this.encodeExpr(e.tbl, ownUri, usedExtDefs),
          oldCol: this.encodeExpr(e.oldCol, ownUri, usedExtDefs),
          newCol: this.encodeExpr(e.newCol, ownUri, usedExtDefs),
        });
      case 'table-select':
        return withLoc({
          tag: 'table-select',
          tbl: this.encodeExpr(e.tbl, ownUri, usedExtDefs),
          cols: e.cols.map((c) => this.encodeExpr(c, ownUri, usedExtDefs)),
        });
      case 'alloc-ref':
        return withLoc({
          tag: 'alloc-ref',
          ty: this.encodeCoreTy(e.ty),
          init: this.encodeExpr(e.init, ownUri, usedExtDefs),
        });
      case 'alloc-uninit':
        return withLoc({
          tag: 'alloc-uninit',
          ty: this.encodeCoreTy(e.ty),
          ...(e.name !== undefined ? { name: e.name } : {}),
        });
      case 'deref':
        return withLoc({ tag: 'deref', refExpr: this.encodeExpr(e.refExpr, ownUri, usedExtDefs) });
      case 'set-ref':
        return withLoc({
          tag: 'set-ref',
          refExpr: this.encodeExpr(e.refExpr, ownUri, usedExtDefs),
          val: this.encodeExpr(e.val, ownUri, usedExtDefs),
        });
      case 'raw-array-lit':
        return withLoc({
          tag: 'raw-array-lit',
          elemTy: this.encodeCoreTy(e.elemTy),
          elems: e.elems.map((el) => this.encodeExpr(el, ownUri, usedExtDefs)),
        });
      case 'raw-array-of':
        return withLoc({
          tag: 'raw-array-of',
          elemTy: this.encodeCoreTy(e.elemTy),
          init: this.encodeExpr(e.init, ownUri, usedExtDefs),
          count: this.encodeExpr(e.count, ownUri, usedExtDefs),
        });
      case 'raw-array-get':
        return withLoc({
          tag: 'raw-array-get',
          arr: this.encodeExpr(e.arr, ownUri, usedExtDefs),
          idx: this.encodeExpr(e.idx, ownUri, usedExtDefs),
        });
      case 'raw-array-set':
        return withLoc({
          tag: 'raw-array-set',
          arr: this.encodeExpr(e.arr, ownUri, usedExtDefs),
          idx: this.encodeExpr(e.idx, ownUri, usedExtDefs),
          val: this.encodeExpr(e.val, ownUri, usedExtDefs),
        });
      case 'raw-array-len':
        return withLoc({ tag: 'raw-array-len', arr: this.encodeExpr(e.arr, ownUri, usedExtDefs) });
      case 'adt-ctor': {
        if (e.args.length === 2 && e.args[1].tag === 'adt-ctor') {
          const frames: any[] = [];
          let cur: Expr = e;
          while (cur.tag === 'adt-ctor' && cur.args.length === 2) {
            const cLoc = this.encodeLoc(cur.loc, ownUri);
            frames.push({
              adtRef: this.encodeAdtRef(cur.adtId),
              varIdx: cur.varIdx,
              tyArgs: cur.tyArgs.map((t) => this.encodeCoreTy(t)),
              ...(cur.allocId !== undefined ? { allocId: cur.allocId } : {}),
              headArg: this.encodeExpr(cur.args[0], ownUri, usedExtDefs),
              ...(cLoc !== undefined ? { loc: cLoc } : {}),
            });
            cur = cur.args[1];
          }
          return {
            tag: 'adt-spine',
            frames,
            tail: this.encodeExpr(cur, ownUri, usedExtDefs),
          };
        }
        return withLoc({
          tag: 'adt-ctor',
          adtRef: this.encodeAdtRef(e.adtId),
          varIdx: e.varIdx,
          tyArgs: e.tyArgs.map((t) => this.encodeCoreTy(t)),
          ...(e.allocId !== undefined ? { allocId: e.allocId } : {}),
          args: e.args.map((a) => this.encodeExpr(a, ownUri, usedExtDefs)),
        });
      }
      case 'cases':
        return withLoc({
          tag: 'cases',
          adtRef: this.encodeAdtRef(e.adtId),
          tyArgs: e.tyArgs.map((t) => this.encodeCoreTy(t)),
          retTy: this.encodeCoreTy(e.retTy),
          scrut: this.encodeExpr(e.scrut, ownUri, usedExtDefs),
          branches: e.branches.map((b) => ({ varIdx: b.varIdx, body: this.encodeExpr(b.body, ownUri, usedExtDefs) })),
          ...(e.elseBranch ? { elseBranch: this.encodeExpr(e.elseBranch, ownUri, usedExtDefs) } : {}),
        });
      case 'is-adt':
        return withLoc({
          tag: 'is-adt',
          adtRef: this.encodeAdtRef(e.adtId),
          expr: this.encodeExpr(e.expr, ownUri, usedExtDefs),
        });
      case 'is-variant':
        return withLoc({
          tag: 'is-variant',
          adtRef: this.encodeAdtRef(e.adtId),
          varIdx: e.varIdx,
          expr: this.encodeExpr(e.expr, ownUri, usedExtDefs),
        });
      case 'as-tag': {
        const gt =
          e.groundTag.kind === 'adt0'
            ? { kind: 'adt0', adtRef: this.encodeAdtRef(e.groundTag.adtId) }
            : e.groundTag;
        return withLoc({
          tag: 'as-tag',
          groundTag: gt,
          scrut: this.encodeExpr(e.scrut, ownUri, usedExtDefs),
          elseBranch: this.encodeExpr(e.elseBranch, ownUri, usedExtDefs),
        });
      }
      case 'app':
        return withLoc({
          tag: 'app',
          fn: this.encodeExpr(e.fn, ownUri, usedExtDefs),
          args: e.args.map((a) => this.encodeExpr(a, ownUri, usedExtDefs)),
        });
      case 'prim': {
        if (e.args.length === 2 && e.args[0].tag === 'prim') {
          const frames: any[] = [];
          let cur: Expr = e;
          while (cur.tag === 'prim' && cur.args.length === 2) {
            const fLoc = this.encodeLoc(cur.loc, ownUri);
            frames.push({
              prim: cur.prim,
              rightArg: this.encodeExpr(cur.args[1], ownUri, usedExtDefs),
              ...(fLoc !== undefined ? { loc: fLoc } : {}),
            });
            cur = cur.args[0];
          }
          return {
            tag: 'prim-spine',
            head: this.encodeExpr(cur, ownUri, usedExtDefs),
            frames,
          };
        }
        return withLoc({
          tag: 'prim',
          prim: e.prim,
          args: e.args.map((a) => this.encodeExpr(a, ownUri, usedExtDefs)),
        });
      }
      case 'eq-step':
        return withLoc({
          tag: 'eq-step',
          eqStepAdt: this.encodeAdtRef(e.eqStepAdtId),
          eqResAdt: this.encodeAdtRef(e.eqResAdtId),
          eqModeAdt: this.encodeAdtRef(e.eqModeAdtId),
          args: e.args.map((a) => this.encodeExpr(a, ownUri, usedExtDefs)),
        });
      case 'let':
      case 'seq': {
        const nextChild = e.tag === 'let' ? e.body : e.second;
        if (nextChild.tag !== 'let' && nextChild.tag !== 'seq') {
          if (e.tag === 'let') {
            return withLoc({
              tag: 'let',
              ty: this.encodeCoreTy(e.ty),
              val: this.encodeExpr(e.val, ownUri, usedExtDefs),
              body: this.encodeExpr(e.body, ownUri, usedExtDefs),
            });
          }
          return withLoc({
            tag: 'seq',
            first: this.encodeExpr(e.first, ownUri, usedExtDefs),
            second: this.encodeExpr(e.second, ownUri, usedExtDefs),
          });
        }
        const frames: any[] = [];
        let cur: Expr = e;
        while (cur.tag === 'let' || cur.tag === 'seq') {
          const fLoc = this.encodeLoc(cur.loc, ownUri);
          if (cur.tag === 'let') {
            frames.push({
              k: 'let',
              ty: this.encodeCoreTy(cur.ty),
              val: this.encodeExpr(cur.val, ownUri, usedExtDefs),
              ...(fLoc !== undefined ? { loc: fLoc } : {}),
            });
            cur = cur.body;
          } else {
            frames.push({
              k: 'seq',
              first: this.encodeExpr(cur.first, ownUri, usedExtDefs),
              ...(fLoc !== undefined ? { loc: fLoc } : {}),
            });
            cur = cur.second;
          }
        }
        return {
          tag: 'let-seq-spine',
          frames,
          tail: this.encodeExpr(cur, ownUri, usedExtDefs),
        };
      }
      case 'if': {
        if (e.thenBranch.tag !== 'if' && e.elseBranch.tag !== 'if') {
          return withLoc({
            tag: 'if',
            cond: this.encodeExpr(e.cond, ownUri, usedExtDefs),
            thenBranch: this.encodeExpr(e.thenBranch, ownUri, usedExtDefs),
            elseBranch: this.encodeExpr(e.elseBranch, ownUri, usedExtDefs),
          });
        }
        const frames: any[] = [];
        let cur: Expr = e;
        while (cur.tag === 'if') {
          const fLoc = this.encodeLoc(cur.loc, ownUri);
          if (cur.thenBranch.tag === 'if' && cur.elseBranch.tag !== 'if') {
            frames.push({
              dir: 't',
              cond: this.encodeExpr(cur.cond, ownUri, usedExtDefs),
              fixed: this.encodeExpr(cur.elseBranch, ownUri, usedExtDefs),
              ...(fLoc !== undefined ? { loc: fLoc } : {}),
            });
            cur = cur.thenBranch;
          } else {
            frames.push({
              dir: 'e',
              cond: this.encodeExpr(cur.cond, ownUri, usedExtDefs),
              fixed: this.encodeExpr(cur.thenBranch, ownUri, usedExtDefs),
              ...(fLoc !== undefined ? { loc: fLoc } : {}),
            });
            cur = cur.elseBranch;
          }
        }
        return {
          tag: 'if-spine',
          frames,
          tail: this.encodeExpr(cur, ownUri, usedExtDefs),
        };
      }
      case 'try-catch':
        return withLoc({
          tag: 'try-catch',
          body: this.encodeExpr(e.body, ownUri, usedExtDefs),
          handler: this.encodeExpr(e.handler, ownUri, usedExtDefs),
        });
      case 'unverified-cast':
      case 'verified-cast':
        return withLoc({
          tag: e.tag,
          ty: this.encodeCoreTy(e.ty),
          label: e.label,
          val: this.encodeExpr(e.val, ownUri, usedExtDefs),
          cond: this.encodeExpr(e.cond, ownUri, usedExtDefs),
        });
    }
  }

  encodeTopDecl(d: TopDecl, ownUri: string, usedExtDefs: Map<string, [string, string]>): any {
    if (d.tag === 'fun-group') {
      return {
        tag: 'fun-group',
        defs: d.defs.map((df) => ({
          ...(df.name !== undefined ? { name: df.name } : {}),
          ty: this.encodeCoreTy(df.ty),
          body: this.encodeExpr(df.body, ownUri, usedExtDefs),
        })),
      };
    }
    return {
      tag: 'val-decl',
      ...(d.name !== undefined ? { name: d.name } : {}),
      ty: this.encodeCoreTy(d.ty),
      init: this.encodeExpr(d.init, ownUri, usedExtDefs),
    };
  }
}

class RelDecoder {
  private readonly bndToSkolem = new Map<number, number>();
  public nextSkolemId: number;
  public readonly ownFreeSkolemIds: number[] = [];

  constructor(
    private readonly session: StaticModuleSession,
    private readonly origins: readonly string[],
    private readonly baseDefs: number,
    private readonly baseAdts: number,
    baseSkolemId: number,
    freeSkolemOrderedSyms: readonly string[],
    private readonly baseRefines: number = 0
  ) {
    this.nextSkolemId = baseSkolemId;
    for (let i = 0; i < freeSkolemOrderedSyms.length; i++) {
      this.ownFreeSkolemIds.push(this.nextSkolemId++);
    }
  }

  private allocSkolem(): number {
    return this.nextSkolemId++;
  }

  withFreshBinderScope<T>(fn: () => T): T {
    const saved = new Map(this.bndToSkolem);
    try {
      return fn();
    } finally {
      this.bndToSkolem.clear();
      for (const [k, v] of saved) this.bndToSkolem.set(k, v);
    }
  }

  bindSlot(b: number): number {
    const sid = this.allocSkolem();
    this.bndToSkolem.set(b, sid);
    return sid;
  }

  decodeDefRef(ref: RelSymRef): number {
    if (ref[0] === 0) {
      return this.baseDefs + (ref[1] as number);
    }
    const originKey = this.origins[ref[0]];
    const depCm = this.session.get(originKey);
    if (!depCm) {
      throw new Error(`Module store: missing dependency '${originKey}' while rebasing defRef`);
    }
    const tbl = ensureModuleSymbolsAndHash(this.session, depCm).symbols;
    const offset = tbl.defSymToOffset.get(String(ref[1]));
    if (offset === undefined) {
      throw new Error(`Module store: missing def symbol '${ref[1]}' in '${originKey}'`);
    }
    return depCm.unit.baseDefs + offset;
  }

  decodeAdtRef(ref: RelSymRef): number {
    if (ref[0] === 0) {
      return this.baseAdts + (ref[1] as number);
    }
    const originKey = this.origins[ref[0]];
    const depCm = this.session.get(originKey);
    if (!depCm) {
      throw new Error(`Module store: missing dependency '${originKey}' while rebasing adtRef`);
    }
    const tbl = ensureModuleSymbolsAndHash(this.session, depCm).symbols;
    const offset = tbl.adtSymToOffset.get(String(ref[1]));
    if (offset === undefined) {
      throw new Error(`Module store: missing adt symbol '${ref[1]}' in '${originKey}'`);
    }
    return depCm.unit.baseAdts + offset;
  }

  decodeRefineRef(ref: RelSymRef): number {
    if (ref[0] === 0) {
      return this.baseRefines + (ref[1] as number);
    }
    const originKey = this.origins[ref[0]];
    const depCm = this.session.get(originKey);
    if (!depCm) {
      throw new Error(`Module store: missing dependency '${originKey}' while rebasing refineRef`);
    }
    const tbl = ensureModuleSymbolsAndHash(this.session, depCm).symbols;
    const offset = tbl.refineSymToOffset.get(String(ref[1]));
    if (offset === undefined) {
      throw new Error(`Module store: missing refine symbol '${ref[1]}' in '${originKey}'`);
    }
    return (depCm.baseRefines ?? 0) + offset;
  }

  decodeValIndex(rvi: RelIValIndex): IValIndex {
    if (rvi.k === 'g') {
      return { kind: 'global', defIdx: this.decodeDefRef(rvi.d), derefTopRef: rvi.dr, label: rvi.l };
    }
    return { kind: 'param', arrowDepth: rvi.ad, paramIdx: rvi.i, label: rvi.l };
  }

  decodeFreeSkolemRef(ref: RelSymRef): number {
    if (ref[0] === 0) {
      return this.ownFreeSkolemIds[ref[1] as number];
    }
    const originKey = this.origins[ref[0]];
    const depCm = this.session.get(originKey);
    if (!depCm) {
      throw new Error(`Module store: missing dependency '${originKey}' while rebasing skolemRef`);
    }
    const tbl = ensureModuleSymbolsAndHash(this.session, depCm).symbols;
    const sid = tbl.freeSkolemSymToId.get(String(ref[1]));
    if (sid === undefined) {
      throw new Error(`Module store: missing free skolem '${ref[1]}' in '${originKey}'`);
    }
    return sid;
  }

  decodeColKey(rk: RelIColKey): IColKey {
    switch (rk.t) {
      case 'lit':
        return { tag: 'klit', name: rk.n };
      case 'db':
        return { tag: 'kdb', idx: rk.i };
      case 'bnd':
        return { tag: 'kskolem', id: this.bndToSkolem.get(rk.b)!, name: rk.n || 'K' };
      case 'free':
        return { tag: 'kskolem', id: this.decodeFreeSkolemRef(rk.r), name: rk.n };
    }
  }

  decodeSchema(rs: RelISchema, muMap: Map<number, IMuObjNode>): ISchema {
    const entries: ISchemaEntry[] = rs.entries.map((e) => ({
      key: this.decodeColKey(e.k),
      ty: this.decodeITyInner(e.ty, muMap),
    }));
    let tail: IRowTail;
    switch (rs.tail.t) {
      case 'closed':
        tail = { tag: 'closed' };
        break;
      case 'slush':
        tail = { tag: 'slush', ty: this.decodeITyInner(rs.tail.ty, muMap) };
        break;
      case 'db':
        tail = { tag: 'rdb', idx: rs.tail.i };
        break;
      case 'bnd':
        tail = { tag: 'rskolem', id: this.bndToSkolem.get(rs.tail.b)!, name: rs.tail.n || 'R' };
        break;
      case 'free':
        tail = { tag: 'rskolem', id: this.decodeFreeSkolemRef(rs.tail.r), name: rs.tail.n };
        break;
    }
    return { entries, tail, ordered: rs.ordered };
  }

  decodeBinders(rbs: readonly RelIPolyBinder[]): IPolyBinder[] {
    const out: IPolyBinder[] = [];
    for (const rb of rbs) {
      if (rb.k === 'ty') {
        const id = this.bindSlot(rb.b);
        out.push({
          kind: 'ty',
          id,
          ...(rb.n !== undefined ? { name: rb.n } : {}),
          ...(rb.s !== undefined ? { surfaceIdx: rb.s } : {}),
        });
      } else if (rb.k === 'key') {
        const avoid = rb.av.map((a) => this.decodeColKey(a));
        const id = this.bindSlot(rb.b);
        out.push({
          kind: 'key',
          id,
          ...(rb.n !== undefined ? { name: rb.n } : {}),
          ...(rb.s !== undefined ? { surfaceIdx: rb.s } : {}),
          avoid,
        });
      } else {
        const avoid = rb.av.map((a) => this.decodeColKey(a));
        const id = this.bindSlot(rb.b);
        out.push({
          kind: 'row',
          id,
          ...(rb.n !== undefined ? { name: rb.n } : {}),
          ...(rb.s !== undefined ? { surfaceIdx: rb.s } : {}),
          avoid,
        });
      }
    }
    return out;
  }

  decodeITy(rt: RelITy): ITy {
    return this.decodeITyInner(rt, new Map<number, IMuObjNode>());
  }

  private decodeITyInner(rt: RelITy, muMap: Map<number, IMuObjNode>): ITy {
    switch (rt.t) {
      case 'num':
      case 'str':
      case 'bool':
      case 'nothing':
      case 'top':
      case 'bot':
        return { tag: rt.t };
      case 'sing_str':
        return { tag: 'sing_str', key: this.decodeColKey(rt.k) };
      case 'db':
        return { tag: 'dbvar', idx: rt.i };
      case 'bnd':
        return { tag: 'skolem', id: this.bndToSkolem.get(rt.b)!, name: rt.n || 'T' };
      case 'free':
        return { tag: 'skolem', id: this.decodeFreeSkolemRef(rt.r), name: rt.n };
      case 'arrow':
        return {
          tag: 'arrow',
          params: rt.p.map((p) => this.decodeITyInner(p, muMap)),
          ret: this.decodeITyInner(rt.r, muMap),
        };
      case 'meth':
        return {
          tag: 'meth',
          selfTy: this.decodeITyInner(rt.s, muMap),
          fnTy: this.decodeITyInner(rt.f, muMap),
        };
      case 'fa_sk':
        return this.withFreshBinderScope(() => {
          const paramId = this.bindSlot(rt.b);
          return {
            tag: 'forall_skolem',
            paramId,
            ...(rt.s !== undefined ? { surfaceIdx: rt.s } : {}),
            body: this.decodeITyInner(rt.body, muMap),
          };
        });
      case 'fa_db':
        return { tag: 'forall_db', body: this.decodeITyInner(rt.body, muMap) };
      case 'fak_sk':
        return this.withFreshBinderScope(() => {
          const avoid = rt.av.map((a) => this.decodeColKey(a));
          const paramId = this.bindSlot(rt.b);
          return {
            tag: 'forall_key_skolem',
            paramId,
            ...(rt.s !== undefined ? { surfaceIdx: rt.s } : {}),
            avoid,
            body: this.decodeITyInner(rt.body, muMap),
          };
        });
      case 'fak_db':
        return {
          tag: 'forall_key_db',
          avoid: rt.av.map((a) => this.decodeColKey(a)),
          body: this.decodeITyInner(rt.body, muMap),
        };
      case 'far_sk':
        return this.withFreshBinderScope(() => {
          const avoid = rt.av.map((a) => this.decodeColKey(a));
          const paramId = this.bindSlot(rt.b);
          return {
            tag: 'forall_row_skolem',
            paramId,
            ...(rt.s !== undefined ? { surfaceIdx: rt.s } : {}),
            avoid,
            body: this.decodeITyInner(rt.body, muMap),
          };
        });
      case 'far_db':
        return {
          tag: 'forall_row_db',
          avoid: rt.av.map((a) => this.decodeColKey(a)),
          body: this.decodeITyInner(rt.body, muMap),
        };
      case 'mu_db':
        return { tag: 'mu_db', body: this.decodeITyInner(rt.body, muMap) };
      case 'mu_obj': {
        const node: IMuObjNode = { tag: 'imu_obj', paramId: freshClonedMuParamId(), fields: [] };
        muMap.set(rt.m, node);
        node.fields = rt.f.map((f) => ({ name: f.n, ty: this.decodeITyInner(f.ty, muMap) }));
        return node;
      }
      case 'mu_ref':
        return muMap.get(rt.m)!;
      case 'tup':
        return { tag: 'tuple', elems: rt.e.map((e) => this.decodeITyInner(e, muMap)) };
      case 'rec':
        return { tag: 'record', fields: rt.f.map((f) => ({ name: f.n, ty: this.decodeITyInner(f.ty, muMap) })) };
      case 'orec':
        return { tag: 'open_rec', schema: this.decodeSchema(rt.sc, muMap) };
      case 'tbl':
        return { tag: 'table', schema: this.decodeSchema(rt.sc, muMap) };
      case 'row':
        return { tag: 'row', schema: this.decodeSchema(rt.sc, muMap) };
      case 'ref':
        return { tag: 'ref', ty: this.decodeITyInner(rt.ty, muMap) };
      case 'arr':
        return { tag: 'raw_array', ty: this.decodeITyInner(rt.ty, muMap) };
      case 'data':
        return {
          tag: 'data',
          adtId: this.decodeAdtRef(rt.a),
          args: rt.args.map((a): IDataArg => ({ variance: a.v, ty: this.decodeITyInner(a.ty, muMap) })),
        };
      case 'refine':
        return ityRefine(
          this.decodeRefineRef(rt.rf),
          rt.args.map((a): IDataArg => ({ variance: a.v, ty: this.decodeITyInner(a.ty, muMap) })),
          rt.vargs.map((va) => this.decodeValIndex(va)),
          this.decodeITyInner(rt.unf, muMap)
        );
      case 'union':
        return { tag: 'union', left: this.decodeITyInner(rt.l, muMap), right: this.decodeITyInner(rt.r, muMap) };
    }
  }

  decodeScheme(rs: RelPolyScheme): PolyScheme {
    return this.withFreshBinderScope(() => {
      const binders = this.decodeBinders(rs.binders);
      const bodyTy = this.decodeITy(rs.body);
      return { binders, bodyTy };
    });
  }

  decodeValRef(rv: RelGlobalValRef): GlobalValRef {
    if (rv.kind === 'def') {
      return {
        kind: 'def',
        defIdx: this.decodeDefRef(rv.def),
        scheme: this.decodeScheme(rv.scheme),
        ...(rv.ctorOrigin ? { ctorOrigin: rv.ctorOrigin } : {}),
      };
    }
    if (rv.kind === 'val') {
      return {
        kind: 'val',
        defIdx: this.decodeDefRef(rv.def),
        ty: this.decodeITy(rv.ty),
        ...(rv.scheme ? { scheme: this.decodeScheme(rv.scheme) } : {}),
        ...(rv.ctorOrigin ? { ctorOrigin: rv.ctorOrigin } : {}),
        ...(rv.builtinName ? { builtinName: rv.builtinName } : {}),
      };
    }
    return {
      kind: 'topref',
      defIdx: this.decodeDefRef(rv.def),
      elemTy: this.decodeITy(rv.elemTy),
      mutable: rv.mutable,
    };
  }

  decodeTypeBinding(rtb: RelTypeBinding): TypeBinding {
    if (rtb.kind === 'adt') {
      return { kind: 'adt', adtId: this.decodeAdtRef(rtb.adt) };
    }
    if (rtb.kind === 'refine') {
      return { kind: 'refine', refineId: this.decodeRefineRef(rtb.rf) };
    }
    return this.withFreshBinderScope(() => {
      const binders = this.decodeBinders(rtb.binders);
      const body = this.decodeITy(rtb.body);
      return { kind: 'alias', binders, body };
    });
  }

  decodeModuleExports(rexp: RelModuleExports): ModuleExports {
    const values = new Map<string, GlobalValRef>();
    const types = new Map<string, TypeBinding>();
    const adts = new Map<string, number>();
    const modules = new Map<string, ModuleExports>();
    for (const [k, v] of rexp.values) values.set(k, this.decodeValRef(v));
    for (const [k, t] of rexp.types) types.set(k, this.decodeTypeBinding(t));
    for (const [k, a] of rexp.adts) adts.set(k, this.decodeAdtRef(a));
    for (const [k, m] of rexp.modules) modules.set(k, this.decodeModuleExports(m));
    return { values, types, adts, modules };
  }

  decodeCoreValIndex(rvi: any): ValIndex {
    switch (rvi.k) {
      case 'g':
        return { kind: 'global', defIdx: this.decodeDefRef(rvi.d), derefTopRef: Boolean(rvi.dr) };
      case 'l':
        return { kind: 'local', idx: rvi.i };
      case 'p':
        return { kind: 'param', arrowDepth: rvi.ad, paramIdx: rvi.i };
      case 'u':
        return { kind: 'unres' };
      default:
        throw new Error(`Module store: unknown ValIndex kind '${rvi.k}'`);
    }
  }

  decodeCoreTy(rt: any): Ty {
    switch (rt.tag) {
      case 'num':
      case 'str':
      case 'bool':
      case 'nothing':
      case 'top':
      case 'bot':
      case 'tvar':
      case 'sing-str':
        return rt as Ty;
      case 'arrow':
        return { tag: 'arrow', params: rt.params.map((p: any) => this.decodeCoreTy(p)), ret: this.decodeCoreTy(rt.ret) };
      case 'meth':
        return {
          tag: 'meth',
          selfTy: this.decodeCoreTy(rt.selfTy),
          fnTy: this.decodeCoreTy(rt.fnTy),
        };
      case 'forall':
      case 'mu':
        return { tag: rt.tag, body: this.decodeCoreTy(rt.body) };
      case 'forall-key':
      case 'forall-row':
        return { tag: rt.tag, avoid: rt.avoid as ColKey[], body: this.decodeCoreTy(rt.body) };
      case 'tuple':
        return { tag: 'tuple', elems: rt.elems.map((e: any) => this.decodeCoreTy(e)) };
      case 'record':
        return {
          tag: 'record',
          fields: rt.fields.map((f: any): RecordFieldTy => ({ name: f.name, ty: this.decodeCoreTy(f.ty) })),
        };
      case 'open-rec':
      case 'table':
      case 'row':
        return { tag: rt.tag, schema: this.decodeCoreSchema(rt.schema) };
      case 'ref':
      case 'raw-array':
        return { tag: rt.tag, ty: this.decodeCoreTy(rt.ty) };
      case 'data':
        return {
          tag: 'data',
          adtId: this.decodeAdtRef(rt.adtRef),
          args: rt.args.map((a: any): DataTypeArg => ({ variance: a.variance, ty: this.decodeCoreTy(a.ty) })),
        };
      case 'refine':
        return {
          tag: 'refine',
          refineId: this.decodeRefineRef(rt.refineRef),
          args: rt.args.map((a: any): DataTypeArg => ({ variance: a.variance, ty: this.decodeCoreTy(a.ty) })),
          valArgs: rt.valArgs.map((va: any): ValIndex => this.decodeCoreValIndex(va)),
          unfolded: this.decodeCoreTy(rt.unfolded),
        };
      case 'union':
        return { tag: 'union', left: this.decodeCoreTy(rt.left), right: this.decodeCoreTy(rt.right) };
      default:
        throw new Error(`Module store: unknown Ty tag '${rt.tag}'`);
    }
  }

  decodeCoreSchema(rs: any): Schema {
    const entries: SchemaEntry[] = rs.entries.map((e: any) => ({
      key: e.key as ColKey,
      ty: this.decodeCoreTy(e.ty),
    }));
    const tail: RowTail =
      rs.tail.tag === 'slush' ? { tag: 'slush', ty: this.decodeCoreTy(rs.tail.ty) } : (rs.tail as RowTail);
    return { entries, tail, ordered: Boolean(rs.ordered) };
  }

  decodeAdtDecl(ra: any): AdtDecl {
    return {
      name: ra.name,
      variances: ra.variances,
      variants: ra.variants.map(
        (v: any): VariantDecl => ({
          name: v.name,
          isSingleton: Boolean(v.isSingleton),
          fields: v.fields.map((f: any): RecordFieldTy => ({ name: f.name, ty: this.decodeCoreTy(f.ty) })),
        })
      ),
      ...(ra.equalsHook !== undefined
        ? {
            equalsHook: {
              defIdx: this.decodeDefRef(ra.equalsHook.def),
              eqResAdtId: this.decodeAdtRef(ra.equalsHook.eqResAdt),
              eqModeAdtId: this.decodeAdtRef(ra.equalsHook.eqModeAdt),
            },
          }
        : {}),
    };
  }

  decodeRefineDecl(rr: any): RefineDecl {
    return {
      name: rr.name,
      ...(rr.isInlinePred ? { isInlinePred: true } : {}),
      variances: rr.variances,
      valParamTys: rr.valParamTys.map((t: any): Ty => this.decodeCoreTy(t)),
      baseTy: this.decodeCoreTy(rr.baseTy),
      ...(rr.predDef !== undefined ? { predDefIdx: this.decodeDefRef(rr.predDef) } : {}),
    };
  }

  decodeAdtMeta(ram: RelAdtMeta, localAdtIdx: number): AdtMeta {
    return this.withFreshBinderScope(() => {
      const paramIds = ram.paramBnds.map((b) => this.bindSlot(b));
      const variantFieldITys: IRecordField[][] = ram.variantFieldITys.map((vf) =>
        vf.map((f) => ({ name: f.n, ty: this.decodeITy(f.ty) }))
      );
      const variantElemITys: IRecordField[][] = ram.variantElemITys.map((vf) =>
        vf.map((f) => ({ name: f.n, ty: this.decodeITy(f.ty) }))
      );
      const methods = new Map<string, AdtMethodInfo>();
      for (const rm of ram.methods) {
        const info = this.withFreshBinderScope((): AdtMethodInfo => {
          const adtParamIds = rm.adtParamBnds.map((b) => this.bindSlot(b));
          const methodBinders = this.decodeBinders(rm.methodBinders);
          const paramTys = rm.paramTys.map((p) => this.decodeITy(p));
          const retTy = this.decodeITy(rm.retTy);
          return {
            name: rm.name,
            defIdx: this.decodeDefRef(rm.def),
            adtParamIds,
            methodBinders,
            paramTys,
            retTy,
          };
        });
        methods.set(rm.name, info);
      }
      return {
        adtId: this.baseAdts + localAdtIdx,
        name: ram.name,
        paramIds,
        variances: ram.variances.slice(),
        variants: ram.variants.map(
          (v: any): VariantDecl => ({
            name: v.name,
            isSingleton: Boolean(v.isSingleton),
            fields: v.fields.map((f: any): RecordFieldTy => ({ name: f.name, ty: this.decodeCoreTy(f.ty) })),
          })
        ),
        variantFieldITys,
        variantElemITys,
        variantFieldMutable: ram.variantFieldMutable.map((r) => r.slice()),
        methods,
        isAdtDefIdx: ram.isAdtDef !== null ? this.decodeDefRef(ram.isAdtDef) : -1,
        variantCtorDefIdxs: ram.variantCtorDefs.map((d) => this.decodeDefRef(d)),
        variantPredDefIdxs: ram.variantPredDefs.map((d) => this.decodeDefRef(d)),
      };
    });
  }

  decodeSlotSig(rsig: RelSlotSig): SessionSlotSig {
    const closedTy = this.decodeCoreTy(rsig.closedTy);
    return this.withFreshBinderScope(() => {
      const binders = this.decodeBinders(rsig.scheme.binders);
      const bodyTy = this.decodeITy(rsig.scheme.body);
      return {
        name: rsig.name,
        binders,
        closedTy,
        scheme: { binders, bodyTy },
      };
    });
  }

  decodeRefineMeta(rrm: RelRefineMeta, localRefineIdx: number): RefineMeta {
    return this.withFreshBinderScope(() => {
      const binders = this.decodeBinders(rrm.binders);
      const valParams: RefineValParam[] = rrm.valParams.map((vp) => ({
        name: vp.n,
        ty: this.decodeITy(vp.ty),
      }));
      const baseTy = this.decodeITy(rrm.baseTy);
      return {
        refineId: this.baseRefines + localRefineIdx,
        name: rrm.name,
        isInlinePred: Boolean(rrm.isInlinePred),
        ...(rrm.inlinePredKey !== undefined ? { inlinePredKey: rrm.inlinePredKey } : {}),
        binders,
        variances: rrm.variances.slice(),
        valParams,
        baseTy,
        hasPredicate: Boolean(rrm.hasPredicate),
        predDefIdx: rrm.predDef !== null ? this.decodeDefRef(rrm.predDef) : -1,
      };
    });
  }

  decodeLoc(rl: RelLoc | undefined, targetUri: string): Loc | undefined {
    if (!rl) return undefined;
    if (rl[0] === 0) return new Builtin(rl[1]);
    return new Srcloc(rl[1] === 0 ? targetUri : rl[1], rl[2], rl[3], rl[4], rl[5], rl[6], rl[7]);
  }

  decodeFixSig(rs: any): FixSig {
    return {
      ...(rs.name !== undefined ? { name: rs.name } : {}),
      ...(rs.tyArity !== undefined ? { tyArity: rs.tyArity } : {}),
      ...(rs.binders !== undefined ? { binders: rs.binders as PolyBinder[] } : {}),
      params: rs.params.map((p: any) => this.decodeCoreTy(p)),
      ret: this.decodeCoreTy(rs.ret),
    };
  }

  decodePolyArg(pa: any): PolyArg {
    if (pa.tag === 'ty') return { tag: 'ty', ty: this.decodeCoreTy(pa.ty) };
    if (pa.tag === 'key') return pa as PolyArg;
    return { tag: 'row', schema: this.decodeCoreSchema(pa.schema) };
  }

  decodeLit(rl: any): Lit {
    if (rl.tag !== 'num') return rl as Lit;
    if (rl.val.tag === 'exact') {
      return { tag: 'num', val: { tag: 'exact', num: BigInt(rl.val.num), den: BigInt(rl.val.den) } };
    }
    return { tag: 'num', val: { tag: 'rough', bits: BigInt(rl.val.bits) } };
  }

  decodeExpr(re: any, targetUri: string): Expr {
    const loc = this.decodeLoc(re.loc, targetUri);
    const withLoc = <T extends object>(obj: T): T => (loc !== undefined ? { ...obj, loc } : obj);
    switch (re.tag) {
      case 'bvar':
      case 'ref-val':
      case 'arr-val':
        return withLoc({ ...re, loc: undefined }) as Expr;
      case 'gvar':
        return withLoc({ tag: 'gvar' as const, idx: this.decodeDefRef(re.defRef) });
      case 'lit':
        return withLoc({ tag: 'lit' as const, lit: this.decodeLit(re.lit) });
      case 'lam':
        return withLoc({
          tag: 'lam' as const,
          params: re.params.map((p: any) => this.decodeCoreTy(p)),
          body: this.decodeExpr(re.body, targetUri),
        });
      case 'rec-lam':
        return withLoc({
          tag: 'rec-lam' as const,
          sigs: re.sigs.map((s: any) => this.decodeFixSig(s)),
          bodies: re.bodies.map((b: any) => this.decodeExpr(b, targetUri)),
          idx: re.idx,
          ...(re.tyArgs ? { tyArgs: re.tyArgs.map((t: any) => this.decodeCoreTy(t)) } : {}),
          ...(re.polyArgs ? { polyArgs: re.polyArgs.map((p: any) => this.decodePolyArg(p)) } : {}),
        });
      case 'letrec':
        return withLoc({
          tag: 'letrec' as const,
          sigs: re.sigs.map((s: any) => this.decodeFixSig(s)),
          bodies: re.bodies.map((b: any) => this.decodeExpr(b, targetUri)),
          body: this.decodeExpr(re.body, targetUri),
        });
      case 'meth-val':
        return withLoc({
          tag: 'meth-val' as const,
          selfTy: this.decodeCoreTy(re.selfTy),
          fnBody: this.decodeExpr(re.fnBody, targetUri),
        });
      case 'inst-fields':
        return withLoc({
          tag: 'inst-fields' as const,
          expr: this.decodeExpr(re.expr, targetUri),
          insts: re.insts.map((fi: any) => ({
            name: fi.name as string,
            polyArgs: fi.polyArgs.map((pa: any) => this.decodePolyArg(pa)),
            params: fi.params.map((p: any) => this.decodeCoreTy(p)),
          })),
        });
      case 'ty-lam':
        return withLoc({ tag: 'ty-lam' as const, body: this.decodeExpr(re.body, targetUri) });
      case 'unfold':
        return withLoc({ tag: 'unfold' as const, expr: this.decodeExpr(re.expr, targetUri) });
      case 'raise':
        return withLoc({ tag: 'raise' as const, expr: this.decodeExpr(re.expr, targetUri) });
      case 'ty-app':
      case 'fold':
      case 'sub':
        return withLoc({
          tag: re.tag as 'ty-app' | 'fold' | 'sub',
          expr: this.decodeExpr(re.expr, targetUri),
          ty: this.decodeCoreTy(re.ty),
        });
      case 'key-lam':
      case 'row-lam':
        return withLoc({
          tag: re.tag as 'key-lam' | 'row-lam',
          avoid: re.avoid as ColKey[],
          body: this.decodeExpr(re.body, targetUri),
        });
      case 'key-app':
        return withLoc({ tag: 'key-app' as const, expr: this.decodeExpr(re.expr, targetUri), key: re.key as ColKey });
      case 'row-app':
        return withLoc({
          tag: 'row-app' as const,
          expr: this.decodeExpr(re.expr, targetUri),
          schema: this.decodeCoreSchema(re.schema),
        });
      case 'tuple':
        return withLoc({
          tag: 'tuple' as const,
          ...(re.allocId !== undefined ? { allocId: re.allocId } : {}),
          elems: re.elems.map((el: any) => this.decodeExpr(el, targetUri)),
        });
      case 'tuple-get':
        return withLoc({ tag: 'tuple-get' as const, tup: this.decodeExpr(re.tup, targetUri), idx: re.idx });
      case 'record':
      case 'row-lit':
        return withLoc({
          tag: re.tag as 'record' | 'row-lit',
          ...(re.allocId !== undefined ? { allocId: re.allocId } : {}),
          fields: re.fields.map((f: any): RecordFieldExpr => ({ name: f.name, expr: this.decodeExpr(f.expr, targetUri) })),
        });
      case 'rec-extend':
        return withLoc({
          tag: 'rec-extend' as const,
          base: this.decodeExpr(re.base, targetUri),
          updates: re.updates.map((u: any): RecordFieldExpr => ({ name: u.name, expr: this.decodeExpr(u.expr, targetUri) })),
        });
      case 'get-field':
      case 'get-field-direct':
        return withLoc({ tag: re.tag as 'get-field' | 'get-field-direct', expr: this.decodeExpr(re.expr, targetUri), field: re.field });
      case 'row-lit1':
        return withLoc({
          tag: 'row-lit1' as const,
          col: this.decodeExpr(re.col, targetUri),
          val: this.decodeExpr(re.val, targetUri),
        });
      case 'row-get':
      case 'row-has':
        return withLoc({
          tag: re.tag as 'row-get' | 'row-has',
          row: this.decodeExpr(re.row, targetUri),
          col: this.decodeExpr(re.col, targetUri),
        });
      case 'row-col-count':
      case 'table-empty-from-row':
        return withLoc({ tag: re.tag as 'row-col-count' | 'table-empty-from-row', row: this.decodeExpr(re.row, targetUri) });
      case 'row-col-name-n':
        return withLoc({
          tag: 'row-col-name-n' as const,
          row: this.decodeExpr(re.row, targetUri),
          idx: this.decodeExpr(re.idx, targetUri),
        });
      case 'table-lit':
        return withLoc({
          tag: 'table-lit' as const,
          ...(re.allocId !== undefined ? { allocId: re.allocId } : {}),
          cols: re.cols,
          colTys: re.colTys.map((t: any) => this.decodeCoreTy(t)),
          rows: re.rows.map((r: any[]) => r.map((c: any) => this.decodeExpr(c, targetUri))),
        });
      case 'table-empty1':
        return withLoc({
          tag: 'table-empty1' as const,
          col: this.decodeExpr(re.col, targetUri),
          valTy: this.decodeCoreTy(re.valTy),
        });
      case 'table-len':
      case 'table-col-count':
      case 'table-empty':
        return withLoc({ tag: re.tag as 'table-len' | 'table-col-count' | 'table-empty', tbl: this.decodeExpr(re.tbl, targetUri) });
      case 'table-col-name-n':
      case 'table-row-n':
        return withLoc({
          tag: re.tag as 'table-col-name-n' | 'table-row-n',
          tbl: this.decodeExpr(re.tbl, targetUri),
          idx: this.decodeExpr(re.idx, targetUri),
        });
      case 'table-cell':
        return withLoc({
          tag: 'table-cell' as const,
          tbl: this.decodeExpr(re.tbl, targetUri),
          rowIdx: this.decodeExpr(re.rowIdx, targetUri),
          col: this.decodeExpr(re.col, targetUri),
        });
      case 'table-cell-index':
        return withLoc({
          tag: 'table-cell-index' as const,
          tbl: this.decodeExpr(re.tbl, targetUri),
          rowIdx: this.decodeExpr(re.rowIdx, targetUri),
          colIdx: this.decodeExpr(re.colIdx, targetUri),
        });
      case 'table-row':
        return withLoc({
          tag: 'table-row' as const,
          tbl: this.decodeExpr(re.tbl, targetUri),
          args: re.args.map((a: any) => this.decodeExpr(a, targetUri)),
        });
      case 'table-add-row':
        return withLoc({
          tag: 'table-add-row' as const,
          tbl: this.decodeExpr(re.tbl, targetUri),
          row: this.decodeExpr(re.row, targetUri),
        });
      case 'table-stack':
      case 'table-hconcat':
        return withLoc({
          tag: re.tag as 'table-stack' | 'table-hconcat',
          t1: this.decodeExpr(re.t1, targetUri),
          t2: this.decodeExpr(re.t2, targetUri),
        });
      case 'table-replace-col':
        return withLoc({
          tag: 'table-replace-col' as const,
          tbl: this.decodeExpr(re.tbl, targetUri),
          col: this.decodeExpr(re.col, targetUri),
          valsTbl: this.decodeExpr(re.valsTbl, targetUri),
        });
      case 'table-drop':
        return withLoc({
          tag: 'table-drop' as const,
          tbl: this.decodeExpr(re.tbl, targetUri),
          col: this.decodeExpr(re.col, targetUri),
        });
      case 'table-rename':
        return withLoc({
          tag: 'table-rename' as const,
          tbl: this.decodeExpr(re.tbl, targetUri),
          oldCol: this.decodeExpr(re.oldCol, targetUri),
          newCol: this.decodeExpr(re.newCol, targetUri),
        });
      case 'table-select':
        return withLoc({
          tag: 'table-select' as const,
          tbl: this.decodeExpr(re.tbl, targetUri),
          cols: re.cols.map((c: any) => this.decodeExpr(c, targetUri)),
        });
      case 'alloc-ref':
        return withLoc({
          tag: 'alloc-ref' as const,
          ty: this.decodeCoreTy(re.ty),
          init: this.decodeExpr(re.init, targetUri),
        });
      case 'alloc-uninit':
        return withLoc({
          tag: 'alloc-uninit' as const,
          ty: this.decodeCoreTy(re.ty),
          ...(typeof re.name === 'string' ? { name: re.name } : {}),
        });
      case 'deref':
        return withLoc({ tag: 'deref' as const, refExpr: this.decodeExpr(re.refExpr, targetUri) });
      case 'set-ref':
        return withLoc({
          tag: 'set-ref' as const,
          refExpr: this.decodeExpr(re.refExpr, targetUri),
          val: this.decodeExpr(re.val, targetUri),
        });
      case 'raw-array-lit':
        return withLoc({
          tag: 'raw-array-lit' as const,
          elemTy: this.decodeCoreTy(re.elemTy),
          elems: re.elems.map((el: any) => this.decodeExpr(el, targetUri)),
        });
      case 'raw-array-of':
        return withLoc({
          tag: 'raw-array-of' as const,
          elemTy: this.decodeCoreTy(re.elemTy),
          init: this.decodeExpr(re.init, targetUri),
          count: this.decodeExpr(re.count, targetUri),
        });
      case 'raw-array-get':
        return withLoc({
          tag: 'raw-array-get' as const,
          arr: this.decodeExpr(re.arr, targetUri),
          idx: this.decodeExpr(re.idx, targetUri),
        });
      case 'raw-array-set':
        return withLoc({
          tag: 'raw-array-set' as const,
          arr: this.decodeExpr(re.arr, targetUri),
          idx: this.decodeExpr(re.idx, targetUri),
          val: this.decodeExpr(re.val, targetUri),
        });
      case 'raw-array-len':
        return withLoc({ tag: 'raw-array-len' as const, arr: this.decodeExpr(re.arr, targetUri) });
      case 'adt-spine': {
        let acc: Expr = this.decodeExpr(re.tail, targetUri);
        for (let i = re.frames.length - 1; i >= 0; i--) {
          const f = re.frames[i];
          const fLoc = this.decodeLoc(f.loc, targetUri);
          const obj: Expr = {
            tag: 'adt-ctor',
            adtId: this.decodeAdtRef(f.adtRef),
            varIdx: f.varIdx,
            tyArgs: f.tyArgs.map((t: any) => this.decodeCoreTy(t)),
            ...(f.allocId !== undefined ? { allocId: f.allocId } : {}),
            args: [this.decodeExpr(f.headArg, targetUri), acc],
          };
          acc = fLoc !== undefined ? { ...obj, loc: fLoc } : obj;
        }
        return acc;
      }
      case 'adt-ctor':
        return withLoc({
          tag: 'adt-ctor' as const,
          adtId: this.decodeAdtRef(re.adtRef),
          varIdx: re.varIdx,
          tyArgs: re.tyArgs.map((t: any) => this.decodeCoreTy(t)),
          ...(re.allocId !== undefined ? { allocId: re.allocId } : {}),
          args: re.args.map((a: any) => this.decodeExpr(a, targetUri)),
        });
      case 'cases':
        return withLoc({
          tag: 'cases' as const,
          adtId: this.decodeAdtRef(re.adtRef),
          tyArgs: re.tyArgs.map((t: any) => this.decodeCoreTy(t)),
          retTy: this.decodeCoreTy(re.retTy),
          scrut: this.decodeExpr(re.scrut, targetUri),
          branches: re.branches.map(
            (b: any): CasesBranchExpr => ({ varIdx: b.varIdx, body: this.decodeExpr(b.body, targetUri) })
          ),
          ...(re.elseBranch ? { elseBranch: this.decodeExpr(re.elseBranch, targetUri) } : {}),
        });
      case 'is-adt':
        return withLoc({
          tag: 'is-adt' as const,
          adtId: this.decodeAdtRef(re.adtRef),
          expr: this.decodeExpr(re.expr, targetUri),
        });
      case 'is-variant':
        return withLoc({
          tag: 'is-variant' as const,
          adtId: this.decodeAdtRef(re.adtRef),
          varIdx: re.varIdx,
          expr: this.decodeExpr(re.expr, targetUri),
        });
      case 'as-tag': {
        const groundTag: GroundTag =
          re.groundTag.kind === 'adt0'
            ? { kind: 'adt0', adtId: this.decodeAdtRef(re.groundTag.adtRef) }
            : (re.groundTag as GroundTag);
        return withLoc({
          tag: 'as-tag' as const,
          groundTag,
          scrut: this.decodeExpr(re.scrut, targetUri),
          elseBranch: this.decodeExpr(re.elseBranch, targetUri),
        });
      }
      case 'app':
        return withLoc({
          tag: 'app' as const,
          fn: this.decodeExpr(re.fn, targetUri),
          args: re.args.map((a: any) => this.decodeExpr(a, targetUri)),
        });
      case 'prim-spine': {
        let acc: Expr = this.decodeExpr(re.head, targetUri);
        for (let i = re.frames.length - 1; i >= 0; i--) {
          const f = re.frames[i];
          const fLoc = this.decodeLoc(f.loc, targetUri);
          const obj: Expr = {
            tag: 'prim',
            prim: f.prim,
            args: [acc, this.decodeExpr(f.rightArg, targetUri)],
          };
          acc = fLoc !== undefined ? { ...obj, loc: fLoc } : obj;
        }
        return acc;
      }
      case 'prim': {
        if (Array.isArray(re.args) && re.args.length === 2 && re.args[0] && re.args[0].tag === 'prim') {
          const frames: any[] = [];
          let cur: any = re;
          while (cur && cur.tag === 'prim' && Array.isArray(cur.args) && cur.args.length === 2) {
            frames.push(cur);
            cur = cur.args[0];
          }
          let acc: Expr = this.decodeExpr(cur, targetUri);
          for (let i = frames.length - 1; i >= 0; i--) {
            const f = frames[i];
            const fLoc = this.decodeLoc(f.loc, targetUri);
            const obj: Expr = {
              tag: 'prim',
              prim: f.prim,
              args: [acc, this.decodeExpr(f.args[1], targetUri)],
            };
            acc = fLoc !== undefined ? { ...obj, loc: fLoc } : obj;
          }
          return acc;
        }
        return withLoc({
          tag: 'prim' as const,
          prim: re.prim,
          args: re.args.map((a: any) => this.decodeExpr(a, targetUri)),
        });
      }
      case 'eq-step':
        return withLoc({
          tag: 'eq-step' as const,
          eqStepAdtId: this.decodeAdtRef(re.eqStepAdt),
          eqResAdtId: this.decodeAdtRef(re.eqResAdt),
          eqModeAdtId: this.decodeAdtRef(re.eqModeAdt),
          args: re.args.map((a: any) => this.decodeExpr(a, targetUri)),
        });
      case 'let-seq-spine': {
        let acc: Expr = this.decodeExpr(re.tail, targetUri);
        for (let i = re.frames.length - 1; i >= 0; i--) {
          const f = re.frames[i];
          const fLoc = this.decodeLoc(f.loc, targetUri);
          const obj: Expr =
            f.k === 'let'
              ? { tag: 'let', ty: this.decodeCoreTy(f.ty), val: this.decodeExpr(f.val, targetUri), body: acc }
              : { tag: 'seq', first: this.decodeExpr(f.first, targetUri), second: acc };
          acc = fLoc !== undefined ? { ...obj, loc: fLoc } : obj;
        }
        return acc;
      }
      case 'if-spine': {
        let acc: Expr = this.decodeExpr(re.tail, targetUri);
        for (let i = re.frames.length - 1; i >= 0; i--) {
          const f = re.frames[i];
          const fLoc = this.decodeLoc(f.loc, targetUri);
          const cond = this.decodeExpr(f.cond, targetUri);
          const fixed = this.decodeExpr(f.fixed, targetUri);
          const obj: Expr =
            f.dir === 't'
              ? { tag: 'if', cond, thenBranch: acc, elseBranch: fixed }
              : { tag: 'if', cond, thenBranch: fixed, elseBranch: acc };
          acc = fLoc !== undefined ? { ...obj, loc: fLoc } : obj;
        }
        return acc;
      }
      case 'let': {
        const frames: { ty: Ty; val: Expr; loc: Expr['loc'] }[] = [];
        let cur: any = re;
        while (cur && cur.tag === 'let') {
          frames.push({
            ty: this.decodeCoreTy(cur.ty),
            val: this.decodeExpr(cur.val, targetUri),
            loc: this.decodeLoc(cur.loc, targetUri),
          });
          cur = cur.body;
        }
        let acc: Expr = this.decodeExpr(cur, targetUri);
        for (let i = frames.length - 1; i >= 0; i--) {
          const f = frames[i];
          const obj: Expr = { tag: 'let', ty: f.ty, val: f.val, body: acc };
          acc = f.loc !== undefined ? { ...obj, loc: f.loc } : obj;
        }
        return acc;
      }
      case 'if': {
        const frames: { cond: Expr; thenBranch: Expr; loc: Expr['loc'] }[] = [];
        let cur: any = re;
        while (cur && cur.tag === 'if') {
          frames.push({
            cond: this.decodeExpr(cur.cond, targetUri),
            thenBranch: this.decodeExpr(cur.thenBranch, targetUri),
            loc: this.decodeLoc(cur.loc, targetUri),
          });
          cur = cur.elseBranch;
        }
        let acc: Expr = this.decodeExpr(cur, targetUri);
        for (let i = frames.length - 1; i >= 0; i--) {
          const f = frames[i];
          const obj: Expr = { tag: 'if', cond: f.cond, thenBranch: f.thenBranch, elseBranch: acc };
          acc = f.loc !== undefined ? { ...obj, loc: f.loc } : obj;
        }
        return acc;
      }
      case 'seq': {
        const frames: { first: Expr; loc: Expr['loc'] }[] = [];
        let cur: any = re;
        while (cur && cur.tag === 'seq') {
          frames.push({
            first: this.decodeExpr(cur.first, targetUri),
            loc: this.decodeLoc(cur.loc, targetUri),
          });
          cur = cur.second;
        }
        let acc: Expr = this.decodeExpr(cur, targetUri);
        for (let i = frames.length - 1; i >= 0; i--) {
          const f = frames[i];
          const obj: Expr = { tag: 'seq', first: f.first, second: acc };
          acc = f.loc !== undefined ? { ...obj, loc: f.loc } : obj;
        }
        return acc;
      }
      case 'try-catch':
        return withLoc({
          tag: 'try-catch' as const,
          body: this.decodeExpr(re.body, targetUri),
          handler: this.decodeExpr(re.handler, targetUri),
        });
      case 'unverified-cast':
        return withLoc({
          tag: 'unverified-cast' as const,
          ty: this.decodeCoreTy(re.ty),
          label: String(re.label),
          val: this.decodeExpr(re.val, targetUri),
          cond: this.decodeExpr(re.cond, targetUri),
        });
      case 'verified-cast':
        return withLoc({
          tag: 'verified-cast' as const,
          ty: this.decodeCoreTy(re.ty),
          label: String(re.label),
          val: this.decodeExpr(re.val, targetUri),
          cond: this.decodeExpr(re.cond, targetUri),
        });
      default:
        throw new Error(`Module store: unknown Expr tag '${re.tag}'`);
    }
  }

  decodeTopDecl(rd: any, targetUri: string): TopDecl {
    if (rd.tag === 'fun-group') {
      return {
        tag: 'fun-group',
        defs: rd.defs.map(
          (df: any): DefEntry => ({
            ...(df.name !== undefined ? { name: df.name } : {}),
            ty: this.decodeCoreTy(df.ty),
            body: this.decodeExpr(df.body, targetUri),
          })
        ),
      };
    }
    return {
      tag: 'val-decl',
      ...(rd.name !== undefined ? { name: rd.name } : {}),
      ty: this.decodeCoreTy(rd.ty),
      init: this.decodeExpr(rd.init, targetUri),
    };
  }
}

export function ensureModuleSymbolsAndHash(
  session: StaticModuleSession,
  cm: SessionCachedModule
): { readonly symbols: ModuleOwnSymbols; readonly ifaceHash: string } {
  const anyCm = cm as any;
  if (anyCm.ownSymbolTable && typeof anyCm.ifaceHash === 'string') {
    return { symbols: anyCm.ownSymbolTable, ifaceHash: anyCm.ifaceHash };
  }

  const baseDefs = cm.unit.baseDefs;
  const numDefs = countUnitOwnDefs(cm.unit);
  const baseAdts = cm.unit.baseAdts;
  const numAdts = cm.unit.adts.length;
  const baseRefines = cm.baseRefines ?? 0;
  const ownRefineMetas = cm.refineMetas ?? [];
  const numRefines = ownRefineMetas.length;

  const defOffsetToSym = new Map<number, string>();
  const defSymToOffset = new Map<string, number>();
  const adtOffsetToSym = new Map<number, string>();
  const adtSymToOffset = new Map<string, number>();
  const refineOffsetToSym = new Map<number, string>();
  const refineSymToOffset = new Map<string, number>();
  const freeSkolemIdToSym = new Map<number, string>();
  const freeSkolemSymToId = new Map<string, number>();
  const freeSkolemOrderedSyms: string[] = [];

  const registerOwnAdt = (offset: number, sym: string): void => {
    if (!adtOffsetToSym.has(offset) && !adtSymToOffset.has(sym)) {
      adtOffsetToSym.set(offset, sym);
      adtSymToOffset.set(sym, offset);
    }
  };

  const registerOwnRefine = (offset: number, sym: string): void => {
    if (!refineOffsetToSym.has(offset) && !refineSymToOffset.has(sym)) {
      refineOffsetToSym.set(offset, sym);
      refineSymToOffset.set(sym, offset);
    }
  };

  const registerOwnDef = (defIdx: number, sym: string): void => {
    if (defIdx < baseDefs || defIdx >= baseDefs + numDefs) return;
    const offset = defIdx - baseDefs;
    if (!defOffsetToSym.has(offset) && !defSymToOffset.has(sym)) {
      defOffsetToSym.set(offset, sym);
      defSymToOffset.set(sym, offset);
    }
  };

  const registerFreeSkolem = (sid: number): void => {
    for (const other of session.modules) {
      if (other === cm) break;
      const otherTbl = (other as any).ownSymbolTable as ModuleOwnSymbols | undefined;
      if (otherTbl && otherTbl.freeSkolemIdToSym.has(sid)) return;
    }
    if (!freeSkolemIdToSym.has(sid)) {
      const sym = `sk:${freeSkolemOrderedSyms.length}`;
      freeSkolemOrderedSyms.push(sym);
      freeSkolemIdToSym.set(sid, sym);
      freeSkolemSymToId.set(sym, sid);
    }
  };

  let escAdtSeq = 0;
  const adtWorkQueue: number[] = [];
  const queuedAdts = new Set<number>();
  const enqueueOwnAdt = (offset: number, symHint: string): void => {
    registerOwnAdt(offset, symHint);
    if (!queuedAdts.has(offset)) {
      queuedAdts.add(offset);
      adtWorkQueue.push(offset);
    }
  };

  let escRefineSeq = 0;
  const refineWorkQueue: number[] = [];
  const queuedRefines = new Set<number>();
  const enqueueOwnRefine = (offset: number, symHint: string): void => {
    registerOwnRefine(offset, symHint);
    if (!queuedRefines.has(offset)) {
      queuedRefines.add(offset);
      refineWorkQueue.push(offset);
    }
  };

  const walkExports = (exp: ModuleExports, prefix: string): void => {
    const mkRefInfo = (tagPrefix: string) => ({
      baseRefines,
      numRefines,
      onOwnRefine: (rOff: number) => enqueueOwnRefine(rOff, `${tagPrefix}#rf${escRefineSeq++}`),
    });
    for (const k of Array.from(exp.adts.keys()).sort()) {
      const adtId = exp.adts.get(k)!;
      if (adtId >= baseAdts && adtId < baseAdts + numAdts) {
        enqueueOwnAdt(adtId - baseAdts, `${prefix}adt:${k}`);
      }
    }
    for (const k of Array.from(exp.types.keys()).sort()) {
      const tb = exp.types.get(k)!;
      if (tb.kind === 'adt') {
        if (tb.adtId >= baseAdts && tb.adtId < baseAdts + numAdts) {
          enqueueOwnAdt(tb.adtId - baseAdts, `${prefix}adt:${k}`);
        }
      } else if (tb.kind === 'refine') {
        if (tb.refineId >= baseRefines && tb.refineId < baseRefines + numRefines) {
          enqueueOwnRefine(tb.refineId - baseRefines, `${prefix}refine:${k}`);
        }
      } else {
        const bound = new Set<number>();
        for (const b of tb.binders) {
          if (b.kind === 'key' || b.kind === 'row') {
            for (const av of b.avoid) collectIColKeyOwnRefs(av, bound, registerFreeSkolem);
          }
          bound.add(b.id);
        }
        collectITyOwnRefs(
          tb.body,
          bound,
          baseAdts,
          numAdts,
          (off) => enqueueOwnAdt(off, `${prefix}type:${k}#${escAdtSeq++}`),
          registerFreeSkolem,
          undefined,
          mkRefInfo(`${prefix}type:${k}`)
        );
      }
    }
    for (const k of Array.from(exp.values.keys()).sort()) {
      const v = exp.values.get(k)!;
      if (v.kind === 'internal-prim') {
        throw new Error(`Internal primitive '${v.primName}' cannot be serialized in module exports`);
      }
      if (v.kind === 'def') {
        collectSchemeOwnRefs(
          v.scheme,
          baseAdts,
          numAdts,
          (off) => enqueueOwnAdt(off, `${prefix}val:${k}#${escAdtSeq++}`),
          registerFreeSkolem,
          mkRefInfo(`${prefix}val:${k}`)
        );
      } else if (v.kind === 'val') {
        collectITyOwnRefs(
          v.ty,
          new Set(),
          baseAdts,
          numAdts,
          (off) => enqueueOwnAdt(off, `${prefix}val:${k}#${escAdtSeq++}`),
          registerFreeSkolem,
          undefined,
          mkRefInfo(`${prefix}val:${k}`)
        );
        if (v.scheme) {
          collectSchemeOwnRefs(
            v.scheme,
            baseAdts,
            numAdts,
            (off) => enqueueOwnAdt(off, `${prefix}val:${k}#${escAdtSeq++}`),
            registerFreeSkolem,
            mkRefInfo(`${prefix}val:${k}`)
          );
        }
      } else {
        collectITyOwnRefs(
          v.elemTy,
          new Set(),
          baseAdts,
          numAdts,
          (off) => enqueueOwnAdt(off, `${prefix}val:${k}#${escAdtSeq++}`),
          registerFreeSkolem,
          undefined,
          mkRefInfo(`${prefix}val:${k}`)
        );
      }
    }
    for (const k of Array.from(exp.modules.keys()).sort()) {
      walkExports(exp.modules.get(k)!, `${prefix}mod:${k}/`);
    }
  };

  walkExports(cm.exports, '');

  while (adtWorkQueue.length > 0 || refineWorkQueue.length > 0) {
    while (refineWorkQueue.length > 0) {
      const rOff = refineWorkQueue.shift()!;
      const rm = ownRefineMetas[rOff];
      const rfSym = refineOffsetToSym.get(rOff)!;
      const bSet = new Set<number>();
      for (const b of rm.binders) {
        if (b.kind === 'key' || b.kind === 'row') {
          for (const av of b.avoid) collectIColKeyOwnRefs(av, bSet, registerFreeSkolem);
        }
        bSet.add(b.id);
      }
      const rfInfo = {
        baseRefines,
        numRefines,
        onOwnRefine: (cOff: number) => enqueueOwnRefine(cOff, `${rfSym}:base#rf${escRefineSeq++}`),
      };
      for (const vp of rm.valParams) {
        collectITyOwnRefs(
          vp.ty,
          bSet,
          baseAdts,
          numAdts,
          (cOff) => enqueueOwnAdt(cOff, `${rfSym}:vp:${vp.name}#${escAdtSeq++}`),
          registerFreeSkolem,
          undefined,
          rfInfo
        );
      }
      collectITyOwnRefs(
        rm.baseTy,
        bSet,
        baseAdts,
        numAdts,
        (cOff) => enqueueOwnAdt(cOff, `${rfSym}:base#${escAdtSeq++}`),
        registerFreeSkolem,
        undefined,
        rfInfo
      );
    }
    if (adtWorkQueue.length === 0) break;
    const off = adtWorkQueue.shift()!;
    const am = cm.adtMetas[off];
    const adtSym = adtOffsetToSym.get(off)!;
    const pSet = new Set(am.paramIds);
    for (let v = 0; v < am.variantFieldITys.length; v++) {
      for (const f of am.variantFieldITys[v]) {
        collectITyOwnRefs(
          f.ty,
          pSet,
          baseAdts,
          numAdts,
          (cOff) => enqueueOwnAdt(cOff, `${adtSym}:fld:${v}:${f.name}#${escAdtSeq++}`),
          registerFreeSkolem
        );
      }
    }
    for (const mName of Array.from(am.methods.keys()).sort()) {
      const m = am.methods.get(mName)!;
      const mSet = new Set(m.adtParamIds);
      for (const b of m.methodBinders) {
        if (b.kind === 'key' || b.kind === 'row') {
          for (const av of b.avoid) collectIColKeyOwnRefs(av, mSet, registerFreeSkolem);
        }
        mSet.add(b.id);
      }
      for (const pt of m.paramTys) {
        collectITyOwnRefs(
          pt,
          mSet,
          baseAdts,
          numAdts,
          (cOff) => enqueueOwnAdt(cOff, `${adtSym}:meth:${mName}#${escAdtSeq++}`),
          registerFreeSkolem
        );
      }
      collectITyOwnRefs(
        m.retTy,
        mSet,
        baseAdts,
        numAdts,
        (cOff) => enqueueOwnAdt(cOff, `${adtSym}:meth:${mName}#${escAdtSeq++}`),
        registerFreeSkolem
      );
    }
  }

  const exportedAdtOffsets = Array.from(adtOffsetToSym.keys()).sort((a, b) =>
    adtOffsetToSym.get(a)!.localeCompare(adtOffsetToSym.get(b)!)
  );
  for (const off of exportedAdtOffsets) {
    const am = cm.adtMetas[off];
    const sym = adtOffsetToSym.get(off)!;
    registerOwnDef(am.isAdtDefIdx, `${sym}:is`);
    for (let v = 0; v < am.variantCtorDefIdxs.length; v++) {
      registerOwnDef(am.variantCtorDefIdxs[v], `${sym}:ctor:${v}`);
    }
    for (let v = 0; v < am.variantPredDefIdxs.length; v++) {
      registerOwnDef(am.variantPredDefIdxs[v], `${sym}:pred:${v}`);
    }
    for (const mName of Array.from(am.methods.keys()).sort()) {
      registerOwnDef(am.methods.get(mName)!.defIdx, `${sym}:meth:${mName}`);
    }
  }

  const exportedRefineOffsets = Array.from(refineOffsetToSym.keys()).sort((a, b) =>
    refineOffsetToSym.get(a)!.localeCompare(refineOffsetToSym.get(b)!)
  );
  for (const rOff of exportedRefineOffsets) {
    const rm = ownRefineMetas[rOff];
    const sym = refineOffsetToSym.get(rOff)!;
    if (rm.predDefIdx >= 0) {
      registerOwnDef(rm.predDefIdx, `${sym}:pred`);
    }
  }

  const assignExportValDefs = (exp: ModuleExports, prefix: string): void => {
    for (const k of Array.from(exp.values.keys()).sort()) {
      const v = exp.values.get(k)!;
      if (v.kind === 'internal-prim') {
        throw new Error(`Internal primitive '${v.primName}' cannot be exported`);
      }
      registerOwnDef(v.defIdx, `${prefix}val:${k}`);
    }
    for (const k of Array.from(exp.modules.keys()).sort()) {
      assignExportValDefs(exp.modules.get(k)!, `${prefix}mod:${k}/`);
    }
  };
  assignExportValDefs(cm.exports, '');

  const symbols: ModuleOwnSymbols = {
    defOffsetToSym,
    defSymToOffset,
    adtOffsetToSym,
    adtSymToOffset,
    refineOffsetToSym,
    refineSymToOffset,
    freeSkolemIdToSym,
    freeSkolemSymToId,
    freeSkolemOrderedSyms,
  };
  anyCm.ownSymbolTable = symbols;

  const hashEnc = new RelEncoder(session, cm, symbols, true);
  const hashExports = hashEnc.encodeModuleExports(cm.exports);
  const hashAdts = exportedAdtOffsets.map((off) => [adtOffsetToSym.get(off)!, hashEnc.encodeAdtMeta(cm.adtMetas[off])]);
  const hashRefines = exportedRefineOffsets.map((off) => [
    refineOffsetToSym.get(off)!,
    hashEnc.encodeRefineMeta(ownRefineMetas[off]),
  ]);
  const exportedDefOffsets = Array.from(defOffsetToSym.keys()).sort((a, b) =>
    defOffsetToSym.get(a)!.localeCompare(defOffsetToSym.get(b)!)
  );
  const hashDefClosedTys = exportedDefOffsets.map((off) => [
    defOffsetToSym.get(off)!,
    hashEnc.encodeCoreTy(cm.slotSigs[off].closedTy),
  ]);
  const ifaceHash = sha256Hex(
    JSON.stringify({
      v: MODULE_STORE_FORMAT,
      origins: hashEnc.origins,
      freeSkolems: freeSkolemOrderedSyms.length,
      exports: hashExports,
      adts: hashAdts,
      refines: hashRefines,
      closedTys: hashDefClosedTys,
    })
  ).slice(0, 32);
  anyCm.ifaceHash = ifaceHash;
  return { symbols, ifaceHash };
}

export function saveModuleToStore(
  store: StaticModuleStore,
  session: StaticModuleSession,
  cm: SessionCachedModule,
  modKey: string,
  stats?: ModuleStoreStats
): void {
  const { symbols, ifaceHash } = ensureModuleSymbolsAndHash(session, cm);
  (cm as any).storeModKey = modKey;

  const ifaceEnc = new RelEncoder(session, cm, symbols, false);
  const relExports = ifaceEnc.encodeModuleExports(cm.exports);
  const ownDefSyms: [string, number][] = [];
  for (const [sym, off] of symbols.defSymToOffset) ownDefSyms.push([sym, off]);
  ownDefSyms.sort((a, b) => a[0].localeCompare(b[0]));

  const ownAdtSyms: [string, number][] = [];
  for (const [sym, off] of symbols.adtSymToOffset) ownAdtSyms.push([sym, off]);
  ownAdtSyms.sort((a, b) => a[0].localeCompare(b[0]));

  const ownRefineSyms: [string, number][] = [];
  for (const [sym, off] of symbols.refineSymToOffset) ownRefineSyms.push([sym, off]);
  ownRefineSyms.sort((a, b) => a[0].localeCompare(b[0]));

  const metaEnc = new RelEncoder(session, cm, symbols, false);
  const usedExtDefs = new Map<string, [string, string]>();
  const relAdtMetas = cm.adtMetas.map((am) => metaEnc.encodeAdtMeta(am));
  const relRefineMetas = (cm.refineMetas ?? []).map((rm) => metaEnc.encodeRefineMeta(rm));
  const relSlotSigs = cm.slotSigs.map((sig) => metaEnc.encodeSlotSig(sig));
  const relAdts = cm.unit.adts.map((a) => metaEnc.encodeAdtDecl(a));
  const relRefines = (cm.unit.refines ?? []).map((r) => metaEnc.encodeRefineDecl(r));
  let relJsFfi: StoredJsFfiPayload | undefined = undefined;
  if (cm.unit.jsFfi !== undefined) {
    relJsFfi = {
      uri: cm.unit.jsFfi.uri,
      source: cm.unit.jsFfi.source,
      deps: cm.unit.jsFfi.deps.map((dep) => ({
        key: dep.key,
        values: dep.values.map((vs) => {
          const ref = metaEnc.encodeDefRef(vs.defIdx);
          if (ref[0] > 0) {
            const oKey = metaEnc.origins[ref[0]];
            usedExtDefs.set(`${oKey}\0${ref[1]}`, [oKey, String(ref[1])]);
          }
          return {
            name: vs.name,
            def: ref,
            ...(vs.derefRef !== undefined ? { derefRef: vs.derefRef } : {}),
          };
        }),
      })),
      exports: cm.unit.jsFfi.exports.map((ex) => ({
        name: ex.name,
        def: metaEnc.encodeDefRef(ex.defIdx),
      })),
    };
  }

  const irEnc = new RelEncoder(session, cm, symbols, false);
  const relDecls = cm.unit.decls.map((d) => irEnc.encodeTopDecl(d, cm.unit.name, usedExtDefs));
  const sortedExtDefs = Array.from(usedExtDefs.values()).sort((a, b) =>
    a[0] === b[0] ? a[1].localeCompare(b[1]) : a[0].localeCompare(b[0])
  );
  (cm as any).usedExternalDefs = sortedExtDefs;

  const ifacePayload: StoredIfaceFile = {
    version: MODULE_STORE_FORMAT,
    modKey,
    ifaceHash,
    origins: ifaceEnc.origins,
    metaOrigins: metaEnc.origins,
    depKeys: cm.depKeys.slice(),
    numOwnDefs: countUnitOwnDefs(cm.unit),
    numOwnAdts: cm.unit.adts.length,
    freeSkolemOrderedSyms: symbols.freeSkolemOrderedSyms,
    ownDefSyms,
    ownAdtSyms,
    ownRefineSyms,
    exports: relExports,
    adtMetas: relAdtMetas,
    refineMetas: relRefineMetas,
    slotSigs: relSlotSigs,
    adts: relAdts,
    refines: relRefines,
    ...(relJsFfi !== undefined ? { jsFfi: relJsFfi } : {}),
    ...(cm.unit.jsAdtHooks !== undefined ? { jsAdtHooks: cm.unit.jsAdtHooks } : {}),
    usedExternalDefs: sortedExtDefs,
    hasCheckLog: Boolean(cm.hasCheckLog),
  };

  const irPayload: StoredIrFile = {
    version: MODULE_STORE_FORMAT,
    modKey,
    origins: irEnc.origins,
    decls: relDecls,
  };

  const prefix = sanitizeModuleFilePrefix(cm.key);
  store.writeText(`${prefix}-${modKey}.iface.json`, JSON.stringify(ifacePayload));
  store.writeText(`${prefix}-${modKey}.ir.json`, JSON.stringify(irPayload));
  if (stats) stats.ifaceSaves++;
}

export function tryLoadModuleFromStore(
  store: StaticModuleStore,
  session: StaticModuleSession,
  sessionKey: string,
  targetUri: string,
  contentHash: string,
  modKey: string,
  baseDefs: number,
  baseAdts: number,
  baseSkolemId: number,
  stats?: ModuleStoreStats
): SessionCachedModule | undefined {
  const prefix = sanitizeModuleFilePrefix(sessionKey);
  const ifaceRead = store.readTextWithSource
    ? store.readTextWithSource(`${prefix}-${modKey}.iface.json`)
    : (() => {
        const c = store.readText(`${prefix}-${modKey}.iface.json`);
        return c !== undefined ? { content: c, isReadOnly: false } : undefined;
      })();
  if (ifaceRead === undefined) {
    if (stats) stats.ifaceMisses++;
    return undefined;
  }
  const isReadOnlyHit = ifaceRead.isReadOnly;
  const eagerRawIr = !isReadOnlyHit ? store.readText(`${prefix}-${modKey}.ir.json`) : undefined;
  if (!isReadOnlyHit && eagerRawIr === undefined) {
    if (stats) stats.ifaceMisses++;
    return undefined;
  }
  try {
    const iface = JSON.parse(ifaceRead.content) as StoredIfaceFile;
    if (iface.version !== MODULE_STORE_FORMAT || iface.modKey !== modKey) {
      if (stats) stats.ifaceMisses++;
      return undefined;
    }

    for (let i = 1; i < iface.origins.length; i++) {
      if (!session.get(iface.origins[i])) {
        if (stats) stats.ifaceMisses++;
        return undefined;
      }
    }
    for (let i = 1; i < iface.metaOrigins.length; i++) {
      if (!session.get(iface.metaOrigins[i])) {
        if (stats) stats.ifaceMisses++;
        return undefined;
      }
    }

    let eagerIr: StoredIrFile | undefined = undefined;
    if (eagerRawIr !== undefined) {
      eagerIr = JSON.parse(eagerRawIr) as StoredIrFile;
      if (eagerIr.version !== MODULE_STORE_FORMAT || eagerIr.modKey !== modKey) {
        if (stats) stats.ifaceMisses++;
        return undefined;
      }
      for (let i = 1; i < eagerIr.origins.length; i++) {
        if (!session.get(eagerIr.origins[i])) {
          if (stats) stats.ifaceMisses++;
          return undefined;
        }
      }
    }

    const baseRefines =
      session.modules.length > 0
        ? (session.modules[session.modules.length - 1].baseRefines ?? 0) +
          (session.modules[session.modules.length - 1].refineMetas?.length ?? 0)
        : 0;
    const ifaceDec = new RelDecoder(
      session,
      iface.origins,
      baseDefs,
      baseAdts,
      baseSkolemId,
      iface.freeSkolemOrderedSyms,
      baseRefines
    );
    const decodedExports = ifaceDec.decodeModuleExports(iface.exports);

    const metaDec = new RelDecoder(
      session,
      iface.metaOrigins,
      baseDefs,
      baseAdts,
      baseSkolemId,
      iface.freeSkolemOrderedSyms,
      baseRefines
    );
    metaDec.nextSkolemId = Math.max(metaDec.nextSkolemId, ifaceDec.nextSkolemId);

    const adtMetas = iface.adtMetas.map((ram, idx) => metaDec.decodeAdtMeta(ram, idx));
    const refineMetas = (iface.refineMetas ?? []).map((rrm, idx) => metaDec.decodeRefineMeta(rrm, idx));
    const slotSigs = iface.slotSigs.map((rsig) => metaDec.decodeSlotSig(rsig));
    const adts = iface.adts.map((ra) => metaDec.decodeAdtDecl(ra));
    const refines = (iface.refines ?? []).map((rr) => metaDec.decodeRefineDecl(rr));
    for (let ri = 0; ri < refineMetas.length && ri < refines.length; ri++) {
      refineMetas[ri].coreDecl = refines[ri];
    }
    const jsFfi =
      iface.jsFfi !== undefined
        ? {
            uri: targetUri,
            source: iface.jsFfi.source,
            deps: iface.jsFfi.deps.map((dep) => ({
              key: dep.key,
              values: dep.values.map((vs) => ({
                name: vs.name,
                defIdx: metaDec.decodeDefRef(vs.def),
                ...(vs.derefRef !== undefined ? { derefRef: vs.derefRef } : {}),
              })),
            })),
            exports: iface.jsFfi.exports.map((ex) => ({
              name: ex.name,
              defIdx: metaDec.decodeDefRef(ex.def),
            })),
          }
        : undefined;

    const decodeDeclsFromIr = (parsedIr: StoredIrFile): TopDecl[] => {
      const irDec = new RelDecoder(
        session,
        parsedIr.origins,
        baseDefs,
        baseAdts,
        baseSkolemId,
        iface.freeSkolemOrderedSyms,
        baseRefines
      );
      irDec.nextSkolemId = Math.max(irDec.nextSkolemId, metaDec.nextSkolemId);
      return parsedIr.decls.map((rd) => irDec.decodeTopDecl(rd, targetUri));
    };

    const unit: CoreModuleUnit = {
      name: targetUri,
      baseAdts,
      baseRefines,
      baseDefs,
      adts,
      refines,
      decls: eagerIr !== undefined ? decodeDeclsFromIr(eagerIr) : [],
      ...(jsFfi !== undefined ? { jsFfi } : {}),
      ...(iface.jsAdtHooks !== undefined ? { jsAdtHooks: iface.jsAdtHooks } : {}),
    };

    if (isReadOnlyHit && eagerIr === undefined) {
      let lazyDecls: TopDecl[] | undefined = undefined;
      Object.defineProperty(unit, 'decls', {
        configurable: true,
        enumerable: true,
        get(): TopDecl[] {
          if (lazyDecls === undefined) {
            const rawLazyIr = store.readText(`${prefix}-${modKey}.ir.json`);
            if (rawLazyIr === undefined) {
              throw new Error(`Missing cached IR file '${prefix}-${modKey}.ir.json'`);
            }
            const parsedLazyIr = JSON.parse(rawLazyIr) as StoredIrFile;
            if (parsedLazyIr.version !== MODULE_STORE_FORMAT || parsedLazyIr.modKey !== modKey) {
              throw new Error(`Invalid cached IR file '${prefix}-${modKey}.ir.json'`);
            }
            lazyDecls = decodeDeclsFromIr(parsedLazyIr);
          }
          return lazyDecls;
        },
      });
    }

    const defOffsetToSym = new Map<number, string>();
    const defSymToOffset = new Map<string, number>();
    for (const [sym, off] of iface.ownDefSyms) {
      defSymToOffset.set(sym, off);
      defOffsetToSym.set(off, sym);
    }
    const adtOffsetToSym = new Map<number, string>();
    const adtSymToOffset = new Map<string, number>();
    for (const [sym, off] of iface.ownAdtSyms) {
      adtSymToOffset.set(sym, off);
      adtOffsetToSym.set(off, sym);
    }
    const refineOffsetToSym = new Map<number, string>();
    const refineSymToOffset = new Map<string, number>();
    for (const [sym, off] of iface.ownRefineSyms ?? []) {
      refineSymToOffset.set(sym, off);
      refineOffsetToSym.set(off, sym);
    }
    const freeSkolemIdToSym = new Map<number, string>();
    const freeSkolemSymToId = new Map<string, number>();
    for (let i = 0; i < iface.freeSkolemOrderedSyms.length; i++) {
      const sym = iface.freeSkolemOrderedSyms[i];
      const sid = ifaceDec.ownFreeSkolemIds[i];
      freeSkolemIdToSym.set(sid, sym);
      freeSkolemSymToId.set(sym, sid);
    }

    const depKeySet = new Set<string>(iface.depKeys);
    for (let i = 1; i < iface.origins.length; i++) depKeySet.add(iface.origins[i]);
    for (let i = 1; i < iface.metaOrigins.length; i++) depKeySet.add(iface.metaOrigins[i]);
    if (eagerIr !== undefined) {
      for (let i = 1; i < eagerIr.origins.length; i++) depKeySet.add(eagerIr.origins[i]);
    }
    for (const [extOrigin] of iface.usedExternalDefs) depKeySet.add(extOrigin);

    const maxSkolemId = Math.max(baseSkolemId, metaDec.nextSkolemId - 1);
    const cm: SessionCachedModule = {
      key: sessionKey,
      contentHash,
      unit,
      exports: decodedExports,
      adtMetas,
      baseRefines,
      refineMetas,
      slotSigs,
      maxSkolemId,
      depKeys: Array.from(depKeySet),
      hasCheckLog: iface.hasCheckLog,
      wasmRegistered: false,
    };
    const anyCm = cm as any;
    anyCm.isReadOnlySigOnly = isReadOnlyHit;
    anyCm.ifaceHash = iface.ifaceHash;
    anyCm.storeModKey = modKey;
    anyCm.usedExternalDefs = iface.usedExternalDefs;
    anyCm.ownSymbolTable = {
      defOffsetToSym,
      defSymToOffset,
      adtOffsetToSym,
      adtSymToOffset,
      refineOffsetToSym,
      refineSymToOffset,
      freeSkolemIdToSym,
      freeSkolemSymToId,
      freeSkolemOrderedSyms: iface.freeSkolemOrderedSyms,
    } satisfies ModuleOwnSymbols;

    if (stats) stats.ifaceHits++;
    return cm;
  } catch (_e) {
    if (stats) stats.ifaceMisses++;
    return undefined;
  }
}

function collectExternalDefsFromUnit(
  session: StaticModuleSession,
  cm: SessionCachedModule
): readonly (readonly [string, string])[] {
  const anyCm = cm as any;
  if (Array.isArray(anyCm.usedExternalDefs)) {
    return anyCm.usedExternalDefs;
  }
  const { symbols } = ensureModuleSymbolsAndHash(session, cm);
  const enc = new RelEncoder(session, cm, symbols, false);
  const used = new Map<string, [string, string]>();
  for (const d of cm.unit.decls) {
    enc.encodeTopDecl(d, cm.unit.name, used);
  }
  if (cm.unit.jsFfi) {
    for (const dep of cm.unit.jsFfi.deps) {
      for (const vs of dep.values) {
        const ref = enc.encodeDefRef(vs.defIdx);
        if (ref[0] > 0) {
          const oKey = enc.origins[ref[0]];
          used.set(`${oKey}\0${ref[1]}`, [oKey, String(ref[1])]);
        }
      }
    }
  }
  const sorted = Array.from(used.values()).sort((a, b) =>
    a[0] === b[0] ? a[1].localeCompare(b[1]) : a[0].localeCompare(b[0])
  );
  anyCm.usedExternalDefs = sorted;
  return sorted;
}

function computeModuleJsKey(
  session: StaticModuleSession,
  cm: SessionCachedModule,
  noGas: boolean,
  accFlatGvars: ReadonlyMap<number, number>,
  tierKey: string = ''
): string | undefined {
  const modKey = (cm as any).storeModKey as string | undefined;
  if (!modKey) return undefined;
  const extDefs = collectExternalDefsFromUnit(session, cm);
  const flatSig: [string, string, number][] = [];
  for (const [originKey, sym] of extDefs) {
    const depCm = session.get(originKey);
    if (!depCm) return undefined;
    const tbl = ensureModuleSymbolsAndHash(session, depCm).symbols;
    const off = tbl.defSymToOffset.get(sym);
    if (off === undefined) return undefined;
    const targetDefIdx = depCm.unit.baseDefs + off;
    const flatArity = accFlatGvars.get(targetDefIdx);
    flatSig.push([originKey, sym, flatArity !== undefined ? flatArity : -1]);
  }
  const tierSuffix = tierKey ? `|tiers:${tierKey}` : '';
  return sha256Hex(`${MODULE_STORE_FORMAT}|js|${modKey}|${noGas ? 1 : 0}${tierSuffix}|${JSON.stringify(flatSig)}`).slice(0, 32);
}

export function tryLoadModuleJsFromStore(
  store: StaticModuleStore,
  session: StaticModuleSession,
  cm: SessionCachedModule,
  noGas: boolean,
  accFlatGvars: Map<number, number>,
  compileFactory: (code: string, name: string, meta: JsUnitLinkMeta) => (rt: any, link?: any) => any,
  stats?: ModuleStoreStats,
  tierKey: string = ''
): boolean {
  const jsKey = computeModuleJsKey(session, cm, noGas, accFlatGvars, tierKey);
  if (!jsKey) return false;
  const prefix = sanitizeModuleFilePrefix(cm.key);
  const rawMeta = store.readText(`${prefix}-${jsKey}.jsmeta.json`);
  const rawJs = rawMeta !== undefined ? store.readText(`${prefix}-${jsKey}.module.js`) : undefined;
  if (rawMeta === undefined || rawJs === undefined) {
    if (stats) stats.jsMisses++;
    return false;
  }
  try {
    const metaFile = JSON.parse(rawMeta) as StoredJsMetaFile;
    if (metaFile.version !== MODULE_STORE_FORMAT || metaFile.jsKey !== jsKey || metaFile.noGas !== noGas) {
      if (stats) stats.jsMisses++;
      return false;
    }
    const dec = new RelDecoder(
      session,
      metaFile.origins,
      cm.unit.baseDefs,
      cm.unit.baseAdts,
      1,
      [],
      cm.baseRefines ?? cm.unit.baseRefines ?? 0
    );
    const importGvars = metaFile.importGvars.map((r) => dec.decodeDefRef(r));
    const importAdts = metaFile.importAdts.map((r) => dec.decodeAdtRef(r));
    const linkMeta: JsUnitLinkMeta = {
      defaultUri: cm.unit.jsFfi ? cm.unit.jsFfi.uri : cm.unit.name,
      baseDefs: cm.unit.baseDefs,
      numDefs: metaFile.numDefs,
      baseAdts: cm.unit.baseAdts,
      numAdts: metaFile.numAdts,
      importGvars,
      importAdts,
    };
    const rebasedFlats: [number, number][] = [];
    for (const [localOff, arity] of metaFile.localFlatEntries) {
      const defIdx = cm.unit.baseDefs + localOff;
      accFlatGvars.set(defIdx, arity);
      rebasedFlats.push([defIdx, arity]);
    }
    cm.jsCode = rawJs;
    cm.jsLinkMeta = linkMeta;
    cm.jsFactory = compileFactory(rawJs, cm.unit.name, linkMeta);
    cm.flatEntries = rebasedFlats;
    cm.jsNoGas = noGas;
    cm.jsTierKey = tierKey;
    if (stats) stats.jsHits++;
    return true;
  } catch (_e) {
    if (stats) stats.jsMisses++;
    return false;
  }
}

export function saveModuleJsToStore(
  store: StaticModuleStore,
  session: StaticModuleSession,
  cm: SessionCachedModule,
  noGas: boolean,
  accFlatGvars: ReadonlyMap<number, number>,
  stats?: ModuleStoreStats,
  tierKey: string = ''
): void {
  const jsKey = computeModuleJsKey(session, cm, noGas, accFlatGvars, tierKey);
  if (!jsKey || !cm.jsCode || !cm.jsLinkMeta || !cm.flatEntries) return;
  const { symbols } = ensureModuleSymbolsAndHash(session, cm);
  const enc = new RelEncoder(session, cm, symbols, false);
  const meta = cm.jsLinkMeta as JsUnitLinkMeta;
  const importGvars = meta.importGvars.map((g) => enc.encodeDefRef(g));
  const importAdts = meta.importAdts.map((a) => enc.encodeAdtRef(a));
  const localFlatEntries: [number, number][] = cm.flatEntries.map(([defIdx, arity]) => [
    defIdx - cm.unit.baseDefs,
    arity,
  ]);
  const metaPayload: StoredJsMetaFile = {
    version: MODULE_STORE_FORMAT,
    jsKey,
    noGas,
    origins: enc.origins,
    numDefs: meta.numDefs,
    numAdts: meta.numAdts,
    importGvars,
    importAdts,
    localFlatEntries,
  };
  const prefix = sanitizeModuleFilePrefix(cm.key);
  store.writeText(`${prefix}-${jsKey}.module.js`, cm.jsCode);
  store.writeText(`${prefix}-${jsKey}.jsmeta.json`, JSON.stringify(metaPayload));
  if (stats) stats.jsSaves++;
}

interface StoredLeafIrFile {
  readonly version: string;
  readonly leafKey: string;
  readonly origins: readonly string[];
  readonly adts: readonly any[];
  readonly refines?: readonly any[];
  readonly decls: readonly any[];
  readonly main: any;
  readonly mainTy: any;
  readonly jsAdtHooks?: readonly JsAdtHookEntry[];
  readonly hasCheckLog: boolean;
  readonly usedExternalDefs: readonly (readonly [string, string])[];
}

const EMPTY_OWN_SYMBOLS: ModuleOwnSymbols = {
  defOffsetToSym: new Map(),
  defSymToOffset: new Map(),
  adtOffsetToSym: new Map(),
  adtSymToOffset: new Map(),
  refineOffsetToSym: new Map(),
  refineSymToOffset: new Map(),
  freeSkolemIdToSym: new Map(),
  freeSkolemSymToId: new Map(),
  freeSkolemOrderedSyms: [],
};

function makeDummySelfModuleForLeaf(leafUri: string, unit: CoreModuleUnit): SessionCachedModule {
  return {
    key: `leaf:${leafUri}`,
    contentHash: '',
    unit,
    exports: { values: new Map(), types: new Map(), adts: new Map(), modules: new Map() },
    adtMetas: [],
    baseRefines: unit.baseRefines ?? 0,
    slotSigs: [],
    maxSkolemId: 0,
    depKeys: [],
    wasmRegistered: false,
  };
}

function leafArtifactPrefix(leafUri: string): string {
  return `static-v2-leaf_${sanitizeModuleFilePrefix(`user:${leafUri}`)}`;
}

export function saveLeafToStore(
  store: StaticModuleStore,
  session: StaticModuleSession,
  leafUri: string,
  leafKey: string,
  leafUnit: CoreModuleUnit,
  leafHasCheckLog: boolean
): void {
  const dummySelf = makeDummySelfModuleForLeaf(leafUri, leafUnit);
  const enc = new RelEncoder(session, dummySelf, EMPTY_OWN_SYMBOLS, false);
  const usedExtDefs = new Map<string, [string, string]>();
  const adts = leafUnit.adts.map((a) => enc.encodeAdtDecl(a));
  const refines = (leafUnit.refines ?? []).map((r) => enc.encodeRefineDecl(r));
  const decls = leafUnit.decls.map((d) => enc.encodeTopDecl(d, leafUnit.name, usedExtDefs));
  const main = enc.encodeExpr(leafUnit.main!, leafUnit.name, usedExtDefs);
  const mainTy = enc.encodeCoreTy(leafUnit.mainTy!);
  const sortedExtDefs = Array.from(usedExtDefs.values()).sort((a, b) =>
    a[0] === b[0] ? a[1].localeCompare(b[1]) : a[0].localeCompare(b[0])
  );
  const payload: StoredLeafIrFile = {
    version: MODULE_STORE_FORMAT,
    leafKey,
    origins: enc.origins,
    adts,
    refines,
    decls,
    main,
    mainTy,
    ...(leafUnit.jsAdtHooks !== undefined ? { jsAdtHooks: leafUnit.jsAdtHooks } : {}),
    hasCheckLog: leafHasCheckLog,
    usedExternalDefs: sortedExtDefs,
  };
  (leafUnit as any).__leafStoreKey = leafKey;
  (leafUnit as any).__leafUsedExternalDefs = sortedExtDefs;
  const prefix = leafArtifactPrefix(leafUri);
  store.writeText(`${prefix}-${leafKey}.ir.json`, JSON.stringify(payload));
}

export function tryLoadLeafFromStore(
  store: StaticModuleStore,
  session: StaticModuleSession,
  leafUri: string,
  leafKey: string,
  baseDefs: number,
  baseAdts: number
): { readonly unit: CoreModuleUnit; readonly hasCheckLog: boolean } | undefined {
  const prefix = leafArtifactPrefix(leafUri);
  const raw = store.readText(`${prefix}-${leafKey}.ir.json`);
  if (raw === undefined) return undefined;
  try {
    const parsed = JSON.parse(raw) as StoredLeafIrFile;
    if (parsed.version !== MODULE_STORE_FORMAT || parsed.leafKey !== leafKey) return undefined;
    for (let i = 1; i < parsed.origins.length; i++) {
      if (!session.get(parsed.origins[i])) return undefined;
    }
    const baseRefines =
      session.modules.length > 0
        ? (session.modules[session.modules.length - 1].baseRefines ??
            session.modules[session.modules.length - 1].unit.baseRefines ??
            0) +
          (session.modules[session.modules.length - 1].refineMetas?.length ??
            session.modules[session.modules.length - 1].unit.refines?.length ??
            0)
        : 0;
    const dec = new RelDecoder(session, parsed.origins, baseDefs, baseAdts, 1, [], baseRefines);
    const unit: CoreModuleUnit = {
      name: leafUri,
      baseAdts,
      baseRefines,
      baseDefs,
      adts: parsed.adts.map((ra) => dec.decodeAdtDecl(ra)),
      refines: (parsed.refines ?? []).map((rr) => dec.decodeRefineDecl(rr)),
      decls: parsed.decls.map((rd) => dec.decodeTopDecl(rd, leafUri)),
      main: dec.decodeExpr(parsed.main, leafUri),
      mainTy: dec.decodeCoreTy(parsed.mainTy),
      ...(parsed.jsAdtHooks !== undefined ? { jsAdtHooks: parsed.jsAdtHooks } : {}),
    };
    (unit as any).__leafStoreKey = leafKey;
    (unit as any).__leafUsedExternalDefs = parsed.usedExternalDefs;
    return { unit, hasCheckLog: Boolean(parsed.hasCheckLog) };
  } catch (_e) {
    return undefined;
  }
}

function computeLeafJsKey(
  session: StaticModuleSession,
  leafUnit: CoreModuleUnit,
  noGas: boolean,
  accFlatGvars: ReadonlyMap<number, number>,
  tierKey: string = ''
): string | undefined {
  const leafKey = (leafUnit as any).__leafStoreKey as string | undefined;
  const extDefs = (leafUnit as any).__leafUsedExternalDefs as readonly (readonly [string, string])[] | undefined;
  if (!leafKey || !Array.isArray(extDefs)) return undefined;
  const flatSig: [string, string, number][] = [];
  for (const [originKey, sym] of extDefs) {
    const depCm = session.get(originKey);
    if (!depCm) return undefined;
    const tbl = ensureModuleSymbolsAndHash(session, depCm).symbols;
    const off = tbl.defSymToOffset.get(sym);
    if (off === undefined) return undefined;
    const targetDefIdx = depCm.unit.baseDefs + off;
    const flatArity = accFlatGvars.get(targetDefIdx);
    flatSig.push([originKey, sym, flatArity !== undefined ? flatArity : -1]);
  }
  const tierSuffix = tierKey ? `|tiers:${tierKey}` : '';
  return sha256Hex(`${MODULE_STORE_FORMAT}|leafjs|${leafKey}|${noGas ? 1 : 0}${tierSuffix}|${JSON.stringify(flatSig)}`).slice(0, 32);
}

export function tryLoadLeafJsFromStore(
  store: StaticModuleStore,
  session: StaticModuleSession,
  leafUnit: CoreModuleUnit,
  noGas: boolean,
  accFlatGvars: ReadonlyMap<number, number>,
  tierKey: string = ''
): { readonly code: string; readonly meta: JsUnitLinkMeta } | undefined {
  const jsKey = computeLeafJsKey(session, leafUnit, noGas, accFlatGvars, tierKey);
  if (!jsKey) return undefined;
  const prefix = leafArtifactPrefix(leafUnit.name);
  const rawMeta = store.readText(`${prefix}-${jsKey}.jsmeta.json`);
  const rawJs = rawMeta !== undefined ? store.readText(`${prefix}-${jsKey}.module.js`) : undefined;
  if (rawMeta === undefined || rawJs === undefined) return undefined;
  try {
    const metaFile = JSON.parse(rawMeta) as StoredJsMetaFile;
    if (metaFile.version !== MODULE_STORE_FORMAT || metaFile.jsKey !== jsKey || metaFile.noGas !== noGas) {
      return undefined;
    }
    const dec = new RelDecoder(
      session,
      metaFile.origins,
      leafUnit.baseDefs,
      leafUnit.baseAdts,
      1,
      [],
      leafUnit.baseRefines ?? 0
    );
    const meta: JsUnitLinkMeta = {
      defaultUri: leafUnit.name,
      baseDefs: leafUnit.baseDefs,
      numDefs: metaFile.numDefs,
      baseAdts: leafUnit.baseAdts,
      numAdts: metaFile.numAdts,
      importGvars: metaFile.importGvars.map((r) => dec.decodeDefRef(r)),
      importAdts: metaFile.importAdts.map((r) => dec.decodeAdtRef(r)),
    };
    return { code: rawJs, meta };
  } catch (_e) {
    return undefined;
  }
}

export function saveLeafJsToStore(
  store: StaticModuleStore,
  session: StaticModuleSession,
  leafUnit: CoreModuleUnit,
  noGas: boolean,
  accFlatGvars: ReadonlyMap<number, number>,
  code: string,
  meta: JsUnitLinkMeta,
  tierKey: string = ''
): void {
  const jsKey = computeLeafJsKey(session, leafUnit, noGas, accFlatGvars, tierKey);
  if (!jsKey) return;
  const dummySelf = makeDummySelfModuleForLeaf(leafUnit.name, leafUnit);
  const enc = new RelEncoder(session, dummySelf, EMPTY_OWN_SYMBOLS, false);
  const metaPayload: StoredJsMetaFile = {
    version: MODULE_STORE_FORMAT,
    jsKey,
    noGas,
    origins: enc.origins,
    numDefs: meta.numDefs,
    numAdts: meta.numAdts,
    importGvars: meta.importGvars.map((g) => enc.encodeDefRef(g)),
    importAdts: meta.importAdts.map((a) => enc.encodeAdtRef(a)),
    localFlatEntries: [],
  };
  const prefix = leafArtifactPrefix(leafUnit.name);
  store.writeText(`${prefix}-${jsKey}.module.js`, code);
  store.writeText(`${prefix}-${jsKey}.jsmeta.json`, JSON.stringify(metaPayload));
}
