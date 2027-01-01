import * as A from '../ast';
import { Loc } from '../srcloc';
import { BuiltinEntry, lookupBuiltin, lookupBuiltinPrim } from './builtins';
import { StaticCompileError } from './errors';
import { normalizeStaticSurface } from './infer-normalize';
import { enforceProgramWellFormed } from './infer-prepass';
import {
  AdtMeta,
  CastSiteHintMeta,
  GlobalSlot,
  IColKey,
  IExpr,
  IPolyBinder,
  ITy,
  IValIndex,
  InferOptions,
  KUVarNode,
  LocalEntry,
  ModuleExports,
  PolyScheme,
  RUVarNode,
  RecordedAsCast,
  RefineMeta,
  ScopeEnv,
  SessionCachedModule,
  StaticModuleSession,
  TypeBinding,
  UVarNode,
  deref,
  fastContentHash,
  ityData,
  ityRefine,
  normalizeISchema,
  substArrowParamsInITy,
  substSkolemsAll,
} from './infer-types';
import { Expr, Ty } from './ir';
import { checkStaticModeGate } from './module-loader';
import {
  SerializedDepStep,
  StaticModuleStore,
  createDiskModuleStore,
  ensureModuleSymbolsAndHash,
} from './module-store';
import { getStaticTroveSource } from './stdlib';

export class InferContext {
  program: A.Program;
  readonly opts: InferOptions | undefined;
  readonly session: StaticModuleSession;
  contextName: string | undefined;
  readonly allUVars: UVarNode[];
  readonly allKUVars: KUVarNode[];
  readonly allRUVars: RUVarNode[];
  nextSkolemId: number;
  readonly apartPairs: { a: IColKey; b: IColKey; loc: Loc }[];
  readonly rowAvoidConstraints: { rowId: number; key: IColKey; loc: Loc }[];
  readonly deferredDotNodes: Extract<IExpr, { tag: 'ideferred_dot' }>[];
  readonly deferredExtendNodes: Extract<IExpr, { tag: 'ideferred_extend' }>[];
  readonly deferredPolyDotNodes: Extract<IExpr, { tag: 'ideferred_poly_dot' }>[];
  readonly pendingBlankAdtUVars: UVarNode[];
  readonly pendingBlankAdtFinalizers: (() => void)[];
  readonly adts: AdtMeta[];
  readonly refines: RefineMeta[];
  readonly inlinePredRefineMap: Map<string, number>;
  readonly recordedAsCasts: RecordedAsCast[];
  hasCandidateRefineCasts: boolean;
  readonly coreExprCastMeta: WeakMap<Expr, CastSiteHintMeta>;
  readonly pendingDefs: GlobalSlot[];
  readonly compiledTroveModules: Map<string, ModuleExports>;
  readonly compilingTroveSet: Set<string>;
  readonly compiledJsTroveModules: Map<string, ModuleExports>;
  readonly compilingJsTroveSet: Set<string>;
  readonly compiledUserModules: Map<string, ModuleExports>;
  readonly compilingUserSet: Set<string>;
  readonly visitedSessionKeys: Set<string>;
  readonly activeDepCollectors: Set<string>[];
  readonly activeStore: StaticModuleStore | undefined;
  readonly activeStepCollectors: { steps: SerializedDepStep[]; enabled: boolean; pausedDepth: number }[];
  funOrMethodNesting: number;
  readonly checksOpt: string;
  currentModuleRunChecks: boolean;
  currentCheckBlockName: string | undefined;
  currentUnitHasCheckLog: boolean;
  currentModuleBaseDir: string | undefined;
  readonly queryState: { scheme?: PolyScheme; typeDef?: string };
  readonly diagContextStack: DiagContextFrame[];
  readonly activeMuUnifyStack: Set<string>;
  readonly activeMuSubStack: Set<string>;
  readonly muObjIdentityIds: WeakMap<object, number>;
  nextMuSubObjId: number;
  activeFormatTypesMap: ReadonlyMap<string, TypeBinding> | undefined;
  anonCheckCounter: number;
  anonExamplesCounter: number;

  constructor(program: A.Program, opts: InferOptions | undefined, session: StaticModuleSession) {
    this.program = program;
    this.opts = opts;
    this.session = session;
    this.activeMuUnifyStack = new Set<string>();
    this.activeMuSubStack = new Set<string>();
    this.muObjIdentityIds = new WeakMap<object, number>();
    this.nextMuSubObjId = 1;
    this.activeFormatTypesMap = undefined;
    this.anonCheckCounter = 0;
    this.anonExamplesCounter = 0;
    checkStaticModeGate(this.program, this.opts?.staticFlagEnabled !== false, this.opts?.requireContextHeader === true);
    if (!this.opts?.skipWellFormed) {
      enforceProgramWellFormed(this.program, this.opts?.allowShadow === true);
    }
    if (this.opts?.disallowPrelude) {
      if (this.program._use !== undefined) {
        throw new StaticCompileError(
          'well-formed',
          "'use' header is only allowed in the top definitions area",
          this.program._use.l
        );
      }
      if (this.program.imports.length > 0) {
        throw new StaticCompileError(
          'well-formed',
          "'import' and 'include' are only allowed in the top definitions area",
          this.program.imports[0].l
        );
      }
      if (!A.isSProvideNone(this.program._provide) || (this.program.provides && this.program.provides.length > 0)) {
        const pLoc = this.program.provides && this.program.provides.length > 0 ? this.program.provides[0].l : this.program._provide.l;
        throw new StaticCompileError(
          'well-formed',
          "'provide' is only allowed in the top definitions area",
          pLoc
        );
      }
      if (!A.isSProvideTypesNone(this.program.providedTypes)) {
        throw new StaticCompileError(
          'well-formed',
          "'provide-types' is only allowed in the top definitions area",
          this.program.providedTypes.l
        );
      }
    }
    this.program = normalizeStaticSurface(program);
    this.contextName = this.opts?.replTurn?.priorScope?.contextName;
    for (let i = 0; i < this.session.modules.length; i++) {
      const cm = this.session.modules[i];
      if (cm.key.startsWith('trove:')) {
        const tName = cm.key.slice('trove:'.length);
        const curSrc = getStaticTroveSource(tName) ?? '';
        if (cm.contentHash !== fastContentHash(curSrc)) {
          this.session.truncate(i);
          break;
        }
      }
    }
    this.allUVars = [];
    this.allKUVars = [];
    this.allRUVars = [];
    this.nextSkolemId = 1;
    this.apartPairs = [];
    this.rowAvoidConstraints = [];
    this.deferredDotNodes = [];
    this.deferredExtendNodes = [];
    this.deferredPolyDotNodes = [];
    this.pendingBlankAdtUVars = [];
    this.pendingBlankAdtFinalizers = [];
    this.adts = [];
    this.refines = [];
    this.inlinePredRefineMap = new Map();
    this.recordedAsCasts = [];
    this.hasCandidateRefineCasts = false;
    this.coreExprCastMeta = new WeakMap();
    this.pendingDefs = [];
    this.compiledTroveModules = new Map<string, ModuleExports>();
    this.compilingTroveSet = new Set<string>();
    this.compiledJsTroveModules = new Map<string, ModuleExports>();
    this.compilingJsTroveSet = new Set<string>();
    this.compiledUserModules = new Map<string, ModuleExports>();
    this.compilingUserSet = new Set<string>();
    this.visitedSessionKeys = new Set<string>();
    this.activeDepCollectors = [];
    this.activeStore = this.opts?.moduleStore ?? createDiskModuleStore(this.opts?.compiledDir, this.opts?.compiledReadOnlyDirs);
    this.activeStepCollectors = [];
    this.funOrMethodNesting = 0;
    this.checksOpt = this.opts?.checks ?? (this.opts?.checkMode === false ? 'none' : this.opts?.checkAll ? 'all' : 'main');
    this.currentModuleRunChecks = this.checksOpt !== 'none' && this.opts?.checkMode !== false;
    this.currentCheckBlockName = undefined;
    this.currentUnitHasCheckLog = false;
    for (const cm of this.session.modules) {
      if (cm.maxSkolemId >= this.nextSkolemId) {
        this.nextSkolemId = cm.maxSkolemId + 1;
      }
      for (const am of cm.adtMetas) {
        this.adts.push(am);
      }
      if (cm.refineMetas) {
        for (const rm of cm.refineMetas) {
          const rid = this.refines.length;
          const hydrated: RefineMeta = { ...rm, refineId: rid };
          this.refines.push(hydrated);
          if (hydrated.inlinePredKey) {
            this.inlinePredRefineMap.set(hydrated.inlinePredKey, rid);
          }
        }
      }
      for (const sig of cm.slotSigs) {
        this.pendingDefs.push({
          slotKind: 'imported',
          name: sig.name,
          binders: sig.binders,
          closedTy: sig.closedTy,
          scheme: sig.scheme,
        });
      }
    }
    this.currentModuleBaseDir = this.opts?.baseDir ?? (
      this.opts?.uri && this.opts.uri !== 'interactions' && !this.opts.uri.startsWith('builtin://') && typeof process !== 'undefined' && process.versions?.node
        ? require('path').dirname(this.opts.uri)
        : undefined
    );
    if (
      this.opts?.uri &&
      this.opts.uri !== 'interactions' &&
      !this.opts.uri.startsWith('builtin://') &&
      !/^https?:\/\//i.test(this.opts.uri) &&
      typeof process !== 'undefined' &&
      process.versions?.node
    ) {
      try {
        const fsMod = require('fs');
        if (fsMod.existsSync(this.opts.uri)) {
          this.opts.onResolvedLocalPath?.(fsMod.realpathSync(this.opts.uri));
        }
      } catch (_e) {}
    }
    this.queryState = {};
    this.diagContextStack = [];
    this.activeMuUnifyStack = new Set<string>();
    this.activeMuSubStack = new Set<string>();
    this.muObjIdentityIds = new WeakMap<object, number>();
    this.nextMuSubObjId = 1;
    this.activeFormatTypesMap = undefined;
    this.anonCheckCounter = 0;
    this.anonExamplesCounter = 0;
  }
}

export function recordDepEdge(st: InferContext, key: string): void {
  if (st.activeDepCollectors.length > 0) {
    st.activeDepCollectors[st.activeDepCollectors.length - 1].add(key);
  }
}

export function recordDepStep(st: InferContext, step: SerializedDepStep): void {
  if (st.activeStepCollectors.length > 0) {
    const top = st.activeStepCollectors[st.activeStepCollectors.length - 1];
    if (top.enabled && top.pausedDepth === 0) {
      top.steps.push(step);
    }
  }
}

export function markSessionVisited(st: InferContext, key: string): void {
  if (st.visitedSessionKeys.has(key)) return;
  st.visitedSessionKeys.add(key);
  const cm = st.session.get(key);
  if (cm !== undefined) {
    if (key.startsWith('trove:')) {
      st.compiledTroveModules.set(key.slice('trove:'.length), cm.exports);
    } else if (key.startsWith('trove-js:')) {
      st.compiledJsTroveModules.set(key.slice('trove-js:'.length), cm.exports);
    } else if (key.startsWith('user:')) {
      st.compiledUserModules.set(key.slice('user:'.length), cm.exports);
    }
    for (const dk of cm.depKeys) {
      markSessionVisited(st, dk);
    }
  }
}

export function getLoadedTroveWithDep(st: InferContext, modName: string): ModuleExports | undefined {
  const hit = st.compiledTroveModules.get(modName);
  if (hit !== undefined && !st.compilingTroveSet.has(modName)) {
    const sk = `trove:${modName}`;
    recordDepEdge(st, sk);
    markSessionVisited(st, sk);
  }
  return hit;
}

export function hydrateLoadedModuleIntoElaborator(st: InferContext, loadedCm: SessionCachedModule): void {
  if (loadedCm.maxSkolemId >= st.nextSkolemId) {
    st.nextSkolemId = loadedCm.maxSkolemId + 1;
  }
  for (const am of loadedCm.adtMetas) {
    st.adts.push(am);
  }
  if (loadedCm.refineMetas) {
    for (const rm of loadedCm.refineMetas) {
      const rid = st.refines.length;
      const hydrated: RefineMeta = { ...rm, refineId: rid };
      st.refines.push(hydrated);
      if (hydrated.inlinePredKey) {
        st.inlinePredRefineMap.set(hydrated.inlinePredKey, rid);
      }
    }
  }
  for (const sig of loadedCm.slotSigs) {
    st.pendingDefs.push({
      slotKind: 'imported',
      name: sig.name,
      binders: sig.binders,
      closedTy: sig.closedTy,
      scheme: sig.scheme,
    });
  }
  st.session.push(loadedCm);
  st.visitedSessionKeys.add(loadedCm.key);
}

export function collectDepIfacePairs(st: InferContext, depKeys: ReadonlySet<string>): [string, string][] {
  const sorted = Array.from(depKeys).sort();
  return sorted.map((dk) => {
    const depCm = st.session.get(dk);
    if (!depCm) {
      throw new Error(`Missing dependency '${dk}' in session while computing module key`);
    }
    return [dk, ensureModuleSymbolsAndHash(st.session, depCm).ifaceHash];
  });
}

export function addValSlot(st: InferContext, 
  name: string,
  ty: ITy,
  val: IExpr,
  loc: Loc,
  binders: readonly IPolyBinder[] = [],
  bodyTy?: ITy
): number {
  const idx = st.pendingDefs.length;
  st.pendingDefs.push({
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

export function freshSkolemId(st: InferContext): number {
  return st.nextSkolemId++;
}

export function freshUVar(st: InferContext, level: number): UVarNode {
  const uv: UVarNode = { tag: 'uvar', id: st.allUVars.length, level, upperBounds: [] };
  st.allUVars.push(uv);
  return uv;
}

export function freshKUVar(st: InferContext, level: number, avoid: readonly IColKey[] = []): KUVarNode {
  const kv: KUVarNode = { tag: 'kuvar', id: st.allKUVars.length, level, avoid: [...avoid] };
  st.allKUVars.push(kv);
  return kv;
}

export function freshRUVar(
  st: InferContext,
  level: number,
  avoid: readonly IColKey[] = [],
  inheritFrom?: RUVarNode
): RUVarNode {
  const rv: RUVarNode = {
    tag: 'ruvar',
    id: st.allRUVars.length,
    level,
    avoid: [...avoid],
    ...(inheritFrom?.defaultToSlushTop ? { defaultToSlushTop: true } : {}),
    ...(inheritFrom?.requiresNonSlush ? { requiresNonSlush: true } : {}),
  };
  st.allRUVars.push(rv);
  return rv;
}

export type DiagContextFrame =
  | { readonly tag: 'label'; readonly label: string }
  | { readonly tag: 'schema-entry'; readonly entryKind: 'column' | 'field'; readonly keyLabel: string };

const MAX_DIAG_CONTEXT_PARTS = 6;
const MAX_DIAG_SCHEMA_PATH_SEGMENTS = 8;

function withDiagFrame<T>(st: InferContext, frame: DiagContextFrame, fn: () => T): T {
  st.diagContextStack.push(frame);
  try {
    return fn();
  } finally {
    st.diagContextStack.pop();
  }
}

export function withDiagContext<T>(st: InferContext, label: string, fn: () => T): T {
  return withDiagFrame(st, { tag: 'label', label }, fn);
}

export function withDiagSchemaEntryContext<T>(
  st: InferContext,
  entryKind: 'column' | 'field',
  keyLabel: string,
  fn: () => T
): T {
  return withDiagFrame(st, { tag: 'schema-entry', entryKind, keyLabel }, fn);
}

function boundHeadTail(items: readonly string[], max: number, head: number): string[] {
  if (items.length <= max) return [...items];
  return [...items.slice(0, head), '…', ...items.slice(items.length - (max - head - 1))];
}

export function formatDiagContextFrames(frames: readonly DiagContextFrame[]): string {
  const parts: string[] = [];
  let i = 0;
  while (i < frames.length) {
    const f = frames[i];
    if (f.tag === 'label') {
      if (parts[parts.length - 1] !== f.label) parts.push(f.label);
      i++;
      continue;
    }
    const segs: string[] = [];
    let prevKind: 'column' | 'field' | undefined;
    while (i < frames.length) {
      const g = frames[i];
      if (g.tag !== 'schema-entry') break;
      segs.push(g.entryKind === prevKind ? g.keyLabel : `${g.entryKind} ${g.keyLabel}`);
      prevKind = g.entryKind;
      i++;
    }
    parts.push(`in ${boundHeadTail(segs, MAX_DIAG_SCHEMA_PATH_SEGMENTS, 3).join(' → ')}`);
  }
  return boundHeadTail(parts, MAX_DIAG_CONTEXT_PARTS, 2).join('; ');
}

export function currentDiagContextSuffix(st: InferContext): string {
  return st.diagContextStack.length > 0 ? ` ${formatDiagContextFrames(st.diagContextStack)}` : '';
}

export function makeAdtITy(st: InferContext, adtId: number, argTys: readonly ITy[]): ITy {
  const meta = st.adts[adtId];
  return ityData(
    adtId,
    argTys.map((t, i) => ({ variance: meta.variances[i] ?? 'inv', ty: t }))
  );
}

export function makeRefineITy(
  st: InferContext,
  refineId: number,
  argTys: readonly ITy[],
  valArgs: readonly IValIndex[] = []
): ITy {
  const meta = st.refines[refineId];
  const tyMap = new Map<number, ITy>();
  for (let i = 0; i < meta.binders.length; i++) {
    const b = meta.binders[i];
    if (b.kind === 'ty' && i < argTys.length) {
      tyMap.set(b.id, argTys[i]);
    }
  }
  let unfolded =
    tyMap.size > 0
      ? substSkolemsAll({ ty: tyMap, key: new Map(), row: new Map() }, meta.baseTy)
      : meta.baseTy;
  if (valArgs.length > 0) {
    unfolded = substArrowParamsInITy(unfolded, valArgs, 0);
  }
  return ityRefine(
    refineId,
    argTys.map((t, i) => ({ variance: meta.variances[i] ?? 'inv', ty: t })),
    valArgs,
    unfolded
  );
}

export function checkRefineBaseDeeplyImmutable(
  st: InferContext,
  t0: ITy,
  ownTypeParamIds: ReadonlySet<number>,
  loc: Loc,
  visitedAdts = new Set<number>()
): void {
  const d = deref(t0);
  switch (d.tag) {
    case 'num':
    case 'str':
    case 'sing_str':
    case 'bool':
    case 'nothing':
    case 'bot':
      return;
    case 'skolem':
      if (ownTypeParamIds.has(d.id)) return;
      throw new StaticCompileError(
        'bad-type-annotation',
        `Refinement base type cannot depend on outer abstract type parameter '${d.name}'`,
        loc
      );
    case 'top':
      throw new StaticCompileError(
        'bad-type-annotation',
        "Cannot refine 'Any' because mutable values can widen to 'Any'",
        loc
      );
    case 'ref':
      throw new StaticCompileError(
        'bad-type-annotation',
        "Cannot refine mutable 'Ref<...>' type (refine the inner element type 'Ref<Refined>' instead)",
        loc
      );
    case 'raw_array':
      throw new StaticCompileError(
        'bad-type-annotation',
        "Cannot refine mutable 'RawArray<...>' type (refine the inner element type 'RawArray<Refined>' instead)",
        loc
      );
    case 'meth':
      throw new StaticCompileError('bad-type-annotation', 'Cannot refine bare method type', loc);
    case 'imu_obj':
    case 'mu_db':
      throw new StaticCompileError(
        'bad-type-annotation',
        'Cannot refine recursive object type with methods (methods can close over hidden mutable fields)',
        loc
      );
    case 'arrow':
    case 'forall_skolem':
    case 'forall_db':
    case 'forall_key_skolem':
    case 'forall_key_db':
    case 'forall_row_skolem':
    case 'forall_row_db':
      throw new StaticCompileError(
        'bad-type-annotation',
        'Cannot refine function type (closures can capture mutable state)',
        loc
      );
    case 'tuple':
      for (const e of d.elems) checkRefineBaseDeeplyImmutable(st, e, ownTypeParamIds, loc, visitedAdts);
      return;
    case 'record':
      for (const f of d.fields) {
        const df = deref(f.ty);
        if (df.tag === 'meth') {
          throw new StaticCompileError(
            'bad-type-annotation',
            'Cannot refine object type containing methods',
            loc
          );
        }
        checkRefineBaseDeeplyImmutable(st, df, ownTypeParamIds, loc, visitedAdts);
      }
      return;
    case 'open_rec': {
      const s = normalizeISchema(d.schema);
      if (s.tail.tag !== 'closed') {
        throw new StaticCompileError(
          'bad-type-annotation',
          'Cannot refine open record schema with row tail (hidden fields could be mutable)',
          loc
        );
      }
      for (const e of s.entries) {
        const de = deref(e.ty);
        if (de.tag === 'arrow' || de.tag === 'meth' || de.tag.startsWith('forall')) {
          throw new StaticCompileError(
            'bad-type-annotation',
            'Cannot refine record type with function/method fields (could close over hidden mutable state)',
            loc
          );
        }
        checkRefineBaseDeeplyImmutable(st, de, ownTypeParamIds, loc, visitedAdts);
      }
      return;
    }
    case 'table':
    case 'row': {
      const s = normalizeISchema(d.schema);
      for (const e of s.entries) checkRefineBaseDeeplyImmutable(st, e.ty, ownTypeParamIds, loc, visitedAdts);
      if (s.tail.tag === 'slush') checkRefineBaseDeeplyImmutable(st, s.tail.ty, ownTypeParamIds, loc, visitedAdts);
      return;
    }
    case 'data': {
      const meta = st.adts[d.adtId];
      if (!meta) return;
      for (let v = 0; v < meta.variantFieldMutable.length; v++) {
        if (meta.variantFieldMutable[v].some(Boolean)) {
          throw new StaticCompileError(
            'bad-type-annotation',
            `Cannot refine data type '${meta.name}' because it contains mutable 'ref' fields`,
            loc
          );
        }
      }
      for (const a of d.args) checkRefineBaseDeeplyImmutable(st, a.ty, ownTypeParamIds, loc, visitedAdts);
      if (!visitedAdts.has(d.adtId)) {
        const nextVis = new Set(visitedAdts);
        nextVis.add(d.adtId);
        const adtParamSet = new Set([...ownTypeParamIds, ...meta.paramIds]);
        for (const vfs of meta.variantFieldITys) {
          for (const vf of vfs) {
            checkRefineBaseDeeplyImmutable(st, vf.ty, adtParamSet, loc, nextVis);
          }
        }
      }
      return;
    }
    case 'refine':
      for (const a of d.args) checkRefineBaseDeeplyImmutable(st, a.ty, ownTypeParamIds, loc, visitedAdts);
      checkRefineBaseDeeplyImmutable(st, d.unfolded, ownTypeParamIds, loc, visitedAdts);
      return;
    case 'union':
      checkRefineBaseDeeplyImmutable(st, d.left, ownTypeParamIds, loc, visitedAdts);
      checkRefineBaseDeeplyImmutable(st, d.right, ownTypeParamIds, loc, visitedAdts);
      return;
    case 'uvar':
    case 'dbvar':
      return;
  }
}

export function lookupLocal(
  name: string,
  ctx: readonly LocalEntry[]
): {
  idx: number;
  scheme: PolyScheme;
  recSelfSig?: { binders: IPolyBinder[]; bodyTy: ITy };
  ctorOrigin?: { readonly modName: string; readonly exportName: string };
  refKind?: 'var' | 'forward';
  symId?: number;
  bindLevel?: number;
} | undefined {
  for (let i = 0; i < ctx.length; i++) {
    if (!ctx[i].shadowedInFrame && ctx[i].name === name) {
      return {
        idx: i,
        scheme: ctx[i].scheme,
        recSelfSig: ctx[i].recSelfSig,
        ctorOrigin: ctx[i].ctorOrigin,
        refKind: ctx[i].refKind,
        symId: ctx[i].symId,
        bindLevel: ctx[i].bindLevel,
      };
    }
  }
  return undefined;
}

export function isUnshadowedBuiltin(st: InferContext, name: string, ctx: readonly LocalEntry[], scope: ScopeEnv): BuiltinEntry | undefined {
  if (lookupLocal(name, ctx) !== undefined) return undefined;
  const gRef = scope.values.get(name);
  if (gRef !== undefined) {
    if (gRef.kind === 'internal-prim') {
      return lookupBuiltinPrim(gRef.primName);
    }
    if (gRef.kind === 'val' && gRef.builtinName !== undefined) {
      return lookupBuiltin(gRef.builtinName, 'global');
    }
    return undefined;
  }
  if (scope.modules.has(name)) return undefined;
  return lookupBuiltin(name, st.contextName);
}

export function addExactDef(st: InferContext, name: string, ty: Ty, body: Expr, paramIds: readonly number[], bodyITy: ITy, loc: Loc): number {
  const binders: IPolyBinder[] = paramIds.map((id) => ({ kind: 'ty' as const, id }));
  const idx = st.pendingDefs.length;
  st.pendingDefs.push({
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
