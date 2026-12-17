import * as A from '../ast';
import { Loc } from '../srcloc';
import { BuiltinEntry, lookupBuiltin } from './builtins';
import { StaticCompileError, StaticTypeError } from './errors';
import { enforceProgramWellFormed } from './infer-prepass';
import {
  AdtMeta,
  GlobalSlot,
  IColKey,
  IExpr,
  IPolyBinder,
  ITy,
  InferOptions,
  KUVarNode,
  LocalEntry,
  ModuleExports,
  PolyScheme,
  RUVarNode,
  ScopeEnv,
  SessionCachedModule,
  StaticModuleSession,
  TypeBinding,
  UVarNode,
  fastContentHash,
  ityData,
} from './infer-types';
import { Expr, Ty } from './ir';
import { checkStaticModeGate } from './module-loader';
import {
  SerializedDepStep,
  StaticModuleStore,
  createDiskModuleStore,
  ensureModuleSymbolsAndHash,
} from './module-store';
import { getStaticTroveSource, isStaticTroveModule } from './stdlib';

export class InferContext {
  readonly program: A.Program;
  readonly opts: InferOptions | undefined;
  readonly session: StaticModuleSession;
  contextName: string | undefined;
  customContextImport: A.ImportType | undefined;
  isEssentials2020: boolean;
  readonly allUVars: UVarNode[];
  readonly allKUVars: KUVarNode[];
  readonly allRUVars: RUVarNode[];
  nextSkolemId: number;
  readonly apartPairs: { a: IColKey; b: IColKey; loc: Loc }[];
  readonly rowAvoidConstraints: { rowId: number; key: IColKey; loc: Loc }[];
  readonly overloadNodes: Extract<IExpr, { tag: 'ioverload' }>[];
  readonly deferredDotNodes: Extract<IExpr, { tag: 'ideferred_dot' }>[];
  readonly deferredExtendNodes: Extract<IExpr, { tag: 'ideferred_extend' }>[];
  readonly deferredPolyDotNodes: Extract<IExpr, { tag: 'ideferred_poly_dot' }>[];
  readonly pendingBlankAdtUVars: UVarNode[];
  readonly pendingBlankAdtFinalizers: (() => void)[];
  readonly adts: AdtMeta[];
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
  readonly diagContextStack: string[];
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
    this.contextName = this.opts?.replTurn?.priorScope?.contextName;
    this.customContextImport = undefined;
    this.isEssentials2020 = false;
    if (this.program._use !== undefined) {
      const u = this.program._use;
      const kind = u.n.toname();
      if ((kind === 'context' || kind === 'language') && A.isSConstImport(u.mod)) {
        const modName = u.mod.mod;
        if (kind === 'language' && modName === 'static-pyret') {
          this.contextName = 'static-pyret';
        } else if (
          kind === 'context' &&
          (modName === 'static-pyret' ||
            modName === 'essentials2020' ||
            modName === 'essentials2021' ||
            modName === 'starter2024' ||
            modName === 'global' ||
            modName === 'empty-context')
        ) {
          this.isEssentials2020 = modName === 'essentials2020';
          this.contextName = modName === 'essentials2020' || modName === 'essentials2021' ? 'starter2024' : modName;
        } else if (kind === 'context' && modName === 'empty-context') {
          this.contextName = 'empty-context';
        } else if (kind === 'context' && isStaticTroveModule(modName)) {
          this.contextName = modName;
          this.customContextImport = u.mod;
        } else {
          throw new StaticTypeError(`Unsupported use ${kind} '${modName}' in Static Pyret`, u.l);
        }
      } else if (kind === 'context' && A.isSSpecialImport(u.mod)) {
        this.contextName = 'starter2024';
        this.customContextImport = u.mod;
      } else {
        throw new StaticTypeError('Unsupported use header in Static Pyret', u.l);
      }
    }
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
    this.overloadNodes = [];
    this.deferredDotNodes = [];
    this.deferredExtendNodes = [];
    this.deferredPolyDotNodes = [];
    this.pendingBlankAdtUVars = [];
    this.pendingBlankAdtFinalizers = [];
    this.adts = [];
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

export function freshRUVar(st: InferContext, level: number, avoid: readonly IColKey[] = []): RUVarNode {
  const rv: RUVarNode = { tag: 'ruvar', id: st.allRUVars.length, level, avoid: [...avoid] };
  st.allRUVars.push(rv);
  return rv;
}

export function withDiagContext<T>(st: InferContext, label: string, fn: () => T): T {
  st.diagContextStack.push(label);
  try {
    return fn();
  } finally {
    st.diagContextStack.pop();
  }
}

export function currentDiagContextSuffix(st: InferContext): string {
  return st.diagContextStack.length > 0 ? ` ${st.diagContextStack[st.diagContextStack.length - 1]}` : '';
}

export function makeAdtITy(st: InferContext, adtId: number, argTys: readonly ITy[]): ITy {
  const meta = st.adts[adtId];
  return ityData(
    adtId,
    argTys.map((t, i) => ({ variance: meta.variances[i] ?? 'inv', ty: t }))
  );
}

export function lookupLocal(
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

export function isUnshadowedBuiltin(st: InferContext, name: string, ctx: readonly LocalEntry[], scope: ScopeEnv): BuiltinEntry | undefined {
  if (lookupLocal(name, ctx) !== undefined) return undefined;
  const gRef = scope.values.get(name);
  if (gRef !== undefined) {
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
