import {
  CodegenOptions,
  compileModuleUnitWithMeta,
  compileProgramFactory,
  instantiateLinkedFactories,
  JsModuleLinkInput,
  JsUnitLinkMeta,
} from './codegen';
import {
  elaborateSourceWithMeta,
  GlobalValRef,
  ModuleExports,
  RecordedAsCast,
  ReplScopeState,
  SessionCachedModule,
  StaticModuleSession,
  VcSolverFn,
} from './infer';
import { AdtDecl, isDynErrTag } from './ir';
import {
  chaseModuleDependenciesAsync,
  PyretModuleLoader,
  UnsafeJsModuleLoader,
} from './module-loader';
import {
  createDiskModuleStore,
  saveModuleJsToStore,
  StaticModuleStore,
  tryLoadModuleJsFromStore,
} from './module-store';
import {
  CheckSummary,
  CompileStaticOptions,
  createRuntime,
  extractCheckResultsFromRuntime,
  extractTopOutputsFromRuntime,
  RuntimeOptions,
  verifyDagWithSessionAndLean,
} from './runner';
import { formatSurfaceTy } from './types';
import { serializeVerifiedVcsKey } from './lean-vc';
import {
  TemplateRecoveryDiagnostic,
  TemplateRecoveryResult,
  TemplateSubstitutionSite,
  elaborateSourceWithTemplateRecovery,
} from './template-recovery';
import {
  CallTraceResult,
  compileVmModuleUnit,
  createVmCallTracer,
  VmCallTraceOptions,
} from './vm';

export type StaticReparteeChunkKind = 'definitions' | 'interaction' | 'section';

export interface StaticReparteeTemplateRecoveryInfo {
  readonly diagnostics: readonly TemplateRecoveryDiagnostic[];
  readonly substitutions: readonly TemplateSubstitutionSite[];
}

export interface StaticReparteeChunk {
  readonly id: string;
  readonly kind: StaticReparteeChunkKind;
  readonly source: string;
  readonly uri?: string;
}

export interface StaticReparteeDefinedBinding {
  readonly name: string;
  readonly value: any;
}

export interface StaticReparteeDefinedFunction {
  readonly name: string;
  readonly typeText: string;
  readonly multilineTypeText: string;
  readonly value?: any;
}

export interface StaticReparteeDefinedType {
  readonly name: string;
  readonly defText: string;
}

export type StaticReparteeEntry =
  | { readonly tag: 'prefix-skipped'; readonly id: string }
  | { readonly tag: 'not-reached'; readonly id: string }
  | {
      readonly tag: 'type-query';
      readonly id: string;
      readonly uri: string;
      readonly queryKind: 'value' | 'type' | 'usage';
      readonly formatted: string;
      readonly multilineFormatted: string;
    }
  | {
      readonly tag: 'compile-error';
      readonly id: string;
      readonly uri: string;
      readonly error: any;
      readonly message: string;
      readonly eagerTemplateHit?: boolean;
      readonly templateRecovery?: StaticReparteeTemplateRecoveryInfo;
    }
  | {
      readonly tag: 'run-error';
      readonly id: string;
      readonly uri: string;
      readonly error: any;
      readonly message: string;
      readonly stdout: string;
      readonly isUserBreak: boolean;
      readonly callTrace?: CallTraceResult;
      readonly recordedAsCasts?: readonly RecordedAsCast[];
    }
  | {
      readonly tag: 'run-success';
      readonly id: string;
      readonly kind: StaticReparteeChunkKind;
      readonly uri: string;
      readonly runtime: any;
      readonly rawValue: any;
      readonly hasAnswer: boolean;
      readonly topOutputs: readonly any[];
      readonly definedValues: readonly StaticReparteeDefinedBinding[];
      readonly definedFunctions?: readonly StaticReparteeDefinedFunction[];
      readonly definedTypes?: readonly StaticReparteeDefinedType[];
      readonly allBindings?: ReadonlyMap<string, any>;
      readonly checkSummary?: CheckSummary;
      readonly hasCheckLog: boolean;
      readonly stdout: string;
      readonly templateRecovery?: StaticReparteeTemplateRecoveryInfo;
      readonly callTrace?: CallTraceResult;
      readonly recordedAsCasts?: readonly RecordedAsCast[];
    };

export interface StaticReparteeStep {
  readonly index: number;
  readonly entry: StaticReparteeEntry;
}

export interface StaticReparteeChunkCallbacks {
  readonly onStdout?: (chunk: StaticReparteeChunk, index: number, text: string) => void;
  readonly onTopOutput?: (chunk: StaticReparteeChunk, index: number, rt: any, val: any) => void | Promise<void>;
  readonly onDisplay?: (chunk: StaticReparteeChunk, index: number, rt: any, val: any) => void | Promise<void>;
  readonly onSpy?: (
    chunk: StaticReparteeChunk,
    index: number,
    rt: any,
    msg: string,
    items: any[]
  ) => void | Promise<void>;
}

export interface StaticReparteeRunOptions extends CompileStaticOptions, RuntimeOptions, StaticReparteeChunkCallbacks {
  readonly checkDefinitions?: boolean;
  readonly checkInteractions?: boolean;
  readonly recoverWithTemplates?: boolean;
  readonly backend?: 'js' | 'vm';
  readonly trace?: boolean | VmCallTraceOptions;
  readonly moduleLoader?: PyretModuleLoader;
  readonly unsafeJsModuleLoader?: UnsafeJsModuleLoader;
  readonly createCustomRuntime?: (delegatedHooks: {
    readonly stdout: (s: string) => void;
    readonly onTopOutput: (v: any) => any;
    readonly onDisplay: (v: any) => any;
    readonly onSpy: (msg: string, items: any[]) => any;
  }) => any;
  readonly beforeChunkCompile?: (chunk: StaticReparteeChunk, index: number) => void | Promise<void>;
}

interface ChunkEndSnapshot {
  readonly replScope: ReplScopeState | undefined;
  readonly replModules: Map<string, ModuleExports>;
  readonly sessionModules: SessionCachedModule[];
  readonly accAdts: AdtDecl[];
  readonly accFlatGvars: Map<number, number>;
  readonly placedInstances: { readonly inst: any; readonly meta: JsUnitLinkMeta }[];
}

function cloneSnapshot(snap: ChunkEndSnapshot): ChunkEndSnapshot {
  return {
    replScope: snap.replScope,
    replModules: new Map(snap.replModules),
    sessionModules: snap.sessionModules.slice(),
    accAdts: snap.accAdts.slice(),
    accFlatGvars: new Map(snap.accFlatGvars),
    placedInstances: snap.placedInstances.slice(),
  };
}

export function parseStaticReparteeTypeQuery(src: string): { readonly exprSrc: string } | null {
  const trimmed = src.trim();
  if (trimmed === '::' || trimmed === ':type') {
    return { exprSrc: '' };
  }
  if (trimmed.startsWith('::')) {
    return { exprSrc: trimmed.slice(2).trim() };
  }
  if (/^:type\s+/.test(trimmed)) {
    return { exprSrc: trimmed.replace(/^:type\s+/, '').trim() };
  }
  return null;
}

function isAbortOrBreakError(err: any): boolean {
  return Boolean(
    err &&
      (err.name === 'AbortError' ||
        err.isUserBreak === true ||
        err.tag === 'user-break' ||
        String(err.message || '') === 'Program stopped by user')
  );
}

export interface StaticReparteeRunner {
  rerunStream(
    roster: readonly StaticReparteeChunk[],
    startIndex: number,
    runOpts?: StaticReparteeRunOptions
  ): AsyncGenerator<StaticReparteeStep, void, void>;
  rerunInteractions(
    roster: readonly StaticReparteeChunk[],
    startIndex: number,
    runOpts?: StaticReparteeRunOptions
  ): Promise<StaticReparteeEntry[]>;
  hasEndState(chunkId: string): boolean;
  isRunning(): boolean;
  getRuntime(): any;
  getSession(): StaticModuleSession;
  stop(): void;
  resetAll(): void;
}

export function createStaticReparteeRunner(baseOpts?: StaticReparteeRunOptions): StaticReparteeRunner {
  const session = new StaticModuleSession();
  const endStates = new Map<string, ChunkEndSnapshot>();
  let rt: any = undefined;
  let running = false;
  let lastBackend: 'js' | 'vm' = 'js';
  let lastVerifiedVcsKey = '';
  let lastVcSolver: VcSolverFn | undefined = undefined;

  let activeStdout: (s: string) => void = () => {};
  let activeTopOutput: ((v: any) => any) | undefined = undefined;
  let activeDisplay: ((v: any) => any) | undefined = undefined;
  let activeSpy: ((msg: string, items: any[]) => any) | undefined = undefined;

  function ensureRuntime(effOpts: StaticReparteeRunOptions): any {
    if (rt !== undefined) return rt;
    const delegated = {
      stdout: (s: string) => activeStdout(s),
      onTopOutput: (v: any) => (activeTopOutput ? activeTopOutput(v) : undefined),
      onDisplay: (v: any) => (activeDisplay ? activeDisplay(v) : undefined),
      onSpy: (msg: string, items: any[]) => (activeSpy ? activeSpy(msg, items) : undefined),
    };
    if (effOpts.createCustomRuntime) {
      rt = effOpts.createCustomRuntime(delegated);
    } else {
      rt = createRuntime({
        ...effOpts,
        stdout: delegated.stdout,
      });
    }
    return rt;
  }

  function restoreSessionPrefix(targetMods: readonly SessionCachedModule[]): void {
    let common = 0;
    const minLen = Math.min(session.modules.length, targetMods.length);
    while (common < minLen && session.modules[common] === targetMods[common]) {
      common++;
    }
    if (common < session.modules.length) {
      session.truncate(common);
    }
    for (let i = common; i < targetMods.length; i++) {
      session.push(targetMods[i]);
    }
  }

  async function* rerunStream(
    roster: readonly StaticReparteeChunk[],
    requestedStartIndex: number,
    turnOpts?: StaticReparteeRunOptions
  ): AsyncGenerator<StaticReparteeStep, void, void> {
    if (running) {
      throw new Error('StaticReparteeRunner: concurrent rerunStream call');
    }
    if (roster.length === 0 || roster[0].kind !== 'definitions') {
      throw new Error("StaticReparteeRunner: roster[0] must have kind 'definitions'");
    }

    const effOpts: StaticReparteeRunOptions = { ...baseOpts, ...turnOpts };
    const useVmBackend = effOpts.backend === 'vm' || Boolean(effOpts.trace);
    const activeBackend: 'js' | 'vm' = useVmBackend ? 'vm' : 'js';
    const noGas = Boolean(effOpts.noGas) && !useVmBackend;
    const cgOpts: CodegenOptions | undefined = noGas ? { noGas: true } : undefined;
    const cacheDir = effOpts.compiledDir ?? effOpts.compiledCache;
    const activeStore: StaticModuleStore | undefined =
      effOpts.moduleStore ?? createDiskModuleStore(cacheDir, effOpts.compiledReadOnlyDirs);

    const liveIds = new Set<string>(roster.map((c) => c.id));
    for (const k of Array.from(endStates.keys())) {
      if (!liveIds.has(k)) {
        endStates.delete(k);
      }
    }

    let startIndex = Math.max(0, Math.min(requestedStartIndex, roster.length));
    const activeVerifiedVcsKey = serializeVerifiedVcsKey(effOpts.verifiedVcs);
    if (
      lastBackend !== activeBackend ||
      lastVerifiedVcsKey !== activeVerifiedVcsKey ||
      lastVcSolver !== effOpts.vcSolver
    ) {
      startIndex = 0;
      lastBackend = activeBackend;
      lastVerifiedVcsKey = activeVerifiedVcsKey;
      lastVcSolver = effOpts.vcSolver;
    }
    while (startIndex > 0 && !endStates.has(roster[startIndex - 1].id)) {
      startIndex--;
    }
    if (startIndex > 0 && rt === undefined) {
      startIndex = 0;
    }

    for (let i = startIndex; i < roster.length; i++) {
      endStates.delete(roster[i].id);
    }

    running = true;
    try {
      for (let i = 0; i < startIndex; i++) {
        yield { index: i, entry: { tag: 'prefix-skipped', id: roster[i].id } };
      }

      if (startIndex >= roster.length) {
        return;
      }

      let replScope: ReplScopeState | undefined;
      let replModules: Map<string, ModuleExports>;
      let accAdts: AdtDecl[];
      let accFlatGvars: Map<number, number>;
      let placedInstances: { readonly inst: any; readonly meta: JsUnitLinkMeta }[];
      let executedModCount: number;

      if (startIndex === 0) {
        const firstReplIdx = session.modules.findIndex((m) => m.key.startsWith('repl:'));
        if (firstReplIdx >= 0) {
          session.truncate(firstReplIdx);
        }
        rt = undefined;
        replScope = undefined;
        replModules = new Map();
        accAdts = [];
        accFlatGvars = new Map();
        placedInstances = [];
        executedModCount = 0;
      } else {
        const predSnap = endStates.get(roster[startIndex - 1].id)!;
        restoreSessionPrefix(predSnap.sessionModules);
        replScope = predSnap.replScope;
        replModules = new Map(predSnap.replModules);
        accAdts = predSnap.accAdts.slice();
        accFlatGvars = new Map(predSnap.accFlatGvars);
        placedInstances = predSnap.placedInstances.slice();
        executedModCount = session.modules.length;
      }

      let stagedModules = effOpts.modules;
      let stagedModuleAliases = effOpts.moduleAliases;
      let stagedResources = effOpts.resources ?? effOpts.csvResources;
      let stagedJsModules = effOpts.jsModules;
      let stagedJsSources = effOpts.jsSources;
      let stagedAstCache = effOpts.parsedAstCache;

      if (effOpts.moduleLoader || effOpts.unsafeJsModuleLoader || effOpts.hermeticModules) {
        try {
          const roots = roster.slice(startIndex).map((c, off) => ({
            uri: c.uri ?? (startIndex + off === 0 ? 'definitions' : `interactions://${c.id}`),
            source: c.source,
            baseDir: effOpts.baseDir,
          }));
          const chased = await chaseModuleDependenciesAsync(roots, {
            baseDir: effOpts.baseDir,
            projectDir: effOpts.projectDir,
            urlFileMode: effOpts.urlFileMode,
            modules: stagedModules,
            moduleAliases: stagedModuleAliases,
            resources: stagedResources,
            jsModules: stagedJsModules,
            jsSources: stagedJsSources,
            moduleLoader: effOpts.moduleLoader,
            unsafeJsModuleLoader: effOpts.unsafeJsModuleLoader,
            parsedAstCache: stagedAstCache,
          });
          stagedModules = chased.modules;
          stagedModuleAliases = chased.moduleAliases;
          stagedResources = chased.resources;
          stagedJsModules = chased.jsModules;
          stagedJsSources = chased.jsSources;
          stagedAstCache = chased.parsedAstCache;
        } catch (chaseErr: any) {
          const failIdx = startIndex;
          const failChunk = roster[failIdx];
          const failUri = failChunk.uri ?? (failIdx === 0 ? 'definitions' : `interactions://${failChunk.id}`);
          yield {
            index: failIdx,
            entry: {
              tag: 'compile-error',
              id: failChunk.id,
              uri: failUri,
              error: chaseErr,
              message: chaseErr && chaseErr.message ? String(chaseErr.message) : String(chaseErr),
            },
          };
          for (let restIdx = failIdx + 1; restIdx < roster.length; restIdx++) {
            yield { index: restIdx, entry: { tag: 'not-reached', id: roster[restIdx].id } };
          }
          return;
        }
      }

      let halted = false;
      for (let i = startIndex; i < roster.length; i++) {
        const chunk = roster[i];
        if (halted) {
          yield { index: i, entry: { tag: 'not-reached', id: chunk.id } };
          continue;
        }

        if (effOpts.beforeChunkCompile) {
          await effOpts.beforeChunkCompile(chunk, i);
        }

        const isDefs = chunk.kind === 'definitions';
        const chunkUri = chunk.uri ?? (isDefs ? 'definitions' : chunk.id);
        const prevSessionLen = session.modules.length;

        if (!isDefs) {
          const tq = parseStaticReparteeTypeQuery(chunk.source);
          if (tq !== null) {
            if (!tq.exprSrc) {
              const curSnap: ChunkEndSnapshot = {
                replScope,
                replModules: new Map(replModules),
                sessionModules: session.modules.slice(),
                accAdts: accAdts.slice(),
                accFlatGvars: new Map(accFlatGvars),
                placedInstances: placedInstances.slice(),
              };
              endStates.set(chunk.id, curSnap);
              const usage =
                'Usage: :: <expr> (or :type <expr>) — prints the static type of <expr> without evaluating it.';
              yield {
                index: i,
                entry: {
                  tag: 'type-query',
                  id: chunk.id,
                  uri: chunkUri,
                  queryKind: 'usage',
                  formatted: usage,
                  multilineFormatted: usage,
                },
              };
              continue;
            }
            try {
              const qMeta = elaborateSourceWithMeta(tq.exprSrc, {
                ...effOpts,
                uri: chunkUri,
                compiledDir: cacheDir ?? effOpts.compiledDir,
                moduleStore: activeStore,
                checkMode: false,
                allowShadow: true,
                emitTopLevelOutputs: false,
                requireContextHeader: false,
                queryTailType: true,
                session,
                replTurn: {
                  turnKey: chunk.id,
                  priorScope: replScope,
                  replModules,
                },
              });
              verifyDagWithSessionAndLean(session, qMeta.unelidedDag ?? qMeta.dag, effOpts.skipLeanCheck);
              session.truncate(prevSessionLen);
              const qAdts = qMeta.allAdts ?? [];
              let queryKind: 'value' | 'type' = 'value';
              let formatted: string;
              let multilineFormatted: string;
              if (qMeta.queriedTypeDef !== undefined) {
                queryKind = 'type';
                formatted = qMeta.queriedTypeDef.replace(/\s*\n\s*/g, ' ');
                multilineFormatted = qMeta.queriedTypeDef;
              } else {
                const ty = qMeta.queriedTy ?? qMeta.dag.leaf.mainTy!;
                formatted = formatSurfaceTy(ty, qAdts, {
                  multiline: false,
                  botAsWildcard: true,
                  unionAliases: qMeta.unionAliases,
                  refines: qMeta.allRefines,
                });
                multilineFormatted = formatSurfaceTy(ty, qAdts, {
                  multiline: true,
                  maxWidth: 76,
                  botAsWildcard: true,
                  unionAliases: qMeta.unionAliases,
                  refines: qMeta.allRefines,
                });
              }
              endStates.set(chunk.id, {
                replScope,
                replModules: new Map(replModules),
                sessionModules: session.modules.slice(),
                accAdts: accAdts.slice(),
                accFlatGvars: new Map(accFlatGvars),
                placedInstances: placedInstances.slice(),
              });
              yield {
                index: i,
                entry: {
                  tag: 'type-query',
                  id: chunk.id,
                  uri: chunkUri,
                  queryKind,
                  formatted,
                  multilineFormatted,
                },
              };
            } catch (err: any) {
              session.truncate(prevSessionLen);
              halted = true;
              yield {
                index: i,
                entry: {
                  tag: 'compile-error',
                  id: chunk.id,
                  uri: chunkUri,
                  error: err,
                  message: err && err.message ? String(err.message) : String(err),
                },
              };
            }
            continue;
          }
        }

        if (chunk.source.trim() === '') {
          const curRt = ensureRuntime(effOpts);
          const emptySnap: ChunkEndSnapshot = isDefs
            ? {
                replScope: undefined,
                replModules: new Map(),
                sessionModules: session.modules.slice(),
                accAdts: [],
                accFlatGvars: new Map(),
                placedInstances: [],
              }
            : {
                replScope,
                replModules: new Map(replModules),
                sessionModules: session.modules.slice(),
                accAdts: accAdts.slice(),
                accFlatGvars: new Map(accFlatGvars),
                placedInstances: placedInstances.slice(),
              };
          if (isDefs) {
            executedModCount = 0;
          }
          endStates.set(chunk.id, emptySnap);
          yield {
            index: i,
            entry: {
              tag: 'run-success',
              id: chunk.id,
              kind: chunk.kind,
              uri: chunkUri,
              runtime: curRt,
              rawValue: curRt.NOTHING,
              hasAnswer: false,
              topOutputs: [],
              definedValues: [],
              checkSummary: undefined,
              hasCheckLog: false,
              stdout: '',
            },
          };
          continue;
        }

        const isSection = chunk.kind === 'section';
        const chunkCheckMode = isDefs
          ? effOpts.checkDefinitions !== false && effOpts.checkMode !== false
          : effOpts.checkInteractions !== false;

        const inferTurnOpts = {
          ...effOpts,
          modules: stagedModules,
          moduleAliases: stagedModuleAliases,
          resources: stagedResources,
          jsModules: stagedJsModules,
          jsSources: stagedJsSources,
          parsedAstCache: stagedAstCache,
          uri: chunkUri,
          rawSource: chunk.source,
          compiledDir: cacheDir ?? effOpts.compiledDir,
          moduleStore: activeStore,
          checkMode: chunkCheckMode,
          allowShadow: isDefs || isSection ? Boolean(effOpts.allowShadow) : true,
          disallowPrelude: isSection ? true : Boolean(effOpts.disallowPrelude),
          emitTopLevelOutputs: isDefs ? effOpts.emitTopLevelOutputs !== false : false,
          requireContextHeader: false,
          session,
          verifiedVcs: effOpts.verifiedVcs,
          vcSolver: effOpts.vcSolver,
          replTurn: {
            turnKey: chunk.id,
            priorScope: replScope,
            replModules,
          },
        };

        let meta;
        let activeRecovery: TemplateRecoveryResult | undefined;
        try {
          if (effOpts.recoverWithTemplates) {
            const recRes = elaborateSourceWithTemplateRecovery(chunk.source, inferTurnOpts);
            meta = recRes.meta;
            activeRecovery = recRes.recovery;
          } else {
            meta = elaborateSourceWithMeta(chunk.source, inferTurnOpts);
          }
          verifyDagWithSessionAndLean(session, meta.unelidedDag ?? meta.dag, effOpts.skipLeanCheck);
        } catch (err: any) {
          session.truncate(prevSessionLen);
          halted = true;
          yield {
            index: i,
            entry: {
              tag: 'compile-error',
              id: chunk.id,
              uri: chunkUri,
              error: err,
              message: err && err.message ? String(err.message) : String(err),
            },
          };
          continue;
        }

        const savedAccAdtsLen = accAdts.length;
        const savedFlatGvars = new Map(accFlatGvars);
        const savedPlaced = placedInstances.slice();
        const savedExecutedModCount = executedModCount;

        const newDepFactories: ((r: any, link?: JsModuleLinkInput) => any)[] = [];
        for (let mIdx = executedModCount; mIdx < session.modules.length; mIdx++) {
          const cm = session.modules[mIdx];
          const isUserDep = cm.key.startsWith('user:') || cm.key.startsWith('repl:');
          if (useVmBackend && isUserDep) {
            const vmDep = compileVmModuleUnit(cm.unit, accAdts);
            newDepFactories.push(vmDep.factory);
            for (const a of cm.unit.adts) accAdts.push(a);
            continue;
          }
          if (
            cm.jsCode === undefined ||
            cm.jsFactory === undefined ||
            cm.jsLinkMeta === undefined ||
            cm.flatEntries === undefined ||
            Boolean(cm.jsNoGas) !== noGas
          ) {
            const loadedJs =
              activeStore !== undefined &&
              tryLoadModuleJsFromStore(
                activeStore,
                session,
                cm,
                noGas,
                accFlatGvars,
                compileProgramFactory,
                effOpts.storeStats
              );
            if (!loadedJs) {
              const prevFlatSize = accFlatGvars.size;
              const res = compileModuleUnitWithMeta(cm.unit, accAdts, accFlatGvars, cgOpts);
              cm.jsCode = res.code;
              cm.jsLinkMeta = res.meta;
              cm.jsFactory = compileProgramFactory(cm.jsCode, cm.unit.name, res.meta);
              cm.jsNoGas = noGas;
              if (accFlatGvars.size > prevFlatSize) {
                const added: [number, number][] = [];
                for (const [fk, fv] of accFlatGvars) {
                  if (fk >= cm.unit.baseDefs) added.push([fk, fv]);
                }
                cm.flatEntries = added;
              } else {
                cm.flatEntries = [];
              }
              if (activeStore !== undefined) {
                saveModuleJsToStore(activeStore, session, cm, noGas, accFlatGvars, effOpts.storeStats);
              }
            }
          } else {
            for (const [fk, fv] of cm.flatEntries) {
              accFlatGvars.set(fk, fv);
            }
          }
          newDepFactories.push(cm.jsFactory!);
          for (const a of cm.unit.adts) accAdts.push(a);
        }

        const leafFlatBefore = new Map(accFlatGvars);
        let leafCode: string | undefined;
        let leafMeta: JsUnitLinkMeta;
        let leafFactory: (r: any, link?: JsModuleLinkInput) => any;
        const addedLeafFlats: [number, number][] = [];
        if (useVmBackend) {
          const vmLeaf = compileVmModuleUnit(meta.dag.leaf, accAdts);
          leafCode = undefined;
          leafMeta = vmLeaf.meta;
          leafFactory = vmLeaf.factory;
        } else {
          const leafRes = compileModuleUnitWithMeta(meta.dag.leaf, accAdts, accFlatGvars, cgOpts);
          leafCode = leafRes.code;
          leafMeta = leafRes.meta;
          leafFactory = compileProgramFactory(leafRes.code, meta.dag.leaf.name, leafRes.meta);
          for (const [fk, fv] of accFlatGvars) {
            if (!leafFlatBefore.has(fk) && fk >= meta.dag.leaf.baseDefs) {
              addedLeafFlats.push([fk, fv]);
            }
          }
        }

        const curRt = ensureRuntime({ ...effOpts, jsModules: stagedJsModules });
        let capturedStdout = '';
        const pendingHookPromises: Promise<any>[] = [];
        activeStdout = (s: string) => {
          capturedStdout += s;
          if (effOpts.stdout) effOpts.stdout(s);
          if (effOpts.onStdout) effOpts.onStdout(chunk, i, s);
        };
        activeTopOutput = effOpts.onTopOutput
          ? (val: any) => {
              const p = effOpts.onTopOutput!(chunk, i, curRt, val);
              if (p && typeof (p as any).then === 'function') pendingHookPromises.push(p as Promise<any>);
              return p;
            }
          : undefined;
        activeDisplay = effOpts.onDisplay
          ? (val: any) => {
              const p = effOpts.onDisplay!(chunk, i, curRt, val);
              if (p && typeof (p as any).then === 'function') pendingHookPromises.push(p as Promise<any>);
              return p;
            }
          : undefined;
        activeSpy = effOpts.onSpy
          ? (msg: string, items: any[]) => {
              const p = effOpts.onSpy!(chunk, i, curRt, msg, items);
              if (p && typeof (p as any).then === 'function') pendingHookPromises.push(p as Promise<any>);
              return p;
            }
          : undefined;

        const startCheckIdx = typeof curRt.getCheckLog === 'function' ? curRt.getCheckLog().length : 0;
        const startTopOutIdx = typeof curRt.getTopOutputs === 'function' ? curRt.getTopOutputs().length : 0;
        const turnFactories = [...newDepFactories, leafFactory];
        const workingPlaced = placedInstances.slice();

        const turnTracer = effOpts.trace
          ? createVmCallTracer(typeof effOpts.trace === 'object' ? effOpts.trace : undefined)
          : undefined;
        if (turnTracer) {
          curRt.$vmTracer = turnTracer;
        } else {
          curRt.$vmTracer = undefined;
        }

        let rawValue: any;
        let leafInst: any;
        try {
          const entries = instantiateLinkedFactories(turnFactories, curRt, undefined, workingPlaced);
          leafInst = entries[entries.length - 1];
          rawValue = await curRt.runAsync(entries);
          if (pendingHookPromises.length > 0) {
            await Promise.allSettled(pendingHookPromises);
          }
        } catch (err: any) {
          const errCallTrace = turnTracer ? turnTracer.getResult() : undefined;
          curRt.$vmTracer = undefined;
          if (pendingHookPromises.length > 0) {
            await Promise.allSettled(pendingHookPromises);
          }
          session.truncate(prevSessionLen);
          accAdts.length = savedAccAdtsLen;
          accFlatGvars = savedFlatGvars;
          placedInstances = savedPlaced;
          executedModCount = savedExecutedModCount;
          halted = true;
          const isBreak = isAbortOrBreakError(err);
          const rawErrMsg = err && err.message ? String(err.message) : String(err);
          const errDynTag =
            !isBreak && err && err.name === 'StaticPyretError' && isDynErrTag(err.tag) && err.tag !== 'user-raise'
              ? err.tag
              : undefined;
          const msg = isBreak
            ? 'Program stopped by user'
            : errDynTag && !rawErrMsg.startsWith(`[${errDynTag}]`)
            ? (rawErrMsg ? `[${errDynTag}] ${rawErrMsg}` : `[${errDynTag}]`)
            : rawErrMsg;
          if (
            activeRecovery !== undefined &&
            !isBreak &&
            /template-not-finished|unfinished template/i.test(msg)
          ) {
            const primDiag = activeRecovery.diagnostics[0];
            yield {
              index: i,
              entry: {
                tag: 'compile-error',
                id: chunk.id,
                uri: chunkUri,
                error: primDiag.error,
                message: primDiag.message,
                eagerTemplateHit: true,
                templateRecovery: {
                  diagnostics: activeRecovery.diagnostics,
                  substitutions: activeRecovery.substitutions,
                },
              },
            };
            continue;
          }
          yield {
            index: i,
            entry: {
              tag: 'run-error',
              id: chunk.id,
              uri: chunkUri,
              error: err,
              message: msg,
              stdout: capturedStdout,
              isUserBreak: isBreak,
              ...(errCallTrace !== undefined ? { callTrace: errCallTrace } : {}),
              ...(meta.recordedAsCasts !== undefined ? { recordedAsCasts: meta.recordedAsCasts } : {}),
            },
          };
          continue;
        } finally {
          curRt.$vmTracer = undefined;
          activeStdout = () => {};
          activeTopOutput = undefined;
          activeDisplay = undefined;
          activeSpy = undefined;
        }

        const chunkCallTrace = turnTracer ? turnTracer.getResult() : undefined;

        if (meta.replCacheEntry) {
          meta.replCacheEntry.jsCode = leafCode;
          meta.replCacheEntry.jsLinkMeta = leafMeta;
          meta.replCacheEntry.jsFactory = leafFactory;
          meta.replCacheEntry.flatEntries = addedLeafFlats;
          meta.replCacheEntry.jsNoGas = noGas;
          for (const a of meta.replCacheEntry.unit.adts) accAdts.push(a);
          session.push(meta.replCacheEntry);
        }
        placedInstances = workingPlaced;
        executedModCount = session.modules.length;
        if (meta.replNextScope) {
          replScope = meta.replNextScope;
        }
        if (meta.replTurnExports) {
          replModules.set(chunk.id, meta.replTurnExports);
          replModules.set(chunkUri, meta.replTurnExports);
        }

        const definedFunctions: StaticReparteeDefinedFunction[] = meta.replDefinedFunctions
          ? [...meta.replDefinedFunctions]
          : [];
        const definedTypes: StaticReparteeDefinedType[] = meta.replDefinedTypes
          ? [...meta.replDefinedTypes]
          : [];
        const definedFunIndexByName = new Map<string, number>();
        for (let fi = 0; fi < definedFunctions.length; fi++) {
          definedFunIndexByName.set(definedFunctions[fi].name, fi);
        }
        const definedValues: StaticReparteeDefinedBinding[] = [];
        const allBindings = new Map<string, any>();
        if (meta.replTurnExports && leafInst && Array.isArray(leafInst.$defs)) {
          const adtHelperDefs = new Set<number>();
          if (meta.replCacheEntry) {
            for (const am of meta.replCacheEntry.adtMetas) {
              if (am.isAdtDefIdx >= 0) adtHelperDefs.add(am.isAdtDefIdx);
              for (const c of am.variantCtorDefIdxs) adtHelperDefs.add(c);
              for (const p of am.variantPredDefIdxs) adtHelperDefs.add(p);
              for (const m of am.methods.values()) adtHelperDefs.add(m.defIdx);
            }
            if (meta.replCacheEntry.refineMetas) {
              for (const rm of meta.replCacheEntry.refineMetas) {
                if (rm.predDefIdx >= 0) adtHelperDefs.add(rm.predDefIdx);
              }
            }
          }
          const lookupPlacedSlot = (defIdx: number): { found: boolean; val: any } => {
            const localSlot = defIdx - leafMeta.baseDefs;
            if (localSlot >= 0 && localSlot < leafInst.$defs.length) {
              return { found: true, val: leafInst.$defs[localSlot] };
            }
            for (let pi = workingPlaced.length - 1; pi >= 0; pi--) {
              const p = workingPlaced[pi];
              if (!p.inst || !Array.isArray(p.inst.$defs)) continue;
              const pSlot = defIdx - p.meta.baseDefs;
              if (pSlot >= 0 && pSlot < p.inst.$defs.length) {
                return { found: true, val: p.inst.$defs[pSlot] };
              }
            }
            return { found: false, val: undefined };
          };
          const turnExports = meta.replTurnExports as ModuleExports;
          for (const [bName, vRef] of turnExports.values as ReadonlyMap<string, GlobalValRef>) {
            if (vRef.kind === 'internal-prim') continue;
            if (bName.startsWith('$') || bName.startsWith('__')) continue;
            const slotRes = lookupPlacedSlot(vRef.defIdx);
            if (!slotRes.found) continue;
            const rawSlot = slotRes.val;
            const unwrapped =
              vRef.kind === 'topref' && rawSlot && rawSlot.$ref === true ? rawSlot.val : rawSlot;
            allBindings.set(bName, unwrapped);
            if (adtHelperDefs.has(vRef.defIdx)) continue;
            const existingFunIdx = definedFunIndexByName.get(bName);
            if (existingFunIdx !== undefined) {
              definedFunctions[existingFunIdx] = {
                ...definedFunctions[existingFunIdx],
                value: unwrapped,
              };
              continue;
            }
            if (typeof unwrapped === 'function') {
              const fmt = meta.replDefinedBindingTypes?.get(bName) ?? {
                typeText: 'Any',
                multilineTypeText: 'Any',
              };
              definedFunIndexByName.set(bName, definedFunctions.length);
              definedFunctions.push({
                name: bName,
                typeText: fmt.typeText,
                multilineTypeText: fmt.multilineTypeText,
                value: unwrapped,
              });
            } else {
              definedValues.push({ name: bName, value: unwrapped });
            }
          }
        }

        const chunkHasCheckLog = Boolean(meta.replCacheEntry && meta.replCacheEntry.hasCheckLog);
        const checkSummary = chunkCheckMode
          ? extractCheckResultsFromRuntime(curRt, 'text', startCheckIdx)
          : undefined;
        const topOutputs = isDefs
          ? extractTopOutputsFromRuntime(curRt, startTopOutIdx)
          : rawValue !== curRt.NOTHING
          ? [rawValue]
          : [];

        endStates.set(chunk.id, {
          replScope,
          replModules: new Map(replModules),
          sessionModules: session.modules.slice(),
          accAdts: accAdts.slice(),
          accFlatGvars: new Map(accFlatGvars),
          placedInstances: placedInstances.slice(),
        });

        yield {
          index: i,
          entry: {
            tag: 'run-success',
            id: chunk.id,
            kind: chunk.kind,
            uri: chunkUri,
            runtime: curRt,
            rawValue,
            hasAnswer: rawValue !== curRt.NOTHING,
            topOutputs,
            definedValues,
            definedFunctions,
            definedTypes,
            allBindings,
            checkSummary,
            hasCheckLog: chunkHasCheckLog,
            stdout: capturedStdout,
            ...(chunkCallTrace !== undefined ? { callTrace: chunkCallTrace } : {}),
            ...(meta.recordedAsCasts !== undefined ? { recordedAsCasts: meta.recordedAsCasts } : {}),
            ...(activeRecovery !== undefined
              ? {
                  templateRecovery: {
                    diagnostics: activeRecovery.diagnostics,
                    substitutions: activeRecovery.substitutions,
                  },
                }
              : {}),
          },
        };
      }
    } finally {
      running = false;
    }
  }

  async function rerunInteractions(
    roster: readonly StaticReparteeChunk[],
    startIndex: number,
    runOpts?: StaticReparteeRunOptions
  ): Promise<StaticReparteeEntry[]> {
    const out: StaticReparteeEntry[] = new Array(roster.length);
    for await (const step of rerunStream(roster, startIndex, runOpts)) {
      out[step.index] = step.entry;
    }
    return out;
  }

  function stop(): void {
    if (rt && typeof rt.breakAll === 'function') {
      rt.breakAll();
    }
  }

  function resetAll(): void {
    stop();
    endStates.clear();
    session.reset();
    rt = undefined;
  }

  return {
    rerunStream,
    rerunInteractions,
    hasEndState: (chunkId: string) => endStates.has(chunkId),
    isRunning: () => running,
    getRuntime: () => rt,
    getSession: () => session,
    stop,
    resetAll,
  };
}
