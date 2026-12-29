import {
  definePyretModule,
  PyretFfiModuleSpec,
  RuntimeFFI,
  t,
} from './ffi';
import {
  ExtractedCoreVc,
  ExtractedCoreVcsResult,
  RecordedAsCast,
  VcSolverContext,
  VcSolverDecision,
  VcSolverFn,
} from './infer';
import { initLeanWasm } from './lean-bridge';
import {
  hermeticModuleLoader,
  hostRpcModuleLoader,
  httpModuleLoader,
  HttpModuleLoaderOptions,
  JsModuleLoadRequest,
  JsModuleLoadResult,
  ModuleLoadRequest,
  ModuleLoadResult,
  PyretModuleLoader,
  UnsafeJsModuleLoader,
} from './module-loader';
import {
  createStaticReparteeRunner,
  StaticReparteeChunk,
  StaticReparteeDefinedBinding,
  StaticReparteeDefinedFunction,
  StaticReparteeDefinedType,
  StaticReparteeEntry,
  StaticReparteeRunOptions,
  StaticReparteeStep,
  StaticReparteeTemplateRecoveryInfo,
} from './repartee';
import {
  CheckSummary,
  createRuntime,
  queryStaticType,
  QueryStaticTypeResult,
  RuntimeOptions,
} from './runner';
import {
  formatSectionMetaLiteral,
  ParsedProgramSections,
  SectionInputChunk,
  serializeSectionsToSource,
  splitSourceOnSections,
} from './sections';
export interface ReactorFrameView {
  readonly kind: 'image' | 'state';
  readonly value: unknown;
  readonly formattedState?: string;
}

export interface ReactorInputEvent {
  readonly kind: 'tick' | 'keypress' | 'keyup' | 'mouse' | 'stop';
  readonly key?: string;
  readonly code?: number;
  readonly modifiers?: number;
  readonly symbol?: string;
  readonly mouseKind?: 'move' | 'button-down' | 'button-up';
  readonly x?: number;
  readonly y?: number;
}

export interface ReactorPort {
  readonly id: number;
  readonly title: string;
  readonly initialView: ReactorFrameView;
  readonly runtime: RuntimeFFI;
  manualTicks?: boolean;
  pushEvent(ev: ReactorInputEvent): void;
  stop(): void;
  normalizeKeyEvent(domEv: any): { readonly key: string; readonly code: number; readonly modifiers: number; readonly symbol: string };
  onFrame(cb: (view: ReactorFrameView, secondsPerTick: number, isStopped: boolean, closeWhenStop: boolean) => void): void;
  onClose(cb: (removeDom: boolean) => void): void;
}
import { CallTraceNode, CallTraceResult, createVmCallTracer, VmCallTraceOptions } from './vm';

export {
  definePyretModule,
  formatSectionMetaLiteral,
  hermeticModuleLoader,
  hostRpcModuleLoader,
  httpModuleLoader,
  serializeSectionsToSource,
  splitSourceOnSections,
  t,
};

export type {
  CallTraceNode,
  CallTraceResult,
  CheckSummary,
  ExtractedCoreVc,
  ExtractedCoreVcsResult,
  HttpModuleLoaderOptions,
  JsModuleLoadRequest,
  JsModuleLoadResult,
  ModuleLoadRequest,
  ModuleLoadResult,
  ParsedProgramSections,
  PyretFfiModuleSpec,
  PyretModuleLoader,
  QueryStaticTypeResult,
  RecordedAsCast,
  RuntimeFFI,
  SectionInputChunk,
  StaticReparteeChunk,
  StaticReparteeDefinedBinding,
  StaticReparteeDefinedFunction,
  StaticReparteeDefinedType,
  StaticReparteeEntry,
  StaticReparteeStep,
  StaticReparteeTemplateRecoveryInfo,
  UnsafeJsModuleLoader,
  VcSolverContext,
  VcSolverDecision,
  VcSolverFn,
  VmCallTraceOptions,
};

export interface PyretSectionDocEntry<TData = any> {
  readonly meta: string;
  readonly data: TData | null;
  readonly source: string;
}

export interface PyretSectionDocument {
  readonly headerSource: string;
  readonly sections: readonly PyretSectionDocEntry[];
}

export interface PyretSectionWriteEntry<TData = any> {
  readonly meta?: string;
  readonly data?: TData;
  readonly source: string;
}

export function parseSectionDoc(rawSource: string): PyretSectionDocument {
  const split = splitSourceOnSections(rawSource);
  const sections: PyretSectionDocEntry[] = split.sections.map((s) => {
    let data: any = null;
    const trimmed = s.meta.trim();
    if (trimmed.length > 0) {
      try {
        data = JSON.parse(trimmed);
      } catch (_e) {
        data = null;
      }
    }
    return {
      meta: s.meta,
      data,
      source: s.source,
    };
  });
  return {
    headerSource: split.headerSource,
    sections,
  };
}

export function serializeSectionDoc(doc: {
  readonly headerSource: string;
  readonly sections: readonly PyretSectionWriteEntry[];
}): string {
  const chunks: SectionInputChunk[] = doc.sections.map((s) => ({
    meta: s.data !== undefined ? JSON.stringify(s.data) : (s.meta ?? ''),
    source: s.source,
  }));
  return serializeSectionsToSource(doc.headerSource, chunks);
}

export interface PyretRuntimeHooks {
  readonly onInteract?: (port: ReactorPort) => void;
  readonly onChartDisplay?: (session: any) => void | Promise<void>;
  readonly promptHandler?: (msg: string) => string | Promise<string>;
  readonly transformImageUrl?: (url: string) => string;
  readonly vegaLib?: any;
  readonly stdout?: (text: string) => void;
  readonly __bindRuntimeGetter?: (getRuntime: () => any) => void;
}

export interface CreatePyretOptions extends PyretRuntimeHooks {
  readonly files?: Readonly<Record<string, string>>;
  readonly resources?: Readonly<Record<string, string>>;
  readonly jsModules?: Readonly<Record<string, PyretFfiModuleSpec<any, any, any>>>;
  readonly moduleLoader?: PyretModuleLoader;
  readonly unsafeJsModuleLoader?: UnsafeJsModuleLoader;
  readonly baseDir?: string;
  readonly requireContextHeader?: boolean;
  readonly allowShadow?: boolean;
  readonly checkDefinitions?: boolean;
  readonly checkInteractions?: boolean;
  readonly backend?: 'js' | 'vm';
  readonly maxDepth?: number;
  readonly initialGas?: number;
  readonly imageUrls?: RuntimeOptions['imageUrls'];
  readonly reactorEvents?: readonly any[];
  readonly wasmFactory?: () => Promise<any>;
  readonly verifiedVcs?: ReadonlySet<string> | readonly string[];
  readonly vcSolver?: VcSolverFn;
}

export interface PyretRunOptions extends PyretRuntimeHooks {
  readonly uri?: string;
  readonly files?: Readonly<Record<string, string>>;
  readonly resources?: Readonly<Record<string, string>>;
  readonly jsModules?: Readonly<Record<string, PyretFfiModuleSpec<any, any, any>>>;
  readonly moduleLoader?: PyretModuleLoader;
  readonly unsafeJsModuleLoader?: UnsafeJsModuleLoader;
  readonly recoverWithTemplates?: boolean;
  readonly checkDefinitions?: boolean;
  readonly checkInteractions?: boolean;
  readonly allowShadow?: boolean;
  readonly backend?: 'js' | 'vm';
  readonly trace?: boolean | VmCallTraceOptions;
  readonly verifiedVcs?: ReadonlySet<string> | readonly string[];
  readonly vcSolver?: VcSolverFn;
  readonly onTopOutput?: (val: unknown) => void | Promise<void>;
  readonly onDisplay?: (val: unknown) => void | Promise<void>;
  readonly onSpy?: (msg: string, items: any[]) => void | Promise<void>;
}

export interface PyretChunkOutcome {
  readonly id: string;
  readonly uri: string;
  readonly ok: boolean;
  readonly skipped: boolean;
  readonly notReached: boolean;
  readonly tag: StaticReparteeEntry['tag'];
  readonly hasAnswer: boolean;
  readonly answer: any;
  readonly topOutputs: readonly any[];
  readonly bindings: ReadonlyMap<string, any>;
  readonly definedValues: readonly StaticReparteeDefinedBinding[];
  readonly definedFunctions: readonly StaticReparteeDefinedFunction[];
  readonly definedTypes: readonly StaticReparteeDefinedType[];
  readonly checkSummary?: CheckSummary;
  readonly stdout: string;
  readonly error?: any;
  readonly errorMessage?: string;
  readonly isUserBreak?: boolean;
  readonly templateRecovery?: StaticReparteeTemplateRecoveryInfo;
  readonly callTrace?: CallTraceResult;
  readonly recordedAsCasts?: readonly RecordedAsCast[];
  readonly rawEntry: StaticReparteeEntry;
}

export interface PyretSectionOutcome extends PyretChunkOutcome {
  readonly sectionIndex: number;
  readonly meta: string;
  readonly data: any;
  readonly source: string;
}

export interface PyretSectionsRunResult {
  readonly ok: boolean;
  readonly doc: PyretSectionDocument;
  readonly header: PyretChunkOutcome;
  readonly sections: readonly PyretSectionOutcome[];
  readonly bindings: ReadonlyMap<string, any>;
}

export interface PyretCallOptions {
  readonly trace?: boolean | VmCallTraceOptions;
}

export interface PyretEvaluator {
  readonly ffi: RuntimeFFI;
  readonly runtime: any;
  run(source: string, opts?: PyretRunOptions): Promise<PyretChunkOutcome>;
  runSections(rawSource: string, opts?: PyretRunOptions): Promise<PyretSectionsRunResult>;
  runChunks(chunks: readonly StaticReparteeChunk[], opts?: PyretRunOptions): Promise<readonly PyretChunkOutcome[]>;
  runChunksStream(
    chunks: readonly StaticReparteeChunk[],
    startIndex?: number,
    opts?: PyretRunOptions
  ): AsyncGenerator<{ readonly index: number; readonly outcome: PyretChunkOutcome }, void, void>;
  interact(exprSource: string, opts?: PyretRunOptions): Promise<PyretChunkOutcome>;
  call<T = any>(fnVal: any, ...args: any[]): Promise<T>;
  callTraced<T = any>(
    fnVal: any,
    args: readonly any[],
    traceOpts?: VmCallTraceOptions
  ): Promise<{ readonly value: T; readonly callTrace: CallTraceResult }>;
  queryType(source: string): QueryStaticTypeResult;
  stop(): void;
  reset(): void;
}

function decodeBase64Bytes(b64: string): Uint8Array {
  if (typeof atob === 'function') {
    const bin = atob(b64);
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) {
      out[i] = bin.charCodeAt(i);
    }
    return out;
  }
  return new Uint8Array(Buffer.from(b64, 'base64'));
}

let cachedInlineWasmBytes: Uint8Array | null = null;

function getDefaultBundledWasmFactory(): (() => Promise<any>) | undefined {
  const g = typeof globalThis !== 'undefined' ? (globalThis as any) : undefined;
  if (!g) return undefined;
  if (typeof g.__STATIC_PYRET_WASM_FACTORY__ === 'function') {
    return g.__STATIC_PYRET_WASM_FACTORY__;
  }
  if (typeof g.__STATIC_PYRET_WASM_B64__ === 'string' && g.__STATIC_PYRET_CHECKER_FACTORY__) {
    return () => {
      if (!cachedInlineWasmBytes) {
        cachedInlineWasmBytes = decodeBase64Bytes(g.__STATIC_PYRET_WASM_B64__);
      }
      const bytes = cachedInlineWasmBytes;
      const modFactory =
        typeof g.__STATIC_PYRET_CHECKER_FACTORY__ === 'function'
          ? g.__STATIC_PYRET_CHECKER_FACTORY__
          : g.__STATIC_PYRET_CHECKER_FACTORY__.default;
      return modFactory({
        instantiateWasm(imports: any, successCallback: (inst: any, mod: any) => void) {
          (g.WebAssembly as any).instantiate(bytes, imports).then((res: any) => {
            successCallback(res.instance, res.module);
          });
          return {};
        },
      });
    };
  }
  return undefined;
}

function entryToChunkOutcome(
  chunk: StaticReparteeChunk,
  entry: StaticReparteeEntry,
  prevCached?: PyretChunkOutcome
): PyretChunkOutcome {
  const fallbackUri = chunk.uri ?? chunk.id;
  if (entry.tag === 'prefix-skipped' && prevCached !== undefined) {
    return {
      ...prevCached,
      skipped: true,
      rawEntry: entry,
    };
  }
  if (entry.tag === 'prefix-skipped') {
    return {
      id: chunk.id,
      uri: fallbackUri,
      ok: true,
      skipped: true,
      notReached: false,
      tag: entry.tag,
      hasAnswer: false,
      answer: undefined,
      topOutputs: [],
      bindings: new Map(),
      definedValues: [],
      definedFunctions: [],
      definedTypes: [],
      stdout: '',
      rawEntry: entry,
    };
  }
  if (entry.tag === 'not-reached') {
    return {
      id: chunk.id,
      uri: fallbackUri,
      ok: false,
      skipped: false,
      notReached: true,
      tag: entry.tag,
      hasAnswer: false,
      answer: undefined,
      topOutputs: [],
      bindings: new Map(),
      definedValues: [],
      definedFunctions: [],
      definedTypes: [],
      stdout: '',
      rawEntry: entry,
    };
  }
  if (entry.tag === 'type-query') {
    return {
      id: chunk.id,
      uri: entry.uri,
      ok: true,
      skipped: false,
      notReached: false,
      tag: entry.tag,
      hasAnswer: true,
      answer: entry.formatted,
      topOutputs: [],
      bindings: new Map(),
      definedValues: [],
      definedFunctions: [],
      definedTypes: [],
      stdout: '',
      rawEntry: entry,
    };
  }
  if (entry.tag === 'compile-error') {
    return {
      id: chunk.id,
      uri: entry.uri,
      ok: false,
      skipped: false,
      notReached: false,
      tag: entry.tag,
      hasAnswer: false,
      answer: undefined,
      topOutputs: [],
      bindings: new Map(),
      definedValues: [],
      definedFunctions: [],
      definedTypes: [],
      stdout: '',
      error: entry.error,
      errorMessage: entry.message,
      templateRecovery: entry.templateRecovery,
      rawEntry: entry,
    };
  }
  if (entry.tag === 'run-error') {
    return {
      id: chunk.id,
      uri: entry.uri,
      ok: false,
      skipped: false,
      notReached: false,
      tag: entry.tag,
      hasAnswer: false,
      answer: undefined,
      topOutputs: [],
      bindings: new Map(),
      definedValues: [],
      definedFunctions: [],
      definedTypes: [],
      stdout: entry.stdout,
      error: entry.error,
      errorMessage: entry.message,
      isUserBreak: entry.isUserBreak,
      callTrace: entry.callTrace,
      recordedAsCasts: entry.recordedAsCasts,
      rawEntry: entry,
    };
  }
  const bindingsMap = new Map<string, any>();
  if (entry.allBindings) {
    for (const [k, v] of entry.allBindings) {
      bindingsMap.set(k, v);
    }
  } else {
    for (const dv of entry.definedValues) {
      bindingsMap.set(dv.name, dv.value);
    }
    if (entry.definedFunctions) {
      for (const df of entry.definedFunctions) {
        if (df.value !== undefined) {
          bindingsMap.set(df.name, df.value);
        }
      }
    }
  }
  return {
    id: chunk.id,
    uri: entry.uri,
    ok: true,
    skipped: false,
    notReached: false,
    tag: entry.tag,
    hasAnswer: entry.hasAnswer,
    answer: entry.rawValue,
    topOutputs: entry.topOutputs,
    bindings: bindingsMap,
    definedValues: entry.definedValues,
    definedFunctions: entry.definedFunctions ?? [],
    definedTypes: entry.definedTypes ?? [],
    checkSummary: entry.checkSummary,
    stdout: entry.stdout,
    templateRecovery: entry.templateRecovery,
    callTrace: entry.callTrace,
    recordedAsCasts: entry.recordedAsCasts,
    rawEntry: entry,
  };
}

export async function createPyret(options?: CreatePyretOptions): Promise<PyretEvaluator> {
  await initLeanWasm(options?.wasmFactory ?? getDefaultBundledWasmFactory());

  const requireHeader = options?.requireContextHeader !== false;
  let bootstrapRuntime: any = undefined;

  const buildBaseRunOpts = (runOpts?: PyretRunOptions): StaticReparteeRunOptions => {
    const mergedFiles =
      options?.files || runOpts?.files
        ? { ...(options?.files ?? {}), ...(runOpts?.files ?? {}) }
        : undefined;
    const mergedResources =
      options?.resources || runOpts?.resources
        ? { ...(options?.resources ?? {}), ...(runOpts?.resources ?? {}) }
        : undefined;
    const mergedJsModules =
      options?.jsModules || runOpts?.jsModules
        ? { ...(options?.jsModules ?? {}), ...(runOpts?.jsModules ?? {}) }
        : undefined;

    return {
      baseDir: options?.baseDir ?? '.',
      modules: mergedFiles,
      resources: mergedResources,
      jsModules: mergedJsModules,
      hermeticModules: true,
      moduleLoader: runOpts?.moduleLoader ?? options?.moduleLoader ?? hermeticModuleLoader(),
      unsafeJsModuleLoader: runOpts?.unsafeJsModuleLoader ?? options?.unsafeJsModuleLoader,
      allowShadow: runOpts?.allowShadow ?? options?.allowShadow ?? false,
      checkDefinitions: runOpts?.checkDefinitions ?? options?.checkDefinitions ?? true,
      checkInteractions: runOpts?.checkInteractions ?? options?.checkInteractions ?? true,
      recoverWithTemplates: runOpts?.recoverWithTemplates ?? false,
      backend: runOpts?.backend ?? options?.backend ?? 'js',
      trace: runOpts?.trace,
      verifiedVcs: runOpts?.verifiedVcs ?? options?.verifiedVcs,
      vcSolver: runOpts?.vcSolver ?? options?.vcSolver,
      maxDepth: options?.maxDepth,
      initialGas: options?.initialGas,
      imageUrls: options?.imageUrls,
      reactorEvents: options?.reactorEvents,
      onInteract: runOpts?.onInteract ?? options?.onInteract,
      onChartDisplay: runOpts?.onChartDisplay ?? options?.onChartDisplay,
      promptHandler: runOpts?.promptHandler ?? options?.promptHandler,
      transformImageUrl: runOpts?.transformImageUrl ?? options?.transformImageUrl,
      vegaLib: runOpts?.vegaLib ?? options?.vegaLib,
      stdout: runOpts?.stdout ?? options?.stdout,
      onTopOutput: runOpts?.onTopOutput
        ? (_c, _i, _rt, val) => runOpts.onTopOutput!(val)
        : undefined,
      onDisplay: runOpts?.onDisplay
        ? (_c, _i, _rt, val) => runOpts.onDisplay!(val)
        : undefined,
      onSpy: runOpts?.onSpy
        ? (_c, _i, _rt, msg, items) => runOpts.onSpy!(msg, items)
        : undefined,
    };
  };

  const runner = createStaticReparteeRunner(buildBaseRunOpts());
  let prevRoster: StaticReparteeChunk[] = [];
  const cachedOutcomesById = new Map<string, PyretChunkOutcome>();
  let interactionSeq = 0;

  const getActiveRuntime = (): any => {
    const cur = runner.getRuntime();
    if (cur) return cur;
    if (!bootstrapRuntime) {
      bootstrapRuntime = createRuntime(buildBaseRunOpts());
    }
    return bootstrapRuntime;
  };

  if (typeof options?.__bindRuntimeGetter === 'function') {
    options.__bindRuntimeGetter(getActiveRuntime);
  }

  const ffiProxy = new Proxy({} as RuntimeFFI, {
    get(_target, prop) {
      const activeFfi = getActiveRuntime().ffi;
      const val = activeFfi[prop];
      return typeof val === 'function' ? val.bind(activeFfi) : val;
    },
  });

  function computeFirstChangedIndex(nextRoster: readonly StaticReparteeChunk[]): number {
    const minLen = Math.min(prevRoster.length, nextRoster.length);
    for (let i = 0; i < minLen; i++) {
      if (
        prevRoster[i].id !== nextRoster[i].id ||
        prevRoster[i].kind !== nextRoster[i].kind ||
        prevRoster[i].source !== nextRoster[i].source ||
        prevRoster[i].uri !== nextRoster[i].uri
      ) {
        return i;
      }
    }
    if (nextRoster.length === prevRoster.length && nextRoster.length > 0) {
      return nextRoster.length - 1;
    }
    return minLen;
  }

  function enforceHeaderGateOnDefs(defsSource: string, defsUri: string): void {
    if (!requireHeader) return;
    if (defsSource.trim() === '') {
      return;
    }
    const checkStaticModeGateMod = require('./module-loader') as typeof import('./module-loader');
    const parseMod = require('./parse') as typeof import('./parse');
    let prog;
    try {
      prog = parseMod.staticSurfaceParse(defsSource, defsUri);
    } catch (_parseErr) {
      return;
    }
    checkStaticModeGateMod.checkStaticModeGate(prog, true, true);
  }

  async function* runChunksStream(
    chunks: readonly StaticReparteeChunk[],
    explicitStartIndex?: number,
    runOpts?: PyretRunOptions
  ): AsyncGenerator<{ readonly index: number; readonly outcome: PyretChunkOutcome }, void, void> {
    if (chunks.length === 0) return;
    const defsChunk = chunks[0];
    const defsUri = defsChunk.uri ?? runOpts?.uri ?? 'definitions';
    const startIdx =
      explicitStartIndex !== undefined ? explicitStartIndex : computeFirstChangedIndex(chunks);

    if (startIdx === 0) {
      try {
        enforceHeaderGateOnDefs(defsChunk.source, defsUri);
      } catch (gateErr: any) {
        const failOutcome: PyretChunkOutcome = {
          id: defsChunk.id,
          uri: defsUri,
          ok: false,
          skipped: false,
          notReached: false,
          tag: 'compile-error',
          hasAnswer: false,
          answer: undefined,
          topOutputs: [],
          bindings: new Map(),
          definedValues: [],
          definedFunctions: [],
          definedTypes: [],
          stdout: '',
          error: gateErr,
          errorMessage: gateErr && gateErr.message ? String(gateErr.message) : String(gateErr),
          rawEntry: {
            tag: 'compile-error',
            id: defsChunk.id,
            uri: defsUri,
            error: gateErr,
            message: gateErr && gateErr.message ? String(gateErr.message) : String(gateErr),
          },
        };
        prevRoster = [];
        cachedOutcomesById.clear();
        yield { index: 0, outcome: failOutcome };
        for (let i = 1; i < chunks.length; i++) {
          const nrEntry: StaticReparteeEntry = { tag: 'not-reached', id: chunks[i].id };
          yield { index: i, outcome: entryToChunkOutcome(chunks[i], nrEntry) };
        }
        return;
      }
    }

    const effRunOpts = buildBaseRunOpts(runOpts);
    const nextRosterCopy = chunks.slice();
    let allSucceededOrSkipped = true;

    for await (const step of runner.rerunStream(nextRosterCopy, startIdx, effRunOpts)) {
      const ch = nextRosterCopy[step.index];
      const prevOutcome = cachedOutcomesById.get(ch.id);
      const outcome = entryToChunkOutcome(ch, step.entry, prevOutcome);
      if (outcome.ok) {
        cachedOutcomesById.set(ch.id, outcome);
      } else {
        allSucceededOrSkipped = false;
        cachedOutcomesById.delete(ch.id);
      }
      yield { index: step.index, outcome };
    }

    if (allSucceededOrSkipped) {
      prevRoster = nextRosterCopy;
    } else {
      const okPrefix: StaticReparteeChunk[] = [];
      for (const c of nextRosterCopy) {
        if (cachedOutcomesById.has(c.id)) okPrefix.push(c);
        else break;
      }
      prevRoster = okPrefix;
    }
  }

  async function runChunks(
    chunks: readonly StaticReparteeChunk[],
    runOpts?: PyretRunOptions
  ): Promise<readonly PyretChunkOutcome[]> {
    const out: PyretChunkOutcome[] = new Array(chunks.length);
    for await (const item of runChunksStream(chunks, undefined, runOpts)) {
      out[item.index] = item.outcome;
    }
    return out;
  }

  async function run(source: string, runOpts?: PyretRunOptions): Promise<PyretChunkOutcome> {
    const uri = runOpts?.uri ?? 'definitions';
    const roster: StaticReparteeChunk[] = [
      {
        id: 'definitions',
        kind: 'definitions',
        uri,
        source,
      },
    ];
    const out: PyretChunkOutcome[] = [];
    for await (const item of runChunksStream(roster, 0, runOpts)) {
      out[item.index] = item.outcome;
    }
    return out[0];
  }

  async function runSections(
    rawSource: string,
    runOpts?: PyretRunOptions
  ): Promise<PyretSectionsRunResult> {
    const doc = parseSectionDoc(rawSource);
    const baseUri = runOpts?.uri ?? 'definitions';
    const roster: StaticReparteeChunk[] = [
      {
        id: 'header',
        kind: 'definitions',
        uri: baseUri,
        source: doc.headerSource,
      },
      ...doc.sections.map((sec, idx) => ({
        id: `section-${idx}`,
        kind: 'section' as const,
        uri: `${baseUri}#section-${idx}`,
        source: sec.source,
      })),
    ];

    const startIdx = runOpts?.trace ? 0 : computeFirstChangedIndex(roster);
    const outcomes: PyretChunkOutcome[] = new Array(roster.length);
    for await (const item of runChunksStream(roster, startIdx, runOpts)) {
      outcomes[item.index] = item.outcome;
    }

    const headerOutcome = outcomes[0];
    const mergedBindings = new Map<string, any>();
    for (const [k, v] of headerOutcome.bindings) {
      mergedBindings.set(k, v);
    }

    const sectionOutcomes: PyretSectionOutcome[] = doc.sections.map((sec, idx) => {
      const co = outcomes[idx + 1];
      for (const [k, v] of co.bindings) {
        mergedBindings.set(k, v);
      }
      return {
        ...co,
        sectionIndex: idx,
        meta: sec.meta,
        data: sec.data,
        source: sec.source,
      };
    });

    const allOk = headerOutcome.ok && sectionOutcomes.every((s) => s.ok);
    return {
      ok: allOk,
      doc,
      header: headerOutcome,
      sections: sectionOutcomes,
      bindings: mergedBindings,
    };
  }

  async function interact(exprSource: string, runOpts?: PyretRunOptions): Promise<PyretChunkOutcome> {
    const baseRoster: StaticReparteeChunk[] =
      prevRoster.length > 0
        ? prevRoster
        : [{ id: 'definitions', kind: 'definitions', uri: 'definitions', source: 'use static starter2024\n' }];
    const interId = `interaction-${++interactionSeq}`;
    const nextRoster: StaticReparteeChunk[] = [
      ...baseRoster,
      {
        id: interId,
        kind: 'interaction',
        uri: runOpts?.uri ?? `interactions://${interactionSeq}`,
        source: exprSource,
      },
    ];
    const startIdx = prevRoster.length > 0 && !runOpts?.trace ? baseRoster.length : 0;
    let lastOutcome: PyretChunkOutcome | undefined;
    for await (const item of runChunksStream(nextRoster, startIdx, runOpts)) {
      if (item.index === nextRoster.length - 1) {
        lastOutcome = item.outcome;
      }
    }
    return lastOutcome!;
  }

  async function call<T = any>(fnVal: any, ...args: any[]): Promise<T> {
    if (typeof fnVal !== 'function') {
      throw new TypeError('pyret.call expected a Pyret function value');
    }
    const activeRt = getActiveRuntime();
    return (await activeRt.runAsync(() => fnVal(...args))) as T;
  }

  async function callTraced<T = any>(
    fnVal: any,
    args: readonly any[],
    traceOpts?: VmCallTraceOptions
  ): Promise<{ readonly value: T; readonly callTrace: CallTraceResult }> {
    if (typeof fnVal !== 'function') {
      throw new TypeError('pyret.callTraced expected a Pyret function value');
    }
    const activeRt = getActiveRuntime();
    const tracer = createVmCallTracer(traceOpts);
    activeRt.$vmTracer = tracer;
    try {
      const value = (await activeRt.runAsync(() => fnVal(...args))) as T;
      return {
        value,
        callTrace: tracer.getResult(),
      };
    } finally {
      activeRt.$vmTracer = undefined;
    }
  }

  function queryType(source: string): QueryStaticTypeResult {
    return queryStaticType(source, {
      baseDir: options?.baseDir ?? '.',
      modules: options?.files,
      resources: options?.resources,
      jsModules: options?.jsModules,
      hermeticModules: true,
    });
  }

  function stop(): void {
    runner.stop();
    if (bootstrapRuntime && typeof bootstrapRuntime.breakAll === 'function') {
      bootstrapRuntime.breakAll();
    }
  }

  function reset(): void {
    runner.resetAll();
    prevRoster = [];
    cachedOutcomesById.clear();
    interactionSeq = 0;
    bootstrapRuntime = undefined;
  }

  return {
    ffi: ffiProxy,
    get runtime() {
      return getActiveRuntime();
    },
    run,
    runSections,
    runChunks,
    runChunksStream,
    interact,
    call,
    callTraced,
    queryType,
    stop,
    reset,
  };
}
