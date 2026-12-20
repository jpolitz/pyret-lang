import * as A from '../ast';
import * as CS from '../compile-structs';
import { Loc } from '../srcloc';
import {
  BUILTIN_TYPE_NAMES,
  elaborateBuiltinValue,
  getBuiltinValueNames,
  isInternalBuiltin,
  lookupBuiltin,
} from './builtins';
import { StaticCompileError, StaticTypeError } from './errors';
import { FfiTypeDesc, isFfiTypeDesc } from './ffi';
import { instantiateTypeAlias, resolveAnn } from './infer-ann';
import { inferBlock } from './infer-block';
import {
  InferContext,
  addValSlot,
  collectDepIfacePairs,
  freshSkolemId,
  hydrateLoadedModuleIntoElaborator,
  makeAdtITy,
  markSessionVisited,
  recordDepEdge,
  recordDepStep,
} from './infer-context';
import { inferExpr } from './infer-expr';
import {
  DEFAULT_PRELUDE_SHADOW_NAMES,
  checkUserLexicalShadowing,
  enforceProgramWellFormed,
  throwShadowDiagnostic,
  unwrapParens,
} from './infer-prepass';
import { ensureListAdtId, ensureOptionAdtId, inferGlobalRefExpr } from './infer-tables';
import {
  EMPTY_ZONK_STACKS,
  GlobalValRef,
  IExpr,
  IPolyBinder,
  ISchemaEntry,
  ITy,
  ModuleExports,
  PolyScheme,
  ScopeEnv,
  SessionCachedModule,
  SessionTruncatedRetry,
  TypeBinding,
  ValueOriginInfo,
  deref,
  fastContentHash,
  getParsedTroveProgram,
  hasActiveUVar,
  iklit,
  ityArrow,
  ityBool,
  ityNothing,
  ityNum,
  ityRawArray,
  ityRecord,
  ityRef,
  ityRow,
  ityStr,
  ityTable,
  ityTop,
  ityTuple,
  pushBindersToZonkStacks,
  shiftIExprBvars,
  tyToITy,
} from './infer-types';
import {
  closeModuleInternalUVars,
  resolveModuleDeferredDotsAndBlankAdts,
  zonkTy,
} from './infer-unify';
import { extractSessionSlotSigs, finalizeModuleUnit } from './infer-zonk';
import {
  CoreModuleUnit,
  Expr,
  JsFfiDepBinding,
  JsFfiExportSlot,
  colKeyLit,
  tyArrow,
  tyBool,
  tyNothing,
  tyNum,
  tySingStr,
} from './ir';
import { loadJsModuleDescriptor, originToImportType, parseLegacyOrigin } from './js-ffi-loader';
import { ModuleResolverOptions, checkStaticModeGate, resolveModuleImport } from './module-loader';
import {
  SerializedDepStep,
  computeModuleBuildKey,
  computeModuleSourceKey,
  deserializeImportType,
  ensureModuleSymbolsAndHash,
  saveModuleHeaderToStore,
  saveModuleToStore,
  serializeImportType,
  sha256Hex,
  tryLoadModuleFromStore,
  tryLoadModuleHeaderFromStore,
} from './module-store';
import { staticSurfaceParse } from './parse';
import {
  ParsedCsvCell,
  ResourceCsvOptions,
  UrlFileMode,
  fetchCsvSourceSync,
  loadCsvResourceFromText,
  resolveCsvFileTarget,
} from './resource-loader';
import { getStaticTroveSource, isStaticTroveModule } from './stdlib';
import { wrapPolyBinders } from './types';

export function originUriForDefIdx(st: InferContext, defIdx: number): string {
  for (let i = 0; i < st.session.modules.length; i++) {
    const cm = st.session.modules[i];
    const start = cm.unit.baseDefs;
    const end = start + cm.slotSigs.length;
    if (defIdx >= start && defIdx < end) {
      return cm.unit.name === 'builtin://prelude' ? 'builtin://global' : cm.unit.name;
    }
  }
  return 'local';
}

export function originForValRef(st: InferContext, vRef: GlobalValRef, importedAt?: Loc): ValueOriginInfo {
  const defUri = originUriForDefIdx(st, vRef.defIdx);
  return {
    defKey: `slot:${vRef.defIdx}`,
    defUri,
    importedAt,
  };
}

export function seedContextOrigins(st: InferContext, 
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
        valOrigins.set(nm, originForValRef(st, vRef));
      } else if (lookupBuiltin(nm, effCtx) !== undefined) {
        valOrigins.set(nm, { defKey: `builtin:${nm}`, defUri: 'builtin://global' });
      }
    }
    return { valOrigins, modOrigins };
  }
  for (const [nm, vRef] of scope.values) {
    if (nm.startsWith('_') || nm.startsWith('$') || nm.startsWith('prim-')) continue;
    if (vRef.kind === 'val' && vRef.builtinName !== undefined && !CS.standardGlobals.values.has(nm)) continue;
    valOrigins.set(nm, originForValRef(st, vRef));
  }
  for (const [nm] of CS.standardGlobals.values) {
    if (!valOrigins.has(nm) && lookupBuiltin(nm, effCtx) !== undefined) {
      valOrigins.set(nm, { defKey: `builtin:${nm}`, defUri: 'builtin://global' });
    }
  }
  return { valOrigins, modOrigins };
}

export function bindImportedValue(st: InferContext, 
  nm: string,
  vRef: GlobalValRef,
  impLoc: Loc,
  targetValues: Map<string, GlobalValRef>,
  valOrigins: Map<string, ValueOriginInfo> | undefined,
  enforceShadow: boolean
): void {
  const nextOrig = originForValRef(st, vRef, impLoc);
  if (valOrigins) {
    const prev = valOrigins.get(nm);
    if (prev !== undefined && enforceShadow && prev.defUri !== nextOrig.defUri) {
      throwShadowDiagnostic(nm, prev, impLoc);
    }
    valOrigins.set(nm, nextOrig);
  }
  targetValues.set(nm, vRef);
}

export function bindImportedModule(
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

export function mergeModuleIntoScope(st: InferContext, 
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
      bindImportedValue(st, k, v, impLoc, scope.values, valOrigins, enforceShadow);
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

export function resolverOptsForCurrentModule(st: InferContext): ModuleResolverOptions {
  return {
    baseDir: st.currentModuleBaseDir ?? st.opts?.baseDir,
    projectDir: st.opts?.projectDir,
    compiledDir: st.opts?.compiledDir,
    compiledReadOnlyDirs: st.opts?.compiledReadOnlyDirs,
    urlFileMode: st.opts?.urlFileMode ?? 'local-if-present',
    modules: st.opts?.modules,
    resources: st.opts?.resources ?? st.opts?.csvResources,
    onResolvedLocalPath: st.opts?.onResolvedLocalPath,
    onResolvedRemoteUrl: st.opts?.onResolvedRemoteUrl,
  };
}

export function resolveAndCompileModule(st: InferContext, 
  impType: A.ImportType,
  loc: Loc
): { readonly mod: ModuleExports | 'global'; readonly modKey: string } {
  recordDepStep(st, { step: 'import', spec: serializeImportType(impType) });
  const topCollector =
    st.activeStepCollectors.length > 0 ? st.activeStepCollectors[st.activeStepCollectors.length - 1] : undefined;
  if (topCollector) topCollector.pausedDepth++;
  try {
    if (A.isSSpecialImport(impType) && impType.kind === 'repl') {
      if (impType.args.length !== 1) {
        throw new StaticCompileError('module-load-error', 'repl(...) import expects 1 argument', loc);
      }
      const replKey = impType.args[0];
      const replMod = st.opts?.replTurn?.replModules?.get(replKey) as ModuleExports | undefined;
      if (!replMod) {
        throw new StaticCompileError('module-load-error', `Unknown REPL module '${replKey}'`, loc);
      }
      return { mod: replMod, modKey: `repl:${replKey}` };
    }
    const resolved = resolveModuleImport(impType, st.currentModuleBaseDir, resolverOptsForCurrentModule(st), loc);
    if (resolved.kind === 'global') {
      return { mod: 'global', modKey: 'builtin://global' };
    }
    if (resolved.kind === 'trove') {
      return { mod: compileTroveModule(st, resolved.modName, loc), modKey: `builtin://${resolved.modName}` };
    }
    if (resolved.kind === 'resource-csv') {
      throw new StaticCompileError('module-load-error', 'CSV resource cannot be used in this module position', loc);
    }
    if (resolved.kind === 'js-file') {
      return {
        mod: compileJsFileModule(st, 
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
      mod: compileUserModule(st, resolved.canonicalKey, resolved.uri, resolved.baseDir, resolved.source, loc),
      modKey: resolved.canonicalKey,
    };
  } finally {
    if (topCollector) topCollector.pausedDepth--;
  }
}

export function lookupNestedModulePath(scope: ScopeEnv, pathNames: readonly A.Name[], loc: Loc): ModuleExports {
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

export function includeDataIntoTarget(st: InferContext, 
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
  const meta = st.adts[resolvedAdtId];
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
      bindImportedValue(st, targetChecker, checkerRef, loc, outValues, valOrigins, enforceShadow);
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
        bindImportedValue(st, vd.name, cRef, loc, outValues, valOrigins, enforceShadow);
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
        bindImportedValue(st, vp, pRef, loc, outValues, valOrigins, enforceShadow);
      } else {
        outValues.set(vp, pRef);
      }
    } else if (requireComplete) {
      throw new StaticTypeError(`Module does not provide '${vp}' required by data '${adtName}'`, loc);
    }
  }
}

export function buildCsvCellIExpr(st: InferContext, 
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
  const optTy = makeAdtITy(st, optAdtId, [baseTy]);
  if (cell.kind === 'none') {
    return inferGlobalRefExpr(st, optNoneRef!, 0, loc, [baseTy]).iexpr;
  }
  if (cell.kind === 'some') {
    const someFnIr = inferGlobalRefExpr(st, optSomeRef!, 0, loc, [baseTy]).iexpr;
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
  const someFnIr = inferGlobalRefExpr(st, optSomeRef!, 0, loc, [baseTy]).iexpr;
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

export function resolveCsvResourceText(st: InferContext, 
  isUrl: boolean,
  args: readonly string[],
  modUri: string | undefined,
  loc: Loc
): { readonly targetUri: string; readonly csvText: string } {
  const resMap = st.opts?.resources ?? st.opts?.csvResources;
  const urlMode: UrlFileMode = st.opts?.urlFileMode ?? 'local-if-present';
  const effBaseDir = st.currentModuleBaseDir ?? st.opts?.baseDir;
  if (isUrl) {
    const targetUri = args[0];
    const csvText = fetchCsvSourceSync(targetUri, resMap, loc, urlMode, effBaseDir, st.opts?.onResolvedLocalPath);
    return { targetUri, csvText };
  }
  const joinedKey = `${args[0].replace(/\/+$/, '')}/${args[1]}`;
  const resolvedPath = resolveCsvFileTarget(args[0], args[1], modUri ?? st.opts?.uri, effBaseDir);
  if (resMap && Object.prototype.hasOwnProperty.call(resMap, joinedKey)) {
    return { targetUri: joinedKey, csvText: resMap[joinedKey] };
  }
  if (resMap && Object.prototype.hasOwnProperty.call(resMap, args[1])) {
    return { targetUri: args[1], csvText: resMap[args[1]] };
  }
  const csvText = fetchCsvSourceSync(resolvedPath, resMap, loc, urlMode, effBaseDir, st.opts?.onResolvedLocalPath);
  return { targetUri: resolvedPath, csvText };
}

export function replaySerializedDepSteps(st: InferContext, 
  depSteps: readonly SerializedDepStep[],
  modUri: string | undefined,
  loc: Loc
): string[] {
  const csvDigests: string[] = [];
  for (const depStep of depSteps) {
    if (depStep.step === 'trove') {
      compileTroveModule(st, depStep.modName, loc);
    } else if (depStep.step === 'import') {
      const { mod: m } = resolveAndCompileModule(st, deserializeImportType(depStep.spec, loc), loc);
      if (m === 'global') {
        tryWarmTrove(st, 'prelude', loc);
      }
    } else if (depStep.step === 'csv-resource') {
      const { csvText } = resolveCsvResourceText(st, depStep.isUrl, depStep.args, modUri, loc);
      csvDigests.push(sha256Hex(csvText));
    }
  }
  return csvDigests;
}

export function processResourceCsvImport(st: InferContext, 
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
  const { targetUri, csvText } = resolveCsvResourceText(st, isUrl, specImp.args, undefined, loc);
  const loaded = loadCsvResourceFromText(targetUri, csvText, resOpts, loc);

  const anyOptional = loaded.colSpecs.some((cs) => Boolean(cs.optional));
  let optAdtId = -1;
  let optNoneRef: GlobalValRef | undefined;
  let optSomeRef: GlobalValRef | undefined;
  if (anyOptional) {
    optAdtId = ensureOptionAdtId(st, loc);
    const optMod = st.compiledTroveModules.get('option')!;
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
    cs.optional ? makeAdtITy(st, optAdtId, [baseITys[idx]]) : baseITys[idx]
  );
  const schemaEntries: ISchemaEntry[] = loaded.headers.map((h, idx) => ({
    key: iklit(h),
    ty: colITys[idx],
  }));

  const rowIrs: IExpr[][] = loaded.typedRows.map((row) =>
    row.map((cell, cIdx) =>
      buildCsvCellIExpr(st, 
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

  const listAdtId = ensureListAdtId(st, loc);
  const listsMod = st.compiledTroveModules.get('lists')!;
  const emptyRef = listsMod.values.get('empty')!;
  const linkRef = listsMod.values.get('link')!;
  const fullOptAdtId = ensureOptionAdtId(st, loc);
  const optMod = st.compiledTroveModules.get('option')!;
  const someStrListRef = optMod.values.get('some')!;
  const dsMod = compileTroveModule(st, 'data-source', loc);
  const cellAdtId = dsMod.adts.get('CellContent')!;
  const loaderOptAdtId = dsMod.adts.get('DataSourceLoaderOption')!;
  const cEmptyRef = dsMod.values.get('c-empty')!;
  const cStrRef = dsMod.values.get('c-str')!;
  const cNumRef = dsMod.values.get('c-num')!;
  const cBoolRef = dsMod.values.get('c-bool')!;

  const tlId = addValSlot(st, aliasName, tblITy, tblIr, loc);
  const tblRef: GlobalValRef = { kind: 'val', defIdx: tlId, ty: tblITy };
  scope.values.set(aliasName, tblRef);
  if (localExports) localExports.values.set(aliasName, tblRef);

  const cellAnyTy = makeAdtITy(st, cellAdtId, [ityTop]);
  const cellRowListTy = makeAdtITy(st, listAdtId, [cellAnyTy]);
  const contentsTy = makeAdtITy(st, listAdtId, [cellRowListTy]);
  const strListTy = makeAdtITy(st, listAdtId, [ityStr]);
  const loaderOptAnyTy = makeAdtITy(st, loaderOptAdtId, [ityTop, ityTop]);
  const loaderOptListTy = makeAdtITy(st, listAdtId, [loaderOptAnyTy]);
  const loadedHeadersElem = ityTuple([ityStr, ityArrow([cellAnyTy, ityStr, ityNum], ityTop)]);
  const loadedHeadersListTy = makeAdtITy(st, listAdtId, [loadedHeadersElem]);
  const optStrListTy = makeAdtITy(st, fullOptAdtId, [strListTy]);
  const loadedTupleTy = ityTuple([loadedHeadersListTy, contentsTy, optStrListTy]);
  const loadFnTy = ityArrow([strListTy, loaderOptListTy], loadedTupleTy);
  const loaderRecTy = ityRecord([{ name: 'load', ty: loadFnTy }]);

  let rawHeadersListIr = inferGlobalRefExpr(st, emptyRef, 0, loc, [ityStr]).iexpr;
  const linkStrFn = inferGlobalRefExpr(st, linkRef, 0, loc, [ityStr]).iexpr;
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

  const someStrListFn = inferGlobalRefExpr(st, someStrListRef, 0, loc, [strListTy]).iexpr;
  const optHeadersIr: IExpr = {
    tag: 'iapp',
    fn: someStrListFn,
    fnParamTys: [strListTy],
    fnRetTy: optStrListTy,
    args: [rawHeadersListIr],
    loc,
  };

  const linkCellFn = inferGlobalRefExpr(st, linkRef, 0, loc, [cellAnyTy]).iexpr;
  const emptyCellRowIr = inferGlobalRefExpr(st, emptyRef, 0, loc, [cellAnyTy]).iexpr;
  const linkRowListFn = inferGlobalRefExpr(st, linkRef, 0, loc, [cellRowListTy]).iexpr;
  let contentsListIr = inferGlobalRefExpr(st, emptyRef, 0, loc, [cellRowListTy]).iexpr;

  const cEmptyIr = inferGlobalRefExpr(st, cEmptyRef, 0, loc, [ityTop]).iexpr;
  const cStrFn = inferGlobalRefExpr(st, cStrRef, 0, loc, [ityTop]).iexpr;
  const cNumFn = inferGlobalRefExpr(st, cNumRef, 0, loc, [ityTop]).iexpr;
  const cBoolFn = inferGlobalRefExpr(st, cBoolRef, 0, loc, [ityTop]).iexpr;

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
    const helperFnIr = inferGlobalRefExpr(st, litHelperRef, 0, loc, [cellRowListTy]).iexpr;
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

  const emptyLoadedHeadersIr = inferGlobalRefExpr(st, emptyRef, 0, loc, [loadedHeadersElem]).iexpr;
  const loaderBodyTuple: IExpr = {
    tag: 'ituple',
    elems: [
      shiftIExprBvars(st, emptyLoadedHeadersIr, 2, 0),
      shiftIExprBvars(st, contentsListIr, 2, 0),
      shiftIExprBvars(st, optHeadersIr, 2, 0),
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
  const srcTlId = addValSlot(st, `${aliasName}.source`, loaderRecTy, loaderIr, loc);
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

export function validateHiddenNamesExist(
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

export const GLOBAL_PRELUDE_EXTRA_VALUES: ReadonlySet<string> = new Set<string>([
  'string-to-number',
  'string-tonumber',
  'string-find-opt',
  'string-find-index',
  'string-explode',
  'string-split',
  'string-split-all',
  'string-to-code-points',
  'string-from-code-points',
  'trace-value',
  'gensym',
  'exn-unwrap',
  'run-task',
  'fun-arity',
  'check-num',
  'check-str',
  'check-bool',
  'check-table',
  'check-row',
  'equal-always3',
  'equal-now3',
  'identical3',
  'roughly-equal3',
  'roughly-equal-always3',
  'roughly-equal-now3',
  'within3',
  'within-abs3',
  'within-rel3',
  'within-now3',
  'within-abs-now3',
  'within-rel-now3',
  'string',
  'builtins',
]);

export function getGlobalModuleExports(st: InferContext, loc: Loc): ModuleExports {
  const prel = st.compiledTroveModules.get('prelude') ?? compileTroveModule(st, 'prelude', loc);
  const globVals = new Map<string, GlobalValRef>();
  const globTypes = new Map<string, TypeBinding>();
  const builtinNames = new Set(getBuiltinValueNames('global'));
  for (const [k, v] of prel.values) {
    if (builtinNames.has(k) || GLOBAL_PRELUDE_EXTRA_VALUES.has(k)) {
      globVals.set(k, v);
    }
  }
  for (const [k, ty] of BUILTIN_TYPE_NAMES) {
    if (k === 'Bot') continue;
    const prelTy = prel.types.get(k);
    globTypes.set(k, prelTy ?? { kind: 'alias', binders: [], body: tyToITy(ty) });
  }
  return {
    values: globVals,
    types: globTypes,
    adts: new Map(),
    modules: new Map(),
  };
}

export function processImportStmt(st: InferContext, 
  imp: A.Import,
  scope: ScopeEnv,
  localExports?: ModuleExports,
  valOrigins?: Map<string, ValueOriginInfo>,
  modOrigins?: Map<string, ValueOriginInfo>,
  enforceShadow: boolean = false
): void {
  if (A.isSInclude(imp)) {
    const { mod } = resolveAndCompileModule(st, imp.mod, imp.l);
    const effMod = mod === 'global' ? getGlobalModuleExports(st, imp.l) : mod;
    mergeModuleIntoScope(st, effMod, scope, localExports, imp.l, valOrigins, modOrigins, enforceShadow);
    return;
  }
  if (A.isSImport(imp)) {
    if (
      A.isSSpecialImport(imp.file) &&
      (imp.file.kind === 'resource-csv-url' || imp.file.kind === 'resource-csv-file')
    ) {
      processResourceCsvImport(st, imp.l, imp.file, imp.name.toname(), scope, localExports);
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
    const { mod, modKey } = resolveAndCompileModule(st, imp.file, imp.l);
    const effMod = mod === 'global' ? getGlobalModuleExports(st, imp.l) : mod;
    if (!A.isSUnderscore(imp.name)) {
      bindImportedModule(imp.name.toname(), effMod, modKey, imp.l, scope.modules, modOrigins, enforceShadow, true);
    }
    return;
  }
  if (A.isSImportTypes(imp)) {
    const { mod, modKey } = resolveAndCompileModule(st, imp.file, imp.l);
    const effMod = mod === 'global' ? getGlobalModuleExports(st, imp.l) : mod;
    if (!A.isSUnderscore(imp.name)) {
      bindImportedModule(imp.name.toname(), effMod, modKey, imp.l, scope.modules, modOrigins, enforceShadow, true);
    }
    if (!A.isSUnderscore(imp.types) && imp.types.toname() !== imp.name.toname()) {
      bindImportedModule(imp.types.toname(), effMod, modKey, imp.l, scope.modules, modOrigins, enforceShadow, true);
    } else if (!A.isSUnderscore(imp.types)) {
      scope.modules.set(imp.types.toname(), effMod);
    }
    return;
  }
  if (A.isSImportFields(imp)) {
    const { mod } = resolveAndCompileModule(st, imp.file, imp.l);
    const effMod = mod === 'global' ? getGlobalModuleExports(st, imp.l) : mod;
    for (const f of imp.fields) {
      const fnm = f.toname();
      const fLoc = (f as any).l ?? imp.l;
      const v = effMod.values.get(fnm);
      if (!v) {
        throw new StaticTypeError(`Module does not provide '${fnm}'`, fLoc);
      }
      bindImportedValue(st, fnm, v, fLoc, scope.values, valOrigins, enforceShadow);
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
              bindImportedValue(st, k, v, sp.l, scope.values, valOrigins, enforceShadow);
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
          bindImportedValue(st, target, v, sp.l, scope.values, valOrigins, enforceShadow);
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
            includeDataIntoTarget(st, 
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
          includeDataIntoTarget(st, 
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

export function sanitizeExportedValRef(vRef: GlobalValRef, exportName: string, loc: Loc): GlobalValRef {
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

export function computeUserModuleExports(st: InferContext, 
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
      if (isInternalBuiltin(inName, st.contextName)) {
        throw new StaticTypeError(`Internal primitive '${inName}' cannot be provided as a value`, loc);
      }
      const bEntry = lookupBuiltin(inName, st.contextName);
      if (bEntry !== undefined) {
        const elab = elaborateBuiltinValue(bEntry, loc);
        const expTy = tyToITy(elab.ty);
        const tlId = addValSlot(st, outName, expTy, { tag: 'iconst', expr: elab.expr, ty: elab.ty }, loc);
        out.values.set(outName, { kind: 'val', defIdx: tlId, ty: expTy, builtinName: inName });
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
            const { iexpr: expIr, ty: expTy } = inferExpr(st, f.value, [], fullScope, 0);
            if (hasActiveUVar(expTy)) {
              throw new StaticTypeError(
                `Cannot export field '${f.name}' with unresolved type across module boundary`,
                f.l
              );
            }
            const tlId = addValSlot(st, f.name, expTy, expIr, f.l);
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
      const resolved = resolveAnn(st, af.ann, fullScope, 0, [], false, false);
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
              (nm) => localDefs.values.has(nm) || fullScope.values.has(nm) || lookupBuiltin(nm, st.contextName) !== undefined,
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
            includeDataIntoTarget(st, starSrcMod, dName, dName, hiddenSet, out.values, out.types, out.adts, sp.l, matchedHidden, false);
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
          includeDataIntoTarget(st, targetSrc, orig, target, hiddenSet, out.values, out.types, out.adts, sp.l, matchedHidden, false);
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

export function populateDefaultContextScope(st: InferContext, targetScope: ScopeEnv, useContextMod: A.ImportType | undefined, loc: Loc): string | undefined {
  const defaultNamedMods = ['lists', 'option', 'either', 'arrays', 'sets', 'equality', 'error'];
  if (useContextMod === undefined) {
    if (st.opts?.noPrelude !== true) {
      const preludeMod = compileTroveModule(st, 'prelude', loc);
      mergeModuleIntoScope(st, preludeMod, targetScope);
      for (const nm of defaultNamedMods) {
        if (!targetScope.modules.has(nm)) {
          targetScope.modules.set(nm, compileTroveModule(st, nm, loc));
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
      if (st.opts?.noPrelude !== true) {
        mergeModuleIntoScope(st, getGlobalModuleExports(st, loc), targetScope);
      }
      return 'global';
    }
    if (m === 'static-pyret') {
      if (st.opts?.noPrelude !== true) {
        const preludeMod = compileTroveModule(st, 'prelude', loc);
        mergeModuleIntoScope(st, preludeMod, targetScope);
        for (const nm of defaultNamedMods) {
          if (!targetScope.modules.has(nm)) {
            targetScope.modules.set(nm, compileTroveModule(st, nm, loc));
          }
        }
      }
      return 'static-pyret';
    }
    if (m === 'starter2024' || m === 'essentials2020' || m === 'essentials2021') {
      const stMod = compileTroveModule(st, 'starter2024', loc);
      mergeModuleIntoScope(st, stMod, targetScope);
      if (m === 'essentials2020') {
        targetScope.values.delete('PI');
        targetScope.values.delete('E');
      }
      for (const nm of defaultNamedMods) {
        if (!targetScope.modules.has(nm)) {
          targetScope.modules.set(nm, compileTroveModule(st, nm, loc));
        }
      }
      return 'starter2024';
    }
    if (isStaticTroveModule(m)) {
      const trMod = compileTroveModule(st, m, loc);
      mergeModuleIntoScope(st, trMod, targetScope);
      if (m === 'essentials2024' || m === 'dcic2024') {
        for (const nm of defaultNamedMods) {
          if (!targetScope.modules.has(nm)) {
            targetScope.modules.set(nm, compileTroveModule(st, nm, loc));
          }
        }
      }
      return m;
    }
  }
  if (st.opts?.noPrelude !== true) {
    const stMod = compileTroveModule(st, 'starter2024', loc);
    mergeModuleIntoScope(st, stMod, targetScope);
    for (const nm of defaultNamedMods) {
      if (!targetScope.modules.has(nm)) {
        targetScope.modules.set(nm, compileTroveModule(st, nm, loc));
      }
    }
  }
  const { mod: ctxMod } = resolveAndCompileModule(st, useContextMod, loc);
  if (ctxMod !== 'global') {
    mergeModuleIntoScope(st, ctxMod, targetScope);
  }
  return 'starter2024';
}

export function tryWarmTrove(st: InferContext, nm: string, loc: Loc): void {
  if (!st.compilingTroveSet.has(nm)) {
    compileTroveModule(st, nm, loc);
  }
}

export function scanAndWarmAstPredeps(st: InferContext, prog: A.Program, runChecks: boolean, loc: Loc): boolean {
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
  if (needsSrcloc) tryWarmTrove(st, 'srcloc', loc);
  if (needsError) tryWarmTrove(st, 'error', loc);
  if (needsOption) tryWarmTrove(st, 'option', loc);
  if (needsLists) tryWarmTrove(st, 'lists', loc);
  if (needsDataSource) tryWarmTrove(st, 'data-source', loc);
  if (needsReactors) {
    tryWarmTrove(st, 'option', loc);
    tryWarmTrove(st, 'image', loc);
    tryWarmTrove(st, 'reactors', loc);
  }
  return hasChecks;
}

export function precompileImportDeps(st: InferContext, imports: readonly A.Import[], loc: Loc): void {
  for (const imp of imports) {
    if (A.isSInclude(imp)) {
      const { mod: m } = resolveAndCompileModule(st, imp.mod, imp.l);
      if (m === 'global') {
        tryWarmTrove(st, 'prelude', imp.l);
      }
    } else if (A.isSImport(imp)) {
      if (
        A.isSSpecialImport(imp.file) &&
        (imp.file.kind === 'resource-csv-url' || imp.file.kind === 'resource-csv-file')
      ) {
        recordDepStep(st, {
          step: 'csv-resource',
          isUrl: imp.file.kind === 'resource-csv-url',
          args: imp.file.args.slice(),
        });
        tryWarmTrove(st, 'option', imp.l);
        tryWarmTrove(st, 'lists', imp.l);
        tryWarmTrove(st, 'data-source', imp.l);
      } else {
        const { mod: m } = resolveAndCompileModule(st, imp.file, imp.l);
        if (m === 'global') {
          tryWarmTrove(st, 'prelude', imp.l);
        }
      }
    } else if (A.isSImportTypes(imp)) {
      const { mod: m } = resolveAndCompileModule(st, imp.file, imp.l);
      if (m === 'global') {
        tryWarmTrove(st, 'prelude', imp.l);
      }
    } else if (A.isSImportFields(imp)) {
      const { mod: m } = resolveAndCompileModule(st, imp.file, imp.l);
      if (m === 'global') {
        tryWarmTrove(st, 'prelude', imp.l);
      }
    }
  }
  void loc;
}

export function computeUserModuleHash(st: InferContext, source: string, runChecks: boolean): string {
  const resMap = st.opts?.resources ?? st.opts?.csvResources;
  let resPart = '';
  if (resMap) {
    const keys = Object.keys(resMap).sort();
    for (const k of keys) {
      resPart += `|${k}=${fastContentHash(resMap[k])}`;
    }
  }
  return fastContentHash(
    `${source}|chk:${runChecks}|sh:${Boolean(st.opts?.allowShadow)}|np:${Boolean(st.opts?.noPrelude)}${resPart}`
  );
}

export function compileUserModule(st: InferContext, 
  canonicalKey: string,
  uri: string,
  modBaseDir: string,
  source: string,
  errLoc: Loc
): ModuleExports {
  const sessionKey = `user:${canonicalKey}`;
  recordDepEdge(st, sessionKey);
  const existing = st.compiledUserModules.get(canonicalKey);
  if (existing !== undefined) {
    markSessionVisited(st, sessionKey);
    return existing;
  }
  if (st.compilingUserSet.has(canonicalKey)) {
    throw new StaticCompileError('cyclic-import', `Cyclic module dependency involving '${uri}'`, errLoc);
  }

  const modRunChecks = st.opts?.checkMode !== false && (st.opts?.checkAll === true || st.checksOpt === 'all');
  const curHash = computeUserModuleHash(st, source, modRunChecks);
  const cachedMod = st.session.get(sessionKey);
  if (cachedMod !== undefined) {
    if (cachedMod.contentHash === curHash) {
      const prevBaseDirQ = st.currentModuleBaseDir;
      st.currentModuleBaseDir = modBaseDir;
      try {
        const ds = cachedMod.depSpecs;
        const hdrSteps = (cachedMod as any).hdrDepSteps as readonly SerializedDepStep[] | undefined;
        if (ds !== undefined) {
          if (ds.useSpec !== undefined && !A.isSConstImport(ds.useSpec)) {
            resolveAndCompileModule(st, ds.useSpec, ds.loc);
          }
          precompileImportDeps(st, ds.imports, ds.loc);
        } else if (hdrSteps !== undefined) {
          replaySerializedDepSteps(st, hdrSteps, uri, errLoc);
        }
      } finally {
        st.currentModuleBaseDir = prevBaseDirQ;
      }
      markSessionVisited(st, sessionKey);
      st.compiledUserModules.set(canonicalKey, cachedMod.exports);
      return cachedMod.exports;
    }
    const staleIdx = st.session.indexOf(sessionKey)!;
    st.session.truncate(staleIdx);
    throw new SessionTruncatedRetry();
  }

  st.compilingUserSet.add(canonicalKey);
  const myDeps = new Set<string>();
  const myStepCollector = { steps: [] as SerializedDepStep[], enabled: true, pausedDepth: 0 };
  st.activeDepCollectors.push(myDeps);
  st.activeStepCollectors.push(myStepCollector);
  const prevBaseDir = st.currentModuleBaseDir;
  const prevRunChecks = st.currentModuleRunChecks;
  const prevContextName = st.contextName;
  const savedHasCheckLog = st.currentUnitHasCheckLog;
  st.currentModuleBaseDir = modBaseDir;
  st.currentModuleRunChecks = modRunChecks;
  st.currentUnitHasCheckLog = false;

  const userNormOptsJson = JSON.stringify({
    kind: 'user-arr',
    runChecks: modRunChecks,
    allowShadow: Boolean(st.opts?.allowShadow),
    noPrelude: Boolean(st.opts?.noPrelude),
    urlFileMode: st.opts?.urlFileMode ?? 'local-if-present',
  });
  const userSrcKey = st.activeStore
    ? computeModuleSourceKey(st.activeStore, sessionKey, source, userNormOptsJson)
    : undefined;

  let finalExports: ModuleExports;
  try {
    if (st.activeStore && userSrcKey !== undefined) {
      const hdr = tryLoadModuleHeaderFromStore(st.activeStore, sessionKey, userSrcKey, st.opts?.storeStats);
      if (hdr !== undefined) {
        myStepCollector.enabled = false;
        const csvDigests = replaySerializedDepSteps(st, hdr.depSteps, uri, errLoc);
        const depIfacePairs = collectDepIfacePairs(st, myDeps);
        const modKey = computeModuleBuildKey(userSrcKey, depIfacePairs, csvDigests);
        const loadedCm = tryLoadModuleFromStore(
          st.activeStore,
          st.session,
          sessionKey,
          uri,
          curHash,
          modKey,
          st.pendingDefs.length,
          st.adts.length,
          st.nextSkolemId,
          st.opts?.storeStats
        );
        if (loadedCm !== undefined) {
          (loadedCm as any).hdrDepSteps = hdr.depSteps;
          hydrateLoadedModuleIntoElaborator(st, loadedCm);
          st.compiledUserModules.set(canonicalKey, loadedCm.exports);
          return loadedCm.exports;
        }
        myDeps.clear();
        myStepCollector.steps.length = 0;
        myStepCollector.enabled = true;
      }
    }

    const modProg = staticSurfaceParse(source, uri);
    checkStaticModeGate(modProg, true, false);
    if (!st.opts?.skipWellFormed) {
      enforceProgramWellFormed(modProg, st.opts?.allowShadow === true);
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
    st.contextName = populateDefaultContextScope(st, modScope, modUseSpec, modProg.l);
    precompileImportDeps(st, modProg.imports, modProg.l);
    const hasChecks = scanAndWarmAstPredeps(st, modProg, st.currentModuleRunChecks, modProg.l);
    myStepCollector.enabled = false;

    const startSessionCount = st.session.modules.length;
    const modBaseAdts = st.adts.length;
    const modBaseDefs = st.pendingDefs.length;

    if (st.currentModuleRunChecks && hasChecks) {
      st.currentUnitHasCheckLog = true;
    }

    const enforceModShadow = st.opts?.allowShadow !== true;
    const { valOrigins: modValOrigins, modOrigins: modModOrigins } = seedContextOrigins(st, 
      modScope,
      st.contextName,
      modIsEss2020
    );
    const freshCsvDigests: string[] = [];
    for (const imp of modProg.imports) {
      if (
        st.activeStore &&
        A.isSImport(imp) &&
        A.isSSpecialImport(imp.file) &&
        (imp.file.kind === 'resource-csv-url' || imp.file.kind === 'resource-csv-file')
      ) {
        const { csvText } = resolveCsvResourceText(st, imp.file.kind === 'resource-csv-url', imp.file.args, uri, imp.l);
        freshCsvDigests.push(sha256Hex(csvText));
      }
      processImportStmt(st, imp, modScope, undefined, modValOrigins, modModOrigins, enforceModShadow);
    }
    if (enforceModShadow) {
      checkUserLexicalShadowing(modProg, modValOrigins);
    }

    const uvStart = st.allUVars.length;
    const kuvStart = st.allKUVars.length;
    const ruvStart = st.allRUVars.length;
    const dotStart = st.deferredDotNodes.length;
    const extStart = st.deferredExtendNodes.length;
    const blankStart = st.pendingBlankAdtFinalizers.length;

    const stmts = A.isSBlock(modProg.block) ? modProg.block.stmts : [modProg.block];
    const { iexpr: modBodyIr, ty: modBodyTy } = inferBlock(st, modProg.l, stmts, [], modScope, 0, true, localDefs);

    resolveModuleDeferredDotsAndBlankAdts(st, dotStart, blankStart, extStart);
    const postExportDotStart = st.deferredDotNodes.length;
    const postExportExtStart = st.deferredExtendNodes.length;
    const postExportBlankStart = st.pendingBlankAdtFinalizers.length;
    finalExports = computeUserModuleExports(st, modProg, modScope, localDefs);
    resolveModuleDeferredDotsAndBlankAdts(st, postExportDotStart, postExportBlankStart, postExportExtStart);
    closeModuleInternalUVars(st, uvStart, kuvStart, ruvStart, modBodyTy);

    if (st.session.modules.length !== startSessionCount) {
      throw new Error(`Interleaved module compilation inside user module '${uri}'`);
    }

    const unit = finalizeModuleUnit(st, uri, modBaseAdts, modBaseDefs, modBodyIr, modBodyTy, false, modProg.l);
    const newCm: SessionCachedModule = {
      key: sessionKey,
      contentHash: curHash,
      unit,
      exports: finalExports,
      adtMetas: st.adts.slice(modBaseAdts),
      slotSigs: extractSessionSlotSigs(st, modBaseDefs),
      maxSkolemId: st.nextSkolemId,
      depKeys: Array.from(myDeps),
      hasCheckLog: st.currentUnitHasCheckLog,
      depSpecs: {
        useSpec: modUseSpec,
        imports: modProg.imports,
        loc: modProg.l,
      },
      wasmRegistered: false,
    };
    st.session.push(newCm);
    st.visitedSessionKeys.add(sessionKey);
    ensureModuleSymbolsAndHash(st.session, newCm);
    if (st.activeStore && userSrcKey !== undefined) {
      const depIfacePairs = collectDepIfacePairs(st, myDeps);
      const modKey = computeModuleBuildKey(userSrcKey, depIfacePairs, freshCsvDigests);
      saveModuleHeaderToStore(st.activeStore, sessionKey, userSrcKey, myStepCollector.steps);
      saveModuleToStore(st.activeStore, st.session, newCm, modKey, st.opts?.storeStats);
    }
  } finally {
    st.activeStepCollectors.pop();
    st.activeDepCollectors.pop();
    st.currentModuleBaseDir = prevBaseDir;
    st.currentModuleRunChecks = prevRunChecks;
    st.contextName = prevContextName;
    st.currentUnitHasCheckLog = savedHasCheckLog;
    st.compilingUserSet.delete(canonicalKey);
  }

  st.compiledUserModules.set(canonicalKey, finalExports);
  return finalExports;
}

export function compileJsFileModule(st: InferContext, 
  canonicalKey: string,
  uri: string,
  modBaseDir: string,
  source: string,
  builtinJsName: string | undefined,
  errLoc: Loc
): ModuleExports {
  const isBuiltinJs = builtinJsName !== undefined;
  const sessionKey = isBuiltinJs ? `trove-js:${builtinJsName}` : `user:${canonicalKey}`;
  recordDepEdge(st, sessionKey);
  if (isBuiltinJs) {
    const existingBuiltin = st.compiledJsTroveModules.get(builtinJsName);
    if (existingBuiltin !== undefined) {
      markSessionVisited(st, sessionKey);
      return existingBuiltin;
    }
    if (st.compilingJsTroveSet.has(builtinJsName)) {
      throw new StaticCompileError('cyclic-import', `Cyclic JS module dependency involving '${uri}'`, errLoc);
    }
  } else {
    const existingUser = st.compiledUserModules.get(canonicalKey);
    if (existingUser !== undefined) {
      markSessionVisited(st, sessionKey);
      return existingUser;
    }
    if (st.compilingUserSet.has(canonicalKey)) {
      throw new StaticCompileError('cyclic-import', `Cyclic JS module dependency involving '${uri}'`, errLoc);
    }
  }

  const curHash = isBuiltinJs ? fastContentHash(source) : computeUserModuleHash(st, source, false);
  const cachedMod = st.session.get(sessionKey);
  if (cachedMod !== undefined) {
    if (cachedMod.contentHash === curHash) {
      const hdrSteps = (cachedMod as any).hdrDepSteps as readonly SerializedDepStep[] | undefined;
      if (!isBuiltinJs && cachedMod.jsDepSpecs !== undefined) {
        const prevBaseDirQ = st.currentModuleBaseDir;
        st.currentModuleBaseDir = modBaseDir;
        try {
          for (const depSpec of cachedMod.jsDepSpecs) {
            resolveAndCompileModule(st, depSpec, errLoc);
          }
        } finally {
          st.currentModuleBaseDir = prevBaseDirQ;
        }
      } else if (!isBuiltinJs && hdrSteps !== undefined) {
        const prevBaseDirQ = st.currentModuleBaseDir;
        st.currentModuleBaseDir = modBaseDir;
        try {
          replaySerializedDepSteps(st, hdrSteps, uri, errLoc);
        } finally {
          st.currentModuleBaseDir = prevBaseDirQ;
        }
      }
      markSessionVisited(st, sessionKey);
      if (isBuiltinJs) {
        st.compiledJsTroveModules.set(builtinJsName, cachedMod.exports);
      } else {
        st.compiledUserModules.set(canonicalKey, cachedMod.exports);
      }
      return cachedMod.exports;
    }
    const staleIdx = st.session.indexOf(sessionKey)!;
    st.session.truncate(staleIdx);
    throw new SessionTruncatedRetry();
  }

  if (isBuiltinJs) {
    st.compilingJsTroveSet.add(builtinJsName);
  } else {
    st.compilingUserSet.add(canonicalKey);
  }
  const myDeps = new Set<string>();
  const myStepCollector = { steps: [] as SerializedDepStep[], enabled: true, pausedDepth: 0 };
  st.activeDepCollectors.push(myDeps);
  st.activeStepCollectors.push(myStepCollector);
  const prevBaseDir = st.currentModuleBaseDir;
  const prevRunChecks = st.currentModuleRunChecks;
  st.currentModuleBaseDir = modBaseDir;
  st.currentModuleRunChecks = false;

  const jsNormOptsJson = JSON.stringify({
    kind: isBuiltinJs ? 'trove-js' : 'user-js',
    name: isBuiltinJs ? builtinJsName : undefined,
    urlFileMode: isBuiltinJs ? undefined : st.opts?.urlFileMode ?? 'local-if-present',
  });
  const jsSrcKey = st.activeStore ? computeModuleSourceKey(st.activeStore, sessionKey, source, jsNormOptsJson) : undefined;

  let finalExports: ModuleExports;
  try {
    if (st.activeStore && jsSrcKey !== undefined) {
      const hdr = tryLoadModuleHeaderFromStore(st.activeStore, sessionKey, jsSrcKey, st.opts?.storeStats);
      if (hdr !== undefined) {
        myStepCollector.enabled = false;
        replaySerializedDepSteps(st, hdr.depSteps, uri, errLoc);
        const depIfacePairs = collectDepIfacePairs(st, myDeps);
        const modKey = computeModuleBuildKey(jsSrcKey, depIfacePairs);
        const loadedCm = tryLoadModuleFromStore(
          st.activeStore,
          st.session,
          sessionKey,
          uri,
          curHash,
          modKey,
          st.pendingDefs.length,
          st.adts.length,
          st.nextSkolemId,
          st.opts?.storeStats
        );
        if (loadedCm !== undefined) {
          (loadedCm as any).hdrDepSteps = hdr.depSteps;
          hydrateLoadedModuleIntoElaborator(st, loadedCm);
          if (isBuiltinJs) {
            st.compiledJsTroveModules.set(builtinJsName, loadedCm.exports);
          } else {
            st.compiledUserModules.set(canonicalKey, loadedCm.exports);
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
      const { mod: depMod } = resolveAndCompileModule(st, impSpec, errLoc);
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
        const { mod: depMod } = resolveAndCompileModule(st, impSpec, errLoc);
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
    if (!isBuiltinJs && !st.compilingTroveSet.has('prelude')) {
      populateDefaultContextScope(st, pyretAnnScope, undefined, errLoc);
    }
    if (!st.compilingTroveSet.has('lists')) compileTroveModule(st, 'lists', errLoc);
    if (!st.compilingTroveSet.has('option')) compileTroveModule(st, 'option', errLoc);
    if (!st.compilingTroveSet.has('either')) compileTroveModule(st, 'either', errLoc);
    myStepCollector.enabled = false;
    for (const [rk, rm] of reqModules) {
      pyretAnnScope.modules.set(rk, rm);
    }

    const startSessionCount = st.session.modules.length;
    const modBaseAdts = st.adts.length;
    const modBaseDefs = st.pendingDefs.length;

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
      const adtId = st.adts.length;
      st.adts.push({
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
        return instantiateTypeAlias(st, tb, argTys.length > 0 ? argTys : undefined, false, 0, errLoc);
      }
      const meta = st.adts[tb.adtId];
      if (argTys.length !== meta.paramIds.length) {
        throw new StaticTypeError(
          `FFI type '${tName}' expects ${meta.paramIds.length} type argument(s), got ${argTys.length}`,
          errLoc
        );
      }
      return makeAdtITy(st, tb.adtId, argTys);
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
          const pid = freshSkolemId(st);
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
      let res = resolveAnn(st, parsedAnn, scopedEnv, 0, [], false, false);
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
            const listAdtId = ensureListAdtId(st, errLoc);
            return makeAdtITy(st, listAdtId, [elaborateFfiSpec(d.elem, tvarEnv)]);
          }
          case 'option': {
            const optAdtId = ensureOptionAdtId(st, errLoc);
            return makeAdtITy(st, optAdtId, [elaborateFfiSpec(d.elem, tvarEnv)]);
          }
          case 'either': {
            const eitherMod = st.compiledTroveModules.get('either') ?? compileTroveModule(st, 'either', errLoc);
            const eitherAdtId = eitherMod.adts.get('Either')!;
            return makeAdtITy(st, eitherAdtId, [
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
              const pid = freshSkolemId(st);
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
            return makeAdtITy(st, adtId, []);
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
            const pid = freshSkolemId(st);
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
          return makeAdtITy(st, ensureListAdtId(st, errLoc), [elaborateFfiSpec(spec[1], tvarEnv)]);
        }
        if (tag === 'Option' && spec.length === 2) {
          return makeAdtITy(st, ensureOptionAdtId(st, errLoc), [elaborateFfiSpec(spec[1], tvarEnv)]);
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
            return makeAdtITy(st, adtId, []);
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
      const defIdx = st.pendingDefs.length;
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
        st.pendingDefs.push({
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
        st.pendingDefs.push({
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

    if (st.session.modules.length !== startSessionCount) {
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

    const baseUnit = finalizeModuleUnit(st, 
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
      adtMetas: st.adts.slice(modBaseAdts),
      slotSigs: extractSessionSlotSigs(st, modBaseDefs),
      maxSkolemId: st.nextSkolemId,
      depKeys: Array.from(myDeps),
      jsDepSpecs,
      wasmRegistered: false,
    };
    st.session.push(newJsCm);
    st.visitedSessionKeys.add(sessionKey);
    ensureModuleSymbolsAndHash(st.session, newJsCm);
    if (st.activeStore && jsSrcKey !== undefined) {
      const depIfacePairs = collectDepIfacePairs(st, myDeps);
      const modKey = computeModuleBuildKey(jsSrcKey, depIfacePairs);
      saveModuleHeaderToStore(st.activeStore, sessionKey, jsSrcKey, myStepCollector.steps);
      saveModuleToStore(st.activeStore, st.session, newJsCm, modKey, st.opts?.storeStats);
    }
  } finally {
    st.activeStepCollectors.pop();
    st.activeDepCollectors.pop();
    st.currentModuleBaseDir = prevBaseDir;
    st.currentModuleRunChecks = prevRunChecks;
    if (isBuiltinJs) {
      st.compilingJsTroveSet.delete(builtinJsName);
    } else {
      st.compilingUserSet.delete(canonicalKey);
    }
  }

  if (isBuiltinJs) {
    st.compiledJsTroveModules.set(builtinJsName, finalExports);
  } else {
    st.compiledUserModules.set(canonicalKey, finalExports);
  }
  return finalExports;
}

export function compileTroveModule(st: InferContext, modName: string, errLoc: Loc): ModuleExports {
  if (!isStaticTroveModule(modName)) {
    throw new StaticTypeError(`Unknown module '${modName}'`, errLoc);
  }
  const sessionKey = `trove:${modName}`;
  recordDepStep(st, { step: 'trove', modName });
  recordDepEdge(st, sessionKey);
  const existing = st.compiledTroveModules.get(modName);
  if (existing !== undefined) {
    markSessionVisited(st, sessionKey);
    return existing;
  }
  const cachedTrove = st.session.get(sessionKey);
  if (cachedTrove !== undefined) {
    markSessionVisited(st, sessionKey);
    st.compiledTroveModules.set(modName, cachedTrove.exports);
    return cachedTrove.exports;
  }
  if (st.compilingTroveSet.has(modName)) {
    throw new StaticTypeError(`Cyclic static-trove module dependency involving '${modName}'`, errLoc);
  }
  st.compilingTroveSet.add(modName);
  const myDeps = new Set<string>();
  const myStepCollector = { steps: [] as SerializedDepStep[], enabled: true, pausedDepth: 0 };
  st.activeDepCollectors.push(myDeps);
  st.activeStepCollectors.push(myStepCollector);
  const prevBaseDir = st.currentModuleBaseDir;
  const prevRunChecks = st.currentModuleRunChecks;
  const prevContextName = st.contextName;
  const savedHasCheckLog = st.currentUnitHasCheckLog;
  st.currentModuleBaseDir = 'builtin-trove://';
  st.currentModuleRunChecks = false;
  st.contextName = 'trove';
  st.currentUnitHasCheckLog = false;

  const rawSrc = getStaticTroveSource(modName) ?? '';
  const curTroveHash = fastContentHash(rawSrc);
  const troveSrcKey = st.activeStore
    ? computeModuleSourceKey(st.activeStore, sessionKey, rawSrc, JSON.stringify({ kind: 'trove', modName }))
    : undefined;

  let modExports: ModuleExports;
  try {
    if (st.activeStore && troveSrcKey !== undefined) {
      const hdr = tryLoadModuleHeaderFromStore(st.activeStore, sessionKey, troveSrcKey, st.opts?.storeStats);
      if (hdr !== undefined) {
        myStepCollector.enabled = false;
        replaySerializedDepSteps(st, hdr.depSteps, `builtin://${modName}`, errLoc);
        const depIfacePairs = collectDepIfacePairs(st, myDeps);
        const modKey = computeModuleBuildKey(troveSrcKey, depIfacePairs);
        const loadedCm = tryLoadModuleFromStore(
          st.activeStore,
          st.session,
          sessionKey,
          `builtin://${modName}`,
          curTroveHash,
          modKey,
          st.pendingDefs.length,
          st.adts.length,
          st.nextSkolemId,
          st.opts?.storeStats
        );
        if (loadedCm !== undefined) {
          (loadedCm as any).hdrDepSteps = hdr.depSteps;
          hydrateLoadedModuleIntoElaborator(st, loadedCm);
          st.compiledTroveModules.set(modName, loadedCm.exports);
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

    precompileImportDeps(st, modProg.imports, modProg.l);
    scanAndWarmAstPredeps(st, modProg, false, modProg.l);
    myStepCollector.enabled = false;

    const startSessionCount = st.session.modules.length;
    const modBaseAdts = st.adts.length;
    const modBaseDefs = st.pendingDefs.length;
    const uvStart = st.allUVars.length;
    const kuvStart = st.allKUVars.length;
    const ruvStart = st.allRUVars.length;
    const dotStart = st.deferredDotNodes.length;
    const extStart = st.deferredExtendNodes.length;
    const blankStart = st.pendingBlankAdtFinalizers.length;

    for (const imp of modProg.imports) {
      processImportStmt(st, imp, modScope, undefined);
    }
    const stmts = A.isSBlock(modProg.block) ? modProg.block.stmts : [modProg.block];
    const { iexpr: modBodyIr, ty: modBodyTy } = inferBlock(st, modProg.l, stmts, [], modScope, 0, true, localDefs);
    resolveModuleDeferredDotsAndBlankAdts(st, dotStart, blankStart, extStart);
    const postExportDotStart = st.deferredDotNodes.length;
    const postExportExtStart = st.deferredExtendNodes.length;
    const postExportBlankStart = st.pendingBlankAdtFinalizers.length;
    modExports = computeUserModuleExports(st, modProg, modScope, localDefs);
    resolveModuleDeferredDotsAndBlankAdts(st, postExportDotStart, postExportBlankStart, postExportExtStart);

    closeModuleInternalUVars(st, uvStart, kuvStart, ruvStart, modBodyTy);

    if (st.session.modules.length !== startSessionCount) {
      throw new Error(`Interleaved module compilation inside static-trove module '${modName}'`);
    }

    const unit = finalizeModuleUnit(st, 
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
      adtMetas: st.adts.slice(modBaseAdts),
      slotSigs: extractSessionSlotSigs(st, modBaseDefs),
      maxSkolemId: st.nextSkolemId,
      depKeys: Array.from(myDeps),
      wasmRegistered: false,
    };
    st.session.push(newTroveCm);
    st.visitedSessionKeys.add(sessionKey);
    ensureModuleSymbolsAndHash(st.session, newTroveCm);
    if (st.activeStore && troveSrcKey !== undefined) {
      const depIfacePairs = collectDepIfacePairs(st, myDeps);
      const modKey = computeModuleBuildKey(troveSrcKey, depIfacePairs);
      saveModuleHeaderToStore(st.activeStore, sessionKey, troveSrcKey, myStepCollector.steps);
      saveModuleToStore(st.activeStore, st.session, newTroveCm, modKey, st.opts?.storeStats);
    }
  } finally {
    st.activeStepCollectors.pop();
    st.activeDepCollectors.pop();
    st.currentModuleBaseDir = prevBaseDir;
    st.currentModuleRunChecks = prevRunChecks;
    st.contextName = prevContextName;
    st.currentUnitHasCheckLog = savedHasCheckLog;
    st.compilingTroveSet.delete(modName);
  }
  st.compiledTroveModules.set(modName, modExports);
  return modExports;
}
