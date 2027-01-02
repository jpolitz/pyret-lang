import * as A from '../ast';
import { describeTypeBinding } from './infer-ann';
import { inferBlock } from './infer-block';
import { InferContext, markSessionVisited } from './infer-context';
import {
  computeUserModuleExports,
  populateDefaultContextScope,
  precompileImportDeps,
  processImportStmt,
  resolveCsvResourceText,
  sanitizeExportedValRef,
  scanAndWarmAstPredeps,
  seedContextOrigins,
} from './infer-modules';
import { rekeyScopedTopValues, resolveStaticScope } from './infer-scope';
import { isInternalScopeName, surfaceScopeName, surfaceScopeNamesInText } from './scope-names';
import { astCacheKey } from './module-loader';
import {
  EMPTY_ZONK_STACKS,
  ExtractedCoreVc,
  ExtractedCoreVcsResult,
  GlobalValRef,
  InferOptions,
  InferResultMeta,
  LegacyCompatIr,
  ModuleExports,
  PolyScheme,
  ReplScopeState,
  ScopeEnv,
  SessionCachedModule,
  SessionTruncatedRetry,
  StaticModuleSession,
  TypeBinding,
  ValueOriginInfo,
  VcSolverContext,
  fastContentHash,
  getDefaultModuleSession,
  ityContainsRefine,
  parseStaticSurface,
  pushBindersToZonkStacks,
} from './infer-types';
import {
  buildFormatUnionAliasesForTypes,
  closeModuleInternalUVars,
  formatPolySchemeForUser,
  resolveModuleDeferredDotsAndBlankAdts,
  zonkTy,
} from './infer-unify';
import { extractSessionSlotSigs, finalizeModuleUnit } from './infer-zonk';
import {
  buildCanonicalVcSolverContext,
  finalizeAndApplyLeanVcs,
  serializeVerifiedVcsKey,
} from './lean-vc';
import {
  AdtDecl,
  CoreModuleDAG,
  CoreModuleUnit,
  Ty,
  tyStr,
} from './ir';
import {
  computeModuleBuildKey,
  computeModuleSourceKey,
  ensureModuleSymbolsAndHash,
  saveLeafToStore,
  sha256Hex,
  tryLoadLeafFromStore,
} from './module-store';
import { SurfaceUnionAlias, formatSurfaceTy, wrapPolyBinders } from './types';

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
} from './types';

export {
  AdtMeta,
  AdtMethodInfo,
  ExtractedCoreVc,
  ExtractedCoreVcsResult,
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
  InferOptions,
  InferResultMeta,
  LegacyCompatIr,
  ModuleExports,
  PolyScheme,
  RecordedAsCast,
  RefineMeta,
  RefineValParam,
  ReplScopeState,
  ReplTurnOptions,
  SessionCachedModule,
  SessionSlotSig,
  StaticModuleSession,
  TypeBinding,
  ValueOriginInfo,
  VcSolverContext,
  VcSolverDecision,
  VcSolverFn,
  deref,
  derefKey,
  freshClonedMuParamId,
  getDefaultModuleSession,
  hasStaticUseHeaderInSource,
  mkExactNumVal,
  normalizeISchema,
  parseStaticSurface,
  resetDefaultModuleSession,
  ityRefine,
} from './infer-types';

export function inferProgram(program: A.Program, opts?: InferOptions): LegacyCompatIr {
  return inferProgramWithMeta(program, opts).program;
}

export function inferProgramWithMeta(program: A.Program, opts?: InferOptions): InferResultMeta {
  const session =
    opts?.session === null ? new StaticModuleSession() : (opts?.session ?? getDefaultModuleSession());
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
  const st = new InferContext(program, opts, session);
  const rootScope: ScopeEnv = {
    values: new Map(),
    types: new Map(),
    typeParams: new Map(),
    modules: new Map(),
  };
  let rootAdts = new Map<string, number>();
  const priorRepl = st.opts?.replTurn?.priorScope;
  if (st.opts?.replTurn) {
    for (let i = 0; i < st.session.modules.length; i++) {
      const cm = st.session.modules[i];
      markSessionVisited(st, cm.key);
      if (cm.key.startsWith('user:')) {
        st.compiledUserModules.set(cm.key.slice('user:'.length), cm.exports);
      }
    }
  }
  if (priorRepl) {
    for (const [k, v] of priorRepl.values) rootScope.values.set(k, v as GlobalValRef);
    for (const [k, t] of priorRepl.types) rootScope.types.set(k, t as TypeBinding);
    for (const [k, a] of priorRepl.adts) rootAdts.set(k, a);
    for (const [k, m] of priorRepl.modules) rootScope.modules.set(k, m as ModuleExports);
  } else {
    st.contextName = populateDefaultContextScope(st, rootScope, st.program._use?.mod, st.program.l);
  }
  precompileImportDeps(st, st.program.imports, st.program.l);
  const mainHasChecks = scanAndWarmAstPredeps(st, program, st.currentModuleRunChecks, st.program.l);
  for (let i = 0; i < st.session.modules.length; i++) {
    const cm = st.session.modules[i];
    if (!st.visitedSessionKeys.has(cm.key)) {
      st.session.truncate(i);
      throw new SessionTruncatedRetry();
    }
  }
  const leafStartSessionCount = st.session.modules.length;
  const leafBaseAdts = st.adts.length;
  const leafBaseRefines = st.refines.length;
  const leafBaseDefs = st.pendingDefs.length;
  st.currentUnitHasCheckLog = false;
  const leafUri = st.opts?.uri ?? 'interactions';
  let leafBuildKey: string | undefined = undefined;
  const hasVerifiedVcsOpt = serializeVerifiedVcsKey(st.opts?.verifiedVcs).length > 0;
  if (
    st.activeStore &&
    !st.opts?.replTurn &&
    !st.opts?.queryTailType &&
    !hasVerifiedVcsOpt &&
    typeof st.opts?.vcSolver !== 'function' &&
    typeof st.opts?.rawSource === 'string'
  ) {
    const leafNormOpts = JSON.stringify({
      kind: 'leaf',
      uri: leafUri,
      runChecks: st.currentModuleRunChecks,
      checks: st.checksOpt,
      allowShadow: Boolean(st.opts?.allowShadow),
      noPrelude: Boolean(st.opts?.noPrelude),
      emitTopLevelOutputs: Boolean(st.opts?.emitTopLevelOutputs),
      urlFileMode: st.opts?.urlFileMode ?? 'local-if-present',
      verifiedVcs: serializeVerifiedVcsKey(st.opts?.verifiedVcs),
    });
    const leafSrcKey = computeModuleSourceKey(st.activeStore, 'leaf', st.opts.rawSource, leafNormOpts);
    const leafDepPairs: [string, string][] = st.session.modules.map((cm) => [
      cm.key,
      ensureModuleSymbolsAndHash(st.session, cm).ifaceHash,
    ]);
    const leafCsvDigests: string[] = [];
    for (const imp of st.program.imports) {
      if (
        A.isSImport(imp) &&
        A.isSSpecialImport(imp.file) &&
        (imp.file.kind === 'resource-csv-url' || imp.file.kind === 'resource-csv-file')
      ) {
        const { csvText } = resolveCsvResourceText(st, imp.file.kind === 'resource-csv-url', imp.file.args, leafUri, imp.l);
        leafCsvDigests.push(sha256Hex(csvText));
      }
    }
    leafBuildKey = computeModuleBuildKey(leafSrcKey, leafDepPairs, leafCsvDigests);
    const cachedLeaf = tryLoadLeafFromStore(
      st.activeStore,
      st.session,
      leafUri,
      leafBuildKey,
      leafBaseDefs,
      leafBaseAdts
    );
    if (cachedLeaf !== undefined) {
      const cachedDag: CoreModuleDAG = {
        modules: st.session.modules.map((cm) => cm.unit),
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
        st.session.modules.some((m) => Boolean(m.hasCheckLog));
      return {
        dag: cachedDag,
        session: st.session,
        program: cachedCompatIr,
        hasCheckLog: hasChk,
      };
    }
  }
  if (st.currentModuleRunChecks && mainHasChecks) {
    st.currentUnitHasCheckLog = true;
  }
  const mainLocalDefs: ModuleExports = {
    values: new Map(),
    types: new Map(),
    adts: new Map(),
    modules: new Map(),
  };
  const enforceMainShadow = st.opts?.allowShadow !== true;
  let rootValOrigins: Map<string, ValueOriginInfo>;
  let rootModOrigins: Map<string, ValueOriginInfo>;
  if (priorRepl) {
    rootValOrigins = new Map(priorRepl.valOrigins);
    rootModOrigins = new Map(priorRepl.modOrigins);
  } else {
    const seeded = seedContextOrigins(st, rootScope, st.contextName);
    rootValOrigins = seeded.valOrigins;
    rootModOrigins = seeded.modOrigins;
  }
  for (const imp of st.program.imports) {
    processImportStmt(st, imp, rootScope, undefined, rootValOrigins, rootModOrigins, enforceMainShadow);
  }
  const mainScopeRes = resolveStaticScope(st.program, rootValOrigins, enforceMainShadow);
  st.program = mainScopeRes.program;
  const postTopValOrigins = enforceMainShadow ? mainScopeRes.postTopValOrigins : rootValOrigins;
  const mainUvStart = st.allUVars.length;
  const mainKuvStart = st.allKUVars.length;
  const mainRuvStart = st.allRUVars.length;
  const mainDotStart = st.deferredDotNodes.length;
  const mainExtStart = st.deferredExtendNodes.length;
  const mainBlankStart = st.pendingBlankAdtFinalizers.length;
  const topBlock = A.isSBlock(st.program.block) ? st.program.block.stmts : [st.program.block];
  st.activeFormatTypesMap = rootScope.types;
  const { iexpr: rawMainIExpr, ty: mainITy } = inferBlock(st, 
    st.program.l,
    topBlock,
    [],
    rootScope,
    0,
    true,
    mainLocalDefs,
    undefined,
    Boolean(st.opts?.emitTopLevelOutputs),
    Boolean(st.opts?.queryTailType)
  );
  resolveModuleDeferredDotsAndBlankAdts(st, mainDotStart, mainBlankStart, mainExtStart);
  const postMainExportDotStart = st.deferredDotNodes.length;
  const postMainExportExtStart = st.deferredExtendNodes.length;
  const postMainExportBlankStart = st.pendingBlankAdtFinalizers.length;
  rekeyScopedTopValues(mainLocalDefs.values, mainScopeRes.topInternalBySurface);
  computeUserModuleExports(st, st.program, rootScope, mainLocalDefs);
  resolveModuleDeferredDotsAndBlankAdts(st, postMainExportDotStart, postMainExportBlankStart, postMainExportExtStart);
  closeModuleInternalUVars(st, mainUvStart, mainKuvStart, mainRuvStart, mainITy);
  if (st.session.modules.length !== leafStartSessionCount) {
    throw new Error('Interleaved module compilation during leaf elaboration');
  }
  const rawLeafUnit = finalizeModuleUnit(st, 
    leafUri,
    leafBaseAdts,
    leafBaseRefines,
    leafBaseDefs,
    rawMainIExpr,
    mainITy,
    true,
    st.program.l
  );
  const depUnits = st.session.modules.map((cm) => cm.unit);
  const leafUnit = finalizeAndApplyLeanVcs(st, depUnits, rawLeafUnit);
  const unelidedDag: CoreModuleDAG | undefined =
    leafUnit !== rawLeafUnit
      ? {
          modules: depUnits,
          leaf: rawLeafUnit,
        }
      : undefined;
  if (
    st.activeStore &&
    leafBuildKey !== undefined &&
    !hasVerifiedVcsOpt &&
    typeof st.opts?.vcSolver !== 'function' &&
    unelidedDag === undefined
  ) {
    saveLeafToStore(
      st.activeStore,
      st.session,
      leafUri,
      leafBuildKey,
      leafUnit,
      st.currentUnitHasCheckLog
    );
  }
  const dag: CoreModuleDAG = {
    modules: depUnits,
    leaf: leafUnit,
  };
  const compatIr: LegacyCompatIr = {
    modules: dag.modules,
    leaf: dag.leaf,
    main: leafUnit.main!,
    mainTy: leafUnit.mainTy!,
  };
  let queriedTy: Ty | undefined = undefined;
  if (st.queryState.scheme !== undefined) {
    const { cBinders, innerStacks } = pushBindersToZonkStacks(st.queryState.scheme.binders, EMPTY_ZONK_STACKS);
    let qBody = zonkTy(st.queryState.scheme.bodyTy, innerStacks, st);
    if (cBinders.length === 0 && qBody.tag === 'sing-str' && qBody.key.tag === 'lit') {
      qBody = tyStr;
    }
    queriedTy = wrapPolyBinders(cBinders, qBody);
  }
  const allAdts: AdtDecl[] | undefined = st.opts?.queryTailType
    ? st.adts.map((am) => ({ name: am.name, variances: am.variances, variants: am.variants }))
    : undefined;
  const allRefines = st.opts?.queryTailType
    ? st.refines.map((rm) => ({ name: rm.name, ...(rm.isInlinePred ? { isInlinePred: true } : {}) }))
    : undefined;
  const combinedEndTypes = new Map<string, TypeBinding>([...rootScope.types, ...mainLocalDefs.types]);
  st.activeFormatTypesMap = combinedEndTypes;
  const unionAliases: SurfaceUnionAlias[] | undefined =
    st.opts?.queryTailType || st.opts?.replTurn ? buildFormatUnionAliasesForTypes(st, combinedEndTypes) : undefined;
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
  if (st.opts?.replTurn) {
    const turnUri = st.opts.uri ?? st.opts.replTurn.turnKey;
    const nextValues = new Map([...rootScope.values].filter(([k]) => !isInternalScopeName(k)));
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
      const sv = sanitizeExportedValRef(v, k, st.program.l);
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
      contextName: st.contextName,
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
      baseRefines: leafUnit.baseRefines,
      baseDefs: leafUnit.baseDefs,
      adts: leafUnit.adts,
      refines: leafUnit.refines,
      decls: leafUnit.decls,
      ...(leafUnit.jsAdtHooks ? { jsAdtHooks: leafUnit.jsAdtHooks } : {}),
    };
    replCacheEntry = {
      key: `repl:${st.opts.replTurn.turnKey}`,
      contentHash: fastContentHash(turnUri),
      unit: replModUnit,
      exports: turnExports,
      adtMetas: st.adts.slice(leafBaseAdts),
      baseRefines: leafBaseRefines,
      refineMetas: st.refines.slice(leafBaseRefines),
      slotSigs: extractSessionSlotSigs(st, leafBaseDefs),
      maxSkolemId: st.nextSkolemId,
      depKeys: [],
      hasCheckLog: st.currentUnitHasCheckLog,
      wasmRegistered: false,
    };

    const topFunNames = new Set<string>();
    for (const topStmt of topBlock) {
      if (A.isSFun(topStmt)) topFunNames.add(surfaceScopeName(topStmt.name));
    }
    const adtHelperDefs = new Set<number>();
    for (const am of replCacheEntry.adtMetas) {
      if (am.isAdtDefIdx >= 0) adtHelperDefs.add(am.isAdtDefIdx);
      for (const c of am.variantCtorDefIdxs) adtHelperDefs.add(c);
      for (const p of am.variantPredDefIdxs) adtHelperDefs.add(p);
      for (const m of am.methods.values()) adtHelperDefs.add(m.defIdx);
    }
    if (replCacheEntry.refineMetas) {
      for (const rm of replCacheEntry.refineMetas) {
        if (rm.predDefIdx >= 0) adtHelperDefs.add(rm.predDefIdx);
      }
    }
    const allAdtsForFmt: AdtDecl[] = st.adts.map((am) => ({
      name: am.name,
      variances: am.variances,
      variants: am.variants,
    }));
    replDefinedFunctions = [];
    replDefinedBindingTypes = new Map();
    for (const [bName, vRef] of turnExports.values) {
      if (vRef.kind === 'internal-prim') continue;
      if (bName.startsWith('$') || bName.startsWith('__')) continue;
      if (adtHelperDefs.has(vRef.defIdx)) continue;
      const localSlotIdx = vRef.defIdx - leafBaseDefs;
      const vScheme: PolyScheme =
        localSlotIdx >= 0 && localSlotIdx < replCacheEntry.slotSigs.length
          ? (vRef.kind === 'topref'
              ? { binders: [], bodyTy: vRef.elemTy }
              : replCacheEntry.slotSigs[localSlotIdx].scheme)
          : vRef.kind === 'def'
            ? vRef.scheme
            : vRef.kind === 'val'
              ? vRef.scheme ?? { binders: [], bodyTy: vRef.ty }
              : { binders: [], bodyTy: vRef.elemTy };
      let rawTy: Ty;
      if (localSlotIdx >= 0 && localSlotIdx < replCacheEntry.slotSigs.length) {
        const sig = replCacheEntry.slotSigs[localSlotIdx];
        rawTy = vRef.kind === 'topref' && sig.closedTy.tag === 'ref' ? sig.closedTy.ty : sig.closedTy;
      } else {
        const { cBinders, innerStacks } = pushBindersToZonkStacks(vScheme.binders, EMPTY_ZONK_STACKS);
        rawTy = wrapPolyBinders(cBinders, zonkTy(vScheme.bodyTy, innerStacks, st));
      }
      const hasRefInScheme = ityContainsRefine(vScheme.bodyTy);
      const refFmtText = hasRefInScheme ? formatPolySchemeForUser(st, vScheme) : undefined;
      const fmt = {
        typeText:
          refFmtText !== undefined ? surfaceScopeNamesInText(refFmtText) :
          formatSurfaceTy(rawTy, allAdtsForFmt, {
            multiline: false,
            botAsWildcard: true,
            unionAliases,
          }),
        multilineTypeText:
          refFmtText !== undefined ? surfaceScopeNamesInText(refFmtText) :
          formatSurfaceTy(rawTy, allAdtsForFmt, {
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
        defText: describeTypeBinding(st, tName, tb),
      });
    }
  }
  const anyHasCheckLog =
    st.currentUnitHasCheckLog ||
    st.session.modules.some((m) => Boolean(m.hasCheckLog));
  return {
    dag,
    unelidedDag,
    session: st.session,
    program: compatIr,
    hasCheckLog: anyHasCheckLog,
    queriedTy,
    queriedTypeDef: st.queryState.typeDef,
    allAdts,
    allRefines,
    unionAliases,
    replNextScope,
    replTurnExports,
    replCacheEntry,
    replDefinedFunctions,
    replDefinedBindingTypes,
    replDefinedTypes,
    recordedAsCasts: st.recordedAsCasts,
  };
}

export function elaborateSourceWithMeta(src: string, opts?: InferOptions): InferResultMeta {
  const uri = opts?.uri ?? 'interactions';
  const cached = opts?.parsedAstCache?.get(astCacheKey(uri, src));
  const prog = cached ?? parseStaticSurface(src, uri);
  return inferProgramWithMeta(prog, opts?.rawSource !== undefined ? opts : { ...opts, rawSource: src });
}

export function elaborateSource(src: string, opts?: InferOptions): LegacyCompatIr {
  return elaborateSourceWithMeta(src, opts).program;
}

export function extractCoreVcs(src: string, opts?: InferOptions): ExtractedCoreVcsResult {
  let capturedVcs: readonly ExtractedCoreVc[] = [];
  let capturedCtx: VcSolverContext | undefined = undefined;
  const meta = elaborateSourceWithMeta(src, {
    ...opts,
    vcSolver: (vcs, ctx) => {
      capturedVcs = vcs;
      capturedCtx = ctx;
      return undefined;
    },
  });
  return {
    vcs: capturedVcs,
    context: capturedCtx ?? buildCanonicalVcSolverContext(meta.dag.modules, meta.dag.leaf),
    recordedAsCasts: meta.recordedAsCasts ?? [],
  };
}
