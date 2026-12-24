import * as A from '../ast';
import { Loc } from '../srcloc';
import { StaticCompileError } from './errors';
import * as ffiMod from './ffi';
import { FfiImportOrigin, FfiTypeDesc, isFfiTypeDesc } from './ffi';

export interface NormalizedJsRequire {
  readonly key: string;
  readonly origin: FfiImportOrigin;
}

export interface LoadedJsModuleDescriptor {
  readonly format: 'modern' | 'legacy';
  readonly requires: readonly NormalizedJsRequire[];
  readonly importedTypeOrigins: readonly FfiImportOrigin[];
  readonly shorthands?: Readonly<Record<string, unknown>>;
  readonly types: Readonly<Record<string, unknown>>;
  readonly values: Readonly<Record<string, unknown>>;
}

function isNodeEnv(): boolean {
  return typeof process !== 'undefined' && Boolean(process.versions && process.versions.node);
}

function isStaticFfiRequest(spec: string): boolean {
  return (
    spec === 'static-pyret/ffi' ||
    spec === './ffi' ||
    spec === '../ffi' ||
    /[\/\\]static(?:-pyret)?[\/\\]ffi(?:\.js)?$/.test(spec)
  );
}

function makeCompileTimeRequire(uri: string): (spec: string) => any {
  let nodeReq: ((id: string) => any) | undefined = undefined;
  if (isNodeEnv()) {
    try {
      const modPkg = require('module');
      if (
        modPkg &&
        typeof modPkg.createRequire === 'function' &&
        (uri.startsWith('/') || /^[A-Za-z]:[\/\\]/.test(uri))
      ) {
        nodeReq = modPkg.createRequire(uri);
      }
    } catch (_e) {}
  }
  return (spec: string): any => {
    if (isStaticFfiRequest(spec)) {
      return ffiMod;
    }
    if (nodeReq) {
      return nodeReq(spec);
    }
    if (isNodeEnv()) {
      return require(spec);
    }
    if (spec === 'vega' && typeof globalThis !== 'undefined' && (globalThis as any).vega) {
      return (globalThis as any).vega;
    }
    throw new Error(`Cannot require '${spec}' while loading JS FFI module '${uri}'`);
  };
}

function collectImportedOriginsFromDesc(
  val: unknown,
  out: FfiImportOrigin[],
  seen: Set<string>
): void {
  if (!isFfiTypeDesc(val)) return;
  const d = (val as FfiTypeDesc<any>).desc;
  switch (d.tag) {
    case 'list':
    case 'option':
    case 'raw-array':
    case 'ref':
      collectImportedOriginsFromDesc(d.elem, out, seen);
      return;
    case 'either':
      collectImportedOriginsFromDesc(d.left, out, seen);
      collectImportedOriginsFromDesc(d.right, out, seen);
      return;
    case 'tuple':
      for (const e of d.elems) collectImportedOriginsFromDesc(e, out, seen);
      return;
    case 'record':
      for (const k of Object.keys(d.fields)) collectImportedOriginsFromDesc(d.fields[k], out, seen);
      return;
    case 'table':
    case 'row':
      if (d.columns) {
        for (const k of Object.keys(d.columns)) collectImportedOriginsFromDesc(d.columns[k], out, seen);
      }
      return;
    case 'fn':
      for (const p of d.params) collectImportedOriginsFromDesc(p, out, seen);
      collectImportedOriginsFromDesc(d.ret, out, seen);
      return;
    case 'forall':
      collectImportedOriginsFromDesc(d.body, out, seen);
      return;
    case 'imported': {
      const key = JSON.stringify(d.from);
      if (!seen.has(key)) {
        seen.add(key);
        out.push(d.from);
      }
      if (d.args) {
        for (const a of d.args) collectImportedOriginsFromDesc(a, out, seen);
      }
      return;
    }
    case 'local':
      if (d.args) {
        for (const a of d.args) collectImportedOriginsFromDesc(a, out, seen);
      }
      return;
    default:
      return;
  }
}

export function parseLegacyOrigin(raw: any, uri: string, loc: Loc): FfiImportOrigin {
  if (raw && typeof raw === 'object') {
    if (raw['import-type'] === 'builtin' && typeof raw.name === 'string') {
      return { builtin: raw.name };
    }
    if (raw['import-type'] === 'uri' && typeof raw.uri === 'string' && raw.uri.startsWith('builtin://')) {
      return { builtin: raw.uri.slice('builtin://'.length) };
    }
    if (raw['import-type'] === 'dependency' && typeof raw.protocol === 'string' && Array.isArray(raw.args)) {
      const arg0 = String(raw.args[0] ?? '');
      if (raw.protocol === 'file') return { file: arg0 };
      if (raw.protocol === 'js-file') return { 'js-file': arg0 };
      if (raw.protocol === 'url') return { url: arg0 };
    }
    if (typeof raw.builtin === 'string') return { builtin: raw.builtin };
    if (typeof raw.file === 'string') return { file: raw.file };
    if (typeof raw.url === 'string') return { url: raw.url };
    if (typeof raw['js-file'] === 'string') return { 'js-file': raw['js-file'] };
  }
  throw new StaticCompileError(
    'module-load-error',
    `Unsupported dependency specification in JS FFI module '${uri}'`,
    loc
  );
}

export function originToImportType(origin: FfiImportOrigin, loc: Loc): A.ImportType {
  if ('builtin' in origin) {
    return new A.SConstImport(loc, origin.builtin);
  }
  if ('file' in origin) {
    return new A.SSpecialImport(loc, 'file', [origin.file]);
  }
  if ('url' in origin) {
    return new A.SSpecialImport(loc, 'url', [origin.url]);
  }
  return new A.SSpecialImport(loc, 'js-file', [origin['js-file']]);
}

export const LIVE_JS_MODULE_PREFIX = '$live-js-module:';

const globalLiveJsModules = new Map<string, unknown>();

export function registerLiveJsModule(key: string, spec: unknown): string {
  globalLiveJsModules.set(key, spec);
  const g = typeof globalThis !== 'undefined' ? (globalThis as any) : undefined;
  if (g && g.StaticPyretRuntime && typeof g.StaticPyretRuntime.registerLiveJsModule === 'function') {
    g.StaticPyretRuntime.registerLiveJsModule(key, spec);
  }
  return `${LIVE_JS_MODULE_PREFIX}${key}`;
}

export function getRegisteredLiveJsModule(key: string): unknown {
  return globalLiveJsModules.get(key);
}

export function lookupLiveJsModule(
  uri: string,
  source: string,
  liveModules?: Readonly<Record<string, unknown>>
): unknown {
  if (source.startsWith(LIVE_JS_MODULE_PREFIX)) {
    const key = source.slice(LIVE_JS_MODULE_PREFIX.length);
    if (liveModules && Object.prototype.hasOwnProperty.call(liveModules, key)) {
      return liveModules[key];
    }
    if (globalLiveJsModules.has(key)) {
      return globalLiveJsModules.get(key);
    }
  }
  if (liveModules && Object.prototype.hasOwnProperty.call(liveModules, uri)) {
    return liveModules[uri];
  }
  if (globalLiveJsModules.has(uri)) {
    return globalLiveJsModules.get(uri);
  }
  return undefined;
}

export function normalizeLoadedJsModuleObject(
  rawModInput: any,
  uri: string,
  loc: Loc
): LoadedJsModuleDescriptor {
  let rawMod = rawModInput;
  if (
    rawMod &&
    typeof rawMod === 'object' &&
    rawMod.__staticPyretFfiModule !== true &&
    typeof rawMod.setup !== 'function' &&
    typeof rawMod.theModule !== 'function' &&
    rawMod.default &&
    typeof rawMod.default === 'object'
  ) {
    rawMod = rawMod.default;
  }

  if (rawMod && typeof rawMod === 'object' && (rawMod.__staticPyretFfiModule === true || typeof rawMod.setup === 'function')) {
    const reqs: NormalizedJsRequire[] = [];
    if (rawMod.requires && typeof rawMod.requires === 'object') {
      for (const [k, orig] of Object.entries(rawMod.requires)) {
        reqs.push({ key: k, origin: parseLegacyOrigin(orig, uri, loc) });
      }
    }
    const typesObj: Record<string, unknown> =
      rawMod.provides && rawMod.provides.types && typeof rawMod.provides.types === 'object'
        ? rawMod.provides.types
        : {};
    const valuesObj: Record<string, unknown> =
      rawMod.provides && rawMod.provides.values && typeof rawMod.provides.values === 'object'
        ? rawMod.provides.values
        : {};
    const importedTypeOrigins: FfiImportOrigin[] = [];
    const seenOrigins = new Set<string>();
    for (const k of Object.keys(typesObj)) collectImportedOriginsFromDesc(typesObj[k], importedTypeOrigins, seenOrigins);
    for (const k of Object.keys(valuesObj)) collectImportedOriginsFromDesc(valuesObj[k], importedTypeOrigins, seenOrigins);
    return {
      format: 'modern',
      requires: reqs,
      importedTypeOrigins,
      types: typesObj,
      values: valuesObj,
    };
  }

  if (rawMod && typeof rawMod === 'object' && typeof rawMod.theModule === 'function') {
    const reqs: NormalizedJsRequire[] = [];
    if (Array.isArray(rawMod.requires)) {
      for (let i = 0; i < rawMod.requires.length; i++) {
        reqs.push({
          key: `$legacy_${i}`,
          origin: parseLegacyOrigin(rawMod.requires[i], uri, loc),
        });
      }
    }
    const prov = rawMod.provides && typeof rawMod.provides === 'object' ? rawMod.provides : {};
    const shorthandsObj: Record<string, unknown> =
      prov.shorthands && typeof prov.shorthands === 'object' ? prov.shorthands : {};
    const mergedTypes: Record<string, unknown> = {};
    if (prov.types && typeof prov.types === 'object') Object.assign(mergedTypes, prov.types);
    if (prov.aliases && typeof prov.aliases === 'object') Object.assign(mergedTypes, prov.aliases);
    if (prov.datatypes && typeof prov.datatypes === 'object') Object.assign(mergedTypes, prov.datatypes);
    const valuesObj: Record<string, unknown> =
      prov.values && typeof prov.values === 'object' ? prov.values : {};
    const importedTypeOrigins: FfiImportOrigin[] = [];
    const seenOrigins = new Set<string>();
    const collectLegacyOrigins = (val: unknown): void => {
      if (!val || typeof val !== 'object') return;
      if (Array.isArray(val)) {
        for (const item of val) collectLegacyOrigins(item);
        return;
      }
      const obj = val as Record<string, any>;
      if (obj.tag === 'name' && obj.origin && obj.origin['import-type'] !== '$ELF') {
        try {
          const orig = parseLegacyOrigin(obj.origin, uri, loc);
          const key = JSON.stringify(orig);
          if (!seenOrigins.has(key)) {
            seenOrigins.add(key);
            importedTypeOrigins.push(orig);
          }
        } catch (_e) {}
      }
      for (const k of Object.keys(obj)) {
        if (k !== 'origin') collectLegacyOrigins(obj[k]);
      }
    };
    collectLegacyOrigins(shorthandsObj);
    collectLegacyOrigins(mergedTypes);
    collectLegacyOrigins(valuesObj);
    return {
      format: 'legacy',
      requires: reqs,
      importedTypeOrigins,
      shorthands: shorthandsObj,
      types: mergedTypes,
      values: valuesObj,
    };
  }

  throw new StaticCompileError(
    'module-load-error',
    `Invalid JS FFI module '${uri}': expected definePyretModule(...) or legacy { provides, theModule }`,
    loc
  );
}

export function loadJsModuleDescriptor(
  source: string,
  uri: string,
  loc: Loc,
  liveModules?: Readonly<Record<string, unknown>>
): LoadedJsModuleDescriptor {
  const liveHit = lookupLiveJsModule(uri, source, liveModules);
  if (liveHit !== undefined) {
    return normalizeLoadedJsModuleObject(liveHit, uri, loc);
  }
  const customRequire = makeCompileTimeRequire(uri);
  let rawMod: any = undefined;
  try {
    const initialExports: Record<string, any> = {};
    const modBox: { exports: any } = { exports: initialExports };
    let amdDefined = false;
    let amdValue: any = undefined;
    const customDefine: any = (...dArgs: any[]) => {
      amdDefined = true;
      const last = dArgs[dArgs.length - 1];
      if (typeof last === 'function') {
        const depNames: string[] = Array.isArray(dArgs[0])
          ? dArgs[0]
          : Array.isArray(dArgs[1])
            ? dArgs[1]
            : [];
        const depVals = depNames.map((nm) => {
          if (nm === 'exports') return modBox.exports;
          if (nm === 'module') return modBox;
          if (nm === 'require') return customRequire;
          return customRequire(nm);
        });
        const res = last(...depVals);
        amdValue = res !== undefined ? res : modBox.exports;
      } else {
        amdValue = last;
      }
    };
    customDefine.amd = {};
    const dirname = uri.includes('/') ? uri.slice(0, uri.lastIndexOf('/')) : '.';
    const fn = new Function(
      'module',
      'exports',
      'require',
      'define',
      '__filename',
      '__dirname',
      `${source}\n//# sourceURL=${uri}`
    );
    fn(modBox, initialExports, customRequire, customDefine, uri, dirname);

    if (modBox.exports !== initialExports || Object.keys(initialExports).length > 0) {
      rawMod = modBox.exports;
    } else if (amdDefined) {
      rawMod = amdValue;
    } else {
      const exprFn = new Function('require', `return (\n${source}\n);\n//# sourceURL=${uri}`);
      rawMod = exprFn(customRequire);
    }
  } catch (e: any) {
    const msg = e && e.message ? String(e.message) : String(e);
    throw new StaticCompileError(
      'module-load-error',
      `Failed to evaluate JS FFI module '${uri}': ${msg}`,
      loc
    );
  }

  return normalizeLoadedJsModuleObject(rawMod, uri, loc);
}
