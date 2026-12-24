import * as A from '../ast';
import { sha256 } from '../sha256';
import { Loc, dummyLoc } from '../srcloc';
import { StaticCompileError } from './errors';
import { PyretFfiModuleSpec } from './ffi';
import { MODULE_STORE_FORMAT } from './ir';
import {
  LIVE_JS_MODULE_PREFIX,
  loadJsModuleDescriptor,
  originToImportType,
} from './js-ffi-loader';
import { staticSurfaceParse } from './parse';
import { resolveCsvFileTarget, UrlFileMode } from './resource-loader';
import { getStaticJsTroveSource, isStaticJsTroveModule, isStaticTroveModule } from './stdlib';

export type { UrlFileMode };

export interface ModuleLoadRequest {
  readonly kind: 'file' | 'url' | 'url-file' | 'csv-url' | 'csv-file';
  readonly args: readonly string[];
  readonly importerUri: string;
  readonly importerBaseDir: string;
}

export type ModuleLoadResult =
  | {
      readonly kind: 'pyret';
      readonly canonicalUri: string;
      readonly baseDir: string;
      readonly text: string;
    }
  | {
      readonly kind: 'csv';
      readonly canonicalUri: string;
      readonly text: string;
    };

export type PyretModuleLoader = (
  req: ModuleLoadRequest
) => ModuleLoadResult | undefined | Promise<ModuleLoadResult | undefined>;

export interface JsModuleLoadRequest {
  readonly kind: 'const' | 'js-file' | 'js-url' | 'js-http';
  readonly specifier: string;
  readonly importerUri: string;
  readonly importerBaseDir: string;
}

export type JsModuleLoadResult =
  | {
      readonly kind: 'spec';
      readonly canonicalUri: string;
      readonly baseDir: string;
      readonly spec: PyretFfiModuleSpec<any, any, any>;
    }
  | {
      readonly kind: 'source';
      readonly canonicalUri: string;
      readonly baseDir: string;
      readonly source: string;
    };

export type UnsafeJsModuleLoader = (
  req: JsModuleLoadRequest
) => JsModuleLoadResult | undefined | Promise<JsModuleLoadResult | undefined>;

export interface ModuleResolverOptions {
  readonly baseDir?: string;
  readonly projectDir?: string;
  readonly compiledDir?: string;
  readonly compiledReadOnlyDirs?: readonly string[];
  readonly urlFileMode?: UrlFileMode;
  readonly modules?: Readonly<Record<string, string>>;
  readonly moduleAliases?: Readonly<Record<string, { readonly canonicalUri: string; readonly baseDir: string }>>;
  readonly resources?: Readonly<Record<string, string>>;
  readonly jsModules?: Readonly<Record<string, unknown>>;
  readonly jsSources?: Readonly<Record<string, string>>;
  readonly hermeticModules?: boolean;
  readonly onResolvedLocalPath?: (absPath: string) => void;
  readonly onResolvedRemoteUrl?: (url: string, contentHash: string) => void;
}

export type ResolvedModuleSpec =
  | { readonly kind: 'builtin-prims' }
  | { readonly kind: 'trove'; readonly modName: string }
  | { readonly kind: 'resource-csv'; readonly spec: A.SSpecialImport }
  | {
      readonly kind: 'user';
      readonly canonicalKey: string;
      readonly baseDir: string;
      readonly uri: string;
      readonly source: string;
      readonly localPath?: string;
    }
  | {
      readonly kind: 'js-file';
      readonly canonicalKey: string;
      readonly baseDir: string;
      readonly uri: string;
      readonly source: string;
      readonly localPath?: string;
      readonly builtinJsName?: string;
    };

const registeredLogicalRoots = new Map<string, string>();

function computeLogicalUri(realPath: string): string | undefined {
  if (!isNodeRuntime() || registeredLogicalRoots.size === 0) return undefined;
  const pathMod = require('path');
  let bestRoot = '';
  let bestPrefix = '';
  for (const [rootDir, uriPrefix] of registeredLogicalRoots) {
    const rel = pathMod.relative(rootDir, realPath);
    if (rel !== '' && rel !== '..' && !rel.startsWith('..' + pathMod.sep) && !pathMod.isAbsolute(rel)) {
      if (rootDir.length > bestRoot.length) {
        bestRoot = rootDir;
        bestPrefix = `${uriPrefix}/${rel.split(pathMod.sep).join('/')}`;
      }
    }
  }
  return bestPrefix || undefined;
}

function logicalArtifactBaseName(logicalUri: string, fileName: string): string {
  return `${fileName}-${sha256(logicalUri)}`;
}

function tryLoadLogicalReadOnlyArtifact(
  readOnlyDirs: readonly string[] | undefined,
  logicalUri: string,
  fileName: string,
  fallbackBaseDir: string
): ResolvedModuleSpec | undefined {
  if (!readOnlyDirs || readOnlyDirs.length === 0 || !isNodeRuntime()) return undefined;
  const fsMod = require('fs');
  const pathMod = require('path');
  const baseKey = logicalArtifactBaseName(logicalUri, fileName);
  for (const dir of readOnlyDirs) {
    if (!dir) continue;
    const staticFile = pathMod.join(dir, `${baseKey}-static.js`);
    const modFile = pathMod.join(dir, `${baseKey}-module.js`);
    try {
      if (fsMod.existsSync(staticFile) && fsMod.existsSync(modFile)) {
        const raw = JSON.parse(fsMod.readFileSync(modFile, 'utf8'));
        if (raw && raw.version === MODULE_STORE_FORMAT && raw.uri === logicalUri && typeof raw.source === 'string') {
          return {
            kind: 'user',
            canonicalKey: logicalUri,
            baseDir: fallbackBaseDir,
            uri: logicalUri,
            source: raw.source,
          };
        }
      }
    } catch (_e) {}
  }
  return undefined;
}

function saveLogicalModuleArtifact(
  compiledDir: string | undefined,
  logicalUri: string,
  fileName: string,
  source: string
): void {
  if (!compiledDir || !isNodeRuntime()) return;
  const fsMod = require('fs');
  const pathMod = require('path');
  try {
    fsMod.mkdirSync(compiledDir, { recursive: true });
    const baseKey = logicalArtifactBaseName(logicalUri, fileName);
    const payload = JSON.stringify({
      version: MODULE_STORE_FORMAT,
      uri: logicalUri,
      sha256: sha256(source),
      source,
    });
    fsMod.writeFileSync(pathMod.join(compiledDir, `${baseKey}-static.js`), payload, 'utf8');
    fsMod.writeFileSync(pathMod.join(compiledDir, `${baseKey}-module.js`), payload, 'utf8');
  } catch (_e) {}
}

function isNodeRuntime(): boolean {
  return typeof process !== 'undefined' && Boolean(process.versions && process.versions.node);
}

function posixDirname(p: string): string {
  const idx = p.lastIndexOf('/');
  if (idx < 0) return '.';
  if (idx === 0) return '/';
  return p.slice(0, idx);
}

function posixNormalize(p: string): string {
  const isAbs = p.startsWith('/');
  const parts = p.split('/');
  const out: string[] = [];
  for (const part of parts) {
    if (!part || part === '.') continue;
    if (part === '..') {
      if (out.length > 0 && out[out.length - 1] !== '..') {
        out.pop();
      } else if (!isAbs) {
        out.push('..');
      }
    } else {
      out.push(part);
    }
  }
  const joined = out.join('/');
  return isAbs ? '/' + joined : (joined || '.');
}

function fetchUrlTextSync(targetUrl: string, loc: Loc): string {
  if (!isNodeRuntime()) {
    throw new StaticCompileError('module-load-error', `Failed to fetch '${targetUrl}' in browser mode`, loc);
  }
  const cp = require('child_process');
  const script = [
    'const u = process.argv[1];',
    'const mod = u.startsWith("https:") ? require("https") : require("http");',
    'function get(url, redirects) {',
    '  if (redirects > 5) { process.stderr.write("Too many redirects"); process.exit(2); }',
    '  const req = mod.get(url, { timeout: 10000 }, (res) => {',
    '    if (res.statusCode >= 300 && res.statusCode < 400 && res.headers.location) {',
    '      get(new URL(res.headers.location, url).toString(), redirects + 1);',
    '      return;',
    '    }',
    '    if (res.statusCode !== 200) {',
    '      process.stderr.write("HTTP " + res.statusCode);',
    '      process.exit(2);',
    '    }',
    '    const chunks = [];',
    '    res.on("data", (c) => chunks.push(c));',
    '    res.on("end", () => process.stdout.write(Buffer.concat(chunks).toString("utf8")));',
    '  });',
    '  req.on("error", (err) => { process.stderr.write(String(err.message || err)); process.exit(2); });',
    '  req.on("timeout", () => { req.destroy(); process.stderr.write("Timeout"); process.exit(2); });',
    '}',
    'get(u, 0);',
  ].join('\n');
  try {
    return cp.execFileSync(process.execPath, ['-e', script, targetUrl], {
      encoding: 'utf8',
      maxBuffer: 32 * 1024 * 1024,
      stdio: ['ignore', 'pipe', 'pipe'],
    });
  } catch (e: any) {
    const detail = e && e.stderr ? String(e.stderr).trim() : e && e.message ? String(e.message) : String(e);
    throw new StaticCompileError('module-load-error', `Failed to fetch '${targetUrl}': ${detail}`, loc);
  }
}

function tryReadLocalModule(
  candidates: readonly string[],
  opts?: ModuleResolverOptions
): ResolvedModuleSpec | undefined {
  if (!isNodeRuntime()) return undefined;
  const fsMod = require('fs');
  const pathMod = require('path');
  for (const cand of candidates) {
    try {
      if (fsMod.existsSync(cand) && fsMod.statSync(cand).isFile()) {
        const real = fsMod.realpathSync(cand);
        const logicalUri = computeLogicalUri(real);
        if (logicalUri !== undefined) {
          const baseName = pathMod.basename(real);
          const roHit = tryLoadLogicalReadOnlyArtifact(
            opts?.compiledReadOnlyDirs,
            logicalUri,
            baseName,
            pathMod.dirname(real)
          );
          if (roHit) {
            return roHit;
          }
          const src: string = fsMod.readFileSync(real, 'utf8');
          saveLogicalModuleArtifact(opts?.compiledDir, logicalUri, baseName, src);
          opts?.onResolvedLocalPath?.(real);
          return {
            kind: 'user',
            canonicalKey: logicalUri,
            baseDir: pathMod.dirname(real),
            uri: logicalUri,
            source: src,
            localPath: real,
          };
        }
        const src: string = fsMod.readFileSync(real, 'utf8');
        opts?.onResolvedLocalPath?.(real);
        return {
          kind: 'user',
          canonicalKey: `file://${real}`,
          baseDir: pathMod.dirname(real),
          uri: real,
          source: src,
          localPath: real,
        };
      }
    } catch (_e) {}
  }
  return undefined;
}

function tryResolveVirtualModule(
  keys: readonly string[],
  baseDirFallback: string,
  opts?: ModuleResolverOptions
): ResolvedModuleSpec | undefined {
  const mods = opts?.modules;
  if (!mods) return undefined;
  const aliases = opts?.moduleAliases;
  if (aliases) {
    for (const k of keys) {
      if (Object.prototype.hasOwnProperty.call(aliases, k)) {
        const target = aliases[k];
        if (Object.prototype.hasOwnProperty.call(mods, target.canonicalUri)) {
          return {
            kind: 'user',
            canonicalKey: target.canonicalUri,
            baseDir: target.baseDir || baseDirFallback,
            uri: target.canonicalUri,
            source: mods[target.canonicalUri],
          };
        }
      }
    }
  }
  for (const k of keys) {
    if (Object.prototype.hasOwnProperty.call(mods, k)) {
      const src = mods[k];
      const normKey = /^https?:\/\//i.test(k) ? k : posixNormalize(k);
      const nextDir = /^https?:\/\//i.test(k)
        ? k.slice(0, k.lastIndexOf('/') + 1)
        : normKey.includes('/')
          ? posixDirname(normKey)
          : '';
      return {
        kind: 'user',
        canonicalKey: `virtual://${normKey}`,
        baseDir: nextDir || baseDirFallback,
        uri: k,
        source: src,
      };
    }
  }
  return undefined;
}

function tryResolveRegisteredJsModule(
  keys: readonly string[],
  baseDirFallback: string,
  opts?: ModuleResolverOptions
): ResolvedModuleSpec | undefined {
  const liveMods = opts?.jsModules;
  if (liveMods) {
    for (const k of keys) {
      if (Object.prototype.hasOwnProperty.call(liveMods, k)) {
        const normKey = /^https?:\/\//i.test(k) ? k : posixNormalize(k);
        const nextDir = /^https?:\/\//i.test(k)
          ? k.slice(0, k.lastIndexOf('/') + 1)
          : normKey.includes('/')
            ? posixDirname(normKey)
            : '';
        return {
          kind: 'js-file',
          canonicalKey: `live-js://${normKey}`,
          baseDir: nextDir || baseDirFallback,
          uri: k,
          source: `${LIVE_JS_MODULE_PREFIX}${k}`,
        };
      }
    }
  }
  const jsSrcs = opts?.jsSources;
  if (jsSrcs) {
    for (const k of keys) {
      if (Object.prototype.hasOwnProperty.call(jsSrcs, k)) {
        const normKey = /^https?:\/\//i.test(k) ? k : posixNormalize(k);
        const nextDir = /^https?:\/\//i.test(k)
          ? k.slice(0, k.lastIndexOf('/') + 1)
          : normKey.includes('/')
            ? posixDirname(normKey)
            : '';
        return {
          kind: 'js-file',
          canonicalKey: `js-source://${normKey}`,
          baseDir: nextDir || baseDirFallback,
          uri: k,
          source: jsSrcs[k],
        };
      }
    }
  }
  return undefined;
}

export function resolveModuleImport(
  impType: A.ImportType,
  importerDir: string | undefined,
  opts: ModuleResolverOptions | undefined,
  loc: Loc
): ResolvedModuleSpec {
  const urlMode: UrlFileMode = opts?.urlFileMode ?? 'local-if-present';
  const hermetic = opts?.hermeticModules === true;
  const effDir = importerDir ?? opts?.baseDir ?? (!hermetic && isNodeRuntime() ? process.cwd() : '.');

  if (A.isSConstImport(impType)) {
    const m = impType.mod;
    if (m === 'builtin-prims') {
      return { kind: 'builtin-prims' };
    }
    if (m === 'table') {
      return { kind: 'trove', modName: 'tables' };
    }
    if (m === 'chart') {
      return { kind: 'trove', modName: 'charts' };
    }
    if (isStaticTroveModule(m)) {
      return { kind: 'trove', modName: m };
    }
    if (isStaticJsTroveModule(m)) {
      const jsSrc = getStaticJsTroveSource(m);
      if (jsSrc !== undefined) {
        return {
          kind: 'js-file',
          canonicalKey: `builtin-js://${m}`,
          baseDir: 'builtin-trove://',
          uri: `builtin-js://${m}`,
          source: jsSrc,
          builtinJsName: m,
        };
      }
    }
    const regJs = tryResolveRegisteredJsModule([m, `${m}.js`], effDir, opts);
    if (regJs) return regJs;
    const virt = tryResolveVirtualModule([m, `${m}.arr`], effDir, opts);
    if (virt) return virt;
    throw new StaticCompileError('module-load-error', `Unknown module '${m}'`, loc);
  }

  const kind = impType.kind;
  const args = impType.args;

  if (kind === 'resource-csv-url' || kind === 'resource-csv-file') {
    return { kind: 'resource-csv', spec: impType };
  }

  if (kind === 'js-url' || kind === 'js-http') {
    if (args.length !== 1) {
      throw new StaticCompileError('module-load-error', `${kind}(...) import expects 1 URL argument`, loc);
    }
    const rawUrl = args[0];
    const shortName = rawUrl.includes('/') ? rawUrl.slice(rawUrl.lastIndexOf('/') + 1).replace(/\.js$/i, '') : rawUrl.replace(/\.js$/i, '');
    const regJs = tryResolveRegisteredJsModule([rawUrl, shortName], effDir, opts);
    if (regJs) return regJs;
    if (!hermetic) {
      if (shortName === 'table') return { kind: 'trove', modName: 'tables' };
      if (shortName === 'chart') return { kind: 'trove', modName: 'charts' };
      if (shortName === 'essentials2020' || shortName === 'essentials2021' || shortName === 'starter2024') {
        return { kind: 'trove', modName: 'starter2024' };
      }
      if (isStaticTroveModule(shortName)) {
        return { kind: 'trove', modName: shortName };
      }
      const virt = tryResolveVirtualModule([rawUrl, shortName], effDir, opts);
      if (virt) return virt;
    }
    throw new StaticCompileError(
      'module-load-error',
      `JS module import '${rawUrl}' is disabled unless registered in jsModules or unsafeJsModuleLoader`,
      loc
    );
  }

  if (kind === 'npm' || kind === 'my-gdrive' || kind === 'shared-gdrive') {
    if (!hermetic && kind === 'npm' && args.length >= 1 && isNodeRuntime() && !/^https?:\/\//i.test(effDir)) {
      const fsMod = require('fs');
      const pathMod = require('path');
      const pkgName = args[0] ?? '';
      const relArg = args[1] ?? '';
      const cands: string[] = [];
      let cur = pathMod.resolve(effDir);
      while (true) {
        const pkgDir = pathMod.join(cur, 'node_modules', pkgName);
        try {
          if (fsMod.existsSync(pkgDir) && fsMod.statSync(pkgDir).isDirectory()) {
            registeredLogicalRoots.set(fsMod.realpathSync(pkgDir), `npm://${pkgName}`);
          }
        } catch (_e) {}
        if (relArg) {
          cands.push(pathMod.join(pkgDir, relArg));
          if (!relArg.endsWith('.arr')) {
            cands.push(pathMod.join(pkgDir, `${relArg}.arr`));
          }
        } else {
          try {
            const pkgJsonPath = pathMod.join(pkgDir, 'package.json');
            if (fsMod.existsSync(pkgJsonPath)) {
              const pkgJson = JSON.parse(fsMod.readFileSync(pkgJsonPath, 'utf8'));
              if (typeof pkgJson.main === 'string' && pkgJson.main) {
                cands.push(pathMod.join(pkgDir, pkgJson.main));
              }
            }
          } catch (_e) {}
          cands.push(pathMod.join(pkgDir, 'index.arr'));
        }
        const parent = pathMod.dirname(cur);
        if (parent === cur) break;
        cur = parent;
      }
      const npmLocal = tryReadLocalModule(cands, opts);
      if (npmLocal) return npmLocal;
    }
    const rawName = (args[0] ?? '').replace(/\.(arr|js)$/i, '');
    const shortName = rawName.includes('/') ? rawName.slice(rawName.lastIndexOf('/') + 1) : rawName;
    if (shortName === 'table') {
      return { kind: 'trove', modName: 'tables' };
    }
    if (shortName === 'chart') {
      return { kind: 'trove', modName: 'charts' };
    }
    if (shortName === 'essentials2020' || shortName === 'essentials2021' || shortName === 'starter2024') {
      return { kind: 'trove', modName: 'starter2024' };
    }
    if (isStaticTroveModule(shortName)) {
      return { kind: 'trove', modName: shortName };
    }
    const virt = tryResolveVirtualModule([args[0] ?? '', shortName], effDir, opts);
    if (virt) return virt;
    throw new StaticCompileError('module-load-error', `Unsupported ${kind} import '${args.join(', ')}'`, loc);
  }

  if (kind === 'project-path') {
    if (args.length !== 1) {
      throw new StaticCompileError('module-load-error', 'project-path(...) import expects 1 path argument', loc);
    }
    const projDir = opts?.projectDir ?? (!hermetic && isNodeRuntime() ? process.cwd() : effDir);
    return resolveModuleImport(new A.SSpecialImport(loc, 'file', args), projDir, opts, loc);
  }

  if (kind === 'file') {
    if (args.length !== 1) {
      throw new StaticCompileError('module-load-error', 'file(...) import expects 1 path argument', loc);
    }
    const relPath = args[0];
    if (/^https?:\/\//i.test(effDir)) {
      const joinedUrl = new URL(relPath, effDir.endsWith('/') ? effDir : `${effDir}/`).toString();
      const virtUrl = tryResolveVirtualModule([joinedUrl, relPath], effDir, opts);
      if (virtUrl) return virtUrl;
      if (hermetic) {
        throw new StaticCompileError('module-load-error', `Module file not loaded: '${joinedUrl}'`, loc);
      }
      const src = fetchUrlTextSync(joinedUrl, loc);
      opts?.onResolvedRemoteUrl?.(joinedUrl, sha256(src));
      return {
        kind: 'user',
        canonicalKey: joinedUrl,
        baseDir: new URL('.', joinedUrl).toString(),
        uri: joinedUrl,
        source: src,
      };
    }
    const cleanRel = relPath.replace(/^\.\//, '');
    const joinedPosix = posixNormalize(`${effDir}/${relPath}`);
    const virt = tryResolveVirtualModule([joinedPosix, relPath, cleanRel], effDir, opts);
    if (virt) return virt;
    if (!hermetic && isNodeRuntime()) {
      const pathMod = require('path');
      const abs = pathMod.resolve(effDir, relPath);
      const localFound = tryReadLocalModule([abs], opts);
      if (localFound) return localFound;
    }
    throw new StaticCompileError('module-load-error', `Module file not found: '${relPath}'`, loc);
  }

  if (kind === 'url') {
    if (args.length !== 1) {
      throw new StaticCompileError('module-load-error', 'url(...) import expects 1 URL argument', loc);
    }
    const rawUrl = args[0];
    if (urlMode !== 'all-remote') {
      const virt = tryResolveVirtualModule([rawUrl], effDir, opts);
      if (virt) return virt;
      if (!hermetic && isNodeRuntime() && !/^https?:\/\//i.test(effDir)) {
        const pathMod = require('path');
        let pathname = rawUrl;
        try {
          pathname = new URL(rawUrl).pathname;
        } catch (_e) {}
        const baseName = pathMod.posix.basename(pathname);
        const cands: string[] = [];
        if (baseName) cands.push(pathMod.resolve(effDir, baseName));
        const libIdx = pathname.indexOf('/libraries/');
        if (libIdx >= 0) {
          const libRel = pathname.slice(libIdx + 1);
          cands.push(pathMod.resolve(effDir, libRel));
          cands.push(pathMod.resolve(effDir, '..', libRel));
          cands.push(pathMod.resolve(effDir, '../..', libRel));
        }
        const localFound = tryReadLocalModule(cands, opts);
        if (localFound) return localFound;
      }
      if (urlMode === 'all-local') {
        throw new StaticCompileError('module-load-error', `Failed to fetch local file for url('${rawUrl}')`, loc);
      }
    }
    const virtRemote = tryResolveVirtualModule([rawUrl], effDir, opts);
    if (virtRemote) return virtRemote;
    if (hermetic) {
      throw new StaticCompileError('module-load-error', `URL module not loaded: '${rawUrl}'`, loc);
    }
    const src = fetchUrlTextSync(rawUrl, loc);
    opts?.onResolvedRemoteUrl?.(rawUrl, sha256(src));
    return {
      kind: 'user',
      canonicalKey: rawUrl,
      baseDir: new URL('.', rawUrl).toString(),
      uri: rawUrl,
      source: src,
    };
  }

  if (kind === 'url-file') {
    if (args.length !== 2) {
      throw new StaticCompileError('module-load-error', 'url-file(...) import expects 2 arguments', loc);
    }
    const [baseUrl, relPath] = args;
    const normBase = baseUrl.endsWith('/') ? baseUrl : `${baseUrl}/`;
    let remoteUrl = `${normBase}${relPath}`;
    if (baseUrl.startsWith('/') && !baseUrl.startsWith('//')) {
      remoteUrl = posixNormalize(`${normBase}${relPath}`);
    } else {
      try {
        remoteUrl = new URL(relPath, normBase).toString();
      } catch (_e) {}
    }

    if (urlMode !== 'all-remote') {
      const joinedPosix = posixNormalize(`${effDir}/${relPath}`);
      const virt = tryResolveVirtualModule([joinedPosix, remoteUrl, relPath], effDir, opts);
      if (virt) return virt;
      if (!hermetic && isNodeRuntime() && !/^https?:\/\//i.test(effDir)) {
        const pathMod = require('path');
        const cands: string[] = [
          pathMod.resolve(effDir, relPath),
          pathMod.resolve(effDir, '..', relPath),
          pathMod.resolve(effDir, '../..', relPath),
        ];
        if (baseUrl.includes('/libraries')) {
          cands.push(pathMod.resolve(effDir, 'libraries', relPath));
          cands.push(pathMod.resolve(effDir, '..', 'libraries', relPath));
          cands.push(pathMod.resolve(effDir, '../..', 'libraries', relPath));
        }
        const localFound = tryReadLocalModule(cands, opts);
        if (localFound) return localFound;
      }
      if (urlMode === 'all-local') {
        throw new StaticCompileError('module-load-error', `Failed to fetch local module '${relPath}'`, loc);
      }
    }

    const virtRemote = tryResolveVirtualModule([remoteUrl], effDir, opts);
    if (virtRemote) return virtRemote;
    if (hermetic) {
      throw new StaticCompileError('module-load-error', `URL module not loaded: '${remoteUrl}'`, loc);
    }
    const src = fetchUrlTextSync(remoteUrl, loc);
    opts?.onResolvedRemoteUrl?.(remoteUrl, sha256(src));
    return {
      kind: 'user',
      canonicalKey: remoteUrl,
      baseDir: /^https?:\/\//i.test(remoteUrl) ? new URL('.', remoteUrl).toString() : posixDirname(remoteUrl),
      uri: remoteUrl,
      source: src,
    };
  }

  if (kind === 'js-file') {
    if (args.length !== 1) {
      throw new StaticCompileError('module-load-error', 'js-file(...) import expects 1 path argument', loc);
    }
    const relPath = args[0];
    const cleanRel = relPath.replace(/^\.\//, '');
    const stemRel = cleanRel.replace(/\.js$/i, '');
    const relCands = relPath.endsWith('.js') ? [relPath, cleanRel, stemRel] : [`${relPath}.js`, relPath, `${cleanRel}.js`, cleanRel];

    if (effDir === 'builtin-trove://' && isStaticJsTroveModule(relPath)) {
      const jsSrc = getStaticJsTroveSource(relPath);
      if (jsSrc !== undefined) {
        return {
          kind: 'js-file',
          canonicalKey: `builtin-js://${relPath}`,
          baseDir: 'builtin-trove://',
          uri: `builtin-js://${relPath}`,
          source: jsSrc,
          builtinJsName: relPath,
        };
      }
    }

    if (/^https?:\/\//i.test(effDir)) {
      const baseWithSlash = effDir.endsWith('/') ? effDir : `${effDir}/`;
      const urlCands = (relPath.endsWith('.js') ? [relPath] : [`${relPath}.js`, relPath]).map((rc) =>
        new URL(rc, baseWithSlash).toString()
      );
      const regUrlJs = tryResolveRegisteredJsModule([...urlCands, ...relCands], effDir, opts);
      if (regUrlJs) return regUrlJs;
      if (hermetic) {
        throw new StaticCompileError(
          'module-load-error',
          `JS module '${relPath}' is disabled unless registered in jsModules or unsafeJsModuleLoader`,
          loc
        );
      }
      const virtUrl = tryResolveVirtualModule([...urlCands, ...relCands], effDir, opts);
      if (virtUrl && virtUrl.kind === 'user') {
        return {
          kind: 'js-file',
          canonicalKey: `js-${virtUrl.canonicalKey}`,
          baseDir: virtUrl.baseDir,
          uri: virtUrl.uri,
          source: virtUrl.source,
        };
      }
      let lastErr: unknown = undefined;
      for (const joinedUrl of urlCands) {
        try {
          const src = fetchUrlTextSync(joinedUrl, loc);
          opts?.onResolvedRemoteUrl?.(joinedUrl, sha256(src));
          return {
            kind: 'js-file',
            canonicalKey: `js-url://${joinedUrl}`,
            baseDir: new URL('.', joinedUrl).toString(),
            uri: joinedUrl,
            source: src,
          };
        } catch (e) {
          lastErr = e;
        }
      }
      if (lastErr) throw lastErr;
    }

    const joinedPosixCands = (relPath.endsWith('.js') ? [relPath] : [`${relPath}.js`, relPath]).map((rc) =>
      posixNormalize(`${effDir}/${rc}`)
    );
    const regLocalJs = tryResolveRegisteredJsModule([...joinedPosixCands, ...relCands], effDir, opts);
    if (regLocalJs) return regLocalJs;

    if (!hermetic) {
      const virt = tryResolveVirtualModule([...joinedPosixCands, ...relCands], effDir, opts);
      if (virt && virt.kind === 'user') {
        return {
          kind: 'js-file',
          canonicalKey: `js-${virt.canonicalKey}`,
          baseDir: virt.baseDir,
          uri: virt.uri,
          source: virt.source,
        };
      }
    }

    if (!hermetic && isNodeRuntime() && effDir !== 'builtin-trove://') {
      const pathMod = require('path');
      const absCands = (relPath.endsWith('.js') ? [relPath] : [`${relPath}.js`, relPath]).map((rc) =>
        pathMod.resolve(effDir, rc)
      );
      const localFound = tryReadLocalModule(absCands, opts);
      if (localFound && localFound.kind === 'user') {
        return {
          kind: 'js-file',
          canonicalKey: `js-file://${localFound.localPath ?? localFound.uri}`,
          baseDir: localFound.baseDir,
          uri: localFound.uri,
          source: localFound.source,
          localPath: localFound.localPath,
        };
      }
    }

    if (isStaticJsTroveModule(relPath)) {
      const jsSrc = getStaticJsTroveSource(relPath);
      if (jsSrc !== undefined) {
        return {
          kind: 'js-file',
          canonicalKey: `builtin-js://${relPath}`,
          baseDir: 'builtin-trove://',
          uri: `builtin-js://${relPath}`,
          source: jsSrc,
          builtinJsName: relPath,
        };
      }
    }

    if (hermetic) {
      throw new StaticCompileError(
        'module-load-error',
        `JS module '${relPath}' is not registered in jsModules`,
        loc
      );
    }

    throw new StaticCompileError('module-load-error', `JS module file not found: '${relPath}'`, loc);
  }

  throw new StaticCompileError('module-load-error', `Unsupported import specifier '${kind}'`, loc);
}

export function checkStaticModeGate(
  prog: A.Program,
  staticFlagEnabled: boolean,
  requireContextHeader: boolean
): void {
  if (prog._use === undefined) {
    if (staticFlagEnabled && requireContextHeader) {
      throw new StaticCompileError(
        'mode-mismatch',
        "Static Pyret module requires a 'use static <context>' header (e.g. 'use static starter2024' or 'use static prelude')",
        prog.l
      );
    }
    return;
  }
  const kind = prog._use.n.toname();
  if (kind === 'static') {
    if (!staticFlagEnabled) {
      throw new StaticCompileError(
        'mode-mismatch',
        "Header 'use static ...' requires Static Pyret mode (-static / --static / static-pyret)",
        prog._use.l
      );
    }
    if (A.isSConstImport(prog._use.mod)) {
      const m = prog._use.mod.mod;
      if (isStaticTroveModule(m)) {
        return;
      }
      throw new StaticCompileError(
        'mode-mismatch',
        `Unknown Static Pyret context '${m}'`,
        prog._use.l
      );
    }
    if (A.isSSpecialImport(prog._use.mod)) {
      const sk = prog._use.mod.kind;
      if (sk === 'file' || sk === 'url' || sk === 'url-file' || sk === 'npm') {
        return;
      }
      throw new StaticCompileError(
        'mode-mismatch',
        `Unsupported context import '${sk}' in Static Pyret`,
        prog._use.l
      );
    }
    throw new StaticCompileError(
      'mode-mismatch',
      'Unsupported use header in Static Pyret',
      prog._use.l
    );
  }
  if (!staticFlagEnabled) {
    return;
  }
  throw new StaticCompileError(
    'mode-mismatch',
    `Static Pyret requires 'use static ...' (got 'use ${kind} ...')`,
    prog._use.l
  );
}

export interface HttpModuleLoaderOptions {
  readonly allowOrigins?: readonly string[];
  readonly urlFileMap?: Readonly<Record<string, string>>;
  readonly baseUrl?: string;
  readonly fetch?: (
    url: string,
    init?: { readonly signal?: AbortSignal }
  ) => Promise<{ readonly ok: boolean; readonly status: number; text(): Promise<string> }>;
  readonly signal?: AbortSignal;
}

function applyUrlPrefixMap(rawUrl: string, map?: Readonly<Record<string, string>>): string {
  if (!map) return rawUrl;
  let bestKey = '';
  let bestTarget = '';
  for (const [k, v] of Object.entries(map)) {
    if (rawUrl === k || rawUrl.startsWith(k)) {
      if (k.length > bestKey.length) {
        bestKey = k;
        bestTarget = v;
      }
    } else {
      const kSlash = k.endsWith('/') ? k : `${k}/`;
      if (rawUrl.startsWith(kSlash) && kSlash.length > bestKey.length) {
        bestKey = kSlash;
        bestTarget = v.endsWith('/') ? v : `${v}/`;
      }
    }
  }
  if (!bestKey) return rawUrl;
  if (rawUrl === bestKey) return bestTarget;
  const rest = rawUrl.slice(bestKey.length);
  if (bestKey.endsWith('/') && !bestTarget.endsWith('/')) {
    return `${bestTarget}/${rest}`;
  }
  return `${bestTarget}${rest}`;
}

function joinHttpOrPath(base: string, rel: string, fallbackBaseUrl?: string): string {
  if (/^https?:\/\//i.test(rel)) return rel;
  if (/^https?:\/\//i.test(base)) {
    const normBase = base.endsWith('/') ? base : `${base}/`;
    return new URL(rel, normBase).toString();
  }
  if (base.startsWith('/') && !base.startsWith('//') && fallbackBaseUrl && /^https?:\/\//i.test(fallbackBaseUrl)) {
    const rootOrigin = new URL(fallbackBaseUrl).origin;
    const normBase = base.endsWith('/') ? base : `${base}/`;
    return new URL(rel, `${rootOrigin}${normBase}`).toString();
  }
  if (fallbackBaseUrl && /^https?:\/\//i.test(fallbackBaseUrl)) {
    const normFb = fallbackBaseUrl.endsWith('/') ? fallbackBaseUrl : `${fallbackBaseUrl}/`;
    const combined = base && base !== '.' ? `${base.replace(/\/+$/, '')}/${rel}` : rel;
    return new URL(combined, normFb).toString();
  }
  const normBase = base.endsWith('/') ? base : `${base}/`;
  return posixNormalize(`${normBase}${rel}`);
}

export function hermeticModuleLoader(): PyretModuleLoader {
  return () => undefined;
}

export function httpModuleLoader(options?: HttpModuleLoaderOptions): PyretModuleLoader {
  const fetchImpl =
    options?.fetch ??
    (typeof globalThis !== 'undefined' && typeof (globalThis as any).fetch === 'function'
      ? ((globalThis as any).fetch.bind(globalThis) as NonNullable<HttpModuleLoaderOptions['fetch']>)
      : undefined);
  const allowed =
    options?.allowOrigins && options.allowOrigins.length > 0
      ? new Set(options.allowOrigins.map((o) => new URL(o).origin))
      : undefined;
  const inflight = new Map<string, Promise<string>>();

  const fetchCached = async (targetUrl: string): Promise<string> => {
    if (!fetchImpl) {
      throw new Error(`No fetch implementation available to load '${targetUrl}'`);
    }
    if (allowed) {
      const origin = new URL(targetUrl).origin;
      if (!allowed.has(origin)) {
        throw new Error(`Origin '${origin}' is not permitted by httpModuleLoader allowOrigins`);
      }
    }
    let p = inflight.get(targetUrl);
    if (!p) {
      p = (async () => {
        const resp = await fetchImpl(targetUrl, options?.signal ? { signal: options.signal } : undefined);
        if (!resp.ok) {
          throw new Error(`HTTP ${resp.status} loading '${targetUrl}'`);
        }
        return await resp.text();
      })();
      inflight.set(targetUrl, p);
    }
    return await p;
  };

  return async (req: ModuleLoadRequest): Promise<ModuleLoadResult | undefined> => {
    const fbBase =
      options?.baseUrl ??
      (typeof globalThis !== 'undefined' &&
      (globalThis as any).location &&
      typeof (globalThis as any).location.href === 'string' &&
      /^https?:\/\//i.test((globalThis as any).location.href)
        ? (globalThis as any).location.href
        : undefined);

    if (req.kind === 'url') {
      const mapped = applyUrlPrefixMap(req.args[0], options?.urlFileMap);
      const fullUrl = joinHttpOrPath('', mapped, fbBase);
      if (!/^https?:\/\//i.test(fullUrl)) return undefined;
      const text = await fetchCached(fullUrl);
      return {
        kind: 'pyret',
        canonicalUri: fullUrl,
        baseDir: new URL('.', fullUrl).toString(),
        text,
      };
    }

    if (req.kind === 'url-file') {
      const rawBase = applyUrlPrefixMap(req.args[0], options?.urlFileMap);
      const candidate = joinHttpOrPath(rawBase, req.args[1], fbBase);
      const fullUrl = applyUrlPrefixMap(candidate, options?.urlFileMap);
      if (!/^https?:\/\//i.test(fullUrl)) return undefined;
      const text = await fetchCached(fullUrl);
      return {
        kind: 'pyret',
        canonicalUri: fullUrl,
        baseDir: new URL('.', fullUrl).toString(),
        text,
      };
    }

    if (req.kind === 'file') {
      const effBase = /^https?:\/\//i.test(req.importerBaseDir) ? req.importerBaseDir : fbBase;
      if (!effBase || !/^https?:\/\//i.test(effBase)) return undefined;
      const fullUrl = applyUrlPrefixMap(joinHttpOrPath(effBase, req.args[0], fbBase), options?.urlFileMap);
      if (!/^https?:\/\//i.test(fullUrl)) return undefined;
      const text = await fetchCached(fullUrl);
      return {
        kind: 'pyret',
        canonicalUri: fullUrl,
        baseDir: new URL('.', fullUrl).toString(),
        text,
      };
    }

    if (req.kind === 'csv-url') {
      const mapped = applyUrlPrefixMap(req.args[0], options?.urlFileMap);
      const fullUrl = /^https?:\/\//i.test(mapped)
        ? mapped
        : joinHttpOrPath(req.importerBaseDir, mapped, fbBase);
      if (!/^https?:\/\//i.test(fullUrl)) return undefined;
      const text = await fetchCached(fullUrl);
      return { kind: 'csv', canonicalUri: fullUrl, text };
    }

    if (req.kind === 'csv-file') {
      const rawBase = applyUrlPrefixMap(req.args[0], options?.urlFileMap);
      const fullUrl = applyUrlPrefixMap(joinHttpOrPath(rawBase, req.args[1], fbBase), options?.urlFileMap);
      if (!/^https?:\/\//i.test(fullUrl)) return undefined;
      const text = await fetchCached(fullUrl);
      return { kind: 'csv', canonicalUri: fullUrl, text };
    }

    return undefined;
  };
}

export function hostRpcModuleLoader(
  readResource: (req: ModuleLoadRequest) => Promise<ModuleLoadResult | undefined>
): PyretModuleLoader {
  const cache = new Map<string, Promise<ModuleLoadResult | undefined>>();
  return (req: ModuleLoadRequest) => {
    const key = JSON.stringify([req.kind, req.importerBaseDir, req.args]);
    let p = cache.get(key);
    if (!p) {
      p = readResource(req);
      cache.set(key, p);
    }
    return p;
  };
}

export interface AsyncDependencyChaseInput {
  readonly uri: string;
  readonly source: string;
  readonly baseDir?: string;
}

export interface AsyncDependencyChaseOptions {
  readonly baseDir?: string;
  readonly projectDir?: string;
  readonly urlFileMode?: UrlFileMode;
  readonly modules?: Readonly<Record<string, string>>;
  readonly moduleAliases?: Readonly<Record<string, { readonly canonicalUri: string; readonly baseDir: string }>>;
  readonly resources?: Readonly<Record<string, string>>;
  readonly jsModules?: Readonly<Record<string, unknown>>;
  readonly jsSources?: Readonly<Record<string, string>>;
  readonly moduleLoader?: PyretModuleLoader;
  readonly unsafeJsModuleLoader?: UnsafeJsModuleLoader;
  readonly parsedAstCache?: Map<string, A.Program>;
}

export interface AsyncDependencyChaseResult {
  readonly modules: Record<string, string>;
  readonly moduleAliases: Record<string, { readonly canonicalUri: string; readonly baseDir: string }>;
  readonly resources: Record<string, string>;
  readonly jsModules: Record<string, unknown>;
  readonly jsSources: Record<string, string>;
  readonly parsedAstCache: Map<string, A.Program>;
}

export function astCacheKey(uri: string, source: string): string {
  return `${uri}\0${source.length}\0${sha256(source)}`;
}

export async function chaseModuleDependenciesAsync(
  roots: readonly AsyncDependencyChaseInput[],
  opts?: AsyncDependencyChaseOptions
): Promise<AsyncDependencyChaseResult> {
  const modules: Record<string, string> = { ...(opts?.modules ?? {}) };
  const moduleAliases: Record<string, { readonly canonicalUri: string; readonly baseDir: string }> = {
    ...(opts?.moduleAliases ?? {}),
  };
  const resources: Record<string, string> = { ...(opts?.resources ?? {}) };
  const jsModules: Record<string, unknown> = { ...(opts?.jsModules ?? {}) };
  const jsSources: Record<string, string> = { ...(opts?.jsSources ?? {}) };
  const parsedAstCache = opts?.parsedAstCache ?? new Map<string, A.Program>();
  const moduleLoader = opts?.moduleLoader;
  const unsafeJsLoader = opts?.unsafeJsModuleLoader;
  const rootBaseDir = opts?.baseDir ?? '.';
  const projectDir = opts?.projectDir ?? rootBaseDir;

  const visitedPyret = new Set<string>();
  const visitedJs = new Set<string>();
  const pyretQueue: { readonly uri: string; readonly source: string; readonly baseDir: string }[] = [];
  const jsQueue: { readonly uri: string; readonly source: string; readonly baseDir: string; readonly loc: Loc }[] = [];

  const enqueuePyret = (uri: string, source: string, baseDir: string): void => {
    const vKey = `${uri}\0${baseDir}\0${source.length}`;
    if (visitedPyret.has(vKey)) return;
    visitedPyret.add(vKey);
    pyretQueue.push({ uri, source, baseDir });
  };

  const enqueueJs = (uri: string, source: string, baseDir: string, loc: Loc): void => {
    const vKey = `${uri}\0${baseDir}`;
    if (visitedJs.has(vKey)) return;
    visitedJs.add(vKey);
    jsQueue.push({ uri, source, baseDir, loc });
  };

  for (const r of roots) {
    enqueuePyret(r.uri, r.source, r.baseDir ?? rootBaseDir);
  }

  const parseCached = (source: string, uri: string): A.Program | undefined => {
    const ck = astCacheKey(uri, source);
    const hit = parsedAstCache.get(ck);
    if (hit) return hit;
    try {
      const prog = staticSurfaceParse(source, uri);
      parsedAstCache.set(ck, prog);
      return prog;
    } catch (_e) {
      return undefined;
    }
  };

  const buildCurrentResolverOpts = (curBase: string): ModuleResolverOptions => ({
    baseDir: curBase,
    projectDir,
    urlFileMode: opts?.urlFileMode ?? 'local-if-present',
    modules,
    moduleAliases,
    resources,
    jsModules,
    jsSources,
    hermeticModules: true,
  });

  const handleImportSpec = async (
    impType: A.ImportType,
    importerUri: string,
    importerBaseDir: string,
    loc: Loc
  ): Promise<void> => {
    if (A.isSConstImport(impType)) {
      const m = impType.mod;
      if (
        m === 'builtin-prims' ||
        m === 'table' ||
        m === 'chart' ||
        isStaticTroveModule(m) ||
        isStaticJsTroveModule(m)
      ) {
        return;
      }
      const curOpts = buildCurrentResolverOpts(importerBaseDir);
      const regJs = tryResolveRegisteredJsModule([m, `${m}.js`], importerBaseDir, curOpts);
      if (regJs && regJs.kind === 'js-file') {
        enqueueJs(regJs.uri, regJs.source, regJs.baseDir, loc);
        return;
      }
      const virt = tryResolveVirtualModule([m, `${m}.arr`], importerBaseDir, curOpts);
      if (virt && virt.kind === 'user') {
        enqueuePyret(virt.uri, virt.source, virt.baseDir);
        return;
      }
      if (unsafeJsLoader) {
        let loaded: JsModuleLoadResult | undefined;
        try {
          loaded = await unsafeJsLoader({
            kind: 'const',
            specifier: m,
            importerUri,
            importerBaseDir,
          });
        } catch (e: any) {
          throw new StaticCompileError('module-load-error', String(e?.message || e), loc);
        }
        if (loaded) {
          if (loaded.kind === 'spec') {
            jsModules[m] = loaded.spec;
            jsModules[loaded.canonicalUri] = loaded.spec;
            enqueueJs(loaded.canonicalUri, `${LIVE_JS_MODULE_PREFIX}${loaded.canonicalUri}`, loaded.baseDir, loc);
          } else {
            jsSources[m] = loaded.source;
            jsSources[loaded.canonicalUri] = loaded.source;
            enqueueJs(loaded.canonicalUri, loaded.source, loaded.baseDir, loc);
          }
        }
      }
      return;
    }

    const kind = impType.kind;
    const args = impType.args;
    if (kind === 'repl') return;

    if (kind === 'project-path' && args.length === 1) {
      await handleImportSpec(new A.SSpecialImport(loc, 'file', args), importerUri, projectDir, loc);
      return;
    }

    if (kind === 'resource-csv-url' && args.length >= 1) {
      const target = args[0];
      if (Object.prototype.hasOwnProperty.call(resources, target)) return;
      if (moduleLoader) {
        let loaded: ModuleLoadResult | undefined;
        try {
          loaded = await moduleLoader({
            kind: 'csv-url',
            args,
            importerUri,
            importerBaseDir,
          });
        } catch (e: any) {
          throw new StaticCompileError('resource-load-error', String(e?.message || e), loc);
        }
        if (loaded && loaded.kind === 'csv') {
          resources[target] = loaded.text;
          resources[loaded.canonicalUri] = loaded.text;
        }
      }
      return;
    }

    if (kind === 'resource-csv-file' && args.length >= 2) {
      const joinedKey = `${args[0].replace(/\/+$/, '')}/${args[1]}`;
      const resolvedTarget = resolveCsvFileTarget(args[0], args[1], importerUri, importerBaseDir);
      if (
        Object.prototype.hasOwnProperty.call(resources, joinedKey) ||
        Object.prototype.hasOwnProperty.call(resources, resolvedTarget) ||
        Object.prototype.hasOwnProperty.call(resources, args[1])
      ) {
        return;
      }
      if (moduleLoader) {
        let loaded: ModuleLoadResult | undefined;
        try {
          loaded = await moduleLoader({
            kind: 'csv-file',
            args,
            importerUri,
            importerBaseDir,
          });
        } catch (e: any) {
          throw new StaticCompileError('resource-load-error', String(e?.message || e), loc);
        }
        if (loaded && loaded.kind === 'csv') {
          resources[joinedKey] = loaded.text;
          resources[resolvedTarget] = loaded.text;
          resources[loaded.canonicalUri] = loaded.text;
        }
      }
      return;
    }

    if ((kind === 'file' && args.length === 1) || (kind === 'url' && args.length === 1) || (kind === 'url-file' && args.length === 2)) {
      const curOpts = buildCurrentResolverOpts(importerBaseDir);
      try {
        const already = resolveModuleImport(impType, importerBaseDir, curOpts, loc);
        if (already.kind === 'user') {
          enqueuePyret(already.uri, already.source, already.baseDir);
          return;
        }
      } catch (_miss) {}

      if (moduleLoader) {
        let loaded: ModuleLoadResult | undefined;
        try {
          loaded = await moduleLoader({
            kind,
            args,
            importerUri,
            importerBaseDir,
          });
        } catch (e: any) {
          throw new StaticCompileError('module-load-error', String(e?.message || e), loc);
        }
        if (loaded && loaded.kind === 'pyret') {
          const aliasTarget = { canonicalUri: loaded.canonicalUri, baseDir: loaded.baseDir };
          modules[loaded.canonicalUri] = loaded.text;
          moduleAliases[loaded.canonicalUri] = aliasTarget;
          if (kind === 'url') {
            moduleAliases[args[0]] = aliasTarget;
          } else if (kind === 'url-file') {
            const normBase = args[0].endsWith('/') ? args[0] : `${args[0]}/`;
            let remoteKey = `${normBase}${args[1]}`;
            if (args[0].startsWith('/') && !args[0].startsWith('//')) {
              remoteKey = posixNormalize(remoteKey);
            } else {
              try {
                remoteKey = new URL(args[1], normBase).toString();
              } catch (_e) {}
            }
            moduleAliases[remoteKey] = aliasTarget;
          } else if (kind === 'file') {
            if (/^https?:\/\//i.test(importerBaseDir)) {
              const joinedUrl = new URL(
                args[0],
                importerBaseDir.endsWith('/') ? importerBaseDir : `${importerBaseDir}/`
              ).toString();
              moduleAliases[joinedUrl] = aliasTarget;
            } else {
              moduleAliases[posixNormalize(`${importerBaseDir}/${args[0]}`)] = aliasTarget;
            }
          }
          enqueuePyret(loaded.canonicalUri, loaded.text, loaded.baseDir);
        }
      }
      return;
    }

    if ((kind === 'js-file' || kind === 'js-url' || kind === 'js-http') && args.length === 1) {
      const specStr = args[0];
      const curOpts = buildCurrentResolverOpts(importerBaseDir);
      try {
        const alreadyJs = resolveModuleImport(impType, importerBaseDir, curOpts, loc);
        if (alreadyJs.kind === 'js-file' && alreadyJs.builtinJsName === undefined) {
          enqueueJs(alreadyJs.uri, alreadyJs.source, alreadyJs.baseDir, loc);
        }
        return;
      } catch (_miss) {}

      if (unsafeJsLoader) {
        let loaded: JsModuleLoadResult | undefined;
        try {
          loaded = await unsafeJsLoader({
            kind,
            specifier: specStr,
            importerUri,
            importerBaseDir,
          });
        } catch (e: any) {
          throw new StaticCompileError('module-load-error', String(e?.message || e), loc);
        }
        if (loaded) {
          const aliasKeys = [loaded.canonicalUri, specStr];
          if (kind === 'js-file') {
            if (/^https?:\/\//i.test(importerBaseDir)) {
              const baseWithSlash = importerBaseDir.endsWith('/') ? importerBaseDir : `${importerBaseDir}/`;
              const rc = specStr.endsWith('.js') ? specStr : `${specStr}.js`;
              aliasKeys.push(new URL(rc, baseWithSlash).toString());
            } else {
              const rc = specStr.endsWith('.js') ? specStr : `${specStr}.js`;
              aliasKeys.push(posixNormalize(`${importerBaseDir}/${rc}`));
            }
          }
          if (loaded.kind === 'spec') {
            for (const ak of aliasKeys) jsModules[ak] = loaded.spec;
            enqueueJs(loaded.canonicalUri, `${LIVE_JS_MODULE_PREFIX}${loaded.canonicalUri}`, loaded.baseDir, loc);
          } else {
            for (const ak of aliasKeys) jsSources[ak] = loaded.source;
            enqueueJs(loaded.canonicalUri, loaded.source, loaded.baseDir, loc);
          }
        }
      }
    }
  };

  while (pyretQueue.length > 0 || jsQueue.length > 0) {
    while (pyretQueue.length > 0) {
      const item = pyretQueue.shift()!;
      const prog = parseCached(item.source, item.uri);
      if (!prog) continue;
      if (prog._use && prog._use.mod) {
        await handleImportSpec(prog._use.mod, item.uri, item.baseDir, prog._use.l);
      }
      for (const imp of prog.imports) {
        if (A.isSInclude(imp)) {
          await handleImportSpec(imp.mod, item.uri, item.baseDir, imp.l);
        } else if (!A.isSIncludeFrom(imp) && (imp as any).file) {
          await handleImportSpec((imp as any).file, item.uri, item.baseDir, imp.l);
        }
      }
    }
    while (jsQueue.length > 0) {
      const jItem = jsQueue.shift()!;
      let desc;
      try {
        desc = loadJsModuleDescriptor(jItem.source, jItem.uri, jItem.loc, jsModules);
      } catch (_e) {
        continue;
      }
      for (const req of desc.requires) {
        const impSpec = originToImportType(req.origin, jItem.loc);
        await handleImportSpec(impSpec, jItem.uri, jItem.baseDir, jItem.loc);
      }
      for (const orig of desc.importedTypeOrigins) {
        const impSpec = originToImportType(orig, jItem.loc);
        await handleImportSpec(impSpec, jItem.uri, jItem.baseDir, jItem.loc);
      }
    }
  }

  return {
    modules,
    moduleAliases,
    resources,
    jsModules,
    jsSources,
    parsedAstCache,
  };
}

export { dummyLoc };
