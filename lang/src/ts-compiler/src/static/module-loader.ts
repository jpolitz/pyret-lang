import * as A from '../ast';
import { sha256 } from '../sha256';
import { Loc, dummyLoc } from '../srcloc';
import { StaticCompileError } from './errors';
import { CoreProgram } from './ir';
import { UrlFileMode } from './resource-loader';
import { getStaticJsTroveSource, isStaticJsTroveModule, isStaticTroveModule } from './stdlib';

export type { UrlFileMode };

export interface ModuleResolverOptions {
  readonly baseDir?: string;
  readonly projectDir?: string;
  readonly compiledDir?: string;
  readonly compiledReadOnlyDirs?: readonly string[];
  readonly urlFileMode?: UrlFileMode;
  readonly modules?: Readonly<Record<string, string>>;
  readonly resources?: Readonly<Record<string, string>>;
  readonly onResolvedLocalPath?: (absPath: string) => void;
  readonly onResolvedRemoteUrl?: (url: string, contentHash: string) => void;
}

export type ResolvedModuleSpec =
  | { readonly kind: 'global' }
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

const STATIC_CACHE_VERSION = 'static-v2-p12-awaitable-ffi-23';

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
        if (raw && raw.uri === logicalUri && typeof raw.source === 'string') {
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
      version: STATIC_CACHE_VERSION,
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

export function resolveModuleImport(
  impType: A.ImportType,
  importerDir: string | undefined,
  opts: ModuleResolverOptions | undefined,
  loc: Loc
): ResolvedModuleSpec {
  const urlMode: UrlFileMode = opts?.urlFileMode ?? 'local-if-present';
  const effDir = importerDir ?? opts?.baseDir ?? (isNodeRuntime() ? process.cwd() : '.');

  if (A.isSConstImport(impType)) {
    const m = impType.mod;
    if (m === 'global' || m === 'empty-context') {
      return { kind: 'global' };
    }
    if (m === 'table') {
      return { kind: 'trove', modName: 'tables' };
    }
    if (m === 'chart') {
      return { kind: 'trove', modName: 'charts' };
    }
    if (m === 'essentials2020' || m === 'essentials2021' || m === 'starter2024') {
      return { kind: 'trove', modName: 'starter2024' };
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
    const virt = tryResolveVirtualModule([m, `${m}.arr`], effDir, opts);
    if (virt) return virt;
    throw new StaticCompileError('module-load-error', `Unknown module '${m}'`, loc);
  }

  const kind = impType.kind;
  const args = impType.args;

  if (kind === 'resource-csv-url' || kind === 'resource-csv-file') {
    return { kind: 'resource-csv', spec: impType };
  }

  if (kind === 'npm' || kind === 'js-http' || kind === 'my-gdrive' || kind === 'shared-gdrive') {
    if (kind === 'npm' && args.length >= 1 && isNodeRuntime() && !/^https?:\/\//i.test(effDir)) {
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
    const projDir = opts?.projectDir ?? (isNodeRuntime() ? process.cwd() : effDir);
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
    const joinedPosix = posixNormalize(`${effDir}/${relPath}`);
    const virt = tryResolveVirtualModule([joinedPosix, relPath], effDir, opts);
    if (virt) return virt;
    if (isNodeRuntime()) {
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
      if (isNodeRuntime() && !/^https?:\/\//i.test(effDir)) {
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
      if (isNodeRuntime() && !/^https?:\/\//i.test(effDir)) {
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
    const relCands = relPath.endsWith('.js') ? [relPath] : [`${relPath}.js`, relPath];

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
      const urlCands = relCands.map((rc) => new URL(rc, baseWithSlash).toString());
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

    const joinedPosixCands = relCands.map((rc) => posixNormalize(`${effDir}/${rc}`));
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

    if (isNodeRuntime() && effDir !== 'builtin-trove://') {
      const pathMod = require('path');
      const absCands = relCands.map((rc) => pathMod.resolve(effDir, rc));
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
        "Static Pyret requires a 'use context static-pyret' or 'use context starter2024' header",
        prog.l
      );
    }
    return;
  }
  const kind = prog._use.n.toname();
  const isExplicitStatic =
    (kind === 'context' || kind === 'language') &&
    A.isSConstImport(prog._use.mod) &&
    prog._use.mod.mod === 'static-pyret';
  if (isExplicitStatic && !staticFlagEnabled) {
    throw new StaticCompileError(
      'mode-mismatch',
      "Context 'static-pyret' requires Static Pyret mode (-static / --static)",
      prog._use.l
    );
  }
  if (!staticFlagEnabled) {
    return;
  }
  if (isExplicitStatic) {
    return;
  }
  if (kind === 'context') {
    if (A.isSConstImport(prog._use.mod)) {
      const m = prog._use.mod.mod;
      if (
        m === 'starter2024' ||
        m === 'essentials2020' ||
        m === 'essentials2021' ||
        m === 'empty-context' ||
        m === 'global' ||
        isStaticTroveModule(m)
      ) {
        return;
      }
    } else if (A.isSSpecialImport(prog._use.mod)) {
      const sk = prog._use.mod.kind;
      if (sk === 'file' || sk === 'url' || sk === 'url-file') {
        return;
      }
    }
  }
  throw new StaticCompileError(
    'mode-mismatch',
    `Unsupported use header in Static Pyret`,
    prog._use.l
  );
}

export interface CachedStaticBuild {
  readonly program: any;
  readonly jsCode: string;
  readonly hasCheckLog: boolean;
}

interface CacheDepFile {
  readonly path: string;
  readonly mtimeMs: number;
  readonly size: number;
  readonly sha256: string;
}

interface CacheManifest {
  readonly version: string;
  readonly files: readonly CacheDepFile[];
  readonly irJson: string;
  readonly jsCode: string;
  readonly hasCheckLog: boolean;
}

function serializeIr(p: any): string {
  return JSON.stringify(p, (_k, v) => (typeof v === 'bigint' ? { __bi: v.toString() } : v));
}

function deserializeIr(s: string): any {
  return JSON.parse(s, (_k, v) =>
    v && typeof v === 'object' && typeof v.__bi === 'string' && Object.keys(v).length === 1
      ? BigInt(v.__bi)
      : v
  );
}

let cachedEffectiveVersion: string | undefined = undefined;

function getEffectiveCacheVersion(): string {
  if (cachedEffectiveVersion !== undefined) return cachedEffectiveVersion;
  if (!isNodeRuntime()) {
    cachedEffectiveVersion = STATIC_CACHE_VERSION;
    return cachedEffectiveVersion;
  }
  try {
    const fsMod = require('fs');
    const pathMod = require('path');
    const parts: string[] = [STATIC_CACHE_VERSION];
    const dirJsFiles = (fsMod.readdirSync(__dirname) as string[])
      .filter((f) => f.endsWith('.js'))
      .sort();
    for (const f of dirJsFiles) {
      const p = pathMod.join(__dirname, f);
      const st = fsMod.statSync(p);
      if (st.isFile()) {
        parts.push(`${f}:${Math.floor(st.mtimeMs)}:${st.size}`);
      }
    }
    const troveCandidates = [
      pathMod.join(__dirname, '..', '..', '..', 'src', 'arr', 'static-trove'),
      pathMod.join(__dirname, '..', '..', '..', '..', 'src', 'arr', 'static-trove'),
    ];
    for (const td of troveCandidates) {
      if (fsMod.existsSync(td)) {
        const names = fsMod.readdirSync(td).sort();
        for (const nm of names) {
          if (nm.endsWith('.arr')) {
            const st = fsMod.statSync(pathMod.join(td, nm));
            parts.push(`${nm}:${Math.floor(st.mtimeMs)}:${st.size}`);
          }
        }
        break;
      }
    }
    cachedEffectiveVersion = sha256(parts.join('|'));
  } catch (_e) {
    cachedEffectiveVersion = STATIC_CACHE_VERSION;
  }
  return cachedEffectiveVersion;
}

function cacheFilePath(compiledDir: string, entryPath: string, flagsKey: string): string {
  const pathMod = require('path');
  const key = sha256(`${getEffectiveCacheVersion()}|${entryPath}|${flagsKey}`);
  return pathMod.join(compiledDir, `static-v2-${key}.json`);
}

export function tryLoadCachedBuild(
  compiledDir: string | undefined,
  entryPath: string,
  flagsKey: string,
  entrySrc?: string
): CachedStaticBuild | undefined {
  if (!compiledDir || !isNodeRuntime()) return undefined;
  const fsMod = require('fs');
  try {
    const ver = getEffectiveCacheVersion();
    const manifestPath = cacheFilePath(compiledDir, entryPath, flagsKey);
    if (!fsMod.existsSync(manifestPath)) return undefined;
    const raw = JSON.parse(fsMod.readFileSync(manifestPath, 'utf8')) as CacheManifest;
    if (raw.version !== ver) return undefined;
    const entrySrcHash = entrySrc !== undefined ? sha256(entrySrc) : undefined;
    let sawEntry = false;
    for (const dep of raw.files) {
      if (!dep.sha256 || !fsMod.existsSync(dep.path)) return undefined;
      const st = fsMod.statSync(dep.path);
      if (st.size !== dep.size) {
        return undefined;
      }
      const diskHash = sha256(fsMod.readFileSync(dep.path, 'utf8'));
      if (diskHash !== dep.sha256) {
        return undefined;
      }
      if (dep.path === entryPath) {
        sawEntry = true;
        if (entrySrcHash !== undefined && entrySrcHash !== dep.sha256) {
          return undefined;
        }
      }
    }
    if (entrySrcHash !== undefined && !sawEntry) return undefined;
    const program = deserializeIr(raw.irJson);
    return {
      program,
      jsCode: raw.jsCode,
      hasCheckLog: Boolean(raw.hasCheckLog),
    };
  } catch (_e) {
    return undefined;
  }
}

export function saveCachedBuild(
  compiledDir: string | undefined,
  entryPath: string,
  flagsKey: string,
  localPaths: readonly string[],
  hasRemoteDeps: boolean,
  program: any,
  jsCode: string,
  hasCheckLog: boolean,
  entrySrc?: string
): void {
  if (!compiledDir || hasRemoteDeps || !isNodeRuntime()) return;
  const fsMod = require('fs');
  try {
    const entrySrcHash = entrySrc !== undefined ? sha256(entrySrc) : undefined;
    if (entrySrcHash !== undefined) {
      if (!fsMod.existsSync(entryPath)) return;
      const diskEntryHash = sha256(fsMod.readFileSync(entryPath, 'utf8'));
      if (diskEntryHash !== entrySrcHash) return;
    }
    fsMod.mkdirSync(compiledDir, { recursive: true });
    const uniquePaths = Array.from(new Set([entryPath, ...localPaths]));
    const files: CacheDepFile[] = [];
    for (const p of uniquePaths) {
      const st = fsMod.statSync(p);
      const diskHash = sha256(fsMod.readFileSync(p, 'utf8'));
      files.push({ path: p, mtimeMs: Math.floor(st.mtimeMs), size: st.size, sha256: diskHash });
    }
    const manifest: CacheManifest = {
      version: getEffectiveCacheVersion(),
      files,
      irJson: serializeIr(program),
      jsCode,
      hasCheckLog,
    };
    const manifestPath = cacheFilePath(compiledDir, entryPath, flagsKey);
    fsMod.writeFileSync(manifestPath, JSON.stringify(manifest), 'utf8');
  } catch (_e) {}
}

export { dummyLoc };
