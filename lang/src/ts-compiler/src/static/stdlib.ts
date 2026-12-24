const registeredTroveSources = new Map<string, string>();
const registeredJsTroveSources = new Map<string, string>();

let discoveredDiskTroveNames: Set<string> | undefined = undefined;
let discoveredDiskJsTroveNames: Set<string> | undefined = undefined;

function isValidTroveModName(modName: string): boolean {
  return /^[A-Za-z0-9-]+$/.test(modName);
}

function isNodeEnv(): boolean {
  return typeof process !== 'undefined' && Boolean(process.versions && process.versions.node);
}

function findTroveArrDir(): string | undefined {
  if (!isNodeEnv()) return undefined;
  const fsMod = require('fs');
  const pathMod = require('path');
  const roots = [
    pathMod.join(__dirname, '..', '..', '..'),
    pathMod.join(__dirname, '..', '..', '..', '..'),
  ];
  for (const r of roots) {
    const dir = pathMod.join(r, 'src', 'arr', 'static-trove');
    if (fsMod.existsSync(dir)) return dir;
  }
  return undefined;
}

function findJsTroveDirs(): string[] {
  if (!isNodeEnv()) return [];
  const fsMod = require('fs');
  const pathMod = require('path');
  const candidates = [
    pathMod.join(__dirname, 'trove'),
    pathMod.join(__dirname, '..', '..', '..', 'build', 'ts-compiler', 'static', 'trove'),
    pathMod.join(__dirname, '..', '..', '..', '..', 'build', 'ts-compiler', 'static', 'trove'),
  ];
  return candidates.filter((d) => fsMod.existsSync(d));
}

function getDiskTroveSet(): Set<string> {
  if (discoveredDiskTroveNames !== undefined) return discoveredDiskTroveNames;
  const out = new Set<string>();
  const dir = findTroveArrDir();
  if (dir !== undefined) {
    const fsMod = require('fs');
    for (const f of fsMod.readdirSync(dir) as string[]) {
      if (f.endsWith('.arr')) out.add(f.slice(0, -4));
    }
  }
  discoveredDiskTroveNames = out;
  return out;
}

function getDiskJsTroveSet(): Set<string> {
  if (discoveredDiskJsTroveNames !== undefined) return discoveredDiskJsTroveNames;
  const out = new Set<string>();
  const fsMod = isNodeEnv() ? require('fs') : undefined;
  for (const dir of findJsTroveDirs()) {
    for (const f of fsMod.readdirSync(dir) as string[]) {
      if (f.endsWith('.js')) out.add(f.slice(0, -3));
    }
  }
  discoveredDiskJsTroveNames = out;
  return out;
}

export function registerStaticTroveSource(modName: string, src: string): void {
  registeredTroveSources.set(modName, src);
}

export function registerStaticJsTroveSource(modName: string, src: string): void {
  registeredJsTroveSources.set(modName, src);
}

export function isStaticTroveModule(modName: string): boolean {
  if (!isValidTroveModName(modName)) return false;
  return registeredTroveSources.has(modName) || getDiskTroveSet().has(modName);
}

export function isStaticJsTroveModule(modName: string): boolean {
  if (!isValidTroveModName(modName)) return false;
  return registeredJsTroveSources.has(modName) || getDiskJsTroveSet().has(modName);
}

export function getStaticTroveSource(modName: string): string | undefined {
  if (!isValidTroveModName(modName)) return undefined;
  const cached = registeredTroveSources.get(modName);
  if (cached !== undefined) return cached;
  if (!getDiskTroveSet().has(modName)) return undefined;
  const dir = findTroveArrDir();
  if (dir !== undefined) {
    const fsMod = require('fs');
    const pathMod = require('path');
    const candidate = pathMod.join(dir, `${modName}.arr`);
    if (fsMod.existsSync(candidate)) {
      const src: string = fsMod.readFileSync(candidate, 'utf8');
      registeredTroveSources.set(modName, src);
      return src;
    }
  }
  return undefined;
}

export function getStaticJsTroveSource(modName: string): string | undefined {
  if (!isValidTroveModName(modName)) return undefined;
  const cached = registeredJsTroveSources.get(modName);
  if (cached !== undefined) return cached;
  if (!getDiskJsTroveSet().has(modName)) return undefined;
  const fsMod = require('fs');
  const pathMod = require('path');
  for (const dir of findJsTroveDirs()) {
    const candidate = pathMod.join(dir, `${modName}.js`);
    if (fsMod.existsSync(candidate)) {
      const src: string = fsMod.readFileSync(candidate, 'utf8');
      registeredJsTroveSources.set(modName, src);
      return src;
    }
  }
  return undefined;
}
