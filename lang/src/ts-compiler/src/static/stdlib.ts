const registeredTroveSources = new Map<string, string>();
const registeredJsTroveSources = new Map<string, string>();

export const STATIC_JS_TROVE_MODULE_NAMES: readonly string[] = [
  'charts-vega',
  'csv-lib',
  'filesystem-lib',
  'image-lib',
  'json-lib',
  'prelude-lib',
  'reactor-lib',
  'sheets-lib',
  'string-dict-lib',
  'system-lib',
];

const KNOWN_JS_TROVE_SET = new Set<string>(STATIC_JS_TROVE_MODULE_NAMES);

export const STATIC_TROVE_MODULE_NAMES: readonly string[] = [
  'empty-context',
  'option',
  'either',
  'pick',
  'constants',
  'equality',
  'valueskeleton',
  'srcloc',
  'color',
  'lists',
  'math',
  'format',
  'tables',
  'data-source',
  'matrices',
  'statistics',
  'arrays',
  'sets',
  'string-dict',
  'str-dict',
  's-exp-structs',
  's-exp',
  'json-structs',
  'json',
  'pprint',
  'image-structs',
  'image',
  'image-typed',
  'charts',
  'reactor-events',
  'reactors',
  'csv',
  'filesystem',
  'file',
  'filelib',
  'pathlib',
  'system',
  'iolib',
  'error',
  'global',
  'timing',
  'prelude',
  'gdrive-sheets',
  'world',
  'starter2024',
  'essentials2024',
  'dcic2024',
];

const KNOWN_TROVE_SET = new Set<string>(STATIC_TROVE_MODULE_NAMES);

export function registerStaticTroveSource(modName: string, src: string): void {
  registeredTroveSources.set(modName, src);
}

export function registerStaticJsTroveSource(modName: string, src: string): void {
  registeredJsTroveSources.set(modName, src);
}

export function isStaticTroveModule(modName: string): boolean {
  return KNOWN_TROVE_SET.has(modName);
}

export function isStaticJsTroveModule(modName: string): boolean {
  return KNOWN_JS_TROVE_SET.has(modName);
}

export function getStaticTroveSource(modName: string): string | undefined {
  const cached = registeredTroveSources.get(modName);
  if (cached !== undefined) return cached;
  if (!KNOWN_TROVE_SET.has(modName)) return undefined;
  if (typeof process !== 'undefined' && process.versions && process.versions.node) {
    const fsMod = require('fs');
    const pathMod = require('path');
    const roots = [
      pathMod.join(__dirname, '..', '..', '..'),
      pathMod.join(__dirname, '..', '..', '..', '..'),
    ];
    for (const r of roots) {
      const candidate = pathMod.join(r, 'src', 'arr', 'static-trove', `${modName}.arr`);
      if (fsMod.existsSync(candidate)) {
        const src: string = fsMod.readFileSync(candidate, 'utf8');
        registeredTroveSources.set(modName, src);
        return src;
      }
    }
  }
  return undefined;
}

export function getStaticJsTroveSource(modName: string): string | undefined {
  const cached = registeredJsTroveSources.get(modName);
  if (cached !== undefined) return cached;
  if (!KNOWN_JS_TROVE_SET.has(modName)) return undefined;
  if (typeof process !== 'undefined' && process.versions && process.versions.node) {
    const fsMod = require('fs');
    const pathMod = require('path');
    const candidates = [
      pathMod.join(__dirname, 'trove', `${modName}.js`),
      pathMod.join(__dirname, '..', '..', '..', 'build', 'ts-compiler', 'static', 'trove', `${modName}.js`),
      pathMod.join(__dirname, '..', '..', '..', '..', 'build', 'ts-compiler', 'static', 'trove', `${modName}.js`),
    ];
    for (const candidate of candidates) {
      if (fsMod.existsSync(candidate)) {
        const src: string = fsMod.readFileSync(candidate, 'utf8');
        registeredJsTroveSources.set(modName, src);
        return src;
      }
    }
  }
  return undefined;
}
