import * as A from '../ast';
import { jsnums } from '../interop/js-numbers';
import { Loc, dummyLoc } from '../srcloc';
import { StaticCompileError } from './errors';
import { NumVal } from './ir';
import { floatToBits } from './wire';

export type ResourceColBase = 'Number' | 'String' | 'Boolean' | 'Any';

export interface ResourceCsvColumnSpec {
  readonly base: ResourceColBase;
  readonly optional?: boolean;
}

export interface ResourceCsvOptions {
  readonly header?: boolean;
  readonly infer?: boolean;
  readonly headers?: string[];
  readonly skipRows?: number;
  readonly emptyStringsAsNone?: boolean;
  readonly columns?: Record<string, ResourceCsvColumnSpec>;
}

export type ParsedCsvCell =
  | { readonly kind: 'num'; readonly val: NumVal }
  | { readonly kind: 'str'; readonly val: string }
  | { readonly kind: 'bool'; readonly val: boolean }
  | { readonly kind: 'none' }
  | { readonly kind: 'some'; readonly inner: ParsedCsvCell };

export interface LoadedCsvResource {
  readonly uri: string;
  readonly headers: readonly string[];
  readonly colSpecs: readonly ResourceCsvColumnSpec[];
  readonly rawDataRows: readonly (readonly string[])[];
  readonly typedRows: readonly (readonly ParsedCsvCell[])[];
}

const registeredCsvResources = new Map<string, string>();

export function registerCsvResource(key: string, csvText: string): void {
  registeredCsvResources.set(key, csvText);
}

export function getRegisteredCsvResource(key: string): string | undefined {
  return registeredCsvResources.get(key);
}

function unwrapSimpleExpr(e0: A.Expr): A.Expr {
  let e = e0;
  while (A.isSParen(e) || A.isSHintExp(e)) {
    e = A.isSParen(e) ? e.expr : e.exp;
  }
  return e;
}

function parseColSpecFromString(raw: string, loc: Loc): ResourceCsvColumnSpec {
  const s = raw.trim();
  const optMatch = /^Option<\s*(Number|String|Boolean|Any)\s*>$/i.exec(s);
  if (optMatch) {
    const b = optMatch[1][0].toUpperCase() + optMatch[1].slice(1).toLowerCase();
    return { base: b as ResourceColBase, optional: true };
  }
  if (/^(number|num)$/i.test(s)) return { base: 'Number' };
  if (/^(string|str)$/i.test(s)) return { base: 'String' };
  if (/^(boolean|bool)$/i.test(s)) return { base: 'Boolean' };
  if (/^any$/i.test(s)) return { base: 'Any' };
  throw new StaticCompileError('malformed-resource', `Unsupported column type '${raw}' in resource options`, loc);
}

function parseColSpecExpr(e0: A.Expr): ResourceCsvColumnSpec {
  const e = unwrapSimpleExpr(e0);
  if (A.isSStr(e)) {
    return parseColSpecFromString(e.s, e.l);
  }
  if (A.isSId(e)) {
    return parseColSpecFromString(e.id.toname(), e.l);
  }
  if (A.isSInstantiate(e) && A.isSId(e.expr) && e.expr.id.toname() === 'Option' && e.params.length === 1) {
    const p = e.params[0];
    if (A.isAName(p)) {
      const inner = parseColSpecFromString(p.id.toname(), e.l);
      return { base: inner.base, optional: true };
    }
    if (A.isAAny(p)) {
      return { base: 'Any', optional: true };
    }
  }
  throw new StaticCompileError('malformed-resource', 'Invalid column type specification in resource options', e.l);
}

function extractStringListExpr(e0: A.Expr): string[] {
  const e = unwrapSimpleExpr(e0);
  if (A.isSConstruct(e) || A.isSArray(e)) {
    return e.values.map((v) => {
      const uv = unwrapSimpleExpr(v);
      if (!A.isSStr(uv)) {
        throw new StaticCompileError('malformed-resource', "Expected string literal in 'headers' list", uv.l);
      }
      return uv.s;
    });
  }
  throw new StaticCompileError('malformed-resource', "'headers' option must be a [list: ...] of string literals", e.l);
}

export function extractResourceCsvOptions(e0: A.Expr): ResourceCsvOptions {
  const e = unwrapSimpleExpr(e0);
  if (!A.isSObj(e)) {
    throw new StaticCompileError('malformed-resource', 'Resource options must be an object literal { ... }', e.l);
  }
  let header: boolean | undefined;
  let infer: boolean | undefined;
  let headers: string[] | undefined;
  let skipRows: number | undefined;
  let emptyStringsAsNone: boolean | undefined;
  let columns: Record<string, ResourceCsvColumnSpec> | undefined;

  for (const f of e.fields) {
    if (!A.isSDataField(f)) {
      throw new StaticCompileError('malformed-resource', 'Resource options only allow data fields', f.l);
    }
    const val = unwrapSimpleExpr(f.value);
    if (f.name === 'header') {
      if (!A.isSBool(val)) throw new StaticCompileError('malformed-resource', "'header' option must be a Boolean literal", val.l);
      header = val.b;
    } else if (f.name === 'infer') {
      if (!A.isSBool(val)) throw new StaticCompileError('malformed-resource', "'infer' option must be a Boolean literal", val.l);
      infer = val.b;
    } else if (f.name === 'empty-strings-as-none' || f.name === 'emptyStringsAsNone') {
      if (!A.isSBool(val)) throw new StaticCompileError('malformed-resource', `'${f.name}' must be a Boolean literal`, val.l);
      emptyStringsAsNone = val.b;
    } else if (f.name === 'skip-rows' || f.name === 'skipRows') {
      if (!A.isSNum(val) || !jsnums.isInteger(val.n) || jsnums.isNegative(val.n)) {
        throw new StaticCompileError('malformed-resource', `'${f.name}' must be a non-negative integer literal`, val.l);
      }
      skipRows = jsnums.toFixnum(val.n);
    } else if (f.name === 'headers') {
      headers = extractStringListExpr(val);
    } else if (f.name === 'columns') {
      if (!A.isSObj(val)) {
        throw new StaticCompileError('malformed-resource', "'columns' option must be an object literal", val.l);
      }
      const colsObj: Record<string, ResourceCsvColumnSpec> = {};
      for (const cf of val.fields) {
        if (!A.isSDataField(cf)) {
          throw new StaticCompileError('malformed-resource', "'columns' entries must be data fields", cf.l);
        }
        colsObj[cf.name] = parseColSpecExpr(cf.value);
      }
      columns = colsObj;
    } else {
      throw new StaticCompileError('malformed-resource', `Unknown resource option '${f.name}'`, f.l);
    }
  }

  return { header, infer, headers, skipRows, emptyStringsAsNone, columns };
}

export function parseRfc4180Csv(raw: string): string[][] {
  const rows: string[][] = [];
  let text = raw;
  if (text.length > 0 && text.charCodeAt(0) === 0xFEFF) {
    text = text.slice(1);
  }
  const n = text.length;
  if (n === 0) return rows;

  let curRow: string[] = [];
  let curField = '';
  let inQuotes = false;
  let i = 0;

  while (i < n) {
    const ch = text[i];
    if (inQuotes) {
      if (ch === '"') {
        if (i + 1 < n && text[i + 1] === '"') {
          curField += '"';
          i += 2;
        } else {
          inQuotes = false;
          i++;
        }
      } else {
        curField += ch;
        i++;
      }
    } else {
      if (ch === '"' && curField.length === 0) {
        inQuotes = true;
        i++;
      } else if (ch === ',') {
        curRow.push(curField);
        curField = '';
        i++;
      } else if (ch === '\r') {
        curRow.push(curField);
        rows.push(curRow);
        curRow = [];
        curField = '';
        if (i + 1 < n && text[i + 1] === '\n') i += 2;
        else i++;
      } else if (ch === '\n') {
        curRow.push(curField);
        rows.push(curRow);
        curRow = [];
        curField = '';
        i++;
      } else {
        curField += ch;
        i++;
      }
    }
  }

  if (inQuotes) {
    throw new StaticCompileError('csv-parse-error', 'Unterminated quoted field in CSV resource');
  }

  if (curField.length > 0 || curRow.length > 0) {
    curRow.push(curField);
    rows.push(curRow);
  }

  while (rows.length > 0 && rows[rows.length - 1].length === 1 && rows[rows.length - 1][0] === '') {
    rows.pop();
  }

  return rows;
}

function parsePyretNumericCell(raw: string): NumVal | undefined {
  const trimmed = raw.trim();
  if (trimmed === '') return undefined;
  if (/^0\d+$/.test(trimmed)) return undefined;
  const parsed = jsnums.fromString(trimmed);
  if (parsed === false) return undefined;
  if (jsnums.isRoughnum(parsed)) {
    const f = jsnums.toFixnum(parsed);
    if (!Number.isFinite(f)) return undefined;
    return { tag: 'rough', bits: floatToBits(f) };
  }
  const num = BigInt(String(jsnums.numerator(parsed)));
  const den = num === 0n ? 1n : BigInt(String(jsnums.denominator(parsed)));
  return { tag: 'exact', num, den };
}

function isPyretNumericCellStrictOrLeadingZero(raw: string, explicitCol: boolean): NumVal | undefined {
  const trimmed = raw.trim();
  if (trimmed === '') return undefined;
  if (!explicitCol && /^0\d+$/.test(trimmed)) return undefined;
  const parsed = jsnums.fromString(trimmed);
  if (parsed === false) return undefined;
  if (jsnums.isRoughnum(parsed)) {
    const f = jsnums.toFixnum(parsed);
    if (!Number.isFinite(f)) return undefined;
    return { tag: 'rough', bits: floatToBits(f) };
  }
  const num = BigInt(String(jsnums.numerator(parsed)));
  const den = num === 0n ? 1n : BigInt(String(jsnums.denominator(parsed)));
  return { tag: 'exact', num, den };
}

export function resolveCsvFileTarget(base: string, rel: string, callerUri?: string, explicitBaseDir?: string): string {
  if (/^https?:\/\//i.test(rel)) return rel;
  if (/^https?:\/\//i.test(base)) {
    const normBase = base.endsWith('/') ? base : `${base}/`;
    return new URL(rel, normBase).toString();
  }
  if (typeof process !== 'undefined' && process.versions && process.versions.node) {
    const pathMod = require('path');
    let baseDir = base;
    if (!pathMod.isAbsolute(baseDir)) {
      if (explicitBaseDir) {
        baseDir = pathMod.resolve(explicitBaseDir, baseDir);
      } else if (callerUri && callerUri !== 'interactions' && !callerUri.startsWith('builtin://') && pathMod.isAbsolute(callerUri)) {
        baseDir = pathMod.resolve(pathMod.dirname(callerUri), baseDir);
      } else {
        baseDir = pathMod.resolve(process.cwd(), baseDir);
      }
    }
    return pathMod.resolve(baseDir, rel);
  }
  const cleanBase = base.replace(/\/+$/, '');
  return `${cleanBase}/${rel}`;
}

export type UrlFileMode = 'all-remote' | 'all-local' | 'local-if-present';

export function fetchCsvSourceSync(
  target: string,
  overrideMap: Readonly<Record<string, string>> | undefined,
  loc: Loc = dummyLoc,
  urlFileMode: UrlFileMode = 'local-if-present',
  baseDir?: string,
  onResolvedLocalPath?: (absPath: string) => void,
  hermetic: boolean = false
): string {
  if (overrideMap && Object.prototype.hasOwnProperty.call(overrideMap, target)) {
    return overrideMap[target];
  }
  if (hermetic) {
    throw new StaticCompileError('resource-load-error', `CSV resource not loaded: '${target}'`, loc);
  }
  if (urlFileMode !== 'all-remote' || !(typeof process !== 'undefined' && process.versions && process.versions.node)) {
    const reg = registeredCsvResources.get(target);
    if (reg !== undefined) return reg;
  }

  if (typeof process !== 'undefined' && process.versions && process.versions.node) {
    const fsMod = require('fs');
    const pathMod = require('path');
    if (/^https?:\/\//i.test(target) || (target.startsWith('/') && !fsMod.existsSync(target))) {
      if (urlFileMode !== 'all-remote') {
        let pathname = target;
        if (/^https?:\/\//i.test(target)) {
          try {
            pathname = new URL(target).pathname;
          } catch (_e) {}
        }
        const relRoot = pathname.replace(/^\/+/, '');
        const bDir = baseDir || process.cwd();
        const cands: string[] = [];
        if (relRoot) cands.push(pathMod.resolve(bDir, relRoot));
        const baseName = pathMod.posix.basename(pathname);
        if (baseName) cands.push(pathMod.resolve(bDir, baseName));
        const dsIdx = pathname.indexOf('/datasets/');
        if (dsIdx >= 0) {
          const dsRel = pathname.slice(dsIdx + 1);
          cands.push(pathMod.resolve(bDir, dsRel));
          cands.push(pathMod.resolve(bDir, '..', dsRel));
          cands.push(pathMod.resolve(bDir, '../..', dsRel));
          cands.push(pathMod.resolve(bDir, '../../..', dsRel));
        }
        for (const cand of cands) {
          try {
            if (fsMod.existsSync(cand) && fsMod.statSync(cand).isFile()) {
              onResolvedLocalPath?.(fsMod.realpathSync(cand));
              return fsMod.readFileSync(cand, 'utf8');
            }
          } catch (_e) {}
        }
        if (urlFileMode === 'all-local') {
          throw new StaticCompileError('resource-load-error', `Failed to load local CSV for URL '${target}'`, loc);
        }
      }
      if (overrideMap && Object.prototype.hasOwnProperty.call(overrideMap, target)) {
        return overrideMap[target];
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
        const fetched: string = cp.execFileSync(process.execPath, ['-e', script, target], {
          encoding: 'utf8',
          maxBuffer: 32 * 1024 * 1024,
          stdio: ['ignore', 'pipe', 'pipe'],
        });
        registeredCsvResources.set(target, fetched);
        return fetched;
      } catch (e: any) {
        const detail = e && e.stderr ? String(e.stderr).trim() : e && e.message ? String(e.message) : String(e);
        throw new StaticCompileError('resource-load-error', `Failed to load CSV URL '${target}': ${detail}`, loc);
      }
    } else {
      const fsMod = require('fs');
      if (!fsMod.existsSync(target)) {
        throw new StaticCompileError('resource-load-error', `CSV file not found: '${target}'`, loc);
      }
      onResolvedLocalPath?.(fsMod.realpathSync(target));
      return fsMod.readFileSync(target, 'utf8');
    }
  }

  throw new StaticCompileError(
    'resource-load-error',
    `CSV resource '${target}' is not registered in browser/sandbox environment`,
    loc
  );
}

export function loadCsvResourceFromText(
  uri: string,
  rawCsv: string,
  opts: ResourceCsvOptions,
  loc: Loc = dummyLoc
): LoadedCsvResource {
  const parsedRows = parseRfc4180Csv(rawCsv);
  const skip = opts.skipRows ?? 0;
  const afterSkip = skip > 0 ? parsedRows.slice(skip) : parsedRows;
  const useHeader = opts.header !== false;
  const rawHeaderRow = useHeader ? (afterSkip[0] ?? []) : [];
  const rawDataRows = useHeader ? afterSkip.slice(1) : afterSkip;

  let width = opts.headers ? opts.headers.length : rawHeaderRow.length;
  if (width === 0 && rawDataRows.length > 0) {
    width = rawDataRows[0].length;
  }

  const headers: string[] = [];
  const seenHeaders = new Set<string>();
  for (let c = 0; c < width; c++) {
    let baseName = opts.headers
      ? opts.headers[c]
      : useHeader
        ? (rawHeaderRow[c] ?? '').trim()
        : `col-${c}`;
    if (!baseName) baseName = `col-${c}`;
    let h = baseName;
    let suffix = 2;
    while (seenHeaders.has(h)) {
      h = `${baseName}-${suffix++}`;
    }
    seenHeaders.add(h);
    headers.push(h);
  }

  const doInfer = opts.infer !== false;
  const colSpecs: ResourceCsvColumnSpec[] = headers.map((h, c) => {
    if (opts.columns && Object.prototype.hasOwnProperty.call(opts.columns, h)) {
      const explicit = opts.columns[h];
      let hasEmpty = false;
      for (let r = 0; r < rawDataRows.length; r++) {
        if ((rawDataRows[r][c] ?? '').trim() === '') {
          hasEmpty = true;
          break;
        }
      }
      if (explicit.optional !== undefined) return explicit;
      if ((explicit.base === 'Number' || explicit.base === 'Boolean') && hasEmpty) {
        return { base: explicit.base, optional: true };
      }
      if (explicit.base === 'String' && hasEmpty && Boolean(opts.emptyStringsAsNone)) {
        return { base: 'String', optional: true };
      }
      return explicit;
    }
    if (!doInfer) {
      return { base: 'String', optional: false };
    }
    let hasEmpty = false;
    const nonEmpty: string[] = [];
    for (let r = 0; r < rawDataRows.length; r++) {
      const cell = (rawDataRows[r][c] ?? '').trim();
      if (cell === '') hasEmpty = true;
      else nonEmpty.push(cell);
    }
    if (nonEmpty.length === 0) {
      return { base: 'String', optional: hasEmpty && Boolean(opts.emptyStringsAsNone) };
    }
    if (nonEmpty.every((v) => parsePyretNumericCell(v) !== undefined)) {
      return { base: 'Number', optional: hasEmpty };
    }
    if (nonEmpty.every((v) => /^(true|false)$/i.test(v))) {
      return { base: 'Boolean', optional: hasEmpty };
    }
    return { base: 'String', optional: hasEmpty && Boolean(opts.emptyStringsAsNone) };
  });

  const normalizedDataRows: string[][] = rawDataRows.map((row) => {
    const out: string[] = [];
    for (let c = 0; c < width; c++) {
      out.push(row[c] ?? '');
    }
    return out;
  });

  const typedRows: ParsedCsvCell[][] = normalizedDataRows.map((row, rIdx) => {
    return colSpecs.map((spec, cIdx) => {
      const rawCell = row[cIdx] ?? '';
      const trimmed = rawCell.trim();
      const explicitCol = Boolean(opts.columns && Object.prototype.hasOwnProperty.call(opts.columns, headers[cIdx]));
      const parseBase = (): ParsedCsvCell => {
        if (spec.base === 'Number') {
          const nv = isPyretNumericCellStrictOrLeadingZero(rawCell, explicitCol);
          if (!nv) {
            throw new StaticCompileError(
              'csv-type-error',
              `Cell '${rawCell}' in column '${headers[cIdx]}' (row ${rIdx}) is not a valid Number`,
              loc
            );
          }
          return { kind: 'num', val: nv };
        }
        if (spec.base === 'Boolean') {
          if (/^true$/i.test(trimmed)) return { kind: 'bool', val: true };
          if (/^false$/i.test(trimmed)) return { kind: 'bool', val: false };
          throw new StaticCompileError(
            'csv-type-error',
            `Cell '${rawCell}' in column '${headers[cIdx]}' (row ${rIdx}) is not a valid Boolean`,
            loc
          );
        }
        if (spec.base === 'Any') {
          const nv = parsePyretNumericCell(rawCell);
          if (nv) return { kind: 'num', val: nv };
          if (/^true$/i.test(trimmed)) return { kind: 'bool', val: true };
          if (/^false$/i.test(trimmed)) return { kind: 'bool', val: false };
          return { kind: 'str', val: rawCell };
        }
        return { kind: 'str', val: rawCell };
      };

      if (spec.optional) {
        if (trimmed === '') return { kind: 'none' };
        return { kind: 'some', inner: parseBase() };
      }
      return parseBase();
    });
  });

  return {
    uri,
    headers,
    colSpecs,
    rawDataRows: normalizedDataRows,
    typedRows,
  };
}
