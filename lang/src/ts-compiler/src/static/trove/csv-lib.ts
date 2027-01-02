import {
  Awaitable,
  definePyretModule,
  PBoolean,
  POption,
  PRawArray,
  PString,
  PTuple,
  RuntimeFFI,
  t,
} from '../ffi';

interface ParsedCsvOpts {
  readonly delimiter: string;
  readonly quote: string | null;
  readonly escape: string | null;
  readonly ltrim: boolean;
  readonly rtrim: boolean;
  readonly ignoreEmpty: boolean;
  readonly comment: string | null;
  readonly skipRows: number;
  readonly maxRows: number;
}

function extractParserOpts(rt: RuntimeFFI, rawOpts: unknown): ParsedCsvOpts {
  const dict: Record<string, any> = rt.isRecord(rawOpts) ? (rawOpts.dict as Record<string, any>) : {};
  const delimiter =
    typeof dict.delimiter === 'string' && dict.delimiter.length > 0 ? dict.delimiter : ',';
  let quote: string | null = '"';
  if (dict.quote === false || dict.quote === '' || dict.quote === null || rt.isNothing(dict.quote)) {
    quote = null;
  } else if (typeof dict.quote === 'string' && dict.quote.length > 0) {
    quote = dict.quote[0];
  }
  let escape: string | null = quote;
  if (dict.escape === false || dict.escape === '' || dict.escape === null || rt.isNothing(dict.escape)) {
    escape = null;
  } else if (typeof dict.escape === 'string' && dict.escape.length > 0) {
    escape = dict.escape[0];
  }
  const trimAll = Boolean(dict.trim);
  const ltrim = trimAll || Boolean(dict.ltrim);
  const rtrim = trimAll || Boolean(dict.rtrim);
  const ignoreEmpty = Boolean(dict.ignoreEmpty ?? dict['ignore-empty']);
  const comment =
    typeof dict.comment === 'string' && dict.comment.length > 0 ? dict.comment[0] : null;
  const rawSkip = dict.skipRows ?? dict['skip-rows'] ?? dict.skipLines ?? dict['skip-lines'];
  const skipRows = rt.isNumber(rawSkip) ? Math.max(0, Math.trunc(rt.toFloat(rawSkip))) : 0;
  const rawMax = dict.maxRows ?? dict['max-rows'];
  const maxRows =
    rt.isNumber(rawMax) && rt.toFloat(rawMax) > 0
      ? Math.trunc(rt.toFloat(rawMax))
      : Number.POSITIVE_INFINITY;
  return {
    delimiter,
    quote,
    escape,
    ltrim,
    rtrim,
    ignoreEmpty,
    comment,
    skipRows,
    maxRows,
  };
}

function trimField(s: string, ltrim: boolean, rtrim: boolean): string {
  if (!ltrim && !rtrim) return s;
  if (ltrim && rtrim) return s.trim();
  if (ltrim) return s.replace(/^[ \t]+/, '');
  return s.replace(/[ \t]+$/, '');
}

function parseCsvRows(rt: RuntimeFFI, input: string, pOpts: ParsedCsvOpts): string[][] {
  let n = input.length;
  if (n === 0) return [];
  let i = input.charCodeAt(0) === 0xfeff ? 1 : 0;
  if (i >= n) return [];

  const delim = pOpts.delimiter;
  const dLen = delim.length;
  const d0 = delim.charCodeAt(0);
  const qCode = pOpts.quote !== null ? pOpts.quote.charCodeAt(0) : -1;
  const eCode = pOpts.escape !== null ? pOpts.escape.charCodeAt(0) : -1;
  const cCode = pOpts.comment !== null ? pOpts.comment.charCodeAt(0) : -1;

  const outRows: string[][] = [];
  let seenRows = 0;

  const matchesDelimAt = (pos: number): boolean => {
    if (input.charCodeAt(pos) !== d0) return false;
    if (dLen === 1) return true;
    return input.startsWith(delim, pos);
  };

  while (i < n) {
    if (cCode >= 0 && input.charCodeAt(i) === cCode) {
      while (i < n) {
        const cc = input.charCodeAt(i);
        if (cc === 10) {
          i++;
          break;
        }
        if (cc === 13) {
          i += i + 1 < n && input.charCodeAt(i + 1) === 10 ? 2 : 1;
          break;
        }
        i++;
      }
      continue;
    }

    const row: string[] = [];
    while (true) {
      if (pOpts.ltrim) {
        while (i < n) {
          const wc = input.charCodeAt(i);
          if ((wc === 32 || wc === 9) && !matchesDelimAt(i)) i++;
          else break;
        }
      }

      if (qCode >= 0 && i < n && input.charCodeAt(i) === qCode) {
        i++;
        let field = '';
        let segStart = i;
        let closed = false;
        while (i < n) {
          const ch = input.charCodeAt(i);
          if (eCode >= 0 && eCode !== qCode && ch === eCode && i + 1 < n) {
            field += input.slice(segStart, i);
            const nextCode = input.charCodeAt(i + 1);
            if (nextCode === 110) field += '\n';
            else if (nextCode === 114) field += '\r';
            else if (nextCode === 116) field += '\t';
            else field += input[i + 1];
            i += 2;
            segStart = i;
            continue;
          }
          if (ch === qCode) {
            if (eCode === qCode && i + 1 < n && input.charCodeAt(i + 1) === qCode) {
              field += input.slice(segStart, i + 1);
              i += 2;
              segStart = i;
              continue;
            }
            field += input.slice(segStart, i);
            i++;
            closed = true;
            break;
          }
          i++;
        }
        if (!closed) {
          rt.raise('Error reading CSV: unterminated quoted field');
        }
        while (i < n) {
          const tc = input.charCodeAt(i);
          if (matchesDelimAt(i) || tc === 10 || tc === 13) break;
          if (tc === 32 || tc === 9) {
            i++;
          } else {
            rt.raise('Error reading CSV: unexpected character after closing quote');
          }
        }
        row.push(field);
      } else {
        const start = i;
        while (i < n) {
          const ch = input.charCodeAt(i);
          if (ch === 10 || ch === 13 || matchesDelimAt(i)) break;
          i++;
        }
        const rawCell = input.slice(start, i);
        row.push(trimField(rawCell, pOpts.ltrim, pOpts.rtrim));
      }

      if (i >= n) {
        break;
      }
      if (matchesDelimAt(i)) {
        i += dLen;
        if (i >= n) {
          row.push('');
          break;
        }
        continue;
      }
      const nl = input.charCodeAt(i);
      if (nl === 13) {
        i += i + 1 < n && input.charCodeAt(i + 1) === 10 ? 2 : 1;
        break;
      }
      if (nl === 10) {
        i++;
        break;
      }
    }

    const isBlankRow = row.length === 1 && row[0] === '';
    if (pOpts.ignoreEmpty && isBlankRow) {
      continue;
    }
    if (seenRows < pOpts.skipRows) {
      seenRows++;
      continue;
    }
    seenRows++;
    outRows.push(row);
    if (outRows.length >= pOpts.maxRows) {
      break;
    }
  }

  return outRows;
}

const CsvRowsTy = t.rawArray(t.rawArray(t.str));
const CsvResolvedOptsTy = t.tuple([t.bool, t.bool, t.option(t.rawArray(t.str))]);

const csvLibModule = definePyretModule({
  provides: {
    values: {
      'parse-string': t.fn([t.str, t.any], CsvRowsTy),
      'read-options': t.fn([t.any], CsvResolvedOptsTy),
      'fetch-url': t.fn([t.str], t.str),
    },
  },
  setup(rt: RuntimeFFI) {
    return {
      'parse-string': (str: PString, opts: unknown): PRawArray<PRawArray<PString>> => {
        const pOpts = extractParserOpts(rt, opts);
        const rows = parseCsvRows(rt, str, pOpts);
        return rt.rawArray(rows.map((r) => rt.rawArray(r)));
      },
      'read-options': (
        opts: unknown
      ): PTuple<[PBoolean, PBoolean, POption<PRawArray<PString>>]> => {
        const dict: Record<string, any> = rt.isRecord(opts)
          ? (opts.dict as Record<string, any>)
          : {};
        const headerRow =
          typeof dict['header-row'] === 'boolean' ? dict['header-row'] : true;
        const inferContent =
          typeof dict['infer-content'] === 'boolean' ? dict['infer-content'] : false;
        let origHeaders: POption<PRawArray<PString>> = rt.none();
        const rawOrig = dict['orig-headers'];
        if (rt.isAdt(rawOrig) && rawOrig.$name === 'some' && rawOrig.fields.length === 1) {
          const inner = rawOrig.fields[0];
          if (rt.isRawArray(inner)) {
            origHeaders = rt.some(inner as PRawArray<PString>);
          }
        }
        return rt.tuple([headerRow, inferContent, origHeaders]);
      },
      'fetch-url': (url: PString): Awaitable<PString> => {
        return rt.host.fetchUrlText(url);
      },
    };
  },
});

export = csvLibModule;
