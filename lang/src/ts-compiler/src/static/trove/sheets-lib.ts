import {
  Awaitable,
  definePyretModule,
  PList,
  PString,
  PTuple,
  RuntimeFFI,
  t,
} from '../ffi';

function resolveSpreadsheetBase(rt: RuntimeFFI, raw: string): [string, string] {
  const s = raw.trim();
  if (s === '') {
    rt.raise('load-spreadsheet: expected a non-empty spreadsheet ID or URL');
  }
  const marker = '/spreadsheets/d/';
  const mIdx = s.indexOf(marker);
  if (mIdx >= 0) {
    const after = s.slice(mIdx + marker.length);
    let endIdx = after.length;
    for (let i = 0; i < after.length; i++) {
      const ch = after[i];
      if (ch === '/' || ch === '?' || ch === '#') {
        endIdx = i;
        break;
      }
    }
    const extracted = after.slice(0, endIdx);
    if (extracted === '') {
      rt.raise('load-spreadsheet: could not extract spreadsheet ID from URL: ' + s);
    }
    return [extracted, 'https://docs.google.com/spreadsheets/d/' + extracted];
  }
  if (s.startsWith('http://') || s.startsWith('https://')) {
    const clean = s.replace(/\/+$/, '');
    return [clean, clean];
  }
  if (s.includes('/') || s.includes(' ')) {
    rt.raise('load-spreadsheet: invalid Google Spreadsheet ID: ' + s);
  }
  return [s, 'https://docs.google.com/spreadsheets/d/' + s];
}

function parseJsQuotedLiteral(src: string, startIdx: number, quoteCh: string): [string, number] {
  const n = src.length;
  let i = startIdx;
  let out = '';
  let segStart = i;
  while (i < n) {
    const ch = src[i];
    if (ch === quoteCh) {
      out += src.slice(segStart, i);
      return [out, i + 1];
    }
    if (ch === '\\' && i + 1 < n) {
      out += src.slice(segStart, i);
      const esc = src[i + 1];
      if (esc === 'u' && i + 6 <= n) {
        const cp = parseInt(src.slice(i + 2, i + 6), 16);
        out += Number.isFinite(cp) ? String.fromCodePoint(cp) : '';
        i += 6;
      } else if (esc === 'n') {
        out += '\n';
        i += 2;
      } else if (esc === 'r') {
        out += '\r';
        i += 2;
      } else if (esc === 't') {
        out += '\t';
        i += 2;
      } else {
        out += esc;
        i += 2;
      }
      segStart = i;
      continue;
    }
    i++;
  }
  out += src.slice(segStart, n);
  return [out, n];
}

function parseHtmlviewTabs(html: string): [string, string][] {
  const needle = 'items.push({name: ';
  const gidMarker = 'gid: ';
  const out: [string, string][] = [];
  let cursor = 0;
  while (cursor < html.length) {
    const idx = html.indexOf(needle, cursor);
    if (idx < 0) break;
    const q1Pos = idx + needle.length;
    if (q1Pos >= html.length) break;
    const q1 = html[q1Pos];
    if (q1 !== '"' && q1 !== "'") {
      cursor = q1Pos;
      continue;
    }
    const [tabName, afterName] = parseJsQuotedLiteral(html, q1Pos + 1, q1);
    const gIdx = html.indexOf(gidMarker, afterName);
    const closeIdx = html.indexOf('});', afterName);
    if (gIdx >= 0 && (closeIdx < 0 || gIdx < closeIdx)) {
      const q2Pos = gIdx + gidMarker.length;
      if (q2Pos < html.length && (html[q2Pos] === '"' || html[q2Pos] === "'")) {
        const [gidVal, afterGid] = parseJsQuotedLiteral(html, q2Pos + 1, html[q2Pos]);
        out.push([tabName, gidVal]);
        cursor = afterGid;
        continue;
      }
    }
    cursor = afterName;
  }
  return out;
}

const StrPairTy = t.tuple([t.str, t.str]);

const sheetsLibModule = definePyretModule({
  provides: {
    values: {
      'resolve-spreadsheet-base': t.fn([t.str], StrPairTy),
      'encode-uri-component': t.fn([t.str], t.str),
      'parse-htmlview-tabs': t.fn([t.str], t.list(StrPairTy)),
      'fetch-url': t.fn([t.str], t.str),
    },
  },
  setup(rt: RuntimeFFI) {
    return {
      'resolve-spreadsheet-base': (raw: PString): PTuple<[PString, PString]> => {
        const [id, base] = resolveSpreadsheetBase(rt, raw);
        return rt.tuple([id, base]);
      },
      'encode-uri-component': (s: PString): PString => encodeURIComponent(s),
      'parse-htmlview-tabs': (html: PString): PList<PTuple<[PString, PString]>> => {
        const tabs = parseHtmlviewTabs(html);
        return rt.list(tabs.map(([nm, gid]) => rt.tuple([nm, gid])));
      },
      'fetch-url': (url: PString): Awaitable<PString> => {
        return rt.host.fetchUrlText(url);
      },
    };
  },
});

export = sheetsLibModule;
