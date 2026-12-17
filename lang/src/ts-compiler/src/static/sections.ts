export interface ParsedSectionChunk {
  readonly meta: string;
  readonly rawDelimiter: string;
  readonly source: string;
  readonly delimStart: number;
  readonly delimEnd: number;
}

export interface ParsedProgramSections {
  readonly headerSource: string;
  readonly sections: readonly ParsedSectionChunk[];
}

export interface SectionInputChunk {
  readonly meta?: string;
  readonly source: string;
}

function unescapePyretStringBody(body: string): string {
  let out = '';
  let i = 0;
  while (i < body.length) {
    const ch = body[i];
    if (ch !== '\\' || i + 1 >= body.length) {
      out += ch;
      i++;
      continue;
    }
    const nxt = body[i + 1];
    if (nxt === '\r' && i + 2 < body.length && body[i + 2] === '\n') {
      i += 3;
      continue;
    }
    if (nxt === '\n' && i + 2 < body.length && body[i + 2] === '\r') {
      i += 3;
      continue;
    }
    if (nxt === '\n' || nxt === '\r') {
      i += 2;
      continue;
    }
    if (nxt === 'n') {
      out += '\n';
      i += 2;
      continue;
    }
    if (nxt === 'r') {
      out += '\r';
      i += 2;
      continue;
    }
    if (nxt === 't') {
      out += '\t';
      i += 2;
      continue;
    }
    if (nxt === '"' || nxt === "'" || nxt === '\\' || nxt === '`') {
      out += nxt;
      i += 2;
      continue;
    }
    if (nxt === 'u') {
      const hex = body.slice(i + 2, i + 6).match(/^[0-9a-fA-F]{1,4}/);
      if (hex) {
        out += String.fromCharCode(parseInt(hex[0], 16));
        i += 2 + hex[0].length;
        continue;
      }
    }
    if (nxt === 'x') {
      const hex = body.slice(i + 2, i + 4).match(/^[0-9a-fA-F]{1,2}/);
      if (hex) {
        out += String.fromCharCode(parseInt(hex[0], 16));
        i += 2 + hex[0].length;
        continue;
      }
    }
    if (nxt >= '0' && nxt <= '7') {
      const oct = body.slice(i + 1, i + 4).match(/^[0-7]{1,3}/)!;
      out += String.fromCharCode(parseInt(oct[0], 8));
      i += 1 + oct[0].length;
      continue;
    }
    out += nxt;
    i += 2;
  }
  return out;
}

function scanStringLiteralAt(
  src: string,
  pos: number
): { readonly end: number; readonly value: string; readonly terminated: boolean } | undefined {
  if (pos >= src.length) return undefined;
  if (src.startsWith('```', pos)) {
    let i = pos + 3;
    while (i < src.length) {
      if (src[i] === '\\') {
        i += 2;
        continue;
      }
      if (src.startsWith('```', i)) {
        const body = src.slice(pos + 3, i);
        return { end: i + 3, value: unescapePyretStringBody(body), terminated: true };
      }
      i++;
    }
    return { end: src.length, value: unescapePyretStringBody(src.slice(pos + 3)), terminated: false };
  }
  const q = src[pos];
  if (q !== '"' && q !== "'") return undefined;
  let i = pos + 1;
  while (i < src.length) {
    const c = src[i];
    if (c === '\\') {
      if (i + 1 < src.length && (src[i + 1] === '\n' || src[i + 1] === '\r')) {
        break;
      }
      i += 2;
      continue;
    }
    if (c === q) {
      const body = src.slice(pos + 1, i);
      return { end: i + 1, value: unescapePyretStringBody(body), terminated: true };
    }
    if (c === '\n' || c === '\r') {
      return { end: i, value: unescapePyretStringBody(src.slice(pos + 1, i)), terminated: false };
    }
    i++;
  }
  return { end: src.length, value: unescapePyretStringBody(src.slice(pos + 1)), terminated: false };
}

function skipWhitespaceAndComments(src: string, startPos: number): number {
  let i = startPos;
  while (i < src.length) {
    const ch = src[i];
    if (ch === ' ' || ch === '\t' || ch === '\n' || ch === '\r') {
      i++;
      continue;
    }
    if (src.startsWith('#|', i)) {
      let depth = 1;
      i += 2;
      while (i < src.length && depth > 0) {
        if (src.startsWith('#|', i)) {
          depth++;
          i += 2;
        } else if (src.startsWith('|#', i)) {
          depth--;
          i += 2;
        } else {
          i++;
        }
      }
      continue;
    }
    if (ch === '#') {
      while (i < src.length && src[i] !== '\n' && src[i] !== '\r') {
        i++;
      }
      continue;
    }
    break;
  }
  return i;
}

function stripLeadingSingleNewline(s: string): string {
  if (s.startsWith('\r\n')) return s.slice(2);
  if (s.startsWith('\n') || s.startsWith('\r')) return s.slice(1);
  return s;
}

function stripTrailingSingleNewline(s: string): string {
  if (s.endsWith('\r\n')) return s.slice(0, -2);
  if (s.endsWith('\n') || s.endsWith('\r')) return s.slice(0, -1);
  return s;
}

function isIdentContinueChar(ch: string): boolean {
  const code = ch.charCodeAt(0);
  return (
    (code >= 48 && code <= 57) ||
    (code >= 65 && code <= 90) ||
    (code >= 97 && code <= 122) ||
    ch === '_' ||
    ch === '-'
  );
}

export function splitSourceOnSections(source: string): ParsedProgramSections {
  const hits: {
    readonly delimStart: number;
    readonly delimEnd: number;
    readonly meta: string;
    readonly rawDelimiter: string;
  }[] = [];

  let i = 0;
  while (i < source.length) {
    const ch = source[i];
    if (source.startsWith('#|', i)) {
      let depth = 1;
      i += 2;
      while (i < source.length && depth > 0) {
        if (source.startsWith('#|', i)) {
          depth++;
          i += 2;
        } else if (source.startsWith('|#', i)) {
          depth--;
          i += 2;
        } else {
          i++;
        }
      }
      continue;
    }
    if (ch === '#') {
      while (i < source.length && source[i] !== '\n' && source[i] !== '\r') {
        i++;
      }
      continue;
    }
    if (source.startsWith('```', i) || ch === '"' || ch === "'") {
      const lit = scanStringLiteralAt(source, i);
      i = lit ? Math.max(i + 1, lit.end) : i + 1;
      continue;
    }
    if (
      source.startsWith('@section:', i) &&
      (i === 0 || !isIdentContinueChar(source[i - 1]))
    ) {
      const afterKw = skipWhitespaceAndComments(source, i + '@section:'.length);
      const strLit = scanStringLiteralAt(source, afterKw);
      if (strLit !== undefined && strLit.terminated) {
        hits.push({
          delimStart: i,
          delimEnd: strLit.end,
          meta: strLit.value,
          rawDelimiter: source.slice(i, strLit.end),
        });
        i = strLit.end;
        continue;
      }
    }
    i++;
  }

  if (hits.length === 0) {
    return { headerSource: source, sections: [] };
  }

  const headerSource = stripTrailingSingleNewline(source.slice(0, hits[0].delimStart));
  const sections: ParsedSectionChunk[] = [];
  for (let idx = 0; idx < hits.length; idx++) {
    const cur = hits[idx];
    const bodyStart = cur.delimEnd;
    const bodyEnd = idx + 1 < hits.length ? hits[idx + 1].delimStart : source.length;
    let chunkSrc = stripLeadingSingleNewline(source.slice(bodyStart, bodyEnd));
    if (idx + 1 < hits.length) {
      chunkSrc = stripTrailingSingleNewline(chunkSrc);
    }
    sections.push({
      meta: cur.meta,
      rawDelimiter: cur.rawDelimiter,
      source: chunkSrc,
      delimStart: cur.delimStart,
      delimEnd: cur.delimEnd,
    });
  }

  return { headerSource, sections };
}

export function formatSectionMetaLiteral(meta: string): string {
  if (meta.includes('\n') && !meta.includes('```') && !meta.endsWith('`')) {
    return '```' + meta.replace(/\\/g, '\\\\') + '```';
  }
  return JSON.stringify(meta);
}

export function serializeSectionsToSource(
  headerSource: string,
  sections: readonly SectionInputChunk[]
): string {
  if (sections.length === 0) {
    return headerSource;
  }
  let out = headerSource;
  for (let idx = 0; idx < sections.length; idx++) {
    const sec = sections[idx];
    const lit = formatSectionMetaLiteral(sec.meta ?? '');
    if (idx === 0 && headerSource.length === 0) {
      out += `@section: ${lit}\n${sec.source}`;
    } else {
      out += `\n@section: ${lit}\n${sec.source}`;
    }
  }
  return out;
}
