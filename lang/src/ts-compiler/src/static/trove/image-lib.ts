import { Awaitable, definePyretModule, PBoolean, PNothing, PNumber, PRawArray, PString, PTuple, RuntimeFFI, t } from '../ffi';

type PackedImageTuple = PTuple<[PNumber, PNumber, PRawArray<PNumber>]>;
type TextMetricsTuple = PTuple<[PNumber, PNumber, PNumber]>;
type ImagesDiffTuple = PTuple<[PBoolean, PString, PNumber]>;

const fetchedImageUrlCache = new Map<string, { width: number; height: number; packed: number[] }>();
let cachedMeasureTextCtx: any = null;
let cachedScratchRasterCanvas: any = null;
let cachedProbe1x1: any = null;

function isNodeRuntimeEnv(): boolean {
  return Boolean(typeof process !== 'undefined' && process.versions && process.versions.node && typeof require === 'function');
}

function getNodeFs(): any {
  return isNodeRuntimeEnv() ? require('fs') : null;
}

function getNodePath(): any {
  return isNodeRuntimeEnv() ? require('path') : null;
}

function getNodeZlib(): any {
  return isNodeRuntimeEnv() ? require('zlib') : null;
}

function getNodeChildProcess(): any {
  return isNodeRuntimeEnv() ? require('child_process') : null;
}

function resolveLocalPath(rt: RuntimeFFI, p: string): string {
  const np = getNodePath();
  const baseDir = rt.host.runtimeOptions.baseDir;
  if (np && typeof baseDir === 'string' && baseDir) {
    return np.resolve(baseDir, String(p));
  }
  return np ? np.resolve(String(p)) : String(p);
}

const PackedBitmapTy = t.tuple([t.num, t.num, t.rawArray(t.num)]);
const TextMetricsTy = t.tuple([t.num, t.num, t.num]);
const ImagesDiffTy = t.tuple([t.bool, t.str, t.num]);

const imageLibModule = definePyretModule({
  provides: {
    values: {
      'image-url': t.fn([t.str], PackedBitmapTy),
      'image-file': t.fn([t.str], PackedBitmapTy),
      'save-image': t.fn([t.any, t.str], t.nothing),
      'measure-text': t.fn([t.str, t.num, t.str, t.str, t.str, t.str, t.bool], TextMetricsTy),
      'rasterize': t.fn([t.any], PackedBitmapTy),
      'color-at': t.fn([t.any, t.num, t.num], t.num),
      'images-difference': t.fn([t.any, t.any], ImagesDiffTy),
      'images-equal': t.fn([t.any, t.any], t.bool),
    },
  },
  setup(rt: RuntimeFFI) {
    let cachedHasCanvas2d: boolean | undefined = undefined;
    const textMetricsCache = new Map<string, any>();

    function hasCanvas2dEnv(): boolean {
      if (cachedHasCanvas2d !== undefined) return cachedHasCanvas2d;
      if (typeof (globalThis as any).document !== 'undefined' && typeof (globalThis as any).document.createElement === 'function') {
        cachedHasCanvas2d = true;
        return true;
      }
      try {
        const c = rt.image.createCanvas(1, 1);
        const ok = Boolean(c && typeof c.getContext === 'function');
        if (ok && !cachedMeasureTextCtx) {
          cachedMeasureTextCtx = c.getContext('2d');
        }
        cachedHasCanvas2d = ok;
        return ok;
      } catch (_e) {
        cachedHasCanvas2d = false;
        return false;
      }
    }

    function packTuple(w: number, h: number, packed: number[]): PackedImageTuple {
      return rt.tuple([rt.int(w), rt.int(h), rt.rawArray(packed as unknown as PNumber[])]);
    }

    const crcTable = (function () {
      const tbl = new Uint32Array(256);
      for (let n = 0; n < 256; n++) {
        let c = n;
        for (let k = 0; k < 8; k++) {
          c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
        }
        tbl[n] = c >>> 0;
      }
      return tbl;
    })();

  function crc32Buf(buf: Uint8Array | Buffer): number {
    let c = 0xFFFFFFFF;
    for (let i = 0; i < buf.length; i++) {
      c = crcTable[(c ^ buf[i]) & 0xFF] ^ (c >>> 8);
    }
    return (c ^ 0xFFFFFFFF) >>> 0;
  }

  function makePngChunk(typeStr, dataBuf) {
    const chunk = Buffer.alloc(12 + dataBuf.length);
    chunk.writeUInt32BE(dataBuf.length >>> 0, 0);
    chunk.write(typeStr, 4, 4, 'ascii');
    if (dataBuf.length > 0) {
      dataBuf.copy(chunk, 8);
    }
    const crc = crc32Buf(chunk.subarray(4, 8 + dataBuf.length));
    chunk.writeUInt32BE(crc >>> 0, 8 + dataBuf.length);
    return chunk;
  }

  function encodeRgbaToPngBuffer(w, h, rgba) {
    const ww = Math.max(1, Math.floor(w));
    const hh = Math.max(1, Math.floor(h));
    const raw = Buffer.alloc(hh * (1 + ww * 4));
    for (let y = 0; y < hh; y++) {
      const rowOff = y * (1 + ww * 4);
      raw[rowOff] = 0;
      for (let x = 0; x < ww; x++) {
        const si = (y * ww + x) * 4;
        const di = rowOff + 1 + x * 4;
        raw[di] = rgba[si] || 0;
        raw[di + 1] = rgba[si + 1] || 0;
        raw[di + 2] = rgba[si + 2] || 0;
        raw[di + 3] = rgba[si + 3] || 0;
      }
    }
    const ihdr = Buffer.alloc(13);
    ihdr.writeUInt32BE(ww >>> 0, 0);
    ihdr.writeUInt32BE(hh >>> 0, 4);
    ihdr[8] = 8;
    ihdr[9] = 6;
    ihdr[10] = 0;
    ihdr[11] = 0;
    ihdr[12] = 0;
    const compressed = getNodeZlib().deflateSync(raw);
    const sig = Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]);
    return Buffer.concat([
      sig,
      makePngChunk('IHDR', ihdr),
      makePngChunk('IDAT', compressed),
      makePngChunk('IEND', Buffer.alloc(0)),
    ]);
  }

  function paethPred(a, b, c) {
    const p = a + b - c;
    const pa = Math.abs(p - a);
    const pb = Math.abs(p - b);
    const pc = Math.abs(p - c);
    if (pa <= pb && pa <= pc) return a;
    if (pb <= pc) return b;
    return c;
  }

  function decodePngBufferToPacked(buf) {
    if (buf && buf.length >= 4 && buf[0] === 0xff && buf[1] === 0xd8) {
      let jPos = 2;
      while (jPos + 9 < buf.length) {
        if (buf[jPos] !== 0xff) {
          jPos++;
          continue;
        }
        while (jPos < buf.length && buf[jPos] === 0xff) jPos++;
        if (jPos >= buf.length) break;
        const marker = buf[jPos++];
        if (marker === 0xd9 || marker === 0xda) break;
        if (jPos + 2 > buf.length) break;
        const segLen = buf.readUInt16BE(jPos);
        if (segLen < 2 || jPos + segLen > buf.length) break;
        if (
          (marker >= 0xc0 && marker <= 0xc3) ||
          (marker >= 0xc5 && marker <= 0xc7) ||
          (marker >= 0xc9 && marker <= 0xcb) ||
          (marker >= 0xcd && marker <= 0xcf)
        ) {
          const jh = Math.max(1, buf.readUInt16BE(jPos + 3));
          const jw = Math.max(1, buf.readUInt16BE(jPos + 5));
          const fallback = new Array(jw * jh).fill(200 * 16777216 + 200 * 65536 + 200 * 256 + 255);
          return { width: jw, height: jh, packed: fallback };
        }
        jPos += segLen;
      }
      rt.hostError('Invalid JPEG image data');
    }
    if (!buf || buf.length < 33 || buf[0] !== 137 || buf[1] !== 80 || buf[2] !== 78 || buf[3] !== 71) {
      rt.hostError('Invalid PNG image data');
    }
    let pos = 8;
    let width = 0;
    let height = 0;
    let bitDepth = 8;
    let colorType = 6;
    const idats: Buffer[] = [];
    while (pos + 8 <= buf.length) {
      const len = buf.readUInt32BE(pos);
      const type = buf.toString('ascii', pos + 4, pos + 8);
      const dataStart = pos + 8;
      const dataEnd = dataStart + len;
      if (dataEnd + 4 > buf.length) break;
      const chunkData = buf.subarray(dataStart, dataEnd);
      if (type === 'IHDR') {
        width = chunkData.readUInt32BE(0);
        height = chunkData.readUInt32BE(4);
        bitDepth = chunkData[8];
        colorType = chunkData[9];
      } else if (type === 'IDAT') {
        idats.push(chunkData);
      } else if (type === 'IEND') {
        break;
      }
      pos = dataEnd + 4;
    }
    if (width <= 0 || height <= 0) {
      rt.hostError('Invalid PNG dimensions');
    }
    if (bitDepth !== 8 || (colorType !== 6 && colorType !== 2)) {
      const fallback = new Array(width * height).fill(200 * 16777216 + 200 * 65536 + 200 * 256 + 255);
      return { width: width, height: height, packed: fallback };
    }
    const bpp = colorType === 6 ? 4 : 3;
    const stride = width * bpp;
    const raw = getNodeZlib().inflateSync(Buffer.concat(idats));
    const recon = new Uint8Array(height * stride);
    for (let y = 0; y < height; y++) {
      const filterType = raw[y * (1 + stride)];
      const srcRow = y * (1 + stride) + 1;
      const dstRow = y * stride;
      for (let i = 0; i < stride; i++) {
        const xByte = raw[srcRow + i];
        const a = i >= bpp ? recon[dstRow + i - bpp] : 0;
        const b = y > 0 ? recon[dstRow - stride + i] : 0;
        const c = (y > 0 && i >= bpp) ? recon[dstRow - stride + i - bpp] : 0;
        let v = xByte;
        if (filterType === 1) v = (xByte + a) & 255;
        else if (filterType === 2) v = (xByte + b) & 255;
        else if (filterType === 3) v = (xByte + ((a + b) >> 1)) & 255;
        else if (filterType === 4) v = (xByte + paethPred(a, b, c)) & 255;
        recon[dstRow + i] = v;
      }
    }
    const packed = new Array(width * height);
    for (let i = 0; i < width * height; i++) {
      const o = i * bpp;
      const r = recon[o];
      const g = recon[o + 1];
      const b = recon[o + 2];
      const a = bpp === 4 ? recon[o + 3] : 255;
      packed[i] = r * 16777216 + g * 65536 + b * 256 + a;
    }
    return { width: width, height: height, packed: packed };
  }

  function isImageVal(v) {
    return Boolean(rt.isAdt(v) && typeof v.$name === 'string' && v.$name.startsWith('img-'));
  }

  function numToFloat(v: any): number {
    return rt.toFloat(v as PNumber);
  }

  function extractColorRgba(colorAdt, extraAlpha) {
    if (!rt.isAdt(colorAdt) || colorAdt.fields.length < 4) {
      return [0, 0, 0, 255];
    }
    const r = Math.max(0, Math.min(255, Math.round(numToFloat(colorAdt.fields[0]))));
    const g = Math.max(0, Math.min(255, Math.round(numToFloat(colorAdt.fields[1]))));
    const b = Math.max(0, Math.min(255, Math.round(numToFloat(colorAdt.fields[2]))));
    const a0 = Math.max(0, Math.min(1, numToFloat(colorAdt.fields[3])));
    const mul = typeof extraAlpha === 'number' ? Math.max(0, Math.min(1, extraAlpha)) : 1;
    return [r, g, b, Math.max(0, Math.min(255, Math.round(a0 * mul * 255)))];
  }

  function colorToCssString(colorAdt, extraAlpha) {
    const rgba = extractColorRgba(colorAdt, extraAlpha);
    return 'rgba(' + rgba[0] + ',' + rgba[1] + ',' + rgba[2] + ',' + (rgba[3] / 255) + ')';
  }

  function pyretListToJsArray(lst: any): any[] {
    const out: any[] = [];
    let cur = lst;
    while (rt.isAdt(cur) && !cur.$singleton && cur.$name === 'link' && cur.fields.length === 2) {
      out.push(cur.fields[0]);
      cur = cur.fields[1];
    }
    return out;
  }

  function getImageDims(img) {
    if (!isImageVal(img) || img.$name === 'img-empty' || img.fields.length < 2) {
      return { w: 0, h: 0 };
    }
    return {
      w: Math.max(0, numToFloat(img.fields[0])),
      h: Math.max(0, numToFloat(img.fields[1])),
    };
  }

  function mapPyretFontFamilyCss(family) {
    const fl = String(family || '').trim().toLowerCase();
    if (fl === '') return '';
    if (fl === 'roman' || fl === 'serif') return 'serif';
    if (fl === 'modern' || fl === 'monospace') return 'monospace';
    if (fl === 'script' || fl === 'cursive') return 'cursive';
    if (fl === 'decorative' || fl === 'fantasy') return 'fantasy';
    if (fl === 'optimer') return 'Optimer';
    return 'sans-serif';
  }

  function buildPyretCanvasFont(sz, face, family, style, weight) {
    const st = String(style || '').trim();
    const wt = String(weight || '').trim();
    const styleCss = st === 'slant' || st === 'oblique'
      ? 'oblique '
      : (st === 'italic' ? 'italic ' : (st === 'normal' ? 'normal ' : ''));
    const weightCss = wt === 'light' || wt === 'lighter'
      ? 'lighter '
      : (wt === 'bold' ? 'bold ' : 'normal ');
    const faceClean = String(face !== undefined && face !== null ? face : 'Arial').replace(/"/g, '');
    const famCss = mapPyretFontFamilyCss(family);
    return styleCss + weightCss + String(sz) + 'px "' + faceClean + '" ' + (famCss ? (', ' + famCss) : '');
  }

  function floatToExactPyretNum(n: number): PNumber {
    return rt.exact(n);
  }

  function measurePyretText(txtVal, szVal, faceVal, familyVal, styleVal, weightVal) {
    const txt = String(txtVal || '');
    const sz = numToFloat(szVal);
    if (!(sz > 0)) {
      return rt.tuple([0, 0, 0]);
    }
    const fontStr = buildPyretCanvasFont(sz, faceVal, familyVal, styleVal, weightVal);
    const cacheKey = fontStr + '\n' + txt;
    const hit = textMetricsCache.get(cacheKey);
    if (hit !== undefined) {
      return hit;
    }
    let res;
    if (hasCanvas2dEnv()) {
      let mCtx = cachedMeasureTextCtx || null;
      if (!mCtx) {
        mCtx = rt.image.createCanvas(1, 1).getContext('2d');
        cachedMeasureTextCtx = mCtx;
      }
      mCtx.save();
      mCtx.font = fontStr;
      const m = mCtx.measureText(txt);
      mCtx.restore();
      const rawW = typeof m.width === 'number' && Number.isFinite(m.width) ? Math.max(0, m.width) : 0;
      const asc = typeof m.actualBoundingBoxAscent === 'number' && Number.isFinite(m.actualBoundingBoxAscent)
        ? Math.max(0, Math.ceil(m.actualBoundingBoxAscent))
        : (txt === '' ? 0 : Math.ceil(sz * 0.75));
      const desc = typeof m.actualBoundingBoxDescent === 'number' && Number.isFinite(m.actualBoundingBoxDescent)
        ? Math.max(0, Math.ceil(m.actualBoundingBoxDescent))
        : 0;
      res = rt.tuple([floatToExactPyretNum(rawW), asc + desc, asc]);
    } else if (txt === '') {
      res = rt.tuple([0, 0, 0]);
    } else {
      const fallbackAsc = Math.max(1, Math.round(sz * 0.72));
      const fallbackDesc = Math.round(sz * 0.18);
      const fallbackW = Math.max(1, Math.round(txt.length * sz * 0.55));
      res = rt.tuple([fallbackW, fallbackAsc + fallbackDesc, fallbackAsc]);
    }
    if (textMetricsCache.size > 4096) {
      textMetricsCache.clear();
    }
    textMetricsCache.set(cacheKey, res);
    return res;
  }

  function drawImageNodeOnContext(ctx2d, img, docRef) {
    if (!isImageVal(img) || img.$name === 'img-empty') return;
    const f = img.fields;
    const w = Math.max(0, numToFloat(f[0]));
    const h = Math.max(0, numToFloat(f[1]));
    const tag = img.$name;
    if (tag === 'img-ellipse') {
      const mode = String(f[4]);
      const alpha = numToFloat(f[5]);
      const css = colorToCssString(f[6], alpha);
      const isSolid = mode !== 'outline';
      const adjust = isSolid ? 0 : 0.5;
      const ew = Math.max(0, w - 2 * adjust);
      const eh = Math.max(0, h - 2 * adjust);
      const aX = adjust;
      const aY = adjust;
      const hB = (ew / 2) * 0.5522848;
      const vB = (eh / 2) * 0.5522848;
      const eX = aX + ew;
      const eY = aY + eh;
      const mX = aX + ew / 2;
      const mY = aY + eh / 2;
      ctx2d.save();
      ctx2d.beginPath();
      ctx2d.moveTo(aX, mY);
      ctx2d.bezierCurveTo(aX, mY - vB, mX - hB, aY, mX, aY);
      ctx2d.bezierCurveTo(mX + hB, aY, eX, mY - vB, eX, mY);
      ctx2d.bezierCurveTo(eX, mY + vB, mX + hB, eY, mX, eY);
      ctx2d.bezierCurveTo(mX - hB, eY, aX, mY + vB, aX, mY);
      ctx2d.closePath();
      if (!isSolid) {
        ctx2d.strokeStyle = css;
        ctx2d.lineWidth = 1;
        ctx2d.stroke();
      } else {
        ctx2d.fillStyle = css;
        ctx2d.fill();
      }
      ctx2d.restore();
      return;
    }
    if (tag === 'img-wedge') {
      const px = numToFloat(f[2]);
      const py = numToFloat(f[3]);
      const rad = Math.max(0, numToFloat(f[4]));
      const angDeg = numToFloat(f[5]);
      const angRad = ((angDeg % 360) * Math.PI) / 180;
      const mode = String(f[6]);
      const alpha = numToFloat(f[7]);
      const css = colorToCssString(f[8], alpha);
      const isSolid = mode !== 'outline';
      const adjust = isSolid ? 0 : 0.5;
      ctx2d.save();
      ctx2d.beginPath();
      ctx2d.moveTo(px, py);
      ctx2d.arc(px, py, Math.max(0, rad - 2 * adjust), 0, -angRad, true);
      ctx2d.closePath();
      if (!isSolid) {
        ctx2d.strokeStyle = css;
        ctx2d.lineWidth = 1;
        ctx2d.stroke();
      } else {
        ctx2d.fillStyle = css;
        ctx2d.fill();
      }
      ctx2d.restore();
      return;
    }
    if (tag === 'img-rect') {
      const mode = String(f[4]);
      const alpha = numToFloat(f[5]);
      const css = colorToCssString(f[6], alpha);
      ctx2d.save();
      if (mode === 'outline') {
        ctx2d.strokeStyle = css;
        ctx2d.lineWidth = 1;
        ctx2d.strokeRect(0.5, 0.5, Math.max(0, w - 1), Math.max(0, h - 1));
      } else {
        ctx2d.fillStyle = css;
        ctx2d.fillRect(0, 0, w, h);
      }
      ctx2d.restore();
      return;
    }
    if (tag === 'img-polygon') {
      const pts = pyretListToJsArray(f[4]);
      const ptsPerComp = Math.max(1, Math.round(numToFloat(f[5])));
      const mode = String(f[6]);
      const alpha = numToFloat(f[7]);
      const css = colorToCssString(f[8], alpha);
      if (pts.length === 0) return;
      const isSolid = mode !== 'outline';
      const midX = w / 2;
      const midY = h / 2;
      ctx2d.save();
      for (let start = 0; start < pts.length; start += ptsPerComp) {
        const end = Math.min(pts.length, start + ptsPerComp);
        ctx2d.beginPath();
        for (let i = start; i < end; i++) {
          const pt = pts[i];
          let vx = rt.isTuple(pt) ? numToFloat(pt.elems[0]) : 0;
          let vy = rt.isTuple(pt) ? numToFloat(pt.elems[1]) : 0;
          if (!isSolid) {
            if (w > 0) vx += vx < midX ? 0.5 : -0.5;
            if (h > 0) vy += vy < midY ? 0.5 : -0.5;
          }
          if (i === start) ctx2d.moveTo(vx, vy);
          else ctx2d.lineTo(vx, vy);
        }
        ctx2d.closePath();
        if (!isSolid) {
          ctx2d.strokeStyle = css;
          ctx2d.lineWidth = 1;
          ctx2d.stroke();
        } else {
          ctx2d.fillStyle = css;
          ctx2d.fill();
        }
      }
      ctx2d.restore();
      return;
    }
    if (tag === 'img-line') {
      const x1 = numToFloat(f[4]);
      const y1 = numToFloat(f[5]);
      const x2 = numToFloat(f[6]);
      const y2 = numToFloat(f[7]);
      const css = colorToCssString(f[8], 1);
      ctx2d.save();
      ctx2d.strokeStyle = css;
      ctx2d.lineWidth = 1;
      ctx2d.beginPath();
      ctx2d.moveTo(x1, y1);
      ctx2d.lineTo(x2, y2);
      ctx2d.closePath();
      ctx2d.stroke();
      ctx2d.restore();
      return;
    }
    if (tag === 'img-text') {
      const base = numToFloat(f[4]);
      const txt = String(f[5]);
      const sz = numToFloat(f[6]);
      if (!(sz > 0)) return;
      const css = colorToCssString(f[7], 1);
      const face = String(f[8]);
      const family = String(f[9]);
      const style = String(f[10]);
      const weight = String(f[11]);
      const underline = Boolean(f[12]);
      ctx2d.save();
      ctx2d.textAlign = 'left';
      ctx2d.textBaseline = 'alphabetic';
      ctx2d.font = buildPyretCanvasFont(sz, face, family, style, weight);
      ctx2d.fillStyle = css;
      ctx2d.fillText(txt, 0, base);
      if (underline) {
        ctx2d.beginPath();
        ctx2d.moveTo(0, base);
        ctx2d.lineTo(w, base);
        ctx2d.closePath();
        ctx2d.strokeStyle = css;
        ctx2d.lineWidth = 1;
        ctx2d.stroke();
      }
      ctx2d.restore();
      return;
    }
    if (tag === 'img-overlay') {
      const topImg = f[5];
      const topDx = numToFloat(f[6]);
      const topDy = numToFloat(f[7]);
      const botImg = f[8];
      const botDx = numToFloat(f[9]);
      const botDy = numToFloat(f[10]);
      const clipToBot = Boolean(f[11]);
      ctx2d.save();
      if (clipToBot) {
        ctx2d.beginPath();
        ctx2d.rect(0, 0, w, h);
        ctx2d.clip();
      }
      ctx2d.save();
      ctx2d.translate(botDx, botDy);
      drawImageNodeOnContext(ctx2d, botImg, docRef);
      ctx2d.restore();
      ctx2d.save();
      ctx2d.translate(topDx, topDy);
      drawImageNodeOnContext(ctx2d, topImg, docRef);
      ctx2d.restore();
      ctx2d.restore();
      return;
    }
    if (tag === 'img-rotate') {
      const deg = numToFloat(f[4]);
      const tx = numToFloat(f[5]);
      const ty = numToFloat(f[6]);
      const inner = f[7];
      ctx2d.save();
      ctx2d.translate(tx, ty);
      ctx2d.rotate((-deg * Math.PI) / 180);
      drawImageNodeOnContext(ctx2d, inner, docRef);
      ctx2d.restore();
      return;
    }
    if (tag === 'img-scale') {
      const sx = numToFloat(f[4]);
      const sy = numToFloat(f[5]);
      const inner = f[6];
      ctx2d.save();
      ctx2d.scale(sx, sy);
      if (sx < 0) ctx2d.translate(w / sx, 0);
      if (sy < 0) ctx2d.translate(0, h / sy);
      drawImageNodeOnContext(ctx2d, inner, docRef);
      ctx2d.restore();
      return;
    }
    if (tag === 'img-crop') {
      const cx = numToFloat(f[4]);
      const cy = numToFloat(f[5]);
      const cw = Math.max(0, numToFloat(f[6]));
      const ch = Math.max(0, numToFloat(f[7]));
      const inner = f[8];
      ctx2d.save();
      ctx2d.beginPath();
      ctx2d.rect(0, 0, cw, ch);
      ctx2d.clip();
      ctx2d.translate(-cx, -cy);
      drawImageNodeOnContext(ctx2d, inner, docRef);
      ctx2d.restore();
      return;
    }
    if (tag === 'img-frame') {
      const inner = f[4];
      ctx2d.save();
      drawImageNodeOnContext(ctx2d, inner, docRef);
      ctx2d.beginPath();
      ctx2d.strokeStyle = 'black';
      ctx2d.lineWidth = 1;
      ctx2d.strokeRect(0, 0, w, h);
      ctx2d.closePath();
      ctx2d.restore();
      return;
    }
    if (tag === 'img-pinhole') {
      const px = numToFloat(f[2]);
      const py = numToFloat(f[3]);
      const drawMark = Boolean(f[5]);
      const inner = f[6];
      ctx2d.save();
      ctx2d.save();
      drawImageNodeOnContext(ctx2d, inner, docRef);
      ctx2d.restore();
      if (drawMark) {
        ctx2d.beginPath();
        ctx2d.strokeStyle = 'black';
        ctx2d.lineWidth = 1.5;
        ctx2d.moveTo(px - 5, py);
        ctx2d.lineTo(px + 5, py);
        ctx2d.moveTo(px, py - 5);
        ctx2d.lineTo(px, py + 5);
        ctx2d.closePath();
        ctx2d.stroke();
        ctx2d.beginPath();
        ctx2d.strokeStyle = 'white';
        ctx2d.lineWidth = 0.75;
        ctx2d.moveTo(px - 5, py);
        ctx2d.lineTo(px + 5, py);
        ctx2d.moveTo(px, py - 5);
        ctx2d.lineTo(px, py + 5);
        ctx2d.closePath();
        ctx2d.stroke();
      }
      ctx2d.restore();
      return;
    }
    if (tag === 'img-bitmap') {
      const bw = Math.max(1, Math.round(w));
      const bh = Math.max(1, Math.round(h));
      const arrVal = f[4];
      if (!rt.isRawArray(arrVal) || !docRef) return;
      const off = docRef.createElement('canvas');
      off.width = bw;
      off.height = bh;
      const octx = off.getContext('2d');
      const imgData = octx.createImageData(bw, bh);
      const d = imgData.data;
      const src = arrVal.arr;
      const lim = Math.min(bw * bh, src.length);
      for (let i = 0; i < lim; i++) {
        const pk = Math.floor(numToFloat(src[i]));
        const o = i * 4;
        d[o] = Math.floor(pk / 16777216) & 255;
        d[o + 1] = Math.floor(pk / 65536) & 255;
        d[o + 2] = Math.floor(pk / 256) & 255;
        d[o + 3] = pk & 255;
      }
      octx.putImageData(imgData, 0, 0);
      ctx2d.drawImage(off, 0, 0);
    }
  }

  function renderImageOnCanvas(imgVal, canvas) {
    const dims = getImageDims(imgVal);
    const cw = Math.max(1, Math.round(dims.w));
    const ch = Math.max(1, Math.round(dims.h));
    if (canvas.width !== cw) canvas.width = cw;
    if (canvas.height !== ch) canvas.height = ch;
    const ctx2d = canvas.getContext('2d');
    ctx2d.clearRect(0, 0, cw, ch);
    const docShim = canvas.ownerDocument || {
      createElement: function() { return rt.image.createCanvas(1, 1); },
    };
    drawImageNodeOnContext(ctx2d, imgVal, docShim);
    return { width: cw, height: ch, ctx2d: ctx2d };
  }

  function renderImageToContainer(imgVal, container) {
    const target = container || rt.host.getOutputContainer();
    if (!target || !target.ownerDocument) return null;
    const canvas = target.ownerDocument.createElement('canvas');
    canvas.className = 'pyret-image-canvas';
    renderImageOnCanvas(imgVal, canvas);
    target.appendChild(canvas);
    target.scrollTop = target.scrollHeight;
    return canvas;
  }

  function blendPixel(buf, bw, bh, x, y, rgba) {
    const ix = Math.floor(x);
    const iy = Math.floor(y);
    if (ix < 0 || iy < 0 || ix >= bw || iy >= bh) return;
    const o = (iy * bw + ix) * 4;
    const sa = rgba[3] / 255;
    if (sa <= 0) return;
    const da = buf[o + 3] / 255;
    const outA = sa + da * (1 - sa);
    if (outA <= 0) return;
    buf[o] = Math.round((rgba[0] * sa + buf[o] * da * (1 - sa)) / outA);
    buf[o + 1] = Math.round((rgba[1] * sa + buf[o + 1] * da * (1 - sa)) / outA);
    buf[o + 2] = Math.round((rgba[2] * sa + buf[o + 2] * da * (1 - sa)) / outA);
    buf[o + 3] = Math.round(outA * 255);
  }

  function blendPixelClipped(buf, bw, bh, x, y, rgba, minX, minY, maxX, maxY) {
    const ix = Math.floor(x);
    const iy = Math.floor(y);
    if (ix < minX || iy < minY || ix >= maxX || iy >= maxY) return;
    blendPixel(buf, bw, bh, x, y, rgba);
  }

  function rasterizeSwNode(buf: any, bw: number, bh: number, rootOx: number, rootOy: number, rootImg: any) {
    const workStack: any[] = [[rootImg, rootOx, rootOy, 0, 0, bw, bh]];
    while (workStack.length > 0) {
      const item = workStack.pop()!;
      const img = item[0];
      const ox = item[1];
      const oy = item[2];
      const cMinX = item[3];
      const cMinY = item[4];
      const cMaxX = item[5];
      const cMaxY = item[6];
      if (cMinX >= cMaxX || cMinY >= cMaxY) continue;
      if (!isImageVal(img) || img.$name === 'img-empty') continue;
      const f = img.fields;
      const w = Math.max(0, numToFloat(f[0]));
      const h = Math.max(0, numToFloat(f[1]));
      const tag = img.$name;
      if (tag === 'img-overlay') {
        const clipToBot = Boolean(f[11]);
        const nMinX = clipToBot ? Math.max(cMinX, Math.floor(ox)) : cMinX;
        const nMinY = clipToBot ? Math.max(cMinY, Math.floor(oy)) : cMinY;
        const nMaxX = clipToBot ? Math.min(cMaxX, Math.ceil(ox + w)) : cMaxX;
        const nMaxY = clipToBot ? Math.min(cMaxY, Math.ceil(oy + h)) : cMaxY;
        workStack.push([f[5], ox + numToFloat(f[6]), oy + numToFloat(f[7]), nMinX, nMinY, nMaxX, nMaxY]);
        workStack.push([f[8], ox + numToFloat(f[9]), oy + numToFloat(f[10]), nMinX, nMinY, nMaxX, nMaxY]);
        continue;
      }
      if (tag === 'img-frame' || tag === 'img-pinhole') {
        const inner = tag === 'img-frame' ? f[4] : f[6];
        workStack.push([inner, ox, oy, cMinX, cMinY, cMaxX, cMaxY]);
        continue;
      }
      if (tag === 'img-crop') {
        const cx = numToFloat(f[4]);
        const cy = numToFloat(f[5]);
        const cw = Math.max(0, numToFloat(f[6]));
        const ch = Math.max(0, numToFloat(f[7]));
        const inner = f[8];
        const nMinX = Math.max(cMinX, Math.floor(ox));
        const nMinY = Math.max(cMinY, Math.floor(oy));
        const nMaxX = Math.min(cMaxX, Math.floor(ox + cw));
        const nMaxY = Math.min(cMaxY, Math.floor(oy + ch));
        workStack.push([inner, ox - cx, oy - cy, nMinX, nMinY, nMaxX, nMaxY]);
        continue;
      }
      if (tag === 'img-scale') {
        const sx = numToFloat(f[4]);
        const sy = numToFloat(f[5]);
        const inner = f[6];
        if (sx === 0 || sy === 0 || w <= 0 || h <= 0) continue;
        const innerDims = getImageDims(inner);
        const subW = Math.max(1, Math.ceil(innerDims.w));
        const subH = Math.max(1, Math.ceil(innerDims.h));
        const subBuf = new Uint8Array(subW * subH * 4);
        rasterizeSwNode(subBuf, subW, subH, 0, 0, inner);
        const iw = Math.ceil(w);
        const ih = Math.ceil(h);
        const absSx = Math.abs(sx);
        const absSy = Math.abs(sy);
        for (let y = 0; y < ih; y++) {
          const rawY = sy > 0 ? (y + 0.5) / absSy : subH - (y + 0.5) / absSy;
          const srcY = Math.min(subH - 1, Math.max(0, Math.floor(rawY)));
          for (let x = 0; x < iw; x++) {
            const rawX = sx > 0 ? (x + 0.5) / absSx : subW - (x + 0.5) / absSx;
            const srcX = Math.min(subW - 1, Math.max(0, Math.floor(rawX)));
            const so = (srcY * subW + srcX) * 4;
            if (subBuf[so + 3] > 0) {
              blendPixelClipped(
                buf,
                bw,
                bh,
                ox + x,
                oy + y,
                [subBuf[so], subBuf[so + 1], subBuf[so + 2], subBuf[so + 3]],
                cMinX,
                cMinY,
                cMaxX,
                cMaxY
              );
            }
          }
        }
        continue;
      }
      if (tag === 'img-rotate') {
        const deg = numToFloat(f[4]);
        const inner = f.length >= 8 ? f[7] : f[5];
        if (w <= 0 || h <= 0) continue;
        const innerDims = getImageDims(inner);
        const subW = Math.max(1, Math.ceil(innerDims.w));
        const subH = Math.max(1, Math.ceil(innerDims.h));
        const subBuf = new Uint8Array(subW * subH * 4);
        rasterizeSwNode(subBuf, subW, subH, 0, 0, inner);
        const iw = Math.ceil(w);
        const ih = Math.ceil(h);
        const rad = (deg * Math.PI) / 180;
        const cosA = Math.cos(rad);
        const sinA = Math.sin(rad);
        for (let y = 0; y < ih; y++) {
          const ry = y + 0.5 - h / 2;
          for (let x = 0; x < iw; x++) {
            const rx = x + 0.5 - w / 2;
            const srcX = Math.floor(rx * cosA - ry * sinA + innerDims.w / 2);
            const srcY = Math.floor(rx * sinA + ry * cosA + innerDims.h / 2);
            if (srcX >= 0 && srcX < subW && srcY >= 0 && srcY < subH) {
              const so = (srcY * subW + srcX) * 4;
              if (subBuf[so + 3] > 0) {
                blendPixelClipped(
                  buf,
                  bw,
                  bh,
                  ox + x,
                  oy + y,
                  [subBuf[so], subBuf[so + 1], subBuf[so + 2], subBuf[so + 3]],
                  cMinX,
                  cMinY,
                  cMaxX,
                  cMaxY
                );
              }
            }
          }
        }
        continue;
      }
      if (tag === 'img-text') {
        const txt = String(f[5]);
        if (!txt || w <= 0 || h <= 0) continue;
        const rgba = extractColorRgba(f[7], 1);
        const iw = Math.max(1, Math.round(w));
        const ih = Math.max(1, Math.round(h));
        const y0 = Math.max(0, Math.floor(ih * 0.15));
        const y1 = Math.max(y0 + 1, Math.ceil(ih * 0.85));
        for (let ci = 0; ci < txt.length; ci++) {
          const cp = txt.charCodeAt(ci);
          if (cp === 32) continue;
          const x0 = Math.floor((ci * iw) / txt.length);
          const x1 = Math.max(x0 + 1, Math.floor(((ci + 1) * iw) / txt.length) - (iw >= txt.length * 3 ? 1 : 0));
          for (let y = y0; y < y1; y++) {
            for (let x = x0; x < x1; x++) {
              if (((x + y + cp) % 3) !== 0 || x === x0 || y === y0) {
                blendPixelClipped(buf, bw, bh, ox + x, oy + y, rgba, cMinX, cMinY, cMaxX, cMaxY);
              }
            }
          }
        }
        continue;
      }
      if (tag === 'img-rect') {
        const mode = String(f[4]);
        const rgba = extractColorRgba(f[6], numToFloat(f[5]));
        const iw = Math.round(w);
        const ih = Math.round(h);
        for (let y = 0; y < ih; y++) {
          for (let x = 0; x < iw; x++) {
            if (mode !== 'outline' || x === 0 || y === 0 || x === iw - 1 || y === ih - 1) {
              blendPixelClipped(buf, bw, bh, ox + x, oy + y, rgba, cMinX, cMinY, cMaxX, cMaxY);
            }
          }
        }
        continue;
      }
      if (tag === 'img-ellipse') {
        const mode = String(f[4]);
        const rgba = extractColorRgba(f[6], numToFloat(f[5]));
        const rx = w / 2;
        const ry = h / 2;
        if (rx <= 0 || ry <= 0) continue;
        const iw = Math.ceil(w);
        const ih = Math.ceil(h);
        for (let y = 0; y < ih; y++) {
          for (let x = 0; x < iw; x++) {
            const dx = (x + 0.5 - rx) / rx;
            const dy = (y + 0.5 - ry) / ry;
            const d2 = dx * dx + dy * dy;
            if (mode === 'outline') {
              const irx = Math.max(0.5, rx - 1);
              const iry = Math.max(0.5, ry - 1);
              const idx = (x + 0.5 - rx) / irx;
              const idy = (y + 0.5 - ry) / iry;
              if (d2 <= 1 && (idx * idx + idy * idy) >= 1) {
                blendPixelClipped(buf, bw, bh, ox + x, oy + y, rgba, cMinX, cMinY, cMaxX, cMaxY);
              }
            } else if (d2 <= 1) {
              blendPixelClipped(buf, bw, bh, ox + x, oy + y, rgba, cMinX, cMinY, cMaxX, cMaxY);
            }
          }
        }
        continue;
      }
      if (tag === 'img-line') {
        const x1 = numToFloat(f[4]);
        const y1 = numToFloat(f[5]);
        const x2 = numToFloat(f[6]);
        const y2 = numToFloat(f[7]);
        const rgba = extractColorRgba(f[8], 1);
        const steps = Math.max(1, Math.ceil(Math.max(Math.abs(x2 - x1), Math.abs(y2 - y1))));
        for (let s = 0; s <= steps; s++) {
          const t = s / steps;
          blendPixelClipped(buf, bw, bh, ox + x1 + (x2 - x1) * t, oy + y1 + (y2 - y1) * t, rgba, cMinX, cMinY, cMaxX, cMaxY);
        }
        continue;
      }
      if (tag === 'img-polygon') {
        const ptsRaw = pyretListToJsArray(f[4]);
        const pts = ptsRaw.map(function(pt) {
          return rt.isTuple(pt) ? [numToFloat(pt.elems[0]), numToFloat(pt.elems[1])] : [0, 0];
        });
        if (pts.length === 0) continue;
        const modeIdx = f.length >= 9 ? 6 : 5;
        const mode = String(f[modeIdx]);
        const rgba = extractColorRgba(f[modeIdx + 2], numToFloat(f[modeIdx + 1]));
        if (mode === 'outline') {
          for (let i = 0; i < pts.length; i++) {
            const p1 = pts[i];
            const p2 = pts[(i + 1) % pts.length];
            const steps = Math.max(1, Math.ceil(Math.max(Math.abs(p2[0] - p1[0]), Math.abs(p2[1] - p1[1]))));
            for (let s = 0; s <= steps; s++) {
              const t = s / steps;
              blendPixelClipped(buf, bw, bh, ox + p1[0] + (p2[0] - p1[0]) * t, oy + p1[1] + (p2[1] - p1[1]) * t, rgba, cMinX, cMinY, cMaxX, cMaxY);
            }
          }
          continue;
        }
        const iw = Math.ceil(w);
        const ih = Math.ceil(h);
        for (let y = 0; y < ih; y++) {
          const py = y + 0.499999;
          for (let x = 0; x < iw; x++) {
            const px = x + 0.499999;
            let inside = false;
            for (let i = 0, j = pts.length - 1; i < pts.length; j = i++) {
              const xi = pts[i][0], yi = pts[i][1];
              const xj = pts[j][0], yj = pts[j][1];
              if (((yi > py) !== (yj > py)) && (px < ((xj - xi) * (py - yi)) / (yj - yi) + xi)) {
                inside = !inside;
              }
            }
            if (inside) blendPixelClipped(buf, bw, bh, ox + x, oy + y, rgba, cMinX, cMinY, cMaxX, cMaxY);
          }
        }
        continue;
      }
      if (tag === 'img-bitmap') {
        const iw = Math.max(1, Math.round(w));
        const ih = Math.max(1, Math.round(h));
        const arrVal = f[4];
        if (!rt.isRawArray(arrVal)) continue;
        const src = arrVal.arr;
        for (let y = 0; y < ih; y++) {
          for (let x = 0; x < iw; x++) {
            const idx = y * iw + x;
            if (idx < src.length) {
              const pk = Math.floor(numToFloat(src[idx]));
              blendPixelClipped(buf, bw, bh, ox + x, oy + y, [
                Math.floor(pk / 16777216) & 255,
                Math.floor(pk / 65536) & 255,
                Math.floor(pk / 256) & 255,
                pk & 255,
              ], cMinX, cMinY, cMaxX, cMaxY);
            }
          }
        }
      }
    }
  }

  function rasterizeImageToRgba(imgVal) {
    const canCache = Boolean(imgVal && typeof imgVal === 'object' && imgVal.$name !== 'img-bitmap');
    if (canCache && imgVal.$rgbaCache) {
      return imgVal.$rgbaCache;
    }
    const dims = getImageDims(imgVal);
    const rw = Math.max(0, Math.round(dims.w));
    const rh = Math.max(0, Math.round(dims.h));
    if (rw <= 0 || rh <= 0) {
      const emptyRes = { width: rw, height: rh, rgba: new Uint8Array(0) };
      if (canCache) imgVal.$rgbaCache = emptyRes;
      return emptyRes;
    }
    if (hasCanvas2dEnv()) {
      let c = cachedScratchRasterCanvas || null;
      if (!c) {
        c = rt.image.createCanvas(rw, rh);
        cachedScratchRasterCanvas = c;
      }
      renderImageOnCanvas(imgVal, c);
      const d = c.getContext('2d').getImageData(0, 0, rw, rh).data;
      const res = { width: rw, height: rh, rgba: d };
      if (canCache) imgVal.$rgbaCache = res;
      return res;
    }
    const rgba = new Uint8Array(rw * rh * 4);
    rasterizeSwNode(rgba, rw, rh, 0, 0, imgVal);
    const swRes = { width: rw, height: rh, rgba: rgba };
    if (canCache) imgVal.$rgbaCache = swRes;
    return swRes;
  }


    rt.image.registerRenderer({
      isImage: isImageVal,
      getDims: getImageDims,
      renderOnCanvas: renderImageOnCanvas,
      renderToContainer: renderImageToContainer,
      rasterizeRgba: rasterizeImageToRgba,
    });

    const hostOpts = rt.host.runtimeOptions;

    return {
      'image-url': (url: PString): Awaitable<PackedImageTuple> => {
        const u = String(url);
        const nodeZlib = getNodeZlib();
        const nodeFs = getNodeFs();
        const nodePath = getNodePath();
        const nodeChildProcess = getNodeChildProcess();
        if (hostOpts.imageUrls && Object.prototype.hasOwnProperty.call(hostOpts.imageUrls, u)) {
          const mock = hostOpts.imageUrls[u];
          const finishMock = (spec: any): PackedImageTuple => {
            if (typeof spec === 'string' && spec.startsWith('data:image/png;base64,') && nodeZlib) {
              const b64 = spec.slice('data:image/png;base64,'.length);
              const dec = decodePngBufferToPacked(Buffer.from(b64, 'base64'));
              return packTuple(dec.width, dec.height, dec.packed);
            }
            const mw = Math.max(1, Math.floor((spec && spec.width) || 1));
            const mh = Math.max(1, Math.floor((spec && spec.height) || 1));
            const px: number[] = spec && Array.isArray(spec.pixels)
              ? spec.pixels.slice()
              : new Array(mw * mh).fill(255 * 16777216 + 255);
            return packTuple(mw, mh, px);
          };
          if (typeof mock === 'function') {
            const mr = mock(u);
            if (mr && typeof mr.then === 'function') {
              return rt.pause<PackedImageTuple>((restarter) => {
                mr.then(
                  (sp: any) => restarter.resume(finishMock(sp)),
                  (err: any) => {
                    try { rt.hostError(String(err)); } catch (he) { restarter.error(he); }
                  }
                );
              });
            }
            return finishMock(mr);
          }
          return finishMock(mock);
        }
        const doc = typeof (globalThis as any).document !== 'undefined' ? (globalThis as any).document : null;
        const BrowserImage = typeof (globalThis as any).Image !== 'undefined' ? (globalThis as any).Image : null;
        if (doc && BrowserImage) {
          return rt.pause<PackedImageTuple>((restarter) => {
            const extractPixelsOrFallback = (loadedImg: any): PackedImageTuple => {
              const w = Math.max(1, loadedImg.naturalWidth || loadedImg.width || 1);
              const h = Math.max(1, loadedImg.naturalHeight || loadedImg.height || 1);
              try {
                const c = doc.createElement('canvas');
                c.width = w;
                c.height = h;
                const ctx2d = c.getContext('2d');
                ctx2d.drawImage(loadedImg, 0, 0);
                const d = ctx2d.getImageData(0, 0, w, h).data;
                const packed = new Array(w * h);
                for (let i = 0; i < w * h; i++) {
                  const o = i * 4;
                  packed[i] = d[o] * 16777216 + d[o + 1] * 65536 + d[o + 2] * 256 + d[o + 3];
                }
                return packTuple(w, h, packed);
              } catch (_e) {
                const fallbackPacked = new Array(w * h).fill(200 * 16777216 + 200 * 65536 + 200 * 256 + 255);
                return packTuple(w, h, fallbackPacked);
              }
            };
            const primaryUrl = typeof hostOpts.transformImageUrl === 'function' ? String(hostOpts.transformImageUrl(u)) : u;
            const img = new BrowserImage();
            img.crossOrigin = 'anonymous';
            img.onload = () => restarter.resume(extractPixelsOrFallback(img));
            img.onerror = () => {
              const imgNoCors = new BrowserImage();
              imgNoCors.onload = () => restarter.resume(extractPixelsOrFallback(imgNoCors));
              imgNoCors.onerror = () => {
                try { rt.hostError('Failed to load image from URL: ' + u); } catch (he) { restarter.error(he); }
              };
              imgNoCors.src = u;
            };
            img.src = primaryUrl;
          });
        }
        if (u.startsWith('data:image/png;base64,') && nodeZlib) {
          const b64 = u.slice('data:image/png;base64,'.length);
          const dec = decodePngBufferToPacked(Buffer.from(b64, 'base64'));
          return packTuple(dec.width, dec.height, dec.packed);
        }
        if (fetchedImageUrlCache.has(u)) {
          const cached = fetchedImageUrlCache.get(u)!;
          return packTuple(cached.width, cached.height, cached.packed.slice());
        }
        if (!rt.host.hasVirtualFs && nodeFs && nodePath && u.startsWith('/') && !u.startsWith('//') && nodeZlib) {
          const relClean = u.replace(/^\/+/, '');
          let curDir = nodePath.resolve(typeof hostOpts.baseDir === 'string' && hostOpts.baseDir ? hostOpts.baseDir : '.');
          while (true) {
            const cand = nodePath.join(curDir, relClean);
            if (nodeFs.existsSync(cand)) {
              const dec = decodePngBufferToPacked(nodeFs.readFileSync(cand));
              fetchedImageUrlCache.set(u, dec);
              return packTuple(dec.width, dec.height, dec.packed.slice());
            }
            const parentDir = nodePath.dirname(curDir);
            if (parentDir === curDir) break;
            curDir = parentDir;
          }
        }
        const inAsync = Boolean(rt.rawRuntime && rt.rawRuntime.inAsyncRun);
        if (inAsync && typeof fetch === 'function' && /^https?:\/\//i.test(u) && nodeZlib) {
          return rt.pause<PackedImageTuple>((restarter) => {
            fetch(u)
              .then((resp) => {
                if (!resp.ok) throw new Error('HTTP ' + String(resp.status) + ' fetching ' + u);
                return resp.arrayBuffer();
              })
              .then(
                (ab) => {
                  try {
                    const dec = decodePngBufferToPacked(Buffer.from(ab));
                    fetchedImageUrlCache.set(u, dec);
                    restarter.resume(packTuple(dec.width, dec.height, dec.packed.slice()));
                  } catch (e) {
                    restarter.error(e);
                  }
                },
                (err) => {
                  try { rt.hostError('Failed to load image from URL: ' + u + ' (' + String(err) + ')'); } catch (he) { restarter.error(he); }
                }
              );
          });
        }
        if (!inAsync && nodeChildProcess && nodeZlib && /^https?:\/\//i.test(u)) {
          try {
            const b64 = nodeChildProcess.execFileSync(
              process.execPath,
              [
                '-e',
                'fetch(process.argv[1]).then(async r=>{if(!r.ok)process.exit(2);process.stdout.write(Buffer.from(await r.arrayBuffer()).toString("base64"))},()=>process.exit(2))',
                u,
              ],
              { encoding: 'utf8', timeout: 10000, maxBuffer: 20 * 1024 * 1024 }
            );
            const dec = decodePngBufferToPacked(Buffer.from(b64, 'base64'));
            fetchedImageUrlCache.set(u, dec);
            return packTuple(dec.width, dec.height, dec.packed.slice());
          } catch (_e) {
            return rt.hostError('Failed to load image from URL: ' + u);
          }
        }
        return rt.hostError('Cannot load remote image URL in headless mode: ' + u);
      },

      'image-file': (p: PString): PackedImageTuple => {
        const nodeFs = getNodeFs();
        const nodeZlib = getNodeZlib();
        if (rt.host.hasVirtualFs || !nodeFs) {
          const raw = rt.host.readVirtualFile(p);
          if (raw === undefined) {
            return rt.hostError('Image file not found: ' + String(p));
          }
          if (raw.startsWith('data:image/png;base64,') && nodeZlib) {
            const dec = decodePngBufferToPacked(Buffer.from(raw.slice('data:image/png;base64,'.length), 'base64'));
            return packTuple(dec.width, dec.height, dec.packed);
          }
          return rt.hostError('Unsupported virtual image format: ' + String(p));
        }
        try {
          const buf = nodeFs.readFileSync(resolveLocalPath(rt, p));
          const dec = decodePngBufferToPacked(buf);
          return packTuple(dec.width, dec.height, dec.packed);
        } catch (e: any) {
          if (e && e.tag) throw e;
          return rt.hostError(e && e.message ? e.message : 'Failed to read image file');
        }
      },

      'save-image': (imgVal: unknown, p: PString): PNothing => {
        const rast = rasterizeImageToRgba(imgVal);
        const nodeFs = getNodeFs();
        const nodePath = getNodePath();
        const nodeZlib = getNodeZlib();
        if (rt.host.hasVirtualFs) {
          if (nodeZlib) {
            const png = encodeRgbaToPngBuffer(rast.width, rast.height, rast.rgba);
            rt.host.writeVirtualFile(p, 'data:image/png;base64,' + png.toString('base64'));
          } else {
            rt.host.writeVirtualFile(p, 'IMAGE:' + rast.width + 'x' + rast.height);
          }
          return rt.NOTHING;
        }
        if (nodeFs && nodeZlib) {
          try {
            const outP = resolveLocalPath(rt, p);
            if (nodePath) {
              nodeFs.mkdirSync(nodePath.dirname(outP), { recursive: true });
            }
            const png = encodeRgbaToPngBuffer(rast.width, rast.height, rast.rgba);
            nodeFs.writeFileSync(outP, png);
            return rt.NOTHING;
          } catch (e: any) {
            return rt.hostError(e && e.message ? e.message : 'Failed to save image');
          }
        }
        return rt.NOTHING;
      },

      'measure-text': (
        txt: PString,
        sz: PNumber,
        face: PString,
        family: PString,
        style: PString,
        weight: PString,
        _underline: PBoolean
      ): TextMetricsTuple => {
        return measurePyretText(txt, sz, face, family, style, weight) as TextMetricsTuple;
      },

      'rasterize': (imgVal: any): PackedImageTuple => {
        if (isImageVal(imgVal) && imgVal.$name === 'img-bitmap' && imgVal.fields.length >= 5) {
          return rt.tuple([imgVal.fields[0] as PNumber, imgVal.fields[1] as PNumber, imgVal.fields[4] as PRawArray<PNumber>]);
        }
        const canCache = Boolean(imgVal && typeof imgVal === 'object' && imgVal.$name !== 'img-bitmap');
        if (canCache && imgVal.$packedRasterTuple) {
          return imgVal.$packedRasterTuple;
        }
        const rast = rasterizeImageToRgba(imgVal);
        if (rast.width <= 0 || rast.height <= 0) {
          const emptyTup = packTuple(rast.width, rast.height, []);
          if (canCache) imgVal.$packedRasterTuple = emptyTup;
          return emptyTup;
        }
        const total = rast.width * rast.height;
        const packed = new Array(total);
        const rgba = rast.rgba;
        for (let i = 0; i < total; i++) {
          const o = i * 4;
          packed[i] = rgba[o] * 16777216 + ((rgba[o + 1] << 16) | (rgba[o + 2] << 8) | rgba[o + 3]);
        }
        const tup = packTuple(rast.width, rast.height, packed);
        if (canCache) imgVal.$packedRasterTuple = tup;
        return tup;
      },

      'color-at': (imgVal: any, xVal: PNumber, yVal: PNumber): PNumber => {
        const px = Math.floor(numToFloat(xVal));
        const py = Math.floor(numToFloat(yVal));
        if (imgVal && typeof imgVal === 'object' && imgVal.$rgbaCache) {
          const c = imgVal.$rgbaCache;
          if (px < 0 || py < 0 || px >= c.width || py >= c.height) return rt.int(0);
          const o = (py * c.width + px) * 4;
          return rt.int(c.rgba[o] * 16777216 + ((c.rgba[o + 1] << 16) | (c.rgba[o + 2] << 8) | c.rgba[o + 3]));
        }
        if (hasCanvas2dEnv()) {
          if (!cachedProbe1x1) {
            const c = rt.image.createCanvas(1, 1);
            cachedProbe1x1 = {
              canvas: c,
              ctx2d: c.getContext('2d'),
              docShim: c.ownerDocument || {
                createElement: () => rt.image.createCanvas(1, 1),
              },
            };
          }
          const ctx2d = cachedProbe1x1.ctx2d;
          ctx2d.save();
          ctx2d.clearRect(0, 0, 1, 1);
          ctx2d.translate(-px, -py);
          drawImageNodeOnContext(ctx2d, imgVal, cachedProbe1x1.docShim);
          ctx2d.restore();
          const d = ctx2d.getImageData(0, 0, 1, 1).data;
          return rt.int(d[0] * 16777216 + ((d[1] << 16) | (d[2] << 8) | d[3]));
        }
        const rast = rasterizeImageToRgba(imgVal);
        if (px < 0 || py < 0 || px >= rast.width || py >= rast.height) return rt.int(0);
        const o = (py * rast.width + px) * 4;
        return rt.int(rast.rgba[o] * 16777216 + ((rast.rgba[o + 1] << 16) | (rast.rgba[o + 2] << 8) | rast.rgba[o + 3]));
      },

      'images-difference': (img1: any, img2: any): ImagesDiffTuple => {
        const d1 = getImageDims(img1);
        const d2 = getImageDims(img2);
        const w1 = Math.round(d1.w);
        const h1 = Math.round(d1.h);
        const w2 = Math.round(d2.w);
        const h2 = Math.round(d2.h);
        if (Math.floor(w1) !== Math.floor(w2) || Math.floor(h1) !== Math.floor(h2)) {
          return rt.tuple([
            false,
            'different-size([' + String(w1) + ', ' + String(h1) + '], [' + String(w2) + ', ' + String(h2) + '])',
            rt.int(0),
          ]);
        }
        if (w1 <= 0 || h1 <= 0) {
          return rt.tuple([true, '', rt.rough(0)]);
        }
        const r1 = rasterizeImageToRgba(img1);
        const r2 = rasterizeImageToRgba(img2);
        if (r1.width !== r2.width || r1.height !== r2.height || r1.rgba.length !== r2.rgba.length) {
          return rt.tuple([
            false,
            'different-size-dom([' + String(r1.width) + ', ' + String(r1.height) + '], [' + String(r2.width) + ', ' + String(r2.height) + '])',
            rt.int(0),
          ]);
        }
        let squares = 0;
        const len = r1.rgba.length;
        for (let i = 0; i < len; i++) {
          const df = r1.rgba[i] - r2.rgba[i];
          squares += df * df;
        }
        const rms = len > 0 ? Math.sqrt(squares / len) : 0;
        return rt.tuple([true, '', rt.rough(rms)]);
      },

      'images-equal': (img1: any, img2: any): PBoolean => {
        if (!isImageVal(img1) || !isImageVal(img2)) return false;
        if (!img1.$singleton && !img2.$singleton && img1.$id === img2.$id) return true;
        const r1 = rasterizeImageToRgba(img1);
        const r2 = rasterizeImageToRgba(img2);
        if (r1.width !== r2.width || r1.height !== r2.height || r1.rgba.length !== r2.rgba.length) return false;
        for (let i = 0; i < r1.rgba.length; i++) {
          if (r1.rgba[i] !== r2.rgba[i]) return false;
        }
        return true;
      },
    };
  },
});

export = imageLibModule;
