import { Loc } from '../srcloc';
import {
  Expr,
  PrimName,
  Ty,
  tyArrow,
  tyBool,
  tyBot,
  tyForall,
  tyNothing,
  tyNum,
  tyRawArray,
  tyRecord,
  tyRef,
  tyRow,
  tyStr,
  tyTable,
  tyTop,
  tyTuple,
  tyVar,
} from './ir';
import { floatToBits } from './wire';

export interface PrimSig {
  readonly params: readonly Ty[];
  readonly ret: Ty;
}

const n1: PrimSig = { params: [tyNum], ret: tyNum };
const n2: PrimSig = { params: [tyNum, tyNum], ret: tyNum };
const nCmp: PrimSig = { params: [tyNum, tyNum], ret: tyBool };
const nPred: PrimSig = { params: [tyNum], ret: tyBool };
const s1: PrimSig = { params: [tyStr], ret: tyStr };
const s2: PrimSig = { params: [tyStr, tyStr], ret: tyStr };
const sCmp: PrimSig = { params: [tyStr, tyStr], ret: tyBool };

export const PRIM_TYPES: Readonly<Record<PrimName, PrimSig>> = {
  'num-add': n2,
  'num-sub': n2,
  'num-mul': n2,
  'num-div': n2,
  'num-lt': nCmp,
  'num-le': nCmp,
  'num-gt': nCmp,
  'num-ge': nCmp,
  'num-equal': nCmp,
  'num-max': n2,
  'num-min': n2,
  'num-abs': n1,
  'num-sqr': n1,
  'num-sqrt': n1,
  'num-sin': n1,
  'num-cos': n1,
  'num-tan': n1,
  'num-asin': n1,
  'num-acos': n1,
  'num-atan': n1,
  'num-atan2': n2,
  'num-exp': n1,
  'num-log': n1,
  'num-expt': n2,
  'num-modulo': n2,
  'num-remainder': n2,
  'num-floor': n1,
  'num-ceiling': n1,
  'num-truncate': n1,
  'num-round': n1,
  'num-round-even': n1,
  'num-floor-digits': n2,
  'num-ceiling-digits': n2,
  'num-truncate-digits': n2,
  'num-round-digits': n2,
  'num-round-even-digits': n2,
  'num-floor-place': n2,
  'num-ceiling-place': n2,
  'num-truncate-place': n2,
  'num-round-place': n2,
  'num-round-even-place': n2,
  'num-exact': n1,
  'num-to-roughnum': n1,
  'num-to-fixnum': n1,
  'num-is-integer': nPred,
  'num-is-rational': nPred,
  'num-is-roughnum': nPred,
  'num-is-fixnum': nPred,
  'num-is-positive': nPred,
  'num-is-negative': nPred,
  'num-is-non-positive': nPred,
  'num-is-non-negative': nPred,
  'check-non-neg-tol': n1,
  'num-within3': { params: [tyNum, tyNum, tyNum], ret: tyBool },
  'num-within-abs3': { params: [tyNum, tyNum, tyNum], ret: tyBool },
  'num-within-rel3': { params: [tyNum, tyNum, tyNum], ret: tyBool },
  'num-to-string': { params: [tyNum], ret: tyStr },
  'num-to-string-digits': { params: [tyNum, tyNum], ret: tyStr },
  'str-append': s2,
  'str-equal': sCmp,
  'str-lt': sCmp,
  'str-le': sCmp,
  'str-gt': sCmp,
  'str-ge': sCmp,
  'str-length': { params: [tyStr], ret: tyNum },
  'str-repeat': { params: [tyStr, tyNum], ret: tyStr },
  'str-substring': { params: [tyStr, tyNum, tyNum], ret: tyStr },
  'str-char-at': { params: [tyStr, tyNum], ret: tyStr },
  'str-replace': { params: [tyStr, tyStr, tyStr], ret: tyStr },
  'str-contains': sCmp,
  'str-starts-with': sCmp,
  'str-ends-with': sCmp,
  'str-index-of': { params: [tyStr, tyStr], ret: tyNum },
  'str-find': { params: [tyStr, tyStr], ret: tyNum },
  'str-to-upper': s1,
  'str-to-lower': s1,
  'str-is-number': { params: [tyStr], ret: tyBool },
  'str-parse-num': { params: [tyStr], ret: tyNum },
  'str-to-code-point': { params: [tyStr], ret: tyNum },
  'str-from-code-point': { params: [tyNum], ret: tyStr },
  'bool-not': { params: [tyBool], ret: tyBool },
  'equal-always': { params: [tyTop, tyTop], ret: tyBool },
  'not-equal-always': { params: [tyTop, tyTop], ret: tyBool },
  'equal-now': { params: [tyTop, tyTop], ret: tyBool },
  'identical': { params: [tyTop, tyTop], ret: tyBool },
  'roughly-equal': { params: [tyTop, tyTop], ret: tyBool },
  'roughly-equal-now': { params: [tyTop, tyTop], ret: tyBool },
  'within3': { params: [tyNum, tyTop, tyTop], ret: tyBool },
  'within-abs3': { params: [tyNum, tyTop, tyTop], ret: tyBool },
  'within-rel3': { params: [tyNum, tyTop, tyTop], ret: tyBool },
  'within-now3': { params: [tyNum, tyTop, tyTop], ret: tyBool },
  'within-abs-now3': { params: [tyNum, tyTop, tyTop], ret: tyBool },
  'within-rel-now3': { params: [tyNum, tyTop, tyTop], ret: tyBool },
  'to-string': { params: [tyTop], ret: tyStr },
  'to-repr': { params: [tyTop], ret: tyStr },
  'is-boolean': { params: [tyTop], ret: tyBool },
  'is-number': { params: [tyTop], ret: tyBool },
  'is-string': { params: [tyTop], ret: tyBool },
  'is-nothing': { params: [tyTop], ret: tyBool },
  'is-function': { params: [tyTop], ret: tyBool },
  'is-tuple': { params: [tyTop], ret: tyBool },
  'is-object': { params: [tyTop], ret: tyBool },
  'is-table': { params: [tyTop], ret: tyBool },
  'is-row': { params: [tyTop], ret: tyBool },
  'is-raw-array': { params: [tyTop], ret: tyBool },
  'is-ref': { params: [tyTop], ret: tyBool },
  'has-field': { params: [tyRecord([]), tyStr], ret: tyBool },
  'print-val': { params: [tyTop], ret: tyNothing },
  'time-now': { params: [], ret: tyNum },
  'io-input': { params: [], ret: tyStr },
  'io-prompt': { params: [tyStr], ret: tyStr },
  'fs-read-file': { params: [tyStr], ret: tyStr },
  'fs-write-file': { params: [tyStr, tyStr], ret: tyNothing },
  'fs-append-file': { params: [tyStr, tyStr], ret: tyNothing },
  'fs-exists': { params: [tyStr], ret: tyBool },
  'fs-is-file': { params: [tyStr], ret: tyBool },
  'fs-is-dir': { params: [tyStr], ret: tyBool },
  'fs-create-dir': { params: [tyStr], ret: tyNothing },
  'fs-list-files': { params: [tyStr], ret: tyRawArray(tyStr) },
  'fs-stat-times': { params: [tyStr], ret: tyTuple([tyNum, tyNum, tyNum, tyNum]) },
  'fs-real-path': { params: [tyStr], ret: tyStr },
  'path-join': { params: [tyStr, tyStr], ret: tyStr },
  'path-resolve': { params: [tyStr], ret: tyStr },
  'path-normalize': { params: [tyStr], ret: tyStr },
  'path-dirname': { params: [tyStr], ret: tyStr },
  'path-basename': { params: [tyStr, tyStr], ret: tyStr },
  'path-extname': { params: [tyStr], ret: tyStr },
  'path-relative': { params: [tyStr, tyStr], ret: tyStr },
  'path-is-absolute': { params: [tyStr], ret: tyBool },
  'path-sep': { params: [], ret: tyStr },
  'sys-exit': { params: [tyNum, tyBool], ret: tyBot },
  'sys-get-cli-args': { params: [], ret: tyRawArray(tyStr) },
  'host-image-url': { params: [tyStr], ret: tyTuple([tyNum, tyNum, tyRawArray(tyNum)]) },
  'host-image-file': { params: [tyStr], ret: tyTuple([tyNum, tyNum, tyRawArray(tyNum)]) },
  'host-save-image': { params: [tyTop, tyStr], ret: tyNothing },
  'host-render-image': { params: [tyTop], ret: tyTuple([tyNum, tyNum, tyRawArray(tyNum)]) },
  'host-reactor-open': { params: [tyStr, tyTop], ret: tyNum },
  'host-reactor-step': { params: [tyNum, tyTop, tyNum, tyBool, tyBool], ret: tyTuple([tyStr, tyStr, tyNum, tyNum]) },
  'host-chart-spec': { params: [tyTop], ret: tyStr },
  'host-chart-image': { params: [tyTop], ret: tyTuple([tyNum, tyNum, tyRawArray(tyNum)]) },
  'host-chart-display': { params: [tyTop], ret: tyTuple([tyNum, tyNum, tyRawArray(tyNum)]) },
  'host-image-measure-text': { params: [tyStr, tyNum, tyStr, tyStr, tyStr, tyStr, tyBool], ret: tyTuple([tyNum, tyNum, tyNum]) },
  'host-image-rasterize': { params: [tyTop], ret: tyTuple([tyNum, tyNum, tyRawArray(tyNum)]) },
  'host-image-color-at': { params: [tyTop, tyNum, tyNum], ret: tyNum },
  'host-images-difference': { params: [tyTop, tyTop], ret: tyTuple([tyBool, tyStr, tyNum]) },
  'host-images-equal': { params: [tyTop, tyTop], ret: tyBool },
};

export type PolyStoreOp =
  | 'ref-get'
  | 'ref-set'
  | 'raw-array-of'
  | 'raw-array-get'
  | 'raw-array-set'
  | 'raw-array-length';

export type BuiltinEntry =
  | { readonly kind: 'nothing' }
  | { readonly kind: 'const-rough'; readonly bits: bigint }
  | { readonly kind: 'prim'; readonly prim: PrimName; readonly sig: PrimSig }
  | { readonly kind: 'within'; readonly prim3: PrimName; readonly elemTy: Ty }
  | { readonly kind: 'poly-store'; readonly op: PolyStoreOp }
  | { readonly kind: 'try-catch' }
  | { readonly kind: 'table-empty-from-row' }
  | { readonly kind: 'raise' }
  | { readonly kind: 'print' }
  | { readonly kind: 'display' }
  | { readonly kind: 'negate' };

function p(prim: PrimName): BuiltinEntry {
  return { kind: 'prim', prim, sig: PRIM_TYPES[prim] };
}

const BASE_BUILTINS: ReadonlyMap<string, BuiltinEntry> = new Map<string, BuiltinEntry>([
  ['nothing', { kind: 'nothing' }],
  ['raise', { kind: 'raise' }],
  ['print', { kind: 'print' }],
  ['display', { kind: 'display' }],
  ['print-error', { kind: 'print' }],
  ['display-error', { kind: 'display' }],
  ['time-now', p('time-now')],
  ['not', p('bool-not')],
  ['tostring', p('to-string')],
  ['to-string', p('to-string')],
  ['torepr', p('to-repr')],
  ['to-repr', p('to-repr')],
  ['equal-always', p('equal-always')],
  ['equal-now', p('equal-now')],
  ['identical', p('identical')],
  ['roughly-equal', p('roughly-equal')],
  ['roughly-equal-always', p('roughly-equal')],
  ['roughly-equal-now', p('roughly-equal-now')],
  ['is-boolean', p('is-boolean')],
  ['is-number', p('is-number')],
  ['is-string', p('is-string')],
  ['is-nothing', p('is-nothing')],
  ['is-function', p('is-function')],
  ['is-tuple', p('is-tuple')],
  ['is-object', p('is-object')],
  ['is-table', p('is-table')],
  ['is-row', p('is-row')],
  ['is-raw-array', p('is-raw-array')],
  ['is-ref', p('is-ref')],
  ['ref-get', { kind: 'poly-store', op: 'ref-get' }],
  ['ref-set', { kind: 'poly-store', op: 'ref-set' }],
  ['raw-array-of', { kind: 'poly-store', op: 'raw-array-of' }],
  ['raw-array-get', { kind: 'poly-store', op: 'raw-array-get' }],
  ['raw-array-set', { kind: 'poly-store', op: 'raw-array-set' }],
  ['raw-array-length', { kind: 'poly-store', op: 'raw-array-length' }],
  ['prim-try-catch', { kind: 'try-catch' }],
  ['prim-table-empty-from-row', { kind: 'table-empty-from-row' }],
  ['prim-time-now', p('time-now')],
  ['prim-io-input', p('io-input')],
  ['prim-io-prompt', p('io-prompt')],
  ['prim-fs-read-file', p('fs-read-file')],
  ['prim-fs-write-file', p('fs-write-file')],
  ['prim-fs-append-file', p('fs-append-file')],
  ['prim-fs-exists', p('fs-exists')],
  ['prim-fs-is-file', p('fs-is-file')],
  ['prim-fs-is-dir', p('fs-is-dir')],
  ['prim-fs-create-dir', p('fs-create-dir')],
  ['prim-fs-list-files', p('fs-list-files')],
  ['prim-fs-stat-times', p('fs-stat-times')],
  ['prim-fs-real-path', p('fs-real-path')],
  ['prim-path-join', p('path-join')],
  ['prim-path-resolve', p('path-resolve')],
  ['prim-path-normalize', p('path-normalize')],
  ['prim-path-dirname', p('path-dirname')],
  ['prim-path-basename', p('path-basename')],
  ['prim-path-extname', p('path-extname')],
  ['prim-path-relative', p('path-relative')],
  ['prim-path-is-absolute', p('path-is-absolute')],
  ['prim-path-sep', p('path-sep')],
  ['prim-sys-exit', p('sys-exit')],
  ['prim-sys-get-cli-args', p('sys-get-cli-args')],
  ['prim-host-image-url', p('host-image-url')],
  ['prim-host-image-file', p('host-image-file')],
  ['prim-host-save-image', p('host-save-image')],
  ['prim-host-render-image', p('host-render-image')],
  ['prim-host-reactor-open', p('host-reactor-open')],
  ['prim-host-reactor-step', p('host-reactor-step')],
  ['prim-host-chart-spec', p('host-chart-spec')],
  ['prim-host-chart-image', p('host-chart-image')],
  ['prim-host-chart-display', p('host-chart-display')],
  ['prim-host-image-measure-text', p('host-image-measure-text')],
  ['prim-host-image-rasterize', p('host-image-rasterize')],
  ['prim-host-image-color-at', p('host-image-color-at')],
  ['prim-host-images-difference', p('host-images-difference')],
  ['prim-host-images-equal', p('host-images-equal')],
  ['has-field', p('has-field')],
  ['within', { kind: 'within', prim3: 'within3', elemTy: tyTop }],
  ['within-now', { kind: 'within', prim3: 'within-now3', elemTy: tyTop }],
  ['within-abs', { kind: 'within', prim3: 'within-abs3', elemTy: tyTop }],
  ['within-abs-now', { kind: 'within', prim3: 'within-abs-now3', elemTy: tyTop }],
  ['within-rel', { kind: 'within', prim3: 'within-rel3', elemTy: tyTop }],
  ['within-rel-now', { kind: 'within', prim3: 'within-rel-now3', elemTy: tyTop }],
  ['num-within', { kind: 'within', prim3: 'num-within3', elemTy: tyNum }],
  ['num-within-abs', { kind: 'within', prim3: 'num-within-abs3', elemTy: tyNum }],
  ['num-within-rel', { kind: 'within', prim3: 'num-within-rel3', elemTy: tyNum }],
  ['num-equal', p('num-equal')],
  ['num-max', p('num-max')],
  ['num-min', p('num-min')],
  ['num-abs', p('num-abs')],
  ['num-sqr', p('num-sqr')],
  ['num-sqrt', p('num-sqrt')],
  ['num-sin', p('num-sin')],
  ['num-cos', p('num-cos')],
  ['num-tan', p('num-tan')],
  ['num-asin', p('num-asin')],
  ['num-acos', p('num-acos')],
  ['num-atan', p('num-atan')],
  ['num-atan2', p('num-atan2')],
  ['num-exp', p('num-exp')],
  ['num-log', p('num-log')],
  ['num-expt', p('num-expt')],
  ['num-modulo', p('num-modulo')],
  ['num-remainder', p('num-remainder')],
  ['num-floor', p('num-floor')],
  ['num-ceiling', p('num-ceiling')],
  ['num-truncate', p('num-truncate')],
  ['num-round', p('num-round')],
  ['num-round-even', p('num-round-even')],
  ['num-floor-digits', p('num-floor-digits')],
  ['num-ceiling-digits', p('num-ceiling-digits')],
  ['num-truncate-digits', p('num-truncate-digits')],
  ['num-round-digits', p('num-round-digits')],
  ['num-round-even-digits', p('num-round-even-digits')],
  ['num-floor-place', p('num-floor-place')],
  ['num-ceiling-place', p('num-ceiling-place')],
  ['num-truncate-place', p('num-truncate-place')],
  ['num-round-place', p('num-round-place')],
  ['num-round-even-place', p('num-round-even-place')],
  ['num-exact', p('num-exact')],
  ['num-to-rational', p('num-exact')],
  ['num-to-roughnum', p('num-to-roughnum')],
  ['num-to-fixnum', p('num-to-fixnum')],
  ['num-is-integer', p('num-is-integer')],
  ['num-is-rational', p('num-is-rational')],
  ['num-is-roughnum', p('num-is-roughnum')],
  ['num-is-fixnum', p('num-is-fixnum')],
  ['num-is-positive', p('num-is-positive')],
  ['num-is-negative', p('num-is-negative')],
  ['num-is-non-positive', p('num-is-non-positive')],
  ['num-is-non-negative', p('num-is-non-negative')],
  ['num-to-string', p('num-to-string')],
  ['num-tostring', p('num-to-string')],
  ['num-to-string-digits', p('num-to-string-digits')],
  ['string-append', p('str-append')],
  ['string-equal', p('str-equal')],
  ['string-length', p('str-length')],
  ['string-repeat', p('str-repeat')],
  ['string-substring', p('str-substring')],
  ['string-char-at', p('str-char-at')],
  ['string-replace', p('str-replace')],
  ['string-contains', p('str-contains')],
  ['string-starts-with', p('str-starts-with')],
  ['string-ends-with', p('str-ends-with')],
  ['string-index-of', p('str-index-of')],
  ['string-find', p('str-find')],
  ['string-get-index', p('str-find')],
  ['string-to-upper', p('str-to-upper')],
  ['string-toupper', p('str-to-upper')],
  ['string-to-lower', p('str-to-lower')],
  ['string-tolower', p('str-to-lower')],
  ['string-is-number', p('str-is-number')],
  ['string-isnumber', p('str-is-number')],
  ['str-parse-num', p('str-parse-num')],
  ['string-to-code-point', p('str-to-code-point')],
  ['string-from-code-point', p('str-from-code-point')],
]);

const STARTER2024_EXTRAS: ReadonlyMap<string, BuiltinEntry> = new Map<string, BuiltinEntry>([
  ['abs', p('num-abs')],
  ['sin', p('num-sin')],
  ['cos', p('num-cos')],
  ['tan', p('num-tan')],
  ['expt', p('num-expt')],
  ['sqr', p('num-sqr')],
  ['sqrt', p('num-sqrt')],
  ['negate', { kind: 'negate' }],
  ['PI', { kind: 'const-rough', bits: floatToBits(Math.PI) }],
  ['pi', { kind: 'const-rough', bits: floatToBits(Math.PI) }],
  ['E', { kind: 'const-rough', bits: floatToBits(Math.E) }],
  ['e', { kind: 'const-rough', bits: floatToBits(Math.E) }],
]);

export function lookupBuiltin(name: string, contextName?: string): BuiltinEntry | undefined {
  const base = BASE_BUILTINS.get(name);
  if (base !== undefined) return base;
  if (contextName === 'starter2024') {
    return STARTER2024_EXTRAS.get(name);
  }
  return undefined;
}

export function getBuiltinValueNames(contextName?: string): string[] {
  const out: string[] = [];
  for (const k of BASE_BUILTINS.keys()) {
    if (!k.startsWith('prim-')) out.push(k);
  }
  if (contextName === 'starter2024') {
    for (const k of STARTER2024_EXTRAS.keys()) {
      if (!k.startsWith('prim-')) out.push(k);
    }
  }
  return out;
}

export function elaborateBuiltinValue(entry: BuiltinEntry, loc: Loc): { expr: Expr; ty: Ty } {
  switch (entry.kind) {
    case 'nothing':
      return { expr: { tag: 'lit', lit: { tag: 'nothing' }, loc }, ty: tyNothing };
    case 'const-rough':
      return {
        expr: { tag: 'lit', lit: { tag: 'num', val: { tag: 'rough', bits: entry.bits } }, loc },
        ty: tyNum,
      };
    case 'prim': {
      const paramCount = entry.sig.params.length;
      const args: Expr[] = [];
      for (let i = 0; i < paramCount; i++) {
        args.push({ tag: 'bvar', idx: i, loc });
      }
      return {
        expr: {
          tag: 'lam',
          params: entry.sig.params,
          body: { tag: 'prim', prim: entry.prim, args, loc },
          loc,
        },
        ty: tyArrow(entry.sig.params, entry.sig.ret),
      };
    }
    case 'within': {
      const innerClosure: Expr = {
        tag: 'lam',
        params: [entry.elemTy, entry.elemTy],
        body: {
          tag: 'prim',
          prim: entry.prim3,
          args: [
            { tag: 'bvar', idx: 2, loc },
            { tag: 'bvar', idx: 0, loc },
            { tag: 'bvar', idx: 1, loc },
          ],
          loc,
        },
        loc,
      };
      return {
        expr: {
          tag: 'lam',
          params: [tyNum],
          body: {
            tag: 'let',
            ty: tyNum,
            val: { tag: 'prim', prim: 'check-non-neg-tol', args: [{ tag: 'bvar', idx: 0, loc }], loc },
            body: innerClosure,
            loc,
          },
          loc,
        },
        ty: tyArrow([tyNum], tyArrow([entry.elemTy, entry.elemTy], tyBool)),
      };
    }
    case 'raise':
      return {
        expr: {
          tag: 'lam',
          params: [tyTop],
          body: { tag: 'raise', expr: { tag: 'bvar', idx: 0, loc }, loc },
          loc,
        },
        ty: tyArrow([tyTop], tyBot),
      };
    case 'print':
      return {
        expr: {
          tag: 'lam',
          params: [tyTop],
          body: {
            tag: 'seq',
            first: { tag: 'prim', prim: 'print-val', args: [{ tag: 'bvar', idx: 0, loc }], loc },
            second: { tag: 'bvar', idx: 0, loc },
            loc,
          },
          loc,
        },
        ty: tyArrow([tyTop], tyTop),
      };
    case 'display':
      return {
        expr: {
          tag: 'lam',
          params: [tyTop],
          body: {
            tag: 'seq',
            first: {
              tag: 'prim',
              prim: 'print-val',
              args: [
                {
                  tag: 'sub',
                  expr: {
                    tag: 'tuple',
                    elems: [
                      { tag: 'lit', lit: { tag: 'str', val: '__pyret_display__' }, loc },
                      { tag: 'bvar', idx: 0, loc },
                    ],
                    loc,
                  },
                  ty: tyTop,
                  loc,
                },
              ],
              loc,
            },
            second: { tag: 'bvar', idx: 0, loc },
            loc,
          },
          loc,
        },
        ty: tyArrow([tyTop], tyTop),
      };
    case 'negate':
      return {
        expr: {
          tag: 'lam',
          params: [tyNum],
          body: {
            tag: 'prim',
            prim: 'num-sub',
            args: [
              { tag: 'lit', lit: { tag: 'num', val: { tag: 'exact', num: 0n, den: 1n } }, loc },
              { tag: 'bvar', idx: 0, loc },
            ],
            loc,
          },
          loc,
        },
        ty: tyArrow([tyNum], tyNum),
      };
    case 'poly-store': {
      const a = tyVar(0);
      switch (entry.op) {
        case 'ref-get':
          return {
            expr: {
              tag: 'ty-lam',
              body: {
                tag: 'lam',
                params: [tyRef(a)],
                body: { tag: 'deref', refExpr: { tag: 'bvar', idx: 0, loc }, loc },
                loc,
              },
              loc,
            },
            ty: tyForall(tyArrow([tyRef(a)], a)),
          };
        case 'ref-set':
          return {
            expr: {
              tag: 'ty-lam',
              body: {
                tag: 'lam',
                params: [tyRef(a), a],
                body: {
                  tag: 'set-ref',
                  refExpr: { tag: 'bvar', idx: 0, loc },
                  val: { tag: 'bvar', idx: 1, loc },
                  loc,
                },
                loc,
              },
              loc,
            },
            ty: tyForall(tyArrow([tyRef(a), a], tyNothing)),
          };
        case 'raw-array-of':
          return {
            expr: {
              tag: 'ty-lam',
              body: {
                tag: 'lam',
                params: [a, tyNum],
                body: {
                  tag: 'raw-array-of',
                  elemTy: a,
                  init: { tag: 'bvar', idx: 0, loc },
                  count: { tag: 'bvar', idx: 1, loc },
                  loc,
                },
                loc,
              },
              loc,
            },
            ty: tyForall(tyArrow([a, tyNum], tyRawArray(a))),
          };
        case 'raw-array-get':
          return {
            expr: {
              tag: 'ty-lam',
              body: {
                tag: 'lam',
                params: [tyRawArray(a), tyNum],
                body: {
                  tag: 'raw-array-get',
                  arr: { tag: 'bvar', idx: 0, loc },
                  idx: { tag: 'bvar', idx: 1, loc },
                  loc,
                },
                loc,
              },
              loc,
            },
            ty: tyForall(tyArrow([tyRawArray(a), tyNum], a)),
          };
        case 'raw-array-set':
          return {
            expr: {
              tag: 'ty-lam',
              body: {
                tag: 'lam',
                params: [tyRawArray(a), tyNum, a],
                body: {
                  tag: 'raw-array-set',
                  arr: { tag: 'bvar', idx: 0, loc },
                  idx: { tag: 'bvar', idx: 1, loc },
                  val: { tag: 'bvar', idx: 2, loc },
                  loc,
                },
                loc,
              },
              loc,
            },
            ty: tyForall(tyArrow([tyRawArray(a), tyNum, a], tyRawArray(a))),
          };
        case 'raw-array-length':
          return {
            expr: {
              tag: 'ty-lam',
              body: {
                tag: 'lam',
                params: [tyRawArray(a)],
                body: { tag: 'raw-array-len', arr: { tag: 'bvar', idx: 0, loc }, loc },
                loc,
              },
              loc,
            },
            ty: tyForall(tyArrow([tyRawArray(a)], tyNum)),
          };
      }
      break;
    }
    case 'try-catch': {
      const a = tyVar(0);
      return {
        expr: {
          tag: 'ty-lam',
          body: {
            tag: 'lam',
            params: [tyArrow([], a), tyArrow([tyStr, tyTop], a)],
            body: {
              tag: 'try-catch',
              body: { tag: 'app', fn: { tag: 'bvar', idx: 0, loc }, args: [], loc },
              handler: { tag: 'bvar', idx: 1, loc },
              loc,
            },
            loc,
          },
          loc,
        },
        ty: tyForall(tyArrow([tyArrow([], a), tyArrow([tyStr, tyTop], a)], a)),
      };
    }
    case 'table-empty-from-row': {
      const rSchema = { entries: [], tail: { tag: 'rvar' as const, idx: 0 }, ordered: false };
      return {
        expr: {
          tag: 'row-lam',
          avoid: [],
          body: {
            tag: 'lam',
            params: [tyRow(rSchema)],
            body: { tag: 'table-empty-from-row', row: { tag: 'bvar', idx: 0, loc }, loc },
            loc,
          },
          loc,
        },
        ty: { tag: 'forall-row', avoid: [], body: tyArrow([tyRow(rSchema)], tyTable(rSchema)) },
      };
    }
  }
  throw new Error('Unhandled builtin entry');
}

export const BUILTIN_TYPE_NAMES: ReadonlyMap<string, Ty> = new Map<string, Ty>([
  ['Number', tyNum],
  ['Exactnum', tyNum],
  ['Roughnum', tyNum],
  ['NumInteger', tyNum],
  ['NumRational', tyNum],
  ['NumPositive', tyNum],
  ['NumNegative', tyNum],
  ['NumNonPositive', tyNum],
  ['NumNonNegative', tyNum],
  ['NumNatural', tyNum],
  ['String', tyStr],
  ['Boolean', tyBool],
  ['Nothing', tyNothing],
  ['Any', tyTop],
  ['Bot', tyBot],
  ['Table', tyTable({ entries: [], tail: { tag: 'slush', ty: tyTop }, ordered: false })],
  ['Row', tyRow({ entries: [], tail: { tag: 'slush', ty: tyTop }, ordered: false })],
]);
