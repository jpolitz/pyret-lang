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
  'val-lt': { params: [tyTop, tyTop], ret: tyBool },
  'val-gt': { params: [tyTop, tyTop], ret: tyBool },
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
  'display-val': { params: [tyTop], ret: tyNothing },
  'spy-val': { params: [tyStr, tyTop], ret: tyNothing },
  'top-output': { params: [tyTop], ret: tyNothing },
  'log-check': { params: [tyTop], ret: tyNothing },
  'time-now': { params: [], ret: tyNum },
  'unmodeled-host': { params: [], ret: tyBot },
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
  | { readonly kind: 'prim'; readonly prim: PrimName; readonly sig: PrimSig }
  | { readonly kind: 'within'; readonly prim3: PrimName; readonly elemTy: Ty }
  | { readonly kind: 'poly-cmp'; readonly prim: 'val-lt' | 'val-gt' }
  | { readonly kind: 'poly-store'; readonly op: PolyStoreOp }
  | { readonly kind: 'try-catch' }
  | { readonly kind: 'table-empty-from-row' }
  | { readonly kind: 'raw-array-ctor' }
  | { readonly kind: 'raise' }
  | { readonly kind: 'print' }
  | { readonly kind: 'display' };

function p(prim: PrimName): BuiltinEntry {
  return { kind: 'prim', prim, sig: PRIM_TYPES[prim] };
}

const EMPTY_CONTEXT_BUILTINS: ReadonlyMap<string, BuiltinEntry> = new Map<string, BuiltinEntry>([
  ['nothing', { kind: 'nothing' }],
]);

const GLOBAL_BUILTINS: ReadonlyMap<string, BuiltinEntry> = new Map<string, BuiltinEntry>([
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
  ['less', { kind: 'poly-cmp', prim: 'val-lt' }],
  ['greater', { kind: 'poly-cmp', prim: 'val-gt' }],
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
  ['raw-array', { kind: 'raw-array-ctor' }],
  ['raw-array-of', { kind: 'poly-store', op: 'raw-array-of' }],
  ['raw-array-get', { kind: 'poly-store', op: 'raw-array-get' }],
  ['raw-array-set', { kind: 'poly-store', op: 'raw-array-set' }],
  ['raw-array-length', { kind: 'poly-store', op: 'raw-array-length' }],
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
  ['string-to-code-point', p('str-to-code-point')],
  ['string-from-code-point', p('str-from-code-point')],
]);

export const BUILTIN_PRIMS: ReadonlyMap<string, BuiltinEntry> = new Map<string, BuiltinEntry>([
  ['prim-try-catch', { kind: 'try-catch' }],
  ['prim-table-empty-from-row', { kind: 'table-empty-from-row' }],
  ['has-field', p('has-field')],
  ['str-parse-num', p('str-parse-num')],
]);

export function lookupBuiltinPrim(name: string): BuiltinEntry | undefined {
  return BUILTIN_PRIMS.get(name);
}

export function lookupBuiltin(name: string, contextName?: string): BuiltinEntry | undefined {
  if (contextName === 'empty-context') {
    return EMPTY_CONTEXT_BUILTINS.get(name);
  }
  return GLOBAL_BUILTINS.get(name);
}

export function getBuiltinValueNames(contextName?: string): string[] {
  if (contextName === 'empty-context') {
    return Array.from(EMPTY_CONTEXT_BUILTINS.keys());
  }
  return Array.from(GLOBAL_BUILTINS.keys());
}

export function elaborateBuiltinValue(entry: BuiltinEntry, loc: Loc): { expr: Expr; ty: Ty } {
  switch (entry.kind) {
    case 'nothing':
      return { expr: { tag: 'lit', lit: { tag: 'nothing' }, loc }, ty: tyNothing };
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
    case 'print': {
      const a = tyVar(0);
      return {
        expr: {
          tag: 'ty-lam',
          body: {
            tag: 'lam',
            params: [a],
            body: {
              tag: 'seq',
              first: {
                tag: 'prim',
                prim: 'print-val',
                args: [{ tag: 'sub', expr: { tag: 'bvar', idx: 0, loc }, ty: tyTop, loc }],
                loc,
              },
              second: { tag: 'bvar', idx: 0, loc },
              loc,
            },
            loc,
          },
          loc,
        },
        ty: tyForall(tyArrow([a], a)),
      };
    }
    case 'display': {
      const a = tyVar(0);
      return {
        expr: {
          tag: 'ty-lam',
          body: {
            tag: 'lam',
            params: [a],
            body: {
              tag: 'seq',
              first: {
                tag: 'prim',
                prim: 'display-val',
                args: [{ tag: 'sub', expr: { tag: 'bvar', idx: 0, loc }, ty: tyTop, loc }],
                loc,
              },
              second: { tag: 'bvar', idx: 0, loc },
              loc,
            },
            loc,
          },
          loc,
        },
        ty: tyForall(tyArrow([a], a)),
      };
    }
    case 'poly-cmp': {
      const a = tyVar(0);
      return {
        expr: {
          tag: 'ty-lam',
          body: {
            tag: 'lam',
            params: [a, a],
            body: {
              tag: 'prim',
              prim: entry.prim,
              args: [
                { tag: 'sub', expr: { tag: 'bvar', idx: 0, loc }, ty: tyTop, loc },
                { tag: 'sub', expr: { tag: 'bvar', idx: 1, loc }, ty: tyTop, loc },
              ],
              loc,
            },
            loc,
          },
          loc,
        },
        ty: tyForall(tyArrow([a, a], tyBool)),
      };
    }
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
    case 'raw-array-ctor': {
      const a = tyVar(0);
      const fields: { name: string; expr: Expr }[] = [
        {
          name: 'make',
          expr: {
            tag: 'ty-lam',
            body: {
              tag: 'lam',
              params: [tyRawArray(a)],
              body: { tag: 'bvar', idx: 0, loc },
              loc,
            },
            loc,
          },
        },
      ];
      const fieldTys: { name: string; ty: Ty }[] = [
        { name: 'make', ty: tyForall(tyArrow([tyRawArray(a)], tyRawArray(a))) },
      ];
      for (let k = 0; k <= 5; k++) {
        const params: Ty[] = Array.from({ length: k }, () => a);
        const elems: Expr[] = Array.from({ length: k }, (_, i) => ({ tag: 'bvar', idx: i, loc }));
        fields.push({
          name: `make${k}`,
          expr: {
            tag: 'ty-lam',
            body: {
              tag: 'lam',
              params,
              body: { tag: 'raw-array-lit', elemTy: a, elems, loc },
              loc,
            },
            loc,
          },
        });
        fieldTys.push({ name: `make${k}`, ty: tyForall(tyArrow(params, tyRawArray(a))) });
      }
      return {
        expr: { tag: 'record', fields, loc },
        ty: tyRecord(fieldTys),
      };
    }
    case 'try-catch':
    case 'table-empty-from-row':
      throw new Error(`Internal builtin '${entry.kind}' cannot be elaborated as a first-class value`);
  }
  throw new Error('Unhandled builtin entry');
}

export const BUILTIN_TYPE_NAMES: ReadonlyMap<string, Ty> = new Map<string, Ty>([
  ['Number', tyNum],
  ['String', tyStr],
  ['Boolean', tyBool],
  ['Nothing', tyNothing],
  ['Any', tyTop],
  ['Bot', tyBot],
  ['Table', tyTable({ entries: [], tail: { tag: 'slush', ty: tyTop }, ordered: false })],
  ['Row', tyRow({ entries: [], tail: { tag: 'slush', ty: tyTop }, ordered: false })],
]);

export const BUILTIN_TYPE_CTOR_NAMES: ReadonlySet<string> = new Set<string>([
  ...BUILTIN_TYPE_NAMES.keys(),
  'OrderedTable',
  'Ref',
  'RawArray',
  'Union',
]);

export function lookupBuiltinType(name: string): Ty | undefined {
  return BUILTIN_TYPE_NAMES.get(name);
}
