import { Loc } from '../srcloc';

export type Ty =
  | { readonly tag: 'num' }
  | { readonly tag: 'str' }
  | { readonly tag: 'bool' }
  | { readonly tag: 'nothing' }
  | { readonly tag: 'top' }
  | { readonly tag: 'bot' }
  | { readonly tag: 'arrow'; readonly params: readonly Ty[]; readonly ret: Ty }
  | { readonly tag: 'union'; readonly left: Ty; readonly right: Ty };

export const tyNum: Ty = { tag: 'num' };
export const tyStr: Ty = { tag: 'str' };
export const tyBool: Ty = { tag: 'bool' };
export const tyNothing: Ty = { tag: 'nothing' };
export const tyTop: Ty = { tag: 'top' };
export const tyBot: Ty = { tag: 'bot' };
export const tyArrow = (params: readonly Ty[], ret: Ty): Ty => ({ tag: 'arrow', params, ret });
export const tyUnion = (left: Ty, right: Ty): Ty => ({ tag: 'union', left, right });

export type NumVal =
  | { readonly tag: 'exact'; readonly num: bigint; readonly den: bigint }
  | { readonly tag: 'rough'; readonly bits: bigint };

export type Lit =
  | { readonly tag: 'num'; readonly val: NumVal }
  | { readonly tag: 'str'; readonly val: string }
  | { readonly tag: 'bool'; readonly val: boolean }
  | { readonly tag: 'nothing' };

export type PrimName =
  | 'num-add' | 'num-sub' | 'num-mul' | 'num-div'
  | 'num-lt' | 'num-le' | 'num-gt' | 'num-ge'
  | 'num-equal' | 'num-max' | 'num-min'
  | 'num-abs' | 'num-sqr' | 'num-sqrt'
  | 'num-sin' | 'num-cos' | 'num-tan' | 'num-asin' | 'num-acos' | 'num-atan' | 'num-atan2'
  | 'num-exp' | 'num-log' | 'num-expt'
  | 'num-modulo' | 'num-remainder'
  | 'num-floor' | 'num-ceiling' | 'num-truncate' | 'num-round' | 'num-round-even'
  | 'num-floor-digits' | 'num-ceiling-digits' | 'num-truncate-digits' | 'num-round-digits' | 'num-round-even-digits'
  | 'num-floor-place' | 'num-ceiling-place' | 'num-truncate-place' | 'num-round-place' | 'num-round-even-place'
  | 'num-exact' | 'num-to-roughnum' | 'num-to-fixnum'
  | 'num-is-integer' | 'num-is-rational' | 'num-is-roughnum' | 'num-is-fixnum'
  | 'num-is-positive' | 'num-is-negative' | 'num-is-non-positive' | 'num-is-non-negative'
  | 'check-non-neg-tol'
  | 'num-within3' | 'num-within-abs3' | 'num-within-rel3'
  | 'num-to-string' | 'num-to-string-digits'
  | 'str-append' | 'str-equal' | 'str-lt' | 'str-le' | 'str-gt' | 'str-ge'
  | 'str-length' | 'str-repeat' | 'str-substring' | 'str-char-at' | 'str-replace'
  | 'str-contains' | 'str-starts-with' | 'str-ends-with'
  | 'str-index-of' | 'str-find'
  | 'str-to-upper' | 'str-to-lower'
  | 'str-is-number' | 'str-to-code-point' | 'str-from-code-point'
  | 'bool-not'
  | 'equal-always' | 'not-equal-always' | 'identical' | 'roughly-equal'
  | 'within3' | 'within-abs3' | 'within-rel3'
  | 'to-string' | 'to-repr'
  | 'is-boolean' | 'is-number' | 'is-string' | 'is-nothing' | 'is-function'
  | 'print-val';

export interface FixSig {
  readonly params: readonly Ty[];
  readonly ret: Ty;
}

export type Expr =
  | { readonly tag: 'bvar'; readonly idx: number; readonly loc?: Loc }
  | { readonly tag: 'gvar'; readonly idx: number; readonly loc?: Loc }
  | { readonly tag: 'lit'; readonly lit: Lit; readonly loc?: Loc }
  | { readonly tag: 'lam'; readonly params: readonly Ty[]; readonly body: Expr; readonly loc?: Loc }
  | { readonly tag: 'rec-lam'; readonly sigs: readonly FixSig[]; readonly bodies: readonly Expr[]; readonly idx: number; readonly loc?: Loc }
  | { readonly tag: 'letrec'; readonly sigs: readonly FixSig[]; readonly bodies: readonly Expr[]; readonly body: Expr; readonly loc?: Loc }
  | { readonly tag: 'app'; readonly fn: Expr; readonly args: readonly Expr[]; readonly loc?: Loc }
  | { readonly tag: 'prim'; readonly prim: PrimName; readonly args: readonly Expr[]; readonly loc?: Loc }
  | { readonly tag: 'let'; readonly ty: Ty; readonly val: Expr; readonly body: Expr; readonly loc?: Loc }
  | { readonly tag: 'if'; readonly cond: Expr; readonly thenBranch: Expr; readonly elseBranch: Expr; readonly loc?: Loc }
  | { readonly tag: 'seq'; readonly first: Expr; readonly second: Expr; readonly loc?: Loc }
  | { readonly tag: 'sub'; readonly expr: Expr; readonly ty: Ty; readonly loc?: Loc }
  | { readonly tag: 'raise'; readonly expr: Expr; readonly loc?: Loc };

export interface DefEntry {
  readonly name?: string;
  readonly ty: Ty;
  readonly body: Expr;
}

export interface CoreProgram {
  readonly defs: readonly DefEntry[];
  readonly main: Expr;
  readonly mainTy: Ty;
}

export type DynErrTag =
  | 'div-by-zero'
  | 'domain-error'
  | 'equality-failure'
  | 'index-out-of-bounds'
  | 'user-raise';

export type CanonicalOutcome =
  | { readonly status: 'val'; readonly value: CanonicalValue }
  | { readonly status: 'dyn-err'; readonly err: DynErrTag };

export type CanonicalValue =
  | { readonly kind: 'num'; readonly val: NumVal }
  | { readonly kind: 'str'; readonly val: string }
  | { readonly kind: 'bool'; readonly val: boolean }
  | { readonly kind: 'nothing' }
  | { readonly kind: 'fun' };
