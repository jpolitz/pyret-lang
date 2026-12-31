import { Loc } from '../srcloc';

export type { Loc };

export const MODULE_STORE_FORMAT = 'sp-modstore-v18';

export type Variance = 'cov' | 'contra' | 'inv' | 'bivar';

export type ColKey =
  | { readonly tag: 'lit'; readonly name: string }
  | { readonly tag: 'kvar'; readonly idx: number };

export const colKeyLit = (name: string): ColKey => ({ tag: 'lit', name });
export const colKeyVar = (idx: number): ColKey => ({ tag: 'kvar', idx });

export interface SchemaEntry {
  readonly key: ColKey;
  readonly ty: Ty;
}

export type RowTail =
  | { readonly tag: 'closed' }
  | { readonly tag: 'slush'; readonly ty: Ty }
  | { readonly tag: 'rvar'; readonly idx: number };

export interface Schema {
  readonly entries: readonly SchemaEntry[];
  readonly tail: RowTail;
  readonly ordered: boolean;
}

export interface RecordFieldTy {
  readonly name: string;
  readonly ty: Ty;
}

export interface DataTypeArg {
  readonly variance: Variance;
  readonly ty: Ty;
}

export type PolyBinder =
  | { readonly tag: 'ty' }
  | { readonly tag: 'key'; readonly avoid: readonly ColKey[] }
  | { readonly tag: 'row'; readonly avoid: readonly ColKey[] };

export type PolyArg =
  | { readonly tag: 'ty'; readonly ty: Ty }
  | { readonly tag: 'key'; readonly key: ColKey }
  | { readonly tag: 'row'; readonly schema: Schema };

export type ValIndex =
  | { readonly kind: 'global'; readonly defIdx: number; readonly derefTopRef: boolean }
  | { readonly kind: 'local'; readonly idx: number }
  | { readonly kind: 'param'; readonly arrowDepth: number; readonly paramIdx: number }
  | { readonly kind: 'unres' };

export type Ty =
  | { readonly tag: 'num' }
  | { readonly tag: 'str' }
  | { readonly tag: 'sing-str'; readonly key: ColKey }
  | { readonly tag: 'bool' }
  | { readonly tag: 'nothing' }
  | { readonly tag: 'top' }
  | { readonly tag: 'bot' }
  | { readonly tag: 'tvar'; readonly idx: number }
  | { readonly tag: 'arrow'; readonly params: readonly Ty[]; readonly ret: Ty }
  | { readonly tag: 'meth'; readonly selfTy: Ty; readonly fnTy: Ty }
  | { readonly tag: 'forall'; readonly body: Ty }
  | { readonly tag: 'forall-key'; readonly avoid: readonly ColKey[]; readonly body: Ty }
  | { readonly tag: 'forall-row'; readonly avoid: readonly ColKey[]; readonly body: Ty }
  | { readonly tag: 'mu'; readonly body: Ty }
  | { readonly tag: 'tuple'; readonly elems: readonly Ty[] }
  | { readonly tag: 'record'; readonly fields: readonly RecordFieldTy[] }
  | { readonly tag: 'open-rec'; readonly schema: Schema }
  | { readonly tag: 'table'; readonly schema: Schema }
  | { readonly tag: 'row'; readonly schema: Schema }
  | { readonly tag: 'ref'; readonly ty: Ty }
  | { readonly tag: 'raw-array'; readonly ty: Ty }
  | { readonly tag: 'data'; readonly adtId: number; readonly args: readonly DataTypeArg[] }
  | {
      readonly tag: 'refine';
      readonly refineId: number;
      readonly args: readonly DataTypeArg[];
      readonly valArgs: readonly ValIndex[];
      readonly unfolded: Ty;
    }
  | { readonly tag: 'union'; readonly left: Ty; readonly right: Ty };

export const tyNum: Ty = { tag: 'num' };
export const tyStr: Ty = { tag: 'str' };
export const tySingStr = (key: ColKey): Ty => ({ tag: 'sing-str', key });
export const tyBool: Ty = { tag: 'bool' };
export const tyNothing: Ty = { tag: 'nothing' };
export const tyTop: Ty = { tag: 'top' };
export const tyBot: Ty = { tag: 'bot' };
export const tyVar = (idx: number): Ty => ({ tag: 'tvar', idx });
export const tyArrow = (params: readonly Ty[], ret: Ty): Ty => ({ tag: 'arrow', params, ret });
export const tyMeth = (selfTy: Ty, fnTy: Ty): Ty => ({ tag: 'meth', selfTy, fnTy });
export const tyForall = (body: Ty): Ty => ({ tag: 'forall', body });
export const tyForallKey = (avoid: readonly ColKey[], body: Ty): Ty => ({ tag: 'forall-key', avoid, body });
export const tyForallRow = (avoid: readonly ColKey[], body: Ty): Ty => ({ tag: 'forall-row', avoid, body });
export const tyMu = (body: Ty): Ty => ({ tag: 'mu', body });
export const tyTuple = (elems: readonly Ty[]): Ty => ({ tag: 'tuple', elems });
export const tyRecord = (fields: readonly RecordFieldTy[]): Ty => ({ tag: 'record', fields });
export const tyOpenRec = (schema: Schema): Ty => ({ tag: 'open-rec', schema });
export const tyTable = (schema: Schema): Ty => ({ tag: 'table', schema });
export const tyRow = (schema: Schema): Ty => ({ tag: 'row', schema });
export const tyRef = (ty: Ty): Ty => ({ tag: 'ref', ty });
export const tyRawArray = (ty: Ty): Ty => ({ tag: 'raw-array', ty });
export const tyData = (adtId: number, args: readonly DataTypeArg[]): Ty => ({ tag: 'data', adtId, args });
export const tyRefine = (
  refineId: number,
  args: readonly DataTypeArg[],
  valArgs: readonly ValIndex[],
  unfolded: Ty
): Ty => ({ tag: 'refine', refineId, args, valArgs, unfolded });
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
  | 'str-is-number' | 'str-parse-num' | 'str-to-code-point' | 'str-from-code-point'
  | 'bool-not'
  | 'equal-always' | 'not-equal-always' | 'equal-now' | 'identical' | 'roughly-equal' | 'roughly-equal-now'
  | 'val-lt' | 'val-gt'
  | 'within3' | 'within-abs3' | 'within-rel3' | 'within-now3' | 'within-abs-now3' | 'within-rel-now3'
  | 'to-string' | 'to-repr'
  | 'is-boolean' | 'is-number' | 'is-string' | 'is-nothing' | 'is-function' | 'is-tuple' | 'is-object' | 'is-table' | 'is-row' | 'is-raw-array' | 'is-ref'
  | 'has-field'
  | 'print-val' | 'display-val' | 'spy-val' | 'top-output' | 'log-check'
  | 'time-now'
  | 'raise-field-not-found'
  | 'raise-equality-failure'
  | 'unmodeled-host';

export interface FixSig {
  readonly name?: string;
  readonly tyArity?: number;
  readonly binders?: readonly PolyBinder[];
  readonly params: readonly Ty[];
  readonly ret: Ty;
}

export interface RecordFieldExpr {
  readonly name: string;
  readonly expr: Expr;
}

export interface FieldPolyInst {
  readonly name: string;
  readonly polyArgs: readonly PolyArg[];
  readonly params: readonly Ty[];
}

export interface CasesBranchExpr {
  readonly varIdx: number;
  readonly body: Expr;
}

export type GroundTag =
  | { readonly kind: 'num' }
  | { readonly kind: 'str' }
  | { readonly kind: 'bool' }
  | { readonly kind: 'nothing' }
  | { readonly kind: 'adt0'; readonly adtId: number };

export interface VariantDecl {
  readonly name: string;
  readonly isSingleton: boolean;
  readonly fields: readonly RecordFieldTy[];
}

export interface AdtEqualsHook {
  readonly defIdx: number;
  readonly eqResAdtId: number;
  readonly eqModeAdtId: number;
}

export interface AdtDecl {
  readonly name: string;
  readonly variances: readonly Variance[];
  readonly variants: readonly VariantDecl[];
  readonly equalsHook?: AdtEqualsHook;
}

export interface RefineDecl {
  readonly name: string;
  readonly isInlinePred?: boolean;
  readonly variances: readonly Variance[];
  readonly valParamTys: readonly Ty[];
  readonly baseTy: Ty;
  readonly predDefIdx?: number;
}

export type Expr =
  | { readonly tag: 'bvar'; readonly idx: number; readonly loc?: Loc }
  | { readonly tag: 'gvar'; readonly idx: number; readonly loc?: Loc }
  | { readonly tag: 'lit'; readonly lit: Lit; readonly loc?: Loc }
  | { readonly tag: 'lam'; readonly params: readonly Ty[]; readonly body: Expr; readonly loc?: Loc }
  | {
      readonly tag: 'rec-lam';
      readonly sigs: readonly FixSig[];
      readonly bodies: readonly Expr[];
      readonly idx: number;
      readonly tyArgs?: readonly Ty[];
      readonly polyArgs?: readonly PolyArg[];
      readonly loc?: Loc;
    }
  | { readonly tag: 'letrec'; readonly sigs: readonly FixSig[]; readonly bodies: readonly Expr[]; readonly body: Expr; readonly loc?: Loc }
  | { readonly tag: 'meth-val'; readonly selfTy: Ty; readonly fnBody: Expr; readonly loc?: Loc }
  | { readonly tag: 'inst-fields'; readonly expr: Expr; readonly insts: readonly FieldPolyInst[]; readonly loc?: Loc }
  | { readonly tag: 'ty-lam'; readonly body: Expr; readonly loc?: Loc }
  | { readonly tag: 'ty-app'; readonly expr: Expr; readonly ty: Ty; readonly loc?: Loc }
  | { readonly tag: 'key-lam'; readonly avoid: readonly ColKey[]; readonly body: Expr; readonly loc?: Loc }
  | { readonly tag: 'key-app'; readonly expr: Expr; readonly key: ColKey; readonly loc?: Loc }
  | { readonly tag: 'row-lam'; readonly avoid: readonly ColKey[]; readonly body: Expr; readonly loc?: Loc }
  | { readonly tag: 'row-app'; readonly expr: Expr; readonly schema: Schema; readonly loc?: Loc }
  | { readonly tag: 'fold'; readonly ty: Ty; readonly expr: Expr; readonly loc?: Loc }
  | { readonly tag: 'unfold'; readonly expr: Expr; readonly loc?: Loc }
  | { readonly tag: 'tuple'; readonly allocId?: number; readonly elems: readonly Expr[]; readonly loc?: Loc }
  | { readonly tag: 'tuple-get'; readonly tup: Expr; readonly idx: number; readonly loc?: Loc }
  | { readonly tag: 'record'; readonly allocId?: number; readonly fields: readonly RecordFieldExpr[]; readonly loc?: Loc }
  | { readonly tag: 'rec-extend'; readonly base: Expr; readonly updates: readonly RecordFieldExpr[]; readonly loc?: Loc }
  | { readonly tag: 'get-field'; readonly expr: Expr; readonly field: string; readonly loc?: Loc }
  | { readonly tag: 'get-field-direct'; readonly expr: Expr; readonly field: string; readonly loc?: Loc }
  | { readonly tag: 'row-lit'; readonly allocId?: number; readonly fields: readonly RecordFieldExpr[]; readonly loc?: Loc }
  | { readonly tag: 'row-lit1'; readonly col: Expr; readonly val: Expr; readonly loc?: Loc }
  | { readonly tag: 'row-get'; readonly row: Expr; readonly col: Expr; readonly loc?: Loc }
  | { readonly tag: 'row-has'; readonly row: Expr; readonly col: Expr; readonly loc?: Loc }
  | { readonly tag: 'row-col-count'; readonly row: Expr; readonly loc?: Loc }
  | { readonly tag: 'row-col-name-n'; readonly row: Expr; readonly idx: Expr; readonly loc?: Loc }
  | {
      readonly tag: 'table-lit';
      readonly allocId?: number;
      readonly cols: readonly string[];
      readonly colTys: readonly Ty[];
      readonly rows: readonly (readonly Expr[])[];
      readonly loc?: Loc;
    }
  | { readonly tag: 'table-empty1'; readonly col: Expr; readonly valTy: Ty; readonly loc?: Loc }
  | { readonly tag: 'table-empty-from-row'; readonly row: Expr; readonly loc?: Loc }
  | { readonly tag: 'table-len'; readonly tbl: Expr; readonly loc?: Loc }
  | { readonly tag: 'table-col-count'; readonly tbl: Expr; readonly loc?: Loc }
  | { readonly tag: 'table-col-name-n'; readonly tbl: Expr; readonly idx: Expr; readonly loc?: Loc }
  | { readonly tag: 'table-row-n'; readonly tbl: Expr; readonly idx: Expr; readonly loc?: Loc }
  | { readonly tag: 'table-cell'; readonly tbl: Expr; readonly rowIdx: Expr; readonly col: Expr; readonly loc?: Loc }
  | { readonly tag: 'table-cell-index'; readonly tbl: Expr; readonly rowIdx: Expr; readonly colIdx: Expr; readonly loc?: Loc }
  | { readonly tag: 'table-row'; readonly tbl: Expr; readonly args: readonly Expr[]; readonly loc?: Loc }
  | { readonly tag: 'table-empty'; readonly tbl: Expr; readonly loc?: Loc }
  | { readonly tag: 'table-add-row'; readonly tbl: Expr; readonly row: Expr; readonly loc?: Loc }
  | { readonly tag: 'table-stack'; readonly t1: Expr; readonly t2: Expr; readonly loc?: Loc }
  | { readonly tag: 'table-hconcat'; readonly t1: Expr; readonly t2: Expr; readonly loc?: Loc }
  | { readonly tag: 'table-replace-col'; readonly tbl: Expr; readonly col: Expr; readonly valsTbl: Expr; readonly loc?: Loc }
  | { readonly tag: 'table-drop'; readonly tbl: Expr; readonly col: Expr; readonly loc?: Loc }
  | { readonly tag: 'table-rename'; readonly tbl: Expr; readonly oldCol: Expr; readonly newCol: Expr; readonly loc?: Loc }
  | { readonly tag: 'table-select'; readonly tbl: Expr; readonly cols: readonly Expr[]; readonly loc?: Loc }
  | { readonly tag: 'ref-val'; readonly locIdx: number; readonly loc?: Loc }
  | { readonly tag: 'alloc-ref'; readonly ty: Ty; readonly init: Expr; readonly loc?: Loc }
  | { readonly tag: 'alloc-uninit'; readonly ty: Ty; readonly name?: string; readonly loc?: Loc }
  | { readonly tag: 'deref'; readonly refExpr: Expr; readonly loc?: Loc }
  | { readonly tag: 'set-ref'; readonly refExpr: Expr; readonly val: Expr; readonly loc?: Loc }
  | { readonly tag: 'arr-val'; readonly locIdx: number; readonly loc?: Loc }
  | { readonly tag: 'raw-array-lit'; readonly elemTy: Ty; readonly elems: readonly Expr[]; readonly loc?: Loc }
  | { readonly tag: 'raw-array-of'; readonly elemTy: Ty; readonly init: Expr; readonly count: Expr; readonly loc?: Loc }
  | { readonly tag: 'raw-array-get'; readonly arr: Expr; readonly idx: Expr; readonly loc?: Loc }
  | { readonly tag: 'raw-array-set'; readonly arr: Expr; readonly idx: Expr; readonly val: Expr; readonly loc?: Loc }
  | { readonly tag: 'raw-array-len'; readonly arr: Expr; readonly loc?: Loc }
  | {
      readonly tag: 'adt-ctor';
      readonly adtId: number;
      readonly varIdx: number;
      readonly tyArgs: readonly Ty[];
      readonly allocId?: number;
      readonly args: readonly Expr[];
      readonly loc?: Loc;
    }
  | {
      readonly tag: 'cases';
      readonly adtId: number;
      readonly tyArgs: readonly Ty[];
      readonly retTy: Ty;
      readonly scrut: Expr;
      readonly branches: readonly CasesBranchExpr[];
      readonly elseBranch?: Expr;
      readonly loc?: Loc;
    }
  | { readonly tag: 'is-adt'; readonly adtId: number; readonly expr: Expr; readonly loc?: Loc }
  | { readonly tag: 'is-variant'; readonly adtId: number; readonly varIdx: number; readonly expr: Expr; readonly loc?: Loc }
  | { readonly tag: 'as-tag'; readonly groundTag: GroundTag; readonly scrut: Expr; readonly elseBranch: Expr; readonly loc?: Loc }
  | { readonly tag: 'app'; readonly fn: Expr; readonly args: readonly Expr[]; readonly loc?: Loc }
  | { readonly tag: 'prim'; readonly prim: PrimName; readonly args: readonly Expr[]; readonly loc?: Loc }
  | {
      readonly tag: 'eq-step';
      readonly eqStepAdtId: number;
      readonly eqResAdtId: number;
      readonly eqModeAdtId: number;
      readonly args: readonly Expr[];
      readonly loc?: Loc;
    }
  | { readonly tag: 'let'; readonly ty: Ty; readonly val: Expr; readonly body: Expr; readonly loc?: Loc }
  | { readonly tag: 'if'; readonly cond: Expr; readonly thenBranch: Expr; readonly elseBranch: Expr; readonly loc?: Loc }
  | { readonly tag: 'seq'; readonly first: Expr; readonly second: Expr; readonly loc?: Loc }
  | { readonly tag: 'sub'; readonly expr: Expr; readonly ty: Ty; readonly loc?: Loc }
  | { readonly tag: 'try-catch'; readonly body: Expr; readonly handler: Expr; readonly loc?: Loc }
  | { readonly tag: 'raise'; readonly expr: Expr; readonly loc?: Loc }
  | { readonly tag: 'unverified-cast'; readonly ty: Ty; readonly label: string; readonly val: Expr; readonly cond: Expr; readonly loc?: Loc }
  | { readonly tag: 'verified-cast'; readonly ty: Ty; readonly label: string; readonly val: Expr; readonly cond: Expr; readonly loc?: Loc };

export interface DefEntry {
  readonly name?: string;
  readonly ty: Ty;
  readonly body: Expr;
}

export type TopDecl =
  | { readonly tag: 'fun-group'; readonly defs: readonly DefEntry[] }
  | { readonly tag: 'val-decl'; readonly name?: string; readonly ty: Ty; readonly init: Expr };

export interface JsFfiDepBinding {
  readonly key: string;
  readonly values: readonly { readonly name: string; readonly defIdx: number; readonly derefRef?: boolean }[];
}

export interface JsFfiExportSlot {
  readonly name: string;
  readonly defIdx: number;
}

export interface JsFfiModuleBinding {
  readonly uri: string;
  readonly source: string;
  readonly deps: readonly JsFfiDepBinding[];
  readonly exports: readonly JsFfiExportSlot[];
}

export type JsAdtHookName = string;

export interface JsAdtHookEntry {
  readonly adtOffset: number;
  readonly hook: JsAdtHookName;
  readonly defOffset: number;
}

export interface CoreModuleUnit {
  readonly name: string;
  readonly baseAdts: number;
  readonly baseRefines?: number;
  readonly baseDefs: number;
  readonly adts: readonly AdtDecl[];
  readonly refines?: readonly RefineDecl[];
  readonly decls: readonly TopDecl[];
  readonly main?: Expr;
  readonly mainTy?: Ty;
  readonly jsFfi?: JsFfiModuleBinding;
  readonly jsAdtHooks?: readonly JsAdtHookEntry[];
}

export interface CoreModuleDAG {
  readonly modules: readonly CoreModuleUnit[];
  readonly leaf: CoreModuleUnit;
}

export interface CoreProgram {
  readonly adts: readonly AdtDecl[];
  readonly refines?: readonly RefineDecl[];
  readonly defs: readonly DefEntry[];
  readonly main: Expr;
  readonly mainTy: Ty;
}

export const DYN_ERR_TAGS = [
  'div-by-zero',
  'roughnum-overflow',
  'non-integer',
  'negative-tolerance',
  'invalid-code-point',
  'string-not-found',
  'domain-error',
  'equality-failure',
  'index-out-of-bounds',
  'field-not-found',
  'column-not-found',
  'uninitialized',
  'host-io',
  'unmodeled-host',
  'user-raise',
  'predicate-failure',
] as const;

export type DynErrTag = (typeof DYN_ERR_TAGS)[number];

const DYN_ERR_TAG_SET: ReadonlySet<string> = new Set<string>(DYN_ERR_TAGS);

export function isDynErrTag(x: unknown): x is DynErrTag {
  return typeof x === 'string' && DYN_ERR_TAG_SET.has(x);
}

export type CanonicalOutcome =
  | { readonly status: 'val'; readonly value: CanonicalValue }
  | { readonly status: 'dyn-err'; readonly err: DynErrTag };

export type CanonicalValue =
  | { readonly kind: 'num'; readonly val: NumVal }
  | { readonly kind: 'str'; readonly val: string }
  | { readonly kind: 'bool'; readonly val: boolean }
  | { readonly kind: 'nothing' }
  | { readonly kind: 'fun' }
  | { readonly kind: 'meth' }
  | { readonly kind: 'ref' }
  | { readonly kind: 'cycle' }
  | { readonly kind: 'raw-array'; readonly elems: readonly CanonicalValue[] }
  | { readonly kind: 'tuple'; readonly elems: readonly CanonicalValue[] }
  | { readonly kind: 'record'; readonly fields: readonly { readonly name: string; readonly val: CanonicalValue }[] }
  | { readonly kind: 'row'; readonly fields: readonly { readonly name: string; readonly val: CanonicalValue }[] }
  | { readonly kind: 'table'; readonly cols: readonly string[]; readonly rows: readonly (readonly CanonicalValue[])[] }
  | { readonly kind: 'adt'; readonly adtId: number; readonly varIdx: number; readonly fields: readonly CanonicalValue[] };
