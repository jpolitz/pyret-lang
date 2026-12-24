export type Awaitable<T> = T | Promise<T>;

declare const __pyretNumBrand: unique symbol;
export type PNumber =
  | (number & { readonly [__pyretNumBrand]: true })
  | { readonly [__pyretNumBrand]: true; readonly __boxedNum?: unknown };

export type PString = string;
export type PBoolean = boolean;
export type PNothing = { readonly $staticNothing: true };

export interface PTuple<Ts extends readonly unknown[] = readonly unknown[]> {
  readonly $tuple: true;
  readonly $id: number;
  readonly elems: { readonly [K in keyof Ts]: Ts[K] };
}

export interface PRecord<Fields extends Record<string, unknown> = Record<string, unknown>> {
  readonly $record: true;
  readonly $id: number;
  readonly keys: readonly string[];
  readonly dict: Readonly<Fields>;
}

export interface PRawArray<T = unknown> {
  readonly $rawArray: true;
  readonly $id: number;
  readonly arr: T[];
}

export interface PRef<T = unknown> {
  readonly $ref: true;
  readonly $id: number;
  hasVal: boolean;
  val: T;
}

export interface PRow<Cols extends Record<string, unknown> = Record<string, unknown>> {
  readonly $row: true;
  readonly $id: number;
  readonly cols: readonly string[];
  readonly vals: readonly unknown[];
  readonly __colsBrand?: Cols;
}

export interface PTable<Cols extends Record<string, unknown> = Record<string, unknown>> {
  readonly $table: true;
  readonly $id: number;
  readonly cols: readonly string[];
  readonly rows: readonly (readonly unknown[])[];
  readonly __colsBrand?: Cols;
}

export interface PAdt<Tag extends string = string, Payload = unknown> {
  readonly $adt: number;
  readonly $var: number;
  readonly $name: string;
  readonly $singleton?: boolean;
  readonly fields: readonly unknown[];
  readonly __adtTag?: Tag;
  readonly __adtPayload?: Payload;
}

export interface POpaque<Tag extends string = string, Inner = unknown> {
  readonly $opaque: Tag;
  readonly $id: number;
  readonly val: Inner;
}

export type PList<T = unknown> = PAdt<'List', T>;
export type POption<T = unknown> = PAdt<'Option', T>;
export type PEither<L = unknown, R = unknown> = PAdt<'Either', readonly [L, R]>;

export type FfiImportOrigin =
  | { readonly builtin: string }
  | { readonly file: string }
  | { readonly url: string }
  | { readonly 'js-file': string };

export type FfiTypeDescCore =
  | { readonly tag: 'num' }
  | { readonly tag: 'str' }
  | { readonly tag: 'bool' }
  | { readonly tag: 'nothing' }
  | { readonly tag: 'any' }
  | { readonly tag: 'tvar'; readonly name: string }
  | { readonly tag: 'list'; readonly elem: FfiTypeDesc<any> }
  | { readonly tag: 'option'; readonly elem: FfiTypeDesc<any> }
  | { readonly tag: 'either'; readonly left: FfiTypeDesc<any>; readonly right: FfiTypeDesc<any> }
  | { readonly tag: 'raw-array'; readonly elem: FfiTypeDesc<any> }
  | { readonly tag: 'ref'; readonly elem: FfiTypeDesc<any> }
  | { readonly tag: 'tuple'; readonly elems: readonly FfiTypeDesc<any>[] }
  | { readonly tag: 'record'; readonly fields: Readonly<Record<string, FfiTypeDesc<any>>> }
  | { readonly tag: 'table'; readonly columns?: Readonly<Record<string, FfiTypeDesc<any>>> }
  | { readonly tag: 'row'; readonly columns?: Readonly<Record<string, FfiTypeDesc<any>>> }
  | { readonly tag: 'fn'; readonly params: readonly FfiTypeDesc<any>[]; readonly ret: FfiTypeDesc<any> }
  | { readonly tag: 'forall'; readonly params: readonly string[]; readonly body: FfiTypeDesc<any> }
  | { readonly tag: 'opaque'; readonly name: string }
  | {
      readonly tag: 'imported';
      readonly from: FfiImportOrigin;
      readonly name: string;
      readonly args?: readonly FfiTypeDesc<any>[];
    }
  | { readonly tag: 'local'; readonly name: string; readonly args?: readonly FfiTypeDesc<any>[] }
  | { readonly tag: 'pyret'; readonly source: string };

export interface FfiTypeDesc<TS = unknown> {
  readonly __ffiDesc: true;
  readonly desc: FfiTypeDescCore;
  readonly __tsType?: (x: TS) => TS;
}

export interface FfiFnDesc<Fn extends (...args: any[]) => any> extends FfiTypeDesc<Fn> {
  readonly __isFnSpec: true;
}

export type InferFfiType<D> = D extends FfiTypeDesc<infer TS> ? TS : unknown;

export type InferFfiTuple<Ds extends readonly FfiTypeDesc<any>[]> = {
  [K in keyof Ds]: InferFfiType<Ds[K]>;
};

export type InferFfiRecord<Fs extends Readonly<Record<string, FfiTypeDesc<any>>>> = {
  [K in keyof Fs]: InferFfiType<Fs[K]>;
};

export type InferFfiExport<D> =
  D extends FfiFnDesc<infer Fn>
    ? Fn
    : D extends FfiTypeDesc<infer TS>
      ? 0 extends 1 & TS
        ? any
        : [TS] extends [(...args: infer A) => infer R]
          ? (...args: A) => Awaitable<Awaited<R>>
          : Awaitable<TS>
      : unknown;

function wrapDesc<TS>(desc: FfiTypeDescCore): FfiTypeDesc<TS> {
  return { __ffiDesc: true, desc };
}

function wrapFnDesc<Fn extends (...args: any[]) => any>(desc: FfiTypeDescCore): FfiFnDesc<Fn> {
  return { __ffiDesc: true, desc, __isFnSpec: true };
}

export const t = {
  num: wrapDesc<PNumber>({ tag: 'num' }),
  str: wrapDesc<PString>({ tag: 'str' }),
  bool: wrapDesc<PBoolean>({ tag: 'bool' }),
  nothing: wrapDesc<PNothing>({ tag: 'nothing' }),
  any: wrapDesc<unknown>({ tag: 'any' }),

  list<T>(elem: FfiTypeDesc<T>): FfiTypeDesc<PList<T>> {
    return wrapDesc<PList<T>>({ tag: 'list', elem });
  },

  option<T>(elem: FfiTypeDesc<T>): FfiTypeDesc<POption<T>> {
    return wrapDesc<POption<T>>({ tag: 'option', elem });
  },

  either<L, R>(left: FfiTypeDesc<L>, right: FfiTypeDesc<R>): FfiTypeDesc<PEither<L, R>> {
    return wrapDesc<PEither<L, R>>({ tag: 'either', left, right });
  },

  rawArray<T>(elem: FfiTypeDesc<T>): FfiTypeDesc<PRawArray<T>> {
    return wrapDesc<PRawArray<T>>({ tag: 'raw-array', elem });
  },

  ref<T>(elem: FfiTypeDesc<T>): FfiTypeDesc<PRef<T>> {
    return wrapDesc<PRef<T>>({ tag: 'ref', elem });
  },

  tuple<const Ds extends readonly FfiTypeDesc<any>[]>(
    elems: Ds
  ): FfiTypeDesc<PTuple<InferFfiTuple<Ds>>> {
    return wrapDesc<PTuple<InferFfiTuple<Ds>>>({ tag: 'tuple', elems });
  },

  record<const Fs extends Readonly<Record<string, FfiTypeDesc<any>>>>(
    fields: Fs
  ): FfiTypeDesc<PRecord<InferFfiRecord<Fs>>> {
    return wrapDesc<PRecord<InferFfiRecord<Fs>>>({ tag: 'record', fields });
  },

  table<const Cs extends Readonly<Record<string, FfiTypeDesc<any>>> = Record<string, FfiTypeDesc<unknown>>>(
    columns?: Cs
  ): FfiTypeDesc<PTable<InferFfiRecord<Cs>>> {
    return wrapDesc<PTable<InferFfiRecord<Cs>>>({ tag: 'table', columns });
  },

  row<const Cs extends Readonly<Record<string, FfiTypeDesc<any>>> = Record<string, FfiTypeDesc<unknown>>>(
    columns?: Cs
  ): FfiTypeDesc<PRow<InferFfiRecord<Cs>>> {
    return wrapDesc<PRow<InferFfiRecord<Cs>>>({ tag: 'row', columns });
  },

  fn<const Args extends readonly FfiTypeDesc<any>[], R>(
    params: Args,
    ret: FfiTypeDesc<R>
  ): FfiFnDesc<(...args: InferFfiTuple<Args>) => Awaitable<R>> {
    return wrapFnDesc<(...args: InferFfiTuple<Args>) => Awaitable<R>>({
      tag: 'fn',
      params,
      ret,
    });
  },

  forall<const Names extends readonly string[], Body extends FfiTypeDesc<any>>(
    params: Names,
    build: (tvars: { [K in keyof Names]: FfiTypeDesc<unknown> }) => Body
  ): Body {
    const tvars = params.map((nm) => wrapDesc<unknown>({ tag: 'tvar', name: nm })) as unknown as {
      [K in keyof Names]: FfiTypeDesc<unknown>;
    };
    const inner = build(tvars);
    const wrapped: FfiTypeDescCore = { tag: 'forall', params: [...params], body: inner };
    if ('__isFnSpec' in inner && (inner as any).__isFnSpec === true) {
      return wrapFnDesc<any>(wrapped) as unknown as Body;
    }
    return wrapDesc<any>(wrapped) as unknown as Body;
  },

  opaque<Tag extends string, Inner = unknown>(name: Tag): FfiTypeDesc<POpaque<Tag, Inner>> {
    return wrapDesc<POpaque<Tag, Inner>>({ tag: 'opaque', name });
  },

  imported<TS = PAdt>(
    from: FfiImportOrigin,
    name: string,
    args?: readonly FfiTypeDesc<any>[]
  ): FfiTypeDesc<TS> {
    return wrapDesc<TS>({ tag: 'imported', from, name, args });
  },

  local<TS = unknown>(name: string, args?: readonly FfiTypeDesc<any>[]): FfiTypeDesc<TS> {
    return wrapDesc<TS>({ tag: 'local', name, args });
  },

  pyret<TS = any>(source: string): FfiTypeDesc<TS> {
    return wrapDesc<TS>({ tag: 'pyret', source });
  },
};

export interface PauseRestarter<T> {
  resume(val: T): void;
  error(err: unknown): void;
  onCancel(fn: () => void): void;
}

export interface ImageRendererHooks {
  isImage(val: unknown): boolean;
  getDims(img: unknown): { readonly w: number; readonly h: number };
  renderOnCanvas(
    img: unknown,
    canvas: any
  ): { readonly width: number; readonly height: number; readonly ctx2d: any };
  renderToContainer(img: unknown, container?: any): any;
  rasterizeRgba(img: unknown): {
    readonly width: number;
    readonly height: number;
    readonly rgba: Uint8Array | Uint8ClampedArray;
  };
}

export interface HostImageBridge extends ImageRendererHooks {
  createCanvas(width: number, height: number): any;
  registerRenderer(hooks: ImageRendererHooks): void;
}

export interface HostFilesystemBridge {
  readFile(path: string): string;
  writeFile(path: string, content: string): void;
  appendFile(path: string, content: string): void;
  exists(path: string): boolean;
  isFile(path: string): boolean;
  isDir(path: string): boolean;
  createDir(path: string): void;
  listFiles(path: string): string[];
  statTimes(path: string): readonly [number, number, number, number];
  realPath(path: string): string;
  pathJoin(a: string, b: string): string;
  pathResolve(path: string): string;
  pathNormalize(path: string): string;
  pathDirname(path: string): string;
  pathBasename(path: string, ext: string): string;
  pathExtname(path: string): string;
  pathRelative(from: string, to: string): string;
  pathIsAbsolute(path: string): boolean;
  pathSep(): string;
}

export interface HostSystemBridge {
  ioInput(): Awaitable<string>;
  ioPrompt(msg: string): Awaitable<string>;
  getCliArgs(): string[];
  markNextExit(code: number, quiet: boolean): void;
}

export interface HostEnvironmentOptions {
  getOutputContainer(): any;
  isModalSuppressed(): boolean;
  readonly hasVirtualFs: boolean;
  readonly runtimeOptions: Readonly<Record<string, any>>;
  readVirtualFile(path: string): string | undefined;
  writeVirtualFile(path: string, content: string): void;
  fetchUrlText(url: string): Awaitable<string>;
  onBreak(cleanupFn: () => void): () => void;
  readonly fs: HostFilesystemBridge;
  readonly sys: HostSystemBridge;
}

export interface RuntimeFFI {
  readonly NOTHING: PNothing;
  isPromise(v: unknown): v is PromiseLike<unknown>;
  then<A, B>(val: Awaitable<A>, onFulfilled: (resolved: A) => Awaitable<B>): Awaitable<B>;
  isNumber(v: unknown): v is PNumber;
  isString(v: unknown): v is string;
  isBoolean(v: unknown): v is boolean;
  isNothing(v: unknown): v is PNothing;
  isTuple(v: unknown): v is PTuple;
  isRecord(v: unknown): v is PRecord;
  isRawArray(v: unknown): v is PRawArray;
  isRef(v: unknown): v is PRef;
  isTable(v: unknown): v is PTable;
  isRow(v: unknown): v is PRow;
  isAdt(v: unknown): v is PAdt;
  isOpaque<Tag extends string, Inner = unknown>(v: unknown, tag?: Tag): v is POpaque<Tag, Inner>;
  adtTypeName(v: PAdt): string;
  adtVariantName(v: PAdt): string;
  adtFieldNames(v: PAdt): readonly string[];
  adtFieldMutabilities(v: PAdt): readonly boolean[];
  getAdtMethod(v: PAdt, name: string): ((...args: any[]) => any) | undefined;

  int(n: number | bigint | string): PNumber;
  rat(num: number | bigint | string, den: number | bigint | string): PNumber;
  exact(n: number): PNumber;
  rough(n: number): PNumber;
  toFloat(n: PNumber): number;
  toFixnum(n: PNumber): number;
  isRoughnum(n: PNumber): boolean;
  isInteger(n: PNumber): boolean;

  numAdd(a: PNumber, b: PNumber): PNumber;
  numSub(a: PNumber, b: PNumber): PNumber;
  numMul(a: PNumber, b: PNumber): PNumber;
  numDiv(a: PNumber, b: PNumber): PNumber;

  tuple<const Ts extends readonly unknown[]>(elems: Ts): PTuple<Ts>;
  record<Fields extends Record<string, unknown>>(fields: Fields): PRecord<Fields>;
  getField<T = unknown>(rec: PRecord, name: string): T;
  rawArray<T>(elems: T[]): PRawArray<T>;
  toArray<T = unknown>(seq: PList<T> | PRawArray<T>): T[];
  list<T>(elems: readonly T[]): PList<T>;
  none<T = never>(): POption<T>;
  some<T>(val: T): POption<T>;
  left<L, R = never>(val: L): PEither<L, R>;
  right<R, L = never>(val: R): PEither<L, R>;
  table<Cols extends Record<string, unknown> = Record<string, unknown>>(
    cols: readonly string[],
    rows: readonly (readonly unknown[])[]
  ): PTable<Cols>;

  opaque<Tag extends string, Inner>(tag: Tag, val: Inner): POpaque<Tag, Inner>;
  unwrapOpaque<Tag extends string, Inner = unknown>(
    val: POpaque<Tag, Inner>,
    expectedTag?: Tag
  ): Inner;

  pause<T>(setup: (restarter: PauseRestarter<T>) => void): Promise<T>;
  raise(message: unknown): never;
  hostError(message: string): never;
  formatRepr(val: unknown): Awaitable<string>;
  formatString(val: unknown): Awaitable<string>;

  readonly host: HostEnvironmentOptions;
  readonly image: HostImageBridge;
  readonly rawRuntime: any;
}

export interface PyretFfiProvidesSpec<
  TTypes extends Readonly<Record<string, FfiTypeDesc<any> | string>> = Record<string, never>,
  TValues extends Readonly<Record<string, FfiTypeDesc<any> | string>> = Record<string, never>
> {
  readonly types?: TTypes;
  readonly values: TValues;
}

export interface PyretFfiModuleSpec<
  TTypes extends Readonly<Record<string, FfiTypeDesc<any> | string>> = Record<string, never>,
  TValues extends Readonly<Record<string, FfiTypeDesc<any> | string>> = Record<string, never>,
  TRequires extends Readonly<Record<string, FfiImportOrigin>> = Record<string, never>
> {
  readonly __staticPyretFfiModule?: true;
  readonly requires?: TRequires;
  readonly provides: PyretFfiProvidesSpec<TTypes, TValues>;
  readonly setup: (
    rt: RuntimeFFI,
    deps: { readonly [K in keyof TRequires]: Record<string, any> }
  ) => {
    readonly [K in keyof TValues]: TValues[K] extends FfiTypeDesc<any>
      ? InferFfiExport<TValues[K]>
      : any;
  };
}

export function definePyretModule<
  const TTypes extends Readonly<Record<string, FfiTypeDesc<any> | string>> = Record<string, never>,
  const TValues extends Readonly<Record<string, FfiTypeDesc<any> | string>> = Record<string, never>,
  const TRequires extends Readonly<Record<string, FfiImportOrigin>> = Record<string, never>
>(
  spec: PyretFfiModuleSpec<TTypes, TValues, TRequires>
): PyretFfiModuleSpec<TTypes, TValues, TRequires> & { readonly __staticPyretFfiModule: true } {
  return {
    ...spec,
    __staticPyretFfiModule: true,
  };
}

export function isFfiTypeDesc(v: unknown): v is FfiTypeDesc<any> {
  return Boolean(v && typeof v === 'object' && (v as any).__ffiDesc === true && (v as any).desc);
}
