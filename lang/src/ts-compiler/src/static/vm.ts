import { AdtDecl, CoreModuleDAG, CoreModuleUnit, CoreProgram, Expr, GroundTag, PrimName } from './ir';
import { JsModuleLinkInput, JsUnitLinkMeta, instantiateLinkedFactories } from './codegen';

type AdtRef =
  | { readonly own: true; readonly offset: number }
  | { readonly own: false; readonly impIdx: number };

interface CasesEntry {
  readonly varIdx: number;
  readonly fieldCount: number;
  readonly targetPc: number;
}

type VmInstr =
  | { readonly op: 'bvar'; readonly idx: number }
  | { readonly op: 'gvar_own'; readonly slot: number }
  | { readonly op: 'gvar_imp'; readonly impIdx: number }
  | { readonly op: 'nothing' }
  | { readonly op: 'const'; readonly val: any }
  | { readonly op: 'exact_lit'; readonly numStr: string; readonly denStr: string; readonly cacheIdx: number }
  | { readonly op: 'rough_lit'; readonly bits: bigint; readonly cacheIdx: number }
  | { readonly op: 'lam'; readonly proto: VmProto }
  | { readonly op: 'meth'; readonly proto: VmProto; readonly arity: number }
  | { readonly op: 'rec_lam'; readonly protos: readonly VmProto[]; readonly idx: number }
  | { readonly op: 'push_letrec'; readonly protos: readonly VmProto[] }
  | { readonly op: 'push_let' }
  | { readonly op: 'pop_env' }
  | { readonly op: 'pop' }
  | { op: 'jmp'; target: number }
  | { op: 'jmp_false'; target: number }
  | { readonly op: 'tuple'; readonly count: number }
  | { readonly op: 'tuple_get'; readonly idx: number }
  | { readonly op: 'record'; readonly names: readonly string[] }
  | { readonly op: 'rec_extend'; readonly names: readonly string[]; readonly locSpan: number }
  | { readonly op: 'get_field'; readonly field: string; readonly locSpan: number }
  | { readonly op: 'get_field_direct'; readonly field: string }
  | { readonly op: 'row_lit'; readonly names: readonly string[] }
  | { readonly op: 'row_op'; readonly kind: 'lit1' | 'get' | 'has' | 'col_count' | 'col_name_n'; readonly locSpan: number }
  | { readonly op: 'table_lit'; readonly cols: readonly string[]; readonly rowCount: number }
  | { readonly op: 'table_row'; readonly count: number }
  | { readonly op: 'table_select'; readonly count: number }
  | {
      readonly op: 'table_op';
      readonly kind:
        | 'empty1'
        | 'empty_from_row'
        | 'len'
        | 'col_count'
        | 'col_name_n'
        | 'row_n'
        | 'cell'
        | 'cell_index'
        | 'empty'
        | 'add_row'
        | 'stack'
        | 'hconcat'
        | 'replace_col'
        | 'drop'
        | 'rename';
      readonly locSpan: number;
    }
  | { readonly op: 'ref_op'; readonly kind: 'ref_val' | 'alloc_ref' | 'alloc_uninit' | 'deref' | 'set_ref'; readonly locIdx: number; readonly locSpan: number; readonly name?: string }
  | { readonly op: 'arr_op'; readonly kind: 'arr_val' | 'lit' | 'of' | 'get' | 'set' | 'len'; readonly arg: number; readonly locSpan: number }
  | { readonly op: 'adt_ctor'; readonly adtRef: AdtRef; readonly varIdx: number; readonly arity: number; readonly isSingleton: boolean }
  | { readonly op: 'is_adt'; readonly adtRef: AdtRef }
  | { readonly op: 'is_variant'; readonly adtRef: AdtRef; readonly varIdx: number }
  | { op: 'as_tag_or_jmp'; readonly groundKind: GroundTag['kind']; readonly adtRef?: AdtRef; target: number }
  | { op: 'cases_dispatch'; readonly entries: CasesEntry[]; defaultPc: number; readonly locSpan: number }
  | { readonly op: 'prim'; readonly prim: PrimName; readonly arity: number; readonly locSpan: number }
  | { readonly op: 'eq_step'; readonly sRef: AdtRef; readonly rRef: AdtRef; readonly locSpan: number }
  | { readonly op: 'call'; readonly arity: number; readonly locSpan: number }
  | { readonly op: 'tail_call'; readonly arity: number; readonly locSpan: number }
  | { readonly op: 'try_catch'; readonly bodyProto: VmProto; readonly handlerProto: VmProto }
  | { readonly op: 'raise'; readonly locSpan: number }
  | { readonly op: 'refine_check'; readonly label: string; readonly locSpan: number }
  | { readonly op: 'ret' };

export interface VmProto {
  readonly arity: number;
  readonly name?: string;
  readonly isUserCallable?: boolean;
  readonly code: readonly VmInstr[];
}

export interface CallTraceNode {
  readonly id: number;
  readonly fnName: string;
  readonly uri: string;
  readonly loc?: string;
  readonly args: readonly unknown[];
  readonly isTail: boolean;
  status: 'running' | 'returned' | 'threw';
  returnValue?: unknown;
  error?: unknown;
  readonly children: CallTraceNode[];
}

export interface CallTraceResult {
  readonly roots: readonly CallTraceNode[];
  readonly totalCalls: number;
  readonly truncated: boolean;
}

export interface VmCallTraceOptions {
  readonly maxNodes?: number;
  readonly capture?: (val: unknown) => unknown;
  readonly includeUris?: ReadonlySet<string>;
  readonly excludeTrove?: boolean;
}

interface InternalCallTraceNode extends CallTraceNode {
  tailParent?: InternalCallTraceNode;
}

export interface VmCallTracer {
  active: InternalCallTraceNode | undefined;
  acceptsUri(uri: string): boolean;
  enterFrame(
    fnName: string,
    uri: string,
    loc: string | undefined,
    args: readonly unknown[],
    parent: InternalCallTraceNode | undefined
  ): InternalCallTraceNode | undefined;
  enterTailFrame(
    fnName: string,
    uri: string,
    loc: string | undefined,
    args: readonly unknown[],
    replacing: InternalCallTraceNode | undefined
  ): InternalCallTraceNode | undefined;
  finishFrame(node: InternalCallTraceNode | undefined, ans: unknown): void;
  failFrame(node: InternalCallTraceNode | undefined, err: unknown): void;
  getResult(): CallTraceResult;
}

export function createVmCallTracer(opts?: VmCallTraceOptions): VmCallTracer {
  const maxNodes = opts?.maxNodes ?? 10000;
  const capture = opts?.capture;
  const includeUris = opts?.includeUris;
  const excludeTrove = opts?.excludeTrove !== false;
  const roots: CallTraceNode[] = [];
  let nextId = 1;
  let totalCalls = 0;
  let truncated = false;

  const snap = (v: unknown): unknown => (capture ? capture(v) : v);

  return {
    active: undefined,
    acceptsUri(uri: string): boolean {
      if (includeUris) return includeUris.has(uri);
      if (excludeTrove && (uri.startsWith('builtin://') || uri.startsWith('builtin-js://'))) {
        return false;
      }
      return true;
    },
    enterFrame(fnName, uri, loc, args, parent) {
      totalCalls++;
      if (nextId > maxNodes) {
        truncated = true;
        return parent;
      }
      const node: InternalCallTraceNode = {
        id: nextId++,
        fnName,
        uri,
        ...(loc ? { loc } : {}),
        args: args.map(snap),
        isTail: false,
        status: 'running',
        children: [],
      };
      if (parent) {
        parent.children.push(node);
      } else {
        roots.push(node);
      }
      return node;
    },
    enterTailFrame(fnName, uri, loc, args, replacing) {
      totalCalls++;
      if (nextId > maxNodes) {
        truncated = true;
        return replacing;
      }
      const parent = replacing ?? this.active;
      const node: InternalCallTraceNode = {
        id: nextId++,
        fnName,
        uri,
        ...(loc ? { loc } : {}),
        args: args.map(snap),
        isTail: true,
        status: 'running',
        children: [],
        tailParent: replacing,
      };
      if (parent) {
        parent.children.push(node);
      } else {
        roots.push(node);
      }
      return node;
    },
    finishFrame(node, ans) {
      if (!node || node.status !== 'running') return;
      const capturedAns = snap(ans);
      let cur: InternalCallTraceNode | undefined = node;
      while (cur && cur.status === 'running') {
        cur.status = 'returned';
        cur.returnValue = capturedAns;
        cur = cur.tailParent;
      }
    },
    failFrame(node, err) {
      if (!node || node.status !== 'running') return;
      let cur: InternalCallTraceNode | undefined = node;
      while (cur && cur.status === 'running') {
        cur.status = 'threw';
        cur.error = err;
        cur = cur.tailParent;
      }
    },
    getResult(): CallTraceResult {
      return {
        roots,
        totalCalls,
        truncated,
      };
    },
  };
}

interface VmModuleInstance {
  readonly rt: any;
  readonly uri: string;
  readonly defs: any[];
  readonly imps: readonly (readonly [any[], number])[];
  readonly impAdts: readonly number[];
  readonly adtBase: number;
  readonly baseLoc: number;
  readonly litCache: any[];
}

interface VmFrame {
  mod: VmModuleInstance;
  proto: VmProto;
  pc: number;
  env: any[];
  envStack: any[][];
  stack: any[];
  traceNode?: InternalCallTraceNode;
}

function unwrapErased(e: Expr): Expr {
  let cur = e;
  for (;;) {
    switch (cur.tag) {
      case 'sub':
      case 'inst-fields':
      case 'ty-app':
      case 'key-app':
      case 'row-app':
      case 'fold':
      case 'unfold':
        cur = cur.expr;
        continue;
      case 'ty-lam':
      case 'key-lam':
      case 'row-lam':
        cur = cur.body;
        continue;
      case 'verified-cast':
        cur = cur.val;
        continue;
      default:
        return cur;
    }
  }
}

function unwrapMethValFn(fnBody: Expr): Extract<Expr, { tag: 'lam' }> {
  const inner = unwrapErased(fnBody);
  if (inner.tag !== 'lam') {
    throw new Error(`Expected lam inside meth-val, got ${inner.tag}`);
  }
  return inner;
}

function popN(stack: any[], count: number): any[] {
  if (count === 0) return [];
  const start = stack.length - count;
  const out = stack.slice(start);
  stack.length = start;
  return out;
}

function resolveRuntimeAdt(mod: VmModuleInstance, ref: AdtRef): number {
  return ref.own ? mod.adtBase + ref.offset : mod.impAdts[ref.impIdx];
}

function cleanVmName(raw?: string): string | undefined {
  if (!raw || raw.startsWith('$')) return undefined;
  return raw;
}

function makeClosure(mod: VmModuleInstance, proto: VmProto, capturedEnv: any[]): any {
  const fn: any = function $vmClosure(...args: any[]): any {
    const params = new Array(proto.arity);
    for (let i = 0; i < proto.arity; i++) {
      params[i] = args[i];
    }
    const rt = mod.rt;
    const tracer = rt.$vmTracer as VmCallTracer | undefined;
    let traceNode: InternalCallTraceNode | undefined = undefined;
    if (tracer && proto.isUserCallable && tracer.acceptsUri(mod.uri)) {
      const locStr = rt.curLoc && typeof rt.resolveLoc === 'function' ? rt.resolveLoc(rt.curLoc) : undefined;
      traceNode = tracer.enterFrame(cleanVmName(proto.name) || '<anonymous>', mod.uri, locStr, params, tracer.active);
    }
    const frame: VmFrame = {
      mod,
      proto,
      pc: 0,
      env: capturedEnv.length === 0 ? params : [...params, ...capturedEnv],
      envStack: [],
      stack: [],
      traceNode,
    };
    if (--rt.gas <= 0 || rt.depth >= rt.maxDepth) {
      return rt.yieldCall(() => enterVmFrame(frame));
    }
    return enterVmFrame(frame);
  };
  const cname = cleanVmName(proto.name);
  if (cname) fn.$name = cname;
  fn.$vmTarget = { mod, proto, env: capturedEnv };
  return fn;
}

function makeRecGroup(mod: VmModuleInstance, protos: readonly VmProto[], outerEnv: any[]): any[] {
  const k = protos.length;
  const groupEnv = new Array(k + outerEnv.length);
  for (let i = 0; i < outerEnv.length; i++) {
    groupEnv[k + i] = outerEnv[i];
  }
  const fns = new Array(k);
  for (let j = 0; j < k; j++) {
    const fn = makeClosure(mod, protos[j], groupEnv);
    fns[j] = fn;
    groupEnv[j] = fn;
  }
  return fns;
}

function resumeAfterAwait(_pc: number, ans: any, saved: any): any {
  const frame = saved as VmFrame;
  frame.stack.push(ans);
  return enterVmFrame(frame);
}

function enterVmFrame(frame: VmFrame): any {
  const rt = frame.mod.rt;
  const tracer = rt.$vmTracer as VmCallTracer | undefined;
  const prevActiveTrace = tracer ? tracer.active : undefined;
  if (tracer && frame.traceNode !== undefined) {
    tracer.active = frame.traceNode;
  }
  rt.depth++;
  let activeSpan = -1;
  try {
    outer: for (;;) {
      const mod = frame.mod;
      const code = frame.proto.code;
      const stack = frame.stack;
      while (frame.pc < code.length) {
        const ins = code[frame.pc++];
        switch (ins.op) {
          case 'bvar':
            stack.push(frame.env[ins.idx]);
            break;
          case 'gvar_own':
            stack.push(mod.defs[ins.slot]);
            break;
          case 'gvar_imp': {
            const p = mod.imps[ins.impIdx];
            stack.push(p[0][p[1]]);
            break;
          }
          case 'nothing':
            stack.push(rt.NOTHING);
            break;
          case 'const':
            stack.push(ins.val);
            break;
          case 'exact_lit': {
            let v = mod.litCache[ins.cacheIdx];
            if (v === undefined) {
              v = rt.exactLit(ins.numStr, ins.denStr);
              mod.litCache[ins.cacheIdx] = v;
            }
            stack.push(v);
            break;
          }
          case 'rough_lit': {
            let v = mod.litCache[ins.cacheIdx];
            if (v === undefined) {
              v = rt.roughLit(ins.bits);
              mod.litCache[ins.cacheIdx] = v;
            }
            stack.push(v);
            break;
          }
          case 'lam':
            stack.push(makeClosure(mod, ins.proto, frame.env));
            break;
          case 'meth':
            stack.push(rt.mkMeth(makeClosure(mod, ins.proto, frame.env), ins.arity));
            break;
          case 'rec_lam': {
            const grp = makeRecGroup(mod, ins.protos, frame.env);
            stack.push(grp[ins.idx]);
            break;
          }
          case 'push_letrec': {
            const grp = makeRecGroup(mod, ins.protos, frame.env);
            frame.envStack.push(frame.env);
            frame.env = [...grp, ...frame.env];
            break;
          }
          case 'push_let': {
            const v = stack.pop();
            frame.envStack.push(frame.env);
            frame.env = [v, ...frame.env];
            break;
          }
          case 'pop_env':
            frame.env = frame.envStack.pop()!;
            break;
          case 'pop':
            stack.pop();
            break;
          case 'jmp':
            frame.pc = ins.target;
            break;
          case 'jmp_false': {
            const c = stack.pop();
            if (!c) frame.pc = ins.target;
            break;
          }
          case 'tuple':
            stack.push(rt.mkTuple(popN(stack, ins.count)));
            break;
          case 'tuple_get': {
            const t = stack.pop();
            stack.push(t.elems[ins.idx]);
            break;
          }
          case 'record': {
            const vals = popN(stack, ins.names.length);
            stack.push(rt.mkRecord(ins.names.map((n, i) => [n, vals[i]])));
            break;
          }
          case 'rec_extend': {
            activeSpan = ins.locSpan;
            if (ins.locSpan >= 0) rt.curLoc = mod.baseLoc + ins.locSpan;
            const vals = popN(stack, ins.names.length);
            const base = stack.pop();
            stack.push(rt.recExtend(base, ins.names.map((n, i) => [n, vals[i]])));
            break;
          }
          case 'get_field': {
            activeSpan = ins.locSpan;
            if (ins.locSpan >= 0) rt.curLoc = mod.baseLoc + ins.locSpan;
            stack.push(rt.getField(stack.pop(), ins.field));
            break;
          }
          case 'get_field_direct': {
            const obj = stack.pop();
            stack.push(obj.dict[ins.field]);
            break;
          }
          case 'row_lit': {
            const vals = popN(stack, ins.names.length);
            stack.push(rt.mkRow(ins.names.map((n, i) => [n, vals[i]])));
            break;
          }
          case 'row_op': {
            activeSpan = ins.locSpan;
            if (ins.locSpan >= 0) rt.curLoc = mod.baseLoc + ins.locSpan;
            switch (ins.kind) {
              case 'lit1': {
                const val = stack.pop();
                const col = stack.pop();
                stack.push(rt.mkRow1(col, val));
                break;
              }
              case 'get': {
                const col = stack.pop();
                const row = stack.pop();
                stack.push(rt.rowGet(row, col));
                break;
              }
              case 'has': {
                const col = stack.pop();
                const row = stack.pop();
                stack.push(rt.rowHas(row, col));
                break;
              }
              case 'col_count':
                stack.push(rt.rowColCount(stack.pop()));
                break;
              case 'col_name_n': {
                const idx = stack.pop();
                const row = stack.pop();
                stack.push(rt.rowColNameN(row, idx));
                break;
              }
            }
            break;
          }
          case 'table_lit': {
            const rows: any[][] = new Array(ins.rowCount);
            for (let r = ins.rowCount - 1; r >= 0; r--) {
              rows[r] = popN(stack, ins.cols.length);
            }
            stack.push(rt.mkTable(ins.cols, rows));
            break;
          }
          case 'table_row': {
            const args = popN(stack, ins.count);
            const tbl = stack.pop();
            stack.push(rt.tableRow(tbl, args));
            break;
          }
          case 'table_select': {
            const cols = popN(stack, ins.count);
            const tbl = stack.pop();
            stack.push(rt.tableSelect(tbl, cols));
            break;
          }
          case 'table_op': {
            activeSpan = ins.locSpan;
            if (ins.locSpan >= 0) rt.curLoc = mod.baseLoc + ins.locSpan;
            switch (ins.kind) {
              case 'empty1':
                stack.push(rt.tableEmpty1(stack.pop()));
                break;
              case 'empty_from_row':
                stack.push(rt.tableEmptyFromRow(stack.pop()));
                break;
              case 'len':
                stack.push(rt.tableLen(stack.pop()));
                break;
              case 'col_count':
                stack.push(rt.tableColCount(stack.pop()));
                break;
              case 'col_name_n': {
                const idx = stack.pop();
                const tbl = stack.pop();
                stack.push(rt.tableColNameN(tbl, idx));
                break;
              }
              case 'row_n': {
                const idx = stack.pop();
                const tbl = stack.pop();
                stack.push(rt.tableRowN(tbl, idx));
                break;
              }
              case 'cell': {
                const col = stack.pop();
                const rIdx = stack.pop();
                const tbl = stack.pop();
                stack.push(rt.tableCell(tbl, rIdx, col));
                break;
              }
              case 'cell_index': {
                const cIdx = stack.pop();
                const rIdx = stack.pop();
                const tbl = stack.pop();
                stack.push(rt.tableCellIndex(tbl, rIdx, cIdx));
                break;
              }
              case 'empty':
                stack.push(rt.tableEmpty(stack.pop()));
                break;
              case 'add_row': {
                const row = stack.pop();
                const tbl = stack.pop();
                stack.push(rt.tableAddRow(tbl, row));
                break;
              }
              case 'stack': {
                const t2 = stack.pop();
                const t1 = stack.pop();
                stack.push(rt.tableStack(t1, t2));
                break;
              }
              case 'hconcat': {
                const t2 = stack.pop();
                const t1 = stack.pop();
                stack.push(rt.tableHConcat(t1, t2));
                break;
              }
              case 'replace_col': {
                const vt = stack.pop();
                const col = stack.pop();
                const tbl = stack.pop();
                stack.push(rt.tableReplaceCol(tbl, col, vt));
                break;
              }
              case 'drop': {
                const col = stack.pop();
                const tbl = stack.pop();
                stack.push(rt.tableDrop(tbl, col));
                break;
              }
              case 'rename': {
                const nc = stack.pop();
                const oc = stack.pop();
                const tbl = stack.pop();
                stack.push(rt.tableRename(tbl, oc, nc));
                break;
              }
            }
            break;
          }
          case 'ref_op': {
            activeSpan = ins.locSpan;
            if (ins.locSpan >= 0) rt.curLoc = mod.baseLoc + ins.locSpan;
            switch (ins.kind) {
              case 'ref_val':
                stack.push(rt.getStoreRef(ins.locIdx));
                break;
              case 'alloc_ref':
                stack.push(rt.allocRef(stack.pop()));
                break;
              case 'alloc_uninit':
                stack.push(rt.allocUninit(ins.name));
                break;
              case 'deref':
                stack.push(rt.deref(stack.pop()));
                break;
              case 'set_ref': {
                const v = stack.pop();
                const r = stack.pop();
                stack.push(rt.setRef(r, v));
                break;
              }
            }
            break;
          }
          case 'arr_op': {
            activeSpan = ins.locSpan;
            if (ins.locSpan >= 0) rt.curLoc = mod.baseLoc + ins.locSpan;
            switch (ins.kind) {
              case 'arr_val':
                stack.push(rt.getStoreArr(ins.arg));
                break;
              case 'lit':
                stack.push(rt.mkRawArray(popN(stack, ins.arg)));
                break;
              case 'of': {
                const cnt = stack.pop();
                const init = stack.pop();
                stack.push(rt.rawArrayOf(init, cnt));
                break;
              }
              case 'get': {
                const idx = stack.pop();
                const arr = stack.pop();
                stack.push(rt.rawArrayGet(arr, idx));
                break;
              }
              case 'set': {
                const val = stack.pop();
                const idx = stack.pop();
                const arr = stack.pop();
                stack.push(rt.rawArraySet(arr, idx, val));
                break;
              }
              case 'len':
                stack.push(rt.rawArrayLen(stack.pop()));
                break;
            }
            break;
          }
          case 'adt_ctor': {
            const aid = resolveRuntimeAdt(mod, ins.adtRef);
            if (ins.isSingleton && ins.arity === 0) {
              stack.push(rt.singletons[aid][ins.varIdx]);
            } else {
              const args = popN(stack, ins.arity);
              stack.push(rt.mkAdt(aid, ins.varIdx, args, rt.adts));
            }
            break;
          }
          case 'is_adt': {
            const aid = resolveRuntimeAdt(mod, ins.adtRef);
            stack.push(rt.isAdt(stack.pop(), aid));
            break;
          }
          case 'is_variant': {
            const aid = resolveRuntimeAdt(mod, ins.adtRef);
            stack.push(rt.isVariant(stack.pop(), aid, ins.varIdx));
            break;
          }
          case 'as_tag_or_jmp': {
            const top = stack[stack.length - 1];
            let matches = false;
            switch (ins.groundKind) {
              case 'num':
                matches = Boolean(rt.prims['is-number'](top));
                break;
              case 'str':
                matches = typeof top === 'string';
                break;
              case 'bool':
                matches = typeof top === 'boolean';
                break;
              case 'nothing':
                matches = top === rt.NOTHING;
                break;
              case 'adt0':
                matches = Boolean(rt.isAdt(top, resolveRuntimeAdt(mod, ins.adtRef!)));
                break;
            }
            if (!matches) {
              stack.pop();
              frame.pc = ins.target;
            }
            break;
          }
          case 'cases_dispatch': {
            const scrut = stack.pop();
            let hit: CasesEntry | undefined = undefined;
            for (let i = 0; i < ins.entries.length; i++) {
              if (ins.entries[i].varIdx === scrut.$var) {
                hit = ins.entries[i];
                break;
              }
            }
            if (hit !== undefined) {
              frame.envStack.push(frame.env);
              if (hit.fieldCount > 0) {
                const fields = scrut.fields.slice(0, hit.fieldCount);
                frame.env = [...fields, ...frame.env];
              }
              frame.pc = hit.targetPc;
            } else {
              activeSpan = ins.locSpan;
              frame.pc = ins.defaultPc;
            }
            break;
          }
          case 'prim': {
            const args = popN(stack, ins.arity);
            activeSpan = ins.locSpan;
            const locId = ins.locSpan >= 0 ? mod.baseLoc + ins.locSpan : 0;
            if (locId) rt.curLoc = locId;
            const res = rt.prims[ins.prim](...args);
            if (rt.isPromise(res)) {
              if (tracer) tracer.active = prevActiveTrace;
              rt.depth--;
              return rt.awaitThen(res, resumeAfterAwait, frame.pc, frame, locId);
            }
            stack.push(res);
            break;
          }
          case 'eq_step': {
            const args = popN(stack, 5);
            activeSpan = ins.locSpan;
            const locId = ins.locSpan >= 0 ? mod.baseLoc + ins.locSpan : 0;
            if (locId) rt.curLoc = locId;
            const sId = resolveRuntimeAdt(mod, ins.sRef);
            const rId = resolveRuntimeAdt(mod, ins.rRef);
            stack.push(rt.eqStep(sId, rId, args[0], args[1], args[2], args[3], args[4]));
            break;
          }
          case 'call': {
            const args = popN(stack, ins.arity);
            const fn = stack.pop();
            activeSpan = ins.locSpan;
            const locId = ins.locSpan >= 0 ? mod.baseLoc + ins.locSpan : 0;
            if (locId) rt.curLoc = locId;
            const res = fn(...args);
            if (rt.isPromise(res)) {
              if (tracer) tracer.active = prevActiveTrace;
              rt.depth--;
              return rt.awaitThen(res, resumeAfterAwait, frame.pc, frame, locId);
            }
            stack.push(res);
            break;
          }
          case 'tail_call': {
            const args = popN(stack, ins.arity);
            const fn = stack.pop();
            activeSpan = ins.locSpan;
            const locId = ins.locSpan >= 0 ? mod.baseLoc + ins.locSpan : 0;
            if (locId) rt.curLoc = locId;
            const tgt = fn && fn.$vmTarget;
            if (tgt && tgt.mod.rt === rt) {
              const nextParams = new Array(tgt.proto.arity);
              for (let i = 0; i < tgt.proto.arity; i++) {
                nextParams[i] = args[i];
              }
              if (tracer && tgt.proto.isUserCallable && tracer.acceptsUri(tgt.mod.uri)) {
                const locStr = locId && typeof rt.resolveLoc === 'function' ? rt.resolveLoc(locId) : undefined;
                frame.traceNode = tracer.enterTailFrame(
                  cleanVmName(tgt.proto.name) || '<anonymous>',
                  tgt.mod.uri,
                  locStr,
                  nextParams,
                  frame.traceNode
                );
                tracer.active = frame.traceNode;
              }
              frame.mod = tgt.mod;
              frame.proto = tgt.proto;
              frame.pc = 0;
              frame.env = tgt.env.length === 0 ? nextParams : [...nextParams, ...tgt.env];
              frame.envStack.length = 0;
              frame.stack.length = 0;
              activeSpan = -1;
              if (--rt.gas <= 0) {
                if (tracer) tracer.active = prevActiveTrace;
                rt.depth--;
                return rt.yieldCall(() => enterVmFrame(frame));
              }
              continue outer;
            }
            const extRes = fn(...args);
            if (rt.isPromise(extRes)) {
              if (tracer) tracer.active = prevActiveTrace;
              rt.depth--;
              return rt.awaitThen(extRes, resumeAfterAwait, frame.pc, frame, locId);
            }
            stack.push(extRes);
            break;
          }
          case 'try_catch': {
            const bodyThunk = () => makeClosure(mod, ins.bodyProto, frame.env)();
            const handlerFn = (kind: any, payload: any, rawErr: any) => {
              const h = makeClosure(mod, ins.handlerProto, frame.env)();
              return rt.isPromise(h) ? h.then((fn: any) => fn(kind, payload, rawErr)) : h(kind, payload, rawErr);
            };
            const res = rt.runTryCatch(bodyThunk, handlerFn);
            if (rt.isPromise(res)) {
              if (tracer) tracer.active = prevActiveTrace;
              rt.depth--;
              return rt.awaitThen(res, resumeAfterAwait, frame.pc, frame, 0);
            }
            stack.push(res);
            break;
          }
          case 'raise': {
            const val = stack.pop();
            activeSpan = ins.locSpan;
            if (ins.locSpan >= 0) rt.curLoc = mod.baseLoc + ins.locSpan;
            rt.raiseUser(val);
            break;
          }
          case 'refine_check': {
            const condVal = stack.pop();
            const checkedVal = frame.env[0];
            frame.env = frame.envStack.pop()!;
            if (!condVal) {
              activeSpan = ins.locSpan;
              if (ins.locSpan >= 0) rt.curLoc = mod.baseLoc + ins.locSpan;
              rt.raisePredicateFailure(ins.label, checkedVal);
            }
            stack.push(checkedVal);
            break;
          }
          case 'ret': {
            const ans = stack.pop();
            if (tracer) {
              if (frame.traceNode !== undefined) tracer.finishFrame(frame.traceNode, ans);
              tracer.active = prevActiveTrace;
            }
            rt.depth--;
            return ans;
          }
        }
      }
      const fallbackAns = stack.length > 0 ? stack.pop() : rt.NOTHING;
      if (tracer) {
        if (frame.traceNode !== undefined) tracer.finishFrame(frame.traceNode, fallbackAns);
        tracer.active = prevActiveTrace;
      }
      rt.depth--;
      return fallbackAns;
    }
  } catch (err: any) {
    if (tracer) {
      if (frame.traceNode !== undefined) tracer.failFrame(frame.traceNode, err);
      tracer.active = prevActiveTrace;
    }
    rt.depth--;
    if (activeSpan >= 0 && typeof rt.appendLoc === 'function') {
      rt.appendLoc(err, frame.mod.baseLoc + activeSpan);
    }
    throw err;
  }
}

export function compileVmModuleUnit(
  unit: CoreModuleUnit,
  priorAdts: readonly AdtDecl[] = []
): { readonly factory: (rt: any, link?: JsModuleLinkInput) => any; readonly meta: JsUnitLinkMeta } {
  const allAdts = priorAdts.length > 0 ? [...priorAdts, ...unit.adts] : unit.adts;
  const importGvars: number[] = [];
  const importGvarMap = new Map<number, number>();
  const importAdts: number[] = [];
  const importAdtMap = new Map<number, number>();
  const locFiles: string[] = ['$__OWN_URI__'];
  const locFileMap = new Map<string, number>([[unit.name, 0]]);
  const locSpans: string[] = [];
  const locSpanMap = new Map<string, number>();
  let nextLitIdx = 0;

  const unitAdtMetaJson = unit.adts.map((a) => ({
    name: a.name,
    arity: a.variances.length,
    variants: a.variants.map((v) => ({
      name: v.name,
      isSingleton: v.isSingleton,
      fields: v.fields.map((f) => f.name),
    })),
  }));

  function internImpGvar(gvarIdx: number): number {
    let idx = importGvarMap.get(gvarIdx);
    if (idx === undefined) {
      idx = importGvars.length;
      importGvars.push(gvarIdx);
      importGvarMap.set(gvarIdx, idx);
    }
    return idx;
  }

  function resolveAdtRef(adtId: number): AdtRef {
    if (adtId >= unit.baseAdts) {
      return { own: true, offset: adtId - unit.baseAdts };
    }
    let idx = importAdtMap.get(adtId);
    if (idx === undefined) {
      idx = importAdts.length;
      importAdts.push(adtId);
      importAdtMap.set(adtId, idx);
    }
    return { own: false, impIdx: idx };
  }

  function internLocSpan(loc?: Expr['loc']): number {
    if (!loc || loc.$name !== 'srcloc') return -1;
    let fIdx = locFileMap.get(loc.source);
    if (fIdx === undefined) {
      fIdx = locFiles.length;
      locFiles.push(loc.source);
      locFileMap.set(loc.source, fIdx);
    }
    const span = `${fIdx === 0 ? '' : fIdx + '@'}${loc.startLine}:${loc.startColumn}-${loc.endLine}:${loc.endColumn}`;
    let sIdx = locSpanMap.get(span);
    if (sIdx === undefined) {
      sIdx = locSpans.length;
      locSpans.push(span);
      locSpanMap.set(span, sIdx);
    }
    return sIdx;
  }

  if (unit.jsFfi !== undefined) {
    const jsFfi = unit.jsFfi;
    const relocDeps = jsFfi.deps.map((d) => ({
      key: d.key,
      values: d.values.map((vs) => ({
        name: vs.name,
        impIdx: internImpGvar(vs.defIdx),
        derefRef: vs.derefRef,
      })),
    }));
    const expNames = jsFfi.exports.map((ex) => ex.name);
    const meta: JsUnitLinkMeta = {
      defaultUri: jsFfi.uri,
      baseDefs: unit.baseDefs,
      numDefs: expNames.length,
      baseAdts: unit.baseAdts,
      numAdts: unit.adts.length,
      importGvars,
      importAdts,
    };
    const factory: any = function $vmJsFfiUnit(rt: any, link?: JsModuleLinkInput) {
      const uri = (link && link.uri) || jsFfi.uri;
      const imps = (link && link.imps) || [];
      const adtBase = unit.adts.length > 0 ? rt.allocAdts(unitAdtMetaJson) : rt.adts.length;
      const defs = new Array(expNames.length);
      let inited = false;
      const modEntry: any = function $vm_ffi_entry() {
        if (inited) return rt.NOTHING;
        inited = true;
        return rt.initJsFfiModule(uri, jsFfi.source, relocDeps, expNames, imps, defs);
      };
      modEntry.$defs = defs;
      modEntry.$adtBase = adtBase;
      return modEntry;
    };
    factory.$linkMeta = meta;
    return { factory, meta };
  }

  function compileProto(arity: number, body: Expr, name?: string, isUserCallable: boolean = false): VmProto {
    const code: VmInstr[] = [];
    emitExpr(body, code, true);
    code.push({ op: 'ret' });
    return { arity, name, isUserCallable, code };
  }

  function emitExpr(rawExpr: Expr, code: VmInstr[], inTailPos: boolean): void {
    const e = unwrapErased(rawExpr);
    switch (e.tag) {
      case 'sub':
      case 'ty-app':
      case 'key-app':
      case 'row-app':
      case 'fold':
      case 'unfold':
      case 'ty-lam':
      case 'key-lam':
      case 'row-lam':
        return;
      case 'verified-cast':
        emitExpr(e.val, code, inTailPos);
        return;
      case 'bvar':
        code.push({ op: 'bvar', idx: e.idx });
        return;
      case 'gvar':
        if (e.idx >= unit.baseDefs) {
          code.push({ op: 'gvar_own', slot: e.idx - unit.baseDefs });
        } else {
          code.push({ op: 'gvar_imp', impIdx: internImpGvar(e.idx) });
        }
        return;
      case 'lit':
        switch (e.lit.tag) {
          case 'nothing':
            code.push({ op: 'nothing' });
            return;
          case 'bool':
          case 'str':
            code.push({ op: 'const', val: e.lit.val });
            return;
          case 'num': {
            const nv = e.lit.val;
            if (nv.tag === 'exact') {
              if (nv.den === 1n && nv.num >= -9000000000000000n && nv.num <= 9000000000000000n) {
                code.push({ op: 'const', val: Number(nv.num) || 0 });
              } else {
                code.push({ op: 'exact_lit', numStr: nv.num.toString(10), denStr: nv.den.toString(10), cacheIdx: nextLitIdx++ });
              }
            } else {
              code.push({ op: 'rough_lit', bits: nv.bits, cacheIdx: nextLitIdx++ });
            }
            return;
          }
        }
      case 'lam':
        code.push({ op: 'lam', proto: compileProto(e.params.length, e.body, undefined, true) });
        return;
      case 'meth-val': {
        const inner = unwrapMethValFn(e.fnBody);
        code.push({ op: 'meth', proto: compileProto(inner.params.length + 1, inner.body, undefined, true), arity: inner.params.length });
        return;
      }
      case 'rec-lam': {
        const protos = e.sigs.map((s, j) => compileProto(s.params.length, e.bodies[j], s.name, true));
        code.push({ op: 'rec_lam', protos, idx: e.idx });
        return;
      }
      case 'letrec': {
        const protos = e.sigs.map((s, j) => compileProto(s.params.length, e.bodies[j], s.name, true));
        code.push({ op: 'push_letrec', protos });
        emitExpr(e.body, code, inTailPos);
        code.push({ op: 'pop_env' });
        return;
      }
      case 'let': {
        let cur: Expr = e;
        let depth = 0;
        while (cur.tag === 'let') {
          emitExpr(cur.val, code, false);
          code.push({ op: 'push_let' });
          depth++;
          cur = unwrapErased(cur.body);
        }
        emitExpr(cur, code, inTailPos);
        for (let i = 0; i < depth; i++) {
          code.push({ op: 'pop_env' });
        }
        return;
      }
      case 'seq': {
        let cur: Expr = e;
        while (cur.tag === 'seq') {
          emitExpr(cur.first, code, false);
          code.push({ op: 'pop' });
          cur = unwrapErased(cur.second);
        }
        emitExpr(cur, code, inTailPos);
        return;
      }
      case 'if': {
        const endJmps: { op: 'jmp'; target: number }[] = [];
        const deferredElses: { jmpFalse: { op: 'jmp_false'; target: number }; elseExpr: Expr }[] = [];
        let cur: Expr = e;
        while (cur.tag === 'if') {
          emitExpr(cur.cond, code, false);
          const jmpFalse: { op: 'jmp_false'; target: number } = { op: 'jmp_false', target: 0 };
          code.push(jmpFalse);
          const uThen = unwrapErased(cur.thenBranch);
          const uElse = unwrapErased(cur.elseBranch);
          if (uThen.tag === 'if' && uElse.tag !== 'if') {
            deferredElses.push({ jmpFalse, elseExpr: uElse });
            cur = uThen;
          } else {
            emitExpr(cur.thenBranch, code, inTailPos);
            const jmpEnd: { op: 'jmp'; target: number } = { op: 'jmp', target: 0 };
            code.push(jmpEnd);
            endJmps.push(jmpEnd);
            jmpFalse.target = code.length;
            cur = uElse;
          }
        }
        emitExpr(cur, code, inTailPos);
        if (deferredElses.length > 0) {
          const tailEndJmp: { op: 'jmp'; target: number } = { op: 'jmp', target: 0 };
          code.push(tailEndJmp);
          endJmps.push(tailEndJmp);
          for (let i = deferredElses.length - 1; i >= 0; i--) {
            const de = deferredElses[i];
            de.jmpFalse.target = code.length;
            emitExpr(de.elseExpr, code, inTailPos);
            if (i > 0) {
              const ej: { op: 'jmp'; target: number } = { op: 'jmp', target: 0 };
              code.push(ej);
              endJmps.push(ej);
            }
          }
        }
        for (const j of endJmps) {
          j.target = code.length;
        }
        return;
      }
      case 'tuple':
        for (const el of e.elems) emitExpr(el, code, false);
        code.push({ op: 'tuple', count: e.elems.length });
        return;
      case 'tuple-get':
        emitExpr(e.tup, code, false);
        code.push({ op: 'tuple_get', idx: e.idx });
        return;
      case 'record':
        for (const f of e.fields) emitExpr(f.expr, code, false);
        code.push({ op: 'record', names: e.fields.map((f) => f.name) });
        return;
      case 'rec-extend':
        emitExpr(e.base, code, false);
        for (const f of e.updates) emitExpr(f.expr, code, false);
        code.push({
          op: 'rec_extend',
          names: e.updates.map((f) => f.name),
          locSpan: internLocSpan(e.loc),
        });
        return;
      case 'get-field':
        emitExpr(e.expr, code, false);
        code.push({ op: 'get_field', field: e.field, locSpan: internLocSpan(e.loc) });
        return;
      case 'get-field-direct':
        emitExpr(e.expr, code, false);
        code.push({ op: 'get_field_direct', field: e.field });
        return;
      case 'row-lit':
        for (const f of e.fields) emitExpr(f.expr, code, false);
        code.push({ op: 'row_lit', names: e.fields.map((f) => f.name) });
        return;
      case 'row-lit1':
        emitExpr(e.col, code, false);
        emitExpr(e.val, code, false);
        code.push({ op: 'row_op', kind: 'lit1', locSpan: -1 });
        return;
      case 'row-get':
        emitExpr(e.row, code, false);
        emitExpr(e.col, code, false);
        code.push({ op: 'row_op', kind: 'get', locSpan: internLocSpan(e.loc) });
        return;
      case 'row-has':
        emitExpr(e.row, code, false);
        emitExpr(e.col, code, false);
        code.push({ op: 'row_op', kind: 'has', locSpan: -1 });
        return;
      case 'row-col-count':
        emitExpr(e.row, code, false);
        code.push({ op: 'row_op', kind: 'col_count', locSpan: -1 });
        return;
      case 'row-col-name-n':
        emitExpr(e.row, code, false);
        emitExpr(e.idx, code, false);
        code.push({ op: 'row_op', kind: 'col_name_n', locSpan: internLocSpan(e.loc) });
        return;
      case 'table-lit':
        for (const r of e.rows) {
          for (const c of r) emitExpr(c, code, false);
        }
        code.push({ op: 'table_lit', cols: e.cols, rowCount: e.rows.length });
        return;
      case 'table-empty1':
        emitExpr(e.col, code, false);
        code.push({ op: 'table_op', kind: 'empty1', locSpan: -1 });
        return;
      case 'table-empty-from-row':
        emitExpr(e.row, code, false);
        code.push({ op: 'table_op', kind: 'empty_from_row', locSpan: -1 });
        return;
      case 'table-len':
        emitExpr(e.tbl, code, false);
        code.push({ op: 'table_op', kind: 'len', locSpan: -1 });
        return;
      case 'table-col-count':
        emitExpr(e.tbl, code, false);
        code.push({ op: 'table_op', kind: 'col_count', locSpan: -1 });
        return;
      case 'table-col-name-n':
        emitExpr(e.tbl, code, false);
        emitExpr(e.idx, code, false);
        code.push({ op: 'table_op', kind: 'col_name_n', locSpan: internLocSpan(e.loc) });
        return;
      case 'table-row-n':
        emitExpr(e.tbl, code, false);
        emitExpr(e.idx, code, false);
        code.push({ op: 'table_op', kind: 'row_n', locSpan: internLocSpan(e.loc) });
        return;
      case 'table-cell':
        emitExpr(e.tbl, code, false);
        emitExpr(e.rowIdx, code, false);
        emitExpr(e.col, code, false);
        code.push({ op: 'table_op', kind: 'cell', locSpan: internLocSpan(e.loc) });
        return;
      case 'table-cell-index':
        emitExpr(e.tbl, code, false);
        emitExpr(e.rowIdx, code, false);
        emitExpr(e.colIdx, code, false);
        code.push({ op: 'table_op', kind: 'cell_index', locSpan: internLocSpan(e.loc) });
        return;
      case 'table-row':
        emitExpr(e.tbl, code, false);
        for (const a of e.args) emitExpr(a, code, false);
        code.push({ op: 'table_row', count: e.args.length });
        return;
      case 'table-empty':
        emitExpr(e.tbl, code, false);
        code.push({ op: 'table_op', kind: 'empty', locSpan: -1 });
        return;
      case 'table-add-row':
        emitExpr(e.tbl, code, false);
        emitExpr(e.row, code, false);
        code.push({ op: 'table_op', kind: 'add_row', locSpan: -1 });
        return;
      case 'table-stack':
        emitExpr(e.t1, code, false);
        emitExpr(e.t2, code, false);
        code.push({ op: 'table_op', kind: 'stack', locSpan: -1 });
        return;
      case 'table-hconcat':
        emitExpr(e.t1, code, false);
        emitExpr(e.t2, code, false);
        code.push({ op: 'table_op', kind: 'hconcat', locSpan: -1 });
        return;
      case 'table-replace-col':
        emitExpr(e.tbl, code, false);
        emitExpr(e.col, code, false);
        emitExpr(e.valsTbl, code, false);
        code.push({ op: 'table_op', kind: 'replace_col', locSpan: -1 });
        return;
      case 'table-drop':
        emitExpr(e.tbl, code, false);
        emitExpr(e.col, code, false);
        code.push({ op: 'table_op', kind: 'drop', locSpan: -1 });
        return;
      case 'table-rename':
        emitExpr(e.tbl, code, false);
        emitExpr(e.oldCol, code, false);
        emitExpr(e.newCol, code, false);
        code.push({ op: 'table_op', kind: 'rename', locSpan: -1 });
        return;
      case 'table-select':
        emitExpr(e.tbl, code, false);
        for (const c of e.cols) emitExpr(c, code, false);
        code.push({ op: 'table_select', count: e.cols.length });
        return;
      case 'ref-val':
        code.push({ op: 'ref_op', kind: 'ref_val', locIdx: e.locIdx, locSpan: -1 });
        return;
      case 'alloc-ref':
        emitExpr(e.init, code, false);
        code.push({ op: 'ref_op', kind: 'alloc_ref', locIdx: 0, locSpan: -1 });
        return;
      case 'alloc-uninit':
        code.push({
          op: 'ref_op',
          kind: 'alloc_uninit',
          locIdx: 0,
          locSpan: -1,
          ...(e.name !== undefined ? { name: e.name } : {}),
        });
        return;
      case 'deref':
        emitExpr(e.refExpr, code, false);
        code.push({ op: 'ref_op', kind: 'deref', locIdx: 0, locSpan: internLocSpan(e.loc) });
        return;
      case 'set-ref':
        emitExpr(e.refExpr, code, false);
        emitExpr(e.val, code, false);
        code.push({ op: 'ref_op', kind: 'set_ref', locIdx: 0, locSpan: -1 });
        return;
      case 'arr-val':
        code.push({ op: 'arr_op', kind: 'arr_val', arg: e.locIdx, locSpan: -1 });
        return;
      case 'raw-array-lit':
        for (const el of e.elems) emitExpr(el, code, false);
        code.push({ op: 'arr_op', kind: 'lit', arg: e.elems.length, locSpan: -1 });
        return;
      case 'raw-array-of':
        emitExpr(e.init, code, false);
        emitExpr(e.count, code, false);
        code.push({ op: 'arr_op', kind: 'of', arg: 0, locSpan: internLocSpan(e.loc) });
        return;
      case 'raw-array-get':
        emitExpr(e.arr, code, false);
        emitExpr(e.idx, code, false);
        code.push({ op: 'arr_op', kind: 'get', arg: 0, locSpan: internLocSpan(e.loc) });
        return;
      case 'raw-array-set':
        emitExpr(e.arr, code, false);
        emitExpr(e.idx, code, false);
        emitExpr(e.val, code, false);
        code.push({ op: 'arr_op', kind: 'set', arg: 0, locSpan: internLocSpan(e.loc) });
        return;
      case 'raw-array-len':
        emitExpr(e.arr, code, false);
        code.push({ op: 'arr_op', kind: 'len', arg: 0, locSpan: -1 });
        return;
      case 'adt-ctor': {
        for (const a of e.args) emitExpr(a, code, false);
        const isSing = Boolean(e.args.length === 0 && allAdts[e.adtId]?.variants[e.varIdx]?.isSingleton);
        code.push({
          op: 'adt_ctor',
          adtRef: resolveAdtRef(e.adtId),
          varIdx: e.varIdx,
          arity: e.args.length,
          isSingleton: isSing,
        });
        return;
      }
      case 'is-adt':
        emitExpr(e.expr, code, false);
        code.push({ op: 'is_adt', adtRef: resolveAdtRef(e.adtId) });
        return;
      case 'is-variant':
        emitExpr(e.expr, code, false);
        code.push({ op: 'is_variant', adtRef: resolveAdtRef(e.adtId), varIdx: e.varIdx });
        return;
      case 'as-tag': {
        emitExpr(e.scrut, code, false);
        const adtRef = e.groundTag.kind === 'adt0' ? resolveAdtRef(e.groundTag.adtId) : undefined;
        const jmpElse: VmInstr = { op: 'as_tag_or_jmp', groundKind: e.groundTag.kind, adtRef, target: 0 };
        code.push(jmpElse);
        const jmpEnd: VmInstr = { op: 'jmp', target: 0 };
        code.push(jmpEnd);
        jmpElse.target = code.length;
        emitExpr(e.elseBranch, code, inTailPos);
        jmpEnd.target = code.length;
        return;
      }
      case 'cases': {
        emitExpr(e.scrut, code, false);
        const entries: CasesEntry[] = [];
        const disp: VmInstr = { op: 'cases_dispatch', entries, defaultPc: 0, locSpan: internLocSpan(e.loc) };
        code.push(disp);
        const endJmps: { op: 'jmp'; target: number }[] = [];
        for (const br of e.branches) {
          const fCount = allAdts[e.adtId].variants[br.varIdx].fields.length;
          entries.push({ varIdx: br.varIdx, fieldCount: fCount, targetPc: code.length });
          emitExpr(br.body, code, inTailPos);
          code.push({ op: 'pop_env' });
          const j: { op: 'jmp'; target: number } = { op: 'jmp', target: 0 };
          code.push(j);
          endJmps.push(j);
        }
        disp.defaultPc = code.length;
        if (e.elseBranch !== undefined) {
          emitExpr(e.elseBranch, code, inTailPos);
        } else {
          code.push({ op: 'const', val: 'cases: unmatched variant' });
          code.push({ op: 'raise', locSpan: internLocSpan(e.loc) });
        }
        for (const j of endJmps) {
          j.target = code.length;
        }
        return;
      }
      case 'prim': {
        if (e.args.length === 2 && e.args[0].tag === 'prim') {
          const frames: Extract<Expr, { tag: 'prim' }>[] = [];
          let cur: Expr = e;
          while (cur.tag === 'prim' && cur.args.length === 2) {
            frames.push(cur);
            cur = cur.args[0];
          }
          emitExpr(cur, code, false);
          for (let i = frames.length - 1; i >= 0; i--) {
            const f = frames[i];
            emitExpr(f.args[1], code, false);
            code.push({ op: 'prim', prim: f.prim, arity: 2, locSpan: internLocSpan(f.loc) });
          }
          return;
        }
        for (const a of e.args) emitExpr(a, code, false);
        code.push({ op: 'prim', prim: e.prim, arity: e.args.length, locSpan: internLocSpan(e.loc) });
        return;
      }
      case 'eq-step':
        for (const a of e.args) emitExpr(a, code, false);
        code.push({
          op: 'eq_step',
          sRef: resolveAdtRef(e.eqStepAdtId),
          rRef: resolveAdtRef(e.eqResAdtId),
          locSpan: internLocSpan(e.loc),
        });
        return;
      case 'app':
        emitExpr(e.fn, code, false);
        for (const a of e.args) emitExpr(a, code, false);
        code.push({ op: inTailPos ? 'tail_call' : 'call', arity: e.args.length, locSpan: internLocSpan(e.loc) });
        return;
      case 'try-catch':
        code.push({
          op: 'try_catch',
          bodyProto: compileProto(0, e.body),
          handlerProto: compileProto(0, e.handler),
        });
        return;
      case 'raise':
        emitExpr(e.expr, code, false);
        code.push({ op: 'raise', locSpan: internLocSpan(e.loc) });
        return;
      case 'unverified-cast':
        if (e.cond.tag === 'lit' && e.cond.lit.tag === 'bool' && e.cond.lit.val === true) {
          emitExpr(e.val, code, inTailPos);
          return;
        }
        emitExpr(e.val, code, false);
        code.push({ op: 'push_let' });
        emitExpr(e.cond, code, false);
        code.push({ op: 'refine_check', label: e.label, locSpan: internLocSpan(e.loc) });
        return;
    }
  }

  type ClosedValSpec =
    | { readonly kind: 'lam'; readonly proto: VmProto }
    | { readonly kind: 'meth'; readonly proto: VmProto; readonly arity: number }
    | { readonly kind: 'rec_lam'; readonly protos: readonly VmProto[]; readonly idx: number }
    | { readonly kind: 'adt_sing'; readonly adtRef: AdtRef; readonly varIdx: number }
    | { readonly kind: 'adt0'; readonly adtRef: AdtRef; readonly varIdx: number }
    | { readonly kind: 'nothing' }
    | { readonly kind: 'const'; readonly val: any }
    | { readonly kind: 'exact_lit'; readonly numStr: string; readonly denStr: string }
    | { readonly kind: 'rough_lit'; readonly bits: bigint };

  function compileClosedSpec(rawExpr: Expr, name?: string): ClosedValSpec {
    const u = unwrapErased(rawExpr);
    switch (u.tag) {
      case 'lam':
        return { kind: 'lam', proto: compileProto(u.params.length, u.body, name, true) };
      case 'meth-val': {
        const inner = unwrapMethValFn(u.fnBody);
        return { kind: 'meth', proto: compileProto(inner.params.length + 1, inner.body, name, true), arity: inner.params.length };
      }
      case 'rec-lam':
        return {
          kind: 'rec_lam',
          protos: u.sigs.map((s, j) => compileProto(s.params.length, u.bodies[j], s.name ?? name, true)),
          idx: u.idx,
        };
      case 'adt-ctor': {
        const ref = resolveAdtRef(u.adtId);
        const isSing = Boolean(allAdts[u.adtId]?.variants[u.varIdx]?.isSingleton);
        return isSing ? { kind: 'adt_sing', adtRef: ref, varIdx: u.varIdx } : { kind: 'adt0', adtRef: ref, varIdx: u.varIdx };
      }
      case 'lit':
        switch (u.lit.tag) {
          case 'nothing':
            return { kind: 'nothing' };
          case 'bool':
          case 'str':
            return { kind: 'const', val: u.lit.val };
          case 'num':
            return u.lit.val.tag === 'exact'
              ? { kind: 'exact_lit', numStr: u.lit.val.num.toString(10), denStr: u.lit.val.den.toString(10) }
              : { kind: 'rough_lit', bits: u.lit.val.bits };
        }
      default:
        throw new Error(`Unexpected non-value expression in fun-group: ${u.tag}`);
    }
  }

  function materializeClosedSpec(modInst: VmModuleInstance, spec: ClosedValSpec): any {
    const rt = modInst.rt;
    switch (spec.kind) {
      case 'lam':
        return makeClosure(modInst, spec.proto, []);
      case 'meth':
        return rt.mkMeth(makeClosure(modInst, spec.proto, []), spec.arity);
      case 'rec_lam':
        return makeRecGroup(modInst, spec.protos, [])[spec.idx];
      case 'adt_sing':
        return rt.singletons[resolveRuntimeAdt(modInst, spec.adtRef)][spec.varIdx];
      case 'adt0':
        return rt.mkAdt(resolveRuntimeAdt(modInst, spec.adtRef), spec.varIdx, [], rt.adts);
      case 'nothing':
        return rt.NOTHING;
      case 'const':
        return spec.val;
      case 'exact_lit':
        return rt.exactLit(spec.numStr, spec.denStr);
      case 'rough_lit':
        return rt.roughLit(spec.bits);
    }
  }

  interface FunSlotSpec {
    readonly localIdx: number;
    readonly name?: string;
    readonly spec: ClosedValSpec;
  }
  interface ValSlotSpec {
    readonly localIdx: number;
    readonly proto: VmProto;
  }

  const funSpecs: FunSlotSpec[] = [];
  const valSpecs: ValSlotSpec[] = [];
  let curDefIdx = unit.baseDefs;

  for (const decl of unit.decls) {
    if (decl.tag === 'fun-group') {
      for (const d of decl.defs) {
        const localIdx = curDefIdx++ - unit.baseDefs;
        funSpecs.push({ localIdx, name: d.name, spec: compileClosedSpec(d.body, d.name) });
      }
    } else {
      const localIdx = curDefIdx++ - unit.baseDefs;
      valSpecs.push({ localIdx, proto: compileProto(0, decl.init, decl.name) });
    }
  }

  const numOwnDefs = curDefIdx - unit.baseDefs;
  const mainProto = unit.main !== undefined ? compileProto(0, unit.main, '$main') : undefined;
  const totalLits = nextLitIdx;
  const packedSpans = locSpans.join(';');
  const eqHookSpecs: { readonly adtOffset: number; readonly isLocal: boolean; readonly slotIdx: number }[] = [];
  for (let i = 0; i < unit.adts.length; i++) {
    const h = unit.adts[i].equalsHook;
    if (h !== undefined) {
      if (h.defIdx >= unit.baseDefs) {
        eqHookSpecs.push({ adtOffset: i, isLocal: true, slotIdx: h.defIdx - unit.baseDefs });
      } else {
        eqHookSpecs.push({ adtOffset: i, isLocal: false, slotIdx: internImpGvar(h.defIdx) });
      }
    }
  }

  const meta: JsUnitLinkMeta = {
    defaultUri: unit.name,
    baseDefs: unit.baseDefs,
    numDefs: numOwnDefs,
    baseAdts: unit.baseAdts,
    numAdts: unit.adts.length,
    importGvars,
    importAdts,
  };

  const factory: any = function $vmUnitFactory(rt: any, link?: JsModuleLinkInput) {
    const uri = (link && link.uri) || unit.name;
    const imps = (link && link.imps) || [];
    const impAdts = (link && link.impAdts) || [];
    const adtBase = unit.adts.length > 0 ? rt.allocAdts(unitAdtMetaJson) : rt.adts.length;
    const files = locFiles.map((f, idx) => (idx === 0 && f === '$__OWN_URI__' ? uri : f));
    const baseLoc = locSpans.length > 0 ? rt.regLocs(files, packedSpans) : 0;
    const defs = new Array(numOwnDefs);
    const modInst: VmModuleInstance = {
      rt,
      uri,
      defs,
      imps,
      impAdts,
      adtBase,
      baseLoc,
      litCache: new Array(totalLits),
    };

    const valSlots = valSpecs.map((vs) => vs.localIdx);
    const valFns = valSpecs.map((vs) => () => {
      const v = makeClosure(modInst, vs.proto, [])();
      const cname = cleanVmName(vs.proto.name);
      if (cname && typeof v === 'function' && !v.$name) v.$name = cname;
      return v;
    });
    const mainFn = mainProto !== undefined ? () => makeClosure(modInst, mainProto, [])() : null;

    let inited = false;
    const modEntry: any = function $vm_mod_entry() {
      if (!inited) {
        inited = true;
        for (const fs of funSpecs) {
          const val = materializeClosedSpec(modInst, fs.spec);
          const cname = cleanVmName(fs.name);
          if (cname && typeof val === 'function' && !val.$name) {
            val.$name = cname;
          }
          defs[fs.localIdx] = val;
        }
        for (const hs of eqHookSpecs) {
          const fnVal = hs.isLocal ? defs[hs.slotIdx] : imps[hs.slotIdx][0][imps[hs.slotIdx][1]];
          rt.regAdtEqualsHook(adtBase + hs.adtOffset, fnVal);
        }
        if (unit.jsAdtHooks !== undefined) {
          for (const h of unit.jsAdtHooks) {
            rt.regAdtHook(adtBase + h.adtOffset, h.hook, defs[h.defOffset]);
          }
        }
      }
      if (valFns.length > 0) {
        return rt.runModInit(valSlots, valFns, defs, mainFn);
      }
      return mainFn !== null ? mainFn() : rt.NOTHING;
    };
    modEntry.$defs = defs;
    modEntry.$adtBase = adtBase;
    return modEntry;
  };
  factory.$linkMeta = meta;
  return { factory, meta };
}

export function compileVmDAGFactories(dag: CoreModuleDAG): ((rt: any, link?: JsModuleLinkInput) => any)[] {
  const accAdts: AdtDecl[] = [];
  const factories: ((rt: any, link?: JsModuleLinkInput) => any)[] = [];
  for (const m of dag.modules) {
    factories.push(compileVmModuleUnit(m, accAdts).factory);
    for (const a of m.adts) accAdts.push(a);
  }
  factories.push(compileVmModuleUnit(dag.leaf, accAdts).factory);
  return factories;
}

export function compileVmProgramFactory(prog: CoreProgram): (rt: any) => any {
  const unit: CoreModuleUnit = {
    name: 'program',
    baseAdts: 0,
    baseDefs: 0,
    adts: prog.adts,
    decls: prog.defs.length > 0 ? [{ tag: 'fun-group', defs: prog.defs }] : [],
    main: prog.main,
    mainTy: prog.mainTy,
  };
  const compiled = compileVmModuleUnit(unit, []);
  return (rt: any) => instantiateLinkedFactories([compiled.factory], rt)[0];
}

export function instantiateVmDAG(dag: CoreModuleDAG, rt: any): any[] {
  const factories = compileVmDAGFactories(dag);
  return instantiateLinkedFactories(factories, rt);
}
