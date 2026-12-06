import { AdtDecl, CoreProgram, Expr, FixSig, NumVal, PrimName } from './ir';

const PAUSABLE_PRIMS: ReadonlySet<PrimName> = new Set<PrimName>([
  'io-input',
  'io-prompt',
  'host-image-url',
  'host-image-file',
  'host-save-image',
  'host-render-image',
  'host-reactor-open',
  'host-reactor-step',
]);

export interface CodegenOptions {
  readonly exportVar?: string;
}

type Stmt =
  | { readonly tag: 'assign'; readonly lhs: string; readonly rhs: string }
  | { readonly tag: 'letrec-init'; readonly slots: readonly string[]; readonly factoryCall: string }
  | { readonly tag: 'call'; readonly lhs: string; readonly callExpr: string; readonly resumePc: number }
  | { readonly tag: 'branch'; readonly cond: string; readonly thenPc: number; readonly elsePc: number }
  | { readonly tag: 'cases-switch'; readonly scrutVar: string; readonly cases: readonly { readonly varIdx: number; readonly pc: number }[]; readonly defaultPc: number }
  | { readonly tag: 'jump'; readonly pc: number }
  | { readonly tag: 'inline-if'; readonly cond: string; readonly thenStmts: readonly Stmt[]; readonly elseStmts: readonly Stmt[] }
  | { readonly tag: 'inline-cases'; readonly scrutVar: string; readonly cases: readonly { readonly varIdx: number; readonly stmts: readonly Stmt[] }[]; readonly defaultStmts: readonly Stmt[] }
  | { readonly tag: 'raise'; readonly valAtom: string }
  | { readonly tag: 'ret'; readonly expr: string };

function escapeJsString(s: string): string {
  return JSON.stringify(s)
    .replace(/\u2028/g, '\\u2028')
    .replace(/\u2029/g, '\\u2029');
}

function canSuspend(e: Expr): boolean {
  switch (e.tag) {
    case 'bvar':
    case 'gvar':
    case 'lit':
    case 'lam':
    case 'rec-lam':
    case 'meth-val':
    case 'ref-val':
    case 'arr-val':
    case 'alloc-uninit':
      return false;
    case 'ty-lam':
    case 'key-lam':
    case 'row-lam':
      return canSuspend(e.body);
    case 'sub':
    case 'ty-app':
    case 'key-app':
    case 'row-app':
    case 'fold':
    case 'unfold':
    case 'get-field':
    case 'is-adt':
    case 'is-variant':
    case 'raise':
      return canSuspend(e.expr);
    case 'tuple':
      return e.elems.some(canSuspend);
    case 'tuple-get':
      return canSuspend(e.tup);
    case 'record':
      return e.fields.some((f) => canSuspend(f.expr));
    case 'rec-extend':
      return canSuspend(e.base) || e.updates.some((f) => canSuspend(f.expr));
    case 'row-lit':
      return e.fields.some((f) => canSuspend(f.expr));
    case 'row-lit1':
      return canSuspend(e.col) || canSuspend(e.val);
    case 'row-get':
    case 'row-has':
      return canSuspend(e.row) || canSuspend(e.col);
    case 'row-col-count':
      return canSuspend(e.row);
    case 'row-col-name-n':
      return canSuspend(e.row) || canSuspend(e.idx);
    case 'table-lit':
      return e.rows.some((r) => r.some(canSuspend));
    case 'table-empty1':
      return canSuspend(e.col);
    case 'table-empty-from-row':
      return canSuspend(e.row);
    case 'table-len':
    case 'table-col-count':
    case 'table-empty':
      return canSuspend(e.tbl);
    case 'table-col-name-n':
    case 'table-row-n':
      return canSuspend(e.tbl) || canSuspend(e.idx);
    case 'table-cell':
      return canSuspend(e.tbl) || canSuspend(e.rowIdx) || canSuspend(e.col);
    case 'table-cell-index':
      return canSuspend(e.tbl) || canSuspend(e.rowIdx) || canSuspend(e.colIdx);
    case 'table-row':
      return canSuspend(e.tbl) || e.args.some(canSuspend);
    case 'table-add-row':
      return canSuspend(e.tbl) || canSuspend(e.row);
    case 'table-stack':
    case 'table-hconcat':
      return canSuspend(e.t1) || canSuspend(e.t2);
    case 'table-replace-col':
      return canSuspend(e.tbl) || canSuspend(e.col) || canSuspend(e.valsTbl);
    case 'table-drop':
      return canSuspend(e.tbl) || canSuspend(e.col);
    case 'table-rename':
      return canSuspend(e.tbl) || canSuspend(e.oldCol) || canSuspend(e.newCol);
    case 'table-select':
      return canSuspend(e.tbl) || e.cols.some(canSuspend);
    case 'alloc-ref':
      return canSuspend(e.init);
    case 'deref':
      return canSuspend(e.refExpr);
    case 'set-ref':
      return canSuspend(e.refExpr) || canSuspend(e.val);
    case 'raw-array-lit':
      return e.elems.some(canSuspend);
    case 'raw-array-of':
      return canSuspend(e.init) || canSuspend(e.count);
    case 'raw-array-get':
      return canSuspend(e.arr) || canSuspend(e.idx);
    case 'raw-array-set':
      return canSuspend(e.arr) || canSuspend(e.idx) || canSuspend(e.val);
    case 'raw-array-len':
      return canSuspend(e.arr);
    case 'adt-ctor':
      return e.args.some(canSuspend);
    case 'cases':
      return (
        canSuspend(e.scrut) ||
        e.branches.some((b) => canSuspend(b.body)) ||
        (e.elseBranch !== undefined && canSuspend(e.elseBranch))
      );
    case 'let':
      return canSuspend(e.val) || canSuspend(e.body);
    case 'letrec':
      return canSuspend(e.body);
    case 'seq':
      return canSuspend(e.first) || canSuspend(e.second);
    case 'if':
      return canSuspend(e.cond) || canSuspend(e.thenBranch) || canSuspend(e.elseBranch);
    case 'prim':
      return PAUSABLE_PRIMS.has(e.prim) || e.args.some(canSuspend);
    case 'app':
      return true;
  }
}

function collectFreeBvars(e: Expr, depth: number, adts: readonly AdtDecl[], out: Set<number>): void {
  switch (e.tag) {
    case 'bvar':
      if (e.idx >= depth) {
        out.add(e.idx - depth);
      }
      break;
    case 'gvar':
    case 'lit':
    case 'ref-val':
    case 'arr-val':
    case 'alloc-uninit':
      break;
    case 'ty-lam':
    case 'key-lam':
    case 'row-lam':
      collectFreeBvars(e.body, depth, adts, out);
      break;
    case 'sub':
    case 'ty-app':
    case 'key-app':
    case 'row-app':
    case 'fold':
    case 'unfold':
    case 'get-field':
    case 'is-adt':
    case 'is-variant':
    case 'raise':
      collectFreeBvars(e.expr, depth, adts, out);
      break;
    case 'tuple':
      for (const el of e.elems) collectFreeBvars(el, depth, adts, out);
      break;
    case 'tuple-get':
      collectFreeBvars(e.tup, depth, adts, out);
      break;
    case 'record':
    case 'row-lit':
      for (const f of e.fields) collectFreeBvars(f.expr, depth, adts, out);
      break;
    case 'rec-extend':
      collectFreeBvars(e.base, depth, adts, out);
      for (const f of e.updates) collectFreeBvars(f.expr, depth, adts, out);
      break;
    case 'row-lit1':
      collectFreeBvars(e.col, depth, adts, out);
      collectFreeBvars(e.val, depth, adts, out);
      break;
    case 'row-get':
    case 'row-has':
      collectFreeBvars(e.row, depth, adts, out);
      collectFreeBvars(e.col, depth, adts, out);
      break;
    case 'row-col-count':
    case 'table-empty-from-row':
      collectFreeBvars(e.row, depth, adts, out);
      break;
    case 'row-col-name-n':
      collectFreeBvars(e.row, depth, adts, out);
      collectFreeBvars(e.idx, depth, adts, out);
      break;
    case 'table-lit':
      for (const r of e.rows) {
        for (const c of r) collectFreeBvars(c, depth, adts, out);
      }
      break;
    case 'table-empty1':
      collectFreeBvars(e.col, depth, adts, out);
      break;
    case 'table-len':
    case 'table-col-count':
    case 'table-empty':
      collectFreeBvars(e.tbl, depth, adts, out);
      break;
    case 'table-col-name-n':
    case 'table-row-n':
      collectFreeBvars(e.tbl, depth, adts, out);
      collectFreeBvars(e.idx, depth, adts, out);
      break;
    case 'table-cell':
      collectFreeBvars(e.tbl, depth, adts, out);
      collectFreeBvars(e.rowIdx, depth, adts, out);
      collectFreeBvars(e.col, depth, adts, out);
      break;
    case 'table-cell-index':
      collectFreeBvars(e.tbl, depth, adts, out);
      collectFreeBvars(e.rowIdx, depth, adts, out);
      collectFreeBvars(e.colIdx, depth, adts, out);
      break;
    case 'table-row':
      collectFreeBvars(e.tbl, depth, adts, out);
      for (const a of e.args) collectFreeBvars(a, depth, adts, out);
      break;
    case 'table-add-row':
      collectFreeBvars(e.tbl, depth, adts, out);
      collectFreeBvars(e.row, depth, adts, out);
      break;
    case 'table-stack':
    case 'table-hconcat':
      collectFreeBvars(e.t1, depth, adts, out);
      collectFreeBvars(e.t2, depth, adts, out);
      break;
    case 'table-replace-col':
      collectFreeBvars(e.tbl, depth, adts, out);
      collectFreeBvars(e.col, depth, adts, out);
      collectFreeBvars(e.valsTbl, depth, adts, out);
      break;
    case 'table-drop':
      collectFreeBvars(e.tbl, depth, adts, out);
      collectFreeBvars(e.col, depth, adts, out);
      break;
    case 'table-rename':
      collectFreeBvars(e.tbl, depth, adts, out);
      collectFreeBvars(e.oldCol, depth, adts, out);
      collectFreeBvars(e.newCol, depth, adts, out);
      break;
    case 'table-select':
      collectFreeBvars(e.tbl, depth, adts, out);
      for (const c of e.cols) collectFreeBvars(c, depth, adts, out);
      break;
    case 'alloc-ref':
      collectFreeBvars(e.init, depth, adts, out);
      break;
    case 'deref':
      collectFreeBvars(e.refExpr, depth, adts, out);
      break;
    case 'set-ref':
      collectFreeBvars(e.refExpr, depth, adts, out);
      collectFreeBvars(e.val, depth, adts, out);
      break;
    case 'raw-array-lit':
      for (const el of e.elems) collectFreeBvars(el, depth, adts, out);
      break;
    case 'raw-array-of':
      collectFreeBvars(e.init, depth, adts, out);
      collectFreeBvars(e.count, depth, adts, out);
      break;
    case 'raw-array-get':
      collectFreeBvars(e.arr, depth, adts, out);
      collectFreeBvars(e.idx, depth, adts, out);
      break;
    case 'raw-array-set':
      collectFreeBvars(e.arr, depth, adts, out);
      collectFreeBvars(e.idx, depth, adts, out);
      collectFreeBvars(e.val, depth, adts, out);
      break;
    case 'raw-array-len':
      collectFreeBvars(e.arr, depth, adts, out);
      break;
    case 'adt-ctor':
      for (const a of e.args) collectFreeBvars(a, depth, adts, out);
      break;
    case 'cases':
      collectFreeBvars(e.scrut, depth, adts, out);
      for (const br of e.branches) {
        const fCount = adts[e.adtId].variants[br.varIdx].fields.length;
        collectFreeBvars(br.body, depth + fCount, adts, out);
      }
      if (e.elseBranch) {
        collectFreeBvars(e.elseBranch, depth, adts, out);
      }
      break;
    case 'seq':
      collectFreeBvars(e.first, depth, adts, out);
      collectFreeBvars(e.second, depth, adts, out);
      break;
    case 'if':
      collectFreeBvars(e.cond, depth, adts, out);
      collectFreeBvars(e.thenBranch, depth, adts, out);
      collectFreeBvars(e.elseBranch, depth, adts, out);
      break;
    case 'prim':
      for (const a of e.args) collectFreeBvars(a, depth, adts, out);
      break;
    case 'app':
      collectFreeBvars(e.fn, depth, adts, out);
      for (const a of e.args) collectFreeBvars(a, depth, adts, out);
      break;
    case 'let':
      collectFreeBvars(e.val, depth, adts, out);
      collectFreeBvars(e.body, depth + 1, adts, out);
      break;
    case 'lam':
      collectFreeBvars(e.body, depth + e.params.length, adts, out);
      break;
    case 'meth-val':
      collectFreeBvars(e.body, depth + e.params.length + 1, adts, out);
      break;
    case 'rec-lam': {
      const k = e.sigs.length;
      for (let j = 0; j < k; j++) {
        collectFreeBvars(e.bodies[j], depth + e.sigs[j].params.length + k, adts, out);
      }
      break;
    }
    case 'letrec': {
      const k = e.sigs.length;
      for (let j = 0; j < k; j++) {
        collectFreeBvars(e.bodies[j], depth + e.sigs[j].params.length + k, adts, out);
      }
      collectFreeBvars(e.body, depth + k, adts, out);
      break;
    }
  }
}

export function compileProgramToJS(program: CoreProgram, _opts?: CodegenOptions): string {
  const hoistedDecls: string[] = [];
  const litInits: string[] = [];
  const litMap = new Map<string, string>();
  let nextFnId = 0;
  let nextLitId = 0;
  const adts = program.adts;

  function internNumLit(nv: NumVal): string {
    if (
      nv.tag === 'exact' &&
      nv.den === 1n &&
      nv.num >= -9000000000000000n &&
      nv.num <= 9000000000000000n
    ) {
      return nv.num === 0n ? '0' : nv.num.toString(10);
    }
    const key = nv.tag === 'exact' ? `E:${nv.num}:${nv.den}` : `R:${nv.bits}`;
    const existing = litMap.get(key);
    if (existing !== undefined) return existing;
    const varName = `$lit${nextLitId++}`;
    litMap.set(key, varName);
    if (nv.tag === 'exact') {
      litInits.push(`const ${varName} = $rt.exactLit(${escapeJsString(nv.num.toString(10))}, ${escapeJsString(nv.den.toString(10))});`);
    } else {
      litInits.push(`const ${varName} = $rt.roughLit(${nv.bits.toString(10)}n);`);
    }
    return varName;
  }

  function buildFunctionUnit(
    baseName: string,
    paramCount: number,
    body: Expr,
    baseEnv: readonly string[]
  ): { entryName: string; resumeName: string; code: string } {
    const entryName = baseName;
    const resumeName = `${baseName}_r`;
    const execName = `${baseName}_e`;

    let localCount = paramCount;
    const allocLocal = (): string => `l${localCount++}`;

    const paramVars: string[] = [];
    for (let i = 0; i < paramCount; i++) {
      paramVars.push(`l${i}`);
    }
    const fullEnv = [...paramVars, ...baseEnv];

    const blocks: Stmt[][] = [[]];
    let curBlock = 0;
    let hasCalls = false;
    let hasJumps = false;

    function newBlock(): number {
      const idx = blocks.length;
      blocks.push([]);
      return idx;
    }

    function emitTo(target: Stmt[], s: Stmt): void {
      target.push(s);
    }

    function lowerInto(e: Expr, env: readonly string[], inlineBuf?: Stmt[]): string {
      const push = (s: Stmt): void => {
        if (inlineBuf !== undefined) {
          emitTo(inlineBuf, s);
        } else {
          blocks[curBlock].push(s);
        }
      };

      switch (e.tag) {
        case 'sub':
        case 'ty-app':
        case 'key-app':
        case 'row-app':
        case 'fold':
        case 'unfold':
          return lowerInto(e.expr, env, inlineBuf);
        case 'ty-lam':
        case 'key-lam':
        case 'row-lam':
          return lowerInto(e.body, env, inlineBuf);
        case 'bvar':
          return env[e.idx];
        case 'gvar':
          return `$defs[${e.idx}]`;
        case 'lit': {
          switch (e.lit.tag) {
            case 'nothing':
              return '$NOTHING';
            case 'bool':
              return e.lit.val ? 'true' : 'false';
            case 'str':
              return escapeJsString(e.lit.val);
            case 'num':
              return internNumLit(e.lit.val);
          }
        }
        case 'lam': {
          const factoryExpr = compileLamFactory(e.params.length, e.body, env);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: factoryExpr });
          return slot;
        }
        case 'meth-val': {
          const factoryExpr = compileMethFactory(e.params.length, e.body, env);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: factoryExpr });
          return slot;
        }
        case 'rec-lam': {
          const groupExpr = compileRecGroupFactory(e.sigs, e.bodies, env);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `${groupExpr}[${e.idx}]` });
          return slot;
        }
        case 'letrec': {
          const k = e.sigs.length;
          const groupExpr = compileRecGroupFactory(e.sigs, e.bodies, env);
          const fnSlots: string[] = [];
          for (let j = 0; j < k; j++) {
            fnSlots.push(allocLocal());
          }
          push({ tag: 'letrec-init', slots: fnSlots, factoryCall: groupExpr });
          return lowerInto(e.body, [...fnSlots, ...env], inlineBuf);
        }
        case 'tuple': {
          const elemAtoms = e.elems.map((el) => lowerInto(el, env, inlineBuf));
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkTuple([${elemAtoms.join(', ')}])` });
          return slot;
        }
        case 'tuple-get': {
          const tupAtom = lowerInto(e.tup, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `${tupAtom}.elems[${e.idx}]` });
          return slot;
        }
        case 'record': {
          const fieldPairs = e.fields.map((f) => {
            const fAtom = lowerInto(f.expr, env, inlineBuf);
            return `[${escapeJsString(f.name)}, ${fAtom}]`;
          });
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkRecord([${fieldPairs.join(', ')}])` });
          return slot;
        }
        case 'rec-extend': {
          const baseAtom = lowerInto(e.base, env, inlineBuf);
          const updatePairs = e.updates.map((f) => {
            const fAtom = lowerInto(f.expr, env, inlineBuf);
            return `[${escapeJsString(f.name)}, ${fAtom}]`;
          });
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.recExtend(${baseAtom}, [${updatePairs.join(', ')}])` });
          return slot;
        }
        case 'get-field': {
          const objAtom = lowerInto(e.expr, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.getField(${objAtom}, ${escapeJsString(e.field)})` });
          return slot;
        }
        case 'row-lit': {
          const fieldPairs = e.fields.map((f) => {
            const fAtom = lowerInto(f.expr, env, inlineBuf);
            return `[${escapeJsString(f.name)}, ${fAtom}]`;
          });
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkRow([${fieldPairs.join(', ')}])` });
          return slot;
        }
        case 'row-lit1': {
          const colAtom = lowerInto(e.col, env, inlineBuf);
          const valAtom = lowerInto(e.val, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkRow1(${colAtom}, ${valAtom})` });
          return slot;
        }
        case 'row-get': {
          const rowAtom = lowerInto(e.row, env, inlineBuf);
          const colAtom = lowerInto(e.col, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rowGet(${rowAtom}, ${colAtom})` });
          return slot;
        }
        case 'row-has': {
          const rowAtom = lowerInto(e.row, env, inlineBuf);
          const colAtom = lowerInto(e.col, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rowHas(${rowAtom}, ${colAtom})` });
          return slot;
        }
        case 'row-col-count': {
          const rowAtom = lowerInto(e.row, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rowColCount(${rowAtom})` });
          return slot;
        }
        case 'row-col-name-n': {
          const rowAtom = lowerInto(e.row, env, inlineBuf);
          const idxAtom = lowerInto(e.idx, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rowColNameN(${rowAtom}, ${idxAtom})` });
          return slot;
        }
        case 'table-lit': {
          const colJs = `[${e.cols.map(escapeJsString).join(', ')}]`;
          const rowArrays = e.rows.map((r) => {
            const cellAtoms = r.map((c) => lowerInto(c, env, inlineBuf));
            return `[${cellAtoms.join(', ')}]`;
          });
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkTable(${colJs}, [${rowArrays.join(', ')}])` });
          return slot;
        }
        case 'table-empty1': {
          const colAtom = lowerInto(e.col, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableEmpty1(${colAtom})` });
          return slot;
        }
        case 'table-empty-from-row': {
          const rowAtom = lowerInto(e.row, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableEmptyFromRow(${rowAtom})` });
          return slot;
        }
        case 'table-len': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableLen(${tblAtom})` });
          return slot;
        }
        case 'table-col-count': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableColCount(${tblAtom})` });
          return slot;
        }
        case 'table-col-name-n': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const idxAtom = lowerInto(e.idx, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableColNameN(${tblAtom}, ${idxAtom})` });
          return slot;
        }
        case 'table-row-n': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const idxAtom = lowerInto(e.idx, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableRowN(${tblAtom}, ${idxAtom})` });
          return slot;
        }
        case 'table-cell': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const rIdxAtom = lowerInto(e.rowIdx, env, inlineBuf);
          const colAtom = lowerInto(e.col, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableCell(${tblAtom}, ${rIdxAtom}, ${colAtom})` });
          return slot;
        }
        case 'table-cell-index': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const rIdxAtom = lowerInto(e.rowIdx, env, inlineBuf);
          const cIdxAtom = lowerInto(e.colIdx, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableCellIndex(${tblAtom}, ${rIdxAtom}, ${cIdxAtom})` });
          return slot;
        }
        case 'table-row': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const argAtoms = e.args.map((a) => lowerInto(a, env, inlineBuf));
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableRow(${tblAtom}, [${argAtoms.join(', ')}])` });
          return slot;
        }
        case 'table-empty': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableEmpty(${tblAtom})` });
          return slot;
        }
        case 'table-add-row': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const rowAtom = lowerInto(e.row, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableAddRow(${tblAtom}, ${rowAtom})` });
          return slot;
        }
        case 'table-stack': {
          const t1Atom = lowerInto(e.t1, env, inlineBuf);
          const t2Atom = lowerInto(e.t2, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableStack(${t1Atom}, ${t2Atom})` });
          return slot;
        }
        case 'table-hconcat': {
          const t1Atom = lowerInto(e.t1, env, inlineBuf);
          const t2Atom = lowerInto(e.t2, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableHConcat(${t1Atom}, ${t2Atom})` });
          return slot;
        }
        case 'table-replace-col': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const colAtom = lowerInto(e.col, env, inlineBuf);
          const vtAtom = lowerInto(e.valsTbl, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableReplaceCol(${tblAtom}, ${colAtom}, ${vtAtom})` });
          return slot;
        }
        case 'table-drop': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const colAtom = lowerInto(e.col, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableDrop(${tblAtom}, ${colAtom})` });
          return slot;
        }
        case 'table-rename': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const oldAtom = lowerInto(e.oldCol, env, inlineBuf);
          const newAtom = lowerInto(e.newCol, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableRename(${tblAtom}, ${oldAtom}, ${newAtom})` });
          return slot;
        }
        case 'table-select': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const colAtoms = e.cols.map((c) => lowerInto(c, env, inlineBuf));
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableSelect(${tblAtom}, [${colAtoms.join(', ')}])` });
          return slot;
        }
        case 'ref-val': {
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.getStoreRef(${e.locIdx})` });
          return slot;
        }
        case 'alloc-ref': {
          const initAtom = lowerInto(e.init, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.allocRef(${initAtom})` });
          return slot;
        }
        case 'alloc-uninit': {
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.allocUninit()` });
          return slot;
        }
        case 'deref': {
          const rAtom = lowerInto(e.refExpr, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.deref(${rAtom})` });
          return slot;
        }
        case 'set-ref': {
          const rAtom = lowerInto(e.refExpr, env, inlineBuf);
          const vAtom = lowerInto(e.val, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.setRef(${rAtom}, ${vAtom})` });
          return slot;
        }
        case 'arr-val': {
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.getStoreArr(${e.locIdx})` });
          return slot;
        }
        case 'raw-array-lit': {
          const elAtoms = e.elems.map((el) => lowerInto(el, env, inlineBuf));
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.mkRawArray([${elAtoms.join(', ')}])` });
          return slot;
        }
        case 'raw-array-of': {
          const initAtom = lowerInto(e.init, env, inlineBuf);
          const cntAtom = lowerInto(e.count, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rawArrayOf(${initAtom}, ${cntAtom})` });
          return slot;
        }
        case 'raw-array-get': {
          const arrAtom = lowerInto(e.arr, env, inlineBuf);
          const idxAtom = lowerInto(e.idx, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rawArrayGet(${arrAtom}, ${idxAtom})` });
          return slot;
        }
        case 'raw-array-set': {
          const arrAtom = lowerInto(e.arr, env, inlineBuf);
          const idxAtom = lowerInto(e.idx, env, inlineBuf);
          const valAtom = lowerInto(e.val, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rawArraySet(${arrAtom}, ${idxAtom}, ${valAtom})` });
          return slot;
        }
        case 'raw-array-len': {
          const arrAtom = lowerInto(e.arr, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rawArrayLen(${arrAtom})` });
          return slot;
        }
        case 'adt-ctor': {
          if (e.args.length === 0 && adts[e.adtId]?.variants[e.varIdx]?.isSingleton) {
            return `$singletons[${e.adtId}][${e.varIdx}]`;
          }
          const argAtoms = e.args.map((a) => lowerInto(a, env, inlineBuf));
          const slot = allocLocal();
          push({
            tag: 'assign',
            lhs: slot,
            rhs: `$rt.mkAdt(${e.adtId}, ${e.varIdx}, [${argAtoms.join(', ')}], $adts)`,
          });
          return slot;
        }
        case 'is-adt': {
          const valAtom = lowerInto(e.expr, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.isAdt(${valAtom}, ${e.adtId})` });
          return slot;
        }
        case 'is-variant': {
          const valAtom = lowerInto(e.expr, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: `$rt.isVariant(${valAtom}, ${e.adtId}, ${e.varIdx})` });
          return slot;
        }
        case 'cases': {
          const scrutAtom = lowerInto(e.scrut, env, inlineBuf);
          const scrutSlot = allocLocal();
          push({ tag: 'assign', lhs: scrutSlot, rhs: scrutAtom });
          const resSlot = allocLocal();
          const branchesCanSuspend =
            e.branches.some((b) => canSuspend(b.body)) ||
            (e.elseBranch !== undefined && canSuspend(e.elseBranch));

          if (inlineBuf !== undefined || !branchesCanSuspend) {
            const inlineCases: { varIdx: number; stmts: Stmt[] }[] = [];
            for (const br of e.branches) {
              const fCount = adts[e.adtId].variants[br.varIdx].fields.length;
              const fSlots: string[] = [];
              const brStmts: Stmt[] = [];
              for (let fi = 0; fi < fCount; fi++) {
                const fs = allocLocal();
                fSlots.push(fs);
                brStmts.push({ tag: 'assign', lhs: fs, rhs: `${scrutSlot}.fields[${fi}]` });
              }
              const bAtom = lowerInto(br.body, [...fSlots, ...env], brStmts);
              brStmts.push({ tag: 'assign', lhs: resSlot, rhs: bAtom });
              inlineCases.push({ varIdx: br.varIdx, stmts: brStmts });
            }
            const defStmts: Stmt[] = [];
            if (e.elseBranch !== undefined) {
              const eAtom = lowerInto(e.elseBranch, env, defStmts);
              defStmts.push({ tag: 'assign', lhs: resSlot, rhs: eAtom });
            } else {
              defStmts.push({ tag: 'raise', valAtom: escapeJsString('cases: unmatched variant') });
            }
            push({ tag: 'inline-cases', scrutVar: scrutSlot, cases: inlineCases, defaultStmts: defStmts });
            return resSlot;
          }

          hasJumps = true;
          const joinPc = newBlock();
          const switchCases: { varIdx: number; pc: number }[] = [];
          const dispatchBlock = curBlock;

          for (const br of e.branches) {
            const brPc = newBlock();
            switchCases.push({ varIdx: br.varIdx, pc: brPc });
            curBlock = brPc;
            const fCount = adts[e.adtId].variants[br.varIdx].fields.length;
            const fSlots: string[] = [];
            for (let fi = 0; fi < fCount; fi++) {
              const fs = allocLocal();
              fSlots.push(fs);
              blocks[curBlock].push({ tag: 'assign', lhs: fs, rhs: `${scrutSlot}.fields[${fi}]` });
            }
            const bAtom = lowerInto(br.body, [...fSlots, ...env]);
            blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: bAtom });
            blocks[curBlock].push({ tag: 'jump', pc: joinPc });
          }

          const defPc = newBlock();
          curBlock = defPc;
          if (e.elseBranch !== undefined) {
            const eAtom = lowerInto(e.elseBranch, env);
            blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: eAtom });
            blocks[curBlock].push({ tag: 'jump', pc: joinPc });
          } else {
            blocks[curBlock].push({ tag: 'raise', valAtom: escapeJsString('cases: unmatched variant') });
          }

          blocks[dispatchBlock].push({
            tag: 'cases-switch',
            scrutVar: scrutSlot,
            cases: switchCases,
            defaultPc: defPc,
          });
          curBlock = joinPc;
          return resSlot;
        }
        case 'let': {
          const valAtom = lowerInto(e.val, env, inlineBuf);
          const slot = allocLocal();
          push({ tag: 'assign', lhs: slot, rhs: valAtom });
          return lowerInto(e.body, [slot, ...env], inlineBuf);
        }
        case 'seq': {
          const firstAtom = lowerInto(e.first, env, inlineBuf);
          void firstAtom;
          return lowerInto(e.second, env, inlineBuf);
        }
        case 'if': {
          const condAtom = lowerInto(e.cond, env, inlineBuf);
          const resSlot = allocLocal();
          if (inlineBuf !== undefined || (!canSuspend(e.thenBranch) && !canSuspend(e.elseBranch))) {
            const thenStmts: Stmt[] = [];
            const thenAtom = lowerInto(e.thenBranch, env, thenStmts);
            thenStmts.push({ tag: 'assign', lhs: resSlot, rhs: thenAtom });
            const elseStmts: Stmt[] = [];
            const elseAtom = lowerInto(e.elseBranch, env, elseStmts);
            elseStmts.push({ tag: 'assign', lhs: resSlot, rhs: elseAtom });
            push({ tag: 'inline-if', cond: condAtom, thenStmts, elseStmts });
            return resSlot;
          }
          hasJumps = true;
          const thenPc = newBlock();
          const elsePc = newBlock();
          const joinPc = newBlock();
          blocks[curBlock].push({ tag: 'branch', cond: condAtom, thenPc, elsePc });

          curBlock = thenPc;
          const thenAtom = lowerInto(e.thenBranch, env);
          blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: thenAtom });
          blocks[curBlock].push({ tag: 'jump', pc: joinPc });

          curBlock = elsePc;
          const elseAtom = lowerInto(e.elseBranch, env);
          blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: elseAtom });
          blocks[curBlock].push({ tag: 'jump', pc: joinPc });

          curBlock = joinPc;
          return resSlot;
        }
        case 'prim': {
          if (PAUSABLE_PRIMS.has(e.prim)) {
            hasCalls = true;
            const argAtoms = e.args.map((a) => lowerInto(a, env));
            const resSlot = allocLocal();
            const resumePc = newBlock();
            blocks[curBlock].push({
              tag: 'call',
              lhs: resSlot,
              callExpr: `$prims[${escapeJsString(e.prim)}](${argAtoms.join(', ')})`,
              resumePc,
            });
            curBlock = resumePc;
            return resSlot;
          }
          const argAtoms = e.args.map((a) => lowerInto(a, env, inlineBuf));
          const resSlot = allocLocal();
          push({
            tag: 'assign',
            lhs: resSlot,
            rhs: `$prims[${escapeJsString(e.prim)}](${argAtoms.join(', ')})`,
          });
          return resSlot;
        }
        case 'app': {
          hasCalls = true;
          const fnAtom = lowerInto(e.fn, env);
          const argAtoms = e.args.map((a) => lowerInto(a, env));
          const resSlot = allocLocal();
          const resumePc = newBlock();
          blocks[curBlock].push({
            tag: 'call',
            lhs: resSlot,
            callExpr: `${fnAtom}(${argAtoms.join(', ')})`,
            resumePc,
          });
          curBlock = resumePc;
          return resSlot;
        }
        case 'raise': {
          const valAtom = lowerInto(e.expr, env, inlineBuf);
          const resSlot = allocLocal();
          push({ tag: 'raise', valAtom });
          return resSlot;
        }
      }
    }

    const resultAtom = lowerInto(body, fullEnv);
    blocks[curBlock].push({ tag: 'ret', expr: resultAtom });

    const allLocals: string[] = [];
    for (let i = 0; i < localCount; i++) {
      allLocals.push(`l${i}`);
    }
    const extraLocals = allLocals.slice(paramCount);

    function renderStmtList(stmts: readonly Stmt[], indent: string): string {
      const lines: string[] = [];
      for (const s of stmts) {
        switch (s.tag) {
          case 'assign':
            lines.push(`${indent}${s.lhs} = ${s.rhs};`);
            break;
          case 'letrec-init': {
            lines.push(`${indent}{ const $rg = ${s.factoryCall}; ${s.slots.map((sl, idx) => `${sl} = $rg[${idx}];`).join(' ')} }`);
            break;
          }
          case 'call':
            lines.push(`${indent}${s.lhs} = ${s.callExpr};`);
            lines.push(`${indent}if (${s.lhs} === $SUSPEND) {`);
            lines.push(`${indent}  $rt.depth--;`);
            lines.push(`${indent}  $rt.unwind.push({ fn: ${resumeName}, pc: ${s.resumePc}, l: [${allLocals.join(', ')}] });`);
            lines.push(`${indent}  return $SUSPEND;`);
            lines.push(`${indent}}`);
            lines.push(`${indent}$ans = ${s.lhs};`);
            if (hasJumps) {
              lines.push(`${indent}$pc = ${s.resumePc};`);
              lines.push(`${indent}break;`);
            }
            break;
          case 'branch':
            lines.push(`${indent}if (${s.cond}) { $pc = ${s.thenPc}; break; } else { $pc = ${s.elsePc}; break; }`);
            break;
          case 'cases-switch': {
            lines.push(`${indent}switch (${s.scrutVar}.$var) {`);
            for (const c of s.cases) {
              lines.push(`${indent}  case ${c.varIdx}: $pc = ${c.pc}; break;`);
            }
            lines.push(`${indent}  default: $pc = ${s.defaultPc}; break;`);
            lines.push(`${indent}}`);
            lines.push(`${indent}break;`);
            break;
          }
          case 'jump':
            lines.push(`${indent}$pc = ${s.pc}; break;`);
            break;
          case 'inline-if':
            lines.push(`${indent}if (${s.cond}) {`);
            lines.push(renderStmtList(s.thenStmts, indent + '  '));
            lines.push(`${indent}} else {`);
            lines.push(renderStmtList(s.elseStmts, indent + '  '));
            lines.push(`${indent}}`);
            break;
          case 'inline-cases': {
            lines.push(`${indent}switch (${s.scrutVar}.$var) {`);
            for (const c of s.cases) {
              lines.push(`${indent}  case ${c.varIdx}: {`);
              lines.push(renderStmtList(c.stmts, indent + '    '));
              lines.push(`${indent}    break;`);
              lines.push(`${indent}  }`);
            }
            lines.push(`${indent}  default: {`);
            lines.push(renderStmtList(s.defaultStmts, indent + '    '));
            lines.push(`${indent}    break;`);
            lines.push(`${indent}  }`);
            lines.push(`${indent}}`);
            break;
          }
          case 'raise':
            lines.push(`${indent}return $rt.raiseUser(${s.valAtom});`);
            break;
          case 'ret':
            lines.push(`${indent}$rt.depth--;`);
            lines.push(`${indent}return ${s.expr};`);
            break;
        }
      }
      return lines.join('\n');
    }

    const lines: string[] = [];
    lines.push(`function ${entryName}(${paramVars.join(', ')}) {`);
    lines.push(`  if (--$rt.gas <= 0 || $rt.depth >= $rt.maxDepth) {`);
    lines.push(`    $rt.unwind.push({ fn: ${resumeName}, pc: 0, l: [${paramVars.join(', ')}] });`);
    lines.push(`    return $SUSPEND;`);
    lines.push(`  }`);
    lines.push(`  $rt.depth++;`);
    if (!hasCalls && !hasJumps) {
      lines.push(`  return ${execName}(${paramVars.join(', ')});`);
    } else {
      lines.push(`  return ${execName}(0, undefined${paramVars.length > 0 ? ', ' + paramVars.join(', ') : ''});`);
    }
    lines.push(`}`);

    const resumeUnpack = allLocals.map((_, i) => `$l[${i}]`);
    if (!hasCalls && !hasJumps) {
      lines.push(`function ${resumeName}($fr) {`);
      if (paramCount > 0) {
        lines.push(`  const $l = $fr.l;`);
        lines.push(`  return ${execName}(${paramVars.map((_, i) => `$l[${i}]`).join(', ')});`);
      } else {
        lines.push(`  return ${execName}();`);
      }
      lines.push(`}`);

      lines.push(`function ${execName}(${paramVars.join(', ')}) {`);
      if (extraLocals.length > 0) {
        lines.push(`  let ${extraLocals.join(', ')};`);
      }
      lines.push(renderStmtList(blocks[0], '  '));
      lines.push(`}`);
    } else {
      lines.push(`function ${resumeName}($fr, $ans) {`);
      if (allLocals.length > 0) {
        lines.push(`  const $l = $fr.l;`);
      }
      lines.push(`  return ${execName}($fr.pc, $ans${allLocals.length > 0 ? ', ' + resumeUnpack.join(', ') : ''});`);
      lines.push(`}`);

      lines.push(`function ${execName}($pc, $ans${allLocals.length > 0 ? ', ' + allLocals.join(', ') : ''}) {`);
      const resumeTargets = new Map<number, string>();
      for (const blk of blocks) {
        for (const st of blk) {
          if (st.tag === 'call') {
            resumeTargets.set(st.resumePc, st.lhs);
          }
        }
      }
      if (hasJumps) {
        lines.push(`  for (;;) {`);
        lines.push(`    switch ($pc) {`);
        for (let bIdx = 0; bIdx < blocks.length; bIdx++) {
          lines.push(`      case ${bIdx}: {`);
          const targetVar = resumeTargets.get(bIdx);
          if (targetVar !== undefined) {
            lines.push(`        ${targetVar} = $ans;`);
          }
          lines.push(renderStmtList(blocks[bIdx], '        '));
          lines.push(`      }`);
        }
        lines.push(`    }`);
        lines.push(`  }`);
      } else {
        lines.push(`  switch ($pc) {`);
        for (let bIdx = 0; bIdx < blocks.length; bIdx++) {
          lines.push(`    case ${bIdx}:`);
          const targetVar = resumeTargets.get(bIdx);
          if (targetVar !== undefined) {
            lines.push(`      ${targetVar} = $ans;`);
          }
          lines.push(renderStmtList(blocks[bIdx], '      '));
        }
        lines.push(`  }`);
      }
      lines.push(`}`);
    }

    return { entryName, resumeName, code: lines.join('\n') };
  }

  function compileLamFactory(paramCount: number, body: Expr, outerEnv: readonly string[]): string {
    const freeSet = new Set<number>();
    collectFreeBvars(body, paramCount, adts, freeSet);
    const sortedFree = Array.from(freeSet).sort((a, b) => a - b);
    const id = nextFnId++;
    if (sortedFree.length === 0) {
      const unit = buildFunctionUnit(`$fn${id}`, paramCount, body, []);
      hoistedDecls.push(unit.code);
      return unit.entryName;
    }
    const maxFree = sortedFree[sortedFree.length - 1];
    const mappedOuter: string[] = new Array(maxFree + 1).fill('$UNREACHABLE');
    const capParams: string[] = [];
    const capArgs: string[] = [];
    for (let r = 0; r < sortedFree.length; r++) {
      const u = sortedFree[r];
      const capVar = `c${r}`;
      capParams.push(capVar);
      capArgs.push(outerEnv[u]);
      mappedOuter[u] = capVar;
    }
    const unit = buildFunctionUnit(`$fn${id}`, paramCount, body, mappedOuter);
    const factoryName = `$mk_fn${id}`;
    hoistedDecls.push(
      `function ${factoryName}(${capParams.join(', ')}) {\n${unit.code}\nreturn ${unit.entryName};\n}`
    );
    return `${factoryName}(${capArgs.join(', ')})`;
  }

  function compileMethFactory(nonSelfParamCount: number, body: Expr, outerEnv: readonly string[]): string {
    const totalParams = nonSelfParamCount + 1;
    const freeSet = new Set<number>();
    collectFreeBvars(body, totalParams, adts, freeSet);
    const sortedFree = Array.from(freeSet).sort((a, b) => a - b);
    const id = nextFnId++;
    if (sortedFree.length === 0) {
      const unit = buildFunctionUnit(`$mth${id}`, totalParams, body, []);
      hoistedDecls.push(unit.code);
      return `$rt.mkMeth(${unit.entryName}, ${nonSelfParamCount})`;
    }
    const maxFree = sortedFree[sortedFree.length - 1];
    const mappedOuter: string[] = new Array(maxFree + 1).fill('$UNREACHABLE');
    const capParams: string[] = [];
    const capArgs: string[] = [];
    for (let r = 0; r < sortedFree.length; r++) {
      const u = sortedFree[r];
      const capVar = `c${r}`;
      capParams.push(capVar);
      capArgs.push(outerEnv[u]);
      mappedOuter[u] = capVar;
    }
    const unit = buildFunctionUnit(`$mth${id}`, totalParams, body, mappedOuter);
    const factoryName = `$mk_mth${id}`;
    hoistedDecls.push(
      `function ${factoryName}(${capParams.join(', ')}) {\n${unit.code}\nreturn $rt.mkMeth(${unit.entryName}, ${nonSelfParamCount});\n}`
    );
    return `${factoryName}(${capArgs.join(', ')})`;
  }

  function compileRecGroupFactory(
    sigs: readonly FixSig[],
    bodies: readonly Expr[],
    outerEnv: readonly string[]
  ): string {
    const k = sigs.length;
    const freeSet = new Set<number>();
    for (let j = 0; j < k; j++) {
      collectFreeBvars(bodies[j], sigs[j].params.length + k, adts, freeSet);
    }
    const sortedFree = Array.from(freeSet).sort((a, b) => a - b);
    const groupId = nextFnId++;
    const capParams: string[] = [];
    const capArgs: string[] = [];
    const maxFree = sortedFree.length > 0 ? sortedFree[sortedFree.length - 1] : -1;
    const mappedOuter: string[] = maxFree >= 0 ? new Array(maxFree + 1).fill('$UNREACHABLE') : [];
    for (let r = 0; r < sortedFree.length; r++) {
      const u = sortedFree[r];
      const capVar = `c${r}`;
      capParams.push(capVar);
      capArgs.push(outerEnv[u]);
      mappedOuter[u] = capVar;
    }
    const recVars: string[] = [];
    for (let j = 0; j < k; j++) {
      recVars.push(`$rec_${groupId}_${j}`);
    }
    const innerUnits: string[] = [];
    for (let j = 0; j < k; j++) {
      const unit = buildFunctionUnit(
        recVars[j],
        sigs[j].params.length,
        bodies[j],
        [...recVars, ...mappedOuter]
      );
      innerUnits.push(unit.code);
    }
    const factoryName = `$mk_rec${groupId}`;
    hoistedDecls.push(
      `function ${factoryName}(${capParams.join(', ')}) {\n${innerUnits.join('\n')}\nreturn [${recVars.join(', ')}];\n}`
    );
    return `${factoryName}(${capArgs.join(', ')})`;
  }

  function compileClosedValueExpr(e: Expr, defIdx: number): string {
    if (e.tag === 'sub' || e.tag === 'ty-app' || e.tag === 'key-app' || e.tag === 'row-app' || e.tag === 'fold' || e.tag === 'unfold') {
      return compileClosedValueExpr(e.expr, defIdx);
    }
    if (e.tag === 'ty-lam' || e.tag === 'key-lam' || e.tag === 'row-lam') {
      return compileClosedValueExpr(e.body, defIdx);
    }
    if (e.tag === 'lam') {
      const unit = buildFunctionUnit(`$def${defIdx}`, e.params.length, e.body, []);
      hoistedDecls.push(unit.code);
      return unit.entryName;
    }
    if (e.tag === 'meth-val') {
      const unit = buildFunctionUnit(`$def_m${defIdx}`, e.params.length + 1, e.body, []);
      hoistedDecls.push(unit.code);
      return `$rt.mkMeth(${unit.entryName}, ${e.params.length})`;
    }
    if (e.tag === 'rec-lam') {
      const groupExpr = compileRecGroupFactory(e.sigs, e.bodies, []);
      return `${groupExpr}[${e.idx}]`;
    }
    if (e.tag === 'adt-ctor' && e.args.length === 0) {
      return `$singletons[${e.adtId}][${e.varIdx}]`;
    }
    if (e.tag === 'lit') {
      switch (e.lit.tag) {
        case 'nothing':
          return '$NOTHING';
        case 'bool':
          return e.lit.val ? 'true' : 'false';
        case 'str':
          return escapeJsString(e.lit.val);
        case 'num':
          return internNumLit(e.lit.val);
      }
    }
    const wrapperUnit = buildFunctionUnit(`$def_thunk${defIdx}`, 0, e, []);
    hoistedDecls.push(wrapperUnit.code);
    return `${wrapperUnit.entryName}()`;
  }

  const adtMetaJson = adts.map((a) => ({
    name: a.name,
    variants: a.variants.map((v) => ({ name: v.name, isSingleton: v.isSingleton })),
  }));

  const defAssigns: string[] = [];
  for (let i = 0; i < program.defs.length; i++) {
    const rhs = compileClosedValueExpr(program.defs[i].body, i);
    defAssigns.push(`$defs[${i}] = ${rhs};`);
  }

  const mainUnit = buildFunctionUnit('$main', 0, program.main, []);

  const out: string[] = [];
  out.push('(function($rt) {');
  out.push('const $SUSPEND = $rt.SUSPEND;');
  out.push('const $NOTHING = $rt.NOTHING;');
  out.push('const $prims = $rt.prims;');
  out.push(`const $adts = ${JSON.stringify(adtMetaJson)};`);
  out.push('const $singletons = $rt.initAdtSingletons($adts);');
  if (litInits.length > 0) {
    out.push(litInits.join('\n'));
  }
  out.push(`const $defs = new Array(${program.defs.length});`);
  if (hoistedDecls.length > 0) {
    out.push(hoistedDecls.join('\n'));
  }
  out.push(mainUnit.code);
  if (defAssigns.length > 0) {
    out.push(defAssigns.join('\n'));
  }
  out.push(`return ${mainUnit.resumeName};`);
  out.push('})');

  return out.join('\n');
}

export function instantiateProgram(jsCode: string, rt: any): any {
  const factory = new Function('return ' + jsCode)();
  return factory(rt);
}
