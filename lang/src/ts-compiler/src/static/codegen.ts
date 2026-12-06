import { AdtDecl, CoreModuleDAG, CoreModuleUnit, CoreProgram, Expr, FixSig, NumVal, PrimName } from './ir';

const PAUSABLE_PRIMS: ReadonlySet<PrimName> = new Set<PrimName>([
  'io-input',
  'io-prompt',
  'fs-read-file',
  'host-image-url',
  'host-image-file',
  'host-save-image',
  'host-render-image',
  'host-reactor-open',
  'host-reactor-step',
  'to-string',
  'to-repr',
  'print-val',
  'equal-always',
  'not-equal-always',
  'equal-now',
  'roughly-equal',
  'roughly-equal-now',
  'within3',
  'within-abs3',
  'within-rel3',
  'within-now3',
  'within-abs-now3',
  'within-rel-now3',
]);

export interface CodegenOptions {
  readonly exportVar?: string;
}

type Stmt =
  | { readonly tag: 'loc'; readonly locStr: string }
  | { readonly tag: 'assign'; readonly lhs: string; readonly rhs: string }
  | { readonly tag: 'letrec-init'; readonly slots: readonly string[]; readonly factoryCall: string }
  | { readonly tag: 'call'; readonly lhs: string; readonly callExpr: string; readonly resumePc: number; readonly callLoc?: string }
  | { readonly tag: 'branch'; readonly cond: string; readonly thenPc: number; readonly elsePc: number }
  | { readonly tag: 'cases-switch'; readonly scrutVar: string; readonly cases: readonly { readonly varIdx: number; readonly pc: number }[]; readonly defaultPc: number }
  | { readonly tag: 'jump'; readonly pc: number }
  | { readonly tag: 'inline-if'; readonly cond: string; readonly thenStmts: readonly Stmt[]; readonly elseStmts: readonly Stmt[] }
  | { readonly tag: 'inline-cases'; readonly scrutVar: string; readonly cases: readonly { readonly varIdx: number; readonly stmts: readonly Stmt[] }[]; readonly defaultStmts: readonly Stmt[] }
  | { readonly tag: 'raise'; readonly valAtom: string; readonly raiseLoc?: string }
  | { readonly tag: 'ret'; readonly expr: string };

function escapeJsString(s: string): string {
  return JSON.stringify(s)
    .replace(/\u2028/g, '\\u2028')
    .replace(/\u2029/g, '\\u2029');
}

function formatLoc(loc?: Expr['loc']): string | undefined {
  if (!loc || loc.$name !== 'srcloc') return undefined;
  return `${loc.source}:${loc.startLine}:${loc.startColumn}-${loc.endLine}:${loc.endColumn}`;
}

function cleanFnName(raw?: string): string | undefined {
  if (!raw || raw.startsWith('$') || raw.startsWith('__pyret_')) return undefined;
  return raw;
}

function canSuspend(root: Expr): boolean {
  const stack: Expr[] = [root];
  while (stack.length > 0) {
    const e = stack.pop()!;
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
        break;
      case 'ty-lam':
      case 'key-lam':
      case 'row-lam':
      case 'letrec':
        stack.push(e.body);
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
        stack.push(e.expr);
        break;
      case 'tuple':
      case 'raw-array-lit':
        for (const el of e.elems) stack.push(el);
        break;
      case 'tuple-get':
        stack.push(e.tup);
        break;
      case 'record':
      case 'row-lit':
        for (const f of e.fields) stack.push(f.expr);
        break;
      case 'rec-extend':
        stack.push(e.base);
        for (const f of e.updates) stack.push(f.expr);
        break;
      case 'row-lit1':
        stack.push(e.col, e.val);
        break;
      case 'row-get':
      case 'row-has':
        stack.push(e.row, e.col);
        break;
      case 'row-col-count':
      case 'table-empty-from-row':
        stack.push(e.row);
        break;
      case 'row-col-name-n':
        stack.push(e.row, e.idx);
        break;
      case 'table-lit':
        for (const r of e.rows) {
          for (const c of r) stack.push(c);
        }
        break;
      case 'table-empty1':
        stack.push(e.col);
        break;
      case 'table-len':
      case 'table-col-count':
      case 'table-empty':
        stack.push(e.tbl);
        break;
      case 'table-col-name-n':
      case 'table-row-n':
        stack.push(e.tbl, e.idx);
        break;
      case 'table-cell':
        stack.push(e.tbl, e.rowIdx, e.col);
        break;
      case 'table-cell-index':
        stack.push(e.tbl, e.rowIdx, e.colIdx);
        break;
      case 'table-row':
        stack.push(e.tbl);
        for (const a of e.args) stack.push(a);
        break;
      case 'table-add-row':
        stack.push(e.tbl, e.row);
        break;
      case 'table-stack':
      case 'table-hconcat':
        stack.push(e.t1, e.t2);
        break;
      case 'table-replace-col':
        stack.push(e.tbl, e.col, e.valsTbl);
        break;
      case 'table-drop':
        stack.push(e.tbl, e.col);
        break;
      case 'table-rename':
        stack.push(e.tbl, e.oldCol, e.newCol);
        break;
      case 'table-select':
        stack.push(e.tbl);
        for (const c of e.cols) stack.push(c);
        break;
      case 'alloc-ref':
        stack.push(e.init);
        break;
      case 'deref':
        stack.push(e.refExpr);
        break;
      case 'set-ref':
        stack.push(e.refExpr, e.val);
        break;
      case 'raw-array-of':
        stack.push(e.init, e.count);
        break;
      case 'raw-array-get':
        stack.push(e.arr, e.idx);
        break;
      case 'raw-array-set':
        stack.push(e.arr, e.idx, e.val);
        break;
      case 'raw-array-len':
        stack.push(e.arr);
        break;
      case 'adt-ctor':
        for (const a of e.args) stack.push(a);
        break;
      case 'cases':
        stack.push(e.scrut);
        for (const b of e.branches) stack.push(b.body);
        if (e.elseBranch !== undefined) stack.push(e.elseBranch);
        break;
      case 'let':
        stack.push(e.val, e.body);
        break;
      case 'seq':
        stack.push(e.first, e.second);
        break;
      case 'if':
        stack.push(e.cond, e.thenBranch, e.elseBranch);
        break;
      case 'prim':
        if (PAUSABLE_PRIMS.has(e.prim)) return true;
        for (const a of e.args) stack.push(a);
        break;
      case 'try-catch':
      case 'app':
        return true;
    }
  }
  return false;
}

function collectFreeBvars(root: Expr, initDepth: number, adts: readonly AdtDecl[], out: Set<number>): void {
  const stack: { e: Expr; depth: number }[] = [{ e: root, depth: initDepth }];
  while (stack.length > 0) {
    const { e, depth } = stack.pop()!;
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
        stack.push({ e: e.body, depth });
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
        stack.push({ e: e.expr, depth });
        break;
      case 'tuple':
      case 'raw-array-lit':
        for (const el of e.elems) stack.push({ e: el, depth });
        break;
      case 'tuple-get':
        stack.push({ e: e.tup, depth });
        break;
      case 'record':
      case 'row-lit':
        for (const f of e.fields) stack.push({ e: f.expr, depth });
        break;
      case 'rec-extend':
        stack.push({ e: e.base, depth });
        for (const f of e.updates) stack.push({ e: f.expr, depth });
        break;
      case 'row-lit1':
        stack.push({ e: e.col, depth }, { e: e.val, depth });
        break;
      case 'row-get':
      case 'row-has':
        stack.push({ e: e.row, depth }, { e: e.col, depth });
        break;
      case 'row-col-count':
      case 'table-empty-from-row':
        stack.push({ e: e.row, depth });
        break;
      case 'row-col-name-n':
        stack.push({ e: e.row, depth }, { e: e.idx, depth });
        break;
      case 'table-lit':
        for (const r of e.rows) {
          for (const c of r) stack.push({ e: c, depth });
        }
        break;
      case 'table-empty1':
        stack.push({ e: e.col, depth });
        break;
      case 'table-len':
      case 'table-col-count':
      case 'table-empty':
        stack.push({ e: e.tbl, depth });
        break;
      case 'table-col-name-n':
      case 'table-row-n':
        stack.push({ e: e.tbl, depth }, { e: e.idx, depth });
        break;
      case 'table-cell':
        stack.push({ e: e.tbl, depth }, { e: e.rowIdx, depth }, { e: e.col, depth });
        break;
      case 'table-cell-index':
        stack.push({ e: e.tbl, depth }, { e: e.rowIdx, depth }, { e: e.colIdx, depth });
        break;
      case 'table-row':
        stack.push({ e: e.tbl, depth });
        for (const a of e.args) stack.push({ e: a, depth });
        break;
      case 'table-add-row':
        stack.push({ e: e.tbl, depth }, { e: e.row, depth });
        break;
      case 'table-stack':
      case 'table-hconcat':
        stack.push({ e: e.t1, depth }, { e: e.t2, depth });
        break;
      case 'table-replace-col':
        stack.push({ e: e.tbl, depth }, { e: e.col, depth }, { e: e.valsTbl, depth });
        break;
      case 'table-drop':
        stack.push({ e: e.tbl, depth }, { e: e.col, depth });
        break;
      case 'table-rename':
        stack.push({ e: e.tbl, depth }, { e: e.oldCol, depth }, { e: e.newCol, depth });
        break;
      case 'table-select':
        stack.push({ e: e.tbl, depth });
        for (const c of e.cols) stack.push({ e: c, depth });
        break;
      case 'alloc-ref':
        stack.push({ e: e.init, depth });
        break;
      case 'deref':
        stack.push({ e: e.refExpr, depth });
        break;
      case 'set-ref':
        stack.push({ e: e.refExpr, depth }, { e: e.val, depth });
        break;
      case 'raw-array-of':
        stack.push({ e: e.init, depth }, { e: e.count, depth });
        break;
      case 'raw-array-get':
        stack.push({ e: e.arr, depth }, { e: e.idx, depth });
        break;
      case 'raw-array-set':
        stack.push({ e: e.arr, depth }, { e: e.idx, depth }, { e: e.val, depth });
        break;
      case 'raw-array-len':
        stack.push({ e: e.arr, depth });
        break;
      case 'adt-ctor':
        for (const a of e.args) stack.push({ e: a, depth });
        break;
      case 'cases':
        stack.push({ e: e.scrut, depth });
        for (const br of e.branches) {
          const fCount = adts[e.adtId].variants[br.varIdx].fields.length;
          stack.push({ e: br.body, depth: depth + fCount });
        }
        if (e.elseBranch) {
          stack.push({ e: e.elseBranch, depth });
        }
        break;
      case 'seq':
        stack.push({ e: e.first, depth }, { e: e.second, depth });
        break;
      case 'try-catch':
        stack.push({ e: e.body, depth }, { e: e.handler, depth });
        break;
      case 'if':
        stack.push({ e: e.cond, depth }, { e: e.thenBranch, depth }, { e: e.elseBranch, depth });
        break;
      case 'prim':
        for (const a of e.args) stack.push({ e: a, depth });
        break;
      case 'app':
        stack.push({ e: e.fn, depth });
        for (const a of e.args) stack.push({ e: a, depth });
        break;
      case 'let':
        stack.push({ e: e.val, depth }, { e: e.body, depth: depth + 1 });
        break;
      case 'lam':
        stack.push({ e: e.body, depth: depth + e.params.length });
        break;
      case 'meth-val':
        stack.push({ e: e.body, depth: depth + e.params.length + 1 });
        break;
      case 'rec-lam': {
        const k = e.sigs.length;
        for (let j = 0; j < k; j++) {
          stack.push({ e: e.bodies[j], depth: depth + e.sigs[j].params.length + k });
        }
        break;
      }
      case 'letrec': {
        const k = e.sigs.length;
        for (let j = 0; j < k; j++) {
          stack.push({ e: e.bodies[j], depth: depth + e.sigs[j].params.length + k });
        }
        stack.push({ e: e.body, depth: depth + k });
        break;
      }
    }
  }
}

function createCodegenContext(adts: readonly AdtDecl[]) {
  const hoistedDecls: string[] = [];
  const litInits: string[] = [];
  const litMap = new Map<string, string>();
  let nextFnId = 0;
  let nextLitId = 0;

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

      const pushLoc = (loc?: Expr['loc']): void => {
        const ls = formatLoc(loc);
        if (ls !== undefined) {
          push({ tag: 'loc', locStr: ls });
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
          const lateJs = `[${e.lateMeths.map(escapeJsString).join(', ')}]`;
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.recExtend(${baseAtom}, [${updatePairs.join(', ')}], ${lateJs})` });
          return slot;
        }
        case 'get-field': {
          const objAtom = lowerInto(e.expr, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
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
          pushLoc(e.loc);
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
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableColNameN(${tblAtom}, ${idxAtom})` });
          return slot;
        }
        case 'table-row-n': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const idxAtom = lowerInto(e.idx, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableRowN(${tblAtom}, ${idxAtom})` });
          return slot;
        }
        case 'table-cell': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const rIdxAtom = lowerInto(e.rowIdx, env, inlineBuf);
          const colAtom = lowerInto(e.col, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.tableCell(${tblAtom}, ${rIdxAtom}, ${colAtom})` });
          return slot;
        }
        case 'table-cell-index': {
          const tblAtom = lowerInto(e.tbl, env, inlineBuf);
          const rIdxAtom = lowerInto(e.rowIdx, env, inlineBuf);
          const cIdxAtom = lowerInto(e.colIdx, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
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
          pushLoc(e.loc);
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
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rawArrayOf(${initAtom}, ${cntAtom})` });
          return slot;
        }
        case 'raw-array-get': {
          const arrAtom = lowerInto(e.arr, env, inlineBuf);
          const idxAtom = lowerInto(e.idx, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
          push({ tag: 'assign', lhs: slot, rhs: `$rt.rawArrayGet(${arrAtom}, ${idxAtom})` });
          return slot;
        }
        case 'raw-array-set': {
          const arrAtom = lowerInto(e.arr, env, inlineBuf);
          const idxAtom = lowerInto(e.idx, env, inlineBuf);
          const valAtom = lowerInto(e.val, env, inlineBuf);
          const slot = allocLocal();
          pushLoc(e.loc);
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
          let cur: Expr = e;
          let curEnv = env;
          while (cur.tag === 'let') {
            const valAtom = lowerInto(cur.val, curEnv, inlineBuf);
            const slot = allocLocal();
            push({ tag: 'assign', lhs: slot, rhs: valAtom });
            curEnv = [slot, ...curEnv];
            cur = cur.body;
          }
          return lowerInto(cur, curEnv, inlineBuf);
        }
        case 'seq': {
          let cur: Expr = e;
          while (cur.tag === 'seq') {
            lowerInto(cur.first, env, inlineBuf);
            cur = cur.second;
          }
          return lowerInto(cur, env, inlineBuf);
        }
        case 'if': {
          const resSlot = allocLocal();
          const unwrapErased = (x: Expr): Expr => {
            let cur = x;
            while (
              cur.tag === 'sub' ||
              cur.tag === 'ty-app' ||
              cur.tag === 'key-app' ||
              cur.tag === 'row-app' ||
              cur.tag === 'fold' ||
              cur.tag === 'unfold'
            ) {
              cur = cur.expr;
            }
            return cur;
          };
          if (inlineBuf !== undefined || (!canSuspend(e) && unwrapErased(e.elseBranch).tag !== 'if')) {
            const condAtom = lowerInto(e.cond, env, inlineBuf);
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
          const joinPc = newBlock();
          let curIf: Expr = e;
          while (true) {
            const uIf = unwrapErased(curIf);
            if (uIf.tag !== 'if') {
              const finalAtom = lowerInto(curIf, env);
              blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: finalAtom });
              blocks[curBlock].push({ tag: 'jump', pc: joinPc });
              break;
            }
            const condAtom = lowerInto(uIf.cond, env);
            const thenPc = newBlock();
            const elsePc = newBlock();
            blocks[curBlock].push({ tag: 'branch', cond: condAtom, thenPc, elsePc });

            curBlock = thenPc;
            const thenAtom = lowerInto(uIf.thenBranch, env);
            blocks[curBlock].push({ tag: 'assign', lhs: resSlot, rhs: thenAtom });
            blocks[curBlock].push({ tag: 'jump', pc: joinPc });

            curBlock = elsePc;
            curIf = uIf.elseBranch;
          }
          curBlock = joinPc;
          return resSlot;
        }
        case 'prim': {
          const pLoc = formatLoc(e.loc);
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
              callLoc: pLoc,
            });
            curBlock = resumePc;
            return resSlot;
          }
          const argAtoms = e.args.map((a) => lowerInto(a, env, inlineBuf));
          const resSlot = allocLocal();
          pushLoc(e.loc);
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
            callLoc: formatLoc(e.loc),
          });
          curBlock = resumePc;
          return resSlot;
        }
        case 'try-catch': {
          hasCalls = true;
          const bodyThunkExpr = compileLamFactory(0, e.body, env);
          const bodySlot = allocLocal();
          blocks[curBlock].push({ tag: 'assign', lhs: bodySlot, rhs: bodyThunkExpr });
          const handlerFnExpr = compileTryHandlerExpr(e.handler, env);
          const handlerSlot = allocLocal();
          blocks[curBlock].push({ tag: 'assign', lhs: handlerSlot, rhs: handlerFnExpr });
          const resSlot = allocLocal();
          const resumePc = newBlock();
          blocks[curBlock].push({
            tag: 'call',
            lhs: resSlot,
            callExpr: `$rt.runTryCatch(${bodySlot}, ${handlerSlot})`,
            resumePc,
          });
          curBlock = resumePc;
          return resSlot;
        }
        case 'raise': {
          const valAtom = lowerInto(e.expr, env, inlineBuf);
          const resSlot = allocLocal();
          push({ tag: 'raise', valAtom, raiseLoc: formatLoc(e.loc) });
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
          case 'loc':
            lines.push(`${indent}$rt.curLoc = ${escapeJsString(s.locStr)};`);
            break;
          case 'assign':
            lines.push(`${indent}${s.lhs} = ${s.rhs};`);
            break;
          case 'letrec-init': {
            lines.push(`${indent}{ const $rg = ${s.factoryCall}; ${s.slots.map((sl, idx) => `${sl} = $rg[${idx}];`).join(' ')} }`);
            break;
          }
          case 'call': {
            const locJs = s.callLoc !== undefined ? escapeJsString(s.callLoc) : undefined;
            if (locJs !== undefined) {
              lines.push(`${indent}$rt.curLoc = ${locJs};`);
              lines.push(`${indent}$rt.pushCall(${locJs});`);
            }
            lines.push(`${indent}${s.lhs} = ${s.callExpr};`);
            if (locJs !== undefined) {
              lines.push(`${indent}$rt.popCall();`);
            }
            lines.push(`${indent}if (${s.lhs} === $SUSPEND) {`);
            lines.push(`${indent}  $rt.depth--;`);
            lines.push(`${indent}  $rt.unwind.push({ fn: ${resumeName}, pc: ${s.resumePc}, loc: ${locJs ?? '""'}, l: [${allLocals.join(', ')}] });`);
            lines.push(`${indent}  return $SUSPEND;`);
            lines.push(`${indent}}`);
            lines.push(`${indent}$ans = ${s.lhs};`);
            if (hasJumps) {
              lines.push(`${indent}$pc = ${s.resumePc};`);
              lines.push(`${indent}break;`);
            }
            break;
          }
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
            if (s.raiseLoc !== undefined) {
              lines.push(`${indent}$rt.curLoc = ${escapeJsString(s.raiseLoc)};`);
            }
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
      lines.push(`  return ${execName}(0, undefined, null${paramVars.length > 0 ? ', ' + paramVars.join(', ') : ''});`);
    }
    lines.push(`}`);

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
      lines.push(`  return ${execName}($fr.pc, $ans, $fr.l);`);
      lines.push(`}`);

      lines.push(`function ${execName}($pc, $ans, $saved${paramVars.length > 0 ? ', ' + paramVars.join(', ') : ''}) {`);
      if (extraLocals.length > 0) {
        lines.push(`  let ${extraLocals.join(', ')};`);
      }
      if (allLocals.length > 0) {
        lines.push(`  if ($saved !== null) {`);
        lines.push(`    ${allLocals.map((v, i) => `${v} = $saved[${i}];`).join(' ')}`);
        lines.push(`  }`);
      }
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

  function unwrapTwoArgLam(e: Expr): Expr | null {
    let cur = e;
    for (;;) {
      if (
        cur.tag === 'sub' ||
        cur.tag === 'ty-app' ||
        cur.tag === 'key-app' ||
        cur.tag === 'row-app' ||
        cur.tag === 'fold' ||
        cur.tag === 'unfold'
      ) {
        cur = cur.expr;
        continue;
      }
      if (cur.tag === 'ty-lam' || cur.tag === 'key-lam' || cur.tag === 'row-lam') {
        cur = cur.body;
        continue;
      }
      break;
    }
    if (cur.tag === 'lam' && cur.params.length === 2) {
      return cur.body;
    }
    return null;
  }

  function compileTryHandlerExpr(handler: Expr, outerEnv: readonly string[]): string {
    const directBody = unwrapTwoArgLam(handler);
    if (directBody !== null) {
      return compileLamFactory(2, directBody, outerEnv);
    }
    const thunkExpr = compileLamFactory(0, handler, outerEnv);
    const id = nextFnId++;
    const fnName = `$tch${id}`;
    const resName = `$tch${id}_r`;
    const execName = `$tch${id}_e`;
    const mkName = `$mk_tch${id}`;
    const wrapper = [
      `function ${mkName}($ht) {`,
      `  function ${fnName}(l0, l1) {`,
      `    if (--$rt.gas <= 0 || $rt.depth >= $rt.maxDepth) {`,
      `      $rt.unwind.push({ fn: ${resName}, pc: 0, l: [l0, l1, undefined, undefined] });`,
      `      return $SUSPEND;`,
      `    }`,
      `    $rt.depth++;`,
      `    return ${execName}(0, undefined, l0, l1, undefined, undefined);`,
      `  }`,
      `  function ${resName}($fr, $ans) {`,
      `    const $l = $fr.l;`,
      `    return ${execName}($fr.pc, $ans, $l[0], $l[1], $l[2], $l[3]);`,
      `  }`,
      `  function ${execName}($pc, $ans, l0, l1, l2, l3) {`,
      `    switch ($pc) {`,
      `      case 0:`,
      `        l2 = $ht();`,
      `        if (l2 === $SUSPEND) {`,
      `          $rt.depth--;`,
      `          $rt.unwind.push({ fn: ${resName}, pc: 1, l: [l0, l1, l2, l3] });`,
      `          return $SUSPEND;`,
      `        }`,
      `        $ans = l2;`,
      `      case 1:`,
      `        l2 = $ans;`,
      `        l3 = l2(l0, l1);`,
      `        if (l3 === $SUSPEND) {`,
      `          $rt.depth--;`,
      `          $rt.unwind.push({ fn: ${resName}, pc: 2, l: [l0, l1, l2, l3] });`,
      `          return $SUSPEND;`,
      `        }`,
      `        $ans = l3;`,
      `      case 2:`,
      `        l3 = $ans;`,
      `        $rt.depth--;`,
      `        return l3;`,
      `    }`,
      `  }`,
      `  return ${fnName};`,
      `}`,
    ].join('\n');
    hoistedDecls.push(wrapper);
    return `${mkName}(${thunkExpr})`;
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
      const dispName = cleanFnName(sigs[j].name);
      if (dispName !== undefined) {
        innerUnits.push(`${recVars[j]}.$name = ${escapeJsString(dispName)};`);
      }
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

  return {
    hoistedDecls,
    litInits,
    buildFunctionUnit,
    compileClosedValueExpr,
  };
}

export function compileProgramToJS(program: CoreProgram, _opts?: CodegenOptions): string {
  const adts = program.adts;
  const ctx = createCodegenContext(adts);

  const adtMetaJson = adts.map((a) => ({
    name: a.name,
    variants: a.variants.map((v) => ({ name: v.name, isSingleton: v.isSingleton })),
  }));

  const defAssigns: string[] = [];
  for (let i = 0; i < program.defs.length; i++) {
    const rhs = ctx.compileClosedValueExpr(program.defs[i].body, i);
    defAssigns.push(`$defs[${i}] = ${rhs};`);
    const dispName = cleanFnName(program.defs[i].name);
    if (dispName !== undefined) {
      defAssigns.push(`if (typeof $defs[${i}] === "function" && !$defs[${i}].$name) { $defs[${i}].$name = ${escapeJsString(dispName)}; }`);
    }
  }

  const mainUnit = ctx.buildFunctionUnit('$main', 0, program.main, []);

  const out: string[] = [];
  out.push('(function($rt) {');
  out.push('const $SUSPEND = $rt.SUSPEND;');
  out.push('const $NOTHING = $rt.NOTHING;');
  out.push('const $prims = $rt.prims;');
  out.push(`const $adts = ${JSON.stringify(adtMetaJson)};`);
  out.push('const $singletons = $rt.initAdtSingletons($adts);');
  if (ctx.litInits.length > 0) {
    out.push(ctx.litInits.join('\n'));
  }
  out.push(`const $defs = new Array(${program.defs.length});`);
  if (ctx.hoistedDecls.length > 0) {
    out.push(ctx.hoistedDecls.join('\n'));
  }
  out.push(mainUnit.code);
  if (defAssigns.length > 0) {
    out.push(defAssigns.join('\n'));
  }
  out.push(`return ${mainUnit.resumeName};`);
  out.push('})');

  return out.join('\n');
}

export function compileModuleUnitToJS(unit: CoreModuleUnit, priorAdts: readonly AdtDecl[] = []): string {
  const allAdts = priorAdts.length > 0 ? [...priorAdts, ...unit.adts] : unit.adts;
  const ctx = createCodegenContext(allAdts);

  const unitAdtMetaJson = unit.adts.map((a) => ({
    name: a.name,
    variants: a.variants.map((v) => ({ name: v.name, isSingleton: v.isSingleton })),
  }));

  const funAssigns: string[] = [];
  const valSlots: number[] = [];
  const valFnNames: string[] = [];
  let curDefIdx = unit.baseDefs;

  for (const decl of unit.decls) {
    if (decl.tag === 'fun-group') {
      for (const d of decl.defs) {
        const defIdx = curDefIdx++;
        const rhs = ctx.compileClosedValueExpr(d.body, defIdx);
        funAssigns.push(`$defs[${defIdx}] = ${rhs};`);
        const dispName = cleanFnName(d.name);
        if (dispName !== undefined) {
          funAssigns.push(`if (typeof $defs[${defIdx}] === "function" && !$defs[${defIdx}].$name) { $defs[${defIdx}].$name = ${escapeJsString(dispName)}; }`);
        }
      }
    } else {
      const defIdx = curDefIdx++;
      const unitFn = ctx.buildFunctionUnit(`$val_${defIdx}`, 0, decl.init, []);
      ctx.hoistedDecls.push(unitFn.code);
      valSlots.push(defIdx);
      valFnNames.push(unitFn.entryName);
    }
  }

  let mainEntryName: string | undefined = undefined;
  if (unit.main !== undefined) {
    const mainUnit = ctx.buildFunctionUnit('$main', 0, unit.main, []);
    ctx.hoistedDecls.push(mainUnit.code);
    mainEntryName = mainUnit.entryName;
  }

  const out: string[] = [];
  out.push('(function($rt) {');
  out.push('const $SUSPEND = $rt.SUSPEND;');
  out.push('const $NOTHING = $rt.NOTHING;');
  out.push('const $prims = $rt.prims;');
  out.push('const $adts = $rt.adts;');
  out.push('const $singletons = $rt.singletons;');
  out.push('const $defs = $rt.g;');
  out.push(`const $modAdts = ${JSON.stringify(unitAdtMetaJson)};`);
  if (ctx.litInits.length > 0) {
    out.push(ctx.litInits.join('\n'));
  }
  if (ctx.hoistedDecls.length > 0) {
    out.push(ctx.hoistedDecls.join('\n'));
  }
  if (valFnNames.length > 0) {
    out.push(`const $valSlots = [${valSlots.join(', ')}];`);
    out.push(`const $valFns = [${valFnNames.join(', ')}];`);
  }
  if (mainEntryName !== undefined) {
    out.push('function $mod_done($fr, $ans) { return $ans; }');
  }
  out.push('let $inited = false;');
  out.push('function $mod_entry($fr, $ans) {');
  out.push('  if (!$inited) {');
  out.push('    $inited = true;');
  out.push(`    $rt.registerAdts(${unit.baseAdts}, $modAdts);`);
  for (const fa of funAssigns) {
    out.push(`    ${fa}`);
  }
  out.push('  }');
  if (valFnNames.length > 0) {
    out.push('  let $s = $fr.pc;');
    out.push('  if ($s > 0) {');
    out.push('    $defs[$valSlots[$s - 1]] = $ans;');
    out.push('  }');
    out.push('  while ($s < $valFns.length) {');
    out.push('    const $fn = $valFns[$s++];');
    out.push('    const $v = $fn();');
    out.push('    if ($v === $SUSPEND) {');
    out.push('      $rt.unwind.push({ fn: $mod_entry, pc: $s, l: [] });');
    out.push('      return $SUSPEND;');
    out.push('    }');
    out.push('    $defs[$valSlots[$s - 1]] = $v;');
    out.push('  }');
  }
  if (mainEntryName !== undefined) {
    out.push(`  const $m = ${mainEntryName}();`);
    out.push('  if ($m === $SUSPEND) {');
    out.push('    $rt.unwind.push({ fn: $mod_done, pc: 0, l: [] });');
    out.push('    return $SUSPEND;');
    out.push('  }');
    out.push('  return $m;');
  } else {
    out.push('  return $NOTHING;');
  }
  out.push('}');
  out.push('return $mod_entry;');
  out.push('})');

  return out.join('\n');
}

export function compileModuleDAGToJS(dag: CoreModuleDAG): {
  readonly jsModules: readonly string[];
  readonly leafJs: string;
} {
  const accAdts: AdtDecl[] = [];
  const jsModules: string[] = [];
  for (const m of dag.modules) {
    jsModules.push(compileModuleUnitToJS(m, accAdts));
    for (const a of m.adts) accAdts.push(a);
  }
  const leafJs = compileModuleUnitToJS(dag.leaf, accAdts);
  return { jsModules, leafJs };
}

export function compileStandaloneDAGBundleJs(jsModules: readonly string[], leafJs: string): string {
  if (jsModules.length === 0) {
    return leafJs;
  }
  const parts: string[] = [];
  parts.push('(function($rt) {');
  parts.push('const $steps = [');
  for (const jm of jsModules) {
    parts.push(`(${jm})($rt),`);
  }
  parts.push(`(${leafJs})($rt)`);
  parts.push('];');
  parts.push('function $dag_entry($fr, $ans) {');
  parts.push('  let $i = $fr.pc;');
  parts.push('  while ($i < $steps.length - 1) {');
  parts.push('    const $fn = $steps[$i++];');
  parts.push('    const $r = $fn({ fn: $fn, pc: 0, l: [] }, undefined);');
  parts.push('    if ($r === $rt.SUSPEND) {');
  parts.push('      $rt.unwind.push({ fn: $dag_entry, pc: $i, l: [] });');
  parts.push('      return $rt.SUSPEND;');
  parts.push('    }');
  parts.push('  }');
  parts.push('  const $last = $steps[$steps.length - 1];');
  parts.push('  return $last({ fn: $last, pc: 0, l: [] }, undefined);');
  parts.push('}');
  parts.push('return $dag_entry;');
  parts.push('})');
  return parts.join('\n');
}

export function compileProgramFactory(jsCode: string): (rt: any) => any {
  return new Function('return ' + jsCode)();
}

export function instantiateProgram(jsCode: string, rt: any): any {
  const factory = compileProgramFactory(jsCode);
  return factory(rt);
}
