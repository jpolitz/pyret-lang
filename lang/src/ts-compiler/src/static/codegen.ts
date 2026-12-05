import { CoreProgram, Expr, FixSig, NumVal } from './ir';

export interface CodegenOptions {
  readonly exportVar?: string;
}

type Stmt =
  | { readonly tag: 'assign'; readonly lhs: string; readonly rhs: string }
  | { readonly tag: 'letrec-init'; readonly slots: readonly string[]; readonly factoryCall: string }
  | { readonly tag: 'call'; readonly lhs: string; readonly callExpr: string; readonly resumePc: number }
  | { readonly tag: 'branch'; readonly cond: string; readonly thenPc: number; readonly elsePc: number }
  | { readonly tag: 'jump'; readonly pc: number }
  | { readonly tag: 'inline-if'; readonly cond: string; readonly thenStmts: readonly Stmt[]; readonly elseStmts: readonly Stmt[] }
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
      return false;
    case 'sub':
      return canSuspend(e.expr);
    case 'raise':
      return canSuspend(e.expr);
    case 'let':
      return canSuspend(e.val) || canSuspend(e.body);
    case 'letrec':
      return canSuspend(e.body);
    case 'seq':
      return canSuspend(e.first) || canSuspend(e.second);
    case 'if':
      return canSuspend(e.cond) || canSuspend(e.thenBranch) || canSuspend(e.elseBranch);
    case 'prim':
      return e.args.some(canSuspend);
    case 'app':
      return true;
  }
}

function collectFreeBvars(e: Expr, depth: number, out: Set<number>): void {
  switch (e.tag) {
    case 'bvar':
      if (e.idx >= depth) {
        out.add(e.idx - depth);
      }
      break;
    case 'gvar':
    case 'lit':
      break;
    case 'sub':
      collectFreeBvars(e.expr, depth, out);
      break;
    case 'raise':
      collectFreeBvars(e.expr, depth, out);
      break;
    case 'seq':
      collectFreeBvars(e.first, depth, out);
      collectFreeBvars(e.second, depth, out);
      break;
    case 'if':
      collectFreeBvars(e.cond, depth, out);
      collectFreeBvars(e.thenBranch, depth, out);
      collectFreeBvars(e.elseBranch, depth, out);
      break;
    case 'prim':
      for (const a of e.args) collectFreeBvars(a, depth, out);
      break;
    case 'app':
      collectFreeBvars(e.fn, depth, out);
      for (const a of e.args) collectFreeBvars(a, depth, out);
      break;
    case 'let':
      collectFreeBvars(e.val, depth, out);
      collectFreeBvars(e.body, depth + 1, out);
      break;
    case 'lam':
      collectFreeBvars(e.body, depth + e.params.length, out);
      break;
    case 'rec-lam': {
      const k = e.sigs.length;
      for (let j = 0; j < k; j++) {
        collectFreeBvars(e.bodies[j], depth + e.sigs[j].params.length + k, out);
      }
      break;
    }
    case 'letrec': {
      const k = e.sigs.length;
      for (let j = 0; j < k; j++) {
        collectFreeBvars(e.bodies[j], depth + e.sigs[j].params.length + k, out);
      }
      collectFreeBvars(e.body, depth + k, out);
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
          return lowerInto(e.expr, env, inlineBuf);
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
    collectFreeBvars(body, paramCount, freeSet);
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

  function compileRecGroupFactory(
    sigs: readonly FixSig[],
    bodies: readonly Expr[],
    outerEnv: readonly string[]
  ): string {
    const k = sigs.length;
    const freeSet = new Set<number>();
    for (let j = 0; j < k; j++) {
      collectFreeBvars(bodies[j], sigs[j].params.length + k, freeSet);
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
    if (e.tag === 'sub') {
      return compileClosedValueExpr(e.expr, defIdx);
    }
    if (e.tag === 'lam') {
      const unit = buildFunctionUnit(`$def${defIdx}`, e.params.length, e.body, []);
      hoistedDecls.push(unit.code);
      return unit.entryName;
    }
    if (e.tag === 'rec-lam') {
      const groupExpr = compileRecGroupFactory(e.sigs, e.bodies, []);
      return `${groupExpr}[${e.idx}]`;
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
