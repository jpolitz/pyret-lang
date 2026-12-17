import * as A from '../ast';
import { PyretParseError } from '../parse-pyret';
import { Builtin, Loc, Srcloc } from '../srcloc';
import { StaticCompileError, StaticTypeError } from './errors';
import {
  InferOptions,
  InferResultMeta,
  SessionCachedModule,
  StaticModuleSession,
  getDefaultModuleSession,
  inferProgramWithMeta,
} from './infer';
import { isSSection, staticSurfaceParse } from './parse';

export interface TemplateSubstitutionSite {
  readonly loc: Loc;
  readonly originalLabel: string;
  readonly originalSnippet?: string;
}

export interface TemplateRecoveryDiagnostic {
  readonly error: any;
  readonly message: string;
  readonly loc?: Loc;
}

export interface TemplateRecoveryResult {
  readonly meta: InferResultMeta;
  readonly recoveredProgram: A.Program;
  readonly substitutions: readonly TemplateSubstitutionSite[];
  readonly diagnostics: readonly TemplateRecoveryDiagnostic[];
}

const NON_RECOVERABLE_CODES = new Set<string>([
  'parse-error',
  'well-formed',
  'shadowing',
  'duplicate-identifier',
  'module-not-found',
  'import-cycle',
  'malformed-resource',
  'csv-load-error',
  'unsupported-import',
]);

function asSrcloc(loc: Loc | undefined): Srcloc | undefined {
  if (!loc || loc instanceof Builtin) return undefined;
  const sl = loc as Srcloc;
  if (typeof sl.startChar === 'number' && typeof sl.endChar === 'number') {
    return sl;
  }
  return undefined;
}

export function extractDiagnosticLoc(err: any): Loc | undefined {
  if (!err || typeof err !== 'object') return undefined;
  if (err.loc && (err.loc instanceof Srcloc || err.loc instanceof Builtin)) {
    return err.loc as Loc;
  }
  return undefined;
}

export function isRecoverableStaticTypeError(err: any, targetUri?: string): boolean {
  if (!err || typeof err !== 'object') return false;
  if (err instanceof PyretParseError || err.name === 'PyretParseError') return false;
  if (err instanceof StaticCompileError) {
    if (NON_RECOVERABLE_CODES.has(err.code)) return false;
  } else if (!(err instanceof StaticTypeError) && err.name !== 'StaticTypeError' && err.name !== 'StaticCompileError') {
    return false;
  }
  const msg = typeof err.rawMessage === 'string' ? err.rawMessage : typeof err.message === 'string' ? err.message : '';
  if (/already defined|shadows|Cannot shadow/i.test(msg)) {
    return false;
  }
  const sl = asSrcloc(extractDiagnosticLoc(err));
  if (sl && targetUri && sl.source && sl.source !== targetUri) {
    return false;
  }
  return true;
}

function spanSize(sl: Srcloc): number {
  return Math.max(0, sl.endChar - sl.startChar);
}

function locOverlapsOrContains(outer: Loc | undefined, inner: Srcloc): boolean {
  const osl = asSrcloc(outer);
  if (!osl) return false;
  if (osl.source && inner.source && osl.source !== inner.source) return false;
  return osl.startChar <= inner.endChar && osl.endChar >= inner.startChar;
}

function locContains(outer: Loc | undefined, inner: Srcloc): boolean {
  const osl = asSrcloc(outer);
  if (!osl) return false;
  if (osl.source && inner.source && osl.source !== inner.source) return false;
  return osl.startChar <= inner.startChar && osl.endChar >= inner.endChar;
}

function locsDisjoint(a: Loc | undefined, b: Loc | undefined): boolean {
  const sa = asSrcloc(a);
  const sb = asSrcloc(b);
  if (!sa || !sb) return false;
  if (sa.source && sb.source && sa.source !== sb.source) return true;
  return sa.endChar <= sb.startChar || sb.endChar <= sa.startChar;
}

function isAstObject(x: any): boolean {
  return Boolean(x && typeof x === 'object' && typeof x.$name === 'string');
}

function isAnnNode(x: any): boolean {
  return isAstObject(x) && String(x.$name).startsWith('a-');
}

function isBindOrHeaderNode(x: any): boolean {
  if (!isAstObject(x)) return false;
  const nm = String(x.$name);
  return (
    nm === 's-bind' ||
    nm === 's-tuple-bind' ||
    nm === 's-name' ||
    nm === 's-atom' ||
    nm === 's-underscore' ||
    nm === 's-global' ||
    nm === 's-type-global' ||
    nm === 's-variant' ||
    nm === 's-singleton-variant' ||
    nm === 's-variant-member' ||
    nm === 's-data-field' ||
    nm === 's-mutable-field' ||
    nm === 's-method-field' ||
    nm === 's-if-branch' ||
    nm === 's-if-pipe-branch' ||
    nm === 's-cases-branch' ||
    nm === 's-singleton-cases-branch' ||
    nm === 's-let-bind' ||
    nm === 's-var-bind' ||
    nm === 's-letrec-bind' ||
    nm === 's-type-bind' ||
    nm === 's-newtype-bind' ||
    nm === 's-for-bind' ||
    nm === 's-column-binds' ||
    nm === 's-column-sort' ||
    nm === 's-table-extend-field' ||
    nm === 's-table-extend-reducer' ||
    nm === 's-field-name' ||
    nm === 's-table-row' ||
    nm === 's-table-src' ||
    nm === 's-sanitize' ||
    nm === 's-spy-expr'
  );
}

function isDeclarationStmt(x: any): boolean {
  return (
    A.isSFun(x) ||
    A.isSData(x) ||
    A.isSType(x) ||
    A.isSNewtype(x) ||
    A.isSContract(x) ||
    isSSection(x)
  );
}

function replaceAstNodeByIdentity<T>(root: T, target: any, replacement: any): T {
  function walk(node: any): any {
    if (node === target) return replacement;
    if (!node || typeof node !== 'object') return node;
    if (Array.isArray(node)) {
      let changed = false;
      const next = new Array(node.length);
      for (let i = 0; i < node.length; i++) {
        const mapped = walk(node[i]);
        if (mapped !== node[i]) changed = true;
        next[i] = mapped;
      }
      return changed ? next : node;
    }
    if (!isAstObject(node)) return node;
    let changed = false;
    const patch: Record<string, any> = {};
    for (const k of Object.keys(node)) {
      if (k === 'l') continue;
      const orig = node[k];
      const mapped = walk(orig);
      if (mapped !== orig) {
        changed = true;
        patch[k] = mapped;
      }
    }
    if (!changed) return node;
    const cloned = Object.create(Object.getPrototypeOf(node));
    Object.assign(cloned, node, patch);
    return cloned;
  }
  return walk(root);
}

interface CandidatePatch {
  readonly target: any;
  readonly replacement: any;
  readonly siteLoc: Loc;
  readonly label: string;
}

function makeTemplateReplacementForExpr(node: A.Expr): CandidatePatch | undefined {
  if (A.isSTemplate(node) || isSSection(node)) return undefined;
  if (A.isSBlock(node)) {
    if (node.stmts.length === 1 && A.isSTemplate(node.stmts[0])) return undefined;
    return {
      target: node,
      replacement: new A.SBlock(node.l, [new A.STemplate(node.l)]),
      siteLoc: node.l,
      label: 'block',
    };
  }
  if (A.isSFun(node)) {
    if (A.isSBlock(node.body) && node.body.stmts.length === 1 && A.isSTemplate(node.body.stmts[0])) {
      return undefined;
    }
    return {
      target: node.body,
      replacement: new A.SBlock(node.body.l, [new A.STemplate(node.body.l)]),
      siteLoc: node.body.l,
      label: `fun ${node.name} body`,
    };
  }
  if (A.isSLet(node) || A.isSVar(node) || A.isSRec(node)) {
    if (A.isSTemplate(node.value)) return undefined;
    return {
      target: node.value,
      replacement: new A.STemplate(node.value.l),
      siteLoc: node.value.l,
      label: 'binding value',
    };
  }
  if (A.isSData(node) || A.isSType(node) || A.isSNewtype(node) || A.isSContract(node)) {
    return undefined;
  }
  if (A.isSCheck(node)) {
    if (A.isSBlock(node.body) && node.body.stmts.length === 1 && A.isSTemplate(node.body.stmts[0])) {
      return undefined;
    }
    return {
      target: node.body,
      replacement: new A.SBlock(node.body.l, [new A.STemplate(node.body.l)]),
      siteLoc: node.body.l,
      label: 'check block',
    };
  }
  if (A.isSCheckTest(node)) {
    return {
      target: node,
      replacement: new A.STemplate(node.l),
      siteLoc: node.l,
      label: 'check test',
    };
  }
  return {
    target: node,
    replacement: new A.STemplate(node.l),
    siteLoc: node.l,
    label: typeof node.label === 'function' ? node.label() : node.$name,
  };
}

function collectCompoundChildProbes(node: A.Expr, out: CandidatePatch[], depth: number = 0): void {
  const pushExpr = (child: A.Expr | undefined) => {
    if (!child || A.isSTemplate(child) || isDeclarationStmt(child)) return;
    if (A.isSBlock(child) && child.stmts.length > 0) {
      const tail = child.stmts[child.stmts.length - 1];
      if (depth < 3) {
        pushExpr(tail);
      }
      const blkPatch = makeTemplateReplacementForExpr(child);
      if (blkPatch) out.push(blkPatch);
      return;
    }
    if (depth < 2 && (A.isSIfElse(child) || A.isSCases(child) || A.isSCasesElse(child) || A.isSOp(child) || A.isSApp(child))) {
      collectCompoundChildProbes(child, out, depth + 1);
    }
    const p = makeTemplateReplacementForExpr(child);
    if (p) out.push(p);
  };

  if (A.isSIf(node) && node.branches.length >= 1) {
    out.push({
      target: node,
      replacement: new A.SIfElse(
        node.l,
        node.branches,
        new A.SBlock(node.l, [new A.STemplate(node.l)]),
        node.blocky
      ),
      siteLoc: node.l,
      label: 'missing else branch',
    });
    for (let i = node.branches.length - 1; i >= 0; i--) {
      pushExpr(node.branches[i].body);
      pushExpr(node.branches[i].test);
    }
    return;
  }
  if (A.isSOp(node)) {
    pushExpr(node.right);
    pushExpr(node.left);
    return;
  }
  if (A.isSApp(node)) {
    for (let i = node.args.length - 1; i >= 0; i--) {
      pushExpr(node.args[i]);
    }
    pushExpr(node._fun);
    return;
  }
  if (A.isSObj(node) || A.isSReactor(node)) {
    for (let i = node.fields.length - 1; i >= 0; i--) {
      const f = node.fields[i];
      if (A.isSDataField(f) || A.isSMutableField(f)) {
        pushExpr(f.value);
      } else if (A.isSMethodField(f)) {
        pushExpr(f.body);
      }
    }
    return;
  }
  if (A.isSExtend(node) || A.isSUpdate(node)) {
    for (let i = node.fields.length - 1; i >= 0; i--) {
      const f = node.fields[i];
      if (A.isSDataField(f) || A.isSMutableField(f)) {
        pushExpr(f.value);
      } else if (A.isSMethodField(f)) {
        pushExpr(f.body);
      }
    }
    pushExpr(node.supe);
    return;
  }
  if (A.isSTuple(node)) {
    for (let i = node.fields.length - 1; i >= 0; i--) {
      pushExpr(node.fields[i]);
    }
    return;
  }
  if (A.isSDot(node) || A.isSGetBang(node)) {
    pushExpr(node.obj);
    return;
  }
  if (A.isSBracket(node)) {
    pushExpr(node.key);
    pushExpr(node.obj);
    return;
  }
  if (A.isSCheckTest(node)) {
    if (node.right) pushExpr(node.right);
    pushExpr(node.left);
    return;
  }
  if (A.isSIfElse(node)) {
    pushExpr(node._else);
    for (let i = node.branches.length - 1; i >= 0; i--) {
      pushExpr(node.branches[i].body);
      pushExpr(node.branches[i].test);
    }
    return;
  }
  if (A.isSCases(node) || A.isSCasesElse(node)) {
    if (A.isSCasesElse(node)) {
      pushExpr(node._else);
    }
    for (let i = node.branches.length - 1; i >= 0; i--) {
      pushExpr(node.branches[i].body);
    }
    pushExpr(node.val);
  }
}

function buildCandidatesForStatement(stmt: A.Expr, errLoc: Srcloc | undefined): CandidatePatch[] {
  const matchingExprs: { node: A.Expr; exactContain: boolean; size: number }[] = [];

  function walk(cur: any): void {
    if (!cur || typeof cur !== 'object') return;
    if (Array.isArray(cur)) {
      for (let i = 0; i < cur.length; i++) walk(cur[i]);
      return;
    }
    if (!isAstObject(cur) || isAnnNode(cur)) return;

    if (!isBindOrHeaderNode(cur)) {
      const expr = cur as A.Expr;
      if (errLoc) {
        if (locContains(expr.l, errLoc)) {
          const sl = asSrcloc(expr.l)!;
          matchingExprs.push({ node: expr, exactContain: true, size: spanSize(sl) });
        } else if (locOverlapsOrContains(expr.l, errLoc)) {
          const sl = asSrcloc(expr.l)!;
          matchingExprs.push({ node: expr, exactContain: false, size: spanSize(sl) });
        }
      }
    }

    for (const k of Object.keys(cur)) {
      if (k === 'l' || k === 'ann') continue;
      walk(cur[k]);
    }
  }

  walk(stmt);

  matchingExprs.sort((a, b) => {
    if (a.exactContain !== b.exactContain) return a.exactContain ? -1 : 1;
    return a.size - b.size;
  });

  const rawCandidates: CandidatePatch[] = [];
  let seenFirstPrimary = false;

  for (let idx = 0; idx < matchingExprs.length; idx++) {
    const expr = matchingExprs[idx].node;
    if (A.isSBlock(expr) && expr === (stmt as any).body && idx + 1 < matchingExprs.length) {
      continue;
    }
    const isFirst = !seenFirstPrimary;
    seenFirstPrimary = true;
    if (isFirst) {
      collectCompoundChildProbes(expr, rawCandidates);
    }
    const selfPatch = makeTemplateReplacementForExpr(expr);
    if (selfPatch) {
      rawCandidates.push(selfPatch);
    }
    if (!isFirst) {
      collectCompoundChildProbes(expr, rawCandidates);
    }
  }

  const stmtFallback = makeTemplateReplacementForExpr(stmt);
  if (stmtFallback) {
    rawCandidates.push(stmtFallback);
  }

  const deduped: CandidatePatch[] = [];
  const seenTargets = new Set<any>();
  for (const c of rawCandidates) {
    const key = A.isSIfElse(c.replacement) ? `ifelse:${c.target}` : c.target;
    if (seenTargets.has(key)) continue;
    seenTargets.add(key);
    deduped.push(c);
  }
  return deduped;
}

function restoreSessionModules(session: StaticModuleSession, snap: readonly SessionCachedModule[]): void {
  let common = 0;
  const minLen = Math.min(session.modules.length, snap.length);
  while (common < minLen && session.modules[common] === snap[common]) {
    common++;
  }
  if (common < session.modules.length) {
    session.truncate(common);
  }
  for (let i = common; i < snap.length; i++) {
    session.push(snap[i]);
  }
}

function extractSourceSnippet(rawSource: string | undefined, loc: Loc): string | undefined {
  if (!rawSource) return undefined;
  const sl = asSrcloc(loc);
  if (!sl) return undefined;
  if (sl.startChar < 0 || sl.endChar > rawSource.length || sl.endChar <= sl.startChar) {
    return undefined;
  }
  const text = rawSource.slice(sl.startChar, sl.endChar).trim();
  if (!text) return undefined;
  return text.length > 64 ? `${text.slice(0, 61)}...` : text;
}

export function tryRecoverProgramWithTemplates(
  initialProgram: A.Program,
  initialError: any,
  opts?: InferOptions,
  maxSteps: number = 8,
  maxProbesPerStep: number = 28
): TemplateRecoveryResult | undefined {
  const targetUri = opts?.uri;
  if (!isRecoverableStaticTypeError(initialError, targetUri)) {
    return undefined;
  }

  const session = opts?.session === null ? new StaticModuleSession() : (opts?.session ?? getDefaultModuleSession());
  const baseSessionSnap = session.modules.slice();

  let curProg = initialProgram;
  let curErr = initialError;
  const substitutions: TemplateSubstitutionSite[] = [];
  const diagnostics: TemplateRecoveryDiagnostic[] = [
    {
      error: initialError,
      message: initialError && initialError.message ? String(initialError.message) : String(initialError),
      loc: extractDiagnosticLoc(initialError),
    },
  ];

  const probeOpts: InferOptions = {
    ...opts,
    session,
    skipWellFormed: true,
  };

  for (let step = 0; step < maxSteps; step++) {
    const errLoc = asSrcloc(extractDiagnosticLoc(curErr));
    const topStmts = A.isSBlock(curProg.block) ? curProg.block.stmts : [curProg.block];

    const targetStmts: A.Expr[] = [];
    if (errLoc) {
      for (const st of topStmts) {
        if (!isSSection(st) && locOverlapsOrContains(st.l, errLoc)) {
          targetStmts.push(st);
        }
      }
    }
    if (targetStmts.length === 0) {
      for (let i = topStmts.length - 1; i >= 0; i--) {
        if (!isSSection(topStmts[i])) {
          targetStmts.push(topStmts[i]);
        }
      }
    }

    const candidates: CandidatePatch[] = [];
    for (const st of targetStmts) {
      for (const c of buildCandidatesForStatement(st, errLoc)) {
        candidates.push(c);
        if (candidates.length >= maxProbesPerStep) break;
      }
      if (candidates.length >= maxProbesPerStep) break;
    }

    if (candidates.length === 0) {
      restoreSessionModules(session, baseSessionSnap);
      return undefined;
    }

    let progressPick:
      | {
          readonly nextProg: A.Program;
          readonly patch: CandidatePatch;
          readonly nextErr: any;
        }
      | undefined;

    for (const cand of candidates) {
      const nextProg = replaceAstNodeByIdentity(curProg, cand.target, cand.replacement);
      if (nextProg === curProg) continue;

      restoreSessionModules(session, baseSessionSnap);
      try {
        const meta = inferProgramWithMeta(nextProg, probeOpts);
        substitutions.push({
          loc: cand.siteLoc,
          originalLabel: cand.label,
          originalSnippet: extractSourceSnippet(opts?.rawSource, cand.siteLoc),
        });
        return {
          meta,
          recoveredProgram: nextProg,
          substitutions,
          diagnostics,
        };
      } catch (probeErr: any) {
        if (!isRecoverableStaticTypeError(probeErr, targetUri)) {
          continue;
        }
        if (progressPick === undefined) {
          const nextLoc = extractDiagnosticLoc(probeErr);
          if (locsDisjoint(cand.siteLoc, nextLoc)) {
            progressPick = { nextProg, patch: cand, nextErr: probeErr };
          }
        }
      }
    }

    if (progressPick === undefined) {
      restoreSessionModules(session, baseSessionSnap);
      return undefined;
    }

    curProg = progressPick.nextProg;
    curErr = progressPick.nextErr;
    substitutions.push({
      loc: progressPick.patch.siteLoc,
      originalLabel: progressPick.patch.label,
      originalSnippet: extractSourceSnippet(opts?.rawSource, progressPick.patch.siteLoc),
    });
    const nextMsg = curErr && curErr.message ? String(curErr.message) : String(curErr);
    if (!diagnostics.some((d) => d.message === nextMsg)) {
      diagnostics.push({
        error: curErr,
        message: nextMsg,
        loc: extractDiagnosticLoc(curErr),
      });
    }
  }

  restoreSessionModules(session, baseSessionSnap);
  return undefined;
}

export function elaborateSourceWithTemplateRecovery(
  source: string,
  opts?: InferOptions
): { readonly meta: InferResultMeta; readonly recovery?: TemplateRecoveryResult } {
  const uri = opts?.uri ?? 'unnamed.arr';
  const effOpts: InferOptions = opts?.rawSource !== undefined ? opts : { ...opts, rawSource: source };
  const ast = staticSurfaceParse(source, uri);
  try {
    const meta = inferProgramWithMeta(ast, effOpts);
    return { meta };
  } catch (err: any) {
    const recovery = tryRecoverProgramWithTemplates(ast, err, effOpts);
    if (recovery !== undefined) {
      return { meta: recovery.meta, recovery };
    }
    throw err;
  }
}
