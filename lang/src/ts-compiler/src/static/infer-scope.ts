import * as A from '../ast';
import { Loc } from '../srcloc';
import { StaticIterVisitor, StaticMapVisitor } from './ast-visitors';
import { StaticCompileError, StaticTypeError } from './errors';
import { copyNormalizerMarks } from './infer-normalize';
import { formatLocForShadow, throwShadowDiagnostic } from './infer-prepass';
import { ValueOriginInfo } from './infer-types';
import { SRefine, isSRefine } from './parse';
import { internalScopeName, isInternalScopeName } from './scope-names';

interface Binder {
  readonly surface: string;
  readonly renamable: boolean;
  internal: string;
}

interface Entry {
  readonly origin: ValueOriginInfo;
  readonly binder?: Binder;
}

interface TypeEntry {
  readonly origin: ValueOriginInfo;
}

export interface ResolvedStaticScope {
  readonly program: A.Program;
  readonly postTopValOrigins: Map<string, ValueOriginInfo>;
  readonly topInternalBySurface: ReadonlyMap<string, string>;
  readonly renamed: boolean;
}

function isLetrecMember(s: A.Expr): boolean {
  return A.isSRec(s) || A.isSFun(s) || A.isSData(s) || A.isSCheck(s) || isSRefine(s as unknown);
}

function contractDupError(name: string, first: A.SContract, second: A.SContract): never {
  throw new StaticCompileError(
    'well-formed',
    `Contracts for functions can only be defined once, and the contract for \`${name}\` at ${formatLocForShadow(second.l)} is already defined at ${formatLocForShadow(first.l)}`,
    second.l
  );
}

class ScopeResolver extends StaticIterVisitor {
  env: Map<string, Entry>;
  holders: Map<string, Binder>;
  typeEnv: Map<string, TypeEntry>;
  probe: { readonly laterLocals: ReadonlySet<string> } | undefined = undefined;
  readonly bindBinders = new WeakMap<object, Binder>();
  readonly refBinders = new WeakMap<object, Binder>();
  readonly counters = new Map<string, number>();
  renamedAny = false;

  constructor(
    rootOrigins: ReadonlyMap<string, ValueOriginInfo>,
    private readonly enforceShadow: boolean
  ) {
    super();
    this.env = new Map();
    for (const [k, o] of rootOrigins) this.env.set(k, { origin: o });
    this.holders = new Map();
    this.typeEnv = new Map();
  }

  private fresh(surface: string): string {
    const n = (this.counters.get(surface) ?? 0) + 1;
    this.counters.set(surface, n);
    this.renamedAny = true;
    return internalScopeName(surface, n);
  }

  private saveScope(): [Map<string, Entry>, Map<string, Binder>, Map<string, TypeEntry>] {
    const saved: [Map<string, Entry>, Map<string, Binder>, Map<string, TypeEntry>] = [this.env, this.holders, this.typeEnv];
    this.env = new Map(this.env);
    this.holders = new Map(this.holders);
    this.typeEnv = new Map(this.typeEnv);
    return saved;
  }

  private restoreScope(saved: [Map<string, Entry>, Map<string, Binder>, Map<string, TypeEntry>]): void {
    [this.env, this.holders, this.typeEnv] = saved;
  }

  bindName(nm: string, shadows: boolean, loc: Loc, renamable: boolean, node: object | undefined): Binder | undefined {
    if (!nm || nm === '_' || nm.startsWith('$')) return undefined;
    const prev = this.env.get(nm);
    if (this.probe !== undefined) {
      const b: Binder = { surface: nm, renamable, internal: nm };
      this.env.set(nm, { origin: { defKey: `probe:${nm}`, defLoc: loc }, binder: b });
      return b;
    }
    if (this.enforceShadow && !shadows && prev !== undefined) {
      throwShadowDiagnostic(nm, prev.origin, loc);
    }
    const b: Binder = { surface: nm, renamable, internal: nm };
    if (prev?.binder !== undefined) {
      if (renamable) {
        b.internal = this.fresh(nm);
      } else {
        const h = this.holders.get(nm);
        if (h !== undefined && h.renamable) h.internal = this.fresh(nm);
        this.holders.set(nm, b);
      }
    } else {
      this.holders.set(nm, b);
    }
    this.env.set(nm, { origin: { defKey: `local:${formatLocForShadow(loc)}:${nm}`, defLoc: loc }, binder: b });
    if (node !== undefined) this.bindBinders.set(node, b);
    return b;
  }

  bindPattern(pat: A.Bind, renamable: boolean = true): void {
    if (A.isSBind(pat)) {
      if (!A.isSUnderscore(pat.id)) this.bindName(pat.id.toname(), pat.shadows, pat.l, renamable, pat);
    } else if (A.isSTupleBind(pat)) {
      for (const f of pat.fields) this.bindPattern(f, renamable);
      if (pat.asName) this.bindPattern(pat.asName, renamable);
    }
  }

  visitPatternAnns(pat: A.Bind): void {
    if (A.isSBind(pat)) {
      pat.ann.visit(this);
    } else if (A.isSTupleBind(pat)) {
      for (const f of pat.fields) this.visitPatternAnns(f);
      if (pat.asName) this.visitPatternAnns(pat.asName);
    }
  }

  bindType(nm: string, loc: Loc): void {
    if (this.probe !== undefined) return;
    const prev = this.typeEnv.get(nm);
    if (this.enforceShadow && prev !== undefined) throwShadowDiagnostic(nm, prev.origin, loc);
    this.typeEnv.set(nm, { origin: { defKey: `local-type:${formatLocForShadow(loc)}:${nm}`, defLoc: loc } });
  }

  refName(node: object, nm: string, loc: Loc): void {
    if (nm === '_') return;
    const e = this.env.get(nm);
    if (this.probe !== undefined) {
      if (e === undefined && this.probe.laterLocals.has(nm)) {
        throw new StaticTypeError(`Unbound identifier '${nm}'`, loc);
      }
      return;
    }
    if (e?.binder !== undefined) this.refBinders.set(node, e.binder);
  }

  sId(node: A.SId): boolean {
    if (A.isSName(node.id)) this.refName(node, node.id.toname(), node.l);
    return true;
  }

  sIdVar(node: A.SIdVar): boolean {
    if (A.isSName(node.id)) this.refName(node, node.id.toname(), node.l);
    return true;
  }

  sIdLetrec(node: A.SIdLetrec): boolean {
    if (A.isSName(node.id)) this.refName(node, node.id.toname(), node.l);
    return true;
  }

  sAssign(node: A.SAssign): boolean {
    if (A.isSName(node.id)) this.refName(node, node.id.toname(), node.l);
    return node.value.visit(this);
  }

  private visitCallable(args: readonly A.Bind[], ann: A.Ann, body: A.Expr, check: A.Expr | undefined): void {
    const saved = this.saveScope();
    for (const a of args) {
      this.visitPatternAnns(a);
      this.bindPattern(a);
    }
    ann.visit(this);
    body.visit(this);
    this.restoreScope(saved);
    if (check !== undefined) check.visit(this);
  }

  sLam(node: A.SLam): boolean {
    this.visitCallable(node.args, node.ann, node.body, node._check);
    return true;
  }

  sMethod(node: A.SMethod): boolean {
    this.visitCallable(node.args, node.ann, node.body, node._check);
    return true;
  }

  sMethodField(node: A.SMethodField): boolean {
    this.visitCallable(node.args, node.ann, node.body, node._check);
    return true;
  }

  sLetExpr(node: A.SLetExpr): boolean {
    const saved = this.saveScope();
    for (const b of node.binds) {
      b.value.visit(this);
      this.visitPatternAnns(b.b);
      this.bindPattern(b.b);
    }
    node.body.visit(this);
    this.restoreScope(saved);
    return true;
  }

  sLetrec(node: A.SLetrec): boolean {
    const saved = this.saveScope();
    for (const b of node.binds) this.bindPattern(b.b);
    for (const b of node.binds) {
      this.visitPatternAnns(b.b);
      b.value.visit(this);
    }
    node.body.visit(this);
    this.restoreScope(saved);
    return true;
  }

  sCasesBranch(node: A.SCasesBranch): boolean {
    const saved = this.saveScope();
    for (const cb of node.args) {
      this.visitPatternAnns(cb.bind);
      this.bindPattern(cb.bind);
    }
    node.body.visit(this);
    this.restoreScope(saved);
    return true;
  }

  private withColumnBinds(cb: A.SColumnBinds, inner: () => void): void {
    cb.table.visit(this);
    const saved = this.saveScope();
    for (const b of cb.binds) {
      this.visitPatternAnns(b);
      this.bindPattern(b, false);
    }
    inner();
    this.restoreScope(saved);
  }

  sTableFilter(node: A.STableFilter): boolean {
    this.withColumnBinds(node.columnBinds, () => node.predicate.visit(this));
    return true;
  }

  sTableExtend(node: A.STableExtend): boolean {
    const outer = this.env;
    this.withColumnBinds(node.columnBinds, () => {
      for (const ext of node.extensions) {
        if (A.isSTableExtendReducer(ext)) {
          const inner = this.env;
          this.env = outer;
          ext.reducer.visit(this);
          this.env = inner;
        } else {
          ext.visit(this);
        }
      }
    });
    return true;
  }

  sTableUpdate(node: A.STableUpdate): boolean {
    this.withColumnBinds(node.columnBinds, () => {
      for (const u of node.updates) u.visit(this);
    });
    return true;
  }

  sBlock(node: A.SBlock): boolean {
    const saved = this.saveScope();
    this.walkBlock(node.stmts);
    this.restoreScope(saved);
    return true;
  }

  walkBlock(stmts: readonly A.Expr[]): void {
    const blockStartEnv = new Map(this.env);
    const deferred: { readonly body: A.Expr; readonly env: Map<string, Entry> }[] = [];
    let i = 0;
    while (i < stmts.length) {
      const s = stmts[i];
      let j = i;
      while (j < stmts.length && A.isSContract(stmts[j])) j++;
      const contracts = stmts.slice(i, j) as A.SContract[];
      if (j < stmts.length && isLetrecMember(stmts[j])) {
        let k = j;
        while (k < stmts.length) {
          if (isLetrecMember(stmts[k])) {
            k++;
            continue;
          }
          let c = k;
          while (c < stmts.length && A.isSContract(stmts[c])) c++;
          if (c > k && c < stmts.length && isLetrecMember(stmts[c])) {
            k = c;
            continue;
          }
          break;
        }
        this.walkLetrecGroup(stmts.slice(i, k), deferred);
        i = k;
        continue;
      }
      if (contracts.length > 0) {
        const next = stmts[j];
        const byName = new Map<string, A.SContract>();
        for (const c of contracts) {
          const nm = c.name.toname();
          const prev = byName.get(nm);
          if (prev !== undefined) contractDupError(nm, prev, c);
          byName.set(nm, c);
          c.visit(this);
        }
        if (next !== undefined && (A.isSLet(next) || A.isSVar(next))) {
          this.walkLetOrVar(next);
          if (A.isSBind(next.name) && !A.isSUnderscore(next.name.id)) {
            const b = this.env.get(next.name.id.toname())?.binder;
            const c = byName.get(next.name.id.toname());
            if (b !== undefined && c !== undefined && this.probe === undefined) this.refBinders.set(c, b);
          }
          i = j + 1;
        } else {
          i = j;
        }
        continue;
      }
      if (A.isSLet(s) || A.isSVar(s)) {
        this.walkLetOrVar(s);
      } else if (A.isSType(s)) {
        const saved = this.saveScope();
        s.ann.visit(this);
        this.restoreScope(saved);
        this.bindType(s.name.toname(), s.l);
      } else {
        s.visit(this);
      }
      i++;
    }
    if (deferred.length > 0) {
      const finalEnv = this.env;
      const laterLocals = new Set<string>();
      for (const [k, e] of finalEnv) {
        if (e.binder !== undefined && blockStartEnv.get(k) !== e) laterLocals.add(k);
      }
      for (const d of deferred) {
        const savedProbe = this.probe;
        this.env = new Map(d.env);
        this.probe = { laterLocals };
        d.body.visit(this);
        this.probe = savedProbe;
        this.env = finalEnv;
        const saved = this.saveScope();
        d.body.visit(this);
        this.restoreScope(saved);
      }
    }
  }

  walkLetOrVar(s: A.SLet | A.SVar): void {
    s.value.visit(this);
    this.visitPatternAnns(s.name);
    this.bindPattern(s.name);
  }

  walkLetrecGroup(group: readonly A.Expr[], deferred: { body: A.Expr; env: Map<string, Entry> }[]): void {
    const seenContracts = new Map<string, A.SContract>();
    const groupBinders = new Map<string, Binder>();
    for (const s of group) {
      if (A.isSContract(s)) {
        const nm = s.name.toname();
        const prev = seenContracts.get(nm);
        if (prev !== undefined) contractDupError(nm, prev, s);
        seenContracts.set(nm, s);
      } else if (A.isSFun(s)) {
        const b = this.bindName(s.name, false, s.l, true, s);
        if (b !== undefined) groupBinders.set(s.name, b);
      } else if (A.isSData(s)) {
        this.bindType(s.name, s.l);
        this.bindName(A.makeCheckerName(s.name), false, s.l, false, undefined);
        for (const v of s.variants) {
          this.bindName(v.name, false, v.l, false, undefined);
          this.bindName(A.makeCheckerName(v.name), false, v.l, false, undefined);
        }
      } else if (A.isSRec(s)) {
        this.bindPattern(s.name);
        if (A.isSBind(s.name) && !A.isSUnderscore(s.name.id)) {
          const b = this.bindBinders.get(s.name);
          if (b !== undefined) groupBinders.set(s.name.id.toname(), b);
        }
      } else if (isSRefine(s as unknown)) {
        const rf = s as unknown as SRefine;
        this.bindType(rf.name.toname(), rf.l);
      }
    }
    if (this.probe === undefined) {
      for (const [nm, c] of seenContracts) {
        const b = groupBinders.get(nm);
        if (b !== undefined) this.refBinders.set(c, b);
      }
    }
    const groupEnv = new Map(this.env);
    for (const s of group) {
      if (A.isSContract(s)) {
        s.ann.visit(this);
      } else if (A.isSFun(s)) {
        const saved = this.saveScope();
        for (const a of s.args) {
          this.visitPatternAnns(a);
          this.bindPattern(a);
        }
        s.ann.visit(this);
        s.body.visit(this);
        this.restoreScope(saved);
        if (s._check !== undefined) deferred.push({ body: s._check, env: groupEnv });
      } else if (A.isSData(s)) {
        for (const m of s.mixins) m.visit(this);
        for (const v of s.variants) {
          if (A.isSVariant(v)) {
            for (const m of v.members) this.visitPatternAnns(m.bind);
          }
          for (const wm of v.withMembers) wm.visit(this);
        }
        for (const sm of s.sharedMembers) sm.visit(this);
        if (s._check !== undefined) deferred.push({ body: s._check, env: groupEnv });
      } else if (A.isSRec(s)) {
        this.visitPatternAnns(s.name);
        s.value.visit(this);
      } else if (A.isSCheck(s)) {
        deferred.push({ body: s.body, env: groupEnv });
      } else if (isSRefine(s as unknown)) {
        const rf = s as unknown as SRefine;
        const saved = this.saveScope();
        for (const vp of rf.valParams) {
          this.visitPatternAnns(vp);
          this.bindPattern(vp);
        }
        rf.baseAnn.visit(this);
        if (rf.valBind) {
          this.visitPatternAnns(rf.valBind);
          this.bindPattern(rf.valBind);
        }
        if (rf.body) rf.body.visit(this);
        this.restoreScope(saved);
        if (rf._check) rf._check.visit(this);
      }
    }
  }
}

class ScopeRenamer extends StaticMapVisitor {
  constructor(private readonly r: ScopeResolver) {
    super();
  }

  private refName(node: object, id: A.Name): A.Name {
    const b = this.r.refBinders.get(node);
    if (b !== undefined && b.internal !== b.surface) return new A.SName((id as A.SName).l, b.internal);
    return id.visit(this);
  }

  sId(node: A.SId): A.Expr {
    return new A.SId(node.l, this.refName(node, node.id));
  }

  sIdVar(node: A.SIdVar): A.Expr {
    return new A.SIdVar(node.l, this.refName(node, node.id));
  }

  sIdLetrec(node: A.SIdLetrec): A.Expr {
    return new A.SIdLetrec(node.l, this.refName(node, node.id), node.safe);
  }

  sAssign(node: A.SAssign): A.Expr {
    return new A.SAssign(node.l, this.refName(node, node.id), node.value.visit(this));
  }

  sContract(node: A.SContract): A.Expr {
    return new A.SContract(node.l, this.refName(node, node.name), node.params.map((p) => p.visit(this)), node.ann.visit(this));
  }

  sBind(node: A.SBind): A.Bind {
    const b = this.r.bindBinders.get(node);
    const id = b !== undefined && b.internal !== b.surface ? new A.SName((node.id as A.SName).l, b.internal) : node.id.visit(this);
    return new A.SBind(node.l, node.shadows, id, node.ann.visit(this));
  }

  sFun(node: A.SFun): A.Expr {
    const out = super.sFun(node) as A.SFun;
    const b = this.r.bindBinders.get(node);
    if (b !== undefined && b.internal !== b.surface) out.name = b.internal;
    return out;
  }

  sApp(node: A.SApp): A.Expr {
    const out = super.sApp(node);
    copyNormalizerMarks(node, out);
    return out;
  }
}

export function resolveStaticScope(
  prog: A.Program,
  rootOrigins: ReadonlyMap<string, ValueOriginInfo>,
  enforceShadow: boolean
): ResolvedStaticScope {
  const r = new ScopeResolver(rootOrigins, enforceShadow);
  const topStmts = A.isSBlock(prog.block) ? prog.block.stmts : [prog.block];
  r.walkBlock(topStmts);
  const postTopValOrigins = new Map<string, ValueOriginInfo>();
  const topInternalBySurface = new Map<string, string>();
  for (const [k, e] of r.env) {
    postTopValOrigins.set(k, e.origin);
    if (e.binder !== undefined && e.binder.internal !== k) topInternalBySurface.set(k, e.binder.internal);
  }
  if (!r.renamedAny) {
    return { program: prog, postTopValOrigins, topInternalBySurface, renamed: false };
  }
  const renamedBlock = prog.block.visit(new ScopeRenamer(r));
  const program = new A.SProgram(
    prog.l,
    prog._use,
    prog._provide,
    prog.providedTypes,
    prog.provides,
    prog.imports,
    renamedBlock
  );
  return { program, postTopValOrigins, topInternalBySurface, renamed: true };
}

export function rekeyScopedTopValues<V>(
  values: Map<string, V>,
  topInternalBySurface: ReadonlyMap<string, string>
): void {
  if (topInternalBySurface.size === 0 && ![...values.keys()].some(isInternalScopeName)) return;
  const entries = [...values.entries()];
  values.clear();
  for (const [k, v] of entries) {
    if (!isInternalScopeName(k)) values.set(k, v);
  }
  for (const [surface, internal] of topInternalBySurface) {
    const hit = entries.find(([k]) => k === internal);
    if (hit !== undefined) values.set(surface, hit[1]);
  }
}
