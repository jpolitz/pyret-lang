import * as A from '../ast';
import { Loc } from '../srcloc';
import { StaticMapVisitor } from './ast-visitors';
import { checkNoMixedBinops, unwrapParens } from './infer-prepass';
import { SAs, isSRefine, isSSection } from './parse';

const curriedApps = new WeakSet<A.SApp>();
const loweredForApps = new WeakSet<A.SApp>();

export function isCurriedApp(e: A.Expr): boolean {
  return A.isSApp(e) && curriedApps.has(e);
}

export function isLoweredForApp(e: A.Expr): e is A.SApp {
  return A.isSApp(e) && loweredForApps.has(e);
}

export function copyNormalizerMarks(from: A.Expr, to: A.Expr): void {
  if (!A.isSApp(from) || !A.isSApp(to)) return;
  if (curriedApps.has(from)) curriedApps.add(to);
  if (loweredForApps.has(from)) loweredForApps.add(to);
}

function isUnderscoreExpr(e0: A.Expr): boolean {
  const e = unwrapParens(e0);
  return A.isSId(e) && A.isSUnderscore(e.id);
}

function curryLam(loc: Loc, params: A.Bind[], body: A.Expr): A.SLam {
  return new A.SLam(loc, '', [], params, new A.ABlank(), '', body, undefined, undefined, false);
}

class SurfaceNormalizer extends StaticMapVisitor {
  private nextCurryId = 0;
  private readonly rawCurriedApps = new WeakSet<A.SApp>();
  private readonly rawForApps = new WeakSet<A.SApp>();

  private curryParam(loc: Loc): { bind: A.SBind; ref: A.SId } {
    const nm = new A.SName(loc, `$uc_${this.nextCurryId++}`);
    return {
      bind: new A.SBind(loc, false, nm, new A.ABlank()),
      ref: new A.SId(loc, nm),
    };
  }

  private curryArgs(args: A.Expr[], params: A.Bind[]): { args: A.Expr[]; any: boolean } {
    let any = false;
    const out = args.map((a) => {
      if (!isUnderscoreExpr(a)) return a;
      any = true;
      const p = this.curryParam(a.l);
      params.push(p.bind);
      return p.ref;
    });
    return { args: out, any };
  }

  private curryOne(expr: A.Expr, sub: A.Expr, rebuild: (ref: A.SId) => A.Expr): A.SLam | undefined {
    if (!isUnderscoreExpr(sub)) return undefined;
    const p = this.curryParam(sub.l);
    return curryLam(expr.l, [p.bind], rebuild(p.ref));
  }

  private curryApp(expr: A.SApp): A.SLam | undefined {
    const fnUnw = unwrapParens(expr._fun);
    if (A.isSDot(fnUnw) && isUnderscoreExpr(fnUnw.obj)) {
      const recvP = this.curryParam(fnUnw.obj.l);
      const params: A.Bind[] = [recvP.bind];
      const { args, any } = this.curryArgs(expr.args, params);
      const body = new A.SApp(expr.l, new A.SDot(fnUnw.l, recvP.ref, fnUnw.field), args);
      if (any) this.rawCurriedApps.add(body);
      return curryLam(expr.l, params, body);
    }
    const fnUnder = isUnderscoreExpr(expr._fun);
    if (!fnUnder && !expr.args.some(isUnderscoreExpr)) return undefined;
    const params: A.Bind[] = [];
    let newFn = expr._fun;
    if (fnUnder) {
      const fp = this.curryParam(expr._fun.l);
      params.push(fp.bind);
      newFn = fp.ref;
    }
    const { args, any } = this.curryArgs(expr.args, params);
    const body = new A.SApp(expr.l, newFn, args);
    if (any) this.rawCurriedApps.add(body);
    return curryLam(expr.l, params, body);
  }

  private curryTwo(
    expr: A.Expr,
    a: A.Expr,
    b: A.Expr,
    rebuild: (a: A.Expr, b: A.Expr) => A.Expr
  ): A.SLam | undefined {
    const aUnder = isUnderscoreExpr(a);
    const bUnder = isUnderscoreExpr(b);
    if (!aUnder && !bUnder) return undefined;
    const params: A.Bind[] = [];
    let newA = a;
    let newB = b;
    if (aUnder) {
      const p = this.curryParam(a.l);
      params.push(p.bind);
      newA = p.ref;
    }
    if (bUnder) {
      const p = this.curryParam(b.l);
      params.push(p.bind);
      newB = p.ref;
    }
    return curryLam(expr.l, params, rebuild(newA, newB));
  }

  sParen(node: A.SParen): A.Expr {
    return node.expr.visit(this);
  }

  sUserBlock(node: A.SUserBlock): A.Expr {
    return node.body.visit(this);
  }

  sFor(node: A.SFor): A.Expr {
    const lamArg = new A.SLam(
      node.l,
      '',
      [],
      node.bindings.map((b) => b.bind),
      node.ann,
      '',
      node.body,
      undefined,
      undefined,
      node.blocky
    );
    const app = new A.SApp(node.l, node.iterator, [lamArg, ...node.bindings.map((b) => b.value)]);
    this.rawForApps.add(app);
    return app.visit(this);
  }

  sOp(node: A.SOp): A.Expr {
    checkNoMixedBinops(node.l, node.opL, node.op, node.left);
    checkNoMixedBinops(node.l, node.opL, node.op, node.right);
    const c = this.curryTwo(node, node.left, node.right, (l, r) => new A.SOp(node.l, node.opL, node.op, l, r));
    if (c !== undefined) return c.visit(this);
    if (node.op === 'op^') {
      return new A.SApp(node.l, node.right, [node.left]).visit(this);
    }
    return super.sOp(node);
  }

  sApp(node: A.SApp): A.Expr {
    const c = this.curryApp(node);
    if (c !== undefined) return c.visit(this);
    const out = super.sApp(node);
    if (this.rawCurriedApps.has(node) && A.isSApp(out)) curriedApps.add(out);
    if (this.rawForApps.has(node) && A.isSApp(out)) loweredForApps.add(out);
    return out;
  }

  sDot(node: A.SDot): A.Expr {
    const c = this.curryOne(node, node.obj, (r) => new A.SDot(node.l, r, node.field));
    return c !== undefined ? c.visit(this) : super.sDot(node);
  }

  sBracket(node: A.SBracket): A.Expr {
    const c = this.curryTwo(node, node.obj, node.key, (o, k) => new A.SBracket(node.l, o, k));
    return c !== undefined ? c.visit(this) : super.sBracket(node);
  }

  sTupleGet(node: A.STupleGet): A.Expr {
    const c = this.curryOne(node, node.tup, (r) => new A.STupleGet(node.l, r, node.index, node.indexLoc));
    return c !== undefined ? c.visit(this) : super.sTupleGet(node);
  }

  sExtend(node: A.SExtend): A.Expr {
    const c = this.curryOne(node, node.supe, (r) => new A.SExtend(node.l, r, node.fields));
    return c !== undefined ? c.visit(this) : super.sExtend(node);
  }

  sGetBang(node: A.SGetBang): A.Expr {
    const c = this.curryOne(node, node.obj, (r) => new A.SGetBang(node.l, r, node.field));
    return c !== undefined ? c.visit(this) : super.sGetBang(node);
  }

  sUpdate(node: A.SUpdate): A.Expr {
    const c = this.curryOne(node, node.supe, (r) => new A.SUpdate(node.l, r, node.fields));
    return c !== undefined ? c.visit(this) : super.sUpdate(node);
  }

  sAs(node: SAs): A.Expr {
    const c = this.curryOne(
      node as unknown as A.Expr,
      node.expr,
      (r) => new SAs(node.l, r, node.ann) as unknown as A.Expr
    );
    return c !== undefined ? c.visit(this) : super.sAs(node);
  }
}

function okLastStatic(s: A.Expr): boolean {
  return !(
    A.isSLet(s) ||
    A.isSVar(s) ||
    A.isSRec(s) ||
    A.isSFun(s) ||
    A.isSData(s) ||
    A.isSContract(s) ||
    A.isSCheck(s) ||
    A.isSType(s) ||
    A.isSNewtype(s) ||
    isSRefine(s as unknown)
  );
}

function appendNothingIfNecessary(program: A.Program): A.Program {
  const body = program.block;
  if (!A.isSBlock(body)) return program;
  const real = body.stmts.filter((s) => !isSSection(s as unknown));
  if (real.length > 0 && okLastStatic(real[real.length - 1])) return program;
  return new A.SProgram(
    program.l,
    program._use,
    program._provide,
    program.providedTypes,
    program.provides,
    program.imports,
    new A.SBlock(body.l, [...body.stmts, new A.SPrimVal(body.l, 'nothing')])
  );
}

export function normalizeStaticSurface(program: A.Program): A.Program {
  return appendNothingIfNecessary(program.visit(new SurfaceNormalizer()));
}
