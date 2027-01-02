import * as A from '../ast';
import { amdRequire, setModulePath } from '../interop/amd';
import { parseDataWithGrammar, ParseFailure, ParseNode } from '../parse-pyret';
import * as PP from '../pprint';
import { Either } from '../shared';
import { Loc } from '../srcloc';
import { StaticCompileError } from './errors';
import { extractResourceCsvOptions, ResourceCsvOptions } from './resource-loader';

export class ASingStr extends A.AnnBase {
  get $name(): 'a-sing-str' { return 'a-sing-str'; }
  constructor(public l: Loc, public value: string) { super(); }
  visit(visitor: any): any {
    return typeof visitor.aSingStr === 'function' ? visitor.aSingStr(this) : this;
  }
  label(): string { return 'a-sing-str'; }
  tosource(): any { return PP.str(JSON.stringify(this.value)); }
}

export class AKeyField extends A.AFieldBase {
  get $name(): 'a-key-field' { return 'a-key-field'; }
  constructor(public l: Loc, public keyVar: A.Name, public ann: A.Ann) { super(); }
  visit(visitor: any): any {
    return typeof visitor.aKeyField === 'function' ? visitor.aKeyField(this) : this;
  }
  label(): string { return 'a-key-field'; }
  tosource(): any {
    return PP.str(`[${this.keyVar.toname()}] :: `).append(this.ann.tosource());
  }
}

export type RowTailSpec =
  | { readonly kind: 'slush'; readonly ty?: A.Ann }
  | { readonly kind: 'row-var'; readonly ann: A.Ann };

export class ARecordRow extends A.ARecord {
  constructor(
    l: Loc,
    fields: A.AField[],
    public keyFields: AKeyField[],
    public rowTail?: RowTailSpec
  ) {
    super(l, fields);
  }
  visit(visitor: any): any {
    return typeof visitor.aRecordRow === 'function' ? visitor.aRecordRow(this) : super.visit(visitor);
  }
}

export class SSection extends A.ExprBase {
  get $name(): 's-section' { return 's-section'; }
  constructor(public l: Loc, public text: string) { super(); }
  visit(visitor: any): any {
    return typeof visitor.sSection === 'function' ? visitor.sSection(this) : this;
  }
  label(): string { return 's-section'; }
  tosource(): any { return PP.str('@section: ' + JSON.stringify(this.text)); }
}

export class SRefine extends A.ExprBase {
  get $name(): 's-refine' { return 's-refine'; }
  constructor(
    public l: Loc,
    public name: A.Name,
    public params: A.Name[],
    public valParams: A.Bind[],
    public baseAnn: A.Ann,
    public valBind: A.Bind | undefined,
    public doc: string,
    public body: A.Expr | undefined,
    public _checkLoc: Loc | undefined,
    public _check: A.Expr | undefined,
    public blocky: boolean
  ) {
    super();
  }
  visit(visitor: any): any {
    return typeof visitor.sRefine === 'function' ? visitor.sRefine(this) : this;
  }
  label(): string { return 's-refine'; }
  tosource(): any {
    let head = PP.str('refine ').append(this.name.tosource());
    if (this.params.length > 0) {
      head = head
        .append(PP.langle)
        .append(PP.separate(PP.commabreak, this.params.map((p) => p.tosource())))
        .append(PP.rangle);
    }
    if (this.valParams.length > 0) {
      head = head
        .append(PP.lparen)
        .append(PP.separate(PP.commabreak, this.valParams.map((vp) => vp.tosource())))
        .append(PP.rparen);
    }
    head = head.append(PP.str(' from ')).append(this.baseAnn.tosource());
    if (this.valBind === undefined || this.body === undefined) {
      return head;
    }
    const header = head
      .append(PP.lparen)
      .append(this.valBind.tosource())
      .append(PP.rparen)
      .append(this.blocky ? PP.str(' block:') : PP.str(':'));
    const docPart =
      this.doc && this.doc.length > 0
        ? A.strDoc.append(PP.str(JSON.stringify(this.doc))).append(PP.hardline)
        : PP.mtDoc;
    const footer =
      this._check === undefined
        ? A.strEnd
        : PP.surround(A.INDENT, 1, A.strWhere, this._check.tosource(), A.strEnd);
    return PP.surround(A.INDENT, 1, header, docPart.append(this.body.tosource()), footer);
  }
}

export class SAs extends A.ExprBase {
  get $name(): 's-as' { return 's-as'; }
  constructor(public l: Loc, public expr: A.Expr, public ann: A.Ann) { super(); }
  visit(visitor: any): any {
    return typeof visitor.sAs === 'function' ? visitor.sAs(this) : this;
  }
  label(): string { return 's-as'; }
  tosource(): any {
    return this.expr.tosource().append(PP.str(' as ')).append(this.ann.tosource());
  }
}

export class AValApp extends A.AnnBase {
  get $name(): 'a-val-app' { return 'a-val-app'; }
  constructor(public l: Loc, public ann: A.Ann, public valArgs: A.Expr[]) { super(); }
  visit(visitor: any): any {
    return typeof visitor.aValApp === 'function' ? visitor.aValApp(this) : this;
  }
  label(): string { return 'a-val-app'; }
  tosource(): any {
    const inner = this.valArgs.map((a) => a.tosource());
    let argsDoc = inner.length > 0 ? inner[0] : PP.str('');
    for (let i = 1; i < inner.length; i++) {
      argsDoc = argsDoc.append(PP.str(', ')).append(inner[i]);
    }
    return this.ann.tosource().append(PP.str('(')).append(argsDoc).append(PP.str(')'));
  }
}

export function isASingStr(x: any): x is ASingStr { return x instanceof ASingStr; }
export function isAKeyField(x: any): x is AKeyField { return x instanceof AKeyField; }
export function isARecordRow(x: any): x is ARecordRow { return x instanceof ARecordRow; }
export function isSSection(x: any): x is SSection { return x instanceof SSection; }
export function isSRefine(x: any): x is SRefine { return x instanceof SRefine; }
export function isSAs(x: any): x is SAs { return x instanceof SAs; }
export function isAValApp(x: any): x is AValApp { return x instanceof AValApp; }

let staticParserConfigured = false;
let staticParserMod: any = undefined;

function ensureStaticParserPath(): void {
  if (staticParserConfigured) return;
  staticParserConfigured = true;
  if (typeof process !== 'undefined' && process.versions && process.versions.node) {
    try {
      const fsMod = require('fs');
      const pathMod = require('path');
      const rootCandidates = [
        pathMod.join(__dirname, '..', '..', '..'),
        pathMod.join(__dirname, '..', '..', '..', '..'),
      ];
      for (const langRoot of rootCandidates) {
        const candidate = pathMod.join(langRoot, 'build', 'ts-compiler', 'js', 'static-pyret-parser.js');
        if (fsMod.existsSync(candidate)) {
          setModulePath('pyret-base/js/static-pyret-parser', candidate);
          return;
        }
      }
    } catch (_e) {
    }
  }
}

function getStaticParser(): any {
  if (staticParserMod === undefined) {
    ensureStaticParserPath();
    staticParserMod = amdRequire('pyret-base/js/static-pyret-parser');
  }
  return staticParserMod;
}

function colTokenToString(
  tok: ParseNode,
  symbolFn: (t: ParseNode) => string,
  stringFn: (t: ParseNode) => string
): string {
  return tok.name === 'STRING' ? stringFn(tok) : symbolFn(tok);
}

function colTokenToName(
  tok: ParseNode,
  posFn: (p: any) => any,
  nameFn: (t: ParseNode) => A.Name,
  stringFn: (t: ParseNode) => string
): A.Name {
  if (tok.name === 'STRING') {
    return new A.SName(posFn(tok.pos), stringFn(tok));
  }
  return nameFn(tok);
}

let lezerParserMod: any = undefined;
function getLezerParser(): any {
  if (lezerParserMod === undefined) {
    try {
      lezerParserMod = amdRequire('pyret-base/js/static-lezer-parser');
    } catch (_e) {
      lezerParserMod = null;
    }
  }
  return lezerParserMod;
}

function lezerParse(toks: any, data: string): ParseNode | undefined {
  const lezerMod = getLezerParser();
  if (!lezerMod || typeof lezerMod.parseToRnglr !== 'function') return undefined;
  try {
    return lezerMod.parseToRnglr(toks, data);
  } catch (le: any) {
    if (le && le.lezerParseError) return undefined;
    throw le;
  }
}

export function maybeStaticSurfaceParse(code: string, uri: string): Either<ParseFailure, A.Program> {
  const getGrammar = () => {
    const mod = getStaticParser();
    return mod.StaticPyretGrammar ?? mod.Grammar;
  };
  return parseDataWithGrammar(
    code,
    uri,
    getGrammar,
    ({ tr, pos, name, symbol, string }) => ({
    'prelude': (node: ParseNode) => {
      let use: any = undefined;
      let provides: any = undefined;
      let provideTypes: any = undefined;
      const allProvides: any[] = [];
      const imports: any[] = [];
      for (const kid of node.kids) {
        if (kid.name === 'use-stmt') {
          use = tr(kid);
        } else if (provideTypes === undefined && kid.kids[0].name === 'provide-types-stmt') {
          provideTypes = tr(kid);
        } else if (provides === undefined && kid.kids[0].name === 'provide-vals-stmt') {
          provides = tr(kid);
        } else if (kid.kids[0].name === 'provide-block') {
          allProvides.push(tr(kid));
        } else if (kid.kids[0].name === 'INCLUDE' || kid.kids[0].name === 'IMPORT' || kid.kids[0].name === 'resource-stmt') {
          imports.push(tr(kid));
        }
      }
      if (provides === undefined) provides = new A.SProvideNone(pos(node.pos));
      if (provideTypes === undefined) provideTypes = new A.SProvideTypesNone(pos(node.pos));
      return { use, provides, provideTypes, allProvides, imports };
    },
    'import-stmt': (node: ParseNode) => {
      if (node.kids[0].name === 'resource-stmt') {
        return tr(node.kids[0]);
      }
      if (node.kids[node.kids.length - 2].name === 'AS') {
        if (node.kids.length === 4) {
          return new A.SImport(pos(node.pos), tr(node.kids[1]), name(node.kids[3]));
        }
        return new A.SImportTypes(pos(node.pos), tr(node.kids[1]), name(node.kids[3]), name(node.kids[5]));
      }
      if (node.kids[0].name === 'INCLUDE' && node.kids[1].name === 'FROM') {
        let skippedLast = 1;
        if (node.kids[node.kids.length - 2].name === 'COMMA') skippedLast++;
        const specs: any[] = [];
        for (let i = 4; i < node.kids.length - skippedLast; i += 2) {
          specs.push(tr(node.kids[i]));
        }
        return new A.SIncludeFrom(pos(node.pos), tr(node.kids[2]), specs);
      }
      if (node.kids[0].name === 'INCLUDE') {
        return new A.SInclude(pos(node.pos), tr(node.kids[1]));
      }
      return new A.SImportFields(pos(node.pos), tr(node.kids[1]), tr(node.kids[3]));
    },
    'string-ann': (node: ParseNode) => new ASingStr(pos(node.pos), string(node.kids[0])),
    'ann-field': (node: ParseNode) => {
      if (node.kids[0].name === 'LBRACK') {
        return new AKeyField(pos(node.pos), name(node.kids[1]), tr(node.kids[4]));
      }
      const fieldName = colTokenToString(node.kids[0], symbol, string);
      return new A.AField(pos(node.pos), fieldName, tr(node.kids[2]));
    },
    'row-tail': (node: ParseNode): RowTailSpec => {
      if (node.kids[1].name === 'DOTDOTDOT') {
        if (node.kids.length === 3) {
          return { kind: 'slush', ty: tr(node.kids[2]) };
        }
        return { kind: 'slush' };
      }
      return { kind: 'row-var', ann: tr(node.kids[1]) };
    },
    'record-ann': (node: ParseNode) => {
      const rawItems: any[] = tr(node.kids[1]);
      const fields: A.AField[] = [];
      const keyFields: AKeyField[] = [];
      for (const item of rawItems) {
        if (isAKeyField(item)) keyFields.push(item);
        else fields.push(item);
      }
      let rowTail: RowTailSpec | undefined = undefined;
      if (node.kids.length === 4) {
        rowTail = tr(node.kids[2]);
      }
      if (keyFields.length === 0 && rowTail === undefined) {
        return new A.ARecord(pos(node.pos), fields);
      }
      return new ARecordRow(pos(node.pos), fields, keyFields, rowTail);
    },
    'table-header': (node: ParseNode) => {
      const colName = colTokenToString(node.kids[0], symbol, string);
      if (node.kids.length === 3) {
        return new A.SFieldName(pos(node.pos), colName, tr(node.kids[2]));
      }
      return new A.SFieldName(pos(node.pos), colName, new A.ABlank());
    },
    'column-order': (node: ParseNode) => {
      const column = colTokenToName(node.kids[0], pos, name, string);
      const direction = node.kids[1].name === 'ASCENDING'
        ? new A.ASCENDING()
        : new A.DESCENDING();
      return new A.SColumnSort(pos(node.pos), column, direction);
    },
    'table-select': (node: ParseNode) => {
      const columns: A.Name[] = [];
      for (let i = 1; i < node.kids.length - 3; i += 2) {
        columns.push(colTokenToName(node.kids[i], pos, name, string));
      }
      const table = tr(node.kids[node.kids.length - 2]);
      return new A.STableSelect(pos(node.pos), columns, table);
    },
    'table-extract': (node: ParseNode) => {
      return new A.STableExtract(
        pos(node.pos),
        colTokenToName(node.kids[1], pos, name, string),
        tr(node.kids[3])
      );
    },
    'table-extend-field': (node: ParseNode) => {
      const kStr = node.kids[0].name === 'STRING' ? string(node.kids[0]) : tr(node.kids[0]);
      if (node.kids.length === 3) {
        return new A.STableExtendField(pos(node.pos), kStr, tr(node.kids[2]), new A.ABlank());
      } else if (node.kids.length === 5 && node.kids[1].name === 'COLONCOLON') {
        return new A.STableExtendField(pos(node.pos), kStr, tr(node.kids[4]), tr(node.kids[2]));
      } else if (node.kids.length === 5) {
        return new A.STableExtendReducer(
          pos(node.pos),
          kStr,
          tr(node.kids[2]),
          colTokenToName(node.kids[4], pos, name, string),
          new A.ABlank()
        );
      } else {
        return new A.STableExtendReducer(
          pos(node.pos),
          kStr,
          tr(node.kids[4]),
          colTokenToName(node.kids[6], pos, name, string),
          tr(node.kids[2])
        );
      }
    },
    'load-table-spec': (node: ParseNode) => {
      if (node.kids[0].name === 'SANITIZE') {
        return new A.SSanitize(
          pos(node.pos),
          colTokenToName(node.kids[1], pos, name, string),
          tr(node.kids[3])
        );
      }
      return new A.STableSrc(pos(node.pos), tr(node.kids[1]));
    },
    'resource-stmt': (node: ParseNode) => {
      const loc = pos(node.pos);
      const kw = symbol(node.kids[0]);
      if (kw !== 'resource') {
        throw new StaticCompileError('parse-error', `Expected 'resource', got '${kw}'`, loc);
      }
      const kind = symbol(node.kids[1]);
      const argExprs: A.Expr[] = [];
      for (let i = 3; i < node.kids.length - 3; i += 2) {
        argExprs.push(tr(node.kids[i]));
      }
      const alias = name(node.kids[node.kids.length - 1]);
      if (kind === 'csv-url') {
        if (argExprs.length < 1 || argExprs.length > 2) {
          throw new StaticCompileError('malformed-resource', "'resource csv-url(...)' expects 1 or 2 arguments", loc);
        }
        const uExpr = argExprs[0];
        if (!A.isSStr(uExpr)) {
          throw new StaticCompileError('malformed-resource', "First argument to 'resource csv-url(...)' must be a string literal URL", uExpr.l);
        }
        const opts: ResourceCsvOptions = argExprs.length === 2 ? extractResourceCsvOptions(argExprs[1]) : {};
        const specImp = new A.SSpecialImport(loc, 'resource-csv-url', [uExpr.s, JSON.stringify(opts)]);
        return new A.SImport(loc, specImp, alias);
      }
      if (kind === 'csv-file') {
        if (argExprs.length < 2 || argExprs.length > 3) {
          throw new StaticCompileError('malformed-resource', "'resource csv-file(...)' expects 2 or 3 arguments", loc);
        }
        const bExpr = argExprs[0];
        const rExpr = argExprs[1];
        if (!A.isSStr(bExpr) || !A.isSStr(rExpr)) {
          throw new StaticCompileError('malformed-resource', "First two arguments to 'resource csv-file(...)' must be string literals", loc);
        }
        const opts: ResourceCsvOptions = argExprs.length === 3 ? extractResourceCsvOptions(argExprs[2]) : {};
        const specImp = new A.SSpecialImport(loc, 'resource-csv-file', [bExpr.s, rExpr.s, JSON.stringify(opts)]);
        return new A.SImport(loc, specImp, alias);
      }
      throw new StaticCompileError('malformed-resource', `Unknown resource kind '${kind}' (supported: csv-url, csv-file)`, loc);
    },
    'section-expr': (node: ParseNode) => new SSection(pos(node.pos), string(node.kids[1])) as unknown as A.Expr,
    'refine-val-params': (node: ParseNode) => {
      const out: A.Bind[] = [];
      for (let i = 1; i < node.kids.length - 1; i += 2) {
        out.push(tr(node.kids[i]));
      }
      return out;
    },
    'refine-expr': (node: ParseNode) => {
      const rName = name(node.kids[1]);
      const tyParams: A.Name[] = tr(node.kids[2]);
      let valParams: A.Bind[] = [];
      let fromIdx = 3;
      if (node.kids[3].name === 'refine-val-params') {
        valParams = tr(node.kids[3]);
        fromIdx = 4;
      }
      const baseAnn: A.Ann = tr(node.kids[fromIdx + 1]);
      if (node.kids.length === fromIdx + 2) {
        return new SRefine(
          pos(node.pos),
          rName,
          tyParams,
          valParams,
          baseAnn,
          undefined,
          '',
          undefined,
          undefined,
          undefined,
          false
        ) as unknown as A.Expr;
      }
      const valBind: A.Bind = tr(node.kids[fromIdx + 3]);
      const blocky = node.kids[fromIdx + 5].name === 'BLOCK';
      const doc: string = tr(node.kids[fromIdx + 6]);
      const body: A.Expr = tr(node.kids[fromIdx + 7]);
      const checkRes = tr(node.kids[fromIdx + 8]);
      return new SRefine(
        pos(node.pos),
        rName,
        tyParams,
        valParams,
        baseAnn,
        valBind,
        doc,
        body,
        checkRes[0],
        checkRes[1],
        blocky
      ) as unknown as A.Expr;
    },
    'as-or-expr': (node: ParseNode) => tr(node.kids[0]),
    'as-expr': (node: ParseNode) => new SAs(pos(node.pos), tr(node.kids[0]), tr(node.kids[2])) as unknown as A.Expr,
    'val-ann-arg': (node: ParseNode) => {
      let cur: A.Expr = new A.SId(pos(node.kids[0].pos), name(node.kids[0]));
      for (let i = 2; i < node.kids.length; i += 2) {
        cur = new A.SDot(pos(node.pos), cur, symbol(node.kids[i]));
      }
      return cur;
    },
    'comma-val-ann-args': (node: ParseNode) => {
      const out: A.Expr[] = [];
      for (let i = 0; i < node.kids.length; i += 2) {
        out.push(tr(node.kids[i]));
      }
      return out;
    },
    'val-app-ann': (node: ParseNode) => new AValApp(pos(node.pos), tr(node.kids[0]), tr(node.kids[2])) as unknown as A.Ann,
  }),
  lezerParse);
}

export function staticSurfaceParse(code: string, uri: string): A.Program {
  const res = maybeStaticSurfaceParse(code, uri);
  if (res.$name === 'left') {
    const exn = res.v.exn as any;
    if (exn && typeof exn.message === 'string') {
      const lineNo = exn.loc && typeof exn.loc.startLine === 'number' ? exn.loc.startLine : -1;
      const lines = code.split(/\r?\n/);
      const srcLine = lineNo >= 1 && lineNo <= lines.length ? lines[lineNo - 1] : '';
      const isIfLine = /^\s*(?:else\s+)?if\b/.test(srcLine);
      const aroundEq =
        exn.nextToken === '=' ||
        exn.message.includes('"="') ||
        (isIfLine && /(?:^|[^=!<>:])=(?!=)/.test(srcLine));
      if (isIfLine && aroundEq && !exn.message.includes("use '=='")) {
        exn.message += " (Hint: '=' defines a name; use '==' to compare values)";
      }
    }
    throw exn;
  }
  return res.v;
}
