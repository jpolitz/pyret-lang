import * as A from '../ast';
import { DefaultIterVisitor, DefaultMapVisitor } from '../ast-visitors';
import {
  AKeyField,
  ARecordRow,
  ASingStr,
  AValApp,
  RowTailSpec,
  SAs,
  SRefine,
  SSection,
} from './parse';

export class StaticMapVisitor extends DefaultMapVisitor {
  aSingStr(node: ASingStr): A.Ann {
    return node as unknown as A.Ann;
  }

  aKeyField(node: AKeyField): A.AField {
    return new AKeyField(node.l, node.keyVar.visit(this), node.ann.visit(this)) as unknown as A.AField;
  }

  aRecordRow(node: ARecordRow): A.Ann {
    let rowTail: RowTailSpec | undefined;
    if (node.rowTail === undefined) {
      rowTail = undefined;
    } else if (node.rowTail.kind === 'slush') {
      rowTail = { kind: 'slush', ty: this.option(node.rowTail.ty) };
    } else {
      rowTail = { kind: 'row-var', ann: node.rowTail.ann.visit(this) };
    }
    return new ARecordRow(
      node.l,
      node.fields.map((f) => f.visit(this)),
      node.keyFields.map((k) => k.visit(this)),
      rowTail
    );
  }

  sSection(node: SSection): A.Expr {
    return node as unknown as A.Expr;
  }

  sRefine(node: SRefine): A.Expr {
    return new SRefine(
      node.l,
      node.name.visit(this),
      node.params.map((p) => p.visit(this)),
      node.valParams.map((b) => b.visit(this)),
      node.baseAnn.visit(this),
      this.option(node.valBind),
      node.doc,
      this.option(node.body),
      node._checkLoc,
      this.option(node._check),
      node.blocky
    ) as unknown as A.Expr;
  }

  sAs(node: SAs): A.Expr {
    return new SAs(node.l, node.expr.visit(this), node.ann.visit(this)) as unknown as A.Expr;
  }

  aValApp(node: AValApp): A.Ann {
    return new AValApp(node.l, node.ann.visit(this), node.valArgs.map((a) => a.visit(this))) as unknown as A.Ann;
  }
}

export class StaticIterVisitor extends DefaultIterVisitor {
  aSingStr(_node: ASingStr): boolean {
    return true;
  }

  aKeyField(node: AKeyField): boolean {
    return node.keyVar.visit(this) && node.ann.visit(this);
  }

  aRecordRow(node: ARecordRow): boolean {
    if (!node.fields.every((f) => f.visit(this))) return false;
    if (!node.keyFields.every((k) => k.visit(this))) return false;
    if (node.rowTail === undefined) return true;
    if (node.rowTail.kind === 'slush') return this.option(node.rowTail.ty);
    return node.rowTail.ann.visit(this);
  }

  sSection(_node: SSection): boolean {
    return true;
  }

  sRefine(node: SRefine): boolean {
    return (
      node.name.visit(this) &&
      node.params.every((p) => p.visit(this)) &&
      node.valParams.every((b) => b.visit(this)) &&
      node.baseAnn.visit(this) &&
      this.option(node.valBind) &&
      this.option(node.body) &&
      this.option(node._check)
    );
  }

  sAs(node: SAs): boolean {
    return node.expr.visit(this) && node.ann.visit(this);
  }

  aValApp(node: AValApp): boolean {
    return node.ann.visit(this) && node.valArgs.every((a) => a.visit(this));
  }

  sMethodField(node: A.SMethodField): boolean {
    return (
      node.params.every((p) => p.visit(this)) &&
      node.args.every((a) => a.visit(this)) &&
      node.ann.visit(this) &&
      node.body.visit(this) &&
      this.option(node._check)
    );
  }
}
