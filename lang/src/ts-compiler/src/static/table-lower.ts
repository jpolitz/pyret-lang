import { Loc } from '../srcloc';
import {
  Expr,
  FixSig,
  PrimName,
  Ty,
  tyArrow,
  tyBool,
  tyData,
  tyNum,
  tyRow,
  tyStr,
  tyTable,
  tyTuple,
} from './ir';

type Env = readonly string[];
type EBuilder = (env: Env) => Expr;

function v(name: string, loc?: Loc): EBuilder {
  return (env: Env): Expr => {
    const idx = env.indexOf(name);
    if (idx < 0) {
      throw new Error(`Unbound IR builder var: ${name}`);
    }
    return { tag: 'bvar', idx, loc };
  };
}

function numExact(n: number, loc?: Loc): EBuilder {
  return (): Expr => ({
    tag: 'lit',
    lit: { tag: 'num', val: { tag: 'exact', num: BigInt(n), den: 1n } },
    loc,
  });
}

function boolLit(b: boolean, loc?: Loc): EBuilder {
  return (): Expr => ({ tag: 'lit', lit: { tag: 'bool', val: b }, loc });
}

function strVal(s: string, loc?: Loc): EBuilder {
  return (): Expr => ({
    tag: 'sub',
    expr: { tag: 'lit', lit: { tag: 'str', val: s }, loc },
    ty: tyStr,
    loc,
  });
}

function raiseMsg(msg: string, loc?: Loc): EBuilder {
  return (env: Env): Expr => ({
    tag: 'raise',
    expr: strVal(msg, loc)(env),
    loc,
  });
}

function primB(prim: PrimName, args: readonly EBuilder[], loc?: Loc): EBuilder {
  return (env: Env): Expr => ({
    tag: 'prim',
    prim,
    args: args.map((a) => a(env)),
    loc,
  });
}

function appB(fn: EBuilder, args: readonly EBuilder[], loc?: Loc): EBuilder {
  return (env: Env): Expr => ({
    tag: 'app',
    fn: fn(env),
    args: args.map((a) => a(env)),
    loc,
  });
}

function letB(name: string, ty: Ty, val: EBuilder, body: EBuilder, loc?: Loc): EBuilder {
  return (env: Env): Expr => ({
    tag: 'let',
    ty,
    val: val(env),
    body: body([name, ...env]),
    loc,
  });
}

function ifB(cond: EBuilder, thenBr: EBuilder, elseBr: EBuilder, loc?: Loc): EBuilder {
  return (env: Env): Expr => ({
    tag: 'if',
    cond: cond(env),
    thenBranch: thenBr(env),
    elseBranch: elseBr(env),
    loc,
  });
}

function seqB(first: EBuilder, second: EBuilder, loc?: Loc): EBuilder {
  return (env: Env): Expr => ({
    tag: 'seq',
    first: first(env),
    second: second(env),
    loc,
  });
}

function subB(expr: EBuilder, ty: Ty, loc?: Loc): EBuilder {
  return (env: Env): Expr => ({
    tag: 'sub',
    expr: expr(env),
    ty,
    loc,
  });
}

function lamB(params: readonly [string, Ty][], body: EBuilder, loc?: Loc): EBuilder {
  return (env: Env): Expr => ({
    tag: 'lam',
    params: params.map((p) => p[1]),
    body: body([...params.map((p) => p[0]), ...env]),
    loc,
  });
}

interface RecDefSpec {
  readonly name: string;
  readonly params: readonly [string, Ty][];
  readonly ret: Ty;
  readonly body: EBuilder;
}

function letrecB(defs: readonly RecDefSpec[], body: EBuilder, loc?: Loc): EBuilder {
  return (env: Env): Expr => {
    const recNames = defs.map((d) => d.name);
    const sigs: FixSig[] = defs.map((d) => ({
      params: d.params.map((p) => p[1]),
      ret: d.ret,
    }));
    const bodies: Expr[] = defs.map((d) =>
      d.body([...d.params.map((p) => p[0]), ...recNames, ...env])
    );
    return {
      tag: 'letrec',
      sigs,
      bodies,
      body: body([...recNames, ...env]),
      loc,
    };
  };
}

function listTyOf(listAdtId: number, elemTy: Ty): Ty {
  return tyData(listAdtId, [{ variance: 'cov', ty: elemTy }]);
}

function listEmptyB(listAdtId: number, elemTy: Ty, loc?: Loc): EBuilder {
  return (): Expr => ({
    tag: 'adt-ctor',
    adtId: listAdtId,
    varIdx: 0,
    tyArgs: [elemTy],
    allocId: 0,
    args: [],
    loc,
  });
}

function listLinkB(listAdtId: number, elemTy: Ty, hd: EBuilder, tl: EBuilder, loc?: Loc): EBuilder {
  return (env: Env): Expr => ({
    tag: 'adt-ctor',
    adtId: listAdtId,
    varIdx: 1,
    tyArgs: [elemTy],
    args: [hd(env), tl(env)],
    loc,
  });
}

function casesListB(
  listAdtId: number,
  elemTy: Ty,
  retTy: Ty,
  scrut: EBuilder,
  onEmpty: EBuilder,
  hdName: string,
  tlName: string,
  onLink: EBuilder,
  loc?: Loc
): EBuilder {
  return (env: Env): Expr => ({
    tag: 'cases',
    adtId: listAdtId,
    tyArgs: [elemTy],
    retTy,
    scrut: scrut(env),
    branches: [
      { varIdx: 0, body: onEmpty(env) },
      { varIdx: 1, body: onLink([hdName, tlName, ...env]) },
    ],
    loc,
  });
}

function checkTableHasDynamicColB(tblVar: string, colVar: string, loc?: Loc): EBuilder {
  return letB(
    '$cc',
    tyNum,
    (env) => ({ tag: 'table-col-count', tbl: v(tblVar, loc)(env), loc }),
    letrecB(
      [
        {
          name: '$chkCol',
          params: [['$ci', tyNum]],
          ret: tyBool,
          body: ifB(
            primB('num-ge', [v('$ci', loc), v('$cc', loc)], loc),
            subB(raiseMsg('Table missing column', loc), tyBool, loc),
            ifB(
              primB(
                'str-equal',
                [
                  (env) => ({ tag: 'table-col-name-n', tbl: v(tblVar, loc)(env), idx: v('$ci', loc)(env), loc }),
                  v(colVar, loc),
                ],
                loc
              ),
              boolLit(true, loc),
              appB(v('$chkCol', loc), [primB('num-add', [v('$ci', loc), numExact(1, loc)], loc)], loc),
              loc
            ),
            loc
          ),
        },
      ],
      appB(v('$chkCol', loc), [numExact(0, loc)], loc),
      loc
    ),
    loc
  );
}

export function buildRowColNamesFn(rowTy: Ty, listAdtId: number, loc?: Loc): Expr {
  const strListTy = listTyOf(listAdtId, tyStr);
  return lamB(
    [['$r', rowTy]],
    letrecB(
      [
        {
          name: '$loop',
          params: [
            ['$i', tyNum],
            ['$acc', strListTy],
          ],
          ret: strListTy,
          body: ifB(
            primB('num-lt', [v('$i', loc), numExact(0, loc)], loc),
            v('$acc', loc),
            appB(
              v('$loop', loc),
              [
                primB('num-sub', [v('$i', loc), numExact(1, loc)], loc),
                listLinkB(
                  listAdtId,
                  tyStr,
                  (env) => ({ tag: 'row-col-name-n', row: v('$r', loc)(env), idx: v('$i', loc)(env), loc }),
                  v('$acc', loc),
                  loc
                ),
              ],
              loc
            ),
            loc
          ),
        },
      ],
      appB(
        v('$loop', loc),
        [
          primB('num-sub', [(env) => ({ tag: 'row-col-count', row: v('$r', loc)(env), loc }), numExact(1, loc)], loc),
          listEmptyB(listAdtId, tyStr, loc),
        ],
        loc
      ),
      loc
    ),
    loc
  )([]);
}

export function buildTableColNamesFn(tblTy: Ty, listAdtId: number, loc?: Loc): Expr {
  const strListTy = listTyOf(listAdtId, tyStr);
  return lamB(
    [['$t', tblTy]],
    letrecB(
      [
        {
          name: '$loop',
          params: [
            ['$i', tyNum],
            ['$acc', strListTy],
          ],
          ret: strListTy,
          body: ifB(
            primB('num-lt', [v('$i', loc), numExact(0, loc)], loc),
            v('$acc', loc),
            appB(
              v('$loop', loc),
              [
                primB('num-sub', [v('$i', loc), numExact(1, loc)], loc),
                listLinkB(
                  listAdtId,
                  tyStr,
                  (env) => ({ tag: 'table-col-name-n', tbl: v('$t', loc)(env), idx: v('$i', loc)(env), loc }),
                  v('$acc', loc),
                  loc
                ),
              ],
              loc
            ),
            loc
          ),
        },
      ],
      appB(
        v('$loop', loc),
        [
          primB('num-sub', [(env) => ({ tag: 'table-col-count', tbl: v('$t', loc)(env), loc }), numExact(1, loc)], loc),
          listEmptyB(listAdtId, tyStr, loc),
        ],
        loc
      ),
      loc
    ),
    loc
  )([]);
}

export function buildTableAllRowsFn(tblTy: Ty, rowTy: Ty, listAdtId: number, loc?: Loc): Expr {
  const rowListTy = listTyOf(listAdtId, rowTy);
  return lamB(
    [['$t', tblTy]],
    letrecB(
      [
        {
          name: '$loop',
          params: [
            ['$i', tyNum],
            ['$acc', rowListTy],
          ],
          ret: rowListTy,
          body: ifB(
            primB('num-lt', [v('$i', loc), numExact(0, loc)], loc),
            v('$acc', loc),
            appB(
              v('$loop', loc),
              [
                primB('num-sub', [v('$i', loc), numExact(1, loc)], loc),
                listLinkB(
                  listAdtId,
                  rowTy,
                  subB(
                    (env) => ({ tag: 'table-row-n', tbl: v('$t', loc)(env), idx: v('$i', loc)(env), loc }),
                    rowTy,
                    loc
                  ),
                  v('$acc', loc),
                  loc
                ),
              ],
              loc
            ),
            loc
          ),
        },
      ],
      appB(
        v('$loop', loc),
        [
          primB('num-sub', [(env) => ({ tag: 'table-len', tbl: v('$t', loc)(env), loc }), numExact(1, loc)], loc),
          listEmptyB(listAdtId, rowTy, loc),
        ],
        loc
      ),
      loc
    ),
    loc
  )([]);
}

export function buildTableExtractColFn(
  tblTy: Ty,
  colArgTy: Ty,
  elemTy: Ty,
  listAdtId: number,
  loc?: Loc
): Expr {
  const elemListTy = listTyOf(listAdtId, elemTy);
  const coreLoop = letrecB(
    [
      {
        name: '$loop',
        params: [
          ['$i', tyNum],
          ['$acc', elemListTy],
        ],
        ret: elemListTy,
        body: ifB(
          primB('num-lt', [v('$i', loc), numExact(0, loc)], loc),
          v('$acc', loc),
          appB(
            v('$loop', loc),
            [
              primB('num-sub', [v('$i', loc), numExact(1, loc)], loc),
              listLinkB(
                listAdtId,
                elemTy,
                (env) => ({
                  tag: 'table-cell',
                  tbl: v('$t', loc)(env),
                  rowIdx: v('$i', loc)(env),
                  col: v('$c', loc)(env),
                  loc,
                }),
                v('$acc', loc),
                loc
              ),
            ],
            loc
          ),
          loc
        ),
      },
    ],
    appB(
      v('$loop', loc),
      [
        primB('num-sub', [(env) => ({ tag: 'table-len', tbl: v('$t', loc)(env), loc }), numExact(1, loc)], loc),
        listEmptyB(listAdtId, elemTy, loc),
      ],
      loc
    ),
    loc
  );

  const body =
    colArgTy.tag === 'str'
      ? seqB(checkTableHasDynamicColB('$t', '$c', loc), coreLoop, loc)
      : coreLoop;

  return lamB(
    [
      ['$t', tblTy],
      ['$c', colArgTy],
    ],
    body,
    loc
  )([]);
}

export function buildTableColNFn(
  slushTblTy: Ty,
  elemTy: Ty,
  listAdtId: number,
  loc?: Loc
): Expr {
  const elemListTy = listTyOf(listAdtId, elemTy);
  const checkBounds = ifB(
    primB('bool-not', [primB('num-is-integer', [v('$c', loc)], loc)], loc),
    subB(raiseMsg('column-n: expected integer index', loc), tyBool, loc),
    ifB(
      primB('num-lt', [v('$c', loc), numExact(0, loc)], loc),
      subB(raiseMsg('column-n: negative index', loc), tyBool, loc),
      ifB(
        primB('num-ge', [v('$c', loc), (env) => ({ tag: 'table-col-count', tbl: v('$t', loc)(env), loc })], loc),
        subB(raiseMsg('column-n: column index out of bounds (column-n-too-large)', loc), tyBool, loc),
        boolLit(true, loc),
        loc
      ),
      loc
    ),
    loc
  );

  const coreLoop = letrecB(
    [
      {
        name: '$loop',
        params: [
          ['$i', tyNum],
          ['$acc', elemListTy],
        ],
        ret: elemListTy,
        body: ifB(
          primB('num-lt', [v('$i', loc), numExact(0, loc)], loc),
          v('$acc', loc),
          appB(
            v('$loop', loc),
            [
              primB('num-sub', [v('$i', loc), numExact(1, loc)], loc),
              listLinkB(
                listAdtId,
                elemTy,
                (env) => ({
                  tag: 'table-cell-index',
                  tbl: v('$t', loc)(env),
                  rowIdx: v('$i', loc)(env),
                  colIdx: v('$c', loc)(env),
                  loc,
                }),
                v('$acc', loc),
                loc
              ),
            ],
            loc
          ),
          loc
        ),
      },
    ],
    appB(
      v('$loop', loc),
      [
        primB('num-sub', [(env) => ({ tag: 'table-len', tbl: v('$t', loc)(env), loc }), numExact(1, loc)], loc),
        listEmptyB(listAdtId, elemTy, loc),
      ],
      loc
    ),
    loc
  );

  return lamB(
    [
      ['$t', slushTblTy],
      ['$c', tyNum],
    ],
    seqB(checkBounds, coreLoop, loc),
    loc
  )([]);
}

export function buildTableAllColumnsFn(
  slushTblTy: Ty,
  elemTy: Ty,
  listAdtId: number,
  loc?: Loc
): Expr {
  const elemListTy = listTyOf(listAdtId, elemTy);
  const outerListTy = listTyOf(listAdtId, elemListTy);
  return lamB(
    [['$t', slushTblTy]],
    letB(
      '$lastRow',
      tyNum,
      primB('num-sub', [(env) => ({ tag: 'table-len', tbl: v('$t', loc)(env), loc }), numExact(1, loc)], loc),
      letrecB(
        [
          {
            name: '$rowLoop',
            params: [
              ['$c', tyNum],
              ['$r', tyNum],
              ['$colAcc', elemListTy],
            ],
            ret: elemListTy,
            body: ifB(
              primB('num-lt', [v('$r', loc), numExact(0, loc)], loc),
              v('$colAcc', loc),
              appB(
                v('$rowLoop', loc),
                [
                  v('$c', loc),
                  primB('num-sub', [v('$r', loc), numExact(1, loc)], loc),
                  listLinkB(
                    listAdtId,
                    elemTy,
                    (env) => ({
                      tag: 'table-cell-index',
                      tbl: v('$t', loc)(env),
                      rowIdx: v('$r', loc)(env),
                      colIdx: v('$c', loc)(env),
                      loc,
                    }),
                    v('$colAcc', loc),
                    loc
                  ),
                ],
                loc
              ),
              loc
            ),
          },
          {
            name: '$colLoop',
            params: [
              ['$c', tyNum],
              ['$acc', outerListTy],
            ],
            ret: outerListTy,
            body: ifB(
              primB('num-lt', [v('$c', loc), numExact(0, loc)], loc),
              v('$acc', loc),
              appB(
                v('$colLoop', loc),
                [
                  primB('num-sub', [v('$c', loc), numExact(1, loc)], loc),
                  listLinkB(
                    listAdtId,
                    elemListTy,
                    appB(v('$rowLoop', loc), [v('$c', loc), v('$lastRow', loc), listEmptyB(listAdtId, elemTy, loc)], loc),
                    v('$acc', loc),
                    loc
                  ),
                ],
                loc
              ),
              loc
            ),
          },
        ],
        appB(
          v('$colLoop', loc),
          [
            primB('num-sub', [(env) => ({ tag: 'table-col-count', tbl: v('$t', loc)(env), loc }), numExact(1, loc)], loc),
            listEmptyB(listAdtId, elemListTy, loc),
          ],
          loc
        ),
        loc
      ),
      loc
    ),
    loc
  )([]);
}

export function buildTableFilterFn(tblTy: Ty, rowTy: Ty, unorderedRowTy: Ty, loc?: Loc): Expr {
  const predTy = tyArrow([rowTy], tyBool);
  return lamB(
    [
      ['$t', tblTy],
      ['$pred', predTy],
    ],
    letB(
      '$len',
      tyNum,
      (env) => ({ tag: 'table-len', tbl: v('$t', loc)(env), loc }),
      letrecB(
        [
          {
            name: '$loop',
            params: [
              ['$i', tyNum],
              ['$acc', tblTy],
            ],
            ret: tblTy,
            body: ifB(
              primB('num-ge', [v('$i', loc), v('$len', loc)], loc),
              v('$acc', loc),
              letB(
                '$rw',
                rowTy,
                subB((env) => ({ tag: 'table-row-n', tbl: v('$t', loc)(env), idx: v('$i', loc)(env), loc }), rowTy, loc),
                ifB(
                  appB(v('$pred', loc), [v('$rw', loc)], loc),
                  appB(
                    v('$loop', loc),
                    [
                      primB('num-add', [v('$i', loc), numExact(1, loc)], loc),
                      (env) => ({
                        tag: 'table-add-row',
                        tbl: v('$acc', loc)(env),
                        row: subB(v('$rw', loc), unorderedRowTy, loc)(env),
                        loc,
                      }),
                    ],
                    loc
                  ),
                  appB(
                    v('$loop', loc),
                    [primB('num-add', [v('$i', loc), numExact(1, loc)], loc), v('$acc', loc)],
                    loc
                  ),
                  loc
                ),
                loc
              ),
              loc
            ),
          },
        ],
        appB(
          v('$loop', loc),
          [numExact(0, loc), (env) => ({ tag: 'table-empty', tbl: v('$t', loc)(env), loc })],
          loc
        ),
        loc
      ),
      loc
    ),
    loc
  )([]);
}

export function buildTableFilterByFn(
  tblTy: Ty,
  cellTblTy: Ty,
  unorderedRowTy: Ty,
  colArgTy: Ty,
  cellTy: Ty,
  loc?: Loc
): Expr {
  const predTy = tyArrow([cellTy], tyBool);
  const core = letB(
    '$len',
    tyNum,
    (env) => ({ tag: 'table-len', tbl: v('$t', loc)(env), loc }),
    letrecB(
      [
        {
          name: '$loop',
          params: [
            ['$i', tyNum],
            ['$acc', tblTy],
          ],
          ret: tblTy,
          body: ifB(
            primB('num-ge', [v('$i', loc), v('$len', loc)], loc),
            v('$acc', loc),
            ifB(
              appB(
                v('$pred', loc),
                [
                  (env) => ({
                    tag: 'table-cell',
                    tbl: subB(v('$t', loc), cellTblTy, loc)(env),
                    rowIdx: v('$i', loc)(env),
                    col: v('$c', loc)(env),
                    loc,
                  }),
                ],
                loc
              ),
              appB(
                v('$loop', loc),
                [
                  primB('num-add', [v('$i', loc), numExact(1, loc)], loc),
                  (env) => ({
                    tag: 'table-add-row',
                    tbl: v('$acc', loc)(env),
                    row: subB(
                      (e2) => ({ tag: 'table-row-n', tbl: v('$t', loc)(e2), idx: v('$i', loc)(e2), loc }),
                      unorderedRowTy,
                      loc
                    )(env),
                    loc,
                  }),
                ],
                loc
              ),
              appB(
                v('$loop', loc),
                [primB('num-add', [v('$i', loc), numExact(1, loc)], loc), v('$acc', loc)],
                loc
              ),
              loc
            ),
            loc
          ),
        },
      ],
      appB(
        v('$loop', loc),
        [numExact(0, loc), (env) => ({ tag: 'table-empty', tbl: v('$t', loc)(env), loc })],
        loc
      ),
      loc
    ),
    loc
  );

  const body =
    colArgTy.tag === 'str'
      ? seqB(checkTableHasDynamicColB('$t', '$c', loc), core, loc)
      : core;

  return lamB(
    [
      ['$t', tblTy],
      ['$c', colArgTy],
      ['$pred', predTy],
    ],
    body,
    loc
  )([]);
}

export function buildColValsTableFn(
  tblTy: Ty,
  rowTy: Ty,
  colArgTy: Ty,
  valTy: Ty,
  oneColTblTy: Ty,
  oneColUnorderedRowTy: Ty,
  loc?: Loc
): Expr {
  const fnTy = tyArrow([rowTy], valTy);
  return lamB(
    [
      ['$t', tblTy],
      ['$c', colArgTy],
      ['$fn', fnTy],
    ],
    letB(
      '$len',
      tyNum,
      (env) => ({ tag: 'table-len', tbl: v('$t', loc)(env), loc }),
      letrecB(
        [
          {
            name: '$loop',
            params: [
              ['$i', tyNum],
              ['$acc', oneColTblTy],
            ],
            ret: oneColTblTy,
            body: ifB(
              primB('num-ge', [v('$i', loc), v('$len', loc)], loc),
              v('$acc', loc),
              appB(
                v('$loop', loc),
                [
                  primB('num-add', [v('$i', loc), numExact(1, loc)], loc),
                  (env) => ({
                    tag: 'table-add-row',
                    tbl: v('$acc', loc)(env),
                    row: subB(
                      (e2) => ({
                        tag: 'row-lit1',
                        col: v('$c', loc)(e2),
                        val: appB(
                          v('$fn', loc),
                          [
                            subB(
                              (e3) => ({ tag: 'table-row-n', tbl: v('$t', loc)(e3), idx: v('$i', loc)(e3), loc }),
                              rowTy,
                              loc
                            ),
                          ],
                          loc
                        )(e2),
                        loc,
                      }),
                      oneColUnorderedRowTy,
                      loc
                    )(env),
                    loc,
                  }),
                ],
                loc
              ),
              loc
            ),
          },
        ],
        appB(
          v('$loop', loc),
          [
            numExact(0, loc),
            subB(
              (env) => ({ tag: 'table-empty1', col: v('$c', loc)(env), valTy, loc }),
              oneColTblTy,
              loc
            ),
          ],
          loc
        ),
        loc
      ),
      loc
    ),
    loc
  )([]);
}

export function buildTransformColValsFn(
  tblTy: Ty,
  colArgTy: Ty,
  oldTy: Ty,
  newTy: Ty,
  oneColTblTy: Ty,
  oneColUnorderedRowTy: Ty,
  loc?: Loc
): Expr {
  const fnTy = tyArrow([oldTy], newTy);
  const core = letB(
    '$len',
    tyNum,
    (env) => ({ tag: 'table-len', tbl: v('$t', loc)(env), loc }),
    letrecB(
      [
        {
          name: '$loop',
          params: [
            ['$i', tyNum],
            ['$acc', oneColTblTy],
          ],
          ret: oneColTblTy,
          body: ifB(
            primB('num-ge', [v('$i', loc), v('$len', loc)], loc),
            v('$acc', loc),
            appB(
              v('$loop', loc),
              [
                primB('num-add', [v('$i', loc), numExact(1, loc)], loc),
                (env) => ({
                  tag: 'table-add-row',
                  tbl: v('$acc', loc)(env),
                  row: subB(
                    (e2) => ({
                      tag: 'row-lit1',
                      col: v('$c', loc)(e2),
                      val: appB(
                        v('$fn', loc),
                        [
                          (e3) => ({
                            tag: 'table-cell',
                            tbl: v('$t', loc)(e3),
                            rowIdx: v('$i', loc)(e3),
                            col: v('$c', loc)(e3),
                            loc,
                          }),
                        ],
                        loc
                      )(e2),
                      loc,
                    }),
                    oneColUnorderedRowTy,
                    loc
                  )(env),
                  loc,
                }),
              ],
              loc
            ),
            loc
          ),
        },
      ],
      appB(
        v('$loop', loc),
        [
          numExact(0, loc),
          subB(
            (env) => ({ tag: 'table-empty1', col: v('$c', loc)(env), valTy: newTy, loc }),
            oneColTblTy,
            loc
          ),
        ],
        loc
      ),
      loc
    ),
    loc
  );

  const body =
    colArgTy.tag === 'str'
      ? seqB(checkTableHasDynamicColB('$t', '$c', loc), core, loc)
      : core;

  return lamB(
    [
      ['$t', tblTy],
      ['$c', colArgTy],
      ['$fn', fnTy],
    ],
    body,
    loc
  )([]);
}

export function buildOneColTableFromListFn(
  colArgTy: Ty,
  valTy: Ty,
  listAdtId: number,
  oneColTblTy: Ty,
  oneColUnorderedRowTy: Ty,
  loc?: Loc
): Expr {
  const lstTy = listTyOf(listAdtId, valTy);
  return lamB(
    [
      ['$c', colArgTy],
      ['$lst', lstTy],
    ],
    letrecB(
      [
        {
          name: '$loop',
          params: [
            ['$rem', lstTy],
            ['$acc', oneColTblTy],
          ],
          ret: oneColTblTy,
          body: casesListB(
            listAdtId,
            valTy,
            oneColTblTy,
            v('$rem', loc),
            v('$acc', loc),
            '$hd',
            '$tl',
            appB(
              v('$loop', loc),
              [
                v('$tl', loc),
                (env) => ({
                  tag: 'table-add-row',
                  tbl: v('$acc', loc)(env),
                  row: subB(
                    (e2) => ({ tag: 'row-lit1', col: v('$c', loc)(e2), val: v('$hd', loc)(e2), loc }),
                    oneColUnorderedRowTy,
                    loc
                  )(env),
                  loc,
                }),
              ],
              loc
            ),
            loc
          ),
        },
      ],
      appB(
        v('$loop', loc),
        [
          v('$lst', loc),
          subB(
            (env) => ({ tag: 'table-empty1', col: v('$c', loc)(env), valTy, loc }),
            oneColTblTy,
            loc
          ),
        ],
        loc
      ),
      loc
    ),
    loc
  )([]);
}

export function buildReducerValsTableFn(
  tblTy: Ty,
  srcColArgTy: Ty,
  outColArgTy: Ty,
  inTy: Ty,
  accTy: Ty,
  outTy: Ty,
  oneColTblTy: Ty,
  oneColUnorderedRowTy: Ty,
  loc?: Loc
): Expr {
  const pairTy = tyTuple([accTy, outTy]);
  const oneFnTy = tyArrow([inTy], pairTy);
  const redFnTy = tyArrow([accTy, inTy], pairTy);
  const emptyOneCol = subB(
    (env) => ({ tag: 'table-empty1', col: v('$outCol', loc)(env), valTy: outTy, loc }),
    oneColTblTy,
    loc
  );

  return lamB(
    [
      ['$t', tblTy],
      ['$srcCol', srcColArgTy],
      ['$outCol', outColArgTy],
      ['$oneFn', oneFnTy],
      ['$redFn', redFnTy],
    ],
    letB(
      '$len',
      tyNum,
      (env) => ({ tag: 'table-len', tbl: v('$t', loc)(env), loc }),
      ifB(
        primB('num-le', [v('$len', loc), numExact(0, loc)], loc),
        emptyOneCol,
        letB(
          '$p0',
          pairTy,
          appB(
            v('$oneFn', loc),
            [
              (env) => ({
                tag: 'table-cell',
                tbl: v('$t', loc)(env),
                rowIdx: numExact(0, loc)(env),
                col: v('$srcCol', loc)(env),
                loc,
              }),
            ],
            loc
          ),
          letrecB(
            [
              {
                name: '$loop',
                params: [
                  ['$i', tyNum],
                  ['$curAcc', accTy],
                  ['$curTbl', oneColTblTy],
                ],
                ret: oneColTblTy,
                body: ifB(
                  primB('num-ge', [v('$i', loc), v('$len', loc)], loc),
                  v('$curTbl', loc),
                  letB(
                    '$pi',
                    pairTy,
                    appB(
                      v('$redFn', loc),
                      [
                        v('$curAcc', loc),
                        (env) => ({
                          tag: 'table-cell',
                          tbl: v('$t', loc)(env),
                          rowIdx: v('$i', loc)(env),
                          col: v('$srcCol', loc)(env),
                          loc,
                        }),
                      ],
                      loc
                    ),
                    appB(
                      v('$loop', loc),
                      [
                        primB('num-add', [v('$i', loc), numExact(1, loc)], loc),
                        (env) => ({ tag: 'tuple-get', tup: v('$pi', loc)(env), idx: 0, loc }),
                        (env) => ({
                          tag: 'table-add-row',
                          tbl: v('$curTbl', loc)(env),
                          row: subB(
                            (e2) => ({
                              tag: 'row-lit1',
                              col: v('$outCol', loc)(e2),
                              val: { tag: 'tuple-get', tup: v('$pi', loc)(e2), idx: 1, loc },
                              loc,
                            }),
                            oneColUnorderedRowTy,
                            loc
                          )(env),
                          loc,
                        }),
                      ],
                      loc
                    ),
                    loc
                  ),
                  loc
                ),
              },
            ],
            appB(
              v('$loop', loc),
              [
                numExact(1, loc),
                (env) => ({ tag: 'tuple-get', tup: v('$p0', loc)(env), idx: 0, loc }),
                (env) => ({
                  tag: 'table-add-row',
                  tbl: emptyOneCol(env),
                  row: subB(
                    (e2) => ({
                      tag: 'row-lit1',
                      col: v('$outCol', loc)(e2),
                      val: { tag: 'tuple-get', tup: v('$p0', loc)(e2), idx: 1, loc },
                      loc,
                    }),
                    oneColUnorderedRowTy,
                    loc
                  )(env),
                  loc,
                }),
              ],
              loc
            ),
            loc
          ),
          loc
        ),
        loc
      ),
      loc
    ),
    loc
  )([]);
}

export function buildTableReduceFn(
  tblTy: Ty,
  colArgTy: Ty,
  inTy: Ty,
  accTy: Ty,
  outTy: Ty,
  loc?: Loc
): Expr {
  const pairTy = tyTuple([accTy, outTy]);
  const oneFnTy = tyArrow([inTy], pairTy);
  const redFnTy = tyArrow([accTy, inTy], pairTy);

  const core = letB(
    '$len',
    tyNum,
    (env) => ({ tag: 'table-len', tbl: v('$t', loc)(env), loc }),
    ifB(
      primB('num-le', [v('$len', loc), numExact(0, loc)], loc),
      subB(raiseMsg('Reducing an empty table', loc), outTy, loc),
      letB(
        '$p0',
        pairTy,
        appB(
          v('$oneFn', loc),
          [
            (env) => ({
              tag: 'table-cell',
              tbl: v('$t', loc)(env),
              rowIdx: numExact(0, loc)(env),
              col: v('$c', loc)(env),
              loc,
            }),
          ],
          loc
        ),
        letrecB(
          [
            {
              name: '$loop',
              params: [
                ['$i', tyNum],
                ['$cur', pairTy],
              ],
              ret: outTy,
              body: ifB(
                primB('num-ge', [v('$i', loc), v('$len', loc)], loc),
                (env) => ({ tag: 'tuple-get', tup: v('$cur', loc)(env), idx: 1, loc }),
                appB(
                  v('$loop', loc),
                  [
                    primB('num-add', [v('$i', loc), numExact(1, loc)], loc),
                    appB(
                      v('$redFn', loc),
                      [
                        (env) => ({ tag: 'tuple-get', tup: v('$cur', loc)(env), idx: 0, loc }),
                        (env) => ({
                          tag: 'table-cell',
                          tbl: v('$t', loc)(env),
                          rowIdx: v('$i', loc)(env),
                          col: v('$c', loc)(env),
                          loc,
                        }),
                      ],
                      loc
                    ),
                  ],
                  loc
                ),
                loc
              ),
            },
          ],
          appB(v('$loop', loc), [numExact(1, loc), v('$p0', loc)], loc),
          loc
        ),
        loc
      ),
      loc
    ),
    loc
  );

  const body =
    colArgTy.tag === 'str'
      ? seqB(checkTableHasDynamicColB('$t', '$c', loc), core, loc)
      : core;

  return lamB(
    [
      ['$t', tblTy],
      ['$c', colArgTy],
      ['$oneFn', oneFnTy],
      ['$redFn', redFnTy],
    ],
    body,
    loc
  )([]);
}

export function buildTableMergeSortFn(
  tblTy: Ty,
  unorderedRowTy: Ty,
  listAdtId: number,
  loc?: Loc
): Expr {
  const numListTy = listTyOf(listAdtId, tyNum);
  const cmpTy = tyArrow([tyNum, tyNum], tyBool);
  return lamB(
    [
      ['$t', tblTy],
      ['$cmp', cmpTy],
    ],
    letrecB(
      [
        {
          name: '$merge',
          params: [
            ['$xs', numListTy],
            ['$ys', numListTy],
          ],
          ret: numListTy,
          body: casesListB(
            listAdtId,
            tyNum,
            numListTy,
            v('$xs', loc),
            v('$ys', loc),
            '$xh',
            '$xt',
            casesListB(
              listAdtId,
              tyNum,
              numListTy,
              v('$ys', loc),
              v('$xs', loc),
              '$yh',
              '$yt',
              ifB(
                appB(v('$cmp', loc), [v('$xh', loc), v('$yh', loc)], loc),
                listLinkB(
                  listAdtId,
                  tyNum,
                  v('$xh', loc),
                  appB(v('$merge', loc), [v('$xt', loc), v('$ys', loc)], loc),
                  loc
                ),
                listLinkB(
                  listAdtId,
                  tyNum,
                  v('$yh', loc),
                  appB(v('$merge', loc), [v('$xs', loc), v('$yt', loc)], loc),
                  loc
                ),
                loc
              ),
              loc
            ),
            loc
          ),
        },
        {
          name: '$msort',
          params: [
            ['$lo', tyNum],
            ['$cnt', tyNum],
          ],
          ret: numListTy,
          body: ifB(
            primB('num-le', [v('$cnt', loc), numExact(0, loc)], loc),
            listEmptyB(listAdtId, tyNum, loc),
            ifB(
              primB('num-le', [v('$cnt', loc), numExact(1, loc)], loc),
              listLinkB(listAdtId, tyNum, v('$lo', loc), listEmptyB(listAdtId, tyNum, loc), loc),
              letB(
                '$half',
                tyNum,
                primB('num-floor', [primB('num-div', [v('$cnt', loc), numExact(2, loc)], loc)], loc),
                letB(
                  '$left',
                  numListTy,
                  appB(v('$msort', loc), [v('$lo', loc), v('$half', loc)], loc),
                  letB(
                    '$right',
                    numListTy,
                    appB(
                      v('$msort', loc),
                      [
                        primB('num-add', [v('$lo', loc), v('$half', loc)], loc),
                        primB('num-sub', [v('$cnt', loc), v('$half', loc)], loc),
                      ],
                      loc
                    ),
                    appB(v('$merge', loc), [v('$left', loc), v('$right', loc)], loc),
                    loc
                  ),
                  loc
                ),
                loc
              ),
              loc
            ),
            loc
          ),
        },
        {
          name: '$build',
          params: [
            ['$idxs', numListTy],
            ['$acc', tblTy],
          ],
          ret: tblTy,
          body: casesListB(
            listAdtId,
            tyNum,
            tblTy,
            v('$idxs', loc),
            v('$acc', loc),
            '$idx',
            '$rest',
            appB(
              v('$build', loc),
              [
                v('$rest', loc),
                (env) => ({
                  tag: 'table-add-row',
                  tbl: v('$acc', loc)(env),
                  row: subB(
                    (e2) => ({ tag: 'table-row-n', tbl: v('$t', loc)(e2), idx: v('$idx', loc)(e2), loc }),
                    unorderedRowTy,
                    loc
                  )(env),
                  loc,
                }),
              ],
              loc
            ),
            loc
          ),
        },
      ],
      appB(
        v('$build', loc),
        [
          appB(
            v('$msort', loc),
            [numExact(0, loc), (env) => ({ tag: 'table-len', tbl: v('$t', loc)(env), loc })],
            loc
          ),
          (env) => ({ tag: 'table-empty', tbl: v('$t', loc)(env), loc }),
        ],
        loc
      ),
      loc
    ),
    loc
  )([]);
}

export function buildDynamicSelectColumnsFn(
  slushTblTy: Ty,
  elemTy: Ty,
  listAdtId: number,
  loc?: Loc
): Expr {
  const strListTy = listTyOf(listAdtId, tyStr);
  const slushRowTy = tyRow({
    entries: [],
    tail: { tag: 'slush', ty: elemTy },
    ordered: false,
  });

  const buildOneCol = (colVar: string): EBuilder =>
    seqB(
      checkTableHasDynamicColB('$t', colVar, loc),
      letB(
        '$len',
        tyNum,
        (env) => ({ tag: 'table-len', tbl: v('$t', loc)(env), loc }),
        letrecB(
          [
            {
              name: '$oneLoop',
              params: [
                ['$i', tyNum],
                ['$acc', slushTblTy],
              ],
              ret: slushTblTy,
              body: ifB(
                primB('num-ge', [v('$i', loc), v('$len', loc)], loc),
                v('$acc', loc),
                appB(
                  v('$oneLoop', loc),
                  [
                    primB('num-add', [v('$i', loc), numExact(1, loc)], loc),
                    (env) => ({
                      tag: 'table-add-row',
                      tbl: v('$acc', loc)(env),
                      row: subB(
                        (e2) => ({
                          tag: 'row-lit1',
                          col: v(colVar, loc)(e2),
                          val: {
                            tag: 'table-cell',
                            tbl: v('$t', loc)(e2),
                            rowIdx: v('$i', loc)(e2),
                            col: v(colVar, loc)(e2),
                            loc,
                          },
                          loc,
                        }),
                        slushRowTy,
                        loc
                      )(env),
                      loc,
                    }),
                  ],
                  loc
                ),
                loc
              ),
            },
          ],
          appB(
            v('$oneLoop', loc),
            [
              numExact(0, loc),
              subB((env) => ({ tag: 'table-empty1', col: v(colVar, loc)(env), valTy: elemTy, loc }), slushTblTy, loc),
            ],
            loc
          ),
          loc
        ),
        loc
      ),
      loc
    );

  return lamB(
    [
      ['$t', slushTblTy],
      ['$cols', strListTy],
    ],
    casesListB(
      listAdtId,
      tyStr,
      slushTblTy,
      v('$cols', loc),
      subB(raiseMsg('select-columns: expected at least one column', loc), slushTblTy, loc),
      '$firstCol',
      '$restCols',
      letrecB(
        [
          {
            name: '$selLoop',
            params: [
              ['$rem', strListTy],
              ['$accTbl', slushTblTy],
            ],
            ret: slushTblTy,
            body: casesListB(
              listAdtId,
              tyStr,
              slushTblTy,
              v('$rem', loc),
              v('$accTbl', loc),
              '$c',
              '$cs',
              appB(
                v('$selLoop', loc),
                [
                  v('$cs', loc),
                  (env) => ({
                    tag: 'table-hconcat',
                    t1: v('$accTbl', loc)(env),
                    t2: buildOneCol('$c')(env),
                    loc,
                  }),
                ],
                loc
              ),
              loc
            ),
          },
        ],
        appB(v('$selLoop', loc), [v('$restCols', loc), buildOneCol('$firstCol')], loc),
        loc
      ),
      loc
    ),
    loc
  )([]);
}

export function buildSanitizedColFromContentsFn(
  cellTy: Ty,
  colName: string,
  colIdx: number,
  colTy: Ty,
  listAdtId: number,
  oneColTblTy: Ty,
  oneColUnorderedRowTy: Ty,
  loc?: Loc
): Expr {
  const cellListTy = listTyOf(listAdtId, cellTy);
  const rowsListTy = listTyOf(listAdtId, cellListTy);
  const sanTy = tyArrow([cellTy, tyStr, tyNum], colTy);
  const colSingLit = (): Expr => ({ tag: 'lit', lit: { tag: 'str', val: colName }, loc });

  return lamB(
    [
      ['$rows', rowsListTy],
      ['$san', sanTy],
    ],
    letrecB(
      [
        {
          name: '$nth',
          params: [
            ['$cs', cellListTy],
            ['$k', tyNum],
          ],
          ret: cellTy,
          body: casesListB(
            listAdtId,
            cellTy,
            cellTy,
            v('$cs', loc),
            subB(raiseMsg(`load-table: missing column '${colName}' in source row`, loc), cellTy, loc),
            '$ch',
            '$ct',
            ifB(
              primB('num-le', [v('$k', loc), numExact(0, loc)], loc),
              v('$ch', loc),
              appB(v('$nth', loc), [v('$ct', loc), primB('num-sub', [v('$k', loc), numExact(1, loc)], loc)], loc),
              loc
            ),
            loc
          ),
        },
        {
          name: '$rloop',
          params: [
            ['$rem', rowsListTy],
            ['$rnum', tyNum],
            ['$acc', oneColTblTy],
          ],
          ret: oneColTblTy,
          body: casesListB(
            listAdtId,
            cellListTy,
            oneColTblTy,
            v('$rem', loc),
            v('$acc', loc),
            '$rowCells',
            '$restRows',
            appB(
              v('$rloop', loc),
              [
                v('$restRows', loc),
                primB('num-add', [v('$rnum', loc), numExact(1, loc)], loc),
                (env) => ({
                  tag: 'table-add-row',
                  tbl: v('$acc', loc)(env),
                  row: subB(
                    (e2) => ({
                      tag: 'row-lit1',
                      col: colSingLit(),
                      val: appB(
                        v('$san', loc),
                        [
                          appB(v('$nth', loc), [v('$rowCells', loc), numExact(colIdx, loc)], loc),
                          strVal(colName, loc),
                          v('$rnum', loc),
                        ],
                        loc
                      )(e2),
                      loc,
                    }),
                    oneColUnorderedRowTy,
                    loc
                  )(env),
                  loc,
                }),
              ],
              loc
            ),
            loc
          ),
        },
      ],
      appB(
        v('$rloop', loc),
        [
          v('$rows', loc),
          numExact(1, loc),
          subB((): Expr => ({ tag: 'table-empty1', col: colSingLit(), valTy: colTy, loc }), oneColTblTy, loc),
        ],
        loc
      ),
      loc
    ),
    loc
  )([]);
}
