(function(root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory();
  } else if (typeof define === 'function' && define.amd) {
    define('pyret-static/static-runtime', [], factory);
  } else {
    root.StaticPyretRuntime = factory();
  }
})(typeof globalThis !== 'undefined' ? globalThis : this, function() {
  'use strict';

  class StaticPyretError extends Error {
    constructor(tag, message, value) {
      super(message);
      this.name = 'StaticPyretError';
      this.tag = tag;
      this.value = value;
      this.payload = value !== undefined ? value : (message || tag);
    }
  }

  const floatBuf = new ArrayBuffer(8);
  const floatView = new DataView(floatBuf);

  function floatToBits(f) {
    floatView.setFloat64(0, f, false);
    return floatView.getBigUint64(0, false);
  }

  function bitsToFloat(bits) {
    floatView.setBigUint64(0, BigInt(bits), false);
    return floatView.getFloat64(0, false);
  }

  function escapePyretStringChars(s) {
    let out = '';
    for (let i = 0; i < s.length; i++) {
      const code = s.charCodeAt(i);
      if (code === 9) out += '\\t';
      else if (code === 10) out += '\\n';
      else if (code === 13) out += '\\r';
      else if (code === 34) out += '\\"';
      else if (code === 92) out += '\\\\';
      else if (code >= 32 && code <= 126) out += s.charAt(i);
      else out += '\\u' + code.toString(16).toUpperCase().padStart(4, '0');
    }
    return out;
  }

  function normalizeNum(n) {
    if (typeof n === 'number' && n === 0) return 0;
    return n;
  }

  function createStaticRuntime(jsnums, options) {
    const opts = options || {};
    let stdoutFn = typeof opts.stdout === 'function'
      ? opts.stdout
      : function(s) {
          if (typeof process !== 'undefined' && process.stdout && typeof process.stdout.write === 'function') {
            process.stdout.write(s);
          }
        };

    const NOTHING = Object.freeze({ $staticNothing: true });
    const SUSPEND = Object.freeze({ $staticSuspend: true });
    const RoughnumCtor = jsnums && jsnums.Roughnum ? jsnums.Roughnum : null;
    const FIX_MIN = -9000000000000000;
    const FIX_MAX = 9000000000000000;
    let nextAllocId = 1;
    let nextStoreId = 0;
    const storeCells = [];
    const globalDefs = [];
    const adtsTable = [];
    const singletonsTable = [];

    function SRef(id, hasVal, val) {
      this.$id = id;
      this.hasVal = hasVal;
      this.val = val;
    }
    SRef.prototype.$ref = true;

    function Adt1(adt, vIdx, name, id, f0) {
      this.$adt = adt;
      this.$var = vIdx;
      this.$name = name;
      this.$id = id;
      this.f0 = f0;
    }
    Adt1.prototype.$singleton = false;
    Object.defineProperty(Adt1.prototype, 'fields', {
      get: function() { return [this.f0]; },
    });

    function Adt2(adt, vIdx, name, id, f0, f1) {
      this.$adt = adt;
      this.$var = vIdx;
      this.$name = name;
      this.$id = id;
      this.f0 = f0;
      this.f1 = f1;
    }
    Adt2.prototype.$singleton = false;
    Object.defineProperty(Adt2.prototype, 'fields', {
      get: function() { return [this.f0, this.f1]; },
    });

    function Adt3(adt, vIdx, name, id, f0, f1, f2) {
      this.$adt = adt;
      this.$var = vIdx;
      this.$name = name;
      this.$id = id;
      this.f0 = f0;
      this.f1 = f1;
      this.f2 = f2;
    }
    Adt3.prototype.$singleton = false;
    Object.defineProperty(Adt3.prototype, 'fields', {
      get: function() { return [this.f0, this.f1, this.f2]; },
    });

    function Adt4(adt, vIdx, name, id, f0, f1, f2, f3) {
      this.$adt = adt;
      this.$var = vIdx;
      this.$name = name;
      this.$id = id;
      this.f0 = f0;
      this.f1 = f1;
      this.f2 = f2;
      this.f3 = f3;
    }
    Adt4.prototype.$singleton = false;
    Object.defineProperty(Adt4.prototype, 'fields', {
      get: function() { return [this.f0, this.f1, this.f2, this.f3]; },
    });

    function AdtN(adt, vIdx, name, id, fields) {
      this.$adt = adt;
      this.$var = vIdx;
      this.$name = name;
      this.$id = id;
      this.fields = fields;
    }
    AdtN.prototype.$singleton = false;

    const errbacks = {
      throwDivByZero: function(msg) {
        throw new StaticPyretError('div-by-zero', String(msg));
      },
      throwDomainError: function(msg) {
        throw new StaticPyretError('domain-error', String(msg));
      },
      throwSqrtNegative: function(msg) {
        throw new StaticPyretError('domain-error', 'sqrt: negative argument (NumNonNegative): ' + String(msg));
      },
      throwLogNonPositive: function(msg) {
        throw new StaticPyretError('domain-error', 'log: non-positive argument (NumPositive): ' + String(msg));
      },
      throwToleranceError: function(msg) {
        throw new StaticPyretError('domain-error', String(msg));
      },
      throwRelToleranceError: function(msg) {
        throw new StaticPyretError('domain-error', String(msg));
      },
      throwGeneralError: function(msg) {
        throw new StaticPyretError('domain-error', String(msg));
      },
      throwInternalError: function(msg) {
        throw new StaticPyretError('domain-error', String(msg));
      },
      throwUndefinedValue: function(msg) {
        throw new StaticPyretError('domain-error', String(msg));
      },
      throwIncomparableValues: function(msg) {
        throw new StaticPyretError('equality-failure', String(msg));
      },
    };

    function exactLit(numStr, denStr) {
      const n = jsnums.fromString(numStr, errbacks);
      if (n === false) {
        throw new StaticPyretError('domain-error', 'Invalid exact numerator: ' + numStr);
      }
      if (denStr === '1') {
        return normalizeNum(n);
      }
      const d = jsnums.fromString(denStr, errbacks);
      if (d === false) {
        throw new StaticPyretError('domain-error', 'Invalid exact denominator: ' + denStr);
      }
      return normalizeNum(jsnums.makeRational(n, d, errbacks));
    }

    function roughLit(bits) {
      const f = bitsToFloat(bits);
      return jsnums.makeRoughnum(f, errbacks);
    }

    const ROUGH_TOL = exactLit('1', '1000000');

    function isNum(v) {
      return Boolean(jsnums.isPyretNumber(v));
    }

    function isMethVal(v) {
      return Boolean(v && v.$meth === true);
    }

    function isTupleVal(v) {
      return Boolean(v && v.$tuple === true);
    }

    function isRecordVal(v) {
      return Boolean(v && v.$record === true);
    }

    function isAdtVal(v) {
      return Boolean(v && typeof v.$adt === 'number');
    }

    function isRowVal(v) {
      return Boolean(v && v.$row === true);
    }

    function isTableVal(v) {
      return Boolean(v && v.$table === true);
    }

    function isRefVal(v) {
      return Boolean(v && v.$ref === true);
    }

    function isRawArrayVal(v) {
      return Boolean(v && v.$rawArray === true);
    }

    function isSpecialStoreInit(init) {
      if (isTupleVal(init) && init.elems.length >= 1 && typeof init.elems[0] === 'string') {
        return init.elems[0].indexOf('__pyret_') === 0;
      }
      if (isAdtVal(init) && !init.$singleton) {
        const f0 = init.f0 !== undefined ? init.f0 : (init.fields && init.fields[0]);
        if (isTupleVal(f0) && f0.elems.length === 1 && typeof f0.elems[0] === 'string') {
          return f0.elems[0].indexOf('__pyret_') === 0;
        }
      }
      return false;
    }

    function allocRef(init) {
      const id = nextStoreId++;
      const cell = new SRef(id, true, init);
      if (isTupleVal(init) && init.elems.length === 1 && init.elems[0] === '__pyret_top_outputs_sentinel__') {
        cell.$isTopOutputs = true;
      }
      if (id < 128 || isSpecialStoreInit(init)) {
        storeCells.push(cell);
      }
      return cell;
    }

    function allocUninit() {
      const id = nextStoreId++;
      const cell = new SRef(id, false, undefined);
      if (id < 128) {
        storeCells.push(cell);
      }
      return cell;
    }

    function deref(r) {
      if (!isRefVal(r)) {
        throw new StaticPyretError('domain-error', 'deref: expected a Ref');
      }
      if (!r.hasVal) {
        throw new StaticPyretError('uninitialized', 'Attempted to read an uninitialized binding');
      }
      return r.val;
    }

    function setRef(r, val) {
      if (!isRefVal(r)) {
        throw new StaticPyretError('domain-error', 'set-ref: expected a Ref');
      }
      r.hasVal = true;
      r.val = val;
      if (r.$isTopOutputs === true && typeof opts.onTopOutput === 'function' && isTupleVal(val) && val.elems.length === 2) {
        const topV = val.elems[0];
        if (topV !== undefined && topV !== NOTHING) {
          opts.onTopOutput(topV);
        }
      }
      return NOTHING;
    }

    function getStoreRef(loc) {
      if (loc >= 0 && loc < storeCells.length && isRefVal(storeCells[loc])) {
        return storeCells[loc];
      }
      throw new StaticPyretError('domain-error', 'Invalid store ref location: ' + String(loc));
    }

    function mkRawArray(elems) {
      const id = nextStoreId++;
      const cell = {
        $rawArray: true,
        $id: id,
        arr: elems,
      };
      if (id < 128) {
        storeCells.push(cell);
      }
      return cell;
    }

    function rawArrayOf(init, count) {
      if (!isNum(count) || !jsnums.isInteger(count) || jsnums.isRoughnum(count)) {
        throw new StaticPyretError('domain-error', 'raw-array-of: expected an exact integer count (NumInteger)');
      }
      if (jsnums.lessThan(count, 0, errbacks)) {
        throw new StaticPyretError('domain-error', 'raw-array-of: count cannot be negative (NumNonNegative)');
      }
      if (jsnums.greaterThanOrEqual(count, 50000000, errbacks)) {
        throw new StaticPyretError('domain-error', 'raw-array-of: count is larger than maximum array length');
      }
      const n = jsnums.toFixnum(count, errbacks);
      const elems = new Array(n);
      for (let i = 0; i < n; i++) {
        elems[i] = init;
      }
      return mkRawArray(elems);
    }

    function rawArrayGet(arrVal, idx) {
      if (!isRawArrayVal(arrVal)) {
        throw new StaticPyretError('domain-error', 'raw-array-get: expected a RawArray');
      }
      const i = toExactIndex(idx, 'raw-array-get');
      if (i < 0) {
        throw new StaticPyretError('index-out-of-bounds', 'raw-array-get: index cannot be negative (NumNonNegative)');
      }
      if (i >= arrVal.arr.length) {
        throw new StaticPyretError('index-out-of-bounds', 'raw-array-get: index too large for array');
      }
      return arrVal.arr[i];
    }

    function rawArraySet(arrVal, idx, val) {
      if (!isRawArrayVal(arrVal)) {
        throw new StaticPyretError('domain-error', 'raw-array-set: expected a RawArray');
      }
      const i = toExactIndex(idx, 'raw-array-set');
      if (i < 0) {
        throw new StaticPyretError('index-out-of-bounds', 'raw-array-set: index cannot be negative (NumNonNegative)');
      }
      if (i >= arrVal.arr.length) {
        throw new StaticPyretError('index-out-of-bounds', 'raw-array-set: index too large for array');
      }
      arrVal.arr[i] = val;
      return arrVal;
    }

    function rawArrayLen(arrVal) {
      if (!isRawArrayVal(arrVal)) {
        throw new StaticPyretError('domain-error', 'raw-array-length: expected a RawArray');
      }
      return arrVal.arr.length;
    }

    function getStoreArr(loc) {
      if (loc >= 0 && loc < storeCells.length && isRawArrayVal(storeCells[loc])) {
        return storeCells[loc];
      }
      throw new StaticPyretError('domain-error', 'Invalid store array location: ' + String(loc));
    }

    function mkTuple(elems) {
      return {
        $tuple: true,
        $id: nextAllocId++,
        elems: elems,
      };
    }

    function mkRecord(entries) {
      const dict = Object.create(null);
      const keys = new Array(entries.length);
      for (let i = 0; i < entries.length; i++) {
        const k = entries[i][0];
        keys[i] = k;
        dict[k] = entries[i][1];
      }
      return {
        $record: true,
        $id: nextAllocId++,
        keys: keys,
        dict: dict,
      };
    }

    function mkMeth(fn, arity) {
      return {
        $meth: true,
        $id: nextAllocId++,
        fn: fn,
        arity: arity,
      };
    }

    function bindMethodToSelf(methObj, selfVal) {
      const fn = methObj.fn;
      switch (methObj.arity) {
        case 0:
          return function() { return fn(selfVal); };
        case 1:
          return function(a0) { return fn(a0, selfVal); };
        case 2:
          return function(a0, a1) { return fn(a0, a1, selfVal); };
        case 3:
          return function(a0, a1, a2) { return fn(a0, a1, a2, selfVal); };
        case 4:
          return function(a0, a1, a2, a3) { return fn(a0, a1, a2, a3, selfVal); };
        default: {
          const m = methObj.arity;
          return function() {
            const args = new Array(m + 1);
            for (let i = 0; i < m; i++) {
              args[i] = arguments[i];
            }
            args[m] = selfVal;
            return fn.apply(null, args);
          };
        }
      }
    }

    function getField(obj, field) {
      if (!obj || obj.$record !== true) {
        throw new StaticPyretError('field-not-found', 'Field lookup on non-record: ' + String(field));
      }
      if (!Object.prototype.hasOwnProperty.call(obj.dict, field)) {
        throw new StaticPyretError('field-not-found', 'Field not found: ' + String(field));
      }
      const val = obj.dict[field];
      if (val && val.$meth === true) {
        return bindMethodToSelf(val, obj);
      }
      return val;
    }

    function recExtend(baseVal, updates, lateMeths) {
      if (!baseVal || baseVal.$record !== true) {
        throw new StaticPyretError('domain-error', 'Record extension requires a record');
      }
      const lateSet = lateMeths && lateMeths.length > 0 ? new Set(lateMeths) : null;
      const updDict = Object.create(null);
      const updKeys = new Array(updates.length);
      for (let i = 0; i < updates.length; i++) {
        const uk = updates[i][0];
        if (Object.prototype.hasOwnProperty.call(updDict, uk)) {
          throw new StaticPyretError('domain-error', 'Duplicate field in record extension: ' + uk);
        }
        updKeys[i] = uk;
        updDict[uk] = updates[i][1];
      }
      const newDict = Object.create(null);
      const newKeys = [];
      for (let i = 0; i < baseVal.keys.length; i++) {
        const bk = baseVal.keys[i];
        newKeys.push(bk);
        if (Object.prototype.hasOwnProperty.call(updDict, bk)) {
          newDict[bk] = updDict[bk];
        } else {
          const orig = baseVal.dict[bk];
          if (lateSet && lateSet.has(bk)) {
            newDict[bk] = orig;
          } else {
            newDict[bk] = isMethVal(orig) ? bindMethodToSelf(orig, baseVal) : orig;
          }
        }
      }
      for (let i = 0; i < updKeys.length; i++) {
        const uk = updKeys[i];
        if (!Object.prototype.hasOwnProperty.call(baseVal.dict, uk)) {
          newKeys.push(uk);
          newDict[uk] = updDict[uk];
        }
      }
      return {
        $record: true,
        $id: nextAllocId++,
        keys: newKeys,
        dict: newDict,
      };
    }

    function toExactIndex(v, who) {
      if (!isNum(v) || !jsnums.isInteger(v) || jsnums.isRoughnum(v)) {
        throw new StaticPyretError('domain-error', who + ': expected an exact integer index (NumInteger)');
      }
      if (jsnums.lessThan(v, -9000000000000000, errbacks) || jsnums.greaterThan(v, 9000000000000000, errbacks)) {
        throw new StaticPyretError('index-out-of-bounds', who + ': index out of bounds (too large)');
      }
      return jsnums.toFixnum(v, errbacks);
    }

    function mkRowFromColsVals(cols, vals) {
      const dict = Object.create(null);
      for (let i = 0; i < cols.length; i++) {
        const c = cols[i];
        if (typeof c !== 'string' || Object.prototype.hasOwnProperty.call(dict, c)) {
          throw new StaticPyretError('domain-error', 'Invalid or duplicate row column: ' + String(c));
        }
        dict[c] = vals[i];
      }
      return {
        $row: true,
        $id: nextAllocId++,
        cols: cols,
        vals: vals,
        dict: dict,
      };
    }

    function mkRow(entries) {
      const cols = new Array(entries.length);
      const vals = new Array(entries.length);
      for (let i = 0; i < entries.length; i++) {
        cols[i] = entries[i][0];
        vals[i] = entries[i][1];
      }
      return mkRowFromColsVals(cols, vals);
    }

    function mkRow1(col, val) {
      if (typeof col !== 'string') {
        throw new StaticPyretError('domain-error', 'row-lit1: column name must be a string');
      }
      return mkRowFromColsVals([col], [val]);
    }

    function rowGet(row, col) {
      if (!isRowVal(row) || typeof col !== 'string') {
        throw new StaticPyretError('domain-error', 'row-get: invalid row or column name');
      }
      if (!Object.prototype.hasOwnProperty.call(row.dict, col)) {
        throw new StaticPyretError('field-not-found', 'Row does not have column: ' + col);
      }
      return row.dict[col];
    }

    function rowHas(row, col) {
      if (!isRowVal(row) || typeof col !== 'string') {
        throw new StaticPyretError('domain-error', 'row-has: invalid row or column name');
      }
      return Object.prototype.hasOwnProperty.call(row.dict, col);
    }

    function rowColCount(row) {
      if (!isRowVal(row)) {
        throw new StaticPyretError('domain-error', 'row-col-count: expected a Row');
      }
      return row.cols.length;
    }

    function rowColNameN(row, idx) {
      if (!isRowVal(row)) {
        throw new StaticPyretError('domain-error', 'row-col-name-n: expected a Row');
      }
      const i = toExactIndex(idx, 'row-col-name-n');
      if (i < 0 || i >= row.cols.length) {
        throw new StaticPyretError('index-out-of-bounds', 'row-col-name-n: column index out of bounds');
      }
      return row.cols[i];
    }

    function mkTable(cols, rows) {
      const index = Object.create(null);
      for (let c = 0; c < cols.length; c++) {
        const cn = cols[c];
        if (typeof cn !== 'string' || Object.prototype.hasOwnProperty.call(index, cn)) {
          throw new StaticPyretError('domain-error', 'Invalid or duplicate table column: ' + String(cn));
        }
        index[cn] = c;
      }
      const finalRows = new Array(rows.length);
      for (let r = 0; r < rows.length; r++) {
        if (rows[r].length !== cols.length) {
          throw new StaticPyretError('domain-error', 'Table row width mismatch');
        }
        finalRows[r] = rows[r];
      }
      return {
        $table: true,
        $id: nextAllocId++,
        cols: cols,
        index: index,
        rows: finalRows,
      };
    }

    function tableEmpty1(col) {
      if (typeof col !== 'string') {
        throw new StaticPyretError('domain-error', 'table-empty1: column name must be a string');
      }
      return mkTable([col], []);
    }

    function tableEmptyFromRow(row) {
      if (!isRowVal(row)) {
        throw new StaticPyretError('domain-error', 'table-empty-from-row: expected a Row');
      }
      return mkTable(row.cols.slice(), []);
    }

    function tableLen(tbl) {
      if (!isTableVal(tbl)) {
        throw new StaticPyretError('domain-error', 'table-len: expected a Table');
      }
      return tbl.rows.length;
    }

    function tableColCount(tbl) {
      if (!isTableVal(tbl)) {
        throw new StaticPyretError('domain-error', 'table-col-count: expected a Table');
      }
      return tbl.cols.length;
    }

    function tableColNameN(tbl, idx) {
      if (!isTableVal(tbl)) {
        throw new StaticPyretError('domain-error', 'table-col-name-n: expected a Table');
      }
      const i = toExactIndex(idx, 'table-col-name-n');
      if (i < 0 || i >= tbl.cols.length) {
        throw new StaticPyretError('index-out-of-bounds', 'table-col-name-n: column index out of bounds (column-n-too-large)');
      }
      return tbl.cols[i];
    }

    function tableRowN(tbl, idx) {
      if (!isTableVal(tbl)) {
        throw new StaticPyretError('domain-error', 'table-row-n: expected a Table');
      }
      const i = toExactIndex(idx, 'table-row-n');
      if (i < 0) {
        throw new StaticPyretError('index-out-of-bounds', 'row-n: index ' + String(idx) + ' cannot be negative (NumNonNegative)');
      }
      if (i >= tbl.rows.length) {
        throw new StaticPyretError(
          'index-out-of-bounds',
          'row-n: index ' + String(idx) + ' out of bounds (table has ' + tbl.rows.length + ' row' + (tbl.rows.length === 1 ? '' : 's') + ') (row-n-too-large)'
        );
      }
      return mkRowFromColsVals(tbl.cols.slice(), tbl.rows[i].slice());
    }

    function tableCell(tbl, rowIdx, col) {
      if (!isTableVal(tbl) || typeof col !== 'string') {
        throw new StaticPyretError('domain-error', 'table-cell: invalid table or column');
      }
      const r = toExactIndex(rowIdx, 'table-cell');
      if (!Object.prototype.hasOwnProperty.call(tbl.index, col)) {
        throw new StaticPyretError('field-not-found', 'Table does not have column: ' + col);
      }
      if (r < 0 || r >= tbl.rows.length) {
        throw new StaticPyretError('index-out-of-bounds', 'table-cell: row index out of bounds');
      }
      return tbl.rows[r][tbl.index[col]];
    }

    function tableCellIndex(tbl, rowIdx, colIdx) {
      if (!isTableVal(tbl)) {
        throw new StaticPyretError('domain-error', 'table-cell-index: expected a Table');
      }
      const r = toExactIndex(rowIdx, 'table-cell-index');
      const c = toExactIndex(colIdx, 'table-cell-index');
      if (r < 0 || r >= tbl.rows.length || c < 0 || c >= tbl.cols.length) {
        throw new StaticPyretError('index-out-of-bounds', 'table-cell-index: index out of bounds');
      }
      return tbl.rows[r][c];
    }

    function tableRow(tbl, args) {
      if (!isTableVal(tbl)) {
        throw new StaticPyretError('domain-error', 'table-row: expected a Table');
      }
      if (args.length !== tbl.cols.length) {
        throw new StaticPyretError('domain-error', 'table-row: argument count mismatch');
      }
      return mkRowFromColsVals(tbl.cols.slice(), args);
    }

    function tableEmpty(tbl) {
      if (!isTableVal(tbl)) {
        throw new StaticPyretError('domain-error', 'table-empty: expected a Table');
      }
      return mkTable(tbl.cols.slice(), []);
    }

    function tableAddRow(tbl, row) {
      if (!isTableVal(tbl) || !isRowVal(row)) {
        throw new StaticPyretError('domain-error', 'table-add-row: expected Table and Row');
      }
      if (row.cols.length !== tbl.cols.length) {
        throw new StaticPyretError('domain-error', 'table-add-row: column count mismatch');
      }
      for (let c = 0; c < tbl.cols.length; c++) {
        if (row.cols[c] !== tbl.cols[c]) {
          throw new StaticPyretError('domain-error', 'table-add-row: row-name / column order mismatch at ' + tbl.cols[c]);
        }
      }
      const nextRows = tbl.rows.concat([row.vals.slice()]);
      return mkTable(tbl.cols.slice(), nextRows);
    }

    function tableStack(t1, t2) {
      if (!isTableVal(t1) || !isTableVal(t2)) {
        throw new StaticPyretError('domain-error', 'table-stack: expected two Tables');
      }
      if (t1.cols.length !== t2.cols.length) {
        throw new StaticPyretError('domain-error', 'table-stack: column count mismatch');
      }
      const colPerm = new Array(t1.cols.length);
      for (let c = 0; c < t1.cols.length; c++) {
        const cn = t1.cols[c];
        if (!Object.prototype.hasOwnProperty.call(t2.index, cn)) {
          throw new StaticPyretError('field-not-found', 'table-stack: second table missing column ' + cn);
        }
        colPerm[c] = t2.index[cn];
      }
      const nextRows = new Array(t1.rows.length + t2.rows.length);
      for (let r = 0; r < t1.rows.length; r++) {
        nextRows[r] = t1.rows[r];
      }
      for (let r = 0; r < t2.rows.length; r++) {
        const srcRow = t2.rows[r];
        const mapped = new Array(t1.cols.length);
        for (let c = 0; c < t1.cols.length; c++) {
          mapped[c] = srcRow[colPerm[c]];
        }
        nextRows[t1.rows.length + r] = mapped;
      }
      return mkTable(t1.cols.slice(), nextRows);
    }

    function tableHConcat(t1, t2) {
      if (!isTableVal(t1) || !isTableVal(t2)) {
        throw new StaticPyretError('domain-error', 'table-hconcat: expected two Tables');
      }
      for (let c = 0; c < t2.cols.length; c++) {
        if (Object.prototype.hasOwnProperty.call(t1.index, t2.cols[c])) {
          throw new StaticPyretError('domain-error', 'table-hconcat: duplicate column ' + t2.cols[c]);
        }
      }
      if (t1.cols.length === 0 && t1.rows.length === 0 && t2.rows.length === 0) {
        return mkTable(t2.cols.slice(), []);
      }
      if (t1.rows.length !== t2.rows.length) {
        throw new StaticPyretError('domain-error', 'table-hconcat: row count mismatch');
      }
      const nextCols = t1.cols.concat(t2.cols);
      const nextRows = new Array(t1.rows.length);
      for (let r = 0; r < t1.rows.length; r++) {
        nextRows[r] = t1.rows[r].concat(t2.rows[r]);
      }
      return mkTable(nextCols, nextRows);
    }

    function tableReplaceCol(tbl, col, valsTbl) {
      if (!isTableVal(tbl) || typeof col !== 'string' || !isTableVal(valsTbl)) {
        throw new StaticPyretError('domain-error', 'table-replace-col: invalid arguments');
      }
      if (!Object.prototype.hasOwnProperty.call(tbl.index, col)) {
        throw new StaticPyretError('field-not-found', 'table-replace-col: missing column ' + col);
      }
      if (valsTbl.cols.length !== 1 || valsTbl.rows.length !== tbl.rows.length) {
        throw new StaticPyretError('domain-error', 'table-replace-col: replacement column shape mismatch');
      }
      const targetIdx = tbl.index[col];
      const nextRows = new Array(tbl.rows.length);
      for (let r = 0; r < tbl.rows.length; r++) {
        const copy = tbl.rows[r].slice();
        copy[targetIdx] = valsTbl.rows[r][0];
        nextRows[r] = copy;
      }
      return mkTable(tbl.cols.slice(), nextRows);
    }

    function tableDrop(tbl, col) {
      if (!isTableVal(tbl) || typeof col !== 'string') {
        throw new StaticPyretError('domain-error', 'table-drop: invalid arguments');
      }
      if (!Object.prototype.hasOwnProperty.call(tbl.index, col)) {
        throw new StaticPyretError('field-not-found', 'table-drop: missing column ' + col);
      }
      const dropIdx = tbl.index[col];
      const nextCols = tbl.cols.slice(0, dropIdx).concat(tbl.cols.slice(dropIdx + 1));
      const nextRows = new Array(tbl.rows.length);
      for (let r = 0; r < tbl.rows.length; r++) {
        const rw = tbl.rows[r];
        nextRows[r] = rw.slice(0, dropIdx).concat(rw.slice(dropIdx + 1));
      }
      return mkTable(nextCols, nextRows);
    }

    function tableRename(tbl, oldCol, newCol) {
      if (!isTableVal(tbl) || typeof oldCol !== 'string' || typeof newCol !== 'string') {
        throw new StaticPyretError('domain-error', 'table-rename: invalid arguments');
      }
      if (!Object.prototype.hasOwnProperty.call(tbl.index, oldCol)) {
        throw new StaticPyretError('field-not-found', 'table-rename: missing column ' + oldCol);
      }
      const idx = tbl.index[oldCol];
      if (Object.prototype.hasOwnProperty.call(tbl.index, newCol)) {
        throw new StaticPyretError('domain-error', 'table-rename: target column already exists: ' + newCol);
      }
      const nextCols = tbl.cols.slice();
      nextCols[idx] = newCol;
      return mkTable(nextCols, tbl.rows.slice());
    }

    function tableSelect(tbl, cols) {
      if (!isTableVal(tbl)) {
        throw new StaticPyretError('domain-error', 'table-select: expected a Table');
      }
      const seen = Object.create(null);
      const colIdxs = new Array(cols.length);
      for (let c = 0; c < cols.length; c++) {
        const cn = cols[c];
        if (typeof cn !== 'string') {
          throw new StaticPyretError('domain-error', 'table-select: column name must be a string');
        }
        if (Object.prototype.hasOwnProperty.call(seen, cn)) {
          throw new StaticPyretError('domain-error', 'table-select: duplicate column ' + cn);
        }
        seen[cn] = true;
        if (!Object.prototype.hasOwnProperty.call(tbl.index, cn)) {
          throw new StaticPyretError('field-not-found', 'table-select: missing column ' + cn);
        }
        colIdxs[c] = tbl.index[cn];
      }
      if (cols.length === 0) {
        return mkTable([], []);
      }
      const nextRows = new Array(tbl.rows.length);
      for (let r = 0; r < tbl.rows.length; r++) {
        const src = tbl.rows[r];
        const proj = new Array(cols.length);
        for (let c = 0; c < cols.length; c++) {
          proj[c] = src[colIdxs[c]];
        }
        nextRows[r] = proj;
      }
      return mkTable(cols.slice(), nextRows);
    }

    function initAdtSingletons(adtsMeta) {
      const table = new Array(adtsMeta.length);
      for (let a = 0; a < adtsMeta.length; a++) {
        adtsTable[a] = adtsMeta[a];
        const variants = adtsMeta[a].variants;
        const row = new Array(variants.length);
        for (let v = 0; v < variants.length; v++) {
          if (variants[v].isSingleton) {
            row[v] = Object.freeze({
              $adt: a,
              $var: v,
              $singleton: true,
              $name: variants[v].name,
              $id: 0,
              fields: [],
            });
          } else {
            row[v] = null;
          }
        }
        table[a] = row;
      }
      return table;
    }

    function registerAdts(baseAdts, adtsMeta) {
      adtsTable.length = baseAdts;
      singletonsTable.length = baseAdts;
      for (let i = 0; i < adtsMeta.length; i++) {
        const a = baseAdts + i;
        adtsTable[a] = adtsMeta[i];
        const variants = adtsMeta[i].variants;
        const row = new Array(variants.length);
        for (let v = 0; v < variants.length; v++) {
          if (variants[v].isSingleton) {
            row[v] = Object.freeze({
              $adt: a,
              $var: v,
              $singleton: true,
              $name: variants[v].name,
              $id: 0,
              fields: [],
            });
          } else {
            row[v] = null;
          }
        }
        singletonsTable[a] = row;
      }
    }

    function mkAdt1(adtId, varIdx, name, f0) {
      return new Adt1(adtId, varIdx, name, nextAllocId++, f0);
    }

    function mkAdt2(adtId, varIdx, name, f0, f1) {
      return new Adt2(adtId, varIdx, name, nextAllocId++, f0, f1);
    }

    function mkAdt3(adtId, varIdx, name, f0, f1, f2) {
      return new Adt3(adtId, varIdx, name, nextAllocId++, f0, f1, f2);
    }

    function mkAdt4(adtId, varIdx, name, f0, f1, f2, f3) {
      return new Adt4(adtId, varIdx, name, nextAllocId++, f0, f1, f2, f3);
    }

    function mkAdt(adtId, varIdx, fields, adtsMeta) {
      const vMeta = adtsMeta && adtsMeta[adtId] && adtsMeta[adtId].variants[varIdx];
      const nm = vMeta ? vMeta.name : ('variant_' + varIdx);
      const id = nextAllocId++;
      switch (fields.length) {
        case 1: return new Adt1(adtId, varIdx, nm, id, fields[0]);
        case 2: return new Adt2(adtId, varIdx, nm, id, fields[0], fields[1]);
        case 3: return new Adt3(adtId, varIdx, nm, id, fields[0], fields[1], fields[2]);
        case 4: return new Adt4(adtId, varIdx, nm, id, fields[0], fields[1], fields[2], fields[3]);
        default: return new AdtN(adtId, varIdx, nm, id, fields);
      }
    }

    function isAdt(v, adtId) {
      return Boolean(v && v.$adt === adtId);
    }

    function isVariant(v, adtId, varIdx) {
      return Boolean(v && v.$adt === adtId && v.$var === varIdx);
    }

    function requireInt(v, who) {
      if (!jsnums.isInteger(v) || jsnums.isRoughnum(v)) {
        throw new StaticPyretError('domain-error', who + ': expected an integer (NumInteger), got ' + String(v));
      }
    }

    function numTruncate(n) {
      if (jsnums.greaterThanOrEqual(n, 0, errbacks)) {
        return normalizeNum(jsnums.floor(n, errbacks));
      }
      return normalizeNum(jsnums.ceiling(n, errbacks));
    }

    function roundDigitsHelper(n, digits, roundOp, who) {
      requireInt(digits, who);
      const ten = jsnums.expt(10, digits, errbacks);
      return normalizeNum(jsnums.divide(roundOp(jsnums.multiply(n, ten, errbacks)), ten, errbacks));
    }

    function roundPlaceHelper(n, place, roundOp, who) {
      requireInt(place, who);
      const ten = jsnums.expt(10, place, errbacks);
      return normalizeNum(jsnums.multiply(roundOp(jsnums.divide(n, ten, errbacks)), ten, errbacks));
    }

    let scannedHookCellCount = 0;
    const adtOutputHooks = new Map();
    const adtEqualsHooks = new Map();
    let eqCtors = null;
    let hasHooksActive = false;

    function syncHooksFromStore() {
      while (scannedHookCellCount < storeCells.length) {
        const c = storeCells[scannedHookCellCount++];
        if (!c || c.$ref !== true || !c.hasVal || !isTupleVal(c.val)) continue;
        const elems = c.val.elems;
        if (elems.length === 4 && elems[0] === '__pyret_adt_hook__') {
          const aId = isNum(elems[1]) ? jsnums.toFixnum(elems[1], errbacks) : Number(elems[1]);
          const hk = elems[2];
          const fn = elems[3];
          if (hk === '_output') {
            adtOutputHooks.set(aId, fn);
            hasHooksActive = true;
          } else if (hk === '_equals') {
            adtEqualsHooks.set(aId, fn);
            hasHooksActive = true;
          }
        } else if (elems.length === 4 && elems[0] === '__pyret_eq_ctors__') {
          eqCtors = { Equal: elems[1], NotEqual: elems[2], Unknown: elems[3] };
          hasHooksActive = true;
        }
      }
    }

    function rtStep(val, cont) {
      if (val === SUSPEND) {
        rt.unwind.push({
          fn: function(_fr, ans) { return cont(ans); },
          pc: 0,
          l: [],
        });
        return SUSPEND;
      }
      return cont(val);
    }

    function rtCall(thunk) {
      if (--rt.gas <= 0 || rt.depth >= rt.maxDepth) {
        rt.unwind.push({
          fn: function() {
            rt.depth++;
            const r = thunk();
            rt.depth--;
            return r;
          },
          pc: 0,
          l: [],
        });
        return SUSPEND;
      }
      rt.depth++;
      const r = thunk();
      rt.depth--;
      return r;
    }

    function rtMapArray(arr, fn, cont) {
      const out = new Array(arr.length);
      function stepIdx(i) {
        while (i < arr.length) {
          const r = fn(arr[i], i);
          if (r === SUSPEND) {
            const idxNow = i;
            rt.unwind.push({
              fn: function(_fr, ans) {
                out[idxNow] = ans;
                return stepIdx(idxNow + 1);
              },
              pc: 0,
              l: [],
            });
            return SUSPEND;
          }
          out[i] = r;
          i++;
        }
        return cont(out);
      }
      return stepIdx(0);
    }

    function unrollPyretList(lst) {
      const items = [];
      let cur = lst;
      while (isAdtVal(cur) && !cur.$singleton && cur.fields.length === 2) {
        items.push(cur.fields[0]);
        cur = cur.fields[1];
      }
      return items;
    }

    function unrollSeqItems(seqVal) {
      if (isRawArrayVal(seqVal)) return seqVal.arr;
      if (Array.isArray(seqVal)) return seqVal;
      return unrollPyretList(seqVal);
    }

    function findActiveCycleEntry(active, ns, id) {
      for (let i = 0; i < active.length; i++) {
        if (active[i].ns === ns && active[i].id === id) {
          return active[i];
        }
      }
      return null;
    }

    function formatValueSync(v, isRepr, activeLocs, inAdtField, cycleState) {
      const active = activeLocs || [];
      const st = cycleState || { next: 1 };
      if (typeof v === 'string') {
        return isRepr ? '"' + escapePyretStringChars(v) + '"' : v;
      }
      if (typeof v === 'boolean') return v ? 'true' : 'false';
      if (v === NOTHING) return 'nothing';
      if (typeof v === 'function') return (isRepr && v.$name) ? ('<function:' + v.$name + '>') : '<function>';
      if (isMethVal(v)) return '<method>';
      if (isNum(v)) return String(v);
      if (isRefVal(v)) {
        const hit = findActiveCycleEntry(active, 'store', v.$id);
        if (hit !== null) {
          if (hit.assigned === 0) hit.assigned = st.next++;
          return '<cyclic-ref-' + String(hit.assigned) + '>';
        }
        if (!v.hasVal) {
          return '<uninitialized-ref>';
        }
        const entry = { ns: 'store', id: v.$id, assigned: 0 };
        const nextActive = [entry].concat(active);
        const inner = formatValueSync(v.val, isRepr, nextActive, false, st);
        return (hasHooksActive && isRepr && !inAdtField) ? ('ref(' + inner + ')') : inner;
      }
      if (isRawArrayVal(v)) {
        const hit = findActiveCycleEntry(active, 'store', v.$id);
        if (hit !== null) {
          if (hit.assigned === 0) hit.assigned = st.next++;
          return '<cyclic-array-' + String(hit.assigned) + '>';
        }
        const entry = { ns: 'store', id: v.$id, assigned: 0 };
        const nextActive = [entry].concat(active);
        const parts = new Array(v.arr.length);
        for (let i = 0; i < v.arr.length; i++) {
          parts[i] = formatValueSync(v.arr[i], true, nextActive, false, st);
        }
        return '[raw-array: ' + parts.join(', ') + ']';
      }
      if (isTupleVal(v)) {
        const parts = new Array(v.elems.length);
        for (let i = 0; i < v.elems.length; i++) {
          parts[i] = formatValueSync(v.elems[i], isRepr, active, false, st);
        }
        return '{ ' + parts.join('; ') + ' }';
      }
      if (isRecordVal(v)) {
        const parts = new Array(v.keys.length);
        for (let i = 0; i < v.keys.length; i++) {
          const k = v.keys[i];
          parts[i] = k + ': ' + formatValueSync(v.dict[k], isRepr, active, false, st);
        }
        return '{' + parts.join(', ') + '}';
      }
      if (isRowVal(v)) {
        const parts = new Array(v.cols.length);
        for (let i = 0; i < v.cols.length; i++) {
          parts[i] = v.cols[i] + ': ' + formatValueSync(v.vals[i], true, active, false, st);
        }
        return 'row: ' + parts.join(', ');
      }
      if (isTableVal(v)) {
        const header = 'table: ' + v.cols.join(', ');
        if (v.rows.length === 0) {
          return header + ' end';
        }
        const rowLines = new Array(v.rows.length);
        for (let r = 0; r < v.rows.length; r++) {
          const rw = v.rows[r];
          const cells = new Array(rw.length);
          for (let c = 0; c < rw.length; c++) {
            cells[c] = formatValueSync(rw[c], true, active, false, st);
          }
          rowLines[r] = '  row: ' + cells.join(', ');
        }
        return header + '\n' + rowLines.join('\n') + '\nend';
      }
      if (isAdtVal(v)) {
        if (v.$singleton) {
          return v.$name;
        }
        const parts = new Array(v.fields.length);
        for (let i = 0; i < v.fields.length; i++) {
          parts[i] = formatValueSync(v.fields[i], isRepr, active, true, st);
        }
        return v.$name + '(' + parts.join(', ') + ')';
      }
      return String(v);
    }

    function renderSkeletonPausable(skel, isRepr, active, cycleState) {
      if (!isAdtVal(skel)) {
        return formatValuePausableInner(skel, isRepr, active, cycleState, false);
      }
      const vName = skel.$name;
      if (vName === 'vs-str') {
        return String(skel.fields[0]);
      }
      if (vName === 'vs-value') {
        return formatValuePausableInner(skel.fields[0], isRepr, active, cycleState, false);
      }
      if (vName === 'vs-collection') {
        const nm = String(skel.fields[0]);
        const items = unrollSeqItems(skel.fields[1]);
        return rtMapArray(
          items,
          function(it) { return renderSkeletonPausable(it, true, active, cycleState); },
          function(parts) { return '[' + nm + ': ' + parts.join(', ') + ']'; }
        );
      }
      if (vName === 'vs-constr') {
        const nm = String(skel.fields[0]);
        const args = unrollSeqItems(skel.fields[1]);
        return rtMapArray(
          args,
          function(it) { return renderSkeletonPausable(it, true, active, cycleState); },
          function(parts) { return nm + '(' + parts.join(', ') + ')'; }
        );
      }
      if (vName === 'vs-seq') {
        const items = unrollSeqItems(skel.fields[0]);
        return rtMapArray(
          items,
          function(it) { return renderSkeletonPausable(it, isRepr, active, cycleState); },
          function(parts) { return parts.join(''); }
        );
      }
      if (vName === 'vs-matrix') {
        const rCnt = isNum(skel.fields[0]) ? jsnums.toFixnum(skel.fields[0], errbacks) : Number(skel.fields[0]);
        const cCnt = isNum(skel.fields[1]) ? jsnums.toFixnum(skel.fields[1], errbacks) : Number(skel.fields[1]);
        const items = unrollSeqItems(skel.fields[2]);
        return rtMapArray(
          items,
          function(it) { return renderSkeletonPausable(it, true, active, cycleState); },
          function(parts) { return '[matrix(' + String(rCnt) + ', ' + String(cCnt) + '): ' + parts.join(', ') + ']'; }
        );
      }
      if (vName === 'vs-row') {
        const hdrs = unrollSeqItems(skel.fields[0]);
        const vals = unrollSeqItems(skel.fields[1]);
        return rtMapArray(
          vals,
          function(it) { return renderSkeletonPausable(it, true, active, cycleState); },
          function(parts) {
            const pairs = hdrs.map(function(h, idx) {
              return String(h) + ': ' + (parts[idx] !== undefined ? parts[idx] : '');
            });
            return 'row: ' + pairs.join(', ');
          }
        );
      }
      if (vName === 'vs-table' || vName === 'vs-table-truncated') {
        const hdrs = unrollSeqItems(skel.fields[0]).map(String);
        const rowsSeq = unrollSeqItems(skel.fields[1]);
        const header = 'table: ' + hdrs.join(', ');
        if (rowsSeq.length === 0) {
          return header + ' end';
        }
        return rtMapArray(
          rowsSeq,
          function(rwVal) {
            const rwCells = unrollSeqItems(rwVal);
            return rtMapArray(
              rwCells,
              function(cell) { return renderSkeletonPausable(cell, true, active, cycleState); },
              function(cells) { return '  row: ' + cells.join(', '); }
            );
          },
          function(rowLines) {
            const trunc = vName === 'vs-table-truncated' ? '\n  ...' : '';
            return header + '\n' + rowLines.join('\n') + trunc + '\nend';
          }
        );
      }
      return formatValueSync(skel, isRepr, [], false);
    }

    function formatValuePausableInner(v, isRepr, active, cycleState, inAdtField) {
      if (typeof v === 'string') {
        return isRepr ? '"' + escapePyretStringChars(v) + '"' : v;
      }
      if (typeof v === 'boolean') return v ? 'true' : 'false';
      if (v === NOTHING) return 'nothing';
      if (typeof v === 'function') return (isRepr && v.$name) ? ('<function:' + v.$name + '>') : '<function>';
      if (isMethVal(v)) return '<method>';
      if (isNum(v)) return String(v);
      if (isRefVal(v)) {
        const hit = findActiveCycleEntry(active, 'store', v.$id);
        if (hit !== null) {
          if (hit.assigned === 0) hit.assigned = cycleState.next++;
          return '<cyclic-ref-' + String(hit.assigned) + '>';
        }
        if (!v.hasVal) {
          return '<uninitialized-ref>';
        }
        const entry = { ns: 'store', id: v.$id, assigned: 0 };
        const nextActive = [entry].concat(active);
        return rtStep(
          formatValuePausableInner(v.val, isRepr, nextActive, cycleState, false),
          function(inner) {
            return (hasHooksActive && isRepr && !inAdtField) ? ('ref(' + inner + ')') : inner;
          }
        );
      }
      if (isRawArrayVal(v)) {
        const hit = findActiveCycleEntry(active, 'store', v.$id);
        if (hit !== null) {
          if (hit.assigned === 0) hit.assigned = cycleState.next++;
          return '<cyclic-array-' + String(hit.assigned) + '>';
        }
        const entry = { ns: 'store', id: v.$id, assigned: 0 };
        const nextActive = [entry].concat(active);
        return rtMapArray(
          v.arr,
          function(el) { return formatValuePausableInner(el, true, nextActive, cycleState, false); },
          function(parts) { return '[raw-array: ' + parts.join(', ') + ']'; }
        );
      }
      if (isTupleVal(v)) {
        if (hasHooksActive && isRepr && v.elems.length === 2 && v.elems[0] === '__pyret_fun_arity_req__' && typeof v.elems[1] === 'function') {
          return String(v.elems[1].length);
        }
        if (hasHooksActive && isRepr && v.elems.length === 4 && v.elems[0] === '__pyret_narrow_box__' && isAdtVal(v.elems[2]) && v.elems[2].fields.length === 1 && isRefVal(v.elems[2].fields[0])) {
          const kind = v.elems[1];
          const target = v.elems[3];
          if ((kind === 'table' && isTableVal(target)) || (kind === 'row' && isRowVal(target)) || (kind === 'adt' && isAdtVal(target))) {
            setRef(v.elems[2].fields[0], target);
          }
          return '';
        }
        return rtMapArray(
          v.elems,
          function(el) { return formatValuePausableInner(el, isRepr, active, cycleState, false); },
          function(parts) { return '{ ' + parts.join('; ') + ' }'; }
        );
      }
      if (isRecordVal(v)) {
        if (Object.prototype.hasOwnProperty.call(v.dict, '_output')) {
          const hit = findActiveCycleEntry(active, 'heap', v.$id);
          if (hit !== null) {
            if (hit.assigned === 0) hit.assigned = cycleState.next++;
            return '<cyclic-object-' + String(hit.assigned) + '>';
          }
          const entry = { ns: 'heap', id: v.$id, assigned: 0 };
          const nextActive = [entry].concat(active);
          return rtStep(
            rtCall(function() {
              const m = getField(v, '_output');
              return m();
            }),
            function(skel) {
              return renderSkeletonPausable(skel, isRepr, nextActive, cycleState);
            }
          );
        }
        return rtMapArray(
          v.keys,
          function(k) {
            return rtStep(
              formatValuePausableInner(v.dict[k], isRepr, active, cycleState, false),
              function(fv) { return k + ': ' + fv; }
            );
          },
          function(parts) { return '{' + parts.join(', ') + '}'; }
        );
      }
      if (isRowVal(v)) {
        return rtMapArray(
          v.cols,
          function(col, i) {
            return rtStep(
              formatValuePausableInner(v.vals[i], true, active, cycleState, false),
              function(fv) { return col + ': ' + fv; }
            );
          },
          function(parts) { return 'row: ' + parts.join(', '); }
        );
      }
      if (isTableVal(v)) {
        const header = 'table: ' + v.cols.join(', ');
        if (v.rows.length === 0) {
          return header + ' end';
        }
        return rtMapArray(
          v.rows,
          function(rw) {
            return rtMapArray(
              rw,
              function(cell) { return formatValuePausableInner(cell, true, active, cycleState, false); },
              function(cells) { return '  row: ' + cells.join(', '); }
            );
          },
          function(rowLines) { return header + '\n' + rowLines.join('\n') + '\nend'; }
        );
      }
      if (isAdtVal(v)) {
        const outHook = adtOutputHooks.get(v.$adt);
        if (outHook !== undefined) {
          const ns = v.$singleton ? 'sing' : 'heap';
          const cid = v.$singleton ? (String(v.$adt) + ':' + String(v.$var)) : v.$id;
          const hit = findActiveCycleEntry(active, ns, cid);
          if (hit !== null) {
            if (hit.assigned === 0) hit.assigned = cycleState.next++;
            return '<cyclic-object-' + String(hit.assigned) + '>';
          }
          const entry = { ns: ns, id: cid, assigned: 0 };
          const nextActive = [entry].concat(active);
          return rtStep(
            rtCall(function() { return outHook(v); }),
            function(skel) { return renderSkeletonPausable(skel, isRepr, nextActive, cycleState); }
          );
        }
        if (v.$singleton) {
          return v.$name;
        }
        return rtMapArray(
          v.fields,
          function(fl) { return formatValuePausableInner(fl, isRepr, active, cycleState, true); },
          function(parts) { return v.$name + '(' + parts.join(', ') + ')'; }
        );
      }
      return String(v);
    }

    function toStringPausable(v) {
      syncHooksFromStore();
      return formatValuePausableInner(v, false, [], { next: 1 }, false);
    }

    function toReprPausable(v) {
      syncHooksFromStore();
      return formatValuePausableInner(v, true, [], { next: 1 }, false);
    }

    function toStringVal(v) {
      syncHooksFromStore();
      if (rt.kstack.length === 0 && rt.depth === 0) {
        return rt.runSync(function() { return formatValuePausableInner(v, false, [], { next: 1 }, false); });
      }
      return formatValueSync(v, false, [], false);
    }

    function toReprVal(v) {
      syncHooksFromStore();
      if (rt.kstack.length === 0 && rt.depth === 0) {
        return rt.runSync(function() { return formatValuePausableInner(v, true, [], { next: 1 }, false); });
      }
      return formatValueSync(v, true, [], false);
    }

    function checkNonNegTol(tol) {
      if (jsnums.isNegative(tol)) {
        throw new StaticPyretError('domain-error', 'negative tolerance ' + String(tol));
      }
      return tol;
    }

    function numWithinSmooth(tol, a, b) {
      return Boolean(jsnums.roughlyEqualsRel(a, b, tol, true, errbacks));
    }

    function numWithinAbs(tol, a, b) {
      return Boolean(jsnums.roughlyEquals(a, b, tol, errbacks));
    }

    function numWithinRel(tol, a, b) {
      return Boolean(jsnums.roughlyEqualsRel(a, b, tol, false, errbacks));
    }

    const K_TRUE = Object.freeze({ code: 1, reason: '' });
    const K_FALSE = Object.freeze({ code: 0, reason: '' });
    const K_UNK_FUN = Object.freeze({ code: -1, reason: 'Functions cannot be compared for equality' });
    const K_UNK_METH = Object.freeze({ code: -1, reason: 'Methods cannot be compared for equality' });
    const K_UNK_ROUGH = Object.freeze({ code: -1, reason: 'Roughnums cannot be compared for equality' });

    function combineKleeneObj(x, y) {
      if (x.code === 0 || y.code === 0) return K_FALSE;
      if (x.code === -1) return x;
      if (y.code === -1) return y;
      return K_TRUE;
    }

    function eqResultToKleene(er) {
      if (isAdtVal(er)) {
        if (er.$name === 'Equal') return K_TRUE;
        if (er.$name === 'NotEqual') return K_FALSE;
        if (er.$name === 'Unknown') {
          return { code: -1, reason: String(er.fields[0] || 'Values cannot be compared for equality') };
        }
      }
      if (er === true) return K_TRUE;
      if (er === false) return K_FALSE;
      return K_FALSE;
    }

    function makeEqCallback(mode, numLeaf, seenPairs) {
      return function(x, y) {
        return rtCall(function() {
          return rtStep(
            comparePausable(x, y, mode, numLeaf, seenPairs),
            function(kr) {
              if (!eqCtors) return kr.code === 1;
              if (kr.code === 1) return eqCtors.Equal;
              if (kr.code === 0) return eqCtors.NotEqual('', x, y);
              return eqCtors.Unknown(kr.reason || 'Values cannot be compared for equality', x, y);
            }
          );
        });
      };
    }

    function compareSeqPairs(lefts, rights, mode, numLeaf, seenPairs) {
      let idx = 0;
      let acc = K_TRUE;
      function loop(isResume) {
        let skipCheck = Boolean(isResume);
        while (idx < lefts.length) {
          if (!skipCheck && (--rt.gas <= 0 || rt.depth >= rt.maxDepth)) {
            rt.unwind.push({
              fn: function() { return loop(true); },
              pc: 0,
              l: [],
            });
            return SUSPEND;
          }
          skipCheck = false;
          const aEl = lefts[idx];
          const bEl = rights[idx];
          idx++;
          const r = comparePausable(aEl, bEl, mode, numLeaf, seenPairs);
          if (r === SUSPEND) {
            rt.unwind.push({
              fn: function(_fr, ans) {
                acc = combineKleeneObj(acc, ans);
                if (acc.code === 0) return K_FALSE;
                return loop(true);
              },
              pc: 0,
              l: [],
            });
            return SUSPEND;
          }
          acc = combineKleeneObj(acc, r);
          if (acc.code === 0) return K_FALSE;
        }
        return acc;
      }
      return loop(false);
    }

    function comparePausable(a, b, mode, numLeaf, seenPairs) {
      let curA = a;
      let curB = b;
      let accPrefix = K_TRUE;
      while (true) {
        if (typeof curA === 'function' && typeof curB === 'function') return combineKleeneObj(accPrefix, K_UNK_FUN);
        if (isMethVal(curA) && isMethVal(curB)) return combineKleeneObj(accPrefix, K_UNK_METH);
        if (isNum(curA) && isNum(curB)) return combineKleeneObj(accPrefix, numLeaf(curA, curB));
        if (typeof curA === 'string' && typeof curB === 'string') {
          return curA === curB ? accPrefix : K_FALSE;
        }
        if (typeof curA === 'boolean' && typeof curB === 'boolean') {
          return curA === curB ? accPrefix : K_FALSE;
        }
        if (curA === NOTHING && curB === NOTHING) return accPrefix;

        if (isRefVal(curA) && isRefVal(curB)) {
          if (mode === 'always') {
            return curA.$id === curB.$id ? accPrefix : K_FALSE;
          }
          const pKey = 'r:' + String(curA.$id) + ':' + String(curB.$id);
          if (curA.$id === curB.$id || seenPairs.has(pKey)) return accPrefix;
          if (!curA.hasVal || !curB.hasVal) {
            throw new StaticPyretError('uninitialized', 'Attempted to compare an uninitialized ref');
          }
          const nextSeen = new Set(seenPairs);
          nextSeen.add(pKey);
          return rtStep(
            comparePausable(curA.val, curB.val, mode, numLeaf, nextSeen),
            function(r) { return combineKleeneObj(accPrefix, r); }
          );
        }

        if (isRawArrayVal(curA) && isRawArrayVal(curB)) {
          if (mode === 'always') {
            return curA.$id === curB.$id ? accPrefix : K_FALSE;
          }
          const pKey = 'a:' + String(curA.$id) + ':' + String(curB.$id);
          if (curA.$id === curB.$id || seenPairs.has(pKey)) return accPrefix;
          if (curA.arr.length !== curB.arr.length) return K_FALSE;
          const nextSeen = new Set(seenPairs);
          nextSeen.add(pKey);
          return rtStep(
            compareSeqPairs(curA.arr, curB.arr, mode, numLeaf, nextSeen),
            function(r) { return combineKleeneObj(accPrefix, r); }
          );
        }

        if (isTupleVal(curA) && isTupleVal(curB)) {
          if (curA.$id === curB.$id) return accPrefix;
          if (curA.elems.length !== curB.elems.length) return K_FALSE;
          return rtStep(
            compareSeqPairs(curA.elems, curB.elems, mode, numLeaf, seenPairs),
            function(r) { return combineKleeneObj(accPrefix, r); }
          );
        }

        if (isRecordVal(curA) && isRecordVal(curB)) {
          if (curA.$id === curB.$id) return accPrefix;
          if (Object.prototype.hasOwnProperty.call(curA.dict, '_equals')) {
            if (!Object.prototype.hasOwnProperty.call(curB.dict, '_equals')) return K_FALSE;
            if (curA.$id === curB.$id) return accPrefix;
            const recA = curA;
            const recB = curB;
            const eqCb = makeEqCallback(mode, numLeaf, seenPairs);
            return rtStep(
              rtCall(function() {
                const m = getField(recA, '_equals');
                return m(recB, eqCb);
              }),
              function(er) { return combineKleeneObj(accPrefix, eqResultToKleene(er)); }
            );
          }
          if (Object.prototype.hasOwnProperty.call(curB.dict, '_equals')) return K_FALSE;
          if (curA.keys.length !== curB.keys.length) return K_FALSE;
          for (let i = 0; i < curA.keys.length; i++) {
            if (!Object.prototype.hasOwnProperty.call(curB.dict, curA.keys[i])) return K_FALSE;
          }
          for (let i = 0; i < curB.keys.length; i++) {
            if (!Object.prototype.hasOwnProperty.call(curA.dict, curB.keys[i])) return K_FALSE;
          }
          const leftVals = new Array(curA.keys.length);
          const rightVals = new Array(curA.keys.length);
          for (let i = 0; i < curA.keys.length; i++) {
            const k = curA.keys[i];
            leftVals[i] = curA.dict[k];
            rightVals[i] = curB.dict[k];
          }
          return rtStep(
            compareSeqPairs(leftVals, rightVals, mode, numLeaf, seenPairs),
            function(r) { return combineKleeneObj(accPrefix, r); }
          );
        }

        if (isAdtVal(curA) && isAdtVal(curB)) {
          if (curA.$adt !== curB.$adt) return K_FALSE;
          if (!curA.$singleton && !curB.$singleton && curA.$id === curB.$id) return accPrefix;
          if (hasHooksActive && isImageVal(curA) && isImageVal(curB)) {
            if (!curA.$singleton && !curB.$singleton && curA.$id === curB.$id) return accPrefix;
            const rA = rasterizeImageToRgba(curA);
            const rB = rasterizeImageToRgba(curB);
            if (rA.width !== rB.width || rA.height !== rB.height || rA.rgba.length !== rB.rgba.length) return K_FALSE;
            for (let pi = 0; pi < rA.rgba.length; pi++) {
              if (rA.rgba[pi] !== rB.rgba[pi]) return K_FALSE;
            }
            return accPrefix;
          }
          const adtHook = adtEqualsHooks.get(curA.$adt);
          if (adtHook !== undefined) {
            if ((curA.$singleton && curB.$singleton && curA.$var === curB.$var) || (!curA.$singleton && curA.$id === curB.$id)) {
              return accPrefix;
            }
            const adtA = curA;
            const adtB = curB;
            const eqCb = makeEqCallback(mode, numLeaf, seenPairs);
            return rtStep(
              rtCall(function() { return adtHook(adtA, adtB, eqCb); }),
              function(er) { return combineKleeneObj(accPrefix, eqResultToKleene(er)); }
            );
          }
          if (curA.$var !== curB.$var || curA.fields.length !== curB.fields.length) return K_FALSE;
          if (curA.fields.length === 0) return accPrefix;
          if (curA.fields.length === 2 && --rt.gas > 0 && rt.depth < rt.maxDepth) {
            const headRes = comparePausable(curA.fields[0], curB.fields[0], mode, numLeaf, seenPairs);
            if (headRes === SUSPEND) {
              const tailA = curA.fields[1];
              const tailB = curB.fields[1];
              const savedPref = accPrefix;
              rt.unwind.push({
                fn: function(_fr, ans) {
                  const comb = combineKleeneObj(savedPref, ans);
                  if (comb.code === 0) return K_FALSE;
                  return rtStep(
                    comparePausable(tailA, tailB, mode, numLeaf, seenPairs),
                    function(tr) { return combineKleeneObj(comb, tr); }
                  );
                },
                pc: 0,
                l: [],
              });
              return SUSPEND;
            }
            accPrefix = combineKleeneObj(accPrefix, headRes);
            if (accPrefix.code === 0) return K_FALSE;
            curA = curA.fields[1];
            curB = curB.fields[1];
            continue;
          }
          return rtStep(
            compareSeqPairs(curA.fields, curB.fields, mode, numLeaf, seenPairs),
            function(r) { return combineKleeneObj(accPrefix, r); }
          );
        }

        if (isRowVal(curA) && isRowVal(curB)) {
          if (curA.$id === curB.$id) return accPrefix;
          if (curA.cols.length !== curB.cols.length) return K_FALSE;
          for (let i = 0; i < curA.cols.length; i++) {
            if (curA.cols[i] !== curB.cols[i]) return K_FALSE;
          }
          return rtStep(
            compareSeqPairs(curA.vals, curB.vals, mode, numLeaf, seenPairs),
            function(r) { return combineKleeneObj(accPrefix, r); }
          );
        }

        if (isTableVal(curA) && isTableVal(curB)) {
          if (curA.$id === curB.$id) return accPrefix;
          if (curA.cols.length !== curB.cols.length || curA.rows.length !== curB.rows.length) return K_FALSE;
          for (let c = 0; c < curA.cols.length; c++) {
            if (curA.cols[c] !== curB.cols[c]) return K_FALSE;
          }
          const flatA = [];
          const flatB = [];
          for (let r = 0; r < curA.rows.length; r++) {
            const ra = curA.rows[r];
            const rb = curB.rows[r];
            for (let c = 0; c < ra.length; c++) {
              flatA.push(ra[c]);
              flatB.push(rb[c]);
            }
          }
          return rtStep(
            compareSeqPairs(flatA, flatB, mode, numLeaf, seenPairs),
            function(r) { return combineKleeneObj(accPrefix, r); }
          );
        }

        return K_FALSE;
      }
    }

    function kleeneObjToBool(kr, fallbackMsg) {
      if (kr.code === 1) return true;
      if (kr.code === 0) return false;
      throw new StaticPyretError('equality-failure', kr.reason || fallbackMsg);
    }

    function exactNumLeaf(a, b) {
      const aR = jsnums.isRoughnum(a);
      const bR = jsnums.isRoughnum(b);
      if (aR && bR) {
        return {
          code: -1,
          reason:
            'Attempted to compare two Roughnums for exact equality (' +
            formatValueSync(a, true, [], false) +
            ' and ' +
            formatValueSync(b, true, [], false) +
            "), which is not allowed. Consider using 'is-roughly' or 'within' instead.",
        };
      }
      if (aR || bR) {
        return {
          code: -1,
          reason:
            'Attempted to compare a Roughnum and an Exactnum for exact equality (' +
            formatValueSync(a, true, [], false) +
            ' and ' +
            formatValueSync(b, true, [], false) +
            "), which is not allowed. Consider using 'is-roughly' or 'within' instead.",
        };
      }
      return jsnums.equals(a, b, errbacks) ? K_TRUE : K_FALSE;
    }

    function withinGeneric(tol, a, b, numCmpBool, mode) {
      syncHooksFromStore();
      checkNonNegTol(tol);
      const leaf = function(x, y) {
        try {
          return numCmpBool(tol, x, y) ? K_TRUE : K_FALSE;
        } catch (e) {
          if (e && e.tag === 'equality-failure') {
            return { code: -1, reason: e.message || 'Roughnums cannot be compared for equality' };
          }
          throw e;
        }
      };
      return rtStep(
        comparePausable(a, b, mode, leaf, new Set()),
        function(kr) { return kleeneObjToBool(kr, 'Functions or methods cannot be compared for equality'); }
      );
    }

    function equalAlways(a, b) {
      if (typeof a === 'number' && typeof b === 'number') return a === b;
      if (typeof a === 'string' && typeof b === 'string') return a === b;
      if (typeof a === 'boolean' && typeof b === 'boolean') return a === b;
      if (a === NOTHING && b === NOTHING) return true;
      syncHooksFromStore();
      return rtStep(
        comparePausable(a, b, 'always', exactNumLeaf, new Set()),
        function(kr) { return kleeneObjToBool(kr, 'Values cannot be compared for exact equality'); }
      );
    }

    function equalNow(a, b) {
      syncHooksFromStore();
      return rtStep(
        comparePausable(a, b, 'now', exactNumLeaf, new Set()),
        function(kr) { return kleeneObjToBool(kr, 'Values cannot be compared for equality'); }
      );
    }

    function identical(a, b) {
      if (typeof a === 'function' && typeof b === 'function') {
        throw new StaticPyretError('equality-failure', 'Functions cannot be compared for identity');
      }
      if (isMethVal(a) && isMethVal(b)) {
        throw new StaticPyretError('equality-failure', 'Methods cannot be compared for identity');
      }
      if (isNum(a) && isNum(b)) {
        const aR = jsnums.isRoughnum(a);
        const bR = jsnums.isRoughnum(b);
        if (aR && bR) {
          throw new StaticPyretError('equality-failure', 'Roughnums cannot be compared for identity');
        }
        if (aR || bR) {
          return false;
        }
        return Boolean(jsnums.equals(a, b, errbacks));
      }
      if (typeof a === 'string' && typeof b === 'string') return a === b;
      if (typeof a === 'boolean' && typeof b === 'boolean') return a === b;
      if (a === NOTHING && b === NOTHING) return true;
      if (isTupleVal(a) && isTupleVal(b)) return a.$id === b.$id;
      if (isRecordVal(a) && isRecordVal(b)) return a.$id === b.$id;
      if (isRowVal(a) && isRowVal(b)) return a.$id === b.$id;
      if (isTableVal(a) && isTableVal(b)) return a.$id === b.$id;
      if (isRefVal(a) && isRefVal(b)) return a.$id === b.$id;
      if (isRawArrayVal(a) && isRawArrayVal(b)) return a.$id === b.$id;
      if (isAdtVal(a) && isAdtVal(b)) {
        if (a.$adt !== b.$adt || a.$var !== b.$var) return false;
        if (a.$singleton && b.$singleton) return true;
        return a.$id === b.$id;
      }
      return false;
    }

    const isNodeEnv = Boolean(
      typeof process !== 'undefined' && process.versions && process.versions.node && typeof require === 'function'
    );
    const nodeFs = isNodeEnv ? require('fs') : null;
    const nodePath = isNodeEnv ? require('path') : null;
    const nodeZlib = isNodeEnv ? require('zlib') : null;
    const nodeChildProcess = isNodeEnv ? require('child_process') : null;
    const fetchedImageUrlCache = createStaticRuntime._imgUrlCache || (createStaticRuntime._imgUrlCache = new Map());

    const hasVirtualFs = Boolean(opts.virtualFs && typeof opts.virtualFs === 'object');
    const vfsFiles = Object.create(null);
    const vfsDirs = new Set(['/']);
    if (hasVirtualFs) {
      const keys = Object.keys(opts.virtualFs);
      for (let i = 0; i < keys.length; i++) {
        const rawK = keys[i];
        const normK = posixNormalize(rawK.startsWith('/') ? rawK : ('/' + rawK));
        vfsFiles[normK] = String(opts.virtualFs[rawK]);
        let d = posixDirname(normK);
        while (d && !vfsDirs.has(d)) {
          vfsDirs.add(d);
          if (d === '/') break;
          d = posixDirname(d);
        }
      }
    }

    const stdinQueue = Array.isArray(opts.stdin) ? opts.stdin.slice() : null;

    function posixNormalize(p) {
      const s = String(p || '');
      if (s === '') return '.';
      const isAbs = s.charCodeAt(0) === 47;
      const rawParts = s.split('/');
      const out = [];
      for (let i = 0; i < rawParts.length; i++) {
        const seg = rawParts[i];
        if (!seg || seg === '.') continue;
        if (seg === '..') {
          if (out.length > 0 && out[out.length - 1] !== '..') {
            out.pop();
          } else if (!isAbs) {
            out.push('..');
          }
        } else {
          out.push(seg);
        }
      }
      const joined = out.join('/');
      if (isAbs) return '/' + joined;
      return joined || '.';
    }

    function posixJoin(a, b) {
      const sa = String(a || '');
      const sb = String(b || '');
      if (!sa) return posixNormalize(sb);
      if (!sb) return posixNormalize(sa);
      return posixNormalize(sa + '/' + sb);
    }

    function posixResolve(p) {
      const sp = String(p || '');
      if (sp.startsWith('/')) return posixNormalize(sp);
      const base = typeof opts.baseDir === 'string' && opts.baseDir
        ? opts.baseDir
        : (isNodeEnv && typeof process.cwd === 'function' && !hasVirtualFs ? process.cwd() : '/');
      return posixNormalize(base + '/' + sp);
    }

    function posixDirname(p) {
      const norm = posixNormalize(p);
      if (norm === '/') return '/';
      const idx = norm.lastIndexOf('/');
      if (idx < 0) return '.';
      if (idx === 0) return '/';
      return norm.slice(0, idx);
    }

    function posixBasename(p, ext) {
      const norm = posixNormalize(p);
      if (norm === '/') return '';
      const idx = norm.lastIndexOf('/');
      const base = idx < 0 ? norm : norm.slice(idx + 1);
      if (ext && base.endsWith(ext) && base.length > ext.length) {
        return base.slice(0, base.length - ext.length);
      }
      return base;
    }

    function posixExtname(p) {
      const base = posixBasename(p, '');
      const dot = base.lastIndexOf('.');
      if (dot <= 0) return '';
      return base.slice(dot);
    }

    function posixRelative(from, to) {
      const f = posixResolve(from);
      const t = posixResolve(to);
      if (f === t) return '';
      const fp = f === '/' ? [] : f.slice(1).split('/');
      const tp = t === '/' ? [] : t.slice(1).split('/');
      let common = 0;
      while (common < fp.length && common < tp.length && fp[common] === tp[common]) {
        common++;
      }
      const up = [];
      for (let i = common; i < fp.length; i++) up.push('..');
      for (let i = common; i < tp.length; i++) up.push(tp[i]);
      return up.join('/');
    }

    function vfsKey(p) {
      return posixResolve(p);
    }

    function resolveNodeFsPath(p) {
      const sp = String(p);
      if (nodePath && typeof opts.baseDir === 'string' && opts.baseDir && !nodePath.isAbsolute(sp)) {
        return nodePath.resolve(opts.baseDir, sp);
      }
      return sp;
    }

    const crcTable = (function() {
      const tbl = new Uint32Array(256);
      for (let n = 0; n < 256; n++) {
        let c = n;
        for (let k = 0; k < 8; k++) {
          c = (c & 1) ? (0xEDB88320 ^ (c >>> 1)) : (c >>> 1);
        }
        tbl[n] = c >>> 0;
      }
      return tbl;
    })();

    function crc32Buf(buf) {
      let c = 0xFFFFFFFF;
      for (let i = 0; i < buf.length; i++) {
        c = crcTable[(c ^ buf[i]) & 0xFF] ^ (c >>> 8);
      }
      return (c ^ 0xFFFFFFFF) >>> 0;
    }

    function makePngChunk(typeStr, dataBuf) {
      const chunk = Buffer.alloc(12 + dataBuf.length);
      chunk.writeUInt32BE(dataBuf.length >>> 0, 0);
      chunk.write(typeStr, 4, 4, 'ascii');
      if (dataBuf.length > 0) {
        dataBuf.copy(chunk, 8);
      }
      const crc = crc32Buf(chunk.subarray(4, 8 + dataBuf.length));
      chunk.writeUInt32BE(crc >>> 0, 8 + dataBuf.length);
      return chunk;
    }

    function encodeRgbaToPngBuffer(w, h, rgba) {
      const ww = Math.max(1, Math.floor(w));
      const hh = Math.max(1, Math.floor(h));
      const raw = Buffer.alloc(hh * (1 + ww * 4));
      for (let y = 0; y < hh; y++) {
        const rowOff = y * (1 + ww * 4);
        raw[rowOff] = 0;
        for (let x = 0; x < ww; x++) {
          const si = (y * ww + x) * 4;
          const di = rowOff + 1 + x * 4;
          raw[di] = rgba[si] || 0;
          raw[di + 1] = rgba[si + 1] || 0;
          raw[di + 2] = rgba[si + 2] || 0;
          raw[di + 3] = rgba[si + 3] || 0;
        }
      }
      const ihdr = Buffer.alloc(13);
      ihdr.writeUInt32BE(ww >>> 0, 0);
      ihdr.writeUInt32BE(hh >>> 0, 4);
      ihdr[8] = 8;
      ihdr[9] = 6;
      ihdr[10] = 0;
      ihdr[11] = 0;
      ihdr[12] = 0;
      const compressed = nodeZlib.deflateSync(raw);
      const sig = Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]);
      return Buffer.concat([
        sig,
        makePngChunk('IHDR', ihdr),
        makePngChunk('IDAT', compressed),
        makePngChunk('IEND', Buffer.alloc(0)),
      ]);
    }

    function paethPred(a, b, c) {
      const p = a + b - c;
      const pa = Math.abs(p - a);
      const pb = Math.abs(p - b);
      const pc = Math.abs(p - c);
      if (pa <= pb && pa <= pc) return a;
      if (pb <= pc) return b;
      return c;
    }

    function decodePngBufferToPacked(buf) {
      if (buf && buf.length >= 4 && buf[0] === 0xff && buf[1] === 0xd8) {
        let jPos = 2;
        while (jPos + 9 < buf.length) {
          if (buf[jPos] !== 0xff) {
            jPos++;
            continue;
          }
          while (jPos < buf.length && buf[jPos] === 0xff) jPos++;
          if (jPos >= buf.length) break;
          const marker = buf[jPos++];
          if (marker === 0xd9 || marker === 0xda) break;
          if (jPos + 2 > buf.length) break;
          const segLen = buf.readUInt16BE(jPos);
          if (segLen < 2 || jPos + segLen > buf.length) break;
          if (
            (marker >= 0xc0 && marker <= 0xc3) ||
            (marker >= 0xc5 && marker <= 0xc7) ||
            (marker >= 0xc9 && marker <= 0xcb) ||
            (marker >= 0xcd && marker <= 0xcf)
          ) {
            const jh = Math.max(1, buf.readUInt16BE(jPos + 3));
            const jw = Math.max(1, buf.readUInt16BE(jPos + 5));
            const fallback = new Array(jw * jh).fill(200 * 16777216 + 200 * 65536 + 200 * 256 + 255);
            return { width: jw, height: jh, packed: fallback };
          }
          jPos += segLen;
        }
        throw new StaticPyretError('host-io', 'Invalid JPEG image data');
      }
      if (!buf || buf.length < 33 || buf[0] !== 137 || buf[1] !== 80 || buf[2] !== 78 || buf[3] !== 71) {
        throw new StaticPyretError('host-io', 'Invalid PNG image data');
      }
      let pos = 8;
      let width = 0;
      let height = 0;
      let bitDepth = 8;
      let colorType = 6;
      const idats = [];
      while (pos + 8 <= buf.length) {
        const len = buf.readUInt32BE(pos);
        const type = buf.toString('ascii', pos + 4, pos + 8);
        const dataStart = pos + 8;
        const dataEnd = dataStart + len;
        if (dataEnd + 4 > buf.length) break;
        const chunkData = buf.subarray(dataStart, dataEnd);
        if (type === 'IHDR') {
          width = chunkData.readUInt32BE(0);
          height = chunkData.readUInt32BE(4);
          bitDepth = chunkData[8];
          colorType = chunkData[9];
        } else if (type === 'IDAT') {
          idats.push(chunkData);
        } else if (type === 'IEND') {
          break;
        }
        pos = dataEnd + 4;
      }
      if (width <= 0 || height <= 0) {
        throw new StaticPyretError('host-io', 'Invalid PNG dimensions');
      }
      if (bitDepth !== 8 || (colorType !== 6 && colorType !== 2)) {
        const fallback = new Array(width * height).fill(200 * 16777216 + 200 * 65536 + 200 * 256 + 255);
        return { width: width, height: height, packed: fallback };
      }
      const bpp = colorType === 6 ? 4 : 3;
      const stride = width * bpp;
      const raw = nodeZlib.inflateSync(Buffer.concat(idats));
      const recon = new Uint8Array(height * stride);
      for (let y = 0; y < height; y++) {
        const filterType = raw[y * (1 + stride)];
        const srcRow = y * (1 + stride) + 1;
        const dstRow = y * stride;
        for (let i = 0; i < stride; i++) {
          const xByte = raw[srcRow + i];
          const a = i >= bpp ? recon[dstRow + i - bpp] : 0;
          const b = y > 0 ? recon[dstRow - stride + i] : 0;
          const c = (y > 0 && i >= bpp) ? recon[dstRow - stride + i - bpp] : 0;
          let v = xByte;
          if (filterType === 1) v = (xByte + a) & 255;
          else if (filterType === 2) v = (xByte + b) & 255;
          else if (filterType === 3) v = (xByte + ((a + b) >> 1)) & 255;
          else if (filterType === 4) v = (xByte + paethPred(a, b, c)) & 255;
          recon[dstRow + i] = v;
        }
      }
      const packed = new Array(width * height);
      for (let i = 0; i < width * height; i++) {
        const o = i * bpp;
        const r = recon[o];
        const g = recon[o + 1];
        const b = recon[o + 2];
        const a = bpp === 4 ? recon[o + 3] : 255;
        packed[i] = r * 16777216 + g * 65536 + b * 256 + a;
      }
      return { width: width, height: height, packed: packed };
    }

    function isImageVal(v) {
      return Boolean(isAdtVal(v) && typeof v.$name === 'string' && v.$name.startsWith('img-'));
    }

    function numToFloat(v) {
      if (typeof v === 'number') return v;
      return jsnums.toFixnum(v, errbacks);
    }

    function extractColorRgba(colorAdt, extraAlpha) {
      if (!isAdtVal(colorAdt) || colorAdt.fields.length < 4) {
        return [0, 0, 0, 255];
      }
      const r = Math.max(0, Math.min(255, Math.round(numToFloat(colorAdt.fields[0]))));
      const g = Math.max(0, Math.min(255, Math.round(numToFloat(colorAdt.fields[1]))));
      const b = Math.max(0, Math.min(255, Math.round(numToFloat(colorAdt.fields[2]))));
      const a0 = Math.max(0, Math.min(1, numToFloat(colorAdt.fields[3])));
      const mul = typeof extraAlpha === 'number' ? Math.max(0, Math.min(1, extraAlpha)) : 1;
      return [r, g, b, Math.max(0, Math.min(255, Math.round(a0 * mul * 255)))];
    }

    function colorToCssString(colorAdt, extraAlpha) {
      const rgba = extractColorRgba(colorAdt, extraAlpha);
      return 'rgba(' + rgba[0] + ',' + rgba[1] + ',' + rgba[2] + ',' + (rgba[3] / 255) + ')';
    }

    function pyretListToJsArray(lst) {
      const out = [];
      let cur = lst;
      while (isAdtVal(cur) && !cur.$singleton && cur.$name === 'link' && cur.fields.length === 2) {
        out.push(cur.fields[0]);
        cur = cur.fields[1];
      }
      return out;
    }

    function getImageDims(img) {
      if (!isImageVal(img) || img.$name === 'img-empty' || img.fields.length < 2) {
        return { w: 0, h: 0 };
      }
      return {
        w: Math.max(0, numToFloat(img.fields[0])),
        h: Math.max(0, numToFloat(img.fields[1])),
      };
    }

    function drawImageNodeOnContext(ctx2d, img, docRef) {
      if (!isImageVal(img) || img.$name === 'img-empty') return;
      const f = img.fields;
      const w = Math.max(0, numToFloat(f[0]));
      const h = Math.max(0, numToFloat(f[1]));
      const tag = img.$name;
      if (tag === 'img-ellipse') {
        const mode = String(f[4]);
        const alpha = numToFloat(f[5]);
        const css = colorToCssString(f[6], alpha);
        ctx2d.save();
        ctx2d.beginPath();
        ctx2d.ellipse(w / 2, h / 2, Math.max(0, w / 2), Math.max(0, h / 2), 0, 0, Math.PI * 2);
        if (mode === 'outline') {
          ctx2d.strokeStyle = css;
          ctx2d.lineWidth = 1;
          ctx2d.stroke();
        } else {
          ctx2d.fillStyle = css;
          ctx2d.fill();
        }
        ctx2d.restore();
        return;
      }
      if (tag === 'img-wedge') {
        const rad = Math.max(0, numToFloat(f[4]));
        const angDeg = numToFloat(f[5]);
        const mode = String(f[6]);
        const alpha = numToFloat(f[7]);
        const css = colorToCssString(f[8], alpha);
        ctx2d.save();
        ctx2d.beginPath();
        ctx2d.moveTo(rad, rad);
        ctx2d.arc(rad, rad, rad, 0, -(angDeg * Math.PI) / 180, angDeg >= 0);
        ctx2d.closePath();
        if (mode === 'outline') {
          ctx2d.strokeStyle = css;
          ctx2d.lineWidth = 1;
          ctx2d.stroke();
        } else {
          ctx2d.fillStyle = css;
          ctx2d.fill();
        }
        ctx2d.restore();
        return;
      }
      if (tag === 'img-rect') {
        const mode = String(f[4]);
        const alpha = numToFloat(f[5]);
        const css = colorToCssString(f[6], alpha);
        ctx2d.save();
        if (mode === 'outline') {
          ctx2d.strokeStyle = css;
          ctx2d.lineWidth = 1;
          ctx2d.strokeRect(0.5, 0.5, Math.max(0, w - 1), Math.max(0, h - 1));
        } else {
          ctx2d.fillStyle = css;
          ctx2d.fillRect(0, 0, w, h);
        }
        ctx2d.restore();
        return;
      }
      if (tag === 'img-polygon') {
        const pts = pyretListToJsArray(f[4]);
        const mode = String(f[5]);
        const alpha = numToFloat(f[6]);
        const css = colorToCssString(f[7], alpha);
        if (pts.length === 0) return;
        ctx2d.save();
        ctx2d.beginPath();
        for (let i = 0; i < pts.length; i++) {
          const pt = pts[i];
          const px = isTupleVal(pt) ? numToFloat(pt.elems[0]) : 0;
          const py = isTupleVal(pt) ? numToFloat(pt.elems[1]) : 0;
          if (i === 0) ctx2d.moveTo(px, py);
          else ctx2d.lineTo(px, py);
        }
        ctx2d.closePath();
        if (mode === 'outline') {
          ctx2d.strokeStyle = css;
          ctx2d.lineWidth = 1;
          ctx2d.stroke();
        } else {
          ctx2d.fillStyle = css;
          ctx2d.fill();
        }
        ctx2d.restore();
        return;
      }
      if (tag === 'img-line') {
        const x1 = numToFloat(f[4]);
        const y1 = numToFloat(f[5]);
        const x2 = numToFloat(f[6]);
        const y2 = numToFloat(f[7]);
        const css = colorToCssString(f[8], 1);
        ctx2d.save();
        ctx2d.strokeStyle = css;
        ctx2d.lineWidth = 1;
        ctx2d.beginPath();
        ctx2d.moveTo(x1, y1);
        ctx2d.lineTo(x2, y2);
        ctx2d.stroke();
        ctx2d.restore();
        return;
      }
      if (tag === 'img-text') {
        const base = numToFloat(f[4]);
        const txt = String(f[5]);
        const sz = Math.max(1, numToFloat(f[6]));
        const css = colorToCssString(f[7], 1);
        const face = String(f[8] || 'sans-serif');
        const style = String(f[10] || 'normal');
        const weight = String(f[11] || 'normal');
        const underline = Boolean(f[12]);
        ctx2d.save();
        ctx2d.fillStyle = css;
        const fontStyle = style === 'italic' || style === 'slant' ? 'italic ' : '';
        const fontWeight = weight === 'bold' ? 'bold ' : '';
        ctx2d.font = fontStyle + fontWeight + sz + 'px ' + face;
        ctx2d.textBaseline = 'alphabetic';
        ctx2d.fillText(txt, 0, base);
        if (underline) {
          ctx2d.strokeStyle = css;
          ctx2d.lineWidth = 1;
          ctx2d.beginPath();
          ctx2d.moveTo(0, base + 2);
          ctx2d.lineTo(w, base + 2);
          ctx2d.stroke();
        }
        ctx2d.restore();
        return;
      }
      if (tag === 'img-overlay') {
        const topImg = f[5];
        const topDx = numToFloat(f[6]);
        const topDy = numToFloat(f[7]);
        const botImg = f[8];
        const botDx = numToFloat(f[9]);
        const botDy = numToFloat(f[10]);
        const clipToBot = Boolean(f[11]);
        ctx2d.save();
        if (clipToBot) {
          ctx2d.beginPath();
          ctx2d.rect(0, 0, w, h);
          ctx2d.clip();
        }
        ctx2d.save();
        ctx2d.translate(botDx, botDy);
        drawImageNodeOnContext(ctx2d, botImg, docRef);
        ctx2d.restore();
        ctx2d.save();
        ctx2d.translate(topDx, topDy);
        drawImageNodeOnContext(ctx2d, topImg, docRef);
        ctx2d.restore();
        ctx2d.restore();
        return;
      }
      if (tag === 'img-rotate') {
        const deg = numToFloat(f[4]);
        const inner = f[5];
        const idims = getImageDims(inner);
        ctx2d.save();
        ctx2d.translate(w / 2, h / 2);
        ctx2d.rotate((-deg * Math.PI) / 180);
        ctx2d.translate(-idims.w / 2, -idims.h / 2);
        drawImageNodeOnContext(ctx2d, inner, docRef);
        ctx2d.restore();
        return;
      }
      if (tag === 'img-scale') {
        const sx = numToFloat(f[4]);
        const sy = numToFloat(f[5]);
        const inner = f[6];
        ctx2d.save();
        ctx2d.translate(sx < 0 ? w : 0, sy < 0 ? h : 0);
        ctx2d.scale(sx, sy);
        drawImageNodeOnContext(ctx2d, inner, docRef);
        ctx2d.restore();
        return;
      }
      if (tag === 'img-crop') {
        const cx = numToFloat(f[4]);
        const cy = numToFloat(f[5]);
        const cw = Math.max(0, numToFloat(f[6]));
        const ch = Math.max(0, numToFloat(f[7]));
        const inner = f[8];
        ctx2d.save();
        ctx2d.beginPath();
        ctx2d.rect(0, 0, cw, ch);
        ctx2d.clip();
        ctx2d.translate(-cx, -cy);
        drawImageNodeOnContext(ctx2d, inner, docRef);
        ctx2d.restore();
        return;
      }
      if (tag === 'img-frame') {
        const inner = f[4];
        ctx2d.save();
        drawImageNodeOnContext(ctx2d, inner, docRef);
        ctx2d.strokeStyle = 'rgba(0,0,0,1)';
        ctx2d.lineWidth = 1;
        ctx2d.strokeRect(0.5, 0.5, Math.max(0, w - 1), Math.max(0, h - 1));
        ctx2d.restore();
        return;
      }
      if (tag === 'img-pinhole') {
        const px = numToFloat(f[2]);
        const py = numToFloat(f[3]);
        const drawMark = Boolean(f[5]);
        const inner = f[6];
        ctx2d.save();
        drawImageNodeOnContext(ctx2d, inner, docRef);
        if (drawMark) {
          ctx2d.strokeStyle = 'rgba(0,0,0,1)';
          ctx2d.lineWidth = 1;
          ctx2d.beginPath();
          ctx2d.moveTo(px - 4, py);
          ctx2d.lineTo(px + 4, py);
          ctx2d.moveTo(px, py - 4);
          ctx2d.lineTo(px, py + 4);
          ctx2d.stroke();
        }
        ctx2d.restore();
        return;
      }
      if (tag === 'img-bitmap') {
        const bw = Math.max(1, Math.round(w));
        const bh = Math.max(1, Math.round(h));
        const arrVal = f[4];
        if (!isRawArrayVal(arrVal) || !docRef) return;
        const off = docRef.createElement('canvas');
        off.width = bw;
        off.height = bh;
        const octx = off.getContext('2d');
        const imgData = octx.createImageData(bw, bh);
        const d = imgData.data;
        const src = arrVal.arr;
        const lim = Math.min(bw * bh, src.length);
        for (let i = 0; i < lim; i++) {
          const pk = Math.floor(numToFloat(src[i]));
          const o = i * 4;
          d[o] = Math.floor(pk / 16777216) & 255;
          d[o + 1] = Math.floor(pk / 65536) & 255;
          d[o + 2] = Math.floor(pk / 256) & 255;
          d[o + 3] = pk & 255;
        }
        octx.putImageData(imgData, 0, 0);
        ctx2d.drawImage(off, 0, 0);
      }
    }

    function renderImageOnCanvas(imgVal, canvas) {
      const dims = getImageDims(imgVal);
      const cw = Math.max(1, Math.ceil(dims.w));
      const ch = Math.max(1, Math.ceil(dims.h));
      if (canvas.width !== cw) canvas.width = cw;
      if (canvas.height !== ch) canvas.height = ch;
      const ctx2d = canvas.getContext('2d');
      ctx2d.clearRect(0, 0, cw, ch);
      drawImageNodeOnContext(ctx2d, imgVal, canvas.ownerDocument);
      return { width: cw, height: ch, ctx2d: ctx2d };
    }

    function renderImageToContainer(imgVal, container) {
      const target = container || opts.outputContainer || (typeof document !== 'undefined' ? document.getElementById('output') : null);
      if (!target || !target.ownerDocument) return null;
      const canvas = target.ownerDocument.createElement('canvas');
      canvas.className = 'pyret-image-canvas';
      renderImageOnCanvas(imgVal, canvas);
      target.appendChild(canvas);
      target.scrollTop = target.scrollHeight;
      return canvas;
    }

    function blendPixel(buf, bw, bh, x, y, rgba) {
      const ix = Math.floor(x);
      const iy = Math.floor(y);
      if (ix < 0 || iy < 0 || ix >= bw || iy >= bh) return;
      const o = (iy * bw + ix) * 4;
      const sa = rgba[3] / 255;
      if (sa <= 0) return;
      const da = buf[o + 3] / 255;
      const outA = sa + da * (1 - sa);
      if (outA <= 0) return;
      buf[o] = Math.round((rgba[0] * sa + buf[o] * da * (1 - sa)) / outA);
      buf[o + 1] = Math.round((rgba[1] * sa + buf[o + 1] * da * (1 - sa)) / outA);
      buf[o + 2] = Math.round((rgba[2] * sa + buf[o + 2] * da * (1 - sa)) / outA);
      buf[o + 3] = Math.round(outA * 255);
    }

    function blendPixelClipped(buf, bw, bh, x, y, rgba, minX, minY, maxX, maxY) {
      const ix = Math.floor(x);
      const iy = Math.floor(y);
      if (ix < minX || iy < minY || ix >= maxX || iy >= maxY) return;
      blendPixel(buf, bw, bh, x, y, rgba);
    }

    function rasterizeSwNode(buf, bw, bh, rootOx, rootOy, rootImg) {
      const workStack = [[rootImg, rootOx, rootOy, 0, 0, bw, bh]];
      while (workStack.length > 0) {
        const item = workStack.pop();
        const img = item[0];
        const ox = item[1];
        const oy = item[2];
        const cMinX = item[3];
        const cMinY = item[4];
        const cMaxX = item[5];
        const cMaxY = item[6];
        if (cMinX >= cMaxX || cMinY >= cMaxY) continue;
        if (!isImageVal(img) || img.$name === 'img-empty') continue;
        const f = img.fields;
        const w = Math.max(0, numToFloat(f[0]));
        const h = Math.max(0, numToFloat(f[1]));
        const tag = img.$name;
        if (tag === 'img-overlay') {
          const clipToBot = Boolean(f[11]);
          const nMinX = clipToBot ? Math.max(cMinX, Math.floor(ox)) : cMinX;
          const nMinY = clipToBot ? Math.max(cMinY, Math.floor(oy)) : cMinY;
          const nMaxX = clipToBot ? Math.min(cMaxX, Math.ceil(ox + w)) : cMaxX;
          const nMaxY = clipToBot ? Math.min(cMaxY, Math.ceil(oy + h)) : cMaxY;
          workStack.push([f[5], ox + numToFloat(f[6]), oy + numToFloat(f[7]), nMinX, nMinY, nMaxX, nMaxY]);
          workStack.push([f[8], ox + numToFloat(f[9]), oy + numToFloat(f[10]), nMinX, nMinY, nMaxX, nMaxY]);
          continue;
        }
        if (tag === 'img-frame' || tag === 'img-pinhole') {
          const inner = tag === 'img-frame' ? f[4] : f[6];
          workStack.push([inner, ox, oy, cMinX, cMinY, cMaxX, cMaxY]);
          continue;
        }
        if (tag === 'img-crop') {
          const cx = numToFloat(f[4]);
          const cy = numToFloat(f[5]);
          const cw = Math.max(0, numToFloat(f[6]));
          const ch = Math.max(0, numToFloat(f[7]));
          const inner = f[8];
          const nMinX = Math.max(cMinX, Math.floor(ox));
          const nMinY = Math.max(cMinY, Math.floor(oy));
          const nMaxX = Math.min(cMaxX, Math.floor(ox + cw));
          const nMaxY = Math.min(cMaxY, Math.floor(oy + ch));
          workStack.push([inner, ox - cx, oy - cy, nMinX, nMinY, nMaxX, nMaxY]);
          continue;
        }
        if (tag === 'img-scale') {
          const sx = numToFloat(f[4]);
          const sy = numToFloat(f[5]);
          const inner = f[6];
          if (sx === 0 || sy === 0 || w <= 0 || h <= 0) continue;
          const innerDims = getImageDims(inner);
          const subW = Math.max(1, Math.ceil(innerDims.w));
          const subH = Math.max(1, Math.ceil(innerDims.h));
          const subBuf = new Uint8Array(subW * subH * 4);
          rasterizeSwNode(subBuf, subW, subH, 0, 0, inner);
          const iw = Math.ceil(w);
          const ih = Math.ceil(h);
          const absSx = Math.abs(sx);
          const absSy = Math.abs(sy);
          for (let y = 0; y < ih; y++) {
            const rawY = sy > 0 ? (y + 0.5) / absSy : subH - (y + 0.5) / absSy;
            const srcY = Math.min(subH - 1, Math.max(0, Math.floor(rawY)));
            for (let x = 0; x < iw; x++) {
              const rawX = sx > 0 ? (x + 0.5) / absSx : subW - (x + 0.5) / absSx;
              const srcX = Math.min(subW - 1, Math.max(0, Math.floor(rawX)));
              const so = (srcY * subW + srcX) * 4;
              if (subBuf[so + 3] > 0) {
                blendPixelClipped(
                  buf,
                  bw,
                  bh,
                  ox + x,
                  oy + y,
                  [subBuf[so], subBuf[so + 1], subBuf[so + 2], subBuf[so + 3]],
                  cMinX,
                  cMinY,
                  cMaxX,
                  cMaxY
                );
              }
            }
          }
          continue;
        }
        if (tag === 'img-rotate') {
          const deg = numToFloat(f[4]);
          const inner = f[5];
          if (w <= 0 || h <= 0) continue;
          const innerDims = getImageDims(inner);
          const subW = Math.max(1, Math.ceil(innerDims.w));
          const subH = Math.max(1, Math.ceil(innerDims.h));
          const subBuf = new Uint8Array(subW * subH * 4);
          rasterizeSwNode(subBuf, subW, subH, 0, 0, inner);
          const iw = Math.ceil(w);
          const ih = Math.ceil(h);
          const rad = (deg * Math.PI) / 180;
          const cosA = Math.cos(rad);
          const sinA = Math.sin(rad);
          for (let y = 0; y < ih; y++) {
            const ry = y + 0.5 - h / 2;
            for (let x = 0; x < iw; x++) {
              const rx = x + 0.5 - w / 2;
              const srcX = Math.floor(rx * cosA - ry * sinA + innerDims.w / 2);
              const srcY = Math.floor(rx * sinA + ry * cosA + innerDims.h / 2);
              if (srcX >= 0 && srcX < subW && srcY >= 0 && srcY < subH) {
                const so = (srcY * subW + srcX) * 4;
                if (subBuf[so + 3] > 0) {
                  blendPixelClipped(
                    buf,
                    bw,
                    bh,
                    ox + x,
                    oy + y,
                    [subBuf[so], subBuf[so + 1], subBuf[so + 2], subBuf[so + 3]],
                    cMinX,
                    cMinY,
                    cMaxX,
                    cMaxY
                  );
                }
              }
            }
          }
          continue;
        }
        if (tag === 'img-text') {
          const txt = String(f[5]);
          if (!txt || w <= 0 || h <= 0) continue;
          const rgba = extractColorRgba(f[7], 1);
          const iw = Math.max(1, Math.round(w));
          const ih = Math.max(1, Math.round(h));
          const y0 = Math.max(0, Math.floor(ih * 0.15));
          const y1 = Math.max(y0 + 1, Math.ceil(ih * 0.85));
          for (let ci = 0; ci < txt.length; ci++) {
            const cp = txt.charCodeAt(ci);
            if (cp === 32) continue;
            const x0 = Math.floor((ci * iw) / txt.length);
            const x1 = Math.max(x0 + 1, Math.floor(((ci + 1) * iw) / txt.length) - (iw >= txt.length * 3 ? 1 : 0));
            for (let y = y0; y < y1; y++) {
              for (let x = x0; x < x1; x++) {
                if (((x + y + cp) % 3) !== 0 || x === x0 || y === y0) {
                  blendPixelClipped(buf, bw, bh, ox + x, oy + y, rgba, cMinX, cMinY, cMaxX, cMaxY);
                }
              }
            }
          }
          continue;
        }
        if (tag === 'img-rect') {
          const mode = String(f[4]);
          const rgba = extractColorRgba(f[6], numToFloat(f[5]));
          const iw = Math.round(w);
          const ih = Math.round(h);
          for (let y = 0; y < ih; y++) {
            for (let x = 0; x < iw; x++) {
              if (mode !== 'outline' || x === 0 || y === 0 || x === iw - 1 || y === ih - 1) {
                blendPixelClipped(buf, bw, bh, ox + x, oy + y, rgba, cMinX, cMinY, cMaxX, cMaxY);
              }
            }
          }
          continue;
        }
        if (tag === 'img-ellipse') {
          const mode = String(f[4]);
          const rgba = extractColorRgba(f[6], numToFloat(f[5]));
          const rx = w / 2;
          const ry = h / 2;
          if (rx <= 0 || ry <= 0) continue;
          const iw = Math.ceil(w);
          const ih = Math.ceil(h);
          for (let y = 0; y < ih; y++) {
            for (let x = 0; x < iw; x++) {
              const dx = (x + 0.5 - rx) / rx;
              const dy = (y + 0.5 - ry) / ry;
              const d2 = dx * dx + dy * dy;
              if (mode === 'outline') {
                const irx = Math.max(0.5, rx - 1);
                const iry = Math.max(0.5, ry - 1);
                const idx = (x + 0.5 - rx) / irx;
                const idy = (y + 0.5 - ry) / iry;
                if (d2 <= 1 && (idx * idx + idy * idy) >= 1) {
                  blendPixelClipped(buf, bw, bh, ox + x, oy + y, rgba, cMinX, cMinY, cMaxX, cMaxY);
                }
              } else if (d2 <= 1) {
                blendPixelClipped(buf, bw, bh, ox + x, oy + y, rgba, cMinX, cMinY, cMaxX, cMaxY);
              }
            }
          }
          continue;
        }
        if (tag === 'img-line') {
          const x1 = numToFloat(f[4]);
          const y1 = numToFloat(f[5]);
          const x2 = numToFloat(f[6]);
          const y2 = numToFloat(f[7]);
          const rgba = extractColorRgba(f[8], 1);
          const steps = Math.max(1, Math.ceil(Math.max(Math.abs(x2 - x1), Math.abs(y2 - y1))));
          for (let s = 0; s <= steps; s++) {
            const t = s / steps;
            blendPixelClipped(buf, bw, bh, ox + x1 + (x2 - x1) * t, oy + y1 + (y2 - y1) * t, rgba, cMinX, cMinY, cMaxX, cMaxY);
          }
          continue;
        }
        if (tag === 'img-polygon') {
          const ptsRaw = pyretListToJsArray(f[4]);
          const pts = ptsRaw.map(function(pt) {
            return isTupleVal(pt) ? [numToFloat(pt.elems[0]), numToFloat(pt.elems[1])] : [0, 0];
          });
          if (pts.length === 0) continue;
          const mode = String(f[5]);
          const rgba = extractColorRgba(f[7], numToFloat(f[6]));
          if (mode === 'outline') {
            for (let i = 0; i < pts.length; i++) {
              const p1 = pts[i];
              const p2 = pts[(i + 1) % pts.length];
              const steps = Math.max(1, Math.ceil(Math.max(Math.abs(p2[0] - p1[0]), Math.abs(p2[1] - p1[1]))));
              for (let s = 0; s <= steps; s++) {
                const t = s / steps;
                blendPixelClipped(buf, bw, bh, ox + p1[0] + (p2[0] - p1[0]) * t, oy + p1[1] + (p2[1] - p1[1]) * t, rgba, cMinX, cMinY, cMaxX, cMaxY);
              }
            }
            continue;
          }
          const iw = Math.ceil(w);
          const ih = Math.ceil(h);
          for (let y = 0; y < ih; y++) {
            const py = y + 0.499999;
            for (let x = 0; x < iw; x++) {
              const px = x + 0.499999;
              let inside = false;
              for (let i = 0, j = pts.length - 1; i < pts.length; j = i++) {
                const xi = pts[i][0], yi = pts[i][1];
                const xj = pts[j][0], yj = pts[j][1];
                if (((yi > py) !== (yj > py)) && (px < ((xj - xi) * (py - yi)) / (yj - yi) + xi)) {
                  inside = !inside;
                }
              }
              if (inside) blendPixelClipped(buf, bw, bh, ox + x, oy + y, rgba, cMinX, cMinY, cMaxX, cMaxY);
            }
          }
          continue;
        }
        if (tag === 'img-bitmap') {
          const iw = Math.max(1, Math.round(w));
          const ih = Math.max(1, Math.round(h));
          const arrVal = f[4];
          if (!isRawArrayVal(arrVal)) continue;
          const src = arrVal.arr;
          for (let y = 0; y < ih; y++) {
            for (let x = 0; x < iw; x++) {
              const idx = y * iw + x;
              if (idx < src.length) {
                const pk = Math.floor(numToFloat(src[idx]));
                blendPixelClipped(buf, bw, bh, ox + x, oy + y, [
                  Math.floor(pk / 16777216) & 255,
                  Math.floor(pk / 65536) & 255,
                  Math.floor(pk / 256) & 255,
                  pk & 255,
                ], cMinX, cMinY, cMaxX, cMaxY);
              }
            }
          }
        }
      }
    }

    function rasterizeImageToRgba(imgVal) {
      const dims = getImageDims(imgVal);
      const cw = Math.max(1, Math.ceil(dims.w));
      const ch = Math.max(1, Math.ceil(dims.h));
      if (typeof document !== 'undefined' && typeof document.createElement === 'function') {
        const c = document.createElement('canvas');
        renderImageOnCanvas(imgVal, c);
        const d = c.getContext('2d').getImageData(0, 0, cw, ch).data;
        return { width: cw, height: ch, rgba: d };
      }
      const rgba = new Uint8Array(cw * ch * 4);
      rasterizeSwNode(rgba, cw, ch, 0, 0, imgVal);
      return { width: cw, height: ch, rgba: rgba };
    }

    function normalizePyretKey(ev) {
      const k = ev.key;
      if (k === 'ArrowLeft') return 'left';
      if (k === 'ArrowRight') return 'right';
      if (k === 'ArrowUp') return 'up';
      if (k === 'ArrowDown') return 'down';
      if (k === 'Backspace') return 'backspace';
      if (k === 'Tab') return 'tab';
      if (k === 'Enter') return 'enter';
      if (k === 'Shift') return 'shift';
      if (k === 'Control') return 'control';
      if (k === 'Escape') return 'escape';
      return String(k || '');
    }

    let nextReactorId = 1;
    const reactorSessions = new Map();
    const scriptedReactorQueue = Array.isArray(opts.reactorEvents) ? opts.reactorEvents.slice() : null;

    function cleanupReactorSession(session, removeDom) {
      if (!session || session.closed) return;
      session.closed = true;
      if (session.detachListeners) {
        session.detachListeners();
        session.detachListeners = null;
      }
      if (session.jqDialog) {
        const jqd = session.jqDialog;
        if (removeDom) {
          session.jqDialog = null;
          try { jqd.dialog('close'); } catch (_e) {}
          try { jqd.dialog('destroy'); } catch (_e) {}
          if (session.widget && session.widget.parentNode) {
            session.widget.parentNode.removeChild(session.widget);
          }
        }
        return;
      }
      if (removeDom && session.widget && session.widget.parentNode) {
        session.widget.parentNode.removeChild(session.widget);
      }
    }

    const prims = {
      'num-add': function(a, b) {
        if (typeof a === 'number' && typeof b === 'number') {
          const r = a + b;
          if (r >= FIX_MIN && r <= FIX_MAX) return r === 0 ? 0 : r;
        } else if (RoughnumCtor !== null) {
          const aR = a instanceof RoughnumCtor;
          const bR = b instanceof RoughnumCtor;
          if ((aR || bR) && (aR || typeof a === 'number') && (bR || typeof b === 'number')) {
            const r = (aR ? a.n : a) + (bR ? b.n : b);
            if (Number.isFinite(r)) return new RoughnumCtor(r);
          }
        }
        return normalizeNum(jsnums.add(a, b, errbacks));
      },
      'num-sub': function(a, b) {
        if (typeof a === 'number' && typeof b === 'number') {
          const r = a - b;
          if (r >= FIX_MIN && r <= FIX_MAX) return r === 0 ? 0 : r;
        } else if (RoughnumCtor !== null) {
          const aR = a instanceof RoughnumCtor;
          const bR = b instanceof RoughnumCtor;
          if ((aR || bR) && (aR || typeof a === 'number') && (bR || typeof b === 'number')) {
            const r = (aR ? a.n : a) - (bR ? b.n : b);
            if (Number.isFinite(r)) return new RoughnumCtor(r);
          }
        }
        return normalizeNum(jsnums.subtract(a, b, errbacks));
      },
      'num-mul': function(a, b) {
        if (typeof a === 'number' && typeof b === 'number') {
          const r = a * b;
          if (Number.isSafeInteger(r) && r >= FIX_MIN && r <= FIX_MAX) return r === 0 ? 0 : r;
        } else if (RoughnumCtor !== null) {
          const aR = a instanceof RoughnumCtor;
          const bR = b instanceof RoughnumCtor;
          if (aR && bR) {
            const r = a.n * b.n;
            if (Number.isFinite(r)) return new RoughnumCtor(r);
          } else if (aR && typeof b === 'number') {
            if (b === 0) return 0;
            const r = a.n * b;
            if (Number.isFinite(r)) return new RoughnumCtor(r);
          } else if (bR && typeof a === 'number') {
            if (a === 0) return 0;
            const r = a * b.n;
            if (Number.isFinite(r)) return new RoughnumCtor(r);
          }
        }
        return normalizeNum(jsnums.multiply(a, b, errbacks));
      },
      'num-div': function(a, b) {
        if (RoughnumCtor !== null) {
          const aR = a instanceof RoughnumCtor;
          const bR = b instanceof RoughnumCtor;
          if (aR && bR && b.n !== 0) {
            const r = a.n / b.n;
            if (Number.isFinite(r)) return new RoughnumCtor(r);
          } else if (aR && typeof b === 'number' && b !== 0) {
            const r = a.n / b;
            if (Number.isFinite(r)) return new RoughnumCtor(r);
          } else if (bR && typeof a === 'number' && b.n !== 0) {
            if (a === 0) return 0;
            const r = a / b.n;
            if (Number.isFinite(r)) return new RoughnumCtor(r);
          }
        }
        return normalizeNum(jsnums.divide(a, b, errbacks));
      },
      'num-lt': function(a, b) {
        if (typeof a === 'number' && typeof b === 'number') return a < b;
        if (RoughnumCtor !== null) {
          const aR = a instanceof RoughnumCtor;
          const bR = b instanceof RoughnumCtor;
          if ((aR || bR) && (aR || typeof a === 'number') && (bR || typeof b === 'number')) {
            return (aR ? a.n : a) < (bR ? b.n : b);
          }
        }
        return Boolean(jsnums.lessThan(a, b, errbacks));
      },
      'num-le': function(a, b) {
        if (typeof a === 'number' && typeof b === 'number') return a <= b;
        if (RoughnumCtor !== null) {
          const aR = a instanceof RoughnumCtor;
          const bR = b instanceof RoughnumCtor;
          if ((aR || bR) && (aR || typeof a === 'number') && (bR || typeof b === 'number')) {
            return (aR ? a.n : a) <= (bR ? b.n : b);
          }
        }
        return Boolean(jsnums.lessThanOrEqual(a, b, errbacks));
      },
      'num-gt': function(a, b) {
        if (typeof a === 'number' && typeof b === 'number') return a > b;
        if (RoughnumCtor !== null) {
          const aR = a instanceof RoughnumCtor;
          const bR = b instanceof RoughnumCtor;
          if ((aR || bR) && (aR || typeof a === 'number') && (bR || typeof b === 'number')) {
            return (aR ? a.n : a) > (bR ? b.n : b);
          }
        }
        return Boolean(jsnums.greaterThan(a, b, errbacks));
      },
      'num-ge': function(a, b) {
        if (typeof a === 'number' && typeof b === 'number') return a >= b;
        if (RoughnumCtor !== null) {
          const aR = a instanceof RoughnumCtor;
          const bR = b instanceof RoughnumCtor;
          if ((aR || bR) && (aR || typeof a === 'number') && (bR || typeof b === 'number')) {
            return (aR ? a.n : a) >= (bR ? b.n : b);
          }
        }
        return Boolean(jsnums.greaterThanOrEqual(a, b, errbacks));
      },
      'num-equal': function(a, b) {
        if (typeof a === 'number' && typeof b === 'number') return a === b;
        if (jsnums.isRoughnum(a) || jsnums.isRoughnum(b)) {
          throw new StaticPyretError('equality-failure', 'Roughnums cannot be compared for equality');
        }
        return Boolean(jsnums.equals(a, b, errbacks));
      },
      'num-max': function(a, b) {
        if (typeof a === 'number' && typeof b === 'number') return a >= b ? a : b;
        if (RoughnumCtor !== null) {
          const aR = a instanceof RoughnumCtor;
          const bR = b instanceof RoughnumCtor;
          if ((aR || bR) && (aR || typeof a === 'number') && (bR || typeof b === 'number')) {
            return (aR ? a.n : a) >= (bR ? b.n : b) ? a : b;
          }
        }
        return jsnums.greaterThanOrEqual(a, b, errbacks) ? a : b;
      },
      'num-min': function(a, b) {
        if (typeof a === 'number' && typeof b === 'number') return a <= b ? a : b;
        if (RoughnumCtor !== null) {
          const aR = a instanceof RoughnumCtor;
          const bR = b instanceof RoughnumCtor;
          if ((aR || bR) && (aR || typeof a === 'number') && (bR || typeof b === 'number')) {
            return (aR ? a.n : a) <= (bR ? b.n : b) ? a : b;
          }
        }
        return jsnums.lessThanOrEqual(a, b, errbacks) ? a : b;
      },
      'num-abs': function(n) {
        if (typeof n === 'number') {
          const r = Math.abs(n);
          if (r <= FIX_MAX) return r === 0 ? 0 : r;
        } else if (RoughnumCtor !== null && n instanceof RoughnumCtor) {
          return new RoughnumCtor(Math.abs(n.n));
        }
        return normalizeNum(jsnums.abs(n, errbacks));
      },
      'num-sqr': function(n) {
        if (typeof n === 'number') {
          const r = n * n;
          if (Number.isSafeInteger(r) && r <= FIX_MAX) return r === 0 ? 0 : r;
        } else if (RoughnumCtor !== null && n instanceof RoughnumCtor) {
          const r = n.n * n.n;
          if (Number.isFinite(r)) return new RoughnumCtor(r);
        }
        return normalizeNum(jsnums.sqr(n, errbacks));
      },
      'num-sqrt': function(n) {
        if (RoughnumCtor !== null && n instanceof RoughnumCtor && n.n >= 0) {
          return new RoughnumCtor(Math.sqrt(n.n));
        }
        return normalizeNum(jsnums.sqrt(n, errbacks));
      },
      'num-sin': function(n) { return normalizeNum(jsnums.sin(n, errbacks)); },
      'num-cos': function(n) { return normalizeNum(jsnums.cos(n, errbacks)); },
      'num-tan': function(n) { return normalizeNum(jsnums.tan(n, errbacks)); },
      'num-asin': function(n) { return normalizeNum(jsnums.asin(n, errbacks)); },
      'num-acos': function(n) { return normalizeNum(jsnums.acos(n, errbacks)); },
      'num-atan': function(n) { return normalizeNum(jsnums.atan(n, errbacks)); },
      'num-atan2': function(y, x) { return normalizeNum(jsnums.atan2(y, x, errbacks)); },
      'num-exp': function(n) { return normalizeNum(jsnums.exp(n, errbacks)); },
      'num-log': function(n) { return normalizeNum(jsnums.log(n, errbacks)); },
      'num-expt': function(n, p) {
        if (p === 2) {
          if (typeof n === 'number') {
            const r = n * n;
            if (Number.isSafeInteger(r) && r <= FIX_MAX) return r === 0 ? 0 : r;
          } else if (RoughnumCtor !== null && n instanceof RoughnumCtor) {
            const r = n.n * n.n;
            if (Number.isFinite(r)) return new RoughnumCtor(r);
          }
        }
        return normalizeNum(jsnums.expt(n, p, errbacks));
      },
      'num-modulo': function(n, m) {
        requireInt(n, 'num-modulo');
        requireInt(m, 'num-modulo');
        return normalizeNum(jsnums.modulo(n, m, errbacks));
      },
      'num-remainder': function(n, m) {
        return normalizeNum(jsnums.remainder(n, m, errbacks));
      },
      'num-floor': function(n) { return normalizeNum(jsnums.floor(n, errbacks)); },
      'num-ceiling': function(n) { return normalizeNum(jsnums.ceiling(n, errbacks)); },
      'num-truncate': numTruncate,
      'num-round': function(n) { return normalizeNum(jsnums.round(n, errbacks)); },
      'num-round-even': function(n) { return normalizeNum(jsnums.roundEven(n, errbacks)); },
      'num-floor-digits': function(n, d) {
        return roundDigitsHelper(n, d, function(x) { return jsnums.floor(x, errbacks); }, 'num-floor-digits');
      },
      'num-ceiling-digits': function(n, d) {
        return roundDigitsHelper(n, d, function(x) { return jsnums.ceiling(x, errbacks); }, 'num-ceiling-digits');
      },
      'num-truncate-digits': function(n, d) {
        return roundDigitsHelper(n, d, numTruncate, 'num-truncate-digits');
      },
      'num-round-digits': function(n, d) {
        return roundDigitsHelper(n, d, function(x) { return jsnums.round(x, errbacks); }, 'num-round-digits');
      },
      'num-round-even-digits': function(n, d) {
        return roundDigitsHelper(n, d, function(x) { return jsnums.roundEven(x, errbacks); }, 'num-round-even-digits');
      },
      'num-floor-place': function(n, p) {
        return roundPlaceHelper(n, p, function(x) { return jsnums.floor(x, errbacks); }, 'num-floor-place');
      },
      'num-ceiling-place': function(n, p) {
        return roundPlaceHelper(n, p, function(x) { return jsnums.ceiling(x, errbacks); }, 'num-ceiling-place');
      },
      'num-truncate-place': function(n, p) {
        return roundPlaceHelper(n, p, numTruncate, 'num-truncate-place');
      },
      'num-round-place': function(n, p) {
        return roundPlaceHelper(n, p, function(x) { return jsnums.round(x, errbacks); }, 'num-round-place');
      },
      'num-round-even-place': function(n, p) {
        return roundPlaceHelper(n, p, function(x) { return jsnums.roundEven(x, errbacks); }, 'num-round-even-place');
      },
      'num-exact': function(n) { return normalizeNum(jsnums.toRational(n, errbacks)); },
      'num-to-roughnum': function(n) { return jsnums.toRoughnum(n, errbacks); },
      'num-to-fixnum': function(n) {
        const f = jsnums.toFixnum(n, errbacks);
        if (!Number.isFinite(f)) {
          throw new StaticPyretError('domain-error', 'num-to-fixnum: overflow');
        }
        if (Number.isInteger(f) && f >= -9000000000000000 && f <= 9000000000000000) {
          return f === 0 ? 0 : f;
        }
        return jsnums.makeRoughnum(f, errbacks);
      },
      'num-is-integer': function(n) { return Boolean(jsnums.isInteger(n)); },
      'num-is-rational': function(n) { return Boolean(jsnums.isRational(n)); },
      'num-is-roughnum': function(n) { return Boolean(jsnums.isRoughnum(n)); },
      'num-is-fixnum': function(n) {
        return typeof n === 'number' && Number.isInteger(n) && n >= -9000000000000000 && n <= 9000000000000000;
      },
      'num-is-positive': function(n) { return Boolean(jsnums.isPositive(n)); },
      'num-is-negative': function(n) { return Boolean(jsnums.isNegative(n)); },
      'num-is-non-positive': function(n) { return Boolean(jsnums.isNonPositive(n)); },
      'num-is-non-negative': function(n) { return Boolean(jsnums.isNonNegative(n)); },
      'check-non-neg-tol': checkNonNegTol,
      'num-within3': numWithinSmooth,
      'num-within-abs3': numWithinAbs,
      'num-within-rel3': numWithinRel,
      'num-to-string': function(n) { return String(n); },
      'num-to-string-digits': function(n, digits) {
        requireInt(digits, 'num-to-string-digits');
        if (jsnums.greaterThan(jsnums.abs(digits, errbacks), 10000, errbacks)) {
          throw new StaticPyretError('domain-error', 'num-to-string-digits: digits out of range');
        }
        return String(jsnums.toStringDigits(n, digits, errbacks));
      },
      'str-append': function(a, b) { return a + b; },
      'str-equal': function(a, b) { return a === b; },
      'str-lt': function(a, b) { return a < b; },
      'str-le': function(a, b) { return a <= b; },
      'str-gt': function(a, b) { return a > b; },
      'str-ge': function(a, b) { return a >= b; },
      'str-length': function(s) { return s.length; },
      'str-repeat': function(s, n) {
        requireInt(n, 'string-repeat');
        if (jsnums.lessThan(n, 0, errbacks)) {
          throw new StaticPyretError('domain-error', 'string-repeat: count cannot be negative (NumNonNegative)');
        }
        const cnt = jsnums.toFixnum(n, errbacks);
        if (!Number.isFinite(cnt) || cnt > 10000000) {
          throw new StaticPyretError('domain-error', 'string-repeat: count too large');
        }
        return s.repeat(cnt);
      },
      'str-substring': function(s, min, max) {
        requireInt(min, 'string-substring');
        requireInt(max, 'string-substring');
        if (
          jsnums.lessThan(min, 0, errbacks) ||
          jsnums.greaterThan(min, max, errbacks) ||
          jsnums.greaterThan(max, s.length, errbacks)
        ) {
          throw new StaticPyretError('index-out-of-bounds', 'string-substring: index out of bounds');
        }
        return s.substring(jsnums.toFixnum(min, errbacks), jsnums.toFixnum(max, errbacks));
      },
      'str-char-at': function(s, n) {
        requireInt(n, 'string-char-at');
        if (jsnums.lessThan(n, 0, errbacks) || jsnums.greaterThanOrEqual(n, s.length, errbacks)) {
          throw new StaticPyretError('index-out-of-bounds', 'string-char-at: index out of bounds');
        }
        return s.charAt(jsnums.toFixnum(n, errbacks));
      },
      'str-replace': function(s, find, rep) {
        return s.split(find).join(rep);
      },
      'str-contains': function(s, needle) { return s.indexOf(needle) !== -1; },
      'str-starts-with': function(s, prefix) { return s.startsWith(prefix); },
      'str-ends-with': function(s, suffix) { return s.endsWith(suffix); },
      'str-index-of': function(s, needle) { return s.indexOf(needle); },
      'str-find': function(s, needle) {
        const idx = s.indexOf(needle);
        if (idx < 0) {
          throw new StaticPyretError('domain-error', 'string-find: "' + needle + '" not found in "' + s + '"');
        }
        return idx;
      },
      'str-to-upper': function(s) { return s.toUpperCase(); },
      'str-to-lower': function(s) { return s.toLowerCase(); },
      'str-is-number': function(s) {
        return jsnums.fromString(s, errbacks) !== false;
      },
      'str-parse-num': function(s) {
        const res = jsnums.fromString(s, errbacks);
        if (res === false) {
          throw new StaticPyretError('domain-error', 'str-parse-num: invalid number string');
        }
        return normalizeNum(res);
      },
      'str-to-code-point': function(s) {
        if (s.length !== 1) {
          throw new StaticPyretError('domain-error', 'string-to-code-point: expected string of length exactly one');
        }
        return s.charCodeAt(0);
      },
      'str-from-code-point': function(c) {
        if (!jsnums.isInteger(c) || jsnums.isRoughnum(c) || jsnums.lessThan(c, 0, errbacks)) {
          throw new StaticPyretError('domain-error', 'string-from-code-point: expected a Natural Number (NumInteger, NumNonNegative)');
        }
        if (jsnums.greaterThan(c, 65535, errbacks)) {
          throw new StaticPyretError('domain-error', 'string-from-code-point: Invalid code point: ' + String(c));
        }
        const cp = jsnums.toFixnum(c, errbacks);
        return String.fromCharCode(cp);
      },
      'bool-not': function(b) { return !b; },
      'equal-always': equalAlways,
      'not-equal-always': function(a, b) {
        if (typeof a === 'number' && typeof b === 'number') return a !== b;
        if (typeof a === 'string' && typeof b === 'string') return a !== b;
        if (typeof a === 'boolean' && typeof b === 'boolean') return a !== b;
        if (a === NOTHING && b === NOTHING) return false;
        const r = equalAlways(a, b);
        if (r === SUSPEND) {
          rt.unwind.push({
            fn: function(_fr, ans) { return !ans; },
            pc: 0,
            l: [],
          });
          return SUSPEND;
        }
        return !r;
      },
      'equal-now': equalNow,
      'identical': identical,
      'roughly-equal': function(a, b) {
        return withinGeneric(ROUGH_TOL, a, b, numWithinSmooth, 'always');
      },
      'roughly-equal-now': function(a, b) {
        return withinGeneric(ROUGH_TOL, a, b, numWithinSmooth, 'now');
      },
      'within3': function(tol, a, b) {
        return withinGeneric(tol, a, b, numWithinSmooth, 'always');
      },
      'within-abs3': function(tol, a, b) {
        return withinGeneric(tol, a, b, numWithinAbs, 'always');
      },
      'within-rel3': function(tol, a, b) {
        return withinGeneric(tol, a, b, numWithinRel, 'always');
      },
      'within-now3': function(tol, a, b) {
        return withinGeneric(tol, a, b, numWithinSmooth, 'now');
      },
      'within-abs-now3': function(tol, a, b) {
        return withinGeneric(tol, a, b, numWithinAbs, 'now');
      },
      'within-rel-now3': function(tol, a, b) {
        return withinGeneric(tol, a, b, numWithinRel, 'now');
      },
      'to-string': toStringPausable,
      'to-repr': toReprPausable,
      'is-boolean': function(v) { return typeof v === 'boolean'; },
      'is-number': function(v) { return isNum(v); },
      'is-string': function(v) { return typeof v === 'string'; },
      'is-nothing': function(v) { return v === NOTHING; },
      'is-function': function(v) { return typeof v === 'function'; },
      'is-tuple': isTupleVal,
      'is-object': function(v) { return isRecordVal(v) || isAdtVal(v); },
      'is-table': isTableVal,
      'is-row': isRowVal,
      'is-raw-array': isRawArrayVal,
      'is-ref': isRefVal,
      'has-field': function(v, field) {
        if (!isRecordVal(v)) {
          throw new StaticPyretError('domain-error', 'has-field: expected an object');
        }
        return Object.prototype.hasOwnProperty.call(v.dict, field);
      },
      'print-val': function(v) {
        if (isTupleVal(v) && v.elems.length === 2 && v.elems[0] === '__pyret_display__') {
          const dispVal = v.elems[1];
          if (typeof opts.onDisplay === 'function') {
            const dr = opts.onDisplay(dispVal);
            if (dr && typeof dr.then === 'function') {
              return rt.pauseStack(function(restarter) {
                dr.then(
                  function() { restarter.resume(NOTHING); },
                  function(err) { restarter.error(err); }
                );
              });
            }
            return NOTHING;
          }
          return rtStep(toStringPausable(dispVal), function(s) {
            stdoutFn(s);
            return NOTHING;
          });
        }
        if (isTupleVal(v) && v.elems.length === 3 && v.elems[0] === '__pyret_spy__' && isTupleVal(v.elems[2])) {
          const spyMsg = String(v.elems[1] || '');
          const rawItems = v.elems[2].elems;
          const items = new Array(rawItems.length);
          for (let i = 0; i < rawItems.length; i++) {
            const it = rawItems[i];
            items[i] = isTupleVal(it) && it.elems.length === 3
              ? { name: String(it.elems[0]), loc: String(it.elems[1]), val: it.elems[2] }
              : { name: '', loc: '', val: NOTHING };
          }
          if (typeof opts.onSpy === 'function') {
            const sr = opts.onSpy(spyMsg, items);
            if (sr && typeof sr.then === 'function') {
              return rt.pauseStack(function(restarter) {
                sr.then(
                  function() { restarter.resume(NOTHING); },
                  function(err) { restarter.error(err); }
                );
              });
            }
            return NOTHING;
          }
          if (spyMsg) {
            stdoutFn(spyMsg + ':\n');
          }
          let idx = 0;
          function stepSpyCli() {
            if (idx >= items.length) return NOTHING;
            const cur = items[idx++];
            return rtStep(toReprPausable(cur.val), function(reprStr) {
              stdoutFn('Spying ' + cur.name + ': ' + reprStr + '\n');
              return stepSpyCli();
            });
          }
          return stepSpyCli();
        }
        return rtStep(toStringPausable(v), function(s) {
          stdoutFn(s);
          return NOTHING;
        });
      },
      'time-now': function() {
        return Date.now();
      },
      'io-input': function() {
        if (stdinQueue !== null) {
          return stdinQueue.length > 0 ? String(stdinQueue.shift()) : '';
        }
        if (typeof opts.stdin === 'function') {
          const r = opts.stdin();
          if (r && typeof r.then === 'function') {
            return rt.pauseStack(function(restarter) {
              r.then(
                function(v) { restarter.resume(String(v == null ? '' : v)); },
                function(err) { restarter.error(new StaticPyretError('host-io', String(err))); }
              );
            });
          }
          return String(r == null ? '' : r);
        }
        if (typeof window !== 'undefined' && typeof window.prompt === 'function') {
          const ans = window.prompt('');
          return ans === null ? '' : String(ans);
        }
        return '';
      },
      'io-prompt': function(msg) {
        const m = String(msg);
        if (typeof opts.promptHandler === 'function') {
          const r = opts.promptHandler(m);
          if (r && typeof r.then === 'function') {
            return rt.pauseStack(function(restarter) {
              r.then(
                function(v) { restarter.resume(String(v == null ? '' : v)); },
                function(err) { restarter.error(new StaticPyretError('host-io', String(err))); }
              );
            });
          }
          return String(r == null ? '' : r);
        }
        if (stdinQueue !== null) {
          stdoutFn(m);
          return stdinQueue.length > 0 ? String(stdinQueue.shift()) : '';
        }
        if (typeof opts.stdin === 'function') {
          stdoutFn(m);
          const r = opts.stdin(m);
          if (r && typeof r.then === 'function') {
            return rt.pauseStack(function(restarter) {
              r.then(
                function(v) { restarter.resume(String(v == null ? '' : v)); },
                function(err) { restarter.error(new StaticPyretError('host-io', String(err))); }
              );
            });
          }
          return String(r == null ? '' : r);
        }
        if (typeof window !== 'undefined' && typeof window.prompt === 'function') {
          const ans = window.prompt(m);
          return ans === null ? '' : String(ans);
        }
        stdoutFn(m);
        return '';
      },
      'fs-read-file': function(p) {
        const ps = String(p);
        if (ps.startsWith('__pyret_fetch_url__:')) {
          const rawUrl = ps.slice('__pyret_fetch_url__:'.length);
          const urlMode = opts.urlFileMode || 'local-if-present';
          if (opts.urlFiles && Object.prototype.hasOwnProperty.call(opts.urlFiles, rawUrl) && urlMode !== 'all-remote') {
            return String(opts.urlFiles[rawUrl]);
          }
          if (urlMode !== 'all-remote' && !hasVirtualFs && nodeFs && nodePath) {
            let pathname = rawUrl;
            try {
              pathname = new URL(rawUrl).pathname;
            } catch (_e) {}
            const relRoot = pathname.replace(/^\/+/, '');
            const bDir = typeof opts.baseDir === 'string' && opts.baseDir ? opts.baseDir : process.cwd();
            const cands = [];
            if (relRoot) cands.push(nodePath.resolve(bDir, relRoot));
            const baseName = posixBasename(pathname, '');
            if (baseName) cands.push(nodePath.resolve(bDir, baseName));
            const dsIdx = pathname.indexOf('/datasets/');
            if (dsIdx >= 0) {
              const dsRel = pathname.slice(dsIdx + 1);
              cands.push(nodePath.resolve(bDir, dsRel));
              cands.push(nodePath.resolve(bDir, '..', dsRel));
              cands.push(nodePath.resolve(bDir, '../..', dsRel));
            }
            for (let ci = 0; ci < cands.length; ci++) {
              try {
                if (nodeFs.existsSync(cands[ci]) && nodeFs.statSync(cands[ci]).isFile()) {
                  return nodeFs.readFileSync(cands[ci], 'utf8');
                }
              } catch (_e) {}
            }
            if (urlMode === 'all-local') {
              throw new StaticPyretError('user-raise', 'Failed to fetch local file for url: ' + rawUrl);
            }
          }
          if (opts.urlFiles && Object.prototype.hasOwnProperty.call(opts.urlFiles, rawUrl)) {
            return String(opts.urlFiles[rawUrl]);
          }
          if (typeof fetch === 'function') {
            return rt.pauseStack(function(restarter) {
              fetch(rawUrl).then(function(resp) {
                if (!resp.ok) {
                  throw new Error('HTTP ' + String(resp.status) + ' fetching ' + rawUrl);
                }
                return resp.text();
              }).then(
                function(txt) { restarter.resume(txt); },
                function(err) {
                  restarter.error(new StaticPyretError('user-raise', 'Failed to fetch ' + rawUrl + ': ' + String(err && err.message ? err.message : err)));
                }
              );
            });
          }
          throw new StaticPyretError('host-io', 'Fetch unavailable for url: ' + rawUrl);
        }
        if (hasVirtualFs || !nodeFs) {
          const k = vfsKey(p);
          if (!Object.prototype.hasOwnProperty.call(vfsFiles, k)) {
            throw new StaticPyretError('host-io', 'File not found: ' + String(p));
          }
          return vfsFiles[k];
        }
        try {
          return nodeFs.readFileSync(resolveNodeFsPath(p), 'utf8');
        } catch (e) {
          throw new StaticPyretError('host-io', e && e.message ? e.message : 'Failed to read file');
        }
      },
      'fs-write-file': function(p, content) {
        if (hasVirtualFs || !nodeFs) {
          const k = vfsKey(p);
          vfsFiles[k] = String(content);
          let d = posixDirname(k);
          while (d && !vfsDirs.has(d)) {
            vfsDirs.add(d);
            if (d === '/') break;
            d = posixDirname(d);
          }
          return NOTHING;
        }
        try {
          nodeFs.writeFileSync(resolveNodeFsPath(p), String(content), 'utf8');
          return NOTHING;
        } catch (e) {
          throw new StaticPyretError('host-io', e && e.message ? e.message : 'Failed to write file');
        }
      },
      'fs-append-file': function(p, content) {
        if (hasVirtualFs || !nodeFs) {
          const k = vfsKey(p);
          const prev = Object.prototype.hasOwnProperty.call(vfsFiles, k) ? vfsFiles[k] : '';
          vfsFiles[k] = prev + String(content);
          let d = posixDirname(k);
          while (d && !vfsDirs.has(d)) {
            vfsDirs.add(d);
            if (d === '/') break;
            d = posixDirname(d);
          }
          return NOTHING;
        }
        try {
          nodeFs.appendFileSync(resolveNodeFsPath(p), String(content), 'utf8');
          return NOTHING;
        } catch (e) {
          throw new StaticPyretError('host-io', e && e.message ? e.message : 'Failed to append file');
        }
      },
      'fs-exists': function(p) {
        if (hasVirtualFs || !nodeFs) {
          const k = vfsKey(p);
          return Object.prototype.hasOwnProperty.call(vfsFiles, k) || vfsDirs.has(k);
        }
        try {
          return Boolean(nodeFs.existsSync(resolveNodeFsPath(p)));
        } catch (_e) {
          return false;
        }
      },
      'fs-is-file': function(p) {
        if (hasVirtualFs || !nodeFs) {
          const k = vfsKey(p);
          return Object.prototype.hasOwnProperty.call(vfsFiles, k);
        }
        try {
          const rp = resolveNodeFsPath(p);
          return Boolean(nodeFs.existsSync(rp) && nodeFs.statSync(rp).isFile());
        } catch (_e) {
          return false;
        }
      },
      'fs-is-dir': function(p) {
        if (hasVirtualFs || !nodeFs) {
          const k = vfsKey(p);
          return vfsDirs.has(k);
        }
        try {
          const rp = resolveNodeFsPath(p);
          return Boolean(nodeFs.existsSync(rp) && nodeFs.statSync(rp).isDirectory());
        } catch (_e) {
          return false;
        }
      },
      'fs-create-dir': function(p) {
        if (hasVirtualFs || !nodeFs) {
          let d = vfsKey(p);
          while (d) {
            vfsDirs.add(d);
            if (d === '/') break;
            d = posixDirname(d);
          }
          return NOTHING;
        }
        try {
          nodeFs.mkdirSync(resolveNodeFsPath(p), { recursive: true });
          return NOTHING;
        } catch (e) {
          throw new StaticPyretError('host-io', e && e.message ? e.message : 'Failed to create directory');
        }
      },
      'fs-list-files': function(p) {
        if (hasVirtualFs || !nodeFs) {
          const dir = vfsKey(p);
          if (!vfsDirs.has(dir)) {
            throw new StaticPyretError('host-io', 'Directory not found: ' + String(p));
          }
          const children = new Set();
          const prefix = dir === '/' ? '/' : (dir + '/');
          for (const fk of Object.keys(vfsFiles)) {
            if (fk.startsWith(prefix)) {
              const rest = fk.slice(prefix.length);
              const slash = rest.indexOf('/');
              children.add(slash < 0 ? rest : rest.slice(0, slash));
            }
          }
          vfsDirs.forEach(function(dk) {
            if (dk !== dir && dk.startsWith(prefix)) {
              const rest = dk.slice(prefix.length);
              const slash = rest.indexOf('/');
              if (rest) children.add(slash < 0 ? rest : rest.slice(0, slash));
            }
          });
          return mkRawArray(Array.from(children).sort());
        }
        try {
          const entries = nodeFs.readdirSync(resolveNodeFsPath(p));
          return mkRawArray(entries.slice());
        } catch (e) {
          throw new StaticPyretError('host-io', e && e.message ? e.message : 'Failed to list directory');
        }
      },
      'fs-stat-times': function(p) {
        if (hasVirtualFs || !nodeFs) {
          const k = vfsKey(p);
          if (Object.prototype.hasOwnProperty.call(vfsFiles, k)) {
            const now = Date.now();
            return mkTuple([now, now, now, vfsFiles[k].length]);
          }
          if (vfsDirs.has(k)) {
            const now = Date.now();
            return mkTuple([now, now, now, 0]);
          }
          throw new StaticPyretError('host-io', 'Path not found: ' + String(p));
        }
        try {
          const st = nodeFs.statSync(resolveNodeFsPath(p));
          return mkTuple([
            Math.floor(st.ctimeMs),
            Math.floor(st.mtimeMs),
            Math.floor(st.atimeMs),
            Math.floor(st.size),
          ]);
        } catch (e) {
          throw new StaticPyretError('host-io', e && e.message ? e.message : 'Failed to stat path');
        }
      },
      'fs-real-path': function(p) {
        if (hasVirtualFs || !nodeFs) {
          const k = vfsKey(p);
          if (!Object.prototype.hasOwnProperty.call(vfsFiles, k) && !vfsDirs.has(k)) {
            throw new StaticPyretError('host-io', 'Path not found: ' + String(p));
          }
          return k;
        }
        try {
          return nodeFs.realpathSync(resolveNodeFsPath(p));
        } catch (e) {
          throw new StaticPyretError('host-io', e && e.message ? e.message : 'Failed to resolve realpath');
        }
      },
      'path-join': function(a, b) {
        return (!hasVirtualFs && nodePath) ? nodePath.join(String(a), String(b)) : posixJoin(a, b);
      },
      'path-resolve': function(p) {
        if (!hasVirtualFs && nodePath) {
          return typeof opts.baseDir === 'string' && opts.baseDir
            ? nodePath.resolve(opts.baseDir, String(p))
            : nodePath.resolve(String(p));
        }
        return posixResolve(p);
      },
      'path-normalize': function(p) {
        return (!hasVirtualFs && nodePath) ? nodePath.normalize(String(p)) : posixNormalize(p);
      },
      'path-dirname': function(p) {
        return (!hasVirtualFs && nodePath) ? nodePath.dirname(String(p)) : posixDirname(p);
      },
      'path-basename': function(p, ext) {
        if (!hasVirtualFs && nodePath) {
          return ext ? nodePath.basename(String(p), String(ext)) : nodePath.basename(String(p));
        }
        return posixBasename(p, String(ext));
      },
      'path-extname': function(p) {
        return (!hasVirtualFs && nodePath) ? nodePath.extname(String(p)) : posixExtname(p);
      },
      'path-relative': function(from, to) {
        return (!hasVirtualFs && nodePath) ? nodePath.relative(String(from), String(to)) : posixRelative(from, to);
      },
      'path-is-absolute': function(p) {
        return (!hasVirtualFs && nodePath) ? nodePath.isAbsolute(String(p)) : String(p).startsWith('/');
      },
      'path-sep': function() {
        return (!hasVirtualFs && nodePath) ? nodePath.sep : '/';
      },
      'sys-exit': function(code, quiet) {
        const exitNum = isNum(code) ? jsnums.toFixnum(code, errbacks) : (Number(code) || 0);
        const msg = quiet ? '' : ('Exited with code ' + String(exitNum));
        const tagPayload = (quiet ? '__pyret_exit_quiet__:' : '__pyret_exit__:') + String(exitNum);
        const err = new StaticPyretError('user-raise', msg, tagPayload);
        err.isExit = true;
        err.exitCode = exitNum;
        err.quietExit = Boolean(quiet);
        throw err;
      },
      'sys-get-cli-args': function() {
        if (Array.isArray(opts.cliArgs)) {
          return mkRawArray(opts.cliArgs.map(String));
        }
        if (isNodeEnv && Array.isArray(process.argv)) {
          return mkRawArray(process.argv.slice(2).map(String));
        }
        return mkRawArray([]);
      },
      'host-image-url': function(url) {
        const u = String(url);
        if (opts.imageUrls && Object.prototype.hasOwnProperty.call(opts.imageUrls, u)) {
          const mock = opts.imageUrls[u];
          const finishMock = function(spec) {
            if (typeof spec === 'string' && spec.startsWith('data:image/png;base64,') && nodeZlib) {
              const b64 = spec.slice('data:image/png;base64,'.length);
              const dec = decodePngBufferToPacked(Buffer.from(b64, 'base64'));
              return mkTuple([dec.width, dec.height, mkRawArray(dec.packed)]);
            }
            const mw = Math.max(1, Math.floor(spec.width || 1));
            const mh = Math.max(1, Math.floor(spec.height || 1));
            const px = Array.isArray(spec.pixels)
              ? spec.pixels.slice()
              : new Array(mw * mh).fill(255 * 16777216 + 255);
            return mkTuple([mw, mh, mkRawArray(px)]);
          };
          if (typeof mock === 'function') {
            const mr = mock(u);
            if (mr && typeof mr.then === 'function') {
              return rt.pauseStack(function(restarter) {
                mr.then(
                  function(sp) { restarter.resume(finishMock(sp)); },
                  function(err) { restarter.error(new StaticPyretError('host-io', String(err))); }
                );
              });
            }
            return finishMock(mr);
          }
          return finishMock(mock);
        }
        if (typeof document !== 'undefined' && typeof Image !== 'undefined') {
          return rt.pauseStack(function(restarter) {
            const extractPixelsOrFallback = function(loadedImg) {
              const w = Math.max(1, loadedImg.naturalWidth || loadedImg.width || 1);
              const h = Math.max(1, loadedImg.naturalHeight || loadedImg.height || 1);
              try {
                const c = document.createElement('canvas');
                c.width = w;
                c.height = h;
                const ctx2d = c.getContext('2d');
                ctx2d.drawImage(loadedImg, 0, 0);
                const d = ctx2d.getImageData(0, 0, w, h).data;
                const packed = new Array(w * h);
                for (let i = 0; i < w * h; i++) {
                  const o = i * 4;
                  packed[i] = d[o] * 16777216 + d[o + 1] * 65536 + d[o + 2] * 256 + d[o + 3];
                }
                return mkTuple([w, h, mkRawArray(packed)]);
              } catch (_e) {
                const fallbackPacked = new Array(w * h).fill(200 * 16777216 + 200 * 65536 + 200 * 256 + 255);
                return mkTuple([w, h, mkRawArray(fallbackPacked)]);
              }
            };
            const primaryUrl = typeof opts.transformImageUrl === 'function' ? String(opts.transformImageUrl(u)) : u;
            const img = new Image();
            img.crossOrigin = 'anonymous';
            img.onload = function() {
              restarter.resume(extractPixelsOrFallback(img));
            };
            img.onerror = function() {
              const tryNoCors = function(targetUrl, onFail) {
                const imgNoCors = new Image();
                imgNoCors.onload = function() {
                  restarter.resume(extractPixelsOrFallback(imgNoCors));
                };
                imgNoCors.onerror = onFail;
                imgNoCors.src = targetUrl;
              };
              if (primaryUrl !== u) {
                tryNoCors(u, function() {
                  restarter.error(new StaticPyretError('host-io', 'Failed to load image from URL: ' + u));
                });
              } else {
                tryNoCors(u, function() {
                  restarter.error(new StaticPyretError('host-io', 'Failed to load image from URL: ' + u));
                });
              }
            };
            img.src = primaryUrl;
          });
        }
        if (u.startsWith('data:image/png;base64,') && nodeZlib) {
          const b64 = u.slice('data:image/png;base64,'.length);
          const dec = decodePngBufferToPacked(Buffer.from(b64, 'base64'));
          return mkTuple([dec.width, dec.height, mkRawArray(dec.packed)]);
        }
        if (fetchedImageUrlCache.has(u)) {
          const cached = fetchedImageUrlCache.get(u);
          return mkTuple([cached.width, cached.height, mkRawArray(cached.packed.slice())]);
        }
        if (!hasVirtualFs && nodeFs && nodePath && u.startsWith('/') && !u.startsWith('//') && nodeZlib) {
          const relClean = u.replace(/^\/+/, '');
          let curDir = nodePath.resolve(typeof opts.baseDir === 'string' && opts.baseDir ? opts.baseDir : '.');
          while (true) {
            const cand = nodePath.join(curDir, relClean);
            if (nodeFs.existsSync(cand)) {
              const dec = decodePngBufferToPacked(nodeFs.readFileSync(cand));
              fetchedImageUrlCache.set(u, dec);
              return mkTuple([dec.width, dec.height, mkRawArray(dec.packed.slice())]);
            }
            const parentDir = nodePath.dirname(curDir);
            if (parentDir === curDir) break;
            curDir = parentDir;
          }
        }
        if (rt.inAsyncRun && typeof fetch === 'function' && /^https?:\/\//i.test(u) && nodeZlib) {
          return rt.pauseStack(function(restarter) {
            fetch(u).then(function(resp) {
              if (!resp.ok) {
                throw new Error('HTTP ' + String(resp.status) + ' fetching ' + u);
              }
              return resp.arrayBuffer();
            }).then(
              function(ab) {
                try {
                  const dec = decodePngBufferToPacked(Buffer.from(ab));
                  fetchedImageUrlCache.set(u, dec);
                  restarter.resume(mkTuple([dec.width, dec.height, mkRawArray(dec.packed.slice())]));
                } catch (e) {
                  restarter.error(e instanceof StaticPyretError ? e : new StaticPyretError('host-io', String(e)));
                }
              },
              function(err) {
                restarter.error(new StaticPyretError('host-io', 'Failed to load image from URL: ' + u + ' (' + String(err) + ')'));
              }
            );
          });
        }
        if (!rt.inAsyncRun && nodeChildProcess && nodeZlib && /^https?:\/\//i.test(u)) {
          try {
            const b64 = nodeChildProcess.execFileSync(
              process.execPath,
              [
                '-e',
                'fetch(process.argv[1]).then(async r=>{if(!r.ok)process.exit(2);process.stdout.write(Buffer.from(await r.arrayBuffer()).toString("base64"))},()=>process.exit(2))',
                u,
              ],
              { encoding: 'utf8', timeout: 10000, maxBuffer: 20 * 1024 * 1024 }
            );
            const dec = decodePngBufferToPacked(Buffer.from(b64, 'base64'));
            fetchedImageUrlCache.set(u, dec);
            return mkTuple([dec.width, dec.height, mkRawArray(dec.packed.slice())]);
          } catch (e) {
            if (e instanceof StaticPyretError) throw e;
            throw new StaticPyretError('host-io', 'Failed to load image from URL: ' + u);
          }
        }
        throw new StaticPyretError('host-io', 'Cannot load remote image URL in headless mode: ' + u);
      },
      'host-image-file': function(p) {
        if (hasVirtualFs || !nodeFs) {
          const k = vfsKey(p);
          if (!Object.prototype.hasOwnProperty.call(vfsFiles, k)) {
            throw new StaticPyretError('host-io', 'Image file not found: ' + String(p));
          }
          const raw = vfsFiles[k];
          if (raw.startsWith('data:image/png;base64,') && nodeZlib) {
            const dec = decodePngBufferToPacked(Buffer.from(raw.slice('data:image/png;base64,'.length), 'base64'));
            return mkTuple([dec.width, dec.height, mkRawArray(dec.packed)]);
          }
          throw new StaticPyretError('host-io', 'Unsupported virtual image format: ' + String(p));
        }
        try {
          const buf = nodeFs.readFileSync(resolveNodeFsPath(p));
          const dec = decodePngBufferToPacked(buf);
          return mkTuple([dec.width, dec.height, mkRawArray(dec.packed)]);
        } catch (e) {
          if (e instanceof StaticPyretError) throw e;
          throw new StaticPyretError('host-io', e && e.message ? e.message : 'Failed to read image file');
        }
      },
      'host-save-image': function(imgVal, p) {
        const rast = rasterizeImageToRgba(imgVal);
        if (hasVirtualFs) {
          const k = vfsKey(p);
          if (nodeZlib) {
            const png = encodeRgbaToPngBuffer(rast.width, rast.height, rast.rgba);
            vfsFiles[k] = 'data:image/png;base64,' + png.toString('base64');
          } else {
            vfsFiles[k] = 'IMAGE:' + rast.width + 'x' + rast.height;
          }
          return NOTHING;
        }
        if (nodeFs && nodeZlib) {
          try {
            const outP = resolveNodeFsPath(p);
            if (nodePath) {
              nodeFs.mkdirSync(nodePath.dirname(outP), { recursive: true });
            }
            const png = encodeRgbaToPngBuffer(rast.width, rast.height, rast.rgba);
            nodeFs.writeFileSync(outP, png);
            return NOTHING;
          } catch (e) {
            throw new StaticPyretError('host-io', e && e.message ? e.message : 'Failed to save image');
          }
        }
        return NOTHING;
      },
      'host-render-image': function(imgVal) {
        const renderedCanvas = renderImageToContainer(imgVal, null);
        if (renderedCanvas && !hasVirtualFs) {
          return mkTuple([renderedCanvas.width, renderedCanvas.height, mkRawArray([])]);
        }
        const rast = rasterizeImageToRgba(imgVal);
        const packed = new Array(rast.width * rast.height);
        for (let i = 0; i < rast.width * rast.height; i++) {
          const o = i * 4;
          packed[i] = rast.rgba[o] * 16777216 + rast.rgba[o + 1] * 65536 + rast.rgba[o + 2] * 256 + rast.rgba[o + 3];
        }
        return mkTuple([rast.width, rast.height, mkRawArray(packed)]);
      },
      'host-reactor-open': function(title, initImg) {
        const id = nextReactorId++;
        const session = {
          id: id,
          title: String(title || 'pyret-reactor'),
          queue: [],
          wake: null,
          widget: null,
          jqDialog: null,
          canvas: null,
          detachListeners: null,
          closed: false,
          frameCount: 0,
        };
        const target = opts.outputContainer || (typeof document !== 'undefined' ? document.getElementById('output') : null);
        if (!target && scriptedReactorQueue === null) {
          throw new StaticPyretError('domain-error', 'No interaction set up');
        }
        if (target && target.ownerDocument) {
          const doc = target.ownerDocument;
          const win = doc.defaultView || (typeof window !== 'undefined' ? window : null);
          const hasJqDialog = Boolean(win && win.$ && win.$.fn && typeof win.$.fn.dialog === 'function');
          const widget = doc.createElement('div');
          widget.className = hasJqDialog ? 'repl-animation reactor-widget' : 'reactor-widget';
          widget.setAttribute('data-reactor-id', String(id));
          const canvas = doc.createElement('canvas');
          canvas.className = 'reactor-canvas';
          canvas.tabIndex = 0;

          const pushEvent = function(evTuple) {
            if (session.closed) return;
            if (session.wake) {
              const w = session.wake;
              session.wake = null;
              w(evTuple);
            } else {
              session.queue.push(evTuple);
            }
          };
          const triggerCloseStop = function() {
            if (session.closed) return;
            const wakeFn = session.wake;
            session.wake = null;
            cleanupReactorSession(session, true);
            if (wakeFn) {
              wakeFn(mkTuple(['stop', '', 0, 0]));
            } else {
              session.queue.push(mkTuple(['stop', '', 0, 0]));
            }
          };

          if (hasJqDialog) {
            widget.appendChild(canvas);
            target.appendChild(widget);
            session.widget = widget;
            session.canvas = canvas;
            renderImageOnCanvas(initImg, canvas);
            const jqDiv = win.$(widget);
            session.jqDialog = jqDiv;
            jqDiv.dialog({
              title: session.title,
              position: ['left', 'top'],
              bgiframe: true,
              modal: true,
              overlay: { opacity: 0.5, background: 'black' },
              width: 'auto',
              height: 'auto',
              closeOnEscape: true,
              close: function() {
                if (session.closed) {
                  session.jqDialog = null;
                  try { jqDiv.dialog('destroy'); } catch (_e) {}
                  if (widget.parentNode) widget.parentNode.removeChild(widget);
                  return;
                }
                triggerCloseStop();
              },
            });
            const dialogMain = jqDiv.parent();
            dialogMain.css({ 'z-index': 15001 });
            dialogMain.prev().css({ 'z-index': 15000 });
            try { canvas.focus({ preventScroll: true }); } catch (_e) { try { canvas.focus(); } catch (_e2) {} }
          } else {
            const titleBar = doc.createElement('div');
            titleBar.style.display = 'flex';
            titleBar.style.justifyContent = 'space-between';
            titleBar.style.alignItems = 'center';
            const titleDiv = doc.createElement('div');
            titleDiv.className = 'reactor-title ui-dialog-title';
            titleDiv.textContent = session.title;
            const closeBtn = doc.createElement('button');
            closeBtn.type = 'button';
            closeBtn.className = 'reactor-close-btn ui-icon-closethick';
            closeBtn.textContent = '×';
            titleBar.appendChild(titleDiv);
            titleBar.appendChild(closeBtn);
            widget.appendChild(titleBar);
            widget.appendChild(canvas);
            target.appendChild(widget);
            target.scrollTop = target.scrollHeight;
            session.widget = widget;
            session.canvas = canvas;
            renderImageOnCanvas(initImg, canvas);
            closeBtn.addEventListener('click', triggerCloseStop);
          }

          const onKeyDown = function(ev) {
            if (session.closed) return;
            const k = normalizePyretKey(ev);
            if (k === 'escape' && session.jqDialog) {
              return;
            }
            if (k === 'up' || k === 'down' || k === 'left' || k === 'right' || k === ' ') {
              ev.preventDefault();
            }
            if (k) {
              pushEvent(mkTuple(['keypress', k, 0, 0]));
            }
          };
          const mouseListener = function(kindName) {
            return function(ev) {
              const rect = canvas.getBoundingClientRect();
              const mx = Math.round(ev.clientX - rect.left);
              const my = Math.round(ev.clientY - rect.top);
              pushEvent(mkTuple(['mouse', kindName, mx, my]));
            };
          };
          const onMove = mouseListener('move');
          const onDown = mouseListener('button-down');
          const onUp = mouseListener('button-up');
          if (win) win.addEventListener('keydown', onKeyDown);
          canvas.addEventListener('mousemove', onMove);
          canvas.addEventListener('mousedown', onDown);
          canvas.addEventListener('mouseup', onUp);
          session.detachListeners = function() {
            if (win) win.removeEventListener('keydown', onKeyDown);
            canvas.removeEventListener('mousemove', onMove);
            canvas.removeEventListener('mousedown', onDown);
            canvas.removeEventListener('mouseup', onUp);
          };
        }
        reactorSessions.set(id, session);
        return id;
      },
      'host-reactor-step': function(idVal, imgVal, secPerTick, isStopped, closeWhenStop) {
        const id = jsnums.toFixnum(idVal, errbacks);
        const session = reactorSessions.get(id);
        if (!session) {
          return mkTuple(['stop', '', 0, 0]);
        }
        if (session.canvas) {
          renderImageOnCanvas(imgVal, session.canvas);
        }
        session.frameCount++;
        if (isStopped) {
          cleanupReactorSession(session, Boolean(closeWhenStop));
          return mkTuple(['stop', '', 0, 0]);
        }
        if (scriptedReactorQueue !== null) {
          return rt.pauseStack(function(restarter) {
            const timer = setTimeout(function() {
              if (scriptedReactorQueue.length === 0) {
                cleanupReactorSession(session, Boolean(closeWhenStop));
                restarter.resume(mkTuple(['stop', '', 0, 0]));
                return;
              }
              const nextEv = scriptedReactorQueue.shift();
              if (nextEv === 'tick') {
                restarter.resume(mkTuple(['tick', '', 0, 0]));
              } else if (nextEv === 'stop') {
                cleanupReactorSession(session, Boolean(closeWhenStop));
                restarter.resume(mkTuple(['stop', '', 0, 0]));
              } else if (Array.isArray(nextEv) && nextEv[0] === 'keypress') {
                restarter.resume(mkTuple(['keypress', String(nextEv[1] || ''), 0, 0]));
              } else if (Array.isArray(nextEv) && nextEv[0] === 'mouse') {
                restarter.resume(mkTuple(['mouse', String(nextEv[3] || 'move'), Number(nextEv[1] || 0), Number(nextEv[2] || 0)]));
              } else {
                restarter.resume(mkTuple(['tick', '', 0, 0]));
              }
            }, 0);
            restarter.onCancel(function() {
              clearTimeout(timer);
              cleanupReactorSession(session, false);
            });
          });
        }
        if (session.queue.length > 0) {
          const queued = session.queue.shift();
          return rt.pauseStack(function(restarter) {
            const timer = setTimeout(function() {
              restarter.resume(queued);
            }, 0);
            restarter.onCancel(function() {
              clearTimeout(timer);
              cleanupReactorSession(session, false);
            });
          });
        }
        const sec = numToFloat(secPerTick);
        const delayMs = sec > 0 ? Math.max(4, Math.round(sec * 1000)) : 35;
        return rt.pauseStack(function(restarter) {
          let timer = null;
          session.wake = function(evTuple) {
            if (timer !== null) clearTimeout(timer);
            session.wake = null;
            restarter.resume(evTuple);
          };
          timer = setTimeout(function() {
            session.wake = null;
            restarter.resume(mkTuple(['tick', '', 0, 0]));
          }, delayMs);
          restarter.onCancel(function() {
            if (timer !== null) clearTimeout(timer);
            session.wake = null;
            cleanupReactorSession(session, false);
          });
        });
      },
    };

    function toCanonicalValueInner(v, seenArrIds) {
      if (v === NOTHING) return { kind: 'nothing' };
      if (typeof v === 'boolean') return { kind: 'bool', val: v };
      if (typeof v === 'string') return { kind: 'str', val: v };
      if (typeof v === 'function') return { kind: 'fun' };
      if (isMethVal(v)) return { kind: 'meth' };
      if (isRefVal(v)) return { kind: 'ref' };
      if (isRawArrayVal(v)) {
        if (seenArrIds.has(v.$id)) {
          return { kind: 'cycle' };
        }
        const nextSeen = new Set(seenArrIds);
        nextSeen.add(v.$id);
        return {
          kind: 'raw-array',
          elems: v.arr.map(function(el) { return toCanonicalValueInner(el, nextSeen); }),
        };
      }
      if (isNum(v)) {
        if (jsnums.isRoughnum(v)) {
          return {
            kind: 'num',
            val: { tag: 'rough', bits: floatToBits(jsnums.toFixnum(v, errbacks)) },
          };
        }
        const num = BigInt(String(jsnums.numerator(v)));
        const den = num === 0n ? 1n : BigInt(String(jsnums.denominator(v)));
        return {
          kind: 'num',
          val: { tag: 'exact', num: num, den: den },
        };
      }
      if (isTupleVal(v)) {
        return {
          kind: 'tuple',
          elems: v.elems.map(function(el) { return toCanonicalValueInner(el, seenArrIds); }),
        };
      }
      if (isRecordVal(v)) {
        const sorted = v.keys.slice().sort();
        return {
          kind: 'record',
          fields: sorted.map(function(k) {
            return { name: k, val: toCanonicalValueInner(v.dict[k], seenArrIds) };
          }),
        };
      }
      if (isRowVal(v)) {
        return {
          kind: 'row',
          fields: v.cols.map(function(name, i) {
            return { name: name, val: toCanonicalValueInner(v.vals[i], seenArrIds) };
          }),
        };
      }
      if (isTableVal(v)) {
        return {
          kind: 'table',
          cols: v.cols.slice(),
          rows: v.rows.map(function(r) {
            return r.map(function(c) { return toCanonicalValueInner(c, seenArrIds); });
          }),
        };
      }
      if (isAdtVal(v)) {
        return {
          kind: 'adt',
          adtId: v.$adt,
          varIdx: v.$var,
          fields: v.fields.map(function(f) { return toCanonicalValueInner(f, seenArrIds); }),
        };
      }
      throw new Error('Unrecognized Static Pyret runtime value: ' + String(v));
    }

    function toCanonicalValue(v) {
      return toCanonicalValueInner(v, new Set());
    }

    function isCatchableError(err) {
      syncHooksFromStore();
      return Boolean(
        err &&
        err instanceof StaticPyretError &&
        err.tag !== 'user-break' &&
        (hasHooksActive || err.tag !== 'host-io')
      );
    }

    function passThroughResume(_frame, val) {
      return val;
    }

    function attachRuntimeTrace(err) {
      if (!err || typeof err !== 'object') return err;
      if (!err.loc && rt.curLoc) {
        err.loc = rt.curLoc;
      }
      if (!Array.isArray(err.pyretStack)) {
        const trace = [];
        const pushLocUnique = function(ls) {
          if (!ls || trace.length >= 32) return;
          if (trace.length === 0 || trace[trace.length - 1] !== ls) {
            trace.push(ls);
          }
        };
        pushLocUnique(rt.curLoc);
        for (let i = rt.syncTrace.length - 1; i >= 0; i--) {
          pushLocUnique(rt.syncTrace[i]);
        }
        for (let i = rt.kstack.length - 1; i >= 0; i--) {
          if (rt.kstack[i] && rt.kstack[i].loc) {
            pushLocUnique(rt.kstack[i].loc);
          }
        }
        err.pyretStack = trace;
      }
      return err;
    }

    function hasOutputHook(v) {
      syncHooksFromStore();
      if (isRecordVal(v) && Object.prototype.hasOwnProperty.call(v.dict, '_output')) {
        return true;
      }
      if (isAdtVal(v) && !isImageVal(v) && adtOutputHooks.has(v.$adt)) {
        return true;
      }
      return false;
    }

    async function evalOutputSkeletonAsync(v) {
      syncHooksFromStore();
      if (isRecordVal(v) && Object.prototype.hasOwnProperty.call(v.dict, '_output')) {
        return await rt.runAsync(
          function() {
            const m = getField(v, '_output');
            return m();
          }
        );
      }
      if (isAdtVal(v) && !isImageVal(v)) {
        const hk = adtOutputHooks.get(v.$adt);
        if (hk !== undefined) {
          return await rt.runAsync(function() { return hk(v); });
        }
      }
      return undefined;
    }

    async function formatReprAsync(v) {
      syncHooksFromStore();
      return await rt.runAsync(
        function() {
          return formatValuePausableInner(v, true, [], { next: 1 }, false);
        }
      );
    }

    function runTryCatch(bodyThunk, handlerFn) {
      const baseKLen = rt.kstack.length;
      const savedDepth = rt.depth;
      const baseSyncLen = rt.syncTrace.length;
      let res;
      try {
        res = bodyThunk();
      } catch (err) {
        attachRuntimeTrace(err);
        rt.unwind.length = 0;
        rt.kstack.length = baseKLen;
        rt.syncTrace.length = baseSyncLen;
        rt.depth = savedDepth;
        if (!isCatchableError(err)) {
          throw err;
        }
        const payload = err.value !== undefined ? err.value : (err.message || err.tag);
        return handlerFn(err.tag, payload);
      }
      if (res === SUSPEND) {
        rt.unwind.push({ $catch: true, handler: handlerFn, fn: passThroughResume, pc: 0, l: [] });
        return SUSPEND;
      }
      return res;
    }

    const rt = {
      NOTHING: NOTHING,
      SUSPEND: SUSPEND,
      StaticPyretError: StaticPyretError,
      jsnums: jsnums,
      errbacks: errbacks,
      prims: prims,
      g: globalDefs,
      adts: adtsTable,
      singletons: singletonsTable,
      registerAdts: registerAdts,
      gas: typeof opts.initialGas === 'number' ? opts.initialGas : 1000000000,
      depth: 0,
      maxDepth: typeof opts.maxDepth === 'number' ? opts.maxDepth : 200,
      curLoc: '',
      syncTrace: [],
      pushCall: function(locStr) {
        if (rt.syncTrace.length < 64) {
          rt.syncTrace.push(locStr);
        }
      },
      popCall: function() {
        if (rt.syncTrace.length > 0) {
          rt.syncTrace.pop();
        }
      },
      unwind: [],
      kstack: [],
      stack: [],
      breakRequested: false,
      inAsyncRun: false,
      pendingPause: null,
      activePauseCancel: null,
      exactLit: exactLit,
      roughLit: roughLit,
      allocRef: allocRef,
      allocUninit: allocUninit,
      deref: deref,
      setRef: setRef,
      getStoreRef: getStoreRef,
      mkRawArray: mkRawArray,
      rawArrayOf: rawArrayOf,
      rawArrayGet: rawArrayGet,
      rawArraySet: rawArraySet,
      rawArrayLen: rawArrayLen,
      getStoreArr: getStoreArr,
      isImageVal: isImageVal,
      getImageDims: getImageDims,
      renderImageOnCanvas: renderImageOnCanvas,
      renderImageToContainer: renderImageToContainer,
      rasterizeImageToRgba: rasterizeImageToRgba,
      mkTuple: mkTuple,
      mkRecord: mkRecord,
      recExtend: recExtend,
      mkMeth: mkMeth,
      getField: getField,
      mkRow: mkRow,
      mkRow1: mkRow1,
      rowGet: rowGet,
      rowHas: rowHas,
      rowColCount: rowColCount,
      rowColNameN: rowColNameN,
      mkTable: mkTable,
      tableEmpty1: tableEmpty1,
      tableEmptyFromRow: tableEmptyFromRow,
      tableLen: tableLen,
      tableColCount: tableColCount,
      tableColNameN: tableColNameN,
      tableRowN: tableRowN,
      tableCell: tableCell,
      tableCellIndex: tableCellIndex,
      tableRow: tableRow,
      tableEmpty: tableEmpty,
      tableAddRow: tableAddRow,
      tableStack: tableStack,
      tableHConcat: tableHConcat,
      tableReplaceCol: tableReplaceCol,
      tableDrop: tableDrop,
      tableRename: tableRename,
      tableSelect: tableSelect,
      initAdtSingletons: initAdtSingletons,
      mkAdt: mkAdt,
      mkAdt1: mkAdt1,
      mkAdt2: mkAdt2,
      mkAdt3: mkAdt3,
      mkAdt4: mkAdt4,
      numAdd: prims['num-add'],
      numSub: prims['num-sub'],
      numMul: prims['num-mul'],
      numDiv: prims['num-div'],
      numLt: prims['num-lt'],
      numLe: prims['num-le'],
      numGt: prims['num-gt'],
      numGe: prims['num-ge'],
      isAdt: isAdt,
      isVariant: isVariant,
      toStringVal: toStringVal,
      toReprVal: toReprVal,
      formatReprAsync: formatReprAsync,
      hasOutputHook: hasOutputHook,
      evalOutputSkeletonAsync: evalOutputSkeletonAsync,
      unrollSeqItems: unrollSeqItems,
      isRecordVal: isRecordVal,
      isTupleVal: isTupleVal,
      isAdtVal: isAdtVal,
      isRowVal: isRowVal,
      isTableVal: isTableVal,
      isRefVal: isRefVal,
      isRawArrayVal: isRawArrayVal,
      isMethVal: isMethVal,
      runTryCatch: runTryCatch,
      setStdout: function(fn) {
        stdoutFn = fn;
      },
      raiseUser: function(val) {
        syncHooksFromStore();
        throw new StaticPyretError('user-raise', formatValueSync(val, false, [], false), val);
      },
      breakAll: function() {
        rt.breakRequested = true;
        for (const sess of reactorSessions.values()) {
          cleanupReactorSession(sess, true);
        }
        if (rt.activePauseCancel) {
          const cancel = rt.activePauseCancel;
          rt.activePauseCancel = null;
          cancel();
        }
      },
      pauseStack: function(setupFn) {
        rt.pendingPause = setupFn;
        return SUSPEND;
      },
      reset: function() {
        rt.breakRequested = false;
        rt.pendingPause = null;
        rt.activePauseCancel = null;
        rt.depth = 0;
        rt.curLoc = '';
        rt.syncTrace.length = 0;
        rt.unwind.length = 0;
        rt.kstack.length = 0;
      },
      flushUnwind: function() {
        const uw = rt.unwind;
        const ks = rt.kstack;
        for (let i = uw.length - 1; i >= 0; i--) {
          ks.push(uw[i]);
        }
        uw.length = 0;
      },
      runSync: function(entryResumeFn, runOpts) {
        const rOpts = runOpts || {};
        const shouldStop = rOpts.shouldStop;
        const schedule = rOpts.pauseSchedule || opts.pauseSchedule || null;
        const defaultGas = typeof rOpts.initialGas === 'number' ? rOpts.initialGas : 1000000000;
        const nextSliceGas = function() {
          if (schedule && typeof schedule.initialGas === 'function') {
            return Math.max(1, Math.floor(schedule.initialGas()));
          }
          return defaultGas;
        };
        const initRunGas = (schedule && typeof schedule.initialRunGas === 'function')
          ? Math.max(1, Math.floor(schedule.initialRunGas()))
          : nextSliceGas();
        rt.reset();
        rt.inAsyncRun = false;
        rt.stack = rt.kstack;
        rt.gas = initRunGas;
        if (Array.isArray(entryResumeFn)) {
          if (entryResumeFn.length === 0) return NOTHING;
          for (let i = entryResumeFn.length - 1; i >= 0; i--) {
            rt.kstack.push({ fn: entryResumeFn[i], pc: 0, l: [] });
          }
        } else {
          rt.kstack.push({ fn: entryResumeFn, pc: 0, l: [] });
        }
        let ans = undefined;
        try {
          while (rt.kstack.length > 0) {
            if (rt.breakRequested || (shouldStop && shouldStop())) {
              throw new StaticPyretError('user-break', 'Execution stopped by user');
            }
            if (rt.gas <= 0) {
              rt.gas = nextSliceGas();
            }
            const frame = rt.kstack.pop();
            rt.gas--;
            rt.depth = 1;
            rt.syncTrace.length = 0;
            if (frame.loc) rt.curLoc = frame.loc;
            try {
              const res = frame.fn(frame, ans);
              if (res === SUSPEND) {
                rt.flushUnwind();
                if (rt.pendingPause !== null) {
                  rt.pendingPause = null;
                  throw new StaticPyretError('host-io', 'Async host operation requires async execution mode');
                }
              } else {
                ans = res;
              }
            } catch (stepErr) {
              attachRuntimeTrace(stepErr);
              rt.unwind.length = 0;
              rt.syncTrace.length = 0;
              rt.pendingPause = null;
              rt.activePauseCancel = null;
              rt.depth = 0;
              if (!isCatchableError(stepErr)) {
                throw stepErr;
              }
              let caughtHandler = null;
              while (rt.kstack.length > 0) {
                const top = rt.kstack.pop();
                if (top.$catch === true) {
                  caughtHandler = top.handler;
                  break;
                }
              }
              if (caughtHandler === null) {
                throw stepErr;
              }
              const errTag = stepErr.tag;
              const payload = stepErr.value !== undefined ? stepErr.value : (stepErr.message || stepErr.tag);
              rt.kstack.push({
                fn: function() {
                  return caughtHandler(errTag, payload);
                },
                pc: 0,
                l: [],
              });
              ans = undefined;
            }
          }
          return ans;
        } catch (err) {
          rt.pendingPause = null;
          rt.activePauseCancel = null;
          rt.depth = 0;
          rt.unwind.length = 0;
          rt.kstack.length = 0;
          throw err;
        }
      },
      runAsync: async function(entryResumeFn, runOpts) {
        const rOpts = runOpts || {};
        const explicitGas = typeof rOpts.gasPerSlice === 'number' && rOpts.gasPerSlice >= 1;
        const defaultGas = explicitGas
          ? Math.floor(rOpts.gasPerSlice)
          : 100000;
        const schedule = rOpts.pauseSchedule || opts.pauseSchedule || null;
        const timeBudgetYield = !explicitGas && !schedule && typeof setImmediate !== 'function';
        let lastMacroYieldMs = Date.now();
        let yieldChannel = null;
        const yieldMacroTask = function() {
          if (typeof setImmediate === 'function') {
            return new Promise(function(resolve) { setImmediate(resolve); });
          }
          if (typeof MessageChannel === 'function') {
            if (yieldChannel === null) {
              yieldChannel = new MessageChannel();
            }
            return new Promise(function(resolve) {
              yieldChannel.port1.onmessage = function() {
                yieldChannel.port1.onmessage = null;
                resolve();
              };
              yieldChannel.port2.postMessage(null);
            });
          }
          return new Promise(function(resolve) { setTimeout(resolve, 0); });
        };
        const nextSliceGas = function() {
          if (schedule && typeof schedule.initialGas === 'function') {
            return Math.max(1, Math.floor(schedule.initialGas()));
          }
          return defaultGas;
        };
        const initRunGas = (schedule && typeof schedule.initialRunGas === 'function')
          ? Math.max(1, Math.floor(schedule.initialRunGas()))
          : nextSliceGas();
        const onYield = rOpts.onYield;
        const shouldStop = rOpts.shouldStop;
        rt.reset();
        rt.inAsyncRun = true;
        rt.stack = rt.kstack;
        rt.gas = initRunGas;
        if (Array.isArray(entryResumeFn)) {
          if (entryResumeFn.length === 0) return NOTHING;
          for (let i = entryResumeFn.length - 1; i >= 0; i--) {
            rt.kstack.push({ fn: entryResumeFn[i], pc: 0, l: [] });
          }
        } else {
          rt.kstack.push({ fn: entryResumeFn, pc: 0, l: [] });
        }
        let ans = undefined;
        try {
          while (rt.kstack.length > 0) {
            if (rt.breakRequested || (shouldStop && shouldStop())) {
              throw new StaticPyretError('user-break', 'Execution stopped by user');
            }
            if (rt.gas <= 0) {
              if (!timeBudgetYield || (Date.now() - lastMacroYieldMs) >= 12 || Boolean(onYield)) {
                if (onYield) {
                  await onYield();
                }
                await yieldMacroTask();
                lastMacroYieldMs = Date.now();
                if (rt.breakRequested || (shouldStop && shouldStop())) {
                  throw new StaticPyretError('user-break', 'Execution stopped by user');
                }
              }
              rt.gas = nextSliceGas();
            }
            const frame = rt.kstack.pop();
            rt.gas--;
            rt.depth = 1;
            rt.syncTrace.length = 0;
            if (frame.loc) rt.curLoc = frame.loc;
            try {
              const res = frame.fn(frame, ans);
              if (res === SUSPEND) {
                rt.flushUnwind();
                if (rt.pendingPause !== null) {
                  const pauseSetup = rt.pendingPause;
                  rt.pendingPause = null;
                  ans = await new Promise(function(resolve, reject) {
                    let settled = false;
                    let cleanupCancel = null;
                    const restarter = {
                      resume: function(val) {
                        if (settled) return;
                        settled = true;
                        rt.activePauseCancel = null;
                        resolve(val);
                      },
                      error: function(err) {
                        if (settled) return;
                        settled = true;
                        rt.activePauseCancel = null;
                        reject(err);
                      },
                      onCancel: function(fn) {
                        cleanupCancel = fn;
                      },
                    };
                    rt.activePauseCancel = function() {
                      if (settled) return;
                      settled = true;
                      rt.activePauseCancel = null;
                      if (cleanupCancel) {
                        try { cleanupCancel(); } catch (_e) {}
                      }
                      reject(new StaticPyretError('user-break', 'Execution stopped by user'));
                    };
                    if (rt.breakRequested || (shouldStop && shouldStop())) {
                      rt.activePauseCancel();
                      return;
                    }
                    try {
                      pauseSetup(restarter);
                    } catch (e) {
                      restarter.error(e);
                    }
                  });
                  rt.gas = nextSliceGas();
                }
              } else {
                ans = res;
              }
            } catch (stepErr) {
              attachRuntimeTrace(stepErr);
              rt.unwind.length = 0;
              rt.syncTrace.length = 0;
              rt.pendingPause = null;
              rt.activePauseCancel = null;
              rt.depth = 0;
              if (!isCatchableError(stepErr)) {
                throw stepErr;
              }
              let caughtHandler = null;
              while (rt.kstack.length > 0) {
                const top = rt.kstack.pop();
                if (top.$catch === true) {
                  caughtHandler = top.handler;
                  break;
                }
              }
              if (caughtHandler === null) {
                throw stepErr;
              }
              const errTag = stepErr.tag;
              const payload = stepErr.value !== undefined ? stepErr.value : (stepErr.message || stepErr.tag);
              rt.kstack.push({
                fn: function() {
                  return caughtHandler(errTag, payload);
                },
                pc: 0,
                l: [],
              });
              ans = undefined;
            }
          }
          return ans;
        } catch (err) {
          rt.pendingPause = null;
          rt.activePauseCancel = null;
          rt.depth = 0;
          rt.unwind.length = 0;
          rt.kstack.length = 0;
          throw err;
        }
      },
      toCanonicalValue: toCanonicalValue,
      getStoreCells: function() { return storeCells; },
    };

    return rt;
  }

  return {
    StaticPyretError: StaticPyretError,
    createStaticRuntime: createStaticRuntime,
    floatToBits: floatToBits,
    bitsToFloat: bitsToFloat,
  };
});
