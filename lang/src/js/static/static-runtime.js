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

  const NOTHING = Object.freeze({ $staticNothing: true });
  const SUSPEND = Object.freeze({ $staticSuspend: true });
  const FIX_MIN = -9000000000000000;
  const FIX_MAX = 9000000000000000;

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

  function SRow(id, cols, index, vals) {
    this.$id = id;
    this.cols = cols;
    this.index = index;
    this.vals = vals;
  }
  SRow.prototype.$row = true;

  function STable(id, cols, index, buf, len, tailOwner) {
    this.$id = id;
    this.cols = cols;
    this.index = index;
    this._buf = buf;
    this._len = len;
    this._tail = tailOwner;
    this._rows = buf.length === len ? buf : null;
  }
  STable.prototype.$table = true;
  Object.defineProperty(STable.prototype, 'rows', {
    get: function() {
      this._tail = false;
      let r = this._rows;
      if (r === null || r.length !== this._len) {
        r = this._buf.length === this._len ? this._buf : this._buf.slice(0, this._len);
        this._rows = r;
      }
      return r;
    },
  });

  const sharedErrbacks = {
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

  function isAdt(v, adtId) {
    return Boolean(v && v.$adt === adtId);
  }

  function isVariant(v, adtId, varIdx) {
    return Boolean(v && v.$adt === adtId && v.$var === varIdx);
  }

  function rowGet(row, col) {
    if (!isRowVal(row) || typeof col !== 'string') {
      throw new StaticPyretError('domain-error', 'row-get: invalid row or column name');
    }
    const idxMap = row.index;
    if (idxMap === null) {
      if (row.cols.length === 1 && row.cols[0] === col) {
        return row.vals[0];
      }
      throw new StaticPyretError('field-not-found', 'Row does not have column: ' + col);
    }
    const idx = idxMap[col];
    if (idx === undefined) {
      throw new StaticPyretError('field-not-found', 'Row does not have column: ' + col);
    }
    return row.vals[idx];
  }

  function rowHas(row, col) {
    if (!isRowVal(row) || typeof col !== 'string') {
      throw new StaticPyretError('domain-error', 'row-has: invalid row or column name');
    }
    const idxMap = row.index;
    if (idxMap === null) {
      return row.cols.length === 1 && row.cols[0] === col;
    }
    return idxMap[col] !== undefined;
  }

  function rowColCount(row) {
    if (!isRowVal(row)) {
      throw new StaticPyretError('domain-error', 'row-col-count: expected a Row');
    }
    return row.cols.length;
  }

  function tableLen(tbl) {
    if (!isTableVal(tbl)) {
      throw new StaticPyretError('domain-error', 'table-len: expected a Table');
    }
    return tbl._len;
  }

  function tableColCount(tbl) {
    if (!isTableVal(tbl)) {
      throw new StaticPyretError('domain-error', 'table-col-count: expected a Table');
    }
    return tbl.cols.length;
  }

  let cachedSharedJsnums = null;
  let cachedSharedNumOps = null;

  function getSharedNumOps(jsnums) {
    if (jsnums === cachedSharedJsnums && cachedSharedNumOps !== null) {
      return cachedSharedNumOps;
    }
    const RoughnumCtor = jsnums && jsnums.Roughnum ? jsnums.Roughnum : null;
    const errbacks = sharedErrbacks;
    const ops = {
      toExactIndex: function(v, who) {
        if (typeof v === 'number' && Number.isInteger(v) && v >= FIX_MIN && v <= FIX_MAX) {
          return v;
        }
        if (!jsnums.isPyretNumber(v) || !jsnums.isInteger(v) || jsnums.isRoughnum(v)) {
          throw new StaticPyretError('domain-error', who + ': expected an exact integer index (NumInteger)');
        }
        if (jsnums.lessThan(v, FIX_MIN, errbacks) || jsnums.greaterThan(v, FIX_MAX, errbacks)) {
          throw new StaticPyretError('index-out-of-bounds', who + ': index out of bounds (too large)');
        }
        return jsnums.toFixnum(v, errbacks);
      },
      numAdd: function(a, b) {
        if (typeof a === 'number' && typeof b === 'number') {
          const r = a + b;
          if (r >= FIX_MIN && r <= FIX_MAX) return r === 0 ? 0 : r;
        } else if (RoughnumCtor !== null) {
          const aR = a instanceof RoughnumCtor;
          const bR = b instanceof RoughnumCtor;
          if ((aR || bR) && (aR || typeof a === 'number') && (bR || typeof b === 'number')) {
            if (!aR && a === 0) return b;
            if (!bR && b === 0) return a;
            const r = (aR ? a.n : a) + (bR ? b.n : b);
            if (Number.isFinite(r)) return new RoughnumCtor(r);
          }
        }
        return normalizeNum(jsnums.add(a, b, errbacks));
      },
      numSub: function(a, b) {
        if (typeof a === 'number' && typeof b === 'number') {
          const r = a - b;
          if (r >= FIX_MIN && r <= FIX_MAX) return r === 0 ? 0 : r;
        } else if (RoughnumCtor !== null) {
          const aR = a instanceof RoughnumCtor;
          const bR = b instanceof RoughnumCtor;
          if ((aR || bR) && (aR || typeof a === 'number') && (bR || typeof b === 'number')) {
            if (!aR && a === 0) return new RoughnumCtor(-b.n);
            if (!bR && b === 0) return a;
            const r = (aR ? a.n : a) - (bR ? b.n : b);
            if (Number.isFinite(r)) return new RoughnumCtor(r);
          }
        }
        return normalizeNum(jsnums.subtract(a, b, errbacks));
      },
      numMul: function(a, b) {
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
      numDiv: function(a, b) {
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
      numLt: function(a, b) {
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
      numLe: function(a, b) {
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
      numGt: function(a, b) {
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
      numGe: function(a, b) {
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
      numEqual: function(a, b) {
        if (typeof a === 'number' && typeof b === 'number') return a === b;
        if (jsnums.isRoughnum(a) || jsnums.isRoughnum(b)) {
          throw new StaticPyretError('equality-failure', 'Roughnums cannot be compared for equality');
        }
        return Boolean(jsnums.equals(a, b, errbacks));
      },
      numMax: function(a, b) {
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
      numMin: function(a, b) {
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
      numAbs: function(n) {
        if (typeof n === 'number') {
          const r = Math.abs(n);
          if (r <= FIX_MAX) return r === 0 ? 0 : r;
        } else if (RoughnumCtor !== null && n instanceof RoughnumCtor) {
          return new RoughnumCtor(Math.abs(n.n));
        }
        return normalizeNum(jsnums.abs(n, errbacks));
      },
      numSqr: function(n) {
        if (typeof n === 'number') {
          const r = n * n;
          if (Number.isSafeInteger(r) && r <= FIX_MAX) return r === 0 ? 0 : r;
        } else if (RoughnumCtor !== null && n instanceof RoughnumCtor) {
          const r = n.n * n.n;
          if (Number.isFinite(r)) return new RoughnumCtor(r);
        }
        return normalizeNum(jsnums.sqr(n, errbacks));
      },
    };
    cachedSharedJsnums = jsnums;
    cachedSharedNumOps = ops;
    return ops;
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

    const RoughnumCtor = jsnums && jsnums.Roughnum ? jsnums.Roughnum : null;
    const sharedNumOps = getSharedNumOps(jsnums);
    const errbacks = sharedErrbacks;
    const toExactIndex = sharedNumOps.toExactIndex;
    let nextAllocId = 1;
    let nextStoreId = 0;
    const storeCells = [];
    const globalDefs = [];
    const adtsTable = [];
    const singletonsTable = [];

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
      return typeof v === 'number' || Boolean(jsnums.isPyretNumber(v));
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

    function buildSchemaIndex(cols, errMsgPrefix) {
      const index = Object.create(null);
      for (let c = 0; c < cols.length; c++) {
        const cn = cols[c];
        if (typeof cn !== 'string' || index[cn] !== undefined) {
          throw new StaticPyretError('domain-error', errMsgPrefix + String(cn));
        }
        index[cn] = c;
      }
      return index;
    }

    function mkRowFromColsVals(cols, vals) {
      const index = buildSchemaIndex(cols, 'Invalid or duplicate row column: ');
      return new SRow(nextAllocId++, cols, index, vals);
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
      return new SRow(nextAllocId++, [col], null, [val]);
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

    function mkTableFast(cols, index, buf) {
      return new STable(nextAllocId++, cols, index, buf, buf.length, true);
    }

    function mkTable(cols, rows) {
      const index = buildSchemaIndex(cols, 'Invalid or duplicate table column: ');
      const finalRows = new Array(rows.length);
      for (let r = 0; r < rows.length; r++) {
        if (rows[r].length !== cols.length) {
          throw new StaticPyretError('domain-error', 'Table row width mismatch');
        }
        finalRows[r] = rows[r];
      }
      return mkTableFast(cols, index, finalRows);
    }

    function tableEmpty1(col) {
      if (typeof col !== 'string') {
        throw new StaticPyretError('domain-error', 'table-empty1: column name must be a string');
      }
      const index = Object.create(null);
      index[col] = 0;
      return mkTableFast([col], index, []);
    }

    function tableEmptyFromRow(row) {
      if (!isRowVal(row)) {
        throw new StaticPyretError('domain-error', 'table-empty-from-row: expected a Row');
      }
      if (row.index !== null) {
        return mkTableFast(row.cols, row.index, []);
      }
      const index = Object.create(null);
      if (row.cols.length === 1) {
        index[row.cols[0]] = 0;
      }
      return mkTableFast(row.cols, index, []);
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
      const len = tbl._len;
      if (i >= len) {
        throw new StaticPyretError(
          'index-out-of-bounds',
          'row-n: index ' + String(idx) + ' out of bounds (table has ' + len + ' row' + (len === 1 ? '' : 's') + ') (row-n-too-large)'
        );
      }
      return new SRow(nextAllocId++, tbl.cols, tbl.index, tbl._buf[i]);
    }

    function tableCell(tbl, rowIdx, col) {
      if (!isTableVal(tbl) || typeof col !== 'string') {
        throw new StaticPyretError('domain-error', 'table-cell: invalid table or column');
      }
      const r = toExactIndex(rowIdx, 'table-cell');
      const c = tbl.index[col];
      if (c === undefined) {
        throw new StaticPyretError('field-not-found', 'Table does not have column: ' + col);
      }
      if (r < 0 || r >= tbl._len) {
        throw new StaticPyretError('index-out-of-bounds', 'table-cell: row index out of bounds');
      }
      return tbl._buf[r][c];
    }

    function tableCellIndex(tbl, rowIdx, colIdx) {
      if (!isTableVal(tbl)) {
        throw new StaticPyretError('domain-error', 'table-cell-index: expected a Table');
      }
      const r = toExactIndex(rowIdx, 'table-cell-index');
      const c = toExactIndex(colIdx, 'table-cell-index');
      if (r < 0 || r >= tbl._len || c < 0 || c >= tbl.cols.length) {
        throw new StaticPyretError('index-out-of-bounds', 'table-cell-index: index out of bounds');
      }
      return tbl._buf[r][c];
    }

    function tableRow(tbl, args) {
      if (!isTableVal(tbl)) {
        throw new StaticPyretError('domain-error', 'table-row: expected a Table');
      }
      if (args.length !== tbl.cols.length) {
        throw new StaticPyretError('domain-error', 'table-row: argument count mismatch');
      }
      return new SRow(nextAllocId++, tbl.cols, tbl.index, args);
    }

    function tableEmpty(tbl) {
      if (!isTableVal(tbl)) {
        throw new StaticPyretError('domain-error', 'table-empty: expected a Table');
      }
      return mkTableFast(tbl.cols, tbl.index, []);
    }

    function tableAddRow(tbl, row) {
      if (!isTableVal(tbl) || !isRowVal(row)) {
        throw new StaticPyretError('domain-error', 'table-add-row: expected Table and Row');
      }
      if (row.cols !== tbl.cols) {
        if (row.cols.length !== tbl.cols.length) {
          throw new StaticPyretError('domain-error', 'table-add-row: column count mismatch');
        }
        for (let c = 0; c < tbl.cols.length; c++) {
          if (row.cols[c] !== tbl.cols[c]) {
            throw new StaticPyretError('domain-error', 'table-add-row: row-name / column order mismatch at ' + tbl.cols[c]);
          }
        }
      }
      const tLen = tbl._len;
      if (tbl._tail && tbl._buf.length === tLen) {
        tbl._tail = false;
        tbl._rows = null;
        tbl._buf.push(row.vals);
        return new STable(nextAllocId++, tbl.cols, tbl.index, tbl._buf, tLen + 1, true);
      }
      const nextBuf = tbl._buf.slice(0, tLen);
      nextBuf.push(row.vals);
      return new STable(nextAllocId++, tbl.cols, tbl.index, nextBuf, tLen + 1, true);
    }

    function tableStack(t1, t2) {
      if (!isTableVal(t1) || !isTableVal(t2)) {
        throw new StaticPyretError('domain-error', 'table-stack: expected two Tables');
      }
      const w = t1.cols.length;
      if (w !== t2.cols.length) {
        throw new StaticPyretError('domain-error', 'table-stack: column count mismatch');
      }
      let sameOrder = t1.cols === t2.cols;
      let colPerm = null;
      if (!sameOrder) {
        sameOrder = true;
        colPerm = new Array(w);
        for (let c = 0; c < w; c++) {
          const cn = t1.cols[c];
          const p = t2.index[cn];
          if (p === undefined) {
            throw new StaticPyretError('field-not-found', 'table-stack: second table missing column ' + cn);
          }
          colPerm[c] = p;
          if (p !== c) sameOrder = false;
        }
      }
      const n1 = t1._len;
      const n2 = t2._len;
      const b1 = t1._buf;
      const b2 = t2._buf;
      const nextRows = new Array(n1 + n2);
      for (let r = 0; r < n1; r++) {
        nextRows[r] = b1[r];
      }
      if (sameOrder) {
        for (let r = 0; r < n2; r++) {
          nextRows[n1 + r] = b2[r];
        }
      } else {
        for (let r = 0; r < n2; r++) {
          const srcRow = b2[r];
          const mapped = new Array(w);
          for (let c = 0; c < w; c++) {
            mapped[c] = srcRow[colPerm[c]];
          }
          nextRows[n1 + r] = mapped;
        }
      }
      return mkTableFast(t1.cols, t1.index, nextRows);
    }

    function tableHConcat(t1, t2) {
      if (!isTableVal(t1) || !isTableVal(t2)) {
        throw new StaticPyretError('domain-error', 'table-hconcat: expected two Tables');
      }
      for (let c = 0; c < t2.cols.length; c++) {
        if (t1.index[t2.cols[c]] !== undefined) {
          throw new StaticPyretError('domain-error', 'table-hconcat: duplicate column ' + t2.cols[c]);
        }
      }
      const n1 = t1._len;
      const n2 = t2._len;
      if (t1.cols.length === 0 && n1 === 0 && n2 === 0) {
        return mkTableFast(t2.cols, t2.index, []);
      }
      if (n1 !== n2) {
        throw new StaticPyretError('domain-error', 'table-hconcat: row count mismatch');
      }
      const nextCols = t1.cols.concat(t2.cols);
      const nextIndex = Object.create(null);
      for (let c = 0; c < nextCols.length; c++) {
        nextIndex[nextCols[c]] = c;
      }
      const b1 = t1._buf;
      const b2 = t2._buf;
      const w1 = t1.cols.length;
      const w2 = t2.cols.length;
      const nextRows = new Array(n1);
      if (w2 === 1) {
        for (let r = 0; r < n1; r++) {
          const r1 = b1[r];
          const rowOut = new Array(w1 + 1);
          for (let c = 0; c < w1; c++) rowOut[c] = r1[c];
          rowOut[w1] = b2[r][0];
          nextRows[r] = rowOut;
        }
      } else {
        for (let r = 0; r < n1; r++) {
          nextRows[r] = b1[r].concat(b2[r]);
        }
      }
      return mkTableFast(nextCols, nextIndex, nextRows);
    }

    function tableReplaceCol(tbl, col, valsTbl) {
      if (!isTableVal(tbl) || typeof col !== 'string' || !isTableVal(valsTbl)) {
        throw new StaticPyretError('domain-error', 'table-replace-col: invalid arguments');
      }
      const targetIdx = tbl.index[col];
      if (targetIdx === undefined) {
        throw new StaticPyretError('field-not-found', 'table-replace-col: missing column ' + col);
      }
      const len = tbl._len;
      if (valsTbl.cols.length !== 1 || valsTbl._len !== len) {
        throw new StaticPyretError('domain-error', 'table-replace-col: replacement column shape mismatch');
      }
      const b1 = tbl._buf;
      const b2 = valsTbl._buf;
      const nextRows = new Array(len);
      for (let r = 0; r < len; r++) {
        const copy = b1[r].slice();
        copy[targetIdx] = b2[r][0];
        nextRows[r] = copy;
      }
      return mkTableFast(tbl.cols, tbl.index, nextRows);
    }

    function tableDrop(tbl, col) {
      if (!isTableVal(tbl) || typeof col !== 'string') {
        throw new StaticPyretError('domain-error', 'table-drop: invalid arguments');
      }
      const dropIdx = tbl.index[col];
      if (dropIdx === undefined) {
        throw new StaticPyretError('field-not-found', 'table-drop: missing column ' + col);
      }
      const nextCols = tbl.cols.slice(0, dropIdx).concat(tbl.cols.slice(dropIdx + 1));
      const nextIndex = Object.create(null);
      for (let c = 0; c < nextCols.length; c++) {
        nextIndex[nextCols[c]] = c;
      }
      const len = tbl._len;
      const b1 = tbl._buf;
      const nextRows = new Array(len);
      for (let r = 0; r < len; r++) {
        const rw = b1[r];
        nextRows[r] = rw.slice(0, dropIdx).concat(rw.slice(dropIdx + 1));
      }
      return mkTableFast(nextCols, nextIndex, nextRows);
    }

    function tableRename(tbl, oldCol, newCol) {
      if (!isTableVal(tbl) || typeof oldCol !== 'string' || typeof newCol !== 'string') {
        throw new StaticPyretError('domain-error', 'table-rename: invalid arguments');
      }
      const idx = tbl.index[oldCol];
      if (idx === undefined) {
        throw new StaticPyretError('field-not-found', 'table-rename: missing column ' + oldCol);
      }
      if (tbl.index[newCol] !== undefined) {
        throw new StaticPyretError('domain-error', 'table-rename: target column already exists: ' + newCol);
      }
      const nextCols = tbl.cols.slice();
      nextCols[idx] = newCol;
      const nextIndex = Object.create(null);
      for (let c = 0; c < nextCols.length; c++) {
        nextIndex[nextCols[c]] = c;
      }
      return mkTableFast(nextCols, nextIndex, tbl._buf.slice(0, tbl._len));
    }

    function tableSelect(tbl, cols) {
      if (!isTableVal(tbl)) {
        throw new StaticPyretError('domain-error', 'table-select: expected a Table');
      }
      const nextIndex = Object.create(null);
      const colIdxs = new Array(cols.length);
      for (let c = 0; c < cols.length; c++) {
        const cn = cols[c];
        if (typeof cn !== 'string') {
          throw new StaticPyretError('domain-error', 'table-select: column name must be a string');
        }
        if (nextIndex[cn] !== undefined) {
          throw new StaticPyretError('domain-error', 'table-select: duplicate column ' + cn);
        }
        nextIndex[cn] = c;
        const srcIdx = tbl.index[cn];
        if (srcIdx === undefined) {
          throw new StaticPyretError('field-not-found', 'table-select: missing column ' + cn);
        }
        colIdxs[c] = srcIdx;
      }
      if (cols.length === 0) {
        return mkTableFast([], nextIndex, []);
      }
      const len = tbl._len;
      const b1 = tbl._buf;
      const nextRows = new Array(len);
      for (let r = 0; r < len; r++) {
        const src = b1[r];
        const proj = new Array(cols.length);
        for (let c = 0; c < cols.length; c++) {
          proj[c] = src[colIdxs[c]];
        }
        nextRows[r] = proj;
      }
      return mkTableFast(cols.slice(), nextIndex, nextRows);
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
    let chartWindowPreviewFn = null;
    let dataSeriesPreviewFn = null;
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
        } else if (elems.length === 2 && elems[0] === '__pyret_chart_preview__' && typeof elems[1] === 'function') {
          chartWindowPreviewFn = elems[1];
        } else if (elems.length === 2 && elems[0] === '__pyret_series_preview__' && typeof elems[1] === 'function') {
          dataSeriesPreviewFn = elems[1];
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
      checkNonNegTol(tol);
      const aZero = jsnums.isRoughnum(a) ? jsnums.toFixnum(a) === 0 : Boolean(jsnums.equals(a, 0, errbacks));
      const bZero = jsnums.isRoughnum(b) ? jsnums.toFixnum(b) === 0 : Boolean(jsnums.equals(b, 0, errbacks));
      if (aZero && bZero) return true;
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
          if (isImageVal(curA) && isImageVal(curB)) {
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
    const dynNodeRequire = (isNodeEnv && typeof module !== 'undefined' && module.require)
      ? module.require.bind(module)
      : null;
    const fetchedImageUrlCache = createStaticRuntime._imgUrlCache || (createStaticRuntime._imgUrlCache = new Map());

    function getVegaLib() {
      const gVega = (typeof globalThis !== 'undefined' && globalThis.vega)
        ? globalThis.vega
        : (typeof window !== 'undefined' && window.vega ? window.vega : null);
      if (gVega && typeof gVega.parse === 'function' && typeof gVega.View === 'function') {
        return gVega;
      }
      if (createStaticRuntime._vegaLib) {
        return createStaticRuntime._vegaLib;
      }
      if (nodeFs && nodePath && dynNodeRequire) {
        const candidates = [];
        try {
          const pkgPath = dynNodeRequire.resolve('vega/package.json');
          candidates.push(nodePath.join(nodePath.dirname(pkgPath), 'build', 'vega.min.js'));
        } catch (_e) {}
        if (typeof __dirname === 'string') {
          candidates.push(nodePath.resolve(__dirname, '..', '..', '..', 'node_modules', 'vega', 'build', 'vega.min.js'));
          candidates.push(nodePath.resolve(__dirname, '..', '..', '..', '..', 'lang', 'node_modules', 'vega', 'build', 'vega.min.js'));
        }
        if (typeof process !== 'undefined' && typeof process.cwd === 'function') {
          candidates.push(nodePath.resolve(process.cwd(), 'node_modules', 'vega', 'build', 'vega.min.js'));
        }
        for (let i = 0; i < candidates.length; i++) {
          if (nodeFs.existsSync(candidates[i])) {
            const src = nodeFs.readFileSync(candidates[i], 'utf8');
            const vegaExports = {};
            new Function('exports', 'module', src)(vegaExports, {});
            if (typeof vegaExports.parse === 'function') {
              createStaticRuntime._vegaLib = vegaExports;
              return vegaExports;
            }
          }
        }
      }
      throw new StaticPyretError('host-io', 'Vega chart library is not available in this environment');
    }

    function getNodeCanvasLib() {
      if (createStaticRuntime._canvasLib !== undefined) {
        return createStaticRuntime._canvasLib;
      }
      if (dynNodeRequire) {
        const candidates = ['canvas'];
        if (nodePath && typeof __dirname === 'string') {
          candidates.push(nodePath.resolve(__dirname, '..', '..', '..', 'node_modules', 'canvas'));
          candidates.push(nodePath.resolve(__dirname, '..', '..', '..', '..', 'lang', 'node_modules', 'canvas'));
        }
        if (nodePath && typeof process !== 'undefined' && typeof process.cwd === 'function') {
          candidates.push(nodePath.resolve(process.cwd(), 'node_modules', 'canvas'));
        }
        for (let i = 0; i < candidates.length; i++) {
          try {
            const loaded = dynNodeRequire(candidates[i]);
            if (loaded && typeof loaded.createCanvas === 'function') {
              createStaticRuntime._canvasLib = loaded;
              return loaded;
            }
          } catch (_e) {}
        }
      }
      createStaticRuntime._canvasLib = null;
      return null;
    }

    function hasCanvas2d() {
      if (typeof document !== 'undefined' && typeof document.createElement === 'function') {
        return true;
      }
      const cLib = getNodeCanvasLib();
      return Boolean(cLib && typeof cLib.createCanvas === 'function');
    }

    function createVegaOffscreenCanvas(w, h) {
      const cw = Math.max(1, Math.ceil(w));
      const ch = Math.max(1, Math.ceil(h));
      if (typeof document !== 'undefined' && typeof document.createElement === 'function') {
        const c = document.createElement('canvas');
        c.width = cw;
        c.height = ch;
        return c;
      }
      const cLib = getNodeCanvasLib();
      if (cLib && typeof cLib.createCanvas === 'function') {
        return cLib.createCanvas(cw, ch);
      }
      throw new StaticPyretError('host-io', 'Canvas rasterizer is not available in this environment');
    }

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

    function mapPyretFontFamilyCss(family) {
      const fl = String(family || '').trim().toLowerCase();
      if (fl === '') return '';
      if (fl === 'roman' || fl === 'serif') return 'serif';
      if (fl === 'modern' || fl === 'monospace') return 'monospace';
      if (fl === 'script' || fl === 'cursive') return 'cursive';
      if (fl === 'decorative' || fl === 'fantasy') return 'fantasy';
      if (fl === 'optimer') return 'Optimer';
      return 'sans-serif';
    }

    function buildPyretCanvasFont(sz, face, family, style, weight) {
      const st = String(style || '').trim();
      const wt = String(weight || '').trim();
      const styleCss = st === 'slant' || st === 'oblique'
        ? 'oblique '
        : (st === 'italic' ? 'italic ' : (st === 'normal' ? 'normal ' : ''));
      const weightCss = wt === 'light' || wt === 'lighter'
        ? 'lighter '
        : (wt === 'bold' ? 'bold ' : 'normal ');
      const faceClean = String(face !== undefined && face !== null ? face : 'Arial').replace(/"/g, '');
      const famCss = mapPyretFontFamilyCss(family);
      return styleCss + weightCss + String(sz) + 'px "' + faceClean + '" ' + (famCss ? (', ' + famCss) : '');
    }

    function floatToExactPyretNum(n) {
      if (!Number.isFinite(n) || n === 0) return 0;
      if (Number.isInteger(n) && n >= FIX_MIN && n <= FIX_MAX) return n;
      return normalizeNum(jsnums.toRational(jsnums.fromFixnum(n), errbacks));
    }

    function measurePyretText(txtVal, szVal, faceVal, familyVal, styleVal, weightVal) {
      const txt = String(txtVal || '');
      const sz = numToFloat(szVal);
      if (!(sz > 0)) {
        return mkTuple([0, 0, 0]);
      }
      if (hasCanvas2d()) {
        let mCtx = createStaticRuntime._measureTextCtx || null;
        if (!mCtx) {
          mCtx = createVegaOffscreenCanvas(1, 1).getContext('2d');
          createStaticRuntime._measureTextCtx = mCtx;
        }
        mCtx.save();
        mCtx.font = buildPyretCanvasFont(sz, faceVal, familyVal, styleVal, weightVal);
        const m = mCtx.measureText(txt);
        mCtx.restore();
        const rawW = typeof m.width === 'number' && Number.isFinite(m.width) ? Math.max(0, m.width) : 0;
        const asc = typeof m.actualBoundingBoxAscent === 'number' && Number.isFinite(m.actualBoundingBoxAscent)
          ? Math.max(0, Math.ceil(m.actualBoundingBoxAscent))
          : (txt === '' ? 0 : Math.ceil(sz * 0.75));
        const desc = typeof m.actualBoundingBoxDescent === 'number' && Number.isFinite(m.actualBoundingBoxDescent)
          ? Math.max(0, Math.ceil(m.actualBoundingBoxDescent))
          : 0;
        return mkTuple([floatToExactPyretNum(rawW), asc + desc, asc]);
      }
      if (txt === '') {
        return mkTuple([0, 0, 0]);
      }
      const fallbackAsc = Math.max(1, Math.round(sz * 0.72));
      const fallbackDesc = Math.round(sz * 0.18);
      const fallbackW = Math.max(1, Math.round(txt.length * sz * 0.55));
      return mkTuple([fallbackW, fallbackAsc + fallbackDesc, fallbackAsc]);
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
        const isSolid = mode !== 'outline';
        const adjust = isSolid ? 0 : 0.5;
        const ew = Math.max(0, w - 2 * adjust);
        const eh = Math.max(0, h - 2 * adjust);
        const aX = adjust;
        const aY = adjust;
        const hB = (ew / 2) * 0.5522848;
        const vB = (eh / 2) * 0.5522848;
        const eX = aX + ew;
        const eY = aY + eh;
        const mX = aX + ew / 2;
        const mY = aY + eh / 2;
        ctx2d.save();
        ctx2d.beginPath();
        ctx2d.moveTo(aX, mY);
        ctx2d.bezierCurveTo(aX, mY - vB, mX - hB, aY, mX, aY);
        ctx2d.bezierCurveTo(mX + hB, aY, eX, mY - vB, eX, mY);
        ctx2d.bezierCurveTo(eX, mY + vB, mX + hB, eY, mX, eY);
        ctx2d.bezierCurveTo(mX - hB, eY, aX, mY + vB, aX, mY);
        ctx2d.closePath();
        if (!isSolid) {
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
        const px = numToFloat(f[2]);
        const py = numToFloat(f[3]);
        const rad = Math.max(0, numToFloat(f[4]));
        const angDeg = numToFloat(f[5]);
        const angRad = ((angDeg % 360) * Math.PI) / 180;
        const mode = String(f[6]);
        const alpha = numToFloat(f[7]);
        const css = colorToCssString(f[8], alpha);
        const isSolid = mode !== 'outline';
        const adjust = isSolid ? 0 : 0.5;
        ctx2d.save();
        ctx2d.beginPath();
        ctx2d.moveTo(px, py);
        ctx2d.arc(px, py, Math.max(0, rad - 2 * adjust), 0, -angRad, true);
        ctx2d.closePath();
        if (!isSolid) {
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
        const ptsPerComp = Math.max(1, Math.round(numToFloat(f[5])));
        const mode = String(f[6]);
        const alpha = numToFloat(f[7]);
        const css = colorToCssString(f[8], alpha);
        if (pts.length === 0) return;
        const isSolid = mode !== 'outline';
        const midX = w / 2;
        const midY = h / 2;
        ctx2d.save();
        for (let start = 0; start < pts.length; start += ptsPerComp) {
          const end = Math.min(pts.length, start + ptsPerComp);
          ctx2d.beginPath();
          for (let i = start; i < end; i++) {
            const pt = pts[i];
            let vx = isTupleVal(pt) ? numToFloat(pt.elems[0]) : 0;
            let vy = isTupleVal(pt) ? numToFloat(pt.elems[1]) : 0;
            if (!isSolid) {
              if (w > 0) vx += vx < midX ? 0.5 : -0.5;
              if (h > 0) vy += vy < midY ? 0.5 : -0.5;
            }
            if (i === start) ctx2d.moveTo(vx, vy);
            else ctx2d.lineTo(vx, vy);
          }
          ctx2d.closePath();
          if (!isSolid) {
            ctx2d.strokeStyle = css;
            ctx2d.lineWidth = 1;
            ctx2d.stroke();
          } else {
            ctx2d.fillStyle = css;
            ctx2d.fill();
          }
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
        ctx2d.closePath();
        ctx2d.stroke();
        ctx2d.restore();
        return;
      }
      if (tag === 'img-text') {
        const base = numToFloat(f[4]);
        const txt = String(f[5]);
        const sz = numToFloat(f[6]);
        if (!(sz > 0)) return;
        const css = colorToCssString(f[7], 1);
        const face = String(f[8]);
        const family = String(f[9]);
        const style = String(f[10]);
        const weight = String(f[11]);
        const underline = Boolean(f[12]);
        ctx2d.save();
        ctx2d.textAlign = 'left';
        ctx2d.textBaseline = 'alphabetic';
        ctx2d.font = buildPyretCanvasFont(sz, face, family, style, weight);
        ctx2d.fillStyle = css;
        ctx2d.fillText(txt, 0, base);
        if (underline) {
          ctx2d.beginPath();
          ctx2d.moveTo(0, base);
          ctx2d.lineTo(w, base);
          ctx2d.closePath();
          ctx2d.strokeStyle = css;
          ctx2d.lineWidth = 1;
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
        const tx = numToFloat(f[5]);
        const ty = numToFloat(f[6]);
        const inner = f[7];
        ctx2d.save();
        ctx2d.translate(tx, ty);
        ctx2d.rotate((-deg * Math.PI) / 180);
        drawImageNodeOnContext(ctx2d, inner, docRef);
        ctx2d.restore();
        return;
      }
      if (tag === 'img-scale') {
        const sx = numToFloat(f[4]);
        const sy = numToFloat(f[5]);
        const inner = f[6];
        ctx2d.save();
        ctx2d.scale(sx, sy);
        if (sx < 0) ctx2d.translate(w / sx, 0);
        if (sy < 0) ctx2d.translate(0, h / sy);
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
        ctx2d.beginPath();
        ctx2d.strokeStyle = 'black';
        ctx2d.lineWidth = 1;
        ctx2d.strokeRect(0, 0, w, h);
        ctx2d.closePath();
        ctx2d.restore();
        return;
      }
      if (tag === 'img-pinhole') {
        const px = numToFloat(f[2]);
        const py = numToFloat(f[3]);
        const drawMark = Boolean(f[5]);
        const inner = f[6];
        ctx2d.save();
        ctx2d.save();
        drawImageNodeOnContext(ctx2d, inner, docRef);
        ctx2d.restore();
        if (drawMark) {
          ctx2d.beginPath();
          ctx2d.strokeStyle = 'black';
          ctx2d.lineWidth = 1.5;
          ctx2d.moveTo(px - 5, py);
          ctx2d.lineTo(px + 5, py);
          ctx2d.moveTo(px, py - 5);
          ctx2d.lineTo(px, py + 5);
          ctx2d.closePath();
          ctx2d.stroke();
          ctx2d.beginPath();
          ctx2d.strokeStyle = 'white';
          ctx2d.lineWidth = 0.75;
          ctx2d.moveTo(px - 5, py);
          ctx2d.lineTo(px + 5, py);
          ctx2d.moveTo(px, py - 5);
          ctx2d.lineTo(px, py + 5);
          ctx2d.closePath();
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
      const cw = Math.max(1, Math.round(dims.w));
      const ch = Math.max(1, Math.round(dims.h));
      if (canvas.width !== cw) canvas.width = cw;
      if (canvas.height !== ch) canvas.height = ch;
      const ctx2d = canvas.getContext('2d');
      ctx2d.clearRect(0, 0, cw, ch);
      const docShim = canvas.ownerDocument || {
        createElement: function() { return createVegaOffscreenCanvas(1, 1); },
      };
      drawImageNodeOnContext(ctx2d, imgVal, docShim);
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
          const inner = f.length >= 8 ? f[7] : f[5];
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
          const modeIdx = f.length >= 9 ? 6 : 5;
          const mode = String(f[modeIdx]);
          const rgba = extractColorRgba(f[modeIdx + 2], numToFloat(f[modeIdx + 1]));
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
      const canCache = Boolean(imgVal && typeof imgVal === 'object' && imgVal.$name !== 'img-bitmap');
      if (canCache && imgVal.$rgbaCache) {
        return imgVal.$rgbaCache;
      }
      const dims = getImageDims(imgVal);
      const rw = Math.max(0, Math.round(dims.w));
      const rh = Math.max(0, Math.round(dims.h));
      if (rw <= 0 || rh <= 0) {
        const emptyRes = { width: rw, height: rh, rgba: new Uint8Array(0) };
        if (canCache) imgVal.$rgbaCache = emptyRes;
        return emptyRes;
      }
      if (hasCanvas2d()) {
        let c = createStaticRuntime._scratchRasterCanvas || null;
        if (!c) {
          c = createVegaOffscreenCanvas(rw, rh);
          createStaticRuntime._scratchRasterCanvas = c;
        }
        renderImageOnCanvas(imgVal, c);
        const d = c.getContext('2d').getImageData(0, 0, rw, rh).data;
        const res = { width: rw, height: rh, rgba: d };
        if (canCache) imgVal.$rgbaCache = res;
        return res;
      }
      const rgba = new Uint8Array(rw * rh * 4);
      rasterizeSwNode(rgba, rw, rh, 0, 0, imgVal);
      const swRes = { width: rw, height: rh, rgba: rgba };
      if (canCache) imgVal.$rgbaCache = swRes;
      return swRes;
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
    let reactorReplayCursor = 0;
    const reactorSessions = new Map();
    const reactorReplaySessions = new Map();
    const scriptedReactorQueue = Array.isArray(opts.reactorEvents) ? opts.reactorEvents.slice() : null;

    function emitReactorEvent(session, rawEvent) {
      if (session && Array.isArray(session.historyLog)) {
        session.historyLog.push(rawEvent);
      }
      return mkTuple(rawEvent);
    }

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
      'num-add': sharedNumOps.numAdd,
      'num-sub': sharedNumOps.numSub,
      'num-mul': sharedNumOps.numMul,
      'num-div': sharedNumOps.numDiv,
      'num-lt': sharedNumOps.numLt,
      'num-le': sharedNumOps.numLe,
      'num-gt': sharedNumOps.numGt,
      'num-ge': sharedNumOps.numGe,
      'num-equal': sharedNumOps.numEqual,
      'num-max': sharedNumOps.numMax,
      'num-min': sharedNumOps.numMin,
      'num-abs': sharedNumOps.numAbs,
      'num-sqr': sharedNumOps.numSqr,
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
        if (typeof s === 'string' && s.charCodeAt(0) !== 126) {
          const m = /^[+-]?(?:\d+\.?\d*|\.\d+)[eE]([+-]?\d+)$/.exec(s.trim());
          if (m) {
            const exp = Math.abs(Number(m[1]));
            if (!Number.isFinite(exp) || exp > 1000000) return false;
          }
        }
        return jsnums.fromString(s, errbacks) !== false;
      },
      'str-parse-num': function(s) {
        if (typeof s === 'string' && s.charCodeAt(0) !== 126) {
          const m = /^[+-]?(?:\d+\.?\d*|\.\d+)[eE]([+-]?\d+)$/.exec(s.trim());
          if (m) {
            const exp = Math.abs(Number(m[1]));
            if (!Number.isFinite(exp) || exp > 1000000) {
              throw new StaticPyretError('domain-error', 'str-parse-num: invalid number string');
            }
          }
        }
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
      'host-image-measure-text': function(txt, sz, face, family, style, weight, _underline) {
        return measurePyretText(txt, sz, face, family, style, weight);
      },
      'host-image-rasterize': function(imgVal) {
        if (isImageVal(imgVal) && imgVal.$name === 'img-bitmap' && imgVal.fields.length >= 5) {
          return mkTuple([imgVal.fields[0], imgVal.fields[1], imgVal.fields[4]]);
        }
        const canCache = Boolean(imgVal && typeof imgVal === 'object' && imgVal.$name !== 'img-bitmap');
        if (canCache && imgVal.$packedRasterTuple) {
          return imgVal.$packedRasterTuple;
        }
        const rast = rasterizeImageToRgba(imgVal);
        if (rast.width <= 0 || rast.height <= 0) {
          const emptyTup = mkTuple([rast.width, rast.height, mkRawArray([])]);
          if (canCache) imgVal.$packedRasterTuple = emptyTup;
          return emptyTup;
        }
        const total = rast.width * rast.height;
        const packed = new Array(total);
        const rgba = rast.rgba;
        for (let i = 0; i < total; i++) {
          const o = i * 4;
          packed[i] = rgba[o] * 16777216 + ((rgba[o + 1] << 16) | (rgba[o + 2] << 8) | rgba[o + 3]);
        }
        const tup = mkTuple([rast.width, rast.height, mkRawArray(packed)]);
        if (canCache) imgVal.$packedRasterTuple = tup;
        return tup;
      },
      'host-image-color-at': function(imgVal, xVal, yVal) {
        const px = Math.floor(numToFloat(xVal));
        const py = Math.floor(numToFloat(yVal));
        if (imgVal && typeof imgVal === 'object' && imgVal.$rgbaCache) {
          const c = imgVal.$rgbaCache;
          if (px < 0 || py < 0 || px >= c.width || py >= c.height) return 0;
          const o = (py * c.width + px) * 4;
          return c.rgba[o] * 16777216 + ((c.rgba[o + 1] << 16) | (c.rgba[o + 2] << 8) | c.rgba[o + 3]);
        }
        if (hasCanvas2d()) {
          let probe = createStaticRuntime._probe1x1 || null;
          if (!probe) {
            const c = createVegaOffscreenCanvas(1, 1);
            probe = {
              canvas: c,
              ctx2d: c.getContext('2d'),
              docShim: c.ownerDocument || {
                createElement: function() { return createVegaOffscreenCanvas(1, 1); },
              },
            };
            createStaticRuntime._probe1x1 = probe;
          }
          const ctx2d = probe.ctx2d;
          ctx2d.save();
          ctx2d.clearRect(0, 0, 1, 1);
          ctx2d.translate(-px, -py);
          drawImageNodeOnContext(ctx2d, imgVal, probe.docShim);
          ctx2d.restore();
          const d = ctx2d.getImageData(0, 0, 1, 1).data;
          return d[0] * 16777216 + ((d[1] << 16) | (d[2] << 8) | d[3]);
        }
        const rast = rasterizeImageToRgba(imgVal);
        if (px < 0 || py < 0 || px >= rast.width || py >= rast.height) return 0;
        const o = (py * rast.width + px) * 4;
        return rast.rgba[o] * 16777216 + ((rast.rgba[o + 1] << 16) | (rast.rgba[o + 2] << 8) | rast.rgba[o + 3]);
      },
      'host-images-difference': function(img1, img2) {
        const d1 = getImageDims(img1);
        const d2 = getImageDims(img2);
        const w1 = Math.round(d1.w);
        const h1 = Math.round(d1.h);
        const w2 = Math.round(d2.w);
        const h2 = Math.round(d2.h);
        if (Math.floor(w1) !== Math.floor(w2) || Math.floor(h1) !== Math.floor(h2)) {
          return mkTuple([
            false,
            'different-size([' + String(w1) + ', ' + String(h1) + '], [' + String(w2) + ', ' + String(h2) + '])',
            0,
          ]);
        }
        if (w1 <= 0 || h1 <= 0) {
          return mkTuple([true, '', jsnums.makeRoughnum(0)]);
        }
        const r1 = rasterizeImageToRgba(img1);
        const r2 = rasterizeImageToRgba(img2);
        if (r1.width !== r2.width || r1.height !== r2.height || r1.rgba.length !== r2.rgba.length) {
          return mkTuple([
            false,
            'different-size-dom([' + String(r1.width) + ', ' + String(r1.height) + '], [' + String(r2.width) + ', ' + String(r2.height) + '])',
            0,
          ]);
        }
        let squares = 0;
        const len = r1.rgba.length;
        for (let i = 0; i < len; i++) {
          const df = r1.rgba[i] - r2.rgba[i];
          squares += df * df;
        }
        const rms = len > 0 ? Math.sqrt(squares / len) : 0;
        return mkTuple([true, '', jsnums.makeRoughnum(rms)]);
      },
      'host-images-equal': function(img1, img2) {
        if (!isImageVal(img1) || !isImageVal(img2)) return false;
        if (!img1.$singleton && !img2.$singleton && img1.$id === img2.$id) return true;
        const r1 = rasterizeImageToRgba(img1);
        const r2 = rasterizeImageToRgba(img2);
        if (r1.width !== r2.width || r1.height !== r2.height || r1.rgba.length !== r2.rgba.length) return false;
        for (let i = 0; i < r1.rgba.length; i++) {
          if (r1.rgba[i] !== r2.rgba[i]) return false;
        }
        return true;
      },
      'host-reactor-open': function(title, initView) {
        const modalSuppressed =
          typeof opts.suppressInteractiveModal === 'function' && Boolean(opts.suppressInteractiveModal());
        const slotIdx = reactorReplayCursor++;
        if (modalSuppressed) {
          const replayId = -(slotIdx + 1);
          const recorded = Array.isArray(opts.reactorHistory) && Array.isArray(opts.reactorHistory[slotIdx])
            ? opts.reactorHistory[slotIdx]
            : [];
          reactorReplaySessions.set(replayId, { events: recorded, idx: 0 });
          return replayId;
        }
        const historyLog = [];
        if (Array.isArray(opts.reactorHistory)) {
          opts.reactorHistory[slotIdx] = historyLog;
        }
        const id = nextReactorId++;
        const session = {
          id: id,
          title: String(title || 'pyret-reactor'),
          historyLog: historyLog,
          queue: [],
          wake: null,
          widget: null,
          jqDialog: null,
          canvas: null,
          statePre: null,
          detachListeners: null,
          closed: false,
          frameCount: 0,
        };
        const renderSessionView = function(viewVal) {
          const isRawState =
            isTupleVal(viewVal) && viewVal.elems.length === 2 && viewVal.elems[0] === '__pyret_raw_state__';
          if (isRawState) {
            if (session.canvas) session.canvas.style.display = 'none';
            if (session.statePre) {
              session.statePre.style.display = 'block';
              session.statePre.textContent = formatValueSync(viewVal.elems[1], true, [], false);
            }
          } else {
            if (session.statePre) session.statePre.style.display = 'none';
            if (session.canvas) {
              session.canvas.style.display = 'block';
              renderImageOnCanvas(viewVal, session.canvas);
            }
          }
        };
        session.renderView = renderSessionView;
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
          const statePre = doc.createElement('pre');
          statePre.className = 'reactor-state-view replTextOutput';
          statePre.style.display = 'none';
          statePre.style.margin = '8px';
          statePre.style.minWidth = '160px';
          statePre.style.minHeight = '40px';
          statePre.tabIndex = 0;

          const pushEvent = function(rawEv) {
            if (session.closed) return;
            if (session.wake) {
              const w = session.wake;
              session.wake = null;
              w(rawEv);
            } else {
              session.queue.push(rawEv);
            }
          };
          const triggerCloseStop = function() {
            if (session.closed) return;
            const wakeFn = session.wake;
            session.wake = null;
            cleanupReactorSession(session, true);
            if (wakeFn) {
              wakeFn(['stop', '', 0, 0]);
            } else {
              session.queue.push(['stop', '', 0, 0]);
            }
          };

          if (hasJqDialog) {
            widget.appendChild(canvas);
            widget.appendChild(statePre);
            target.appendChild(widget);
            session.widget = widget;
            session.canvas = canvas;
            session.statePre = statePre;
            renderSessionView(initView);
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
            const focusEl = canvas.style.display === 'none' ? statePre : canvas;
            try { focusEl.focus({ preventScroll: true }); } catch (_e) { try { focusEl.focus(); } catch (_e2) {} }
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
            widget.appendChild(statePre);
            target.appendChild(widget);
            target.scrollTop = target.scrollHeight;
            session.widget = widget;
            session.canvas = canvas;
            session.statePre = statePre;
            renderSessionView(initView);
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
              pushEvent(['keypress', k, 0, 0]);
            }
          };
          const onKeyUp = function(ev) {
            if (session.closed) return;
            const k = normalizePyretKey(ev);
            if (k === 'escape' && session.jqDialog) {
              return;
            }
            if (k) {
              pushEvent(['keyup', k, 0, 0]);
            }
          };
          const mouseListener = function(kindName) {
            return function(ev) {
              const rect = canvas.getBoundingClientRect();
              const mx = Math.round(ev.clientX - rect.left);
              const my = Math.round(ev.clientY - rect.top);
              pushEvent(['mouse', kindName, mx, my]);
            };
          };
          const onMove = mouseListener('move');
          const onDown = mouseListener('button-down');
          const onUp = mouseListener('button-up');
          if (win) {
            win.addEventListener('keydown', onKeyDown);
            win.addEventListener('keyup', onKeyUp);
          }
          canvas.addEventListener('mousemove', onMove);
          canvas.addEventListener('mousedown', onDown);
          canvas.addEventListener('mouseup', onUp);
          session.detachListeners = function() {
            if (win) {
              win.removeEventListener('keydown', onKeyDown);
              win.removeEventListener('keyup', onKeyUp);
            }
            canvas.removeEventListener('mousemove', onMove);
            canvas.removeEventListener('mousedown', onDown);
            canvas.removeEventListener('mouseup', onUp);
          };
        }
        reactorSessions.set(id, session);
        return id;
      },
      'host-reactor-step': function(idVal, viewVal, secPerTick, isStopped, closeWhenStop) {
        const id = jsnums.toFixnum(idVal, errbacks);
        if (id < 0) {
          const slot = reactorReplaySessions.get(id);
          if (!slot || isStopped || slot.idx >= slot.events.length) {
            return mkTuple(['stop', '', 0, 0]);
          }
          return mkTuple(slot.events[slot.idx++]);
        }
        const modalSuppressed =
          typeof opts.suppressInteractiveModal === 'function' && Boolean(opts.suppressInteractiveModal());
        if (modalSuppressed) {
          return mkTuple(['stop', '', 0, 0]);
        }
        const session = reactorSessions.get(id);
        if (!session) {
          return mkTuple(['stop', '', 0, 0]);
        }
        if (typeof session.renderView === 'function') {
          session.renderView(viewVal);
        } else if (session.canvas) {
          renderImageOnCanvas(viewVal, session.canvas);
        }
        session.frameCount++;
        if (isStopped) {
          cleanupReactorSession(session, Boolean(closeWhenStop));
          return emitReactorEvent(session, ['stop', '', 0, 0]);
        }
        if (scriptedReactorQueue !== null) {
          return rt.pauseStack(function(restarter) {
            const timer = setTimeout(function() {
              if (scriptedReactorQueue.length === 0) {
                cleanupReactorSession(session, Boolean(closeWhenStop));
                restarter.resume(emitReactorEvent(session, ['stop', '', 0, 0]));
                return;
              }
              const nextEv = scriptedReactorQueue.shift();
              if (nextEv === 'tick') {
                restarter.resume(emitReactorEvent(session, ['tick', '', 0, 0]));
              } else if (nextEv === 'stop') {
                cleanupReactorSession(session, Boolean(closeWhenStop));
                restarter.resume(emitReactorEvent(session, ['stop', '', 0, 0]));
              } else if (Array.isArray(nextEv) && nextEv[0] === 'keypress') {
                restarter.resume(emitReactorEvent(session, ['keypress', String(nextEv[1] || ''), 0, 0]));
              } else if (Array.isArray(nextEv) && nextEv[0] === 'keyup') {
                restarter.resume(emitReactorEvent(session, ['keyup', String(nextEv[1] || ''), 0, 0]));
              } else if (Array.isArray(nextEv) && nextEv[0] === 'mouse') {
                restarter.resume(emitReactorEvent(session, ['mouse', String(nextEv[3] || 'move'), Number(nextEv[1] || 0), Number(nextEv[2] || 0)]));
              } else {
                restarter.resume(emitReactorEvent(session, ['tick', '', 0, 0]));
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
              restarter.resume(emitReactorEvent(session, queued));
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
          session.wake = function(rawEv) {
            if (timer !== null) clearTimeout(timer);
            session.wake = null;
            restarter.resume(emitReactorEvent(session, rawEv));
          };
          timer = setTimeout(function() {
            session.wake = null;
            restarter.resume(emitReactorEvent(session, ['tick', '', 0, 0]));
          }, delayMs);
          restarter.onCancel(function() {
            if (timer !== null) clearTimeout(timer);
            session.wake = null;
            cleanupReactorSession(session, false);
          });
        });
      },
      'host-chart-spec': function(reqVal) {
        const built = buildVegaChartFromRequest(reqVal);
        return stringifyVegaSpecClean(built.spec);
      },
      'host-chart-image': function(reqVal) {
        const built = buildVegaChartFromRequest(reqVal);
        const rendered = renderVegaSpecToPackedTupleSync(built.spec, built.width, built.height);
        return rendered.tuple;
      },
      'host-chart-display': function(reqVal) {
        const built = buildVegaChartFromRequest(reqVal);
        const target = opts.outputContainer || (typeof document !== 'undefined' ? document.getElementById('output') : null);
        const modalSuppressed = typeof opts.suppressInteractiveModal === 'function'
          ? Boolean(opts.suppressInteractiveModal())
          : Boolean(target && target.isConnected === false);
        if (!modalSuppressed && target && target.ownerDocument && !hasVirtualFs) {
          const doc = target.ownerDocument;
          const win = doc.defaultView || (typeof window !== 'undefined' ? window : null);
          const hasJqDialog = Boolean(win && win.$ && win.$.fn && typeof win.$.fn.dialog === 'function');
          if (hasJqDialog && rt.inAsyncRun) {
            return rt.pauseStack(function(restarter) {
              openInteractiveVegaModal(built, target, doc, win, restarter);
            });
          }
          const rendered = renderVegaSpecToPackedTupleSync(built.spec, built.width, built.height);
          rendered.canvas.className = 'pyret-image-canvas';
          target.appendChild(rendered.canvas);
          target.scrollTop = target.scrollHeight;
          return rendered.tuple;
        }
        const rendered = renderVegaSpecToPackedTupleSync(built.spec, built.width, built.height);
        return rendered.tuple;
      },
    };

    const VEGA_DEFAULT_COLORS = [
      '#3366cc', '#dc3912', '#ff9900', '#109618', '#990099',
      '#0099c6', '#dd4477', '#66aa00', '#b82e2e', '#316395',
      '#994499', '#22aa99', '#aaaa11', '#6633cc', '#e67300',
      '#8b0707', '#651067', '#329262', '#5574a6', '#3b3eac',
      '#b77322', '#16d620', '#b91383', '#f4359e', '#9c5935',
      '#a9c413', '#2a778d', '#668d1c', '#bea413', '#0c5922', '#743411',
    ];

    const VEGA_FONT_CONFIG = {
      signals: [
        { name: 'fontSizeScale', value: 14 },
        { name: 'titleText', value: '' },
      ],
      mark: { fontSize: { signal: 'fontSizeScale' } },
      text: { fontSize: { signal: 'fontSizeScale' } },
      title: { fontSize: { signal: '1.2 * fontSizeScale' } },
      axis: {
        labelFontSize: { signal: 'fontSizeScale' },
        titleFontSize: { signal: 'fontSizeScale' },
      },
      legend: { labelFontSize: { signal: 'fontSizeScale' } },
    };

    const VEGA_DIMENSIONS = {
      vertical: {
        primary: { dir: 'x', range: 'width', type: 'band', axes: 'bottom' },
        secondary: { dir: 'y', range: 'height', type: 'linear', axes: 'left' },
        images: { anchorProp: 'baseline', anchor: 'bottom' },
        pointers: { rangeIndex: 1, offsetDir: 'dx', offsetValue: 10, align: 'left', baseline: 'middle' },
        annotations: { align: 'center', baseline: 'top', offset: 5 },
      },
      horizontal: {
        primary: { dir: 'y', range: 'height', type: 'band', axes: 'left' },
        secondary: { dir: 'x', range: 'width', type: 'linear', axes: 'bottom' },
        images: { anchorProp: 'align', anchor: 'right' },
        pointers: { rangeIndex: 0, offsetDir: 'dy', offsetValue: -5, align: 'center', baseline: 'bottom' },
        annotations: { align: 'right', baseline: 'middle', offset: -5 },
      },
    };

    let vegaModalZIndex = 15000;

    function chartRecGet(rec, key) {
      if (isRecordVal(rec)) {
        return rec.dict[key];
      }
      if (rec && typeof rec === 'object') {
        return rec[key];
      }
      return undefined;
    }

    function chartOptUnwrap(optVal, defVal) {
      if (isAdtVal(optVal)) {
        if (optVal.$name === 'some' && optVal.fields.length === 1) {
          return optVal.fields[0];
        }
        return defVal;
      }
      return (optVal === undefined || optVal === null) ? defVal : optVal;
    }

    function chartOptNum(optVal, defVal) {
      const v = chartOptUnwrap(optVal, undefined);
      return v === undefined ? defVal : numToFloat(v);
    }

    function colorAdtToHex(cVal) {
      const rgba = extractColorRgba(cVal);
      return (
        '#' +
        ('0' + rgba[0].toString(16)).slice(-2) +
        ('0' + rgba[1].toString(16)).slice(-2) +
        ('0' + rgba[2].toString(16)).slice(-2)
      );
    }

    function chartOptColor(optVal, defColor) {
      const v = chartOptUnwrap(optVal, undefined);
      return v === undefined ? defColor : colorAdtToHex(v);
    }

    function chartOptColorList(optVal) {
      const v = chartOptUnwrap(optVal, undefined);
      if (v === undefined) return [];
      return pyretListToJsArray(v).map(colorAdtToHex);
    }

    function chartAxisScaleType(atVal) {
      if (isAdtVal(atVal)) {
        if (atVal.$name === 'at-power') {
          return { type: 'pow', exponent: numToFloat(atVal.fields[0]) };
        }
        if (atVal.$name === 'at-log') {
          return { type: 'log', base: numToFloat(atVal.fields[0]) };
        }
        if (atVal.$name === 'at-symlog') {
          return { type: 'symlog', constant: numToFloat(atVal.fields[0]) };
        }
      }
      return { type: 'linear' };
    }

    function chartImageOptInfo(optImg) {
      const imgVal = chartOptUnwrap(optImg, undefined);
      if (imgVal === undefined || !isImageVal(imgVal)) return null;
      const dims = getImageDims(imgVal);
      const w = Math.max(1, dims.w);
      const h = Math.max(1, dims.h);
      const px = imgVal.fields && imgVal.fields.length >= 4 ? numToFloat(imgVal.fields[2]) : (w / 2);
      const py = imgVal.fields && imgVal.fields.length >= 4 ? numToFloat(imgVal.fields[3]) : (h / 2);
      const canv = createVegaOffscreenCanvas(w, h);
      renderImageOnCanvas(imgVal, canv);
      canv.ariaText = '<image>';
      return {
        canvas: canv,
        width: w,
        height: h,
        offsetX: px / w,
        offsetY: py / h,
      };
    }

    function parseChartWindowOptions(wRec) {
      const width = Math.max(1, Math.round(numToFloat(chartRecGet(wRec, 'width'))));
      const height = Math.max(1, Math.round(numToFloat(chartRecGet(wRec, 'height'))));
      return {
        title: String(chartRecGet(wRec, 'title') || ''),
        width: width,
        height: height,
        backgroundColor: chartOptColor(chartRecGet(wRec, 'backgroundColor'), 'transparent'),
        borderSize: numToFloat(chartRecGet(wRec, 'borderSize') || 0),
        borderColor: chartOptColor(chartRecGet(wRec, 'borderColor'), undefined),
        'x-axis': String(chartRecGet(wRec, 'x-axis') || ''),
        'y-axis': String(chartRecGet(wRec, 'y-axis') || ''),
        'x-axis-type': chartAxisScaleType(chartRecGet(wRec, 'x-axis-type')),
        'y-axis-type': chartAxisScaleType(chartRecGet(wRec, 'y-axis-type')),
        'x-min': chartOptNum(chartRecGet(wRec, 'x-min'), undefined),
        'x-max': chartOptNum(chartRecGet(wRec, 'x-max'), undefined),
        'y-min': chartOptNum(chartRecGet(wRec, 'y-min'), undefined),
        'y-max': chartOptNum(chartRecGet(wRec, 'y-max'), undefined),
        min: chartOptNum(chartRecGet(wRec, 'min'), undefined),
        max: chartOptNum(chartRecGet(wRec, 'max'), undefined),
        'num-bins': chartOptNum(chartRecGet(wRec, 'num-bins'), undefined),
        'num-samples': Math.max(2, Math.round(numToFloat(chartRecGet(wRec, 'num-samples') || 1000))),
        'show-grid-lines': Boolean(chartRecGet(wRec, 'show-grid-lines')),
        'show-minor-grid-lines': Boolean(chartRecGet(wRec, 'show-minor-grid-lines')),
        gridlineColor: chartOptColor(chartRecGet(wRec, 'gridlineColor'), undefined),
        gridlineMinspacing: chartOptNum(chartRecGet(wRec, 'gridlineMinspacing'), undefined),
        minorGridlineColor: chartOptColor(chartRecGet(wRec, 'minorGridlineColor'), undefined),
        minorGridlineMinspacing: numToFloat(chartRecGet(wRec, 'minorGridlineMinspacing') || 10),
        multiple: Boolean(chartRecGet(wRec, 'multiple')),
      };
    }

    function vegaPrepareAxisForOffsets(axis, signals) {
      signals.push({ name: 'xAxisLabelCycleSize', value: 0 });
      const prevTitle = axis.encode && axis.encode.title ? axis.encode.title : {};
      const prevTitleUpd = prevTitle.update || {};
      const prevLabels = axis.encode && axis.encode.labels ? axis.encode.labels : {};
      const prevLabelsUpd = prevLabels.update || {};
      axis.encode = Object.assign({}, axis.encode || {}, {
        title: Object.assign({}, prevTitle, {
          update: Object.assign({}, prevTitleUpd, {
            titleY: { signal: 'xAxisLabelCycleSize * 20 + 5' },
          }),
        }),
        labels: Object.assign({ name: 'xAxisLabels' }, prevLabels, {
          update: Object.assign({}, prevLabelsUpd, {
            dy: { signal: '(datum.tickIndex % xAxisLabelCycleSize) * 20 + 5' },
          }),
        }),
      });
    }

    function vegaChooseBarColor(colorsList, defaultColor, seriesIndex, itemIndex, numSeries) {
      const relevantIndex = numSeries === 1 ? itemIndex : seriesIndex;
      if (relevantIndex < colorsList.length) return colorsList[relevantIndex];
      if (defaultColor) return defaultColor;
      return seriesIndex;
    }

    function parseBarAxisData(dRec) {
      const ad = chartOptUnwrap(chartRecGet(dRec, 'axisdata'), undefined);
      if (ad === undefined) return undefined;
      const ticks = pyretListToJsArray(chartRecGet(ad, 'ticks')).map(function(p) {
        return {
          value: numToFloat(chartRecGet(p, 'value')),
          label: String(chartRecGet(p, 'label') || ''),
        };
      });
      return {
        domainMax: numToFloat(chartRecGet(ad, 'axisTop')),
        domainMin: numToFloat(chartRecGet(ad, 'axisBottom')),
        domainRaw: ticks.map(function(p) { return p.value; }),
        labels: ticks.map(function(p) { return p.label; }),
      };
    }

    function parsePointersList(dRec) {
      const ps = chartOptUnwrap(chartRecGet(dRec, 'pointers'), undefined);
      if (ps === undefined) return [];
      return pyretListToJsArray(ps).map(function(p) {
        return {
          value: numToFloat(chartRecGet(p, 'value')),
          label: String(chartRecGet(p, 'label') || ''),
        };
      });
    }

    function addVegaBarPointers(dRec, horizontal, primaryScale, data, marks) {
      const axesConfig = VEGA_DIMENSIONS[horizontal ? 'horizontal' : 'vertical'];
      data.push({
        name: 'pointers',
        values: parsePointersList(dRec),
        transform: [{ type: 'filter', expr: 'inrange(datum.value, domain("secondary"))' }],
      });
      const pointerColor = chartOptColor(chartRecGet(dRec, 'pointer-color'), 'black');
      const r1 = {};
      r1[axesConfig.secondary.dir] = { scale: 'secondary', field: 'value' };
      r1[axesConfig.secondary.dir + '2'] = { scale: 'secondary', field: 'value' };
      r1[axesConfig.primary.dir] = { signal: "range('" + primaryScale + "')[0]" };
      r1[axesConfig.primary.dir + '2'] = { signal: "range('" + primaryScale + "')[1]" };
      r1.stroke = { value: pointerColor };
      r1.strokeWidth = { value: 1 };
      r1.opacity = { value: 1 };
      const r2 = {};
      r2[axesConfig.secondary.dir] = { scale: 'secondary', field: 'value' };
      r2[axesConfig.primary.dir] = { signal: "range('" + primaryScale + "')[" + axesConfig.pointers.rangeIndex + ']' };
      r2[axesConfig.pointers.offsetDir] = { value: axesConfig.pointers.offsetValue };
      r2.align = { value: axesConfig.pointers.align };
      r2.baseline = { value: axesConfig.pointers.baseline };
      r2.text = { field: 'label' };
      r2.fill = { value: pointerColor };
      marks.push(
        { type: 'rule', from: { data: 'pointers' }, encode: { enter: r1 } },
        { type: 'text', from: { data: 'pointers' }, encode: { enter: r2 } }
      );
    }

    function addVegaBarAnnotations(horizontal, tableSource, primaryField, primaryScale, data, marks) {
      const axesConfig = VEGA_DIMENSIONS[horizontal ? 'horizontal' : 'vertical'];
      data.push({
        name: 'annotations',
        source: tableSource,
        transform: [{ type: 'filter', expr: 'isValid(datum.annotation)' }],
      });
      const textOffset = horizontal
        ? { signal: 'bandwidth("primary") * (1 + (datum.series % 2)) / 3' }
        : { scale: primaryScale, band: 0.5 };
      const enter = {};
      enter[axesConfig.secondary.dir] = {
        signal: 'max(datum.value0, datum.value1)',
        scale: 'secondary',
        offset: axesConfig.annotations.offset,
      };
      enter[axesConfig.primary.dir] = { scale: primaryScale, field: primaryField, offset: textOffset };
      enter.fill = [
        {
          test: 'contrast("white", scale("color", datum.series)) > contrast("black", scale("color", datum.series))',
          value: 'white',
        },
        { value: 'black' },
      ];
      enter.align = { value: axesConfig.annotations.align };
      enter.baseline = { value: axesConfig.annotations.baseline };
      enter.text = { field: 'annotation' };
      marks.push({ type: 'text', from: { data: 'annotations' }, encode: { enter: enter } });
    }

    function addVegaBarIntervals(dRec, horizontal, tableSource, primaryField, primaryScale, data, marks) {
      const axesConfig = VEGA_DIMENSIONS[horizontal ? 'horizontal' : 'vertical'];
      const intervalColor = chartOptColor(chartRecGet(dRec, 'default-interval-color'), 'black');
      data.push(
        {
          name: 'intervals',
          source: tableSource,
          transform: [
            { type: 'filter', expr: 'isArray(datum.intervals)' },
            { type: 'formula', as: 'intervalExtent', expr: 'extent(datum.intervals)' },
          ],
        },
        {
          name: 'intervalTicks',
          source: 'intervals',
          transform: [{ type: 'flatten', fields: ['intervals'], as: ['intervalTick'] }],
        }
      );
      const fromBottom = { scale: 'secondary', field: 'value0', offset: { scale: 'secondary', value: 0, mult: -1 } };
      const e1 = { interactive: false, stroke: { value: intervalColor }, strokeWidth: { value: 1 }, opacity: { value: 1 } };
      e1[axesConfig.secondary.dir] = { scale: 'secondary', field: 'intervalExtent[0]', offset: fromBottom };
      e1[axesConfig.secondary.dir + '2'] = { scale: 'secondary', field: 'intervalExtent[1]', offset: fromBottom };
      e1[axesConfig.primary.dir] = { scale: primaryScale, field: primaryField, offset: { scale: primaryScale, band: 0.5 } };
      e1[axesConfig.primary.dir + '2'] = { scale: primaryScale, field: primaryField, offset: { scale: primaryScale, band: 0.5 } };
      const e2 = { interactive: false, stroke: { value: intervalColor }, strokeWidth: { value: 1 }, opacity: { value: 1 } };
      e2[axesConfig.secondary.dir] = { scale: 'secondary', field: 'intervalTick', offset: fromBottom };
      e2[axesConfig.primary.dir] = {
        scale: primaryScale,
        field: primaryField,
        offset: {
          scale: primaryScale,
          band: 0.5,
          offset: { signal: "-0.5 * min(bandwidth('" + primaryScale + "'), 10)" },
        },
      };
      e2[axesConfig.primary.dir + '2'] = {
        scale: primaryScale,
        field: primaryField,
        offset: {
          scale: primaryScale,
          band: 0.5,
          offset: { signal: "0.5 * min(bandwidth('" + primaryScale + "'), 10)" },
        },
      };
      marks.push(
        { type: 'rule', from: { data: 'intervals' }, encode: { enter: e1 } },
        { type: 'rule', from: { data: 'intervalTicks' }, encode: { enter: e2 } }
      );
    }

    function appendBarMark(horizontal, marksSource, heightField, primaryScale, tooltip, marks) {
      const axesConfig = VEGA_DIMENSIONS[horizontal ? 'horizontal' : 'vertical'];
      const enter = {
        fill: [
          { test: 'isValid(datum.image)', value: 'transparent' },
          { test: 'isValid(datum.color)', field: 'color' },
          { scale: 'color', field: 'series' },
        ],
        tooltip: tooltip,
        strokeWidth: { value: 2 },
        stroke: [
          {
            test: 'contrast("white", scale("color", datum.series)) > contrast("black", scale("color", datum.series))',
            value: 'white',
          },
          { value: 'black' },
        ],
      };
      enter[axesConfig.primary.dir] = { scale: primaryScale, field: heightField };
      enter[axesConfig.primary.range] = { scale: primaryScale, band: 1, offset: -1 };
      enter[axesConfig.secondary.dir] = { scale: 'secondary', field: 'value0' };
      enter[axesConfig.secondary.dir + '2'] = { scale: 'secondary', field: 'value1' };
      marks.push({
        type: 'rect',
        name: 'bars',
        from: { data: marksSource },
        encode: {
          enter: enter,
          update: { strokeOpacity: { signal: 'hoveredSeries == datum.series ? 1 : 0' } },
          hover: { strokeOpacity: { value: 1 } },
        },
      });
    }

    function buildPieChartSpec(wOpts, dRec) {
      const rows = pyretListToJsArray(chartRecGet(dRec, 'rows'));
      const colorsList = chartOptColorList(chartRecGet(dRec, 'colors'));
      const piehole = numToFloat(chartRecGet(dRec, 'piehole') || 0);
      const startingAngle = numToFloat(chartRecGet(dRec, 'startingAngle') || 0);
      const collapseThreshold = numToFloat(chartRecGet(dRec, 'collapseThreshold') || 0);
      const COLLAPSED_ID = -1;
      const scales = [
        {
          name: 'color',
          type: 'ordinal',
          domain: { data: 'largeEnough', field: 'id' },
          range: colorsList.concat(VEGA_DEFAULT_COLORS),
        },
        {
          name: 'sortedColor',
          type: 'ordinal',
          domain: { data: 'table', field: 'id' },
          range: { data: 'table', field: 'color' },
        },
        {
          name: 'legends',
          type: 'ordinal',
          domain: [COLLAPSED_ID].concat(rows.map(function(_r, idx) { return idx; })),
          range: ['Other'].concat(rows.map(function(r) { return String(chartRecGet(r, 'label') || ''); })),
        },
      ];
      const signals = [
        { name: 'centerX', update: 'width / 2' },
        { name: 'centerY', update: 'height / 2' },
        { name: 'outerRadius', update: 'min(width / 2, height / 2)' },
        { name: 'innerRadius', update: 'outerRadius * ' + String(piehole) },
        { name: 'cornerRadius', update: '0' },
        { name: 'startAngle', update: '0' },
        { name: 'endAngle', update: String(2 * Math.PI) },
        { name: 'padAngle', update: '0' },
        { name: 'rotation', update: String((startingAngle * Math.PI) / 180) },
        { name: 'collapseThreshold', update: String(collapseThreshold) },
        {
          name: 'hoveredId',
          update: 'null',
          on: [
            {
              events: [
                { markname: 'legend-labels', type: 'mouseover' },
                { markname: 'legend-symbols', type: 'mouseover' },
              ],
              force: true,
              update: 'datum.value',
            },
            {
              events: [
                { markname: 'legend-labels', type: 'mouseout' },
                { markname: 'legend-symbols', type: 'mouseout' },
              ],
              force: true,
              update: 'null',
            },
          ],
        },
      ];
      const rawValues = rows.map(function(r, idx) {
        const imgInfo = chartImageOptInfo(chartRecGet(r, 'image'));
        return {
          id: idx,
          label: String(chartRecGet(r, 'label') || ''),
          value: numToFloat(chartRecGet(r, 'value')),
          offset: numToFloat(chartRecGet(r, 'offset') || 0),
          image: imgInfo ? imgInfo.canvas : undefined,
        };
      });
      const data = [
        {
          name: 'rawTable',
          values: rawValues,
          transform: [{ type: 'joinaggregate', ops: ['sum'], fields: ['value'], as: ['total'] }],
        },
        {
          name: 'largeEnough',
          source: 'rawTable',
          transform: [{ type: 'filter', expr: 'datum.value >= (collapseThreshold * datum.total)' }],
        },
        {
          name: 'collapsed',
          source: 'rawTable',
          transform: [
            { type: 'filter', expr: 'datum.value < (collapseThreshold * datum.total)' },
            { type: 'aggregate', ops: ['sum', 'min'], fields: ['value', 'total'], as: ['value', 'total'] },
            { type: 'formula', as: 'label', expr: '"Other"' },
            { type: 'formula', as: 'id', expr: '-1' },
            { type: 'formula', as: 'offset', expr: '0' },
          ],
        },
        {
          name: 'table',
          source: ['largeEnough', 'collapsed'],
          transform: [
            {
              type: 'pie',
              field: 'value',
              startAngle: { signal: 'startAngle' },
              endAngle: { signal: 'endAngle' },
            },
            {
              type: 'formula',
              as: 'color',
              expr: "datum.id == -1 ? 'gray' : scale('color', datum.id)",
            },
            { type: 'formula', as: 'startAngle', expr: 'datum.startAngle + rotation' },
            { type: 'formula', as: 'endAngle', expr: 'datum.endAngle + rotation' },
            { type: 'formula', as: 'midAngle', expr: '(datum.startAngle + datum.endAngle) / 2' },
            { type: 'formula', as: 'offsetX', expr: 'datum.offset * sin(datum.midAngle)' },
            { type: 'formula', as: 'offsetY', expr: 'datum.offset * cos(datum.midAngle)' },
            { type: 'formula', as: 'textX', expr: '(datum.offset + 0.9 * outerRadius) * sin(datum.midAngle)' },
            { type: 'formula', as: 'textY', expr: '(datum.offset + 0.9 * outerRadius) * cos(datum.midAngle)' },
            { type: 'formula', as: 'imgX', expr: '(datum.offset * outerRadius + 0.55 * outerRadius) * sin(datum.midAngle)' },
            { type: 'formula', as: 'imgY', expr: '(datum.offset * outerRadius + 0.55 * outerRadius) * cos(datum.midAngle)' },
          ],
        },
        {
          name: 'pieImages',
          source: 'table',
          transform: [{ type: 'filter', expr: 'isValid(datum.image)' }],
        },
      ];
      const tooltip = {
        signal: '{ title: datum.label, Value: datum.value + " (" + format(datum.value / datum.total, ".2%") + ")" }',
      };
      const marks = [
        {
          type: 'arc',
          name: 'arcs',
          from: { data: 'table' },
          encode: {
            enter: {
              fill: { field: 'color' },
              strokeWidth: { value: 2 },
              stroke: [
                { test: 'contrast("white", datum.color) > contrast("black", datum.color)', value: 'white' },
                { value: 'black' },
              ],
            },
            update: {
              id: { signal: 'datum.id' },
              x: { signal: 'centerX + (datum.offsetX * outerRadius)' },
              y: { signal: 'centerY - (datum.offsetY * outerRadius)' },
              startAngle: { field: 'startAngle' },
              endAngle: { field: 'endAngle' },
              padAngle: { signal: 'padAngle' },
              innerRadius: { signal: 'innerRadius' },
              outerRadius: { signal: 'outerRadius' },
              cornerRadius: { signal: 'cornerRadius' },
              strokeOpacity: { signal: 'hoveredId == datum.id ? 1 : 0' },
              tooltip: tooltip,
            },
            hover: { strokeOpacity: { value: 1 } },
          },
        },
        {
          type: 'image',
          from: { data: 'pieImages' },
          encode: {
            enter: {
              image: { field: 'image' },
              align: { value: 'center' },
              baseline: { value: 'middle' },
              tooltip: tooltip,
            },
            update: {
              xc: { signal: 'centerX + datum.imgX' },
              yc: { signal: 'centerY - datum.imgY' },
            },
          },
        },
        {
          type: 'text',
          from: { data: 'table' },
          encode: {
            update: {
              fill: [
                { test: 'contrast("white", datum.color) > contrast("black", datum.color)', value: 'white' },
                { value: 'black' },
              ],
              text: { signal: 'format(datum.value / datum.total, ".2%")' },
              xc: { signal: 'centerX + datum.textX' },
              yc: { signal: 'centerY - datum.textY' },
              align: { value: 'center' },
              baseline: { value: 'middle' },
            },
          },
        },
      ];
      const legends = [
        {
          type: 'symbol',
          fill: 'sortedColor',
          symbolType: 'square',
          encode: {
            labels: {
              name: 'legend-labels',
              interactive: true,
              update: { text: { scale: 'legends', field: 'value' }, cursor: { value: 'pointer' } },
            },
            symbols: {
              name: 'legend-symbols',
              interactive: true,
              update: { cursor: { value: 'pointer' } },
            },
          },
        },
      ];
      return {
        $schema: 'https://vega.github.io/schema/vega/v6.json',
        description: wOpts.title,
        title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
        width: wOpts.width,
        height: wOpts.height,
        padding: 0,
        autosize: 'fit',
        background: wOpts.backgroundColor,
        data: data,
        signals: signals,
        scales: scales,
        marks: marks,
        legends: legends,
        config: VEGA_FONT_CONFIG,
      };
    }

    function buildBarChartSpec(wOpts, dRec) {
      const horizontal = Boolean(chartRecGet(dRec, 'horizontal'));
      const axesConfig = VEGA_DIMENSIONS[horizontal ? 'horizontal' : 'vertical'];
      const axis = parseBarAxisData(dRec);
      const bandwidth = numToFloat(chartRecGet(dRec, 'bandwidth') || 0.8);
      const colorsList = chartOptColorList(chartRecGet(dRec, 'colors'));
      const defaultColor = chartOptColor(chartRecGet(dRec, 'color'), '');
      const rows = pyretListToJsArray(chartRecGet(dRec, 'rows'));
      const dataValues = rows.map(function(r, idx) {
        const rawVal = numToFloat(chartRecGet(r, 'value'));
        const imgInfo = chartImageOptInfo(chartRecGet(r, 'image'));
        const ann = chartOptUnwrap(chartRecGet(r, 'annotation'), undefined);
        let rawInts = [];
        if (Boolean(chartRecGet(r, 'has-error-pair'))) {
          const ep = pyretListToJsArray(chartRecGet(r, 'error-pair')).map(numToFloat);
          if (ep.length !== 2) {
            throw new StaticPyretError('user-raise', 'error-bars: on row ' + idx + ', 2 intervals must be given (received ' + ep.length + ').');
          }
          if (ep[0] > 0) {
            throw new StaticPyretError('user-raise', 'error-bars: on row ' + idx + ', first pair must be non-positive.');
          }
          if (ep[1] < 0) {
            throw new StaticPyretError('user-raise', 'error-bars: on row ' + idx + ', second pair must be non-negative.');
          }
          rawInts = [rawVal + ep[0], rawVal + ep[1]];
        } else {
          rawInts = pyretListToJsArray(chartRecGet(r, 'intervals')).map(numToFloat);
        }
        return {
          label: String(chartRecGet(r, 'label') || ''),
          rawValue: rawVal,
          color: vegaChooseBarColor(colorsList, defaultColor, 0, idx, 1),
          image: imgInfo ? imgInfo.canvas : undefined,
          annotation: ann !== undefined ? String(ann) : undefined,
          series: 0,
          intervals: rawInts.length > 0 ? rawInts : undefined,
        };
      });
      const dataTable = {
        name: 'table',
        values: dataValues,
        transform: [
          {
            type: 'formula',
            as: 'color',
            expr: 'isString(datum.color) ? datum.color : scale("color", datum.series)',
          },
          { type: 'formula', as: 'value', expr: 'datum.rawValue' },
          {
            type: 'stack',
            groupby: ['label'],
            sort: { field: 'series' },
            field: 'value',
            as: ['value0', 'value1'],
          },
        ],
      };
      const data = [dataTable];
      const signals = [{ name: 'hoveredSeries', update: 'null' }];
      const secAxisType = axesConfig.secondary.dir === 'x' ? wOpts['x-axis-type'] : wOpts['y-axis-type'];
      const secMin = horizontal ? (wOpts['x-min'] ?? wOpts['y-min']) : wOpts['y-min'];
      const secMax = horizontal ? (wOpts['x-max'] ?? wOpts['y-max']) : wOpts['y-max'];
      const scales = [
        {
          name: 'primary',
          type: 'band',
          range: axesConfig.primary.range,
          domain: { data: 'table', field: 'label' },
          padding: 1 - bandwidth,
        },
        Object.assign(
          {
            name: 'secondary',
            range: axesConfig.secondary.range,
            nice: true,
            zero: true,
            domain: axis ? { signal: 'extent(domain("secondaryLabels"))' } : { data: 'table', field: 'value' },
            domainMin: secMin,
            domainMax: secMax,
          },
          secAxisType
        ),
        {
          name: 'color',
          type: 'ordinal',
          domain: VEGA_DEFAULT_COLORS.map(function(_c, i) { return i; }),
          range: VEGA_DEFAULT_COLORS,
        },
      ];
      if (axis) {
        scales.push({
          name: 'secondaryLabels',
          type: 'ordinal',
          domain: axis.domainRaw,
          range: axis.labels,
        });
      }
      const axisLabels = { x: wOpts['x-axis'], y: wOpts['y-axis'] };
      const axes = [
        { orient: axesConfig.primary.axes, scale: 'primary', zindex: 1, title: axisLabels[axesConfig.primary.dir] },
        { orient: axesConfig.secondary.axes, scale: 'secondary', zindex: 1, grid: false, title: axisLabels[axesConfig.secondary.dir] },
        { orient: axesConfig.secondary.axes, scale: 'secondary', zindex: 0, grid: true, ticks: false, labels: false },
      ];
      if (axis) {
        axes[1].values = axis.domainRaw;
        axes[1].encode = {
          labels: { update: { text: { signal: 'scale("secondaryLabels", datum.value)' } } },
        };
      }
      vegaPrepareAxisForOffsets(axes[horizontal ? 1 : 0], signals);
      const tooltips = [
        {
          test: 'isArray(datum.intervals) && datum.intervals.length > 0',
          signal: '{ title: datum.label, Values: datum.value, Intervals: datum.intervals }',
        },
        { signal: '{ title: datum.label, Values: datum.value }' },
      ];
      const marks = [];
      appendBarMark(horizontal, 'table', 'label', 'primary', tooltips, marks);
      data.push({
        name: 'images',
        source: 'table',
        transform: [{ type: 'filter', expr: 'isValid(datum.image)' }],
      });
      const imgEnter = {
        image: { field: 'image' },
        stroke: { value: '#666666' },
        strokeWidth: { value: 10 },
        strokeOpacity: { value: 1 },
        aspect: { value: false },
        tooltip: tooltips,
      };
      imgEnter[axesConfig.primary.dir] = { scale: 'primary', field: 'label' };
      imgEnter[axesConfig.secondary.dir] = { signal: 'max(scale("secondary", datum.value0), scale("secondary", datum.value1))' };
      imgEnter[axesConfig.primary.range] = { scale: 'primary', band: 1, offset: -1 };
      imgEnter[axesConfig.secondary.range] = { signal: 'abs(scale("secondary", datum.value1) - scale("secondary", datum.value0))' };
      imgEnter[axesConfig.images.anchorProp] = { value: axesConfig.images.anchor };
      marks.push({ type: 'image', from: { data: 'images' }, encode: { enter: imgEnter } });
      addVegaBarPointers(dRec, horizontal, 'primary', data, marks);
      addVegaBarAnnotations(horizontal, 'table', 'label', 'primary', data, marks);
      addVegaBarIntervals(dRec, horizontal, 'table', 'label', 'primary', data, marks);
      return {
        $schema: 'https://vega.github.io/schema/vega/v6.json',
        description: wOpts.title,
        title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
        width: wOpts.width,
        height: wOpts.height,
        padding: 0,
        autosize: 'fit',
        background: wOpts.backgroundColor,
        data: data,
        signals: signals,
        scales: scales,
        axes: axes,
        marks: marks,
        config: VEGA_FONT_CONFIG,
      };
    }

    function buildMultiBarChartSpec(wOpts, dRec) {
      const horizontal = Boolean(chartRecGet(dRec, 'horizontal'));
      const axesConfig = VEGA_DIMENSIONS[horizontal ? 'horizontal' : 'vertical'];
      const colorsList = chartOptColorList(chartRecGet(dRec, 'colors'));
      const axis = parseBarAxisData(dRec);
      const legendsList = pyretListToJsArray(chartRecGet(dRec, 'legends')).map(String);
      const stackType = String(chartRecGet(dRec, 'is-stacked') || 'none');
      const isStacked = stackType !== 'none';
      const isNotFullStacked = stackType !== 'relative' && stackType !== 'percent';
      const bandwidth = numToFloat(chartRecGet(dRec, 'bandwidth') || 0.8);
      const rows = pyretListToJsArray(chartRecGet(dRec, 'rows'));
      const dataValues = [];
      rows.forEach(function(r, i) {
        const lbl = String(chartRecGet(r, 'label') || '');
        const vals = pyretListToJsArray(chartRecGet(r, 'values')).map(numToFloat);
        const hasAnns = Boolean(chartRecGet(r, 'has-annotations'));
        const anns = hasAnns ? pyretListToJsArray(chartRecGet(r, 'annotations')) : [];
        if (hasAnns && anns.length !== vals.length) {
          throw new StaticPyretError('user-raise', 'annotations: length mismatch on row ' + i + '. Expected ' + vals.length + ', received ' + anns.length);
        }
        const hasErrs = Boolean(chartRecGet(r, 'has-error-pairs'));
        const errsList = hasErrs ? pyretListToJsArray(chartRecGet(r, 'error-pairs')) : [];
        if (hasErrs && errsList.length !== vals.length) {
          throw new StaticPyretError('user-raise', 'error-bars: length mismatch on row ' + i + '. Expected ' + vals.length + ', received ' + errsList.length);
        }
        const hasInts = Boolean(chartRecGet(r, 'has-intervals'));
        const intsList = hasInts ? pyretListToJsArray(chartRecGet(r, 'intervals')) : [];
        if (hasInts && intsList.length !== vals.length) {
          throw new StaticPyretError('user-raise', 'intervals: length mismatch on row ' + i + '. Expected ' + vals.length + ', received ' + intsList.length);
        }
        vals.forEach(function(val, sIdx) {
          const annOpt = hasAnns ? anns[sIdx] : undefined;
          const ann = chartOptUnwrap(annOpt, undefined);
          let rawInts = [];
          if (hasErrs) {
            const ep = pyretListToJsArray(errsList[sIdx]).map(numToFloat);
            if (ep.length !== 2) {
              throw new StaticPyretError('user-raise', 'error-bars: on row ' + i + ' column ' + sIdx + ', 2 intervals must be given.');
            }
            if (ep[0] > 0) {
              throw new StaticPyretError('user-raise', 'error-bars: on row ' + i + ' column ' + sIdx + ', first pair must be non-positive.');
            }
            if (ep[1] < 0) {
              throw new StaticPyretError('user-raise', 'error-bars: on row ' + i + ' column ' + sIdx + ', second pair must be non-negative.');
            }
            rawInts = [val + ep[0], val + ep[1]];
          } else if (hasInts) {
            rawInts = pyretListToJsArray(intsList[sIdx]).map(numToFloat);
          }
          dataValues.push({
            label: lbl,
            rawValue: val,
            color: vegaChooseBarColor(colorsList, '', sIdx, i, vals.length),
            image: undefined,
            annotation: ann !== undefined ? String(ann) : undefined,
            series: sIdx,
            intervals: rawInts.length > 0 ? rawInts : undefined,
          });
        });
      });
      const dataTable = {
        name: 'table',
        values: dataValues,
        transform: [
          {
            type: 'formula',
            as: 'desc',
            expr: 'isString(datum.annotation) ? datum.annotation : scale("legends", datum.series)',
          },
        ],
      };
      if (isStacked) {
        if (stackType !== 'absolute') {
          dataTable.transform.push(
            { type: 'joinaggregate', groupby: ['label'], ops: ['sum'], fields: ['rawValue'], as: ['totalValue'] },
            { type: 'formula', as: 'value', expr: 'datum.rawValue / datum.totalValue' }
          );
        } else {
          dataTable.transform.push({ type: 'formula', as: 'value', expr: 'datum.rawValue' });
        }
        dataTable.transform.push({
          type: 'stack',
          groupby: ['label'],
          sort: { field: 'series' },
          field: 'value',
          as: ['value0', 'value1'],
        });
      } else {
        dataTable.transform.push(
          { type: 'formula', as: 'value', expr: 'datum.rawValue' },
          { type: 'formula', as: 'value0', expr: '0' },
          { type: 'formula', as: 'value1', expr: 'datum.value' }
        );
      }
      const data = [dataTable];
      const signals = [
        {
          name: 'hoveredSeries',
          update: 'null',
          on: [
            {
              events: [
                { markname: 'legend-labels', type: 'mouseover' },
                { markname: 'legend-symbols', type: 'mouseover' },
              ],
              force: true,
              update: 'datum.value',
            },
            {
              events: [
                { markname: 'legend-labels', type: 'mouseout' },
                { markname: 'legend-symbols', type: 'mouseout' },
              ],
              force: true,
              update: 'null',
            },
          ],
        },
      ];
      const secAxisType = axesConfig.secondary.dir === 'x' ? wOpts['x-axis-type'] : wOpts['y-axis-type'];
      const secMin = horizontal ? (wOpts['x-min'] ?? wOpts['y-min']) : wOpts['y-min'];
      const secMax = horizontal ? (wOpts['x-max'] ?? wOpts['y-max']) : wOpts['y-max'];
      const scales = [
        {
          name: 'primary',
          type: 'band',
          range: axesConfig.primary.range,
          domain: { data: 'table', field: 'label' },
          padding: 1 - bandwidth,
        },
        Object.assign(
          {
            name: 'secondary',
            range: axesConfig.secondary.range,
            nice: true,
            zero: true,
            domain: axis && isNotFullStacked
              ? { signal: 'extent(domain("secondaryLabels"))' }
              : { data: 'table', field: 'value1' },
            domainMin: secMin,
            domainMax: secMax,
          },
          secAxisType
        ),
        {
          name: 'color',
          type: 'ordinal',
          domain: { data: 'table', field: 'series' },
          range: colorsList.concat(VEGA_DEFAULT_COLORS),
        },
        {
          name: 'legends',
          type: 'ordinal',
          domain: legendsList.map(function(_l, idx) { return idx; }),
          range: legendsList,
        },
      ];
      if (axis) {
        scales.push({
          name: 'secondaryLabels',
          type: 'ordinal',
          domain: axis.domainRaw,
          range: axis.labels,
        });
      }
      const axisLabels = { x: wOpts['x-axis'], y: wOpts['y-axis'] };
      const axes = [
        { orient: axesConfig.primary.axes, scale: 'primary', zindex: 1, title: axisLabels[axesConfig.primary.dir] },
        { orient: axesConfig.secondary.axes, scale: 'secondary', zindex: 1, grid: false, ticks: isNotFullStacked, labels: isNotFullStacked },
        { orient: axesConfig.secondary.axes, scale: 'secondary', zindex: 0, grid: true, ticks: !isNotFullStacked, labels: !isNotFullStacked },
      ];
      axes[isNotFullStacked ? 1 : 2].title = axisLabels[axesConfig.secondary.dir];
      if (axis) {
        axes[1].values = axis.domainRaw;
        axes[1].encode = {
          labels: { update: { text: { signal: 'scale("secondaryLabels", datum.value)' } } },
        };
      }
      if (stackType === 'percent') {
        axes[1].format = '.2%';
        axes[2].format = '.2%';
      }
      vegaPrepareAxisForOffsets(axes[horizontal ? 1 : 0], signals);
      const marks = [];
      const groupEnter = {};
      groupEnter[axesConfig.primary.dir] = { scale: 'primary', field: 'label' };
      const groupMark = {
        type: 'group',
        from: { facet: { data: 'table', name: 'facet', groupby: 'label' } },
        data: [],
        encode: { enter: groupEnter },
        signals: [{ name: axesConfig.primary.range, update: 'bandwidth("primary")' }],
        scales: [
          {
            name: 'primaryGrouped',
            type: 'band',
            range: axesConfig.primary.range,
            domain: { data: 'facet', field: 'series' },
          },
        ],
        marks: [],
      };
      let tooltipValue = 'datum.value';
      if (!isStacked) {
        marks.push(groupMark);
      } else if (stackType === 'percent') {
        tooltipValue = "(datum.rawValue + ' (' + format(datum.value, '.2%') + ')')";
      } else if (stackType === 'relative') {
        tooltipValue = "(datum.rawValue + ' (' + format(datum.value, '.4') + ')')";
      } else {
        tooltipValue = 'datum.rawValue';
      }
      const primaryScaleName = isStacked ? 'primary' : 'primaryGrouped';
      const tooltips = [
        {
          test: 'isArray(datum.intervals) && datum.intervals.length > 0',
          signal: '{ title: datum.label, Series: datum.desc, Value: ' + tooltipValue + ', Intervals: datum.intervals }',
        },
        { signal: '{ title: datum.label, Series: datum.desc, Value: ' + tooltipValue + ' }' },
      ];
      appendBarMark(
        horizontal,
        isStacked ? 'table' : 'facet',
        isStacked ? 'label' : 'series',
        primaryScaleName,
        tooltips,
        isStacked ? marks : groupMark.marks
      );
      addVegaBarPointers(dRec, horizontal, 'primary', data, marks);
      addVegaBarAnnotations(
        horizontal,
        isStacked ? 'table' : 'facet',
        isStacked ? 'label' : 'series',
        primaryScaleName,
        isStacked ? data : groupMark.data,
        isStacked ? marks : groupMark.marks
      );
      if (isNotFullStacked) {
        addVegaBarIntervals(
          dRec,
          horizontal,
          isStacked ? 'table' : 'facet',
          isStacked ? 'label' : 'series',
          primaryScaleName,
          isStacked ? data : groupMark.data,
          isStacked ? marks : groupMark.marks
        );
      }
      const legends = [
        {
          direction: horizontal ? 'vertical' : 'horizontal',
          orient: horizontal ? 'right' : 'top',
          columns: horizontal ? 1 : 4,
          type: 'symbol',
          fill: 'color',
          symbolType: 'square',
          encode: {
            labels: {
              name: 'legend-labels',
              interactive: true,
              update: { text: { scale: 'legends', field: 'value' }, cursor: { value: 'pointer' } },
            },
            symbols: {
              name: 'legend-symbols',
              interactive: true,
              update: { cursor: { value: 'pointer' } },
            },
          },
        },
      ];
      return {
        $schema: 'https://vega.github.io/schema/vega/v6.json',
        description: wOpts.title,
        title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
        width: wOpts.width,
        height: wOpts.height,
        padding: 0,
        autosize: 'fit',
        background: wOpts.backgroundColor,
        data: data,
        signals: signals,
        scales: scales,
        axes: axes,
        marks: marks,
        legends: legends,
        config: VEGA_FONT_CONFIG,
      };
    }

    function buildBoxPlotSpec(wOpts, dRec) {
      const horizontal = Boolean(chartRecGet(dRec, 'horizontal'));
      const axesConfig = VEGA_DIMENSIONS[horizontal ? 'horizontal' : 'vertical'];
      const boxes = pyretListToJsArray(chartRecGet(dRec, 'boxes'));
      const showOutliers = Boolean(chartRecGet(dRec, 'show-outliers'));
      const color = chartOptColor(chartRecGet(dRec, 'color'), VEGA_DEFAULT_COLORS[0]);
      const minVal = wOpts.min ?? (horizontal ? wOpts['x-min'] : wOpts['y-min']);
      const maxVal = wOpts.max ?? (horizontal ? wOpts['x-max'] : wOpts['y-max']);
      const data = [
        {
          name: 'table',
          values: boxes.map(function(b) {
            return {
              label: String(chartRecGet(b, 'label') || ''),
              maxVal: numToFloat(chartRecGet(b, 'max-val')),
              minVal: numToFloat(chartRecGet(b, 'min-val')),
              firstQuartile: numToFloat(chartRecGet(b, 'first-quartile')),
              median: numToFloat(chartRecGet(b, 'median')),
              thirdQuartile: numToFloat(chartRecGet(b, 'third-quartile')),
              highWhisker: numToFloat(chartRecGet(b, 'high-whisker')),
              lowWhisker: numToFloat(chartRecGet(b, 'low-whisker')),
              highOutliers: pyretListToJsArray(chartRecGet(b, 'high-outliers')).map(numToFloat),
              lowOutliers: pyretListToJsArray(chartRecGet(b, 'low-outliers')).map(numToFloat),
            };
          }),
        },
        {
          name: 'highOutliers',
          source: 'table',
          transform: [
            { type: 'filter', expr: String(showOutliers) },
            { type: 'flatten', fields: ['highOutliers'], as: ['highOutlier'] },
          ],
        },
        {
          name: 'lowOutliers',
          source: 'table',
          transform: [
            { type: 'filter', expr: String(showOutliers) },
            { type: 'flatten', fields: ['lowOutliers'], as: ['lowOutlier'] },
          ],
        },
      ];
      const signals = [
        { name: 'minValue', update: 'extent(pluck(data("table"), "minVal"))[0]' },
        { name: 'maxValue', update: 'extent(pluck(data("table"), "maxVal"))[1]' },
      ];
      const outlierPart = showOutliers ? ", 'bottom whisker': datum.lowWhisker, 'top whisker': datum.highWhisker" : '';
      const tooltipSig =
        "{ title: datum.label, minimum: datum.minVal, maximum: datum.maxVal, 'first quartile': datum.firstQuartile, median: datum.median, 'third quartile': datum.thirdQuartile" +
        outlierPart +
        ' }';
      const P = axesConfig.primary.dir;
      const P2 = P + '2';
      const PC = P + 'c';
      const S = axesConfig.secondary.dir;
      const S2 = S + '2';
      const SC = S + 'c';
      const clipEnter = {};
      clipEnter[P] = { signal: 'range("primary")[0]' };
      clipEnter[P2] = { signal: 'range("primary")[1]' };
      clipEnter[S] = { signal: 'range("secondary")[0]' };
      clipEnter[S2] = { signal: 'range("secondary")[1]' };
      const whiskerEnter = { fill: { value: color } };
      whiskerEnter[axesConfig.primary.range] = { value: 1 };
      const whiskerUpd = { tooltip: { signal: tooltipSig } };
      whiskerUpd[PC] = { scale: 'primary', field: 'label', offset: { scale: 'primary', band: 0.5 } };
      whiskerUpd[S] = { scale: 'secondary', field: showOutliers ? 'lowWhisker' : 'minVal' };
      whiskerUpd[S2] = { scale: 'secondary', field: showOutliers ? 'highWhisker' : 'maxVal' };
      const minTickEnter = { fill: { value: color } };
      minTickEnter[axesConfig.secondary.range] = { value: 2 };
      const minTickUpd = { tooltip: { signal: tooltipSig } };
      minTickUpd[PC] = { scale: 'primary', field: 'label', offset: { scale: 'primary', band: 0.5 } };
      minTickUpd[axesConfig.primary.range] = { scale: 'primary', band: 0.25 };
      minTickUpd[S] = { scale: 'secondary', field: showOutliers ? 'lowWhisker' : 'minVal' };
      const maxTickEnter = { fill: { value: color } };
      maxTickEnter[axesConfig.secondary.range] = { value: 2 };
      const maxTickUpd = { tooltip: { signal: tooltipSig } };
      maxTickUpd[PC] = { scale: 'primary', field: 'label', offset: { scale: 'primary', band: 0.5 } };
      maxTickUpd[axesConfig.primary.range] = { scale: 'primary', band: 0.25 };
      maxTickUpd[S] = { scale: 'secondary', field: showOutliers ? 'highWhisker' : 'maxVal' };
      const iqrUpd = { tooltip: { signal: tooltipSig } };
      iqrUpd[PC] = { scale: 'primary', field: 'label', offset: { scale: 'primary', band: 0.5 } };
      iqrUpd[axesConfig.primary.range] = { scale: 'primary', band: 0.5 };
      iqrUpd[S] = { scale: 'secondary', field: 'firstQuartile' };
      iqrUpd[S2] = { scale: 'secondary', field: 'thirdQuartile' };
      const medEnter = { fill: { value: color } };
      medEnter[axesConfig.secondary.range] = { value: 2 };
      const medUpd = { tooltip: { signal: tooltipSig } };
      medUpd[PC] = { scale: 'primary', field: 'label', offset: { scale: 'primary', band: 0.5 } };
      medUpd[axesConfig.primary.range] = { scale: 'primary', band: 0.5 };
      medUpd[S] = { scale: 'secondary', field: 'median' };
      const lowOutUpd = { tooltip: { signal: tooltipSig } };
      lowOutUpd[PC] = { scale: 'primary', field: 'label', offset: { scale: 'primary', band: 0.5 } };
      lowOutUpd[SC] = { scale: 'secondary', field: 'lowOutlier' };
      const highOutUpd = { tooltip: { signal: tooltipSig } };
      highOutUpd[PC] = { scale: 'primary', field: 'label', offset: { scale: 'primary', band: 0.5 } };
      highOutUpd[SC] = { scale: 'secondary', field: 'highOutlier' };
      const outlierEnter = {
        shape: { value: 'M -1 -1 L 1 1 M 1 -1 L -1 1' },
        fill: { value: color },
        fillOpacity: { value: 0.25 },
        stroke: { value: color },
        strokeWidth: { value: 2 },
        size: { scale: 'primary', band: 1 },
      };
      const marks = [
        {
          type: 'group',
          name: 'clip',
          clip: true,
          encode: { enter: clipEnter },
          marks: [
            { type: 'rect', from: { data: 'table' }, name: 'whiskers', encode: { enter: whiskerEnter, update: whiskerUpd } },
            { type: 'rect', from: { data: 'table' }, name: 'minTicks', encode: { enter: minTickEnter, update: minTickUpd } },
            { type: 'rect', from: { data: 'table' }, name: 'maxTicks', encode: { enter: maxTickEnter, update: maxTickUpd } },
            {
              type: 'rect',
              from: { data: 'table' },
              name: 'IQRs',
              encode: {
                enter: {
                  fill: { value: color },
                  fillOpacity: { value: 0.5 },
                  stroke: { value: color },
                  strokeWidth: { value: 2 },
                  cornerRadius: { value: 4 },
                },
                update: iqrUpd,
              },
            },
            { type: 'rect', from: { data: 'table' }, name: 'medians', encode: { enter: medEnter, update: medUpd } },
            { type: 'symbol', from: { data: 'lowOutliers' }, name: 'lowOutlierMarks', encode: { enter: outlierEnter, update: lowOutUpd } },
            { type: 'symbol', from: { data: 'highOutliers' }, name: 'highOutlierMarks', encode: { enter: outlierEnter, update: highOutUpd } },
          ],
        },
      ];
      const secAxisType = axesConfig.secondary.dir === 'x' ? wOpts['x-axis-type'] : wOpts['y-axis-type'];
      const scales = [
        {
          name: 'primary',
          type: 'band',
          range: axesConfig.primary.range,
          domain: { data: 'table', field: 'label' },
          padding: 0.2,
        },
        Object.assign(
          {
            name: 'secondary',
            range: axesConfig.secondary.range,
            nice: true,
            zero: false,
            domain: [{ signal: 'minValue' }, { signal: 'maxValue' }],
            domainMin: minVal,
            domainMax: maxVal,
          },
          secAxisType
        ),
      ];
      const axisLabels = { x: wOpts['x-axis'], y: wOpts['y-axis'] };
      const axes = [
        { orient: axesConfig.primary.axes, scale: 'primary', zindex: 1, title: axisLabels[axesConfig.primary.dir] },
        { orient: axesConfig.secondary.axes, scale: 'secondary', zindex: 1, grid: false, title: axisLabels[axesConfig.secondary.dir] },
        { orient: axesConfig.secondary.axes, scale: 'secondary', zindex: 0, grid: true, ticks: false, labels: false },
      ];
      vegaPrepareAxisForOffsets(axes[horizontal ? 1 : 0], signals);
      return {
        $schema: 'https://vega.github.io/schema/vega/v6.json',
        description: wOpts.title,
        title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
        width: wOpts.width,
        height: wOpts.height,
        padding: 0,
        autosize: 'fit',
        background: wOpts.backgroundColor,
        data: data,
        signals: signals,
        scales: scales,
        axes: axes,
        marks: marks,
        config: VEGA_FONT_CONFIG,
      };
    }

    function buildHistogramSpec(wOpts, dRec) {
      const vals = pyretListToJsArray(chartRecGet(dRec, 'vals'));
      const binWidth = chartOptNum(chartRecGet(dRec, 'bin-width'), undefined);
      const maxNumBins = wOpts['num-bins'] ?? chartOptNum(chartRecGet(dRec, 'max-num-bins'), undefined);
      const xMinValue = wOpts['x-min'] ?? wOpts.min;
      const xMaxValue = wOpts['x-max'] ?? wOpts.max;
      const yMinValue = wOpts['y-min'];
      const yMaxValue = wOpts['y-max'];
      const color = chartOptColor(chartRecGet(dRec, 'color'), VEGA_DEFAULT_COLORS[0]);
      const rawValues = vals.map(function(v) {
        const imgInfo = chartImageOptInfo(chartRecGet(v, 'image'));
        return {
          label: String(chartRecGet(v, 'label') || ''),
          value: numToFloat(chartRecGet(v, 'value')),
          image: imgInfo ? imgInfo.canvas : undefined,
        };
      });
      const data = [
        {
          name: 'rawTable',
          values: rawValues,
          transform: [
            { type: 'extent', field: 'value', signal: 'dataRange' },
            {
              type: 'bin',
              field: 'value',
              extent: {
                signal: binWidth
                  ? '[dataRange[0], (dataRange[1] + binWidth) * (1 + 1e-15)]'
                  : 'dataRange[0] == dataRange[1] ? [dataRange[0] - 0.5, dataRange[1] + 0.5] : dataRange',
              },
              maxbins: maxNumBins,
              step: binWidth ? { signal: 'binWidth' } : undefined,
              nice: true,
            },
            {
              type: 'stack',
              groupby: ['bin0', 'bin1'],
              sort: { field: 'value' },
              offset: 'zero',
              as: ['y0', 'y1'],
            },
          ],
        },
        {
          name: 'summaryTable',
          source: 'rawTable',
          transform: [
            { type: 'filter', expr: '!showIndividualBoxes' },
            {
              type: 'aggregate',
              groupby: ['bin0', 'bin1'],
              ops: ['min', 'max', 'count'],
              fields: ['y0', 'y1', 'y0'],
              as: ['y0', 'y1', 'count'],
            },
          ],
        },
        {
          name: 'table',
          source: 'rawTable',
          transform: [{ type: 'filter', expr: 'showIndividualBoxes' }],
        },
        {
          name: 'images',
          source: 'table',
          transform: [{ type: 'filter', expr: 'isValid(datum.image)' }],
        },
      ];
      const signals = [
        { name: 'boxHeight', update: 'height / max(1, abs(domain("countScale")[0] - domain("countScale")[1]))' },
        { name: 'showIndividualBoxes', update: 'boxHeight >= 5' },
        { name: 'binWidth', update: String(binWidth ?? 0) },
        { name: 'xMinValue', value: xMinValue },
        { name: 'xMaxValue', value: xMaxValue },
        { name: 'yMinValue', value: yMinValue },
        { name: 'yMaxValue', value: yMaxValue },
      ];
      const rangeFmt = '"[" + trim(format(datum.bin0, "5~f")) + ", " + trim(format(datum.bin1, "5~f")) + "]"';
      const perItemTooltip = '{ title: datum.label, Range: ' + rangeFmt + ', Value: datum.value }';
      const summaryTooltip = "{ title: ['Too many items to', 'display separately'], Range: " + rangeFmt + ', Items: datum.count }';
      const marks = [
        {
          type: 'rect',
          name: 'blocks',
          from: { data: 'table' },
          encode: {
            enter: {
              x: { scale: 'binScale', field: 'bin0', offset: 0.5 },
              x2: { scale: 'binScale', field: 'bin1', offset: -0.5 },
              y: { scale: 'countScale', field: 'y0', offset: -0.5 },
              y2: { scale: 'countScale', field: 'y1', offset: 0.5 },
              fill: [
                { test: 'isValid(datum.image)', value: 'transparent' },
                { value: color },
              ],
              tooltip: { signal: perItemTooltip },
            },
          },
        },
        {
          type: 'image',
          from: { data: 'images' },
          encode: {
            enter: {
              x: { scale: 'binScale', field: 'bin0' },
              x2: { scale: 'binScale', field: 'bin1' },
              y: { scale: 'countScale', field: 'y0' },
              y2: { scale: 'countScale', field: 'y1' },
              image: { field: 'image' },
              aspect: { value: false },
              tooltip: { signal: perItemTooltip },
            },
          },
        },
        {
          type: 'rect',
          name: 'summaryBlocks',
          from: { data: 'summaryTable' },
          encode: {
            enter: {
              x: { scale: 'binScale', field: 'bin0', offset: 0.5 },
              x2: { scale: 'binScale', field: 'bin1', offset: -0.5 },
              y: { scale: 'countScale', field: 'y0', offset: -0.5 },
              y2: { scale: 'countScale', field: 'y1', offset: 0.5 },
              fill: { value: color },
              tooltip: { signal: summaryTooltip },
            },
          },
        },
      ];
      const scales = [
        {
          name: 'binScale',
          type: 'linear',
          range: 'width',
          zero: false,
          domain: { data: 'rawTable', fields: ['bin0', 'bin1'] },
          domainMin: { signal: 'xMinValue' },
          domainMax: { signal: 'xMaxValue' },
        },
        Object.assign(
          {
            name: 'countScale',
            range: 'height',
            zero: true,
            domain: { data: 'rawTable', field: 'y1' },
            domainMax: { signal: 'yMaxValue' },
          },
          wOpts['y-axis-type']
        ),
      ];
      const axes = [
        {
          orient: 'bottom',
          scale: 'binScale',
          zindex: 1,
          title: wOpts['x-axis'],
          format: '.16~r',
          values: binWidth
            ? { signal: "sequence(floor(domain('binScale')[0] / binWidth) * binWidth, domain('binScale')[1] + binWidth, binWidth)" }
            : undefined,
        },
        { orient: 'left', scale: 'countScale', grid: true, title: wOpts['y-axis'] },
      ];
      vegaPrepareAxisForOffsets(axes[0], signals);
      return {
        $schema: 'https://vega.github.io/schema/vega/v6.json',
        description: wOpts.title,
        title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
        width: wOpts.width,
        height: wOpts.height,
        padding: 0,
        autosize: 'fit',
        background: wOpts.backgroundColor,
        data: data,
        signals: signals,
        scales: scales,
        axes: axes,
        marks: marks,
        config: VEGA_FONT_CONFIG,
      };
    }

    function buildDotChartSpec(wOpts, dRec) {
      const color = chartOptColor(chartRecGet(dRec, 'color'), VEGA_DEFAULT_COLORS[0]);
      const pointSize = numToFloat(chartRecGet(dRec, 'point-size') || 8);
      const autosizeImage = Boolean(chartRecGet(dRec, 'useImageSizes'));
      const points = pyretListToJsArray(chartRecGet(dRec, 'ps'));
      const xMinValue = wOpts['x-min'] ?? wOpts.min;
      const xMaxValue = wOpts['x-max'] ?? wOpts.max;
      const rawValues = points.map(function(p) {
        const imgInfo = chartImageOptInfo(chartRecGet(p, 'image'));
        return {
          label: String(chartRecGet(p, 'label') || ''),
          value: numToFloat(chartRecGet(p, 'value')),
          image: imgInfo ? imgInfo.canvas : undefined,
          imageOffsetX: imgInfo ? imgInfo.offsetX : undefined,
          imageOffsetY: imgInfo ? imgInfo.offsetY : undefined,
        };
      });
      const data = [
        {
          name: 'rawTable',
          values: rawValues,
          transform: [{ type: 'extent', field: 'value', signal: 'dataRange' }],
        },
        {
          name: 'binnedRawTable',
          source: 'rawTable',
          transform: [
            { type: 'formula', as: 'binNum', expr: 'binSize == 0 ? 0 : floor((datum.value - dataRange[0]) / binSize)' },
            { type: 'formula', as: 'bin0', expr: 'datum.binNum * binSize + dataRange[0]' },
            { type: 'formula', as: 'bin1', expr: 'datum.bin0 + binSize' },
            { type: 'stack', groupby: ['binNum'], offset: 'zero', as: ['y0', 'y1'] },
          ],
        },
        {
          name: 'binnedTable',
          source: 'binnedRawTable',
          transform: [{ type: 'filter', expr: '!isValid(datum.image)' }],
        },
        {
          name: 'binnedImages',
          source: 'binnedRawTable',
          transform: [{ type: 'filter', expr: 'isValid(datum.image)' }],
        },
      ];
      const signals = [
        { name: 'dotSize', value: pointSize },
        { name: 'binSize', update: 'abs(dotSize * (domain("binScale")[1] - domain("binScale")[0]) / max(1, (range("binScale")[1] - range("binScale")[0])))' },
        { name: 'actualDotSize', update: 'scale("dotScale", 0) - scale("dotScale", 1)' },
        { name: 'headspace', value: '0.25' },
        { name: 'wrapMaxY', update: 'max(1, floor(domain("dotScale")[1] * (1 - headspace)))' },
        { name: 'xMinValue', value: xMinValue },
        { name: 'xMaxValue', value: xMaxValue },
      ];
      const scales = [
        {
          name: 'binScale',
          type: 'linear',
          zero: false,
          range: { signal: '[0, width - dotSize / 2]' },
          domain: { data: 'rawTable', field: 'value' },
          domainMin: { signal: 'xMinValue' },
          domainMax: { signal: 'xMaxValue' },
        },
        Object.assign(
          {
            name: 'dotScale',
            zero: true,
            range: { signal: '[height, dotSize / 2]' },
            domain: { signal: '[0, max(1, floor(height / max(1, dotSize)))]' },
          },
          wOpts['y-axis-type']
        ),
      ];
      const axes = [
        { orient: 'bottom', scale: 'binScale', zindex: 1, title: wOpts['x-axis'], format: '.16~r' },
        { orient: 'bottom', scale: 'binScale', zindex: 0, grid: true, ticks: false, labels: false },
        { orient: 'left', scale: 'dotScale', grid: false, ticks: false, labels: false, title: wOpts['y-axis'], zindex: 1 },
      ];
      vegaPrepareAxisForOffsets(axes[0], signals);
      const marks = [
        {
          type: 'symbol',
          name: 'dots',
          from: { data: 'binnedTable' },
          encode: {
            enter: {
              shape: { value: 'circle' },
              fillOpacity: { value: 0.5 },
              size: { signal: 'dotSize * dotSize' },
              fill: { value: color },
              stroke: { value: 'white' },
              strokeWidth: { value: 0.25 },
              tooltip: { signal: '{ title: datum.label, Value: datum.value }' },
            },
            update: {
              xc: { scale: 'binScale', field: 'value' },
              yc: { signal: 'scale("dotScale", 0) - actualDotSize * (0.5 + datum.y0 % wrapMaxY)' },
            },
          },
        },
        {
          type: 'image',
          from: { data: 'binnedImages' },
          name: 'ImageMarks',
          encode: {
            enter: {
              width: autosizeImage ? undefined : { value: pointSize },
              height: autosizeImage ? undefined : { value: pointSize },
              image: { field: 'image' },
              tooltip: { signal: '{ title: datum.label, Value: datum.value }' },
            },
            update: {
              xc: { scale: 'binScale', field: 'value' },
              yc: { signal: 'scale("dotScale", 0) - actualDotSize * (0.5 + datum.y0 % wrapMaxY)' },
              align: { value: 'center' },
              baseline: { value: 'middle' },
            },
          },
        },
      ];
      return {
        $schema: 'https://vega.github.io/schema/vega/v6.json',
        description: wOpts.title,
        title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
        width: wOpts.width,
        height: wOpts.height,
        padding: 0,
        autosize: 'fit',
        background: wOpts.backgroundColor,
        data: data,
        signals: signals,
        scales: scales,
        axes: axes,
        marks: marks,
        config: VEGA_FONT_CONFIG,
      };
    }

    function buildCategoricalDotChartSpec(wOpts, dRec) {
      const colorsList = chartOptColorList(chartRecGet(dRec, 'colors'));
      const color = chartOptColor(chartRecGet(dRec, 'color'), VEGA_DEFAULT_COLORS[0]);
      const autosizeImage = Boolean(chartRecGet(dRec, 'useImageSizes'));
      const points = pyretListToJsArray(chartRecGet(dRec, 'ps'));
      const rawCounts = new Map();
      const fixedPoints = points.map(function(p) {
        const cat = String(chartRecGet(p, 'category') || '');
        const imgInfo = chartImageOptInfo(chartRecGet(p, 'image'));
        return {
          label: String(chartRecGet(p, 'label') || ''),
          category: cat,
          value: 0,
          count: 0,
          image: imgInfo ? imgInfo.canvas : undefined,
          imageOffsetX: imgInfo ? imgInfo.offsetX : undefined,
          imageOffsetY: imgInfo ? imgInfo.offsetY : undefined,
        };
      });
      for (let i = 0; i < fixedPoints.length; i++) {
        const pt = fixedPoints[i];
        const cur = rawCounts.get(pt.category) || 0;
        pt.value = cur;
        rawCounts.set(pt.category, cur + 1);
      }
      for (let i = 0; i < fixedPoints.length; i++) {
        fixedPoints[i].count = rawCounts.get(fixedPoints[i].category) || 0;
      }
      const counts = Array.from(rawCounts.entries())
        .map(function(kv) { return { category: kv[0], count: kv[1] }; })
        .sort(function(a, b) { return a.category < b.category ? -1 : a.category > b.category ? 1 : 0; });
      const data = [
        {
          name: 'rawDotsData',
          values: fixedPoints,
          transform: [
            { type: 'collect', sort: { field: 'category' } },
            { type: 'extent', field: 'value', signal: 'rawDotExtent' },
          ],
        },
        {
          name: 'dotsData',
          source: 'rawDotsData',
          transform: [{ type: 'filter', expr: '!isValid(datum.image)' }],
        },
        {
          name: 'imagesData',
          source: 'rawDotsData',
          transform: [{ type: 'filter', expr: 'isValid(datum.image)' }],
        },
        {
          name: 'bars',
          values: counts,
        },
      ];
      const signals = [
        { name: 'dotSize', update: "0.8 * abs(scale('secondary', 1) - scale('secondary', 0))" },
        {
          name: 'hoveredCategory',
          update: 'false',
          on: [
            {
              events: [
                { markname: 'blocks', type: 'mouseover' },
                { markname: 'DotMarks', type: 'mouseover' },
                { markname: 'ImageMarks', type: 'mouseover' },
              ],
              force: true,
              update: 'datum.category',
            },
            {
              events: [
                { markname: 'blocks', type: 'mouseout' },
                { markname: 'DotMarks', type: 'mouseout' },
                { markname: 'ImageMarks', type: 'mouseout' },
              ],
              force: true,
              update: 'null',
            },
          ],
        },
      ];
      const scales = [
        {
          name: 'primary',
          type: 'band',
          range: 'width',
          domain: { data: 'rawDotsData', field: 'category' },
        },
        Object.assign(
          {
            name: 'secondary',
            range: 'height',
            nice: true,
            zero: true,
            domain: { signal: '[0, rawDotExtent[1] + 1]' },
          },
          wOpts['y-axis-type']
        ),
      ];
      if (colorsList.length > 0) {
        scales.push({
          name: 'catColor',
          type: 'ordinal',
          domain: { data: 'rawDotsData', field: 'category' },
          range: colorsList.concat(VEGA_DEFAULT_COLORS),
        });
      }
      const axes = [
        { orient: 'bottom', scale: 'primary', zindex: 1, title: wOpts['x-axis'] },
        { orient: 'bottom', scale: 'primary', zindex: 0, grid: true, ticks: false, labels: false },
        { orient: 'left', scale: 'secondary', grid: true, ticks: true, labels: true, title: wOpts['y-axis'], zindex: 1 },
      ];
      vegaPrepareAxisForOffsets(axes[0], signals);
      const markTooltip = [
        { test: '!!datum.label', signal: '{ title: datum.label }' },
        { signal: '{ title: datum.category, Count: datum.count }' },
      ];
      const marks = [
        {
          type: 'rect',
          name: 'blocks',
          from: { data: 'bars' },
          encode: {
            enter: {
              x: { scale: 'primary', field: 'category', offset: { scale: 'primary', band: 0.25 } },
              x2: { scale: 'primary', field: 'category', offset: { scale: 'primary', band: 0.75 } },
              y: { scale: 'secondary', value: 0 },
              y2: { scale: 'secondary', field: 'count' },
              tooltip: { signal: '{ title: datum.category, Count: datum.count }' },
              stroke: { value: 'gray' },
              strokeWidth: { value: 2 },
              fill: { value: 'transparent' },
            },
            update: { opacity: { signal: 'hoveredCategory == datum.category ? 1 : 0' } },
            hover: { opacity: { value: 1 } },
          },
        },
        {
          type: 'symbol',
          name: 'DotMarks',
          from: { data: 'dotsData' },
          encode: {
            enter: {
              shape: { value: 'circle' },
              fillOpacity: { value: colorsList.length > 0 ? 1 : 0.5 },
              fill: colorsList.length > 0 ? { scale: 'catColor', field: 'category' } : { value: color },
              stroke: { value: 'white' },
              strokeWidth: { value: 0.25 },
              tooltip: markTooltip,
              xc: { scale: 'primary', field: 'category', offset: { scale: 'primary', band: 0.5 } },
              yc: { scale: 'secondary', field: 'value', offset: { signal: "scale('secondary', 0.5) - scale('secondary', 0)" } },
              size: { signal: 'dotSize * dotSize' },
            },
          },
        },
        {
          type: 'image',
          from: { data: 'imagesData' },
          name: 'ImageMarks',
          encode: {
            enter: {
              width: autosizeImage ? undefined : { signal: 'dotSize' },
              height: autosizeImage ? undefined : { signal: 'dotSize' },
              image: { field: 'image' },
              tooltip: markTooltip,
            },
            update: {
              xc: { scale: 'primary', field: 'category', offset: { scale: 'primary', band: 0.5 } },
              yc: { scale: 'secondary', signal: 'datum.value', offset: { signal: "scale('secondary', 0.5) - scale('secondary', 0)" } },
              align: autosizeImage ? { value: 'center' } : undefined,
              baseline: autosizeImage ? { value: 'middle' } : undefined,
            },
          },
        },
      ];
      return {
        $schema: 'https://vega.github.io/schema/vega/v6.json',
        description: wOpts.title,
        title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
        width: wOpts.width,
        height: wOpts.height,
        padding: 0,
        autosize: 'fit',
        background: wOpts.backgroundColor,
        data: data,
        signals: signals,
        scales: scales,
        axes: axes,
        marks: marks,
        config: VEGA_FONT_CONFIG,
      };
    }

    function vegaComputeDomain(vals, fallback) {
      if (!vals || vals.length === 0) return fallback || [-10, 10];
      let lo = vals[0];
      let hi = vals[0];
      for (let i = 1; i < vals.length; i++) {
        if (vals[i] < lo) lo = vals[i];
        if (vals[i] > hi) hi = vals[i];
      }
      return [lo, hi];
    }

    function addVegaCrosshairs(prefix, markNames, signals, marks, color) {
      signals.push(
        {
          name: prefix + 'crosshair',
          update: '{ x: xMinValue, y: yMinValue }',
          on: [
            {
              events: markNames.map(function(name) { return { markname: prefix + name, type: 'click' }; }),
              force: true,
              update: prefix + 'crosshair === datum ? { x: 0, y: 0 } : datum',
            },
          ],
        },
        {
          name: prefix + 'crosshairOpacity',
          update: '0',
          on: [
            {
              events: markNames.map(function(name) { return { markname: prefix + name, type: 'click' }; }),
              force: true,
              update: prefix + 'crosshair === datum ? 1 : 0',
            },
          ],
        }
      );
      marks.push(
        {
          type: 'rule',
          name: prefix + 'vertRule',
          encode: {
            update: {
              x: { scale: 'xscale', signal: prefix + 'crosshair.x' },
              x2: { scale: 'xscale', signal: prefix + 'crosshair.x' },
              y: { signal: "range('yscale')[0]" },
              y2: { signal: "range('yscale')[1]" },
              stroke: { value: color },
              strokeWidth: { value: 1 },
              strokeOpacity: { signal: prefix + 'crosshairOpacity' },
            },
          },
        },
        {
          type: 'rule',
          name: prefix + 'horzRule',
          encode: {
            update: {
              x: { signal: "range('xscale')[0]" },
              x2: { signal: "range('xscale')[1]" },
              y: { scale: 'yscale', signal: prefix + 'crosshair.y' },
              y2: { scale: 'yscale', signal: prefix + 'crosshair.y' },
              stroke: { value: color },
              strokeWidth: { value: 1 },
              strokeOpacity: { signal: prefix + 'crosshairOpacity' },
            },
          },
        }
      );
    }

    function buildScatterSubPlot(wOpts, sRec, cfg) {
      const prefix = cfg.prefix || '';
      const defaultColor = cfg.defaultColor || VEGA_DEFAULT_COLORS[0];
      const color = chartOptColor(chartRecGet(sRec, 'color'), defaultColor);
      const legend = String(chartRecGet(sRec, 'legend') || '') || cfg.legend;
      const pointSize = cfg.overridePointSize !== undefined
        ? cfg.overridePointSize
        : numToFloat(chartRecGet(sRec, 'point-size') || 7);
      const autosizeImage = Boolean(chartRecGet(sRec, 'useImageSizes'));
      const pointshapeType = String(chartRecGet(sRec, 'pointshapeType') || 'circle');
      const pointshapeSides = Math.max(3, Math.round(numToFloat(chartRecGet(sRec, 'pointshapeSides') || 5)));
      const pointshapeDent = numToFloat(chartRecGet(sRec, 'pointshapeDent') || 0.5);
      const trendlineType = chartOptUnwrap(chartRecGet(sRec, 'trendlineType'), null);
      const trendlineColor = chartOptColor(chartRecGet(sRec, 'trendlineColor'), 'green');
      const trendlineWidth = numToFloat(chartRecGet(sRec, 'trendlineWidth') || 3);
      const trendlineOpacity = numToFloat(chartRecGet(sRec, 'trendlineOpacity') || 0.3);
      const trendlineDegree = Math.max(0, Math.round(numToFloat(chartRecGet(sRec, 'trendlineDegree') || 3)));
      const imageScaleFactorX = autosizeImage ? '-datum.imageWidth' : String(-pointSize);
      const imageScaleFactorY = autosizeImage ? '-datum.imageHeight' : String(-pointSize);
      const points = pyretListToJsArray(chartRecGet(sRec, 'ps'));
      const pointValues = points.map(function(p) {
        const imgInfo = chartImageOptInfo(chartRecGet(p, 'image'));
        return {
          label: String(chartRecGet(p, 'label') || ''),
          x: numToFloat(chartRecGet(p, 'x')),
          y: numToFloat(chartRecGet(p, 'y')),
          image: imgInfo ? imgInfo.canvas : undefined,
          imageWidth: imgInfo ? imgInfo.width : undefined,
          imageHeight: imgInfo ? imgInfo.height : undefined,
          imageOffsetX: imgInfo ? imgInfo.offsetX : undefined,
          imageOffsetY: imgInfo ? imgInfo.offsetY : undefined,
        };
      });
      const data = [
        { name: prefix + 'rawTable', values: pointValues, transform: [] },
        {
          name: prefix + 'tableMarkExtents',
          source: prefix + 'rawTable',
          transform: [
            {
              type: 'formula',
              as: 'left',
              expr:
                'datum.x + (isValid(datum.image) ? datum.imageOffsetX * ' +
                imageScaleFactorX +
                ' : ' +
                String(-pointSize / 2) +
                ') / ' +
                prefix +
                'rawDomainUnitInPx',
            },
            {
              type: 'formula',
              as: 'right',
              expr:
                'datum.x + (isValid(datum.image) ? (datum.imageOffsetX * ' +
                imageScaleFactorY +
                ' - datum.imageWidth) : ' +
                String(pointSize) +
                ') / ' +
                prefix +
                'rawDomainUnitInPx',
            },
            {
              type: 'formula',
              as: 'top',
              expr:
                'datum.y + (isValid(datum.image) ? datum.imageOffsetY * ' +
                imageScaleFactorY +
                ' : ' +
                String(-pointSize / 2) +
                ') / ' +
                prefix +
                'rawRangeUnitInPx',
            },
            {
              type: 'formula',
              as: 'bot',
              expr:
                'datum.y + (isValid(datum.image) ? (datum.imageOffsetY * ' +
                imageScaleFactorY +
                ' - datum.imageHeight) : ' +
                String(pointSize) +
                ') / ' +
                prefix +
                'rawRangeUnitInPx',
            },
          ],
        },
        {
          name: prefix + 'table',
          source: prefix + 'rawTable',
          transform: [{ type: 'filter', expr: '!isValid(datum.image)' }],
        },
        {
          name: prefix + 'images',
          source: prefix + 'rawTable',
          transform: [{ type: 'filter', expr: 'isValid(datum.image)' }],
        },
      ];
      const imageWidths = pointValues.map(function(v) { return v.imageWidth; }).filter(function(v) { return v !== undefined; });
      const imageHeights = pointValues.map(function(v) { return v.imageHeight; }).filter(function(v) { return v !== undefined; });
      let imageOverhangX = pointSize;
      let imageOverhangY = pointSize;
      if (imageWidths.length > 0 && !autosizeImage) {
        const dw = vegaComputeDomain(imageWidths, [0, 0]);
        imageOverhangX = dw[1] - dw[0];
        const dh = vegaComputeDomain(imageHeights, [0, 0]);
        imageOverhangY = dh[1] - dh[0];
      }
      const rawDomain = vegaComputeDomain(pointValues.map(function(v) { return v.x; }), [-10, 10]);
      const rawRange = vegaComputeDomain(pointValues.map(function(v) { return v.y; }), [-10, 10]);
      const rawDomainSpan = (rawDomain[1] - rawDomain[0]) || 1;
      const rawRangeSpan = (rawRange[1] - rawRange[0]) || 1;
      const reducedWidth = Math.max(1, wOpts.width - imageOverhangX);
      const rawDomainUnitInPx = reducedWidth / rawDomainSpan;
      const extBounds = [];
      for (let i = 0; i < pointValues.length; i++) {
        const v = pointValues[i];
        if (!autosizeImage || !v.image) {
          const hd = (pointSize / 2) / rawDomainUnitInPx;
          extBounds.push(v.x - hd, v.x + hd);
        } else {
          const left = v.x - (v.imageOffsetX * v.imageWidth) / rawDomainUnitInPx;
          extBounds.push(left, left + v.imageWidth / rawDomainUnitInPx);
        }
      }
      const domain = vegaComputeDomain(extBounds, rawDomain);
      const signals = [
        { name: prefix + 'reducedWidth', update: 'max(1, width - ' + String(imageOverhangX) + ')' },
        { name: prefix + 'reducedHeight', update: 'max(1, height - ' + String(imageOverhangY) + ')' },
        { name: prefix + 'rawDomainUnitInPx', update: prefix + 'reducedWidth / ' + String(rawDomainSpan) },
        { name: prefix + 'rawRangeUnitInPx', update: prefix + 'reducedHeight / ' + String(rawRangeSpan) },
        { name: prefix + 'extentLeft', update: 'extent(pluck(data("' + prefix + 'tableMarkExtents"), "left"))' },
        { name: prefix + 'extentRight', update: 'extent(pluck(data("' + prefix + 'tableMarkExtents"), "right"))' },
        { name: prefix + 'extentTop', update: 'extent(pluck(data("' + prefix + 'tableMarkExtents"), "top"))' },
        { name: prefix + 'extentBot', update: 'extent(pluck(data("' + prefix + 'tableMarkExtents"), "bot"))' },
        {
          name: prefix + 'extentX',
          update: pointValues.length > 0
            ? '[min(' + prefix + 'extentLeft[0],' + prefix + 'extentRight[0]), max(' + prefix + 'extentLeft[1],' + prefix + 'extentRight[1])]'
            : '[-10, 10]',
        },
        {
          name: prefix + 'extentY',
          update: pointValues.length > 0
            ? '[min(' + prefix + 'extentTop[0],' + prefix + 'extentBot[0]), max(' + prefix + 'extentTop[1],' + prefix + 'extentBot[1])]'
            : '[-10, 10]',
        },
      ];
      const scales = [
        Object.assign(
          {
            name: prefix + 'xscale',
            domain: { signal: prefix + 'extentX' },
            range: 'width',
            zero: false,
            nice: true,
          },
          wOpts['x-axis-type']
        ),
        Object.assign(
          {
            name: prefix + 'yscale',
            domain: { signal: prefix + 'extentY' },
            range: 'height',
            zero: false,
            nice: true,
          },
          wOpts['y-axis-type']
        ),
      ];
      const marks = [];
      addVegaCrosshairs(prefix, ['ImageMarks', 'ShapeMarks'], signals, marks, color);
      if (trendlineType) {
        const methodStr = String(trendlineType);
        data.push(
          {
            name: prefix + 'regression',
            source: prefix + 'rawTable',
            transform: [
              {
                type: 'regression',
                method: methodStr,
                order: trendlineDegree,
                x: { field: 'x' },
                y: { field: 'y' },
                as: ['u', 'v'],
              },
            ],
          },
          {
            name: prefix + 'regressionParams',
            source: prefix + 'rawTable',
            transform: [
              {
                type: 'regression',
                method: methodStr,
                order: trendlineDegree,
                params: true,
                x: { field: 'x' },
                y: { field: 'y' },
              },
            ],
          }
        );
        const fmtNum = function(exp) { return "trim(format(" + exp + ", '4~f'))"; };
        const regParam = function(idx) { return "data('" + prefix + "regressionParams')[0].coef[" + idx + ']'; };
        let tooltipTitle = "''";
        if (methodStr === 'linear') {
          tooltipTitle = fmtNum(regParam(0)) + " + ' * X + ' + " + fmtNum(regParam(1));
        } else if (methodStr === 'exp') {
          tooltipTitle = fmtNum(regParam(0)) + " + '* e ^ (' + " + fmtNum(regParam(1)) + " + ' * X)'";
        } else if (methodStr === 'poly') {
          const parts = [];
          for (let k = trendlineDegree; k >= 0; k--) {
            if (k === 0) parts.push(fmtNum(regParam(0)));
            else if (k === 1) parts.push(fmtNum(regParam(1)) + " + ' * X'");
            else parts.push(fmtNum(regParam(k)) + " + ' * X^" + k + "'");
          }
          tooltipTitle = parts.join(" + ' + ' + ");
        }
        const trendSig =
          '{ title: ' +
          JSON.stringify('Trend for ' + legend) +
          ', Trend: ' +
          tooltipTitle +
          ', x: ' +
          fmtNum('datum.u') +
          ', y: ' +
          fmtNum('datum.v') +
          ' }';
        marks.push(
          {
            type: 'line',
            from: { data: prefix + 'regression' },
            name: prefix + 'regressionLine',
            encode: {
              enter: {
                stroke: { value: trendlineColor },
                strokeWidth: { value: trendlineWidth },
                opacity: { value: trendlineOpacity },
                tooltip: { signal: trendSig },
              },
              update: {
                x: { scale: 'xscale', field: 'u' },
                y: { scale: 'yscale', field: 'v' },
              },
            },
          },
          {
            type: 'symbol',
            from: { data: prefix + 'regression' },
            name: prefix + 'regressionSymbols',
            encode: {
              enter: { tooltip: { signal: trendSig } },
              update: {
                x: { scale: 'xscale', field: 'u' },
                y: { scale: 'yscale', field: 'v' },
                stroke: { value: trendlineColor },
                strokeWidth: { value: trendlineWidth },
                size: { value: Math.max(40, trendlineWidth * trendlineWidth) },
                opacity: { value: 0 },
              },
              hover: { opacity: { value: trendlineOpacity } },
            },
          }
        );
      }
      const tooltips = [
        {
          test: 'datum.label != ""',
          signal: '{ title: ' + JSON.stringify(legend) + ', Label: datum.label, x: datum.x, y: datum.y }',
        },
        { signal: '{ title: ' + JSON.stringify(legend) + ', x: datum.x, y: datum.y }' },
      ];
      marks.push({
        type: 'image',
        from: { data: prefix + 'images' },
        name: prefix + 'ImageMarks',
        encode: {
          enter: {
            width: autosizeImage ? undefined : { value: pointSize },
            height: autosizeImage ? undefined : { value: pointSize },
            image: { field: 'image' },
            tooltip: tooltips,
          },
          update: {
            x: { scale: 'xscale', field: 'x', offset: { signal: imageScaleFactorX + ' * datum.imageOffsetX' } },
            y: { scale: 'yscale', field: 'y', offset: { signal: imageScaleFactorY + ' * datum.imageOffsetY' } },
            stroke: { signal: "hoveredLegend === '" + prefix + "' ? 'white' : '" + color + "'" },
            strokeWidth: { signal: "(hoveredLegend === '" + prefix + "' ? 1 : 0)" },
          },
        },
      });
      if (pointshapeType === 'polygon') {
        const angleBetween = Math.PI / pointshapeSides;
        const firstMidX = (Math.cos(2 * angleBetween) + 1) / 2;
        const firstMidY = Math.sin(2 * angleBetween) / 2;
        const dentRad = pointshapeDent * Math.sqrt(firstMidX * firstMidX + firstMidY * firstMidY);
        const comps = ['M'];
        for (let k = 0; k < pointshapeSides; k++) {
          const rads = 2 * k * angleBetween;
          if (k !== 0) comps.push('L');
          comps.push(Math.sin(rads), -Math.cos(rads), 'L', dentRad * Math.sin(rads + angleBetween), -dentRad * Math.cos(rads + angleBetween));
        }
        comps.push('Z');
        marks.push({
          type: 'symbol',
          from: { data: prefix + 'table' },
          name: prefix + 'ShapeMarks',
          encode: {
            enter: {
              shape: { value: comps.join(' ') },
              size: { value: pointSize * pointSize },
              strokeWidth: { value: 1 },
              tooltip: tooltips,
            },
            update: {
              x: { scale: 'xscale', field: 'x' },
              y: { scale: 'yscale', field: 'y' },
              fill: { value: color },
              stroke: { value: color },
            },
          },
        });
      } else {
        marks.push({
          type: 'symbol',
          from: { data: prefix + 'table' },
          name: prefix + 'ShapeMarks',
          encode: {
            enter: {
              shape: { value: 'circle' },
              size: { value: pointSize * pointSize },
              fill: { value: color },
              tooltip: tooltips,
            },
            update: {
              x: { scale: 'xscale', field: 'x' },
              y: { scale: 'yscale', field: 'y' },
              fill: { value: color },
              stroke: { signal: "hoveredLegend === '" + prefix + "' ? 'white' : '" + color + "'" },
            },
            hover: { stroke: { value: color } },
          },
        });
      }
      return {
        prefix: prefix,
        color: color,
        legend: legend,
        data: data,
        signals: signals,
        scales: scales,
        marks: marks,
        domain: domain,
        tooltips: tooltips,
      };
    }

    function buildLineSubPlot(wOpts, lRec, cfg) {
      const prefix = cfg.prefix || '';
      const defaultColor = cfg.defaultColor || VEGA_DEFAULT_COLORS[0];
      const lineWidth = numToFloat(chartRecGet(lRec, 'lineWidth') || 2);
      const color = chartOptColor(chartRecGet(lRec, 'color'), defaultColor);
      const ptSize = chartOptNum(chartRecGet(lRec, 'point-size'), 0);
      const curved = String(chartRecGet(lRec, 'curved') || 'none') === 'function';
      const dashed = Boolean(chartRecGet(lRec, 'dashedLine'));
      const dashStyle = pyretListToJsArray(chartRecGet(lRec, 'dashlineStyle')).map(numToFloat);
      const base = buildScatterSubPlot(wOpts, lRec, Object.assign({}, cfg, { overridePointSize: ptSize }));
      const lineEnter = {
        stroke: { value: color },
        interpolate: { value: curved ? 'monotone' : 'linear' },
      };
      if (dashed && dashStyle.length > 0) {
        lineEnter.strokeDash = { value: dashStyle };
      }
      base.marks.push({
        type: 'line',
        from: { data: prefix + 'rawTable' },
        name: prefix + 'Line',
        encode: {
          enter: lineEnter,
          update: {
            x: { scale: 'xscale', field: 'x' },
            y: { scale: 'yscale', field: 'y' },
            strokeWidth: { signal: "(hoveredLegend === '" + prefix + "' ? 2 : 1) * " + String(lineWidth) },
          },
          hover: { strokeWidth: { value: 2 * lineWidth } },
        },
      });
      return base;
    }

    function buildIntervalSubPlot(wOpts, iRec, cfg) {
      const prefix = cfg.prefix || '';
      const defaultColor = cfg.defaultColor || VEGA_DEFAULT_COLORS[0];
      const legend = String(chartRecGet(iRec, 'legend') || '') || cfg.legend;
      const dataColor = chartOptColor(chartRecGet(iRec, 'color'), defaultColor);
      const intervalStickWidth = numToFloat(chartRecGet(iRec, 'stick-width') || 1);
      const intervalColor = chartOptColor(chartRecGet(iRec, 'pointer-color'), 'black');
      const pointSize = numToFloat(chartRecGet(iRec, 'point-size') || 4);
      const points = pyretListToJsArray(chartRecGet(iRec, 'ps'));
      const values = points.map(function(p) {
        const imgInfo = chartImageOptInfo(chartRecGet(p, 'image'));
        return {
          label: String(chartRecGet(p, 'label') || ''),
          x: numToFloat(chartRecGet(p, 'x')),
          y: numToFloat(chartRecGet(p, 'y')),
          delta: numToFloat(chartRecGet(p, 'delta')),
          image: imgInfo ? imgInfo.canvas : undefined,
          imageOffsetX: imgInfo ? imgInfo.offsetX : undefined,
          imageOffsetY: imgInfo ? imgInfo.offsetY : undefined,
        };
      });
      const data = [
        {
          name: prefix + 'rawTable',
          values: values,
          transform: [{ type: 'formula', as: 'yprime', expr: 'datum.y - datum.delta' }],
        },
        {
          name: prefix + 'table',
          source: prefix + 'rawTable',
          transform: [{ type: 'filter', expr: '!isValid(datum.image)' }],
        },
        {
          name: prefix + 'images',
          source: prefix + 'rawTable',
          transform: [{ type: 'filter', expr: 'isValid(datum.image)' }],
        },
        {
          name: prefix + 'yExtents',
          source: prefix + 'rawTable',
          transform: [
            {
              type: 'aggregate',
              fields: ['y', 'y', 'yprime', 'yprime'],
              ops: ['min', 'max', 'min', 'max'],
              as: ['ymin', 'ymax', 'yprimemin', 'yprimemax'],
            },
            { type: 'formula', as: 'min', expr: 'min(datum.ymin, datum.yprimemin)' },
            { type: 'formula', as: 'max', expr: 'max(datum.ymax, datum.yprimemax)' },
          ],
        },
      ];
      const domain = vegaComputeDomain(values.map(function(v) { return v.x; }), [-10, 10]);
      const signals = [
        { name: prefix + 'extentX', update: 'extent(pluck(data("' + prefix + 'rawTable"), "x"))' },
        { name: prefix + 'extentRawY', update: 'extent(pluck(data("' + prefix + 'rawTable"), "y"))' },
        { name: prefix + 'extentPrime', update: 'extent(pluck(data("' + prefix + 'rawTable"), "yprime"))' },
        {
          name: prefix + 'extentY',
          update: values.length > 0
            ? '[data("' + prefix + 'yExtents")[0].min, data("' + prefix + 'yExtents")[0].max]'
            : '[-10, 10]',
        },
      ];
      const scales = [
        Object.assign(
          {
            name: prefix + 'xscale',
            domain: { signal: prefix + 'extentX' },
            range: 'width',
            nice: false,
            zero: false,
          },
          wOpts['x-axis-type']
        ),
        Object.assign(
          {
            name: prefix + 'yscale',
            domain: { signal: prefix + 'extentY' },
            range: 'height',
            nice: false,
            zero: false,
          },
          wOpts['y-axis-type']
        ),
      ];
      const tooltip = {
        signal: "{ title: datum.label, x: datum.x, y: datum.y, '\u0177': datum.yprime, 'y - \u0177': datum.delta }",
      };
      const marks = [
        {
          type: 'image',
          from: { data: prefix + 'images' },
          name: prefix + 'ImageMarks',
          encode: {
            enter: {
              width: { value: pointSize },
              height: { value: pointSize },
              image: { field: 'image' },
              tooltip: tooltip,
            },
            update: {
              x: { scale: 'xscale', field: 'x', offset: { signal: String(-pointSize) + ' * datum.imageOffsetX' } },
              y: { scale: 'yscale', field: 'y', offset: { signal: String(-pointSize) + ' * datum.imageOffsetY' } },
              stroke: { signal: "hoveredLegend === '" + prefix + "' ? 'white' : '" + dataColor + "'" },
              strokeWidth: { signal: "(hoveredLegend === '" + prefix + "' ? 1 : 0)" },
            },
          },
        },
        {
          type: 'symbol',
          from: { data: prefix + 'table' },
          name: prefix + 'DataMarks',
          encode: {
            enter: {
              shape: { value: 'circle' },
              size: { value: pointSize * pointSize },
              fill: { value: dataColor },
              tooltip: tooltip,
            },
            update: {
              xc: { scale: 'xscale', field: 'x' },
              yc: { scale: 'yscale', field: 'y' },
              fill: { value: dataColor },
              stroke: { signal: "hoveredLegend === '" + prefix + "' ? 'white' : '" + dataColor + "'" },
            },
          },
        },
        {
          type: 'rule',
          name: prefix + 'IntervalBars',
          from: { data: prefix + 'rawTable' },
          encode: {
            enter: {
              stroke: { value: dataColor },
              strokeWidth: { value: intervalStickWidth },
            },
            update: {
              x: { scale: 'xscale', field: 'x' },
              y: { scale: 'yscale', field: 'y' },
              y2: { scale: 'yscale', field: 'yprime' },
            },
          },
        },
        {
          type: 'symbol',
          from: { data: prefix + 'table' },
          name: prefix + 'IntervalMarks',
          encode: {
            enter: {
              shape: { value: 'circle' },
              size: { value: pointSize * pointSize },
              fill: { value: intervalColor },
              tooltip: tooltip,
            },
            update: {
              xc: { scale: 'xscale', field: 'x' },
              yc: { scale: 'yscale', field: 'yprime' },
              stroke: { signal: "hoveredLegend === '" + prefix + "' ? 'white' : '" + intervalColor + "'" },
            },
          },
        },
      ];
      addVegaCrosshairs(prefix, ['ImageMarks', 'DataMarks'], signals, marks, dataColor);
      return {
        prefix: prefix,
        color: dataColor,
        legend: legend,
        data: data,
        signals: signals,
        scales: scales,
        marks: marks,
        domain: domain,
      };
    }

    async function evalPyretFunctionSamplesIsolated(fnVal, sampleXs) {
      if (typeof fnVal !== 'function') return [];
      const savedKstack = rt.kstack;
      const savedUnwind = rt.unwind;
      const savedCancel = rt.activePauseCancel;
      const savedPending = rt.pendingPause;
      const savedDepth = rt.depth;
      const savedGas = rt.gas;
      const savedInAsync = rt.inAsyncRun;
      const out = [];
      try {
        for (let i = 0; i < sampleXs.length; i++) {
          const sx = sampleXs[i];
          const argNum = normalizeNum(jsnums.fromFixnum(sx));
          const subStack = [];
          const subUnwind = [];
          rt.kstack = subStack;
          rt.stack = subStack;
          rt.unwind = subUnwind;
          rt.pendingPause = null;
          rt.inAsyncRun = true;
          rt.gas = 1000000;
          subStack.push({
            fn: function() { return fnVal(argNum); },
            pc: 0,
            l: [],
          });
          let ans = undefined;
          let ok = true;
          while (subStack.length > 0) {
            if (rt.gas <= 0) rt.gas = 1000000;
            const frame = subStack.pop();
            rt.gas--;
            rt.depth = 1;
            try {
              const res = frame.fn(frame, ans);
              if (res === SUSPEND) {
                for (let u = subUnwind.length - 1; u >= 0; u--) subStack.push(subUnwind[u]);
                subUnwind.length = 0;
                if (rt.pendingPause !== null) {
                  const pfn = rt.pendingPause;
                  rt.pendingPause = null;
                  ans = await new Promise(function(resolve, reject) {
                    pfn({ resume: resolve, error: reject, onCancel: function() {} });
                  });
                }
              } else {
                ans = res;
              }
            } catch (_err) {
              ok = false;
              break;
            }
          }
          if (ok && isNum(ans)) {
            const fy = numToFloat(ans);
            if (Number.isFinite(fy)) {
              out.push({ x: sx, y: fy });
            }
          }
        }
      } finally {
        rt.kstack = savedKstack;
        rt.stack = savedKstack;
        rt.unwind = savedUnwind;
        rt.activePauseCancel = savedCancel;
        rt.pendingPause = savedPending;
        rt.depth = savedDepth;
        rt.gas = savedGas;
        rt.inAsyncRun = savedInAsync;
      }
      return out;
    }

    function buildFunctionSubPlot(wOpts, fRec, cfg) {
      const prefix = cfg.prefix || '';
      const defaultColor = cfg.defaultColor || VEGA_DEFAULT_COLORS[0];
      const legend = String(chartRecGet(fRec, 'legend') || '') || cfg.legend;
      const pointColor = chartOptColor(chartRecGet(fRec, 'color'), defaultColor);
      const fnVal = chartRecGet(fRec, 'fn');
      const preSamples = pyretListToJsArray(chartRecGet(fRec, 'samples'))
        .map(function(pt) {
          return { x: numToFloat(chartRecGet(pt, 'x')), y: numToFloat(chartRecGet(pt, 'y')) };
        })
        .filter(function(pt) { return Number.isFinite(pt.x) && Number.isFinite(pt.y); });
      const data = [{ name: prefix + 'table', values: preSamples }];
      const signals = [
        {
          name: prefix + 'extentY',
          update: 'length(data("' + prefix + 'table")) > 0 ? extent(pluck(data("' + prefix + 'table"), "y")) : [-10, 10]',
        },
      ];
      const scales = [
        Object.assign(
          {
            name: prefix + 'yscale',
            domain: { signal: prefix + 'extentY' },
            range: 'height',
            nice: true,
            zero: false,
          },
          wOpts['y-axis-type']
        ),
      ];
      const tooltip = { signal: '{ title: ' + JSON.stringify(legend) + ', x: datum.x, y: datum.y }' };
      const pointSize = 6;
      const marks = [
        {
          type: 'symbol',
          from: { data: prefix + 'table' },
          name: prefix + 'Dots',
          encode: {
            enter: {
              shape: { value: 'circle' },
              size: { value: pointSize * pointSize },
              fill: { value: pointColor },
              tooltip: tooltip,
            },
            update: {
              xc: { scale: 'xscale', field: 'x' },
              yc: { scale: 'yscale', field: 'y' },
              stroke: { signal: "hoveredLegend === '" + prefix + "' ? 'white' : '" + pointColor + "'" },
              strokeWidth: { signal: "(hoveredLegend === '" + prefix + "' ? 1 : 0)" },
            },
          },
        },
      ];
      addVegaCrosshairs(prefix, ['Dots'], signals, marks, pointColor);
      return {
        prefix: prefix,
        color: pointColor,
        legend: legend,
        data: data,
        signals: signals,
        scales: scales,
        marks: marks,
        recompute: async function(view, nextWindow) {
          const ns = Math.max(2, Math.round(nextWindow.numSamples));
          const xLo = nextWindow.xMinValue;
          const xHi = nextWindow.xMaxValue;
          const step = (xHi - xLo) / (ns - 1);
          const xs = new Array(ns);
          for (let i = 0; i < ns; i++) xs[i] = xLo + step * i;
          const newVals = await evalPyretFunctionSamplesIsolated(fnVal, xs);
          view.data(prefix + 'table', newVals);
        },
      };
    }

    function buildPlotSpec(wOpts, dRec) {
      const clippedTup = chartRecGet(dRec, 'clipped-domain');
      const clippedDomain = isTupleVal(clippedTup) && clippedTup.elems.length >= 2
        ? [numToFloat(clippedTup.elems[0]), numToFloat(clippedTup.elems[1])]
        : [-10, 10];
      const scattersRaw = pyretListToJsArray(chartRecGet(dRec, 'scatters'));
      const linesRaw = pyretListToJsArray(chartRecGet(dRec, 'lines'));
      const intervalsRaw = pyretListToJsArray(chartRecGet(dRec, 'intervals'));
      const functionsRaw = pyretListToJsArray(chartRecGet(dRec, 'functions'));
      let plotCounter = 0;
      const nextColor = function() {
        return VEGA_DEFAULT_COLORS[plotCounter++ % VEGA_DEFAULT_COLORS.length];
      };
      const nextPlotLabel = function() {
        return 'Plot ' + String(plotCounter);
      };
      const scatterPlots = scattersRaw.map(function(s, n) {
        const col = nextColor();
        return buildScatterSubPlot(wOpts, s, { prefix: 'scatter' + n, defaultColor: col, legend: nextPlotLabel() });
      });
      const linePlots = linesRaw.map(function(l, n) {
        const col = nextColor();
        return buildLineSubPlot(wOpts, l, { prefix: 'line' + n, defaultColor: col, legend: nextPlotLabel() });
      });
      const intervalPlots = intervalsRaw.map(function(iv, n) {
        const col = nextColor();
        return buildIntervalSubPlot(wOpts, iv, { prefix: 'interval' + n, defaultColor: col, legend: nextPlotLabel() });
      });
      const functionPlots = functionsRaw.map(function(fn, n) {
        const col = nextColor();
        return buildFunctionSubPlot(wOpts, fn, {
          prefix: 'function' + n,
          defaultColor: col,
          legend: nextPlotLabel(),
          domain: clippedDomain,
        });
      });
      const charts = scatterPlots.concat(linePlots, intervalPlots, functionPlots);
      const scales = [];
      const signals = [];
      const data = [];
      for (let i = 0; i < charts.length; i++) {
        const c = charts[i];
        if (c.scales) for (let j = 0; j < c.scales.length; j++) scales.push(c.scales[j]);
        if (c.signals) for (let j = 0; j < c.signals.length; j++) signals.push(c.signals[j]);
        if (c.data) for (let j = 0; j < c.data.length; j++) data.push(c.data[j]);
      }
      const xScales = scales.filter(function(s) { return s.name.endsWith('xscale'); });
      const yScales = scales.filter(function(s) { return s.name.endsWith('yscale'); });
      const unionScaleExpr = function(subScales, fallback) {
        if (subScales.length === 0) return '[' + String(fallback[0]) + ', ' + String(fallback[1]) + ']';
        const d0 = subScales.map(function(s) { return "domain('" + s.name + "')[0]"; });
        const d1 = subScales.map(function(s) { return "domain('" + s.name + "')[1]"; });
        return '[min(' + d0.join(',') + '), max(' + d1.join(',') + ')]';
      };
      const xMinVal = wOpts['x-min'] ?? clippedDomain[0];
      const xMaxVal = wOpts['x-max'] ?? clippedDomain[1];
      const yMinVal = wOpts['y-min'];
      const yMaxVal = wOpts['y-max'];
      signals.push(
        { name: 'xMinValue', value: xMinVal },
        { name: 'xMaxValue', value: xMaxVal },
        { name: 'yMinValue', value: yMinVal },
        { name: 'yMaxValue', value: yMaxVal },
        { name: 'numSamples', value: wOpts['num-samples'] },
        { name: 'xscaleSignal', update: unionScaleExpr(xScales, clippedDomain) },
        { name: 'yscaleSignal', update: unionScaleExpr(yScales, [-10, 10]) }
      );
      scales.push(
        Object.assign(
          {
            name: 'xscale',
            domain: { signal: 'xscaleSignal' },
            range: 'width',
            domainMin: { signal: 'xMinValue' },
            domainMax: { signal: 'xMaxValue' },
            zero: false,
          },
          wOpts['x-axis-type']
        ),
        Object.assign(
          {
            name: 'yscale',
            domain: { signal: 'yscaleSignal' },
            range: 'height',
            domainMin: { signal: 'yMinValue' },
            domainMax: { signal: 'yMaxValue' },
            zero: false,
          },
          wOpts['y-axis-type']
        )
      );
      const axes = [
        {
          orient: 'bottom',
          scale: 'xscale',
          zindex: 0,
          grid: wOpts['show-grid-lines'],
          gridColor: wOpts.gridlineColor,
          domain: false,
          tickOpacity: 0,
          labelOpacity: 0,
        },
        {
          orient: 'bottom',
          scale: 'xscale',
          zindex: 1,
          title: wOpts['x-axis'],
          domain: false,
          tickOpacity: 0,
          labelOpacity: 0,
        },
        {
          orient: 'bottom',
          scale: 'xscale',
          zindex: 1,
          offset: {
            scale: 'yscale',
            signal: "clamp(0, domain('yscale')[0], domain('yscale')[1])",
            offset: { signal: 'height', mult: -1 },
          },
        },
        {
          orient: 'left',
          scale: 'yscale',
          zindex: 0,
          grid: wOpts['show-grid-lines'],
          gridColor: wOpts.gridlineColor,
          domain: false,
          tickOpacity: 0,
          labelOpacity: 0,
        },
        {
          orient: 'left',
          scale: 'yscale',
          zindex: 1,
          title: wOpts['y-axis'],
          domain: false,
          tickOpacity: 0,
          labelOpacity: 0,
        },
        {
          orient: 'left',
          scale: 'yscale',
          zindex: 1,
          offset: {
            scale: 'xscale',
            mult: -1,
            signal: "clamp(0, domain('xscale')[0], domain('xscale')[1])",
          },
        },
      ];
      vegaPrepareAxisForOffsets(axes[2], signals);
      axes[1].encode = { labels: { update: axes[2].encode.labels.update } };
      const allMarks = [];
      for (let i = 0; i < charts.length; i++) {
        const cm = charts[i].marks || [];
        for (let j = 0; j < cm.length; j++) allMarks.push(cm[j]);
      }
      const marks = [
        {
          type: 'group',
          name: 'clip',
          clip: true,
          encode: {
            enter: {
              x: { signal: 'range("xscale")[0]' },
              x2: { signal: 'range("xscale")[1]' },
              y: { signal: 'range("yscale")[0]' },
              y2: { signal: 'range("yscale")[1]' },
            },
          },
          marks: allMarks,
        },
      ];
      const legends = [];
      if (charts.length > 1) {
        scales.push(
          {
            name: 'legendColor',
            type: 'ordinal',
            domain: charts.map(function(c) { return c.prefix; }),
            range: charts.map(function(c) { return c.color; }),
          },
          {
            name: 'legends',
            type: 'ordinal',
            domain: charts.map(function(c) { return c.prefix; }),
            range: charts.map(function(c) { return c.legend; }),
          }
        );
        legends.push({
          direction: 'horizontal',
          orient: 'bottom',
          columns: 4,
          type: 'symbol',
          fill: 'legendColor',
          symbolType: 'square',
          encode: {
            labels: {
              name: 'legend-labels',
              interactive: true,
              update: { text: { scale: 'legends', field: 'value' }, cursor: { value: 'pointer' } },
            },
            symbols: {
              name: 'legend-symbols',
              interactive: true,
              update: { cursor: { value: 'pointer' } },
            },
          },
        });
        signals.push({
          name: 'hoveredLegend',
          update: 'null',
          on: [
            {
              events: [
                { markname: 'legend-labels', type: 'mouseover' },
                { markname: 'legend-symbols', type: 'mouseover' },
              ],
              force: true,
              update: 'datum.value',
            },
            {
              events: [
                { markname: 'legend-labels', type: 'mouseout' },
                { markname: 'legend-symbols', type: 'mouseout' },
              ],
              force: true,
              update: 'null',
            },
          ],
        });
      } else {
        signals.push({ name: 'hoveredLegend', update: 'null' });
      }
      const addControls = function(view, jqOverlay, winRef) {
        const $ = winRef.$;
        const overlayWidth = 200;
        $(view.container()).css('padding-right', String(overlayWidth + 10) + 'px');
        jqOverlay.css({
          width: String(overlayWidth) + 'px',
          position: 'absolute',
          right: '0px',
          top: '50%',
          transform: 'translateY(-50%)',
          background: 'var(--ui-dialog-default)',
        });
        const makeInputControl = function(label, initValue) {
          const numVal = typeof initValue === 'number' && Number.isFinite(initValue) ? initValue : 0;
          const formatted = numVal.toFixed(5).replace(/\.?0+$/, '');
          const ctrl = $('<input/>', {
            class: 'controller',
            type: 'text',
            placeholder: label,
            width: '100%',
          }).attr('size', 16).val(formatted);
          const wrap = $('<p/>')
            .append($('<label/>', { class: 'controller', text: label + ': ' }))
            .append(ctrl);
          return [wrap, ctrl];
        };
        const xScaleSig = view.signal('xscaleSignal') || [-10, 10];
        const yScaleSig = view.signal('yscaleSignal') || [-10, 10];
        const xMinPair = makeInputControl('x-min', view.signal('xMinValue') ?? xScaleSig[0]);
        const xMaxPair = makeInputControl('x-max', view.signal('xMaxValue') ?? xScaleSig[1]);
        const yMinPair = makeInputControl('y-min', view.signal('yMinValue') ?? yScaleSig[0]);
        const yMaxPair = makeInputControl('y-max', view.signal('yMaxValue') ?? yScaleSig[1]);
        const nsPair = makeInputControl('#samples', wOpts['num-samples']);
        const redrawBtn = $('<button/>', { class: 'controller', text: 'Redraw' }).click(async function() {
          const fields = {
            xMinValue: xMinPair[1],
            xMaxValue: xMaxPair[1],
            yMinValue: yMinPair[1],
            yMaxValue: yMaxPair[1],
            numSamples: nsPair[1],
          };
          const parsed = {};
          for (const fk of Object.keys(fields)) {
            const rawStr = String(fields[fk].val() || '').trim();
            const n = Number(rawStr);
            if (!rawStr || !Number.isFinite(n)) {
              fields[fk].addClass('error-bg').removeClass('ok-bg');
              return;
            }
            fields[fk].removeClass('error-bg').addClass('ok-bg');
            parsed[fk] = n;
          }
          if (parsed.xMinValue >= parsed.xMaxValue) {
            fields.xMinValue.addClass('error-bg').removeClass('ok-bg');
            fields.xMaxValue.addClass('error-bg').removeClass('ok-bg');
            return;
          }
          if (parsed.yMinValue >= parsed.yMaxValue) {
            fields.yMinValue.addClass('error-bg').removeClass('ok-bg');
            fields.yMaxValue.addClass('error-bg').removeClass('ok-bg');
            return;
          }
          if (!Number.isInteger(parsed.numSamples) || parsed.numSamples <= 1 || parsed.numSamples > 100000) {
            fields.numSamples.addClass('error-bg').removeClass('ok-bg');
            return;
          }
          for (const fk of Object.keys(parsed)) {
            view.signal(fk, parsed[fk]);
          }
          for (let ci = 0; ci < charts.length; ci++) {
            if (typeof charts[ci].recompute === 'function') {
              await charts[ci].recompute(view, parsed);
            }
          }
          await view.runAsync();
        });
        const controller = $('<div/>');
        jqOverlay.empty();
        jqOverlay.append(controller);
        controller.append(xMinPair[0]).append(xMaxPair[0]).append(yMinPair[0]).append(yMaxPair[0]);
        if (functionPlots.length > 0) {
          controller.append(nsPair[0]);
        }
        controller.append(redrawBtn);
      };
      return {
        $schema: 'https://vega.github.io/schema/vega/v6.json',
        description: wOpts.title,
        title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
        width: wOpts.width,
        height: wOpts.height,
        padding: 0,
        autosize: 'fit',
        background: wOpts.backgroundColor,
        data: data,
        signals: signals,
        scales: scales,
        axes: axes,
        marks: marks,
        legends: legends,
        config: Object.assign({}, VEGA_FONT_CONFIG, {
          legend: Object.assign({}, VEGA_FONT_CONFIG.legend, {
            orient: 'bottom',
            layout: { bottom: { anchor: 'middle' } },
          }),
        }),
        addControls: addControls,
      };
    }

    function buildVegaChartFromRequest(reqVal) {
      const kind = String(chartRecGet(reqVal, 'kind') || '');
      const wOpts = parseChartWindowOptions(chartRecGet(reqVal, 'window'));
      const dRec = chartRecGet(reqVal, 'payload') || chartRecGet(reqVal, 'data');
      let spec;
      if (kind === 'pie-chart') spec = buildPieChartSpec(wOpts, dRec);
      else if (kind === 'bar-chart') spec = buildBarChartSpec(wOpts, dRec);
      else if (kind === 'multi-bar-chart') spec = buildMultiBarChartSpec(wOpts, dRec);
      else if (kind === 'box-plot') spec = buildBoxPlotSpec(wOpts, dRec);
      else if (kind === 'histogram') spec = buildHistogramSpec(wOpts, dRec);
      else if (kind === 'dot-chart') spec = buildDotChartSpec(wOpts, dRec);
      else if (kind === 'categorical-dot-chart') spec = buildCategoricalDotChartSpec(wOpts, dRec);
      else if (kind === 'plot') spec = buildPlotSpec(wOpts, dRec);
      else throw new StaticPyretError('domain-error', 'Unknown chart kind: ' + kind);
      return { spec: spec, width: wOpts.width, height: wOpts.height, windowOpts: wOpts };
    }

    function stringifyVegaSpecClean(spec) {
      return JSON.stringify(
        spec,
        function(k, v) {
          if (k === 'addControls' || k === 'onExit') return undefined;
          if (v && typeof v === 'object' && typeof v.ariaText === 'string') return v.ariaText;
          return v;
        },
        2
      );
    }

    function computeVegaAxisOverlap(view) {
      try {
        const xAxisLabels = view.data('xAxisLabels');
        if (!Array.isArray(xAxisLabels) || xAxisLabels.length === 0) return null;
        let overlapSize = 0;
        for (let i = 0; i < xAxisLabels.length; i++) {
          for (let j = i + 1; j < xAxisLabels.length; j++) {
            if (
              xAxisLabels[i].bounds &&
              xAxisLabels[j].bounds &&
              xAxisLabels[i].bounds.x2 > xAxisLabels[j].bounds.x1
            ) {
              overlapSize = Math.max(overlapSize, j - i);
            }
          }
        }
        return overlapSize + 1;
      } catch (_e) {
        return null;
      }
    }

    function rebuildVegaAxisLabelsSync(view) {
      const cycle = computeVegaAxisOverlap(view);
      if (cycle !== null) {
        try {
          view.signal('xAxisLabelCycleSize', cycle).resize().run();
        } catch (_e) {}
      }
    }

    function rebuildVegaAxisLabelsAsync(view) {
      const cycle = computeVegaAxisOverlap(view);
      if (cycle !== null) {
        try {
          return view.signal('xAxisLabelCycleSize', cycle).resize().runAsync();
        } catch (_e) {}
      }
      return Promise.resolve(view);
    }

    function renderVegaViewToPackedTupleSync(vega, view, targetW, targetH) {
      const w = Math.max(1, Math.round(targetW));
      const h = Math.max(1, Math.round(targetH));
      const outCanvas = createVegaOffscreenCanvas(w, h);
      const externalContext = outCanvas.getContext('2d');
      view.width(w).height(h).signal('titleText', 'spacer').resize().run();
      rebuildVegaAxisLabelsSync(view);
      view.signal('titleText', view.description() || '').resize().run();
      const pad = view.padding();
      const rw = Math.max(1, Math.round((view._viewWidth || w) + pad.left + pad.right));
      const rh = Math.max(1, Math.round((view._viewHeight || h) + pad.top + pad.bottom));
      const ro = [pad.left + view._origin[0], pad.top + view._origin[1]];
      if (outCanvas.width !== rw) outCanvas.width = rw;
      if (outCanvas.height !== rh) outCanvas.height = rh;
      const HeadlessCtr = vega.renderModule('canvas').headless;
      const renderer = new HeadlessCtr(view.loader());
      renderer
        .initialize(null, rw, rh, ro, 1, { externalContext: externalContext, type: 'png' })
        .background(view.background())
        .render(view._scenegraph.root);
      const cw = outCanvas.width;
      const ch = outCanvas.height;
      const imgData = externalContext.getImageData(0, 0, cw, ch);
      const rgba = imgData.data;
      const packed = new Array(cw * ch);
      for (let i = 0; i < cw * ch; i++) {
        const o = i * 4;
        packed[i] = rgba[o] * 16777216 + rgba[o + 1] * 65536 + rgba[o + 2] * 256 + rgba[o + 3];
      }
      return { canvas: outCanvas, tuple: mkTuple([cw, ch, mkRawArray(packed)]) };
    }

    function renderVegaSpecToPackedTupleSync(spec, width, height) {
      const vega = getVegaLib();
      const cleanSpec = Object.assign({}, spec);
      delete cleanSpec.addControls;
      delete cleanSpec.onExit;
      const view = new vega.View(vega.parse(cleanSpec), { renderer: 'none' });
      const res = renderVegaViewToPackedTupleSync(vega, view, width, height);
      try { view.finalize(); } catch (_e) {}
      return res;
    }

    function openInteractiveVegaModal(built, target, doc, win, restarter) {
      const vega = getVegaLib();
      const $ = win.$;
      const rootEl = doc.createElement('div');
      rootEl.className = 'repl-chart-interactive';
      const chartEl = doc.createElement('div');
      chartEl.style.position = 'relative';
      chartEl.style.display = 'inline-block';
      const overlayEl = doc.createElement('div');
      overlayEl.style.position = 'relative';
      rootEl.appendChild(chartEl);
      rootEl.appendChild(overlayEl);
      let curW = built.width;
      let curH = built.height;
      let tooltipCall = undefined;
      if (win.vegaTooltip && typeof win.vegaTooltip.Handler === 'function') {
        const vt = win.vegaTooltip;
        const handler = new vt.Handler({
          formatTooltip: function(value, valueToHtml, maxDepth, baseURL) {
            let ans;
            if (value && typeof value === 'object' && Array.isArray(value.title)) {
              const rest = Object.assign({}, value);
              const titleArr = rest.title;
              delete rest.title;
              const titleStr = '<h2>' + titleArr.map(valueToHtml).join('<br/>') + '</h2>';
              const restStr = vt.formatValue(rest, valueToHtml, maxDepth, baseURL);
              ans = titleStr + restStr;
            } else {
              ans = vt.formatValue(value, valueToHtml, maxDepth, baseURL);
            }
            ans = ans.split('<table></table>').join('');
            ans = ans.split('<table>').join('<table class="pyret-row">');
            ans = ans.split('<td class="value">').join('<td class="value replTextOutput"> ');
            return ans;
          },
        });
        const rawTooltipCall = handler.call;
        const bumpTooltipZIndex = function() {
          const minZ = String(Math.max(15200, vegaModalZIndex + 100));
          if (handler && handler.el && handler.el.style) {
            handler.el.style.zIndex = minZ;
          }
          const tipEl = doc.getElementById('vg-tooltip-element');
          if (tipEl && tipEl.style) {
            tipEl.style.zIndex = minZ;
          }
        };
        bumpTooltipZIndex();
        tooltipCall = function() {
          const r = rawTooltipCall.apply(this, arguments);
          bumpTooltipZIndex();
          return r;
        };
      }
      const addControlsFn = built.spec.addControls;
      const cleanSpec = Object.assign({}, built.spec);
      delete cleanSpec.addControls;
      delete cleanSpec.onExit;
      const view = new vega.View(vega.parse(cleanSpec), {
        container: chartEl,
        renderer: 'svg',
        hover: true,
        tooltip: tooltipCall,
      });
      view.width(curW).height(curH).signal('titleText', view.description() || '').resize();
      let closed = false;
      let resizeTimer = null;
      let jqDiv = null;
      const hideVegaTooltip = function() {
        const tip = doc.getElementById('vg-tooltip-element');
        if (tip && tip.classList) tip.classList.remove('visible');
      };
      const destroyDialogOnly = function() {
        if (resizeTimer !== null) {
          clearTimeout(resizeTimer);
          resizeTimer = null;
        }
        hideVegaTooltip();
        if (jqDiv !== null) {
          const ref = jqDiv;
          jqDiv = null;
          try { ref.dialog('destroy'); } catch (_e) {}
        }
        if (rootEl.parentNode) {
          rootEl.parentNode.removeChild(rootEl);
        }
        try { view.finalize(); } catch (_e) {}
      };
      const drawModalView = function(ui) {
        if (closed) return;
        if (ui && ui.size && ui.originalSize) {
          curW = Math.max(80, curW + (ui.size.width - ui.originalSize.width));
          curH = Math.max(80, curH + (ui.size.height - ui.originalSize.height));
          view.width(curW).height(curH).resize();
        }
        view.runAsync()
          .then(function() { return view.resize().runAsync(); })
          .then(function() { return rebuildVegaAxisLabelsAsync(view); })
          .catch(function() {});
      };
      restarter.onCancel(function() {
        closed = true;
        destroyDialogOnly();
      });
      view.runAsync()
        .then(function() { return rebuildVegaAxisLabelsAsync(view); })
        .then(function() {
          if (closed) return;
          if (typeof addControlsFn === 'function') {
            addControlsFn(view, $(overlayEl), win);
          }
          target.appendChild(rootEl);
          jqDiv = $(rootEl);
          jqDiv.dialog({
            title: '   Interactive Chart',
            position: [5, 5],
            bgiframe: true,
            width: 'auto',
            height: 'auto',
            modal: true,
            closeOnEscape: true,
            overlay: { opacity: 0.5, background: 'black' },
            create: function() {
              const titlebar = jqDiv.prev();
              titlebar.find('.ui-dialog-title').css({ 'white-space': 'pre' });
              const lastBtn = titlebar.find("[role='button']:last");
              let left = parseInt(lastBtn.css('left'), 10);
              if (!Number.isFinite(left)) left = 4;
              left += 27;
              $('<button/>')
                .button({ icons: { primary: 'ui-icon-disk' }, text: false })
                .addClass('ui-dialog-titlebar-close')
                .css('left', String(left) + 'px')
                .attr('title', 'Save this chart')
                .attr('alt', 'Save this chart')
                .click(function() {
                  Promise.resolve(view.toImageURL('png')).then(function(uri) {
                    const dl = doc.createElement('a');
                    dl.href = uri;
                    dl.download = 'chart.png';
                    dl.click();
                  }).catch(function() {});
                })
                .appendTo(titlebar);
            },
            resize: function() {
              if (resizeTimer !== null) clearTimeout(resizeTimer);
              resizeTimer = setTimeout(drawModalView, 100);
            },
            resizeStop: function(_ev, ui) {
              if (resizeTimer !== null) clearTimeout(resizeTimer);
              resizeTimer = setTimeout(drawModalView, 100, ui);
            },
            close: function() {
              if (closed) return;
              closed = true;
              hideVegaTooltip();
              let snapW = curW;
              let snapH = curH;
              const svgEl = chartEl.querySelector('svg');
              if (svgEl && typeof svgEl.getBoundingClientRect === 'function') {
                const bbox = svgEl.getBoundingClientRect();
                if (bbox.width > 10 && bbox.height > 10) {
                  snapW = Math.round(bbox.width);
                  snapH = Math.round(bbox.height);
                }
              }
              let tupleOut;
              try {
                tupleOut = renderVegaViewToPackedTupleSync(vega, view, snapW, snapH).tuple;
              } catch (err) {
                destroyDialogOnly();
                restarter.error(err);
                return;
              }
              destroyDialogOnly();
              restarter.resume(tupleOut);
            },
          });
          try {
            jqDiv.dialog('widget').draggable({ containment: 'none', scroll: false });
          } catch (_e) {}
          drawModalView();
          const dialogMain = jqDiv.parent();
          dialogMain.css({ 'z-index': vegaModalZIndex + 1 });
          dialogMain.prev().css({ 'z-index': vegaModalZIndex });
          vegaModalZIndex += 2;
          const tipEl = doc.getElementById('vg-tooltip-element');
          if (tipEl && tipEl.style) {
            tipEl.style.zIndex = String(Math.max(15200, vegaModalZIndex + 100));
          }
        })
        .catch(function(err) {
          if (closed) return;
          closed = true;
          destroyDialogOnly();
          restarter.error(err);
        });
    }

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
        err.tag !== 'unmodeled-host' &&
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
        for (let d = Math.min(rt.depth - 1, rt.trace.length - 1); d >= 1; d--) {
          if (rt.trace[d]) {
            pushLocUnique(rt.trace[d]);
          }
        }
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

    async function evalChartPreviewAsync(v) {
      syncHooksFromStore();
      if (!isAdtVal(v)) return undefined;
      if (v.$name === 'chart-window' && typeof chartWindowPreviewFn === 'function') {
        return await rt.runAsync(function() { return chartWindowPreviewFn(v); });
      }
      if (v.$name === 'data-series' && typeof dataSeriesPreviewFn === 'function') {
        return await rt.runAsync(function() { return dataSeriesPreviewFn(v); });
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
      trace: new Array(256),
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
      evalChartPreviewAsync: evalChartPreviewAsync,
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
        const schedule = rOpts.pauseSchedule || opts.pauseSchedule || null;
        const defaultGas = explicitGas
          ? Math.floor(rOpts.gasPerSlice)
          : 1000000;
        const nativeNodeImmediate =
          isNodeEnv && typeof globalThis !== 'undefined' && typeof globalThis.setImmediate === 'function'
            ? globalThis.setImmediate
            : null;
        const timeBudgetYield = !explicitGas && !schedule;
        let lastMacroYieldMs = Date.now();
        let yieldChannel = null;
        const yieldMacroTask = function() {
          if (nativeNodeImmediate !== null) {
            return new Promise(function(resolve) { nativeNodeImmediate(resolve); });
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
