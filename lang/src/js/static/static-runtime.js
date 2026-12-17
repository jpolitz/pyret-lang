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

  if (typeof Error === 'function' && (typeof Error.stackTraceLimit !== 'number' || Error.stackTraceLimit < 256)) {
    Error.stackTraceLimit = 256;
  }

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
  const FIX_MIN = -9000000000000000;
  const FIX_MAX = 9000000000000000;

  function SyncBounce(thunk) {
    this.$syncBounce = true;
    this.thunk = thunk;
    this.conts = [];
  }
  SyncBounce.prototype.then = function(onFulfilled, onRejected) {
    return Promise.resolve().then(this.thunk).then(onFulfilled, onRejected);
  };

  function isPromise(v) {
    return (
      v instanceof Promise ||
      (v !== null && (typeof v === 'object' || typeof v === 'function') && typeof v.then === 'function')
    );
  }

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

  function isOpaqueVal(v) {
    return Boolean(v && typeof v === 'object' && typeof v.$opaque === 'string');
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
          throw new StaticPyretError(
            'equality-failure',
            'Roughnums cannot be compared for equality (' +
              String(a) +
              ' and ' +
              String(b) +
              "). Consider using 'is-roughly' or 'within' instead."
          );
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

    function allocAdts(adtsMeta) {
      const base = adtsTable.length;
      if (adtsMeta && adtsMeta.length > 0) {
        registerAdts(base, adtsMeta);
      }
      return base;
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
    const adtLegacyMethodHooks = [];
    let eqCtors = null;
    let chartWindowPreviewFn = null;
    let dataSeriesPreviewFn = null;
    let reactorViewFn = null;
    let reactorInteractFn = null;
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
        } else if (
          elems.length === 3 &&
          elems[0] === '__pyret_reactor_ui__' &&
          typeof elems[1] === 'function' &&
          typeof elems[2] === 'function'
        ) {
          reactorViewFn = elems[1];
          reactorInteractFn = elems[2];
        }
      }
    }

    function rtStep(val, cont) {
      if (isPromise(val)) {
        if (val.$syncBounce === true) {
          val.conts.push({ kind: 'map', fn: cont });
          return val;
        }
        return val.then(cont);
      }
      return cont(val);
    }

    function rtCall(thunk) {
      if (--rt.gas <= 0 || rt.depth >= rt.maxDepth) {
        return rt.yieldCall(thunk);
      }
      rt.depth++;
      let r;
      try {
        r = thunk();
      } catch (e) {
        rt.depth--;
        throw e;
      }
      rt.depth--;
      return r;
    }

    function rtMapArray(arr, fn, cont) {
      const out = new Array(arr.length);
      function mapFrom(startIdx) {
        for (let i = startIdx; i < arr.length; i++) {
          const r = fn(arr[i], i);
          if (isPromise(r)) {
            if (r.$syncBounce === true) {
              const idxNow = i;
              r.conts.push({
                kind: 'map',
                fn: function(ans) {
                  out[idxNow] = ans;
                  return mapFrom(idxNow + 1);
                },
              });
              return r;
            }
            return (async function(idxAsync, firstP) {
              out[idxAsync] = await firstP;
              for (let j = idxAsync + 1; j < arr.length; j++) {
                const rj = fn(arr[j], j);
                out[j] = isPromise(rj) ? await rj : rj;
              }
              return cont(out);
            })(i, r);
          }
          out[i] = r;
        }
        return cont(out);
      }
      return mapFrom(0);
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
      if (isOpaqueVal(v)) return '<opaque:' + v.$opaque + '>';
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
      if (isOpaqueVal(v)) return '<opaque:' + v.$opaque + '>';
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
      if (rt.activeRunDepth === 0 && rt.depth === 0) {
        return rt.runSync(function() { return formatValuePausableInner(v, false, [], { next: 1 }, false); });
      }
      return formatValueSync(v, false, [], false);
    }

    function toReprVal(v) {
      syncHooksFromStore();
      if (rt.activeRunDepth === 0 && rt.depth === 0) {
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

    async function compareSeqPairsAsync(lefts, rights, startIdx, firstPromise, initAcc, mode, numLeaf, seenPairs) {
      let acc = combineKleeneObj(initAcc, await firstPromise);
      if (acc.code === 0) return K_FALSE;
      for (let i = startIdx + 1; i < lefts.length; i++) {
        if (--rt.gas <= 0 || rt.depth >= rt.maxDepth) {
          await rt.yieldTick();
        }
        const r = comparePausable(lefts[i], rights[i], mode, numLeaf, seenPairs);
        const v = isPromise(r) ? await r : r;
        acc = combineKleeneObj(acc, v);
        if (acc.code === 0) return K_FALSE;
      }
      return acc;
    }

      function compareSeqPairsFrom(lefts, rights, startIdx, initAcc, mode, numLeaf, seenPairs) {
      let acc = initAcc;
      for (let i = startIdx; i < lefts.length; i++) {
        if (i > startIdx && (--rt.gas <= 0 || rt.depth >= rt.maxDepth)) {
          return rt.yieldCall(function() {
            return compareSeqPairsFrom(lefts, rights, i, acc, mode, numLeaf, seenPairs);
          });
        }
        const r = comparePausable(lefts[i], rights[i], mode, numLeaf, seenPairs);
        if (isPromise(r)) {
          if (r.$syncBounce === true) {
            const idxNow = i;
            const accNow = acc;
            r.conts.push({
              kind: 'map',
              fn: function(ans) {
                const nextAcc = combineKleeneObj(accNow, ans);
                if (nextAcc.code === 0) return K_FALSE;
                return compareSeqPairsFrom(lefts, rights, idxNow + 1, nextAcc, mode, numLeaf, seenPairs);
              },
            });
            return r;
          }
          return compareSeqPairsAsync(lefts, rights, i, r, acc, mode, numLeaf, seenPairs);
        }
        acc = combineKleeneObj(acc, r);
        if (acc.code === 0) return K_FALSE;
      }
      return acc;
    }

    function compareSeqPairs(lefts, rights, mode, numLeaf, seenPairs) {
      return compareSeqPairsFrom(lefts, rights, 0, K_TRUE, mode, numLeaf, seenPairs);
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
            const pKey = 'o:' + String(curA.$id) + ':' + String(curB.$id);
            if (curA.$id === curB.$id || seenPairs.has(pKey)) return accPrefix;
            const recA = curA;
            const recB = curB;
            const nextSeen = new Set(seenPairs);
            nextSeen.add(pKey);
            const eqCb = makeEqCallback(mode, numLeaf, nextSeen);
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
          const adtHook = adtEqualsHooks.get(curA.$adt);
          if (adtHook !== undefined) {
            const pKey = 'd:' + String(curA.$id) + ':' + String(curB.$id);
            if (
              (curA.$singleton && curB.$singleton && curA.$var === curB.$var) ||
              (!curA.$singleton && (curA.$id === curB.$id || seenPairs.has(pKey)))
            ) {
              return accPrefix;
            }
            const adtA = curA;
            const adtB = curB;
            const nextSeen = new Set(seenPairs);
            if (!curA.$singleton && !curB.$singleton) nextSeen.add(pKey);
            const eqCb = makeEqCallback(mode, numLeaf, nextSeen);
            return rtStep(
              rtCall(function() { return adtHook(adtA, adtB, eqCb); }),
              function(er) { return combineKleeneObj(accPrefix, eqResultToKleene(er)); }
            );
          }
          if (curA.$var !== curB.$var || curA.fields.length !== curB.fields.length) return K_FALSE;
          if (curA.fields.length === 0) return accPrefix;
          if (curA.fields.length === 2 && --rt.gas > 0 && rt.depth < rt.maxDepth) {
            const headRes = comparePausable(curA.fields[0], curB.fields[0], mode, numLeaf, seenPairs);
            if (isPromise(headRes)) {
              const tailA = curA.fields[1];
              const tailB = curB.fields[1];
              const savedPref = accPrefix;
              return rtStep(headRes, function(ans) {
                const comb = combineKleeneObj(savedPref, ans);
                if (comb.code === 0) return K_FALSE;
                return rtStep(
                  comparePausable(tailA, tailB, mode, numLeaf, seenPairs),
                  function(tr) { return combineKleeneObj(comb, tr); }
                );
              });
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

        if (isOpaqueVal(curA) && isOpaqueVal(curB)) {
          return curA.$id === curB.$id ? accPrefix : K_FALSE;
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
      if (isOpaqueVal(a) && isOpaqueVal(b)) return a.$id === b.$id;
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
    const dynNodeRequire = isNodeEnv
      ? ((typeof module !== 'undefined' && module.require) ? module.require.bind(module) : require)
      : null;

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

    function createOffscreenCanvas(w, h) {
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

    const breakHooks = new Set();
    let registeredImageHooks = null;
    function isImageVal(v) {
      return registeredImageHooks ? Boolean(registeredImageHooks.isImage(v)) : false;
    }
    function getImageDims(img) {
      return registeredImageHooks ? registeredImageHooks.getDims(img) : { w: 0, h: 0 };
    }
    function renderImageOnCanvas(img, canvas) {
      if (!registeredImageHooks) return { width: 0, height: 0, ctx2d: null };
      return registeredImageHooks.renderOnCanvas(img, canvas);
    }
    function renderImageToContainer(img, container) {
      if (!registeredImageHooks) return null;
      return registeredImageHooks.renderToContainer(img, container);
    }
    function rasterizeImageToRgba(img) {
      if (!registeredImageHooks) return { width: 0, height: 0, rgba: new Uint8Array(0) };
      return registeredImageHooks.rasterizeRgba(img);
    }
    function fetchUrlTextRuntime(rawUrl) {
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
        if (typeof n === 'number' && typeof m === 'number' && Number.isInteger(n) && Number.isInteger(m) && m !== 0) {
          const r = n % m;
          if (r === 0) return 0;
          return (m < 0 ? (r < 0 ? r : r + m) : (r < 0 ? r + m : r)) || 0;
        }
        requireInt(n, 'num-modulo');
        requireInt(m, 'num-modulo');
        return normalizeNum(jsnums.modulo(n, m, errbacks));
      },
      'num-remainder': function(n, m) {
        return normalizeNum(jsnums.remainder(n, m, errbacks));
      },
      'num-floor': function(n) {
        if (typeof n === 'number' && Number.isInteger(n)) return n === 0 ? 0 : n;
        return normalizeNum(jsnums.floor(n, errbacks));
      },
      'num-ceiling': function(n) {
        if (typeof n === 'number' && Number.isInteger(n)) return n === 0 ? 0 : n;
        return normalizeNum(jsnums.ceiling(n, errbacks));
      },
      'num-truncate': numTruncate,
      'num-round': function(n) {
        if (typeof n === 'number' && Number.isInteger(n)) return n === 0 ? 0 : n;
        return normalizeNum(jsnums.round(n, errbacks));
      },
      'num-round-even': function(n) {
        if (typeof n === 'number' && Number.isInteger(n)) return n === 0 ? 0 : n;
        return normalizeNum(jsnums.roundEven(n, errbacks));
      },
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
        return rtStep(equalAlways(a, b), function(ans) { return !ans; });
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
      'unmodeled-host': function() {
        throw new StaticPyretError('unmodeled-host', 'Unmodeled host operation');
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
      if (isOpaqueVal(v)) {
        return {
          kind: 'opaque',
          tag: v.$opaque,
          id: v.$id,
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

    const locTables = [];
    const scriptModulesMap = new Map();

    function parseStackFrames(stackStr) {
      if (typeof stackStr !== 'string' || !stackStr) return [];
      const lines = stackStr.split('\n');
      const out = [];
      for (let i = 0; i < lines.length; i++) {
        const raw = lines[i].trim();
        if (!raw) continue;
        let fnName = '';
        let locPart = '';
        if (raw.startsWith('at ')) {
          const rest = raw.slice(3).trim();
          if (rest.endsWith(')')) {
            const openIdx = rest.indexOf('(');
            if (openIdx >= 0) {
              fnName = rest.slice(0, openIdx).trim();
              locPart = rest.slice(openIdx + 1, -1);
              if (locPart.startsWith('eval at ')) {
                const commaIdx = locPart.lastIndexOf(', ');
                if (commaIdx >= 0) locPart = locPart.slice(commaIdx + 2);
              }
            } else {
              locPart = rest;
            }
          } else {
            locPart = rest;
          }
        } else {
          const atIdx = raw.indexOf('@');
          if (atIdx >= 0) {
            fnName = raw.slice(0, atIdx).trim();
            locPart = raw.slice(atIdx + 1).trim();
          } else {
            continue;
          }
        }
        const m = /^(.*):(\d+):(\d+)$/.exec(locPart) || /^(.*):(\d+)$/.exec(locPart);
        if (m && m[1]) {
          out.push({ fnName: fnName, scriptId: m[1], line: Number(m[2]) });
        }
      }
      return out;
    }

    function parsePackedLineMap(packedLineMap) {
      const map = new Map();
      if (!packedLineMap) return map;
      const entries = packedLineMap.split(';');
      for (let i = 0; i < entries.length; i++) {
        const item = entries[i];
        if (!item) continue;
        const colon = item.indexOf(':');
        if (colon <= 0) continue;
        const relLine = Number(item.slice(0, colon));
        const rhs = item.slice(colon + 1);
        if (rhs.indexOf(',') < 0) {
          map.set(relLine, Number(rhs));
        } else {
          const parts = rhs.split(',');
          const arr = new Array(parts.length);
          for (let j = 0; j < parts.length; j++) arr[j] = Number(parts[j]);
          map.set(relLine, arr);
        }
      }
      return map;
    }

    function spanEntryPrimary(entry) {
      return Array.isArray(entry) ? entry[0] : entry;
    }

    function spanEntryHas(entry, sIdx) {
      return Array.isArray(entry) ? entry.indexOf(sIdx) >= 0 : entry === sIdx;
    }

    function regLocs(files, packed, anchorLine, totalLines, packedLineMap, calBox) {
      const tIdx = locTables.length;
      const id = (tIdx + 1) * 524288;
      locTables.push({ files: files, packed: packed, spans: null });
      if (typeof anchorLine === 'number' && anchorLine > 0 && typeof totalLines === 'number' && totalLines > 0 && typeof packedLineMap === 'string') {
        let cal = calBox && Array.isArray(calBox) ? calBox[0] : null;
        if (!cal) {
          let probeStack = '';
          const hasLimit = typeof Error === 'function' && 'stackTraceLimit' in Error;
          const prevLimit = hasLimit ? Error.stackTraceLimit : 0;
          try {
            if (hasLimit) Error.stackTraceLimit = 6;
            probeStack = (new Error()).stack || '';
          } finally {
            if (hasLimit) Error.stackTraceLimit = prevLimit;
          }
          const pfs = parseStackFrames(probeStack);
          let regIdx = -1;
          for (let i = 0; i < pfs.length; i++) {
            if (/(?:^|\.)regLocs(?:\b|\[|$)/.test(pfs[i].fnName)) {
              regIdx = i;
              break;
            }
          }
          const caller = pfs[regIdx >= 0 ? regIdx + 1 : 1] || pfs[pfs.length - 1];
          if (caller && caller.scriptId && caller.line > 0) {
            const baseLine = caller.line - anchorLine;
            cal = {
              scriptId: caller.scriptId,
              baseLine: baseLine,
              startLine: baseLine + 1,
              endLine: baseLine + totalLines,
              lineMap: parsePackedLineMap(packedLineMap),
            };
            if (calBox && Array.isArray(calBox)) {
              calBox[0] = cal;
            }
          }
        }
        if (cal) {
          let list = scriptModulesMap.get(cal.scriptId);
          if (!list) {
            list = [];
            scriptModulesMap.set(cal.scriptId, list);
          }
          list.push({
            tIdx: tIdx,
            baseId: id,
            baseLine: cal.baseLine,
            startLine: cal.startLine,
            endLine: cal.endLine,
            lineMap: cal.lineMap,
          });
        }
      }
      return id;
    }

    function locTableIdxOf(loc) {
      if (typeof loc !== 'number' || loc <= 0) return -1;
      if (loc < 1073741824) return (loc >>> 19) - 1;
      const sIdx = loc % 524288;
      return ((loc - sIdx) / 524288) - 1;
    }

    function locSpanIdxOf(loc) {
      if (typeof loc !== 'number' || loc <= 0) return -1;
      return loc < 1073741824 ? (loc & 524287) : (loc % 524288);
    }

    function resolveLoc(loc) {
      if (!loc) return '';
      if (typeof loc === 'string') return loc;
      if (typeof loc === 'number' && loc > 0) {
        let tIdx;
        let sIdx;
        if (loc < 1073741824) {
          tIdx = (loc >>> 19) - 1;
          sIdx = loc & 524287;
        } else {
          sIdx = loc % 524288;
          tIdx = ((loc - sIdx) / 524288) - 1;
        }
        const entry = locTables[tIdx];
        if (!entry) return '';
        if (entry.spans === null) {
          entry.spans = entry.packed ? entry.packed.split(';') : [];
        }
        const raw = entry.spans[sIdx];
        if (!raw) return '';
        const at = raw.indexOf('@');
        if (at < 0) {
          return (entry.files[0] || '') + ':' + raw;
        }
        const fIdx = Number(raw.slice(0, at));
        return (entry.files[fIdx] || '') + ':' + raw.slice(at + 1);
      }
      return String(loc);
    }

    const MAX_PYRET_STACK = 2048;

    function isInternalErrorHelperLoc(ls) {
      return (
        typeof ls === 'string' &&
        (ls.startsWith('error.arr:') || ls.startsWith('static-trove/error.arr:'))
      );
    }

    function extractEmbeddedRuntimeLoc(err) {
      if (!err || err.tag !== 'user-raise' || typeof err.message !== 'string') return '';
      const m =
        /^([^\n:]+:\d+:\d+-\d+:\d+):\s+(?:Evaluating unfinished template expression|cases: nobranch matched|no-cases-matched|no-branches-matched|Uninitialized identifier:|Field not found:)/.exec(
          err.message
        );
      return m ? m[1] : '';
    }

    function appendPyretStackLoc(err, rawLoc) {
      const loc = resolveLoc(rawLoc);
      if (!err || typeof err !== 'object' || !loc || isInternalErrorHelperLoc(loc)) return;
      if (!err.loc || isInternalErrorHelperLoc(err.loc)) err.loc = loc;
      if (!Array.isArray(err.pyretStack)) {
        err.pyretStack = [loc];
        return;
      }
      if (
        err.pyretStack.length < MAX_PYRET_STACK &&
        err.pyretStack[err.pyretStack.length - 1] !== loc
      ) {
        err.pyretStack.push(loc);
      }
    }

    function attachRuntimeTrace(err) {
      if (!err || typeof err !== 'object') return err;
      const rawCurLocStr = resolveLoc(rt.curLoc);
      const curLocStr = isInternalErrorHelperLoc(rawCurLocStr) ? '' : rawCurLocStr;
      const embeddedLoc = extractEmbeddedRuntimeLoc(err);
      if (!Array.isArray(err.pyretStack)) {
        const trace = [];
        const pushLoc = function(rawLs) {
          const ls = resolveLoc(rawLs);
          if (!ls || isInternalErrorHelperLoc(ls) || trace.length >= MAX_PYRET_STACK) return;
          if (trace.length > 0 && trace[trace.length - 1] === ls) return;
          trace.push(ls);
        };
        const frames = typeof err.stack === 'string' ? parseStackFrames(err.stack) : [];
        let sawPyretFrame = false;
        const curTIdx = locTableIdxOf(rt.curLoc);
        const curSIdx = locSpanIdxOf(rt.curLoc);
        for (let fi = 0; fi < frames.length; fi++) {
          const f = frames[fi];
          const modList = scriptModulesMap.get(f.scriptId);
          if (!modList) continue;
          let matchedMod = null;
          for (let mi = modList.length - 1; mi >= 0; mi--) {
            const cand = modList[mi];
            if (f.line >= cand.startLine && f.line <= cand.endLine) {
              matchedMod = cand;
              break;
            }
          }
          if (!matchedMod) continue;
          const relLine = f.line - matchedMod.baseLine;
          const entry = matchedMod.lineMap.get(relLine);
          if (!sawPyretFrame) {
            let candLoc = '';
            if (curTIdx === matchedMod.tIdx && (entry === undefined || spanEntryHas(entry, curSIdx))) {
              candLoc = resolveLoc(rt.curLoc);
            } else if (entry !== undefined) {
              candLoc = resolveLoc(matchedMod.baseId + spanEntryPrimary(entry));
            }
            if (candLoc && !isInternalErrorHelperLoc(candLoc)) {
              sawPyretFrame = true;
              pushLoc(candLoc);
            }
          } else if (entry !== undefined) {
            pushLoc(matchedMod.baseId + spanEntryPrimary(entry));
          }
        }
        if (!sawPyretFrame && curLocStr) {
          pushLoc(curLocStr);
        }
        for (let i = rt.syncTrace.length - 1; i >= 0; i--) {
          pushLoc(rt.syncTrace[i]);
        }
        if (embeddedLoc && (trace.length === 0 || trace[0] !== embeddedLoc)) {
          trace.unshift(embeddedLoc);
        }
        err.pyretStack = trace;
      } else if (embeddedLoc && (err.pyretStack.length === 0 || err.pyretStack[0] !== embeddedLoc)) {
        err.pyretStack.unshift(embeddedLoc);
      }
      if (!err.loc || isInternalErrorHelperLoc(err.loc)) {
        if (embeddedLoc) {
          err.loc = embeddedLoc;
        } else if (Array.isArray(err.pyretStack) && err.pyretStack.length > 0) {
          err.loc = err.pyretStack[0];
        } else if (curLocStr) {
          err.loc = curLocStr;
        }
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

    async function evalSubThunkAsync(thunk) {
      if (rt.activeRunDepth > 0) {
        const raw = thunk();
        return isPromise(raw) ? await raw : raw;
      }
      return await rt.runAsync(thunk);
    }

    async function evalOutputSkeletonAsync(v) {
      syncHooksFromStore();
      if (isRecordVal(v) && Object.prototype.hasOwnProperty.call(v.dict, '_output')) {
        return await evalSubThunkAsync(
          function() {
            const m = getField(v, '_output');
            return m();
          }
        );
      }
      if (isAdtVal(v) && !isImageVal(v)) {
        const hk = adtOutputHooks.get(v.$adt);
        if (hk !== undefined) {
          return await evalSubThunkAsync(function() { return hk(v); });
        }
      }
      return undefined;
    }

    function isReactorVal(v) {
      return Boolean(isAdtVal(v) && v.$name === 'reactor-impl');
    }

    async function evalReactorPreviewAsync(v) {
      syncHooksFromStore();
      if (!isReactorVal(v) || typeof reactorViewFn !== 'function') return undefined;
      return await evalSubThunkAsync(function() { return reactorViewFn(v); });
    }

    async function evalReactorInteractAsync(v) {
      syncHooksFromStore();
      if (!isReactorVal(v) || typeof reactorInteractFn !== 'function') return undefined;
      return await evalSubThunkAsync(function() { return reactorInteractFn(v); });
    }

    async function evalChartPreviewAsync(v) {
      syncHooksFromStore();
      if (!isAdtVal(v)) return undefined;
      if (v.$name === 'chart-window' && typeof chartWindowPreviewFn === 'function') {
        return await evalSubThunkAsync(function() { return chartWindowPreviewFn(v); });
      }
      if (v.$name === 'data-series' && typeof dataSeriesPreviewFn === 'function') {
        return await evalSubThunkAsync(function() { return dataSeriesPreviewFn(v); });
      }
      return undefined;
    }

    async function formatReprAsync(v) {
      syncHooksFromStore();
      return await evalSubThunkAsync(
        function() {
          return formatValuePausableInner(v, true, [], { next: 1 }, false);
        }
      );
    }

    function handleCaughtPyretError(err, handlerFn) {
      attachRuntimeTrace(err);
      if (!isCatchableError(err)) {
        throw err;
      }
      const payload = err.value !== undefined ? err.value : (err.message || err.tag);
      return handlerFn(err.tag, payload, err);
    }

    function runTryCatch(bodyThunk, handlerFn) {
      const savedDepth = rt.depth;
      const baseSyncLen = rt.syncTrace.length;
      let res;
      try {
        res = bodyThunk();
      } catch (err) {
        attachRuntimeTrace(err);
        rt.syncTrace.length = baseSyncLen;
        rt.depth = savedDepth;
        if (!isCatchableError(err)) {
          throw err;
        }
        const payload = err.value !== undefined ? err.value : (err.message || err.tag);
        return handlerFn(err.tag, payload, err);
      }
      if (isPromise(res)) {
        if (res.$syncBounce === true) {
          res.conts.push({ kind: 'catch', handler: handlerFn, baseSyncLen: baseSyncLen });
          return res;
        }
        return res.then(
          undefined,
          function(err) {
            rt.syncTrace.length = baseSyncLen;
            rt.depth = 1;
            return handleCaughtPyretError(err, handlerFn);
          }
        );
      }
      return res;
    }

    const nativeNodeImmediate =
      isNodeEnv && typeof globalThis !== 'undefined' && typeof globalThis.setImmediate === 'function'
        ? globalThis.setImmediate
        : null;
    let sharedYieldChannel = null;
    function yieldMacroTask() {
      if (nativeNodeImmediate !== null) {
        return new Promise(function(resolve) { nativeNodeImmediate(resolve); });
      }
      if (typeof MessageChannel === 'function') {
        if (sharedYieldChannel === null) {
          sharedYieldChannel = new MessageChannel();
        }
        return new Promise(function(resolve) {
          sharedYieldChannel.port1.onmessage = function() {
            sharedYieldChannel.port1.onmessage = null;
            resolve();
          };
          sharedYieldChannel.port2.postMessage(null);
        });
      }
      return new Promise(function(resolve) { setTimeout(resolve, 0); });
    }

    async function yieldTick() {
      if (rt.breakRequested || (rt.activeShouldStop && rt.activeShouldStop())) {
        throw new StaticPyretError('user-break', 'Execution stopped by user');
      }
      const gasExhausted = rt.gas <= 0;
      if (gasExhausted && (!rt.timeBudgetYield || (Date.now() - rt.lastMacroYieldMs) >= 12 || Boolean(rt.activeOnYield))) {
        if (rt.activeOnYield) {
          await rt.activeOnYield();
        }
        await yieldMacroTask();
        rt.lastMacroYieldMs = Date.now();
      } else {
        await Promise.resolve();
      }
      if (rt.breakRequested || (rt.activeShouldStop && rt.activeShouldStop())) {
        throw new StaticPyretError('user-break', 'Execution stopped by user');
      }
      if (gasExhausted) {
        rt.gas = rt.nextSliceGas();
      }
    }

    function yieldThen(resumeFn, pc, savedLocals, loc) {
      if (!rt.inAsyncRun) {
        if (rt.breakRequested || (rt.activeShouldStop && rt.activeShouldStop())) {
          throw new StaticPyretError('user-break', 'Execution stopped by user');
        }
        return new SyncBounce(function() {
          if (loc) rt.curLoc = loc;
          return resumeFn(pc, undefined, savedLocals);
        });
      }
      return (async function() {
        await yieldTick();
        rt.depth = 1;
        rt.trace[1] = 0;
        rt.syncTrace.length = 0;
        if (loc) rt.curLoc = loc;
        try {
          const r = resumeFn(pc, undefined, savedLocals);
          return isPromise(r) ? await r : r;
        } catch (err) {
          attachRuntimeTrace(err);
          throw err;
        } finally {
          rt.depth = 0;
        }
      })();
    }

    function yieldCall(thunk) {
      if (!rt.inAsyncRun) {
        if (rt.breakRequested || (rt.activeShouldStop && rt.activeShouldStop())) {
          throw new StaticPyretError('user-break', 'Execution stopped by user');
        }
        return new SyncBounce(thunk);
      }
      return (async function() {
        await yieldTick();
        rt.depth = 1;
        rt.trace[1] = 0;
        rt.syncTrace.length = 0;
        try {
          const r = thunk();
          return isPromise(r) ? await r : r;
        } catch (err) {
          attachRuntimeTrace(err);
          throw err;
        } finally {
          rt.depth = 0;
        }
      })();
    }

    function awaitThen(p, resumeFn, pc, savedLocals, loc) {
      if (p && p.$syncBounce === true) {
        p.conts.push({ kind: 'resume', fn: resumeFn, pc: pc, l: savedLocals, loc: loc });
        return p;
      }
      return (async function() {
        let ans;
        try {
          ans = await p;
        } catch (err) {
          if (loc && err && typeof err === 'object') {
            appendPyretStackLoc(err, loc);
          }
          throw err;
        }
        if (rt.breakRequested || (rt.activeShouldStop && rt.activeShouldStop())) {
          throw new StaticPyretError('user-break', 'Execution stopped by user');
        }
        rt.depth = 1;
        rt.trace[1] = 0;
        rt.syncTrace.length = 0;
        if (loc) rt.curLoc = loc;
        try {
          const r = resumeFn(pc, ans, savedLocals);
          return isPromise(r) ? await r : r;
        } catch (err) {
          attachRuntimeTrace(err);
          throw err;
        } finally {
          rt.depth = 0;
        }
      })();
    }

    function runModInit(valSlots, valFns, defs, mainFn) {
      function initFrom(startIdx) {
        for (let i = startIdx; i < valFns.length; i++) {
          const v = valFns[i]();
          if (isPromise(v)) {
            if (v.$syncBounce === true) {
              const idxNow = i;
              v.conts.push({
                kind: 'map',
                fn: function(ans) {
                  defs[valSlots[idxNow]] = ans;
                  return initFrom(idxNow + 1);
                },
              });
              return v;
            }
            return (async function(idxAsync, firstP) {
              defs[valSlots[idxAsync]] = await firstP;
              for (let j = idxAsync + 1; j < valFns.length; j++) {
                const vj = valFns[j]();
                defs[valSlots[j]] = isPromise(vj) ? await vj : vj;
              }
              if (mainFn !== null) {
                const m = mainFn();
                return isPromise(m) ? await m : m;
              }
              return NOTHING;
            })(i, v);
          }
          defs[valSlots[i]] = v;
        }
        return mainFn !== null ? mainFn() : NOTHING;
      }
      return initFrom(0);
    }

    function runSteps(steps) {
      if (steps.length === 0) return NOTHING;
      function stepFrom(startIdx) {
        let last = NOTHING;
        for (let i = startIdx; i < steps.length; i++) {
          const r = steps[i]();
          if (isPromise(r)) {
            if (r.$syncBounce === true) {
              const idxNow = i;
              r.conts.push({
                kind: 'map',
                fn: function(ans) {
                  return idxNow + 1 < steps.length ? stepFrom(idxNow + 1) : ans;
                },
              });
              return r;
            }
            return (async function(idxAsync, firstP) {
              let cur = await firstP;
              for (let j = idxAsync + 1; j < steps.length; j++) {
                const rj = steps[j]();
                cur = isPromise(rj) ? await rj : rj;
              }
              return cur;
            })(i, r);
          }
          last = r;
        }
        return last;
      }
      return stepFrom(0);
    }

    function driveSyncValue(initialRes, shouldStop, nextSliceGas) {
      const kstack = [];
      let cur = initialRes;
      for (;;) {
        while (cur && cur.$syncBounce === true) {
          for (let i = cur.conts.length - 1; i >= 0; i--) {
            kstack.push(cur.conts[i]);
          }
          cur.conts.length = 0;
          if (rt.breakRequested || (shouldStop && shouldStop())) {
            throw new StaticPyretError('user-break', 'Execution stopped by user');
          }
          if (rt.gas <= 0) {
            rt.gas = nextSliceGas();
          }
          rt.depth = 1;
          rt.trace[1] = 0;
          rt.syncTrace.length = 0;
          try {
            cur = cur.thunk();
          } catch (stepErr) {
            attachRuntimeTrace(stepErr);
            for (let ki = kstack.length - 1; ki >= 0; ki--) {
              if (kstack[ki].loc) appendPyretStackLoc(stepErr, kstack[ki].loc);
            }
            rt.depth = 0;
            if (!isCatchableError(stepErr)) {
              throw stepErr;
            }
            let caught = null;
            while (kstack.length > 0) {
              const top = kstack.pop();
              if (top.kind === 'catch') {
                caught = top;
                break;
              }
            }
            if (caught === null) {
              throw stepErr;
            }
            rt.syncTrace.length = caught.baseSyncLen;
            const payload = stepErr.value !== undefined ? stepErr.value : (stepErr.message || stepErr.tag);
            cur = new SyncBounce(function() {
              return caught.handler(stepErr.tag, payload, stepErr);
            });
          }
        }
        if (isPromise(cur)) {
          throw new StaticPyretError('host-io', 'Async host operation requires async execution mode');
        }
        let nextCont = null;
        while (kstack.length > 0) {
          const top = kstack.pop();
          if (top.kind !== 'catch') {
            nextCont = top;
            break;
          }
        }
        if (nextCont === null) {
          return cur;
        }
        if (rt.breakRequested || (shouldStop && shouldStop())) {
          throw new StaticPyretError('user-break', 'Execution stopped by user');
        }
        if (rt.gas <= 0) {
          rt.gas = nextSliceGas();
        }
        rt.depth = 1;
        rt.trace[1] = 0;
        rt.syncTrace.length = 0;
        if (nextCont.loc) rt.curLoc = nextCont.loc;
        try {
          if (nextCont.kind === 'resume') {
            cur = nextCont.fn(nextCont.pc, cur, nextCont.l);
          } else {
            cur = nextCont.fn(cur);
          }
        } catch (contErr) {
          attachRuntimeTrace(contErr);
          for (let ki = kstack.length - 1; ki >= 0; ki--) {
            if (kstack[ki].loc) appendPyretStackLoc(contErr, kstack[ki].loc);
          }
          rt.depth = 0;
          if (!isCatchableError(contErr)) {
            throw contErr;
          }
          let caught = null;
          while (kstack.length > 0) {
            const top = kstack.pop();
            if (top.kind === 'catch') {
              caught = top;
              break;
            }
          }
          if (caught === null) {
            throw contErr;
          }
          rt.syncTrace.length = caught.baseSyncLen;
          const payload = contErr.value !== undefined ? contErr.value : (contErr.message || contErr.tag);
          cur = new SyncBounce(function() {
            return caught.handler(contErr.tag, payload, contErr);
          });
        }
      }
    }

    const rt = {
      NOTHING: NOTHING,
      isPromise: isPromise,
      StaticPyretError: StaticPyretError,
      jsnums: jsnums,
      errbacks: errbacks,
      prims: prims,
      g: globalDefs,
      adts: adtsTable,
      singletons: singletonsTable,
      registerAdts: registerAdts,
      allocAdts: allocAdts,
      regLocs: regLocs,
      resolveLoc: resolveLoc,
      gas: typeof opts.initialGas === 'number' ? opts.initialGas : 1000000,
      depth: 0,
      maxDepth: typeof opts.maxDepth === 'number' ? opts.maxDepth : 64,
      curLoc: 0,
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
      breakRequested: false,
      inAsyncRun: true,
      activeRunDepth: 0,
      timeBudgetYield: true,
      lastMacroYieldMs: Date.now(),
      activeOnYield: null,
      activeShouldStop: null,
      nextSliceGas: function() { return 1000000; },
      activePauseCancels: new Set(),
      yieldTick: yieldTick,
      yieldThen: yieldThen,
      yieldCall: yieldCall,
      awaitThen: awaitThen,
      runModInit: runModInit,
      runSteps: runSteps,
      driveSync: function(v) {
        return driveSyncValue(v, rt.activeShouldStop, rt.nextSliceGas);
      },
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
      numEqual: prims['num-equal'],
      isAdt: isAdt,
      isVariant: isVariant,
      toStringVal: toStringVal,
      toReprVal: toReprVal,
      formatReprAsync: formatReprAsync,
      hasOutputHook: hasOutputHook,
      evalOutputSkeletonAsync: evalOutputSkeletonAsync,
      evalChartPreviewAsync: evalChartPreviewAsync,
      isReactorVal: isReactorVal,
      evalReactorPreviewAsync: evalReactorPreviewAsync,
      evalReactorInteractAsync: evalReactorInteractAsync,
      unrollSeqItems: unrollSeqItems,
      isRecordVal: isRecordVal,
      isTupleVal: isTupleVal,
      isAdtVal: isAdtVal,
      isRowVal: isRowVal,
      isTableVal: isTableVal,
      isRefVal: isRefVal,
      isRawArrayVal: isRawArrayVal,
      isMethVal: isMethVal,
      registerAdtLegacyMethods: function(predFn, methodsObj) {
        adtLegacyMethodHooks.push({ pred: predFn, methods: methodsObj });
      },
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
        if (breakHooks.size > 0) {
          const bks = Array.from(breakHooks);
          for (let i = 0; i < bks.length; i++) {
            try { bks[i](); } catch (_e) {}
          }
        }
        if (rt.activePauseCancels.size > 0) {
          const cancels = Array.from(rt.activePauseCancels);
          rt.activePauseCancels.clear();
          for (let i = 0; i < cancels.length; i++) {
            cancels[i]();
          }
        }
      },
      pauseStack: function(setupFn) {
        if (!rt.inAsyncRun) {
          throw new StaticPyretError('host-io', 'Async host operation requires async execution mode');
        }
        return new Promise(function(resolve, reject) {
          let settled = false;
          let cleanupCancel = null;
          const cancelEntry = function() {
            if (settled) return;
            settled = true;
            rt.activePauseCancels.delete(cancelEntry);
            if (cleanupCancel) {
              try { cleanupCancel(); } catch (_e) {}
            }
            reject(new StaticPyretError('user-break', 'Execution stopped by user'));
          };
          const restarter = {
            resume: function(val) {
              if (settled) return;
              settled = true;
              rt.activePauseCancels.delete(cancelEntry);
              if (rt.gas <= 0) {
                rt.gas = rt.nextSliceGas();
              }
              resolve(val);
            },
            error: function(err) {
              if (settled) return;
              settled = true;
              rt.activePauseCancels.delete(cancelEntry);
              reject(err);
            },
            onCancel: function(fn) {
              cleanupCancel = fn;
            },
          };
          rt.activePauseCancels.add(cancelEntry);
          if (rt.breakRequested || (rt.activeShouldStop && rt.activeShouldStop())) {
            cancelEntry();
            return;
          }
          try {
            setupFn(restarter);
          } catch (e) {
            restarter.error(e);
          }
        });
      },
      reset: function() {
        rt.breakRequested = false;
        rt.activePauseCancels.clear();
        rt.depth = 0;
        rt.trace[0] = 0;
        rt.trace[1] = 0;
        rt.curLoc = 0;
        rt.syncTrace.length = 0;
      },
      runSync: function(entryFn, runOpts) {
        const rOpts = runOpts || {};
        const shouldStop = rOpts.shouldStop || null;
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
        const prevInAsync = rt.inAsyncRun;
        const prevMaxDepth = rt.maxDepth;
        const prevShouldStop = rt.activeShouldStop;
        const prevNextSliceGas = rt.nextSliceGas;
        rt.reset();
        rt.inAsyncRun = false;
        rt.maxDepth = typeof rOpts.maxDepth === 'number'
          ? rOpts.maxDepth
          : (typeof opts.maxDepth === 'number' ? opts.maxDepth : 64);
        rt.activeShouldStop = shouldStop;
        rt.nextSliceGas = nextSliceGas;
        rt.gas = initRunGas;
        rt.activeRunDepth++;
        try {
          if (rt.breakRequested || (shouldStop && shouldStop())) {
            throw new StaticPyretError('user-break', 'Execution stopped by user');
          }
          const steps = Array.isArray(entryFn) ? entryFn : [entryFn];
          const res = runSteps(steps);
          return driveSyncValue(res, shouldStop, nextSliceGas);
        } catch (err) {
          attachRuntimeTrace(err);
          throw err;
        } finally {
          rt.activeRunDepth--;
          rt.depth = 0;
          rt.inAsyncRun = prevInAsync;
          rt.maxDepth = prevMaxDepth;
          rt.activeShouldStop = prevShouldStop;
          rt.nextSliceGas = prevNextSliceGas;
        }
      },
      runAsync: async function(entryFn, runOpts) {
        const rOpts = runOpts || {};
        const explicitGas = typeof rOpts.gasPerSlice === 'number' && rOpts.gasPerSlice >= 1;
        const schedule = rOpts.pauseSchedule || opts.pauseSchedule || null;
        const defaultGas = explicitGas
          ? Math.floor(rOpts.gasPerSlice)
          : 1000000;
        const nextSliceGas = function() {
          if (schedule && typeof schedule.initialGas === 'function') {
            return Math.max(1, Math.floor(schedule.initialGas()));
          }
          return defaultGas;
        };
        const initRunGas = (schedule && typeof schedule.initialRunGas === 'function')
          ? Math.max(1, Math.floor(schedule.initialRunGas()))
          : nextSliceGas();
        const prevInAsync = rt.inAsyncRun;
        const prevMaxDepth = rt.maxDepth;
        const prevOnYield = rt.activeOnYield;
        const prevShouldStop = rt.activeShouldStop;
        const prevTimeBudget = rt.timeBudgetYield;
        const prevNextSliceGas = rt.nextSliceGas;
        rt.reset();
        rt.inAsyncRun = true;
        rt.maxDepth = typeof rOpts.maxDepth === 'number'
          ? rOpts.maxDepth
          : (typeof opts.maxDepth === 'number' ? opts.maxDepth : 64);
        rt.activeOnYield = rOpts.onYield || null;
        rt.activeShouldStop = rOpts.shouldStop || null;
        rt.timeBudgetYield = !explicitGas && !schedule;
        rt.lastMacroYieldMs = Date.now();
        rt.nextSliceGas = nextSliceGas;
        rt.gas = initRunGas;
        rt.activeRunDepth++;
        try {
          if (rt.breakRequested || (rt.activeShouldStop && rt.activeShouldStop())) {
            throw new StaticPyretError('user-break', 'Execution stopped by user');
          }
          const steps = Array.isArray(entryFn) ? entryFn : [entryFn];
          const res = runSteps(steps);
          return isPromise(res) ? await res : res;
        } catch (err) {
          attachRuntimeTrace(err);
          throw err;
        } finally {
          rt.activeRunDepth--;
          rt.depth = 0;
          rt.activePauseCancels.clear();
          rt.inAsyncRun = prevInAsync;
          rt.maxDepth = prevMaxDepth;
          rt.activeOnYield = prevOnYield;
          rt.activeShouldStop = prevShouldStop;
          rt.timeBudgetYield = prevTimeBudget;
          rt.nextSliceGas = prevNextSliceGas;
        }
      },
      toCanonicalValue: toCanonicalValue,
      getStoreCells: function() { return storeCells; },
    };

    function findStdAdtId(adtName, firstVarName) {
      for (let i = 0; i < adtsTable.length; i++) {
        const meta = adtsTable[i];
        if (
          meta &&
          meta.name === adtName &&
          Array.isArray(meta.variants) &&
          meta.variants.length >= 2 &&
          meta.variants[0].name === firstVarName
        ) {
          return i;
        }
      }
      throw new StaticPyretError('domain-error', 'ADT ' + adtName + ' is not initialized in runtime');
    }

    const ffiHandle = {
      NOTHING: NOTHING,
      isPromise: isPromise,
      then: function(val, onFulfilled) {
        if (!isPromise(val)) {
          return onFulfilled(val);
        }
        if (val && val.$syncBounce === true) {
          val.conts.push({ kind: 'map', fn: onFulfilled });
          return val;
        }
        return (async function() {
          const ans = await val;
          if (rt.breakRequested || (rt.activeShouldStop && rt.activeShouldStop())) {
            throw new StaticPyretError('user-break', 'Execution stopped by user');
          }
          rt.depth = 1;
          rt.syncTrace.length = 0;
          try {
            const r = onFulfilled(ans);
            return isPromise(r) ? await r : r;
          } catch (err) {
            attachRuntimeTrace(err);
            throw err;
          } finally {
            rt.depth = 0;
          }
        })();
      },
      isNumber: isNum,
      isString: function(v) { return typeof v === 'string'; },
      isBoolean: function(v) { return typeof v === 'boolean'; },
      isNothing: function(v) { return v === NOTHING; },
      isTuple: isTupleVal,
      isRecord: isRecordVal,
      isRawArray: isRawArrayVal,
      isRef: isRefVal,
      isTable: isTableVal,
      isRow: isRowVal,
      isAdt: isAdtVal,
      isOpaque: function(v, tag) {
        return isOpaqueVal(v) && (tag === undefined || v.$opaque === tag);
      },
      int: function(n) {
        if (typeof n === 'number' && Number.isInteger(n) && n >= FIX_MIN && n <= FIX_MAX) {
          return normalizeNum(n);
        }
        if (typeof n === 'bigint' || typeof n === 'string') {
          return exactLit(String(n), '1');
        }
        const tr = Math.trunc(Number(n));
        if (!Number.isFinite(tr)) {
          throw new StaticPyretError('domain-error', 'Expected finite integer');
        }
        return exactLit(String(tr), '1');
      },
      rat: function(num, den) {
        return exactLit(String(num), String(den));
      },
      exact: function(n) {
        const f = Number(n);
        if (!Number.isFinite(f) || f === 0) return 0;
        if (Number.isInteger(f) && f >= FIX_MIN && f <= FIX_MAX) return f;
        return normalizeNum(jsnums.toRational(jsnums.fromFixnum(f), errbacks));
      },
      rough: function(n) {
        const f = Number(n);
        if (!Number.isFinite(f)) {
          throw new StaticPyretError('domain-error', 'Expected finite Roughnum');
        }
        return jsnums.makeRoughnum(f, errbacks);
      },
      toFloat: function(n) {
        return typeof n === 'number' ? n : jsnums.toFixnum(n, errbacks);
      },
      toFixnum: function(n) {
        const f = typeof n === 'number' ? n : jsnums.toFixnum(n, errbacks);
        if (!Number.isFinite(f)) {
          throw new StaticPyretError('domain-error', 'Expected finite number');
        }
        return f;
      },
      isRoughnum: function(n) {
        return Boolean(jsnums.isRoughnum(n));
      },
      isInteger: function(n) {
        return typeof n === 'number' ? Number.isInteger(n) : Boolean(jsnums.isInteger(n));
      },
      numAdd: prims['num-add'],
      numSub: prims['num-sub'],
      numMul: prims['num-mul'],
      numDiv: prims['num-div'],
      tuple: function(elems) {
        return mkTuple(Array.isArray(elems) ? elems.slice() : Array.from(elems));
      },
      record: function(fields) {
        return mkRecord(Object.entries(fields || {}));
      },
      getField: function(rec, name) {
        return getField(rec, name);
      },
      rawArray: function(elems) {
        return mkRawArray(Array.isArray(elems) ? elems.slice() : Array.from(elems));
      },
      toArray: function(seq) {
        if (isRawArrayVal(seq)) return seq.arr.slice();
        if (isAdtVal(seq)) return unrollSeqItems(seq);
        if (Array.isArray(seq)) return seq.slice();
        return [];
      },
      list: function(elems) {
        const arr = Array.isArray(elems) ? elems : Array.from(elems);
        const listAdtId = findStdAdtId('List', 'empty');
        let acc = singletonsTable[listAdtId][0];
        for (let i = arr.length - 1; i >= 0; i--) {
          acc = mkAdt2(listAdtId, 1, 'link', arr[i], acc);
        }
        return acc;
      },
      none: function() {
        const optAdtId = findStdAdtId('Option', 'none');
        return singletonsTable[optAdtId][0];
      },
      some: function(val) {
        const optAdtId = findStdAdtId('Option', 'none');
        return mkAdt1(optAdtId, 1, 'some', val);
      },
      left: function(val) {
        const eitherAdtId = findStdAdtId('Either', 'left');
        return mkAdt1(eitherAdtId, 0, 'left', val);
      },
      right: function(val) {
        const eitherAdtId = findStdAdtId('Either', 'left');
        return mkAdt1(eitherAdtId, 1, 'right', val);
      },
      table: function(cols, rows) {
        const c = Array.isArray(cols) ? cols.slice() : Array.from(cols);
        const r = (Array.isArray(rows) ? rows : Array.from(rows)).map(function(row) {
          return Array.isArray(row) ? row.slice() : Array.from(row);
        });
        return mkTable(c, r);
      },
      opaque: function(tag, val) {
        return { $opaque: String(tag), $id: nextAllocId++, val: val };
      },
      unwrapOpaque: function(val, expectedTag) {
        if (!isOpaqueVal(val) || (expectedTag !== undefined && val.$opaque !== expectedTag)) {
          throw new StaticPyretError(
            'domain-error',
            'Expected opaque handle' + (expectedTag ? ' <' + expectedTag + '>' : '')
          );
        }
        return val.val;
      },
      pause: function(setupFn) {
        return rt.pauseStack(setupFn);
      },
      raise: function(message) {
        rt.raiseUser(message);
      },
      hostError: function(message) {
        throw new StaticPyretError('host-io', String(message));
      },
      formatRepr: function(val) {
        return toReprPausable(val);
      },
      formatString: function(val) {
        return toStringPausable(val);
      },
      host: {
        getOutputContainer: function() {
          return opts.outputContainer || (typeof document !== 'undefined' ? document.getElementById('output') : null);
        },
        isModalSuppressed: function() {
          const t = opts.outputContainer || (typeof document !== 'undefined' ? document.getElementById('output') : null);
          return typeof opts.suppressInteractiveModal === 'function'
            ? Boolean(opts.suppressInteractiveModal())
            : Boolean(t && t.isConnected === false);
        },
        hasVirtualFs: hasVirtualFs,
        runtimeOptions: opts,
        readVirtualFile: function(p) {
          const k = vfsKey(p);
          return Object.prototype.hasOwnProperty.call(vfsFiles, k) ? vfsFiles[k] : undefined;
        },
        writeVirtualFile: function(p, content) {
          const k = vfsKey(p);
          vfsFiles[k] = String(content);
          let d = posixDirname(k);
          while (d && !vfsDirs.has(d)) {
            vfsDirs.add(d);
            if (d === '/') break;
            d = posixDirname(d);
          }
        },
        fetchUrlText: fetchUrlTextRuntime,
        onBreak: function(fn) {
          breakHooks.add(fn);
          return function() { breakHooks.delete(fn); };
        },
      },
      image: {
        isImage: isImageVal,
        getDims: getImageDims,
        createCanvas: createOffscreenCanvas,
        renderOnCanvas: renderImageOnCanvas,
        renderToContainer: renderImageToContainer,
        rasterizeRgba: rasterizeImageToRgba,
        registerRenderer: function(hooks) {
          registeredImageHooks = hooks;
        },
      },
      rawRuntime: rt,
    };

    const legacyJsRuntime = {
      nothing: NOTHING,
      jsnums: jsnums,
      makeNumber: function(n) {
        if (typeof n === 'number' && Number.isInteger(n) && n >= FIX_MIN && n <= FIX_MAX) {
          return normalizeNum(n);
        }
        return normalizeNum(jsnums.fromFixnum(Number(n)));
      },
      makeNumberFromString: function(s) {
        return normalizeNum(jsnums.fromString(String(s)));
      },
      makeString: function(s) { return String(s); },
      makeBoolean: function(b) { return Boolean(b); },
      makeFunction: function(fn, name) {
        const wrapped = function() {
          return fn.apply(null, arguments);
        };
        if (name) wrapped.$name = String(name);
        wrapped.app = wrapped;
        return wrapped;
      },
      makeObject: function(dict) {
        return ffiHandle.record(dict || {});
      },
      makeTuple: function(arr) {
        return ffiHandle.tuple(arr || []);
      },
      makeArray: function(arr) {
        return ffiHandle.rawArray(arr || []);
      },
      makeOpaque: function(val) {
        return ffiHandle.opaque('Opaque', val);
      },
      makeModuleReturn: function(vals, types, internal) {
        return { __legacyModuleReturn: true, vals: vals || {}, types: types || {}, internal: internal };
      },
      isNumber: isNum,
      isString: ffiHandle.isString,
      isBoolean: ffiHandle.isBoolean,
      isNothing: ffiHandle.isNothing,
      isObject: isRecordVal,
      isDataValue: isAdtVal,
      isArray: isRawArrayVal,
      isFunction: function(v) { return typeof v === 'function'; },
      isOpaque: isOpaqueVal,
      getField: function(obj, name) {
        if (isAdtVal(obj)) {
          for (let i = 0; i < adtLegacyMethodHooks.length; i++) {
            const entry = adtLegacyMethodHooks[i];
            if (entry.pred(obj) && Object.prototype.hasOwnProperty.call(entry.methods, name)) {
              const fn = entry.methods[name];
              const bound = function() {
                const callArgs = [obj];
                for (let j = 0; j < arguments.length; j++) callArgs.push(arguments[j]);
                const prevAsync = rt.inAsyncRun;
                const prevDepth = rt.depth;
                rt.inAsyncRun = false;
                try {
                  let out = fn.apply(null, callArgs);
                  if (out && out.$syncBounce === true) {
                    out = driveSyncValue(out, rt.activeShouldStop, rt.nextSliceGas);
                  }
                  return out;
                } finally {
                  rt.inAsyncRun = prevAsync;
                  rt.depth = prevDepth;
                }
              };
              bound.app = bound;
              return bound;
            }
          }
        }
        const res = getField(obj, name);
        if (typeof res === 'function' && !res.app) {
          const wrapped = function() {
            const prevAsync = rt.inAsyncRun;
            const prevDepth = rt.depth;
            rt.inAsyncRun = false;
            try {
              let out = res.apply(null, arguments);
              if (out && out.$syncBounce === true) {
                out = driveSyncValue(out, rt.activeShouldStop, rt.nextSliceGas);
              }
              return out;
            } finally {
              rt.inAsyncRun = prevAsync;
              rt.depth = prevDepth;
            }
          };
          wrapped.app = wrapped;
          return wrapped;
        }
        return res;
      },
      getFields: function(obj) {
        return isRecordVal(obj) ? obj.keys.slice() : [];
      },
      hasField: function(obj, name) {
        return Boolean(isRecordVal(obj) && Object.prototype.hasOwnProperty.call(obj.dict, name));
      },
      pauseStack: function(setupFn) {
        return rt.pauseStack(setupFn);
      },
      ffi: {
        isList: function(v) {
          return Boolean(isAdtVal(v) && v.$adt === findStdAdtId('List', 'empty'));
        },
        makeList: ffiHandle.list,
        toArray: ffiHandle.toArray,
        makeNone: ffiHandle.none,
        makeSome: ffiHandle.some,
        makeLeft: ffiHandle.left,
        makeRight: ffiHandle.right,
        throwMessageException: function(msg) {
          rt.raiseUser(String(msg));
        },
      },
    };

    function wrapFfiRuntimeDesc(desc) {
      return { __ffiDesc: true, desc: desc };
    }
    function wrapFfiRuntimeFnDesc(desc) {
      return { __ffiDesc: true, desc: desc, __isFnSpec: true };
    }
    const builtinFfiPkg = {
      t: {
        num: wrapFfiRuntimeDesc({ tag: 'num' }),
        str: wrapFfiRuntimeDesc({ tag: 'str' }),
        bool: wrapFfiRuntimeDesc({ tag: 'bool' }),
        nothing: wrapFfiRuntimeDesc({ tag: 'nothing' }),
        any: wrapFfiRuntimeDesc({ tag: 'any' }),
        list: function(elem) { return wrapFfiRuntimeDesc({ tag: 'list', elem: elem }); },
        option: function(elem) { return wrapFfiRuntimeDesc({ tag: 'option', elem: elem }); },
        either: function(l, r) { return wrapFfiRuntimeDesc({ tag: 'either', left: l, right: r }); },
        rawArray: function(elem) { return wrapFfiRuntimeDesc({ tag: 'raw-array', elem: elem }); },
        ref: function(elem) { return wrapFfiRuntimeDesc({ tag: 'ref', elem: elem }); },
        tuple: function(elems) { return wrapFfiRuntimeDesc({ tag: 'tuple', elems: elems }); },
        record: function(fields) { return wrapFfiRuntimeDesc({ tag: 'record', fields: fields }); },
        table: function(columns) { return wrapFfiRuntimeDesc({ tag: 'table', columns: columns }); },
        row: function(columns) { return wrapFfiRuntimeDesc({ tag: 'row', columns: columns }); },
        fn: function(params, ret) { return wrapFfiRuntimeFnDesc({ tag: 'fn', params: params, ret: ret }); },
        forall: function(params, build) {
          const tvars = params.map(function(nm) { return wrapFfiRuntimeDesc({ tag: 'tvar', name: nm }); });
          const inner = build(tvars);
          const w = { tag: 'forall', params: params.slice(), body: inner };
          return inner && inner.__isFnSpec ? wrapFfiRuntimeFnDesc(w) : wrapFfiRuntimeDesc(w);
        },
        opaque: function(name) { return wrapFfiRuntimeDesc({ tag: 'opaque', name: name }); },
        imported: function(from, name, args) { return wrapFfiRuntimeDesc({ tag: 'imported', from: from, name: name, args: args }); },
        local: function(name, args) { return wrapFfiRuntimeDesc({ tag: 'local', name: name, args: args }); },
        pyret: function(source) { return wrapFfiRuntimeDesc({ tag: 'pyret', source: source }); },
      },
      definePyretModule: function(spec) {
        return Object.assign({}, spec, { __staticPyretFfiModule: true });
      },
      isFfiTypeDesc: function(v) {
        return Boolean(v && typeof v === 'object' && v.__ffiDesc === true && v.desc);
      },
    };

    const jsModEvalCache = createStaticRuntime._jsModEvalCache || (createStaticRuntime._jsModEvalCache = new Map());

    function evaluateJsFfiDescriptorRuntime(uri, source) {
      const cacheKey = uri + '\0' + String(source.length) + '\0' + source;
      if (jsModEvalCache.has(cacheKey)) {
        return jsModEvalCache.get(cacheKey);
      }
      let localNodeReq = null;
      if (isNodeEnv && dynNodeRequire) {
        try {
          const modPkg = dynNodeRequire('module');
          if (modPkg && typeof modPkg.createRequire === 'function' && (uri.startsWith('/') || /^[A-Za-z]:[\/\\]/.test(uri))) {
            localNodeReq = modPkg.createRequire(uri);
          }
        } catch (_e) {}
      }
      const customRequire = function(spec) {
        if (
          spec === 'static-pyret/ffi' ||
          spec === './ffi' ||
          spec === '../ffi' ||
          /[\/\\]static(?:-pyret)?[\/\\]ffi(?:\.js)?$/.test(spec)
        ) {
          return builtinFfiPkg;
        }
        if (localNodeReq) {
          try {
            return localNodeReq(spec);
          } catch (reqErr) {
            if (!dynNodeRequire) throw reqErr;
          }
        }
        if (dynNodeRequire) return dynNodeRequire(spec);
        throw new Error("Cannot require '" + spec + "' in JS FFI module '" + uri + "'");
      };
      const initialExports = {};
      const modBox = { exports: initialExports };
      let amdDefined = false;
      let amdValue = undefined;
      const customDefine = function() {
        amdDefined = true;
        const dArgs = Array.prototype.slice.call(arguments);
        const last = dArgs[dArgs.length - 1];
        if (typeof last === 'function') {
          const depNames = Array.isArray(dArgs[0]) ? dArgs[0] : (Array.isArray(dArgs[1]) ? dArgs[1] : []);
          const depVals = depNames.map(function(nm) {
            if (nm === 'exports') return modBox.exports;
            if (nm === 'module') return modBox;
            if (nm === 'require') return customRequire;
            return customRequire(nm);
          });
          const res = last.apply(null, depVals);
          amdValue = res !== undefined ? res : modBox.exports;
        } else {
          amdValue = last;
        }
      };
      customDefine.amd = {};
      const dirname = uri.indexOf('/') >= 0 ? uri.slice(0, uri.lastIndexOf('/')) : '.';
      const fn = new Function(
        'module',
        'exports',
        'require',
        'define',
        '__filename',
        '__dirname',
        source + '\n//# sourceURL=' + uri
      );
      fn(modBox, initialExports, customRequire, customDefine, uri, dirname);
      let rawMod;
      if (modBox.exports !== initialExports || Object.keys(initialExports).length > 0) {
        rawMod = modBox.exports;
      } else if (amdDefined) {
        rawMod = amdValue;
      } else {
        rawMod = new Function('require', 'return (\n' + source + '\n);\n//# sourceURL=' + uri)(customRequire);
      }
      if (
        rawMod &&
        typeof rawMod === 'object' &&
        rawMod.__staticPyretFfiModule !== true &&
        typeof rawMod.setup !== 'function' &&
        typeof rawMod.theModule !== 'function' &&
        rawMod.default &&
        typeof rawMod.default === 'object'
      ) {
        rawMod = rawMod.default;
      }
      jsModEvalCache.set(cacheKey, rawMod);
      return rawMod;
    }

    function normalizeLegacyExportValue(v) {
      if (typeof v === 'number') {
        if (Number.isInteger(v) && v >= FIX_MIN && v <= FIX_MAX) return normalizeNum(v);
        return normalizeNum(jsnums.fromFixnum(v));
      }
      return v;
    }

    function populateJsFfiExports(exportsMap, exportSlots, isLegacy, ownDefs) {
      const pending = [];
      const useOwn = Array.isArray(ownDefs);
      for (let i = 0; i < exportSlots.length; i++) {
        const slot = exportSlots[i];
        const expName = typeof slot === 'string' ? slot : slot.name;
        const targetIdx = useOwn ? i : slot.defIdx;
        const targetArr = useOwn ? ownDefs : globalDefs;
        let val = exportsMap ? exportsMap[expName] : undefined;
        if (isLegacy) {
          val = normalizeLegacyExportValue(val);
        }
        if (typeof val === 'function' && !val.$name) {
          try { val.$name = expName; } catch (_e) {}
        }
        if (isPromise(val)) {
          pending.push(
            Promise.resolve(val).then(function(resolved) {
              targetArr[targetIdx] = isLegacy ? normalizeLegacyExportValue(resolved) : resolved;
            })
          );
        } else {
          targetArr[targetIdx] = val;
        }
      }
      if (pending.length > 0) {
        return Promise.all(pending).then(function() { return NOTHING; });
      }
      return NOTHING;
    }

    function initJsFfiModule(uri, source, depSpecs, exportSlots, imps, ownDefs) {
      const rawMod = evaluateJsFfiDescriptorRuntime(uri, source);
      const depMap = Object.create(null);
      const positionalDeps = [];
      const hasLinkedImps = Array.isArray(imps);
      for (let i = 0; i < depSpecs.length; i++) {
        const dSpec = depSpecs[i];
        const obj = Object.create(null);
        for (let j = 0; j < dSpec.values.length; j++) {
          const vs = dSpec.values[j];
          let rawSlotVal;
          if (hasLinkedImps && typeof vs.impIdx === 'number') {
            const pair = imps[vs.impIdx];
            rawSlotVal = pair[0][pair[1]];
          } else {
            rawSlotVal = globalDefs[vs.defIdx];
          }
          obj[vs.name] = vs.derefRef && isRefVal(rawSlotVal) ? rawSlotVal.val : rawSlotVal;
        }
        depMap[dSpec.key] = obj;
        const recFields = {
          'provide-plus-types': ffiHandle.record({ values: ffiHandle.record(obj) }),
          values: ffiHandle.record(obj),
        };
        if (
          Object.prototype.hasOwnProperty.call(obj, '_internal-hooks') &&
          typeof rt.getOrInitReactorsInternal === 'function'
        ) {
          const intApi = rt.getOrInitReactorsInternal(obj['_internal-hooks']);
          obj._internal = intApi;
          recFields.internal = intApi;
        } else if (Object.prototype.hasOwnProperty.call(obj, '_internal')) {
          recFields.internal = obj._internal;
        }
        positionalDeps.push(ffiHandle.record(recFields));
      }
      if (rawMod && (rawMod.__staticPyretFfiModule === true || typeof rawMod.setup === 'function')) {
        const out = rawMod.setup(ffiHandle, depMap);
        if (isPromise(out)) {
          return Promise.resolve(out).then(function(resolvedOut) {
            return populateJsFfiExports(resolvedOut, exportSlots, false, ownDefs);
          });
        }
        return populateJsFfiExports(out, exportSlots, false, ownDefs);
      }
      if (rawMod && typeof rawMod.theModule === 'function') {
        const legacyArgs = [legacyJsRuntime, {}, uri].concat(positionalDeps);
        const out = rawMod.theModule.apply(null, legacyArgs);
        const extractVals = function(retObj) {
          const vals = retObj && retObj.__legacyModuleReturn ? retObj.vals : retObj;
          return populateJsFfiExports(vals, exportSlots, true, ownDefs);
        };
        if (isPromise(out)) {
          return Promise.resolve(out).then(extractVals);
        }
        return extractVals(out);
      }
      throw new StaticPyretError('host-io', "Invalid JS FFI module '" + uri + "'");
    }

    rt.ffi = ffiHandle;
    rt.legacyJsRuntime = legacyJsRuntime;
    rt.isOpaqueVal = isOpaqueVal;
    rt.initJsFfiModule = initJsFfiModule;

    return rt;
  }

  return {
    StaticPyretError: StaticPyretError,
    createStaticRuntime: createStaticRuntime,
    floatToBits: floatToBits,
    bitsToFloat: bitsToFloat,
  };
});
