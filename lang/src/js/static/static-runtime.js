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

    const errbacks = {
      throwDivByZero: function(msg) {
        throw new StaticPyretError('div-by-zero', String(msg));
      },
      throwDomainError: function(msg) {
        throw new StaticPyretError('domain-error', String(msg));
      },
      throwSqrtNegative: function(msg) {
        throw new StaticPyretError('domain-error', String(msg));
      },
      throwLogNonPositive: function(msg) {
        throw new StaticPyretError('domain-error', String(msg));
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

    function requireInt(v, who) {
      if (!jsnums.isInteger(v)) {
        throw new StaticPyretError('domain-error', who + ': expected an integer, got ' + String(v));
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

    function toStringVal(v) {
      if (typeof v === 'string') return v;
      if (typeof v === 'boolean') return v ? 'true' : 'false';
      if (v === NOTHING) return 'nothing';
      if (typeof v === 'function') return '<function>';
      if (isNum(v)) return String(v);
      return String(v);
    }

    function toReprVal(v) {
      if (typeof v === 'string') return '"' + escapePyretStringChars(v) + '"';
      if (typeof v === 'boolean') return v ? 'true' : 'false';
      if (v === NOTHING) return 'nothing';
      if (typeof v === 'function') return '<function>';
      if (isNum(v)) return String(v);
      return String(v);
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

    function withinGeneric(tol, a, b, numCmp) {
      checkNonNegTol(tol);
      if (isNum(a) && isNum(b)) {
        return numCmp(tol, a, b);
      }
      if (typeof a === 'string' && typeof b === 'string') return a === b;
      if (typeof a === 'boolean' && typeof b === 'boolean') return a === b;
      if (a === NOTHING && b === NOTHING) return true;
      if (typeof a === 'function' && typeof b === 'function') {
        throw new StaticPyretError('equality-failure', 'Functions cannot be compared for equality');
      }
      return false;
    }

    function equalAlways(a, b) {
      if (isNum(a) && isNum(b)) {
        if (jsnums.isRoughnum(a) || jsnums.isRoughnum(b)) {
          throw new StaticPyretError('equality-failure', 'Roughnums cannot be compared for equality');
        }
        return Boolean(jsnums.equals(a, b, errbacks));
      }
      if (typeof a === 'string' && typeof b === 'string') return a === b;
      if (typeof a === 'boolean' && typeof b === 'boolean') return a === b;
      if (a === NOTHING && b === NOTHING) return true;
      if (typeof a === 'function' && typeof b === 'function') {
        throw new StaticPyretError('equality-failure', 'Functions cannot be compared for equality');
      }
      return false;
    }

    function identical(a, b) {
      if (typeof a === 'function' && typeof b === 'function') {
        throw new StaticPyretError('equality-failure', 'Functions cannot be compared for identity');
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
      return false;
    }

    const prims = {
      'num-add': function(a, b) { return normalizeNum(jsnums.add(a, b, errbacks)); },
      'num-sub': function(a, b) { return normalizeNum(jsnums.subtract(a, b, errbacks)); },
      'num-mul': function(a, b) { return normalizeNum(jsnums.multiply(a, b, errbacks)); },
      'num-div': function(a, b) { return normalizeNum(jsnums.divide(a, b, errbacks)); },
      'num-lt': function(a, b) { return Boolean(jsnums.lessThan(a, b, errbacks)); },
      'num-le': function(a, b) { return Boolean(jsnums.lessThanOrEqual(a, b, errbacks)); },
      'num-gt': function(a, b) { return Boolean(jsnums.greaterThan(a, b, errbacks)); },
      'num-ge': function(a, b) { return Boolean(jsnums.greaterThanOrEqual(a, b, errbacks)); },
      'num-equal': function(a, b) {
        if (jsnums.isRoughnum(a) || jsnums.isRoughnum(b)) {
          throw new StaticPyretError('equality-failure', 'Roughnums cannot be compared for equality');
        }
        return Boolean(jsnums.equals(a, b, errbacks));
      },
      'num-max': function(a, b) { return jsnums.greaterThanOrEqual(a, b, errbacks) ? a : b; },
      'num-min': function(a, b) { return jsnums.lessThanOrEqual(a, b, errbacks) ? a : b; },
      'num-abs': function(n) { return normalizeNum(jsnums.abs(n, errbacks)); },
      'num-sqr': function(n) { return normalizeNum(jsnums.sqr(n, errbacks)); },
      'num-sqrt': function(n) { return normalizeNum(jsnums.sqrt(n, errbacks)); },
      'num-sin': function(n) { return normalizeNum(jsnums.sin(n, errbacks)); },
      'num-cos': function(n) { return normalizeNum(jsnums.cos(n, errbacks)); },
      'num-tan': function(n) { return normalizeNum(jsnums.tan(n, errbacks)); },
      'num-asin': function(n) { return normalizeNum(jsnums.asin(n, errbacks)); },
      'num-acos': function(n) { return normalizeNum(jsnums.acos(n, errbacks)); },
      'num-atan': function(n) { return normalizeNum(jsnums.atan(n, errbacks)); },
      'num-atan2': function(y, x) { return normalizeNum(jsnums.atan2(y, x, errbacks)); },
      'num-exp': function(n) { return normalizeNum(jsnums.exp(n, errbacks)); },
      'num-log': function(n) { return normalizeNum(jsnums.log(n, errbacks)); },
      'num-expt': function(n, p) { return normalizeNum(jsnums.expt(n, p, errbacks)); },
      'num-modulo': function(n, m) { return normalizeNum(jsnums.modulo(n, m, errbacks)); },
      'num-remainder': function(n, m) { return normalizeNum(jsnums.remainder(n, m, errbacks)); },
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
          throw new StaticPyretError('domain-error', 'string-repeat: count cannot be negative');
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
          throw new StaticPyretError('domain-error', 'string-find: target string not found');
        }
        return idx;
      },
      'str-to-upper': function(s) { return s.toUpperCase(); },
      'str-to-lower': function(s) { return s.toLowerCase(); },
      'str-is-number': function(s) {
        return jsnums.fromString(s, errbacks) !== false;
      },
      'str-to-code-point': function(s) {
        if (s.length !== 1) {
          throw new StaticPyretError('domain-error', 'string-to-code-point: expected string of length 1');
        }
        return s.charCodeAt(0);
      },
      'str-from-code-point': function(c) {
        requireInt(c, 'string-from-code-point');
        if (jsnums.lessThan(c, 0, errbacks) || jsnums.greaterThan(c, 65535, errbacks)) {
          throw new StaticPyretError('domain-error', 'string-from-code-point: invalid code point');
        }
        const cp = jsnums.toFixnum(c, errbacks);
        if (cp >= 0xD800 && cp <= 0xDFFF) {
          throw new StaticPyretError('domain-error', 'string-from-code-point: surrogate code point');
        }
        return String.fromCharCode(cp);
      },
      'bool-not': function(b) { return !b; },
      'equal-always': equalAlways,
      'not-equal-always': function(a, b) { return !equalAlways(a, b); },
      'identical': identical,
      'roughly-equal': function(a, b) {
        return withinGeneric(ROUGH_TOL, a, b, numWithinSmooth);
      },
      'within3': function(tol, a, b) {
        return withinGeneric(tol, a, b, numWithinSmooth);
      },
      'within-abs3': function(tol, a, b) {
        return withinGeneric(tol, a, b, numWithinAbs);
      },
      'within-rel3': function(tol, a, b) {
        return withinGeneric(tol, a, b, numWithinRel);
      },
      'to-string': toStringVal,
      'to-repr': toReprVal,
      'is-boolean': function(v) { return typeof v === 'boolean'; },
      'is-number': function(v) { return isNum(v); },
      'is-string': function(v) { return typeof v === 'string'; },
      'is-nothing': function(v) { return v === NOTHING; },
      'is-function': function(v) { return typeof v === 'function'; },
      'print-val': function(v) {
        stdoutFn(toStringVal(v));
        return NOTHING;
      },
    };

    const rt = {
      NOTHING: NOTHING,
      SUSPEND: SUSPEND,
      StaticPyretError: StaticPyretError,
      jsnums: jsnums,
      errbacks: errbacks,
      prims: prims,
      gas: typeof opts.initialGas === 'number' ? opts.initialGas : 1000000000,
      depth: 0,
      maxDepth: typeof opts.maxDepth === 'number' ? opts.maxDepth : 200,
      unwind: [],
      kstack: [],
      stack: [],
      breakRequested: false,
      exactLit: exactLit,
      roughLit: roughLit,
      toStringVal: toStringVal,
      toReprVal: toReprVal,
      setStdout: function(fn) {
        stdoutFn = fn;
      },
      raiseUser: function(val) {
        throw new StaticPyretError('user-raise', toStringVal(val), val);
      },
      breakAll: function() {
        rt.breakRequested = true;
      },
      reset: function() {
        rt.breakRequested = false;
        rt.depth = 0;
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
        rt.reset();
        rt.stack = rt.kstack;
        const sliceGas = typeof rOpts.initialGas === 'number' ? rOpts.initialGas : 1000000000;
        rt.gas = sliceGas;
        rt.kstack.push({ fn: entryResumeFn, pc: 0, l: [] });
        let ans = undefined;
        try {
          while (rt.kstack.length > 0) {
            if (rt.breakRequested || (shouldStop && shouldStop())) {
              throw new StaticPyretError('user-break', 'Execution stopped by user');
            }
            if (rt.gas <= 0) {
              rt.gas = sliceGas;
            }
            const frame = rt.kstack.pop();
            rt.gas--;
            rt.depth = 1;
            const res = frame.fn(frame, ans);
            if (res === SUSPEND) {
              rt.flushUnwind();
            } else {
              ans = res;
            }
          }
          return ans;
        } catch (err) {
          rt.depth = 0;
          rt.unwind.length = 0;
          rt.kstack.length = 0;
          throw err;
        }
      },
      runAsync: async function(entryResumeFn, runOpts) {
        const rOpts = runOpts || {};
        const gasPerSlice = typeof rOpts.gasPerSlice === 'number' && rOpts.gasPerSlice >= 1
          ? Math.floor(rOpts.gasPerSlice)
          : 2000;
        const onYield = rOpts.onYield;
        const shouldStop = rOpts.shouldStop;
        rt.reset();
        rt.stack = rt.kstack;
        rt.gas = gasPerSlice;
        rt.kstack.push({ fn: entryResumeFn, pc: 0, l: [] });
        let ans = undefined;
        try {
          while (rt.kstack.length > 0) {
            if (rt.breakRequested || (shouldStop && shouldStop())) {
              throw new StaticPyretError('user-break', 'Execution stopped by user');
            }
            if (rt.gas <= 0) {
              if (onYield) {
                await onYield();
              }
              await new Promise(function(resolve) { setTimeout(resolve, 0); });
              if (rt.breakRequested || (shouldStop && shouldStop())) {
                throw new StaticPyretError('user-break', 'Execution stopped by user');
              }
              rt.gas = gasPerSlice;
            }
            const frame = rt.kstack.pop();
            rt.gas--;
            rt.depth = 1;
            const res = frame.fn(frame, ans);
            if (res === SUSPEND) {
              rt.flushUnwind();
            } else {
              ans = res;
            }
          }
          return ans;
        } catch (err) {
          rt.depth = 0;
          rt.unwind.length = 0;
          rt.kstack.length = 0;
          throw err;
        }
      },
      toCanonicalValue: function(v) {
        if (v === NOTHING) return { kind: 'nothing' };
        if (typeof v === 'boolean') return { kind: 'bool', val: v };
        if (typeof v === 'string') return { kind: 'str', val: v };
        if (typeof v === 'function') return { kind: 'fun' };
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
        throw new Error('Unrecognized Static Pyret runtime value: ' + String(v));
      },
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
