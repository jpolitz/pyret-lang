import { definePyretModule, RuntimeFFI, t } from '../ffi';

const preludeLibModule = definePyretModule({
  provides: {
    values: {
      'fun-arity': t.fn([t.any], t.num),
      'check-table': t.fn([t.any], t.table()),
      'check-row': t.fn([t.any], t.row()),
      'check-adt0': t.forall(['A'], ([A]) => t.fn([A, t.any, t.str, t.str], A)),
    },
  },
  setup(rt: RuntimeFFI) {
    return {
      'fun-arity': (f) => {
        if (typeof f !== 'function') {
          return rt.raise('fun-arity: expected a function');
        }
        return rt.int(f.length);
      },
      'check-table': (x) => {
        if (rt.isTable(x)) {
          return x;
        }
        return rt.then(rt.formatRepr(x), (repr) =>
          rt.raise('check-table: expected a Table, got ' + repr)
        );
      },
      'check-row': (x) => {
        if (rt.isRow(x)) {
          return x;
        }
        return rt.then(rt.formatRepr(x), (repr) =>
          rt.raise('check-row: expected a Row, got ' + repr)
        );
      },
      'check-adt0': (witness, x, fnName, expectedLabel) => {
        if (!rt.isAdt(witness)) {
          return rt.hostError(fnName + ': internal witness is not an ADT value');
        }
        const adtsTable = rt.rawRuntime && rt.rawRuntime.adts;
        const meta = Array.isArray(adtsTable) ? adtsTable[witness.$adt] : undefined;
        if (!meta || (typeof meta.arity === 'number' && meta.arity !== 0)) {
          return rt.hostError(fnName + ': witness ADT must have 0 type parameters');
        }
        if (rt.isAdt(x) && x.$adt === witness.$adt) {
          return x as any;
        }
        return rt.then(rt.formatRepr(x), (repr) =>
          rt.raise(fnName + ': expected ' + expectedLabel + ', got ' + repr)
        );
      },
    };
  },
});

export = preludeLibModule;
