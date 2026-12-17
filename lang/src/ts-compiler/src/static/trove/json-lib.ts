import { Awaitable, definePyretModule, PAdt, PList, PTuple, RuntimeFFI, t } from '../ffi';

const JsonTy = t.imported<PAdt<'JSON'>>({ builtin: 'json-structs' }, 'JSON');

const jsonLibModule = definePyretModule({
  requires: {
    JS: { builtin: 'json-structs' },
    SD: { builtin: 'string-dict' },
    SDL: { 'js-file': 'string-dict-lib' },
  },
  provides: {
    values: {
      tojson: t.fn([t.any], JsonTy),
    },
  },
  setup(rt: RuntimeFFI, deps) {
    const JS = deps.JS;
    const SD = deps.SD;
    const SDL = deps.SDL;

    function getAdtName(v: PAdt): string {
      const adts = rt.rawRuntime && rt.rawRuntime.adts;
      const meta = Array.isArray(adts) ? adts[v.$adt] : undefined;
      return meta && typeof meta.name === 'string' ? meta.name : '';
    }

    function convertArray(elems: readonly unknown[], active: Set<string>): Awaitable<PAdt<'JSON'>[]> {
      const out = new Array<PAdt<'JSON'>>(elems.length);
      function step(i: number): Awaitable<PAdt<'JSON'>[]> {
        while (i < elems.length) {
          const r = convertVal(elems[i], active);
          if (rt.isPromise(r)) {
            return rt.then(r, (cv) => {
              out[i] = cv;
              return step(i + 1);
            });
          }
          out[i] = r;
          i++;
        }
        return out;
      }
      return step(0);
    }

    function convertPairs(
      pairs: readonly [string, unknown][],
      active: Set<string>
    ): Awaitable<PAdt<'JSON'>> {
      const tuples = new Array<PTuple<[string, PAdt<'JSON'>]>>(pairs.length);
      function step(i: number): Awaitable<PAdt<'JSON'>> {
        while (i < pairs.length) {
          const [k, rawV] = pairs[i];
          const r = convertVal(rawV, active);
          if (rt.isPromise(r)) {
            return rt.then(r, (cv) => {
              tuples[i] = rt.tuple([k, cv]);
              return step(i + 1);
            });
          }
          tuples[i] = rt.tuple([k, r]);
          i++;
        }
        const immBox = SDL['imm-from-raw-pairs'](rt.rawArray(tuples));
        return rt.then(SD['string-dict-impl'](immBox, false), (dict) => JS['j-obj'](dict));
      }
      return step(0);
    }

    function failUnconvertible(v: unknown): Awaitable<never> {
      return rt.then(rt.formatRepr(v), (repr) =>
        rt.raise('Cannot convert value to JSON: ' + repr)
      );
    }

    function withCycleGuard<T>(key: string, active: Set<string>, fn: (next: Set<string>) => Awaitable<T>): Awaitable<T> {
      if (active.has(key)) {
        return rt.raise('Cannot convert cyclic value to JSON');
      }
      const next = new Set(active);
      next.add(key);
      return fn(next);
    }

    function convertVal(v: unknown, active: Set<string>): Awaitable<PAdt<'JSON'>> {
      return rt.then(JS['is-JSON'](v), (isJsonVal) => {
        if (isJsonVal) {
          return v as PAdt<'JSON'>;
        }
        if (rt.isNothing(v)) {
          return JS['j-null'];
        }
        if (rt.isBoolean(v)) {
          return JS['j-bool'](v);
        }
        if (rt.isNumber(v)) {
          return JS['j-num'](v);
        }
        if (rt.isString(v)) {
          return JS['j-str'](v);
        }
        if (rt.isRawArray(v)) {
          return withCycleGuard('arr:' + String(v.$id), active, (next) =>
            rt.then(convertArray(v.arr, next), (items) => JS['j-arr'](rt.list(items)))
          );
        }
        if (rt.isRecord(v)) {
          const pairs: [string, unknown][] = [];
          for (let i = 0; i < v.keys.length; i++) {
            const k = v.keys[i];
            const fv = v.dict[k];
            if (typeof fv === 'function' || Boolean(fv && (fv as any).$meth === true)) {
              return failUnconvertible(v);
            }
            pairs.push([k, fv]);
          }
          return withCycleGuard('rec:' + String(v.$id), active, (next) => convertPairs(pairs, next));
        }
        if (rt.isAdt(v)) {
          const adtName = getAdtName(v);
          if (adtName === 'List' && (v.$name === 'empty' || v.$name === 'link')) {
            const elems = rt.toArray(v as PList<unknown>);
            return rt.then(convertArray(elems, active), (items) => JS['j-arr'](rt.list(items)));
          }
          if (adtName === 'Array' && v.$name === 'array-arr' && v.fields.length === 1 && rt.isRawArray(v.fields[0])) {
            const raw = v.fields[0];
            return withCycleGuard('arr:' + String(raw.$id), active, (next) =>
              rt.then(convertArray(raw.arr, next), (items) => JS['j-arr'](rt.list(items)))
            );
          }
          if (adtName === 'AnyStringDict') {
            if (v.$name === 'string-dict-impl' && v.fields.length >= 1) {
              const rawItems = rt.toArray(SDL['imm-items'](v.fields[0])) as PTuple<[string, unknown]>[];
              const pairs: [string, unknown][] = rawItems.map((p) => [String(p.elems[0]), p.elems[1]]);
              return convertPairs(pairs, active);
            }
            if (v.$name === 'mutable-string-dict-impl' && v.fields.length >= 1 && rt.isAdt(v.fields[0])) {
              const mutCell = v.fields[0];
              const mutBox = mutCell.fields[0] as any;
              const cid = mutBox && typeof mutBox.$id === 'number' ? String(mutBox.$id) : String((mutCell as any).$id ?? 0);
              return withCycleGuard('msd:' + cid, active, (next) => {
                const rawItems = rt.toArray(SDL['mut-items'](mutBox)) as PTuple<[string, unknown]>[];
                const pairs: [string, unknown][] = rawItems.map((p) => [String(p.elems[0]), p.elems[1]]);
                return convertPairs(pairs, next);
              });
            }
          }
        }
        return failUnconvertible(v);
      });
    }

    return {
      tojson: (v) => convertVal(v, new Set()),
    };
  },
});

export = jsonLibModule;
