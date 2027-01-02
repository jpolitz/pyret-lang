import {
  Awaitable,
  definePyretModule,
  FfiTypeDesc,
  FfiTypeDescCore,
  PBoolean,
  PList,
  PNumber,
  PString,
  PTuple,
  RuntimeFFI,
  t,
} from '../ffi';

import type { ReactorFrameView, ReactorInputEvent, ReactorPort } from '../evaluator';

type RawReactorEvent = [string, string, number, number, string, unknown];
type PyretReactorEventTuple = PTuple<[PString, PString, PNumber, PNumber, PString, unknown]>;

interface RegisteredSourceInfo {
  readonly id: number;
  readonly name: string;
  readonly subscribe: (emit: (val: unknown) => void, context: any) => unknown;
  readonly decode: (val: unknown) => unknown;
}

interface RegisteredSinkInfo {
  readonly id: number;
  readonly name: string;
  readonly open: (context: any) => any;
}

function normalizePyretKey(ev: any): string {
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
  if (k === 'Alt') return 'alt';
  if (k === 'Meta') return 'meta';
  if (k === 'Pause') return 'pause';
  if (k === 'Escape') return 'escape';
  if (k === 'PageUp') return 'prior';
  if (k === 'PageDown') return 'next';
  if (k === 'End') return 'end';
  if (k === 'Home') return 'home';
  if (k === 'Insert') return 'insert';
  if (k === 'Delete') return 'delete';
  if (typeof k === 'string' && /^F(?:[1-9]|1[0-2])$/.test(k)) return k.toLowerCase();
  return String(k || '');
}

function packModifierBits(ev: any): number {
  return (
    (ev && ev.shiftKey ? 1 : 0) |
    (ev && ev.altKey ? 2 : 0) |
    (ev && ev.metaKey ? 4 : 0) |
    (ev && ev.ctrlKey ? 8 : 0)
  );
}

function extractKeyCode(ev: any): number {
  const c = ev ? (ev.charCode || ev.keyCode || 0) : 0;
  return Number.isFinite(c) ? Math.trunc(c) : 0;
}

function cleanupReactorSession(session: any, removeDom: boolean): void {
  if (!session || session.closed) return;
  session.closed = true;
  if (Array.isArray(session.closeListeners)) {
    const cls = session.closeListeners.slice();
    session.closeListeners = null;
    for (const cb of cls) {
      if (typeof cb === 'function') {
        try { cb(removeDom); } catch (_e) {}
      }
    }
  }
  if (Array.isArray(session.unsubscribes)) {
    const unsubs = session.unsubscribes;
    session.unsubscribes = null;
    for (const u of unsubs) {
      if (typeof u === 'function') {
        try { u(); } catch (_e) {}
      }
    }
  }
  if (session.sinkSessions instanceof Map) {
    const entries = Array.from(session.sinkSessions.values()) as any[];
    session.sinkSessions.clear();
    for (const entry of entries) {
      if (entry && entry.session && typeof entry.session.close === 'function') {
        try { entry.session.close(); } catch (_e) {}
      }
    }
  }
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

const ReactorStepEventTy = t.tuple([t.str, t.str, t.num, t.num, t.str, t.any]);

const reactorLibModule = definePyretModule({
  provides: {
    values: {
      'has-custom-interact': t.fn([], t.bool),
      'run-custom-interact': t.forall(['W', 'H'], ([W, H]) =>
        t.fn(
          [W, t.list(t.tuple([t.str, H, t.any, t.any, t.any])), t.bool, t.num],
          t.tuple([W, t.list(W), t.list(t.tuple([t.num, H, t.any]))])
        )
      ),
      'reactor-open': t.fn([t.str, t.any, t.any], t.num),
      'reactor-step': t.fn([t.num, t.any, t.num, t.bool, t.bool], ReactorStepEventTy),
      'reactor-send-sink': t.fn([t.num, t.num, t.any], t.nothing),
      'reactor-close': t.fn([t.num, t.bool], t.nothing),
      'reactor-guard': t.forall(['R'], ([R]) => t.fn([t.num, t.fn([], R)], R)),
    },
  },
  setup(rt: RuntimeFFI) {
    const hostOpts = rt.host.runtimeOptions;
    let nextReactorId = 1;
    let nextSourceId = 1;
    let nextSinkId = 1;
    let nextHandlerId = 1;
    let reactorReplayCursor = 0;

    const reactorSessions = new Map<number, any>();
    const reactorReplaySessions = new Map<number, { events: RawReactorEvent[]; idx: number }>();
    const sourceRegistry = new Map<number, RegisteredSourceInfo>();
    const sinkRegistry = new Map<number, RegisteredSinkInfo>();

    let idBoxArr: any[] | null = null;
    let sourceAdtId: number | null = null;
    let sinkAdtId: number | null = null;
    let reactorAdtId: number | null = null;
    let hooksInitialized = false;

    function allocNextIdSync(): number {
      if (idBoxArr && idBoxArr.length > 0) {
        const cur = Math.trunc(rt.toFloat(idBoxArr[0]));
        idBoxArr[0] = rt.int(cur + 1);
        return cur;
      }
      return 100000 + nextSourceId++;
    }

    let externalInteractionHandler: ((init: unknown, handlers: any, tracer: any, messageTracer: any) => unknown) | null = null;

    const scriptedReactorQueue: any[] | null = Array.isArray(hostOpts.reactorEvents)
      ? hostOpts.reactorEvents.slice()
      : null;

    sinkRegistry.set(0, {
      id: 0,
      name: 'spy-on',
      open: () => ({
        send: (message: unknown) => {
          const items = rt.tuple([rt.tuple(['sent', 'reactors', message])]);
          const res = rt.rawRuntime.prims['spy-val']('spy-on', items);
          if (res && typeof res.then === 'function') {
            return res;
          }
          return undefined;
        },
      }),
    });

    rt.host.onBreak(() => {
      for (const sess of reactorSessions.values()) {
        cleanupReactorSession(sess, true);
      }
    });

    function normalizeLegacyPayloads(v: unknown): unknown {
      if (typeof v === 'number') {
        if (Number.isInteger(v)) return rt.int(v);
        return rt.exact(v);
      }
      return v;
    }

    function checkCorePayloadType(sourceName: string, core: FfiTypeDescCore, v: unknown): void {
      const fail = (expected: string): never =>
        rt.raise('Event source ' + JSON.stringify(sourceName) + ' emitted invalid payload: expected ' + expected);
      switch (core.tag) {
        case 'any':
        case 'tvar':
        case 'forall':
        case 'opaque':
        case 'imported':
        case 'local':
        case 'pyret':
          return;
        case 'num':
          if (!rt.isNumber(v)) fail('Number');
          return;
        case 'str':
          if (!rt.isString(v)) fail('String');
          return;
        case 'bool':
          if (!rt.isBoolean(v)) fail('Boolean');
          return;
        case 'nothing':
          if (!rt.isNothing(v)) fail('Nothing');
          return;
        case 'list': {
          if (!rt.isAdt(v)) fail('List');
          const items = rt.toArray(v as any);
          for (let i = 0; i < items.length; i++) {
            checkCorePayloadType(sourceName, core.elem.desc, items[i]);
          }
          return;
        }
        case 'raw-array': {
          if (!rt.isRawArray(v)) return fail('RawArray');
          for (let i = 0; i < v.arr.length; i++) {
            checkCorePayloadType(sourceName, core.elem.desc, v.arr[i]);
          }
          return;
        }
        case 'ref':
          if (!rt.isRef(v)) return fail('Ref');
          if (v.hasVal) checkCorePayloadType(sourceName, core.elem.desc, v.val);
          return;
        case 'tuple': {
          if (!rt.isTuple(v) || v.elems.length !== core.elems.length) {
            return fail('Tuple of length ' + String(core.elems.length));
          }
          for (let i = 0; i < core.elems.length; i++) {
            checkCorePayloadType(sourceName, core.elems[i].desc, v.elems[i]);
          }
          return;
        }
        case 'record': {
          if (!rt.isRecord(v)) return fail('Record');
          for (const k of Object.keys(core.fields)) {
            if (!Object.prototype.hasOwnProperty.call(v.dict, k)) {
              return fail('Record field ' + JSON.stringify(k));
            }
            checkCorePayloadType(sourceName, core.fields[k].desc, v.dict[k]);
          }
          return;
        }
        case 'table':
          if (!rt.isTable(v)) fail('Table');
          return;
        case 'row':
          if (!rt.isRow(v)) fail('Row');
          return;
        case 'option':
        case 'either':
          if (!rt.isAdt(v)) fail(core.tag === 'option' ? 'Option' : 'Either');
          return;
        case 'fn':
          if (typeof v !== 'function') fail('Function');
          return;
      }
    }

    function makeHostPayloadDecoder(
      sourceName: string,
      typeSpec?: FfiTypeDesc<any>,
      validate?: (val: unknown) => unknown
    ): (rawVal: unknown) => unknown {
      return (rawVal: unknown): unknown => {
        let cur = normalizeLegacyPayloads(rawVal);
        if (typeSpec && typeSpec.__ffiDesc === true && typeSpec.desc) {
          checkCorePayloadType(sourceName, typeSpec.desc, cur);
        }
        if (typeof validate === 'function') {
          cur = validate(cur);
        }
        return cur;
      };
    }

    function makeEventSourceInternal(
      name: string,
      subscribe: (emit: (val: unknown) => void, context: any) => unknown,
      shownAs?: {
        constr?: string;
        args?: unknown[];
        type?: FfiTypeDesc<any>;
        validate?: (val: unknown) => unknown;
      }
    ): unknown {
      if (typeof name !== 'string') {
        throw new Error('makeEventSource: name must be a string');
      }
      if (typeof subscribe !== 'function') {
        throw new Error('makeEventSource: subscribe must be a function');
      }
      if (sourceAdtId === null) {
        throw new Error('reactors module ADT hooks not initialized');
      }
      const id = allocNextIdSync();
      const decode = makeHostPayloadDecoder(name, shownAs?.type, shownAs?.validate);
      sourceRegistry.set(id, { id, name, subscribe, decode });
      const constr = shownAs && typeof shownAs.constr === 'string' ? shownAs.constr : 'event-source';
      const argsArr = shownAs && Array.isArray(shownAs.args) ? shownAs.args.map(normalizeLegacyPayloads) : [name];
      return rt.rawRuntime.mkAdt(
        sourceAdtId,
        0,
        [rt.int(id), name, constr, rt.list(argsArr), rt.rawArray([rt.none()]), decode],
        rt.rawRuntime.adts
      );
    }

    function makeTypedEventSourceInternal<E>(
      typeSpec: FfiTypeDesc<E>,
      name: string,
      subscribe: (emit: (val: E) => void, context: any) => unknown,
      shownAs?: { constr?: string; args?: unknown[]; validate?: (val: unknown) => unknown }
    ): unknown {
      return makeEventSourceInternal(name, subscribe as any, {
        constr: shownAs?.constr,
        args: shownAs?.args,
        type: typeSpec,
        validate: shownAs?.validate,
      });
    }

    function isEventSourceInternal(v: unknown): boolean {
      return sourceAdtId !== null && rt.isAdt(v) && (v as any).$adt === sourceAdtId;
    }

    function registerEveryIfNeeded(id: number, v: any): RegisteredSourceInfo | undefined {
      if (!rt.isAdt(v) || !Array.isArray(v.fields) || v.fields.length < 4) return undefined;
      if (v.fields[2] !== 'every') return undefined;
      const argsArr = rt.toArray(v.fields[3]);
      if (argsArr.length < 1 || !rt.isNumber(argsArr[0])) return undefined;
      const delayMs = rt.toFloat(argsArr[0]) * 1000;
      const name = String(v.fields[1]);
      const decode = makeHostPayloadDecoder(name, t.num);
      const info: RegisteredSourceInfo = {
        id,
        name,
        decode,
        subscribe: function(emit) {
          let count = 0;
          const win = typeof (globalThis as any).window !== 'undefined' ? (globalThis as any).window : null;
          const setInt = win && typeof win.setInterval === 'function' ? win.setInterval.bind(win) : setInterval;
          const clrInt = win && typeof win.clearInterval === 'function' ? win.clearInterval.bind(win) : clearInterval;
          const timerId = setInt(function() {
            count += 1;
            emit(rt.int(count));
          }, delayMs);
          return function() {
            clrInt(timerId);
          };
        },
      };
      sourceRegistry.set(id, info);
      return info;
    }

    function getSourceInfoInternal(v: unknown): RegisteredSourceInfo {
      if (sourceAdtId !== null) {
        if (!isEventSourceInternal(v)) {
          rt.raise('Expected EventSource');
        }
        const id = Math.trunc(rt.toFloat((v as any).fields[0]));
        const info = sourceRegistry.get(id) ?? registerEveryIfNeeded(id, v);
        if (!info) {
          rt.raise('Unknown EventSource');
        }
        return info;
      }
      if (rt.isAdt(v) && Array.isArray((v as any).fields) && (v as any).fields.length >= 4) {
        const id = Math.trunc(rt.toFloat((v as any).fields[0]));
        const info = sourceRegistry.get(id) ?? registerEveryIfNeeded(id, v);
        if (info) return info;
      }
      rt.raise('Expected EventSource');
    }

    function makeEventSinkInternal(
      name: string,
      open: (context: any) => any,
      shownAs?: { constr?: string; args?: unknown[] }
    ): unknown {
      if (typeof name !== 'string') {
        throw new Error('makeEventSink: name must be a string');
      }
      if (typeof open !== 'function') {
        throw new Error('makeEventSink: open must be a function');
      }
      if (sinkAdtId === null) {
        throw new Error('reactors module ADT hooks not initialized');
      }
      const id = allocNextIdSync();
      sinkRegistry.set(id, { id, name, open });
      const constr = shownAs && typeof shownAs.constr === 'string' ? shownAs.constr : 'event-sink';
      const argsArr = shownAs && Array.isArray(shownAs.args) ? shownAs.args.map(normalizeLegacyPayloads) : [name];
      return rt.rawRuntime.mkAdt(
        sinkAdtId,
        0,
        [rt.int(id), name, constr, rt.list(argsArr), rt.rawArray([])],
        rt.rawRuntime.adts
      );
    }

    function isEventSinkInternal(v: unknown): boolean {
      return sinkAdtId !== null && rt.isAdt(v) && (v as any).$adt === sinkAdtId;
    }

    function getSinkInfoInternal(v: unknown): RegisteredSinkInfo {
      if (sinkAdtId !== null) {
        if (!isEventSinkInternal(v)) {
          rt.raise('Expected EventSink');
        }
        const va = v as any;
        const id = va.$singleton ? 0 : Math.trunc(rt.toFloat(va.fields[0]));
        const info = sinkRegistry.get(id);
        if (!info) {
          rt.raise('Unknown EventSink');
        }
        return info;
      }
      if (rt.isAdt(v)) {
        const va = v as any;
        const id = va.$singleton ? 0 : (Array.isArray(va.fields) && va.fields.length >= 1 ? Math.trunc(rt.toFloat(va.fields[0])) : -1);
        const info = sinkRegistry.get(id);
        if (info) return info;
      }
      rt.raise('Expected EventSink');
    }

    function openSinkSession(sinkVal: unknown, context: any): { sinkName: string; session: { send: (msg: unknown) => any; close?: () => void } } {
      const info = getSinkInfoInternal(sinkVal);
      let session = info.open(context);
      if (typeof session === 'function') {
        session = { send: session };
      }
      if (!session || typeof session.send !== 'function') {
        throw new Error('The event sink ' + JSON.stringify(info.name) + ' did not provide a send function');
      }
      return { sinkName: info.name, session };
    }

    function splitReplyTuple(sourceName: string, sinkName: string, result: unknown): { state: unknown; message: unknown } {
      if (!rt.isTuple(result) || result.elems.length !== 2) {
        rt.raise(
          'The on-to handler for the event source ' +
            JSON.stringify(sourceName) +
            ' and the sink ' +
            JSON.stringify(sinkName) +
            ' must return a tuple {new-state; message}'
        );
      }
      const tup = result as PTuple<[unknown, unknown]>;
      return { state: tup.elems[0], message: tup.elems[1] };
    }

    const internalApi = {
      setInteract: (fn: any) => {
        externalInteractionHandler = typeof fn === 'function' ? fn : null;
      },
      makeEventSource: makeEventSourceInternal,
      makeTypedEventSource: makeTypedEventSourceInternal,
      isEventSource: isEventSourceInternal,
      getSourceInfo: getSourceInfoInternal,
      makeEventSink: makeEventSinkInternal,
      isEventSink: isEventSinkInternal,
      getSinkInfo: getSinkInfoInternal,
    };

    function normalizeRecordedEvent(ev: any): RawReactorEvent {
      if (Array.isArray(ev)) {
        return [
          String(ev[0] || 'tick'),
          String(ev[1] || ''),
          Number(ev[2] || 0),
          Number(ev[3] || 0),
          String(ev[4] || ''),
          ev.length > 5 ? ev[5] : rt.NOTHING,
        ];
      }
      return ['tick', '', 0, 0, '', rt.NOTHING];
    }

    function toPyretEventTuple(rawEv: RawReactorEvent): PyretReactorEventTuple {
      return rt.tuple([rawEv[0], rawEv[1], rt.int(rawEv[2]), rt.int(rawEv[3]), rawEv[4], rawEv[5]]);
    }

    function emitReactorEvent(session: any, rawEv: RawReactorEvent): PyretReactorEventTuple {
      if (session && Array.isArray(session.historyLog)) {
        session.historyLog.push(rawEv);
      }
      return toPyretEventTuple(rawEv);
    }

    function formatRawStateSync(stateVal: unknown): string {
      if (rt.rawRuntime && typeof rt.rawRuntime.toReprVal === 'function') {
        try {
          return String(rt.rawRuntime.toReprVal(stateVal));
        } catch (_e) {}
      }
      const res = rt.formatRepr(stateVal);
      return typeof res === 'string' ? res : String(stateVal);
    }

    function wrapFnWithApp(fn: any): any {
      if (typeof fn === 'function') {
        const wrapped: any = function(...callArgs: any[]) {
          return fn(...callArgs);
        };
        wrapped.app = wrapped;
        return wrapped;
      }
      return fn;
    }

    function unpackBindingSpecs(bindingSpecsList: unknown): {
      idx: number;
      kind: string;
      value: unknown;
      source: unknown;
      sink: unknown;
      fn: any;
    }[] {
      const rawItems = rt.toArray(bindingSpecsList as any);
      return rawItems.map((item: any, idx: number) => {
        const elems = item.elems;
        return {
          idx,
          kind: String(elems[0]),
          value: elems[1],
          source: elems[2],
          sink: elems[3],
          fn: wrapFnWithApp(elems[4]),
        };
      });
    }

    if (rt.rawRuntime) {
      rt.rawRuntime.getOrInitReactorsInternal = (hooksRec: any) => {
        if (!hooksInitialized && rt.isRecord(hooksRec)) {
          hooksInitialized = true;
          const d = hooksRec.dict as Record<string, any>;
          idBoxArr = rt.isRawArray(d['id-box']) ? d['id-box'].arr : null;
          sourceAdtId = rt.isAdt(d['sample-source']) ? (d['sample-source'] as any).$adt : null;
          sinkAdtId = rt.isAdt(d['sample-sink']) ? (d['sample-sink'] as any).$adt : null;
          reactorAdtId = rt.isAdt(d['sample-reactor']) ? (d['sample-reactor'] as any).$adt : null;
          if (
            typeof rt.rawRuntime.registerAdtLegacyMethods === 'function' &&
            reactorAdtId !== null &&
            rt.isRecord(d.methods)
          ) {
            const rAdt = reactorAdtId;
            rt.rawRuntime.registerAdtLegacyMethods(
              (v: unknown) => rt.isAdt(v) && (v as any).$adt === rAdt,
              d.methods.dict
            );
          }
        }
        return internalApi;
      };
    }

    return {
      'has-custom-interact': (): PBoolean => externalInteractionHandler !== null,

      'run-custom-interact': <W, H>(
        initVal: W,
        bindingSpecsList: PList<PTuple<[PString, H, unknown, unknown, unknown]>>,
        isTracing: PBoolean,
        curTraceLenVal: PNumber
      ): Awaitable<PTuple<[W, PList<W>, PList<PTuple<[PNumber, H, unknown]>>]>> => {
        const ext = externalInteractionHandler;
        if (!ext) {
          rt.raise('No interaction set up');
        }
        const specs = unpackBindingSpecs(bindingSpecsList);
        const onBindings: any[] = [];
        const toBindings: any[] = [];
        for (const sp of specs) {
          const paired = sp.kind === 'on-to';
          const bObj: any = {
            kind: sp.kind,
            value: sp.value,
            handler: sp.fn,
          };
          if (sp.kind === 'on' || sp.kind === 'on-to') {
            const sInfo = getSourceInfoInternal(sp.source);
            const sCtx = paired ? { paired: true, sink: sp.sink } : { paired: false };
            bObj.source = sp.source;
            bObj.name = sInfo.name;
            bObj.subscribe = (emit: (val: unknown) => void) =>
              sInfo.subscribe((v: unknown) => emit(sInfo.decode(v)), sCtx);
          }
          if (sp.kind === 'to' || sp.kind === 'on-to') {
            const kInfo = getSinkInfoInternal(sp.sink);
            const kCtx = paired ? { paired: true, source: sp.source } : { paired: false };
            bObj.sink = sp.sink;
            bObj.sinkName = kInfo.name;
            bObj.openSink = () => openSinkSession(sp.sink, kCtx).session;
          }
          if (paired) {
            bObj.splitReply = (res: unknown) => splitReplyTuple(bObj.name, bObj.sinkName, res);
          }
          if (sp.kind === 'to') toBindings.push(bObj);
          else onBindings.push(bObj);
        }
        const handlersDict: Record<string, any> = {};
        if (onBindings.length > 0) handlersDict['on-event'] = onBindings;
        if (toBindings.length > 0) handlersDict['to-sink'] = toBindings;

        const thisInteractTrace: W[] = [];
        const thisInteractMessages: PTuple<[PNumber, H, unknown]>[] = [];
        const baseTraceLen = Math.trunc(rt.toFloat(curTraceLenVal));
        let tracer: any = null;
        let messageTracer: any = null;
        if (isTracing) {
          tracer = (newVal: W, _oldVal: unknown, k?: () => void) => {
            thisInteractTrace.push(newVal);
            if (typeof k === 'function') k();
          };
          messageTracer = (binding: any, message: unknown) => {
            const current = baseTraceLen + thisInteractTrace.length - 2;
            const tick = binding && binding.kind === 'on-to' ? current + 1 : current;
            thisInteractMessages.push(rt.tuple([rt.int(tick), binding.value as H, message]));
          };
        }
        const finalVal = ext!(initVal, handlersDict, tracer, messageTracer) as Awaitable<W>;
        return rt.then(finalVal, (resolvedFinal) => {
          thisInteractTrace.shift();
          return rt.tuple([resolvedFinal, rt.list(thisInteractTrace), rt.list(thisInteractMessages)]);
        });
      },

      'reactor-open': (title: PString, initView: unknown, bindingSpecsList: unknown): PNumber => {
        const modalSuppressed =
          typeof hostOpts.suppressInteractiveModal === 'function' &&
          Boolean(hostOpts.suppressInteractiveModal());
        const slotIdx = reactorReplayCursor++;
        if (modalSuppressed) {
          const replayId = -(slotIdx + 1);
          const recorded: RawReactorEvent[] =
            Array.isArray(hostOpts.reactorHistory) && Array.isArray(hostOpts.reactorHistory[slotIdx])
              ? hostOpts.reactorHistory[slotIdx].map(normalizeRecordedEvent)
              : [];
          reactorReplaySessions.set(replayId, { events: recorded, idx: 0 });
          return rt.int(replayId);
        }
        const historyLog: RawReactorEvent[] = [];
        if (Array.isArray(hostOpts.reactorHistory)) {
          hostOpts.reactorHistory[slotIdx] = historyLog;
        }
        const id = nextReactorId++;
        const session: any = {
          id,
          title: String(title || 'pyret-reactor'),
          historyLog,
          queue: [] as RawReactorEvent[],
          wake: null as ((ev: RawReactorEvent) => void) | null,
          widget: null,
          jqDialog: null,
          canvas: null,
          statePre: null,
          detachListeners: null,
          unsubscribes: [] as unknown[],
          sinkSessions: new Map<number, { sinkName: string; session: { send: (msg: unknown) => any; close?: () => void } }>(),
          closed: false,
          frameCount: 0,
          nextTickAt: 0,
        };
        const pushEvent = (rawEv: RawReactorEvent): void => {
          if (session.closed) return;
          if (session.wake) {
            const w = session.wake;
            session.wake = null;
            w(rawEv);
          } else {
            session.queue.push(rawEv);
          }
        };
        const decodeView = (viewVal: unknown): ReactorFrameView => {
          if (rt.isAdt(viewVal) && viewVal.$name === 'reactor-view-state') {
            return {
              kind: 'state',
              value: viewVal.fields[0],
              formattedState: formatRawStateSync(viewVal.fields[0]),
            };
          }
          const imgVal =
            rt.isAdt(viewVal) && viewVal.$name === 'reactor-view-image'
              ? viewVal.fields[0]
              : viewVal;
          return {
            kind: 'image',
            value: imgVal,
          };
        };

        const customOnInteract =
          typeof hostOpts.onInteract === 'function' ? (hostOpts.onInteract as (port: ReactorPort) => void) : null;

        if (customOnInteract !== null && scriptedReactorQueue === null) {
          session.frameListeners = [] as ((view: ReactorFrameView, secPerTick: number, isStopped: boolean, closeWhenStop: boolean) => void)[];
          session.closeListeners = [] as ((removeDom: boolean) => void)[];
          session.manualTicks = false;
          const stopPort = (): void => {
            if (session.closed) return;
            const wakeFn = session.wake;
            session.wake = null;
            cleanupReactorSession(session, true);
            const stopEv: RawReactorEvent = ['stop', '', 0, 0, '', rt.NOTHING];
            if (wakeFn) {
              wakeFn(stopEv);
            } else {
              session.queue.push(stopEv);
            }
          };
          const port: ReactorPort = {
            id,
            title: session.title,
            initialView: decodeView(initView),
            runtime: rt,
            get manualTicks() {
              return Boolean(session.manualTicks);
            },
            set manualTicks(v: boolean) {
              session.manualTicks = Boolean(v);
            },
            pushEvent(ev: ReactorInputEvent) {
              if (!ev || session.closed) return;
              if (ev.kind === 'stop') {
                stopPort();
                return;
              }
              if (ev.kind === 'tick') {
                pushEvent(['tick', '', 0, 0, '', rt.NOTHING]);
                return;
              }
              if (ev.kind === 'keypress' || ev.kind === 'keyup') {
                const k = String(ev.key || '');
                if (!k) return;
                pushEvent([
                  ev.kind,
                  k,
                  Number.isFinite(ev.code) ? Math.trunc(ev.code!) : 0,
                  Number.isFinite(ev.modifiers) ? Math.trunc(ev.modifiers!) : 0,
                  String(ev.symbol || k),
                  rt.NOTHING,
                ]);
                return;
              }
              if (ev.kind === 'mouse') {
                pushEvent([
                  'mouse',
                  String(ev.mouseKind || 'move'),
                  Math.round(Number(ev.x || 0)),
                  Math.round(Number(ev.y || 0)),
                  '',
                  rt.NOTHING,
                ]);
              }
            },
            stop: stopPort,
            normalizeKeyEvent(domEv: any) {
              const key = normalizePyretKey(domEv);
              return {
                key,
                code: extractKeyCode(domEv),
                modifiers: packModifierBits(domEv),
                symbol: String((domEv && domEv.key) || key),
              };
            },
            onFrame(cb) {
              if (Array.isArray(session.frameListeners)) {
                session.frameListeners.push(cb);
              }
            },
            onClose(cb) {
              if (Array.isArray(session.closeListeners)) {
                session.closeListeners.push(cb);
              }
            },
          };
          session.customPort = port;
          session.renderView = (viewVal: unknown, secVal?: number, stoppedFlag?: boolean, closeFlag?: boolean) => {
            if (!Array.isArray(session.frameListeners)) return;
            const decoded = decodeView(viewVal);
            for (const fn of session.frameListeners) {
              fn(decoded, Number(secVal || 0), Boolean(stoppedFlag), Boolean(closeFlag));
            }
          };
          customOnInteract(port);
        } else {
          const renderSessionView = (viewVal: unknown): void => {
          if (rt.isAdt(viewVal) && viewVal.$name === 'reactor-view-state') {
            if (session.canvas) session.canvas.style.display = 'none';
            if (session.statePre) {
              session.statePre.style.display = 'block';
              session.statePre.textContent = formatRawStateSync(viewVal.fields[0]);
            }
          } else {
            const imgVal =
              rt.isAdt(viewVal) && viewVal.$name === 'reactor-view-image'
                ? viewVal.fields[0]
                : viewVal;
            if (session.statePre) session.statePre.style.display = 'none';
            if (session.canvas) {
              session.canvas.style.display = 'block';
              rt.image.renderOnCanvas(imgVal, session.canvas);
            }
          }
        };
        session.renderView = renderSessionView;
        const target = rt.host.getOutputContainer();
        if (!target && scriptedReactorQueue === null) {
          rt.raise('No interaction set up');
        }
        if (target && target.ownerDocument) {
          const doc = target.ownerDocument;
          const win =
            doc.defaultView ||
            (typeof (globalThis as any).window !== 'undefined' ? (globalThis as any).window : null);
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

          const triggerCloseStop = (): void => {
            if (session.closed) return;
            const wakeFn = session.wake;
            session.wake = null;
            cleanupReactorSession(session, true);
            const stopEv: RawReactorEvent = ['stop', '', 0, 0, '', rt.NOTHING];
            if (wakeFn) {
              wakeFn(stopEv);
            } else {
              session.queue.push(stopEv);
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
            if (doc.activeElement && typeof doc.activeElement.blur === 'function') {
              try { doc.activeElement.blur(); } catch (_e) {}
            }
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
              close: () => {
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
            try {
              focusEl.focus({ preventScroll: true });
            } catch (_e) {
              try { focusEl.focus(); } catch (_e2) {}
            }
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

          const onKeyDown = (ev: any): void => {
            if (session.closed) return;
            const k = normalizePyretKey(ev);
            if (k === 'escape' && session.jqDialog) {
              ev.preventDefault();
              triggerCloseStop();
              return;
            }
            if (k === 'up' || k === 'down' || k === 'left' || k === 'right' || k === ' ') {
              ev.preventDefault();
            }
            if (k) {
              pushEvent([
                'keypress',
                k,
                extractKeyCode(ev),
                packModifierBits(ev),
                String(ev.key || k),
                rt.NOTHING,
              ]);
            }
          };
          const onKeyUp = (ev: any): void => {
            if (session.closed) return;
            const k = normalizePyretKey(ev);
            if (k === 'escape' && session.jqDialog) return;
            if (k) {
              pushEvent([
                'keyup',
                k,
                extractKeyCode(ev),
                packModifierBits(ev),
                String(ev.key || k),
                rt.NOTHING,
              ]);
            }
          };
          const mouseListener = (kindName: string) => (ev: any): void => {
            if (kindName === 'button-down') {
              try { canvas.focus({ preventScroll: true }); } catch (_e) {}
            }
            const rect = canvas.getBoundingClientRect();
            const mx = Math.round(ev.clientX - rect.left);
            const my = Math.round(ev.clientY - rect.top);
            pushEvent(['mouse', kindName, mx, my, '', rt.NOTHING]);
          };
          const onMove = mouseListener('move');
          const onDown = mouseListener('button-down');
          const onUp = mouseListener('button-up');
          if (win) {
            win.addEventListener('keydown', onKeyDown, true);
            win.addEventListener('keyup', onKeyUp, true);
          }
          canvas.addEventListener('mousemove', onMove);
          canvas.addEventListener('mousedown', onDown);
          canvas.addEventListener('mouseup', onUp);
            session.detachListeners = () => {
              if (win) {
                win.removeEventListener('keydown', onKeyDown, true);
                win.removeEventListener('keyup', onKeyUp, true);
              }
              canvas.removeEventListener('mousemove', onMove);
              canvas.removeEventListener('mousedown', onDown);
              canvas.removeEventListener('mouseup', onUp);
            };
          }
        }

        const specs = unpackBindingSpecs(bindingSpecsList);
        try {
          for (const sp of specs) {
            const paired = sp.kind === 'on-to';
            if (sp.kind === 'to' || sp.kind === 'on-to') {
              const kInfo = getSinkInfoInternal(sp.sink);
              const kCtx = paired ? { paired: true, source: sp.source } : { paired: false };
              try {
                session.sinkSessions.set(sp.idx, openSinkSession(sp.sink, kCtx));
              } catch (e: any) {
                throw new Error(
                  'The event sink ' +
                    JSON.stringify(kInfo.name) +
                    ' failed to start: ' +
                    String((e && e.message) || e)
                );
              }
            }
            if (sp.kind === 'on' || sp.kind === 'on-to') {
              const sInfo = getSourceInfoInternal(sp.source);
              const sCtx = paired ? { paired: true, sink: sp.sink } : { paired: false };
              const bIdx = sp.idx;
              try {
                const unsub = sInfo.subscribe((payload: unknown) => {
                  pushEvent(['custom', sInfo.name, bIdx, 0, '', normalizeLegacyPayloads(payload)]);
                }, sCtx);
                session.unsubscribes.push(unsub);
              } catch (e: any) {
                throw new Error(
                  'The event source ' +
                    JSON.stringify(sInfo.name) +
                    ' failed to start: ' +
                    String((e && e.message) || e)
                );
              }
            }
          }
        } catch (err: any) {
          cleanupReactorSession(session, true);
          if (err && err.name === 'StaticPyretError') throw err;
          rt.raise(String((err && err.message) || err));
        }

        reactorSessions.set(id, session);
        return rt.int(id);
      },

      'reactor-send-sink': (idVal: PNumber, bindingIdxVal: PNumber, message: unknown): Awaitable<any> => {
        const id = Math.trunc(rt.toFloat(idVal));
        if (id < 0) return rt.NOTHING;
        const session = reactorSessions.get(id);
        if (!session || session.closed) return rt.NOTHING;
        const bIdx = Math.trunc(rt.toFloat(bindingIdxVal));
        const entry = session.sinkSessions.get(bIdx);
        if (!entry) return rt.NOTHING;
        let result: any;
        try {
          result = entry.session.send(message);
        } catch (e: any) {
          cleanupReactorSession(session, true);
          if (e && e.name === 'StaticPyretError') throw e;
          rt.raise(
            'The event sink ' +
              JSON.stringify(entry.sinkName) +
              ' failed to send: ' +
              String((e && e.message) || e)
          );
        }
        if (result && typeof result.then === 'function') {
          return rt.pause((restarter) => {
            result.then(
              () => {
                restarter.resume(rt.NOTHING);
              },
              (e: any) => {
                cleanupReactorSession(session, true);
                if (e && e.name === 'StaticPyretError') {
                  restarter.error(e);
                  return;
                }
                const msg =
                  'The event sink ' +
                  JSON.stringify(entry.sinkName) +
                  ' failed to send: ' +
                  String((e && e.message) || e);
                restarter.error(new rt.rawRuntime.StaticPyretError('user-raise', msg, msg));
              }
            );
          });
        }
        return rt.NOTHING;
      },

      'reactor-close': (idVal: PNumber, removeDom: PBoolean) => {
        const id = Math.trunc(rt.toFloat(idVal));
        const session = reactorSessions.get(id);
        if (session) {
          cleanupReactorSession(session, Boolean(removeDom));
        }
        return rt.NOTHING;
      },

      'reactor-guard': <R>(idVal: PNumber, bodyFn: () => Awaitable<R>): Awaitable<R> => {
        const id = Math.trunc(rt.toFloat(idVal));
        const session = reactorSessions.get(id);
        return rt.rawRuntime.runTryCatch(
          () => bodyFn(),
          (tag: string, payload: unknown, origErr?: unknown) => {
            if (session) {
              cleanupReactorSession(session, true);
            }
            if (origErr && typeof origErr === 'object') {
              throw origErr;
            }
            throw new rt.rawRuntime.StaticPyretError(tag, String(payload), payload);
          }
        );
      },

      'reactor-step': (
        idVal: PNumber,
        viewVal: unknown,
        secPerTick: PNumber,
        isStopped: PBoolean,
        closeWhenStop: PBoolean
      ): Awaitable<PyretReactorEventTuple> => {
        const id = Math.trunc(rt.toFloat(idVal));
        if (id < 0) {
          const slot = reactorReplaySessions.get(id);
          if (!slot || isStopped || slot.idx >= slot.events.length) {
            return toPyretEventTuple(['stop', '', 0, 0, '', rt.NOTHING]);
          }
          return toPyretEventTuple(slot.events[slot.idx++]);
        }
        const modalSuppressed =
          typeof hostOpts.suppressInteractiveModal === 'function' &&
          Boolean(hostOpts.suppressInteractiveModal());
        if (modalSuppressed) {
          return toPyretEventTuple(['stop', '', 0, 0, '', rt.NOTHING]);
        }
        const session = reactorSessions.get(id);
        if (!session) {
          return toPyretEventTuple(['stop', '', 0, 0, '', rt.NOTHING]);
        }
        if (typeof session.renderView === 'function') {
          session.renderView(viewVal, rt.toFloat(secPerTick), Boolean(isStopped), Boolean(closeWhenStop));
        } else if (session.canvas) {
          rt.image.renderOnCanvas(viewVal, session.canvas);
        }
        session.frameCount++;
        if (isStopped) {
          cleanupReactorSession(session, Boolean(closeWhenStop));
          return emitReactorEvent(session, ['stop', '', 0, 0, '', rt.NOTHING]);
        }
        if (scriptedReactorQueue !== null) {
          return rt.pause<PyretReactorEventTuple>((restarter) => {
            const timer = setTimeout(() => {
              if (scriptedReactorQueue.length === 0) {
                cleanupReactorSession(session, Boolean(closeWhenStop));
                restarter.resume(emitReactorEvent(session, ['stop', '', 0, 0, '', rt.NOTHING]));
                return;
              }
              const nextEv = scriptedReactorQueue.shift();
              if (nextEv === 'tick') {
                restarter.resume(emitReactorEvent(session, ['tick', '', 0, 0, '', rt.NOTHING]));
              } else if (nextEv === 'stop') {
                cleanupReactorSession(session, Boolean(closeWhenStop));
                restarter.resume(emitReactorEvent(session, ['stop', '', 0, 0, '', rt.NOTHING]));
              } else if (Array.isArray(nextEv) && (nextEv[0] === 'keypress' || nextEv[0] === 'keydown')) {
                const kStr = String(nextEv[1] || '');
                restarter.resume(
                  emitReactorEvent(session, [
                    'keypress',
                    kStr,
                    Number(nextEv[2] || 0),
                    Number(nextEv[3] || 0),
                    String(nextEv[4] || kStr),
                    rt.NOTHING,
                  ])
                );
              } else if (Array.isArray(nextEv) && nextEv[0] === 'keyup') {
                const kStr = String(nextEv[1] || '');
                restarter.resume(
                  emitReactorEvent(session, [
                    'keyup',
                    kStr,
                    Number(nextEv[2] || 0),
                    Number(nextEv[3] || 0),
                    String(nextEv[4] || kStr),
                    rt.NOTHING,
                  ])
                );
              } else if (Array.isArray(nextEv) && nextEv[0] === 'mouse') {
                restarter.resume(
                  emitReactorEvent(session, [
                    'mouse',
                    String(nextEv[3] || 'move'),
                    Number(nextEv[1] || 0),
                    Number(nextEv[2] || 0),
                    '',
                    rt.NOTHING,
                  ])
                );
              } else {
                restarter.resume(emitReactorEvent(session, ['tick', '', 0, 0, '', rt.NOTHING]));
              }
            }, 0);
            restarter.onCancel(() => {
              clearTimeout(timer);
              cleanupReactorSession(session, false);
            });
          });
        }
        if (session.queue.length > 0) {
          const queued = session.queue.shift()!;
          return rt.pause<PyretReactorEventTuple>((restarter) => {
            const timer = setTimeout(() => {
              restarter.resume(emitReactorEvent(session, queued));
            }, 0);
            restarter.onCancel(() => {
              clearTimeout(timer);
              cleanupReactorSession(session, false);
            });
          });
        }
        const sec = session.manualTicks ? 0 : rt.toFloat(secPerTick);
        const hasTickTimer = sec > 0;
        const delayMs = hasTickTimer ? Math.max(4, Math.round(sec * 1000)) : 0;
        const now = Date.now();
        if (hasTickTimer && session.nextTickAt <= 0) {
          session.nextTickAt = now + delayMs;
        }
        if (hasTickTimer && now >= session.nextTickAt) {
          session.nextTickAt = Math.max(now + 1, session.nextTickAt + delayMs);
          return rt.pause<PyretReactorEventTuple>((restarter) => {
            const timer = setTimeout(() => {
              restarter.resume(emitReactorEvent(session, ['tick', '', 0, 0, '', rt.NOTHING]));
            }, 0);
            restarter.onCancel(() => {
              clearTimeout(timer);
              cleanupReactorSession(session, false);
            });
          });
        }
        const waitMs = hasTickTimer ? Math.max(0, session.nextTickAt - now) : 0;
        return rt.pause<PyretReactorEventTuple>((restarter) => {
          let timer: any = null;
          session.wake = (rawEv: RawReactorEvent) => {
            if (timer !== null) clearTimeout(timer);
            session.wake = null;
            restarter.resume(emitReactorEvent(session, rawEv));
          };
          if (hasTickTimer) {
            timer = setTimeout(() => {
              session.wake = null;
              const firedAt = Date.now();
              session.nextTickAt = Math.max(firedAt + 1, session.nextTickAt + delayMs);
              restarter.resume(emitReactorEvent(session, ['tick', '', 0, 0, '', rt.NOTHING]));
            }, waitMs);
          }
          restarter.onCancel(() => {
            if (timer !== null) clearTimeout(timer);
            session.wake = null;
            cleanupReactorSession(session, false);
          });
        });
      },
    };
  },
});

export = reactorLibModule;
