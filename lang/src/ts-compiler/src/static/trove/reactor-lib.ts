import {
  Awaitable,
  definePyretModule,
  PBoolean,
  PNumber,
  PString,
  PTuple,
  RuntimeFFI,
  t,
} from '../ffi';

type RawReactorEvent = [string, string, number, number];
type PyretReactorEventTuple = PTuple<[PString, PString, PNumber, PNumber]>;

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
  if (k === 'Escape') return 'escape';
  return String(k || '');
}

function cleanupReactorSession(session: any, removeDom: boolean): void {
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

const ReactorStepEventTy = t.tuple([t.str, t.str, t.num, t.num]);

const reactorLibModule = definePyretModule({
  provides: {
    values: {
      'reactor-open': t.fn([t.str, t.any], t.num),
      'reactor-step': t.fn([t.num, t.any, t.num, t.bool, t.bool], ReactorStepEventTy),
    },
  },
  setup(rt: RuntimeFFI) {
    const hostOpts = rt.host.runtimeOptions;
    let nextReactorId = 1;
    let reactorReplayCursor = 0;
    const reactorSessions = new Map<number, any>();
    const reactorReplaySessions = new Map<number, { events: RawReactorEvent[]; idx: number }>();
    const scriptedReactorQueue: any[] | null = Array.isArray(hostOpts.reactorEvents)
      ? hostOpts.reactorEvents.slice()
      : null;

    rt.host.onBreak(() => {
      for (const sess of reactorSessions.values()) {
        cleanupReactorSession(sess, true);
      }
    });

    function toPyretEventTuple(rawEv: RawReactorEvent): PyretReactorEventTuple {
      return rt.tuple([rawEv[0], rawEv[1], rt.int(rawEv[2]), rt.int(rawEv[3])]);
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

    return {
      'reactor-open': (title: PString, initView: unknown): PNumber => {
        const modalSuppressed =
          typeof hostOpts.suppressInteractiveModal === 'function' &&
          Boolean(hostOpts.suppressInteractiveModal());
        const slotIdx = reactorReplayCursor++;
        if (modalSuppressed) {
          const replayId = -(slotIdx + 1);
          const recorded: RawReactorEvent[] =
            Array.isArray(hostOpts.reactorHistory) && Array.isArray(hostOpts.reactorHistory[slotIdx])
              ? hostOpts.reactorHistory[slotIdx]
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
          closed: false,
          frameCount: 0,
        };
        const renderSessionView = (viewVal: unknown): void => {
          const isRawState =
            rt.isTuple(viewVal) &&
            viewVal.elems.length === 2 &&
            viewVal.elems[0] === '__pyret_raw_state__';
          if (isRawState) {
            if (session.canvas) session.canvas.style.display = 'none';
            if (session.statePre) {
              session.statePre.style.display = 'block';
              session.statePre.textContent = formatRawStateSync(viewVal.elems[1]);
            }
          } else {
            if (session.statePre) session.statePre.style.display = 'none';
            if (session.canvas) {
              session.canvas.style.display = 'block';
              rt.image.renderOnCanvas(viewVal, session.canvas);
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
          const triggerCloseStop = (): void => {
            if (session.closed) return;
            const wakeFn = session.wake;
            session.wake = null;
            cleanupReactorSession(session, true);
            const stopEv: RawReactorEvent = ['stop', '', 0, 0];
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
            if (k === 'escape' && session.jqDialog) return;
            if (k === 'up' || k === 'down' || k === 'left' || k === 'right' || k === ' ') {
              ev.preventDefault();
            }
            if (k) pushEvent(['keypress', k, 0, 0]);
          };
          const onKeyUp = (ev: any): void => {
            if (session.closed) return;
            const k = normalizePyretKey(ev);
            if (k === 'escape' && session.jqDialog) return;
            if (k) pushEvent(['keyup', k, 0, 0]);
          };
          const mouseListener = (kindName: string) => (ev: any): void => {
            const rect = canvas.getBoundingClientRect();
            const mx = Math.round(ev.clientX - rect.left);
            const my = Math.round(ev.clientY - rect.top);
            pushEvent(['mouse', kindName, mx, my]);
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
          session.detachListeners = () => {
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
        return rt.int(id);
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
            return toPyretEventTuple(['stop', '', 0, 0]);
          }
          return toPyretEventTuple(slot.events[slot.idx++]);
        }
        const modalSuppressed =
          typeof hostOpts.suppressInteractiveModal === 'function' &&
          Boolean(hostOpts.suppressInteractiveModal());
        if (modalSuppressed) {
          return toPyretEventTuple(['stop', '', 0, 0]);
        }
        const session = reactorSessions.get(id);
        if (!session) {
          return toPyretEventTuple(['stop', '', 0, 0]);
        }
        if (typeof session.renderView === 'function') {
          session.renderView(viewVal);
        } else if (session.canvas) {
          rt.image.renderOnCanvas(viewVal, session.canvas);
        }
        session.frameCount++;
        if (isStopped) {
          cleanupReactorSession(session, Boolean(closeWhenStop));
          return emitReactorEvent(session, ['stop', '', 0, 0]);
        }
        if (scriptedReactorQueue !== null) {
          return rt.pause<PyretReactorEventTuple>((restarter) => {
            const timer = setTimeout(() => {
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
                restarter.resume(
                  emitReactorEvent(session, [
                    'mouse',
                    String(nextEv[3] || 'move'),
                    Number(nextEv[1] || 0),
                    Number(nextEv[2] || 0),
                  ])
                );
              } else {
                restarter.resume(emitReactorEvent(session, ['tick', '', 0, 0]));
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
        const sec = rt.toFloat(secPerTick);
        const delayMs = sec > 0 ? Math.max(4, Math.round(sec * 1000)) : 35;
        return rt.pause<PyretReactorEventTuple>((restarter) => {
          let timer: any = null;
          session.wake = (rawEv: RawReactorEvent) => {
            if (timer !== null) clearTimeout(timer);
            session.wake = null;
            restarter.resume(emitReactorEvent(session, rawEv));
          };
          timer = setTimeout(() => {
            session.wake = null;
            restarter.resume(emitReactorEvent(session, ['tick', '', 0, 0]));
          }, delayMs);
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
