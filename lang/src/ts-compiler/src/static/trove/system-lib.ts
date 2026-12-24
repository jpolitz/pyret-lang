import { definePyretModule, RuntimeFFI, t } from '../ffi';

const systemLibModule = definePyretModule({
  provides: {
    values: {
      'io-input': t.fn([], t.str),
      'io-prompt': t.fn([t.str], t.str),
      'get-cli-args': t.fn([], t.rawArray(t.str)),
      'mark-next-exit': t.fn([t.num, t.bool], t.nothing),
    },
  },
  setup(rt: RuntimeFFI) {
    const hsys = rt.host.sys;
    return {
      'io-input': () => hsys.ioInput(),
      'io-prompt': (msg) => hsys.ioPrompt(msg),
      'get-cli-args': () => rt.rawArray(hsys.getCliArgs()),
      'mark-next-exit': (code, quiet) => {
        hsys.markNextExit(rt.toFixnum(code), Boolean(quiet));
        return rt.NOTHING;
      },
    };
  },
});

export = systemLibModule;
