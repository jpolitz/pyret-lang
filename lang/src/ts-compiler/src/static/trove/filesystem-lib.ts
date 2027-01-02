import { definePyretModule, RuntimeFFI, t } from '../ffi';

const StatTimesTy = t.tuple([t.num, t.num, t.num, t.num]);

const filesystemLibModule = definePyretModule({
  provides: {
    values: {
      'read-file': t.fn([t.str], t.str),
      'write-file': t.fn([t.str, t.str], t.nothing),
      'append-file': t.fn([t.str, t.str], t.nothing),
      exists: t.fn([t.str], t.bool),
      'is-file': t.fn([t.str], t.bool),
      'is-dir': t.fn([t.str], t.bool),
      'create-dir': t.fn([t.str], t.nothing),
      'list-files': t.fn([t.str], t.rawArray(t.str)),
      'stat-times': t.fn([t.str], StatTimesTy),
      'real-path': t.fn([t.str], t.str),
      'path-join': t.fn([t.str, t.str], t.str),
      'path-resolve': t.fn([t.str], t.str),
      'path-normalize': t.fn([t.str], t.str),
      'path-dirname': t.fn([t.str], t.str),
      'path-basename': t.fn([t.str, t.str], t.str),
      'path-extname': t.fn([t.str], t.str),
      'path-relative': t.fn([t.str, t.str], t.str),
      'path-is-absolute': t.fn([t.str], t.bool),
      'path-sep': t.fn([], t.str),
    },
  },
  setup(rt: RuntimeFFI) {
    const hfs = rt.host.fs;
    return {
      'read-file': (p) => hfs.readFile(p),
      'write-file': (p, content) => {
        hfs.writeFile(p, content);
        return rt.NOTHING;
      },
      'append-file': (p, content) => {
        hfs.appendFile(p, content);
        return rt.NOTHING;
      },
      exists: (p) => hfs.exists(p),
      'is-file': (p) => hfs.isFile(p),
      'is-dir': (p) => hfs.isDir(p),
      'create-dir': (p) => {
        hfs.createDir(p);
        return rt.NOTHING;
      },
      'list-files': (p) => rt.rawArray(hfs.listFiles(p)),
      'stat-times': (p) => {
        const [ct, mt, at, sz] = hfs.statTimes(p);
        return rt.tuple([rt.int(ct), rt.int(mt), rt.int(at), rt.int(sz)]);
      },
      'real-path': (p) => hfs.realPath(p),
      'path-join': (a, b) => hfs.pathJoin(a, b),
      'path-resolve': (p) => hfs.pathResolve(p),
      'path-normalize': (p) => hfs.pathNormalize(p),
      'path-dirname': (p) => hfs.pathDirname(p),
      'path-basename': (p, ext) => hfs.pathBasename(p, ext),
      'path-extname': (p) => hfs.pathExtname(p),
      'path-relative': (from, to) => hfs.pathRelative(from, to),
      'path-is-absolute': (p) => hfs.pathIsAbsolute(p),
      'path-sep': () => hfs.pathSep(),
    };
  },
});

export = filesystemLibModule;
