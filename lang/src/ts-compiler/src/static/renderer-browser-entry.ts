import { registerModuleSource } from '../interop/amd';

if (typeof globalThis !== 'undefined') {
  const g = globalThis as any;
  const jsNumsSrc =
    (g.__STATIC_PYRET_AMD_SOURCES__ && g.__STATIC_PYRET_AMD_SOURCES__['pyret-base/js/js-numbers']) ||
    g.__STATIC_PYRET_JSNUMS_SRC__;
  if (typeof jsNumsSrc === 'string') {
    registerModuleSource('pyret-base/js/js-numbers', jsNumsSrc);
  }
}

const RendererPkg = require('./renderer');

export { RendererPkg };

if (typeof globalThis !== 'undefined') {
  (globalThis as any).StaticPyretRenderer = RendererPkg;
}
