import { registerModuleSource } from '../interop/amd';

if (typeof globalThis !== 'undefined') {
  const pre = (globalThis as any).__STATIC_PYRET_AMD_SOURCES__;
  if (pre && typeof pre === 'object') {
    for (const [k, v] of Object.entries(pre)) {
      registerModuleSource(k, v as string);
    }
  }
}

const StaticPyret = require('./index');

export { registerModuleSource, StaticPyret };

if (typeof globalThis !== 'undefined') {
  (globalThis as any).StaticPyretBrowser = {
    registerModuleSource,
    ...StaticPyret,
  };
}
