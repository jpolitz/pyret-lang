import { registerModuleSource } from '../interop/amd';
import { registerStaticJsTroveSource, registerStaticTroveSource } from './stdlib';

if (typeof globalThis !== 'undefined') {
  const pre = (globalThis as any).__STATIC_PYRET_AMD_SOURCES__;
  if (pre && typeof pre === 'object') {
    for (const [k, v] of Object.entries(pre)) {
      registerModuleSource(k, v as string);
    }
  }
  const trovePre = (globalThis as any).__STATIC_PYRET_TROVE_SOURCES__;
  if (trovePre && typeof trovePre === 'object') {
    for (const [k, v] of Object.entries(trovePre)) {
      registerStaticTroveSource(k, v as string);
    }
  }
  const jsTrovePre = (globalThis as any).__STATIC_PYRET_JS_TROVE_SOURCES__;
  if (jsTrovePre && typeof jsTrovePre === 'object') {
    for (const [k, v] of Object.entries(jsTrovePre)) {
      registerStaticJsTroveSource(k, v as string);
    }
  }
}

const StaticPyret = require('./index');

export { registerModuleSource, registerStaticJsTroveSource, registerStaticTroveSource, StaticPyret };

if (typeof globalThis !== 'undefined') {
  (globalThis as any).StaticPyretBrowser = {
    registerModuleSource,
    registerStaticJsTroveSource,
    registerStaticTroveSource,
    ...StaticPyret,
  };
}
