const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { SP, LANG_DIR, fmt, runMain } = require('./harness');

const TOPICS = ['core', 'records-objects', 'data', 'polymorphism', 'tables', 'mutation', 'checks-errors', 'libraries'];
const FUEL = 900000;

function reviveCanonicalValue(v) {
  if (!v || typeof v !== 'object') return v;
  switch (v.kind) {
    case 'num':
      if (v.val.tag === 'exact') {
        return { kind: 'num', val: { tag: 'exact', num: BigInt(v.val.num), den: BigInt(v.val.den) } };
      }
      return { kind: 'num', val: { tag: 'rough', bits: BigInt(v.val.bits) } };
    case 'raw-array':
    case 'tuple':
      return { kind: v.kind, elems: v.elems.map(reviveCanonicalValue) };
    case 'record':
    case 'row':
      return {
        kind: v.kind,
        fields: v.fields.map((f) => ({ name: f.name, val: reviveCanonicalValue(f.val) })),
      };
    case 'table':
      return {
        kind: 'table',
        cols: v.cols,
        rows: v.rows.map((r) => r.map(reviveCanonicalValue)),
      };
    case 'adt':
      return {
        kind: 'adt',
        adtId: v.adtId,
        varIdx: v.varIdx,
        fields: v.fields.map(reviveCanonicalValue),
      };
    default:
      return v;
  }
}

function parseWasmCanonicalOutcome(stdout) {
  const raw = JSON.parse(stdout.trim());
  if (raw.status === 'val') {
    return { status: 'val', value: reviveCanonicalValue(raw.value) };
  }
  return { status: 'dyn-err', err: raw.err };
}

runMain(async () => {
  const only = process.argv.slice(2);
  const leanWasm = await SP.initLeanWasm();
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-wasm-backend-test-'));

  let total3Way = 0;
  try {
    for (const topicName of TOPICS) {
      if (only.length > 0 && !only.includes(topicName)) continue;
      const topic = require(`./language/${topicName}.js`);
      let topicCount = 0;
      for (const [name, src, opts] of topic.accepts) {
        const o = opts || {};
        const compileOpts = {
          uri: path.join(LANG_DIR, `${name}.arr`),
          baseDir: LANG_DIR,
          skipLeanCheck: true,
          ...(o.compile || {}),
        };
        const compiled = SP.compileStatic(src, compileOpts);
        const wasmChk = SP.checkProgramWasm(compiled.ir, leanWasm);
        assert.equal(wasmChk.ok, true, `[${name}] Lean checker rejected IR: ${fmt(wasmChk)}`);

        const leanEval = SP.evalProgramWasm(compiled.ir, FUEL, leanWasm);
        assert.equal(leanEval.kind, 'done', `[${name}] Lean stepFn did not finish`);
        const jsEval = SP.evalStaticProgramSync(compiled.ir, undefined, compiled.js);
        assert.equal(
          SP.outcomesMatch(leanEval.outcome, jsEval.outcome),
          true,
          `[${name}] Lean vs JS mismatch: ${fmt(leanEval.outcome)} vs ${fmt(jsEval.outcome)}`
        );

        const artifact = SP.compileDAGToWasm(compiled.dag);
        assert.equal(WebAssembly.validate(artifact.wasmBytes), true, `[${name}] invalid WASM binary`);

        const canonRun = SP.runCompiledWasmSync(artifact, {
          baseDir: LANG_DIR,
          canonicalJson: true,
        });
        assert.equal(
          canonRun.exitCode,
          0,
          `[${name}] WASM run exited ${canonRun.exitCode}: ${canonRun.stderr}`
        );
        const wasmOutcome = parseWasmCanonicalOutcome(canonRun.stdout);
        assert.equal(
          SP.outcomesMatch(leanEval.outcome, wasmOutcome),
          true,
          `[${name}] Lean/JS vs WASM mismatch:\nexpected=${fmt(leanEval.outcome)}\nactual=${fmt(wasmOutcome)}`
        );

        if (jsEval.stdout.length > 0) {
          const plainRun = SP.runCompiledWasmSync(artifact, { baseDir: LANG_DIR });
          assert.equal(
            plainRun.stdout,
            jsEval.stdout,
            `[${name}] stdout mismatch between JS and WASM`
          );
        }

        topicCount++;
        total3Way++;
      }
      console.log(`wasm-backend/${topicName}: 3-way verified=${topicCount}`);
    }

    if (only.length === 0 || only.includes('wasm-libs')) {
      const pngPath = path.join(tmpDir, 'wasm-scene.png');
      const wasmLibSrc = `
use context static-pyret
include image
import string-dict as SD
import csv as CSV
import reactors as R

scene = overlay(
  text-font("WASM + JS Host", 20, "white", "Sans", "modern", "normal", "bold", false),
  overlay(
    rotate(30, star(32, "solid", "gold")),
    rectangle(220, 90, "solid", "navy")
  )
)
_ = save-image(scene, ${JSON.stringify(pngPath)})
reloaded = image-file(${JSON.stringify(pngPath)})

d0 = [SD.string-dict: "alpha", 10, "beta", 25]
d1 = d0.set("gamma", 40)

csv-tbl = load-table: city :: String, pop :: String
  source: CSV.csv-table-str("city,pop\\nProvidence,190934\\nSan Diego,1386932\\n", CSV.default-options)
end

tick-src = R.every(0.5)
traced = reactor:
  init: 0,
  on(tick-src): lam(w, n): w + (n * 10) end,
  to(R.spy-on): lam(w): w * 2 end
end
after = traced.start-trace().react(R.custom-event(tick-src, 1)).react(R.custom-event(tick-src, 2))
msg-col = after.get-message-trace-as-table().get-column("message")

{
  image-width(reloaded);
  image-height(reloaded);
  images-equal(scene, reloaded);
  d1.get-value("gamma") + d1.count();
  csv-tbl.length();
  msg-col
}
`;
      const { artifact } = SP.buildWasmFromSource(wasmLibSrc, {
        uri: path.join(LANG_DIR, 'wasm-libs-check.arr'),
        baseDir: LANG_DIR,
      });
      const runRes = await SP.runCompiledWasmAsync(artifact, {
        baseDir: LANG_DIR,
        canonicalJson: true,
      });
      assert.equal(runRes.exitCode, 0, `wasm-libs run failed: ${runRes.stderr}`);
      const out = parseWasmCanonicalOutcome(runRes.stdout);
      assert.equal(out.status, 'val');
      assert.equal(fs.existsSync(pngPath), true, 'save-image must write PNG file');
      const pngBytes = fs.readFileSync(pngPath);
      assert.equal(pngBytes[0], 0x89);
      assert.equal(pngBytes[1], 0x50);
      assert.equal(pngBytes[2], 0x4e);
      assert.equal(pngBytes[3], 0x47);
      assert.equal(out.value.kind, 'tuple');
      assert.deepEqual(out.value.elems[0], { kind: 'num', val: { tag: 'exact', num: 220n, den: 1n } });
      assert.deepEqual(out.value.elems[1], { kind: 'num', val: { tag: 'exact', num: 90n, den: 1n } });
      assert.deepEqual(out.value.elems[2], { kind: 'bool', val: true });
      assert.deepEqual(out.value.elems[3], { kind: 'num', val: { tag: 'exact', num: 43n, den: 1n } });
      assert.deepEqual(out.value.elems[4], { kind: 'num', val: { tag: 'exact', num: 2n, den: 1n } });
      console.log('wasm-backend/wasm-libs: verified JS-hosted image-lib PNG roundtrip + WASM StringDict + CSV + Reactor trace');
    }

    console.log(`WASM_BACKEND_OK: 3way_programs=${total3Way}`);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
