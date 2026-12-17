const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { SP, LANG_DIR } = require('../harness');

const PROGRAMS = path.join(__dirname, 'programs');

function parseArgs(argv) {
  const o = { iterations: 10, warmup: 3, birds: 50, frames: 250, filter: null, json: null };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--quick') Object.assign(o, { iterations: 1, warmup: 0, birds: 5, frames: 3 });
    else if (a === '--help') o.help = true;
    else if (['--iterations', '--warmup', '--birds', '--frames'].includes(a)) o[a.slice(2)] = Number(argv[++i]);
    else if (a === '--filter' || a === '--json') o[a.slice(2)] = argv[++i];
    else throw new Error(`unknown argument ${a}`);
  }
  return o;
}

const USAGE = [
  'usage: node tests/static/bench/bench.js [options]',
  '  --iterations N   timed samples per benchmark (default 10)',
  '  --warmup N       untimed runs before sampling (default 3)',
  '  --birds N        Boids flock size (default 50)',
  '  --frames N       Boids frames (default 250)',
  '  --filter STR     only benchmarks whose name contains STR',
  '  --json FILE      also write results as JSON',
  '  --quick          one tiny sample of each; checks that the benchmarks run',
].join('\n');

async function sample(opts, fn) {
  for (let i = 0; i < opts.warmup; i++) await fn();
  const ms = [];
  for (let i = 0; i < opts.iterations; i++) {
    const t0 = performance.now();
    await fn();
    ms.push(performance.now() - t0);
  }
  const sorted = [...ms].sort((a, b) => a - b);
  const median = sorted.length % 2 ? sorted[(sorted.length - 1) / 2] : (sorted[sorted.length / 2 - 1] + sorted[sorted.length / 2]) / 2;
  return { unit: 'ms', samples: ms, median, min: sorted[0], max: sorted[sorted.length - 1] };
}

function expectOk(name, res, passed) {
  if (res.exitCode !== 0 || !res.checkResults || res.checkResults.failed !== 0 || res.checkResults.passed !== passed) {
    throw new Error(`${name}: program did not run cleanly (exit ${res.exitCode})`);
  }
}

function boidsSource(opts) {
  return fs
    .readFileSync(path.join(PROGRAMS, 'boids.arr'), 'utf8')
    .replace('_numberofbirds = 50', `_numberofbirds = ${opts.birds}`)
    .replace('run-frames(250, world0, 0)', `run-frames(${opts.frames}, world0, 0)`)
    .replace('final-acc is 250', `final-acc is ${opts.frames}`);
}

const BENCHMARKS = {
  'boids-compile': async (opts) => {
    const src = boidsSource(opts);
    return sample(opts, () => SP.compileStatic(src, { uri: 'boids.arr' }));
  },
  'boids-run-nogas': async (opts) => {
    const compiled = SP.compileStatic(boidsSource(opts), { uri: 'boids.arr', noGas: true });
    return sample(opts, async () => expectOk('boids-run-nogas', await SP.evalStaticProgramAsync(compiled.ir), 1));
  },
  'boids-run-async': async (opts) => {
    const compiled = SP.compileStatic(boidsSource(opts), { uri: 'boids.arr' });
    return sample(opts, async () => expectOk('boids-run-async', await SP.evalStaticProgramAsync(compiled.ir), 1));
  },
  'session-cold-compile': async (opts) => {
    const src = fs.readFileSync(path.join(PROGRAMS, 'table-session.arr'), 'utf8');
    const uri = path.join(PROGRAMS, 'table-session.arr');
    return sample(opts, () => SP.compileStatic(src, { uri, baseDir: PROGRAMS, session: new SP.StaticModuleSession() }));
  },
  'session-warm-recompile': async (opts) => {
    const src = fs.readFileSync(path.join(PROGRAMS, 'table-session.arr'), 'utf8');
    const uri = path.join(PROGRAMS, 'table-session.arr');
    const session = new SP.StaticModuleSession();
    const cold = SP.compileStatic(src, { uri, baseDir: PROGRAMS, session });
    let n = 0;
    const r = await sample(opts, () => SP.compileStatic(`${src}\ncats.length() + ${n++}\n`, { uri, baseDir: PROGRAMS, session }));
    r.sizes = {
      dagWireBytes: cold.wire.length,
      leafWireBytes: SP.encodeModuleUnit(cold.dag.leaf).length,
      leafJsBytes: Buffer.byteLength(cold.leafJs, 'utf8'),
    };
    return r;
  },
};

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  if (opts.help) {
    console.log(USAGE);
    return;
  }
  await SP.initLeanWasm();
  const results = {};
  for (const [name, fn] of Object.entries(BENCHMARKS)) {
    if (opts.filter && !name.includes(opts.filter)) continue;
    const r = await fn(opts);
    results[name] = r;
    const sizes = r.sizes ? ' ' + Object.entries(r.sizes).map(([k, v]) => `${k}=${v}`).join(' ') : '';
    console.log(`${name}: median=${r.median.toFixed(1)}ms min=${r.min.toFixed(1)}ms max=${r.max.toFixed(1)}ms n=${r.samples.length}${sizes}`);
  }
  if (opts.json) {
    const meta = {
      date: new Date().toISOString(),
      node: process.version,
      platform: `${os.platform()}-${os.arch()}`,
      cpu: (os.cpus()[0] || {}).model || 'unknown',
      cpus: os.cpus().length,
      options: { iterations: opts.iterations, warmup: opts.warmup, birds: opts.birds, frames: opts.frames },
    };
    fs.writeFileSync(path.resolve(LANG_DIR, opts.json), JSON.stringify({ meta, results }, null, 2) + '\n');
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
