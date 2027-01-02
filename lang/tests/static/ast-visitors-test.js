const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const { SP, runMain } = require('./harness');

const LANG_DIR = path.resolve(__dirname, '..', '..');
const V = require(path.join(LANG_DIR, 'build', 'ts-compiler', 'static', 'ast-visitors.js'));

const TOPICS = ['core', 'records-objects', 'data', 'polymorphism', 'tables', 'mutation', 'checks-errors', 'libraries', 'refinements', 'scope', 'receivers'];

function* corpus() {
  for (const t of TOPICS) {
    const m = require(`./language/${t}.js`);
    for (const k of ['accepts', 'rejects']) {
      for (const entry of m[k] || []) {
        if (Array.isArray(entry) && typeof entry[1] === 'string') yield [`${t}/${entry[0]}`, entry[1]];
      }
    }
  }
  const dirs = [path.join(LANG_DIR, 'src', 'arr', 'static-trove'), path.join(LANG_DIR, 'tests', 'pyret', 'static-tests')];
  for (const d of dirs) {
    const stack = [d];
    while (stack.length > 0) {
      const cur = stack.pop();
      for (const ent of fs.readdirSync(cur, { withFileTypes: true })) {
        const p = path.join(cur, ent.name);
        if (ent.isDirectory() && ent.name !== 'node_modules') stack.push(p);
        else if (ent.isFile() && ent.name.endsWith('.arr')) yield [path.relative(LANG_DIR, p), fs.readFileSync(p, 'utf8')];
      }
    }
  }
}

function deepSame(a, b, where, seen) {
  if (a === b) return;
  assert.equal(typeof a, typeof b, `${where}: typeof`);
  if (a === null || b === null || typeof a !== 'object') {
    assert.equal(a, b, `${where}: value`);
    return;
  }
  if (seen.has(a)) return;
  seen.add(a);
  assert.equal(Object.getPrototypeOf(a), Object.getPrototypeOf(b), `${where}: prototype ${a.constructor?.name} vs ${b.constructor?.name}`);
  if (Array.isArray(a)) {
    assert.equal(a.length, b.length, `${where}: length`);
    a.forEach((x, i) => deepSame(x, b[i], `${where}[${i}]`, seen));
    return;
  }
  const ka = Object.keys(a).filter((k) => a[k] !== undefined).sort();
  const kb = Object.keys(b).filter((k) => b[k] !== undefined).sort();
  assert.deepEqual(ka, kb, `${where}: keys of ${a.constructor?.name}`);
  for (const k of ka) deepSame(a[k], b[k], `${where}.${k}`, seen);
}

class CountingIter extends V.StaticIterVisitor {
  constructor() {
    super();
    this.ids = 0;
  }
  sId(node) {
    this.ids++;
    return super.sId(node);
  }
}

function countIdsReflectively(node, seen = new Set()) {
  if (node === null || typeof node !== 'object' || seen.has(node)) return 0;
  seen.add(node);
  let n = node.$name === 's-id' ? 1 : 0;
  for (const k of Object.keys(node)) {
    if (k === 'l') continue;
    n += countIdsReflectively(node[k], seen);
  }
  return n;
}

runMain(async () => {
  let parsed = 0;
  let skipped = 0;
  for (const [name, src] of corpus()) {
    let prog;
    try {
      prog = SP.staticSurfaceParse(src, `${name}.arr`);
    } catch (_e) {
      skipped++;
      continue;
    }
    parsed++;
    const mapped = prog.visit(new V.StaticMapVisitor());
    deepSame(prog, mapped, name, new Set());
    const it = new CountingIter();
    assert.equal(prog.visit(it), true, `[${name}] iter visitor short-circuited`);
    assert.equal(it.ids, countIdsReflectively(prog), `[${name}] iter visitor s-id count`);
  }
  assert.ok(parsed > 500, `expected a large corpus, parsed ${parsed}`);
  console.log(`AST_VISITORS_OK: parsed=${parsed} unparsable=${skipped}`);
});
