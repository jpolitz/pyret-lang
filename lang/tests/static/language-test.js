const { SP, runTopic, runMain } = require('./harness');

const TOPICS = ['core', 'records-objects', 'data', 'polymorphism', 'tables', 'mutation', 'checks-errors', 'libraries', 'refinements', 'scope', 'receivers'];

runMain(async () => {
  const only = process.argv.slice(2);
  const wasm = await SP.initLeanWasm();
  const total = { accepts: 0, rejects: 0, forged: 0 };
  for (const name of TOPICS) {
    if (only.length > 0 && !only.includes(name)) continue;
    const c = await runTopic(require(`./language/${name}.js`), wasm);
    for (const k of Object.keys(total)) total[k] += c[k];
    console.log(`language/${name}: accepts=${c.accepts} rejects=${c.rejects} forged=${c.forged}`);
  }
  console.log(`LANGUAGE_OK: accepts=${total.accepts} rejects=${total.rejects} forged=${total.forged}`);
});
