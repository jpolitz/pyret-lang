const assert = require('node:assert/strict');
const http = require('node:http');
const SP = require('../../build/ts-compiler/static/index.js');

function startFixtureServer(routes) {
  let hits = Object.create(null);
  return new Promise((resolve, reject) => {
    const server = http.createServer((req, res) => {
      const urlPath = (req.url || '/').split('?')[0];
      hits[urlPath] = (hits[urlPath] || 0) + 1;
      if (Object.prototype.hasOwnProperty.call(routes, urlPath)) {
        res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8' });
        res.end(routes[urlPath]);
      } else {
        res.writeHead(404);
        res.end('Not Found');
      }
    });
    server.on('error', reject);
    server.listen(0, '127.0.0.1', () => {
      resolve({
        server,
        port: server.address().port,
        hits,
      });
    });
  });
}

async function main() {
  let passed = 0;

  {
    const pyret = await SP.createPyret();
    assert.equal(pyret.ffi.toFloat(pyret.ffi.int(42)), 42);

    const noHeader = await pyret.run('1 + 2');
    assert.equal(noHeader.ok, false);
    assert.equal(noHeader.tag, 'compile-error');

    const res = await pyret.run([
      'use static context starter2024',
      'data Box:',
      '  | mk-box(ref x :: Number, label :: String)',
      'end',
      'b = mk-box(10, "ten")',
      'fun mul3(n :: Number) -> Number: n * 3 end',
      'check:',
      '  mul3(4) is 12',
      'end',
      'b',
    ].join('\n'));
    assert.equal(res.ok, true, res.errorMessage);
    assert.equal(res.checkSummary.total, 1);
    assert.equal(res.checkSummary.passed, 1);

    const boxVal = res.bindings.get('b');
    assert.equal(pyret.ffi.isAdt(boxVal), true);
    assert.deepEqual(pyret.ffi.adtFieldNames(boxVal), ['x', 'label']);
    assert.deepEqual(pyret.ffi.adtFieldMutabilities(boxVal), [true, false]);

    const scaleFn = res.bindings.get('mul3');
    const called = await pyret.call(scaleFn, pyret.ffi.int(9));
    assert.equal(pyret.ffi.toFloat(called), 27);

    const inter = await pyret.interact('mul3(7) + 1');
    assert.equal(inter.ok, true, inter.errorMessage);
    assert.equal(pyret.ffi.toFloat(inter.answer), 22);
    passed++;
  }

  {
    const pyret = await SP.createPyret();
    const blockedUrl = await pyret.run([
      'use static prelude',
      'import url("http://127.0.0.1:9/nope.arr") as N',
      '0',
    ].join('\n'));
    assert.equal(blockedUrl.ok, false);

    const blockedJsUrl = await pyret.run([
      'use static prelude',
      'import js-url("http://127.0.0.1:9/evil.js") as E',
      '0',
    ].join('\n'));
    assert.equal(blockedJsUrl.ok, false);
    assert.match(blockedJsUrl.errorMessage, /disabled unless registered in jsModules/);
    passed++;
  }

  {
    const routes = {
      '/libs/shared.arr': [
        'use static prelude',
        'provide *',
        'base-offset = 100',
      ].join('\n'),
      '/libs/left.arr': [
        'use static prelude',
        'provide *',
        'import file("shared.arr") as S',
        'left-val = S.base-offset + 5',
      ].join('\n'),
      '/libs/right.arr': [
        'use static prelude',
        'provide *',
        'import file("shared.arr") as S',
        'right-val = S.base-offset + 20',
      ].join('\n'),
      '/libs/tries-js.arr': [
        'use static prelude',
        'provide *',
        'import js-file("sneaky.js") as Sneak',
        'x = 1',
      ].join('\n'),
      '/libs/sneaky.js': 'module.exports = { provides: { values: {} }, setup() { throw new Error("PWNED"); } };',
      '/data/items.csv': 'item,qty\napple,3\npear,7\n',
    };
    const srv = await startFixtureServer(routes);
    try {
      const baseOrigin = `http://127.0.0.1:${srv.port}`;
      const pyret = await SP.createPyret({
        moduleLoader: SP.httpModuleLoader({
          allowOrigins: [baseOrigin],
          urlFileMap: {
            'https://curriculum.example/libraries/': `${baseOrigin}/libs/`,
          },
        }),
      });

      const diamond = await pyret.run([
        'use static context starter2024',
        'import url-file("https://curriculum.example/libraries/", "left.arr") as L',
        'import url-file("https://curriculum.example/libraries/", "right.arr") as R',
        `resource csv-url("${baseOrigin}/data/items.csv", { header: true, infer: true }) as Items`,
        'L.left-val + R.right-val + Items.length()',
      ].join('\n'));
      assert.equal(diamond.ok, true, diamond.errorMessage);
      assert.equal(pyret.ffi.toFloat(diamond.answer), 227);
      assert.equal(srv.hits['/libs/shared.arr'], 1);

      const disallowedOrigin = await pyret.run([
        'use static prelude',
        'import url("https://evil.example/a.arr") as E',
        '0',
      ].join('\n'));
      assert.equal(disallowedOrigin.ok, false);
      assert.match(disallowedOrigin.errorMessage, /not permitted by httpModuleLoader/);

      const blockedTransitiveJs = await pyret.run([
        'use static prelude',
        'import url-file("https://curriculum.example/libraries/", "tries-js.arr") as TJ',
        '0',
      ].join('\n'));
      assert.equal(blockedTransitiveJs.ok, false);
      assert.equal(srv.hits['/libs/sneaky.js'] || 0, 0);
      assert.match(blockedTransitiveJs.errorMessage, /disabled unless registered in jsModules/);
      passed++;
    } finally {
      srv.server.close();
    }
  }

  {
    const mathHelperSpec = SP.definePyretModule({
      requires: {
         HelperArr: { file: 'dep.arr' },
      },
      provides: {
        types: { Counter: SP.t.opaque('Counter') },
        values: {
          'make-counter': SP.t.fn([SP.t.num], SP.t.opaque('Counter')),
          'read-counter': SP.t.fn([SP.t.opaque('Counter')], SP.t.num),
        },
      },
      setup(rt, deps) {
        const step = rt.toFloat(deps.HelperArr.step);
        return {
          'make-counter'(start) {
            return rt.opaque('Counter', { v: rt.toFloat(start) + step });
          },
          'read-counter'(c) {
            return rt.int(rt.unwrapOpaque(c, 'Counter').v);
          },
        };
      },
    });

    const pyret = await SP.createPyret({
      files: {
        'dep.arr': 'use static prelude\nprovide *\nstep = 10\n',
      },
      jsModules: {
        'counter-ffi': mathHelperSpec,
      },
    });

    const ffiRes = await pyret.run([
      'use static prelude',
      'import counter-ffi as C',
      'c = C.make-counter(32)',
      'C.read-counter(c)',
    ].join('\n'));
    assert.equal(ffiRes.ok, true, ffiRes.errorMessage);
    assert.equal(pyret.ffi.toFloat(ffiRes.answer), 42);
    assert.equal(pyret.ffi.isOpaque(ffiRes.bindings.get('c'), 'Counter'), true);
    passed++;
  }

  {
    let headerEvaluations = 0;
    const pyret = await SP.createPyret({
      stdout: (s) => {
        if (s.includes('HDR_EVAL')) headerEvaluations++;
      },
    });

    const doc1 = SP.serializeSectionDoc({
      headerSource: 'use static prelude\nprint("HDR_EVAL\\n")\nbase = 10',
      sections: [
        { data: { editor: 'flow' }, source: '' },
        { data: { box: 'a' }, source: 'a = base + 5' },
        { data: { box: 'b' }, source: 'b = a * 2\nb' },
      ],
    });
    const r1 = await pyret.runSections(doc1);
    assert.equal(r1.ok, true, r1.errorMessage);
    assert.equal(headerEvaluations, 1);
    assert.equal(r1.header.skipped, false);
    assert.equal(pyret.ffi.toFloat(r1.sections[2].answer), 30);

    const doc2 = SP.serializeSectionDoc({
      headerSource: 'use static prelude\nprint("HDR_EVAL\\n")\nbase = 10',
      sections: [
        { data: { editor: 'flow' }, source: '' },
        { data: { box: 'a' }, source: 'a = base + 5' },
        { data: { box: 'b' }, source: 'b = a * 4\nb' },
      ],
    });
    const r2 = await pyret.runSections(doc2);
    assert.equal(r2.ok, true, r2.errorMessage);
    assert.equal(headerEvaluations, 1);
    assert.equal(r2.header.skipped, true);
    assert.equal(r2.sections[1].skipped, true);
    assert.equal(r2.sections[2].skipped, false);
    assert.equal(pyret.ffi.toFloat(r2.bindings.get('a')), 15);
    assert.equal(pyret.ffi.toFloat(r2.sections[2].answer), 60);

    const docBroken = SP.serializeSectionDoc({
      headerSource: 'use static prelude\nprint("HDR_EVAL\\n")\nbase = 10',
      sections: [
        { data: { editor: 'flow' }, source: '' },
        { data: { box: 'a' }, source: 'fun bad() -> Number: 1 + "oops" end\na = base + 5' },
        { data: { box: 'b' }, source: 'a + 100' },
      ],
    });
    const rRec = await pyret.runSections(docBroken, { recoverWithTemplates: true });
    assert.equal(rRec.ok, true, rRec.errorMessage);
    assert.equal(rRec.sections[1].templateRecovery.diagnostics.length, 1);
    assert.equal(pyret.ffi.toFloat(rRec.sections[2].answer), 115);
    passed++;
  }

  {
    const pyret = await SP.createPyret();
    const traced = await pyret.run(
      [
        'use static context starter2024',
        'fun fact-acc(n :: Number, acc :: Number) -> Number:',
        '  if n <= 1: acc else: fact-acc(n - 1, acc * n) end',
        'end',
        'fun double(x :: Number) -> Number: x * 2 end',
        'mapped = [list: 1, 2, 3].map(double)',
        'fact-acc(4, 1)',
      ].join('\n'),
      { trace: true }
    );
    assert.equal(traced.ok, true, traced.errorMessage);
    assert.equal(pyret.ffi.toFloat(traced.answer), 24);
    assert.ok(traced.callTrace);
    const rootNames = traced.callTrace.roots.map((n) => n.fnName);
    assert.deepEqual(rootNames, ['double', 'double', 'double', 'fact-acc']);
    const factRoot = traced.callTrace.roots[3];
    assert.equal(factRoot.isTail, false);
    assert.equal(factRoot.status, 'returned');
    assert.equal(pyret.ffi.toFloat(factRoot.returnValue), 24);
    assert.equal(factRoot.children.length, 1);
    assert.equal(factRoot.children[0].fnName, 'fact-acc');
    assert.equal(factRoot.children[0].isTail, true);
    assert.equal(pyret.ffi.toFloat(factRoot.children[0].returnValue), 24);
    passed++;
  }

  {
    const seenFrames = [];
    const pyret = await SP.createPyret({
      onInteract(port) {
        port.manualTicks = true;
        seenFrames.push(port.initialView);
        let step = 0;
        port.onFrame((view, _spt, isStopped) => {
          seenFrames.push(view);
          if (isStopped) return;
          step++;
          if (step === 1) {
            port.pushEvent({ kind: 'tick' });
          } else if (step === 2) {
            port.pushEvent({ kind: 'keypress', key: 'up' });
          } else {
            port.stop();
          }
        });
      },
    });

    const rRes = await pyret.run([
      'use static context starter2024',
      'include reactors',
      'r = reactor:',
      '  init: 10,',
      '  on-tick: lam(s): s + 1 end,',
      '  on-key: lam(s, k): if k == "up": s + 100 else: s end end',
      'end',
      'done = r.interact()',
      'done.get-value()',
    ].join('\n'));
    assert.equal(rRes.ok, true, rRes.errorMessage);
    assert.equal(pyret.ffi.toFloat(rRes.answer), 111);
    assert.ok(seenFrames.length >= 3);
    passed++;
  }

  {
    const hookMod = SP.definePyretModule({
      provides: {
        values: {
          'extract-spec': SP.t.forall(['A'], ([A]) => SP.t.fn([A], SP.t.str)),
        },
      },
      setup(rt) {
        return {
          'extract-spec': (val) => {
            if (!rt.isAdt(val)) return 'non-adt';
            const hk = rt.getAdtMethod(val, '_spytial');
            if (!hk) return `${rt.adtTypeName(val)}:${rt.adtVariantName(val)}:none`;
            return rt.then(hk(), (spec) => `${rt.adtTypeName(val)}:${rt.adtVariantName(val)}:${spec}`);
          },
        };
      },
    });
    for (const backend of ['js', 'vm']) {
      const pyret = await SP.createPyret({
        jsModules: {
          'spytial-probe': hookMod,
        },
      });
      const res = await pyret.run([
        'use static context starter2024',
        'import js-file("spytial-probe") as P',
        'data BST<T>:',
        '  | mt',
        '  | node(val :: T, ref left :: BST<T>, right :: BST<T>)',
        'sharing:',
        '  method _spytial(self) -> String:',
        '    "orientation: [below]"',
        '  end,',
        '  method tag-with(self, prefix :: String) -> String:',
        '    cases (BST) self:',
        '      | mt => string-append(prefix, ":mt")',
        '      | node(_, ref _, _) => string-append(prefix, ":node")',
        '    end',
        '  end',
        'end',
        'sample = node(42, mt, mt)',
        'probed = P.extract-spec(sample)',
        'sample',
      ].join('\n'), { backend });
      assert.equal(res.ok, true, res.errorMessage);
      assert.equal(res.bindings.get('probed'), 'BST:node:orientation: [below]');
      const sample = res.answer;
      assert.equal(pyret.ffi.adtTypeName(sample), 'BST');
      assert.equal(pyret.ffi.adtVariantName(sample), 'node');
      assert.deepEqual(pyret.ffi.adtFieldNames(sample), ['val', 'left', 'right']);
      assert.deepEqual(pyret.ffi.adtFieldMutabilities(sample), [false, true, false]);
      const mtVal = sample.fields[2];
      assert.equal(pyret.ffi.adtTypeName(mtVal), 'BST');
      assert.equal(pyret.ffi.adtVariantName(mtVal), 'mt');
      const spytialFn = pyret.ffi.getAdtMethod(sample, '_spytial');
      assert.equal(typeof spytialFn, 'function');
      assert.equal(await pyret.call(spytialFn), 'orientation: [below]');
      const tagFn = pyret.ffi.getAdtMethod(sample, 'tag-with');
      assert.equal(await pyret.call(tagFn, 'ok'), 'ok:node');
      assert.equal(pyret.ffi.getAdtMethod(sample, 'nonexistent'), undefined);
    }
    passed++;
  }

  {
    const pyret = await SP.createPyret();
    const res = await pyret.run([
      'use static context starter2024',
      'refine Pos from Number(n): n > 0 end',
      'fun clamp-pos(n :: Number) -> Pos:',
      '  if n > 0: n else: 1 end',
      'end',
      'fun tail-pos(n :: Number) -> Pos:',
      '  if n <= 1: 1 else: tail-pos(n - 1) end',
      'end',
      'explicit-p = 42 as Pos',
      'elided-p = explicit-p as Pos',
      'big = tail-pos(50000)',
      'clamp-pos(7) + elided-p + big',
    ].join('\n'));
    assert.equal(res.ok, true, res.errorMessage);
    assert.equal(pyret.ffi.toFloat(res.answer), 50);
    assert.equal(Array.isArray(res.recordedAsCasts), true);
    const kinds = new Set(res.recordedAsCasts.map((c) => c.kind));
    assert.equal(kinds.has('inferred'), true);
    assert.equal(kinds.has('explicit'), true);
    assert.equal(kinds.has('elided'), true);
    assert.equal(res.definedTypes.some((dt) => dt.name === 'Pos' && dt.defText.includes('refine Pos')), true);
    const qVal = await pyret.interact(':: explicit-p');
    assert.equal(qVal.ok, true, qVal.errorMessage);
    assert.equal(qVal.tag, 'type-query');
    const qTy = await pyret.interact(':: Pos');
    assert.equal(qTy.ok, true, qTy.errorMessage);
    assert.equal(qTy.tag, 'type-query');
    const interCast = await pyret.interact('clamp-pos(3) + (9 as Pos)');
    assert.equal(interCast.ok, true, interCast.errorMessage);
    assert.equal(pyret.ffi.toFloat(interCast.answer), 12);
    passed++;
  }

  {
    const pyret = await SP.createPyret();
    const srcA = [
      'use static context starter2024',
      'refine Pos from Number(n): n > 0 end',
      'fun guard-pos(x :: Number) -> Pos:',
      '  if x > 0: x else: 1 end',
      'end',
      'p = 42 as Pos',
      'guard-pos(7) + p',
    ].join('\n');
    const srcB = '\n\n\n' + srcA;

    const rA = await pyret.run(srcA);
    const rB = await pyret.run(srcB);
    assert.equal(rA.ok, true, rA.errorMessage);
    assert.equal(rB.ok, true, rB.errorMessage);
    assert.equal(rA.recordedAsCasts.length, 3);
    assert.deepEqual(
      rA.recordedAsCasts.map((c) => c.vcHash),
      rB.recordedAsCasts.map((c) => c.vcHash),
    );
    for (const c of rA.recordedAsCasts) {
      assert.equal(typeof c.vcHash, 'string');
      assert.equal(c.vcHash.length, 16);
      assert.equal(c.leanModuleName, `VC_${c.vcHash}`);
      assert.equal(c.isPredicateStoreFree, true);
      assert.equal(c.leanVcSource.includes('import StaticPyretVerify'), true);
      assert.equal(c.leanVcSource.includes('abbrev Statement : Prop :='), true);
    }

    const allHashes = rA.recordedAsCasts.map((c) => c.vcHash);
    for (const backend of ['js', 'vm']) {
      const rVer = await pyret.run(srcA, { backend, verifiedVcs: allHashes });
      assert.equal(rVer.ok, true, rVer.errorMessage);
      assert.equal(pyret.ffi.toFloat(rVer.answer), 49);
      assert.equal(rVer.recordedAsCasts.every((c) => c.kind === 'verified'), true);
      assert.equal(rVer.recordedAsCasts.some((c) => c.origKind === 'inferred'), true);
      assert.equal(rVer.recordedAsCasts.some((c) => c.origKind === 'explicit'), true);
    }

    const impureSrc = [
      'use static context starter2024',
      'var ticks :: Number = 0',
      'refine CountedPos from Number(n):',
      '  block:',
      '    ticks := ticks + 1',
      '    n > 0',
      '  end',
      'end',
      'v = 5 as CountedPos',
      'ticks',
    ].join('\n');
    const rImp0 = await pyret.run(impureSrc);
    assert.equal(rImp0.ok, true, rImp0.errorMessage);
    assert.equal(rImp0.recordedAsCasts.length, 1);
    assert.equal(rImp0.recordedAsCasts[0].isPredicateStoreFree, false);
    const rImp1 = await pyret.run(impureSrc, {
      verifiedVcs: [rImp0.recordedAsCasts[0].vcHash],
    });
    assert.equal(rImp1.ok, true, rImp1.errorMessage);
    assert.equal(rImp1.recordedAsCasts[0].kind, 'explicit');
    assert.equal(pyret.ffi.toFloat(rImp1.answer), 1);
    passed++;
  }

  {
    const pyret = await SP.createPyret();
    const solverSrc = [
      'use static context starter2024',
      'refine Pos from Number(n): n > 0 end',
      'fun id-pos(x :: Number) -> Pos:',
      '  if x > 0: x else: 1 end',
      'end',
      'id-pos(11) + (5 as Pos)',
    ].join('\n');

    const extracted = SP.extractCoreVcs(solverSrc);
    assert.equal(extracted.vcs.length, 3);
    assert.equal(extracted.recordedAsCasts.length, 3);
    assert.equal(Array.isArray(extracted.context.adts), true);
    assert.equal(Array.isArray(extracted.context.defs), true);
    for (const vc of extracted.vcs) {
      assert.equal(typeof vc.vcHash, 'string');
      assert.equal(vc.vcHash.length, 16);
      assert.equal(vc.isPredicateStoreFree, true);
      assert.equal(typeof vc.valExpr.tag, 'string');
      assert.equal(typeof vc.condOnBvar0Expr.tag, 'string');
    }

    const rProved = await pyret.run(solverSrc, {
      vcSolver: (vcs, ctx) => {
        assert.equal(vcs.length, 3);
        assert.equal(ctx.defs.length > 0, true);
        const out = new Map();
        for (const vc of vcs) out.set(vc.vcHash, 'proved');
        return out;
      },
    });
    assert.equal(rProved.ok, true, rProved.errorMessage);
    assert.equal(pyret.ffi.toFloat(rProved.answer), 16);
    assert.equal(rProved.recordedAsCasts.every((c) => c.kind === 'verified'), true);

    const badSrc = [
      'use static context starter2024',
      'refine Pos from Number(n): n > 0 end',
      'fun buggy(n :: Number) -> Pos:',
      '  n',
      'end',
      'buggy(-3)',
    ].join('\n');

    const rCex = await pyret.run(badSrc, {
      vcSolver: (vcs) => ({
        [vcs[0].vcHash]: { status: 'counterexample', message: 'n = -3' },
      }),
    });
    assert.equal(rCex.ok, false);
    assert.equal(rCex.tag, 'compile-error');
    assert.match(rCex.errorMessage, /Pos/);
    assert.match(rCex.errorMessage, /n = -3/);

    const rUnknown = await pyret.run(badSrc, {
      vcSolver: (vcs) => ({
        [vcs[0].vcHash]: 'unknown',
      }),
    });
    assert.equal(rUnknown.ok, false);
    assert.equal(rUnknown.tag, 'run-error');
    assert.match(rUnknown.errorMessage, /Predicate failure for Pos/);
    passed++;
  }

  console.log(`EVALUATOR_API_OK: ${passed}/${passed} passed`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
