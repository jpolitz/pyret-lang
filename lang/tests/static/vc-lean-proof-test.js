const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { execFileSync } = require('node:child_process');
const SP = require('../../build/ts-compiler/static/index.js');

const FORMAL_DIR = path.resolve(__dirname, '..', '..', 'formal');
const ALLOWED_AXIOMS = new Set(['propext', 'Quot.sound', 'Classical.choice']);
const BANNED_PROOF_TOKENS_RE =
  /\b(sorry|admit|axiom|opaque|unsafe|native_decide|implemented_by)\b|@\[\s*extern/;

function getLeanEnv() {
  const elanBin = path.join(os.homedir(), '.elan', 'bin');
  const curPath = process.env.PATH || '';
  return {
    ...process.env,
    PATH: curPath.includes(elanBin) ? curPath : `${elanBin}:${curPath}`,
  };
}

function ensureStaticPyretVerifyBuilt() {
  const oleanPath = path.join(
    FORMAL_DIR,
    '.lake',
    'build',
    'lib',
    'lean',
    'StaticPyretVerify.olean',
  );
  if (fs.existsSync(oleanPath)) return;
  execFileSync('lake', ['build', 'StaticPyretVerify'], {
    cwd: FORMAL_DIR,
    env: getLeanEnv(),
    stdio: 'pipe',
  });
}

function stripImportHeader(leanVcSource) {
  return String(leanVcSource || '').replace(/^\s*import\s+StaticPyretVerify\s*\n/, '');
}

function parseAxiomsForIdent(stdout, fullIdent) {
  const escaped = fullIdent.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  const noAxRe = new RegExp(`'${escaped}' does not depend on any axioms`);
  if (noAxRe.test(stdout)) {
    return { ok: true, axioms: [] };
  }
  const depRe = new RegExp(`'${escaped}' depends on axioms:\\s*\\[([^\\]]*)\\]`);
  const match = stdout.match(depRe);
  if (!match) {
    return { ok: false, axioms: [], reason: `Missing #print axioms output for ${fullIdent}` };
  }
  const axioms = match[1]
    .split(',')
    .map((s) => s.trim())
    .filter(Boolean);
  for (const ax of axioms) {
    if (!ALLOWED_AXIOMS.has(ax)) {
      return { ok: false, axioms, reason: `Disallowed axiom '${ax}' in ${fullIdent}` };
    }
  }
  return { ok: true, axioms };
}

function checkVcProofsWithLeanKernel(vcs, proofsByHash, opts = {}) {
  const entries = [];
  for (const vc of vcs) {
    if (!vc.isPredicateStoreFree) continue;
    const proofSource = proofsByHash[vc.vcHash];
    if (typeof proofSource !== 'string') continue;
    if (!opts.skipTokenScan && BANNED_PROOF_TOKENS_RE.test(proofSource)) {
      return {
        ok: false,
        verifiedHashes: [],
        reason: `Banned proof token in candidate proof for ${vc.vcHash}`,
      };
    }
    entries.push({ vc, proofSource });
  }
  if (entries.length === 0) {
    return { ok: true, verifiedHashes: [], axiomsByHash: new Map() };
  }

  const lines = ['import StaticPyretVerify', ''];
  for (const { vc, proofSource } of entries) {
    const checkThm = `__vc_checked_${vc.vcHash}`;
    lines.push(stripImportHeader(vc.leanVcSource));
    lines.push(`namespace Check_${vc.vcHash}`);
    lines.push('open StaticPyret StaticPyretVerify');
    lines.push(proofSource);
    lines.push(`theorem ${checkThm} : _root_.${vc.leanModuleName}.Statement := vc_proof`);
    lines.push(`#print axioms ${checkThm}`);
    lines.push(`end Check_${vc.vcHash}`);
    lines.push('');
  }

  const tmpFile = path.join(
    os.tmpdir(),
    `pyret_vc_check_${process.pid}_${Date.now()}_${Math.random().toString(36).slice(2, 8)}.lean`,
  );
  fs.writeFileSync(tmpFile, lines.join('\n'), 'utf8');
  try {
    let stdout = '';
    try {
      stdout = execFileSync('lake', ['env', 'lean', tmpFile], {
        cwd: FORMAL_DIR,
        env: getLeanEnv(),
        encoding: 'utf8',
        stdio: ['ignore', 'pipe', 'pipe'],
      });
    } catch (err) {
      return {
        ok: false,
        verifiedHashes: [],
        reason: String((err && (err.stderr || err.stdout || err.message)) || err),
      };
    }

    const axiomsByHash = new Map();
    const verifiedHashes = [];
    for (const { vc } of entries) {
      const fullIdent = `Check_${vc.vcHash}.__vc_checked_${vc.vcHash}`;
      const parsed = parseAxiomsForIdent(stdout, fullIdent);
      if (!parsed.ok) {
        return {
          ok: false,
          verifiedHashes: [],
          reason: parsed.reason,
        };
      }
      axiomsByHash.set(vc.vcHash, parsed.axioms);
      verifiedHashes.push(vc.vcHash);
    }
    return { ok: true, verifiedHashes, axiomsByHash };
  } finally {
    try {
      fs.unlinkSync(tmpFile);
    } catch (_e) {}
  }
}

async function main() {
  ensureStaticPyretVerifyBuilt();
  const pyret = await SP.createPyret();
  let passed = 0;

  {
    const src = [
      'use static context starter2024',
      'refine Pos from Number(n): n > 0 end',
      'fun guard-pos(x :: Number) -> Pos:',
      '  if x > 0: x else: 1 end',
      'end',
      'p = 42 as Pos',
      'guard-pos(7) + p',
    ].join('\n');

    const extracted = SP.extractCoreVcs(src);
    assert.equal(extracted.vcs.length, 3);
    const [vcThen, vcElse, vcExplicit] = extracted.vcs;

    const proofsByHash = {
      [vcThen.vcHash]: [
        `theorem vc_proof : _root_.${vcThen.leanModuleName}.Statement := by`,
        '  intro v0_x hv hgt a0',
        '  obtain ⟨a1, hgtRed⟩ := hgt a0',
        '  refine ⟨a1, PureRed.let_val (.refl a0 v0_x) hv.isVal ?_⟩',
        `  refine PureRed.app1_lam (PureRed.gvar_step (Δ := _root_.${vcThen.leanModuleName}.vcAdts) (D := _root_.${vcThen.leanModuleName}.vcDefs) (a0 := a0) (idx := 0) rfl) (.refl a0 v0_x) hv.isVal ?_`,
        '  cases hv with',
        '  | mk nv => exact hgtRed',
      ].join('\n'),
      [vcElse.vcHash]: [
        `theorem vc_proof : _root_.${vcElse.leanModuleName}.Statement := by`,
        '  solve_closed_vc',
      ].join('\n'),
      [vcExplicit.vcHash]: [
        `theorem vc_proof : _root_.${vcExplicit.leanModuleName}.Statement := by`,
        '  solve_closed_vc',
      ].join('\n'),
    };

    const kernelRes = checkVcProofsWithLeanKernel(extracted.vcs, proofsByHash);
    assert.equal(kernelRes.ok, true, kernelRes.reason);
    assert.deepEqual(
      kernelRes.verifiedHashes,
      extracted.vcs.map((v) => v.vcHash),
    );

    const unverifiedComp = SP.compileStatic(src);
    const verifiedComp = SP.compileStatic(src, { verifiedVcs: kernelRes.verifiedHashes });
    assert.equal(unverifiedComp.leafJs.includes('"Pos"'), true);
    assert.equal(verifiedComp.leafJs.includes('"Pos"'), false);

    for (const backend of ['js', 'vm']) {
      const runRes = await pyret.run(src, {
        backend,
        verifiedVcs: kernelRes.verifiedHashes,
      });
      assert.equal(runRes.ok, true, runRes.errorMessage);
      assert.equal(pyret.ffi.toFloat(runRes.answer), 49);
      assert.equal(runRes.recordedAsCasts.every((c) => c.kind === 'verified'), true);
    }
    passed++;
  }

  {
    const strSrc = [
      'use static context starter2024',
      'refine NonEmptyStr from String(s): string-length(s) > 0 end',
      'greeting = "ahoy" as NonEmptyStr',
      'string-length(greeting)',
    ].join('\n');

    const runRes = await pyret.run(strSrc, {
      vcSolver: (vcs) => {
        assert.equal(vcs.length, 1);
        const [vc] = vcs;
        const res = checkVcProofsWithLeanKernel(vcs, {
          [vc.vcHash]: `theorem vc_proof : _root_.${vc.leanModuleName}.Statement := by solve_closed_vc`,
        });
        assert.equal(res.ok, true, res.reason);
        return { [vc.vcHash]: 'proved' };
      },
    });
    assert.equal(runRes.ok, true, runRes.errorMessage);
    assert.equal(pyret.ffi.toFloat(runRes.answer), 4);
    assert.equal(runRes.recordedAsCasts.length, 1);
    assert.equal(runRes.recordedAsCasts[0].kind, 'verified');
    passed++;
  }

  {
    const badSrc = [
      'use static context starter2024',
      'refine Pos from Number(n): n > 0 end',
      'fun buggy(n :: Number) -> Pos:',
      '  n',
      'end',
      'buggy(-3)',
    ].join('\n');

    const extracted = SP.extractCoreVcs(badSrc);
    assert.equal(extracted.vcs.length, 1);
    const [badVc] = extracted.vcs;

    const wrongTacticRes = checkVcProofsWithLeanKernel(extracted.vcs, {
      [badVc.vcHash]: `theorem vc_proof : _root_.${badVc.leanModuleName}.Statement := by solve_closed_vc`,
    });
    assert.equal(wrongTacticRes.ok, false);
    assert.deepEqual(wrongTacticRes.verifiedHashes, []);

    const spoofShadowRes = checkVcProofsWithLeanKernel(extracted.vcs, {
      [badVc.vcHash]: [
        'abbrev Statement : Prop := True',
        'theorem vc_proof : Statement := trivial',
      ].join('\n'),
    });
    assert.equal(spoofShadowRes.ok, false);
    assert.deepEqual(spoofShadowRes.verifiedHashes, []);

    const sorryTokenRes = checkVcProofsWithLeanKernel(extracted.vcs, {
      [badVc.vcHash]: `theorem vc_proof : _root_.${badVc.leanModuleName}.Statement := by sorry`,
    });
    assert.equal(sorryTokenRes.ok, false);
    assert.match(sorryTokenRes.reason, /Banned proof token/);

    const sorryAxiomRes = checkVcProofsWithLeanKernel(
      extracted.vcs,
      {
        [badVc.vcHash]: `theorem vc_proof : _root_.${badVc.leanModuleName}.Statement := by sorry`,
      },
      { skipTokenScan: true },
    );
    assert.equal(sorryAxiomRes.ok, false);
    assert.match(sorryAxiomRes.reason, /sorryAx/);

    const fallbackRun = await pyret.run(badSrc, {
      verifiedVcs: wrongTacticRes.verifiedHashes,
    });
    assert.equal(fallbackRun.ok, false);
    assert.equal(fallbackRun.tag, 'run-error');
    assert.match(fallbackRun.errorMessage, /Predicate failure for Pos/);
    passed++;
  }

  console.log(`VC_LEAN_PROOF_OK: ${passed}/${passed} passed`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
