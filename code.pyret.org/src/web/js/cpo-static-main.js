'use strict';

const HTTP_RE = new RegExp('^https?://', 'i');
const REPL_SENTINEL = '__PYRET_STATIC_REPL_START__';

function bootStaticPyretCPO(deps) {
  const {
    amd,
    staticPyret,
    runtimePkg,
    initBundledLeanWasm,
  } = deps;

  window.STATIC_PYRET_LOADED = true;
  if (typeof window.define === 'undefined') {
    window.define = function() {};
  }
  if (typeof window.requirejs === 'undefined') {
    window.requirejs = function() {};
  }

  const jsnums = amd.amdRequire('pyret-base/js/js-numbers');

  const replPaneEl = document.getElementById('REPL');
  let replContainerEl = replPaneEl ? replPaneEl.querySelector('.repl') : null;
  if (!replContainerEl && replPaneEl) {
    replContainerEl = document.createElement('div');
    replContainerEl.className = 'repl';
    replContainerEl.setAttribute('tabindex', '-1');
    replContainerEl.setAttribute('role', 'application');
    replPaneEl.appendChild(replContainerEl);
  }
  let outputEl = document.getElementById('output');
  if (!outputEl && replContainerEl) {
    outputEl = document.createElement('div');
    outputEl.id = 'output';
    outputEl.setAttribute('aria-hidden', 'true');
    outputEl.className = 'cm-s-default';
    replContainerEl.appendChild(outputEl);
  }
  const runButton = window.$ ? window.$('#runButton') : null;
  const runDropdown = window.$ ? window.$('#runDropdown') : null;
  const breakButtonEl = document.getElementById('breakButton');

  const history = [];
  let historyIdx = 0;

  function appendOutputChild(node) {
    if (outputEl && node) {
      outputEl.appendChild(node);
      if (replContainerEl) replContainerEl.scrollTop = replContainerEl.scrollHeight;
      outputEl.scrollTop = outputEl.scrollHeight;
    }
  }

  async function renderValueInnerNode(rt, val) {
    if (rt.isImageVal && rt.isImageVal(val)) {
      const canvas = document.createElement('canvas');
      canvas.className = 'pyret-image-canvas';
      rt.renderImageOnCanvas(val, canvas);
      return canvas;
    }
    if (rt.prims && rt.prims['is-table'] && rt.prims['is-table'](val)) {
      const tbl = document.createElement('table');
      tbl.className = 'pyret-table';
      tbl.style.borderCollapse = 'collapse';
      tbl.style.margin = '4px 0';
      const thead = document.createElement('thead');
      const hr = document.createElement('tr');
      for (const h of val.cols) {
        const th = document.createElement('th');
        th.textContent = h;
        th.style.border = '1px solid #cbd5e1';
        th.style.padding = '4px 8px';
        th.style.background = '#f1f5f9';
        hr.appendChild(th);
      }
      thead.appendChild(hr);
      tbl.appendChild(thead);
      const tbody = document.createElement('tbody');
      for (let r = 0; r < val.rows.length; r++) {
        const tr = document.createElement('tr');
        for (let c = 0; c < val.cols.length; c++) {
          const td = document.createElement('td');
          td.style.border = '1px solid #cbd5e1';
          td.style.padding = '4px 8px';
          const cellSpan = await renderValueOutputSpan(rt, val.rows[r][c]);
          td.appendChild(cellSpan);
          tr.appendChild(td);
        }
        tbody.appendChild(tr);
      }
      tbl.appendChild(tbody);
      return tbl;
    }
    if (jsnums && jsnums.isRational && jsnums.isRational(val) && !jsnums.isInteger(val)) {
      const numr = val.numerator();
      const denr = val.denominator();
      const decimal = jsnums.toRepeatingDecimal(numr, denr);
      const prePointString = String(decimal[0]);
      const postPointString = String(decimal[1]);
      const decRpt = String(decimal[2]);
      const numrString = numr.toString();
      const denrString = denr.toString();

      const outSpan = document.createElement('span');
      outSpan.className = 'replToggle replTextOutput rationalNumber';
      let showingFraction = false;
      function renderRationalState() {
        outSpan.innerHTML = '';
        if (showingFraction) {
          outSpan.classList.add('fraction');
          outSpan.textContent = numrString + '/' + denrString;
        } else {
          outSpan.classList.remove('fraction');
          outSpan.appendChild(document.createTextNode(prePointString + '.' + postPointString));
          if (decRpt !== '0') {
            const rpt = document.createElement('span');
            rpt.className = 'rationalNumber rationalRepeat';
            rpt.textContent = decRpt;
            outSpan.appendChild(rpt);
          }
        }
      }
      renderRationalState();
      outSpan.addEventListener('click', (e) => {
        showingFraction = !showingFraction;
        renderRationalState();
        e.stopPropagation();
      });
      return outSpan;
    }
    const reprStr = await rt.runAsync(() => rt.toReprVal(val), { gasPerSlice: 200 });
    return document.createTextNode(String(reprStr));
  }

  async function renderValueOutputSpan(rt, val) {
    const inner = await renderValueInnerNode(rt, val);
    const span = document.createElement('span');
    span.className = 'replOutput';
    span.appendChild(inner);
    return span;
  }

  function resolveUrlFileTarget(baseUrl, relPath) {
    const normBase = baseUrl.endsWith('/') ? baseUrl : (baseUrl + '/');
    try {
      return new URL(relPath, normBase).toString();
    } catch (_e) {
      return normBase + relPath;
    }
  }

  function rewriteStaticFetchUrl(urlStr) {
    if (typeof window.STATIC_URL_REWRITE === 'function') {
      return window.STATIC_URL_REWRITE(urlStr);
    }
    return urlStr;
  }

  function detectCurrentShareUrl() {
    const combined = (window.location.search || '') + '&' + (window.location.hash || '').replace(/^#/, '');
    const m = /(?:^|&)shareurl=([^&]*)/.exec(combined);
    if (m && m[1]) {
      try { return decodeURIComponent(m[1]); } catch (_e) { return m[1]; }
    }
    return '';
  }

  async function fetchTextBrowser(urlStr, signal) {
    const actual = rewriteStaticFetchUrl(urlStr);
    const resp = await window.fetch(actual, signal ? { signal } : undefined);
    if (!resp.ok) {
      throw new Error('HTTP ' + resp.status + ' loading ' + actual);
    }
    return await resp.text();
  }

  function hasHostFsRpc() {
    return Boolean(window.MESSAGES && typeof window.MESSAGES.sendRpc === 'function');
  }

  async function hostReadFileString(p) {
    const contents = await window.MESSAGES.sendRpc('fs', 'readFile', [p]);
    if (typeof contents === 'string') return contents;
    if (contents instanceof Uint8Array) return new TextDecoder('utf-8').decode(contents);
    if (contents && contents.type === 'Buffer' && Array.isArray(contents.data)) {
      return new TextDecoder('utf-8').decode(new Uint8Array(contents.data));
    }
    if (Array.isArray(contents)) return new TextDecoder('utf-8').decode(new Uint8Array(contents));
    return new TextDecoder('utf-8').decode(new Uint8Array(contents));
  }

  async function hostExists(p) {
    try {
      await window.MESSAGES.sendRpc('fs', 'stat', [p]);
      return true;
    } catch (_e) {
      return false;
    }
  }

  async function hostResolveRelative(loadPath, rel) {
    const isAbs = await window.MESSAGES.sendRpc('path', 'isAbsolute', [rel]);
    const joined = isAbs ? rel : await window.MESSAGES.sendRpc('path', 'join', [loadPath || '.', rel]);
    const dir = await window.MESSAGES.sendRpc('path', 'dirname', [joined]);
    const resolved = await window.MESSAGES.sendRpc('path', 'resolve', [joined]);
    return { joined, dir, resolved };
  }

  async function prefetchImportsFromRpc(src, baseDirOrUrl, seen, loadPath, signal, displayUri, extraSources, extraCsvResources, stateObj) {
    if (signal && signal.aborted) {
      const abErr = new Error('Program stopped by user');
      abErr.isUserBreak = true;
      throw abErr;
    }
    let prog;
    try {
      prog = staticPyret.staticSurfaceParse(src, displayUri || baseDirOrUrl || 'definitions');
    } catch (_parseErr) {
      return;
    }
    const specs = [];
    if (prog._use && prog._use.mod && prog._use.mod.$name === 's-special-import') {
      specs.push(prog._use.mod);
    }
    for (const imp of prog.imports || []) {
      const it = (imp.$name === 's-include' || imp.$name === 's-include-from') ? imp.mod : imp.file;
      if (it && it.$name === 's-special-import') specs.push(it);
    }

    const urlFileMode = window.URL_FILE_MODE || 'all-remote';

    for (const spec of specs) {
      if (signal && signal.aborted) {
        const abErr = new Error('Program stopped by user');
        abErr.isUserBreak = true;
        throw abErr;
      }
      const kind = spec.kind;
      const args = spec.args || [];
      if (kind === 'file' && args.length >= 1) {
        const rel = args[0];
        if (HTTP_RE.test(baseDirOrUrl)) {
          const fullUrl = resolveUrlFileTarget(baseDirOrUrl, rel);
          if (seen.has(fullUrl)) continue;
          seen.add(fullUrl);
          if (extraSources[fullUrl] === undefined) {
            const text = await fetchTextBrowser(fullUrl, signal);
            extraSources[fullUrl] = text;
            const subBase = fullUrl.slice(0, fullUrl.lastIndexOf('/'));
            await prefetchImportsFromRpc(text, subBase, seen, loadPath, signal, fullUrl, extraSources, extraCsvResources, stateObj);
          }
        } else if (hasHostFsRpc()) {
          let pathInfo;
          try {
            pathInfo = await hostResolveRelative(loadPath, rel);
          } catch (e) {
            throw new Error('Cannot resolve file("' + rel + '"): ' + (e && e.message ? e.message : String(e)));
          }
          if (stateObj) stateObj.usedHostFs = true;
          const { joined, dir, resolved } = pathInfo;
          if (seen.has(resolved)) continue;
          seen.add(resolved);
          if (extraSources[resolved] === undefined) {
            let text;
            try {
              text = await hostReadFileString(joined);
            } catch (e) {
              throw new Error('Cannot read file("' + rel + '"): ' + (e && e.message ? e.message : String(e)));
            }
            extraSources[resolved] = text;
            await prefetchImportsFromRpc(text, '', seen, dir, signal, resolved, extraSources, extraCsvResources, stateObj);
          }
        }
      } else if ((kind === 'url' && args.length >= 1) || (kind === 'url-file' && args.length >= 2)) {
        const fullUrl = kind === 'url' ? args[0] : resolveUrlFileTarget(args[0], args[1]);
        if (kind === 'url-file' && urlFileMode !== 'all-remote' && hasHostFsRpc()) {
          const rel = args[1];
          const pathInfo = await hostResolveRelative(loadPath, rel);
          const useLocal = urlFileMode === 'all-local' ? true : await hostExists(pathInfo.joined);
          if (useLocal) {
            if (stateObj) stateObj.usedHostFs = true;
            const { joined, dir, resolved } = pathInfo;
            if (!seen.has(resolved)) {
              seen.add(resolved);
              if (extraSources[resolved] === undefined) {
                let text;
                try {
                  text = await hostReadFileString(joined);
                } catch (e) {
                  throw new Error('Cannot read local url-file "' + rel + '": ' + (e && e.message ? e.message : String(e)));
                }
                extraSources[resolved] = text;
                await prefetchImportsFromRpc(text, '', seen, dir, signal, resolved, extraSources, extraCsvResources, stateObj);
              }
            }
            continue;
          }
        }
        if (seen.has(fullUrl)) continue;
        seen.add(fullUrl);
        if (extraSources[fullUrl] === undefined) {
          const text = await fetchTextBrowser(fullUrl, signal);
          extraSources[fullUrl] = text;
          const subBase = fullUrl.slice(0, fullUrl.lastIndexOf('/'));
          await prefetchImportsFromRpc(text, subBase, seen, loadPath, signal, fullUrl, extraSources, extraCsvResources, stateObj);
        }
      } else if ((kind === 'resource-csv-url' && args.length >= 1) || (kind === 'resource-csv-file' && args.length >= 2)) {
        const rawTarget = kind === 'resource-csv-file'
          ? resolveUrlFileTarget(args[0], args[1])
          : (HTTP_RE.test(args[0]) || !baseDirOrUrl ? args[0] : resolveUrlFileTarget(baseDirOrUrl, args[0]));
        if (extraCsvResources[rawTarget] === undefined) {
          const csvText = await fetchTextBrowser(rawTarget, signal);
          extraCsvResources[rawTarget] = csvText;
          extraCsvResources[args[0]] = csvText;
          if (typeof staticPyret.registerCsvResource === 'function') {
            staticPyret.registerCsvResource(rawTarget, csvText);
            staticPyret.registerCsvResource(args[0], csvText);
          }
        }
      }
    }
  }

  function renderCheckSummaryDOM(summary) {
    const root = document.createElement('div');
    root.className = 'check-results';

    const allPassed = summary.failed === 0;
    const sumBlock = document.createElement('div');
    sumBlock.className = 'testing-summary check-block ' + (allPassed ? 'check-block-success' : 'check-block-failed');
    if (summary.total === 0) {
      sumBlock.textContent = "The program didn't define any tests.";
    } else if (allPassed) {
      sumBlock.textContent = summary.total === 1
        ? 'Looks shipshape, your test passed, mate!'
        : ('Looks shipshape, all ' + summary.total + ' tests passed, mate!');
    } else {
      sumBlock.textContent = summary.passed + ' / ' + summary.total + ' tests passed (' + summary.failed + ' failed).';
    }
    root.appendChild(sumBlock);

    for (const blk of summary.blocks) {
      const hasFail = blk.failed > 0;
      const bDiv = document.createElement('div');
      bDiv.className = 'check-block ' + (hasFail ? 'check-block-failed' : 'check-block-success');

      const hdr = document.createElement('div');
      hdr.className = 'check-block-header';
      hdr.style.cursor = 'pointer';
      hdr.style.fontWeight = '600';
      hdr.textContent = blk.name + ': ' + blk.passed + '/' + blk.tests.length + ' passed';
      bDiv.appendChild(hdr);

      const body = document.createElement('div');
      body.className = 'check-block-tests';
      for (const t of blk.tests) {
        const tDiv = document.createElement('div');
        tDiv.className = 'check-block-test';
        tDiv.textContent = t.passed ? 'Passed' : ('Test failed (' + (t.loc || '') + '): ' + t.message);
        body.appendChild(tDiv);
      }
      bDiv.appendChild(body);
      root.appendChild(bDiv);
    }

    const doneMarker = document.createElement('span');
    doneMarker.className = 'check-results-done-rendering';
    root.appendChild(doneMarker);
    return root;
  }

  function renderErrorsDOM(errors) {
    const errDiv = document.createElement('div');
    errDiv.className = 'compile-error';
    errDiv.style.color = '#b91c1c';
    errDiv.style.whiteSpace = 'pre-wrap';
    errDiv.style.padding = '6px 8px';
    errDiv.textContent = errors.join('\n');
    return errDiv;
  }

  function sliceLoc(src, loc) {
    if (loc && typeof loc.startChar === 'number' && typeof loc.endChar === 'number') {
      return src.slice(loc.startChar, loc.endChar);
    }
    return '';
  }

  function combineReplSource(defsSrc, priorInteractions, interSrc) {
    let useSlice = '';
    const importSlices = [];
    const defBodySlices = [];
    if (defsSrc && defsSrc.trim() !== '') {
      const defsProg = staticPyret.staticSurfaceParse(defsSrc, 'definitions');
      if (defsProg._use) {
        useSlice = sliceLoc(defsSrc, defsProg._use.l);
      }
      for (const imp of defsProg.imports || []) {
        importSlices.push(sliceLoc(defsSrc, imp.l));
      }
      const defStmts = (defsProg.block && defsProg.block.stmts) ? defsProg.block.stmts : [];
      for (const st of defStmts) {
        if (st.$name === 's-check') continue;
        defBodySlices.push(sliceLoc(defsSrc, st.l));
      }
    }
    const priorSlices = [];
    for (let i = 0; i < priorInteractions.length; i++) {
      const pSrc = priorInteractions[i];
      const pProg = staticPyret.staticSurfaceParse(pSrc, 'interactions-' + i);
      for (const imp of pProg.imports || []) {
        importSlices.push(sliceLoc(pSrc, imp.l));
      }
      const pStmts = (pProg.block && pProg.block.stmts) ? pProg.block.stmts : [];
      for (const st of pStmts) {
        if (st.$name === 's-check') continue;
        priorSlices.push(sliceLoc(pSrc, st.l));
      }
    }
    const curProg = staticPyret.staticSurfaceParse(interSrc, 'interactions');
    for (const imp of curProg.imports || []) {
      importSlices.push(sliceLoc(interSrc, imp.l));
    }
    const curStmts = (curProg.block && curProg.block.stmts) ? curProg.block.stmts : [];
    const curBodySlices = curStmts.map((st) => sliceLoc(interSrc, st.l));
    if (curBodySlices.length === 0) {
      curBodySlices.push('nothing');
    }
    return [
      useSlice,
      ...importSlices,
      ...defBodySlices,
      ...priorSlices,
      '_ = print("' + REPL_SENTINEL + '")',
      ...curBodySlices,
    ].filter((s) => s !== '').join('\n');
  }

  const promptParent = replContainerEl || replPaneEl;
  let promptContainer = promptParent ? promptParent.querySelector('.prompt-container') : null;
  if (!promptContainer && promptParent) {
    promptContainer = document.createElement('div');
    promptContainer.className = 'prompt-container';
    const promptSign = document.createElement('span');
    promptSign.className = 'repl-prompt-sign';
    promptSign.setAttribute('aria-hidden', 'true');
    promptSign.setAttribute('aria-label', 'REPL prompt');
    const promptInner = document.createElement('div');
    promptInner.className = 'repl-prompt';
    promptContainer.appendChild(promptSign);
    promptContainer.appendChild(promptInner);
    promptParent.appendChild(promptContainer);
  }
  const replPromptTarget = promptContainer ? (promptContainer.querySelector('.repl-prompt') || promptContainer) : document.createElement('div');

  const promptCM = window.CodeMirror(replPromptTarget, {
    mode: 'pyret',
    lineNumbers: false,
    indentUnit: 2,
    extraKeys: {
      Enter: (cm) => {
        const code = cm.getValue();
        if (!code.trim()) return;
        history.push(code);
        historyIdx = history.length;
        cm.setValue('');
        if (window.CPO && window.CPO.events) {
          window.CPO.events.triggerOnInteraction(code);
        }
        runInteractionInternal(code);
      },
      'Shift-Enter': 'newlineAndIndent',
      Up: (cm) => {
        if (cm.getCursor().line === 0 && historyIdx > 0) {
          historyIdx--;
          cm.setValue(history[historyIdx]);
          cm.setCursor(cm.lineCount(), 0);
        } else {
          return window.CodeMirror.Pass;
        }
      },
      Down: (cm) => {
        if (cm.getCursor().line === cm.lineCount() - 1 && historyIdx < history.length) {
          historyIdx++;
          cm.setValue(historyIdx === history.length ? '' : history[historyIdx]);
          cm.setCursor(cm.lineCount(), 0);
        } else {
          return window.CodeMirror.Pass;
        }
      },
    },
  });

  let isRunningState = false;
  let activeRunId = 0;
  let activeLoadAbort = null;
  let activeRuntime = null;
  let lastAcceptedDefsSrc = '';
  let lastAcceptedShareUrl = '';
  let acceptedInteractions = [];
  let activeExtraSources = Object.create(null);
  let activeExtraCsvResources = Object.create(null);
  let activePrefetchState = { usedHostFs: false };
  let cachedHostDocDir = null;

  async function resolveEffectiveBaseDir(shareUrl, usedHostFs) {
    if (shareUrl && shareUrl.includes('/')) {
      return shareUrl.slice(0, shareUrl.lastIndexOf('/'));
    }
    if (usedHostFs && hasHostFsRpc()) {
      if (!cachedHostDocDir) {
        try {
          cachedHostDocDir = await window.MESSAGES.sendRpc('path', 'resolve', ['.']);
        } catch (_e) {
          cachedHostDocDir = '.';
        }
      }
      return cachedHostDocDir;
    }
    return '.';
  }

  function setRunningUI(running) {
    isRunningState = Boolean(running);
    if (breakButtonEl) breakButtonEl.disabled = !running;
    if (runButton) runButton.attr('disabled', running);
    if (runDropdown) runDropdown.attr('disabled', running);
    if (promptContainer) {
      promptContainer.style.display = running ? 'none' : 'block';
    }
  }

  function clearPreviousRunHighlights() {
    if (window.CPO && window.CPO.editor && window.CPO.editor.cm && typeof window.CPO.editor.cm.getAllMarks === 'function') {
      const marks = window.CPO.editor.cm.getAllMarks();
      for (let i = 0; i < marks.length; i++) {
        if (marks[i] && marks[i].className === 'previous-run-highlight') {
          marks[i].clear();
        }
      }
    }
  }

  function stopCurrentRun() {
    const wasLoading = Boolean(activeLoadAbort);
    if (wasLoading) {
      activeRunId++;
      const ctrl = activeLoadAbort;
      activeLoadAbort = null;
      try { ctrl.abort(); } catch (_e) {}
      if (activeRuntime && typeof activeRuntime.breakAll === 'function') {
        activeRuntime.breakAll();
      }
      appendOutputChild(renderErrorsDOM(['Program stopped by user']));
      setRunningUI(false);
      promptCM.refresh();
      return;
    }
    if (activeRuntime && typeof activeRuntime.breakAll === 'function') {
      activeRuntime.breakAll();
    }
  }

  async function compileVerifyAndRun(src, opts) {
    await initBundledLeanWasm();
    const meta = staticPyret.elaborateSourceWithMeta(src, {
      uri: opts.uri || 'interactions',
      baseDir: opts.baseDir || '.',
      urlFileMode: window.URL_FILE_MODE || 'all-remote',
      modules: opts.extraSources,
      resources: opts.extraCsvResources,
      checkMode: opts.checkMode !== false,
      requireContextHeader: false,
    });
    const leanRes = staticPyret.checkProgramWasm(meta.program);
    if (!leanRes.ok) {
      const err = new Error('Lean IR checker rejected elaborated program: ' + leanRes.error);
      err.code = 'lean-check-error';
      throw err;
    }
    const js = staticPyret.compileProgramToJS(meta.program);
    const rt = runtimePkg.createStaticRuntime(jsnums, {
      stdout: opts.onStdout,
      outputContainer: opts.outputContainer,
      reactorEvents: opts.reactorEvents,
    });
    activeRuntime = rt;
    window.THE_RUNTIME = rt;
    const entry = staticPyret.instantiateProgram(js, rt);
    const rawValue = await rt.runAsync(entry, { gasPerSlice: 200 });
    const checkSummary = staticPyret.extractCheckResultsFromRuntime(rt, 'text');
    return {
      rawValue,
      checkSummary,
      hasCheckLog: Boolean(meta.hasCheckLog),
      rt,
    };
  }

  async function runDefinitionsInternal(src, opts) {
    document.body.classList.remove('hideInteractions');
    clearPreviousRunHighlights();
    if (outputEl) outputEl.innerHTML = '';
    const myRunId = ++activeRunId;
    if (activeLoadAbort) {
      try { activeLoadAbort.abort(); } catch (_e) {}
      activeLoadAbort = null;
    }
    if (isRunningState && activeRuntime && typeof activeRuntime.breakAll === 'function') {
      activeRuntime.breakAll();
    }
    acceptedInteractions = [];
    lastAcceptedDefsSrc = '';
    const extraSources = Object.create(null);
    const extraCsvResources = Object.create(null);
    const prefetchState = { usedHostFs: false };
    activeExtraSources = extraSources;
    activeExtraCsvResources = extraCsvResources;
    activePrefetchState = prefetchState;
    if (src === '') {
      setRunningUI(false);
      promptCM.refresh();
      return { ok: true };
    }
    const loadAbort = typeof AbortController === 'function' ? new AbortController() : null;
    activeLoadAbort = loadAbort;
    setRunningUI(true);
    try {
      const shareUrl = detectCurrentShareUrl();
      lastAcceptedShareUrl = shareUrl;
      const prefetchBase = shareUrl && shareUrl.includes('/') ? shareUrl.slice(0, shareUrl.lastIndexOf('/')) : '';
      await prefetchImportsFromRpc(src, prefetchBase, new Set(), '.', loadAbort ? loadAbort.signal : null, 'definitions', extraSources, extraCsvResources, prefetchState);
      if (activeLoadAbort === loadAbort) activeLoadAbort = null;
      if (myRunId !== activeRunId) {
        return { ok: false, errors: ['Program stopped by user'] };
      }
      const effBaseDir = await resolveEffectiveBaseDir(shareUrl, prefetchState.usedHostFs);
      const checkMode = !opts || opts.check !== false;
      const res = await compileVerifyAndRun(src, {
        uri: shareUrl || 'definitions',
        baseDir: effBaseDir,
        extraSources,
        extraCsvResources,
        checkMode,
        outputContainer: outputEl,
        onStdout: (s) => {
          if (myRunId !== activeRunId) return;
          const pre = document.createElement('pre');
          pre.className = 'replTextOutput';
          pre.textContent = s;
          appendOutputChild(pre);
        },
      });
      if (myRunId !== activeRunId) {
        return { ok: false, errors: ['Program stopped by user'] };
      }
      lastAcceptedDefsSrc = src;
      if (res.rawValue !== res.rt.NOTHING) {
        const valSpan = await renderValueOutputSpan(res.rt, res.rawValue);
        const wrap = document.createElement('div');
        wrap.className = 'trace';
        wrap.appendChild(valSpan);
        appendOutputChild(wrap);
      }
      if (checkMode && (res.checkSummary || res.hasCheckLog)) {
        const summary = res.checkSummary || { total: 0, passed: 0, failed: 0, blocks: [] };
        appendOutputChild(renderCheckSummaryDOM(summary));
      } else {
        const doneMarker = document.createElement('span');
        doneMarker.className = 'check-results-done-rendering';
        appendOutputChild(doneMarker);
      }
      return { ok: true, checkSummary: res.checkSummary };
    } catch (err) {
      if (activeLoadAbort === loadAbort) activeLoadAbort = null;
      if (myRunId !== activeRunId) {
        return { ok: false, errors: ['Program stopped by user'] };
      }
      const isAbort = err && (err.name === 'AbortError' || err.isUserBreak === true);
      const msg = isAbort ? 'Program stopped by user' : (err && err.message ? err.message : String(err));
      appendOutputChild(renderErrorsDOM([msg]));
      return { ok: false, errors: [msg] };
    } finally {
      if (activeLoadAbort === loadAbort) activeLoadAbort = null;
      if (myRunId === activeRunId) {
        setRunningUI(false);
        promptCM.refresh();
      }
    }
  }

  async function runInteractionInternal(src) {
    document.body.classList.remove('hideInteractions');
    const myRunId = ++activeRunId;
    if (activeLoadAbort) {
      try { activeLoadAbort.abort(); } catch (_e) {}
      activeLoadAbort = null;
    }
    if (isRunningState && activeRuntime && typeof activeRuntime.breakAll === 'function') {
      activeRuntime.breakAll();
    }
    const echo = document.createElement('div');
    echo.className = 'echo-container';
    const echoPre = document.createElement('pre');
    echoPre.textContent = '>>> ' + src;
    echo.appendChild(echoPre);
    appendOutputChild(echo);

    setRunningUI(true);
    try {
      const shareUrl = lastAcceptedShareUrl || detectCurrentShareUrl();
      const prefetchBase = shareUrl && shareUrl.includes('/') ? shareUrl.slice(0, shareUrl.lastIndexOf('/')) : '';
      await prefetchImportsFromRpc(src, prefetchBase, new Set(), '.', null, 'interactions', activeExtraSources, activeExtraCsvResources, activePrefetchState);
      if (myRunId !== activeRunId) {
        return { ok: false, errors: ['Program stopped by user'] };
      }
      const combinedSrc = combineReplSource(lastAcceptedDefsSrc, acceptedInteractions, src);
      const effBaseDir = await resolveEffectiveBaseDir(shareUrl, activePrefetchState.usedHostFs);
      let replOutputStarted = false;
      const sinkEl = document.createElement('div');
      const interUsesInteractive = src.includes('interact') || src.includes('big-bang');
      const res = await compileVerifyAndRun(combinedSrc, {
        uri: 'interactions',
        baseDir: effBaseDir,
        extraSources: activeExtraSources,
        extraCsvResources: activeExtraCsvResources,
        checkMode: true,
        outputContainer: interUsesInteractive ? outputEl : sinkEl,
        reactorEvents: interUsesInteractive ? undefined : ['stop', 'stop', 'stop', 'stop'],
        onStdout: (s) => {
          if (myRunId !== activeRunId) return;
          if (!replOutputStarted) {
            if (s === REPL_SENTINEL) {
              replOutputStarted = true;
            }
            return;
          }
          const wrap = document.createElement('div');
          wrap.className = 'trace';
          const pre = document.createElement('pre');
          pre.className = 'replTextOutput';
          pre.textContent = s;
          wrap.appendChild(pre);
          appendOutputChild(wrap);
        },
      });
      if (myRunId !== activeRunId) {
        return { ok: false, errors: ['Program stopped by user'] };
      }
      acceptedInteractions.push(src);
      if (res.rawValue !== res.rt.NOTHING) {
        const valSpan = await renderValueOutputSpan(res.rt, res.rawValue);
        if (myRunId !== activeRunId) {
          return { ok: false, errors: ['Program stopped by user'] };
        }
        const wrap = document.createElement('div');
        wrap.className = 'trace';
        wrap.appendChild(valSpan);
        appendOutputChild(wrap);
      }
      if (res.checkSummary && res.checkSummary.total > 0) {
        appendOutputChild(renderCheckSummaryDOM(res.checkSummary));
      }
      return { ok: true };
    } catch (err) {
      if (myRunId !== activeRunId) {
        return { ok: false, errors: ['Program stopped by user'] };
      }
      const isAbort = err && (err.name === 'AbortError' || err.isUserBreak === true);
      const msg = isAbort ? 'Program stopped by user' : (err && err.message ? err.message : String(err));
      appendOutputChild(renderErrorsDOM([msg]));
      return { ok: false, errors: [msg] };
    } finally {
      if (myRunId === activeRunId) {
        setRunningUI(false);
        promptCM.refresh();
      }
    }
  }

  const replWidget = {
    cm: promptCM,
    isRunning: () => isRunningState,
    runCode: (src, opts) => runDefinitionsInternal(src, opts),
    runner: (src) => runInteractionInternal(src),
    stop: () => stopCurrentRun(),
    refresh: () => promptCM.refresh(),
  };

  if (breakButtonEl) {
    breakButtonEl.disabled = true;
    breakButtonEl.addEventListener('click', () => {
      stopCurrentRun();
    });
  }

  const CPO = window.CPO || {};
  window.CPO = CPO;
  window.replWidget = CPO.replWidget = replWidget;

  function doEditorRun(src, synthetic) {
    if (!synthetic && CPO.events && typeof CPO.events.triggerOnRun === 'function') {
      CPO.events.triggerOnRun();
    }
    return runDefinitionsInternal(src, { check: true });
  }

  window.RUN_CODE = CPO.RUN_CODE = async function(src) {
    return doEditorRun(src, true);
  };
  window.RUN_INTERACTION = CPO.RUN_INTERACTION = async function(src) {
    return runInteractionInternal(src);
  };

  function finishBoot() {
    if (window.$) {
      const $ = window.$;
      $('#select-run').on('click', function() {
        if (runButton) runButton.text('Run');
        doEditorRun(CPO.editor.cm.getValue(), false);
        $('#runDropdown').attr('aria-expanded', 'false');
        $('#run-dropdown-content').attr('aria-hidden', 'true').hide();
      });
      $('#select-tc-run').on('click', function() {
        if (runButton) runButton.text('Type-check and Run');
        doEditorRun(CPO.editor.cm.getValue(), false);
        $('#runDropdown').attr('aria-expanded', 'false');
        $('#run-dropdown-content').attr('aria-hidden', 'true').hide();
      });
      if (runButton) {
        runButton.on('click', function() {
          doEditorRun(CPO.editor.cm.getValue(), false);
        });
        runButton.attr('disabled', false);
      }
      if (runDropdown) runDropdown.attr('disabled', false);
      const loader = $('#loader');
      if (loader.length) {
        clearInterval(loader.data('intervalID'));
        loader.hide();
      }
    }

    if (CPO.events && typeof CPO.events.triggerOnLoad === 'function') {
      CPO.events.triggerOnLoad();
    }
    if (typeof CPO.say === 'function') {
      CPO.say('Static Pyret loaded and ready.');
    }
  }

  initBundledLeanWasm().then(finishBoot, (err) => {
    console.error('Failed to initialize bundled Lean WASM checker:', err);
    finishBoot();
  });
}

if (typeof module !== 'undefined' && module.exports) {
  module.exports = { bootStaticPyretCPO };
}
