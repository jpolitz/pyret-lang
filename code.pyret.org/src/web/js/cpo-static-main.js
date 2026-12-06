'use strict';

const HTTP_RE = new RegExp('^https?://', 'i');
const REPL_SENTINEL = '__PYRET_STATIC_REPL_START__';
const TABLE_PAGE_SIZE = 10;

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
  let activeEditorMarks = [];
  let activeFailedLines = [];

  function appendOutputChild(node) {
    if (outputEl && node) {
      outputEl.appendChild(node);
      if (replContainerEl) replContainerEl.scrollTop = replContainerEl.scrollHeight;
      outputEl.scrollTop = outputEl.scrollHeight;
    }
  }

  function escapePyretString(s) {
    let out = '';
    for (let i = 0; i < s.length; i++) {
      const ch = s.charCodeAt(i);
      if (ch === 34) out += '\\"';
      else if (ch === 92) out += '\\\\';
      else if (ch === 10) out += '\\n';
      else if (ch === 13) out += '\\r';
      else if (ch === 9) out += '\\t';
      else out += s[i];
    }
    return out;
  }

  function findCycleHit(active, ns, id) {
    for (let i = 0; i < active.length; i++) {
      if (active[i].ns === ns && active[i].id === id) {
        return active[i];
      }
    }
    return null;
  }

  function copyTextToClipboard(text) {
    if (navigator.clipboard && typeof navigator.clipboard.writeText === 'function') {
      return navigator.clipboard.writeText(text).catch(() => fallbackCopyText(text));
    }
    return Promise.resolve(fallbackCopyText(text));
  }

  function fallbackCopyText(text) {
    const ta = document.createElement('textarea');
    ta.value = text;
    ta.style.position = 'fixed';
    ta.style.left = '-9999px';
    document.body.appendChild(ta);
    ta.select();
    try { document.execCommand('copy'); } catch (_e) {}
    document.body.removeChild(ta);
  }

  function renderRationalToggleDOM(val) {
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
    outSpan.title = 'Click to toggle between decimal and fraction';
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

  async function buildPaginatedTableDOM(rt, colHeaders, rowItems, renderCellSpanFn, toTsvCellFn, isTruncated) {
    const wrap = document.createElement('span');
    wrap.className = 'pyret-table-wrapper';
    wrap.style.position = 'relative';
    wrap.style.display = 'inline-block';

    const tbl = document.createElement('table');
    tbl.className = 'pyret-table';
    tbl.setAttribute(
      'aria-label',
      'Table with ' + colHeaders.length + ' column' + (colHeaders.length === 1 ? '' : 's') +
      ' and ' + rowItems.length + ' row' + (rowItems.length === 1 ? '' : 's')
    );
    tbl.style.borderCollapse = 'collapse';
    tbl.style.margin = '4px 0';

    const thead = document.createElement('thead');
    const hr = document.createElement('tr');
    for (let c = 0; c < colHeaders.length; c++) {
      const th = document.createElement('th');
      th.textContent = colHeaders[c];
      th.style.border = '1px solid #cbd5e1';
      th.style.padding = '4px 8px';
      th.style.background = '#f1f5f9';
      hr.appendChild(th);
    }
    thead.appendChild(hr);
    tbl.appendChild(thead);

    const tbody = document.createElement('tbody');
    let renderedCount = 0;

    async function appendRowsUpTo(limit) {
      const end = Math.min(limit, rowItems.length);
      for (let r = renderedCount; r < end; r++) {
        const tr = document.createElement('tr');
        const rw = rowItems[r];
        for (let c = 0; c < colHeaders.length; c++) {
          const td = document.createElement('td');
          td.style.border = '1px solid #cbd5e1';
          td.style.padding = '4px 8px';
          const cellSpan = await renderCellSpanFn(rw[c]);
          td.appendChild(cellSpan);
          tr.appendChild(td);
        }
        tbody.appendChild(tr);
      }
      renderedCount = end;
    }

    await appendRowsUpTo(TABLE_PAGE_SIZE);
    tbl.appendChild(tbody);

    if (rowItems.length > renderedCount || isTruncated) {
      const tfoot = document.createElement('tfoot');
      const fr = document.createElement('tr');
      const ftd = document.createElement('td');
      ftd.colSpan = Math.max(1, colHeaders.length);
      ftd.style.border = '1px solid #cbd5e1';
      ftd.style.padding = '4px 8px';
      ftd.style.background = '#f8fafc';
      ftd.style.fontSize = '12px';

      function updateFooter() {
        ftd.innerHTML = '';
        const rem = rowItems.length - renderedCount;
        if (rem > 0) {
          const moreLink = document.createElement('a');
          moreLink.href = '#';
          moreLink.className = 'pyret-table-show-more';
          moreLink.style.color = '#2563eb';
          moreLink.style.textDecoration = 'underline';
          moreLink.textContent =
            'Click to show the remaining ' + rem + ' available row' + (rem === 1 ? '' : 's') + '...';
          moreLink.addEventListener('click', async (ev) => {
            ev.preventDefault();
            ev.stopPropagation();
            await appendRowsUpTo(renderedCount + 50);
            updateFooter();
          });
          ftd.appendChild(moreLink);
        } else if (isTruncated) {
          ftd.textContent = '... (truncated)';
        } else if (tfoot.parentNode) {
          tfoot.parentNode.removeChild(tfoot);
        }
      }

      updateFooter();
      fr.appendChild(ftd);
      tfoot.appendChild(fr);
      tbl.appendChild(tfoot);
    }

    const copyBtn = document.createElement('button');
    copyBtn.type = 'button';
    copyBtn.className = 'copy-table-btn';
    copyBtn.textContent = 'Copy TSV';
    copyBtn.setAttribute('aria-label', 'Copy table as TSV');
    copyBtn.title = 'Copy table as TSV';
    copyBtn.style.fontSize = '11px';
    copyBtn.style.padding = '2px 6px';
    copyBtn.style.marginLeft = '6px';
    copyBtn.style.border = '1px solid #cbd5e1';
    copyBtn.style.borderRadius = '3px';
    copyBtn.style.background = '#ffffff';
    copyBtn.style.cursor = 'pointer';
    copyBtn.style.opacity = '0.75';
    copyBtn.style.verticalAlign = 'top';
    copyBtn.addEventListener('click', (ev) => {
      ev.preventDefault();
      ev.stopPropagation();
      const lines = [colHeaders.join('\t')];
      for (let r = 0; r < rowItems.length; r++) {
        const cells = [];
        for (let c = 0; c < colHeaders.length; c++) {
          cells.push(String(toTsvCellFn(rowItems[r][c])).replace(/[\t\r\n]+/g, ' '));
        }
        lines.push(cells.join('\t'));
      }
      copyTextToClipboard(lines.join('\n')).then(() => {
        copyBtn.textContent = 'Copied!';
        setTimeout(() => { copyBtn.textContent = 'Copy TSV'; }, 1200);
      });
    });

    wrap.appendChild(tbl);
    if (colHeaders.length > 0) {
      wrap.appendChild(copyBtn);
    }
    return wrap;
  }

  async function buildRowDOM(colHeaders, cellItems, renderCellSpanFn) {
    const tbl = document.createElement('table');
    tbl.className = 'pyret-row';
    tbl.setAttribute(
      'aria-label',
      'Row with ' + colHeaders.length + ' column' + (colHeaders.length === 1 ? '' : 's')
    );
    tbl.style.borderCollapse = 'collapse';
    tbl.style.margin = '4px 0';
    const thead = document.createElement('thead');
    const hr = document.createElement('tr');
    for (let c = 0; c < colHeaders.length; c++) {
      const th = document.createElement('th');
      th.textContent = colHeaders[c];
      th.style.border = '1px solid #94a3b8';
      th.style.padding = '3px 7px';
      th.style.background = '#e2e8f0';
      hr.appendChild(th);
    }
    thead.appendChild(hr);
    tbl.appendChild(thead);

    const tbody = document.createElement('tbody');
    const tr = document.createElement('tr');
    for (let c = 0; c < colHeaders.length; c++) {
      const td = document.createElement('td');
      td.style.border = '1px solid #cbd5e1';
      td.style.padding = '3px 7px';
      td.appendChild(await renderCellSpanFn(cellItems[c]));
      tr.appendChild(td);
    }
    tbody.appendChild(tr);
    tbl.appendChild(tbody);
    return tbl;
  }

  async function renderSkeletonDOM(rt, skel, isRepr, active, cycleState) {
    if (!skel || !rt.isAdtVal || !rt.isAdtVal(skel)) {
      return await renderValueInnerNode(rt, skel, isRepr, active, cycleState);
    }
    const vName = skel.$name;
    if (vName === 'vs-str') {
      return document.createTextNode(String(skel.fields[0]));
    }
    if (vName === 'vs-value') {
      return await renderValueInnerNode(rt, skel.fields[0], isRepr, active, cycleState);
    }
    if (vName === 'vs-collection') {
      const nm = String(skel.fields[0]);
      const items = rt.unrollSeqItems ? rt.unrollSeqItems(skel.fields[1]) : [];
      const box = document.createElement('span');
      box.className = 'pyret-collection';
      box.appendChild(document.createTextNode('[' + nm + ': '));
      for (let i = 0; i < items.length; i++) {
        if (i > 0) box.appendChild(document.createTextNode(', '));
        box.appendChild(await renderSkeletonDOM(rt, items[i], true, active, cycleState));
      }
      box.appendChild(document.createTextNode(']'));
      return box;
    }
    if (vName === 'vs-constr') {
      const nm = String(skel.fields[0]);
      const args = rt.unrollSeqItems ? rt.unrollSeqItems(skel.fields[1]) : [];
      const box = document.createElement('span');
      box.className = 'pyret-constr';
      box.appendChild(document.createTextNode(nm + '('));
      for (let i = 0; i < args.length; i++) {
        if (i > 0) box.appendChild(document.createTextNode(', '));
        box.appendChild(await renderSkeletonDOM(rt, args[i], true, active, cycleState));
      }
      box.appendChild(document.createTextNode(')'));
      return box;
    }
    if (vName === 'vs-seq') {
      const items = rt.unrollSeqItems ? rt.unrollSeqItems(skel.fields[0]) : [];
      const box = document.createElement('span');
      for (let i = 0; i < items.length; i++) {
        box.appendChild(await renderSkeletonDOM(rt, items[i], isRepr, active, cycleState));
      }
      return box;
    }
    if (vName === 'vs-matrix') {
      const rCnt = jsnums && jsnums.isPyretNumber && jsnums.isPyretNumber(skel.fields[0])
        ? jsnums.toFixnum(skel.fields[0])
        : Number(skel.fields[0]);
      const cCnt = jsnums && jsnums.isPyretNumber && jsnums.isPyretNumber(skel.fields[1])
        ? jsnums.toFixnum(skel.fields[1])
        : Number(skel.fields[1]);
      const items = rt.unrollSeqItems ? rt.unrollSeqItems(skel.fields[2]) : [];
      const tbl = document.createElement('table');
      tbl.className = 'pyret-table pyret-matrix';
      tbl.setAttribute('aria-label', rCnt + ' by ' + cCnt + ' matrix');
      tbl.style.borderCollapse = 'collapse';
      tbl.style.margin = '4px 0';
      tbl.style.borderLeft = '2px solid #334155';
      tbl.style.borderRight = '2px solid #334155';
      const tbody = document.createElement('tbody');
      let idx = 0;
      for (let r = 0; r < rCnt; r++) {
        const tr = document.createElement('tr');
        for (let c = 0; c < cCnt; c++) {
          const td = document.createElement('td');
          td.style.padding = '3px 8px';
          td.style.textAlign = 'right';
          const sp = document.createElement('span');
          sp.className = 'replOutput';
          if (idx < items.length) {
            sp.appendChild(await renderSkeletonDOM(rt, items[idx++], true, active, cycleState));
          }
          td.appendChild(sp);
          tr.appendChild(td);
        }
        tbody.appendChild(tr);
      }
      tbl.appendChild(tbody);
      return tbl;
    }
    if (vName === 'vs-row') {
      const hdrSkels = rt.unrollSeqItems ? rt.unrollSeqItems(skel.fields[0]) : [];
      const valSkels = rt.unrollSeqItems ? rt.unrollSeqItems(skel.fields[1]) : [];
      const hdrs = hdrSkels.map((h) =>
        (h && rt.isAdtVal && rt.isAdtVal(h) && h.$name === 'vs-str') ? String(h.fields[0]) : String(h)
      );
      return await buildRowDOM(hdrs, valSkels, async (cellSkel) => {
        const sp = document.createElement('span');
        sp.className = 'replOutput';
        sp.appendChild(await renderSkeletonDOM(rt, cellSkel, true, active, cycleState));
        return sp;
      });
    }
    if (vName === 'vs-table' || vName === 'vs-table-truncated') {
      const hdrSkels = rt.unrollSeqItems ? rt.unrollSeqItems(skel.fields[0]) : [];
      const rowSeq = rt.unrollSeqItems ? rt.unrollSeqItems(skel.fields[1]) : [];
      const hdrs = hdrSkels.map((h) =>
        (h && rt.isAdtVal && rt.isAdtVal(h) && h.$name === 'vs-str') ? String(h.fields[0]) : String(h)
      );
      const rows = rowSeq.map((rw) => (rt.unrollSeqItems ? rt.unrollSeqItems(rw) : []));
      return await buildPaginatedTableDOM(
        rt,
        hdrs,
        rows,
        async (cellSkel) => {
          const sp = document.createElement('span');
          sp.className = 'replOutput';
          sp.appendChild(await renderSkeletonDOM(rt, cellSkel, true, active, cycleState));
          return sp;
        },
        (cellSkel) => {
          if (cellSkel && rt.isAdtVal && rt.isAdtVal(cellSkel) && (cellSkel.$name === 'vs-str' || cellSkel.$name === 'vs-value')) {
            return rt.toStringVal ? rt.toStringVal(cellSkel.fields[0]) : String(cellSkel.fields[0]);
          }
          return rt.toStringVal ? rt.toStringVal(cellSkel) : String(cellSkel);
        },
        vName === 'vs-table-truncated'
      );
    }
    const fallback = rt.formatReprAsync ? await rt.formatReprAsync(skel) : String(skel);
    return document.createTextNode(String(fallback));
  }

  async function renderValueInnerNode(rt, val, isRepr = true, active = [], cycleState = { next: 1 }) {
    if (rt.isImageVal && rt.isImageVal(val)) {
      const canvas = document.createElement('canvas');
      canvas.className = 'pyret-image-canvas';
      rt.renderImageOnCanvas(val, canvas);
      return canvas;
    }
    if (typeof val === 'string') {
      return document.createTextNode(isRepr ? ('"' + escapePyretString(val) + '"') : val);
    }
    if (typeof val === 'boolean') {
      return document.createTextNode(val ? 'true' : 'false');
    }
    if (val === rt.NOTHING || val === undefined || val === null) {
      return document.createTextNode('nothing');
    }
    if (typeof val === 'function') {
      return document.createTextNode(val.$name ? ('<function:' + val.$name + '>') : '<function>');
    }
    if (rt.isMethVal && rt.isMethVal(val)) {
      return document.createTextNode('<method>');
    }
    if (jsnums && jsnums.isPyretNumber && jsnums.isPyretNumber(val)) {
      if (jsnums.isRoughnum && jsnums.isRoughnum(val)) {
        const sp = document.createElement('span');
        sp.className = 'roughnum';
        sp.title = 'Roughnum (inexact number)';
        sp.textContent = String(val);
        return sp;
      }
      if (jsnums.isRational && jsnums.isRational(val) && !jsnums.isInteger(val)) {
        return renderRationalToggleDOM(val);
      }
      return document.createTextNode(String(val));
    }
    if ((rt.isTableVal && rt.isTableVal(val)) || (rt.prims && rt.prims['is-table'] && rt.prims['is-table'](val))) {
      return await buildPaginatedTableDOM(
        rt,
        val.cols,
        val.rows,
        (cellVal) => renderValueOutputSpan(rt, cellVal, active, cycleState),
        (cellVal) => (rt.toStringVal ? rt.toStringVal(cellVal) : String(cellVal)),
        false
      );
    }
    if ((rt.isRowVal && rt.isRowVal(val)) || (rt.prims && rt.prims['is-row'] && rt.prims['is-row'](val))) {
      return await buildRowDOM(
        val.cols,
        val.vals,
        (cellVal) => renderValueOutputSpan(rt, cellVal, active, cycleState)
      );
    }
    if (rt.hasOutputHook && rt.hasOutputHook(val)) {
      const isSing = Boolean(val.$singleton);
      const ns = isSing ? 'sing' : 'heap';
      const cid = isSing ? (String(val.$adt) + ':' + String(val.$var)) : val.$id;
      const hit = findCycleHit(active, ns, cid);
      if (hit !== null) {
        if (hit.assigned === 0) hit.assigned = cycleState.next++;
        return document.createTextNode('<cyclic-object-' + String(hit.assigned) + '>');
      }
      const entry = { ns, id: cid, assigned: 0 };
      const nextActive = [entry].concat(active);
      const skel = await rt.evalOutputSkeletonAsync(val);
      if (skel !== undefined) {
        return await renderSkeletonDOM(rt, skel, isRepr, nextActive, cycleState);
      }
    }
    if (rt.isRefVal && rt.isRefVal(val)) {
      const hit = findCycleHit(active, 'store', val.$id);
      if (hit !== null) {
        if (hit.assigned === 0) hit.assigned = cycleState.next++;
        return document.createTextNode('<cyclic-ref-' + String(hit.assigned) + '>');
      }
      if (!val.hasVal) {
        return document.createTextNode('<uninitialized-ref>');
      }
      const entry = { ns: 'store', id: val.$id, assigned: 0 };
      const nextActive = [entry].concat(active);
      const box = document.createElement('span');
      box.appendChild(document.createTextNode('ref('));
      box.appendChild(await renderValueInnerNode(rt, val.val, true, nextActive, cycleState));
      box.appendChild(document.createTextNode(')'));
      return box;
    }
    if (rt.isRawArrayVal && rt.isRawArrayVal(val)) {
      const hit = findCycleHit(active, 'store', val.$id);
      if (hit !== null) {
        if (hit.assigned === 0) hit.assigned = cycleState.next++;
        return document.createTextNode('<cyclic-array-' + String(hit.assigned) + '>');
      }
      const entry = { ns: 'store', id: val.$id, assigned: 0 };
      const nextActive = [entry].concat(active);
      const box = document.createElement('span');
      box.appendChild(document.createTextNode('[raw-array: '));
      for (let i = 0; i < val.arr.length; i++) {
        if (i > 0) box.appendChild(document.createTextNode(', '));
        box.appendChild(await renderValueInnerNode(rt, val.arr[i], true, nextActive, cycleState));
      }
      box.appendChild(document.createTextNode(']'));
      return box;
    }
    if (rt.isTupleVal && rt.isTupleVal(val)) {
      const box = document.createElement('span');
      box.appendChild(document.createTextNode('{ '));
      for (let i = 0; i < val.elems.length; i++) {
        if (i > 0) box.appendChild(document.createTextNode('; '));
        box.appendChild(await renderValueInnerNode(rt, val.elems[i], true, active, cycleState));
      }
      box.appendChild(document.createTextNode(' }'));
      return box;
    }
    if (rt.isRecordVal && rt.isRecordVal(val)) {
      const hit = findCycleHit(active, 'heap', val.$id);
      if (hit !== null) {
        if (hit.assigned === 0) hit.assigned = cycleState.next++;
        return document.createTextNode('<cyclic-object-' + String(hit.assigned) + '>');
      }
      const entry = { ns: 'heap', id: val.$id, assigned: 0 };
      const nextActive = [entry].concat(active);
      const box = document.createElement('span');
      box.appendChild(document.createTextNode('{'));
      for (let i = 0; i < val.keys.length; i++) {
        if (i > 0) box.appendChild(document.createTextNode(', '));
        const k = val.keys[i];
        box.appendChild(document.createTextNode(k + ': '));
        box.appendChild(await renderValueInnerNode(rt, val.dict[k], true, nextActive, cycleState));
      }
      box.appendChild(document.createTextNode('}'));
      return box;
    }
    if (rt.isAdtVal && rt.isAdtVal(val)) {
      if (val.$singleton) {
        return document.createTextNode(val.$name);
      }
      const hit = findCycleHit(active, 'heap', val.$id);
      if (hit !== null) {
        if (hit.assigned === 0) hit.assigned = cycleState.next++;
        return document.createTextNode('<cyclic-data-' + String(hit.assigned) + '>');
      }
      const entry = { ns: 'heap', id: val.$id, assigned: 0 };
      const nextActive = [entry].concat(active);
      const box = document.createElement('span');
      box.appendChild(document.createTextNode(val.$name + '('));
      for (let i = 0; i < val.fields.length; i++) {
        if (i > 0) box.appendChild(document.createTextNode(', '));
        box.appendChild(await renderValueInnerNode(rt, val.fields[i], true, nextActive, cycleState));
      }
      box.appendChild(document.createTextNode(')'));
      return box;
    }
    const reprStr = rt.formatReprAsync
      ? await rt.formatReprAsync(val)
      : await rt.runAsync(() => rt.toReprVal(val), { gasPerSlice: 200 });
    return document.createTextNode(String(reprStr));
  }

  async function renderValueOutputSpan(rt, val, active = [], cycleState = { next: 1 }) {
    const inner = await renderValueInnerNode(rt, val, true, active, cycleState);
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

  function getStaticUrlRewriteFn() {
    if (typeof window.STATIC_URL_REWRITE === 'function') {
      return window.STATIC_URL_REWRITE;
    }
    try {
      if (window.parent && window.parent !== window && typeof window.parent.STATIC_URL_REWRITE === 'function') {
        return window.parent.STATIC_URL_REWRITE;
      }
    } catch (_e) {}
    try {
      if (window.top && window.top !== window && typeof window.top.STATIC_URL_REWRITE === 'function') {
        return window.top.STATIC_URL_REWRITE;
      }
    } catch (_e) {}
    return null;
  }

  function rewriteStaticFetchUrl(urlStr) {
    const fn = getStaticUrlRewriteFn();
    return fn ? fn(urlStr) : urlStr;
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

  function getDefinitionsCM() {
    if (window.CPO && window.CPO.editor && window.CPO.editor.cm) {
      return window.CPO.editor.cm;
    }
    const el = document.querySelector('#main .CodeMirror, .CodeMirror');
    return el && el.CodeMirror ? el.CodeMirror : null;
  }

  function parsePyretLoc(raw) {
    if (!raw || typeof raw !== 'string') return null;
    let m = /^(.*?):(\d+):(\d+)-(\d+):(\d+)\s*$/.exec(raw.trim());
    if (m) {
      return {
        source: m[1].trim(),
        startLine: parseInt(m[2], 10),
        startCol: parseInt(m[3], 10),
        endLine: parseInt(m[4], 10),
        endCol: parseInt(m[5], 10),
      };
    }
    m = /(?:at\s+)?([^\s:,]+(?:\.arr)?),\s*(\d+):(\d+)-(\d+):(\d+)/.exec(raw);
    if (m) {
      return {
        source: m[1].trim(),
        startLine: parseInt(m[2], 10),
        startCol: parseInt(m[3], 10),
        endLine: parseInt(m[4], 10),
        endCol: parseInt(m[5], 10),
      };
    }
    m = /(?:at\s+)?([^\s:]+):(\d+):(\d+)-(\d+):(\d+)/.exec(raw);
    if (m) {
      return {
        source: m[1].trim(),
        startLine: parseInt(m[2], 10),
        startCol: parseInt(m[3], 10),
        endLine: parseInt(m[4], 10),
        endCol: parseInt(m[5], 10),
      };
    }
    m = /^(.*?):(\d+):(\d+)\s*$/.exec(raw.trim());
    if (m) {
      const ln = parseInt(m[2], 10);
      const cl = parseInt(m[3], 10);
      return {
        source: m[1].trim(),
        startLine: ln,
        startCol: cl,
        endLine: ln,
        endCol: cl + 1,
      };
    }
    return null;
  }

  function isDefinitionsSource(srcName) {
    if (!srcName) return false;
    if (srcName === 'definitions') return true;
    if (lastAcceptedShareUrl && srcName === lastAcceptedShareUrl) return true;
    const curShare = detectCurrentShareUrl();
    if (curShare && srcName === curShare) return true;
    return false;
  }

  function clearActiveHighlightMarks() {
    for (let i = 0; i < activeEditorMarks.length; i++) {
      try { activeEditorMarks[i].clear(); } catch (_e) {}
    }
    activeEditorMarks = [];
  }

  function clearPreviousRunHighlights() {
    clearActiveHighlightMarks();
    const cm = getDefinitionsCM();
    if (cm) {
      if (typeof cm.getAllMarks === 'function') {
        const marks = cm.getAllMarks();
        for (let i = 0; i < marks.length; i++) {
          if (marks[i] && (marks[i].className === 'previous-run-highlight' || marks[i].className === 'bg-highlighted')) {
            marks[i].clear();
          }
        }
      }
      for (let i = 0; i < activeFailedLines.length; i++) {
        const ln = activeFailedLines[i];
        try {
          cm.removeLineClass(ln, 'wrap', 'failed-test-marker');
          cm.removeLineClass(ln, 'background', 'failed-test-marker');
          const gutters = typeof cm.getOption === 'function' ? cm.getOption('gutters') : null;
          const gId = Array.isArray(gutters) && gutters.length > 0 ? gutters[0] : 'CodeMirror-linenumbers';
          cm.setGutterMarker(ln, gId, null);
        } catch (_e) {}
      }
    }
    activeFailedLines = [];
  }

  function highlightLocInEditor(locInfo) {
    if (!locInfo || !isDefinitionsSource(locInfo.source)) return false;
    const cm = getDefinitionsCM();
    if (!cm || typeof cm.markText !== 'function') return false;
    clearActiveHighlightMarks();
    const fromLine = Math.max(0, locInfo.startLine - 1);
    const toLine = Math.max(fromLine, locInfo.endLine - 1);
    const fromCh = Math.max(0, locInfo.startCol);
    const toCh = toLine === fromLine ? Math.max(fromCh + 1, locInfo.endCol) : Math.max(0, locInfo.endCol);
    const from = { line: fromLine, ch: fromCh };
    const to = { line: toLine, ch: toCh };
    const mk = cm.markText(from, to, {
      className: 'bg-highlighted',
      css: 'background-color: #fde68a; border-bottom: 2px solid #d97706;',
    });
    activeEditorMarks.push(mk);
    if (typeof cm.scrollIntoView === 'function') {
      try { cm.scrollIntoView({ from, to }, 80); } catch (_e) {}
    }
    return true;
  }

  function addFailedTestMarker(locInfo) {
    if (!locInfo || !isDefinitionsSource(locInfo.source)) return;
    const cm = getDefinitionsCM();
    if (!cm || typeof cm.addLineClass !== 'function') return;
    const ln = Math.max(0, locInfo.startLine - 1);
    try {
      cm.addLineClass(ln, 'wrap', 'failed-test-marker');
      cm.addLineClass(ln, 'background', 'failed-test-marker');
      const gutters = typeof cm.getOption === 'function' ? cm.getOption('gutters') : null;
      const gId = Array.isArray(gutters) && gutters.length > 0 ? gutters[0] : 'CodeMirror-linenumbers';
      if (typeof cm.setGutterMarker === 'function') {
        const dot = document.createElement('span');
        dot.className = 'failed-test-marker';
        dot.style.color = '#dc2626';
        dot.style.fontWeight = '700';
        dot.textContent = '●';
        cm.setGutterMarker(ln, gId, dot);
      }
      activeFailedLines.push(ln);
    } catch (_e) {}
  }

  function formatLocDisplay(locInfo) {
    const baseName = locInfo.source.includes('/')
      ? locInfo.source.slice(locInfo.source.lastIndexOf('/') + 1)
      : locInfo.source;
    return baseName + ':' + locInfo.startLine + ':' + locInfo.startCol + '-' + locInfo.endLine + ':' + locInfo.endCol;
  }

  function extractSourceSnippetLine(locInfo, defsSrc, extraSources) {
    if (!locInfo) return null;
    let srcText = null;
    if (isDefinitionsSource(locInfo.source)) {
      srcText = defsSrc;
    } else if (extraSources && typeof extraSources[locInfo.source] === 'string') {
      srcText = extraSources[locInfo.source];
    }
    if (!srcText) return null;
    const lines = srcText.split(/\r?\n/);
    if (locInfo.startLine < 1 || locInfo.startLine > lines.length) return null;
    return {
      lineNo: locInfo.startLine,
      text: lines[locInfo.startLine - 1],
    };
  }

  async function renderCheckSummaryDOM(rt, summary) {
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
      bDiv.className = 'check-block ' + (hasFail ? 'check-block-failed expanded' : 'check-block-success');

      const hdr = document.createElement('div');
      hdr.className = 'check-block-header';
      hdr.style.cursor = 'pointer';
      hdr.style.fontWeight = '600';
      hdr.title = 'Click to toggle test results';
      hdr.textContent = blk.name + ': ' + blk.passed + '/' + blk.tests.length + ' passed';
      bDiv.appendChild(hdr);

      const body = document.createElement('div');
      body.className = 'check-block-tests';
      body.style.display = hasFail ? 'block' : 'none';

      hdr.addEventListener('click', (ev) => {
        if (!ev.isTrusted && window.PA) {
          bDiv.classList.add('expanded');
          body.style.display = 'block';
          return;
        }
        const nowExpanded = !bDiv.classList.contains('expanded');
        if (nowExpanded) {
          bDiv.classList.add('expanded');
          body.style.display = 'block';
        } else {
          bDiv.classList.remove('expanded');
          body.style.display = 'none';
        }
      });

      for (let idx = 0; idx < blk.tests.length; idx++) {
        const t = blk.tests[idx];
        const testNum = idx + 1;
        const locInfo = parsePyretLoc(t.loc);
        const tDiv = document.createElement('div');
        tDiv.className = 'check-block-test ' + (t.passed ? 'passing-test' : 'failing-test');

        const link = document.createElement('a');
        link.href = '#';
        link.className = 'hinted-highlight';
        link.textContent = 'Test ' + testNum;
        if (t.loc) link.title = t.loc;
        link.style.fontWeight = '600';
        link.style.textDecoration = 'underline';
        link.addEventListener('click', (ev) => {
          ev.preventDefault();
          ev.stopPropagation();
          highlightLocInEditor(locInfo);
        });

        if (t.passed) {
          tDiv.appendChild(link);
          tDiv.appendChild(document.createTextNode(': Passed'));
        } else {
          addFailedTestMarker(locInfo);
          if (rt && t.opTag && t.opTag.startsWith('bin:') && t.leftVal !== undefined && t.rightVal !== undefined) {
            const opDisp = t.opTag.slice(4);
            const hdrRow = document.createElement('div');
            hdrRow.appendChild(link);
            hdrRow.appendChild(document.createTextNode(' failed — The test operator ' + opDisp + ' failed:'));
            tDiv.appendChild(hdrRow);

            const diffBox = document.createElement('div');
            diffBox.className = 'check-diff';
            diffBox.style.marginTop = '4px';
            diffBox.style.paddingLeft = '8px';

            const leftRow = document.createElement('div');
            leftRow.className = 'check-diff-left';
            leftRow.style.margin = '2px 0';
            const leftLbl = document.createElement('strong');
            leftLbl.textContent = 'Left side: ';
            leftRow.appendChild(leftLbl);
            leftRow.appendChild(await renderValueOutputSpan(rt, t.leftVal));
            diffBox.appendChild(leftRow);

            const rightRow = document.createElement('div');
            rightRow.className = 'check-diff-right';
            rightRow.style.margin = '2px 0';
            const rightLbl = document.createElement('strong');
            rightLbl.textContent = 'Right side: ';
            rightRow.appendChild(rightLbl);
            rightRow.appendChild(await renderValueOutputSpan(rt, t.rightVal));
            diffBox.appendChild(rightRow);

            tDiv.appendChild(diffBox);
          } else {
            tDiv.appendChild(link);
            tDiv.appendChild(document.createTextNode(' failed (' + (t.loc || '') + '): ' + t.message));
          }
        }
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

  function renderErrorsDOM(errors, rawErr, defsSrc, extraSources) {
    const errDiv = document.createElement('div');
    errDiv.className = 'compile-error';
    errDiv.style.color = '#b91c1c';
    errDiv.style.whiteSpace = 'pre-wrap';
    errDiv.style.padding = '8px 10px';
    errDiv.style.borderLeft = '3px solid #dc2626';
    errDiv.style.background = '#fef2f2';
    errDiv.style.margin = '4px 0';

    const mainText = errors.join('\n');
    const msgSpan = document.createElement('div');
    msgSpan.textContent = mainText;
    errDiv.appendChild(msgSpan);

    let locInfo = null;
    if (rawErr && rawErr.loc) {
      if (typeof rawErr.loc === 'string') {
        locInfo = parsePyretLoc(rawErr.loc);
      } else if (typeof rawErr.loc.format === 'function') {
        locInfo = parsePyretLoc(rawErr.loc.format(true));
      } else if (typeof rawErr.loc.startLine === 'number') {
        locInfo = {
          source: rawErr.loc.source || 'definitions',
          startLine: rawErr.loc.startLine,
          startCol: rawErr.loc.startColumn || 0,
          endLine: rawErr.loc.endLine || rawErr.loc.startLine,
          endCol: rawErr.loc.endColumn || ((rawErr.loc.startColumn || 0) + 1),
        };
      }
    }
    if (!locInfo) {
      locInfo = parsePyretLoc(mainText);
    }

    if (locInfo) {
      highlightLocInEditor(locInfo);
      const locRow = document.createElement('div');
      locRow.style.marginTop = '4px';
      const locLink = document.createElement('a');
      locLink.href = '#';
      locLink.className = 'hinted-highlight error-loc-link';
      locLink.style.color = '#991b1b';
      locLink.style.textDecoration = 'underline';
      locLink.style.fontWeight = '600';
      locLink.textContent = 'at ' + formatLocDisplay(locInfo);
      locLink.addEventListener('click', (ev) => {
        ev.preventDefault();
        ev.stopPropagation();
        highlightLocInEditor(locInfo);
      });
      locRow.appendChild(locLink);
      errDiv.appendChild(locRow);

      const snippet = extractSourceSnippetLine(locInfo, defsSrc, extraSources);
      if (snippet && snippet.text.trim() !== '') {
        const pre = document.createElement('div');
        pre.className = 'error-code-preview';
        pre.style.fontFamily = 'monospace';
        pre.style.fontSize = '12px';
        pre.style.background = '#fee2e2';
        pre.style.color = '#7f1d1d';
        pre.style.padding = '3px 6px';
        pre.style.marginTop = '4px';
        pre.style.borderRadius = '3px';
        pre.textContent = String(snippet.lineNo) + ' | ' + snippet.text;
        errDiv.appendChild(pre);
      }
    }

    const stackList = rawErr && Array.isArray(rawErr.pyretStack) ? rawErr.pyretStack : [];
    if (stackList.length > 0) {
      const traceWrap = document.createElement('div');
      traceWrap.style.marginTop = '6px';
      const toggleLink = document.createElement('a');
      toggleLink.href = '#';
      toggleLink.className = 'stack-trace-toggle';
      toggleLink.style.color = '#7f1d1d';
      toggleLink.style.fontSize = '12px';
      toggleLink.style.textDecoration = 'underline';
      toggleLink.textContent = '(Show program evaluation trace...)';

      const traceList = document.createElement('div');
      traceList.className = 'pyret-stack-trace';
      traceList.style.display = 'none';
      traceList.style.marginTop = '4px';
      traceList.style.paddingLeft = '10px';
      traceList.style.fontSize = '12px';

      for (let i = 0; i < stackList.length; i++) {
        const fInfo = parsePyretLoc(stackList[i]);
        const fRow = document.createElement('div');
        if (fInfo) {
          const fLink = document.createElement('a');
          fLink.href = '#';
          fLink.className = 'hinted-highlight';
          fLink.style.color = '#991b1b';
          fLink.style.textDecoration = 'underline';
          fLink.textContent = formatLocDisplay(fInfo);
          fLink.addEventListener('click', (ev) => {
            ev.preventDefault();
            ev.stopPropagation();
            highlightLocInEditor(fInfo);
          });
          fRow.appendChild(document.createTextNode('from '));
          fRow.appendChild(fLink);
        } else {
          fRow.textContent = 'from ' + String(stackList[i]);
        }
        traceList.appendChild(fRow);
      }

      toggleLink.addEventListener('click', (ev) => {
        ev.preventDefault();
        ev.stopPropagation();
        const open = traceList.style.display !== 'none';
        traceList.style.display = open ? 'none' : 'block';
        toggleLink.textContent = open
          ? '(Show program evaluation trace...)'
          : '(Hide program evaluation trace)';
      });

      traceWrap.appendChild(toggleLink);
      traceWrap.appendChild(traceList);
      errDiv.appendChild(traceWrap);
    }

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
      emitTopLevelOutputs: Boolean(opts.emitTopLevelOutputs),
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
    const topOutputs = opts.emitTopLevelOutputs && typeof staticPyret.extractTopOutputsFromRuntime === 'function'
      ? staticPyret.extractTopOutputsFromRuntime(rt)
      : (rawValue !== rt.NOTHING ? [rawValue] : []);
    return {
      rawValue,
      topOutputs,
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
        emitTopLevelOutputs: true,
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
      for (let i = 0; i < res.topOutputs.length; i++) {
        const valSpan = await renderValueOutputSpan(res.rt, res.topOutputs[i]);
        if (myRunId !== activeRunId) {
          return { ok: false, errors: ['Program stopped by user'] };
        }
        const wrap = document.createElement('div');
        wrap.className = 'trace';
        wrap.appendChild(valSpan);
        appendOutputChild(wrap);
      }
      if (checkMode && (res.checkSummary || res.hasCheckLog)) {
        const summary = res.checkSummary || { total: 0, passed: 0, failed: 0, blocks: [] };
        const chkDom = await renderCheckSummaryDOM(res.rt, summary);
        if (myRunId !== activeRunId) {
          return { ok: false, errors: ['Program stopped by user'] };
        }
        appendOutputChild(chkDom);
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
      appendOutputChild(renderErrorsDOM([msg], isAbort ? null : err, src, extraSources));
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
        emitTopLevelOutputs: false,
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
        const chkDom = await renderCheckSummaryDOM(res.rt, res.checkSummary);
        if (myRunId !== activeRunId) {
          return { ok: false, errors: ['Program stopped by user'] };
        }
        appendOutputChild(chkDom);
      }
      return { ok: true };
    } catch (err) {
      if (myRunId !== activeRunId) {
        return { ok: false, errors: ['Program stopped by user'] };
      }
      const isAbort = err && (err.name === 'AbortError' || err.isUserBreak === true);
      const msg = isAbort ? 'Program stopped by user' : (err && err.message ? err.message : String(err));
      appendOutputChild(renderErrorsDOM([msg], isAbort ? null : err, lastAcceptedDefsSrc, activeExtraSources));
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
