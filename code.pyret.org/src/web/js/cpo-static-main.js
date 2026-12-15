'use strict';

const HTTP_RE = new RegExp('^https?://', 'i');
const TABLE_PAGE_SIZE = 10;

const REPARTEE_STYLES_CSS = [
  '.repl-echo.rpt-entry, .prompt-container .repl-prompt { display: flex; align-items: flex-start; width: 100%; }',
  '.repl-prompt-sign { flex: 0 0 auto; }',
  '.repl-prompt-sign::before { float: none; padding-right: 0.4em; }',
  '.rpt-echo-cm, .repl-prompt > .CodeMirror { flex: 1 1 auto; min-width: 0; display: block; }',
  '.rpt-echo-cm > .CodeMirror, .repl-prompt > .CodeMirror { height: auto; background: transparent; }',
  '.rpt-echo-cm .CodeMirror-lines, .repl-prompt > .CodeMirror .CodeMirror-lines { padding-bottom: 4px !important; }',
  '.rpt-entry .CodeMirror-cursors, .repl-prompt > .CodeMirror .CodeMirror-cursors { display: block !important; }',
  '.echo-container { padding: 2px 0 6px 14px; position: relative; }',
  '.rpt-entry { border: 1px solid transparent; border-radius: 6px; padding: 1px 2px; }',
  '.rpt-entry.is-running { border-color: #4a90d9; }',
  '.rpt-entry.is-error { border-color: #c0392b; }',
  '.rpt-entry.is-edited { border-color: #d97706; border-style: dashed; }',
  '.rpt-interaction-result { padding-left: 1.7em; }',
  '.rpt-interaction-error { padding-left: 1.7em; }',
  '.rpt-error-slot:empty, .rpt-live-stream:empty { display: none; }',
  '.rpt-defs-output { position: relative; border-bottom: 1px solid var(--default-border, #ddd); padding: 2px 0 6px 14px; margin-bottom: 6px; display: none; }',
  '.rpt-defs-output.has-visible-content { display: block; }',
  '.rpt-defs-output .rpt-interaction-result { padding-left: 0; }',
  '.rpt-output { display: block; padding: 2px 0; }',
  '.rpt-name { color: #4b54c9; font-weight: 600; }',
  '.rpt-eq { color: #888; }',
  '.rpt-value .CodeMirror { display: inline-block; }',
  '.rpt-pending { color: #888; font-style: italic; }',
  '.rpt-notreached { color: #888; font-style: italic; }',
  '.rpt-error { color: #c0392b; }',
  '.rpt-stale { border: 1px dashed #b3b3c6 !important; border-radius: 6px; padding: 4px 6px; margin-top: 2px; background: repeating-linear-gradient(45deg, rgba(0,0,0,0.00), rgba(0,0,0,0.00) 8px, rgba(80,80,120,0.06) 8px, rgba(80,80,120,0.06) 16px); opacity: 0.78; }',
  '.rpt-stale-notice { display: flex; align-items: center; gap: 6px; font-family: system-ui, -apple-system, sans-serif; font-size: 11.5px; line-height: 1.35; color: #64748b; padding: 1px 0 4px 0; font-style: italic; }',
  '.rpt-stale-notice.is-notreached, .rpt-stale-notice.is-failed { color: #64748b; border-bottom: 1px dashed rgba(148,163,184,0.45); margin-bottom: 4px; }',
  '.rpt-stale-notice.is-failed { color: #9a3412; }',
  '.replMain.is-edited { box-shadow: inset 3px 0 0 0 #e0a800; }',
  '.rpt-busy { cursor: progress; }',
  '.rpt-actions { flex: 0 0 auto; display: inline-flex; align-items: center; gap: 2px; margin-left: 6px; opacity: 0.45; transition: opacity 0.12s ease; }',
  '.echo-container:hover .rpt-actions, .echo-container:focus-within .rpt-actions { opacity: 1; }',
  '.rpt-action-btn { border: 1px solid transparent; border-radius: 4px; background: transparent; color: #64748b; cursor: pointer; font-family: system-ui, -apple-system, sans-serif; font-size: 11px; font-weight: 600; line-height: 1; padding: 3px 5px; }',
  '.rpt-action-btn:hover:not(:disabled) { background: #eef2f6; border-color: #cbd5e1; color: #0f172a; }',
  '.rpt-delete.rpt-action-btn { font-size: 13px; padding: 2px 6px; }',
  '.rpt-delete.rpt-action-btn:hover:not(:disabled) { background: #fef2f2; border-color: #fecaca; color: #c0392b; }',
  '.rpt-action-btn:disabled { cursor: not-allowed; opacity: 0.3; }',
  '.rpt-prompt-add-btn { flex: 0 0 auto; margin-left: 6px; border: 1px dashed #cbd5e1; border-radius: 5px; background: #f8fafc; color: #475569; cursor: pointer; font-family: system-ui, -apple-system, sans-serif; font-size: 11px; font-weight: 600; line-height: 1; padding: 4px 8px; transition: background 0.12s ease, color 0.12s ease, border-color 0.12s ease; }',
  '.rpt-prompt-add-btn:hover:not(:disabled) { background: #eff6ff; border-color: #93c5fd; color: #1d4ed8; }',
  '.rpt-prompt-add-btn:disabled { cursor: not-allowed; opacity: 0.4; }',
  '.rpt-deleted-tombstone { display: flex; align-items: center; gap: 8px; margin: 3px 4px 5px 14px; padding: 4px 8px; border: 1px dashed #cbd5e1; border-radius: 6px; background: #f8fafc; color: #64748b; font-size: 12px; }',
  '.rpt-deleted-label { font-weight: 600; color: #64748b; flex: 0 0 auto; }',
  '.rpt-deleted-preview { flex: 1 1 auto; min-width: 0; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; font-family: monospace; font-size: 11.5px; color: #475569; }',
  '.rpt-undo-delete-btn { flex: 0 0 auto; border: 1px solid #93c5fd; border-radius: 4px; background: #eff6ff; color: #1d4ed8; cursor: pointer; font-size: 11.5px; font-weight: 600; line-height: 1; padding: 3px 8px; }',
  '.rpt-undo-delete-btn:hover:not(:disabled) { background: #dbeafe; }',
  '.rpt-undo-delete-btn:disabled { opacity: 0.45; cursor: not-allowed; }',
  '.rpt-dismiss-tombstone-btn { flex: 0 0 auto; border: none; background: transparent; color: #94a3b8; cursor: pointer; font-size: 13px; line-height: 1; padding: 0 4px; }',
  '.rpt-dismiss-tombstone-btn:hover { color: #475569; }',
  '.echo-container::before, .rpt-defs-output::before { content: ""; position: absolute; left: 5px; top: 4px; bottom: 4px; width: 3px; border-radius: 2px; background: #d7d7e0; }',
  '.echo-container[data-rpt-state="clean"]::before, .rpt-defs-output[data-rpt-state="clean"]::before { background: #2e9e4f; }',
  '.echo-container[data-rpt-state="running"]::before, .rpt-defs-output[data-rpt-state="running"]::before { background: #4a90d9; }',
  '.echo-container[data-rpt-state="edited"]::before, .rpt-defs-output[data-rpt-state="edited"]::before { background: repeating-linear-gradient(to bottom, #e0a800 0 4px, transparent 4px 8px); }',
  '.echo-container[data-rpt-state="stale"]::before, .rpt-defs-output[data-rpt-state="stale"]::before { background: repeating-linear-gradient(to bottom, #9a9ab0 0 4px, transparent 4px 8px); }',
  '.echo-container[data-rpt-state="error"]::before, .rpt-defs-output[data-rpt-state="error"]::before { background: repeating-linear-gradient(to bottom, #c0392b 0 4px, transparent 4px 8px); }',
  '.rpt-reactor-card { display: inline-flex; flex-direction: column; border: 1px solid #cbd5e1; border-radius: 8px; background: #f8fafc; margin: 4px 0; min-width: 210px; max-width: 100%; overflow: hidden; box-shadow: 0 1px 3px rgba(15,23,42,0.07); vertical-align: middle; }',
  '.rpt-reactor-header { display: flex; align-items: center; justify-content: space-between; gap: 10px; padding: 6px 10px; background: #eef2f6; border-bottom: 1px solid #dbe2ea; }',
  '.rpt-reactor-title-wrap { display: flex; align-items: center; gap: 6px; min-width: 0; }',
  '.rpt-reactor-badge { font-size: 10px; font-weight: 700; text-transform: uppercase; letter-spacing: 0.04em; background: #dbeafe; color: #1d4ed8; padding: 2px 6px; border-radius: 999px; flex: 0 0 auto; }',
  '.rpt-reactor-title { font-weight: 600; font-size: 12.5px; color: #1e293b; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }',
  '.rpt-reactor-interact-btn { flex: 0 0 auto; border: none; border-radius: 5px; padding: 4px 10px; font-size: 12px; font-weight: 600; background: #0f766e; color: #ffffff; cursor: pointer; transition: background 0.12s ease, opacity 0.12s ease; }',
  '.rpt-reactor-interact-btn:hover:not(:disabled) { background: #115e59; }',
  '.rpt-reactor-interact-btn:disabled { background: #94a3b8; cursor: not-allowed; opacity: 0.65; }',
  '.rpt-reactor-preview { padding: 8px 10px; display: flex; align-items: center; justify-content: center; background: #ffffff; min-height: 38px; }',
  '.rpt-reactor-card[data-quiescent="true"] .rpt-reactor-preview-clickable { cursor: pointer; }',
  '.rpt-reactor-card[data-quiescent="true"] .rpt-reactor-preview-clickable:hover { outline: 2px solid #0f766e; outline-offset: 2px; border-radius: 4px; }',
  '.rpt-reactor-error { padding: 4px 8px; border-top: 1px solid #fecaca; background: #fef2f2; }'
].join('\n');

function bootStaticPyretCPO(deps) {
  const {
    amd,
    staticPyret,
    runtimePkg,
    initBundledLeanWasm,
  } = deps;

  document.documentElement.classList.add('static-mode');
  window.STATIC_PYRET_LOADED = true;
  if (typeof document !== 'undefined' && document.head && !document.getElementById('static-pyret-repartee-css')) {
    const st = document.createElement('style');
    st.id = 'static-pyret-repartee-css';
    st.textContent = REPARTEE_STYLES_CSS;
    document.head.appendChild(st);
  }
  if (typeof window.define === 'undefined') {
    window.define = function() {};
  }
  if (typeof window.requirejs === 'undefined') {
    window.requirejs = function() {};
  }

  const jsnums = amd.amdRequire('pyret-base/js/js-numbers');
  const appBaseUrl = typeof window.APP_BASE_URL === 'string' && window.APP_BASE_URL !== ''
    ? window.APP_BASE_URL.replace(/\/+$/, '')
    : '.';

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
  const stopLi = window.$ ? window.$('#stopli') : null;
  const breakButtonEl = document.getElementById('breakButton');

  const history = [];
  let historyIdx = 0;
  let historyDraft = '';
  let activeEditorMarks = [];
  let activeFailedLines = [];
  const gutterClickHandlers = new Map();
  let gutterListenerInstalled = false;
  const reparteeChunkCMByUri = new Map();
  const quiescenceSubscribers = new Set();

  function notifyQuiescenceSubscribers() {
    for (const fn of Array.from(quiescenceSubscribers)) {
      try {
        const keep = fn();
        if (keep === false) quiescenceSubscribers.delete(fn);
      } catch (_e) {}
    }
  }

  function appendOutputChild(node) {
    if (outputEl && node) {
      outputEl.appendChild(node);
      if (replContainerEl) replContainerEl.scrollTop = replContainerEl.scrollHeight;
      outputEl.scrollTop = outputEl.scrollHeight;
    }
  }

  function collapsedCommaSpan() {
    const sp = document.createElement('span');
    sp.className = 'collapsed';
    sp.style.whiteSpace = 'pre';
    sp.textContent = ', ';
    return sp;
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

  function makeSyntaxHighlightedCMBlock(codeText, startLineNum) {
    const cmDiv = document.createElement('div');
    cmDiv.className = 'CodeMirror cm-s-default';
    const linesWrap = document.createElement('div');
    linesWrap.className = 'CodeMirror-lines';
    linesWrap.style.padding = '4px 0';
    const lines = String(codeText || '').split(/\r?\n/);

    if (window.CodeMirror && typeof window.CodeMirror.runMode === 'function') {
      const outPre = document.createElement('pre');
      outPre.className = 'CodeMirror-line';
      outPre.style.margin = '0';
      outPre.style.padding = '0 4px';
      outPre.style.whiteSpace = 'pre-wrap';
      if (typeof startLineNum === 'number') {
        const lnSpan = document.createElement('span');
        lnSpan.className = 'CodeMirror-linenumber';
        lnSpan.style.display = 'inline-block';
        lnSpan.style.position = 'static';
        lnSpan.style.minWidth = '1.8em';
        lnSpan.style.paddingRight = '0.6em';
        lnSpan.style.userSelect = 'none';
        lnSpan.textContent = String(startLineNum);
        outPre.appendChild(lnSpan);
      }
      window.CodeMirror.runMode(String(codeText || ''), 'pyret', (tokenText, styleName) => {
        if (tokenText === '\n') {
          outPre.appendChild(document.createTextNode('\n'));
          return;
        }
        if (styleName) {
          const sp = document.createElement('span');
          sp.className = styleName.split(/\s+/).map((s) => 'cm-' + s).join(' ');
          sp.textContent = tokenText;
          outPre.appendChild(sp);
        } else {
          outPre.appendChild(document.createTextNode(tokenText));
        }
      });
      linesWrap.appendChild(outPre);
    } else {
      for (let i = 0; i < lines.length; i++) {
        const pre = document.createElement('pre');
        pre.className = 'CodeMirror-line';
        pre.style.margin = '0';
        pre.style.padding = '0 4px';
        pre.textContent = (typeof startLineNum === 'number' ? String(startLineNum + i) + '  ' : '') + lines[i];
        linesWrap.appendChild(pre);
      }
    }
    cmDiv.appendChild(linesWrap);
    return cmDiv;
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

  function renderCollectionToggleDOM(prefixLabel, renderedItems) {
    const container = document.createElement('span');
    container.className = 'replToggle replOutput';
    const openSpan = document.createElement('span');
    openSpan.textContent = '[' + prefixLabel + ': ';
    container.appendChild(openSpan);
    const ul = document.createElement('ul');
    ul.className = 'inlineCollection';
    for (let i = 0; i < renderedItems.length; i++) {
      const li = document.createElement('li');
      li.className = 'expanded';
      const lbl = document.createElement('span');
      lbl.className = 'label';
      lbl.textContent = 'Item ' + String(i);
      const contents = document.createElement('span');
      contents.className = 'contents';
      contents.appendChild(renderedItems[i]);
      if (i + 1 < renderedItems.length) {
        contents.appendChild(collapsedCommaSpan());
      }
      li.appendChild(lbl);
      li.appendChild(contents);
      ul.appendChild(li);
    }
    container.appendChild(ul);
    const closeSpan = document.createElement('span');
    closeSpan.textContent = ']';
    container.appendChild(closeSpan);
    container.addEventListener('click', (e) => {
      ul.classList.toggle('collection');
      ul.classList.toggle('inlineCollection');
      e.stopPropagation();
    });
    return container;
  }

  async function buildPaginatedTableDOM(rt, colHeaders, rowItems, renderCellSpanFn, toTsvCellFn, isTruncated) {
    const wrap = document.createElement('span');
    wrap.className = 'pyret-table-wrapper';
    wrap.style.position = 'relative';
    wrap.style.display = 'inline-block';
    wrap.style.maxWidth = '100%';

    const tbl = document.createElement('table');
    tbl.className = 'pyret-table has-icon';
    tbl.setAttribute(
      'aria-label',
      'Table with ' + colHeaders.length + ' column' + (colHeaders.length === 1 ? '' : 's') +
      ' and ' + rowItems.length + ' row' + (rowItems.length === 1 ? '' : 's')
    );

    const thead = document.createElement('thead');
    const hr = document.createElement('tr');
    for (let c = 0; c < colHeaders.length; c++) {
      const th = document.createElement('th');
      th.textContent = colHeaders[c];
      hr.appendChild(th);
    }
    thead.appendChild(hr);

    if (colHeaders.length > 0) {
      const showText = document.createElement('a');
      showText.className = 'info-icon-top copy-table-btn';
      showText.title = 'Copy or view table data as TSV';
      showText.setAttribute('aria-label', 'Copy table as TSV');
      showText.style.marginTop = '0.3em';
      showText.style.marginRight = '0.3em';
      showText.style.cursor = 'pointer';
      showText.style.display = 'none';
      const iconEl = document.createElement('i');
      iconEl.className = 'fa fa-clipboard';
      iconEl.setAttribute('aria-hidden', 'true');
      showText.appendChild(iconEl);

      tbl.addEventListener('mouseenter', () => { showText.style.display = ''; });
      tbl.addEventListener('mouseleave', () => { showText.style.display = 'none'; });

      showText.addEventListener('click', (ev) => {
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
        const allText = lines.join('\n');
        copyTextToClipboard(allText);
        if (window.$ && window.$.fn && typeof window.$.fn.dialog === 'function') {
          const $ = window.$;
          const textDiv = $('<div>').css({ 'z-index': 15000 });
          const textBox = $('<textarea>').addClass('auto-highlight').attr('readonly', true).val(allText);
          textBox.on('focus mouseup', function() { $(this).select(); });
          textDiv.append(textBox);
          textDiv.dialog({
            title: 'table data',
            modal: true,
            overlay: { opacity: 0.5, background: 'black' },
            width: '70%',
            height: 'auto',
            closeOnEscape: true,
            close: function() {
              textDiv.empty();
              textDiv.dialog('destroy');
              textDiv.remove();
            },
          });
        }
      });
      thead.appendChild(showText);
    }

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

      function updateFooter() {
        ftd.innerHTML = '';
        const rem = rowItems.length - renderedCount;
        if (rem > 0) {
          const moreLink = document.createElement('a');
          moreLink.href = 'javascript:void(0)';
          moreLink.className = 'pyret-table-show-more';
          moreLink.textContent = rem === 1
            ? 'Click to show the remaining row'
            : ('Click to show the remaining ' + rem + ' available rows...');
          moreLink.addEventListener('click', async (ev) => {
            ev.preventDefault();
            ev.stopPropagation();
            await appendRowsUpTo(rowItems.length);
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

    wrap.appendChild(tbl);
    return wrap;
  }

  async function buildRowDOM(colHeaders, cellItems, renderCellSpanFn) {
    const tbl = document.createElement('table');
    tbl.className = 'pyret-row';
    tbl.setAttribute(
      'aria-label',
      'Row with ' + colHeaders.length + ' column' + (colHeaders.length === 1 ? '' : 's')
    );
    const thead = document.createElement('thead');
    const hr = document.createElement('tr');
    for (let c = 0; c < colHeaders.length; c++) {
      const th = document.createElement('th');
      th.textContent = colHeaders[c];
      hr.appendChild(th);
    }
    thead.appendChild(hr);
    tbl.appendChild(thead);

    const tbody = document.createElement('tbody');
    const tr = document.createElement('tr');
    for (let c = 0; c < colHeaders.length; c++) {
      const td = document.createElement('td');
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
      const rendered = [];
      for (let i = 0; i < items.length; i++) {
        rendered.push(await renderSkeletonDOM(rt, items[i], true, active, cycleState));
      }
      return renderCollectionToggleDOM(nm, rendered);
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
      const tbody = document.createElement('tbody');
      let idx = 0;
      for (let r = 0; r < rCnt; r++) {
        const tr = document.createElement('tr');
        for (let c = 0; c < cCnt; c++) {
          const td = document.createElement('td');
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
        const inner = await renderSkeletonDOM(rt, cellSkel, true, active, cycleState);
        if (inner && inner.nodeType === 1 && inner.classList && inner.classList.contains('replOutput')) {
          return inner;
        }
        const sp = document.createElement('span');
        sp.className = 'replOutput';
        sp.appendChild(inner);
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
          const inner = await renderSkeletonDOM(rt, cellSkel, true, active, cycleState);
          if (inner && inner.nodeType === 1 && inner.classList && inner.classList.contains('replOutput')) {
            return inner;
          }
          const sp = document.createElement('span');
          sp.className = 'replOutput';
          sp.appendChild(inner);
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
    if (rt.isReactorVal && rt.isReactorVal(val)) {
      return await renderReactorCardDOM(rt, val, active, cycleState);
    }
    if (
      rt.isAdtVal &&
      rt.isAdtVal(val) &&
      (val.$name === 'chart-window' || val.$name === 'data-series') &&
      typeof rt.evalChartPreviewAsync === 'function'
    ) {
      try {
        const previewImg = await rt.evalChartPreviewAsync(val);
        if (rt.isImageVal && rt.isImageVal(previewImg)) {
          return renderValueInnerNode(rt, previewImg, isRepr, active, cycleState);
        }
      } catch (_e) {}
    }
    if (rt.isImageVal && rt.isImageVal(val)) {
      const dims = rt.getImageDims ? rt.getImageDims(val) : { w: 0, h: 0 };
      const realW = Math.max(1, Math.ceil(dims.w || 1));
      const realH = Math.max(1, Math.ceil(dims.h || 1));
      const hasJqDialog = Boolean(window.$ && window.$.fn && typeof window.$.fn.dialog === 'function');
      if (hasJqDialog && (realW > 960 || realH > 780)) {
        const container = document.createElement('span');
        container.className = 'replOutput replToggle replImageThumbnail has-icon';
        container.title = 'Click to see full image';
        const thumbCanvas = document.createElement('canvas');
        thumbCanvas.className = 'pyret-image-canvas';
        rt.renderImageOnCanvas(val, thumbCanvas);
        const scale = Math.min(480 / realW, 400 / realH, 1);
        thumbCanvas.style.width = Math.max(1, Math.round(realW * scale)) + 'px';
        thumbCanvas.style.height = Math.max(1, Math.round(realH * scale)) + 'px';
        container.appendChild(thumbCanvas);
        const mag = document.createElement('img');
        mag.src = appBaseUrl + '/img/magnifier.gif';
        mag.className = 'info-icon';
        container.appendChild(mag);
        container.addEventListener('click', (e) => {
          e.stopPropagation();
          const $ = window.$;
          const fullCanvas = document.createElement('canvas');
          rt.renderImageOnCanvas(val, fullCanvas);
          const dialog = $('<div>');
          dialog.dialog({
            title: 'Image',
            modal: true,
            height: Math.min($(document).height() * 0.95, realH + 78),
            width: Math.min($(document).width() * 0.95, realW + 36),
            resizable: true,
            closeOnEscape: true,
            close: function() {
              dialog.empty();
              dialog.dialog('destroy');
              dialog.remove();
            },
          });
          dialog.css({ overflow: 'auto' });
          dialog.append(fullCanvas);
        });
        return container;
      }
      const canvas = document.createElement('canvas');
      canvas.className = 'pyret-image-canvas';
      rt.renderImageOnCanvas(val, canvas);
      if (hasJqDialog && (realW >= 400 || realH >= 320)) {
        canvas.style.cursor = 'zoom-in';
        canvas.title = 'Click to view full size';
        canvas.addEventListener('click', (e) => {
          e.stopPropagation();
          const $ = window.$;
          const fullCanvas = document.createElement('canvas');
          rt.renderImageOnCanvas(val, fullCanvas);
          const dialog = $('<div>');
          dialog.dialog({
            title: 'Image',
            modal: true,
            height: Math.min($(document).height() * 0.95, realH + 78),
            width: Math.min($(document).width() * 0.95, realW + 36),
            resizable: true,
            closeOnEscape: true,
            close: function() {
              dialog.empty();
              dialog.dialog('destroy');
              dialog.remove();
            },
          });
          dialog.css({ overflow: 'auto' });
          dialog.append(fullCanvas);
        });
      }
      return canvas;
    }
    if (typeof val === 'string') {
      const outSpan = document.createElement('span');
      outSpan.className = 'replTextOutput escaped';
      outSpan.textContent = isRepr ? ('"' + escapePyretString(val) + '"') : val;
      return outSpan;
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
        const rawStr = String(val);
        const numBody = rawStr.startsWith('~') ? rawStr.slice(1) : rawStr;
        const sp = document.createElement('span');
        sp.className = 'replTextOutput roughNumber';
        sp.title = 'Roughnum (inexact number)';
        const tilde = document.createElement('span');
        tilde.className = 'cm-roughnum-start';
        tilde.textContent = '~';
        const body = document.createElement('span');
        body.className = 'cm-roughnum';
        body.textContent = numBody;
        sp.appendChild(tilde);
        sp.appendChild(body);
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
      const container = document.createElement('span');
      container.className = 'replToggle replOutput has-icon';
      const valBox = document.createElement('span');
      valBox.className = 'replRef';
      valBox.appendChild(await renderValueInnerNode(rt, val.val, true, nextActive, cycleState));
      container.appendChild(valBox);
      const warn = document.createElement('img');
      warn.src = appBaseUrl + '/img/warning.gif';
      warn.title = 'May be stale! Click to refresh';
      warn.className = 'info-icon';
      warn.addEventListener('click', async (e) => {
        e.stopPropagation();
        if (!val.hasVal) return;
        const fresh = await renderValueInnerNode(rt, val.val, true, [{ ns: 'store', id: val.$id, assigned: 0 }], { next: 1 });
        valBox.innerHTML = '';
        valBox.appendChild(fresh);
      });
      container.appendChild(warn);
      return container;
    }
    if (rt.isRawArrayVal && rt.isRawArrayVal(val)) {
      const hit = findCycleHit(active, 'store', val.$id);
      if (hit !== null) {
        if (hit.assigned === 0) hit.assigned = cycleState.next++;
        return document.createTextNode('<cyclic-array-' + String(hit.assigned) + '>');
      }
      const entry = { ns: 'store', id: val.$id, assigned: 0 };
      const nextActive = [entry].concat(active);
      const rendered = [];
      for (let i = 0; i < val.arr.length; i++) {
        rendered.push(await renderValueInnerNode(rt, val.arr[i], true, nextActive, cycleState));
      }
      return renderCollectionToggleDOM('raw-array', rendered);
    }
    if (rt.isTupleVal && rt.isTupleVal(val)) {
      const box = document.createElement('span');
      box.appendChild(document.createTextNode('{'));
      for (let i = 0; i < val.elems.length; i++) {
        if (i > 0) box.appendChild(document.createTextNode('; '));
        box.appendChild(await renderValueInnerNode(rt, val.elems[i], true, active, cycleState));
      }
      box.appendChild(document.createTextNode('}'));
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
      const container = document.createElement('span');
      container.className = 'replToggle replOutput';
      const objLabel = document.createElement('span');
      objLabel.className = 'expanded';
      objLabel.textContent = 'Object';
      const openBrace = document.createElement('span');
      openBrace.className = 'collapsed';
      openBrace.textContent = '{';
      const closeBrace = document.createElement('span');
      closeBrace.className = 'collapsed';
      closeBrace.textContent = '}';
      const dl = document.createElement('dl');
      for (let i = 0; i < val.keys.length; i++) {
        const k = val.keys[i];
        const dt = document.createElement('dt');
        dt.textContent = k + ': ';
        const dd = document.createElement('dd');
        dd.appendChild(await renderValueInnerNode(rt, val.dict[k], true, nextActive, cycleState));
        if (i + 1 < val.keys.length) {
          dd.appendChild(collapsedCommaSpan());
        }
        dl.appendChild(dt);
        dl.appendChild(dd);
      }
      container.appendChild(objLabel);
      container.appendChild(openBrace);
      container.appendChild(dl);
      container.appendChild(closeBrace);
      container.addEventListener('click', (e) => {
        container.classList.toggle('expanded');
        e.stopPropagation();
      });
      return container;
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
      const vMeta = rt.adts && rt.adts[val.$adt] && rt.adts[val.$adt].variants
        ? rt.adts[val.$adt].variants[val.$var]
        : null;
      const fieldNames = vMeta && Array.isArray(vMeta.fields) ? vMeta.fields : [];

      const container = document.createElement('span');
      container.className = 'replToggle replOutput';
      const nameSpan = document.createElement('span');
      nameSpan.textContent = val.$name;
      const openParen = document.createElement('span');
      openParen.className = 'collapsed';
      openParen.textContent = '(';
      const closeParen = document.createElement('span');
      closeParen.className = 'collapsed';
      closeParen.textContent = ')';
      const dl = document.createElement('dl');
      for (let i = 0; i < val.fields.length; i++) {
        const dt = document.createElement('dt');
        dt.className = 'label expanded';
        dt.textContent = fieldNames[i] || ('field-' + String(i));
        const dd = document.createElement('dd');
        dd.appendChild(await renderValueInnerNode(rt, val.fields[i], true, nextActive, cycleState));
        if (i + 1 < val.fields.length) {
          dd.appendChild(collapsedCommaSpan());
        }
        dl.appendChild(dt);
        dl.appendChild(dd);
      }
      container.appendChild(nameSpan);
      container.appendChild(openParen);
      container.appendChild(dl);
      container.appendChild(closeParen);
      container.addEventListener('click', (e) => {
        container.classList.toggle('expanded');
        e.stopPropagation();
      });
      return container;
    }
    const reprStr = rt.formatReprAsync
      ? await rt.formatReprAsync(val)
      : await rt.runAsync(() => rt.toReprVal(val));
    return document.createTextNode(String(reprStr));
  }

  async function renderValueOutputSpan(rt, val, active = [], cycleState = { next: 1 }) {
    const inner = await renderValueInnerNode(rt, val, true, active, cycleState);
    if (inner && inner.nodeType === 1 && inner.classList && inner.classList.contains('replOutput')) {
      return inner;
    }
    const span = document.createElement('span');
    span.className = 'replOutput';
    span.appendChild(inner);
    return span;
  }

  async function renderSpyBlockDOM(rt, spyMsg, items) {
    const spyBlock = document.createElement('div');
    spyBlock.className = 'spy-block';
    const glass = document.createElement('img');
    glass.className = 'spyglass';
    glass.src = appBaseUrl + '/img/spyglass.gif';
    spyBlock.appendChild(glass);
    if (spyMsg !== '') {
      const titleDiv = document.createElement('div');
      titleDiv.className = 'spy-title';
      titleDiv.textContent = spyMsg;
      spyBlock.appendChild(titleDiv);
    }
    const tbl = document.createElement('table');
    const thead = document.createElement('thead');
    const hdrRow = document.createElement('tr');
    const thName = document.createElement('th');
    thName.textContent = 'Name';
    const thVal = document.createElement('th');
    thVal.textContent = 'Value';
    hdrRow.appendChild(thName);
    hdrRow.appendChild(thVal);
    thead.appendChild(hdrRow);
    tbl.appendChild(thead);
    const tbody = document.createElement('tbody');
    for (let i = 0; i < items.length; i++) {
      const it = items[i];
      const tr = document.createElement('tr');
      const tdName = document.createElement('td');
      const locInfo = parsePyretLoc(it.loc);
      if (locInfo && isDefinitionsSource(locInfo.source)) {
        const a = document.createElement('a');
        a.href = 'javascript:void(0)';
        a.className = 'highlight';
        a.title = 'Click to scroll source location into view';
        a.textContent = it.name;
        a.addEventListener('click', (ev) => {
          ev.preventDefault();
          ev.stopPropagation();
          highlightLocInEditor(locInfo);
        });
        tdName.appendChild(a);
      } else {
        tdName.appendChild(document.createTextNode(it.name));
      }
      tdName.appendChild(document.createTextNode(':'));
      const tdVal = document.createElement('td');
      tdVal.appendChild(await renderValueOutputSpan(rt, it.val));
      tr.appendChild(tdName);
      tr.appendChild(tdVal);
      tbody.appendChild(tr);
    }
    tbl.appendChild(tbody);
    spyBlock.appendChild(tbl);
    return spyBlock;
  }

  function resolveUrlFileTarget(baseUrl, relPath) {
    const normBase = baseUrl.endsWith('/') ? baseUrl : (baseUrl + '/');
    if (typeof baseUrl === 'string' && baseUrl.startsWith('/') && !baseUrl.startsWith('//')) {
      try {
        return new URL(relPath, 'http://_root_' + normBase).pathname;
      } catch (_e) {
        return normBase + relPath;
      }
    }
    try {
      return new URL(relPath, normBase).toString();
    } catch (_e) {
      return normBase + relPath;
    }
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
    const resp = await window.fetch(urlStr, signal ? { signal } : undefined);
    if (!resp.ok) {
      throw new Error('HTTP ' + resp.status + ' loading ' + urlStr);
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

  const prefetchSpecsCache = new Map();

  async function prefetchImportsFromRpc(src, baseDirOrUrl, seen, loadPath, signal, displayUri, extraSources, extraCsvResources, stateObj) {
    if (signal && signal.aborted) {
      const abErr = new Error('Program stopped by user');
      abErr.isUserBreak = true;
      throw abErr;
    }
    let specs = prefetchSpecsCache.get(src);
    if (specs === undefined) {
      let prog;
      try {
        prog = staticPyret.staticSurfaceParse(src, displayUri || baseDirOrUrl || 'definitions');
      } catch (_parseErr) {
        return;
      }
      specs = [];
      if (prog._use && prog._use.mod && prog._use.mod.$name === 's-special-import') {
        specs.push(prog._use.mod);
      }
      for (const imp of prog.imports || []) {
        const it = (imp.$name === 's-include' || imp.$name === 's-include-from') ? imp.mod : imp.file;
        if (it && it.$name === 's-special-import') specs.push(it);
      }
      if (prefetchSpecsCache.size > 256) {
        prefetchSpecsCache.clear();
      }
      prefetchSpecsCache.set(src, specs);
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
        if (HTTP_RE.test(baseDirOrUrl) || (typeof baseDirOrUrl === 'string' && baseDirOrUrl.startsWith('/'))) {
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
      } else if (kind === 'js-file' && args.length >= 1) {
        const rel = args[0];
        if (staticPyret.isStaticJsTroveModule && staticPyret.isStaticJsTroveModule(rel) && !rel.startsWith('.')) {
          continue;
        }
        const relCands = rel.endsWith('.js') ? [rel] : [rel + '.js', rel];
        if (HTTP_RE.test(baseDirOrUrl) || (typeof baseDirOrUrl === 'string' && baseDirOrUrl.startsWith('/'))) {
          let loadedJs = false;
          let lastJsErr = null;
          for (const cand of relCands) {
            const fullUrl = resolveUrlFileTarget(baseDirOrUrl, cand);
            if (seen.has(fullUrl) && extraSources[fullUrl] !== undefined) {
              loadedJs = true;
              break;
            }
            try {
              const text = await fetchTextBrowser(fullUrl, signal);
              seen.add(fullUrl);
              extraSources[fullUrl] = text;
              loadedJs = true;
              break;
            } catch (e) {
              lastJsErr = e;
            }
          }
          if (!loadedJs && lastJsErr) throw lastJsErr;
        } else if (hasHostFsRpc()) {
          let chosenInfo = null;
          for (const cand of relCands) {
            try {
              const info = await hostResolveRelative(loadPath, cand);
              if (await hostExists(info.joined)) {
                chosenInfo = info;
                break;
              }
            } catch (_e) {}
          }
          if (!chosenInfo) {
            throw new Error('Cannot resolve js-file("' + rel + '")');
          }
          if (stateObj) stateObj.usedHostFs = true;
          const { joined, resolved } = chosenInfo;
          if (!seen.has(resolved)) {
            seen.add(resolved);
            if (extraSources[resolved] === undefined) {
              let text;
              try {
                text = await hostReadFileString(joined);
              } catch (e) {
                throw new Error('Cannot read js-file("' + rel + '"): ' + (e && e.message ? e.message : String(e)));
              }
              extraSources[resolved] = text;
            }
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
          : (HTTP_RE.test(args[0]) || (typeof args[0] === 'string' && args[0].startsWith('/')) || !baseDirOrUrl ? args[0] : resolveUrlFileTarget(baseDirOrUrl, args[0]));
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
    m = /(?:^|\bat\s+)([^\n:,]+(?:\.arr)?),\s*(\d+):(\d+)-(\d+):(\d+)/.exec(raw);
    if (m) {
      return {
        source: m[1].trim(),
        startLine: parseInt(m[2], 10),
        startCol: parseInt(m[3], 10),
        endLine: parseInt(m[4], 10),
        endCol: parseInt(m[5], 10),
      };
    }
    m = /(?:^|\bat\s+)([^\n:]+):(\d+):(\d+)-(\d+):(\d+)/.exec(raw);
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

  function locObjToInfo(locObj) {
    if (!locObj) return null;
    if (typeof locObj === 'string') return parsePyretLoc(locObj);
    if (typeof locObj.format === 'function') return parsePyretLoc(locObj.format(true));
    if (typeof locObj.startLine === 'number') {
      return {
        source: locObj.source || 'definitions',
        startLine: locObj.startLine,
        startCol: locObj.startColumn || 0,
        endLine: locObj.endLine || locObj.startLine,
        endCol: locObj.endColumn || ((locObj.startColumn || 0) + 1),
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
    gutterClickHandlers.clear();
    const cms = [getDefinitionsCM(), ...Array.from(reparteeChunkCMByUri.values())];
    for (const cm of cms) {
      if (!cm) continue;
      if (typeof cm.getAllMarks === 'function') {
        const marks = cm.getAllMarks();
        for (let i = 0; i < marks.length; i++) {
          if (
            marks[i] &&
            (marks[i].className === 'previous-run-highlight' ||
              marks[i].className === 'bg-highlighted' ||
              marks[i].className === 'check-highlight')
          ) {
            marks[i].clear();
          }
        }
      }
    }
    const defsCm = getDefinitionsCM();
    if (defsCm) {
      for (let i = 0; i < activeFailedLines.length; i++) {
        const ln = activeFailedLines[i];
        try {
          defsCm.removeLineClass(ln, 'gutter', 'failed-test-marker');
          defsCm.removeLineClass(ln, 'wrap', 'failed-test-marker');
          defsCm.removeLineClass(ln, 'background', 'failed-test-marker');
        } catch (_e) {}
      }
    }
    activeFailedLines = [];
  }

  function highlightLocInEditor(locInfo) {
    if (!locInfo) return false;
    const cm = isDefinitionsSource(locInfo.source)
      ? getDefinitionsCM()
      : reparteeChunkCMByUri.get(locInfo.source);
    if (!cm || typeof cm.markText !== 'function') return false;
    clearActiveHighlightMarks();
    const fromLine = Math.max(0, locInfo.startLine - 1);
    const toLine = Math.max(fromLine, locInfo.endLine - 1);
    const fromCh = Math.max(0, locInfo.startCol);
    const toCh = toLine === fromLine ? Math.max(fromCh + 1, locInfo.endCol) : Math.max(0, locInfo.endCol);
    const from = { line: fromLine, ch: fromCh };
    const to = { line: toLine, ch: toCh };
    const mk = cm.markText(from, to, {
      className: 'check-highlight',
      clearOnEnter: true,
    });
    activeEditorMarks.push(mk);
    if (typeof cm.scrollIntoView === 'function') {
      try { cm.scrollIntoView({ from, to }, 80); } catch (_e) {}
    }
    return true;
  }

  function ensureGutterClickInstalled(cm) {
    if (gutterListenerInstalled || !cm || typeof cm.on !== 'function') return;
    gutterListenerInstalled = true;
    cm.on('gutterClick', (_cmInst, line) => {
      const fn = gutterClickHandlers.get(line);
      if (typeof fn === 'function') fn();
    });
  }

  function addFailedTestMarker(locInfo, onClickFn) {
    if (!locInfo || !isDefinitionsSource(locInfo.source)) return;
    const cm = getDefinitionsCM();
    if (!cm || typeof cm.addLineClass !== 'function') return;
    ensureGutterClickInstalled(cm);
    const ln = Math.max(0, locInfo.startLine - 1);
    try {
      cm.addLineClass(ln, 'gutter', 'failed-test-marker');
      if (typeof onClickFn === 'function' && !gutterClickHandlers.has(ln)) {
        gutterClickHandlers.set(ln, onClickFn);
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

  function extractSourceSnippet(locInfo, defsSrc, extraSources, interSrc) {
    if (!locInfo) return null;
    let srcText = null;
    if (isDefinitionsSource(locInfo.source)) {
      srcText = defsSrc;
    } else if (locInfo.source === 'interactions' && typeof interSrc === 'string') {
      srcText = interSrc;
    } else if (extraSources && typeof extraSources[locInfo.source] === 'string') {
      srcText = extraSources[locInfo.source];
    }
    if (!srcText) return null;
    const lines = srcText.split(/\r?\n/);
    if (locInfo.startLine < 1 || locInfo.startLine > lines.length) return null;
    const endLine = Math.min(lines.length, Math.max(locInfo.startLine, Math.min(locInfo.startLine + 5, locInfo.endLine)));
    const slice = lines.slice(locInfo.startLine - 1, endLine).join('\n');
    if (slice.trim() === '') return null;
    return {
      lineNo: locInfo.startLine,
      text: slice,
    };
  }

  function buildSnippetDOM(locInfo, defsSrc, extraSources, interSrc, showHeader) {
    const snip = extractSourceSnippet(locInfo, defsSrc, extraSources, interSrc);
    if (!snip) return null;
    const box = document.createElement('div');
    box.className = 'cm-snippet';
    if (showHeader && locInfo) {
      const hdr = document.createElement('header');
      const a = document.createElement('a');
      a.href = 'javascript:void(0)';
      a.className = 'hinted-highlight';
      a.textContent = formatLocDisplay(locInfo);
      a.addEventListener('click', (ev) => {
        ev.preventDefault();
        ev.stopPropagation();
        highlightLocInEditor(locInfo);
      });
      hdr.appendChild(a);
      box.appendChild(hdr);
    }
    box.appendChild(makeSyntaxHighlightedCMBlock(snip.text, snip.lineNo));
    return box;
  }

  function makeDiffSideRow(labelStr, valueNode, clsName) {
    const row = document.createElement('div');
    row.className = clsName;
    row.style.margin = '4px 0';
    const lbl = document.createElement('strong');
    lbl.textContent = labelStr + ': ';
    row.appendChild(lbl);
    row.appendChild(valueNode);
    return row;
  }

  async function renderCheckSummaryDOM(rt, summary, defsSrc, extraSources, interSrc) {
    const root = document.createElement('div');
    root.className = 'test-results check-results';

    const allPassed = summary.failed === 0;
    const sumBlock = document.createElement('div');
    sumBlock.className = 'check-block testing-summary';
    if (summary.total === 0) {
      sumBlock.textContent = "The program didn't define any tests.";
    } else if (allPassed) {
      if (summary.total === 1) {
        sumBlock.textContent = 'Looks shipshape, your test passed, mate!';
      } else if (summary.total === 2) {
        sumBlock.textContent = 'Looks shipshape, both tests passed, mate!';
      } else {
        sumBlock.textContent = 'Looks shipshape, all ' + summary.total + ' tests passed, mate!';
      }
    } else {
      const bits = document.createElement('div');
      bits.className = 'summary-bits';
      const passBit = document.createElement('div');
      passBit.className = 'summary-bit summary-passed';
      const passCnt = document.createElement('span');
      passCnt.className = 'summary-count';
      passCnt.textContent = String(summary.passed);
      passBit.appendChild(passCnt);
      passBit.appendChild(document.createTextNode(' ' + (summary.passed === 1 ? 'TEST' : 'TESTS') + ' PASSED'));
      const failBit = document.createElement('div');
      failBit.className = 'summary-bit summary-failed';
      const failCnt = document.createElement('span');
      failCnt.className = 'summary-count';
      failCnt.textContent = String(summary.failed);
      failBit.appendChild(failCnt);
      failBit.appendChild(document.createTextNode(' ' + (summary.failed === 1 ? 'TEST' : 'TESTS') + ' FAILED'));
      bits.appendChild(passBit);
      bits.appendChild(failBit);
      sumBlock.appendChild(bits);
    }
    root.appendChild(sumBlock);

    let activeTestCard = null;
    function focusTestCard(cardEl, reasonEl, locInfo) {
      if (activeTestCard && activeTestCard !== cardEl) {
        activeTestCard.classList.remove('highlights-active');
        const prevReason = activeTestCard.querySelector('.test-reason');
        if (prevReason) prevReason.classList.remove('highlights-active');
      }
      activeTestCard = cardEl;
      cardEl.classList.add('highlights-active');
      if (reasonEl) reasonEl.classList.add('highlights-active');
      highlightLocInEditor(locInfo);
    }

    for (const blk of summary.blocks) {
      const hasFail = blk.failed > 0;
      const totalInBlk = blk.tests.length;
      const bDiv = document.createElement('div');
      bDiv.className = 'check-block ' + (hasFail ? 'check-block-failed' : 'check-block-success');

      const hdr = document.createElement('header');
      hdr.className = 'check-block-header';
      hdr.style.paddingRight = '6.5em';
      hdr.title = 'Click to view test results.';

      const firstTestLoc = totalInBlk > 0 ? parsePyretLoc(blk.tests[0].loc) : null;
      const blkAnchor = document.createElement('a');
      blkAnchor.className = 'hinted-highlight';
      blkAnchor.textContent = blk.name;
      if (firstTestLoc && isDefinitionsSource(firstTestLoc.source)) {
        blkAnchor.addEventListener('click', (ev) => {
          ev.preventDefault();
          ev.stopPropagation();
          highlightLocInEditor(firstTestLoc);
        });
      }
      hdr.appendChild(blkAnchor);

      const blkSummary = document.createElement('span');
      blkSummary.className = 'check-block-summary';
      if (totalInBlk === 1 && blk.passed === 1) {
        blkSummary.textContent = 'The test in this block passed.';
      } else if (totalInBlk === 1 && blk.passed === 0) {
        blkSummary.textContent = 'The test in this block failed.';
      } else if (totalInBlk === 0) {
        blkSummary.textContent = 'There were no tests in this block!';
      } else if (totalInBlk === blk.passed) {
        blkSummary.textContent = 'All ' + totalInBlk + ' tests in this block passed.';
      } else {
        blkSummary.textContent = blk.passed + ' out of ' + totalInBlk + ' tests passed in this block.';
      }

      const body = document.createElement('div');
      body.className = 'check-block-tests';

      const toggleExpanded = (ev) => {
        if (ev && !ev.isTrusted && window.PA) {
          bDiv.classList.add('expanded');
          return;
        }
        bDiv.classList.toggle('expanded');
      };
      hdr.addEventListener('click', toggleExpanded);
      blkSummary.addEventListener('click', toggleExpanded);

      bDiv.appendChild(hdr);
      bDiv.appendChild(blkSummary);

      for (let idx = 0; idx < blk.tests.length; idx++) {
        const t = blk.tests[idx];
        const testNum = idx + 1;
        const locInfo = parsePyretLoc(t.loc);
        const tDiv = document.createElement('div');
        tDiv.className = 'check-block-test ' + (t.passed ? 'passing-test' : 'failing-test');

        const testHdr = document.createElement('header');
        const link = document.createElement('a');
        link.href = 'javascript:void(0)';
        link.className = 'hinted-highlight';
        link.textContent = 'Test ' + testNum;
        if (t.loc) link.title = t.loc;
        link.addEventListener('click', (ev) => {
          ev.preventDefault();
          ev.stopPropagation();
          highlightLocInEditor(locInfo);
        });
        testHdr.appendChild(link);
        testHdr.appendChild(document.createTextNode(t.passed ? ': Passed' : ': Failed'));
        tDiv.appendChild(testHdr);

        const reasonDiv = document.createElement('div');
        reasonDiv.className = 'test-reason';

        const snippetDom = buildSnippetDOM(locInfo, defsSrc, extraSources, interSrc, false);
        if (snippetDom) {
          reasonDiv.appendChild(snippetDom);
        }

        if (!t.passed) {
          tDiv.classList.add('highlights-active');
          reasonDiv.classList.add('highlights-active');
          addFailedTestMarker(locInfo, () => {
            bDiv.classList.add('expanded');
            tDiv.scrollIntoView({ block: 'nearest' });
            focusTestCard(tDiv, reasonDiv, locInfo);
          });
          tDiv.addEventListener('click', (ev) => {
            ev.stopPropagation();
            focusTestCard(tDiv, reasonDiv, locInfo);
          });

          const rawOpTag = String(t.opTag || '');
          const isBecauseFail = rawOpTag.startsWith('because-fail:');
          const innerOpTag = isBecauseFail ? rawOpTag.slice('because-fail:'.length) : rawOpTag;
          const leftLabel = isBecauseFail ? 'explanation' : 'left side';

          if (rt && innerOpTag.startsWith('bin:') && t.leftVal !== undefined && t.rightVal !== undefined) {
            const opDisp = innerOpTag.slice(4);
            const intro = document.createElement('p');
            if (isBecauseFail) {
              intro.textContent =
                'The test was inconsistent! The explanation in the because-clause failed (' + opDisp + '):';
            } else {
              intro.textContent =
                'The test operator ' + opDisp + ' failed' +
                (opDisp === 'is-roughly' ? ' (allowing for rough equality):' : ':');
            }
            reasonDiv.appendChild(intro);
            const diffBox = document.createElement('div');
            diffBox.className = 'check-diff';
            diffBox.style.paddingLeft = '0.8em';
            diffBox.appendChild(makeDiffSideRow(leftLabel, await renderValueOutputSpan(rt, t.leftVal), 'check-diff-left'));
            diffBox.appendChild(makeDiffSideRow('right side', await renderValueOutputSpan(rt, t.rightVal), 'check-diff-right'));
            reasonDiv.appendChild(diffBox);
          } else if (rt && innerOpTag.startsWith('exn:eq') && t.leftVal !== undefined && t.rightVal !== undefined) {
            const opDisp = innerOpTag.startsWith('exn:eq:') ? innerOpTag.slice('exn:eq:'.length) : 'is';
            const intro = document.createElement('p');
            intro.textContent = isBecauseFail
              ? 'The test was inconsistent!'
              : ('The test operator ' + opDisp + ' failed:');
            reasonDiv.appendChild(intro);

            const note = document.createElement('p');
            const bothFuncs = typeof t.leftVal === 'function' && typeof t.rightVal === 'function';
            const hasRough = jsnums && jsnums.isRoughnum && (jsnums.isRoughnum(t.leftVal) || jsnums.isRoughnum(t.rightVal));
            if (bothFuncs) {
              note.textContent =
                'Attempted to compare two Functions for equality, which is not allowed. Did you mean to call them first?';
            } else if (hasRough) {
              note.textContent =
                'Attempted to compare two Roughnums for equality, which is not allowed — use is-roughly instead.';
            } else {
              note.textContent = t.message;
            }
            reasonDiv.appendChild(note);

            const diffBox = document.createElement('div');
            diffBox.className = 'check-diff';
            diffBox.style.paddingLeft = '0.8em';
            diffBox.appendChild(makeDiffSideRow(leftLabel, await renderValueOutputSpan(rt, t.leftVal), 'check-diff-left'));
            diffBox.appendChild(makeDiffSideRow('right side', await renderValueOutputSpan(rt, t.rightVal), 'check-diff-right'));
            reasonDiv.appendChild(diffBox);
          } else if (rt && (innerOpTag === 'pred:satisfies' || innerOpTag === 'pred:violates') && t.leftVal !== undefined) {
            const opDisp = innerOpTag.slice(5);
            const intro = document.createElement('p');
            intro.textContent = isBecauseFail
              ? ('The test was inconsistent! The predicate failed on the ' + leftLabel + ':')
              : ('The test operator ' + opDisp + ' failed — predicate did not match the ' + leftLabel + ':');
            reasonDiv.appendChild(intro);
            const diffBox = document.createElement('div');
            diffBox.className = 'check-diff';
            diffBox.style.paddingLeft = '0.8em';
            diffBox.appendChild(makeDiffSideRow(leftLabel, await renderValueOutputSpan(rt, t.leftVal), 'check-diff-left'));
            reasonDiv.appendChild(diffBox);
          } else {
            const msgPara = document.createElement('p');
            if (isBecauseFail) {
              msgPara.textContent = 'The test was inconsistent — ' + t.message;
            } else {
              msgPara.textContent = 'The test failed: ' + t.message;
            }
            reasonDiv.appendChild(msgPara);
            if (rt && t.leftVal !== undefined && t.leftVal !== rt.NOTHING) {
              const valRow = document.createElement('div');
              valRow.style.paddingLeft = '0.8em';
              valRow.appendChild(await renderValueOutputSpan(rt, t.leftVal));
              reasonDiv.appendChild(valRow);
            }
          }
        }

        tDiv.appendChild(reasonDiv);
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

  function extractErrorMessage(err) {
    if (!err) return 'Unknown error';
    if (typeof err.rawMessage === 'string' && err.rawMessage.length > 0) {
      return err.rawMessage;
    }
    if (typeof err.message === 'string' && err.message.length > 0) {
      return err.message;
    }
    return String(err);
  }

  function stripLeadingLocPrefix(msg, locInfo) {
    if (!msg) return '';
    let cleaned = String(msg);
    if (locInfo && locInfo.source) {
      const esc = locInfo.source.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
      const re = new RegExp('^' + esc + '[:,]\\s*\\d+:\\d+-\\d+:\\d+:\\s*');
      cleaned = cleaned.replace(re, '');
    }
    cleaned = cleaned.replace(/^(?:[^\n:]+:\d+:\d+-\d+:\d+:\s*)/, '');
    return cleaned;
  }

  function renderErrorDisplayTree(ed, defsSrc, extraSources, interSrc, collectedLocs, locMapper) {
    if (!ed || typeof ed !== 'object') {
      return document.createTextNode(String(ed == null ? '' : ed));
    }
    const kind = ed.$name;
    if (kind === 'text') {
      return document.createTextNode(String(ed.str || ''));
    }
    if (kind === 'embed') {
      return document.createTextNode(String(ed.val == null ? '' : ed.val));
    }
    if (kind === 'code') {
      const c = document.createElement('code');
      c.appendChild(renderErrorDisplayTree(ed.contents, defsSrc, extraSources, interSrc, collectedLocs, locMapper));
      return c;
    }
    if (kind === 'paragraph') {
      const p = document.createElement('p');
      for (const ch of ed.contents || []) {
        p.appendChild(renderErrorDisplayTree(ch, defsSrc, extraSources, interSrc, collectedLocs, locMapper));
      }
      return p;
    }
    if (kind === 'v-sequence' || kind === 'optional') {
      const div = document.createElement('div');
      if (kind === 'optional') {
        div.appendChild(renderErrorDisplayTree(ed.contents, defsSrc, extraSources, interSrc, collectedLocs, locMapper));
      } else {
        for (const ch of ed.contents || []) {
          div.appendChild(renderErrorDisplayTree(ch, defsSrc, extraSources, interSrc, collectedLocs, locMapper));
        }
      }
      return div;
    }
    if (kind === 'h-sequence' || kind === 'h-sequence-sep') {
      const sp = document.createElement('span');
      const arr = ed.contents || [];
      for (let i = 0; i < arr.length; i++) {
        if (i > 0) {
          const sep = (kind === 'h-sequence-sep' && i === arr.length - 1 && typeof ed.last === 'string')
            ? ed.last
            : (typeof ed.sep === 'string' ? ed.sep : '');
          if (sep) sp.appendChild(document.createTextNode(sep));
        }
        sp.appendChild(renderErrorDisplayTree(arr[i], defsSrc, extraSources, interSrc, collectedLocs, locMapper));
      }
      return sp;
    }
    if (kind === 'bulleted-sequence') {
      const ul = document.createElement('ul');
      for (const ch of ed.contents || []) {
        const li = document.createElement('li');
        li.appendChild(renderErrorDisplayTree(ch, defsSrc, extraSources, interSrc, collectedLocs, locMapper));
        ul.appendChild(li);
      }
      return ul;
    }
    if (kind === 'loc' || kind === 'loc-display' || kind === 'highlight') {
      const rawLoc = kind === 'highlight' ? (ed.locs && ed.locs[0]) : ed.loc;
      let info = locObjToInfo(rawLoc);
      if (info && typeof locMapper === 'function') {
        info = locMapper(info) || info;
      }
      if (info) collectedLocs.push(info);
      const a = document.createElement('a');
      a.href = 'javascript:void(0)';
      a.className = 'hinted-highlight srcloc';
      if (kind === 'loc') {
        a.textContent = info ? formatLocDisplay(info) : String(rawLoc);
      } else {
        a.appendChild(renderErrorDisplayTree(ed.contents, defsSrc, extraSources, interSrc, collectedLocs, locMapper));
      }
      if (info) {
        a.addEventListener('click', (ev) => {
          ev.preventDefault();
          ev.stopPropagation();
          highlightLocInEditor(info);
        });
      }
      return a;
    }
    if (kind === 'cmcode') {
      let info = locObjToInfo(ed.loc);
      if (info && typeof locMapper === 'function') {
        info = locMapper(info) || info;
      }
      if (info) {
        collectedLocs.push(info);
        const sn = buildSnippetDOM(info, defsSrc, extraSources, interSrc, true);
        if (sn) return sn;
      }
      return document.createTextNode('');
    }
    if (kind === 'maybe-stack-loc') {
      return renderErrorDisplayTree(ed.contentsWithoutLoc, defsSrc, extraSources, interSrc, collectedLocs, locMapper);
    }
    return document.createTextNode('');
  }

  function renderErrorsDOM(errors, rawErr, defsSrc, extraSources, interSrc, locMapper) {
    const errDiv = document.createElement('div');
    errDiv.className = 'compile-error highlights-active';

    let locInfo = rawErr && rawErr.loc ? locObjToInfo(rawErr.loc) : null;
    const mainText = errors.join('\n');
    if (!locInfo && rawErr) {
      locInfo = parsePyretLoc(mainText);
    }
    if (locInfo && typeof locMapper === 'function') {
      locInfo = locMapper(locInfo) || locInfo;
    }

    if (rawErr && typeof rawErr.renderReason === 'function') {
      try {
        const collectedLocs = [];
        const edDom = renderErrorDisplayTree(rawErr.renderReason(), defsSrc, extraSources, interSrc, collectedLocs, locMapper);
        errDiv.appendChild(edDom);
        const primaryLoc = locInfo || collectedLocs[0] || null;
        if (primaryLoc) {
          highlightLocInEditor(primaryLoc);
          if (!errDiv.querySelector('.cm-snippet')) {
            const sn = buildSnippetDOM(primaryLoc, defsSrc, extraSources, interSrc, false);
            if (sn) errDiv.appendChild(sn);
          }
          errDiv.addEventListener('click', () => {
            errDiv.classList.add('highlights-active');
            highlightLocInEditor(primaryLoc);
          });
        }
        return errDiv;
      } catch (_edErr) {}
    }

    const displayMsg = locInfo ? stripLeadingLocPrefix(mainText, locInfo) : mainText;
    const msgPara = document.createElement('p');
    msgPara.style.whiteSpace = 'pre-wrap';
    msgPara.style.margin = '0.3em 0.4em';
    msgPara.textContent = displayMsg;
    errDiv.appendChild(msgPara);

    if (locInfo) {
      highlightLocInEditor(locInfo);
      const snippetDom = buildSnippetDOM(locInfo, defsSrc, extraSources, interSrc, true);
      if (snippetDom) {
        snippetDom.style.margin = '0.4em';
        errDiv.appendChild(snippetDom);
      } else {
        const locRow = document.createElement('p');
        locRow.style.margin = '0.3em 0.4em';
        locRow.appendChild(document.createTextNode('at '));
        const locLink = document.createElement('a');
        locLink.href = 'javascript:void(0)';
        locLink.className = 'hinted-highlight srcloc';
        locLink.textContent = formatLocDisplay(locInfo);
        locLink.addEventListener('click', (ev) => {
          ev.preventDefault();
          ev.stopPropagation();
          highlightLocInEditor(locInfo);
        });
        locRow.appendChild(locLink);
        errDiv.appendChild(locRow);
      }
      errDiv.addEventListener('click', () => {
        errDiv.classList.add('highlights-active');
        highlightLocInEditor(locInfo);
      });
    }

    const stackList = rawErr && Array.isArray(rawErr.pyretStack) ? rawErr.pyretStack : [];
    if (stackList.length > 0) {
      const traceWrap = document.createElement('div');
      traceWrap.style.margin = '0.4em';
      const toggleLink = document.createElement('a');
      toggleLink.href = 'javascript:void(0)';
      toggleLink.className = 'stack-trace-toggle';
      toggleLink.textContent = 'Show program evaluation trace...';

      const traceList = document.createElement('div');
      traceList.className = 'stacktrace pyret-stack-trace';
      traceList.style.display = 'none';
      traceList.style.marginTop = '0.4em';

      for (let i = 0; i < stackList.length; i++) {
        const fInfo = parsePyretLoc(stackList[i]);
        const fRow = document.createElement('div');
        if (fInfo) {
          const sn = buildSnippetDOM(fInfo, defsSrc, extraSources, interSrc, true);
          if (sn) {
            sn.addEventListener('click', (ev) => {
              ev.preventDefault();
              ev.stopPropagation();
              highlightLocInEditor(fInfo);
            });
            fRow.appendChild(sn);
          } else {
            const fLink = document.createElement('a');
            fLink.href = 'javascript:void(0)';
            fLink.className = 'hinted-highlight srcloc';
            fLink.textContent = formatLocDisplay(fInfo);
            fLink.addEventListener('click', (ev) => {
              ev.preventDefault();
              ev.stopPropagation();
              highlightLocInEditor(fInfo);
            });
            fRow.appendChild(document.createTextNode('from '));
            fRow.appendChild(fLink);
          }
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
          ? 'Show program evaluation trace...'
          : 'Hide program evaluation trace';
      });

      traceWrap.appendChild(toggleLink);
      traceWrap.appendChild(traceList);
      errDiv.appendChild(traceWrap);
    }

    return errDiv;
  }

  function installPasteAutoCorrect(cm) {
    if (!cm || typeof cm.on !== 'function') return;
    cm.on('beforeChange', (_instance, changeObj) => {
      if (!changeObj || changeObj.origin !== 'paste' || !Array.isArray(changeObj.text)) return;
      const origText = changeObj.text.slice();
      let curlyChanged = false;
      let dashChanged = false;
      const updated = origText.map((line) => {
        const c1 = line
          .replace(/\u201D/g, '"')
          .replace(/\u201C/g, '"')
          .replace(/\u2019/g, "'")
          .replace(/\u2018/g, "'")
          .replace(/\u2026/g, '...')
          .replace(/\u200b/g, '');
        if (c1 !== line) curlyChanged = true;
        const c2 = c1.replace(/\u2013/g, '-');
        if (c2 !== c1) dashChanged = true;
        return c2;
      });
      if (!curlyChanged && !dashChanged) return;
      if (typeof changeObj.update === 'function') {
        changeObj.update(undefined, undefined, updated);
      }
      if (window.$) {
        const $ = window.$;
        $('.notificationArea .autoCorrect').remove();
        const label = curlyChanged && dashChanged
          ? 'Curly Quotes and Invalid Dash (en dash) converted'
          : (curlyChanged ? 'Curly Quotes converted' : 'Invalid Dash (en dash) converted');
        const from = changeObj.from;
        const lastIdx = origText.length - 1;
        const to = { line: from.line + lastIdx, ch: (lastIdx === 0 ? from.ch : 0) + origText[lastIdx].length };
        const banner = $('<div>').addClass('autoCorrect');
        banner.append($('<span>').addClass('autoCorrect-msg').text(label));
        banner.append($('<span>').addClass('autoCorrect-button').text('Click to Undo'));
        banner.on('click', () => {
          cm.replaceRange(origText, from, to);
          banner.remove();
        });
        $('.notificationArea').prepend(banner);
        banner.delay(15000).fadeOut(3000);
      }
    });
  }

  let defsOutEl = null;
  let defsErrorSlotEl = null;
  let defsLiveSlotEl = null;
  let defsResultWrapEl = null;
  let defsStatusNoteEl = null;
  let defsOutputBodyEl = null;
  if (outputEl) {
    defsOutEl = document.createElement('div');
    defsOutEl.className = 'rpt-defs-output';
    defsErrorSlotEl = document.createElement('div');
    defsErrorSlotEl.className = 'rpt-error-slot';
    defsLiveSlotEl = document.createElement('div');
    defsLiveSlotEl.className = 'rpt-live-stream';
    defsResultWrapEl = document.createElement('div');
    defsResultWrapEl.className = 'rpt-interaction-result';
    defsStatusNoteEl = document.createElement('div');
    defsStatusNoteEl.className = 'rpt-stale-notice';
    defsStatusNoteEl.style.display = 'none';
    defsOutputBodyEl = document.createElement('div');
    defsOutputBodyEl.className = 'rpt-output-body';
    defsResultWrapEl.appendChild(defsStatusNoteEl);
    defsResultWrapEl.appendChild(defsOutputBodyEl);
    defsOutEl.appendChild(defsErrorSlotEl);
    defsOutEl.appendChild(defsLiveSlotEl);
    defsOutEl.appendChild(defsResultWrapEl);
    outputEl.appendChild(defsOutEl);
  }

  const promptParent = replContainerEl || replPaneEl;
  let promptContainer = promptParent ? promptParent.querySelector('.prompt-container') : null;
  if (!promptContainer && promptParent) {
    promptContainer = document.createElement('div');
    promptContainer.className = 'prompt-container';
    const promptInner = document.createElement('span');
    promptInner.className = 'repl-prompt';
    promptInner.title = 'Enter Pyret code here (prefix with :: to print an expression\'s type)';
    const promptSign = document.createElement('span');
    promptSign.className = 'repl-prompt-sign';
    promptSign.setAttribute('aria-hidden', 'true');
    promptSign.setAttribute('aria-label', 'REPL prompt');
    promptInner.appendChild(promptSign);
    promptContainer.appendChild(promptInner);
    promptParent.appendChild(promptContainer);
  }
  const replPromptTarget = promptContainer ? (promptContainer.querySelector('.repl-prompt') || promptContainer) : document.createElement('span');

  function sendLivePrompt() {
    if (isEngineBusy()) return;
    const code = promptCM.getValue();
    if (!code.trim()) return;
    history.push(code);
    historyIdx = history.length;
    historyDraft = '';
    promptCM.setValue('');
    if (window.CPO && window.CPO.events && typeof window.CPO.events.triggerOnInteraction === 'function') {
      window.CPO.events.triggerOnInteraction(code);
    }
    addInteractionChunk(code);
    promptCM.focus();
    scrollReplBottom();
    runRepartee(false, { followBottom: true, focusPrompt: true });
  }

  const promptCM = window.CodeMirror(replPromptTarget, {
    mode: 'pyret',
    lineNumbers: false,
    indentUnit: 2,
    viewportMargin: Infinity,
    scrollPastEnd: false,
    extraKeys: {
      Enter: () => {
        sendLivePrompt();
      },
      'Ctrl-Enter': () => {
        sendLivePrompt();
      },
      'Cmd-Enter': () => {
        sendLivePrompt();
      },
      'Shift-Enter': 'newlineAndIndent',
      Up: (cm) => {
        if (cm.getCursor().line === 0 && historyIdx > 0) {
          if (historyIdx === history.length) {
            historyDraft = cm.getValue();
          }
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
          cm.setValue(historyIdx === history.length ? historyDraft : history[historyIdx]);
          cm.setCursor(cm.lineCount(), 0);
        } else {
          return window.CodeMirror.Pass;
        }
      },
    },
  });
  installPasteAutoCorrect(promptCM);

  const promptAddBtn = document.createElement('button');
  promptAddBtn.type = 'button';
  promptAddBtn.className = 'rpt-prompt-add-btn';
  promptAddBtn.title = 'Add editable interaction chunk (or type at >>> and press Enter)';
  promptAddBtn.setAttribute('aria-label', 'Add interaction chunk');
  promptAddBtn.textContent = '+ Chunk';
  promptAddBtn.addEventListener('click', (ev) => {
    ev.preventDefault();
    ev.stopPropagation();
    if (isEngineBusy()) return;
    const draft = promptCM.getValue();
    if (draft.trim()) {
      sendLivePrompt();
    } else {
      insertInteractionChunk('', interactionChunks.length, { focus: true });
    }
  });
  if (replPromptTarget) {
    replPromptTarget.appendChild(promptAddBtn);
  }

  if (replContainerEl) {
    replContainerEl.addEventListener('click', (ev) => {
      if (!promptContainer || promptContainer.offsetParent === null) return;
      if (ev.target === replContainerEl || ev.target === outputEl) {
        const sel = window.getSelection && window.getSelection();
        if (sel && String(sel).length > 0) return;
        promptCM.focus();
      }
    });
  }

  let isRunningState = false;
  let isInteractingReactor = false;
  let spinnerTimer = null;
  let savedRunButtonHtml = null;
  let activeRunId = 0;
  let activeLoadAbort = null;
  let activeRuntime = null;
  let lastAcceptedDefsSrc = '';
  let lastAcceptedShareUrl = '';
  let activeReactorHistory = [];
  let activeExtraSources = Object.create(null);
  let activeExtraCsvResources = Object.create(null);
  let activePrefetchState = { usedHostFs: false };
  let cachedHostDocDir = null;
  let reparteeSeq = 0;

  const reparteeMemoryStore =
    typeof staticPyret.createMemoryModuleStore === 'function'
      ? staticPyret.createMemoryModuleStore()
      : undefined;

  const reparteeRunner = staticPyret.createStaticReparteeRunner({
    moduleStore: reparteeMemoryStore,
  });

  function isEngineBusy() {
    return Boolean(isRunningState || isInteractingReactor || reparteeRunner.isRunning());
  }

  function makeChunkModel(id, kind, uri) {
    return {
      id,
      kind,
      uri,
      cm: null,
      el: null,
      errorEl: null,
      liveEl: null,
      resultEl: null,
      statusNoteEl: null,
      outputBodyEl: null,
      railEl: null,
      insertAboveBtn: null,
      insertBelowBtn: null,
      deleteBtn: null,
      lastRunSource: null,
      hasRenderedOutput: false,
      dirty: true,
      ran: false,
      lastOutcome: null,
    };
  }

  const defsChunk = makeChunkModel('definitions://', 'definitions', 'definitions');
  defsChunk.errorEl = defsErrorSlotEl;
  defsChunk.liveEl = defsLiveSlotEl;
  defsChunk.resultEl = defsResultWrapEl;
  defsChunk.statusNoteEl = defsStatusNoteEl;
  defsChunk.outputBodyEl = defsOutputBodyEl;
  defsChunk.railEl = defsOutEl;
  const interactionChunks = [];
  const deletedChunkRecords = [];

  function syncDefsVisibility() {
    if (!defsOutEl) return;
    const hasErr = Boolean(defsChunk.errorEl && defsChunk.errorEl.childNodes.length > 0);
    const hasLive = Boolean(defsChunk.liveEl && defsChunk.liveEl.childNodes.length > 0);
    defsOutEl.classList.toggle('has-visible-content', Boolean(hasErr || hasLive || defsChunk.hasRenderedOutput));
  }

  function getRosterChunks() {
    return [defsChunk, ...interactionChunks];
  }

  function buildCombinedSourcesMap() {
    const combined = Object.assign(Object.create(null), activeExtraSources);
    for (const c of interactionChunks) {
      if (c.cm) {
        combined[c.uri] = c.cm.getValue();
      }
    }
    return combined;
  }

  function setChunkRail(chunk, state, tooltip) {
    if (chunk.railEl) {
      if (state) chunk.railEl.setAttribute('data-rpt-state', state);
      else chunk.railEl.removeAttribute('data-rpt-state');
      if (tooltip) chunk.railEl.setAttribute('title', tooltip);
      else chunk.railEl.removeAttribute('title');
    }
  }

  function setChunkVisualState(chunk, state, tooltip) {
    setChunkRail(chunk, state, tooltip);
    if (chunk.kind === 'definitions') {
      const mainPane = document.querySelector('.replMain');
      if (mainPane) {
        mainPane.classList.toggle('is-edited', state === 'edited');
      }
      return;
    }
    if (!chunk.el) return;
    chunk.el.classList.remove('is-clean', 'is-edited', 'is-running', 'is-error', 'is-stale');
    if (state) chunk.el.classList.add('is-' + state);
  }

  function setChunkStatusNotice(chunk, variantClass, text, tooltip) {
    if (!chunk.statusNoteEl) return;
    if (!text) {
      chunk.statusNoteEl.style.display = 'none';
      chunk.statusNoteEl.textContent = '';
      chunk.statusNoteEl.className = 'rpt-stale-notice';
      chunk.statusNoteEl.removeAttribute('title');
    } else {
      chunk.statusNoteEl.className = 'rpt-stale-notice' + (variantClass ? ' ' + variantClass : '');
      chunk.statusNoteEl.textContent = text;
      chunk.statusNoteEl.style.display = '';
      if (tooltip) chunk.statusNoteEl.setAttribute('title', tooltip);
      else chunk.statusNoteEl.removeAttribute('title');
    }
    if (chunk.resultEl) {
      if (tooltip) chunk.resultEl.setAttribute('title', tooltip);
      else chunk.resultEl.removeAttribute('title');
    }
  }

  function setChunkResultStale(chunk, stale, tooltip) {
    if (chunk.resultEl) {
      const showStaleBox = Boolean(stale && chunk.hasRenderedOutput);
      chunk.resultEl.classList.toggle('rpt-stale', showStaleBox);
      chunk.resultEl.setAttribute('data-rpt-stale', stale ? 'true' : 'false');
      if (showStaleBox && tooltip) {
        chunk.resultEl.setAttribute('title', tooltip);
      } else if (!stale) {
        chunk.resultEl.removeAttribute('title');
      }
    }
    notifyQuiescenceSubscribers();
  }

  function markEditedFromChunk(chunk) {
    const all = getRosterChunks();
    const idx = all.indexOf(chunk);
    if (idx < 0) return;
    setChunkVisualState(chunk, 'edited', 'Edited — re-run to update output');
    setChunkResultStale(chunk, true, 'Out of date — entry was edited since this output ran');
    for (let j = idx + 1; j < all.length; j++) {
      setChunkResultStale(all[j], true, 'Out of date — an earlier entry was edited');
      setChunkRail(all[j], 'stale', 'Out of date — an earlier entry was edited');
    }
  }

  function onChunkEditorChange(chunk) {
    if (!chunk.cm) return;
    if (chunk.cm.getValue() !== chunk.lastRunSource) {
      chunk.dirty = true;
      markEditedFromChunk(chunk);
    }
  }

  function clearAllInteractionChunks() {
    for (const c of interactionChunks) {
      reparteeChunkCMByUri.delete(c.uri);
      if (c.railEl && c.railEl.parentNode) {
        c.railEl.parentNode.removeChild(c.railEl);
      }
    }
    interactionChunks.length = 0;
    for (const rec of deletedChunkRecords) {
      if (rec.tombstoneEl && rec.tombstoneEl.parentNode) {
        rec.tombstoneEl.parentNode.removeChild(rec.tombstoneEl);
      }
    }
    deletedChunkRecords.length = 0;
    notifyQuiescenceSubscribers();
  }

  function removeDeletedChunkRecord(rec) {
    const pos = deletedChunkRecords.indexOf(rec);
    if (pos >= 0) {
      deletedChunkRecords.splice(pos, 1);
    }
    if (rec.tombstoneEl && rec.tombstoneEl.parentNode) {
      rec.tombstoneEl.parentNode.removeChild(rec.tombstoneEl);
    }
  }

  function computeTombstoneInsertIndex(tombstoneEl, fallbackIndex) {
    if (tombstoneEl && tombstoneEl.parentNode === outputEl && typeof tombstoneEl.compareDocumentPosition === 'function') {
      for (let i = 0; i < interactionChunks.length; i++) {
        const liveEl = interactionChunks[i].railEl;
        if (liveEl && liveEl.parentNode === outputEl) {
          if (tombstoneEl.compareDocumentPosition(liveEl) & 4) {
            return i;
          }
        }
      }
      return interactionChunks.length;
    }
    return Math.max(0, Math.min(interactionChunks.length, fallbackIndex));
  }

  function undoLastDeletedInteraction() {
    if (isEngineBusy()) return null;
    if (deletedChunkRecords.length === 0) return null;
    const rec = deletedChunkRecords[deletedChunkRecords.length - 1];
    return rec.restore();
  }

  function deleteInteractionChunk(chunk, opts) {
    if (isEngineBusy()) return false;
    const idx = interactionChunks.indexOf(chunk);
    if (idx < 0) return false;
    const savedSource = chunk.cm ? chunk.cm.getValue() : String(chunk.lastRunSource || '');
    const showTombstone = !(opts && opts.skipTombstone) && savedSource.trim().length > 0;
    reparteeChunkCMByUri.delete(chunk.uri);

    if (showTombstone && outputEl && chunk.railEl && chunk.railEl.parentNode === outputEl) {
      const tombstoneEl = document.createElement('div');
      tombstoneEl.className = 'rpt-deleted-tombstone';
      const lbl = document.createElement('span');
      lbl.className = 'rpt-deleted-label';
      lbl.textContent = 'Removed:';
      const preview = document.createElement('code');
      preview.className = 'rpt-deleted-preview';
      const oneLine = savedSource.replace(/\s+/g, ' ').trim();
      preview.textContent = oneLine.length > 52 ? oneLine.slice(0, 51) + '…' : oneLine;
      const undoBtn = document.createElement('button');
      undoBtn.type = 'button';
      undoBtn.className = 'rpt-undo-delete-btn';
      undoBtn.textContent = 'Undo';
      undoBtn.title = 'Restore this removed interaction';
      const dismissBtn = document.createElement('button');
      dismissBtn.type = 'button';
      dismissBtn.className = 'rpt-dismiss-tombstone-btn';
      dismissBtn.textContent = '×';
      dismissBtn.title = 'Dismiss';
      dismissBtn.setAttribute('aria-label', 'Dismiss removed interaction notice');

      tombstoneEl.appendChild(lbl);
      tombstoneEl.appendChild(preview);
      tombstoneEl.appendChild(undoBtn);
      tombstoneEl.appendChild(dismissBtn);
      outputEl.insertBefore(tombstoneEl, chunk.railEl);

      const rec = {
        source: savedSource,
        fallbackIndex: idx,
        tombstoneEl,
        undoBtn,
        restore: () => {
          if (isEngineBusy()) return null;
          const restoreIdx = computeTombstoneInsertIndex(tombstoneEl, idx);
          const restored = insertInteractionChunk(savedSource, restoreIdx, {
            beforeNode: tombstoneEl.parentNode === outputEl ? tombstoneEl : null,
            focus: true,
          });
          removeDeletedChunkRecord(rec);
          return restored;
        },
      };
      undoBtn.addEventListener('click', (ev) => {
        ev.preventDefault();
        ev.stopPropagation();
        rec.restore();
      });
      dismissBtn.addEventListener('click', (ev) => {
        ev.preventDefault();
        ev.stopPropagation();
        removeDeletedChunkRecord(rec);
      });
      deletedChunkRecords.push(rec);
    } else if (savedSource.trim().length > 0) {
      const rec = {
        source: savedSource,
        fallbackIndex: idx,
        tombstoneEl: null,
        undoBtn: null,
        restore: () => {
          if (isEngineBusy()) return null;
          const restoreIdx = Math.max(0, Math.min(interactionChunks.length, idx));
          const restored = insertInteractionChunk(savedSource, restoreIdx, { focus: true });
          removeDeletedChunkRecord(rec);
          return restored;
        },
      };
      deletedChunkRecords.push(rec);
    }

    if (chunk.railEl && chunk.railEl.parentNode) {
      chunk.railEl.parentNode.removeChild(chunk.railEl);
    }
    interactionChunks.splice(idx, 1);
    for (let j = idx; j < interactionChunks.length; j++) {
      interactionChunks[j].dirty = true;
      setChunkResultStale(interactionChunks[j], true);
      setChunkRail(interactionChunks[j], 'stale');
    }
    notifyQuiescenceSubscribers();
    return true;
  }

  function makeEditableInteractionCM(mountEl, initialText, ownerChunk) {
    let cm = null;
    if (window.CPO && typeof window.CPO.makeEditor === 'function' && window.$) {
      const ed = window.CPO.makeEditor(window.$(mountEl), {
        simpleEditor: true,
        runButton: false,
        initial: initialText,
        cmOptions: { viewportMargin: Infinity, scrollPastEnd: false },
        run: () => {
          if (!isEngineBusy()) runRepartee(false);
        },
      });
      cm = ed && ed.cm ? ed.cm : null;
    }
    if (!cm) {
      cm = window.CodeMirror(mountEl, {
        mode: 'pyret',
        lineNumbers: false,
        indentUnit: 2,
        viewportMargin: Infinity,
        scrollPastEnd: false,
        value: initialText,
      });
    }
    if (typeof cm.setOption === 'function') {
      cm.setOption('scrollPastEnd', false);
    }
    const existingKeys = (typeof cm.getOption === 'function' && cm.getOption('extraKeys')) || {};
    const mergedKeys = Object.assign({}, existingKeys, {
      'Ctrl-Enter': () => {
        if (!isEngineBusy()) runRepartee(false);
      },
      'Cmd-Enter': () => {
        if (!isEngineBusy()) runRepartee(false);
      },
      'Shift-Enter': () => {
        if (!isEngineBusy()) runRepartee(false);
      },
      'Alt-Enter': () => {
        if (isEngineBusy() || !ownerChunk) return;
        const curIdx = interactionChunks.indexOf(ownerChunk);
        const at = curIdx >= 0 ? curIdx + 1 : interactionChunks.length;
        insertInteractionChunk('', at, { focus: true });
      },
    });
    if (typeof cm.setOption === 'function') {
      cm.setOption(
        'extraKeys',
        window.CodeMirror && typeof window.CodeMirror.normalizeKeyMap === 'function'
          ? window.CodeMirror.normalizeKeyMap(mergedKeys)
          : mergedKeys
      );
    }
    installPasteAutoCorrect(cm);
    return cm;
  }

  function insertInteractionChunk(initialText, insertAtIndex, opts) {
    document.body.classList.remove('hideInteractions');
    const text = String(initialText || '');
    const targetIdx =
      typeof insertAtIndex === 'number'
        ? Math.max(0, Math.min(interactionChunks.length, Math.trunc(insertAtIndex)))
        : interactionChunks.length;
    const num = ++reparteeSeq;
    const id = 'chunk://' + num;
    const uri = 'interactions-' + num;
    const chunk = makeChunkModel(id, 'interaction', uri);

    const wrap = document.createElement('div');
    wrap.className = 'echo-container';
    const echo = document.createElement('span');
    echo.className = 'repl-echo rpt-entry';
    const sign = document.createElement('span');
    sign.className = 'repl-prompt-sign';
    sign.setAttribute('aria-hidden', 'true');
    sign.setAttribute('aria-label', 'REPL prompt');
    const cmMount = document.createElement('span');
    cmMount.className = 'rpt-echo-cm';

    const actions = document.createElement('span');
    actions.className = 'rpt-actions';

    const insAboveBtn = document.createElement('button');
    insAboveBtn.type = 'button';
    insAboveBtn.className = 'rpt-action-btn rpt-insert-above';
    insAboveBtn.title = 'Insert interaction chunk above';
    insAboveBtn.setAttribute('aria-label', 'Insert interaction above');
    insAboveBtn.textContent = '+↑';
    insAboveBtn.addEventListener('click', (ev) => {
      ev.preventDefault();
      ev.stopPropagation();
      if (isEngineBusy()) return;
      const curIdx = interactionChunks.indexOf(chunk);
      insertInteractionChunk('', curIdx >= 0 ? curIdx : 0, { focus: true });
    });

    const insBelowBtn = document.createElement('button');
    insBelowBtn.type = 'button';
    insBelowBtn.className = 'rpt-action-btn rpt-insert-below';
    insBelowBtn.title = 'Insert interaction chunk below (Alt+Enter)';
    insBelowBtn.setAttribute('aria-label', 'Insert interaction below');
    insBelowBtn.textContent = '+↓';
    insBelowBtn.addEventListener('click', (ev) => {
      ev.preventDefault();
      ev.stopPropagation();
      if (isEngineBusy()) return;
      const curIdx = interactionChunks.indexOf(chunk);
      insertInteractionChunk('', curIdx >= 0 ? curIdx + 1 : interactionChunks.length, { focus: true });
    });

    const delBtn = document.createElement('button');
    delBtn.type = 'button';
    delBtn.className = 'rpt-action-btn rpt-delete';
    delBtn.title = 'Remove this interaction';
    delBtn.setAttribute('aria-label', 'Delete this interaction');
    delBtn.textContent = '×';
    delBtn.addEventListener('click', (ev) => {
      ev.preventDefault();
      ev.stopPropagation();
      deleteInteractionChunk(chunk);
    });

    actions.appendChild(insAboveBtn);
    actions.appendChild(insBelowBtn);
    actions.appendChild(delBtn);

    echo.appendChild(sign);
    echo.appendChild(cmMount);
    echo.appendChild(actions);

    const errorEl = document.createElement('div');
    errorEl.className = 'rpt-error-slot rpt-interaction-error';
    const liveEl = document.createElement('div');
    liveEl.className = 'rpt-live-stream rpt-interaction-error';
    const resultEl = document.createElement('div');
    resultEl.className = 'rpt-interaction-result';
    const statusNoteEl = document.createElement('div');
    statusNoteEl.className = 'rpt-stale-notice';
    statusNoteEl.style.display = 'none';
    const outputBodyEl = document.createElement('div');
    outputBodyEl.className = 'rpt-output-body';
    resultEl.appendChild(statusNoteEl);
    resultEl.appendChild(outputBodyEl);
    wrap.appendChild(echo);
    wrap.appendChild(errorEl);
    wrap.appendChild(liveEl);
    wrap.appendChild(resultEl);

    if (outputEl) {
      const explicitBefore = opts && opts.beforeNode && opts.beforeNode.parentNode === outputEl ? opts.beforeNode : null;
      if (explicitBefore) {
        outputEl.insertBefore(wrap, explicitBefore);
      } else if (
        targetIdx < interactionChunks.length &&
        interactionChunks[targetIdx].railEl &&
        interactionChunks[targetIdx].railEl.parentNode === outputEl
      ) {
        outputEl.insertBefore(wrap, interactionChunks[targetIdx].railEl);
      } else {
        outputEl.appendChild(wrap);
      }
    }

    chunk.el = echo;
    chunk.errorEl = errorEl;
    chunk.liveEl = liveEl;
    chunk.resultEl = resultEl;
    chunk.statusNoteEl = statusNoteEl;
    chunk.outputBodyEl = outputBodyEl;
    chunk.railEl = wrap;
    chunk.insertAboveBtn = insAboveBtn;
    chunk.insertBelowBtn = insBelowBtn;
    chunk.deleteBtn = delBtn;
    setChunkVisualState(chunk, 'edited');

    const cm = makeEditableInteractionCM(cmMount, text, chunk);
    if (cm.getValue() !== text) {
      cm.setValue(text);
    }
    cm.on('change', () => onChunkEditorChange(chunk));
    chunk.cm = cm;
    reparteeChunkCMByUri.set(uri, cm);
    interactionChunks.splice(targetIdx, 0, chunk);
    for (let j = targetIdx + 1; j < interactionChunks.length; j++) {
      interactionChunks[j].dirty = true;
      setChunkResultStale(interactionChunks[j], true);
      setChunkRail(interactionChunks[j], 'stale');
    }
    notifyQuiescenceSubscribers();
    const shouldFocus = Boolean(opts && opts.focus);
    setTimeout(() => {
      try {
        cm.refresh();
        if (shouldFocus) {
          cm.focus();
        }
      } catch (_e) {}
    }, 0);
    if (shouldFocus) {
      try { cm.focus(); } catch (_e) {}
    }
    return chunk;
  }

  function addInteractionChunk(initialText) {
    return insertInteractionChunk(initialText, interactionChunks.length);
  }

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
    if (stopLi) stopLi.toggleClass('disabled', !running);
    if (runButton && runButton[0]) runButton[0].disabled = Boolean(running);
    if (runDropdown && runDropdown[0]) runDropdown[0].disabled = Boolean(running);
    if (replContainerEl) replContainerEl.classList.toggle('rpt-busy', Boolean(running));
    for (const c of interactionChunks) {
      if (c.insertAboveBtn) c.insertAboveBtn.disabled = Boolean(running);
      if (c.insertBelowBtn) c.insertBelowBtn.disabled = Boolean(running);
      if (c.deleteBtn) c.deleteBtn.disabled = Boolean(running);
    }
    for (const rec of deletedChunkRecords) {
      if (rec.undoBtn) rec.undoBtn.disabled = Boolean(running);
    }
    if (promptAddBtn) promptAddBtn.disabled = Boolean(running);
    if (spinnerTimer !== null) {
      clearTimeout(spinnerTimer);
      spinnerTimer = null;
    }
    if (running) {
      if (runButton && savedRunButtonHtml === null) {
        spinnerTimer = setTimeout(() => {
          spinnerTimer = null;
          if (!isRunningState || !runButton) return;
          savedRunButtonHtml = runButton.html();
          runButton.empty();
          const spinImg = document.createElement('img');
          spinImg.src = appBaseUrl + '/img/pyret-spin.gif';
          spinImg.width = 22;
          spinImg.style.verticalAlign = 'middle';
          spinImg.style.marginRight = '6px';
          const lbl = document.createElement('span');
          lbl.textContent = 'Running...';
          runButton[0].appendChild(spinImg);
          runButton[0].appendChild(lbl);
        }, 150);
      }
    } else if (runButton && savedRunButtonHtml !== null) {
      runButton.html(savedRunButtonHtml);
      savedRunButtonHtml = null;
    }
    if (promptContainer) {
      promptContainer.style.display = running ? 'none' : '';
    }
    notifyQuiescenceSubscribers();
  }

  function stopCurrentRun() {
    const wasLoading = Boolean(activeLoadAbort);
    if (wasLoading) {
      activeRunId++;
      const ctrl = activeLoadAbort;
      activeLoadAbort = null;
      try { ctrl.abort(); } catch (_e) {}
    }
    reparteeRunner.stop();
    if (activeRuntime && typeof activeRuntime.breakAll === 'function') {
      activeRuntime.breakAll();
    }
  }

  async function startReactorCardInteraction(rt, reactorVal, errMountEl) {
    if (isEngineBusy()) return;
    if (rt !== reparteeRunner.getRuntime()) return;
    if (errMountEl) errMountEl.innerHTML = '';
    isInteractingReactor = true;
    activeRuntime = rt;
    setRunningUI(true);
    try {
      await rt.evalReactorInteractAsync(reactorVal);
    } catch (err) {
      const isBreak = Boolean(
        err &&
          (err.name === 'AbortError' ||
            err.isUserBreak === true ||
            err.tag === 'user-break' ||
            String(err.message || '') === 'Program stopped by user')
      );
      if (!isBreak && errMountEl) {
        const msg = extractErrorMessage(err);
        errMountEl.style.display = 'block';
        errMountEl.appendChild(
          renderErrorsDOM([msg], err, lastAcceptedDefsSrc, buildCombinedSourcesMap())
        );
      }
    } finally {
      isInteractingReactor = false;
      setRunningUI(false);
      promptCM.refresh();
    }
  }

  async function renderReactorCardDOM(rt, val, active, cycleState) {
    const card = document.createElement('div');
    card.className = 'rpt-reactor-card replOutput';

    const rawTitle =
      val && Array.isArray(val.fields) && typeof val.fields[10] === 'string' && val.fields[10].trim() !== ''
        ? val.fields[10]
        : 'pyret-reactor';

    const header = document.createElement('div');
    header.className = 'rpt-reactor-header';
    const titleWrap = document.createElement('div');
    titleWrap.className = 'rpt-reactor-title-wrap';
    const badge = document.createElement('span');
    badge.className = 'rpt-reactor-badge';
    badge.textContent = 'Reactor';
    const titleSpan = document.createElement('span');
    titleSpan.className = 'rpt-reactor-title';
    titleSpan.textContent = rawTitle;
    titleWrap.appendChild(badge);
    titleWrap.appendChild(titleSpan);

    const interactBtn = document.createElement('button');
    interactBtn.type = 'button';
    interactBtn.className = 'rpt-reactor-interact-btn';
    interactBtn.textContent = '▶ Interact';

    header.appendChild(titleWrap);
    header.appendChild(interactBtn);
    card.appendChild(header);

    const previewBox = document.createElement('div');
    previewBox.className = 'rpt-reactor-preview';
    card.appendChild(previewBox);

    const errMount = document.createElement('div');
    errMount.className = 'rpt-reactor-error';
    errMount.style.display = 'none';
    card.appendChild(errMount);

    try {
      const previewVal =
        typeof rt.evalReactorPreviewAsync === 'function'
          ? await rt.evalReactorPreviewAsync(val)
          : undefined;
      if (previewVal !== undefined && rt.isImageVal && rt.isImageVal(previewVal)) {
        const dims = rt.getImageDims ? rt.getImageDims(previewVal) : { w: 1, h: 1 };
        const realW = Math.max(1, Math.ceil(dims.w || 1));
        const realH = Math.max(1, Math.ceil(dims.h || 1));
        const previewCanvas = document.createElement('canvas');
        previewCanvas.className = 'pyret-image-canvas rpt-reactor-preview-clickable';
        rt.renderImageOnCanvas(previewVal, previewCanvas);
        if (realW > 360 || realH > 260) {
          const scale = Math.min(360 / realW, 260 / realH, 1);
          previewCanvas.style.width = Math.max(1, Math.round(realW * scale)) + 'px';
          previewCanvas.style.height = Math.max(1, Math.round(realH * scale)) + 'px';
        }
        previewCanvas.addEventListener('click', (ev) => {
          if (interactBtn.disabled) return;
          ev.preventDefault();
          ev.stopPropagation();
          startReactorCardInteraction(rt, val, errMount);
        });
        previewBox.appendChild(previewCanvas);
      } else if (
        previewVal &&
        rt.isTupleVal &&
        rt.isTupleVal(previewVal) &&
        previewVal.elems.length === 2 &&
        previewVal.elems[0] === '__pyret_raw_state__'
      ) {
        const stateWrap = document.createElement('div');
        stateWrap.className = 'rpt-reactor-preview-clickable';
        stateWrap.appendChild(await renderValueOutputSpan(rt, previewVal.elems[1], active, cycleState));
        stateWrap.addEventListener('click', (ev) => {
          if (interactBtn.disabled) return;
          ev.preventDefault();
          ev.stopPropagation();
          startReactorCardInteraction(rt, val, errMount);
        });
        previewBox.appendChild(stateWrap);
      }
    } catch (_previewErr) {}

    const syncState = () => {
      if (card.isConnected === false && card.parentNode === null && !isEngineBusy()) {
        return false;
      }
      const busy = isEngineBusy();
      const sameRt = rt === reparteeRunner.getRuntime();
      const stale = Boolean(card.closest && card.closest('.rpt-stale'));
      const activeReady = !busy && sameRt && !stale;
      interactBtn.disabled = !activeReady;
      card.setAttribute('data-quiescent', activeReady ? 'true' : 'false');
      if (busy) {
        interactBtn.title = 'Wait for current run to finish';
      } else if (!sameRt || stale) {
        interactBtn.title = 'Re-run stale entry before starting reactor';
      } else {
        interactBtn.title = 'Start interactive reactor (interact)';
      }
      return true;
    };
    quiescenceSubscribers.add(syncState);
    syncState();

    interactBtn.addEventListener('click', (ev) => {
      ev.preventDefault();
      ev.stopPropagation();
      if (interactBtn.disabled) return;
      startReactorCardInteraction(rt, val, errMount);
    });

    return card;
  }

  function computeReparteeStartIndex() {
    const all = getRosterChunks();
    let start = all.length;
    for (let i = 0; i < all.length; i++) {
      if (all[i].dirty || !all[i].ran) {
        start = i;
        break;
      }
    }
    while (start > 0 && !reparteeRunner.hasEndState(all[start - 1].id)) {
      start--;
    }
    return start;
  }

  function clearNode(node) {
    if (!node) return;
    while (node.firstChild) {
      node.removeChild(node.firstChild);
    }
  }

  function scrollReplBottom() {
    if (replContainerEl) {
      replContainerEl.scrollTop = replContainerEl.scrollHeight;
    }
  }

  async function runRepartee(forceFromTop, runOpts) {
    document.body.classList.remove('hideInteractions');
    if (isEngineBusy()) {
      return { ok: false, errors: ['Busy'] };
    }

    const followBottom = Boolean(runOpts && runOpts.followBottom);
    const focusPromptAtEnd = Boolean(runOpts && runOpts.focusPrompt);
    const savedScrollTop = replContainerEl ? replContainerEl.scrollTop : 0;
    const maybeScroll = () => {
      if (followBottom) {
        scrollReplBottom();
      } else if (replContainerEl) {
        replContainerEl.scrollTop = savedScrollTop;
      }
    };

    const defsCM = getDefinitionsCM();
    defsChunk.cm = defsCM;
    const curDefsSrc = defsCM ? defsCM.getValue() : (runOpts && typeof runOpts.overrideDefsSrc === 'string' ? runOpts.overrideDefsSrc : '');
    if (curDefsSrc !== defsChunk.lastRunSource) {
      defsChunk.dirty = true;
    }

    const all = getRosterChunks();
    let startIndex = forceFromTop ? 0 : computeReparteeStartIndex();
    if (startIndex >= all.length) {
      return { ok: true };
    }

    if (startIndex === 0) {
      clearPreviousRunHighlights();
      activeReactorHistory = [];
      activeExtraSources = Object.create(null);
      activeExtraCsvResources = Object.create(null);
      activePrefetchState = { usedHostFs: false };
    } else {
      clearActiveHighlightMarks();
    }

    const myRunId = ++activeRunId;
    const shareUrl = startIndex === 0 ? detectCurrentShareUrl() : (lastAcceptedShareUrl || detectCurrentShareUrl());
    lastAcceptedShareUrl = shareUrl;
    defsChunk.uri = shareUrl || 'definitions';
    const prefetchBase = shareUrl && shareUrl.includes('/') ? shareUrl.slice(0, shareUrl.lastIndexOf('/')) : '';

    for (let k = startIndex; k < all.length; k++) {
      const ck = all[k];
      clearNode(ck.errorEl);
      clearNode(ck.liveEl);
      setChunkVisualState(ck, 'running', 'Running…');
      if (ck.hasRenderedOutput) {
        setChunkResultStale(ck, true, 'Re-evaluating — showing previous output until new result is ready');
        setChunkStatusNotice(
          ck,
          'is-updating',
          'Updating…',
          'Re-evaluating — showing previous output until new result is ready'
        );
      } else {
        setChunkResultStale(ck, false);
        if (ck.kind === 'interaction') {
          setChunkStatusNotice(ck, 'rpt-pending replOutput', 'running…', 'Running…');
        } else {
          setChunkStatusNotice(ck, null, '', '');
        }
      }
    }
    syncDefsVisibility();

    const loadAbort = typeof AbortController === 'function' ? new AbortController() : null;
    activeLoadAbort = loadAbort;
    setRunningUI(true);

    const chunkStreamState = new Map();
    function ensureChunkStreamContainer(chunkModel) {
      let st = chunkStreamState.get(chunkModel.id);
      if (!st) {
        clearNode(chunkModel.liveEl);
        st = { chain: Promise.resolve(), streamedTop: false, hadStreamOutput: false };
        chunkStreamState.set(chunkModel.id, st);
      }
      return st;
    }

    try {
      await initBundledLeanWasm();
      const effBaseDir = await resolveEffectiveBaseDir(shareUrl, activePrefetchState.usedHostFs);
      const rosterDescriptors = all.map((c, idx) => ({
        id: c.id,
        kind: c.kind,
        uri: c.uri,
        source:
          idx === 0
            ? curDefsSrc
            : c.cm
            ? c.cm.getValue()
            : '',
      }));

      const checkDefs = !runOpts || runOpts.check !== false;
      let lastExecutedOutcome = { ok: true };

      for await (const step of reparteeRunner.rerunStream(rosterDescriptors, startIndex, {
        baseDir: effBaseDir,
        urlFileMode: window.URL_FILE_MODE || 'all-remote',
        modules: activeExtraSources,
        resources: activeExtraCsvResources,
        checkDefinitions: checkDefs,
        checkInteractions: true,
        emitTopLevelOutputs: true,
        beforeChunkCompile: async (desc, idx) => {
          if (myRunId !== activeRunId) return;
          if (!desc.source.trim()) return;
          if (idx > 0 && staticPyret.parseStaticReparteeTypeQuery(desc.source) !== null) return;
          await prefetchImportsFromRpc(
            desc.source,
            prefetchBase,
            new Set(),
            '.',
            loadAbort ? loadAbort.signal : null,
            desc.uri || desc.id,
            activeExtraSources,
            activeExtraCsvResources,
            activePrefetchState
          );
        },
        createCustomRuntime: (delegated) => {
          let rtRef = null;
          const created = runtimePkg.createStaticRuntime(jsnums, {
            stdout: delegated.stdout,
            outputContainer: outputEl,
            reactorHistory: activeReactorHistory,
            onTopOutput: (v) => delegated.onTopOutput(v),
            onDisplay: (v) => delegated.onDisplay(v),
            onSpy: (msg, items) => delegated.onSpy(msg, items),
          });
          rtRef = created;
          activeRuntime = created;
          window.THE_RUNTIME = created;
          void rtRef;
          return created;
        },
        onStdout: (desc, idx, text) => {
          if (myRunId !== activeRunId) return;
          const chunkModel = all[idx];
          if (!chunkModel || !chunkModel.liveEl) return;
          const st = ensureChunkStreamContainer(chunkModel);
          st.hadStreamOutput = true;
          const pre = document.createElement('pre');
          pre.className = 'replPrint replTextOutput';
          pre.textContent = text;
          if (chunkModel.kind === 'definitions') {
            chunkModel.liveEl.appendChild(pre);
            syncDefsVisibility();
          } else {
            const wrap = document.createElement('div');
            wrap.className = 'trace';
            wrap.appendChild(pre);
            chunkModel.liveEl.appendChild(wrap);
          }
          maybeScroll();
        },
        onTopOutput: (desc, idx, rtInst, val) => {
          if (myRunId !== activeRunId || !rtInst) return;
          const chunkModel = all[idx];
          if (!chunkModel || !chunkModel.liveEl) return;
          const st = ensureChunkStreamContainer(chunkModel);
          st.streamedTop = true;
          st.hadStreamOutput = true;
          const slot = document.createElement('div');
          slot.className = 'trace';
          chunkModel.liveEl.appendChild(slot);
          if (chunkModel.kind === 'definitions') syncDefsVisibility();
          const p = renderValueOutputSpan(rtInst, val).then((valSpan) => {
            if (myRunId !== activeRunId) return;
            slot.appendChild(valSpan);
            maybeScroll();
          });
          st.chain = st.chain.then(() => p).catch(() => {});
          return p;
        },
        onDisplay: (desc, idx, rtInst, val) => {
          if (myRunId !== activeRunId || !rtInst) return;
          const chunkModel = all[idx];
          if (!chunkModel || !chunkModel.liveEl) return;
          const st = ensureChunkStreamContainer(chunkModel);
          st.hadStreamOutput = true;
          const slot = document.createElement('div');
          slot.className = 'trace';
          chunkModel.liveEl.appendChild(slot);
          if (chunkModel.kind === 'definitions') syncDefsVisibility();
          const p = renderValueOutputSpan(rtInst, val).then((valSpan) => {
            if (myRunId !== activeRunId) return;
            slot.appendChild(valSpan);
            maybeScroll();
          });
          st.chain = st.chain.then(() => p).catch(() => {});
          return p;
        },
        onSpy: (desc, idx, rtInst, spyMsg, items) => {
          if (myRunId !== activeRunId || !rtInst) return;
          const chunkModel = all[idx];
          if (!chunkModel || !chunkModel.liveEl) return;
          const st = ensureChunkStreamContainer(chunkModel);
          st.hadStreamOutput = true;
          const slot = document.createElement('div');
          chunkModel.liveEl.appendChild(slot);
          if (chunkModel.kind === 'definitions') syncDefsVisibility();
          const p = renderSpyBlockDOM(rtInst, spyMsg, items).then((spyDom) => {
            if (myRunId !== activeRunId) return;
            if (slot.parentNode) slot.parentNode.replaceChild(spyDom, slot);
            maybeScroll();
          });
          st.chain = st.chain.then(() => p).catch(() => {});
          return p;
        },
      })) {
        const chunkModel = all[step.index];
        const entry = step.entry;
        const st = chunkStreamState.get(chunkModel.id);
        if (st) {
          await st.chain;
        }

        if (entry.tag === 'prefix-skipped') {
          continue;
        }

        if (entry.tag === 'not-reached') {
          clearNode(chunkModel.errorEl);
          clearNode(chunkModel.liveEl);
          const nrTooltip = 'not reached — an earlier entry stopped the run';
          setChunkVisualState(chunkModel, 'stale', nrTooltip);
          if (chunkModel.hasRenderedOutput) {
            setChunkResultStale(
              chunkModel,
              true,
              'Stale output from an earlier run — not reached because an earlier entry stopped the run'
            );
            setChunkStatusNotice(
              chunkModel,
              'is-notreached',
              'Stale — not reached (an earlier entry stopped the run)',
              'This output was rendered by an earlier run. Re-evaluation stopped at an earlier entry.'
            );
          } else {
            setChunkResultStale(chunkModel, false);
            if (chunkModel.kind === 'interaction') {
              setChunkStatusNotice(chunkModel, 'rpt-notreached replOutput', nrTooltip, nrTooltip);
            } else {
              setChunkStatusNotice(chunkModel, null, '', '');
            }
          }
          if (chunkModel.kind === 'definitions') syncDefsVisibility();
          continue;
        }

        if (entry.tag === 'type-query') {
          clearNode(chunkModel.errorEl);
          clearNode(chunkModel.liveEl);
          const nextFrag = document.createDocumentFragment();
          if (entry.queryKind === 'usage') {
            const hintWrap = document.createElement('div');
            hintWrap.className = 'trace repl-type-query-output';
            const hintPre = document.createElement('pre');
            hintPre.className = 'replPrint replTextOutput';
            hintPre.textContent = entry.formatted;
            hintWrap.appendChild(hintPre);
            nextFrag.appendChild(hintWrap);
          } else {
            const displayCode =
              entry.queryKind === 'type'
                ? entry.multilineFormatted
                : ':: ' + entry.multilineFormatted;
            const typeWrap = document.createElement('div');
            typeWrap.className = 'trace repl-type-query-output';
            typeWrap.style.borderLeft = '3px solid #3b82f6';
            typeWrap.style.paddingLeft = '6px';
            typeWrap.style.margin = '2px 0';
            typeWrap.appendChild(makeSyntaxHighlightedCMBlock(displayCode));
            nextFrag.appendChild(typeWrap);
          }
          if (chunkModel.outputBodyEl) {
            clearNode(chunkModel.outputBodyEl);
            chunkModel.outputBodyEl.appendChild(nextFrag);
          }
          chunkModel.hasRenderedOutput = true;
          setChunkStatusNotice(chunkModel, null, '', '');
          setChunkResultStale(chunkModel, false);
          setChunkVisualState(chunkModel, 'clean', 'Up to date');
          chunkModel.dirty = false;
          chunkModel.ran = true;
          chunkModel.lastRunSource = rosterDescriptors[step.index].source;
          const tqOut = {
            ok: true,
            isTypeQuery: true,
            kind: entry.queryKind,
            typeText: entry.formatted,
            multilineTypeText: entry.multilineFormatted,
          };
          chunkModel.lastOutcome = tqOut;
          lastExecutedOutcome = tqOut;
          continue;
        }

        if (entry.tag === 'compile-error' || entry.tag === 'run-error') {
          clearNode(chunkModel.errorEl);
          setChunkVisualState(chunkModel, 'error', 'Run failed');
          chunkModel.ran = false;
          const isBreak = entry.tag === 'run-error' && Boolean(entry.isUserBreak);
          const msg = isBreak ? 'Program stopped by user' : extractErrorMessage(entry.error || entry.message);
          if (chunkModel.errorEl) {
            const errDom = renderErrorsDOM(
              [msg],
              isBreak ? null : entry.error,
              curDefsSrc,
              buildCombinedSourcesMap(),
              chunkModel.kind === 'interaction' ? rosterDescriptors[step.index].source : undefined
            );
            chunkModel.errorEl.appendChild(errDom);
          }
          if (chunkModel.hasRenderedOutput) {
            setChunkResultStale(
              chunkModel,
              true,
              'Stale output from an earlier run — the latest rerun of this entry failed'
            );
            setChunkStatusNotice(
              chunkModel,
              'is-failed',
              'Previous output (stale — latest run failed)',
              'This output was rendered by an earlier run before the error above.'
            );
          } else {
            setChunkResultStale(chunkModel, false);
            setChunkStatusNotice(chunkModel, null, '', '');
          }
          if (chunkModel.kind === 'definitions') syncDefsVisibility();
          const errOut = { ok: false, errors: [msg] };
          chunkModel.lastOutcome = errOut;
          lastExecutedOutcome = errOut;
          maybeScroll();
          continue;
        }

        if (entry.tag === 'run-success') {
          clearNode(chunkModel.errorEl);
          const nextFrag = document.createDocumentFragment();
          if (chunkModel.liveEl) {
            while (chunkModel.liveEl.firstChild) {
              nextFrag.appendChild(chunkModel.liveEl.firstChild);
            }
          }
          let visibleCount = nextFrag.childNodes.length;

          if (chunkModel.kind === 'definitions') {
            if (!(st && st.streamedTop)) {
              for (let ti = 0; ti < entry.topOutputs.length; ti++) {
                const valSpan = await renderValueOutputSpan(entry.runtime, entry.topOutputs[ti]);
                const wrap = document.createElement('div');
                wrap.className = 'trace';
                wrap.appendChild(valSpan);
                nextFrag.appendChild(wrap);
                visibleCount++;
              }
            }
            if (checkDefs && (entry.checkSummary || entry.hasCheckLog)) {
              const summary = entry.checkSummary || { total: 0, passed: 0, failed: 0, blocks: [] };
              const chkDom = await renderCheckSummaryDOM(
                entry.runtime,
                summary,
                curDefsSrc,
                buildCombinedSourcesMap()
              );
              nextFrag.appendChild(chkDom);
              visibleCount++;
            } else {
              const doneMarker = document.createElement('span');
              doneMarker.className = 'check-results-done-rendering';
              nextFrag.appendChild(doneMarker);
            }
          } else {
            for (const dv of entry.definedValues) {
              const row = document.createElement('div');
              row.className = 'rpt-output cm-s-default';
              const nameSpan = document.createElement('span');
              nameSpan.className = 'rpt-name';
              nameSpan.textContent = dv.name;
              const eqSpan = document.createElement('span');
              eqSpan.className = 'rpt-eq';
              eqSpan.textContent = ' = ';
              const valWrap = document.createElement('span');
              valWrap.className = 'rpt-value';
              valWrap.appendChild(await renderValueOutputSpan(entry.runtime, dv.value));
              row.appendChild(nameSpan);
              row.appendChild(eqSpan);
              row.appendChild(valWrap);
              nextFrag.appendChild(row);
              visibleCount++;
            }
            if (entry.hasAnswer) {
              const wrap = document.createElement('div');
              wrap.className = 'trace rpt-output cm-s-default';
              wrap.appendChild(await renderValueOutputSpan(entry.runtime, entry.rawValue));
              nextFrag.appendChild(wrap);
              visibleCount++;
            }
            if (entry.checkSummary && entry.checkSummary.total > 0) {
              const chkDom = await renderCheckSummaryDOM(
                entry.runtime,
                entry.checkSummary,
                curDefsSrc,
                buildCombinedSourcesMap(),
                rosterDescriptors[step.index].source
              );
              nextFrag.appendChild(chkDom);
              visibleCount++;
            }
          }

          if (chunkModel.outputBodyEl) {
            clearNode(chunkModel.outputBodyEl);
            chunkModel.outputBodyEl.appendChild(nextFrag);
          }
          chunkModel.hasRenderedOutput = visibleCount > 0;
          setChunkStatusNotice(chunkModel, null, '', '');
          setChunkResultStale(chunkModel, false);
          setChunkVisualState(chunkModel, 'clean', 'Up to date');
          chunkModel.dirty = false;
          chunkModel.ran = true;
          chunkModel.lastRunSource = rosterDescriptors[step.index].source;
          if (step.index === 0) {
            lastAcceptedDefsSrc = curDefsSrc;
          }
          activeRuntime = entry.runtime;
          window.THE_RUNTIME = entry.runtime;
          if (chunkModel.kind === 'definitions') syncDefsVisibility();

          const okOut = { ok: true, checkSummary: entry.checkSummary };
          chunkModel.lastOutcome = okOut;
          lastExecutedOutcome = okOut;
          maybeScroll();
        }
      }

      return lastExecutedOutcome;
    } catch (err) {
      const isAbort = Boolean(
        err && (err.name === 'AbortError' || err.isUserBreak === true || err.tag === 'user-break')
      );
      const msg = isAbort ? 'Program stopped by user' : extractErrorMessage(err);
      const targetEl = defsChunk.errorEl || outputEl;
      if (targetEl) {
        clearNode(targetEl);
        targetEl.appendChild(renderErrorsDOM([msg], isAbort ? null : err, curDefsSrc, buildCombinedSourcesMap()));
      }
      setChunkVisualState(defsChunk, 'error', 'Run failed');
      if (defsChunk.hasRenderedOutput) {
        setChunkResultStale(defsChunk, true, 'Stale output from an earlier run — latest run failed');
        setChunkStatusNotice(
          defsChunk,
          'is-failed',
          'Previous output (stale — latest run failed)',
          'This output was rendered by an earlier run before the error above.'
        );
      }
      for (let k = Math.max(1, startIndex); k < all.length; k++) {
        const ck = all[k];
        setChunkVisualState(ck, 'stale', 'not reached — an earlier entry stopped the run');
        if (ck.hasRenderedOutput) {
          setChunkResultStale(ck, true, 'Stale output — not reached because an earlier entry stopped the run');
          setChunkStatusNotice(
            ck,
            'is-notreached',
            'Stale — not reached (an earlier entry stopped the run)',
            'This output was rendered by an earlier run. Re-evaluation stopped at an earlier entry.'
          );
        }
      }
      syncDefsVisibility();
      return { ok: false, errors: [msg] };
    } finally {
      if (activeLoadAbort === loadAbort) activeLoadAbort = null;
      if (myRunId === activeRunId) {
        setRunningUI(false);
        promptCM.refresh();
        if (focusPromptAtEnd) {
          promptCM.focus();
          scrollReplBottom();
        } else if (replContainerEl) {
          replContainerEl.scrollTop = savedScrollTop;
        }
      }
    }
  }

  async function runDefinitionsProgrammatic(src, opts) {
    const defsCM = getDefinitionsCM();
    if (typeof src === 'string' && defsCM && defsCM.getValue() !== src) {
      defsCM.setValue(src);
    }
    clearAllInteractionChunks();
    clearNode(defsChunk.errorEl);
    clearNode(defsChunk.liveEl);
    clearNode(defsChunk.outputBodyEl);
    defsChunk.hasRenderedOutput = false;
    setChunkStatusNotice(defsChunk, null, '', '');
    setChunkResultStale(defsChunk, false);
    syncDefsVisibility();
    defsChunk.dirty = true;
    defsChunk.ran = false;
    return await runRepartee(true, Object.assign({ overrideDefsSrc: src }, opts));
  }

  async function runInteractionProgrammatic(src) {
    const chunk = addInteractionChunk(String(src || ''));
    const res = await runRepartee(false);
    return chunk.lastOutcome || res;
  }

  function refreshAllEditors() {
    promptCM.refresh();
    for (const c of interactionChunks) {
      if (c.cm) {
        try { c.cm.refresh(); } catch (_e) {}
      }
    }
  }

  const replWidget = {
    cm: promptCM,
    isRunning: () => isEngineBusy(),
    runCode: (src, opts) => runDefinitionsProgrammatic(src, opts),
    runner: (src) => runInteractionProgrammatic(src),
    stop: () => stopCurrentRun(),
    refresh: () => refreshAllEditors(),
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

  function doInteractiveToolbarRun(forceFromTop) {
    if (CPO.events && typeof CPO.events.triggerOnRun === 'function') {
      CPO.events.triggerOnRun();
    }
    const all = getRosterChunks();
    const nextStart = computeReparteeStartIndex();
    const shouldForceTop = Boolean(forceFromTop) || nextStart >= all.length;
    return runRepartee(shouldForceTop, { check: true });
  }

  window.RUN_CODE = CPO.RUN_CODE = async function(src) {
    return runDefinitionsProgrammatic(src, { check: true });
  };
  window.RUN_INTERACTION = CPO.RUN_INTERACTION = async function(src) {
    return runInteractionProgrammatic(src);
  };
  window.REPARTEE = CPO.repartee = {
    run: (forceTop) => runRepartee(Boolean(forceTop), { check: true }),
    addInteraction: (text, index) =>
      insertInteractionChunk(String(text || ''), typeof index === 'number' ? index : interactionChunks.length),
    insertInteraction: (index, text) => insertInteractionChunk(String(text || ''), index),
    deleteInteraction: (index) =>
      index >= 0 && index < interactionChunks.length
        ? deleteInteractionChunk(interactionChunks[index])
        : false,
    undoDelete: () => undoLastDeletedInteraction(),
    canUndoDelete: () => deletedChunkRecords.length > 0,
    clearInteractions: () => clearAllInteractionChunks(),
    getInteractions: () =>
      interactionChunks.map((c) => ({
        id: c.id,
        uri: c.uri,
        source: c.cm ? c.cm.getValue() : '',
        dirty: c.dirty,
        ran: c.ran,
        state: c.railEl ? c.railEl.getAttribute('data-rpt-state') : null,
        stale: Boolean(
          c.resultEl &&
            (c.resultEl.classList.contains('rpt-stale') || c.resultEl.getAttribute('data-rpt-stale') === 'true')
        ),
        hasRenderedOutput: Boolean(c.hasRenderedOutput),
        staleNotice:
          c.statusNoteEl && c.statusNoteEl.style.display !== 'none' ? c.statusNoteEl.textContent : null,
      })),
    isQuiescent: () => !isEngineBusy(),
    runner: reparteeRunner,
  };

  function finishBoot() {
    const defsCM = getDefinitionsCM();
    if (defsCM) {
      defsChunk.cm = defsCM;
      defsCM.on('change', () => onChunkEditorChange(defsChunk));
      installPasteAutoCorrect(defsCM);
      const curKeys = (typeof defsCM.getOption === 'function' && defsCM.getOption('extraKeys')) || {};
      const nextKeys = Object.assign({}, curKeys, {
        'Shift-Enter': () => {
          doInteractiveToolbarRun(false);
        },
        'Shift-Ctrl-Enter': () => {
          doInteractiveToolbarRun(true);
        },
        'Ctrl-Enter': () => {
          doInteractiveToolbarRun(false);
        },
        'Cmd-Enter': () => {
          doInteractiveToolbarRun(false);
        },
      });
      if (typeof defsCM.setOption === 'function') {
        defsCM.setOption('extraKeys', nextKeys);
      }
    }

    if (window.$) {
      const $ = window.$;
      $('#select-run').on('click', function() {
        if (runButton) {
          savedRunButtonHtml = null;
          runButton.text('Run');
        }
        doInteractiveToolbarRun(true);
        $('#runDropdown').attr('aria-expanded', 'false');
        $('#run-dropdown-content').attr('aria-hidden', 'true').hide();
      });
      $('#select-tc-run').on('click', function() {
        if (runButton) {
          savedRunButtonHtml = null;
          runButton.text('Run');
        }
        doInteractiveToolbarRun(true);
        $('#runDropdown').attr('aria-expanded', 'false');
        $('#run-dropdown-content').attr('aria-hidden', 'true').hide();
      });
      if (runButton) {
        runButton.on('click', function(ev) {
          doInteractiveToolbarRun(Boolean(ev && ev.shiftKey));
        });
        if (runButton[0]) runButton[0].disabled = false;
      }
      if (runDropdown && runDropdown[0]) runDropdown[0].disabled = false;
      if (stopLi) stopLi.addClass('disabled');

      $(window).on('keyup', function(e) {
        if (e.keyCode === 27) {
          $('#help-keys').fadeOut(300);
        }
      });

      $('#doc-close').on('click', function(e) {
        $('#doc-containment').toggle();
        e.stopImmediatePropagation();
        e.preventDefault();
      });

      function updateFontSizeMenuText() {
        const sz = parseFloat($('#main').css('font-size'));
        if (!Number.isNaN(sz)) {
          $('#font-label').text('Font size: ' + Math.round(sz));
        }
      }
      function changeFont(e) {
        const fontSize = parseInt($('#main').css('font-size'), 10);
        if (Number.isNaN(fontSize)) return;
        if ($(e.target).is('#font-plus')) {
          if (fontSize < 32) $('#main').css('font-size', '+=2');
          else if (fontSize < 55) $('#main').css('font-size', '+=4');
        } else if ($(e.target).is('#font-minus')) {
          if (fontSize > 32) $('#main').css('font-size', '-=4');
          else if (fontSize > 10) $('#main').css('font-size', '-=2');
        }
        if (CPO.editor && typeof CPO.editor.refresh === 'function') CPO.editor.refresh();
        replWidget.refresh();
        updateFontSizeMenuText();
      }
      $('#font-plus').on('click', changeFont);
      $('#font-minus').on('click', changeFont);
      updateFontSizeMenuText();

      const themeSelectEl = document.getElementById('theme-select');
      if (themeSelectEl) {
        let curTheme = themeSelectEl.value || 'default';
        const themeSelect = $('#theme-select');
        const applyTheme = (theme) => {
          if (!theme) return;
          themeSelect.val(theme);
          $('body').removeClass(curTheme).addClass(theme);
          curTheme = theme;
        };
        if (window.localSettings && typeof window.localSettings.getItem === 'function') {
          const stored = window.localSettings.getItem('theme');
          if (stored) curTheme = stored;
        }
        applyTheme(curTheme);
        $('#theme').on('change', function(e) {
          applyTheme(e.target.value);
          if (window.localSettings && typeof window.localSettings.setItem === 'function') {
            window.localSettings.setItem('theme', curTheme);
          }
        });
        if (window.localSettings && typeof window.localSettings.change === 'function') {
          window.localSettings.change('theme', function(_, newTheme) {
            applyTheme(newTheme);
          });
        }
      }

      $('.notificationArea').on('click', function() {
        $('.notificationArea span').fadeOut(1000);
      });

      let editorEvenSplit = true;
      let rightResizePct = 50;
      let leftResizePct = 50;
      const setEditorSize = (leftPct, rightPct) => {
        $('#REPL').css('width', rightPct + '%');
        $('#REPL').css('left', leftPct + '%');
        $('.replMain').css('width', leftPct + '%');
        if (CPO.editor && typeof CPO.editor.refresh === 'function') CPO.editor.refresh();
        replWidget.refresh();
      };
      const toggleEditorSize = () => {
        if (editorEvenSplit) {
          editorEvenSplit = false;
          setEditorSize(leftResizePct, rightResizePct);
        } else {
          editorEvenSplit = true;
          setEditorSize('50', '50');
        }
      };

      if ($.fn && typeof $.fn.resizable === 'function' && $('#REPL').length && $('#handle').length) {
        const replHeight = $('#REPL').height();
        $('#REPL').resizable({
          maxHeight: replHeight,
          maxWidth: Math.max(200, window.innerWidth - 128),
          minHeight: replHeight,
          minWidth: 100,
          handles: { w: '#handle' },
        });
        $('#REPL').on('resize', function(_event, ui) {
          editorEvenSplit = false;
          const leftWidth = window.innerWidth - ui.size.width;
          $('.replMain').css('width', leftWidth + 'px');
          if (CPO.editor && typeof CPO.editor.refresh === 'function') CPO.editor.refresh();
          replWidget.refresh();
        });
        $('#REPL').on('resizestop', function(_event, ui) {
          rightResizePct = (ui.size.width / window.innerWidth) * 100;
          leftResizePct = 100 - rightResizePct;
          setEditorSize(leftResizePct, rightResizePct);
        });
        $(window).on('resize', function() {
          try {
            $('#REPL').resizable('option', 'maxWidth', Math.max(200, window.innerWidth - 128));
          } catch (_e) {}
        });
      }

      $('#ctrl-question').on('click', function() {
        $('#help-keys').fadeIn(100);
      });

      if (window.Mousetrap && typeof window.Mousetrap.bindGlobal === 'function') {
        if (!window.PYRET_IS_EMBEDDED && typeof CPO.save === 'function') {
          window.Mousetrap.bindGlobal('mod+s', function(e) {
            CPO.save();
            e.stopImmediatePropagation();
            e.preventDefault();
          });
        }
        window.Mousetrap.bindGlobal('ctrl+m', function(e) {
          toggleEditorSize();
          e.stopImmediatePropagation();
          e.preventDefault();
        });
        window.Mousetrap.bindGlobal(['ctrl+enter', 'mod+enter', 'f7'], function(e) {
          if (CPO.editor && CPO.editor.cm) {
            doEditorRun(CPO.editor.cm.getValue(), false);
          }
          if (typeof CPO.autoSave === 'function') CPO.autoSave();
          e.stopImmediatePropagation();
          e.preventDefault();
        });
        window.Mousetrap.bindGlobal('f8', function(e) {
          if (breakButtonEl) breakButtonEl.click();
          e.stopImmediatePropagation();
          e.preventDefault();
        });
        window.Mousetrap.bindGlobal('ctrl+shift+/', function(e) {
          $('#help-keys').fadeIn(100);
          e.stopImmediatePropagation();
          e.preventDefault();
        });
        if (typeof CPO.cycleFocus === 'function') {
          window.Mousetrap.bindGlobal('f6', function(e) {
            CPO.cycleFocus();
            e.stopImmediatePropagation();
            e.preventDefault();
          });
          window.Mousetrap.bindGlobal('shift+f6', function(e) {
            CPO.cycleFocus(true);
            e.stopImmediatePropagation();
            e.preventDefault();
          });
        }
      }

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

  initBundledLeanWasm().then(() => {
    try {
      staticPyret.compileStatic('use context starter2024\n0', {
        uri: '__warmup__',
        baseDir: '.',
        urlFileMode: window.URL_FILE_MODE || 'all-remote',
        checkMode: true,
        allowShadow: false,
        emitTopLevelOutputs: true,
        requireContextHeader: false,
      });
    } catch (_warmErr) {}
    finishBoot();
  }, (err) => {
    console.error('Failed to initialize bundled Lean WASM checker:', err);
    finishBoot();
  });
}

if (typeof module !== 'undefined' && module.exports) {
  module.exports = { bootStaticPyretCPO };
}
