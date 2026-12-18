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
  '.echo-container[data-rpt-state="recovered"]::before, .rpt-defs-output[data-rpt-state="recovered"]::before { background: repeating-linear-gradient(to bottom, #d97706 0 5px, #dc2626 5px 10px); }',
  '.rpt-entry.is-recovered { border-color: #d97706; }',
  '.rpt-template-recovery-banner { display: flex; flex-wrap: wrap; align-items: center; gap: 6px; margin: 4px 0 6px 0; padding: 5px 9px; border-radius: 6px; border: 1px solid #f59e0b; background: #fffbeb; color: #92400e; font-family: system-ui, -apple-system, sans-serif; font-size: 12px; line-height: 1.4; }',
  '.rpt-template-recovery-banner.is-halted { border-color: #fca5a5; background: #fef2f2; color: #991b1b; }',
  '.rpt-template-chip { font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 11px; background: #fef3c7; border: 1px solid #fcd34d; border-radius: 4px; padding: 1px 5px; color: #78350f; }',
  'body.rpt-sections-layout .prompt-container { display: none !important; }',
  'body.rpt-sections-layout .rpt-fused-left-pane { position: absolute; z-index: 8500; left: 0; top: 40px; bottom: 2.5rem; width: 50%; display: flex; flex-direction: column; overflow-y: auto; overflow-x: hidden; background: #ffffff; padding: 4px 6px 0 4px; box-sizing: border-box; }',
  'body.rpt-sections-layout .rpt-fused-left-chunks { flex: 0 0 auto; }',
  'body.rpt-sections-layout .rpt-fused-tail-space { flex: 1 1 auto; min-height: 112px; cursor: text; }',
  'body.hideHeader.rpt-sections-layout .rpt-fused-left-pane { top: 0; }',
  'body.hideFooter.rpt-sections-layout .rpt-fused-left-pane { bottom: 0; }',
  'body.rpt-sections-layout .rpt-fused-chunk { position: relative; margin: 0 !important; padding: 0 !important; border: none !important; border-right: 2px solid transparent !important; border-bottom: 1px solid #e2e8f0 !important; border-radius: 0 !important; box-shadow: none !important; background: transparent; box-sizing: border-box; }',
  'body.rpt-sections-layout .rpt-fused-chunk.is-chunk-focused { border-right-color: #60a5fa !important; border-radius: 0 !important; box-shadow: none !important; background: transparent !important; }',
  'body.rpt-sections-layout .replMain { position: static !important; width: 100% !important; height: auto !important; max-height: none !important; float: none !important; border: none !important; box-shadow: none !important; background: transparent !important; margin: 0 !important; padding: 0 !important; }',
  'body.rpt-sections-layout .replMain .gutter-question-wrapper, body.rpt-sections-layout .rpt-fused-left-pane .CodeMirror-rulers, body.rpt-sections-layout .rpt-fused-left-pane .warning-upper, body.rpt-sections-layout .rpt-fused-left-pane .warning-lower { display: none !important; }',
  'body.rpt-sections-layout .rpt-fused-left-pane .rpt-echo-cm, body.rpt-sections-layout .rpt-fused-left-pane .rpt-echo-cm > div, body.rpt-sections-layout .rpt-fused-left-pane .pyret-editor { display: block; width: 100%; margin: 0 !important; padding: 0 !important; border: none !important; box-shadow: none !important; background: transparent !important; }',
  'body.rpt-sections-layout .rpt-fused-left-pane .CodeMirror { height: auto !important; max-height: none !important; min-height: 24px; box-sizing: content-box !important; background: transparent !important; border: none !important; box-shadow: none !important; margin: 0 !important; }',
  'body.rpt-sections-layout .rpt-fused-left-pane .CodeMirror-scroll { height: auto !important; max-height: none !important; min-height: 24px; overflow-y: hidden !important; overflow-x: auto !important; }',
  'body.rpt-sections-layout .rpt-fused-left-pane .CodeMirror-lines { padding: 4px 0 6px 0 !important; }',
  'body.rpt-sections-layout .rpt-fused-left-pane .CodeMirror-gutters { width: 38px !important; min-width: 38px !important; background: transparent !important; border-right: 1px solid #f1f5f9 !important; }',
  'body.rpt-sections-layout .rpt-fused-left-pane .CodeMirror-linenumber { width: 26px !important; min-width: 26px !important; padding: 0 6px 0 2px !important; text-align: right !important; color: #94a3b8 !important; }',
  'body.rpt-sections-layout .rpt-fused-left-pane .CodeMirror-sizer { margin-left: 38px !important; margin-bottom: 0 !important; padding-bottom: 0 !important; height: auto !important; }',
  'body.rpt-sections-layout .rpt-fused-chunk > .rpt-actions { display: none; position: absolute; top: 3px; right: 6px; z-index: 9; opacity: 1; background: rgba(255, 255, 255, 0.94); border: 1px solid #bfdbfe; border-radius: 5px; padding: 1px 3px; box-shadow: 0 1px 2px rgba(15, 23, 42, 0.06); }',
  'body.rpt-sections-layout .rpt-fused-chunk.is-chunk-focused > .rpt-actions { display: inline-flex; }',
  'body.rpt-sections-layout #REPL { position: absolute; left: 50%; width: 50%; top: 0; bottom: 0; border-left: none !important; background: #ffffff; }',
  'body.rpt-sections-layout #handle { display: block !important; position: absolute !important; left: 0 !important; top: 0 !important; bottom: 0 !important; width: 28px !important; background: #f8fafc !important; border-left: 1px solid #e2e8f0 !important; border-right: 1px solid #e2e8f0 !important; cursor: col-resize !important; z-index: 12; }',
  'body.rpt-sections-layout #handle::after { content: ""; position: absolute; left: 50%; top: 50%; transform: translate(-50%, -50%); width: 4px; height: 26px; border-left: 1px solid #cbd5e1; border-right: 1px solid #cbd5e1; }',
  'body.rpt-sections-layout #REPL > .repl { margin-left: 28px !important; width: calc(100% - 28px) !important; height: 100% !important; overflow-y: auto !important; padding: 4px 6px 56px 6px !important; box-sizing: border-box !important; background: #ffffff !important; }',
  'body.rpt-sections-layout .rpt-defs-output, body.rpt-sections-layout .rpt-fused-out-chunk { display: block !important; position: relative; margin: 0 !important; min-height: 28px; padding: 5px 76px 7px 10px !important; border: none; border-left: 2px solid transparent !important; border-bottom: 1px solid #e2e8f0 !important; border-radius: 0 !important; box-shadow: none !important; background: transparent; box-sizing: border-box; }',
  'body.rpt-sections-layout .rpt-defs-output::before, body.rpt-sections-layout .rpt-fused-out-chunk::before { display: none !important; }',
  'body.rpt-sections-layout .rpt-defs-output.is-chunk-focused, body.rpt-sections-layout .rpt-fused-out-chunk.is-chunk-focused { border-left-color: #60a5fa !important; border-radius: 0 !important; box-shadow: none !important; background: transparent !important; }',
  'body.rpt-sections-layout .rpt-compact-check.check-block { margin: 3px 0 !important; padding: 0 !important; border-radius: 6px !important; border: 1px solid #bbf7d0 !important; background: #f0fdf4 !important; box-shadow: none !important; overflow: hidden; }',
  'body.rpt-sections-layout .rpt-compact-check.check-block.check-block-failed { border-color: #fecaca !important; background: #fef2f2 !important; }',
  '.rpt-compact-check-bar { display: flex; align-items: center; justify-content: space-between; gap: 8px; padding: 3px 9px; cursor: pointer; font-family: system-ui, -apple-system, sans-serif; font-size: 12px; line-height: 1.35; user-select: none; }',
  '.rpt-compact-check.check-block-success .rpt-compact-check-bar { color: #166534; }',
  '.rpt-compact-check.check-block-failed .rpt-compact-check-bar { color: #991b1b; }',
  '.rpt-compact-check-main { display: inline-flex; align-items: center; gap: 6px; font-weight: 600; min-width: 0; flex-wrap: wrap; }',
  '.rpt-compact-check-name { font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 11px; font-weight: 500; opacity: 0.78; }',
  '.rpt-compact-check-chevron { font-size: 10.5px; opacity: 0.72; flex: 0 0 auto; }',
  'body.rpt-sections-layout .rpt-compact-check > .check-block-tests { display: none; padding: 4px 8px 6px 8px; border-top: 1px solid rgba(15, 23, 42, 0.08); background: #ffffff; }',
  'body.rpt-sections-layout .rpt-compact-check.expanded > .check-block-tests { display: block !important; }',
  'body.rpt-sections-layout .rpt-compact-check.check-block-failed:not(.show-passing-siblings) .passing-test { display: none !important; }',
  '.rpt-show-passing-toggle { display: inline-block; margin-top: 4px; border: 1px solid #cbd5e1; border-radius: 4px; background: #f8fafc; color: #475569; font-family: system-ui, -apple-system, sans-serif; font-size: 11px; padding: 2px 7px; cursor: pointer; }',
  '.rpt-show-passing-toggle:hover { background: #e2e8f0; color: #1e293b; }',
  '.rpt-agg-checks-li { display: none; align-items: center; height: 100%; padding: 0 8px; box-sizing: border-box; list-style: none; }',
  '.rpt-agg-checks-pill { display: inline-flex; align-items: center; gap: 5px; border-radius: 999px; padding: 3px 10px; font-family: system-ui, -apple-system, sans-serif; font-size: 12px; font-weight: 600; line-height: 1.3; cursor: pointer; border: 1px solid transparent; transition: filter 0.12s ease, opacity 0.12s ease; white-space: nowrap; }',
  '.rpt-agg-checks-pill.is-pass { background: #dcfce7; color: #166534; border-color: #86efac; }',
  '.rpt-agg-checks-pill.is-fail { background: #fee2e2; color: #991b1b; border-color: #fca5a5; }',
  '.rpt-agg-checks-pill.is-stale { opacity: 0.74; border-style: dashed; }',
  '.rpt-agg-checks-pill:hover { filter: brightness(0.96); }',
  'body.rpt-sections-layout .rpt-interaction-result, body.rpt-sections-layout .rpt-interaction-error { padding-left: 0 !important; }',
  '.rpt-show-code-btn { position: absolute; top: 4px; right: 6px; border: none; background: transparent; color: #64748b; font-family: system-ui, -apple-system, sans-serif; font-size: 11px; line-height: 1.2; cursor: pointer; padding: 2px 5px; border-radius: 4px; z-index: 5; }',
  '.rpt-show-code-btn:hover { background: #eff6ff; color: #1d4ed8; }',
  '.rpt-sig-row { margin: 2px 0; }',
  '.rpt-sig-row .CodeMirror { height: auto !important; background: transparent !important; }',
  '.rpt-diff-connector-svg { position: absolute; left: 0; right: 0; top: 40px; bottom: 2.5rem; width: 100%; height: calc(100% - 40px - 2.5rem); pointer-events: none; z-index: 8600; overflow: hidden; }',
  'body.hideHeader.rpt-sections-layout .rpt-diff-connector-svg { top: 0; height: calc(100% - 2.5rem); }',
  'body.hideFooter.rpt-sections-layout .rpt-diff-connector-svg { bottom: 0; height: calc(100% - 40px); }',
  'body.hideHeader.hideFooter.rpt-sections-layout .rpt-diff-connector-svg { top: 0; bottom: 0; height: 100%; }',
  'body.rpt-sections-layout .rpt-deleted-tombstone { margin: 0; border-radius: 0; border-left: none; border-right: none; border-top: none; border-bottom: 1px solid #e2e8f0; padding: 4px 10px 4px 42px; }',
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
  const isSectionsMode = /[?&#]layout=sections(?:&|=|$)/i.test(
    String(window.location.search || '') + '&' + String(window.location.hash || '')
  );
  if (isSectionsMode && document.body) {
    document.body.classList.add('rpt-sections-layout');
  }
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
      const sideNodes = [];
      const skel = await rt.evalOutputSkeletonAsync(
        val,
        (s) => {
          const pre = document.createElement('pre');
          pre.className = 'replPrint replTextOutput';
          pre.textContent = String(s);
          sideNodes.push(pre);
        },
        (dispVal) =>
          renderValueOutputSpan(rt, dispVal, nextActive, cycleState).then((sp) => {
            sideNodes.push(sp);
          })
      );
      if (skel !== undefined) {
        const skelDom = await renderSkeletonDOM(rt, skel, isRepr, nextActive, cycleState);
        if (sideNodes.length === 0) {
          return skelDom;
        }
        const box = document.createElement('span');
        box.className = 'replOutput';
        for (let si = 0; si < sideNodes.length; si++) {
          box.appendChild(sideNodes[si]);
        }
        box.appendChild(skelDom);
        return box;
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
        const cleanRel = String(rel).replace(/^\.\//, '');
        const virtHitKey =
          extraSources[rel] !== undefined ? rel : extraSources[cleanRel] !== undefined ? cleanRel : null;
        if (virtHitKey !== null) {
          if (!seen.has(virtHitKey)) {
            seen.add(virtHitKey);
            await prefetchImportsFromRpc(
              extraSources[virtHitKey],
              '',
              seen,
              loadPath,
              signal,
              virtHitKey,
              extraSources,
              extraCsvResources,
              stateObj
            );
          }
          continue;
        }
        if (Object.keys(persistentVirtualFiles).length > 0) {
          continue;
        }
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
    if (customDefsUri && srcName === customDefsUri) return true;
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

  function getSectionLineOffsetForSource(srcName) {
    if (!isSectionsMode || !srcName || isDefinitionsSource(srcName)) return 0;
    const cm = reparteeChunkCMByUri.get(srcName);
    if (!cm || typeof cm.getOption !== 'function') return 0;
    const firstLn = Number(cm.getOption('firstLineNumber') || 1);
    return Number.isFinite(firstLn) && firstLn > 1 ? firstLn - 1 : 0;
  }

  function highlightLocInEditor(locInfo) {
    if (!locInfo) return false;
    const isDefsSrc = isDefinitionsSource(locInfo.source);
    const cm = isDefsSrc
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
    if (isSectionsMode) {
      const owner = isDefsSrc ? defsChunk : interactionChunks.find((c) => c.uri === locInfo.source);
      if (owner) {
        scrollCodeChunkIntoView(owner);
      }
    } else if (typeof cm.scrollIntoView === 'function') {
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
    const off = getSectionLineOffsetForSource(locInfo.source);
    const rawSource =
      isSectionsMode && reparteeChunkCMByUri.has(locInfo.source)
        ? customDefsUri || 'definitions'
        : locInfo.source;
    const baseName = rawSource.includes('/')
      ? rawSource.slice(rawSource.lastIndexOf('/') + 1)
      : rawSource;
    return (
      baseName +
      ':' +
      (locInfo.startLine + off) +
      ':' +
      locInfo.startCol +
      '-' +
      (locInfo.endLine + off) +
      ':' +
      locInfo.endCol
    );
  }

  function extractSourceSnippet(locInfo, defsSrc, extraSources, interSrc) {
    if (!locInfo) return null;
    let srcText = null;
    if (isDefinitionsSource(locInfo.source)) {
      const defsCmNow = getDefinitionsCM();
      srcText =
        typeof defsSrc === 'string' && defsSrc.length > 0
          ? defsSrc
          : defsCmNow
          ? defsCmNow.getValue()
          : defsSrc;
    } else if (locInfo.source === 'interactions' && typeof interSrc === 'string') {
      srcText = interSrc;
    } else if (extraSources && typeof extraSources[locInfo.source] === 'string') {
      srcText = extraSources[locInfo.source];
    } else if (reparteeChunkCMByUri.has(locInfo.source)) {
      const chunkCm = reparteeChunkCMByUri.get(locInfo.source);
      if (chunkCm && typeof chunkCm.getValue === 'function') {
        srcText = chunkCm.getValue();
      }
    }
    if (!srcText) return null;
    const lines = srcText.split(/\r?\n/);
    if (locInfo.startLine < 1 || locInfo.startLine > lines.length) return null;
    const endLine = Math.min(lines.length, Math.max(locInfo.startLine, Math.min(locInfo.startLine + 5, locInfo.endLine)));
    const slice = lines.slice(locInfo.startLine - 1, endLine).join('\n');
    if (slice.trim() === '') return null;
    const off = getSectionLineOffsetForSource(locInfo.source);
    return {
      lineNo: locInfo.startLine + off,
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
    if (!isSectionsMode) {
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
    }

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
      bDiv.className =
        'check-block ' +
        (hasFail ? 'check-block-failed' : 'check-block-success') +
        (isSectionsMode ? ' rpt-compact-check' + (hasFail ? ' expanded' : '') : '');

      const body = document.createElement('div');
      body.className = 'check-block-tests';
      let chevronEl = null;
      const syncChevron = () => {
        if (chevronEl) {
          chevronEl.textContent = bDiv.classList.contains('expanded') ? '▾' : '▸';
        }
      };
      const toggleExpanded = (ev) => {
        if (ev && !ev.isTrusted && window.PA) {
          bDiv.classList.add('expanded');
          syncChevron();
          return;
        }
        bDiv.classList.toggle('expanded');
        syncChevron();
      };

      if (isSectionsMode) {
        const bar = document.createElement('div');
        bar.className = 'rpt-compact-check-bar';
        bar.title = 'Click to toggle check details';
        const mainSpan = document.createElement('span');
        mainSpan.className = 'rpt-compact-check-main';
        const statusSpan = document.createElement('span');
        if (totalInBlk === 0) {
          statusSpan.textContent = '0 checks';
        } else if (!hasFail) {
          statusSpan.textContent =
            '✓ ' + totalInBlk + '/' + totalInBlk + (totalInBlk === 1 ? ' check passed' : ' checks passed');
        } else {
          statusSpan.textContent =
            '✗ ' + blk.failed + ' of ' + totalInBlk + (totalInBlk === 1 ? ' check failed' : ' checks failed');
        }
        mainSpan.appendChild(statusSpan);
        if (blk.name && !/^(?:check|examples)-block-\d+$/.test(blk.name)) {
          const nameSpan = document.createElement('span');
          nameSpan.className = 'rpt-compact-check-name';
          nameSpan.textContent = '(' + blk.name + ')';
          mainSpan.appendChild(nameSpan);
        }
        chevronEl = document.createElement('span');
        chevronEl.className = 'rpt-compact-check-chevron';
        bar.appendChild(mainSpan);
        bar.appendChild(chevronEl);
        bar.addEventListener('click', toggleExpanded);
        bDiv.appendChild(bar);
        syncChevron();
      } else {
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

        hdr.addEventListener('click', toggleExpanded);
        blkSummary.addEventListener('click', toggleExpanded);

        bDiv.appendChild(hdr);
        bDiv.appendChild(blkSummary);
      }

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
            const exnLead =
              innerOpTag === 'exn' && typeof t.leftVal === 'string'
                ? parseLeadingMessageLoc(t.leftVal)
                : null;
            const isTmplExn = Boolean(
              exnLead && /Evaluating unfinished template expression \(\.\.\.\)/.test(exnLead.rest)
            );
            if (isTmplExn && exnLead && exnLead.locInfo) {
              const recHit = lookupTemplateRecoverySite(exnLead.locInfo);
              const msgPara = document.createElement('p');
              if (recHit) {
                msgPara.textContent =
                  (isBecauseFail ? 'The test was inconsistent — ' : 'The test failed: ') +
                  'evaluation reached an expression with an unresolved type error (substituted with ... in ' +
                  recHit.owner.label +
                  '):';
              } else {
                msgPara.textContent =
                  (isBecauseFail ? 'The test was inconsistent — ' : 'The test failed: ') +
                  'Evaluating unfinished template expression (...):';
              }
              reasonDiv.appendChild(msgPara);
              const blamedSnip = buildSnippetDOM(exnLead.locInfo, defsSrc, extraSources, interSrc, true);
              if (blamedSnip) {
                blamedSnip.style.margin = '0.35em 0';
                reasonDiv.appendChild(blamedSnip);
              }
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
        }

        if (!t.passed || reasonDiv.childNodes.length > 0) {
          tDiv.appendChild(reasonDiv);
        }
        body.appendChild(tDiv);
      }

      if (isSectionsMode && hasFail && blk.passed > 0) {
        const showPassBtn = document.createElement('button');
        showPassBtn.type = 'button';
        showPassBtn.className = 'rpt-show-passing-toggle';
        const syncPassBtnLabel = () => {
          showPassBtn.textContent = bDiv.classList.contains('show-passing-siblings')
            ? 'Hide ' + blk.passed + ' passing'
            : '+ ' + blk.passed + ' passing';
        };
        syncPassBtnLabel();
        showPassBtn.addEventListener('click', (ev) => {
          ev.preventDefault();
          ev.stopPropagation();
          bDiv.classList.toggle('show-passing-siblings');
          syncPassBtnLabel();
          scheduleDiffConnectorUpdate();
        });
        body.appendChild(showPassBtn);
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

  function parseLeadingMessageLoc(raw) {
    if (!raw || typeof raw !== 'string') return null;
    const m = /^([^\n:]+):(\d+):(\d+)-(\d+):(\d+):\s*([\s\S]*)$/.exec(raw);
    if (!m) return null;
    return {
      locInfo: {
        source: m[1].trim(),
        startLine: parseInt(m[2], 10),
        startCol: parseInt(m[3], 10),
        endLine: parseInt(m[4], 10),
        endCol: parseInt(m[5], 10),
      },
      rest: m[6],
    };
  }

  function sameLocSpan(a, b) {
    if (!a || !b) return false;
    return (
      a.source === b.source &&
      a.startLine === b.startLine &&
      a.startCol === b.startCol &&
      a.endLine === b.endLine &&
      a.endCol === b.endCol
    );
  }

  function hasUserSourceForLoc(locInfo, defsSrc, extraSources, interSrc) {
    return Boolean(locInfo && extractSourceSnippet(locInfo, defsSrc, extraSources, interSrc) !== null);
  }

  function describeSectionOwner(locInfo) {
    if (!locInfo || !locInfo.source) return null;
    if (isDefinitionsSource(locInfo.source)) {
      return {
        chunk: defsChunk,
        chunkIndex: 0,
        label: isSectionsMode ? 'top definitions' : 'definitions',
      };
    }
    const idx = interactionChunks.findIndex((c) => c.uri === locInfo.source);
    if (idx >= 0) {
      return {
        chunk: interactionChunks[idx],
        chunkIndex: idx + 1,
        label: isSectionsMode ? 'section #' + (idx + 1) : 'entry #' + (idx + 1),
      };
    }
    return {
      chunk: null,
      chunkIndex: -1,
      label: locInfo.source,
    };
  }

  function lookupTemplateRecoverySite(locInfo) {
    const owner = describeSectionOwner(locInfo);
    if (!owner || !owner.chunk || !owner.chunk.lastOutcome || !owner.chunk.lastOutcome.templateRecovery) {
      return null;
    }
    const rec = owner.chunk.lastOutcome.templateRecovery;
    if (!Array.isArray(rec.substitutions) || rec.substitutions.length === 0) return null;
    let matchedSub = null;
    for (let i = 0; i < rec.substitutions.length; i++) {
      const sub = rec.substitutions[i];
      const sLoc = locObjToInfo(sub.loc);
      if (!sLoc) continue;
      if (sLoc.startLine === locInfo.startLine && sLoc.startCol === locInfo.startCol) {
        matchedSub = sub;
        break;
      }
      if (sLoc.startLine <= locInfo.endLine && locInfo.startLine <= sLoc.endLine) {
        matchedSub = sub;
      }
    }
    if (!matchedSub) return null;
    let diagMessage = '';
    if (Array.isArray(rec.diagnostics) && rec.diagnostics.length > 0) {
      const subLoc = locObjToInfo(matchedSub.loc);
      let chosenDiag = rec.diagnostics[0];
      if (subLoc) {
        for (let i = 0; i < rec.diagnostics.length; i++) {
          const dLoc = locObjToInfo(rec.diagnostics[i].loc || (rec.diagnostics[i].error && rec.diagnostics[i].error.loc));
          if (dLoc && dLoc.startLine <= subLoc.endLine && subLoc.startLine <= dLoc.endLine) {
            chosenDiag = rec.diagnostics[i];
            break;
          }
        }
      }
      const rawDiag = extractErrorMessage(chosenDiag.error || chosenDiag.message);
      const parsedDiag = parseLeadingMessageLoc(rawDiag);
      diagMessage = (parsedDiag ? parsedDiag.rest : rawDiag).trim();
    }
    return { owner, sub: matchedSub, diagMessage };
  }

  function stripLeadingLocPrefix(msg, locInfo) {
    if (!msg) return '';
    let cleaned = String(msg);
    if (locInfo && locInfo.source) {
      const esc = locInfo.source.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
      const re = new RegExp('^' + esc + '[:,]\\s*\\d+:\\d+-\\d+:\\d+:\\s*');
      cleaned = cleaned.replace(re, '');
    }
    const lead = parseLeadingMessageLoc(cleaned);
    if (
      lead &&
      locInfo &&
      lead.locInfo.source === locInfo.source &&
      lead.locInfo.startLine === locInfo.startLine
    ) {
      cleaned = lead.rest;
    }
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
    const leadParsed = parseLeadingMessageLoc(mainText);
    if (
      leadParsed &&
      (!locInfo ||
        (!hasUserSourceForLoc(locInfo, defsSrc, extraSources, interSrc) &&
          hasUserSourceForLoc(leadParsed.locInfo, defsSrc, extraSources, interSrc)))
    ) {
      locInfo = leadParsed.locInfo;
    }
    if (!locInfo && rawErr) {
      locInfo = parsePyretLoc(mainText);
    }
    const rawStackList = rawErr && Array.isArray(rawErr.pyretStack) ? rawErr.pyretStack : [];
    if (
      (!locInfo || !hasUserSourceForLoc(locInfo, defsSrc, extraSources, interSrc)) &&
      rawStackList.length > 0
    ) {
      for (let si = 0; si < rawStackList.length; si++) {
        const candInfo = parsePyretLoc(rawStackList[si]);
        if (candInfo && hasUserSourceForLoc(candInfo, defsSrc, extraSources, interSrc)) {
          locInfo = candInfo;
          break;
        }
      }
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

    const isTemplateErr = /Evaluating unfinished template expression \(\.\.\.\)/.test(mainText);
    const recHit = isTemplateErr && locInfo ? lookupTemplateRecoverySite(locInfo) : null;
    let displayMsg;
    if (recHit) {
      displayMsg =
        'Evaluation reached an expression with an unresolved type error (substituted with ... in ' +
        recHit.owner.label +
        '):' +
        (recHit.diagMessage ? '\nStatic type error: ' + recHit.diagMessage : '');
    } else if (isTemplateErr && leadParsed && locInfo) {
      const owner = describeSectionOwner(locInfo);
      displayMsg =
        owner && owner.chunk
          ? 'Evaluating unfinished template expression (...) in ' + owner.label + ':'
          : leadParsed.rest;
    } else {
      displayMsg = locInfo ? stripLeadingLocPrefix(mainText, locInfo) : mainText;
    }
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

    const parsedFrames = [];
    for (let i = 0; i < rawStackList.length; i++) {
      const rawFrame = rawStackList[i];
      let fInfo = parsePyretLoc(rawFrame);
      if (fInfo && typeof locMapper === 'function') {
        fInfo = locMapper(fInfo) || fInfo;
      }
      if (locInfo && fInfo && sameLocSpan(fInfo, locInfo)) continue;
      if (
        parsedFrames.length > 0 &&
        fInfo &&
        parsedFrames[parsedFrames.length - 1].info &&
        sameLocSpan(fInfo, parsedFrames[parsedFrames.length - 1].info)
      ) {
        continue;
      }
      parsedFrames.push({
        raw: rawFrame,
        info: fInfo,
        isUser: Boolean(fInfo && hasUserSourceForLoc(fInfo, defsSrc, extraSources, interSrc)),
      });
    }
    const userFrames = parsedFrames.filter((f) => f.isUser);
    const displayFrames = userFrames.length > 0 ? userFrames : parsedFrames;

    if (displayFrames.length > 0) {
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

      for (let i = 0; i < displayFrames.length; i++) {
        const fInfo = displayFrames[i].info;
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
          fRow.textContent = 'from ' + String(displayFrames[i].raw);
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
        scheduleDiffConnectorUpdate();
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
  promptAddBtn.title = isSectionsMode
    ? 'Add @section chunk (or type code and press Enter)'
    : 'Add editable interaction chunk (or type at >>> and press Enter)';
  promptAddBtn.setAttribute('aria-label', isSectionsMode ? 'Add section chunk' : 'Add interaction chunk');
  promptAddBtn.textContent = isSectionsMode ? '+ Section' : '+ Chunk';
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
  let persistentVirtualFiles = Object.create(null);
  let customDefsUri = '';
  let recoverWithTemplatesEnabled = isSectionsMode;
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

  let fusedLeftPaneEl = null;
  let fusedLeftChunksEl = null;
  let diffConnectorSvg = null;
  let diffRibbonFillEl = null;
  let diffRibbonTopEl = null;
  let diffRibbonBotEl = null;
  let focusedChunk = null;
  let diffConnectorRaf = 0;
  let aggChecksLiEl = null;
  let aggChecksBtnEl = null;
  let aggChecksCycleIdx = -1;
  let queuedAutoRunTargetChunk = null;
  let queuedAutoRunFollowBottom = false;

  function makeChunkModel(id, kind, uri) {
    return {
      id,
      kind,
      uri,
      cm: null,
      el: null,
      leftBoxEl: null,
      rightOutEl: null,
      errorEl: null,
      liveEl: null,
      resultEl: null,
      statusNoteEl: null,
      outputBodyEl: null,
      railEl: null,
      insertAboveBtn: null,
      insertBelowBtn: null,
      deleteBtn: null,
      showCodeBtn: null,
      lastRunSource: null,
      hasRenderedOutput: false,
      dirty: true,
      ran: false,
      lastOutcome: null,
      lastCheckSummary: null,
    };
  }

  function computeAggregateChecksSummary() {
    const all = getRosterChunks();
    const checkChunks = [];
    const failedChunks = [];
    let total = 0;
    let passed = 0;
    let failed = 0;
    let anyStale = false;
    for (let i = 0; i < all.length; i++) {
      const ck = all[i];
      const cs = ck.lastCheckSummary;
      if (!cs || !(cs.total > 0)) continue;
      total += cs.total;
      passed += cs.passed;
      failed += cs.failed;
      checkChunks.push(ck);
      if (cs.failed > 0) failedChunks.push(ck);
      const st = ck.railEl ? ck.railEl.getAttribute('data-rpt-state') : '';
      if (ck.dirty || st === 'stale' || st === 'edited' || st === 'error') {
        anyStale = true;
      }
    }
    return { total, passed, failed, anyStale, checkChunks, failedChunks };
  }

  function scrollOutputChunkIntoView(chunk) {
    if (!chunk || !chunk.rightOutEl || !replContainerEl) return;
    const paneRect = replContainerEl.getBoundingClientRect();
    const outRect = chunk.rightOutEl.getBoundingClientRect();
    const relTop = outRect.top - paneRect.top + replContainerEl.scrollTop;
    const relBot = relTop + outRect.height;
    const viewTop = replContainerEl.scrollTop;
    const viewBot = viewTop + replContainerEl.clientHeight;
    if (relTop < viewTop + 12) {
      replContainerEl.scrollTo({ top: Math.max(0, relTop - 12), behavior: 'smooth' });
    } else if (relBot > viewBot - 12) {
      const nextTop = Math.max(0, Math.min(relTop - 12, relBot - replContainerEl.clientHeight + 20));
      replContainerEl.scrollTo({ top: nextTop, behavior: 'smooth' });
    }
  }

  function syncAggregateChecksPill() {
    if (typeof document === 'undefined') return;
    const topUl = document.getElementById('topTierUl');
    const runLi = document.getElementById('runli');
    if (!topUl || !runLi) return;
    if (!aggChecksLiEl) {
      aggChecksLiEl = document.createElement('li');
      aggChecksLiEl.id = 'rpt-agg-checks-li';
      aggChecksLiEl.setAttribute('role', 'presentation');
      aggChecksLiEl.className = 'topTier rpt-agg-checks-li';
      aggChecksBtnEl = document.createElement('button');
      aggChecksBtnEl.id = 'rpt-agg-checks-btn';
      aggChecksBtnEl.type = 'button';
      aggChecksBtnEl.className = 'rpt-agg-checks-pill';
      aggChecksBtnEl.addEventListener('click', (ev) => {
        ev.preventDefault();
        ev.stopPropagation();
        const agg = computeAggregateChecksSummary();
        const targets = agg.failedChunks.length > 0 ? agg.failedChunks : agg.checkChunks;
        if (targets.length === 0) return;
        const curPos = focusedChunk ? targets.indexOf(focusedChunk) : -1;
        aggChecksCycleIdx = curPos >= 0 ? (curPos + 1) % targets.length : (aggChecksCycleIdx + 1) % targets.length;
        const chosen = targets[aggChecksCycleIdx];
        scrollCodeChunkIntoView(chosen);
        scrollOutputChunkIntoView(chosen);
      });
      aggChecksLiEl.appendChild(aggChecksBtnEl);
      topUl.insertBefore(aggChecksLiEl, runLi);
    }
    const agg = computeAggregateChecksSummary();
    if (!isSectionsMode || agg.total === 0) {
      aggChecksLiEl.style.display = 'none';
      aggChecksLiEl.classList.remove('flexpushright');
      runLi.classList.add('flexpushright');
      return;
    }
    runLi.classList.remove('flexpushright');
    aggChecksLiEl.classList.add('flexpushright');
    aggChecksLiEl.style.display = 'flex';
    aggChecksBtnEl.classList.toggle('is-pass', agg.failed === 0);
    aggChecksBtnEl.classList.toggle('is-fail', agg.failed > 0);
    aggChecksBtnEl.classList.toggle('is-stale', agg.anyStale);
    if (agg.failed === 0) {
      aggChecksBtnEl.textContent = '✓ ' + agg.passed + '/' + agg.total + (agg.total === 1 ? ' check' : ' checks');
      aggChecksBtnEl.title = 'All ' + agg.total + ' checks passed — click to jump to check sections';
    } else {
      aggChecksBtnEl.textContent =
        '✗ ' + agg.failed + '/' + agg.total + (agg.total === 1 ? ' check failed' : ' checks failed');
      aggChecksBtnEl.title = agg.failed + ' of ' + agg.total + ' checks failed — click to jump to failing check section';
    }
  }

  function updateDiffConnectorNow() {
    if (!isSectionsMode || !diffConnectorSvg || !diffRibbonFillEl || !diffRibbonTopEl || !diffRibbonBotEl) return;
    const mainEl = document.getElementById('main');
    if (
      !mainEl ||
      !focusedChunk ||
      !focusedChunk.leftBoxEl ||
      !focusedChunk.rightOutEl ||
      !focusedChunk.leftBoxEl.isConnected ||
      !focusedChunk.rightOutEl.isConnected
    ) {
      diffRibbonFillEl.setAttribute('d', '');
      diffRibbonTopEl.setAttribute('d', '');
      diffRibbonBotEl.setAttribute('d', '');
      return;
    }
    const svgRect = diffConnectorSvg.getBoundingClientRect();
    if (svgRect.width <= 0 || svgRect.height <= 0) return;
    diffConnectorSvg.setAttribute('viewBox', '0 0 ' + svgRect.width + ' ' + svgRect.height);
    const lRect = focusedChunk.leftBoxEl.getBoundingClientRect();
    const rRect = focusedChunk.rightOutEl.getBoundingClientRect();
    const x1 = lRect.right - svgRect.left - 1;
    const x2 = rRect.left - svgRect.left + 1;
    const midX = (x1 + x2) * 0.5;
    const y1Top = lRect.top - svgRect.top + 0.75;
    const y1Bot = Math.max(y1Top + 2, lRect.bottom - svgRect.top - 0.75);
    const y2Top = rRect.top - svgRect.top + 0.75;
    const y2Bot = Math.max(y2Top + 2, rRect.bottom - svgRect.top - 0.75);

    const topD =
      'M ' + x1 + ' ' + y1Top + ' C ' + midX + ' ' + y1Top + ', ' + midX + ' ' + y2Top + ', ' + x2 + ' ' + y2Top;
    const botD =
      'M ' + x1 + ' ' + y1Bot + ' C ' + midX + ' ' + y1Bot + ', ' + midX + ' ' + y2Bot + ', ' + x2 + ' ' + y2Bot;
    const fillD =
      topD +
      ' L ' +
      x2 +
      ' ' +
      y2Bot +
      ' C ' +
      midX +
      ' ' +
      y2Bot +
      ', ' +
      midX +
      ' ' +
      y1Bot +
      ', ' +
      x1 +
      ' ' +
      y1Bot +
      ' Z';

    diffRibbonFillEl.setAttribute('d', fillD);
    diffRibbonTopEl.setAttribute('d', topD);
    diffRibbonBotEl.setAttribute('d', botD);
  }

  function scheduleDiffConnectorUpdate() {
    if (!isSectionsMode) return;
    updateDiffConnectorNow();
    if (!diffConnectorRaf && typeof requestAnimationFrame === 'function') {
      diffConnectorRaf = requestAnimationFrame(() => {
        diffConnectorRaf = 0;
        updateDiffConnectorNow();
      });
    }
  }

  function setFocusedChunk(chunk) {
    if (!isSectionsMode) return;
    if (focusedChunk && focusedChunk !== chunk) {
      if (focusedChunk.leftBoxEl) focusedChunk.leftBoxEl.classList.remove('is-chunk-focused');
      if (focusedChunk.rightOutEl) focusedChunk.rightOutEl.classList.remove('is-chunk-focused');
    }
    focusedChunk = chunk || null;
    if (focusedChunk) {
      if (focusedChunk.leftBoxEl) focusedChunk.leftBoxEl.classList.add('is-chunk-focused');
      if (focusedChunk.rightOutEl) focusedChunk.rightOutEl.classList.add('is-chunk-focused');
    }
    scheduleDiffConnectorUpdate();
  }

  function scrollCodeChunkIntoView(chunk) {
    if (!chunk) return;
    setFocusedChunk(chunk);
    if (isSectionsMode && fusedLeftPaneEl && chunk.leftBoxEl) {
      const paneRect = fusedLeftPaneEl.getBoundingClientRect();
      const boxRect = chunk.leftBoxEl.getBoundingClientRect();
      const relTop = boxRect.top - paneRect.top + fusedLeftPaneEl.scrollTop;
      const relBottom = relTop + boxRect.height;
      const viewTop = fusedLeftPaneEl.scrollTop;
      const viewBottom = viewTop + fusedLeftPaneEl.clientHeight;
      if (relTop < viewTop + 16) {
        fusedLeftPaneEl.scrollTo({ top: Math.max(0, relTop - 16), behavior: 'smooth' });
      } else if (relBottom > viewBottom - 16) {
        const nextTop = Math.max(0, Math.min(relTop - 16, relBottom - fusedLeftPaneEl.clientHeight + 24));
        fusedLeftPaneEl.scrollTo({ top: nextTop, behavior: 'smooth' });
      }
    }
    if (chunk.cm) {
      const savedLeft = fusedLeftPaneEl ? fusedLeftPaneEl.scrollTop : 0;
      const savedRight = replContainerEl ? replContainerEl.scrollTop : 0;
      try {
        chunk.cm.focus();
      } catch (_e) {}
      if (fusedLeftPaneEl && Math.abs(fusedLeftPaneEl.scrollTop - savedLeft) < 2) {
        fusedLeftPaneEl.scrollTop = savedLeft;
      }
      if (replContainerEl) {
        replContainerEl.scrollTop = savedRight;
      }
    }
    scheduleDiffConnectorUpdate();
  }

  function ensureCursorVisibleInLeftPane(chunk) {
    if (!isSectionsMode || !fusedLeftPaneEl || !chunk || !chunk.leftBoxEl) return;
    const paneRect = fusedLeftPaneEl.getBoundingClientRect();
    let targetTop;
    let targetBot;
    if (chunk.cm && typeof chunk.cm.cursorCoords === 'function') {
      const cc = chunk.cm.cursorCoords(null, 'window');
      targetTop = cc.top;
      targetBot = cc.bottom;
    } else {
      const br = chunk.leftBoxEl.getBoundingClientRect();
      targetTop = br.top;
      targetBot = br.bottom;
    }
    const pad = 14;
    if (targetTop < paneRect.top + pad) {
      fusedLeftPaneEl.scrollTop = Math.max(0, fusedLeftPaneEl.scrollTop - (paneRect.top + pad - targetTop));
      scheduleDiffConnectorUpdate();
    } else if (targetBot > paneRect.bottom - pad) {
      fusedLeftPaneEl.scrollTop += targetBot - (paneRect.bottom - pad);
      scheduleDiffConnectorUpdate();
    }
  }

  function moveFocusAcrossChunkBoundary(ownerChunk, dir) {
    const pass = window.CodeMirror && window.CodeMirror.Pass;
    if (!isSectionsMode || !ownerChunk || !ownerChunk.cm) return pass;
    const cm = ownerChunk.cm;
    if (typeof cm.somethingSelected === 'function' && cm.somethingSelected()) return pass;
    if (cm.state && cm.state.completionActive) return pass;
    const cur = cm.getCursor();
    if (dir < 0) {
      if (cur.line > 0) return pass;
      if (typeof cm.cursorCoords === 'function' && typeof cm.charCoords === 'function') {
        const curLocal = cm.cursorCoords(cur, 'local');
        const topLocal = cm.charCoords({ line: 0, ch: 0 }, 'local');
        if (curLocal.top - topLocal.top > 4) return pass;
      }
    } else {
      const lastL = cm.lastLine();
      if (cur.line < lastL) return pass;
      if (typeof cm.cursorCoords === 'function' && typeof cm.charCoords === 'function') {
        const lastText = cm.getLine(lastL) || '';
        const curLocal = cm.cursorCoords(cur, 'local');
        const botLocal = cm.charCoords({ line: lastL, ch: lastText.length }, 'local');
        if (botLocal.top - curLocal.top > 4) return pass;
      }
    }

    const all = getRosterChunks();
    const idx = all.indexOf(ownerChunk);
    const target = idx >= 0 ? all[idx + (dir < 0 ? -1 : 1)] : null;
    if (!target || !target.cm) return pass;

    const tcm = target.cm;
    let destPos;
    if (dir < 0) {
      const tLast = tcm.lastLine();
      const tText = tcm.getLine(tLast) || '';
      destPos = { line: tLast, ch: Math.min(cur.ch, tText.length) };
      if (
        typeof cm.cursorCoords === 'function' &&
        typeof tcm.charCoords === 'function' &&
        typeof tcm.coordsChar === 'function'
      ) {
        const pageX = cm.cursorCoords(cur, 'page').left;
        const botPage = tcm.charCoords({ line: tLast, ch: tText.length }, 'page');
        if (botPage && botPage.bottom > botPage.top) {
          const mapped = tcm.coordsChar({ left: pageX, top: (botPage.top + botPage.bottom) * 0.5 }, 'page');
          if (mapped && typeof mapped.line === 'number') {
            destPos = { line: mapped.line, ch: mapped.ch };
          }
        }
      }
    } else {
      const tText = tcm.getLine(0) || '';
      destPos = { line: 0, ch: Math.min(cur.ch, tText.length) };
      if (
        typeof cm.cursorCoords === 'function' &&
        typeof tcm.charCoords === 'function' &&
        typeof tcm.coordsChar === 'function'
      ) {
        const pageX = cm.cursorCoords(cur, 'page').left;
        const topPage = tcm.charCoords({ line: 0, ch: 0 }, 'page');
        if (topPage && topPage.bottom > topPage.top) {
          const mapped = tcm.coordsChar({ left: pageX, top: (topPage.top + topPage.bottom) * 0.5 }, 'page');
          if (mapped && typeof mapped.line === 'number') {
            destPos = { line: mapped.line, ch: mapped.ch };
          }
        }
      }
    }

    setFocusedChunk(target);
    tcm.setCursor(destPos);
    try {
      tcm.focus();
    } catch (_e) {}
    ensureCursorVisibleInLeftPane(target);
  }

  function syncContinuousLineNumbers() {
    if (!isSectionsMode) return;
    let curLine = 1;
    const all = [defsChunk, ...interactionChunks];
    for (let i = 0; i < all.length; i++) {
      const cm = all[i].cm;
      if (!cm) continue;
      if (typeof cm.getOption === 'function' && typeof cm.setOption === 'function') {
        if (!cm.getOption('lineNumbers')) {
          cm.setOption('lineNumbers', true);
        }
        if (cm.getOption('firstLineNumber') !== curLine) {
          cm.setOption('firstLineNumber', curLine);
        }
      }
      const cnt = typeof cm.lineCount === 'function' ? Math.max(1, cm.lineCount()) : 1;
      curLine += cnt;
    }
    scheduleDiffConnectorUpdate();
  }

  function attachShowCodeButton(outEl, chunk) {
    if (!isSectionsMode || !outEl) return null;
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'rpt-show-code-btn';
    btn.textContent = '(show code)';
    btn.title = 'Scroll to this chunk in the definitions pane';
    btn.addEventListener('click', (ev) => {
      ev.preventDefault();
      ev.stopPropagation();
      scrollCodeChunkIntoView(chunk);
    });
    outEl.insertBefore(btn, outEl.firstChild);
    outEl.addEventListener('click', (ev) => {
      const t = ev.target;
      if (t && t.closest && t.closest('button, a, input, select, textarea')) return;
      setFocusedChunk(chunk);
    });
    return btn;
  }

  const defsChunk = makeChunkModel('definitions://', 'definitions', 'definitions');
  defsChunk.errorEl = defsErrorSlotEl;
  defsChunk.liveEl = defsLiveSlotEl;
  defsChunk.resultEl = defsResultWrapEl;
  defsChunk.statusNoteEl = defsStatusNoteEl;
  defsChunk.outputBodyEl = defsOutputBodyEl;
  defsChunk.railEl = defsOutEl;
  defsChunk.rightOutEl = defsOutEl;
  defsChunk.showCodeBtn = attachShowCodeButton(defsOutEl, defsChunk);
  const interactionChunks = [];
  const deletedChunkRecords = [];

  function syncDefsVisibility() {
    if (!defsOutEl) return;
    if (isSectionsMode) {
      defsOutEl.classList.add('has-visible-content');
      scheduleDiffConnectorUpdate();
      return;
    }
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
    chunk.el.classList.remove('is-clean', 'is-edited', 'is-running', 'is-error', 'is-stale', 'is-recovered');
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
    syncAggregateChecksPill();
  }

  function onChunkEditorChange(chunk) {
    if (!chunk.cm) return;
    syncContinuousLineNumbers();
    if (chunk.cm.getValue() !== chunk.lastRunSource) {
      chunk.dirty = true;
      markEditedFromChunk(chunk);
    }
  }

  function clearAllInteractionChunks() {
    for (const c of interactionChunks) {
      reparteeChunkCMByUri.delete(c.uri);
      if (c.leftBoxEl && c.leftBoxEl.parentNode) {
        c.leftBoxEl.parentNode.removeChild(c.leftBoxEl);
      }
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
    if (isSectionsMode && focusedChunk && focusedChunk !== defsChunk) {
      setFocusedChunk(defsChunk);
    }
    syncContinuousLineNumbers();
    syncAggregateChecksPill();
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
    const expectedParent = isSectionsMode && fusedLeftChunksEl ? fusedLeftChunksEl : outputEl;
    if (
      tombstoneEl &&
      tombstoneEl.parentNode === expectedParent &&
      typeof tombstoneEl.compareDocumentPosition === 'function'
    ) {
      for (let i = 0; i < interactionChunks.length; i++) {
        const liveEl = isSectionsMode ? interactionChunks[i].leftBoxEl : interactionChunks[i].railEl;
        if (liveEl && liveEl.parentNode === expectedParent) {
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
    const skipUndo = Boolean(opts && opts.noUndoRecord);
    const showTombstone = !skipUndo && !(opts && opts.skipTombstone) && savedSource.trim().length > 0;
    reparteeChunkCMByUri.delete(chunk.uri);

    const tombstoneParent = isSectionsMode && fusedLeftChunksEl ? fusedLeftChunksEl : outputEl;
    const tombstoneAnchor = isSectionsMode ? chunk.leftBoxEl : chunk.railEl;
    if (showTombstone && tombstoneParent && tombstoneAnchor && tombstoneAnchor.parentNode === tombstoneParent) {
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
      undoBtn.title = 'Restore this removed chunk';
      const dismissBtn = document.createElement('button');
      dismissBtn.type = 'button';
      dismissBtn.className = 'rpt-dismiss-tombstone-btn';
      dismissBtn.textContent = '×';
      dismissBtn.title = 'Dismiss';
      dismissBtn.setAttribute('aria-label', 'Dismiss removed chunk notice');

      tombstoneEl.appendChild(lbl);
      tombstoneEl.appendChild(preview);
      tombstoneEl.appendChild(undoBtn);
      tombstoneEl.appendChild(dismissBtn);
      tombstoneParent.insertBefore(tombstoneEl, tombstoneAnchor);

      const rec = {
        source: savedSource,
        fallbackIndex: idx,
        tombstoneEl,
        undoBtn,
        restore: () => {
          if (isEngineBusy()) return null;
          const restoreIdx = computeTombstoneInsertIndex(tombstoneEl, idx);
          const restored = insertInteractionChunk(savedSource, restoreIdx, {
            beforeNode: !isSectionsMode && tombstoneEl.parentNode === outputEl ? tombstoneEl : null,
            beforeLeftNode: isSectionsMode && tombstoneEl.parentNode === fusedLeftChunksEl ? tombstoneEl : null,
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
    } else if (!skipUndo && savedSource.trim().length > 0) {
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

    if (chunk.leftBoxEl && chunk.leftBoxEl.parentNode) {
      chunk.leftBoxEl.parentNode.removeChild(chunk.leftBoxEl);
    }
    if (chunk.railEl && chunk.railEl.parentNode) {
      chunk.railEl.parentNode.removeChild(chunk.railEl);
    }
    interactionChunks.splice(idx, 1);
    if (chunk.ran) {
      for (let j = idx; j < interactionChunks.length; j++) {
        interactionChunks[j].dirty = true;
        setChunkResultStale(interactionChunks[j], true);
        setChunkRail(interactionChunks[j], 'stale');
      }
    }
    if (isSectionsMode && focusedChunk === chunk && !(opts && opts.suppressAutoFocus)) {
      const nextFocus = interactionChunks[Math.min(idx, interactionChunks.length - 1)] || defsChunk;
      setFocusedChunk(nextFocus);
    }
    syncContinuousLineNumbers();
    syncAggregateChecksPill();
    notifyQuiescenceSubscribers();
    return true;
  }

  function handleBackspaceInChunk(ownerChunk) {
    const pass = window.CodeMirror && window.CodeMirror.Pass;
    const chunkRunning =
      ownerChunk && ownerChunk.railEl && ownerChunk.railEl.getAttribute('data-rpt-state') === 'running';
    if (!ownerChunk || !ownerChunk.cm || (isEngineBusy() && chunkRunning)) return pass;
    const cm = ownerChunk.cm;
    if (cm.getValue().length > 0) return pass;
    const idx = interactionChunks.indexOf(ownerChunk);
    if (idx < 0) return pass;
    const prevChunk = idx > 0 ? interactionChunks[idx - 1] : isSectionsMode ? defsChunk : null;
    deleteInteractionChunk(ownerChunk, {
      skipTombstone: true,
      noUndoRecord: true,
      suppressAutoFocus: true,
    });
    if (prevChunk && prevChunk.cm) {
      setFocusedChunk(prevChunk);
      const lastL = prevChunk.cm.lastLine();
      const lastTxt = prevChunk.cm.getLine(lastL) || '';
      prevChunk.cm.setCursor({ line: lastL, ch: lastTxt.length });
      try {
        prevChunk.cm.focus();
      } catch (_e) {}
      ensureCursorVisibleInLeftPane(prevChunk);
    } else if (!isSectionsMode && promptCM) {
      try {
        promptCM.focus();
      } catch (_e) {}
    }
  }

  function triggerAutoRunUpToChunk(targetChunk, followBottom) {
    if (!targetChunk) return;
    if (!isEngineBusy()) {
      runRepartee(false, {
        check: true,
        followBottom: Boolean(followBottom),
        upToChunk: targetChunk,
      });
      return;
    }
    const roster = getRosterChunks();
    if (
      !queuedAutoRunTargetChunk ||
      roster.indexOf(targetChunk) >= roster.indexOf(queuedAutoRunTargetChunk)
    ) {
      queuedAutoRunTargetChunk = targetChunk;
      queuedAutoRunFollowBottom = Boolean(followBottom);
    }
    const drain = () => {
      if (isEngineBusy()) return true;
      const nextTarget = queuedAutoRunTargetChunk;
      const nextFollow = queuedAutoRunFollowBottom;
      queuedAutoRunTargetChunk = null;
      queuedAutoRunFollowBottom = false;
      if (nextTarget && getRosterChunks().indexOf(nextTarget) >= 0) {
        setTimeout(() => {
          if (!isEngineBusy() && getRosterChunks().indexOf(nextTarget) >= 0) {
            runRepartee(false, {
              check: true,
              followBottom: nextFollow,
              upToChunk: nextTarget,
            });
          }
        }, 0);
      }
      return false;
    };
    quiescenceSubscribers.add(drain);
  }

  function handleEnterInSectionsChunk(ownerChunk) {
    const pass = window.CodeMirror && window.CodeMirror.Pass;
    if (!isSectionsMode || !ownerChunk || !ownerChunk.cm) return pass;
    const cm = ownerChunk.cm;
    if (typeof cm.somethingSelected === 'function' && cm.somethingSelected()) return pass;
    if (cm.state && cm.state.completionActive) return pass;
    const cur = cm.getCursor();
    const lastL = cm.lastLine();
    if (lastL < 1 || cur.line !== lastL) return pass;
    if ((cm.getLine(lastL) || '').trim() !== '') return pass;

    let lastNonBlank = lastL - 1;
    while (lastNonBlank >= 0 && (cm.getLine(lastNonBlank) || '').trim() === '') {
      lastNonBlank--;
    }
    if (lastNonBlank < 0) return pass;

    if (typeof cm.getStateAfter === 'function') {
      const st = cm.getStateAfter(lastNonBlank, true);
      if (!st || st.inString !== false || st.commentNestingDepth > 0) return pass;
      if (!st.lineState || !Array.isArray(st.lineState.tokens) || st.lineState.tokens.length > 0) {
        return pass;
      }
      const mode = typeof cm.getMode === 'function' ? cm.getMode() : null;
      if (mode && typeof mode.indent === 'function' && typeof mode.copyState === 'function') {
        const ind = mode.indent(mode.copyState(st), '', '');
        if (typeof ind === 'number' && ind > 0) return pass;
      }
    }

    const prefixLines = [];
    for (let l = 0; l <= lastNonBlank; l++) {
      prefixLines.push(cm.getLine(l) || '');
    }
    const prefixSrc = prefixLines.join('\n');
    if (!prefixSrc.trim()) return pass;

    const isTypeQuery =
      ownerChunk !== defsChunk &&
      typeof staticPyret.parseStaticReparteeTypeQuery === 'function' &&
      staticPyret.parseStaticReparteeTypeQuery(prefixSrc) !== null;
    if (!isTypeQuery) {
      if (typeof staticPyret.staticSurfaceParse !== 'function') return pass;
      try {
        const ast = staticPyret.staticSurfaceParse(prefixSrc, ownerChunk.uri || 'section');
        if (!ast || !ast.block || !Array.isArray(ast.block.stmts) || ast.block.stmts.length === 0) {
          return pass;
        }
      } catch (_e) {
        return pass;
      }
    }

    const endOfContentCh = (cm.getLine(lastNonBlank) || '').length;
    const endOfDocCh = (cm.getLine(lastL) || '').length;
    cm.replaceRange('', { line: lastNonBlank, ch: endOfContentCh }, { line: lastL, ch: endOfDocCh });

    const curIdx = ownerChunk === defsChunk ? -1 : interactionChunks.indexOf(ownerChunk);
    const insertAt = curIdx >= 0 ? curIdx + 1 : 0;
    const wasLast = insertAt === interactionChunks.length;
    const created = insertInteractionChunk('', insertAt, { focus: true });
    ensureCursorVisibleInLeftPane(created);
    triggerAutoRunUpToChunk(ownerChunk, wasLast);
  }

  function makeEditableInteractionCM(mountEl, initialText, ownerChunk) {
    let cm = null;
    if (window.CPO && typeof window.CPO.makeEditor === 'function' && window.$) {
      const ed = window.CPO.makeEditor(window.$(mountEl), {
        simpleEditor: true,
        runButton: false,
        initial: initialText,
        cmOptions: { viewportMargin: Infinity, scrollPastEnd: false, lineNumbers: isSectionsMode },
        run: () => {
          if (!isEngineBusy()) runRepartee(false);
        },
      });
      cm = ed && ed.cm ? ed.cm : null;
    }
    if (!cm) {
      cm = window.CodeMirror(mountEl, {
        mode: 'pyret',
        lineNumbers: isSectionsMode,
        indentUnit: 2,
        viewportMargin: Infinity,
        scrollPastEnd: false,
        value: initialText,
      });
    }
    if (typeof cm.setOption === 'function') {
      cm.setOption('scrollPastEnd', false);
      if (isSectionsMode) {
        cm.setOption('lineNumbers', true);
        cm.setOption('scrollbarStyle', 'null');
        cm.setOption('rulers', false);
      }
    }
    const existingKeys = (typeof cm.getOption === 'function' && cm.getOption('extraKeys')) || {};
    const mergedKeys = Object.assign({}, existingKeys, {
      'Ctrl-Enter': () => {
        runFromShortcut(ownerChunk, false);
      },
      'Cmd-Enter': () => {
        runFromShortcut(ownerChunk, false);
      },
      'Shift-Enter': () => {
        runFromShortcut(ownerChunk, false);
      },
      'Shift-Ctrl-Enter': () => {
        runFromShortcut(ownerChunk, true);
      },
      'Shift-Cmd-Enter': () => {
        runFromShortcut(ownerChunk, true);
      },
      F7: () => {
        runFromShortcut(ownerChunk, false);
      },
      'Alt-Enter': () => {
        if (isEngineBusy() || !ownerChunk) return;
        const curIdx = interactionChunks.indexOf(ownerChunk);
        const at = curIdx >= 0 ? curIdx + 1 : interactionChunks.length;
        const created = insertInteractionChunk('', at, { focus: true });
        ensureCursorVisibleInLeftPane(created);
      },
      Backspace: () => handleBackspaceInChunk(ownerChunk),
      ...(isSectionsMode
        ? {
            Enter: () => handleEnterInSectionsChunk(ownerChunk),
            Up: () => moveFocusAcrossChunkBoundary(ownerChunk, -1),
            Down: () => moveFocusAcrossChunkBoundary(ownerChunk, 1),
          }
        : {}),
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
    const chunkKind = isSectionsMode ? 'section' : 'interaction';
    const uri = isSectionsMode ? 'section-' + num : 'interactions-' + num;
    if (isSectionsMode) {
      ensureFusedSectionsLayoutInitialized();
    }
    const chunk = makeChunkModel(id, chunkKind, uri);
    chunk.sectionMeta = opts && typeof opts.sectionMeta === 'string' ? opts.sectionMeta : '';

    const wrap = document.createElement('div');
    wrap.className = isSectionsMode ? 'rpt-fused-out-chunk' : 'echo-container';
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

    let leftBoxEl = null;
    if (isSectionsMode) {
      leftBoxEl = document.createElement('div');
      leftBoxEl.className = 'rpt-fused-chunk';
      leftBoxEl.appendChild(cmMount);
      leftBoxEl.appendChild(actions);
      leftBoxEl.addEventListener('mousedown', () => {
        setFocusedChunk(chunk);
      });
    } else {
      echo.appendChild(sign);
      echo.appendChild(cmMount);
      echo.appendChild(actions);
    }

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
    if (!isSectionsMode) {
      wrap.appendChild(echo);
    }
    wrap.appendChild(errorEl);
    wrap.appendChild(liveEl);
    wrap.appendChild(resultEl);
    const showCodeBtn = attachShowCodeButton(wrap, chunk);

    if (isSectionsMode && fusedLeftChunksEl && leftBoxEl) {
      const explicitLeftBefore =
        opts && opts.beforeLeftNode && opts.beforeLeftNode.parentNode === fusedLeftChunksEl
          ? opts.beforeLeftNode
          : null;
      if (explicitLeftBefore) {
        fusedLeftChunksEl.insertBefore(leftBoxEl, explicitLeftBefore);
      } else if (
        targetIdx < interactionChunks.length &&
        interactionChunks[targetIdx].leftBoxEl &&
        interactionChunks[targetIdx].leftBoxEl.parentNode === fusedLeftChunksEl
      ) {
        fusedLeftChunksEl.insertBefore(leftBoxEl, interactionChunks[targetIdx].leftBoxEl);
      } else {
        fusedLeftChunksEl.appendChild(leftBoxEl);
      }
    }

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

    chunk.el = isSectionsMode ? leftBoxEl : echo;
    chunk.leftBoxEl = leftBoxEl;
    chunk.rightOutEl = wrap;
    chunk.showCodeBtn = showCodeBtn;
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
    cm.on('focus', () => setFocusedChunk(chunk));
    chunk.cm = cm;
    reparteeChunkCMByUri.set(uri, cm);
    interactionChunks.splice(targetIdx, 0, chunk);
    syncContinuousLineNumbers();
    for (let j = targetIdx + 1; j < interactionChunks.length; j++) {
      interactionChunks[j].dirty = true;
      setChunkResultStale(interactionChunks[j], true);
      setChunkRail(interactionChunks[j], 'stale');
    }
    notifyQuiescenceSubscribers();
    const shouldFocus = Boolean(opts && opts.focus);
    if (shouldFocus) {
      setFocusedChunk(chunk);
      try {
        cm.focus();
      } catch (_e) {}
      ensureCursorVisibleInLeftPane(chunk);
    }
    setTimeout(() => {
      try {
        refreshSingleCM(cm);
        if (shouldFocus) {
          setFocusedChunk(chunk);
          cm.focus();
          ensureCursorVisibleInLeftPane(chunk);
        }
      } catch (_e) {}
    }, 0);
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
      const previewImg =
        previewVal && rt.isAdtVal && rt.isAdtVal(previewVal) && previewVal.$name === 'reactor-view-image'
          ? previewVal.fields[0]
          : previewVal;
      if (previewImg !== undefined && rt.isImageVal && rt.isImageVal(previewImg)) {
        const dims = rt.getImageDims ? rt.getImageDims(previewImg) : { w: 1, h: 1 };
        const realW = Math.max(1, Math.ceil(dims.w || 1));
        const realH = Math.max(1, Math.ceil(dims.h || 1));
        const previewCanvas = document.createElement('canvas');
        previewCanvas.className = 'pyret-image-canvas rpt-reactor-preview-clickable';
        rt.renderImageOnCanvas(previewImg, previewCanvas);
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
        rt.isAdtVal &&
        rt.isAdtVal(previewVal) &&
        previewVal.$name === 'reactor-view-state'
      ) {
        const stateWrap = document.createElement('div');
        stateWrap.className = 'rpt-reactor-preview-clickable';
        stateWrap.appendChild(await renderValueOutputSpan(rt, previewVal.fields[0], active, cycleState));
        stateWrap.addEventListener('click', (ev) => {
          if (interactBtn.disabled) return;
          ev.preventDefault();
          ev.stopPropagation();
          startReactorCardInteraction(rt, val, errMount);
        });
        previewBox.appendChild(stateWrap);
      }
    } catch (previewErr) {
      if (errMount) {
        const pMsg = extractErrorMessage(previewErr);
        errMount.style.display = 'block';
        errMount.appendChild(
          renderErrorsDOM([pMsg], previewErr, lastAcceptedDefsSrc, buildCombinedSourcesMap())
        );
      }
    }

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

  function computeReparteeStartIndex(rosterOpt) {
    const all = rosterOpt || getRosterChunks();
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

    const fullRoster = getRosterChunks();
    let all = fullRoster;
    if (runOpts && runOpts.upToChunk) {
      const cutIdx = fullRoster.indexOf(runOpts.upToChunk);
      if (cutIdx >= 0) {
        all = fullRoster.slice(0, cutIdx + 1);
      }
    }
    let startIndex = forceFromTop ? 0 : computeReparteeStartIndex(all);
    if (startIndex >= all.length) {
      return { ok: true };
    }

    if (startIndex === 0) {
      clearPreviousRunHighlights();
      activeReactorHistory = [];
      activeExtraSources = Object.assign(Object.create(null), persistentVirtualFiles);
      activeExtraCsvResources = Object.create(null);
      activePrefetchState = { usedHostFs: false };
    } else {
      Object.assign(activeExtraSources, persistentVirtualFiles);
      clearActiveHighlightMarks();
    }

    const myRunId = ++activeRunId;
    const shareUrl =
      customDefsUri ||
      (startIndex === 0 ? detectCurrentShareUrl() : (lastAcceptedShareUrl || detectCurrentShareUrl()));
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
        if (ck.kind !== 'definitions') {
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
        recoverWithTemplates: recoverWithTemplatesEnabled,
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
            if (chunkModel.kind !== 'definitions') {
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
          chunkModel.lastCheckSummary = null;
          chunkModel.lastOutcome = tqOut;
          lastExecutedOutcome = tqOut;
          syncAggregateChecksPill();
          continue;
        }

        if (entry.tag === 'compile-error' || entry.tag === 'run-error') {
          clearNode(chunkModel.errorEl);
          setChunkVisualState(chunkModel, 'error', 'Run failed');
          chunkModel.ran = false;
          const isBreak = entry.tag === 'run-error' && Boolean(entry.isUserBreak);
          const msg = isBreak ? 'Program stopped by user' : extractErrorMessage(entry.error || entry.message);
          if (chunkModel.errorEl) {
            if (entry.tag === 'compile-error' && entry.eagerTemplateHit) {
              const haltNote = document.createElement('div');
              haltNote.className = 'rpt-template-recovery-banner is-halted';
              haltNote.textContent =
                'Static type error — substituted ... was reached eagerly at top-level, stopping later sections.';
              chunkModel.errorEl.appendChild(haltNote);
            }
            const errDom = renderErrorsDOM(
              [msg],
              isBreak ? null : entry.error,
              curDefsSrc,
              buildCombinedSourcesMap(),
              chunkModel.kind !== 'definitions' ? rosterDescriptors[step.index].source : undefined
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
          chunkModel.lastCheckSummary = null;
          const errOut = { ok: false, errors: [msg] };
          chunkModel.lastOutcome = errOut;
          lastExecutedOutcome = errOut;
          syncAggregateChecksPill();
          maybeScroll();
          continue;
        }

        if (entry.tag === 'run-success') {
          clearNode(chunkModel.errorEl);
          const recInfo = entry.templateRecovery;
          if (recInfo && chunkModel.errorEl) {
            const banner = document.createElement('div');
            banner.className = 'rpt-template-recovery-banner';
            const lead = document.createElement('strong');
            lead.textContent = 'Type error reported — run continued via ... substitution:';
            banner.appendChild(lead);
            for (const sub of recInfo.substitutions) {
              const chip = document.createElement('code');
              chip.className = 'rpt-template-chip';
              const subOff =
                sub.loc && sub.loc.source ? getSectionLineOffsetForSource(sub.loc.source) : 0;
              const lineStr =
                sub.loc && typeof sub.loc.startLine === 'number'
                  ? 'line ' + (sub.loc.startLine + subOff) + ':' + sub.loc.startColumn
                  : '';
              const snip = sub.originalSnippet ? sub.originalSnippet.replace(/\s+/g, ' ') : sub.originalLabel;
              chip.textContent = '... ← ' + snip + (lineStr ? ' (' + lineStr + ')' : '');
              banner.appendChild(chip);
            }
            chunkModel.errorEl.appendChild(banner);
            for (const diag of recInfo.diagnostics) {
              const dMsg = extractErrorMessage(diag.error || diag.message);
              const errDom = renderErrorsDOM(
                [dMsg],
                diag.error,
                curDefsSrc,
                buildCombinedSourcesMap(),
                chunkModel.kind !== 'definitions' ? rosterDescriptors[step.index].source : undefined
              );
              chunkModel.errorEl.appendChild(errDom);
            }
          }
          const nextFrag = document.createDocumentFragment();
          if (chunkModel.liveEl) {
            while (chunkModel.liveEl.firstChild) {
              nextFrag.appendChild(chunkModel.liveEl.firstChild);
            }
          }
          let visibleCount = nextFrag.childNodes.length;

          if (isSectionsMode) {
            if (Array.isArray(entry.definedTypes)) {
              for (const dt of entry.definedTypes) {
                const row = document.createElement('div');
                row.className = 'rpt-sig-row cm-s-default';
                row.appendChild(makeSyntaxHighlightedCMBlock(dt.defText));
                nextFrag.appendChild(row);
                visibleCount++;
              }
            }
            if (Array.isArray(entry.definedFunctions)) {
              for (const df of entry.definedFunctions) {
                const row = document.createElement('div');
                row.className = 'rpt-sig-row cm-s-default';
                row.appendChild(makeSyntaxHighlightedCMBlock(df.name + ' :: ' + df.multilineTypeText));
                nextFrag.appendChild(row);
                visibleCount++;
              }
            }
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
          }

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
            if (checkDefs && (entry.checkSummary && (!isSectionsMode || entry.checkSummary.total > 0) || (!isSectionsMode && entry.hasCheckLog))) {
              const summary = entry.checkSummary || { total: 0, passed: 0, failed: 0, blocks: [] };
              const chkDom = await renderCheckSummaryDOM(
                entry.runtime,
                summary,
                curDefsSrc,
                buildCombinedSourcesMap()
              );
              nextFrag.appendChild(chkDom);
              visibleCount++;
            } else if (!isSectionsMode) {
              const doneMarker = document.createElement('span');
              doneMarker.className = 'check-results-done-rendering';
              nextFrag.appendChild(doneMarker);
            }
          } else {
            if (!isSectionsMode) {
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
          if (recInfo) {
            setChunkVisualState(chunkModel, 'recovered', 'Type error — continued via ... template substitution');
          } else {
            setChunkVisualState(chunkModel, 'clean', 'Up to date');
          }
          chunkModel.dirty = false;
          chunkModel.ran = true;
          chunkModel.lastRunSource = rosterDescriptors[step.index].source;
          if (step.index === 0) {
            lastAcceptedDefsSrc = curDefsSrc;
          }
          activeRuntime = entry.runtime;
          window.THE_RUNTIME = entry.runtime;
          if (chunkModel.kind === 'definitions') syncDefsVisibility();

          chunkModel.lastCheckSummary = entry.checkSummary || null;
          const okOut = recInfo
            ? { ok: true, recoveredWithTemplate: true, templateRecovery: recInfo, checkSummary: entry.checkSummary }
            : { ok: true, checkSummary: entry.checkSummary };
          chunkModel.lastOutcome = okOut;
          lastExecutedOutcome = okOut;
          syncAggregateChecksPill();
          scheduleDiffConnectorUpdate();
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
        syncAggregateChecksPill();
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
    defsChunk.lastCheckSummary = null;
    setChunkStatusNotice(defsChunk, null, '', '');
    setChunkResultStale(defsChunk, false);
    syncDefsVisibility();
    syncAggregateChecksPill();
    defsChunk.dirty = true;
    defsChunk.ran = false;
    return await runRepartee(true, Object.assign({ overrideDefsSrc: src }, opts));
  }

  async function runInteractionProgrammatic(src) {
    const chunk = addInteractionChunk(String(src || ''));
    const res = await runRepartee(false);
    return chunk.lastOutcome || res;
  }

  function refreshSingleCM(cm) {
    if (!cm || typeof cm.refresh !== 'function') return;
    try {
      if (cm.display) {
        cm.display.cachedTextHeight = null;
        cm.display.cachedCharWidth = null;
        cm.display.cachedPaddingH = null;
        cm.display.scrollbarsClipped = false;
        if (isSectionsMode && cm.display.sizer) {
          cm.display.sizer.style.marginBottom = '0px';
        }
      }
      cm.refresh();
    } catch (_e) {}
  }

  function refreshAllEditors() {
    const defsCM = getDefinitionsCM();
    refreshSingleCM(defsCM);
    refreshSingleCM(promptCM);
    for (const c of interactionChunks) {
      refreshSingleCM(c.cm);
    }
    scheduleDiffConnectorUpdate();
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

  function doInteractiveToolbarRun(forceFromTop, extraRunOpts) {
    if (CPO.events && typeof CPO.events.triggerOnRun === 'function') {
      CPO.events.triggerOnRun();
    }
    const all = getRosterChunks();
    const nextStart = computeReparteeStartIndex();
    const shouldForceTop = Boolean(forceFromTop) || nextStart >= all.length;
    return runRepartee(shouldForceTop, Object.assign({ check: true }, extraRunOpts || null));
  }

  async function runFromShortcut(originChunk, forceFromTop) {
    if (isEngineBusy()) {
      return { ok: false, errors: ['Busy'] };
    }
    const allBefore = getRosterChunks();
    const activeChunk = originChunk || focusedChunk;
    const wasOnLastChunk =
      isSectionsMode && allBefore.length > 0 && activeChunk === allBefore[allBefore.length - 1];
    const hadContentInLastChunk =
      activeChunk === defsChunk ||
      Boolean(activeChunk && activeChunk.cm && activeChunk.cm.getValue().trim().length > 0);
    const res = await doInteractiveToolbarRun(forceFromTop, {
      followBottom: wasOnLastChunk,
    });
    if (wasOnLastChunk && hadContentInLastChunk && !isEngineBusy()) {
      const allAfter = getRosterChunks();
      if (allAfter.length > 0 && allAfter[allAfter.length - 1] === activeChunk) {
        const nextChunk = insertInteractionChunk('', interactionChunks.length, { focus: true });
        ensureCursorVisibleInLeftPane(nextChunk);
        scrollReplBottom();
      }
    }
    return res;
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
        kind: c.kind,
        uri: c.uri,
        sectionMeta: c.sectionMeta || '',
        firstLineNumber: c.cm && typeof c.cm.getOption === 'function' ? c.cm.getOption('firstLineNumber') : 1,
        source: c.cm ? c.cm.getValue() : '',
        dirty: c.dirty,
        ran: c.ran,
        state: c.railEl ? c.railEl.getAttribute('data-rpt-state') : null,
        recovered: Boolean(c.lastOutcome && c.lastOutcome.recoveredWithTemplate),
        stale: Boolean(
          c.resultEl &&
            (c.resultEl.classList.contains('rpt-stale') || c.resultEl.getAttribute('data-rpt-stale') === 'true')
        ),
        hasRenderedOutput: Boolean(c.hasRenderedOutput),
        staleNotice:
          c.statusNoteEl && c.statusNoteEl.style.display !== 'none' ? c.statusNoteEl.textContent : null,
      })),
    isSectionsMode,
    getRecoverWithTemplates: () => recoverWithTemplatesEnabled,
    setRecoverWithTemplates: (enabled) => {
      recoverWithTemplatesEnabled = Boolean(enabled);
      return recoverWithTemplatesEnabled;
    },
    setVirtualFiles: (files) => {
      persistentVirtualFiles = Object.create(null);
      if (files && typeof files === 'object') {
        for (const k of Object.keys(files)) {
          persistentVirtualFiles[k] = String(files[k]);
        }
      }
      reparteeRunner.resetAll();
      defsChunk.dirty = true;
      defsChunk.ran = false;
    },
    getVirtualFiles: () => Object.assign({}, persistentVirtualFiles),
    getHeaderSource: () => {
      const defsCM = getDefinitionsCM();
      return defsCM ? defsCM.getValue() : '';
    },
    setHeaderSource: (src) => {
      const defsCM = getDefinitionsCM();
      if (defsCM) defsCM.setValue(String(src || ''));
    },
    serializeSectionedProgram: () => {
      const defsCM = getDefinitionsCM();
      const hdr = defsCM ? defsCM.getValue() : '';
      const secs = interactionChunks.map((c) => ({
        meta: c.sectionMeta || '',
        source: c.cm ? c.cm.getValue() : '',
      }));
      if (typeof staticPyret.serializeSectionsToSource === 'function') {
        return staticPyret.serializeSectionsToSource(hdr, secs);
      }
      return [hdr].concat(secs.map((s) => '@section: ' + JSON.stringify(s.meta) + '\n' + s.source)).join('\n');
    },
    loadSectionedProgram: async (rawSource, opts) => {
      if (isEngineBusy()) {
        stopCurrentRun();
      }
      const srcStr = String(rawSource || '');
      const parsed =
        typeof staticPyret.splitSourceOnSections === 'function'
          ? staticPyret.splitSourceOnSections(srcStr)
          : { headerSource: srcStr, sections: [] };
      if (opts && typeof opts.uri === 'string') {
        customDefsUri = opts.uri;
      }
      const defsCM = getDefinitionsCM();
      if (defsCM) {
        defsCM.setValue(parsed.headerSource);
        defsCM.refresh();
      }
      clearAllInteractionChunks();
      clearNode(defsChunk.errorEl);
      clearNode(defsChunk.liveEl);
      clearNode(defsChunk.outputBodyEl);
      defsChunk.hasRenderedOutput = false;
      defsChunk.lastCheckSummary = null;
      setChunkStatusNotice(defsChunk, null, '', '');
      setChunkResultStale(defsChunk, false);
      syncDefsVisibility();
      syncAggregateChecksPill();
      reparteeRunner.resetAll();
      defsChunk.dirty = true;
      defsChunk.ran = false;
      for (let i = 0; i < parsed.sections.length; i++) {
        const sec = parsed.sections[i];
        insertInteractionChunk(sec.source, interactionChunks.length, {
          sectionMeta: sec.meta,
          focus: false,
        });
      }
      refreshAllEditors();
      syncContinuousLineNumbers();
      setFocusedChunk(interactionChunks[0] || defsChunk);
      setTimeout(() => {
        refreshAllEditors();
      }, 0);
      if (!opts || opts.autoRun !== false) {
        return await runRepartee(true, { check: true });
      }
      return { ok: true };
    },
    focusChunk: (index) => {
      const all = getRosterChunks();
      if (index >= 0 && index < all.length) {
        setFocusedChunk(all[index]);
        return true;
      }
      return false;
    },
    showCodeForChunk: (index) => {
      const all = getRosterChunks();
      if (index >= 0 && index < all.length) {
        scrollCodeChunkIntoView(all[index]);
        return true;
      }
      return false;
    },
    getFocusedChunkIndex: () => getRosterChunks().indexOf(focusedChunk),
    getAggregateChecksSummary: () => {
      const agg = computeAggregateChecksSummary();
      return {
        total: agg.total,
        passed: agg.passed,
        failed: agg.failed,
        anyStale: agg.anyStale,
        visible: Boolean(aggChecksLiEl && aggChecksLiEl.style.display !== 'none'),
        pillText: aggChecksBtnEl ? aggChecksBtnEl.textContent : '',
      };
    },
    isQuiescent: () => !isEngineBusy(),
    runner: reparteeRunner,
  };

  function ensureFusedSectionsLayoutInitialized() {
    if (!isSectionsMode || fusedLeftChunksEl) return;
    document.body.classList.add('rpt-sections-layout');
    const mainEl = document.getElementById('main');
    const mainEditorPane = document.querySelector('#main > .replMain');
    if (mainEl) {
      fusedLeftPaneEl = document.createElement('div');
      fusedLeftPaneEl.className = 'rpt-fused-left-pane';
      fusedLeftChunksEl = document.createElement('div');
      fusedLeftChunksEl.className = 'rpt-fused-left-chunks';
      fusedLeftPaneEl.appendChild(fusedLeftChunksEl);

      const defsBox = document.createElement('div');
      defsBox.className = 'rpt-fused-chunk rpt-fused-defs';
      if (mainEditorPane) {
        defsBox.appendChild(mainEditorPane);
      }
      const defsActions = document.createElement('span');
      defsActions.className = 'rpt-actions';
      const defsInsBelowBtn = document.createElement('button');
      defsInsBelowBtn.type = 'button';
      defsInsBelowBtn.className = 'rpt-action-btn rpt-insert-below';
      defsInsBelowBtn.title = 'Insert chunk below (Alt+Enter)';
      defsInsBelowBtn.setAttribute('aria-label', 'Insert chunk below');
      defsInsBelowBtn.textContent = '+↓';
      defsInsBelowBtn.addEventListener('click', (ev) => {
        ev.preventDefault();
        ev.stopPropagation();
        if (isEngineBusy()) return;
        insertInteractionChunk('', 0, { focus: true });
      });
      defsActions.appendChild(defsInsBelowBtn);
      defsBox.appendChild(defsActions);
      defsBox.addEventListener('mousedown', () => {
        setFocusedChunk(defsChunk);
      });
      fusedLeftChunksEl.appendChild(defsBox);
      defsChunk.leftBoxEl = defsBox;
      defsChunk.insertBelowBtn = defsInsBelowBtn;

      const fusedTailSpaceEl = document.createElement('div');
      fusedTailSpaceEl.className = 'rpt-fused-tail-space';
      fusedTailSpaceEl.title = 'Click to add a new chunk';
      fusedLeftPaneEl.appendChild(fusedTailSpaceEl);

      const handleTrailingBlankClick = (ev) => {
        if (isEngineBusy()) return;
        const sel = window.getSelection && window.getSelection();
        if (sel && String(sel).length > 0) return;
        if (
          ev.target === fusedTailSpaceEl ||
          ((ev.target === fusedLeftPaneEl || ev.target === fusedLeftChunksEl) &&
            ev.clientY >= fusedLeftChunksEl.getBoundingClientRect().bottom - 2)
        ) {
          const created = insertInteractionChunk('', interactionChunks.length, { focus: true });
          ensureCursorVisibleInLeftPane(created);
        }
      };
      fusedLeftPaneEl.addEventListener('click', handleTrailingBlankClick);

      mainEl.insertBefore(fusedLeftPaneEl, replPaneEl || mainEl.firstChild);

      const svgNs = 'http://www.w3.org/2000/svg';
      diffConnectorSvg = document.createElementNS(svgNs, 'svg');
      diffConnectorSvg.setAttribute('class', 'rpt-diff-connector-svg');
      diffRibbonFillEl = document.createElementNS(svgNs, 'path');
      diffRibbonFillEl.setAttribute('fill', 'rgba(96, 165, 250, 0.065)');
      diffRibbonTopEl = document.createElementNS(svgNs, 'path');
      diffRibbonTopEl.setAttribute('fill', 'none');
      diffRibbonTopEl.setAttribute('stroke', 'rgba(96, 165, 250, 0.85)');
      diffRibbonTopEl.setAttribute('stroke-width', '1.5');
      diffRibbonBotEl = document.createElementNS(svgNs, 'path');
      diffRibbonBotEl.setAttribute('fill', 'none');
      diffRibbonBotEl.setAttribute('stroke', 'rgba(96, 165, 250, 0.85)');
      diffRibbonBotEl.setAttribute('stroke-width', '1.5');
      diffConnectorSvg.appendChild(diffRibbonFillEl);
      diffConnectorSvg.appendChild(diffRibbonTopEl);
      diffConnectorSvg.appendChild(diffRibbonBotEl);
      mainEl.appendChild(diffConnectorSvg);

      fusedLeftPaneEl.addEventListener('scroll', scheduleDiffConnectorUpdate, { passive: true });
      if (replContainerEl) {
        replContainerEl.addEventListener('scroll', scheduleDiffConnectorUpdate, { passive: true });
      }
      window.addEventListener('resize', scheduleDiffConnectorUpdate);
      if (typeof ResizeObserver === 'function') {
        const ro = new ResizeObserver(() => scheduleDiffConnectorUpdate());
        ro.observe(fusedLeftChunksEl);
        if (outputEl) ro.observe(outputEl);
      }
    }
    const defsCM = getDefinitionsCM();
    if (defsCM && typeof defsCM.setOption === 'function') {
      defsCM.setOption('viewportMargin', Infinity);
      defsCM.setOption('scrollPastEnd', false);
      defsCM.setOption('lineNumbers', true);
      defsCM.setOption('foldGutter', false);
      defsCM.setOption('gutters', ['CodeMirror-linenumbers']);
      defsCM.setOption('scrollbarStyle', 'null');
      defsCM.setOption('rulers', false);
      refreshSingleCM(defsCM);
    }
    if (typeof document !== 'undefined' && document.fonts && typeof document.fonts.ready === 'object') {
      document.fonts.ready.then(() => {
        refreshAllEditors();
      }).catch(() => {});
    }
    syncDefsVisibility();
    if (!focusedChunk) {
      setFocusedChunk(defsChunk);
    }
  }

  function finishBoot() {
    const defsCM = getDefinitionsCM();
    if (isSectionsMode) {
      ensureFusedSectionsLayoutInitialized();
    }
    if (defsCM) {
      defsChunk.cm = defsCM;
      defsCM.on('change', () => onChunkEditorChange(defsChunk));
      defsCM.on('focus', () => setFocusedChunk(defsChunk));
      installPasteAutoCorrect(defsCM);
      const curKeys = (typeof defsCM.getOption === 'function' && defsCM.getOption('extraKeys')) || {};
      const nextKeys = Object.assign({}, curKeys, {
        'Shift-Enter': () => {
          runFromShortcut(defsChunk, false);
        },
        'Shift-Ctrl-Enter': () => {
          runFromShortcut(defsChunk, true);
        },
        'Shift-Cmd-Enter': () => {
          runFromShortcut(defsChunk, true);
        },
        'Ctrl-Enter': () => {
          runFromShortcut(defsChunk, false);
        },
        'Cmd-Enter': () => {
          runFromShortcut(defsChunk, false);
        },
        F7: () => {
          runFromShortcut(defsChunk, false);
        },
        ...(isSectionsMode
          ? {
              Enter: () => handleEnterInSectionsChunk(defsChunk),
              'Alt-Enter': () => {
                if (!isEngineBusy()) {
                  const created = insertInteractionChunk('', 0, { focus: true });
                  ensureCursorVisibleInLeftPane(created);
                }
              },
              Up: () => moveFocusAcrossChunkBoundary(defsChunk, -1),
              Down: () => moveFocusAcrossChunkBoundary(defsChunk, 1),
            }
          : {}),
      });
      if (typeof defsCM.setOption === 'function') {
        defsCM.setOption(
          'extraKeys',
          window.CodeMirror && typeof window.CodeMirror.normalizeKeyMap === 'function'
            ? window.CodeMirror.normalizeKeyMap(nextKeys)
            : nextKeys
        );
      }
      syncContinuousLineNumbers();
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
        if (isSectionsMode && fusedLeftPaneEl) {
          fusedLeftPaneEl.style.width = leftPct + '%';
        } else {
          $('.replMain').css('width', leftPct + '%');
        }
        if (CPO.editor && typeof CPO.editor.refresh === 'function') CPO.editor.refresh();
        replWidget.refresh();
        scheduleDiffConnectorUpdate();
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
          if (isSectionsMode && fusedLeftPaneEl) {
            fusedLeftPaneEl.style.width = leftWidth + 'px';
          } else {
            $('.replMain').css('width', leftWidth + 'px');
          }
          if (CPO.editor && typeof CPO.editor.refresh === 'function') CPO.editor.refresh();
          replWidget.refresh();
          scheduleDiffConnectorUpdate();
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
          if (e && (e.defaultPrevented || (e.target && e.target.closest && e.target.closest('.CodeMirror')))) {
            return;
          }
          runFromShortcut(focusedChunk, false);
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
    syncAggregateChecksPill();
    if (typeof CPO.say === 'function') {
      CPO.say('Static Pyret loaded and ready.');
    }
    window.STATIC_PYRET_BOOT_READY = true;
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
