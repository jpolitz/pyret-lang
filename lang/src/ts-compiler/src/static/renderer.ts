import { jsnums } from '../interop/js-numbers';
import type {
  CallTraceNode,
  CallTraceResult,
  CheckSummary,
  PyretChunkOutcome,
  PyretEvaluator,
  PyretRuntimeHooks,
  ReactorFrameView,
  ReactorPort,
  StaticReparteeTemplateRecoveryInfo,
} from './evaluator';

export interface PyretLocInfo {
  readonly source: string;
  readonly startLine: number;
  readonly startCol: number;
  readonly endLine: number;
  readonly endCol: number;
}

export interface PyretRenderContext {
  readonly document: any;
  readonly runtime: any;
  renderValue(val: unknown, opts?: RenderValueOptions): Promise<any>;
}

export type OpaqueValueRenderer = (
  innerValue: any,
  opaqueValue: any,
  ctx: PyretRenderContext
) => any | Promise<any>;

export type CustomValueRenderer = (
  value: any,
  ctx: PyretRenderContext
) => any | Promise<any>;

export interface CreatePyretRendererOptions {
  readonly document?: any;
  readonly styleTarget?: any;
  readonly injectStyles?: boolean;
  readonly modalContainer?: any;
  readonly theme?: 'light' | 'dark';
  readonly tablePageSize?: number;
  readonly compactChecks?: boolean;
  readonly sources?: Readonly<Record<string, string>>;
  readonly onHighlightLoc?: (loc: PyretLocInfo) => void;
  readonly codeHighlighter?: (code: string, startLine?: number) => any;
  readonly transformImageUrl?: (url: string) => string;
  readonly vegaLib?: any;
  readonly evaluator?: PyretEvaluator;
}

export interface RenderValueOptions {
  readonly runtime?: any;
  readonly isRepr?: boolean;
}

export interface RenderCheckOptions {
  readonly runtime?: any;
  readonly compact?: boolean;
  readonly sources?: Readonly<Record<string, string>>;
  readonly onHighlightLoc?: (loc: PyretLocInfo) => void;
  readonly templateRecovery?: StaticReparteeTemplateRecoveryInfo;
}

export interface RenderErrorOptions {
  readonly sources?: Readonly<Record<string, string>>;
  readonly onHighlightLoc?: (loc: PyretLocInfo) => void;
  readonly templateRecovery?: StaticReparteeTemplateRecoveryInfo;
  readonly locMapper?: (loc: PyretLocInfo) => PyretLocInfo | null;
}

export interface RenderOutcomeOptions {
  readonly runtime?: any;
  readonly compactChecks?: boolean;
  readonly showBindings?: boolean;
  readonly sources?: Readonly<Record<string, string>>;
  readonly onHighlightLoc?: (loc: PyretLocInfo) => void;
}

export interface RenderCallTraceOptions {
  readonly runtime?: any;
  readonly initialMode?: 'all' | 'breadth-first' | 'depth-first';
}

export interface PyretRenderer {
  readonly runtimeHooks: PyretRuntimeHooks;
  bindEvaluator(evaluator: PyretEvaluator): void;
  ensureStyles(target?: any): void;
  registerOpaqueRenderer(tag: string, fn: OpaqueValueRenderer): () => void;
  registerValueRenderer(predicate: (val: any, rt: any) => boolean, fn: CustomValueRenderer): () => void;
  renderValue(val: unknown, opts?: RenderValueOptions): Promise<any>;
  renderCheck(summary: CheckSummary, opts?: RenderCheckOptions): Promise<any>;
  renderError(err: unknown, opts?: RenderErrorOptions): any;
  renderSpy(title: string, items: readonly { readonly name: string; readonly val: unknown; readonly loc?: string }[], opts?: RenderValueOptions): Promise<any>;
  renderCallTrace(trace: CallTraceResult, opts?: RenderCallTraceOptions): Promise<any>;
  renderOutcome(outcome: PyretChunkOutcome, opts?: RenderOutcomeOptions): Promise<any>;
}

export const PYRET_OUTPUT_CSS = [
  '.pyret-output {',
  '  --pyret-fg: #0f172a;',
  '  --pyret-bg: #ffffff;',
  '  --pyret-muted: #64748b;',
  '  --pyret-border: #cbd5e1;',
  '  --pyret-table-header: #f1f5f9;',
  '  --pyret-table-stripe: #f8fafc;',
  '  --pyret-str: #0f766e;',
  '  --pyret-rat: #1d4ed8;',
  '  --pyret-rough: #7c2d12;',
  '  --pyret-err-bg: #fef2f2;',
  '  --pyret-err-border: #fca5a5;',
  '  --pyret-err-fg: #991b1b;',
  '  --pyret-pass-bg: #f0fdf4;',
  '  --pyret-pass-border: #86efac;',
  '  --pyret-pass-fg: #166534;',
  '  font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;',
  '  font-size: 13px;',
  '  line-height: 1.45;',
  '  color: var(--pyret-fg);',
  '  box-sizing: border-box;',
  '}',
  '.pyret-output[data-pyret-theme="dark"] {',
  '  --pyret-fg: #e2e8f0;',
  '  --pyret-bg: #0f172a;',
  '  --pyret-muted: #94a3b8;',
  '  --pyret-border: #334155;',
  '  --pyret-table-header: #1e293b;',
  '  --pyret-table-stripe: #162032;',
  '  --pyret-str: #2dd4bf;',
  '  --pyret-rat: #60a5fa;',
  '  --pyret-rough: #fdba74;',
  '  --pyret-err-bg: #3b1219;',
  '  --pyret-err-border: #7f1d1d;',
  '  --pyret-err-fg: #fecaca;',
  '  --pyret-pass-bg: #0c2e1b;',
  '  --pyret-pass-border: #14532d;',
  '  --pyret-pass-fg: #bbf7d0;',
  '}',
  '.pyret-output .replTextOutput.escaped { color: var(--pyret-str); white-space: pre-wrap; }',
  '.pyret-output .rationalNumber { color: var(--pyret-rat); cursor: pointer; text-decoration: underline dotted; }',
  '.pyret-output .rationalNumber.rationalRepeat { text-decoration: overline; }',
  '.pyret-output .roughNumber { color: var(--pyret-rough); }',
  '.pyret-output .replToggle { cursor: pointer; }',
  '.pyret-output .replToggle > .expanded, .pyret-output .replToggle > dl > dt.expanded { display: none; }',
  '.pyret-output .replToggle > dl { display: inline; margin: 0; padding: 0; }',
  '.pyret-output .replToggle > dl > dt, .pyret-output .replToggle > dl > dd { display: inline; margin: 0; padding: 0; }',
  '.pyret-output .replToggle.expanded { display: inline-block; border: 1px solid var(--pyret-border); border-radius: 6px; padding: 4px 8px; background: var(--pyret-bg); vertical-align: top; }',
  '.pyret-output .replToggle.expanded > .collapsed, .pyret-output .replToggle.expanded > dl > dd > .collapsed { display: none; }',
  '.pyret-output .replToggle.expanded > .expanded { display: inline; font-weight: 600; }',
  '.pyret-output .replToggle.expanded > dl { display: grid; grid-template-columns: auto 1fr; gap: 2px 8px; margin-top: 4px; }',
  '.pyret-output .replToggle.expanded > dl > dt.expanded { display: block; color: var(--pyret-muted); font-weight: 600; }',
  '.pyret-output .replToggle.expanded > dl > dt { display: block; color: var(--pyret-muted); font-weight: 600; }',
  '.pyret-output .replToggle.expanded > dl > dd { display: block; }',
  '.pyret-output ul.inlineCollection { display: inline; list-style: none; margin: 0; padding: 0; }',
  '.pyret-output ul.inlineCollection > li { display: inline; margin: 0; padding: 0; }',
  '.pyret-output ul.inlineCollection > li > .label { display: none; }',
  '.pyret-output ul.collection { display: block; list-style: none; margin: 4px 0 4px 12px; padding: 4px 8px; border-left: 2px solid var(--pyret-border); }',
  '.pyret-output ul.collection > li { display: flex; gap: 8px; padding: 1px 0; }',
  '.pyret-output ul.collection > li > .label { color: var(--pyret-muted); min-width: 54px; font-size: 11.5px; }',
  '.pyret-output ul.collection > li > .contents > .collapsed { display: none; }',
  '.pyret-output .pyret-ref-box { display: inline-flex; align-items: center; gap: 4px; padding: 0 4px; border: 1px dashed var(--pyret-border); border-radius: 4px; }',
  '.pyret-output .pyret-ref-refresh { border: none; background: transparent; color: var(--pyret-muted); cursor: pointer; padding: 0 2px; font-size: 12px; line-height: 1; }',
  '.pyret-output .pyret-ref-refresh:hover { color: var(--pyret-fg); }',
  '.pyret-output .pyret-table-wrapper { position: relative; display: inline-block; max-width: 100%; overflow-x: auto; vertical-align: top; }',
  '.pyret-output table.pyret-table, .pyret-output table.pyret-row { border-collapse: collapse; border: 1px solid var(--pyret-border); background: var(--pyret-bg); font-size: 12.5px; margin: 2px 0; }',
  '.pyret-output table.pyret-table th, .pyret-output table.pyret-row th { background: var(--pyret-table-header); color: var(--pyret-fg); font-weight: 600; text-align: left; padding: 5px 9px; border: 1px solid var(--pyret-border); }',
  '.pyret-output table.pyret-table td, .pyret-output table.pyret-row td { padding: 4px 9px; border: 1px solid var(--pyret-border); vertical-align: top; }',
  '.pyret-output table.pyret-table tbody tr:nth-child(even) { background: var(--pyret-table-stripe); }',
  '.pyret-output table.pyret-table tfoot td { background: var(--pyret-table-header); text-align: center; padding: 4px 8px; font-family: system-ui, sans-serif; font-size: 12px; }',
  '.pyret-output .pyret-table-show-more { color: var(--pyret-rat); text-decoration: none; cursor: pointer; font-weight: 500; }',
  '.pyret-output .pyret-table-show-more:hover { text-decoration: underline; }',
  '.pyret-output .copy-table-btn { position: absolute; top: 4px; right: 4px; border: 1px solid var(--pyret-border); border-radius: 4px; background: var(--pyret-bg); color: var(--pyret-muted); font-family: system-ui, sans-serif; font-size: 11px; padding: 2px 6px; cursor: pointer; opacity: 0.88; }',
  '.pyret-output .copy-table-btn:hover { color: var(--pyret-fg); opacity: 1; }',
  '.pyret-output canvas.pyret-image-canvas { vertical-align: middle; max-width: 100%; height: auto; }',
  '.pyret-output .rpt-reactor-card { display: inline-flex; flex-direction: column; border: 1px solid var(--pyret-border); border-radius: 8px; background: var(--pyret-table-stripe); margin: 4px 0; min-width: 210px; max-width: 100%; overflow: hidden; }',
  '.pyret-output .rpt-reactor-header { display: flex; align-items: center; justify-content: space-between; gap: 10px; padding: 6px 10px; background: var(--pyret-table-header); border-bottom: 1px solid var(--pyret-border); font-family: system-ui, sans-serif; }',
  '.pyret-output .rpt-reactor-title-wrap { display: flex; align-items: center; gap: 6px; min-width: 0; }',
  '.pyret-output .rpt-reactor-badge { font-size: 10px; font-weight: 700; text-transform: uppercase; background: #dbeafe; color: #1d4ed8; padding: 2px 6px; border-radius: 999px; }',
  '.pyret-output .rpt-reactor-title { font-weight: 600; font-size: 12.5px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }',
  '.pyret-output .rpt-reactor-interact-btn { border: none; border-radius: 5px; padding: 4px 10px; font-size: 12px; font-weight: 600; background: #0f766e; color: #ffffff; cursor: pointer; }',
  '.pyret-output .rpt-reactor-interact-btn:hover:not(:disabled) { background: #115e59; }',
  '.pyret-output .rpt-reactor-interact-btn:disabled { background: #94a3b8; cursor: not-allowed; }',
  '.pyret-output .rpt-reactor-preview { padding: 8px 10px; display: flex; align-items: center; justify-content: center; background: var(--pyret-bg); min-height: 38px; }',
  '.pyret-output .rpt-reactor-error { padding: 4px 8px; border-top: 1px solid var(--pyret-err-border); background: var(--pyret-err-bg); }',
  '.pyret-output .check-results { display: flex; flex-direction: column; gap: 6px; font-family: system-ui, -apple-system, sans-serif; }',
  '.pyret-output .check-block { border-radius: 6px; border: 1px solid var(--pyret-border); overflow: hidden; background: var(--pyret-bg); }',
  '.pyret-output .check-block.testing-summary { padding: 6px 10px; font-weight: 600; background: var(--pyret-table-header); }',
  '.pyret-output .check-block.check-block-success { border-color: var(--pyret-pass-border); background: var(--pyret-pass-bg); }',
  '.pyret-output .check-block.check-block-failed { border-color: var(--pyret-err-border); background: var(--pyret-err-bg); }',
  '.pyret-output .rpt-compact-check-bar, .pyret-output .check-block-header { display: flex; align-items: center; justify-content: space-between; gap: 8px; padding: 5px 10px; cursor: pointer; font-size: 12.5px; font-weight: 600; user-select: none; }',
  '.pyret-output .check-block-success .rpt-compact-check-bar, .pyret-output .check-block-success .check-block-header { color: var(--pyret-pass-fg); }',
  '.pyret-output .check-block-failed .rpt-compact-check-bar, .pyret-output .check-block-failed .check-block-header { color: var(--pyret-err-fg); }',
  '.pyret-output .check-block > .check-block-tests { display: none; padding: 6px 10px; background: var(--pyret-bg); border-top: 1px solid var(--pyret-border); }',
  '.pyret-output .check-block.expanded > .check-block-tests { display: block; }',
  '.pyret-output .check-block-test { padding: 4px 6px; border-radius: 4px; margin: 3px 0; border-left: 3px solid var(--pyret-pass-border); }',
  '.pyret-output .check-block-test.failing-test { border-left-color: #dc2626; background: var(--pyret-err-bg); }',
  '.pyret-output .check-diff { margin-top: 4px; padding-left: 10px; }',
  '.pyret-output .compile-error { border: 1px solid var(--pyret-err-border); background: var(--pyret-err-bg); color: var(--pyret-err-fg); border-radius: 6px; padding: 8px 10px; font-family: system-ui, -apple-system, sans-serif; font-size: 13px; }',
  '.pyret-output .compile-error p { margin: 4px 0; }',
  '.pyret-output .compile-error code { font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 12px; background: rgba(0,0,0,0.06); padding: 1px 4px; border-radius: 3px; }',
  '.pyret-output .pyret-error-tag-header { display: flex; align-items: center; gap: 6px; margin-bottom: 4px; font-weight: 600; font-size: 12.5px; }',
  '.pyret-output .srcloc, .pyret-output .hinted-highlight { color: var(--pyret-rat); text-decoration: underline; cursor: pointer; }',
  '.pyret-output .cm-snippet { border: 1px solid var(--pyret-border); border-radius: 5px; background: var(--pyret-bg); color: var(--pyret-fg); margin: 5px 0; overflow-x: auto; font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 12px; }',
  '.pyret-output .cm-snippet > header { padding: 2px 8px; background: var(--pyret-table-header); border-bottom: 1px solid var(--pyret-border); font-size: 11px; }',
  '.pyret-output .cm-snippet pre { margin: 0; padding: 4px 8px; white-space: pre-wrap; }',
  '.pyret-output .spy-block { border: 1px solid var(--pyret-border); border-radius: 6px; padding: 6px 8px; background: var(--pyret-table-stripe); margin: 4px 0; }',
  '.pyret-output .spy-title { font-weight: 600; margin-bottom: 4px; font-family: system-ui, sans-serif; }',
  '.pyret-output .pyret-outcome-box { display: flex; flex-direction: column; gap: 6px; }',
  '.pyret-output .pyret-binding-row { display: flex; align-items: baseline; gap: 6px; flex-wrap: wrap; }',
  '.pyret-output .pyret-binding-name { color: #4338ca; font-weight: 600; }',
  '.pyret-output .pyret-stdout { margin: 0; padding: 4px 8px; background: var(--pyret-table-stripe); border-left: 3px solid var(--pyret-border); white-space: pre-wrap; }',
  '.pyret-output .rpt-template-recovery-banner { padding: 5px 9px; border-radius: 6px; border: 1px solid #f59e0b; background: #fffbeb; color: #92400e; font-family: system-ui, sans-serif; font-size: 12px; }',
  '.pyret-output .pyret-call-trace { border: 1px solid var(--pyret-border); border-radius: 8px; background: var(--pyret-bg); overflow: hidden; }',
  '.pyret-output .pyret-trace-toolbar { display: flex; align-items: center; gap: 6px; padding: 6px 10px; background: var(--pyret-table-header); border-bottom: 1px solid var(--pyret-border); font-family: system-ui, sans-serif; font-size: 12px; flex-wrap: wrap; }',
  '.pyret-output .pyret-trace-btn { border: 1px solid var(--pyret-border); border-radius: 5px; background: var(--pyret-bg); color: var(--pyret-fg); padding: 3px 8px; font-size: 11.5px; font-weight: 600; cursor: pointer; }',
  '.pyret-output .pyret-trace-btn.is-active { background: #1d4ed8; border-color: #1d4ed8; color: #ffffff; }',
  '.pyret-output .pyret-trace-tree { padding: 8px 10px; display: flex; flex-direction: column; gap: 4px; overflow-x: auto; }',
  '.pyret-output .pyret-trace-node { border-left: 2px solid var(--pyret-border); padding-left: 10px; margin: 2px 0; }',
  '.pyret-output .pyret-trace-head { display: inline-flex; align-items: baseline; gap: 6px; flex-wrap: wrap; padding: 2px 6px; border-radius: 5px; background: var(--pyret-table-stripe); border: 1px solid var(--pyret-border); }',
  '.pyret-output .pyret-trace-tail-badge { font-size: 10px; font-weight: 700; color: #0369a1; background: #e0f2fe; padding: 1px 5px; border-radius: 999px; font-family: system-ui, sans-serif; }',
  'dialog.pyret-modal-dialog { border: 1px solid #cbd5e1; border-radius: 10px; padding: 0; box-shadow: 0 20px 40px rgba(15,23,42,0.28); max-width: 94vw; max-height: 92vh; background: #ffffff; color: #0f172a; overflow: hidden; }',
  'dialog.pyret-modal-dialog::backdrop { background: rgba(15, 23, 42, 0.48); }',
  '.pyret-modal-header { display: flex; align-items: center; justify-content: space-between; gap: 12px; padding: 8px 12px; background: #f1f5f9; border-bottom: 1px solid #cbd5e1; font-family: system-ui, -apple-system, sans-serif; font-size: 13px; font-weight: 600; }',
  '.pyret-modal-actions { display: flex; align-items: center; gap: 6px; }',
  '.pyret-modal-btn { border: 1px solid #cbd5e1; border-radius: 5px; background: #ffffff; color: #0f172a; font-size: 12px; font-weight: 600; padding: 3px 9px; cursor: pointer; }',
  '.pyret-modal-btn:hover { background: #e2e8f0; }',
  '.pyret-modal-body { padding: 12px; overflow: auto; max-height: calc(92vh - 46px); display: flex; flex-direction: column; align-items: center; }',
].join('\n');

function escapePyretString(s: string): string {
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

interface CycleEntry {
  readonly ns: string;
  readonly id: unknown;
  assigned: number;
}

function findCycleHit(active: readonly CycleEntry[], ns: string, id: unknown): CycleEntry | null {
  for (let i = 0; i < active.length; i++) {
    if (active[i].ns === ns && active[i].id === id) {
      return active[i];
    }
  }
  return null;
}

export function parsePyretLocString(raw: string): PyretLocInfo | null {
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
  return null;
}

function locToInfo(locObj: any): PyretLocInfo | null {
  if (!locObj) return null;
  if (typeof locObj === 'string') return parsePyretLocString(locObj);
  if (typeof locObj.format === 'function') return parsePyretLocString(locObj.format(true));
  if (typeof locObj.startLine === 'number') {
    return {
      source: String(locObj.source || 'definitions'),
      startLine: locObj.startLine,
      startCol: locObj.startColumn || 0,
      endLine: locObj.endLine || locObj.startLine,
      endCol: locObj.endColumn || (locObj.startColumn || 0) + 1,
    };
  }
  return null;
}

function parseLeadingLoc(raw: string): { readonly locInfo: PyretLocInfo; readonly rest: string } | null {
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

function formatLocShort(loc: PyretLocInfo): string {
  const base = loc.source.includes('/') ? loc.source.slice(loc.source.lastIndexOf('/') + 1) : loc.source;
  return `${base}:${loc.startLine}:${loc.startCol}-${loc.endLine}:${loc.endCol}`;
}

export function createPyretRenderer(options?: CreatePyretRendererOptions): PyretRenderer {
  const getDoc = (): any => {
    const d = options?.document ?? (typeof globalThis !== 'undefined' ? (globalThis as any).document : undefined);
    if (!d) {
      throw new Error('createPyretRenderer requires a DOM document');
    }
    return d;
  };

  let boundRuntimeGetter: (() => any) | undefined = options?.evaluator
    ? () => options.evaluator!.runtime
    : undefined;

  const opaqueRenderers = new Map<string, OpaqueValueRenderer>();
  const customRenderers: { readonly predicate: (val: any, rt: any) => boolean; readonly fn: CustomValueRenderer }[] = [];
  const tablePageSize = options?.tablePageSize ?? 10;

  function resolveRuntime(explicitRt?: any): any {
    if (explicitRt) return explicitRt;
    if (boundRuntimeGetter) return boundRuntimeGetter();
    return undefined;
  }

  function ensureStyles(target?: any): void {
    if (options?.injectStyles === false && target === undefined) return;
    const doc = getDoc();
    const mount = target ?? options?.styleTarget ?? doc.head ?? doc.documentElement;
    if (!mount) return;
    const existing =
      typeof mount.querySelector === 'function'
        ? mount.querySelector('#static-pyret-renderer-css')
        : doc.getElementById && doc.getElementById('static-pyret-renderer-css');
    if (existing) return;
    const styleEl = doc.createElement('style');
    styleEl.id = 'static-pyret-renderer-css';
    styleEl.textContent = PYRET_OUTPUT_CSS;
    mount.appendChild(styleEl);
  }

  if (
    options?.injectStyles !== false &&
    (options?.document !== undefined || (typeof globalThis !== 'undefined' && (globalThis as any).document))
  ) {
    try {
      ensureStyles();
    } catch (_e) {}
  }

  function wrapOutputRoot(doc: any, child: any, tagName: string = 'span'): any {
    if (
      child &&
      child.nodeType === 1 &&
      child.classList &&
      child.classList.contains('pyret-output')
    ) {
      if (options?.theme) child.setAttribute('data-pyret-theme', options.theme);
      return child;
    }
    const root = doc.createElement(tagName);
    root.className = 'pyret-output replOutput';
    if (options?.theme) {
      root.setAttribute('data-pyret-theme', options.theme);
    }
    root.appendChild(child);
    return root;
  }

  function openModalDialog(titleText: string, extraActions?: readonly { readonly label: string; readonly onClick: () => void }[]): {
    readonly dialog: any;
    readonly body: any;
    readonly titleSpan: any;
    readonly close: () => void;
    readonly onDismiss: (fn: () => void) => void;
  } {
    ensureStyles();
    const doc = getDoc();
    const container = options?.modalContainer ?? doc.body ?? doc.documentElement;
    const dialog = doc.createElement('dialog');
    dialog.className = 'pyret-modal-dialog';

    const header = doc.createElement('div');
    header.className = 'pyret-modal-header';
    const titleSpan = doc.createElement('span');
    titleSpan.textContent = titleText;
    const actions = doc.createElement('div');
    actions.className = 'pyret-modal-actions';

    if (extraActions) {
      for (const act of extraActions) {
        const btn = doc.createElement('button');
        btn.type = 'button';
        btn.className = 'pyret-modal-btn';
        btn.textContent = act.label;
        btn.addEventListener('click', act.onClick);
        actions.appendChild(btn);
      }
    }

    const closeBtn = doc.createElement('button');
    closeBtn.type = 'button';
    closeBtn.className = 'pyret-modal-btn pyret-modal-close';
    closeBtn.textContent = '×';
    actions.appendChild(closeBtn);
    header.appendChild(titleSpan);
    header.appendChild(actions);

    const body = doc.createElement('div');
    body.className = 'pyret-modal-body';

    dialog.appendChild(header);
    dialog.appendChild(body);
    container.appendChild(dialog);

    const dismissCallbacks: (() => void)[] = [];
    let closed = false;

    const close = (): void => {
      if (closed) return;
      closed = true;
      try {
        if (typeof dialog.close === 'function' && dialog.open) {
          dialog.close();
        }
      } catch (_e) {}
      if (dialog.parentNode) {
        dialog.parentNode.removeChild(dialog);
      }
      for (const fn of dismissCallbacks) {
        try {
          fn();
        } catch (_e) {}
      }
    };

    closeBtn.addEventListener('click', () => close());
    dialog.addEventListener('cancel', (ev: any) => {
      if (ev && typeof ev.preventDefault === 'function') ev.preventDefault();
      close();
    });
    dialog.addEventListener('close', () => close());

    if (typeof dialog.showModal === 'function') {
      try {
        dialog.showModal();
      } catch (_e) {
        dialog.setAttribute('open', 'open');
      }
    } else {
      dialog.setAttribute('open', 'open');
    }

    return {
      dialog,
      body,
      titleSpan,
      close,
      onDismiss(fn: () => void) {
        dismissCallbacks.push(fn);
      },
    };
  }

  function collapsedCommaSpan(doc: any): any {
    const sp = doc.createElement('span');
    sp.className = 'collapsed';
    sp.style.whiteSpace = 'pre';
    sp.textContent = ', ';
    return sp;
  }

  function renderRationalToggleDOM(doc: any, activeJsnums: any, val: any): any {
    const rawNumr = val.numerator();
    const rawDenr = val.denominator();
    const numrString = rawNumr.toString();
    const denrString = rawDenr.toString();
    const numr = activeJsnums.isPyretNumber(rawNumr) ? rawNumr : activeJsnums.fromString(numrString);
    const denr = activeJsnums.isPyretNumber(rawDenr) ? rawDenr : activeJsnums.fromString(denrString);
    const decimal = activeJsnums.toRepeatingDecimal(numr, denr);
    const prePointString = String(decimal[0]);
    const postPointString = String(decimal[1]);
    const decRpt = String(decimal[2]);

    const outSpan = doc.createElement('span');
    outSpan.className = 'replToggle replTextOutput rationalNumber';
    outSpan.title = 'Click to toggle between decimal and fraction';
    let showingFraction = false;
    const renderState = (): void => {
      outSpan.textContent = '';
      if (showingFraction) {
        outSpan.classList.add('fraction');
        outSpan.textContent = `${numrString}/${denrString}`;
      } else {
        outSpan.classList.remove('fraction');
        outSpan.appendChild(doc.createTextNode(`${prePointString}.${postPointString}`));
        if (decRpt !== '0') {
          const rpt = doc.createElement('span');
          rpt.className = 'rationalNumber rationalRepeat';
          rpt.textContent = decRpt;
          outSpan.appendChild(rpt);
        }
      }
    };
    renderState();
    outSpan.addEventListener('click', (e: any) => {
      showingFraction = !showingFraction;
      renderState();
      if (e && typeof e.stopPropagation === 'function') e.stopPropagation();
    });
    return outSpan;
  }

  function renderCollectionToggleDOM(doc: any, prefixLabel: string, renderedItems: readonly any[]): any {
    const container = doc.createElement('span');
    container.className = 'replToggle replOutput';
    const openSpan = doc.createElement('span');
    openSpan.textContent = `[${prefixLabel}: `;
    container.appendChild(openSpan);
    const ul = doc.createElement('ul');
    ul.className = 'inlineCollection';
    for (let i = 0; i < renderedItems.length; i++) {
      const li = doc.createElement('li');
      li.className = 'expanded';
      const lbl = doc.createElement('span');
      lbl.className = 'label';
      lbl.textContent = `Item ${i}`;
      const contents = doc.createElement('span');
      contents.className = 'contents';
      contents.appendChild(renderedItems[i]);
      if (i + 1 < renderedItems.length) {
        contents.appendChild(collapsedCommaSpan(doc));
      }
      li.appendChild(lbl);
      li.appendChild(contents);
      ul.appendChild(li);
    }
    container.appendChild(ul);
    const closeSpan = doc.createElement('span');
    closeSpan.textContent = ']';
    container.appendChild(closeSpan);
    container.addEventListener('click', (e: any) => {
      ul.classList.toggle('collection');
      ul.classList.toggle('inlineCollection');
      if (e && typeof e.stopPropagation === 'function') e.stopPropagation();
    });
    return container;
  }

  async function buildPaginatedTableDOM(
    doc: any,
    colHeaders: readonly string[],
    rowItems: readonly (readonly any[])[],
    renderCellFn: (cell: any) => Promise<any>,
    toTsvCellFn: (cell: any) => string,
    isTruncated: boolean
  ): Promise<any> {
    const wrap = doc.createElement('span');
    wrap.className = 'pyret-table-wrapper';

    const tbl = doc.createElement('table');
    tbl.className = 'pyret-table';
    tbl.setAttribute(
      'aria-label',
      `Table with ${colHeaders.length} column${colHeaders.length === 1 ? '' : 's'} and ${rowItems.length} row${rowItems.length === 1 ? '' : 's'}`
    );

    const thead = doc.createElement('thead');
    const hr = doc.createElement('tr');
    for (let c = 0; c < colHeaders.length; c++) {
      const th = doc.createElement('th');
      th.textContent = colHeaders[c];
      hr.appendChild(th);
    }
    thead.appendChild(hr);
    tbl.appendChild(thead);

    const tbody = doc.createElement('tbody');
    let renderedCount = 0;

    const appendRowsUpTo = async (limit: number): Promise<void> => {
      const end = Math.min(limit, rowItems.length);
      for (let r = renderedCount; r < end; r++) {
        const tr = doc.createElement('tr');
        const rw = rowItems[r];
        for (let c = 0; c < colHeaders.length; c++) {
          const td = doc.createElement('td');
          td.appendChild(await renderCellFn(rw[c]));
          tr.appendChild(td);
        }
        tbody.appendChild(tr);
      }
      renderedCount = end;
    };

    await appendRowsUpTo(tablePageSize);
    tbl.appendChild(tbody);

    if (rowItems.length > renderedCount || isTruncated) {
      const tfoot = doc.createElement('tfoot');
      const fr = doc.createElement('tr');
      const ftd = doc.createElement('td');
      ftd.colSpan = Math.max(1, colHeaders.length);

      const updateFooter = (): void => {
        ftd.textContent = '';
        const rem = rowItems.length - renderedCount;
        if (rem > 0) {
          const moreLink = doc.createElement('a');
          moreLink.href = '#';
          moreLink.className = 'pyret-table-show-more';
          moreLink.textContent =
            rem === 1 ? 'Click to show the remaining row' : `Click to show the remaining ${rem} available rows...`;
          moreLink.addEventListener('click', async (ev: any) => {
            if (ev && typeof ev.preventDefault === 'function') ev.preventDefault();
            if (ev && typeof ev.stopPropagation === 'function') ev.stopPropagation();
            await appendRowsUpTo(rowItems.length);
            updateFooter();
          });
          ftd.appendChild(moreLink);
        } else if (isTruncated) {
          ftd.textContent = '... (truncated)';
        } else if (tfoot.parentNode) {
          tfoot.parentNode.removeChild(tfoot);
        }
      };

      updateFooter();
      fr.appendChild(ftd);
      tfoot.appendChild(fr);
      tbl.appendChild(tfoot);
    }

    wrap.appendChild(tbl);

    if (colHeaders.length > 0) {
      const copyBtn = doc.createElement('button');
      copyBtn.type = 'button';
      copyBtn.className = 'copy-table-btn';
      copyBtn.title = 'Copy or view table data as TSV';
      copyBtn.textContent = 'TSV';
      copyBtn.style.display = 'none';
      wrap.addEventListener('mouseenter', () => {
        copyBtn.style.display = '';
      });
      wrap.addEventListener('mouseleave', () => {
        copyBtn.style.display = 'none';
      });
      copyBtn.addEventListener('click', (ev: any) => {
        if (ev && typeof ev.stopPropagation === 'function') ev.stopPropagation();
        const lines = [colHeaders.join('\t')];
        for (let r = 0; r < rowItems.length; r++) {
          const cells: string[] = [];
          for (let c = 0; c < colHeaders.length; c++) {
            cells.push(String(toTsvCellFn(rowItems[r][c])).replace(/[\t\r\n]+/g, ' '));
          }
          lines.push(cells.join('\t'));
        }
        const tsv = lines.join('\n');
        const nav = typeof globalThis !== 'undefined' ? (globalThis as any).navigator : undefined;
        if (nav && nav.clipboard && typeof nav.clipboard.writeText === 'function') {
          nav.clipboard.writeText(tsv).catch(() => {});
        }
        const modal = openModalDialog('Table Data (TSV)');
        const ta = doc.createElement('textarea');
        ta.readOnly = true;
        ta.value = tsv;
        ta.style.width = 'min(680px, 80vw)';
        ta.style.height = '260px';
        ta.style.fontFamily = 'ui-monospace, monospace';
        ta.style.fontSize = '12px';
        modal.body.appendChild(ta);
      });
      wrap.appendChild(copyBtn);
    }

    return wrap;
  }

  async function buildRowDOM(
    doc: any,
    colHeaders: readonly string[],
    cellItems: readonly any[],
    renderCellFn: (cell: any) => Promise<any>
  ): Promise<any> {
    const tbl = doc.createElement('table');
    tbl.className = 'pyret-row';
    const thead = doc.createElement('thead');
    const hr = doc.createElement('tr');
    for (let c = 0; c < colHeaders.length; c++) {
      const th = doc.createElement('th');
      th.textContent = colHeaders[c];
      hr.appendChild(th);
    }
    thead.appendChild(hr);
    tbl.appendChild(thead);

    const tbody = doc.createElement('tbody');
    const tr = doc.createElement('tr');
    for (let c = 0; c < colHeaders.length; c++) {
      const td = doc.createElement('td');
      td.appendChild(await renderCellFn(cellItems[c]));
      tr.appendChild(td);
    }
    tbody.appendChild(tr);
    tbl.appendChild(tbody);
    return tbl;
  }

  async function renderReactorCardDOM(
    doc: any,
    rt: any,
    val: any,
    active: readonly CycleEntry[],
    cycleState: { next: number }
  ): Promise<any> {
    const card = doc.createElement('div');
    card.className = 'rpt-reactor-card';

    const rawTitle =
      val && Array.isArray(val.fields) && typeof val.fields[10] === 'string' && val.fields[10].trim() !== ''
        ? val.fields[10]
        : 'pyret-reactor';

    const header = doc.createElement('div');
    header.className = 'rpt-reactor-header';
    const titleWrap = doc.createElement('div');
    titleWrap.className = 'rpt-reactor-title-wrap';
    const badge = doc.createElement('span');
    badge.className = 'rpt-reactor-badge';
    badge.textContent = 'Reactor';
    const titleSpan = doc.createElement('span');
    titleSpan.className = 'rpt-reactor-title';
    titleSpan.textContent = rawTitle;
    titleWrap.appendChild(badge);
    titleWrap.appendChild(titleSpan);

    const interactBtn = doc.createElement('button');
    interactBtn.type = 'button';
    interactBtn.className = 'rpt-reactor-interact-btn';
    interactBtn.textContent = '▶ Interact';

    header.appendChild(titleWrap);
    header.appendChild(interactBtn);
    card.appendChild(header);

    const previewBox = doc.createElement('div');
    previewBox.className = 'rpt-reactor-preview';
    card.appendChild(previewBox);

    const errMount = doc.createElement('div');
    errMount.className = 'rpt-reactor-error';
    errMount.style.display = 'none';
    card.appendChild(errMount);

    const triggerInteract = async (): Promise<void> => {
      if (!rt || typeof rt.evalReactorInteractAsync !== 'function' || interactBtn.disabled) return;
      interactBtn.disabled = true;
      errMount.style.display = 'none';
      errMount.textContent = '';
      try {
        await rt.evalReactorInteractAsync(val);
      } catch (err: any) {
        errMount.style.display = 'block';
        errMount.appendChild(renderError(err));
      } finally {
        interactBtn.disabled = false;
      }
    };

    interactBtn.addEventListener('click', (ev: any) => {
      if (ev && typeof ev.stopPropagation === 'function') ev.stopPropagation();
      void triggerInteract();
    });

    try {
      const previewVal =
        rt && typeof rt.evalReactorPreviewAsync === 'function' ? await rt.evalReactorPreviewAsync(val) : undefined;
      const previewImg =
        previewVal && rt && rt.isAdtVal && rt.isAdtVal(previewVal) && previewVal.$name === 'reactor-view-image'
          ? previewVal.fields[0]
          : previewVal;
      if (previewImg !== undefined && rt && rt.isImageVal && rt.isImageVal(previewImg)) {
        const dims = rt.getImageDims ? rt.getImageDims(previewImg) : { w: 1, h: 1 };
        const realW = Math.max(1, Math.ceil(dims.w || 1));
        const realH = Math.max(1, Math.ceil(dims.h || 1));
        const previewCanvas = doc.createElement('canvas');
        previewCanvas.className = 'pyret-image-canvas';
        previewCanvas.style.cursor = 'pointer';
        rt.renderImageOnCanvas(previewImg, previewCanvas);
        if (realW > 360 || realH > 260) {
          const scale = Math.min(360 / realW, 260 / realH, 1);
          previewCanvas.style.width = `${Math.max(1, Math.round(realW * scale))}px`;
          previewCanvas.style.height = `${Math.max(1, Math.round(realH * scale))}px`;
        }
        previewCanvas.addEventListener('click', () => void triggerInteract());
        previewBox.appendChild(previewCanvas);
      } else if (
        previewVal &&
        rt &&
        rt.isAdtVal &&
        rt.isAdtVal(previewVal) &&
        previewVal.$name === 'reactor-view-state'
      ) {
        const stateNode = await renderValueInner(doc, rt, previewVal.fields[0], true, active, cycleState);
        previewBox.appendChild(stateNode);
      }
    } catch (_e) {}

    return card;
  }

  async function renderSkeletonDOM(
    doc: any,
    rt: any,
    skel: any,
    isRepr: boolean,
    active: readonly CycleEntry[],
    cycleState: { next: number }
  ): Promise<any> {
    if (!skel || !rt || !rt.isAdtVal || !rt.isAdtVal(skel)) {
      return renderValueInner(doc, rt, skel, isRepr, active, cycleState);
    }
    const vName = skel.$name;
    if (vName === 'vs-str') {
      return doc.createTextNode(String(skel.fields[0]));
    }
    if (vName === 'vs-value') {
      return renderValueInner(doc, rt, skel.fields[0], isRepr, active, cycleState);
    }
    if (vName === 'vs-collection') {
      const nm = String(skel.fields[0]);
      const items = rt.unrollSeqItems ? rt.unrollSeqItems(skel.fields[1]) : [];
      const rendered: any[] = [];
      for (let i = 0; i < items.length; i++) {
        rendered.push(await renderSkeletonDOM(doc, rt, items[i], true, active, cycleState));
      }
      return renderCollectionToggleDOM(doc, nm, rendered);
    }
    if (vName === 'vs-constr') {
      const nm = String(skel.fields[0]);
      const args = rt.unrollSeqItems ? rt.unrollSeqItems(skel.fields[1]) : [];
      const box = doc.createElement('span');
      box.className = 'pyret-constr';
      box.appendChild(doc.createTextNode(`${nm}(`));
      for (let i = 0; i < args.length; i++) {
        if (i > 0) box.appendChild(doc.createTextNode(', '));
        box.appendChild(await renderSkeletonDOM(doc, rt, args[i], true, active, cycleState));
      }
      box.appendChild(doc.createTextNode(')'));
      return box;
    }
    if (vName === 'vs-seq') {
      const items = rt.unrollSeqItems ? rt.unrollSeqItems(skel.fields[0]) : [];
      const box = doc.createElement('span');
      for (let i = 0; i < items.length; i++) {
        box.appendChild(await renderSkeletonDOM(doc, rt, items[i], isRepr, active, cycleState));
      }
      return box;
    }
    if (vName === 'vs-matrix') {
      const rCnt =
        jsnums && jsnums.isPyretNumber && jsnums.isPyretNumber(skel.fields[0])
          ? jsnums.toFixnum(skel.fields[0])
          : Number(skel.fields[0]);
      const cCnt =
        jsnums && jsnums.isPyretNumber && jsnums.isPyretNumber(skel.fields[1])
          ? jsnums.toFixnum(skel.fields[1])
          : Number(skel.fields[1]);
      const items = rt.unrollSeqItems ? rt.unrollSeqItems(skel.fields[2]) : [];
      const tbl = doc.createElement('table');
      tbl.className = 'pyret-table pyret-matrix';
      const tbody = doc.createElement('tbody');
      let idx = 0;
      for (let r = 0; r < rCnt; r++) {
        const tr = doc.createElement('tr');
        for (let c = 0; c < cCnt; c++) {
          const td = doc.createElement('td');
          td.style.textAlign = 'right';
          if (idx < items.length) {
            td.appendChild(await renderSkeletonDOM(doc, rt, items[idx++], true, active, cycleState));
          }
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
      const hdrs = hdrSkels.map((h: any) =>
        h && rt.isAdtVal && rt.isAdtVal(h) && h.$name === 'vs-str' ? String(h.fields[0]) : String(h)
      );
      return buildRowDOM(doc, hdrs, valSkels, (cellSkel) =>
        renderSkeletonDOM(doc, rt, cellSkel, true, active, cycleState)
      );
    }
    if (vName === 'vs-table' || vName === 'vs-table-truncated') {
      const hdrSkels = rt.unrollSeqItems ? rt.unrollSeqItems(skel.fields[0]) : [];
      const rowSeq = rt.unrollSeqItems ? rt.unrollSeqItems(skel.fields[1]) : [];
      const hdrs = hdrSkels.map((h: any) =>
        h && rt.isAdtVal && rt.isAdtVal(h) && h.$name === 'vs-str' ? String(h.fields[0]) : String(h)
      );
      const rows = rowSeq.map((rw: any) => (rt.unrollSeqItems ? rt.unrollSeqItems(rw) : []));
      return buildPaginatedTableDOM(
        doc,
        hdrs,
        rows,
        (cellSkel) => renderSkeletonDOM(doc, rt, cellSkel, true, active, cycleState),
        (cellSkel) => {
          if (
            cellSkel &&
            rt.isAdtVal &&
            rt.isAdtVal(cellSkel) &&
            (cellSkel.$name === 'vs-str' || cellSkel.$name === 'vs-value')
          ) {
            return rt.toStringVal ? rt.toStringVal(cellSkel.fields[0]) : String(cellSkel.fields[0]);
          }
          return rt.toStringVal ? rt.toStringVal(cellSkel) : String(cellSkel);
        },
        vName === 'vs-table-truncated'
      );
    }
    const fallback = rt.formatReprAsync ? await rt.formatReprAsync(skel) : String(skel);
    return doc.createTextNode(String(fallback));
  }

  async function renderValueInner(
    doc: any,
    rt: any,
    val: any,
    isRepr: boolean,
    active: readonly CycleEntry[],
    cycleState: { next: number }
  ): Promise<any> {
    const renderCtx: PyretRenderContext = {
      document: doc,
      runtime: rt,
      renderValue: (v, o) => renderValue(v, { runtime: rt, ...o }),
    };

    if (val && typeof val === 'object' && typeof val.$opaque === 'string') {
      const opFn = opaqueRenderers.get(val.$opaque);
      if (opFn) {
        return await opFn(val.val, val, renderCtx);
      }
      return doc.createTextNode(`<opaque:${val.$opaque}>`);
    }

    for (let ci = 0; ci < customRenderers.length; ci++) {
      if (customRenderers[ci].predicate(val, rt)) {
        return await customRenderers[ci].fn(val, renderCtx);
      }
    }

    if (rt && rt.isReactorVal && rt.isReactorVal(val)) {
      return renderReactorCardDOM(doc, rt, val, active, cycleState);
    }

    if (
      rt &&
      rt.isAdtVal &&
      rt.isAdtVal(val) &&
      (val.$name === 'chart-window' || val.$name === 'data-series') &&
      typeof rt.evalChartPreviewAsync === 'function'
    ) {
      try {
        const previewImg = await rt.evalChartPreviewAsync(val);
        if (rt.isImageVal && rt.isImageVal(previewImg)) {
          return renderValueInner(doc, rt, previewImg, isRepr, active, cycleState);
        }
      } catch (_e) {}
    }

    if (rt && rt.isImageVal && rt.isImageVal(val)) {
      const dims = rt.getImageDims ? rt.getImageDims(val) : { w: 1, h: 1 };
      const realW = Math.max(1, Math.ceil(dims.w || 1));
      const realH = Math.max(1, Math.ceil(dims.h || 1));
      const canvas = doc.createElement('canvas');
      canvas.className = 'pyret-image-canvas';
      rt.renderImageOnCanvas(val, canvas);
      if (realW > 640 || realH > 480) {
        const scale = Math.min(640 / realW, 480 / realH, 1);
        canvas.style.width = `${Math.max(1, Math.round(realW * scale))}px`;
        canvas.style.height = `${Math.max(1, Math.round(realH * scale))}px`;
      }
      if (realW >= 320 || realH >= 240) {
        canvas.style.cursor = 'zoom-in';
        canvas.title = 'Click to view full size';
        canvas.addEventListener('click', (e: any) => {
          if (e && typeof e.stopPropagation === 'function') e.stopPropagation();
          const modal = openModalDialog(`Image (${realW}×${realH})`);
          const fullCanvas = doc.createElement('canvas');
          rt.renderImageOnCanvas(val, fullCanvas);
          modal.body.appendChild(fullCanvas);
        });
      }
      return canvas;
    }

    if (typeof val === 'string') {
      const outSpan = doc.createElement('span');
      outSpan.className = 'replTextOutput escaped';
      outSpan.textContent = isRepr ? `"${escapePyretString(val)}"` : val;
      return outSpan;
    }

    if (typeof val === 'boolean') {
      return doc.createTextNode(val ? 'true' : 'false');
    }

    if ((rt && val === rt.NOTHING) || val === undefined || val === null || (val && val.$nothing === true)) {
      return doc.createTextNode('nothing');
    }

    if (typeof val === 'function') {
      return doc.createTextNode(val.$name ? `<function:${val.$name}>` : '<function>');
    }

    if (rt && rt.isMethVal && rt.isMethVal(val)) {
      return doc.createTextNode('<method>');
    }

    const activeJsnums = (rt && rt.jsnums) || jsnums;
    const isBoxedPyretNum =
      Boolean(activeJsnums && activeJsnums.isPyretNumber && activeJsnums.isPyretNumber(val)) ||
      Boolean(
        val &&
          typeof val === 'object' &&
          typeof val.isRational === 'function' &&
          typeof val.isInteger === 'function'
      );

    if (typeof val === 'number' || isBoxedPyretNum) {
      const isRough =
        (activeJsnums && activeJsnums.isRoughnum && activeJsnums.isRoughnum(val)) ||
        (isBoxedPyretNum && typeof val === 'object' && !val.isRational() && String(val).startsWith('~'));
      if (isRough) {
        const sp = doc.createElement('span');
        sp.className = 'replTextOutput roughNumber';
        sp.title = 'Roughnum (inexact number)';
        sp.textContent = String(val);
        return sp;
      }
      const isFrac =
        typeof val === 'object' &&
        val !== null &&
        typeof val.numerator === 'function' &&
        typeof val.denominator === 'function' &&
        typeof val.isRational === 'function' &&
        typeof val.isInteger === 'function' &&
        val.isRational() &&
        !val.isInteger();
      if (isFrac) {
        return renderRationalToggleDOM(doc, activeJsnums, val);
      }
      return doc.createTextNode(String(val));
    }

    if (
      (rt && rt.isTableVal && rt.isTableVal(val)) ||
      (val && Array.isArray(val.cols) && Array.isArray(val.rows))
    ) {
      return buildPaginatedTableDOM(
        doc,
        val.cols,
        val.rows,
        (cellVal) => renderValueInner(doc, rt, cellVal, true, active, cycleState),
        (cellVal) => (rt && rt.toStringVal ? rt.toStringVal(cellVal) : String(cellVal)),
        false
      );
    }

    if (
      (rt && rt.isRowVal && rt.isRowVal(val)) ||
      (val && Array.isArray(val.cols) && Array.isArray(val.vals))
    ) {
      return buildRowDOM(doc, val.cols, val.vals, (cellVal) =>
        renderValueInner(doc, rt, cellVal, true, active, cycleState)
      );
    }

    if (rt && rt.hasOutputHook && rt.hasOutputHook(val)) {
      const isSing = Boolean(val.$singleton);
      const ns = isSing ? 'sing' : 'heap';
      const cid = isSing ? `${val.$adt}:${val.$var}` : val.$id;
      const hit = findCycleHit(active, ns, cid);
      if (hit !== null) {
        if (hit.assigned === 0) hit.assigned = cycleState.next++;
        return doc.createTextNode(`<cyclic-object-${hit.assigned}>`);
      }
      const entry: CycleEntry = { ns, id: cid, assigned: 0 };
      const nextActive = [entry, ...active];
      const sideNodes: any[] = [];
      const skel = await rt.evalOutputSkeletonAsync(
        val,
        (s: string) => {
          const pre = doc.createElement('pre');
          pre.className = 'pyret-stdout';
          pre.textContent = String(s);
          sideNodes.push(pre);
        },
        (dispVal: unknown) =>
          renderValueInner(doc, rt, dispVal, true, nextActive, cycleState).then((node) => {
            sideNodes.push(node);
          })
      );
      if (skel !== undefined) {
        const skelDom = await renderSkeletonDOM(doc, rt, skel, isRepr, nextActive, cycleState);
        if (sideNodes.length === 0) return skelDom;
        const box = doc.createElement('span');
        for (const sn of sideNodes) box.appendChild(sn);
        box.appendChild(skelDom);
        return box;
      }
    }

    if ((rt && rt.isRefVal && rt.isRefVal(val)) || (val && val.$ref === true)) {
      const hit = findCycleHit(active, 'store', val.$id);
      if (hit !== null) {
        if (hit.assigned === 0) hit.assigned = cycleState.next++;
        return doc.createTextNode(`<cyclic-ref-${hit.assigned}>`);
      }
      if (!val.hasVal) {
        return doc.createTextNode('<uninitialized-ref>');
      }
      const entry: CycleEntry = { ns: 'store', id: val.$id, assigned: 0 };
      const nextActive = [entry, ...active];
      const container = doc.createElement('span');
      container.className = 'pyret-ref-box';
      const valBox = doc.createElement('span');
      valBox.className = 'replRef';
      valBox.appendChild(await renderValueInner(doc, rt, val.val, true, nextActive, cycleState));
      const refreshBtn = doc.createElement('button');
      refreshBtn.type = 'button';
      refreshBtn.className = 'pyret-ref-refresh';
      refreshBtn.title = 'Mutable ref (click to refresh current value)';
      refreshBtn.textContent = '↻';
      refreshBtn.addEventListener('click', async (e: any) => {
        if (e && typeof e.stopPropagation === 'function') e.stopPropagation();
        if (!val.hasVal) return;
        const fresh = await renderValueInner(
          doc,
          rt,
          val.val,
          true,
          [{ ns: 'store', id: val.$id, assigned: 0 }],
          { next: 1 }
        );
        valBox.textContent = '';
        valBox.appendChild(fresh);
      });
      container.appendChild(valBox);
      container.appendChild(refreshBtn);
      return container;
    }

    if ((rt && rt.isRawArrayVal && rt.isRawArrayVal(val)) || (val && Array.isArray(val.arr))) {
      const hit = findCycleHit(active, 'store', val.$id);
      if (hit !== null) {
        if (hit.assigned === 0) hit.assigned = cycleState.next++;
        return doc.createTextNode(`<cyclic-array-${hit.assigned}>`);
      }
      const entry: CycleEntry = { ns: 'store', id: val.$id, assigned: 0 };
      const nextActive = [entry, ...active];
      const rendered: any[] = [];
      for (let i = 0; i < val.arr.length; i++) {
        rendered.push(await renderValueInner(doc, rt, val.arr[i], true, nextActive, cycleState));
      }
      return renderCollectionToggleDOM(doc, 'raw-array', rendered);
    }

    if ((rt && rt.isTupleVal && rt.isTupleVal(val)) || (val && Array.isArray(val.elems))) {
      const box = doc.createElement('span');
      box.appendChild(doc.createTextNode('{'));
      for (let i = 0; i < val.elems.length; i++) {
        if (i > 0) box.appendChild(doc.createTextNode('; '));
        box.appendChild(await renderValueInner(doc, rt, val.elems[i], true, active, cycleState));
      }
      box.appendChild(doc.createTextNode('}'));
      return box;
    }

    if ((rt && rt.isRecordVal && rt.isRecordVal(val)) || (val && val.dict && Array.isArray(val.keys))) {
      const hit = findCycleHit(active, 'heap', val.$id);
      if (hit !== null) {
        if (hit.assigned === 0) hit.assigned = cycleState.next++;
        return doc.createTextNode(`<cyclic-object-${hit.assigned}>`);
      }
      const entry: CycleEntry = { ns: 'heap', id: val.$id, assigned: 0 };
      const nextActive = [entry, ...active];
      const container = doc.createElement('span');
      container.className = 'replToggle replOutput';
      const objLabel = doc.createElement('span');
      objLabel.className = 'expanded';
      objLabel.textContent = 'Object';
      const openBrace = doc.createElement('span');
      openBrace.className = 'collapsed';
      openBrace.textContent = '{';
      const closeBrace = doc.createElement('span');
      closeBrace.className = 'collapsed';
      closeBrace.textContent = '}';
      const dl = doc.createElement('dl');
      for (let i = 0; i < val.keys.length; i++) {
        const k = val.keys[i];
        const dt = doc.createElement('dt');
        dt.textContent = `${k}: `;
        const dd = doc.createElement('dd');
        dd.appendChild(await renderValueInner(doc, rt, val.dict[k], true, nextActive, cycleState));
        if (i + 1 < val.keys.length) {
          dd.appendChild(collapsedCommaSpan(doc));
        }
        dl.appendChild(dt);
        dl.appendChild(dd);
      }
      container.appendChild(objLabel);
      container.appendChild(openBrace);
      container.appendChild(dl);
      container.appendChild(closeBrace);
      container.addEventListener('click', (e: any) => {
        container.classList.toggle('expanded');
        if (e && typeof e.stopPropagation === 'function') e.stopPropagation();
      });
      return container;
    }

    if ((rt && rt.isAdtVal && rt.isAdtVal(val)) || (val && typeof val.$adt === 'number' && typeof val.$name === 'string')) {
      if (val.$singleton) {
        return doc.createTextNode(val.$name);
      }
      const hit = findCycleHit(active, 'heap', val.$id);
      if (hit !== null) {
        if (hit.assigned === 0) hit.assigned = cycleState.next++;
        return doc.createTextNode(`<cyclic-data-${hit.assigned}>`);
      }
      const entry: CycleEntry = { ns: 'heap', id: val.$id, assigned: 0 };
      const nextActive = [entry, ...active];
      const vMeta =
        rt && rt.adts && rt.adts[val.$adt] && rt.adts[val.$adt].variants
          ? rt.adts[val.$adt].variants[val.$var]
          : null;
      const fieldNames = vMeta && Array.isArray(vMeta.fields) ? vMeta.fields : [];

      const container = doc.createElement('span');
      container.className = 'replToggle replOutput';
      const nameSpan = doc.createElement('span');
      nameSpan.textContent = val.$name;
      const openParen = doc.createElement('span');
      openParen.className = 'collapsed';
      openParen.textContent = '(';
      const closeParen = doc.createElement('span');
      closeParen.className = 'collapsed';
      closeParen.textContent = ')';
      const dl = doc.createElement('dl');
      for (let i = 0; i < val.fields.length; i++) {
        const dt = doc.createElement('dt');
        dt.className = 'label expanded';
        dt.textContent = fieldNames[i] || `field-${i}`;
        const dd = doc.createElement('dd');
        dd.appendChild(await renderValueInner(doc, rt, val.fields[i], true, nextActive, cycleState));
        if (i + 1 < val.fields.length) {
          dd.appendChild(collapsedCommaSpan(doc));
        }
        dl.appendChild(dt);
        dl.appendChild(dd);
      }
      container.appendChild(nameSpan);
      container.appendChild(openParen);
      container.appendChild(dl);
      container.appendChild(closeParen);
      container.addEventListener('click', (e: any) => {
        container.classList.toggle('expanded');
        if (e && typeof e.stopPropagation === 'function') e.stopPropagation();
      });
      return container;
    }

    if (rt && typeof rt.formatReprAsync === 'function') {
      const reprStr = await rt.formatReprAsync(val);
      return doc.createTextNode(String(reprStr));
    }
    return doc.createTextNode(String(val));
  }

  async function renderValue(val: unknown, opts?: RenderValueOptions): Promise<any> {
    ensureStyles();
    const doc = getDoc();
    const rt = resolveRuntime(opts?.runtime);
    const isRepr = opts?.isRepr !== false;
    const inner = await renderValueInner(doc, rt, val, isRepr, [], { next: 1 });
    return wrapOutputRoot(doc, inner, 'span');
  }

  function makeCodeBlockDOM(doc: any, codeText: string, startLineNum?: number): any {
    if (options?.codeHighlighter) {
      return options.codeHighlighter(codeText, startLineNum);
    }
    const g = typeof globalThis !== 'undefined' ? (globalThis as any) : undefined;
    if (g && g.CodeMirror && typeof g.CodeMirror.runMode === 'function') {
      const pre = doc.createElement('pre');
      if (typeof startLineNum === 'number') {
        const ln = doc.createElement('span');
        ln.style.opacity = '0.55';
        ln.style.paddingRight = '8px';
        ln.style.userSelect = 'none';
        ln.textContent = String(startLineNum);
        pre.appendChild(ln);
      }
      g.CodeMirror.runMode(String(codeText || ''), 'pyret', (tok: string, style: string) => {
        if (style) {
          const sp = doc.createElement('span');
          sp.className = style
            .split(/\s+/)
            .map((s) => `cm-${s}`)
            .join(' ');
          sp.textContent = tok;
          pre.appendChild(sp);
        } else {
          pre.appendChild(doc.createTextNode(tok));
        }
      });
      return pre;
    }
    const lines = String(codeText || '').split(/\r?\n/);
    const pre = doc.createElement('pre');
    pre.textContent = lines
      .map((line, i) => (typeof startLineNum === 'number' ? `${startLineNum + i}  ${line}` : line))
      .join('\n');
    return pre;
  }

  function buildSnippetDOM(
    doc: any,
    locInfo: PyretLocInfo | null,
    sources: Readonly<Record<string, string>> | undefined,
    showHeader: boolean,
    onHighlight?: (loc: PyretLocInfo) => void
  ): any {
    if (!locInfo || !sources) return null;
    const srcText = sources[locInfo.source];
    if (typeof srcText !== 'string' || srcText.length === 0) return null;
    const lines = srcText.split(/\r?\n/);
    if (locInfo.startLine < 1 || locInfo.startLine > lines.length) return null;
    const endLine = Math.min(lines.length, Math.max(locInfo.startLine, Math.min(locInfo.startLine + 5, locInfo.endLine)));
    const slice = lines.slice(locInfo.startLine - 1, endLine).join('\n');
    if (slice.trim() === '') return null;

    const box = doc.createElement('div');
    box.className = 'cm-snippet';
    if (showHeader) {
      const hdr = doc.createElement('header');
      const a = doc.createElement('a');
      a.href = '#';
      a.className = 'hinted-highlight srcloc';
      a.textContent = formatLocShort(locInfo);
      a.addEventListener('click', (ev: any) => {
        if (ev && typeof ev.preventDefault === 'function') ev.preventDefault();
        if (ev && typeof ev.stopPropagation === 'function') ev.stopPropagation();
        onHighlight?.(locInfo);
      });
      hdr.appendChild(a);
      box.appendChild(hdr);
    }
    box.appendChild(makeCodeBlockDOM(doc, slice, locInfo.startLine));
    return box;
  }

  async function renderCheck(summary: CheckSummary, opts?: RenderCheckOptions): Promise<any> {
    ensureStyles();
    const doc = getDoc();
    const rt = resolveRuntime(opts?.runtime);
    const compact = opts?.compact ?? options?.compactChecks ?? false;
    const sources = opts?.sources ?? options?.sources;
    const onHighlight = opts?.onHighlightLoc ?? options?.onHighlightLoc;

    const root = doc.createElement('div');
    root.className = 'check-results';

    if (!compact) {
      const sumBlock = doc.createElement('div');
      sumBlock.className = 'check-block testing-summary';
      if (summary.total === 0) {
        sumBlock.textContent = "The program didn't define any tests.";
      } else if (summary.failed === 0) {
        sumBlock.textContent =
          summary.total === 1
            ? 'Looks shipshape, your test passed, mate!'
            : summary.total === 2
              ? 'Looks shipshape, both tests passed, mate!'
              : `Looks shipshape, all ${summary.total} tests passed, mate!`;
      } else {
        sumBlock.textContent = `${summary.passed} PASSED / ${summary.failed} FAILED`;
      }
      root.appendChild(sumBlock);
    }

    for (const blk of summary.blocks) {
      const hasFail = blk.failed > 0;
      const totalInBlk = blk.tests.length;
      const bDiv = doc.createElement('div');
      bDiv.className =
        `check-block ${hasFail ? 'check-block-failed expanded' : 'check-block-success'}` +
        (compact ? ' rpt-compact-check' : '');

      const bar = doc.createElement('div');
      bar.className = compact ? 'rpt-compact-check-bar' : 'check-block-header';
      const titleSpan = doc.createElement('span');
      if (compact) {
        const status =
          totalInBlk === 0
            ? '0 checks'
            : !hasFail
              ? `✓ ${totalInBlk}/${totalInBlk} ${totalInBlk === 1 ? 'check' : 'checks'} passed`
              : `✗ ${blk.failed} of ${totalInBlk} ${totalInBlk === 1 ? 'check' : 'checks'} failed`;
        const named = blk.name && !/^(?:check|examples)-block-\d+$/.test(blk.name) ? ` (${blk.name})` : '';
        titleSpan.textContent = `${status}${named}`;
      } else {
        titleSpan.textContent = `${blk.name}: ${blk.passed}/${totalInBlk} passed`;
      }
      const chevron = doc.createElement('span');
      const syncChevron = (): void => {
        chevron.textContent = bDiv.classList.contains('expanded') ? '▾' : '▸';
      };
      syncChevron();
      bar.appendChild(titleSpan);
      bar.appendChild(chevron);
      bar.addEventListener('click', () => {
        bDiv.classList.toggle('expanded');
        syncChevron();
      });
      bDiv.appendChild(bar);

      const body = doc.createElement('div');
      body.className = 'check-block-tests';

      for (let idx = 0; idx < blk.tests.length; idx++) {
        const t = blk.tests[idx];
        const locInfo = parsePyretLocString(t.loc);
        const tDiv = doc.createElement('div');
        tDiv.className = `check-block-test ${t.passed ? 'passing-test' : 'failing-test'}`;

        const hdr = doc.createElement('header');
        const link = doc.createElement('a');
        link.href = '#';
        link.className = 'hinted-highlight srcloc';
        link.textContent = `Test ${idx + 1}`;
        if (locInfo) {
          link.title = formatLocShort(locInfo);
          link.addEventListener('click', (ev: any) => {
            if (ev && typeof ev.preventDefault === 'function') ev.preventDefault();
            if (ev && typeof ev.stopPropagation === 'function') ev.stopPropagation();
            onHighlight?.(locInfo);
          });
        }
        hdr.appendChild(link);
        hdr.appendChild(doc.createTextNode(t.passed ? ': Passed' : ': Failed'));
        tDiv.appendChild(hdr);

        const snip = buildSnippetDOM(doc, locInfo, sources, false, onHighlight);
        if (snip) tDiv.appendChild(snip);

        if (!t.passed) {
          const reasonDiv = doc.createElement('div');
          reasonDiv.className = 'test-reason';
          const rawOpTag = String(t.opTag || '');
          const isBecauseFail = rawOpTag.startsWith('because-fail:');
          const innerOpTag = isBecauseFail ? rawOpTag.slice('because-fail:'.length) : rawOpTag;
          const leftLabel = isBecauseFail ? 'explanation' : 'left side';

          if (innerOpTag.startsWith('bin:') && t.leftVal !== undefined && t.rightVal !== undefined) {
            const opDisp = innerOpTag.slice(4);
            const p = doc.createElement('p');
            p.textContent = isBecauseFail
              ? `The explanation in the because-clause failed (${opDisp}):`
              : `The test operator ${opDisp} failed:`;
            reasonDiv.appendChild(p);

            const diff = doc.createElement('div');
            diff.className = 'check-diff';
            const leftRow = doc.createElement('div');
            const leftLbl = doc.createElement('strong');
            leftLbl.textContent = `${leftLabel}: `;
            leftRow.appendChild(leftLbl);
            leftRow.appendChild(await renderValueInner(doc, rt, t.leftVal, true, [], { next: 1 }));
            const rightRow = doc.createElement('div');
            const rightLbl = doc.createElement('strong');
            rightLbl.textContent = 'right side: ';
            rightRow.appendChild(rightLbl);
            rightRow.appendChild(await renderValueInner(doc, rt, t.rightVal, true, [], { next: 1 }));
            diff.appendChild(leftRow);
            diff.appendChild(rightRow);
            reasonDiv.appendChild(diff);
          } else {
            const p = doc.createElement('p');
            p.textContent = t.message;
            reasonDiv.appendChild(p);
          }
          tDiv.appendChild(reasonDiv);
        }

        body.appendChild(tDiv);
      }

      bDiv.appendChild(body);
      root.appendChild(bDiv);
    }

    return wrapOutputRoot(doc, root, 'div');
  }

  function renderErrorDisplayTree(
    doc: any,
    ed: any,
    sources: Readonly<Record<string, string>> | undefined,
    collectedLocs: PyretLocInfo[],
    onHighlight?: (loc: PyretLocInfo) => void,
    locMapper?: (loc: PyretLocInfo) => PyretLocInfo | null
  ): any {
    if (!ed || typeof ed !== 'object') {
      return doc.createTextNode(String(ed == null ? '' : ed));
    }
    const kind = ed.$name;
    if (kind === 'text') return doc.createTextNode(String(ed.str || ''));
    if (kind === 'embed') return doc.createTextNode(String(ed.val == null ? '' : ed.val));
    if (kind === 'code') {
      const c = doc.createElement('code');
      c.appendChild(renderErrorDisplayTree(doc, ed.contents, sources, collectedLocs, onHighlight, locMapper));
      return c;
    }
    if (kind === 'paragraph') {
      const p = doc.createElement('p');
      for (const ch of ed.contents || []) {
        p.appendChild(renderErrorDisplayTree(doc, ch, sources, collectedLocs, onHighlight, locMapper));
      }
      return p;
    }
    if (kind === 'v-sequence' || kind === 'optional') {
      const div = doc.createElement('div');
      if (kind === 'optional') {
        div.appendChild(renderErrorDisplayTree(doc, ed.contents, sources, collectedLocs, onHighlight, locMapper));
      } else {
        for (const ch of ed.contents || []) {
          div.appendChild(renderErrorDisplayTree(doc, ch, sources, collectedLocs, onHighlight, locMapper));
        }
      }
      return div;
    }
    if (kind === 'h-sequence' || kind === 'h-sequence-sep') {
      const sp = doc.createElement('span');
      const arr = ed.contents || [];
      for (let i = 0; i < arr.length; i++) {
        if (i > 0) {
          const sep =
            kind === 'h-sequence-sep' && i === arr.length - 1 && typeof ed.last === 'string'
              ? ed.last
              : typeof ed.sep === 'string'
                ? ed.sep
                : '';
          if (sep) sp.appendChild(doc.createTextNode(sep));
        }
        sp.appendChild(renderErrorDisplayTree(doc, arr[i], sources, collectedLocs, onHighlight, locMapper));
      }
      return sp;
    }
    if (kind === 'bulleted-sequence') {
      const ul = doc.createElement('ul');
      for (const ch of ed.contents || []) {
        const li = doc.createElement('li');
        li.appendChild(renderErrorDisplayTree(doc, ch, sources, collectedLocs, onHighlight, locMapper));
        ul.appendChild(li);
      }
      return ul;
    }
    if (kind === 'loc' || kind === 'loc-display' || kind === 'highlight') {
      const rawLoc = kind === 'highlight' ? ed.locs && ed.locs[0] : ed.loc;
      let info = locToInfo(rawLoc);
      if (info && locMapper) info = locMapper(info) || info;
      if (info) collectedLocs.push(info);
      const a = doc.createElement('a');
      a.href = '#';
      a.className = 'hinted-highlight srcloc';
      if (kind === 'loc') {
        a.textContent = info ? formatLocShort(info) : String(rawLoc);
      } else {
        a.appendChild(renderErrorDisplayTree(doc, ed.contents, sources, collectedLocs, onHighlight, locMapper));
      }
      if (info) {
        const targetInfo = info;
        a.addEventListener('click', (ev: any) => {
          if (ev && typeof ev.preventDefault === 'function') ev.preventDefault();
          if (ev && typeof ev.stopPropagation === 'function') ev.stopPropagation();
          onHighlight?.(targetInfo);
        });
      }
      return a;
    }
    if (kind === 'cmcode') {
      let info = locToInfo(ed.loc);
      if (info && locMapper) info = locMapper(info) || info;
      if (info) {
        collectedLocs.push(info);
        const sn = buildSnippetDOM(doc, info, sources, true, onHighlight);
        if (sn) return sn;
      }
      return doc.createTextNode('');
    }
    if (kind === 'maybe-stack-loc') {
      return renderErrorDisplayTree(doc, ed.contentsWithoutLoc, sources, collectedLocs, onHighlight, locMapper);
    }
    return doc.createTextNode('');
  }

  function renderError(errInput: unknown, opts?: RenderErrorOptions): any {
    ensureStyles();
    const doc = getDoc();
    const rawErr = errInput as any;
    const sources = opts?.sources ?? options?.sources;
    const onHighlight = opts?.onHighlightLoc ?? options?.onHighlightLoc;
    const locMapper = opts?.locMapper;

    const errDiv = doc.createElement('div');
    errDiv.className = 'compile-error';

    const msgText =
      rawErr && typeof rawErr.rawMessage === 'string' && rawErr.rawMessage.length > 0
        ? rawErr.rawMessage
        : rawErr && typeof rawErr.message === 'string' && rawErr.message.length > 0
          ? rawErr.message
          : String(rawErr ?? 'Unknown error');

    let locInfo = rawErr && rawErr.loc ? locToInfo(rawErr.loc) : null;
    const lead = parseLeadingLoc(msgText);
    if (!locInfo && lead) locInfo = lead.locInfo;
    if (!locInfo) locInfo = parsePyretLocString(msgText);
    if (locInfo && locMapper) locInfo = locMapper(locInfo) || locInfo;

    if (rawErr && typeof rawErr.renderReason === 'function') {
      try {
        const collected: PyretLocInfo[] = [];
        const edDom = renderErrorDisplayTree(doc, rawErr.renderReason(), sources, collected, onHighlight, locMapper);
        errDiv.appendChild(edDom);
        const primary = locInfo || collected[0] || null;
        if (primary && !errDiv.querySelector('.cm-snippet')) {
          const sn = buildSnippetDOM(doc, primary, sources, true, onHighlight);
          if (sn) errDiv.appendChild(sn);
        }
        return wrapOutputRoot(doc, errDiv, 'div');
      } catch (_e) {}
    }

    const dynTag =
      rawErr &&
      rawErr.name === 'StaticPyretError' &&
      typeof rawErr.tag === 'string' &&
      rawErr.tag.length > 0 &&
      rawErr.tag !== 'user-raise' &&
      rawErr.tag !== 'user-break'
        ? rawErr.tag
        : undefined;
    if (dynTag) {
      const hdr = doc.createElement('div');
      hdr.className = 'pyret-error-tag-header';
      hdr.appendChild(doc.createTextNode('Runtime error '));
      const badge = doc.createElement('code');
      badge.className = 'pyret-error-tag';
      badge.textContent = `[${dynTag}]`;
      hdr.appendChild(badge);
      errDiv.appendChild(hdr);
    }

    const p = doc.createElement('p');
    p.style.whiteSpace = 'pre-wrap';
    let bodyText = lead ? lead.rest : msgText;
    if (dynTag && bodyText.startsWith(`[${dynTag}]`)) {
      bodyText = bodyText.slice(dynTag.length + 2).trimStart();
    }
    p.textContent = bodyText || (dynTag ? `[${dynTag}]` : '');
    errDiv.appendChild(p);

    if (locInfo) {
      const sn = buildSnippetDOM(doc, locInfo, sources, true, onHighlight);
      if (sn) {
        errDiv.appendChild(sn);
      } else {
        const locRow = doc.createElement('p');
        locRow.appendChild(doc.createTextNode('at '));
        const a = doc.createElement('a');
        a.href = '#';
        a.className = 'hinted-highlight srcloc';
        a.textContent = formatLocShort(locInfo);
        const targetInfo = locInfo;
        a.addEventListener('click', (ev: any) => {
          if (ev && typeof ev.preventDefault === 'function') ev.preventDefault();
          if (ev && typeof ev.stopPropagation === 'function') ev.stopPropagation();
          onHighlight?.(targetInfo);
        });
        locRow.appendChild(a);
        errDiv.appendChild(locRow);
      }
    }

    const rawStack: readonly string[] = rawErr && Array.isArray(rawErr.pyretStack) ? rawErr.pyretStack : [];
    if (rawStack.length > 0) {
      const traceWrap = doc.createElement('div');
      traceWrap.style.marginTop = '6px';
      const toggle = doc.createElement('a');
      toggle.href = '#';
      toggle.className = 'srcloc';
      toggle.textContent = 'Show program evaluation trace...';
      const list = doc.createElement('div');
      list.className = 'pyret-stack-trace';
      list.style.display = 'none';
      list.style.marginTop = '4px';

      for (const frameStr of rawStack) {
        const fLoc = parsePyretLocString(frameStr);
        const row = doc.createElement('div');
        if (fLoc) {
          const sn = buildSnippetDOM(doc, fLoc, sources, true, onHighlight);
          if (sn) {
            row.appendChild(sn);
          } else {
            row.appendChild(doc.createTextNode('from '));
            const a = doc.createElement('a');
            a.href = '#';
            a.className = 'srcloc';
            a.textContent = formatLocShort(fLoc);
            a.addEventListener('click', (ev: any) => {
              if (ev && typeof ev.preventDefault === 'function') ev.preventDefault();
              onHighlight?.(fLoc);
            });
            row.appendChild(a);
          }
        } else {
          row.textContent = `from ${frameStr}`;
        }
        list.appendChild(row);
      }

      toggle.addEventListener('click', (ev: any) => {
        if (ev && typeof ev.preventDefault === 'function') ev.preventDefault();
        const isOpen = list.style.display !== 'none';
        list.style.display = isOpen ? 'none' : 'block';
        toggle.textContent = isOpen ? 'Show program evaluation trace...' : 'Hide program evaluation trace';
      });
      traceWrap.appendChild(toggle);
      traceWrap.appendChild(list);
      errDiv.appendChild(traceWrap);
    }

    return wrapOutputRoot(doc, errDiv, 'div');
  }

  async function renderSpy(
    title: string,
    items: readonly { readonly name: string; readonly val: unknown; readonly loc?: string }[],
    opts?: RenderValueOptions
  ): Promise<any> {
    ensureStyles();
    const doc = getDoc();
    const rt = resolveRuntime(opts?.runtime);
    const box = doc.createElement('div');
    box.className = 'spy-block';
    if (title) {
      const t = doc.createElement('div');
      t.className = 'spy-title';
      t.textContent = title;
      box.appendChild(t);
    }
    const tbl = doc.createElement('table');
    tbl.className = 'pyret-table';
    const tbody = doc.createElement('tbody');
    for (const it of items) {
      const tr = doc.createElement('tr');
      const tdName = doc.createElement('td');
      tdName.textContent = it.name;
      const tdVal = doc.createElement('td');
      tdVal.appendChild(await renderValueInner(doc, rt, it.val, true, [], { next: 1 }));
      tr.appendChild(tdName);
      tr.appendChild(tdVal);
      tbody.appendChild(tr);
    }
    tbl.appendChild(tbody);
    box.appendChild(tbl);
    return wrapOutputRoot(doc, box, 'div');
  }

  async function renderCallTrace(trace: CallTraceResult, opts?: RenderCallTraceOptions): Promise<any> {
    ensureStyles();
    const doc = getDoc();
    const rt = resolveRuntime(opts?.runtime);

    const wrap = doc.createElement('div');
    wrap.className = 'pyret-call-trace';

    const toolbar = doc.createElement('div');
    toolbar.className = 'pyret-trace-toolbar';
    const summaryLbl = doc.createElement('span');
    summaryLbl.style.fontWeight = '600';
    summaryLbl.textContent = `Call Trace (${trace.totalCalls} call${trace.totalCalls === 1 ? '' : 's'}${trace.truncated ? ', truncated' : ''})`;
    toolbar.appendChild(summaryLbl);

    const treeMount = doc.createElement('div');
    treeMount.className = 'pyret-trace-tree';

    const allNodes: CallTraceNode[] = [];
    const collectDfs = (nodes: readonly CallTraceNode[]): void => {
      for (const n of nodes) {
        allNodes.push(n);
        collectDfs(n.children);
      }
    };
    collectDfs(trace.roots);

    const bfsOrder: number[] = [];
    const queue: CallTraceNode[] = [...trace.roots];
    while (queue.length > 0) {
      const cur = queue.shift()!;
      bfsOrder.push(cur.id);
      for (const ch of cur.children) queue.push(ch);
    }
    const dfsOrder: number[] = allNodes.map((n) => n.id);

    let mode: 'all' | 'breadth-first' | 'depth-first' = opts?.initialMode ?? 'all';
    let revealedCount = mode === 'all' ? allNodes.length : Math.min(1, allNodes.length);

    const stepBtn = doc.createElement('button');
    stepBtn.type = 'button';
    stepBtn.className = 'pyret-trace-btn';
    stepBtn.textContent = 'Next Step →';

    const modeBtns: { readonly m: 'all' | 'breadth-first' | 'depth-first'; readonly label: string; el?: any }[] = [
      { m: 'all', label: 'All' },
      { m: 'breadth-first', label: 'Breadth-first' },
      { m: 'depth-first', label: 'Depth-first' },
    ];

    const rebuildTree = async (): Promise<void> => {
      const order = mode === 'breadth-first' ? bfsOrder : dfsOrder;
      const visibleIds =
        mode === 'all'
          ? new Set(dfsOrder)
          : new Set(order.slice(0, Math.max(0, Math.min(revealedCount, order.length))));
      stepBtn.style.display = mode === 'all' ? 'none' : '';
      stepBtn.disabled = revealedCount >= order.length;

      for (const mb of modeBtns) {
        if (mb.el) {
          mb.el.classList.toggle('is-active', mb.m === mode);
        }
      }

      const renderNode = async (node: CallTraceNode): Promise<any> => {
        if (!visibleIds.has(node.id)) return null;
        const nDiv = doc.createElement('div');
        nDiv.className = 'pyret-trace-node';

        const head = doc.createElement('div');
        head.className = 'pyret-trace-head';
        if (node.isTail) {
          const tb = doc.createElement('span');
          tb.className = 'pyret-trace-tail-badge';
          tb.textContent = 'tail';
          head.appendChild(tb);
        }
        const callSpan = doc.createElement('span');
        callSpan.appendChild(doc.createTextNode(`${node.fnName}(`));
        for (let i = 0; i < node.args.length; i++) {
          if (i > 0) callSpan.appendChild(doc.createTextNode(', '));
          callSpan.appendChild(await renderValueInner(doc, rt, node.args[i], true, [], { next: 1 }));
        }
        callSpan.appendChild(doc.createTextNode(')'));
        head.appendChild(callSpan);

        const allDescRevealed =
          mode === 'all' || node.children.every((ch) => visibleIds.has(ch.id));
        if (node.status === 'returned' && allDescRevealed) {
          head.appendChild(doc.createTextNode(' ⇒ '));
          head.appendChild(await renderValueInner(doc, rt, node.returnValue, true, [], { next: 1 }));
        } else if (node.status === 'threw') {
          const errSpan = doc.createElement('span');
          errSpan.style.color = '#dc2626';
          errSpan.textContent = ' ⇒ ✗ raised';
          head.appendChild(errSpan);
        } else {
          head.appendChild(doc.createTextNode(' ⇒ …'));
        }

        nDiv.appendChild(head);
        for (const ch of node.children) {
          const chDom = await renderNode(ch);
          if (chDom) nDiv.appendChild(chDom);
        }
        return nDiv;
      };

      treeMount.textContent = '';
      if (trace.roots.length === 0) {
        const empty = doc.createElement('div');
        empty.style.color = '#64748b';
        empty.textContent = 'No user function calls recorded.';
        treeMount.appendChild(empty);
        return;
      }
      for (const r of trace.roots) {
        const rDom = await renderNode(r);
        if (rDom) treeMount.appendChild(rDom);
      }
    };

    for (const mb of modeBtns) {
      const b = doc.createElement('button');
      b.type = 'button';
      b.className = 'pyret-trace-btn';
      b.textContent = mb.label;
      b.addEventListener('click', () => {
        mode = mb.m;
        revealedCount = mode === 'all' ? allNodes.length : Math.min(1, allNodes.length);
        void rebuildTree();
      });
      mb.el = b;
      toolbar.appendChild(b);
    }

    stepBtn.addEventListener('click', () => {
      revealedCount = Math.min(allNodes.length, revealedCount + 1);
      void rebuildTree();
    });
    toolbar.appendChild(stepBtn);

    wrap.appendChild(toolbar);
    wrap.appendChild(treeMount);
    await rebuildTree();
    return wrapOutputRoot(doc, wrap, 'div');
  }

  async function renderOutcome(outcome: PyretChunkOutcome, opts?: RenderOutcomeOptions): Promise<any> {
    ensureStyles();
    const doc = getDoc();
    const rawRt =
      opts?.runtime ??
      (outcome.rawEntry && outcome.rawEntry.tag === 'run-success' ? outcome.rawEntry.runtime : undefined);
    const rt = resolveRuntime(rawRt);
    const sources = opts?.sources ?? options?.sources;
    const onHighlight = opts?.onHighlightLoc ?? options?.onHighlightLoc;

    const box = doc.createElement('div');
    box.className = 'pyret-outcome-box';

    if (outcome.templateRecovery && outcome.templateRecovery.diagnostics.length > 0) {
      const banner = doc.createElement('div');
      banner.className = 'rpt-template-recovery-banner';
      banner.textContent = `Partial program: ${outcome.templateRecovery.diagnostics.length} static error(s) substituted with ...`;
      box.appendChild(banner);
    }

    if (outcome.stdout) {
      const pre = doc.createElement('pre');
      pre.className = 'pyret-stdout';
      pre.textContent = outcome.stdout;
      box.appendChild(pre);
    }

    if (!outcome.ok && outcome.error !== undefined) {
      box.appendChild(
        renderError(outcome.error, {
          sources,
          onHighlightLoc: onHighlight,
          templateRecovery: outcome.templateRecovery,
        })
      );
      if (outcome.callTrace && outcome.callTrace.totalCalls > 0) {
        box.appendChild(await renderCallTrace(outcome.callTrace, { runtime: rt }));
      }
      return wrapOutputRoot(doc, box, 'div');
    }

    if (opts?.showBindings) {
      for (const dv of outcome.definedValues) {
        const row = doc.createElement('div');
        row.className = 'pyret-binding-row';
        const nm = doc.createElement('span');
        nm.className = 'pyret-binding-name';
        nm.textContent = dv.name;
        const eq = doc.createElement('span');
        eq.textContent = '=';
        row.appendChild(nm);
        row.appendChild(eq);
        row.appendChild(await renderValueInner(doc, rt, dv.value, true, [], { next: 1 }));
        box.appendChild(row);
      }
    }

    for (const outVal of outcome.topOutputs) {
      const itemDiv = doc.createElement('div');
      itemDiv.appendChild(await renderValueInner(doc, rt, outVal, true, [], { next: 1 }));
      box.appendChild(itemDiv);
    }

    if (outcome.checkSummary && outcome.checkSummary.total > 0) {
      box.appendChild(
        await renderCheck(outcome.checkSummary, {
          runtime: rt,
          compact: opts?.compactChecks ?? options?.compactChecks,
          sources,
          onHighlightLoc: onHighlight,
          templateRecovery: outcome.templateRecovery,
        })
      );
    }

    if (outcome.callTrace && outcome.callTrace.totalCalls > 0) {
      box.appendChild(await renderCallTrace(outcome.callTrace, { runtime: rt }));
    }

    return wrapOutputRoot(doc, box, 'div');
  }

  function defaultDialogOnInteract(port: ReactorPort): void {
    const doc = getDoc();
    const win = doc.defaultView || (typeof globalThis !== 'undefined' ? (globalThis as any).window : null);
    const modal = openModalDialog(port.title);
    const canvas = doc.createElement('canvas');
    canvas.className = 'pyret-image-canvas';
    canvas.tabIndex = 0;
    const stateHost = doc.createElement('div');
    stateHost.className = 'pyret-output';
    stateHost.style.display = 'none';

    modal.body.appendChild(canvas);
    modal.body.appendChild(stateHost);

    const paintFrame = (view: ReactorFrameView): void => {
      if (view.kind === 'state') {
        canvas.style.display = 'none';
        stateHost.style.display = 'block';
        stateHost.textContent = view.formattedState ?? String(view.value);
        void renderValue(view.value, { runtime: port.runtime.rawRuntime }).then((node) => {
          stateHost.textContent = '';
          stateHost.appendChild(node);
        });
      } else {
        stateHost.style.display = 'none';
        canvas.style.display = 'block';
        port.runtime.image.renderOnCanvas(view.value, canvas);
      }
    };

    paintFrame(port.initialView);
    try {
      canvas.focus({ preventScroll: true });
    } catch (_e) {}

    const onKeyDown = (ev: any): void => {
      const norm = port.normalizeKeyEvent(ev);
      if (norm.key === 'escape') {
        if (ev && typeof ev.preventDefault === 'function') ev.preventDefault();
        modal.close();
        return;
      }
      if (
        norm.key === 'up' ||
        norm.key === 'down' ||
        norm.key === 'left' ||
        norm.key === 'right' ||
        norm.key === ' '
      ) {
        if (ev && typeof ev.preventDefault === 'function') ev.preventDefault();
      }
      if (norm.key) {
        port.pushEvent({
          kind: 'keypress',
          key: norm.key,
          code: norm.code,
          modifiers: norm.modifiers,
          symbol: norm.symbol,
        });
      }
    };

    const onKeyUp = (ev: any): void => {
      const norm = port.normalizeKeyEvent(ev);
      if (norm.key && norm.key !== 'escape') {
        port.pushEvent({
          kind: 'keyup',
          key: norm.key,
          code: norm.code,
          modifiers: norm.modifiers,
          symbol: norm.symbol,
        });
      }
    };

    const makeMouse = (mouseKind: 'move' | 'button-down' | 'button-up') => (ev: any): void => {
      const rect = typeof canvas.getBoundingClientRect === 'function' ? canvas.getBoundingClientRect() : { left: 0, top: 0 };
      port.pushEvent({
        kind: 'mouse',
        mouseKind,
        x: Math.round((ev.clientX || 0) - rect.left),
        y: Math.round((ev.clientY || 0) - rect.top),
      });
    };

    const onMove = makeMouse('move');
    const onDown = makeMouse('button-down');
    const onUp = makeMouse('button-up');

    if (win && typeof win.addEventListener === 'function') {
      win.addEventListener('keydown', onKeyDown, true);
      win.addEventListener('keyup', onKeyUp, true);
    }
    canvas.addEventListener('mousemove', onMove);
    canvas.addEventListener('mousedown', onDown);
    canvas.addEventListener('mouseup', onUp);

    let listenersActive = true;
    const detach = (): void => {
      if (!listenersActive) return;
      listenersActive = false;
      if (win && typeof win.removeEventListener === 'function') {
        win.removeEventListener('keydown', onKeyDown, true);
        win.removeEventListener('keyup', onKeyUp, true);
      }
      canvas.removeEventListener('mousemove', onMove);
      canvas.removeEventListener('mousedown', onDown);
      canvas.removeEventListener('mouseup', onUp);
    };

    port.onFrame((view, _sec, isStopped, closeWhenStop) => {
      paintFrame(view);
      if (isStopped) {
        if (closeWhenStop) {
          detach();
          modal.close();
        } else {
          modal.titleSpan.textContent = `${port.title} (stopped)`;
        }
      }
    });

    port.onClose((removeDom) => {
      detach();
      if (removeDom) {
        modal.close();
      }
    });

    modal.onDismiss(() => {
      detach();
      port.stop();
    });
  }

  function defaultDialogOnChartDisplay(session: any): void {
    const doc = getDoc();
    let view: any = null;
    let settled = false;

    const modal = openModalDialog('Interactive Chart', [
      {
        label: 'Save PNG',
        onClick: () => {
          if (!view || typeof view.toImageURL !== 'function') return;
          Promise.resolve(view.toImageURL('png'))
            .then((uri: string) => {
              const dl = doc.createElement('a');
              dl.href = uri;
              dl.download = 'chart.png';
              dl.click();
            })
            .catch(() => {});
        },
      },
    ]);

    const chartEl = doc.createElement('div');
    modal.body.appendChild(chartEl);

    const cleanSpec = { ...session.spec };
    delete cleanSpec.addControls;
    delete cleanSpec.onExit;

    try {
      view = new session.vega.View(session.vega.parse(cleanSpec), {
        container: chartEl,
        renderer: 'svg',
        hover: true,
      });
      view.width(session.width).height(session.height).resize();
      Promise.resolve(view.runAsync())
        .then(() =>
          typeof session.rebuildAxisLabelsAsync === 'function' ? session.rebuildAxisLabelsAsync(view) : undefined
        )
        .catch((err) => {
          if (!settled) {
            settled = true;
            modal.close();
            session.reject(err);
          }
        });
    } catch (err) {
      settled = true;
      modal.close();
      session.reject(err);
      return;
    }

    session.onCancel(() => {
      settled = true;
      try {
        if (view && typeof view.finalize === 'function') view.finalize();
      } catch (_e) {}
      modal.close();
    });

    modal.onDismiss(() => {
      if (settled) return;
      settled = true;
      try {
        const snap = session.renderViewSnapshot(view, session.width, session.height);
        if (view && typeof view.finalize === 'function') view.finalize();
        session.resolve(snap);
      } catch (err) {
        session.reject(err);
      }
    });
  }

  function defaultDialogPrompt(msg: string): Promise<string> {
    const doc = getDoc();
    return new Promise<string>((resolve) => {
      let resolved = false;
      const modal = openModalDialog('Input Required');
      const form = doc.createElement('form');
      form.style.display = 'flex';
      form.style.flexDirection = 'column';
      form.style.gap = '10px';
      form.style.minWidth = '280px';

      const lbl = doc.createElement('label');
      lbl.style.fontFamily = 'system-ui, sans-serif';
      lbl.style.fontSize = '13px';
      lbl.textContent = msg;

      const input = doc.createElement('input');
      input.type = 'text';
      input.style.padding = '6px 8px';
      input.style.border = '1px solid #cbd5e1';
      input.style.borderRadius = '5px';
      input.style.fontSize = '13px';

      const submit = doc.createElement('button');
      submit.type = 'submit';
      submit.className = 'pyret-modal-btn';
      submit.textContent = 'OK';

      form.appendChild(lbl);
      form.appendChild(input);
      form.appendChild(submit);
      modal.body.appendChild(form);
      try {
        input.focus();
      } catch (_e) {}

      form.addEventListener('submit', (ev: any) => {
        if (ev && typeof ev.preventDefault === 'function') ev.preventDefault();
        if (!resolved) {
          resolved = true;
          const val = String(input.value || '');
          modal.close();
          resolve(val);
        }
      });

      modal.onDismiss(() => {
        if (!resolved) {
          resolved = true;
          resolve('');
        }
      });
    });
  }

  const runtimeHooks: PyretRuntimeHooks = {
    onInteract: defaultDialogOnInteract,
    onChartDisplay: defaultDialogOnChartDisplay,
    promptHandler: defaultDialogPrompt,
    transformImageUrl: options?.transformImageUrl,
    vegaLib: options?.vegaLib,
    __bindRuntimeGetter(getter: () => any) {
      boundRuntimeGetter = getter;
    },
  };

  return {
    runtimeHooks,
    bindEvaluator(evaluator: PyretEvaluator) {
      boundRuntimeGetter = () => evaluator.runtime;
    },
    ensureStyles,
    registerOpaqueRenderer(tag: string, fn: OpaqueValueRenderer) {
      opaqueRenderers.set(tag, fn);
      return () => {
        if (opaqueRenderers.get(tag) === fn) {
          opaqueRenderers.delete(tag);
        }
      };
    },
    registerValueRenderer(predicate, fn) {
      const entry = { predicate, fn };
      customRenderers.push(entry);
      return () => {
        const idx = customRenderers.indexOf(entry);
        if (idx >= 0) customRenderers.splice(idx, 1);
      };
    },
    renderValue,
    renderCheck,
    renderError,
    renderSpy,
    renderCallTrace,
    renderOutcome,
  };
}
