import * as A from '../ast';
import { InferContext } from './infer-context';
import { TABLE_BUILTIN_METHODS, unwrapParens } from './infer-prepass';
import { deref, ITy, ScopeEnv } from './infer-types';

export type ReceiverCandidate =
  | { readonly tag: 'adt'; readonly adtId: number }
  | { readonly tag: 'table' };

type LitKind = 'str' | 'num' | 'bool' | undefined;

function litKind(e: A.Expr): LitKind {
  const u = unwrapParens(e);
  if (A.isSStr(u)) return 'str';
  if (A.isSNum(u) || A.isSFrac(u)) return 'num';
  if (A.isSBool(u)) return 'bool';
  return undefined;
}

function concreteKind(t: ITy): LitKind | 'other' | undefined {
  const d = deref(t);
  if (d.tag === 'str' || d.tag === 'sing_str') return 'str';
  if (d.tag === 'num') return 'num';
  if (d.tag === 'bool') return 'bool';
  if (
    d.tag === 'data' ||
    d.tag === 'record' ||
    d.tag === 'arrow' ||
    d.tag === 'table' ||
    d.tag === 'tuple' ||
    d.tag === 'nothing' ||
    d.tag === 'raw_array'
  ) {
    return 'other';
  }
  return undefined;
}

function argFits(arg: A.Expr, paramTy: ITy): boolean {
  const lk = litKind(arg);
  if (lk === undefined) return true;
  const pk = concreteKind(paramTy);
  return pk === undefined || pk === lk;
}

export function receiverCandidates(
  st: InferContext,
  scope: ScopeEnv,
  field: string,
  callArgs: readonly A.Expr[]
): ReceiverCandidate[] {
  const out: ReceiverCandidate[] = [];
  const seen = new Set<number>();
  for (const tEntry of scope.types.values()) {
    if (tEntry.kind !== 'adt' || seen.has(tEntry.adtId)) continue;
    const meta = st.adts[tEntry.adtId];
    if (!meta) continue;
    if (meta.name === 'Array' && field === 'sort-nums') {
      seen.add(tEntry.adtId);
      out.push({ tag: 'adt', adtId: tEntry.adtId });
      continue;
    }
    const mInfo = meta.methods.get(field);
    if (!mInfo) continue;
    const params = mInfo.paramTys.slice(1);
    if (params.length !== callArgs.length) continue;
    if (!params.every((p, i) => argFits(callArgs[i], p))) continue;
    seen.add(tEntry.adtId);
    out.push({ tag: 'adt', adtId: tEntry.adtId });
  }
  const spec = TABLE_BUILTIN_METHODS.get(field);
  if (
    spec !== undefined &&
    spec.arity === callArgs.length &&
    spec.keyArgIdxs.every((i) => {
      const lk = litKind(callArgs[i]);
      return lk === undefined || lk === 'str';
    })
  ) {
    out.push({ tag: 'table' });
  }
  return out;
}

export function receiverCandidateName(st: InferContext, c: ReceiverCandidate): string {
  return c.tag === 'table' ? 'Table' : st.adts[c.adtId].name;
}

export function ambiguousReceiverMessage(
  recvName: string | undefined,
  field: string,
  candidateNames: readonly string[]
): string {
  const who = recvName !== undefined ? `'${recvName}'` : 'the receiver';
  const names = candidateNames.map((n) => `'${n}'`);
  const list = names.length === 2 ? `${names[0]} or ${names[1]}` : `${names.slice(0, -1).join(', ')}, or ${names[names.length - 1]}`;
  return `Cannot tell the type of ${who} from '.${field}(...)' alone: it could be ${list}. Add an annotation to ${who}`;
}
