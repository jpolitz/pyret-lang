import {
  Awaitable,
  definePyretModule,
  PBoolean,
  PList,
  PNothing,
  PNumber,
  POpaque,
  POption,
  PRawArray,
  PString,
  PTuple,
  RuntimeFFI,
  t,
} from '../ffi';

const SHIFT = 5;
const SIZE = 1 << SHIFT;
const MASK = SIZE - 1;
const MAX_ARRAY_MAP_SIZE = SIZE / 4;
const MAX_BITMAP_INDEXED_SIZE = SIZE / 2;
const MIN_HASH_ARRAY_MAP_SIZE = SIZE / 4;
const STRING_HASH_CACHE_MIN_STRLEN = 16;
const STRING_HASH_CACHE_MAX_SIZE = 255;

const NOT_SET: unique symbol = Symbol('NOT_SET');
type NotSet = typeof NOT_SET;

class OwnerId {}

interface MutFlag {
  v: boolean;
}

interface LeafEntry {
  readonly tag: 'entry';
  readonly keyHash: number;
  readonly key: string;
  readonly value: unknown;
}

interface ArrayMapNode {
  readonly tag: 'array';
  readonly owner: OwnerId | null;
  readonly entries: LeafEntry[];
}

interface BitmapIndexedNode {
  readonly tag: 'bitmap';
  readonly owner: OwnerId | null;
  readonly bitmap: number;
  readonly nodes: HamtNode[];
}

interface HashArrayMapNode {
  readonly tag: 'table';
  readonly owner: OwnerId | null;
  readonly count: number;
  readonly nodes: (HamtNode | undefined)[];
}

interface HashCollisionNode {
  readonly tag: 'collision';
  readonly owner: OwnerId | null;
  readonly keyHash: number;
  readonly entries: LeafEntry[];
}

type HamtNode =
  | LeafEntry
  | ArrayMapNode
  | BitmapIndexedNode
  | HashArrayMapNode
  | HashCollisionNode;

interface ImmHamt {
  readonly size: number;
  readonly root: HamtNode | undefined;
  readonly owner: OwnerId | null;
}

let stringHashCacheSize = 0;
let stringHashCache: Record<string, number> = Object.create(null);

function smi(i32: number): number {
  return ((i32 >>> 1) & 0x40000000) | (i32 & 0xbfffffff);
}

function computeHashString(str: string): number {
  let h = 0;
  for (let i = 0; i < str.length; i++) {
    h = (31 * h + str.charCodeAt(i)) | 0;
  }
  return smi(h);
}

function hashString(str: string): number {
  if (str.length <= STRING_HASH_CACHE_MIN_STRLEN) {
    return computeHashString(str);
  }
  const cached = stringHashCache[str];
  if (cached !== undefined) return cached;
  const h = computeHashString(str);
  if (stringHashCacheSize === STRING_HASH_CACHE_MAX_SIZE) {
    stringHashCacheSize = 0;
    stringHashCache = Object.create(null);
  }
  stringHashCacheSize++;
  stringHashCache[str] = h;
  return h;
}

function popCount(x: number): number {
  x = x - ((x >> 1) & 0x55555555);
  x = (x & 0x33333333) + ((x >> 2) & 0x33333333);
  x = (x + (x >> 4)) & 0x0f0f0f0f;
  x = x + (x >> 8);
  x = x + (x >> 16);
  return x & 0x7f;
}

function setIn<T>(arr: T[], idx: number, val: T, canEdit: boolean): T[] {
  const next = canEdit ? arr : arr.slice();
  next[idx] = val;
  return next;
}

function spliceIn<T>(arr: T[], idx: number, val: T, canEdit: boolean): T[] {
  if (canEdit) {
    arr.splice(idx, 0, val);
    return arr;
  }
  const newLen = arr.length + 1;
  const next = new Array<T>(newLen);
  let after = 0;
  for (let i = 0; i < newLen; i++) {
    if (i === idx) {
      next[i] = val;
      after = -1;
    } else {
      next[i] = arr[i + after];
    }
  }
  return next;
}

function spliceOut<T>(arr: T[], idx: number, canEdit: boolean): T[] {
  if (canEdit) {
    arr.splice(idx, 1);
    return arr;
  }
  const newLen = arr.length - 1;
  const next = new Array<T>(newLen);
  let after = 0;
  for (let i = 0; i < newLen; i++) {
    if (i === idx) after = 1;
    next[i] = arr[i + after];
  }
  return next;
}

function hamtGet(
  node: HamtNode | undefined,
  shift: number,
  keyHash: number,
  key: string
): unknown | NotSet {
  let cur = node;
  let curShift = shift;
  while (cur !== undefined) {
    switch (cur.tag) {
      case 'entry':
        return cur.key === key ? cur.value : NOT_SET;
      case 'array': {
        const es = cur.entries;
        for (let i = 0; i < es.length; i++) {
          if (es[i].key === key) return es[i].value;
        }
        return NOT_SET;
      }
      case 'collision': {
        if (cur.keyHash !== keyHash) return NOT_SET;
        const es = cur.entries;
        for (let i = 0; i < es.length; i++) {
          if (es[i].key === key) return es[i].value;
        }
        return NOT_SET;
      }
      case 'bitmap': {
        const bit = 1 << ((keyHash >>> curShift) & MASK);
        if ((cur.bitmap & bit) === 0) return NOT_SET;
        const idx = popCount(cur.bitmap & (bit - 1));
        cur = cur.nodes[idx];
        curShift += SHIFT;
        break;
      }
      case 'table': {
        const idx = (keyHash >>> curShift) & MASK;
        cur = cur.nodes[idx];
        curShift += SHIFT;
        break;
      }
    }
  }
  return NOT_SET;
}

function mergeTwoNodes(
  owner: OwnerId | null,
  shift: number,
  hash1: number,
  node1: LeafEntry | HashCollisionNode,
  hash2: number,
  node2: LeafEntry
): HamtNode {
  if (hash1 === hash2) {
    if (node1.tag === 'collision') {
      return {
        tag: 'collision',
        owner,
        keyHash: hash1,
        entries: [...node1.entries, node2],
      };
    }
    return {
      tag: 'collision',
      owner,
      keyHash: hash1,
      entries: [node1, node2],
    };
  }
  const idx1 = (hash1 >>> shift) & MASK;
  const idx2 = (hash2 >>> shift) & MASK;
  if (idx1 === idx2) {
    const child = mergeTwoNodes(owner, shift + SHIFT, hash1, node1, hash2, node2);
    return {
      tag: 'bitmap',
      owner,
      bitmap: 1 << idx1,
      nodes: [child],
    };
  }
  return {
    tag: 'bitmap',
    owner,
    bitmap: (1 << idx1) | (1 << idx2),
    nodes: idx1 < idx2 ? [node1, node2] : [node2, node1],
  };
}

function expandBitmapToTable(
  owner: OwnerId | null,
  bitmap: number,
  nodes: HamtNode[],
  newBitIdx: number,
  newNode: HamtNode
): HashArrayMapNode {
  const table = new Array<HamtNode | undefined>(SIZE);
  let count = 0;
  let src = 0;
  for (let bit = 0; bit < SIZE; bit++) {
    if ((bitmap & (1 << bit)) !== 0) {
      table[bit] = nodes[src++];
      count++;
    }
  }
  table[newBitIdx] = newNode;
  count++;
  return {
    tag: 'table',
    owner,
    count,
    nodes: table,
  };
}

function packTableToBitmap(
  owner: OwnerId | null,
  tableNodes: (HamtNode | undefined)[],
  skipIdx: number
): BitmapIndexedNode {
  const packed: HamtNode[] = [];
  let bitmap = 0;
  for (let i = 0; i < tableNodes.length; i++) {
    if (i === skipIdx) continue;
    const child = tableNodes[i];
    if (child !== undefined) {
      bitmap |= 1 << i;
      packed.push(child);
    }
  }
  return {
    tag: 'bitmap',
    owner,
    bitmap,
    nodes: packed,
  };
}

function createSubtreeFromEntries(
  owner: OwnerId | null,
  entries: LeafEntry[],
  extraEntry: LeafEntry
): HamtNode {
  let root: HamtNode | undefined = undefined;
  const dummySize: MutFlag = { v: false };
  const dummyAlter: MutFlag = { v: false };
  const tempOwner = owner || new OwnerId();
  for (let i = 0; i < entries.length; i++) {
    const e = entries[i];
    root = hamtUpdateNode(root, tempOwner, 0, e.keyHash, e.key, e.value, dummySize, dummyAlter, true);
  }
  root = hamtUpdateNode(
    root,
    tempOwner,
    0,
    extraEntry.keyHash,
    extraEntry.key,
    extraEntry.value,
    dummySize,
    dummyAlter,
    true
  )!;
  if (!owner) {
    return freezeTemporaryOwner(root, tempOwner);
  }
  return root;
}

function freezeTemporaryOwner(node: HamtNode, tempOwner: OwnerId): HamtNode {
  if (node.tag === 'entry' || node.owner !== tempOwner) {
    return node;
  }
  (node as { owner: OwnerId | null }).owner = null;
  if (node.tag === 'bitmap') {
    for (let i = 0; i < node.nodes.length; i++) {
      freezeTemporaryOwner(node.nodes[i], tempOwner);
    }
  } else if (node.tag === 'table') {
    for (let i = 0; i < node.nodes.length; i++) {
      const c = node.nodes[i];
      if (c !== undefined) freezeTemporaryOwner(c, tempOwner);
    }
  }
  return node;
}

function hamtUpdateNode(
  node: HamtNode | undefined,
  owner: OwnerId | null,
  shift: number,
  keyHash: number,
  key: string,
  value: unknown | NotSet,
  didChangeSize: MutFlag,
  didAlter: MutFlag,
  forceBitmapAtRoot: boolean
): HamtNode | undefined {
  if (node === undefined) {
    if (value === NOT_SET) return undefined;
    didChangeSize.v = true;
    didAlter.v = true;
    const leaf: LeafEntry = { tag: 'entry', keyHash, key, value };
    if (shift === 0 && !forceBitmapAtRoot) {
      return { tag: 'array', owner, entries: [leaf] };
    }
    if (shift === 0 && forceBitmapAtRoot) {
      const idx = keyHash & MASK;
      return { tag: 'bitmap', owner, bitmap: 1 << idx, nodes: [leaf] };
    }
    return leaf;
  }

  switch (node.tag) {
    case 'entry': {
      if (key === node.key) {
        if (value === NOT_SET) {
          didChangeSize.v = true;
          didAlter.v = true;
          return undefined;
        }
        if (value === node.value) return node;
        didAlter.v = true;
        return { tag: 'entry', keyHash, key, value };
      }
      if (value === NOT_SET) return node;
      didChangeSize.v = true;
      didAlter.v = true;
      return mergeTwoNodes(owner, shift, node.keyHash, node, keyHash, {
        tag: 'entry',
        keyHash,
        key,
        value,
      });
    }

    case 'array': {
      const es = node.entries;
      let idx = -1;
      for (let i = 0; i < es.length; i++) {
        if (es[i].key === key) {
          idx = i;
          break;
        }
      }
      const canEdit = Boolean(owner && owner === node.owner);
      if (value === NOT_SET) {
        if (idx < 0) return node;
        didChangeSize.v = true;
        didAlter.v = true;
        if (es.length === 1) return undefined;
        const nextEntries = spliceOut(es, idx, canEdit);
        if (canEdit) return node;
        return { tag: 'array', owner, entries: nextEntries };
      }
      const newLeaf: LeafEntry = { tag: 'entry', keyHash, key, value };
      if (idx >= 0) {
        if (es[idx].value === value) return node;
        didAlter.v = true;
        const nextEntries = setIn(es, idx, newLeaf, canEdit);
        if (canEdit) return node;
        return { tag: 'array', owner, entries: nextEntries };
      }
      didChangeSize.v = true;
      didAlter.v = true;
      if (es.length >= MAX_ARRAY_MAP_SIZE) {
        return createSubtreeFromEntries(owner, es, newLeaf);
      }
      const nextEntries = spliceIn(es, es.length, newLeaf, canEdit);
      if (canEdit) return node;
      return { tag: 'array', owner, entries: nextEntries };
    }

    case 'collision': {
      if (keyHash !== node.keyHash) {
        if (value === NOT_SET) return node;
        didChangeSize.v = true;
        didAlter.v = true;
        return mergeTwoNodes(owner, shift, node.keyHash, node, keyHash, {
          tag: 'entry',
          keyHash,
          key,
          value,
        });
      }
      const es = node.entries;
      let idx = -1;
      for (let i = 0; i < es.length; i++) {
        if (es[i].key === key) {
          idx = i;
          break;
        }
      }
      const canEdit = Boolean(owner && owner === node.owner);
      if (value === NOT_SET) {
        if (idx < 0) return node;
        didChangeSize.v = true;
        didAlter.v = true;
        if (es.length === 2) {
          return es[idx === 0 ? 1 : 0];
        }
        const nextEntries = spliceOut(es, idx, canEdit);
        if (canEdit) return node;
        return { tag: 'collision', owner, keyHash, entries: nextEntries };
      }
      const newLeaf: LeafEntry = { tag: 'entry', keyHash, key, value };
      if (idx >= 0) {
        if (es[idx].value === value) return node;
        didAlter.v = true;
        const nextEntries = setIn(es, idx, newLeaf, canEdit);
        if (canEdit) return node;
        return { tag: 'collision', owner, keyHash, entries: nextEntries };
      }
      didChangeSize.v = true;
      didAlter.v = true;
      const nextEntries = spliceIn(es, es.length, newLeaf, canEdit);
      if (canEdit) return node;
      return { tag: 'collision', owner, keyHash, entries: nextEntries };
    }

    case 'bitmap': {
      const bitIdx = (keyHash >>> shift) & MASK;
      const bit = 1 << bitIdx;
      const idx = popCount(node.bitmap & (bit - 1));
      const exists = (node.bitmap & bit) !== 0;
      const curChild = exists ? node.nodes[idx] : undefined;
      const newChild = hamtUpdateNode(
        curChild,
        owner,
        shift + SHIFT,
        keyHash,
        key,
        value,
        didChangeSize,
        didAlter,
        false
      );
      if (newChild === curChild) return node;
      const canEdit = Boolean(owner && owner === node.owner);
      if (newChild === undefined) {
        if (node.nodes.length === 1) return undefined;
        if (shift > 0 && node.nodes.length === 2) {
          const other = node.nodes[idx === 0 ? 1 : 0];
          if (other.tag === 'entry' || other.tag === 'collision') {
            return other;
          }
        }
        const nextBitmap = node.bitmap ^ bit;
        const nextNodes = spliceOut(node.nodes, idx, canEdit);
        if (canEdit) {
          (node as { bitmap: number }).bitmap = nextBitmap;
          return node;
        }
        return { tag: 'bitmap', owner, bitmap: nextBitmap, nodes: nextNodes };
      }
      if (exists) {
        const nextNodes = setIn(node.nodes, idx, newChild, canEdit);
        if (canEdit) return node;
        return { tag: 'bitmap', owner, bitmap: node.bitmap, nodes: nextNodes };
      }
      if (node.nodes.length >= MAX_BITMAP_INDEXED_SIZE) {
        return expandBitmapToTable(owner, node.bitmap, node.nodes, bitIdx, newChild);
      }
      const nextBitmap = node.bitmap | bit;
      const nextNodes = spliceIn(node.nodes, idx, newChild, canEdit);
      if (canEdit) {
        (node as { bitmap: number }).bitmap = nextBitmap;
        return node;
      }
      return { tag: 'bitmap', owner, bitmap: nextBitmap, nodes: nextNodes };
    }

    case 'table': {
      const idx = (keyHash >>> shift) & MASK;
      const curChild = node.nodes[idx];
      const newChild = hamtUpdateNode(
        curChild,
        owner,
        shift + SHIFT,
        keyHash,
        key,
        value,
        didChangeSize,
        didAlter,
        false
      );
      if (newChild === curChild) return node;
      const canEdit = Boolean(owner && owner === node.owner);
      if (newChild === undefined) {
        const newCount = node.count - 1;
        if (newCount < MIN_HASH_ARRAY_MAP_SIZE) {
          return packTableToBitmap(owner, node.nodes, idx);
        }
        const nextNodes = setIn(node.nodes, idx, undefined, canEdit);
        if (canEdit) {
          (node as { count: number }).count = newCount;
          return node;
        }
        return { tag: 'table', owner, count: newCount, nodes: nextNodes };
      }
      const newCount = node.count + (curChild === undefined ? 1 : 0);
      const nextNodes = setIn(node.nodes, idx, newChild, canEdit);
      if (canEdit) {
        (node as { count: number }).count = newCount;
        return node;
      }
      return { tag: 'table', owner, count: newCount, nodes: nextNodes };
    }
  }
}

const EMPTY_HAMT: ImmHamt = { size: 0, root: undefined, owner: null };

function hamtSet(map: ImmHamt, key: string, value: unknown): ImmHamt {
  const keyHash = hashString(key);
  const didChangeSize: MutFlag = { v: false };
  const didAlter: MutFlag = { v: false };
  const newRoot = hamtUpdateNode(
    map.root,
    map.owner,
    0,
    keyHash,
    key,
    value,
    didChangeSize,
    didAlter,
    false
  );
  if (!didAlter.v) return map;
  const newSize = didChangeSize.v ? map.size + 1 : map.size;
  if (map.owner) {
    (map as { size: number; root: HamtNode | undefined }).size = newSize;
    (map as { size: number; root: HamtNode | undefined }).root = newRoot;
    return map;
  }
  return { size: newSize, root: newRoot, owner: null };
}

function hamtRemove(map: ImmHamt, key: string): ImmHamt {
  if (map.root === undefined) return map;
  const keyHash = hashString(key);
  const didChangeSize: MutFlag = { v: false };
  const didAlter: MutFlag = { v: false };
  const newRoot = hamtUpdateNode(
    map.root,
    map.owner,
    0,
    keyHash,
    key,
    NOT_SET,
    didChangeSize,
    didAlter,
    false
  );
  if (!didAlter.v) return map;
  const newSize = map.size - 1;
  if (newSize === 0 || newRoot === undefined) return EMPTY_HAMT;
  if (map.owner) {
    (map as { size: number; root: HamtNode | undefined }).size = newSize;
    (map as { size: number; root: HamtNode | undefined }).root = newRoot;
    return map;
  }
  return { size: newSize, root: newRoot, owner: null };
}

function beginTransient(base: ImmHamt): { map: ImmHamt; owner: OwnerId } {
  const owner = new OwnerId();
  return {
    map: { size: base.size, root: base.root, owner },
    owner,
  };
}

function sealTransient(map: ImmHamt, owner: OwnerId): ImmHamt {
  if (map.size === 0 || map.root === undefined) return EMPTY_HAMT;
  const frozenRoot = freezeTemporaryOwner(map.root, owner);
  return { size: map.size, root: frozenRoot, owner: null };
}

function collectHamtKeys(node: HamtNode | undefined, out: string[]): void {
  if (node === undefined) return;
  switch (node.tag) {
    case 'entry':
      out.push(node.key);
      return;
    case 'array':
    case 'collision': {
      const es = node.entries;
      for (let i = 0; i < es.length; i++) out.push(es[i].key);
      return;
    }
    case 'bitmap': {
      const ns = node.nodes;
      for (let i = 0; i < ns.length; i++) collectHamtKeys(ns[i], out);
      return;
    }
    case 'table': {
      const ns = node.nodes;
      for (let i = 0; i < ns.length; i++) {
        if (ns[i] !== undefined) collectHamtKeys(ns[i], out);
      }
      return;
    }
  }
}

function collectHamtEntries(node: HamtNode | undefined, out: [string, unknown][]): void {
  if (node === undefined) return;
  switch (node.tag) {
    case 'entry':
      out.push([node.key, node.value]);
      return;
    case 'array':
    case 'collision': {
      const es = node.entries;
      for (let i = 0; i < es.length; i++) out.push([es[i].key, es[i].value]);
      return;
    }
    case 'bitmap': {
      const ns = node.nodes;
      for (let i = 0; i < ns.length; i++) collectHamtEntries(ns[i], out);
      return;
    }
    case 'table': {
      const ns = node.nodes;
      for (let i = 0; i < ns.length; i++) {
        if (ns[i] !== undefined) collectHamtEntries(ns[i], out);
      }
      return;
    }
  }
}

const ImmDict = t.opaque<'ImmDict', ImmHamt>('ImmDict');
const MutDict = t.opaque<'MutDict', Map<string, unknown>>('MutDict');

type PImmDict = POpaque<'ImmDict', ImmHamt>;
type PMutDict = POpaque<'MutDict', Map<string, unknown>>;

const stringDictLibModule = definePyretModule({
  provides: {
    types: {
      ImmDict,
      MutDict,
    },
    values: {
      'imm-empty': t.fn([], ImmDict),
      'imm-from-raw-pairs': t.forall(['V'], ([V]) =>
        t.fn([t.rawArray(t.tuple([t.str, V]))], ImmDict)
      ),
      'imm-from-list-pairs': t.forall(['V'], ([V]) =>
        t.fn([t.list(t.tuple([t.str, V]))], ImmDict)
      ),
      'imm-from-keys-val': t.forall(['V'], ([V]) =>
        t.fn([t.list(t.str), V], ImmDict)
      ),
      'imm-get': t.forall(['V'], ([V]) => t.fn([ImmDict, t.str], t.option(V))),
      'imm-get-value': t.forall(['V'], ([V]) => t.fn([ImmDict, t.str], V)),
      'imm-has-key': t.fn([ImmDict, t.str], t.bool),
      'imm-count': t.fn([ImmDict], t.num),
      'imm-set': t.forall(['V'], ([V]) => t.fn([ImmDict, t.str, V], ImmDict)),
      'imm-remove': t.fn([ImmDict, t.str], ImmDict),
      'imm-merge-imm': t.fn([ImmDict, ImmDict], ImmDict),
      'imm-merge-mut': t.fn([ImmDict, MutDict], ImmDict),
      'imm-keys-list': t.fn([ImmDict], t.list(t.str)),
      'imm-keys-raw': t.fn([ImmDict], t.rawArray(t.str)),
      'imm-items': t.forall(['V'], ([V]) =>
        t.fn([ImmDict], t.list(t.tuple([t.str, V])))
      ),
      'imm-to-mut': t.fn([ImmDict], MutDict),
      'imm-same-keys': t.fn([ImmDict, ImmDict], t.bool),
      'imm-each': t.forall(['V'], ([V]) =>
        t.fn([ImmDict, t.fn([t.tuple([t.str, V])], t.any)], t.nothing)
      ),
      'imm-each-key': t.fn([ImmDict, t.fn([t.str], t.nothing)], t.nothing),
      'imm-map-keys': t.forall(['B'], ([B]) =>
        t.fn([ImmDict, t.fn([t.str], B)], t.list(B))
      ),
      'imm-fold-keys-method': t.forall(['B'], ([B]) =>
        t.fn([ImmDict, t.fn([t.str, B], B), B], B)
      ),

      'mut-empty': t.fn([], MutDict),
      'mut-from-raw-pairs': t.forall(['V'], ([V]) =>
        t.fn([t.rawArray(t.tuple([t.str, V]))], MutDict)
      ),
      'mut-from-list-pairs': t.forall(['V'], ([V]) =>
        t.fn([t.list(t.tuple([t.str, V]))], MutDict)
      ),
      'mut-get': t.forall(['V'], ([V]) => t.fn([MutDict, t.str], t.option(V))),
      'mut-get-value': t.forall(['V'], ([V]) => t.fn([MutDict, t.str], V)),
      'mut-has-key': t.fn([MutDict, t.str], t.bool),
      'mut-count': t.fn([MutDict], t.num),
      'mut-set': t.forall(['V'], ([V]) => t.fn([MutDict, t.str, V], t.nothing)),
      'mut-remove': t.fn([MutDict, t.str], t.nothing),
      'mut-merge-mut': t.fn([MutDict, MutDict], t.nothing),
      'mut-merge-imm': t.fn([MutDict, ImmDict], t.nothing),
      'mut-clone': t.fn([MutDict], MutDict),
      'mut-to-imm': t.fn([MutDict], ImmDict),
      'mut-keys-list': t.fn([MutDict], t.list(t.str)),
      'mut-keys-raw': t.fn([MutDict], t.rawArray(t.str)),
      'mut-items': t.forall(['V'], ([V]) =>
        t.fn([MutDict], t.list(t.tuple([t.str, V])))
      ),
      'mut-same-keys': t.fn([MutDict, MutDict], t.bool),
      'mut-each': t.forall(['V'], ([V]) =>
        t.fn([MutDict, t.fn([t.tuple([t.str, V])], t.any)], t.nothing)
      ),
      'mut-each-key': t.fn([MutDict, t.fn([t.str], t.nothing)], t.nothing),
      'mut-map-keys': t.forall(['B'], ([B]) =>
        t.fn([MutDict, t.fn([t.str], B)], t.list(B))
      ),
      'mut-fold-keys-method': t.forall(['B'], ([B]) =>
        t.fn([MutDict, t.fn([t.str, B], B), B], B)
      ),
    },
  },
  setup(rt: RuntimeFFI) {
    const emptyImmOpaque = rt.opaque('ImmDict', EMPTY_HAMT);

    function unwrapImm(box: PImmDict): ImmHamt {
      return rt.unwrapOpaque(box, 'ImmDict');
    }

    function unwrapMut(box: PMutDict): Map<string, unknown> {
      return rt.unwrapOpaque(box, 'MutDict');
    }

    function buildImmFromPairArray(arr: readonly PTuple<[PString, any]>[]): PImmDict {
      if (arr.length === 0) return emptyImmOpaque;
      const tr = beginTransient(EMPTY_HAMT);
      let m = tr.map;
      for (let i = 0; i < arr.length; i++) {
        const tup = arr[i];
        const k = String(tup.elems[0]);
        const prevSize = m.size;
        m = hamtSet(m, k, tup.elems[1]);
        if (m.size === prevSize) {
          rt.raise('Creating immutable string dict with duplicate key ' + k);
        }
      }
      return rt.opaque('ImmDict', sealTransient(m, tr.owner));
    }

    function buildMutFromPairArray(arr: readonly PTuple<[PString, any]>[]): PMutDict {
      const map = new Map<string, unknown>();
      for (let i = 0; i < arr.length; i++) {
        const tup = arr[i];
        const k = String(tup.elems[0]);
        if (map.has(k)) {
          rt.raise('Creating mutable string dict with duplicate key ' + k);
        }
        map.set(k, tup.elems[1]);
      }
      return rt.opaque('MutDict', map);
    }

    function runEachPairs<V>(
      entries: readonly [string, V][],
      fn: (pair: PTuple<[PString, V]>) => Awaitable<unknown>
    ): Awaitable<PNothing> {
      const stepFrom = (startIdx: number): Awaitable<PNothing> => {
        for (let i = startIdx; i < entries.length; i++) {
          const e = entries[i];
          const r = fn(rt.tuple([e[0], e[1]]));
          if (rt.isPromise(r)) {
            const nextIdx = i + 1;
            return rt.then(r, () => stepFrom(nextIdx));
          }
        }
        return rt.NOTHING;
      };
      return stepFrom(0);
    }

    function runEachKeys(
      keys: readonly string[],
      fn: (k: PString) => Awaitable<PNothing>
    ): Awaitable<PNothing> {
      const stepFrom = (startIdx: number): Awaitable<PNothing> => {
        for (let i = startIdx; i < keys.length; i++) {
          const r = fn(keys[i]);
          if (rt.isPromise(r)) {
            const nextIdx = i + 1;
            return rt.then(r, () => stepFrom(nextIdx));
          }
        }
        return rt.NOTHING;
      };
      return stepFrom(0);
    }

    function runMapKeys<B>(
      keys: readonly string[],
      fn: (k: PString) => Awaitable<B>
    ): Awaitable<PList<B>> {
      const out = new Array<B>(keys.length);
      const stepFrom = (startIdx: number): Awaitable<PList<B>> => {
        for (let i = startIdx; i < keys.length; i++) {
          const r = fn(keys[i]);
          if (rt.isPromise(r)) {
            const idx = i;
            return rt.then(r, (val) => {
              out[idx] = val;
              return stepFrom(idx + 1);
            });
          }
          out[i] = r;
        }
        return rt.list(out);
      };
      return stepFrom(0);
    }

    function runFoldKeysMethod<B>(
      keys: readonly string[],
      fn: (k: PString, acc: B) => Awaitable<B>,
      init: B
    ): Awaitable<B> {
      const stepFrom = (startIdx: number, cur: B): Awaitable<B> => {
        let acc = cur;
        for (let i = startIdx; i < keys.length; i++) {
          const r = fn(keys[i], acc);
          if (rt.isPromise(r)) {
            const nextIdx = i + 1;
            return rt.then(r, (nextAcc) => stepFrom(nextIdx, nextAcc));
          }
          acc = r;
        }
        return acc;
      };
      return stepFrom(0, init);
    }

    return {
      'imm-empty': (): PImmDict => emptyImmOpaque,

      'imm-from-raw-pairs': <V>(pairs: PRawArray<PTuple<[PString, V]>>): PImmDict => {
        return buildImmFromPairArray(pairs.arr);
      },

      'imm-from-list-pairs': <V>(pairs: PList<PTuple<[PString, V]>>): PImmDict => {
        return buildImmFromPairArray(rt.toArray(pairs));
      },

      'imm-from-keys-val': <V>(keys: PList<PString>, val: V): PImmDict => {
        const arr = rt.toArray(keys);
        if (arr.length === 0) return emptyImmOpaque;
        const tr = beginTransient(EMPTY_HAMT);
        let m = tr.map;
        for (let i = 0; i < arr.length; i++) {
          m = hamtSet(m, String(arr[i]), val);
        }
        return rt.opaque('ImmDict', sealTransient(m, tr.owner));
      },

      'imm-get': <V>(box: PImmDict, key: PString): POption<V> => {
        const m = unwrapImm(box);
        if (m.root === undefined) return rt.none();
        const k = String(key);
        const res = hamtGet(m.root, 0, hashString(k), k);
        return res === NOT_SET ? rt.none() : rt.some(res as V);
      },

      'imm-get-value': <V>(box: PImmDict, key: PString): V => {
        const m = unwrapImm(box);
        const k = String(key);
        if (m.root !== undefined) {
          const res = hamtGet(m.root, 0, hashString(k), k);
          if (res !== NOT_SET) return res as V;
        }
        return rt.raise('Key ' + k + ' not found in dictionary');
      },

      'imm-has-key': (box: PImmDict, key: PString): PBoolean => {
        const m = unwrapImm(box);
        if (m.root === undefined) return false;
        const k = String(key);
        return hamtGet(m.root, 0, hashString(k), k) !== NOT_SET;
      },

      'imm-count': (box: PImmDict): PNumber => {
        return rt.int(unwrapImm(box).size);
      },

      'imm-set': <V>(box: PImmDict, key: PString, val: V): PImmDict => {
        const m = unwrapImm(box);
        const next = hamtSet(m, String(key), val);
        return next === m ? box : rt.opaque('ImmDict', next);
      },

      'imm-remove': (box: PImmDict, key: PString): PImmDict => {
        const m = unwrapImm(box);
        const next = hamtRemove(m, String(key));
        if (next === m) return box;
        if (next === EMPTY_HAMT) return emptyImmOpaque;
        return rt.opaque('ImmDict', next);
      },

      'imm-merge-imm': (box1: PImmDict, box2: PImmDict): PImmDict => {
        const m1 = unwrapImm(box1);
        const m2 = unwrapImm(box2);
        if (m2.size === 0) return box1;
        if (m1.size === 0) return box2;
        const entries: [string, unknown][] = [];
        collectHamtEntries(m2.root, entries);
        const tr = beginTransient(m1);
        let acc = tr.map;
        for (let i = 0; i < entries.length; i++) {
          acc = hamtSet(acc, entries[i][0], entries[i][1]);
        }
        return rt.opaque('ImmDict', sealTransient(acc, tr.owner));
      },

      'imm-merge-mut': (box1: PImmDict, box2: PMutDict): PImmDict => {
        const m1 = unwrapImm(box1);
        const m2 = unwrapMut(box2);
        if (m2.size === 0) return box1;
        const tr = beginTransient(m1);
        let acc = tr.map;
        for (const [k, v] of m2.entries()) {
          acc = hamtSet(acc, k, v);
        }
        return rt.opaque('ImmDict', sealTransient(acc, tr.owner));
      },

      'imm-keys-list': (box: PImmDict): PList<PString> => {
        const out: string[] = [];
        collectHamtKeys(unwrapImm(box).root, out);
        return rt.list(out);
      },

      'imm-keys-raw': (box: PImmDict): PRawArray<PString> => {
        const out: string[] = [];
        collectHamtKeys(unwrapImm(box).root, out);
        return rt.rawArray(out);
      },

      'imm-items': <V>(box: PImmDict): PList<PTuple<[PString, V]>> => {
        const raw: [string, unknown][] = [];
        collectHamtEntries(unwrapImm(box).root, raw);
        const tups = new Array<PTuple<[PString, V]>>(raw.length);
        for (let i = 0; i < raw.length; i++) {
          tups[i] = rt.tuple([raw[i][0], raw[i][1] as V]);
        }
        return rt.list(tups);
      },

      'imm-to-mut': (box: PImmDict): PMutDict => {
        const raw: [string, unknown][] = [];
        collectHamtEntries(unwrapImm(box).root, raw);
        return rt.opaque('MutDict', new Map<string, unknown>(raw));
      },

      'imm-same-keys': (box1: PImmDict, box2: PImmDict): PBoolean => {
        const m1 = unwrapImm(box1);
        const m2 = unwrapImm(box2);
        if (m1.size !== m2.size) return false;
        if (m1.root === m2.root) return true;
        const keys: string[] = [];
        collectHamtKeys(m1.root, keys);
        for (let i = 0; i < keys.length; i++) {
          const k = keys[i];
          if (hamtGet(m2.root, 0, hashString(k), k) === NOT_SET) return false;
        }
        return true;
      },

      'imm-each': <V>(
        box: PImmDict,
        fn: (pair: PTuple<[PString, V]>) => Awaitable<unknown>
      ): Awaitable<PNothing> => {
        const entries: [string, unknown][] = [];
        collectHamtEntries(unwrapImm(box).root, entries);
        return runEachPairs(entries as [string, V][], fn);
      },

      'imm-each-key': (
        box: PImmDict,
        fn: (k: PString) => Awaitable<PNothing>
      ): Awaitable<PNothing> => {
        const keys: string[] = [];
        collectHamtKeys(unwrapImm(box).root, keys);
        return runEachKeys(keys, fn);
      },

      'imm-map-keys': <B>(
        box: PImmDict,
        fn: (k: PString) => Awaitable<B>
      ): Awaitable<PList<B>> => {
        const keys: string[] = [];
        collectHamtKeys(unwrapImm(box).root, keys);
        return runMapKeys(keys, fn);
      },

      'imm-fold-keys-method': <B>(
        box: PImmDict,
        fn: (k: PString, acc: B) => Awaitable<B>,
        init: B
      ): Awaitable<B> => {
        const keys: string[] = [];
        collectHamtKeys(unwrapImm(box).root, keys);
        return runFoldKeysMethod(keys, fn, init);
      },

      'mut-empty': (): PMutDict => {
        return rt.opaque('MutDict', new Map<string, unknown>());
      },

      'mut-from-raw-pairs': <V>(pairs: PRawArray<PTuple<[PString, V]>>): PMutDict => {
        return buildMutFromPairArray(pairs.arr);
      },

      'mut-from-list-pairs': <V>(pairs: PList<PTuple<[PString, V]>>): PMutDict => {
        return buildMutFromPairArray(rt.toArray(pairs));
      },

      'mut-get': <V>(box: PMutDict, key: PString): POption<V> => {
        const map = unwrapMut(box);
        const k = String(key);
        return map.has(k) ? rt.some(map.get(k) as V) : rt.none();
      },

      'mut-get-value': <V>(box: PMutDict, key: PString): V => {
        const map = unwrapMut(box);
        const k = String(key);
        if (!map.has(k)) {
          return rt.raise('Key ' + k + ' not found in dictionary');
        }
        return map.get(k) as V;
      },

      'mut-has-key': (box: PMutDict, key: PString): PBoolean => {
        return unwrapMut(box).has(String(key));
      },

      'mut-count': (box: PMutDict): PNumber => {
        return rt.int(unwrapMut(box).size);
      },

      'mut-set': <V>(box: PMutDict, key: PString, val: V): PNothing => {
        unwrapMut(box).set(String(key), val);
        return rt.NOTHING;
      },

      'mut-remove': (box: PMutDict, key: PString): PNothing => {
        unwrapMut(box).delete(String(key));
        return rt.NOTHING;
      },

      'mut-merge-mut': (box1: PMutDict, box2: PMutDict): PNothing => {
        const m1 = unwrapMut(box1);
        const m2 = unwrapMut(box2);
        if (m1 === m2) return rt.NOTHING;
        for (const [k, v] of m2.entries()) {
          m1.set(k, v);
        }
        return rt.NOTHING;
      },

      'mut-merge-imm': (box1: PMutDict, box2: PImmDict): PNothing => {
        const m1 = unwrapMut(box1);
        const entries: [string, unknown][] = [];
        collectHamtEntries(unwrapImm(box2).root, entries);
        for (let i = 0; i < entries.length; i++) {
          m1.set(entries[i][0], entries[i][1]);
        }
        return rt.NOTHING;
      },

      'mut-clone': (box: PMutDict): PMutDict => {
        return rt.opaque('MutDict', new Map<string, unknown>(unwrapMut(box)));
      },

      'mut-to-imm': (box: PMutDict): PImmDict => {
        const map = unwrapMut(box);
        if (map.size === 0) return emptyImmOpaque;
        const tr = beginTransient(EMPTY_HAMT);
        let acc = tr.map;
        for (const [k, v] of map.entries()) {
          acc = hamtSet(acc, k, v);
        }
        return rt.opaque('ImmDict', sealTransient(acc, tr.owner));
      },

      'mut-keys-list': (box: PMutDict): PList<PString> => {
        return rt.list(Array.from(unwrapMut(box).keys()));
      },

      'mut-keys-raw': (box: PMutDict): PRawArray<PString> => {
        return rt.rawArray(Array.from(unwrapMut(box).keys()));
      },

      'mut-items': <V>(box: PMutDict): PList<PTuple<[PString, V]>> => {
        const map = unwrapMut(box);
        const tups = new Array<PTuple<[PString, V]>>(map.size);
        let i = 0;
        for (const [k, v] of map.entries()) {
          tups[i++] = rt.tuple([k, v as V]);
        }
        return rt.list(tups);
      },

      'mut-same-keys': (box1: PMutDict, box2: PMutDict): PBoolean => {
        const m1 = unwrapMut(box1);
        const m2 = unwrapMut(box2);
        if (m1.size !== m2.size) return false;
        if (m1 === m2) return true;
        for (const k of m1.keys()) {
          if (!m2.has(k)) return false;
        }
        return true;
      },

      'mut-each': <V>(
        box: PMutDict,
        fn: (pair: PTuple<[PString, V]>) => Awaitable<unknown>
      ): Awaitable<PNothing> => {
        const entries = Array.from(unwrapMut(box).entries()) as [string, V][];
        return runEachPairs(entries, fn);
      },

      'mut-each-key': (
        box: PMutDict,
        fn: (k: PString) => Awaitable<PNothing>
      ): Awaitable<PNothing> => {
        return runEachKeys(Array.from(unwrapMut(box).keys()), fn);
      },

      'mut-map-keys': <B>(
        box: PMutDict,
        fn: (k: PString) => Awaitable<B>
      ): Awaitable<PList<B>> => {
        return runMapKeys(Array.from(unwrapMut(box).keys()), fn);
      },

      'mut-fold-keys-method': <B>(
        box: PMutDict,
        fn: (k: PString, acc: B) => Awaitable<B>,
        init: B
      ): Awaitable<B> => {
        return runFoldKeysMethod(Array.from(unwrapMut(box).keys()), fn, init);
      },
    };
  },
});

export = stringDictLibModule;
