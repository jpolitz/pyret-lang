#include "pyret_native_rt.h"

typedef enum {
  HAMT_LEAF = 1,
  HAMT_BITMAP = 2,
  HAMT_COLLISION = 3
} sp_hamt_tag;

typedef struct sp_hamt_node sp_hamt_node;

typedef struct {
  uint32_t hash;
  sp_val key;
  sp_val val;
} sp_kv_entry;

struct sp_hamt_node {
  uint8_t tag;
  uint32_t bitmap;
  uint32_t count;
  union {
    sp_kv_entry leaf;
    sp_hamt_node **children;
    struct {
      uint32_t hash;
      sp_kv_entry *entries;
    } coll;
  } u;
};

typedef struct {
  size_t size;
  sp_hamt_node *root;
} sp_imm_dict;

typedef struct {
  uint8_t state;
  uint32_t hash;
  sp_val key;
  sp_val val;
} sp_mut_slot;

typedef struct {
  size_t size;
  size_t used;
  size_t cap;
  sp_mut_slot *slots;
} sp_mut_dict;

static void *sd_xmalloc(size_t sz) {
  void *p = malloc(sz ? sz : 1);
  if (!p) abort();
  return p;
}

static void *sd_xcalloc(size_t n, size_t sz) {
  void *p = calloc(n ? n : 1, sz ? sz : 1);
  if (!p) abort();
  return p;
}

static void *sd_xrealloc(void *ptr, size_t sz) {
  void *p = realloc(ptr, sz ? sz : 1);
  if (!p) abort();
  return p;
}

static sp_str *sd_req_str(sp_val v) {
  if (!sp_has_tag(v, SP_TAG_STR)) sp_raise_err("domain-error", "Expected String key");
  return (sp_str *)sp_as_obj(v);
}

static sp_hamt_node *hamt_mk_leaf(uint32_t h, sp_val k, sp_val v) {
  sp_hamt_node *n = (sp_hamt_node *)sd_xcalloc(1, sizeof(sp_hamt_node));
  n->tag = HAMT_LEAF;
  n->u.leaf.hash = h;
  n->u.leaf.key = k;
  n->u.leaf.val = v;
  return n;
}

static bool hamt_get(const sp_hamt_node *node, uint32_t shift, uint32_t h, sp_str *ks, sp_val *out_val) {
  const sp_hamt_node *cur = node;
  uint32_t sh = shift;
  while (cur != NULL) {
    if (cur->tag == HAMT_LEAF) {
      if (cur->u.leaf.hash == h && sp_str_eq_raw((sp_str *)sp_as_obj(cur->u.leaf.key), ks)) {
        if (out_val) *out_val = cur->u.leaf.val;
        return true;
      }
      return false;
    }
    if (cur->tag == HAMT_COLLISION) {
      if (cur->u.coll.hash != h) return false;
      for (uint32_t i = 0; i < cur->count; i++) {
        if (sp_str_eq_raw((sp_str *)sp_as_obj(cur->u.coll.entries[i].key), ks)) {
          if (out_val) *out_val = cur->u.coll.entries[i].val;
          return true;
        }
      }
      return false;
    }
    uint32_t bit = 1U << ((h >> sh) & 31U);
    if ((cur->bitmap & bit) == 0U) return false;
    uint32_t idx = (uint32_t)__builtin_popcount(cur->bitmap & (bit - 1U));
    cur = cur->u.children[idx];
    sh += 5U;
  }
  return false;
}

static sp_hamt_node *hamt_merge_two(uint32_t shift, uint32_t h1, sp_hamt_node *n1, uint32_t h2, sp_hamt_node *n2) {
  if (h1 == h2 || shift >= 30U) {
    sp_hamt_node *c = (sp_hamt_node *)sd_xcalloc(1, sizeof(sp_hamt_node));
    c->tag = HAMT_COLLISION;
    c->u.coll.hash = h1;
    if (n1->tag == HAMT_COLLISION) {
      c->count = n1->count + 1;
      c->u.coll.entries = (sp_kv_entry *)sd_xmalloc(c->count * sizeof(sp_kv_entry));
      memcpy(c->u.coll.entries, n1->u.coll.entries, n1->count * sizeof(sp_kv_entry));
      c->u.coll.entries[n1->count] = n2->u.leaf;
    } else {
      c->count = 2;
      c->u.coll.entries = (sp_kv_entry *)sd_xmalloc(2 * sizeof(sp_kv_entry));
      c->u.coll.entries[0] = n1->u.leaf;
      c->u.coll.entries[1] = n2->u.leaf;
    }
    return c;
  }
  uint32_t i1 = (h1 >> shift) & 31U;
  uint32_t i2 = (h2 >> shift) & 31U;
  sp_hamt_node *bm = (sp_hamt_node *)sd_xcalloc(1, sizeof(sp_hamt_node));
  bm->tag = HAMT_BITMAP;
  if (i1 == i2) {
    bm->bitmap = 1U << i1;
    bm->count = 1;
    bm->u.children = (sp_hamt_node **)sd_xmalloc(sizeof(sp_hamt_node *));
    bm->u.children[0] = hamt_merge_two(shift + 5U, h1, n1, h2, n2);
  } else {
    bm->bitmap = (1U << i1) | (1U << i2);
    bm->count = 2;
    bm->u.children = (sp_hamt_node **)sd_xmalloc(2 * sizeof(sp_hamt_node *));
    if (i1 < i2) {
      bm->u.children[0] = n1;
      bm->u.children[1] = n2;
    } else {
      bm->u.children[0] = n2;
      bm->u.children[1] = n1;
    }
  }
  return bm;
}

static sp_hamt_node *hamt_set(sp_hamt_node *node, uint32_t shift, uint32_t h, sp_val k, sp_str *ks, sp_val v, int *added) {
  if (node == NULL) {
    *added = 1;
    return hamt_mk_leaf(h, k, v);
  }
  if (node->tag == HAMT_LEAF) {
    if (node->u.leaf.hash == h && sp_str_eq_raw((sp_str *)sp_as_obj(node->u.leaf.key), ks)) {
      if (node->u.leaf.val == v) {
        *added = 0;
        return node;
      }
      *added = 0;
      return hamt_mk_leaf(h, k, v);
    }
    *added = 1;
    return hamt_merge_two(shift, node->u.leaf.hash, node, h, hamt_mk_leaf(h, k, v));
  }
  if (node->tag == HAMT_COLLISION) {
    if (node->u.coll.hash == h || shift >= 30U) {
      for (uint32_t i = 0; i < node->count; i++) {
        if (sp_str_eq_raw((sp_str *)sp_as_obj(node->u.coll.entries[i].key), ks)) {
          *added = 0;
          if (node->u.coll.entries[i].val == v) return node;
          sp_hamt_node *c = (sp_hamt_node *)sd_xcalloc(1, sizeof(sp_hamt_node));
          c->tag = HAMT_COLLISION;
          c->count = node->count;
          c->u.coll.hash = node->u.coll.hash;
          c->u.coll.entries = (sp_kv_entry *)sd_xmalloc(c->count * sizeof(sp_kv_entry));
          memcpy(c->u.coll.entries, node->u.coll.entries, c->count * sizeof(sp_kv_entry));
          c->u.coll.entries[i].val = v;
          return c;
        }
      }
      *added = 1;
      sp_hamt_node *c = (sp_hamt_node *)sd_xcalloc(1, sizeof(sp_hamt_node));
      c->tag = HAMT_COLLISION;
      c->count = node->count + 1;
      c->u.coll.hash = node->u.coll.hash;
      c->u.coll.entries = (sp_kv_entry *)sd_xmalloc(c->count * sizeof(sp_kv_entry));
      memcpy(c->u.coll.entries, node->u.coll.entries, node->count * sizeof(sp_kv_entry));
      c->u.coll.entries[node->count] = (sp_kv_entry){h, k, v};
      return c;
    }
    *added = 1;
    return hamt_merge_two(shift, node->u.coll.hash, node, h, hamt_mk_leaf(h, k, v));
  }
  uint32_t frag = (h >> shift) & 31U;
  uint32_t bit = 1U << frag;
  uint32_t idx = (uint32_t)__builtin_popcount(node->bitmap & (bit - 1U));
  if ((node->bitmap & bit) != 0U) {
    sp_hamt_node *child = node->u.children[idx];
    sp_hamt_node *next_child = hamt_set(child, shift + 5U, h, k, ks, v, added);
    if (next_child == child) return node;
    sp_hamt_node *bm = (sp_hamt_node *)sd_xcalloc(1, sizeof(sp_hamt_node));
    bm->tag = HAMT_BITMAP;
    bm->bitmap = node->bitmap;
    bm->count = node->count;
    bm->u.children = (sp_hamt_node **)sd_xmalloc(bm->count * sizeof(sp_hamt_node *));
    memcpy(bm->u.children, node->u.children, bm->count * sizeof(sp_hamt_node *));
    bm->u.children[idx] = next_child;
    return bm;
  }
  *added = 1;
  sp_hamt_node *bm = (sp_hamt_node *)sd_xcalloc(1, sizeof(sp_hamt_node));
  bm->tag = HAMT_BITMAP;
  bm->bitmap = node->bitmap | bit;
  bm->count = node->count + 1;
  bm->u.children = (sp_hamt_node **)sd_xmalloc(bm->count * sizeof(sp_hamt_node *));
  if (idx > 0) memcpy(bm->u.children, node->u.children, idx * sizeof(sp_hamt_node *));
  bm->u.children[idx] = hamt_mk_leaf(h, k, v);
  if (idx < node->count) {
    memcpy(bm->u.children + idx + 1, node->u.children + idx, (node->count - idx) * sizeof(sp_hamt_node *));
  }
  return bm;
}

static sp_hamt_node *hamt_remove(sp_hamt_node *node, uint32_t shift, uint32_t h, sp_str *ks, int *removed) {
  if (node == NULL) return NULL;
  if (node->tag == HAMT_LEAF) {
    if (node->u.leaf.hash == h && sp_str_eq_raw((sp_str *)sp_as_obj(node->u.leaf.key), ks)) {
      *removed = 1;
      return NULL;
    }
    return node;
  }
  if (node->tag == HAMT_COLLISION) {
    if (node->u.coll.hash != h && shift < 30U) return node;
    for (uint32_t i = 0; i < node->count; i++) {
      if (sp_str_eq_raw((sp_str *)sp_as_obj(node->u.coll.entries[i].key), ks)) {
        *removed = 1;
        if (node->count == 2) {
          sp_kv_entry rem = node->u.coll.entries[i == 0 ? 1 : 0];
          return hamt_mk_leaf(rem.hash, rem.key, rem.val);
        }
        sp_hamt_node *c = (sp_hamt_node *)sd_xcalloc(1, sizeof(sp_hamt_node));
        c->tag = HAMT_COLLISION;
        c->count = node->count - 1;
        c->u.coll.hash = node->u.coll.hash;
        c->u.coll.entries = (sp_kv_entry *)sd_xmalloc(c->count * sizeof(sp_kv_entry));
        if (i > 0) memcpy(c->u.coll.entries, node->u.coll.entries, i * sizeof(sp_kv_entry));
        if (i + 1 < node->count) {
          memcpy(c->u.coll.entries + i, node->u.coll.entries + i + 1, (node->count - i - 1) * sizeof(sp_kv_entry));
        }
        return c;
      }
    }
    return node;
  }
  uint32_t bit = 1U << ((h >> shift) & 31U);
  if ((node->bitmap & bit) == 0U) return node;
  uint32_t idx = (uint32_t)__builtin_popcount(node->bitmap & (bit - 1U));
  sp_hamt_node *child = node->u.children[idx];
  sp_hamt_node *next_child = hamt_remove(child, shift + 5U, h, ks, removed);
  if (next_child == child) return node;
  if (next_child == NULL) {
    if (node->count == 1) return NULL;
    if (node->count == 2) {
      sp_hamt_node *other = node->u.children[idx == 0 ? 1 : 0];
      if (other->tag == HAMT_LEAF || other->tag == HAMT_COLLISION) return other;
    }
    sp_hamt_node *bm = (sp_hamt_node *)sd_xcalloc(1, sizeof(sp_hamt_node));
    bm->tag = HAMT_BITMAP;
    bm->bitmap = node->bitmap & ~bit;
    bm->count = node->count - 1;
    bm->u.children = (sp_hamt_node **)sd_xmalloc(bm->count * sizeof(sp_hamt_node *));
    if (idx > 0) memcpy(bm->u.children, node->u.children, idx * sizeof(sp_hamt_node *));
    if (idx + 1 < node->count) {
      memcpy(bm->u.children + idx, node->u.children + idx + 1, (node->count - idx - 1) * sizeof(sp_hamt_node *));
    }
    return bm;
  }
  sp_hamt_node *bm = (sp_hamt_node *)sd_xcalloc(1, sizeof(sp_hamt_node));
  bm->tag = HAMT_BITMAP;
  bm->bitmap = node->bitmap;
  bm->count = node->count;
  bm->u.children = (sp_hamt_node **)sd_xmalloc(bm->count * sizeof(sp_hamt_node *));
  memcpy(bm->u.children, node->u.children, bm->count * sizeof(sp_hamt_node *));
  bm->u.children[idx] = next_child;
  return bm;
}

static void hamt_collect(const sp_hamt_node *node, sp_kv_entry *out, size_t *pos) {
  if (!node) return;
  if (node->tag == HAMT_LEAF) {
    out[(*pos)++] = node->u.leaf;
    return;
  }
  if (node->tag == HAMT_COLLISION) {
    for (uint32_t i = 0; i < node->count; i++) {
      out[(*pos)++] = node->u.coll.entries[i];
    }
    return;
  }
  for (uint32_t i = 0; i < node->count; i++) {
    hamt_collect(node->u.children[i], out, pos);
  }
}

static sp_val sd_wrap_imm(size_t size, sp_hamt_node *root) {
  sp_imm_dict *d = (sp_imm_dict *)sd_xmalloc(sizeof(sp_imm_dict));
  d->size = size;
  d->root = root;
  return sp_mk_opaque("ImmDict", d);
}

static sp_imm_dict *sd_unwrap_imm(sp_val box) {
  return (sp_imm_dict *)sp_unwrap_opaque(box, "ImmDict");
}

static sp_mut_dict *mut_create(size_t init_cap) {
  size_t cap = 16;
  while (cap < init_cap * 2) cap *= 2;
  sp_mut_dict *m = (sp_mut_dict *)sd_xmalloc(sizeof(sp_mut_dict));
  m->size = 0;
  m->used = 0;
  m->cap = cap;
  m->slots = (sp_mut_slot *)sd_xcalloc(cap, sizeof(sp_mut_slot));
  return m;
}

static void mut_rehash(sp_mut_dict *m, size_t new_cap) {
  sp_mut_slot *old = m->slots;
  size_t old_cap = m->cap;
  m->slots = (sp_mut_slot *)sd_xcalloc(new_cap, sizeof(sp_mut_slot));
  m->cap = new_cap;
  m->used = m->size;
  size_t mask = new_cap - 1;
  for (size_t i = 0; i < old_cap; i++) {
    if (old[i].state == 1) {
      size_t idx = old[i].hash & mask;
      while (m->slots[idx].state == 1) idx = (idx + 1) & mask;
      m->slots[idx] = old[i];
    }
  }
  free(old);
}

static bool mut_put(sp_mut_dict *m, sp_val k, sp_val v) {
  if ((m->used + 1) * 10 >= m->cap * 7) {
    mut_rehash(m, m->size * 2 >= m->cap ? m->cap * 2 : m->cap);
  }
  sp_str *ks = sd_req_str(k);
  uint32_t h = sp_str_hash(ks);
  size_t mask = m->cap - 1;
  size_t idx = h & mask;
  ssize_t first_tomb = -1;
  for (;;) {
    sp_mut_slot *sl = &m->slots[idx];
    if (sl->state == 0) {
      size_t dst = (first_tomb >= 0) ? (size_t)first_tomb : idx;
      if (first_tomb < 0) m->used++;
      m->slots[dst] = (sp_mut_slot){1, h, k, v};
      m->size++;
      return true;
    }
    if (sl->state == 2) {
      if (first_tomb < 0) first_tomb = (ssize_t)idx;
    } else if (sl->hash == h && sp_str_eq_raw((sp_str *)sp_as_obj(sl->key), ks)) {
      sl->val = v;
      return false;
    }
    idx = (idx + 1) & mask;
  }
}

static bool mut_find(const sp_mut_dict *m, sp_str *ks, sp_val *out_val) {
  if (m->size == 0) return false;
  uint32_t h = sp_str_hash(ks);
  size_t mask = m->cap - 1;
  size_t idx = h & mask;
  for (;;) {
    const sp_mut_slot *sl = &m->slots[idx];
    if (sl->state == 0) return false;
    if (sl->state == 1 && sl->hash == h && sp_str_eq_raw((sp_str *)sp_as_obj(sl->key), ks)) {
      if (out_val) *out_val = sl->val;
      return true;
    }
    idx = (idx + 1) & mask;
  }
}

static void mut_del(sp_mut_dict *m, sp_str *ks) {
  if (m->size == 0) return;
  uint32_t h = sp_str_hash(ks);
  size_t mask = m->cap - 1;
  size_t idx = h & mask;
  for (;;) {
    sp_mut_slot *sl = &m->slots[idx];
    if (sl->state == 0) return;
    if (sl->state == 1 && sl->hash == h && sp_str_eq_raw((sp_str *)sp_as_obj(sl->key), ks)) {
      sl->state = 2;
      sl->key = 0;
      sl->val = 0;
      m->size--;
      return;
    }
    idx = (idx + 1) & mask;
  }
}

static sp_mut_dict *sd_unwrap_mut(sp_val box) {
  return (sp_mut_dict *)sp_unwrap_opaque(box, "MutDict");
}

static size_t sd_unroll_list(sp_val lst, sp_val **out_arr) {
  size_t cap = 16, n = 0;
  sp_val *arr = (sp_val *)sd_xmalloc(cap * sizeof(sp_val));
  sp_val cur = lst;
  while (sp_has_tag(cur, SP_TAG_ADT)) {
    sp_adt *a = (sp_adt *)sp_as_obj(cur);
    if (a->is_singleton || a->nargs != 2) break;
    if (n == cap) {
      cap *= 2;
      arr = (sp_val *)sd_xrealloc(arr, cap * sizeof(sp_val));
    }
    arr[n++] = a->fields[0];
    cur = a->fields[1];
  }
  *out_arr = arr;
  return n;
}

static sp_val sd_empty_imm_singleton(void) {
  static sp_val empty_val = 0;
  if (empty_val == 0) empty_val = sd_wrap_imm(0, NULL);
  return empty_val;
}

static sp_val sd_build_imm_pairs(size_t n, const sp_val *pairs) {
  if (n == 0) return sd_empty_imm_singleton();
  sp_hamt_node *root = NULL;
  size_t size = 0;
  for (size_t i = 0; i < n; i++) {
    sp_tuple *t = (sp_tuple *)sp_as_obj(pairs[i]);
    sp_str *ks = sd_req_str(t->elems[0]);
    int added = 0;
    root = hamt_set(root, 0, sp_str_hash(ks), t->elems[0], ks, t->elems[1], &added);
    if (!added) {
      sp_raise_user(sp_prim_str_append(sp_str_cstr("Creating immutable string dict with duplicate key "), t->elems[0]));
    }
    size++;
  }
  return sd_wrap_imm(size, root);
}

static sp_val sd_build_mut_pairs(size_t n, const sp_val *pairs) {
  sp_mut_dict *m = mut_create(n);
  for (size_t i = 0; i < n; i++) {
    sp_tuple *t = (sp_tuple *)sp_as_obj(pairs[i]);
    if (!mut_put(m, t->elems[0], t->elems[1])) {
      sp_raise_user(sp_prim_str_append(sp_str_cstr("Creating mutable string dict with duplicate key "), t->elems[0]));
    }
  }
  return sp_mk_opaque("MutDict", m);
}

sp_val sp_ffi_sdict_imm_empty(sp_closure *self) {
  (void)self;
  return sd_empty_imm_singleton();
}

sp_val sp_ffi_sdict_imm_from_raw_pairs(sp_closure *self, sp_val pairs) {
  (void)self;
  sp_array *a = (sp_array *)sp_as_obj(pairs);
  return sd_build_imm_pairs(a->len, a->data);
}

sp_val sp_ffi_sdict_imm_from_list_pairs(sp_closure *self, sp_val pairs) {
  (void)self;
  sp_val *arr = NULL;
  size_t n = sd_unroll_list(pairs, &arr);
  sp_val res = sd_build_imm_pairs(n, arr);
  free(arr);
  return res;
}

sp_val sp_ffi_sdict_imm_from_keys_val(sp_closure *self, sp_val keys, sp_val val) {
  (void)self;
  sp_val *arr = NULL;
  size_t n = sd_unroll_list(keys, &arr);
  if (n == 0) {
    free(arr);
    return sd_empty_imm_singleton();
  }
  sp_hamt_node *root = NULL;
  size_t size = 0;
  for (size_t i = 0; i < n; i++) {
    sp_str *ks = sd_req_str(arr[i]);
    int added = 0;
    root = hamt_set(root, 0, sp_str_hash(ks), arr[i], ks, val, &added);
    if (added) size++;
  }
  free(arr);
  return sd_wrap_imm(size, root);
}

sp_val sp_ffi_sdict_imm_get(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  sp_str *ks = sd_req_str(key);
  sp_val out = 0;
  return hamt_get(d->root, 0, sp_str_hash(ks), ks, &out) ? sp_rt_option_some(out) : sp_rt_option_none();
}

sp_val sp_ffi_sdict_imm_get_value(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  sp_str *ks = sd_req_str(key);
  sp_val out = 0;
  if (hamt_get(d->root, 0, sp_str_hash(ks), ks, &out)) return out;
  sp_val m1 = sp_prim_str_append(sp_str_cstr("Key "), key);
  sp_raise_user(sp_prim_str_append(m1, sp_str_cstr(" not found in dictionary")));
}

sp_val sp_ffi_sdict_imm_has_key(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  sp_str *ks = sd_req_str(key);
  return SP_BOOL(hamt_get(d->root, 0, sp_str_hash(ks), ks, NULL));
}

sp_val sp_ffi_sdict_imm_count(sp_closure *self, sp_val box) {
  (void)self;
  return SP_FIX((int64_t)sd_unwrap_imm(box)->size);
}

sp_val sp_ffi_sdict_imm_set(sp_closure *self, sp_val box, sp_val key, sp_val val) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  sp_str *ks = sd_req_str(key);
  int added = 0;
  sp_hamt_node *next = hamt_set(d->root, 0, sp_str_hash(ks), key, ks, val, &added);
  if (next == d->root) return box;
  return sd_wrap_imm(d->size + (size_t)added, next);
}

sp_val sp_ffi_sdict_imm_remove(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  sp_str *ks = sd_req_str(key);
  int removed = 0;
  sp_hamt_node *next = hamt_remove(d->root, 0, sp_str_hash(ks), ks, &removed);
  if (!removed) return box;
  if (d->size == 1) return sd_empty_imm_singleton();
  return sd_wrap_imm(d->size - 1, next);
}

sp_val sp_ffi_sdict_imm_merge_imm(sp_closure *self, sp_val b1, sp_val b2) {
  (void)self;
  sp_imm_dict *d1 = sd_unwrap_imm(b1);
  sp_imm_dict *d2 = sd_unwrap_imm(b2);
  if (d2->size == 0) return b1;
  if (d1->size == 0) return b2;
  sp_kv_entry *es = (sp_kv_entry *)sd_xmalloc(d2->size * sizeof(sp_kv_entry));
  size_t pos = 0;
  hamt_collect(d2->root, es, &pos);
  sp_hamt_node *root = d1->root;
  size_t size = d1->size;
  for (size_t i = 0; i < pos; i++) {
    int added = 0;
    root = hamt_set(root, 0, es[i].hash, es[i].key, (sp_str *)sp_as_obj(es[i].key), es[i].val, &added);
    size += (size_t)added;
  }
  free(es);
  return sd_wrap_imm(size, root);
}

sp_val sp_ffi_sdict_imm_merge_mut(sp_closure *self, sp_val b1, sp_val b2) {
  (void)self;
  sp_imm_dict *d1 = sd_unwrap_imm(b1);
  sp_mut_dict *m2 = sd_unwrap_mut(b2);
  if (m2->size == 0) return b1;
  sp_hamt_node *root = d1->root;
  size_t size = d1->size;
  for (size_t i = 0; i < m2->cap; i++) {
    if (m2->slots[i].state == 1) {
      int added = 0;
      root = hamt_set(
        root,
        0,
        m2->slots[i].hash,
        m2->slots[i].key,
        (sp_str *)sp_as_obj(m2->slots[i].key),
        m2->slots[i].val,
        &added
      );
      size += (size_t)added;
    }
  }
  return sd_wrap_imm(size, root);
}

sp_val sp_ffi_sdict_imm_keys_raw(sp_closure *self, sp_val box) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  sp_kv_entry *es = (sp_kv_entry *)sd_xmalloc((d->size > 0 ? d->size : 1) * sizeof(sp_kv_entry));
  size_t pos = 0;
  hamt_collect(d->root, es, &pos);
  sp_val *keys = (sp_val *)sd_xmalloc((pos > 0 ? pos : 1) * sizeof(sp_val));
  for (size_t i = 0; i < pos; i++) keys[i] = es[i].key;
  free(es);
  sp_val res = sp_mk_raw_array(pos, keys);
  free(keys);
  return res;
}

sp_val sp_ffi_sdict_imm_keys_list(sp_closure *self, sp_val box) {
  sp_array *a = (sp_array *)sp_as_obj(sp_ffi_sdict_imm_keys_raw(self, box));
  return sp_rt_list_from_array(a->len, a->data);
}

sp_val sp_ffi_sdict_imm_items(sp_closure *self, sp_val box) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  sp_kv_entry *es = (sp_kv_entry *)sd_xmalloc((d->size > 0 ? d->size : 1) * sizeof(sp_kv_entry));
  size_t pos = 0;
  hamt_collect(d->root, es, &pos);
  sp_val *tups = (sp_val *)sd_xmalloc((pos > 0 ? pos : 1) * sizeof(sp_val));
  for (size_t i = 0; i < pos; i++) {
    sp_val pair[2] = {es[i].key, es[i].val};
    tups[i] = sp_mk_tuple(2, pair);
  }
  free(es);
  sp_val res = sp_rt_list_from_array(pos, tups);
  free(tups);
  return res;
}

sp_val sp_ffi_sdict_imm_to_mut(sp_closure *self, sp_val box) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  sp_mut_dict *m = mut_create(d->size);
  sp_kv_entry *es = (sp_kv_entry *)sd_xmalloc((d->size > 0 ? d->size : 1) * sizeof(sp_kv_entry));
  size_t pos = 0;
  hamt_collect(d->root, es, &pos);
  for (size_t i = 0; i < pos; i++) mut_put(m, es[i].key, es[i].val);
  free(es);
  return sp_mk_opaque("MutDict", m);
}

sp_val sp_ffi_sdict_imm_same_keys(sp_closure *self, sp_val b1, sp_val b2) {
  (void)self;
  sp_imm_dict *d1 = sd_unwrap_imm(b1);
  sp_imm_dict *d2 = sd_unwrap_imm(b2);
  if (d1->size != d2->size) return SP_FALSE;
  if (d1->root == d2->root) return SP_TRUE;
  sp_kv_entry *es = (sp_kv_entry *)sd_xmalloc((d1->size > 0 ? d1->size : 1) * sizeof(sp_kv_entry));
  size_t pos = 0;
  hamt_collect(d1->root, es, &pos);
  bool ok = true;
  for (size_t i = 0; i < pos; i++) {
    if (!hamt_get(d2->root, 0, es[i].hash, (sp_str *)sp_as_obj(es[i].key), NULL)) {
      ok = false;
      break;
    }
  }
  free(es);
  return SP_BOOL(ok);
}

sp_val sp_ffi_sdict_imm_each(sp_closure *self, sp_val box, sp_val fn) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  sp_kv_entry *es = (sp_kv_entry *)sd_xmalloc((d->size > 0 ? d->size : 1) * sizeof(sp_kv_entry));
  size_t pos = 0;
  hamt_collect(d->root, es, &pos);
  for (size_t i = 0; i < pos; i++) {
    sp_val pair[2] = {es[i].key, es[i].val};
    sp_call1(fn, sp_mk_tuple(2, pair));
  }
  free(es);
  return SP_NOTHING;
}

sp_val sp_ffi_sdict_imm_each_key(sp_closure *self, sp_val box, sp_val fn) {
  sp_array *keys = (sp_array *)sp_as_obj(sp_ffi_sdict_imm_keys_raw(self, box));
  for (size_t i = 0; i < keys->len; i++) sp_call1(fn, keys->data[i]);
  return SP_NOTHING;
}

sp_val sp_ffi_sdict_imm_map_keys(sp_closure *self, sp_val box, sp_val fn) {
  sp_array *keys = (sp_array *)sp_as_obj(sp_ffi_sdict_imm_keys_raw(self, box));
  sp_val *out = (sp_val *)sd_xmalloc((keys->len > 0 ? keys->len : 1) * sizeof(sp_val));
  for (size_t i = 0; i < keys->len; i++) out[i] = sp_call1(fn, keys->data[i]);
  sp_val res = sp_rt_list_from_array(keys->len, out);
  free(out);
  return res;
}

sp_val sp_ffi_sdict_imm_fold_keys_method(sp_closure *self, sp_val box, sp_val fn, sp_val init) {
  sp_array *keys = (sp_array *)sp_as_obj(sp_ffi_sdict_imm_keys_raw(self, box));
  sp_val acc = init;
  for (size_t i = 0; i < keys->len; i++) acc = sp_call2(fn, keys->data[i], acc);
  return acc;
}

sp_val sp_ffi_sdict_mut_empty(sp_closure *self) {
  (void)self;
  return sp_mk_opaque("MutDict", mut_create(8));
}

sp_val sp_ffi_sdict_mut_from_raw_pairs(sp_closure *self, sp_val pairs) {
  (void)self;
  sp_array *a = (sp_array *)sp_as_obj(pairs);
  return sd_build_mut_pairs(a->len, a->data);
}

sp_val sp_ffi_sdict_mut_from_list_pairs(sp_closure *self, sp_val pairs) {
  (void)self;
  sp_val *arr = NULL;
  size_t n = sd_unroll_list(pairs, &arr);
  sp_val res = sd_build_mut_pairs(n, arr);
  free(arr);
  return res;
}

sp_val sp_ffi_sdict_mut_get(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  sp_val out = 0;
  return mut_find(sd_unwrap_mut(box), sd_req_str(key), &out) ? sp_rt_option_some(out) : sp_rt_option_none();
}

sp_val sp_ffi_sdict_mut_get_value(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  sp_val out = 0;
  if (mut_find(sd_unwrap_mut(box), sd_req_str(key), &out)) return out;
  sp_val m1 = sp_prim_str_append(sp_str_cstr("Key "), key);
  sp_raise_user(sp_prim_str_append(m1, sp_str_cstr(" not found in dictionary")));
}

sp_val sp_ffi_sdict_mut_has_key(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  return SP_BOOL(mut_find(sd_unwrap_mut(box), sd_req_str(key), NULL));
}

sp_val sp_ffi_sdict_mut_count(sp_closure *self, sp_val box) {
  (void)self;
  return SP_FIX((int64_t)sd_unwrap_mut(box)->size);
}

sp_val sp_ffi_sdict_mut_set(sp_closure *self, sp_val box, sp_val key, sp_val val) {
  (void)self;
  mut_put(sd_unwrap_mut(box), key, val);
  return SP_NOTHING;
}

sp_val sp_ffi_sdict_mut_remove(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  mut_del(sd_unwrap_mut(box), sd_req_str(key));
  return SP_NOTHING;
}

sp_val sp_ffi_sdict_mut_merge_mut(sp_closure *self, sp_val b1, sp_val b2) {
  (void)self;
  sp_mut_dict *m1 = sd_unwrap_mut(b1);
  sp_mut_dict *m2 = sd_unwrap_mut(b2);
  if (m1 == m2) return SP_NOTHING;
  for (size_t i = 0; i < m2->cap; i++) {
    if (m2->slots[i].state == 1) mut_put(m1, m2->slots[i].key, m2->slots[i].val);
  }
  return SP_NOTHING;
}

sp_val sp_ffi_sdict_mut_merge_imm(sp_closure *self, sp_val b1, sp_val b2) {
  (void)self;
  sp_mut_dict *m1 = sd_unwrap_mut(b1);
  sp_imm_dict *d2 = sd_unwrap_imm(b2);
  sp_kv_entry *es = (sp_kv_entry *)sd_xmalloc((d2->size > 0 ? d2->size : 1) * sizeof(sp_kv_entry));
  size_t pos = 0;
  hamt_collect(d2->root, es, &pos);
  for (size_t i = 0; i < pos; i++) mut_put(m1, es[i].key, es[i].val);
  free(es);
  return SP_NOTHING;
}

sp_val sp_ffi_sdict_mut_clone(sp_closure *self, sp_val box) {
  (void)self;
  sp_mut_dict *m = sd_unwrap_mut(box);
  sp_mut_dict *cp = mut_create(m->size);
  for (size_t i = 0; i < m->cap; i++) {
    if (m->slots[i].state == 1) mut_put(cp, m->slots[i].key, m->slots[i].val);
  }
  return sp_mk_opaque("MutDict", cp);
}

sp_val sp_ffi_sdict_mut_to_imm(sp_closure *self, sp_val box) {
  (void)self;
  sp_mut_dict *m = sd_unwrap_mut(box);
  if (m->size == 0) return sd_empty_imm_singleton();
  sp_hamt_node *root = NULL;
  size_t size = 0;
  for (size_t i = 0; i < m->cap; i++) {
    if (m->slots[i].state == 1) {
      int added = 0;
      root = hamt_set(
        root,
        0,
        m->slots[i].hash,
        m->slots[i].key,
        (sp_str *)sp_as_obj(m->slots[i].key),
        m->slots[i].val,
        &added
      );
      size += (size_t)added;
    }
  }
  return sd_wrap_imm(size, root);
}

sp_val sp_ffi_sdict_mut_keys_raw(sp_closure *self, sp_val box) {
  (void)self;
  sp_mut_dict *m = sd_unwrap_mut(box);
  sp_val *keys = (sp_val *)sd_xmalloc((m->size > 0 ? m->size : 1) * sizeof(sp_val));
  size_t pos = 0;
  for (size_t i = 0; i < m->cap; i++) {
    if (m->slots[i].state == 1) keys[pos++] = m->slots[i].key;
  }
  sp_val res = sp_mk_raw_array(pos, keys);
  free(keys);
  return res;
}

sp_val sp_ffi_sdict_mut_keys_list(sp_closure *self, sp_val box) {
  sp_array *a = (sp_array *)sp_as_obj(sp_ffi_sdict_mut_keys_raw(self, box));
  return sp_rt_list_from_array(a->len, a->data);
}

sp_val sp_ffi_sdict_mut_items(sp_closure *self, sp_val box) {
  (void)self;
  sp_mut_dict *m = sd_unwrap_mut(box);
  sp_val *tups = (sp_val *)sd_xmalloc((m->size > 0 ? m->size : 1) * sizeof(sp_val));
  size_t pos = 0;
  for (size_t i = 0; i < m->cap; i++) {
    if (m->slots[i].state == 1) {
      sp_val pair[2] = {m->slots[i].key, m->slots[i].val};
      tups[pos++] = sp_mk_tuple(2, pair);
    }
  }
  sp_val res = sp_rt_list_from_array(pos, tups);
  free(tups);
  return res;
}

sp_val sp_ffi_sdict_mut_same_keys(sp_closure *self, sp_val b1, sp_val b2) {
  (void)self;
  sp_mut_dict *m1 = sd_unwrap_mut(b1);
  sp_mut_dict *m2 = sd_unwrap_mut(b2);
  if (m1->size != m2->size) return SP_FALSE;
  if (m1 == m2) return SP_TRUE;
  for (size_t i = 0; i < m1->cap; i++) {
    if (m1->slots[i].state == 1 && !mut_find(m2, (sp_str *)sp_as_obj(m1->slots[i].key), NULL)) {
      return SP_FALSE;
    }
  }
  return SP_TRUE;
}

sp_val sp_ffi_sdict_mut_each(sp_closure *self, sp_val box, sp_val fn) {
  (void)self;
  sp_mut_dict *m = sd_unwrap_mut(box);
  size_t n = m->size;
  sp_val *pairs = (sp_val *)sd_xmalloc((n > 0 ? n : 1) * sizeof(sp_val));
  size_t pos = 0;
  for (size_t i = 0; i < m->cap; i++) {
    if (m->slots[i].state == 1) {
      sp_val p[2] = {m->slots[i].key, m->slots[i].val};
      pairs[pos++] = sp_mk_tuple(2, p);
    }
  }
  for (size_t i = 0; i < pos; i++) sp_call1(fn, pairs[i]);
  free(pairs);
  return SP_NOTHING;
}

sp_val sp_ffi_sdict_mut_each_key(sp_closure *self, sp_val box, sp_val fn) {
  sp_array *keys = (sp_array *)sp_as_obj(sp_ffi_sdict_mut_keys_raw(self, box));
  for (size_t i = 0; i < keys->len; i++) sp_call1(fn, keys->data[i]);
  return SP_NOTHING;
}

sp_val sp_ffi_sdict_mut_map_keys(sp_closure *self, sp_val box, sp_val fn) {
  sp_array *keys = (sp_array *)sp_as_obj(sp_ffi_sdict_mut_keys_raw(self, box));
  sp_val *out = (sp_val *)sd_xmalloc((keys->len > 0 ? keys->len : 1) * sizeof(sp_val));
  for (size_t i = 0; i < keys->len; i++) out[i] = sp_call1(fn, keys->data[i]);
  sp_val res = sp_rt_list_from_array(keys->len, out);
  free(out);
  return res;
}

sp_val sp_ffi_sdict_mut_fold_keys_method(sp_closure *self, sp_val box, sp_val fn, sp_val init) {
  sp_array *keys = (sp_array *)sp_as_obj(sp_ffi_sdict_mut_keys_raw(self, box));
  sp_val acc = init;
  for (size_t i = 0; i < keys->len; i++) acc = sp_call2(fn, keys->data[i], acc);
  return acc;
}

typedef struct {
  const char *delim;
  size_t delim_len;
  int quote_ch;
  int escape_ch;
  int comment_ch;
  bool ltrim;
  bool rtrim;
  bool ignore_empty;
  size_t skip_rows;
  size_t max_rows;
  bool has_max_rows;
} sp_csv_opts;

static void csv_extract_opts(sp_val raw_opts, sp_csv_opts *out) {
  out->delim = ",";
  out->delim_len = 1;
  out->quote_ch = '"';
  out->escape_ch = '"';
  out->comment_ch = -1;
  out->ltrim = false;
  out->rtrim = false;
  out->ignore_empty = false;
  out->skip_rows = 0;
  out->max_rows = 0;
  out->has_max_rows = false;
  if (!sp_has_tag(raw_opts, SP_TAG_RECORD)) return;

  sp_val v = 0;
  if (sp_record_lookup(raw_opts, "delimiter", &v) && sp_has_tag(v, SP_TAG_STR)) {
    size_t dl = 0;
    const char *db = sp_str_bytes(v, &dl);
    if (dl > 0) {
      out->delim = db;
      out->delim_len = dl;
    }
  }
  if (sp_record_lookup(raw_opts, "quote", &v)) {
    if (v == SP_FALSE || v == SP_NOTHING) {
      out->quote_ch = -1;
    } else if (sp_has_tag(v, SP_TAG_STR)) {
      size_t ql = 0;
      const char *qb = sp_str_bytes(v, &ql);
      out->quote_ch = ql > 0 ? (unsigned char)qb[0] : -1;
    }
  }
  out->escape_ch = out->quote_ch;
  if (sp_record_lookup(raw_opts, "escape", &v)) {
    if (v == SP_FALSE || v == SP_NOTHING) {
      out->escape_ch = -1;
    } else if (sp_has_tag(v, SP_TAG_STR)) {
      size_t el = 0;
      const char *eb = sp_str_bytes(v, &el);
      out->escape_ch = el > 0 ? (unsigned char)eb[0] : -1;
    }
  }
  bool trim_all = (sp_record_lookup(raw_opts, "trim", &v) && v == SP_TRUE);
  out->ltrim = trim_all || (sp_record_lookup(raw_opts, "ltrim", &v) && v == SP_TRUE);
  out->rtrim = trim_all || (sp_record_lookup(raw_opts, "rtrim", &v) && v == SP_TRUE);
  if ((sp_record_lookup(raw_opts, "ignoreEmpty", &v) || sp_record_lookup(raw_opts, "ignore-empty", &v)) && v == SP_TRUE) {
    out->ignore_empty = true;
  }
  if (sp_record_lookup(raw_opts, "comment", &v) && sp_has_tag(v, SP_TAG_STR)) {
    size_t cl = 0;
    const char *cb = sp_str_bytes(v, &cl);
    if (cl > 0) out->comment_ch = (unsigned char)cb[0];
  }
  if (sp_record_lookup(raw_opts, "skipRows", &v) || sp_record_lookup(raw_opts, "skip-rows", &v) ||
      sp_record_lookup(raw_opts, "skipLines", &v) || sp_record_lookup(raw_opts, "skip-lines", &v)) {
    if (SP_IS_TRUE(sp_prim_is_number(v))) {
      double d = sp_num_to_double(v);
      if (d > 0.0) out->skip_rows = (size_t)d;
    }
  }
  if (sp_record_lookup(raw_opts, "maxRows", &v) || sp_record_lookup(raw_opts, "max-rows", &v)) {
    if (SP_IS_TRUE(sp_prim_is_number(v))) {
      double d = sp_num_to_double(v);
      if (d > 0.0) {
        out->has_max_rows = true;
        out->max_rows = (size_t)d;
      }
    }
  }
}

static bool csv_match_delim(const char *s, size_t n, size_t pos, const sp_csv_opts *o) {
  return pos + o->delim_len <= n && memcmp(s + pos, o->delim, o->delim_len) == 0;
}

static sp_val csv_make_trimmed(const char *src, size_t len, bool ltrim, bool rtrim) {
  size_t lo = 0, hi = len;
  if (ltrim) {
    while (lo < hi && (src[lo] == ' ' || src[lo] == '\t')) lo++;
  }
  if (rtrim) {
    while (hi > lo && (src[hi - 1] == ' ' || src[hi - 1] == '\t')) hi--;
  }
  return sp_str_lit(src + lo, hi - lo);
}

sp_val sp_ffi_csv_parse_string(sp_closure *self, sp_val str, sp_val raw_opts) {
  (void)self;
  size_t n = 0;
  const char *s = sp_str_bytes(str, &n);
  if (n == 0) return sp_mk_raw_array(0, NULL);
  size_t i = 0;
  if (n >= 3 && (unsigned char)s[0] == 0xEFU && (unsigned char)s[1] == 0xBBU && (unsigned char)s[2] == 0xBFU) {
    i = 3;
  }
  if (i >= n) return sp_mk_raw_array(0, NULL);

  sp_csv_opts opts;
  csv_extract_opts(raw_opts, &opts);

  size_t rows_cap = 16, nrows = 0, seen_rows = 0;
  sp_val *rows = (sp_val *)sd_xmalloc(rows_cap * sizeof(sp_val));

  while (i < n) {
    if (opts.comment_ch >= 0 && (unsigned char)s[i] == (unsigned char)opts.comment_ch) {
      while (i < n) {
        if (s[i] == '\n') {
          i++;
          break;
        }
        if (s[i] == '\r') {
          i += (i + 1 < n && s[i + 1] == '\n') ? 2 : 1;
          break;
        }
        i++;
      }
      continue;
    }

    size_t row_cap = 8, ncols = 0;
    sp_val *cells = (sp_val *)sd_xmalloc(row_cap * sizeof(sp_val));

    for (;;) {
      if (opts.ltrim) {
        while (i < n && (s[i] == ' ' || s[i] == '\t') && !csv_match_delim(s, n, i, &opts)) i++;
      }
      sp_val cell_val;
      if (opts.quote_ch >= 0 && i < n && (unsigned char)s[i] == (unsigned char)opts.quote_ch) {
        i++;
        size_t fcap = 32, flen = 0;
        char *fbuf = (char *)sd_xmalloc(fcap);
        bool closed = false;
        while (i < n) {
          unsigned char ch = (unsigned char)s[i];
          if (opts.escape_ch >= 0 && opts.escape_ch != opts.quote_ch && ch == (unsigned char)opts.escape_ch && i + 1 < n) {
            char esc = s[i + 1];
            char out_c = (esc == 'n') ? '\n' : ((esc == 'r') ? '\r' : ((esc == 't') ? '\t' : esc));
            if (flen + 1 >= fcap) {
              fcap *= 2;
              fbuf = (char *)sd_xrealloc(fbuf, fcap);
            }
            fbuf[flen++] = out_c;
            i += 2;
            continue;
          }
          if (ch == (unsigned char)opts.quote_ch) {
            if (opts.escape_ch == opts.quote_ch && i + 1 < n && (unsigned char)s[i + 1] == (unsigned char)opts.quote_ch) {
              if (flen + 1 >= fcap) {
                fcap *= 2;
                fbuf = (char *)sd_xrealloc(fbuf, fcap);
              }
              fbuf[flen++] = (char)ch;
              i += 2;
              continue;
            }
            i++;
            closed = true;
            break;
          }
          if (flen + 1 >= fcap) {
            fcap *= 2;
            fbuf = (char *)sd_xrealloc(fbuf, fcap);
          }
          fbuf[flen++] = (char)ch;
          i++;
        }
        if (!closed) {
          free(fbuf);
          free(cells);
          free(rows);
          sp_raise_user(sp_str_cstr("Error reading CSV: unterminated quoted field"));
        }
        while (i < n) {
          if (csv_match_delim(s, n, i, &opts) || s[i] == '\n' || s[i] == '\r') break;
          if (s[i] == ' ' || s[i] == '\t') {
            i++;
          } else {
            free(fbuf);
            free(cells);
            free(rows);
            sp_raise_user(sp_str_cstr("Error reading CSV: unexpected character after closing quote"));
          }
        }
        cell_val = sp_str_lit(fbuf, flen);
        free(fbuf);
      } else {
        size_t start = i;
        while (i < n && s[i] != '\n' && s[i] != '\r' && !csv_match_delim(s, n, i, &opts)) i++;
        cell_val = csv_make_trimmed(s + start, i - start, opts.ltrim, opts.rtrim);
      }

      if (ncols == row_cap) {
        row_cap *= 2;
        cells = (sp_val *)sd_xrealloc(cells, row_cap * sizeof(sp_val));
      }
      cells[ncols++] = cell_val;

      if (i >= n) break;
      if (csv_match_delim(s, n, i, &opts)) {
        i += opts.delim_len;
        if (i >= n) {
          if (ncols == row_cap) {
            row_cap *= 2;
            cells = (sp_val *)sd_xrealloc(cells, row_cap * sizeof(sp_val));
          }
          cells[ncols++] = sp_str_lit("", 0);
          break;
        }
        continue;
      }
      if (s[i] == '\r') {
        i += (i + 1 < n && s[i + 1] == '\n') ? 2 : 1;
        break;
      }
      if (s[i] == '\n') {
        i++;
        break;
      }
    }

    bool is_blank = (ncols == 1 && ((sp_str *)sp_as_obj(cells[0]))->len == 0);
    if (opts.ignore_empty && is_blank) {
      free(cells);
      continue;
    }
    if (seen_rows < opts.skip_rows) {
      seen_rows++;
      free(cells);
      continue;
    }
    seen_rows++;
    if (nrows == rows_cap) {
      rows_cap *= 2;
      rows = (sp_val *)sd_xrealloc(rows, rows_cap * sizeof(sp_val));
    }
    rows[nrows++] = sp_mk_raw_array(ncols, cells);
    free(cells);
    if (opts.has_max_rows && nrows >= opts.max_rows) break;
  }

  sp_val out = sp_mk_raw_array(nrows, rows);
  free(rows);
  return out;
}

sp_val sp_ffi_csv_read_options(sp_closure *self, sp_val opts) {
  (void)self;
  bool header_row = true;
  bool infer_content = false;
  sp_val orig_headers = sp_rt_option_none();
  if (sp_has_tag(opts, SP_TAG_RECORD)) {
    sp_val v = 0;
    if (sp_record_lookup(opts, "header-row", &v) && SP_IS_BOOL(v)) header_row = (v == SP_TRUE);
    if (sp_record_lookup(opts, "infer-content", &v) && SP_IS_BOOL(v)) infer_content = (v == SP_TRUE);
    if (sp_record_lookup(opts, "orig-headers", &v) && sp_has_tag(v, SP_TAG_ADT)) {
      sp_adt *a = (sp_adt *)sp_as_obj(v);
      if (strcmp(a->var_name, "some") == 0 && a->nargs == 1 && sp_has_tag(a->fields[0], SP_TAG_ARRAY)) {
        orig_headers = sp_rt_option_some(a->fields[0]);
      }
    }
  }
  sp_val elems[3] = {SP_BOOL(header_row), SP_BOOL(infer_content), orig_headers};
  return sp_mk_tuple(3, elems);
}

sp_val sp_ffi_csv_fetch_url(sp_closure *self, sp_val url) {
  (void)self;
  size_t ulen = 0;
  const char *u = sp_str_bytes(url, &ulen);
  if (ulen > 7 && strncmp(u, "file://", 7) == 0) {
    return sp_prim_fs_read_file(sp_str_cstr(u + 7));
  }
  sp_raise_err("host-io", "Cannot fetch remote CSV URL in headless native mode");
}
