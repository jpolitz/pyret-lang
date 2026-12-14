#include "pyret_wasm_rt.h"

typedef struct {
  uint32_t hash;
  uint32_t pad32;
  sp_val key;
  sp_val val;
} sp_kv_entry;

typedef struct {
  sp_obj hdr;
  uint32_t hash;
  uint32_t pad32;
  sp_val key;
  sp_val val;
} sp_hamt_lnode;

typedef struct {
  sp_obj hdr;
  uint32_t bitmap;
  uint32_t count;
  sp_obj *children[];
} sp_hamt_inode;

typedef struct {
  sp_obj hdr;
  uint32_t hash;
  uint32_t count;
  sp_kv_entry entries[];
} sp_hamt_cnode;

typedef struct {
  sp_obj hdr;
  uint32_t size;
  sp_obj *root;
} sp_imm_dict;

typedef struct {
  uint32_t state;
  uint32_t hash;
} sp_mut_meta;

typedef struct {
  sp_obj hdr;
  uint32_t size;
  uint32_t used;
  uint32_t cap;
  sp_bytes_obj *meta;
  sp_valvec_obj *kvs;
} sp_mut_dict;

static sp_val g_empty_imm_dict = SP_UNINIT;

#define SD_MAX_TEMP_ROOTS 64U
static sp_val g_sd_temp_roots[SD_MAX_TEMP_ROOTS];
static uint32_t g_sd_temp_top = 0U;

void sp_strdict_reset_roots(void) {
  g_empty_imm_dict = SP_UNINIT;
  g_sd_temp_top = 0U;
}

void sp_gc_trace_strdict_roots(void (*mark_val)(sp_val)) {
  if (g_empty_imm_dict != SP_UNINIT) {
    mark_val(g_empty_imm_dict);
  }
  for (uint32_t i = 0; i < g_sd_temp_top; i++) {
    mark_val(g_sd_temp_roots[i]);
  }
}

void sp_gc_trace_strdict_obj(sp_obj *o, void (*mark_val)(sp_val), void (*mark_obj)(sp_obj *)) {
  if (!o) return;
  switch ((sp_tag)o->tag) {
    case SP_TAG_HAMT_LNODE: {
      sp_hamt_lnode *ln = (sp_hamt_lnode *)o;
      mark_val(ln->key);
      mark_val(ln->val);
      break;
    }
    case SP_TAG_HAMT_INODE: {
      sp_hamt_inode *in = (sp_hamt_inode *)o;
      for (uint32_t i = 0; i < in->count; i++) {
        if (in->children[i]) mark_obj(in->children[i]);
      }
      break;
    }
    case SP_TAG_HAMT_CNODE: {
      sp_hamt_cnode *cn = (sp_hamt_cnode *)o;
      for (uint32_t i = 0; i < cn->count; i++) {
        mark_val(cn->entries[i].key);
        mark_val(cn->entries[i].val);
      }
      break;
    }
    case SP_TAG_IMM_DICT: {
      sp_imm_dict *d = (sp_imm_dict *)o;
      if (d->root) mark_obj(d->root);
      break;
    }
    case SP_TAG_MUT_DICT: {
      sp_mut_dict *m = (sp_mut_dict *)o;
      if (m->meta) mark_obj(&m->meta->hdr);
      if (m->kvs) mark_obj(&m->kvs->hdr);
      break;
    }
    default:
      break;
  }
}

static uint32_t sd_roots_save(void) {
  return g_sd_temp_top;
}

static uint32_t sd_root_push(sp_val v) {
  if (g_sd_temp_top >= SD_MAX_TEMP_ROOTS) {
    return SD_MAX_TEMP_ROOTS;
  }
  uint32_t idx = g_sd_temp_top++;
  g_sd_temp_roots[idx] = v;
  return idx;
}

static void sd_root_set(uint32_t idx, sp_val v) {
  if (idx < g_sd_temp_top) {
    g_sd_temp_roots[idx] = v;
  }
}

static void sd_roots_restore(uint32_t saved) {
  g_sd_temp_top = saved;
}

static sp_str *sd_req_str(sp_val v) {
  if (!sp_has_tag(v, SP_TAG_STR)) {
    sp_raise_err("domain-error", "Expected String key");
  }
  return (sp_str *)sp_as_obj(v);
}

static sp_obj *hamt_mk_leaf(uint32_t h, sp_val k, sp_val v) {
  sp_hamt_lnode *n = (sp_hamt_lnode *)sp_alloc_obj(SP_TAG_HAMT_LNODE, sizeof(sp_hamt_lnode));
  n->hash = h;
  n->key = k;
  n->val = v;
  return &n->hdr;
}

static sp_hamt_inode *hamt_alloc_inode(uint32_t bitmap, uint32_t count) {
  sp_hamt_inode *in = (sp_hamt_inode *)sp_alloc_obj(
    SP_TAG_HAMT_INODE,
    sizeof(sp_hamt_inode) + (size_t)count * sizeof(sp_obj *)
  );
  in->bitmap = bitmap;
  in->count = count;
  return in;
}

static sp_hamt_cnode *hamt_alloc_cnode(uint32_t hash, uint32_t count) {
  sp_hamt_cnode *cn = (sp_hamt_cnode *)sp_alloc_obj(
    SP_TAG_HAMT_CNODE,
    sizeof(sp_hamt_cnode) + (size_t)count * sizeof(sp_kv_entry)
  );
  cn->hash = hash;
  cn->count = count;
  return cn;
}

static bool hamt_get(const sp_obj *node, uint32_t shift, uint32_t h, sp_str *ks, sp_val *out_val) {
  const sp_obj *cur = node;
  uint32_t sh = shift;
  while (cur != NULL) {
    if (cur->tag == (uint8_t)SP_TAG_HAMT_LNODE) {
      const sp_hamt_lnode *ln = (const sp_hamt_lnode *)cur;
      if (ln->hash == h && sp_str_eq_raw((sp_str *)sp_as_obj(ln->key), ks)) {
        if (out_val) *out_val = ln->val;
        return true;
      }
      return false;
    }
    if (cur->tag == (uint8_t)SP_TAG_HAMT_CNODE) {
      const sp_hamt_cnode *cn = (const sp_hamt_cnode *)cur;
      if (cn->hash != h && sh < 30U) return false;
      for (uint32_t i = 0; i < cn->count; i++) {
        if (cn->entries[i].hash == h && sp_str_eq_raw((sp_str *)sp_as_obj(cn->entries[i].key), ks)) {
          if (out_val) *out_val = cn->entries[i].val;
          return true;
        }
      }
      return false;
    }
    const sp_hamt_inode *in = (const sp_hamt_inode *)cur;
    uint32_t bit = 1U << ((h >> sh) & 31U);
    if ((in->bitmap & bit) == 0U) return false;
    uint32_t idx = (uint32_t)__builtin_popcount(in->bitmap & (bit - 1U));
    cur = in->children[idx];
    sh += 5U;
  }
  return false;
}

static sp_obj *hamt_merge_two(uint32_t shift, uint32_t h1, sp_obj *n1, uint32_t h2, sp_obj *n2) {
  if (h1 == h2 || shift >= 30U) {
    const sp_hamt_lnode *l2 = (const sp_hamt_lnode *)n2;
    sp_kv_entry e2 = {l2->hash, 0U, l2->key, l2->val};
    if (n1->tag == (uint8_t)SP_TAG_HAMT_CNODE) {
      const sp_hamt_cnode *c1 = (const sp_hamt_cnode *)n1;
      sp_hamt_cnode *cn = hamt_alloc_cnode(h1, c1->count + 1U);
      __builtin_memcpy(cn->entries, c1->entries, (size_t)c1->count * sizeof(sp_kv_entry));
      cn->entries[c1->count] = e2;
      return &cn->hdr;
    }
    const sp_hamt_lnode *l1 = (const sp_hamt_lnode *)n1;
    sp_hamt_cnode *cn = hamt_alloc_cnode(h1, 2U);
    cn->entries[0] = (sp_kv_entry){l1->hash, 0U, l1->key, l1->val};
    cn->entries[1] = e2;
    return &cn->hdr;
  }
  uint32_t i1 = (h1 >> shift) & 31U;
  uint32_t i2 = (h2 >> shift) & 31U;
  if (i1 == i2) {
    sp_hamt_inode *in = hamt_alloc_inode(1U << i1, 1U);
    in->children[0] = hamt_merge_two(shift + 5U, h1, n1, h2, n2);
    return &in->hdr;
  }
  sp_hamt_inode *in = hamt_alloc_inode((1U << i1) | (1U << i2), 2U);
  if (i1 < i2) {
    in->children[0] = n1;
    in->children[1] = n2;
  } else {
    in->children[0] = n2;
    in->children[1] = n1;
  }
  return &in->hdr;
}

static sp_obj *hamt_set(sp_obj *node, uint32_t shift, uint32_t h, sp_val k, sp_str *ks, sp_val v, int *added) {
  if (node == NULL) {
    *added = 1;
    return hamt_mk_leaf(h, k, v);
  }
  if (node->tag == (uint8_t)SP_TAG_HAMT_LNODE) {
    sp_hamt_lnode *ln = (sp_hamt_lnode *)node;
    if (ln->hash == h && sp_str_eq_raw((sp_str *)sp_as_obj(ln->key), ks)) {
      *added = 0;
      if (ln->val == v) return node;
      return hamt_mk_leaf(h, k, v);
    }
    *added = 1;
    return hamt_merge_two(shift, ln->hash, node, h, hamt_mk_leaf(h, k, v));
  }
  if (node->tag == (uint8_t)SP_TAG_HAMT_CNODE) {
    sp_hamt_cnode *cn = (sp_hamt_cnode *)node;
    if (cn->hash == h || shift >= 30U) {
      for (uint32_t i = 0; i < cn->count; i++) {
        if (cn->entries[i].hash == h && sp_str_eq_raw((sp_str *)sp_as_obj(cn->entries[i].key), ks)) {
          *added = 0;
          if (cn->entries[i].val == v) return node;
          sp_hamt_cnode *nc = hamt_alloc_cnode(cn->hash, cn->count);
          __builtin_memcpy(nc->entries, cn->entries, (size_t)cn->count * sizeof(sp_kv_entry));
          nc->entries[i].val = v;
          return &nc->hdr;
        }
      }
      *added = 1;
      sp_hamt_cnode *nc = hamt_alloc_cnode(cn->hash, cn->count + 1U);
      __builtin_memcpy(nc->entries, cn->entries, (size_t)cn->count * sizeof(sp_kv_entry));
      nc->entries[cn->count] = (sp_kv_entry){h, 0U, k, v};
      return &nc->hdr;
    }
    *added = 1;
    return hamt_merge_two(shift, cn->hash, node, h, hamt_mk_leaf(h, k, v));
  }
  sp_hamt_inode *in = (sp_hamt_inode *)node;
  uint32_t frag = (h >> shift) & 31U;
  uint32_t bit = 1U << frag;
  uint32_t idx = (uint32_t)__builtin_popcount(in->bitmap & (bit - 1U));
  if ((in->bitmap & bit) != 0U) {
    sp_obj *child = in->children[idx];
    sp_obj *next_child = hamt_set(child, shift + 5U, h, k, ks, v, added);
    if (next_child == child) return node;
    sp_hamt_inode *ni = hamt_alloc_inode(in->bitmap, in->count);
    __builtin_memcpy(ni->children, in->children, (size_t)in->count * sizeof(sp_obj *));
    ni->children[idx] = next_child;
    return &ni->hdr;
  }
  *added = 1;
  sp_hamt_inode *ni = hamt_alloc_inode(in->bitmap | bit, in->count + 1U);
  if (idx > 0U) {
    __builtin_memcpy(ni->children, in->children, (size_t)idx * sizeof(sp_obj *));
  }
  ni->children[idx] = hamt_mk_leaf(h, k, v);
  if (idx < in->count) {
    __builtin_memcpy(ni->children + idx + 1U, in->children + idx, (size_t)(in->count - idx) * sizeof(sp_obj *));
  }
  return &ni->hdr;
}

static sp_obj *hamt_remove(sp_obj *node, uint32_t shift, uint32_t h, sp_str *ks, int *removed) {
  if (node == NULL) return NULL;
  if (node->tag == (uint8_t)SP_TAG_HAMT_LNODE) {
    sp_hamt_lnode *ln = (sp_hamt_lnode *)node;
    if (ln->hash == h && sp_str_eq_raw((sp_str *)sp_as_obj(ln->key), ks)) {
      *removed = 1;
      return NULL;
    }
    return node;
  }
  if (node->tag == (uint8_t)SP_TAG_HAMT_CNODE) {
    sp_hamt_cnode *cn = (sp_hamt_cnode *)node;
    if (cn->hash != h && shift < 30U) return node;
    for (uint32_t i = 0; i < cn->count; i++) {
      if (cn->entries[i].hash == h && sp_str_eq_raw((sp_str *)sp_as_obj(cn->entries[i].key), ks)) {
        *removed = 1;
        if (cn->count == 2U) {
          sp_kv_entry rem = cn->entries[i == 0U ? 1U : 0U];
          return hamt_mk_leaf(rem.hash, rem.key, rem.val);
        }
        sp_hamt_cnode *nc = hamt_alloc_cnode(cn->hash, cn->count - 1U);
        if (i > 0U) {
          __builtin_memcpy(nc->entries, cn->entries, (size_t)i * sizeof(sp_kv_entry));
        }
        if (i + 1U < cn->count) {
          __builtin_memcpy(nc->entries + i, cn->entries + i + 1U, (size_t)(cn->count - i - 1U) * sizeof(sp_kv_entry));
        }
        return &nc->hdr;
      }
    }
    return node;
  }
  sp_hamt_inode *in = (sp_hamt_inode *)node;
  uint32_t bit = 1U << ((h >> shift) & 31U);
  if ((in->bitmap & bit) == 0U) return node;
  uint32_t idx = (uint32_t)__builtin_popcount(in->bitmap & (bit - 1U));
  sp_obj *child = in->children[idx];
  sp_obj *next_child = hamt_remove(child, shift + 5U, h, ks, removed);
  if (next_child == child) return node;
  if (next_child == NULL) {
    if (in->count == 1U) return NULL;
    if (in->count == 2U) {
      sp_obj *other = in->children[idx == 0U ? 1U : 0U];
      if (other->tag == (uint8_t)SP_TAG_HAMT_LNODE || other->tag == (uint8_t)SP_TAG_HAMT_CNODE) {
        return other;
      }
    }
    sp_hamt_inode *ni = hamt_alloc_inode(in->bitmap & ~bit, in->count - 1U);
    if (idx > 0U) {
      __builtin_memcpy(ni->children, in->children, (size_t)idx * sizeof(sp_obj *));
    }
    if (idx + 1U < in->count) {
      __builtin_memcpy(ni->children + idx, in->children + idx + 1U, (size_t)(in->count - idx - 1U) * sizeof(sp_obj *));
    }
    return &ni->hdr;
  }
  sp_hamt_inode *ni = hamt_alloc_inode(in->bitmap, in->count);
  __builtin_memcpy(ni->children, in->children, (size_t)in->count * sizeof(sp_obj *));
  ni->children[idx] = next_child;
  return &ni->hdr;
}

static void hamt_collect(const sp_obj *node, sp_kv_entry *out, uint32_t *pos) {
  if (!node) return;
  if (node->tag == (uint8_t)SP_TAG_HAMT_LNODE) {
    const sp_hamt_lnode *ln = (const sp_hamt_lnode *)node;
    out[(*pos)++] = (sp_kv_entry){ln->hash, 0U, ln->key, ln->val};
    return;
  }
  if (node->tag == (uint8_t)SP_TAG_HAMT_CNODE) {
    const sp_hamt_cnode *cn = (const sp_hamt_cnode *)node;
    for (uint32_t i = 0; i < cn->count; i++) {
      out[(*pos)++] = cn->entries[i];
    }
    return;
  }
  const sp_hamt_inode *in = (const sp_hamt_inode *)node;
  for (uint32_t i = 0; i < in->count; i++) {
    hamt_collect(in->children[i], out, pos);
  }
}

static sp_bytes_obj *hamt_collect_entries(const sp_imm_dict *d, uint32_t *out_pos) {
  uint32_t cap = d->size > 0U ? d->size : 1U;
  sp_bytes_obj *buf = sp_alloc_bytes((size_t)cap * sizeof(sp_kv_entry));
  uint32_t pos = 0U;
  hamt_collect(d->root, (sp_kv_entry *)(void *)buf->data, &pos);
  *out_pos = pos;
  return buf;
}

static sp_val sd_wrap_imm(uint32_t size, sp_obj *root) {
  sp_imm_dict *d = (sp_imm_dict *)sp_alloc_obj(SP_TAG_IMM_DICT, sizeof(sp_imm_dict));
  d->size = size;
  d->root = root;
  return SP_PTR_VAL(d);
}

static sp_imm_dict *sd_unwrap_imm(sp_val box) {
  if (!sp_has_tag(box, SP_TAG_IMM_DICT)) {
    sp_raise_err("domain-error", "Expected ImmDict");
  }
  return (sp_imm_dict *)sp_as_obj(box);
}

static sp_mut_dict *mut_create(uint32_t init_cap) {
  uint32_t cap = 16U;
  while (cap < init_cap * 2U && cap < (1U << 29)) {
    cap *= 2U;
  }
  sp_mut_dict *m = (sp_mut_dict *)sp_alloc_obj(SP_TAG_MUT_DICT, sizeof(sp_mut_dict));
  m->size = 0U;
  m->used = 0U;
  m->cap = cap;
  m->meta = sp_alloc_bytes((size_t)cap * sizeof(sp_mut_meta));
  m->kvs = sp_alloc_valvec(2U * cap);
  return m;
}

static void mut_rehash(sp_mut_dict *m, uint32_t new_cap) {
  sp_mut_meta *old_meta = (sp_mut_meta *)(void *)m->meta->data;
  sp_val *old_kvs = m->kvs->elems;
  uint32_t old_cap = m->cap;

  sp_bytes_obj *nmeta_obj = sp_alloc_bytes((size_t)new_cap * sizeof(sp_mut_meta));
  sp_valvec_obj *nkvs_obj = sp_alloc_valvec(2U * new_cap);
  sp_mut_meta *nmeta = (sp_mut_meta *)(void *)nmeta_obj->data;
  sp_val *nkvs = nkvs_obj->elems;

  uint32_t mask = new_cap - 1U;
  for (uint32_t i = 0; i < old_cap; i++) {
    if (old_meta[i].state == 1U) {
      uint32_t idx = old_meta[i].hash & mask;
      while (nmeta[idx].state == 1U) {
        idx = (idx + 1U) & mask;
      }
      nmeta[idx].state = 1U;
      nmeta[idx].hash = old_meta[i].hash;
      nkvs[2U * idx] = old_kvs[2U * i];
      nkvs[2U * idx + 1U] = old_kvs[2U * i + 1U];
    }
  }
  m->meta = nmeta_obj;
  m->kvs = nkvs_obj;
  m->cap = new_cap;
  m->used = m->size;
}

static bool mut_put(sp_mut_dict *m, sp_val k, sp_val v) {
  if ((uint64_t)(m->used + 1U) * 10ULL >= (uint64_t)m->cap * 7ULL) {
    uint32_t next_cap = (m->size * 2U >= m->cap) ? (m->cap * 2U) : m->cap;
    mut_rehash(m, next_cap);
  }
  sp_str *ks = sd_req_str(k);
  uint32_t h = sp_str_hash(ks);
  uint32_t mask = m->cap - 1U;
  uint32_t idx = h & mask;
  int64_t first_tomb = -1;
  sp_mut_meta *meta = (sp_mut_meta *)(void *)m->meta->data;
  sp_val *kvs = m->kvs->elems;

  for (;;) {
    uint32_t st = meta[idx].state;
    if (st == 0U) {
      uint32_t dst = (first_tomb >= 0) ? (uint32_t)first_tomb : idx;
      if (first_tomb < 0) m->used++;
      meta[dst].state = 1U;
      meta[dst].hash = h;
      kvs[2U * dst] = k;
      kvs[2U * dst + 1U] = v;
      m->size++;
      return true;
    }
    if (st == 2U) {
      if (first_tomb < 0) first_tomb = (int64_t)idx;
    } else if (meta[idx].hash == h && sp_str_eq_raw((sp_str *)sp_as_obj(kvs[2U * idx]), ks)) {
      kvs[2U * idx + 1U] = v;
      return false;
    }
    idx = (idx + 1U) & mask;
  }
}

static bool mut_find(const sp_mut_dict *m, sp_str *ks, sp_val *out_val) {
  if (m->size == 0U) return false;
  uint32_t h = sp_str_hash(ks);
  uint32_t mask = m->cap - 1U;
  uint32_t idx = h & mask;
  const sp_mut_meta *meta = (const sp_mut_meta *)(const void *)m->meta->data;
  const sp_val *kvs = m->kvs->elems;

  for (;;) {
    uint32_t st = meta[idx].state;
    if (st == 0U) return false;
    if (st == 1U && meta[idx].hash == h && sp_str_eq_raw((sp_str *)sp_as_obj(kvs[2U * idx]), ks)) {
      if (out_val) *out_val = kvs[2U * idx + 1U];
      return true;
    }
    idx = (idx + 1U) & mask;
  }
}

static void mut_del(sp_mut_dict *m, sp_str *ks) {
  if (m->size == 0U) return;
  uint32_t h = sp_str_hash(ks);
  uint32_t mask = m->cap - 1U;
  uint32_t idx = h & mask;
  sp_mut_meta *meta = (sp_mut_meta *)(void *)m->meta->data;
  sp_val *kvs = m->kvs->elems;

  for (;;) {
    uint32_t st = meta[idx].state;
    if (st == 0U) return;
    if (st == 1U && meta[idx].hash == h && sp_str_eq_raw((sp_str *)sp_as_obj(kvs[2U * idx]), ks)) {
      meta[idx].state = 2U;
      kvs[2U * idx] = SP_UNINIT;
      kvs[2U * idx + 1U] = SP_UNINIT;
      m->size--;
      return;
    }
    idx = (idx + 1U) & mask;
  }
}

static sp_mut_dict *sd_unwrap_mut(sp_val box) {
  if (!sp_has_tag(box, SP_TAG_MUT_DICT)) {
    sp_raise_err("domain-error", "Expected MutDict");
  }
  return (sp_mut_dict *)sp_as_obj(box);
}

static sp_valvec_obj *sd_unroll_list(sp_val lst, uint32_t *out_n) {
  uint32_t cap = 16U;
  uint32_t n = 0U;
  sp_valvec_obj *vv = sp_alloc_valvec(cap);
  sp_val cur = lst;
  while (sp_has_tag(cur, SP_TAG_ADT)) {
    sp_adt *a = (sp_adt *)sp_as_obj(cur);
    if (a->is_singleton || a->nargs != 2) break;
    if (n >= cap) {
      uint32_t ncap = cap * 2U;
      sp_valvec_obj *nvv = sp_alloc_valvec(ncap);
      __builtin_memcpy(nvv->elems, vv->elems, (size_t)n * sizeof(sp_val));
      vv = nvv;
      cap = ncap;
    }
    vv->elems[n++] = a->fields[0];
    cur = a->fields[1];
  }
  *out_n = n;
  return vv;
}

static sp_val sd_empty_imm_singleton(void) {
  if (g_empty_imm_dict == SP_UNINIT) {
    g_empty_imm_dict = sd_wrap_imm(0U, NULL);
  }
  return g_empty_imm_dict;
}

static sp_val sd_build_imm_pairs(uint32_t n, const sp_val *pairs) {
  if (n == 0U) return sd_empty_imm_singleton();
  sp_obj *root = NULL;
  uint32_t size = 0U;
  for (uint32_t i = 0; i < n; i++) {
    if (!sp_has_tag(pairs[i], SP_TAG_TUPLE)) {
      sp_raise_err("domain-error", "Expected Tuple pair");
    }
    sp_tuple *t = (sp_tuple *)sp_as_obj(pairs[i]);
    if (t->len < 2) {
      sp_raise_err("domain-error", "Expected 2-Tuple pair");
    }
    sp_str *ks = sd_req_str(t->elems[0]);
    int added = 0;
    root = hamt_set(root, 0U, sp_str_hash(ks), t->elems[0], ks, t->elems[1], &added);
    if (!added) {
      sp_raise_user(sp_prim_str_append(sp_str_cstr("Creating immutable string dict with duplicate key "), t->elems[0]));
    }
    size++;
  }
  return sd_wrap_imm(size, root);
}

static sp_val sd_build_mut_pairs(uint32_t n, const sp_val *pairs) {
  sp_mut_dict *m = mut_create(n);
  for (uint32_t i = 0; i < n; i++) {
    if (!sp_has_tag(pairs[i], SP_TAG_TUPLE)) {
      sp_raise_err("domain-error", "Expected Tuple pair");
    }
    sp_tuple *t = (sp_tuple *)sp_as_obj(pairs[i]);
    if (t->len < 2) {
      sp_raise_err("domain-error", "Expected 2-Tuple pair");
    }
    if (!mut_put(m, t->elems[0], t->elems[1])) {
      sp_raise_user(sp_prim_str_append(sp_str_cstr("Creating mutable string dict with duplicate key "), t->elems[0]));
    }
  }
  return SP_PTR_VAL(m);
}

static sp_array *sd_req_array(sp_val v) {
  if (!sp_has_tag(v, SP_TAG_ARRAY)) {
    sp_raise_err("domain-error", "Expected RawArray");
  }
  return (sp_array *)sp_as_obj(v);
}

SP_EXPORT("sp_ffi_sdict_imm_empty") sp_val sp_ffi_sdict_imm_empty(sp_closure *self) {
  (void)self;
  return sd_empty_imm_singleton();
}

SP_EXPORT("sp_ffi_sdict_imm_from_raw_pairs") sp_val sp_ffi_sdict_imm_from_raw_pairs(sp_closure *self, sp_val pairs) {
  (void)self;
  sp_array *a = sd_req_array(pairs);
  return sd_build_imm_pairs(a->len, a->data ? a->data->elems : NULL);
}

SP_EXPORT("sp_ffi_sdict_imm_from_list_pairs") sp_val sp_ffi_sdict_imm_from_list_pairs(sp_closure *self, sp_val pairs) {
  (void)self;
  uint32_t n = 0U;
  sp_valvec_obj *vv = sd_unroll_list(pairs, &n);
  return sd_build_imm_pairs(n, vv->elems);
}

SP_EXPORT("sp_ffi_sdict_imm_from_keys_val") sp_val sp_ffi_sdict_imm_from_keys_val(sp_closure *self, sp_val keys, sp_val val) {
  (void)self;
  uint32_t n = 0U;
  sp_valvec_obj *vv = sd_unroll_list(keys, &n);
  if (n == 0U) {
    return sd_empty_imm_singleton();
  }
  sp_obj *root = NULL;
  uint32_t size = 0U;
  for (uint32_t i = 0; i < n; i++) {
    sp_str *ks = sd_req_str(vv->elems[i]);
    int added = 0;
    root = hamt_set(root, 0U, sp_str_hash(ks), vv->elems[i], ks, val, &added);
    if (added) size++;
  }
  return sd_wrap_imm(size, root);
}

SP_EXPORT("sp_ffi_sdict_imm_get") sp_val sp_ffi_sdict_imm_get(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  sp_str *ks = sd_req_str(key);
  sp_val out = SP_UNINIT;
  return hamt_get(d->root, 0U, sp_str_hash(ks), ks, &out) ? sp_rt_option_some(out) : sp_rt_option_none();
}

SP_EXPORT("sp_ffi_sdict_imm_get_value") sp_val sp_ffi_sdict_imm_get_value(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  sp_str *ks = sd_req_str(key);
  sp_val out = SP_UNINIT;
  if (hamt_get(d->root, 0U, sp_str_hash(ks), ks, &out)) return out;
  sp_val m1 = sp_prim_str_append(sp_str_cstr("Key "), key);
  sp_raise_user(sp_prim_str_append(m1, sp_str_cstr(" not found in dictionary")));
}

SP_EXPORT("sp_ffi_sdict_imm_has_key") sp_val sp_ffi_sdict_imm_has_key(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  sp_str *ks = sd_req_str(key);
  return SP_BOOL(hamt_get(d->root, 0U, sp_str_hash(ks), ks, NULL));
}

SP_EXPORT("sp_ffi_sdict_imm_count") sp_val sp_ffi_sdict_imm_count(sp_closure *self, sp_val box) {
  (void)self;
  return sp_exact_i64((int64_t)sd_unwrap_imm(box)->size);
}

SP_EXPORT("sp_ffi_sdict_imm_set") sp_val sp_ffi_sdict_imm_set(sp_closure *self, sp_val box, sp_val key, sp_val val) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  sp_str *ks = sd_req_str(key);
  int added = 0;
  sp_obj *next = hamt_set(d->root, 0U, sp_str_hash(ks), key, ks, val, &added);
  if (next == d->root) return box;
  return sd_wrap_imm(d->size + (uint32_t)added, next);
}

SP_EXPORT("sp_ffi_sdict_imm_remove") sp_val sp_ffi_sdict_imm_remove(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  sp_str *ks = sd_req_str(key);
  int removed = 0;
  sp_obj *next = hamt_remove(d->root, 0U, sp_str_hash(ks), ks, &removed);
  if (!removed) return box;
  if (d->size == 1U) return sd_empty_imm_singleton();
  return sd_wrap_imm(d->size - 1U, next);
}

SP_EXPORT("sp_ffi_sdict_imm_merge_imm") sp_val sp_ffi_sdict_imm_merge_imm(sp_closure *self, sp_val b1, sp_val b2) {
  (void)self;
  sp_imm_dict *d1 = sd_unwrap_imm(b1);
  sp_imm_dict *d2 = sd_unwrap_imm(b2);
  if (d2->size == 0U) return b1;
  if (d1->size == 0U) return b2;
  uint32_t pos = 0U;
  sp_bytes_obj *ebuf = hamt_collect_entries(d2, &pos);
  const sp_kv_entry *es = (const sp_kv_entry *)(const void *)ebuf->data;
  sp_obj *root = d1->root;
  uint32_t size = d1->size;
  for (uint32_t i = 0; i < pos; i++) {
    int added = 0;
    root = hamt_set(root, 0U, es[i].hash, es[i].key, (sp_str *)sp_as_obj(es[i].key), es[i].val, &added);
    size += (uint32_t)added;
  }
  return sd_wrap_imm(size, root);
}

SP_EXPORT("sp_ffi_sdict_imm_merge_mut") sp_val sp_ffi_sdict_imm_merge_mut(sp_closure *self, sp_val b1, sp_val b2) {
  (void)self;
  sp_imm_dict *d1 = sd_unwrap_imm(b1);
  sp_mut_dict *m2 = sd_unwrap_mut(b2);
  if (m2->size == 0U) return b1;
  sp_obj *root = d1->root;
  uint32_t size = d1->size;
  const sp_mut_meta *meta = (const sp_mut_meta *)(const void *)m2->meta->data;
  const sp_val *kvs = m2->kvs->elems;
  for (uint32_t i = 0; i < m2->cap; i++) {
    if (meta[i].state == 1U) {
      int added = 0;
      sp_val k = kvs[2U * i];
      sp_val v = kvs[2U * i + 1U];
      root = hamt_set(root, 0U, meta[i].hash, k, (sp_str *)sp_as_obj(k), v, &added);
      size += (uint32_t)added;
    }
  }
  return sd_wrap_imm(size, root);
}

SP_EXPORT("sp_ffi_sdict_imm_keys_raw") sp_val sp_ffi_sdict_imm_keys_raw(sp_closure *self, sp_val box) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  uint32_t pos = 0U;
  sp_bytes_obj *ebuf = hamt_collect_entries(d, &pos);
  const sp_kv_entry *es = (const sp_kv_entry *)(const void *)ebuf->data;
  sp_valvec_obj *keys = sp_alloc_valvec(pos > 0U ? pos : 1U);
  for (uint32_t i = 0; i < pos; i++) {
    keys->elems[i] = es[i].key;
  }
  return sp_mk_raw_array(pos, keys->elems);
}

SP_EXPORT("sp_ffi_sdict_imm_keys_list") sp_val sp_ffi_sdict_imm_keys_list(sp_closure *self, sp_val box) {
  sp_array *a = (sp_array *)sp_as_obj(sp_ffi_sdict_imm_keys_raw(self, box));
  return sp_rt_list_from_array(a->len, a->data ? a->data->elems : NULL);
}

SP_EXPORT("sp_ffi_sdict_imm_items") sp_val sp_ffi_sdict_imm_items(sp_closure *self, sp_val box) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  uint32_t pos = 0U;
  sp_bytes_obj *ebuf = hamt_collect_entries(d, &pos);
  const sp_kv_entry *es = (const sp_kv_entry *)(const void *)ebuf->data;
  sp_valvec_obj *tups = sp_alloc_valvec(pos > 0U ? pos : 1U);
  for (uint32_t i = 0; i < pos; i++) {
    sp_val pair[2] = {es[i].key, es[i].val};
    tups->elems[i] = sp_mk_tuple(2, pair);
  }
  return sp_rt_list_from_array(pos, tups->elems);
}

SP_EXPORT("sp_ffi_sdict_imm_to_mut") sp_val sp_ffi_sdict_imm_to_mut(sp_closure *self, sp_val box) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  sp_mut_dict *m = mut_create(d->size);
  uint32_t pos = 0U;
  sp_bytes_obj *ebuf = hamt_collect_entries(d, &pos);
  const sp_kv_entry *es = (const sp_kv_entry *)(const void *)ebuf->data;
  for (uint32_t i = 0; i < pos; i++) {
    mut_put(m, es[i].key, es[i].val);
  }
  return SP_PTR_VAL(m);
}

SP_EXPORT("sp_ffi_sdict_imm_same_keys") sp_val sp_ffi_sdict_imm_same_keys(sp_closure *self, sp_val b1, sp_val b2) {
  (void)self;
  sp_imm_dict *d1 = sd_unwrap_imm(b1);
  sp_imm_dict *d2 = sd_unwrap_imm(b2);
  if (d1->size != d2->size) return SP_FALSE;
  if (d1->root == d2->root) return SP_TRUE;
  uint32_t pos = 0U;
  sp_bytes_obj *ebuf = hamt_collect_entries(d1, &pos);
  const sp_kv_entry *es = (const sp_kv_entry *)(const void *)ebuf->data;
  for (uint32_t i = 0; i < pos; i++) {
    if (!hamt_get(d2->root, 0U, es[i].hash, (sp_str *)sp_as_obj(es[i].key), NULL)) {
      return SP_FALSE;
    }
  }
  return SP_TRUE;
}

SP_EXPORT("sp_ffi_sdict_imm_each") sp_val sp_ffi_sdict_imm_each(sp_closure *self, sp_val box, sp_val fn) {
  (void)self;
  sp_imm_dict *d = sd_unwrap_imm(box);
  uint32_t pos = 0U;
  sp_bytes_obj *ebuf = hamt_collect_entries(d, &pos);
  const sp_kv_entry *es = (const sp_kv_entry *)(const void *)ebuf->data;
  sp_valvec_obj *tups = sp_alloc_valvec(pos > 0U ? pos : 1U);
  for (uint32_t i = 0; i < pos; i++) {
    sp_val pair[2] = {es[i].key, es[i].val};
    tups->elems[i] = sp_mk_tuple(2, pair);
  }
  uint32_t saved = sd_roots_save();
  sd_root_push(fn);
  sd_root_push(SP_PTR_VAL(tups));
  for (uint32_t i = 0; i < pos; i++) {
    sp_call1(fn, tups->elems[i]);
  }
  sd_roots_restore(saved);
  return SP_NOTHING;
}

SP_EXPORT("sp_ffi_sdict_imm_each_key") sp_val sp_ffi_sdict_imm_each_key(sp_closure *self, sp_val box, sp_val fn) {
  sp_val kval = sp_ffi_sdict_imm_keys_raw(self, box);
  sp_array *keys = (sp_array *)sp_as_obj(kval);
  uint32_t saved = sd_roots_save();
  sd_root_push(fn);
  sd_root_push(kval);
  for (uint32_t i = 0; i < keys->len; i++) {
    sp_call1(fn, keys->data->elems[i]);
  }
  sd_roots_restore(saved);
  return SP_NOTHING;
}

SP_EXPORT("sp_ffi_sdict_imm_map_keys") sp_val sp_ffi_sdict_imm_map_keys(sp_closure *self, sp_val box, sp_val fn) {
  sp_val kval = sp_ffi_sdict_imm_keys_raw(self, box);
  sp_array *keys = (sp_array *)sp_as_obj(kval);
  sp_valvec_obj *out = sp_alloc_valvec(keys->len > 0U ? keys->len : 1U);
  uint32_t saved = sd_roots_save();
  sd_root_push(fn);
  sd_root_push(kval);
  sd_root_push(SP_PTR_VAL(out));
  for (uint32_t i = 0; i < keys->len; i++) {
    out->elems[i] = sp_call1(fn, keys->data->elems[i]);
  }
  sd_roots_restore(saved);
  return sp_rt_list_from_array(keys->len, out->elems);
}

SP_EXPORT("sp_ffi_sdict_imm_fold_keys_method") sp_val sp_ffi_sdict_imm_fold_keys_method(sp_closure *self, sp_val box, sp_val fn, sp_val init) {
  sp_val kval = sp_ffi_sdict_imm_keys_raw(self, box);
  sp_array *keys = (sp_array *)sp_as_obj(kval);
  sp_val acc = init;
  uint32_t saved = sd_roots_save();
  sd_root_push(fn);
  sd_root_push(kval);
  uint32_t acc_slot = sd_root_push(acc);
  for (uint32_t i = 0; i < keys->len; i++) {
    acc = sp_call2(fn, keys->data->elems[i], acc);
    sd_root_set(acc_slot, acc);
  }
  sd_roots_restore(saved);
  return acc;
}

SP_EXPORT("sp_ffi_sdict_mut_empty") sp_val sp_ffi_sdict_mut_empty(sp_closure *self) {
  (void)self;
  return SP_PTR_VAL(mut_create(8U));
}

SP_EXPORT("sp_ffi_sdict_mut_from_raw_pairs") sp_val sp_ffi_sdict_mut_from_raw_pairs(sp_closure *self, sp_val pairs) {
  (void)self;
  sp_array *a = sd_req_array(pairs);
  return sd_build_mut_pairs(a->len, a->data ? a->data->elems : NULL);
}

SP_EXPORT("sp_ffi_sdict_mut_from_list_pairs") sp_val sp_ffi_sdict_mut_from_list_pairs(sp_closure *self, sp_val pairs) {
  (void)self;
  uint32_t n = 0U;
  sp_valvec_obj *vv = sd_unroll_list(pairs, &n);
  return sd_build_mut_pairs(n, vv->elems);
}

SP_EXPORT("sp_ffi_sdict_mut_get") sp_val sp_ffi_sdict_mut_get(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  sp_val out = SP_UNINIT;
  return mut_find(sd_unwrap_mut(box), sd_req_str(key), &out) ? sp_rt_option_some(out) : sp_rt_option_none();
}

SP_EXPORT("sp_ffi_sdict_mut_get_value") sp_val sp_ffi_sdict_mut_get_value(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  sp_val out = SP_UNINIT;
  if (mut_find(sd_unwrap_mut(box), sd_req_str(key), &out)) return out;
  sp_val m1 = sp_prim_str_append(sp_str_cstr("Key "), key);
  sp_raise_user(sp_prim_str_append(m1, sp_str_cstr(" not found in dictionary")));
}

SP_EXPORT("sp_ffi_sdict_mut_has_key") sp_val sp_ffi_sdict_mut_has_key(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  return SP_BOOL(mut_find(sd_unwrap_mut(box), sd_req_str(key), NULL));
}

SP_EXPORT("sp_ffi_sdict_mut_count") sp_val sp_ffi_sdict_mut_count(sp_closure *self, sp_val box) {
  (void)self;
  return sp_exact_i64((int64_t)sd_unwrap_mut(box)->size);
}

SP_EXPORT("sp_ffi_sdict_mut_set") sp_val sp_ffi_sdict_mut_set(sp_closure *self, sp_val box, sp_val key, sp_val val) {
  (void)self;
  mut_put(sd_unwrap_mut(box), key, val);
  return SP_NOTHING;
}

SP_EXPORT("sp_ffi_sdict_mut_remove") sp_val sp_ffi_sdict_mut_remove(sp_closure *self, sp_val box, sp_val key) {
  (void)self;
  mut_del(sd_unwrap_mut(box), sd_req_str(key));
  return SP_NOTHING;
}

SP_EXPORT("sp_ffi_sdict_mut_merge_mut") sp_val sp_ffi_sdict_mut_merge_mut(sp_closure *self, sp_val b1, sp_val b2) {
  (void)self;
  sp_mut_dict *m1 = sd_unwrap_mut(b1);
  sp_mut_dict *m2 = sd_unwrap_mut(b2);
  if (m1 == m2) return SP_NOTHING;
  const sp_mut_meta *meta = (const sp_mut_meta *)(const void *)m2->meta->data;
  const sp_val *kvs = m2->kvs->elems;
  for (uint32_t i = 0; i < m2->cap; i++) {
    if (meta[i].state == 1U) {
      mut_put(m1, kvs[2U * i], kvs[2U * i + 1U]);
    }
  }
  return SP_NOTHING;
}

SP_EXPORT("sp_ffi_sdict_mut_merge_imm") sp_val sp_ffi_sdict_mut_merge_imm(sp_closure *self, sp_val b1, sp_val b2) {
  (void)self;
  sp_mut_dict *m1 = sd_unwrap_mut(b1);
  sp_imm_dict *d2 = sd_unwrap_imm(b2);
  uint32_t pos = 0U;
  sp_bytes_obj *ebuf = hamt_collect_entries(d2, &pos);
  const sp_kv_entry *es = (const sp_kv_entry *)(const void *)ebuf->data;
  for (uint32_t i = 0; i < pos; i++) {
    mut_put(m1, es[i].key, es[i].val);
  }
  return SP_NOTHING;
}

SP_EXPORT("sp_ffi_sdict_mut_clone") sp_val sp_ffi_sdict_mut_clone(sp_closure *self, sp_val box) {
  (void)self;
  sp_mut_dict *m = sd_unwrap_mut(box);
  sp_mut_dict *cp = mut_create(m->size);
  const sp_mut_meta *meta = (const sp_mut_meta *)(const void *)m->meta->data;
  const sp_val *kvs = m->kvs->elems;
  for (uint32_t i = 0; i < m->cap; i++) {
    if (meta[i].state == 1U) {
      mut_put(cp, kvs[2U * i], kvs[2U * i + 1U]);
    }
  }
  return SP_PTR_VAL(cp);
}

SP_EXPORT("sp_ffi_sdict_mut_to_imm") sp_val sp_ffi_sdict_mut_to_imm(sp_closure *self, sp_val box) {
  (void)self;
  sp_mut_dict *m = sd_unwrap_mut(box);
  if (m->size == 0U) return sd_empty_imm_singleton();
  sp_obj *root = NULL;
  uint32_t size = 0U;
  const sp_mut_meta *meta = (const sp_mut_meta *)(const void *)m->meta->data;
  const sp_val *kvs = m->kvs->elems;
  for (uint32_t i = 0; i < m->cap; i++) {
    if (meta[i].state == 1U) {
      int added = 0;
      sp_val k = kvs[2U * i];
      sp_val v = kvs[2U * i + 1U];
      root = hamt_set(root, 0U, meta[i].hash, k, (sp_str *)sp_as_obj(k), v, &added);
      size += (uint32_t)added;
    }
  }
  return sd_wrap_imm(size, root);
}

SP_EXPORT("sp_ffi_sdict_mut_keys_raw") sp_val sp_ffi_sdict_mut_keys_raw(sp_closure *self, sp_val box) {
  (void)self;
  sp_mut_dict *m = sd_unwrap_mut(box);
  sp_valvec_obj *keys = sp_alloc_valvec(m->size > 0U ? m->size : 1U);
  uint32_t pos = 0U;
  const sp_mut_meta *meta = (const sp_mut_meta *)(const void *)m->meta->data;
  const sp_val *kvs = m->kvs->elems;
  for (uint32_t i = 0; i < m->cap; i++) {
    if (meta[i].state == 1U) {
      keys->elems[pos++] = kvs[2U * i];
    }
  }
  return sp_mk_raw_array(pos, keys->elems);
}

SP_EXPORT("sp_ffi_sdict_mut_keys_list") sp_val sp_ffi_sdict_mut_keys_list(sp_closure *self, sp_val box) {
  sp_array *a = (sp_array *)sp_as_obj(sp_ffi_sdict_mut_keys_raw(self, box));
  return sp_rt_list_from_array(a->len, a->data ? a->data->elems : NULL);
}

SP_EXPORT("sp_ffi_sdict_mut_items") sp_val sp_ffi_sdict_mut_items(sp_closure *self, sp_val box) {
  (void)self;
  sp_mut_dict *m = sd_unwrap_mut(box);
  sp_valvec_obj *tups = sp_alloc_valvec(m->size > 0U ? m->size : 1U);
  uint32_t pos = 0U;
  const sp_mut_meta *meta = (const sp_mut_meta *)(const void *)m->meta->data;
  const sp_val *kvs = m->kvs->elems;
  for (uint32_t i = 0; i < m->cap; i++) {
    if (meta[i].state == 1U) {
      sp_val pair[2] = {kvs[2U * i], kvs[2U * i + 1U]};
      tups->elems[pos++] = sp_mk_tuple(2, pair);
    }
  }
  return sp_rt_list_from_array(pos, tups->elems);
}

SP_EXPORT("sp_ffi_sdict_mut_same_keys") sp_val sp_ffi_sdict_mut_same_keys(sp_closure *self, sp_val b1, sp_val b2) {
  (void)self;
  sp_mut_dict *m1 = sd_unwrap_mut(b1);
  sp_mut_dict *m2 = sd_unwrap_mut(b2);
  if (m1->size != m2->size) return SP_FALSE;
  if (m1 == m2) return SP_TRUE;
  const sp_mut_meta *meta = (const sp_mut_meta *)(const void *)m1->meta->data;
  const sp_val *kvs = m1->kvs->elems;
  for (uint32_t i = 0; i < m1->cap; i++) {
    if (meta[i].state == 1U && !mut_find(m2, (sp_str *)sp_as_obj(kvs[2U * i]), NULL)) {
      return SP_FALSE;
    }
  }
  return SP_TRUE;
}

SP_EXPORT("sp_ffi_sdict_mut_each") sp_val sp_ffi_sdict_mut_each(sp_closure *self, sp_val box, sp_val fn) {
  (void)self;
  sp_mut_dict *m = sd_unwrap_mut(box);
  sp_valvec_obj *pairs = sp_alloc_valvec(m->size > 0U ? m->size : 1U);
  uint32_t pos = 0U;
  const sp_mut_meta *meta = (const sp_mut_meta *)(const void *)m->meta->data;
  const sp_val *kvs = m->kvs->elems;
  for (uint32_t i = 0; i < m->cap; i++) {
    if (meta[i].state == 1U) {
      sp_val p[2] = {kvs[2U * i], kvs[2U * i + 1U]};
      pairs->elems[pos++] = sp_mk_tuple(2, p);
    }
  }
  uint32_t saved = sd_roots_save();
  sd_root_push(fn);
  sd_root_push(SP_PTR_VAL(pairs));
  for (uint32_t i = 0; i < pos; i++) {
    sp_call1(fn, pairs->elems[i]);
  }
  sd_roots_restore(saved);
  return SP_NOTHING;
}

SP_EXPORT("sp_ffi_sdict_mut_each_key") sp_val sp_ffi_sdict_mut_each_key(sp_closure *self, sp_val box, sp_val fn) {
  sp_val kval = sp_ffi_sdict_mut_keys_raw(self, box);
  sp_array *keys = (sp_array *)sp_as_obj(kval);
  uint32_t saved = sd_roots_save();
  sd_root_push(fn);
  sd_root_push(kval);
  for (uint32_t i = 0; i < keys->len; i++) {
    sp_call1(fn, keys->data->elems[i]);
  }
  sd_roots_restore(saved);
  return SP_NOTHING;
}

SP_EXPORT("sp_ffi_sdict_mut_map_keys") sp_val sp_ffi_sdict_mut_map_keys(sp_closure *self, sp_val box, sp_val fn) {
  sp_val kval = sp_ffi_sdict_mut_keys_raw(self, box);
  sp_array *keys = (sp_array *)sp_as_obj(kval);
  sp_valvec_obj *out = sp_alloc_valvec(keys->len > 0U ? keys->len : 1U);
  uint32_t saved = sd_roots_save();
  sd_root_push(fn);
  sd_root_push(kval);
  sd_root_push(SP_PTR_VAL(out));
  for (uint32_t i = 0; i < keys->len; i++) {
    out->elems[i] = sp_call1(fn, keys->data->elems[i]);
  }
  sd_roots_restore(saved);
  return sp_rt_list_from_array(keys->len, out->elems);
}

SP_EXPORT("sp_ffi_sdict_mut_fold_keys_method") sp_val sp_ffi_sdict_mut_fold_keys_method(sp_closure *self, sp_val box, sp_val fn, sp_val init) {
  sp_val kval = sp_ffi_sdict_mut_keys_raw(self, box);
  sp_array *keys = (sp_array *)sp_as_obj(kval);
  sp_val acc = init;
  uint32_t saved = sd_roots_save();
  sd_root_push(fn);
  sd_root_push(kval);
  uint32_t acc_slot = sd_root_push(acc);
  for (uint32_t i = 0; i < keys->len; i++) {
    acc = sp_call2(fn, keys->data->elems[i], acc);
    sd_root_set(acc_slot, acc);
  }
  sd_roots_restore(saved);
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
  out->delim_len = 1U;
  out->quote_ch = '"';
  out->escape_ch = '"';
  out->comment_ch = -1;
  out->ltrim = false;
  out->rtrim = false;
  out->ignore_empty = false;
  out->skip_rows = 0U;
  out->max_rows = 0U;
  out->has_max_rows = false;
  if (!sp_has_tag(raw_opts, SP_TAG_RECORD)) return;

  sp_val v = SP_UNINIT;
  if (sp_record_lookup(raw_opts, "delimiter", &v) && sp_has_tag(v, SP_TAG_STR)) {
    size_t dl = 0U;
    const char *db = sp_str_bytes(v, &dl);
    if (dl > 0U) {
      out->delim = db;
      out->delim_len = dl;
    }
  }
  if (sp_record_lookup(raw_opts, "quote", &v)) {
    if (v == SP_FALSE || v == SP_NOTHING) {
      out->quote_ch = -1;
    } else if (sp_has_tag(v, SP_TAG_STR)) {
      size_t ql = 0U;
      const char *qb = sp_str_bytes(v, &ql);
      out->quote_ch = ql > 0U ? (int)(unsigned char)qb[0] : -1;
    }
  }
  out->escape_ch = out->quote_ch;
  if (sp_record_lookup(raw_opts, "escape", &v)) {
    if (v == SP_FALSE || v == SP_NOTHING) {
      out->escape_ch = -1;
    } else if (sp_has_tag(v, SP_TAG_STR)) {
      size_t el = 0U;
      const char *eb = sp_str_bytes(v, &el);
      out->escape_ch = el > 0U ? (int)(unsigned char)eb[0] : -1;
    }
  }
  bool trim_all = (sp_record_lookup(raw_opts, "trim", &v) && v == SP_TRUE);
  out->ltrim = trim_all || (sp_record_lookup(raw_opts, "ltrim", &v) && v == SP_TRUE);
  out->rtrim = trim_all || (sp_record_lookup(raw_opts, "rtrim", &v) && v == SP_TRUE);
  if ((sp_record_lookup(raw_opts, "ignoreEmpty", &v) || sp_record_lookup(raw_opts, "ignore-empty", &v)) && v == SP_TRUE) {
    out->ignore_empty = true;
  }
  if (sp_record_lookup(raw_opts, "comment", &v) && sp_has_tag(v, SP_TAG_STR)) {
    size_t cl = 0U;
    const char *cb = sp_str_bytes(v, &cl);
    if (cl > 0U) out->comment_ch = (int)(unsigned char)cb[0];
  }
  if (sp_record_lookup(raw_opts, "skipRows", &v) || sp_record_lookup(raw_opts, "skip-rows", &v) ||
      sp_record_lookup(raw_opts, "skipLines", &v) || sp_record_lookup(raw_opts, "skip-lines", &v)) {
    if (sp_is_num_val(v)) {
      double d = sp_num_to_double(v);
      if (d > 0.0) out->skip_rows = (size_t)d;
    }
  }
  if (sp_record_lookup(raw_opts, "maxRows", &v) || sp_record_lookup(raw_opts, "max-rows", &v)) {
    if (sp_is_num_val(v)) {
      double d = sp_num_to_double(v);
      if (d > 0.0) {
        out->has_max_rows = true;
        out->max_rows = (size_t)d;
      }
    }
  }
}

static bool csv_match_delim(const char *s, size_t n, size_t pos, const sp_csv_opts *o) {
  return pos + o->delim_len <= n && __builtin_memcmp(s + pos, o->delim, o->delim_len) == 0;
}

static sp_val csv_make_trimmed(const char *src, size_t len, bool ltrim, bool rtrim) {
  size_t lo = 0U;
  size_t hi = len;
  if (ltrim) {
    while (lo < hi && (src[lo] == ' ' || src[lo] == '\t')) lo++;
  }
  if (rtrim) {
    while (hi > lo && (src[hi - 1U] == ' ' || src[hi - 1U] == '\t')) hi--;
  }
  return sp_str_lit(src + lo, (uint32_t)(hi - lo));
}

SP_EXPORT("sp_ffi_csv_parse_string") sp_val sp_ffi_csv_parse_string(sp_closure *self, sp_val str, sp_val raw_opts) {
  (void)self;
  size_t n = 0U;
  const char *s = sp_str_bytes(str, &n);
  if (n == 0U) return sp_mk_raw_array(0U, NULL);
  size_t i = 0U;
  if (n >= 3U && (unsigned char)s[0] == 0xEFU && (unsigned char)s[1] == 0xBBU && (unsigned char)s[2] == 0xBFU) {
    i = 3U;
  }
  if (i >= n) return sp_mk_raw_array(0U, NULL);

  sp_csv_opts opts;
  csv_extract_opts(raw_opts, &opts);

  uint32_t rows_cap = 16U;
  uint32_t nrows = 0U;
  size_t seen_rows = 0U;
  sp_valvec_obj *rows = sp_alloc_valvec(rows_cap);

  while (i < n) {
    if (opts.comment_ch >= 0 && (unsigned char)s[i] == (unsigned char)opts.comment_ch) {
      while (i < n) {
        if (s[i] == '\n') {
          i++;
          break;
        }
        if (s[i] == '\r') {
          i += (i + 1U < n && s[i + 1U] == '\n') ? 2U : 1U;
          break;
        }
        i++;
      }
      continue;
    }

    uint32_t row_cap = 8U;
    uint32_t ncols = 0U;
    sp_valvec_obj *cells = sp_alloc_valvec(row_cap);

    for (;;) {
      if (opts.ltrim) {
        while (i < n && (s[i] == ' ' || s[i] == '\t') && !csv_match_delim(s, n, i, &opts)) i++;
      }
      sp_val cell_val = SP_UNINIT;
      if (opts.quote_ch >= 0 && i < n && (unsigned char)s[i] == (unsigned char)opts.quote_ch) {
        i++;
        size_t fcap = 32U;
        size_t flen = 0U;
        sp_bytes_obj *fbuf = sp_alloc_bytes(fcap);
        bool closed = false;
        while (i < n) {
          unsigned char ch = (unsigned char)s[i];
          if (opts.escape_ch >= 0 && opts.escape_ch != opts.quote_ch && ch == (unsigned char)opts.escape_ch && i + 1U < n) {
            char esc = s[i + 1U];
            char out_c = (esc == 'n') ? '\n' : ((esc == 'r') ? '\r' : ((esc == 't') ? '\t' : esc));
            if (flen + 1U >= fcap) {
              size_t nfcap = fcap * 2U;
              sp_bytes_obj *nf = sp_alloc_bytes(nfcap);
              __builtin_memcpy(nf->data, fbuf->data, flen);
              fbuf = nf;
              fcap = nfcap;
            }
            fbuf->data[flen++] = (uint8_t)out_c;
            i += 2U;
            continue;
          }
          if (ch == (unsigned char)opts.quote_ch) {
            if (opts.escape_ch == opts.quote_ch && i + 1U < n && (unsigned char)s[i + 1U] == (unsigned char)opts.quote_ch) {
              if (flen + 1U >= fcap) {
                size_t nfcap = fcap * 2U;
                sp_bytes_obj *nf = sp_alloc_bytes(nfcap);
                __builtin_memcpy(nf->data, fbuf->data, flen);
                fbuf = nf;
                fcap = nfcap;
              }
              fbuf->data[flen++] = ch;
              i += 2U;
              continue;
            }
            i++;
            closed = true;
            break;
          }
          if (flen + 1U >= fcap) {
            size_t nfcap = fcap * 2U;
            sp_bytes_obj *nf = sp_alloc_bytes(nfcap);
            __builtin_memcpy(nf->data, fbuf->data, flen);
            fbuf = nf;
            fcap = nfcap;
          }
          fbuf->data[flen++] = ch;
          i++;
        }
        if (!closed) {
          sp_raise_user(sp_str_cstr("Error reading CSV: unterminated quoted field"));
        }
        while (i < n) {
          if (csv_match_delim(s, n, i, &opts) || s[i] == '\n' || s[i] == '\r') break;
          if (s[i] == ' ' || s[i] == '\t') {
            i++;
          } else {
            sp_raise_user(sp_str_cstr("Error reading CSV: unexpected character after closing quote"));
          }
        }
        cell_val = sp_str_lit((const char *)fbuf->data, (uint32_t)flen);
      } else {
        size_t start = i;
        while (i < n && s[i] != '\n' && s[i] != '\r' && !csv_match_delim(s, n, i, &opts)) i++;
        cell_val = csv_make_trimmed(s + start, i - start, opts.ltrim, opts.rtrim);
      }

      if (ncols >= row_cap) {
        uint32_t ncap = row_cap * 2U;
        sp_valvec_obj *nc = sp_alloc_valvec(ncap);
        __builtin_memcpy(nc->elems, cells->elems, (size_t)ncols * sizeof(sp_val));
        cells = nc;
        row_cap = ncap;
      }
      cells->elems[ncols++] = cell_val;

      if (i >= n) break;
      if (csv_match_delim(s, n, i, &opts)) {
        i += opts.delim_len;
        if (i >= n) {
          if (ncols >= row_cap) {
            uint32_t ncap = row_cap * 2U;
            sp_valvec_obj *nc = sp_alloc_valvec(ncap);
            __builtin_memcpy(nc->elems, cells->elems, (size_t)ncols * sizeof(sp_val));
            cells = nc;
            row_cap = ncap;
          }
          cells->elems[ncols++] = sp_str_lit("", 0U);
          break;
        }
        continue;
      }
      if (s[i] == '\r') {
        i += (i + 1U < n && s[i + 1U] == '\n') ? 2U : 1U;
        break;
      }
      if (s[i] == '\n') {
        i++;
        break;
      }
    }

    bool is_blank = (ncols == 1U && ((sp_str *)sp_as_obj(cells->elems[0]))->len == 0U);
    if (opts.ignore_empty && is_blank) {
      continue;
    }
    if (seen_rows < opts.skip_rows) {
      seen_rows++;
      continue;
    }
    seen_rows++;
    if (nrows >= rows_cap) {
      uint32_t ncap = rows_cap * 2U;
      sp_valvec_obj *nr = sp_alloc_valvec(ncap);
      __builtin_memcpy(nr->elems, rows->elems, (size_t)nrows * sizeof(sp_val));
      rows = nr;
      rows_cap = ncap;
    }
    rows->elems[nrows++] = sp_mk_raw_array(ncols, cells->elems);
    if (opts.has_max_rows && (size_t)nrows >= opts.max_rows) break;
  }

  return sp_mk_raw_array(nrows, rows->elems);
}

SP_EXPORT("sp_ffi_csv_read_options") sp_val sp_ffi_csv_read_options(sp_closure *self, sp_val opts) {
  (void)self;
  bool header_row = true;
  bool infer_content = false;
  sp_val orig_headers = sp_rt_option_none();
  if (sp_has_tag(opts, SP_TAG_RECORD)) {
    sp_val v = SP_UNINIT;
    if (sp_record_lookup(opts, "header-row", &v) && SP_IS_BOOL(v)) header_row = (v == SP_TRUE);
    if (sp_record_lookup(opts, "infer-content", &v) && SP_IS_BOOL(v)) infer_content = (v == SP_TRUE);
    if (sp_record_lookup(opts, "orig-headers", &v) && sp_has_tag(v, SP_TAG_ADT)) {
      sp_adt *a = (sp_adt *)sp_as_obj(v);
      if (a->var_name && sp_strcmp(a->var_name, "some") == 0 && a->nargs == 1 && sp_has_tag(a->fields[0], SP_TAG_ARRAY)) {
        orig_headers = sp_rt_option_some(a->fields[0]);
      }
    }
  }
  sp_val elems[3] = {SP_BOOL(header_row), SP_BOOL(infer_content), orig_headers};
  return sp_mk_tuple(3, elems);
}

SP_EXPORT("sp_ffi_csv_fetch_url") sp_val sp_ffi_csv_fetch_url(sp_closure *self, sp_val url) {
  (void)self;
  sd_req_str(url);
  return sp_host_sys_op(SP_SYS_CSV_FETCH_URL, url, SP_NOTHING);
}

typedef struct {
  const char *name;
  void *fn;
  int32_t arity;
} sp_builtin_ffi_desc;

SP_EXPORT("sp_wasm_builtin_ffi") sp_val sp_wasm_builtin_ffi(int32_t mod_kind, const char *name) {
  static const sp_builtin_ffi_desc SDICT_TAB[] = {
    {"imm-empty", (void *)&sp_ffi_sdict_imm_empty, 0},
    {"imm-from-raw-pairs", (void *)&sp_ffi_sdict_imm_from_raw_pairs, 1},
    {"imm-from-list-pairs", (void *)&sp_ffi_sdict_imm_from_list_pairs, 1},
    {"imm-from-keys-val", (void *)&sp_ffi_sdict_imm_from_keys_val, 2},
    {"imm-get", (void *)&sp_ffi_sdict_imm_get, 2},
    {"imm-get-value", (void *)&sp_ffi_sdict_imm_get_value, 2},
    {"imm-has-key", (void *)&sp_ffi_sdict_imm_has_key, 2},
    {"imm-count", (void *)&sp_ffi_sdict_imm_count, 1},
    {"imm-set", (void *)&sp_ffi_sdict_imm_set, 3},
    {"imm-remove", (void *)&sp_ffi_sdict_imm_remove, 2},
    {"imm-merge-imm", (void *)&sp_ffi_sdict_imm_merge_imm, 2},
    {"imm-merge-mut", (void *)&sp_ffi_sdict_imm_merge_mut, 2},
    {"imm-keys-list", (void *)&sp_ffi_sdict_imm_keys_list, 1},
    {"imm-keys-raw", (void *)&sp_ffi_sdict_imm_keys_raw, 1},
    {"imm-items", (void *)&sp_ffi_sdict_imm_items, 1},
    {"imm-to-mut", (void *)&sp_ffi_sdict_imm_to_mut, 1},
    {"imm-same-keys", (void *)&sp_ffi_sdict_imm_same_keys, 2},
    {"imm-each", (void *)&sp_ffi_sdict_imm_each, 2},
    {"imm-each-key", (void *)&sp_ffi_sdict_imm_each_key, 2},
    {"imm-map-keys", (void *)&sp_ffi_sdict_imm_map_keys, 2},
    {"imm-fold-keys-method", (void *)&sp_ffi_sdict_imm_fold_keys_method, 3},
    {"mut-empty", (void *)&sp_ffi_sdict_mut_empty, 0},
    {"mut-from-raw-pairs", (void *)&sp_ffi_sdict_mut_from_raw_pairs, 1},
    {"mut-from-list-pairs", (void *)&sp_ffi_sdict_mut_from_list_pairs, 1},
    {"mut-get", (void *)&sp_ffi_sdict_mut_get, 2},
    {"mut-get-value", (void *)&sp_ffi_sdict_mut_get_value, 2},
    {"mut-has-key", (void *)&sp_ffi_sdict_mut_has_key, 2},
    {"mut-count", (void *)&sp_ffi_sdict_mut_count, 1},
    {"mut-set", (void *)&sp_ffi_sdict_mut_set, 3},
    {"mut-remove", (void *)&sp_ffi_sdict_mut_remove, 2},
    {"mut-merge-mut", (void *)&sp_ffi_sdict_mut_merge_mut, 2},
    {"mut-merge-imm", (void *)&sp_ffi_sdict_mut_merge_imm, 2},
    {"mut-clone", (void *)&sp_ffi_sdict_mut_clone, 1},
    {"mut-to-imm", (void *)&sp_ffi_sdict_mut_to_imm, 1},
    {"mut-keys-list", (void *)&sp_ffi_sdict_mut_keys_list, 1},
    {"mut-keys-raw", (void *)&sp_ffi_sdict_mut_keys_raw, 1},
    {"mut-items", (void *)&sp_ffi_sdict_mut_items, 1},
    {"mut-same-keys", (void *)&sp_ffi_sdict_mut_same_keys, 2},
    {"mut-each", (void *)&sp_ffi_sdict_mut_each, 2},
    {"mut-each-key", (void *)&sp_ffi_sdict_mut_each_key, 2},
    {"mut-map-keys", (void *)&sp_ffi_sdict_mut_map_keys, 2},
    {"mut-fold-keys-method", (void *)&sp_ffi_sdict_mut_fold_keys_method, 3}
  };
  static const sp_builtin_ffi_desc CSV_TAB[] = {
    {"parse-string", (void *)&sp_ffi_csv_parse_string, 2},
    {"read-options", (void *)&sp_ffi_csv_read_options, 1},
    {"fetch-url", (void *)&sp_ffi_csv_fetch_url, 1}
  };

  const char *nm = name ? name : "";
  if (mod_kind == 1) {
    for (size_t i = 0; i < sizeof(SDICT_TAB) / sizeof(SDICT_TAB[0]); i++) {
      if (sp_strcmp(nm, SDICT_TAB[i].name) == 0) {
        return sp_mk_closure(SDICT_TAB[i].fn, SDICT_TAB[i].arity, 0, SDICT_TAB[i].name, NULL);
      }
    }
  } else if (mod_kind == 2) {
    for (size_t i = 0; i < sizeof(CSV_TAB) / sizeof(CSV_TAB[0]); i++) {
      if (sp_strcmp(nm, CSV_TAB[i].name) == 0) {
        return sp_mk_closure(CSV_TAB[i].fn, CSV_TAB[i].arity, 0, CSV_TAB[i].name, NULL);
      }
    }
  }
  return sp_ffi_unmodeled_closure(0, nm);
}
