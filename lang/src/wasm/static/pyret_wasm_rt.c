#include "pyret_wasm_rt.h"

extern unsigned char __heap_base;

void sp_strdict_reset_roots(void);
void sp_gc_trace_strdict_roots(void (*mark_val)(sp_val));

__attribute__((weak, no_builtin("memcpy"))) void *memcpy(void *dst, const void *src, size_t n) {
  return __builtin_memcpy(dst, src, n);
}

__attribute__((weak, no_builtin("memmove"))) void *memmove(void *dst, const void *src, size_t n) {
  return __builtin_memmove(dst, src, n);
}

__attribute__((weak, no_builtin("memset"))) void *memset(void *dst, int c, size_t n) {
  return __builtin_memset(dst, c, n);
}

__attribute__((weak, no_builtin)) int memcmp(const void *a, const void *b, size_t n) {
  const unsigned char *pa = (const unsigned char *)a;
  const unsigned char *pb = (const unsigned char *)b;
  size_t i = 0U;
  while (i + 8U <= n) {
    uint64_t wa = 0ULL;
    uint64_t wb = 0ULL;
    __builtin_memcpy(&wa, pa + i, 8U);
    __builtin_memcpy(&wb, pb + i, 8U);
    if (wa != wb) break;
    i += 8U;
  }
  for (; i < n; i++) {
    if (pa[i] != pb[i]) {
      return (pa[i] < pb[i]) ? -1 : 1;
    }
  }
  return 0;
}

__attribute__((weak, no_builtin)) size_t strlen(const char *s) {
  size_t n = 0U;
  while (s[n] != '\0') {
    n++;
  }
  return n;
}

__attribute__((weak, no_builtin)) int strcmp(const char *a, const char *b) {
  const unsigned char *pa = (const unsigned char *)a;
  const unsigned char *pb = (const unsigned char *)b;
  size_t i = 0U;
  for (;;) {
    unsigned char ca = pa[i];
    unsigned char cb = pb[i];
    if (ca != cb) return (ca < cb) ? -1 : 1;
    if (ca == '\0') return 0;
    i++;
  }
}

__attribute__((weak, no_builtin)) int strncmp(const char *a, const char *b, size_t n) {
  const unsigned char *pa = (const unsigned char *)a;
  const unsigned char *pb = (const unsigned char *)b;
  for (size_t i = 0; i < n; i++) {
    unsigned char ca = pa[i];
    unsigned char cb = pb[i];
    if (ca != cb) return (ca < cb) ? -1 : 1;
    if (ca == '\0') return 0;
  }
  return 0;
}

size_t sp_strlen(const char *s) {
  if (!s) return 0U;
  return strlen(s);
}

int sp_strcmp(const char *a, const char *b) {
  return strcmp(a ? a : "", b ? b : "");
}

int sp_strncmp(const char *a, const char *b, size_t n) {
  return strncmp(a ? a : "", b ? b : "", n);
}

static size_t sp_rt_u64_to_dec(uint64_t v, char *buf) {
  if (v == 0ULL) {
    buf[0] = '0';
    return 1U;
  }
  char rev[24];
  size_t n = 0U;
  while (v > 0ULL) {
    rev[n++] = (char)('0' + (v % 10ULL));
    v /= 10ULL;
  }
  for (size_t i = 0; i < n; i++) {
    buf[i] = rev[n - 1U - i];
  }
  return n;
}

static size_t sp_rt_i64_to_dec(int64_t v, char *buf) {
  if (v < 0) {
    buf[0] = '-';
    uint64_t mag = 0ULL - (uint64_t)v;
    return 1U + sp_rt_u64_to_dec(mag, buf + 1);
  }
  return sp_rt_u64_to_dec((uint64_t)v, buf);
}

#define SP_NUM_BINS 16U
#define SP_GC_THRESHOLD_BYTES (32U * 1024U * 1024U)

static uint32_t g_dynamic_heap_start = 0U;
static uint32_t g_hp = 0U;
static uint32_t g_heap_limit = 0U;
static uint32_t g_bytes_since_gc = 0U;

static sp_obj *g_free_bins[SP_NUM_BINS];
static sp_obj *g_free_large = NULL;

static uint64_t g_next_alloc_id = 1ULL;
static uint64_t g_next_store_id = 0ULL;

static int32_t g_num_adts = 0;
static const sp_adt_meta *g_adts = NULL;
static sp_ptrvec_obj *g_singletons = NULL;

static int32_t g_num_global_roots = 0;
static sp_val *g_global_roots_base = NULL;

static sp_valvec_obj *g_store_vec = NULL;
static uint32_t g_store_len = 0U;
static uint32_t g_scanned_hook_cells = 0U;

static sp_valvec_obj *g_adt_output_hooks = NULL;
static sp_valvec_obj *g_adt_equals_hooks = NULL;
static sp_val g_eq_equal = SP_UNINIT;
static sp_val g_eq_not_equal = SP_UNINIT;
static sp_val g_eq_unknown = SP_UNINIT;
static sp_val g_default_rough_tol = SP_UNINIT;
static bool g_has_hooks_active = false;

static sp_valvec_obj *g_scratch_argv_vec = NULL;
static sp_bytes_obj *g_mark_stack_buf = NULL;
static uint32_t g_mark_top = 0U;

static bool g_canonical_json_mode = false;
static const char *g_cur_loc = NULL;

static int32_t g_cached_list_adt = -1;
static int32_t g_cached_option_adt = -1;

static inline sp_obj *sp_free_get_next(sp_obj *o) {
  sp_obj *nx = NULL;
  __builtin_memcpy(&nx, &o->alloc_id, sizeof(sp_obj *));
  return nx;
}

static inline void sp_free_set_next(sp_obj *o, sp_obj *nx) {
  __builtin_memcpy(&o->alloc_id, &nx, sizeof(sp_obj *));
}

static void sp_push_free_block(sp_obj *o, uint32_t sz) {
  o->tag = 0U;
  o->gc_mark = 0U;
  o->aux = 0U;
  o->alloc_bytes = sz;
  if (sz <= 256U) {
    uint32_t bin = (sz >> 4) - 1U;
    sp_free_set_next(o, g_free_bins[bin]);
    g_free_bins[bin] = o;
  } else {
    sp_free_set_next(o, g_free_large);
    g_free_large = o;
  }
}

static void sp_ensure_heap_initialized(void) {
  if (g_hp != 0U) return;
  uint32_t hb = (uint32_t)(uintptr_t)&__heap_base;
  uint32_t start = (hb + 15U) & ~15U;
  if (start == 0U) start = 16U;
  g_dynamic_heap_start = start;
  g_hp = start;
  g_heap_limit = (uint32_t)__builtin_wasm_memory_size(0) * 65536U;
  if (g_hp > g_heap_limit) {
    uint32_t need = g_hp - g_heap_limit;
    uint32_t pages = (need + 65535U) >> 16;
    if (pages < 64U) pages = 64U;
    if (__builtin_wasm_memory_grow(0, pages) == (size_t)-1) __builtin_trap();
    g_heap_limit = (uint32_t)__builtin_wasm_memory_size(0) * 65536U;
  }
}

uint64_t sp_next_id(void) {
  return g_next_alloc_id++;
}

sp_obj *sp_alloc_obj_id(sp_tag t, size_t bytes, uint64_t id) {
  sp_ensure_heap_initialized();
  uint32_t aligned = (uint32_t)((bytes + 15U) & ~(size_t)15U);
  if (aligned < 16U) aligned = 16U;
  g_bytes_since_gc += aligned;

  if (aligned <= 256U) {
    uint32_t bin = (aligned >> 4) - 1U;
    sp_obj *o = g_free_bins[bin];
    if (o != NULL) {
      g_free_bins[bin] = sp_free_get_next(o);
      __builtin_memset(o, 0, aligned);
      o->tag = (uint8_t)t;
      o->alloc_bytes = aligned;
      o->alloc_id = id;
      return o;
    }
  } else {
    sp_obj **prev = &g_free_large;
    sp_obj *cur = g_free_large;
    while (cur != NULL) {
      uint32_t b_sz = cur->alloc_bytes;
      if (b_sz >= aligned) {
        *prev = sp_free_get_next(cur);
        if (b_sz >= aligned + 32U) {
          sp_obj *rem = (sp_obj *)(void *)((uint8_t *)cur + aligned);
          sp_push_free_block(rem, b_sz - aligned);
          b_sz = aligned;
        }
        __builtin_memset(cur, 0, b_sz);
        cur->tag = (uint8_t)t;
        cur->alloc_bytes = b_sz;
        cur->alloc_id = id;
        return cur;
      }
      prev = (sp_obj **)(void *)&cur->alloc_id;
      cur = sp_free_get_next(cur);
    }
  }

  if (aligned > g_heap_limit - g_hp) {
    uint32_t need = aligned - (g_heap_limit - g_hp);
    uint32_t pages = (need + 65535U) >> 16;
    if (pages < 64U) pages = 64U;
    size_t prev_pages = __builtin_wasm_memory_grow(0, pages);
    if (prev_pages == (size_t)-1) {
      __builtin_trap();
    }
    g_heap_limit = (uint32_t)__builtin_wasm_memory_size(0) * 65536U;
  }

  sp_obj *o = (sp_obj *)(uintptr_t)g_hp;
  g_hp += aligned;
  __builtin_memset(o, 0, aligned);
  o->tag = (uint8_t)t;
  o->alloc_bytes = aligned;
  o->alloc_id = id;
  return o;
}

sp_obj *sp_alloc_obj(sp_tag t, size_t bytes) {
  return sp_alloc_obj_id(t, bytes, sp_next_id());
}

sp_bytes_obj *sp_alloc_bytes(size_t byte_len) {
  sp_bytes_obj *b = (sp_bytes_obj *)sp_alloc_obj(
    SP_TAG_BYTES,
    sizeof(sp_bytes_obj) + byte_len + 1U
  );
  b->byte_len = (uint32_t)byte_len;
  return b;
}

sp_valvec_obj *sp_alloc_valvec(uint32_t count) {
  sp_valvec_obj *vv = (sp_valvec_obj *)sp_alloc_obj(
    SP_TAG_VALVEC,
    sizeof(sp_valvec_obj) + (size_t)count * sizeof(sp_val)
  );
  vv->count = count;
  for (uint32_t i = 0; i < count; i++) {
    vv->elems[i] = SP_UNINIT;
  }
  return vv;
}

sp_ptrvec_obj *sp_alloc_ptrvec(uint32_t count) {
  sp_ptrvec_obj *pv = (sp_ptrvec_obj *)sp_alloc_obj(
    SP_TAG_PTRVEC,
    sizeof(sp_ptrvec_obj) + (size_t)count * sizeof(sp_obj *)
  );
  pv->count = count;
  return pv;
}

static void sp_gc_mark_obj(sp_obj *o) {
  if (!o) return;
  uint32_t addr = (uint32_t)(uintptr_t)o;
  if (addr < g_dynamic_heap_start || addr >= g_hp) return;
  if (o->gc_mark != 0U) return;
  o->gc_mark = 1U;
  uint32_t cap = g_mark_stack_buf ? (g_mark_stack_buf->byte_len / (uint32_t)sizeof(sp_obj *)) : 0U;
  if (g_mark_top >= cap) {
    uint32_t new_cap = cap ? (cap * 2U) : 4096U;
    sp_bytes_obj *nb = sp_alloc_bytes((size_t)new_cap * sizeof(sp_obj *));
    nb->hdr.gc_mark = 1U;
    if (g_mark_stack_buf) {
      __builtin_memcpy(nb->data, g_mark_stack_buf->data, (size_t)g_mark_top * sizeof(sp_obj *));
      g_mark_stack_buf->hdr.gc_mark = 0U;
    }
    g_mark_stack_buf = nb;
  }
  sp_obj **stk = (sp_obj **)(void *)g_mark_stack_buf->data;
  stk[g_mark_top++] = o;
}

static void sp_gc_mark_val(sp_val v) {
  if (SP_IS_PTR(v)) {
    sp_gc_mark_obj(sp_as_obj(v));
  } else if (SP_IS_HOST(v)) {
    sp_host_gc_mark(SP_HOST_ID(v));
  }
}

static void sp_gc_trace_single_obj(sp_obj *o) {
  switch ((sp_tag)o->tag) {
    case SP_TAG_BIGINT:
    case SP_TAG_BYTES:
      break;
    case SP_TAG_BIGRAT: {
      sp_bigrat *r = (sp_bigrat *)o;
      sp_gc_mark_obj((sp_obj *)r->num);
      sp_gc_mark_obj((sp_obj *)r->den);
      break;
    }
    case SP_TAG_STR: {
      sp_str *s = (sp_str *)o;
      if (s->u16_buf) sp_gc_mark_obj((sp_obj *)s->u16_buf);
      break;
    }
    case SP_TAG_CLOSURE: {
      sp_closure *c = (sp_closure *)o;
      for (int32_t i = 0; i < c->env_len; i++) {
        sp_gc_mark_val(c->env[i]);
      }
      break;
    }
    case SP_TAG_METH: {
      sp_meth *m = (sp_meth *)o;
      for (int32_t i = 0; i < m->env_len; i++) {
        sp_gc_mark_val(m->env[i]);
      }
      break;
    }
    case SP_TAG_ADT: {
      sp_adt *a = (sp_adt *)o;
      sp_gc_mark_val(a->aux_cache);
      for (int32_t i = 0; i < a->nargs; i++) {
        sp_gc_mark_val(a->fields[i]);
      }
      break;
    }
    case SP_TAG_TUPLE: {
      sp_tuple *t = (sp_tuple *)o;
      for (int32_t i = 0; i < t->len; i++) {
        sp_gc_mark_val(t->elems[i]);
      }
      break;
    }
    case SP_TAG_RECORD: {
      sp_record *r = (sp_record *)o;
      for (int32_t i = 0; i < r->len; i++) {
        sp_gc_mark_val(r->fields[i].val);
      }
      break;
    }
    case SP_TAG_ROW: {
      sp_row *rw = (sp_row *)o;
      if (rw->cols) sp_gc_mark_obj((sp_obj *)rw->cols);
      if (rw->vals) sp_gc_mark_obj((sp_obj *)rw->vals);
      break;
    }
    case SP_TAG_TABLE: {
      sp_table *t = (sp_table *)o;
      if (t->cols) sp_gc_mark_obj((sp_obj *)t->cols);
      if (t->rows) sp_gc_mark_obj((sp_obj *)t->rows);
      break;
    }
    case SP_TAG_REF: {
      sp_ref *r = (sp_ref *)o;
      if (r->has_val) sp_gc_mark_val(r->val);
      break;
    }
    case SP_TAG_ARRAY: {
      sp_array *a = (sp_array *)o;
      if (a->data) sp_gc_mark_obj((sp_obj *)a->data);
      break;
    }
    case SP_TAG_EXN: {
      sp_exn *e = (sp_exn *)o;
      if (e->err_msg_buf) sp_gc_mark_obj((sp_obj *)e->err_msg_buf);
      sp_gc_mark_val(e->err_payload);
      break;
    }
    case SP_TAG_VALVEC: {
      sp_valvec_obj *vv = (sp_valvec_obj *)o;
      for (uint32_t i = 0; i < vv->count; i++) {
        sp_gc_mark_val(vv->elems[i]);
      }
      break;
    }
    case SP_TAG_PTRVEC: {
      sp_ptrvec_obj *pv = (sp_ptrvec_obj *)o;
      for (uint32_t i = 0; i < pv->count; i++) {
        if (pv->ptrs[i]) sp_gc_mark_obj(pv->ptrs[i]);
      }
      break;
    }
    case SP_TAG_HAMT_INODE:
    case SP_TAG_HAMT_LNODE:
    case SP_TAG_HAMT_CNODE:
    case SP_TAG_IMM_DICT:
    case SP_TAG_MUT_DICT:
      sp_gc_trace_strdict_obj(o, sp_gc_mark_val, sp_gc_mark_obj);
      break;
  }
}

SP_EXPORT("sp_gc_collect") void sp_gc_collect(sp_val extra_root) {
  if (g_hp == 0U) return;
  g_mark_top = 0U;
  if (g_mark_stack_buf) {
    g_mark_stack_buf->hdr.gc_mark = 1U;
  }

  if (g_global_roots_base != NULL && g_num_global_roots > 0) {
    for (int32_t i = 0; i < g_num_global_roots; i++) {
      sp_gc_mark_val(g_global_roots_base[i]);
    }
  }
  if (g_store_vec) sp_gc_mark_obj((sp_obj *)g_store_vec);
  if (g_singletons) sp_gc_mark_obj((sp_obj *)g_singletons);
  if (g_adt_output_hooks) sp_gc_mark_obj((sp_obj *)g_adt_output_hooks);
  if (g_adt_equals_hooks) sp_gc_mark_obj((sp_obj *)g_adt_equals_hooks);
  if (g_scratch_argv_vec) sp_gc_mark_obj((sp_obj *)g_scratch_argv_vec);
  sp_gc_mark_val(g_eq_equal);
  sp_gc_mark_val(g_eq_not_equal);
  sp_gc_mark_val(g_eq_unknown);
  sp_gc_mark_val(g_default_rough_tol);
  sp_gc_trace_strdict_roots(sp_gc_mark_val);
  sp_gc_mark_val(extra_root);

  while (g_mark_top > 0U) {
    sp_obj **stk = (sp_obj **)(void *)g_mark_stack_buf->data;
    sp_obj *o = stk[--g_mark_top];
    sp_gc_trace_single_obj(o);
  }

  for (uint32_t i = 0; i < SP_NUM_BINS; i++) {
    g_free_bins[i] = NULL;
  }
  g_free_large = NULL;

  uint32_t cur = g_dynamic_heap_start;
  while (cur < g_hp) {
    sp_obj *o = (sp_obj *)(uintptr_t)cur;
    uint32_t sz = o->alloc_bytes;
    if (sz < 16U) __builtin_trap();
    if (o->tag != 0U && o->gc_mark != 0U) {
      o->gc_mark = 0U;
      cur += sz;
    } else {
      if (sz > 256U) {
        while (cur + sz < g_hp) {
          sp_obj *nx = (sp_obj *)(uintptr_t)(cur + sz);
          if (nx->tag != 0U && nx->gc_mark != 0U) break;
          sz += nx->alloc_bytes;
        }
      }
      sp_push_free_block(o, sz);
      cur += sz;
    }
  }

  g_bytes_since_gc = 0U;
  sp_host_gc_sweep();
}

SP_EXPORT("sp_gc_safepoint") void sp_gc_safepoint(sp_val extra_root) {
  if (g_bytes_since_gc >= SP_GC_THRESHOLD_BYTES) {
    sp_gc_collect(extra_root);
  }
}

static void sp_store_push(sp_val cell) {
  if (!g_store_vec) {
    g_store_vec = sp_alloc_valvec(256U);
    g_store_len = 0U;
  }
  if (g_store_len >= g_store_vec->count) {
    uint32_t new_cap = g_store_vec->count * 2U;
    sp_valvec_obj *nv = sp_alloc_valvec(new_cap);
    __builtin_memcpy(nv->elems, g_store_vec->elems, (size_t)g_store_len * sizeof(sp_val));
    g_store_vec = nv;
  }
  g_store_vec->elems[g_store_len++] = cell;
}

static bool sp_cstr_eq_val(sp_val v, const char *lit) {
  if (!sp_has_tag(v, SP_TAG_STR)) return false;
  sp_str *s = (sp_str *)sp_as_obj(v);
  size_t llen = sp_strlen(lit);
  return s->len == llen && memcmp(s->data, lit, llen) == 0;
}

static void sp_sync_hooks_from_store(void) {
  while (g_store_vec && g_scanned_hook_cells < g_store_len) {
    sp_val c = g_store_vec->elems[g_scanned_hook_cells++];
    if (!sp_has_tag(c, SP_TAG_REF)) continue;
    sp_ref *r = (sp_ref *)sp_as_obj(c);
    if (!r->has_val || !sp_has_tag(r->val, SP_TAG_TUPLE)) continue;
    sp_tuple *t = (sp_tuple *)sp_as_obj(r->val);
    if (t->len == 4 && sp_cstr_eq_val(t->elems[0], "__pyret_adt_hook__")) {
      int64_t aid = SP_IS_FIX(t->elems[1]) ? (int64_t)SP_UNFIX(t->elems[1]) : -1;
      if (aid >= 0 && aid < g_num_adts && g_adt_output_hooks && g_adt_equals_hooks) {
        if (sp_cstr_eq_val(t->elems[2], "_output")) {
          g_adt_output_hooks->elems[aid] = t->elems[3];
          g_has_hooks_active = true;
        } else if (sp_cstr_eq_val(t->elems[2], "_equals")) {
          g_adt_equals_hooks->elems[aid] = t->elems[3];
          g_has_hooks_active = true;
        }
      }
    } else if (t->len == 4 && sp_cstr_eq_val(t->elems[0], "__pyret_eq_ctors__")) {
      g_eq_equal = t->elems[1];
      g_eq_not_equal = t->elems[2];
      g_eq_unknown = t->elems[3];
      g_has_hooks_active = true;
    }
  }
}

SP_EXPORT("sp_SyncHooks") void sp_sync_hooks_export(void) {
  sp_sync_hooks_from_store();
}

SP_EXPORT("sp_adt_name_ptr") const char *sp_adt_name_ptr(int32_t adt_id) {
  if (adt_id >= 0 && adt_id < g_num_adts && g_adts && g_adts[adt_id].name) {
    return g_adts[adt_id].name;
  }
  return "";
}

SP_EXPORT("sp_variant_name_ptr") const char *sp_variant_name_ptr(int32_t adt_id, int32_t var_idx) {
  if (adt_id >= 0 && adt_id < g_num_adts && g_adts &&
      var_idx >= 0 && var_idx < g_adts[adt_id].nvariants &&
      g_adts[adt_id].variants[var_idx].name) {
    return g_adts[adt_id].variants[var_idx].name;
  }
  return "";
}

SP_EXPORT("sp_variant_is_singleton") int32_t sp_variant_is_singleton(int32_t adt_id, int32_t var_idx) {
  if (adt_id >= 0 && adt_id < g_num_adts && g_adts &&
      var_idx >= 0 && var_idx < g_adts[adt_id].nvariants) {
    return (int32_t)g_adts[adt_id].variants[var_idx].is_singleton;
  }
  return 0;
}

SP_EXPORT("sp_rt_init") void sp_rt_init(
  uint32_t static_end_addr,
  int32_t num_adts,
  const sp_adt_meta *adts,
  int32_t num_global_roots,
  sp_val *global_roots_base
) {
  uint32_t hb = (uint32_t)(uintptr_t)&__heap_base;
  uint32_t raw_start = (static_end_addr > hb) ? static_end_addr : hb;
  uint32_t start = (raw_start + 15U) & ~15U;
  if (start == 0U) start = 16U;

  g_dynamic_heap_start = start;
  g_hp = start;
  g_heap_limit = (uint32_t)__builtin_wasm_memory_size(0) * 65536U;
  if (g_hp > g_heap_limit) {
    uint32_t need = g_hp - g_heap_limit;
    uint32_t pages = (need + 65535U) >> 16;
    if (pages < 64U) pages = 64U;
    if (__builtin_wasm_memory_grow(0, pages) == (size_t)-1) __builtin_trap();
    g_heap_limit = (uint32_t)__builtin_wasm_memory_size(0) * 65536U;
  }

  for (uint32_t i = 0; i < SP_NUM_BINS; i++) {
    g_free_bins[i] = NULL;
  }
  g_free_large = NULL;
  g_bytes_since_gc = 0U;
  g_next_alloc_id = 1ULL;
  g_next_store_id = 0ULL;

  g_num_adts = num_adts;
  g_adts = adts;
  g_num_global_roots = num_global_roots;
  g_global_roots_base = global_roots_base;

  g_store_len = 0U;
  g_scanned_hook_cells = 0U;
  g_eq_equal = SP_UNINIT;
  g_eq_not_equal = SP_UNINIT;
  g_eq_unknown = SP_UNINIT;
  g_default_rough_tol = SP_UNINIT;
  g_has_hooks_active = false;
  g_canonical_json_mode = false;
  g_cur_loc = NULL;
  g_cached_list_adt = -1;
  g_cached_option_adt = -1;
  sp_strdict_reset_roots();

  g_mark_stack_buf = sp_alloc_bytes(4096U * sizeof(sp_obj *));
  g_mark_top = 0U;
  g_store_vec = sp_alloc_valvec(256U);
  g_scratch_argv_vec = sp_alloc_valvec(32U);

  if (num_adts > 0 && adts != NULL) {
    g_singletons = sp_alloc_ptrvec((uint32_t)num_adts);
    g_adt_output_hooks = sp_alloc_valvec((uint32_t)num_adts);
    g_adt_equals_hooks = sp_alloc_valvec((uint32_t)num_adts);
    for (int32_t i = 0; i < num_adts; i++) {
      int32_t nv = adts[i].nvariants;
      if (nv > 0) {
        sp_valvec_obj *row = sp_alloc_valvec((uint32_t)nv);
        g_singletons->ptrs[i] = (sp_obj *)row;
        for (int32_t j = 0; j < nv; j++) {
          if (adts[i].variants[j].is_singleton) {
            sp_adt *s = (sp_adt *)sp_alloc_obj_id(SP_TAG_ADT, sizeof(sp_adt), 0ULL);
            s->adt_id = i;
            s->var_idx = j;
            s->var_name = adts[i].variants[j].name;
            s->is_singleton = 1;
            s->nargs = 0;
            s->aux_cache = SP_UNINIT;
            row->elems[j] = SP_PTR_VAL(s);
          }
        }
      }
    }
  } else {
    g_singletons = NULL;
    g_adt_output_hooks = NULL;
    g_adt_equals_hooks = NULL;
  }
}

SP_EXPORT("sp_rt_set_canonical_mode") void sp_rt_set_canonical_mode(int32_t enabled) {
  g_canonical_json_mode = (enabled != 0);
}

typedef struct {
  sp_bytes_obj *obj;
  uint32_t len;
  uint32_t cap;
} sp_sbuf;

static void sp_sb_init(sp_sbuf *sb) {
  sb->cap = 128U;
  sb->len = 0U;
  sb->obj = sp_alloc_bytes(sb->cap);
  sb->obj->data[0] = '\0';
}

static void sp_sb_puts_n(sp_sbuf *sb, const char *s, size_t n) {
  if (n == 0U) return;
  if ((size_t)sb->len + n + 1U > (size_t)sb->cap) {
    uint32_t new_cap = sb->cap;
    while ((size_t)sb->len + n + 1U > (size_t)new_cap) {
      new_cap *= 2U;
    }
    sp_bytes_obj *nb = sp_alloc_bytes(new_cap);
    if (sb->len > 0U) {
      __builtin_memcpy(nb->data, sb->obj->data, sb->len);
    }
    sb->obj = nb;
    sb->cap = new_cap;
  }
  __builtin_memcpy(sb->obj->data + sb->len, s, n);
  sb->len += (uint32_t)n;
  sb->obj->data[sb->len] = '\0';
  sb->obj->byte_len = sb->len;
}

static void sp_sb_puts(sp_sbuf *sb, const char *s) {
  if (s) sp_sb_puts_n(sb, s, sp_strlen(s));
}

static void sp_sb_putc(sp_sbuf *sb, char c) {
  sp_sb_puts_n(sb, &c, 1U);
}

static void sp_sb_put_i64(sp_sbuf *sb, int64_t v) {
  char buf[32];
  size_t n = sp_rt_i64_to_dec(v, buf);
  sp_sb_puts_n(sb, buf, n);
}

static void sp_sb_put_u64(sp_sbuf *sb, uint64_t v) {
  char buf[32];
  size_t n = sp_rt_u64_to_dec(v, buf);
  sp_sb_puts_n(sb, buf, n);
}

static sp_bytes_obj *sp_format_val_bytes(sp_val v, bool is_repr);
static void sp_json_escape_str(sp_sbuf *sb, const char *data, size_t len);
static int32_t sp_print_check_summary(void);

static volatile sp_val g_thrown_exn_sink = 0ULL;

SP_EXPORT("sp_wasm_throw") __attribute__((noinline)) void sp_wasm_throw(sp_val exn_val) {
  g_thrown_exn_sink = exn_val;
  for (;;) {
    __asm__ volatile("" ::: "memory");
  }
}

static sp_exn *sp_alloc_exn_raw(const char *tag, sp_bytes_obj *msg_buf, sp_val payload) {
  const char *t = tag ? tag : "error";
  size_t tlen = sp_strlen(t);
  sp_exn *e = (sp_exn *)sp_alloc_obj(SP_TAG_EXN, sizeof(sp_exn) + tlen + 1U);
  char *tag_dst = (char *)(void *)((uint8_t *)e + sizeof(sp_exn));
  __builtin_memcpy(tag_dst, t, tlen + 1U);
  e->err_tag = tag_dst;
  e->err_msg_buf = msg_buf;
  e->err_payload = payload;
  e->is_exit = 0U;
  e->quiet_exit = 0U;
  e->exit_code = 1;
  return e;
}

SP_EXPORT("sp_raise_err") _Noreturn void sp_raise_err(const char *tag, const char *msg) {
  const char *t = tag ? tag : "error";
  const char *m = msg ? msg : t;
  size_t mlen = sp_strlen(m);
  sp_bytes_obj *mb = sp_alloc_bytes(mlen);
  __builtin_memcpy(mb->data, m, mlen + 1U);
  sp_val payload = sp_str_lit(m, (uint32_t)mlen);
  sp_exn *e = sp_alloc_exn_raw(t, mb, payload);
  sp_wasm_throw(SP_PTR_VAL(e));
  __builtin_unreachable();
}

SP_EXPORT("sp_raise_user") _Noreturn void sp_raise_user(sp_val val) {
  sp_sync_hooks_from_store();
  sp_bytes_obj *mb = sp_format_val_bytes(val, false);
  sp_exn *e = sp_alloc_exn_raw("user-raise", mb, val);
  sp_wasm_throw(SP_PTR_VAL(e));
  __builtin_unreachable();
}

SP_EXPORT("sp_catch_unwrap") sp_val sp_catch_unwrap(sp_val exn_val, sp_val handler_fn) {
  sp_sync_hooks_from_store();
  if (!sp_has_tag(exn_val, SP_TAG_EXN)) {
    sp_wasm_throw(exn_val);
    __builtin_unreachable();
  }
  sp_exn *e = (sp_exn *)sp_as_obj(exn_val);
  const char *tag = e->err_tag ? e->err_tag : "error";
  bool catchable =
    sp_strcmp(tag, "unmodeled-host") != 0 &&
    sp_strcmp(tag, "user-break") != 0 &&
    (g_has_hooks_active || sp_strcmp(tag, "host-io") != 0);
  if (!catchable) {
    sp_wasm_throw(exn_val);
    __builtin_unreachable();
  }
  return sp_call2(handler_fn, sp_str_cstr(tag), e->err_payload);
}

SP_EXPORT("sp_exn_format_uncaught") sp_val sp_exn_format_uncaught(
  sp_val exn_val,
  int32_t *out_exit_code,
  int32_t *out_is_quiet
) {
  if (!sp_has_tag(exn_val, SP_TAG_EXN)) {
    if (out_exit_code) *out_exit_code = 1;
    if (out_is_quiet) *out_is_quiet = 0;
    return sp_str_cstr("The run ended in error");
  }
  sp_exn *e = (sp_exn *)sp_as_obj(exn_val);
  if (g_canonical_json_mode) {
    sp_sbuf sb;
    sp_sb_init(&sb);
    sp_sb_puts(&sb, "{\"status\":\"dyn-err\",\"err\":");
    const char *tag = e->err_tag ? e->err_tag : "user-raise";
    sp_json_escape_str(&sb, tag, sp_strlen(tag));
    sp_sb_puts(&sb, "}\n");
    sp_host_write(1, (const char *)sb.obj->data, sb.len);
    if (out_exit_code) *out_exit_code = 0;
    if (out_is_quiet) *out_is_quiet = 1;
    return sp_str_lit("", 0U);
  }

  sp_print_check_summary();

  if (e->is_exit) {
    if (out_exit_code) *out_exit_code = e->exit_code;
    if (out_is_quiet) *out_is_quiet = (int32_t)e->quiet_exit;
    if (e->quiet_exit) {
      return sp_str_lit("", 0U);
    }
    if (e->exit_code == 0) {
      return sp_str_cstr("Exited successfully with exit code 0");
    }
    sp_sbuf sb;
    sp_sb_init(&sb);
    sp_sb_puts(&sb, "Exited with exit code ");
    sp_sb_put_i64(&sb, (int64_t)e->exit_code);
    return sp_str_lit((const char *)sb.obj->data, sb.len);
  }

  if (out_exit_code) *out_exit_code = 1;
  if (out_is_quiet) *out_is_quiet = 0;
  sp_sbuf sb;
  sp_sb_init(&sb);
  sp_sb_puts(&sb, "The run ended in error: ");
  if (e->err_msg_buf && e->err_msg_buf->byte_len > 0U) {
    sp_sb_puts_n(&sb, (const char *)e->err_msg_buf->data, e->err_msg_buf->byte_len);
  } else {
    sp_sb_puts(&sb, e->err_tag ? e->err_tag : "error");
  }
  return sp_str_lit((const char *)sb.obj->data, sb.len);
}

typedef struct {
  sp_obj hdr;
  uint32_t len;
  uint32_t hash;
  uint8_t has_hash;
  uint8_t is_ascii;
  uint16_t pad16;
  uint32_t u16_len;
  sp_bytes_obj *u16_buf;
  char data[4];
} sp_static_str;

static sp_static_str g_static_empty_str;
static sp_static_str g_static_ascii_chars[128];
static bool g_static_strs_ready = false;

static void sp_ensure_static_strs(void) {
  if (g_static_strs_ready) return;
  g_static_empty_str.hdr.tag = (uint8_t)SP_TAG_STR;
  g_static_empty_str.hdr.alloc_bytes = (uint32_t)sizeof(sp_static_str);
  g_static_empty_str.len = 0U;
  g_static_empty_str.hash = 0U;
  g_static_empty_str.has_hash = 1U;
  g_static_empty_str.is_ascii = 1U;
  g_static_empty_str.u16_len = 0U;
  g_static_empty_str.u16_buf = NULL;
  g_static_empty_str.data[0] = '\0';
  for (uint32_t c = 0U; c < 128U; c++) {
    sp_static_str *st = &g_static_ascii_chars[c];
    st->hdr.tag = (uint8_t)SP_TAG_STR;
    st->hdr.alloc_bytes = (uint32_t)sizeof(sp_static_str);
    st->len = 1U;
    st->hash = c;
    st->has_hash = 1U;
    st->is_ascii = 1U;
    st->u16_len = 1U;
    st->u16_buf = NULL;
    st->data[0] = (char)c;
    st->data[1] = '\0';
  }
  g_static_strs_ready = true;
}

static sp_val sp_str_lit_ascii(const char *ascii_bytes, uint32_t len) {
  sp_ensure_static_strs();
  if (len == 0U) return SP_PTR_VAL(&g_static_empty_str);
  if (len == 1U) {
    unsigned char c0 = (unsigned char)ascii_bytes[0];
    if (c0 < 0x80U) return SP_PTR_VAL(&g_static_ascii_chars[c0]);
  }
  sp_str *s = (sp_str *)sp_alloc_obj(SP_TAG_STR, sizeof(sp_str) + (size_t)len + 1U);
  s->len = len;
  __builtin_memcpy(s->data, ascii_bytes, len);
  s->data[len] = '\0';
  s->is_ascii = 1U;
  s->u16_len = len;
  s->u16_buf = NULL;
  return SP_PTR_VAL(s);
}

SP_EXPORT("sp_str_lit") sp_val sp_str_lit(const char *utf8, uint32_t len) {
  sp_ensure_static_strs();
  if (len == 0U) return SP_PTR_VAL(&g_static_empty_str);
  if (len == 1U) {
    unsigned char c0 = (unsigned char)utf8[0];
    if (c0 < 0x80U) return SP_PTR_VAL(&g_static_ascii_chars[c0]);
  }
  sp_str *s = (sp_str *)sp_alloc_obj(SP_TAG_STR, sizeof(sp_str) + (size_t)len + 1U);
  s->len = len;
  __builtin_memcpy(s->data, utf8, len);
  s->data[len] = '\0';
  uint8_t ascii = 1U;
  uint32_t i = 0U;
  while (i + 8U <= len) {
    uint64_t w = 0ULL;
    __builtin_memcpy(&w, utf8 + i, 8U);
    if ((w & 0x8080808080808080ULL) != 0ULL) {
      ascii = 0U;
      break;
    }
    i += 8U;
  }
  if (ascii) {
    for (; i < len; i++) {
      if ((unsigned char)utf8[i] >= 0x80U) {
        ascii = 0U;
        break;
      }
    }
  }
  s->is_ascii = ascii;
  s->u16_len = ascii ? len : 0U;
  s->u16_buf = NULL;
  return SP_PTR_VAL(s);
}

SP_EXPORT("sp_str_alloc_uninit") char *sp_str_alloc_uninit(uint32_t len, sp_val *out_val) {
  sp_str *s = (sp_str *)sp_alloc_obj(SP_TAG_STR, sizeof(sp_str) + (size_t)len + 1U);
  s->len = len;
  s->data[len] = '\0';
  s->is_ascii = 0U;
  s->u16_len = 0U;
  s->u16_buf = NULL;
  if (out_val) {
    *out_val = SP_PTR_VAL(s);
  }
  return s->data;
}

sp_val sp_str_cstr(const char *utf8) {
  return sp_str_lit(utf8 ? utf8 : "", (uint32_t)sp_strlen(utf8));
}

const char *sp_str_bytes(sp_val v, size_t *out_len) {
  if (!sp_has_tag(v, SP_TAG_STR)) {
    sp_raise_err("domain-error", "Expected String");
  }
  sp_str *s = (sp_str *)sp_as_obj(v);
  if (out_len) *out_len = (size_t)s->len;
  return s->data;
}

uint32_t sp_str_hash(sp_str *s) {
  if (s->has_hash) return s->hash;
  uint32_t h = 0U;
  for (uint32_t i = 0; i < s->len; i++) {
    h = h * 31U + (uint32_t)(unsigned char)s->data[i];
  }
  uint32_t smi = ((h >> 1) & 0x40000000U) | (h & 0xBFFFFFFFU);
  s->hash = smi;
  s->has_hash = 1U;
  return smi;
}

bool sp_str_eq_raw(sp_str *a, sp_str *b) {
  if (a == b) return true;
  if (a->len != b->len) return false;
  if (a->has_hash && b->has_hash && a->hash != b->hash) return false;
  return memcmp(a->data, b->data, a->len) == 0;
}

static bool sp_str_check_ascii(sp_str *s) {
  if (s->is_ascii) return true;
  if (s->u16_buf != NULL) return false;
  for (uint32_t i = 0; i < s->len; i++) {
    if ((unsigned char)s->data[i] >= 0x80U) return false;
  }
  s->is_ascii = 1U;
  s->u16_len = s->len;
  return true;
}

static const uint16_t *sp_str_ensure_u16(sp_str *s) {
  if (s->u16_buf != NULL) {
    return (const uint16_t *)(const void *)s->u16_buf->data;
  }
  sp_bytes_obj *bobj = sp_alloc_bytes((size_t)(s->len + 1U) * sizeof(uint16_t));
  uint16_t *buf = (uint16_t *)(void *)bobj->data;
  uint32_t ulen = 0U;
  uint32_t i = 0U;
  uint8_t all_ascii = 1U;
  const unsigned char *p = (const unsigned char *)s->data;
  while (i < s->len) {
    uint32_t cp;
    unsigned char b0 = p[i];
    if (b0 < 0x80U) {
      cp = b0;
      i += 1U;
    } else {
      all_ascii = 0U;
      if ((b0 & 0xE0U) == 0xC0U && i + 1U < s->len) {
        cp = ((uint32_t)(b0 & 0x1FU) << 6) | (uint32_t)(p[i + 1U] & 0x3FU);
        i += 2U;
      } else if ((b0 & 0xF0U) == 0xE0U && i + 2U < s->len) {
        cp = ((uint32_t)(b0 & 0x0FU) << 12) |
             ((uint32_t)(p[i + 1U] & 0x3FU) << 6) |
             (uint32_t)(p[i + 2U] & 0x3FU);
        i += 3U;
      } else if ((b0 & 0xF8U) == 0xF0U && i + 3U < s->len) {
        cp = ((uint32_t)(b0 & 0x07U) << 18) |
             ((uint32_t)(p[i + 1U] & 0x3FU) << 12) |
             ((uint32_t)(p[i + 2U] & 0x3FU) << 6) |
             (uint32_t)(p[i + 3U] & 0x3FU);
        i += 4U;
      } else {
        cp = 0xFFFDU;
        i += 1U;
      }
    }
    if (cp <= 0xFFFFU) {
      buf[ulen++] = (uint16_t)cp;
    } else if (cp >= 0x10D800U && cp <= 0x10DFFFU) {
      buf[ulen++] = (uint16_t)(cp - 0x100000U);
    } else {
      uint32_t adj = cp - 0x10000U;
      buf[ulen++] = (uint16_t)(0xD800U + (adj >> 10));
      buf[ulen++] = (uint16_t)(0xDC00U + (adj & 0x3FFU));
    }
  }
  if (all_ascii) s->is_ascii = 1U;
  s->u16_len = ulen;
  s->u16_buf = bobj;
  return buf;
}

static sp_val sp_str_from_u16(const uint16_t *u, size_t n) {
  sp_bytes_obj *bobj = sp_alloc_bytes(n * 4U + 1U);
  char *out = (char *)(void *)bobj->data;
  size_t pos = 0U;
  size_t i = 0U;
  while (i < n) {
    uint32_t w = u[i];
    uint32_t cp;
    if (w >= 0xD800U && w <= 0xDBFFU && i + 1U < n && u[i + 1U] >= 0xDC00U && u[i + 1U] <= 0xDFFFU) {
      cp = 0x10000U + (((w - 0xD800U) << 10) | (uint32_t)(u[i + 1U] - 0xDC00U));
      i += 2U;
    } else if (w >= 0xD800U && w <= 0xDFFFU) {
      cp = 0x100000U + w;
      i += 1U;
    } else {
      cp = w;
      i += 1U;
    }
    if (cp < 0x80U) {
      out[pos++] = (char)cp;
    } else if (cp < 0x800U) {
      out[pos++] = (char)(0xC0U | (cp >> 6));
      out[pos++] = (char)(0x80U | (cp & 0x3FU));
    } else if (cp < 0x10000U) {
      out[pos++] = (char)(0xE0U | (cp >> 12));
      out[pos++] = (char)(0x80U | ((cp >> 6) & 0x3FU));
      out[pos++] = (char)(0x80U | (cp & 0x3FU));
    } else {
      out[pos++] = (char)(0xF0U | (cp >> 18));
      out[pos++] = (char)(0x80U | ((cp >> 12) & 0x3FU));
      out[pos++] = (char)(0x80U | ((cp >> 6) & 0x3FU));
      out[pos++] = (char)(0x80U | (cp & 0x3FU));
    }
  }
  return sp_str_lit(out, (uint32_t)pos);
}

static sp_str *sp_req_str(sp_val v) {
  if (!sp_has_tag(v, SP_TAG_STR)) {
    sp_raise_err("domain-error", "Expected String");
  }
  return (sp_str *)sp_as_obj(v);
}

SP_EXPORT("sp_prim_str_append") sp_val sp_prim_str_append(sp_val a, sp_val b) {
  sp_str *sa = sp_req_str(a);
  sp_str *sb = sp_req_str(b);
  if (sa->len == 0U) return b;
  if (sb->len == 0U) return a;
  uint32_t total = sa->len + sb->len;
  sp_str *out = (sp_str *)sp_alloc_obj(SP_TAG_STR, sizeof(sp_str) + (size_t)total + 1U);
  out->len = total;
  __builtin_memcpy(out->data, sa->data, sa->len);
  __builtin_memcpy(out->data + sa->len, sb->data, sb->len);
  out->data[total] = '\0';
  out->is_ascii = (uint8_t)(sa->is_ascii & sb->is_ascii);
  out->u16_len = out->is_ascii ? total : 0U;
  out->u16_buf = NULL;
  return SP_PTR_VAL(out);
}

SP_EXPORT("sp_prim_str_equal") sp_val sp_prim_str_equal(sp_val a, sp_val b) {
  if (a == b && sp_has_tag(a, SP_TAG_STR)) return SP_TRUE;
  return SP_BOOL(sp_str_eq_raw(sp_req_str(a), sp_req_str(b)));
}

static int sp_str_cmp_u16(sp_str *a, sp_str *b) {
  if (sp_str_check_ascii(a) && sp_str_check_ascii(b)) {
    uint32_t mn = (a->len < b->len) ? a->len : b->len;
    int c = (mn > 0U) ? memcmp(a->data, b->data, mn) : 0;
    if (c != 0) return c;
    return (a->len < b->len) ? -1 : ((a->len > b->len) ? 1 : 0);
  }
  const uint16_t *ua = sp_str_ensure_u16(a);
  const uint16_t *ub = sp_str_ensure_u16(b);
  uint32_t mn = (a->u16_len < b->u16_len) ? a->u16_len : b->u16_len;
  for (uint32_t i = 0; i < mn; i++) {
    if (ua[i] != ub[i]) return (ua[i] < ub[i]) ? -1 : 1;
  }
  return (a->u16_len < b->u16_len) ? -1 : ((a->u16_len > b->u16_len) ? 1 : 0);
}

SP_EXPORT("sp_prim_str_lt") sp_val sp_prim_str_lt(sp_val a, sp_val b) {
  return SP_BOOL(sp_str_cmp_u16(sp_req_str(a), sp_req_str(b)) < 0);
}
SP_EXPORT("sp_prim_str_le") sp_val sp_prim_str_le(sp_val a, sp_val b) {
  return SP_BOOL(sp_str_cmp_u16(sp_req_str(a), sp_req_str(b)) <= 0);
}
SP_EXPORT("sp_prim_str_gt") sp_val sp_prim_str_gt(sp_val a, sp_val b) {
  return SP_BOOL(sp_str_cmp_u16(sp_req_str(a), sp_req_str(b)) > 0);
}
SP_EXPORT("sp_prim_str_ge") sp_val sp_prim_str_ge(sp_val a, sp_val b) {
  return SP_BOOL(sp_str_cmp_u16(sp_req_str(a), sp_req_str(b)) >= 0);
}

SP_EXPORT("sp_prim_str_length") sp_val sp_prim_str_length(sp_val s) {
  sp_str *ss = sp_req_str(s);
  if (sp_str_check_ascii(ss)) return SP_FIX((int32_t)ss->len);
  sp_str_ensure_u16(ss);
  return SP_FIX((int32_t)ss->u16_len);
}

SP_EXPORT("sp_prim_str_repeat") sp_val sp_prim_str_repeat(sp_val s, sp_val n) {
  sp_str *ss = sp_req_str(s);
  if (!sp_exact_is_int(n)) {
    sp_raise_err("domain-error", "string-repeat: expected an integer (NumInteger)");
  }
  int64_t cnt = sp_num_to_exact_i64(n, "string-repeat");
  if (cnt < 0 || cnt > 10000000) {
    sp_raise_err("domain-error", "string-repeat: count cannot be negative (NumNonNegative)");
  }
  if (cnt == 0 || ss->len == 0U) return sp_str_lit("", 0U);
  if (cnt == 1) return s;
  uint32_t total = ss->len * (uint32_t)cnt;
  sp_str *out = (sp_str *)sp_alloc_obj(SP_TAG_STR, sizeof(sp_str) + (size_t)total + 1U);
  out->len = total;
  for (int64_t i = 0; i < cnt; i++) {
    __builtin_memcpy(out->data + (size_t)i * ss->len, ss->data, ss->len);
  }
  out->data[total] = '\0';
  out->is_ascii = ss->is_ascii;
  out->u16_len = out->is_ascii ? total : 0U;
  out->u16_buf = NULL;
  return SP_PTR_VAL(out);
}

SP_EXPORT("sp_prim_str_substring") sp_val sp_prim_str_substring(sp_val s, sp_val lo, sp_val hi) {
  sp_str *ss = sp_req_str(s);
  if (!sp_exact_is_int(lo) || !sp_exact_is_int(hi)) {
    sp_raise_err("domain-error", "string-substring: expected an integer (NumInteger)");
  }
  if (SP_IS_TRUE(sp_num_lt_slow(lo, SP_FIX(0))) || SP_IS_TRUE(sp_num_lt_slow(hi, lo))) {
    sp_raise_err("index-out-of-bounds", "string-substring out of bounds");
  }
  if (sp_str_check_ascii(ss)) {
    if (SP_IS_TRUE(sp_num_gt_slow(hi, SP_FIX((int32_t)ss->len)))) {
      sp_raise_err("index-out-of-bounds", "string-substring out of bounds");
    }
    int64_t l = sp_num_to_exact_i64(lo, "string-substring");
    int64_t h = sp_num_to_exact_i64(hi, "string-substring");
    if (l == 0 && (uint32_t)h == ss->len) return s;
    return sp_str_lit_ascii(ss->data + l, (uint32_t)(h - l));
  }
  const uint16_t *u = sp_str_ensure_u16(ss);
  if (SP_IS_TRUE(sp_num_gt_slow(hi, SP_FIX((int32_t)ss->u16_len)))) {
    sp_raise_err("index-out-of-bounds", "string-substring out of bounds");
  }
  int64_t l = sp_num_to_exact_i64(lo, "string-substring");
  int64_t h = sp_num_to_exact_i64(hi, "string-substring");
  return sp_str_from_u16(u + l, (size_t)(h - l));
}

SP_EXPORT("sp_prim_str_char_at") sp_val sp_prim_str_char_at(sp_val s, sp_val idx) {
  sp_str *ss = sp_req_str(s);
  if (!sp_exact_is_int(idx)) {
    sp_raise_err("domain-error", "string-char-at: expected an integer (NumInteger)");
  }
  if (SP_IS_TRUE(sp_num_lt_slow(idx, SP_FIX(0)))) {
    sp_raise_err("index-out-of-bounds", "string-char-at out of bounds");
  }
  if (sp_str_check_ascii(ss)) {
    if (SP_IS_TRUE(sp_num_ge_slow(idx, SP_FIX((int32_t)ss->len)))) {
      sp_raise_err("index-out-of-bounds", "string-char-at out of bounds");
    }
    int64_t i = sp_num_to_exact_i64(idx, "string-char-at");
    return sp_str_lit_ascii(ss->data + i, 1U);
  }
  const uint16_t *u = sp_str_ensure_u16(ss);
  if (SP_IS_TRUE(sp_num_ge_slow(idx, SP_FIX((int32_t)ss->u16_len)))) {
    sp_raise_err("index-out-of-bounds", "string-char-at out of bounds");
  }
  int64_t i = sp_num_to_exact_i64(idx, "string-char-at");
  return sp_str_from_u16(u + i, 1U);
}

static int64_t sp_u16_index_of_from(sp_str *hay, sp_str *needle, uint32_t start_pos) {
  if (needle->len == 0U) return (int64_t)start_pos;
  if (sp_str_check_ascii(hay) && sp_str_check_ascii(needle)) {
    if (start_pos + needle->len > hay->len) return -1;
    char c0 = needle->data[0];
    if (needle->len == 1U) {
      for (uint32_t i = start_pos; i < hay->len; i++) {
        if (hay->data[i] == c0) return (int64_t)i;
      }
      return -1;
    }
    for (uint32_t i = start_pos; i + needle->len <= hay->len; i++) {
      if (hay->data[i] == c0 && memcmp(hay->data + i, needle->data, needle->len) == 0) {
        return (int64_t)i;
      }
    }
    return -1;
  }
  const uint16_t *hu = sp_str_ensure_u16(hay);
  const uint16_t *nu = sp_str_ensure_u16(needle);
  if (start_pos + needle->u16_len > hay->u16_len) return -1;
  for (uint32_t i = start_pos; i + needle->u16_len <= hay->u16_len; i++) {
    if (memcmp(hu + i, nu, (size_t)needle->u16_len * sizeof(uint16_t)) == 0) {
      return (int64_t)i;
    }
  }
  return -1;
}

static int64_t sp_u16_index_of(sp_str *hay, sp_str *needle) {
  return sp_u16_index_of_from(hay, needle, 0U);
}

SP_EXPORT("sp_prim_str_contains") sp_val sp_prim_str_contains(sp_val s, sp_val needle) {
  return SP_BOOL(sp_u16_index_of(sp_req_str(s), sp_req_str(needle)) >= 0);
}

SP_EXPORT("sp_prim_str_starts_with") sp_val sp_prim_str_starts_with(sp_val s, sp_val pref) {
  sp_str *ss = sp_req_str(s);
  sp_str *pp = sp_req_str(pref);
  if (pp->len == 0U) return SP_TRUE;
  if (sp_str_check_ascii(ss) && sp_str_check_ascii(pp)) {
    return SP_BOOL(pp->len <= ss->len && memcmp(ss->data, pp->data, pp->len) == 0);
  }
  const uint16_t *su = sp_str_ensure_u16(ss);
  const uint16_t *pu = sp_str_ensure_u16(pp);
  return SP_BOOL(pp->u16_len <= ss->u16_len && memcmp(su, pu, (size_t)pp->u16_len * sizeof(uint16_t)) == 0);
}

SP_EXPORT("sp_prim_str_ends_with") sp_val sp_prim_str_ends_with(sp_val s, sp_val suf) {
  sp_str *ss = sp_req_str(s);
  sp_str *pp = sp_req_str(suf);
  if (pp->len == 0U) return SP_TRUE;
  if (sp_str_check_ascii(ss) && sp_str_check_ascii(pp)) {
    return SP_BOOL(pp->len <= ss->len && memcmp(ss->data + (ss->len - pp->len), pp->data, pp->len) == 0);
  }
  const uint16_t *su = sp_str_ensure_u16(ss);
  const uint16_t *pu = sp_str_ensure_u16(pp);
  return SP_BOOL(
    pp->u16_len <= ss->u16_len &&
    memcmp(su + (ss->u16_len - pp->u16_len), pu, (size_t)pp->u16_len * sizeof(uint16_t)) == 0
  );
}

SP_EXPORT("sp_prim_str_index_of") sp_val sp_prim_str_index_of(sp_val s, sp_val needle) {
  return sp_exact_i64(sp_u16_index_of(sp_req_str(s), sp_req_str(needle)));
}

SP_EXPORT("sp_prim_str_find") sp_val sp_prim_str_find(sp_val s, sp_val needle) {
  sp_str *ss = sp_req_str(s);
  sp_str *nn = sp_req_str(needle);
  int64_t idx = sp_u16_index_of(ss, nn);
  if (idx < 0) {
    sp_sbuf sb;
    sp_sb_init(&sb);
    sp_sb_puts(&sb, "string-find: \"");
    sp_sb_puts_n(&sb, nn->data, nn->len);
    sp_sb_puts(&sb, "\" not found in \"");
    sp_sb_puts_n(&sb, ss->data, ss->len);
    sp_sb_putc(&sb, '"');
    sp_raise_err("domain-error", (const char *)sb.obj->data);
  }
  return sp_exact_i64(idx);
}

SP_EXPORT("sp_prim_str_replace") sp_val sp_prim_str_replace(sp_val s, sp_val find, sp_val repl) {
  sp_str *ss = sp_req_str(s);
  sp_str *ff = sp_req_str(find);
  sp_str *rr = sp_req_str(repl);
  const uint16_t *su = sp_str_ensure_u16(ss);
  const uint16_t *fu = sp_str_ensure_u16(ff);
  const uint16_t *ru = sp_str_ensure_u16(rr);

  if (ff->u16_len == 0U) {
    if (ss->u16_len == 0U) return sp_str_lit("", 0U);
    size_t out_cap = (size_t)ss->u16_len + (size_t)(ss->u16_len - 1U) * (size_t)rr->u16_len;
    sp_bytes_obj *bobj = sp_alloc_bytes(out_cap * sizeof(uint16_t));
    uint16_t *out = (uint16_t *)(void *)bobj->data;
    size_t pos = 0U;
    out[pos++] = su[0];
    for (uint32_t i = 1U; i < ss->u16_len; i++) {
      if (rr->u16_len > 0U) {
        __builtin_memcpy(out + pos, ru, (size_t)rr->u16_len * sizeof(uint16_t));
        pos += rr->u16_len;
      }
      out[pos++] = su[i];
    }
    return sp_str_from_u16(out, pos);
  }

  size_t cap = (size_t)ss->u16_len + 16U;
  sp_bytes_obj *bobj = sp_alloc_bytes(cap * sizeof(uint16_t));
  uint16_t *out = (uint16_t *)(void *)bobj->data;
  size_t pos = 0U;
  uint32_t i = 0U;
  while (i < ss->u16_len) {
    if (i + ff->u16_len <= ss->u16_len &&
        memcmp(su + i, fu, (size_t)ff->u16_len * sizeof(uint16_t)) == 0) {
      if (pos + rr->u16_len > cap) {
        size_t new_cap = (pos + rr->u16_len) * 2U + 16U;
        sp_bytes_obj *nb = sp_alloc_bytes(new_cap * sizeof(uint16_t));
        __builtin_memcpy(nb->data, out, pos * sizeof(uint16_t));
        bobj = nb;
        out = (uint16_t *)(void *)bobj->data;
        cap = new_cap;
      }
      if (rr->u16_len > 0U) {
        __builtin_memcpy(out + pos, ru, (size_t)rr->u16_len * sizeof(uint16_t));
        pos += rr->u16_len;
      }
      i += ff->u16_len;
    } else {
      if (pos + 1U > cap) {
        size_t new_cap = cap * 2U + 16U;
        sp_bytes_obj *nb = sp_alloc_bytes(new_cap * sizeof(uint16_t));
        __builtin_memcpy(nb->data, out, pos * sizeof(uint16_t));
        bobj = nb;
        out = (uint16_t *)(void *)bobj->data;
        cap = new_cap;
      }
      out[pos++] = su[i++];
    }
  }
  return sp_str_from_u16(out, pos);
}

SP_EXPORT("sp_prim_str_explode") sp_val sp_prim_str_explode(sp_val s) {
  sp_str *ss = sp_req_str(s);
  sp_val acc = sp_rt_list_empty();
  if (sp_str_check_ascii(ss)) {
    for (uint32_t i = ss->len; i > 0U; i--) {
      acc = sp_rt_list_link(sp_str_lit(ss->data + (i - 1U), 1U), acc);
    }
    return acc;
  }
  const uint16_t *u = sp_str_ensure_u16(ss);
  for (uint32_t i = ss->u16_len; i > 0U; i--) {
    acc = sp_rt_list_link(sp_str_from_u16(u + (i - 1U), 1U), acc);
  }
  return acc;
}

SP_EXPORT("sp_prim_str_split") sp_val sp_prim_str_split(sp_val s, sp_val sep, sp_val all) {
  sp_str *ss = sp_req_str(s);
  sp_str *sp = sp_req_str(sep);
  uint32_t slen = sp_str_check_ascii(ss) ? ss->len : (sp_str_ensure_u16(ss), ss->u16_len);
  uint32_t plen = sp_str_check_ascii(sp) ? sp->len : (sp_str_ensure_u16(sp), sp->u16_len);

  if (!SP_IS_TRUE(all)) {
    int64_t idx = sp_u16_index_of(ss, sp);
    if (idx < 0) {
      return sp_rt_list_link(s, sp_rt_list_empty());
    }
    sp_val left = sp_prim_str_substring(s, SP_FIX(0), SP_FIX((int32_t)idx));
    sp_val right = sp_prim_str_substring(s, SP_FIX((int32_t)idx + (int32_t)plen), SP_FIX((int32_t)slen));
    return sp_rt_list_link(left, sp_rt_list_link(right, sp_rt_list_empty()));
  }

  if (plen == 0U) {
    return sp_prim_str_explode(s);
  }

  uint32_t cap = 16U;
  uint32_t count = 0U;
  sp_valvec_obj *parts = sp_alloc_valvec(cap);
  uint32_t cur = 0U;
  for (;;) {
    int64_t idx = sp_u16_index_of_from(ss, sp, cur);
    if (count >= cap) {
      cap *= 2U;
      sp_valvec_obj *nv = sp_alloc_valvec(cap);
      __builtin_memcpy(nv->elems, parts->elems, (size_t)count * sizeof(sp_val));
      parts = nv;
    }
    if (idx < 0) {
      parts->elems[count++] = sp_prim_str_substring(s, SP_FIX((int32_t)cur), SP_FIX((int32_t)slen));
      break;
    }
    parts->elems[count++] = sp_prim_str_substring(s, SP_FIX((int32_t)cur), SP_FIX((int32_t)idx));
    cur = (uint32_t)idx + plen;
  }
  return sp_rt_list_from_array(count, parts->elems);
}

SP_EXPORT("sp_prim_str_to_upper") sp_val sp_prim_str_to_upper(sp_val s) {
  sp_str *ss = sp_req_str(s);
  if (sp_str_check_ascii(ss)) {
    sp_str *out = (sp_str *)sp_alloc_obj(SP_TAG_STR, sizeof(sp_str) + (size_t)ss->len + 1U);
    out->len = ss->len;
    for (uint32_t i = 0; i < ss->len; i++) {
      char c = ss->data[i];
      out->data[i] = (c >= 'a' && c <= 'z') ? (char)(c - 32) : c;
    }
    out->data[ss->len] = '\0';
    out->is_ascii = 1U;
    out->u16_len = ss->len;
    out->u16_buf = NULL;
    return SP_PTR_VAL(out);
  }
  return sp_host_str_case(1, ss->data, ss->len);
}

SP_EXPORT("sp_prim_str_to_lower") sp_val sp_prim_str_to_lower(sp_val s) {
  sp_str *ss = sp_req_str(s);
  if (sp_str_check_ascii(ss)) {
    sp_str *out = (sp_str *)sp_alloc_obj(SP_TAG_STR, sizeof(sp_str) + (size_t)ss->len + 1U);
    out->len = ss->len;
    for (uint32_t i = 0; i < ss->len; i++) {
      char c = ss->data[i];
      out->data[i] = (c >= 'A' && c <= 'Z') ? (char)(c + 32) : c;
    }
    out->data[ss->len] = '\0';
    out->is_ascii = 1U;
    out->u16_len = ss->len;
    out->u16_buf = NULL;
    return SP_PTR_VAL(out);
  }
  return sp_host_str_case(0, ss->data, ss->len);
}

static bool sp_is_ascii_ws(unsigned char c) {
  return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f' || c == '\v';
}

static void sp_trim_ws(const char *s, size_t len, size_t *out_lo, size_t *out_hi) {
  size_t lo = 0U;
  size_t hi = len;
  while (lo < hi && sp_is_ascii_ws((unsigned char)s[lo])) lo++;
  while (hi > lo && sp_is_ascii_ws((unsigned char)s[hi - 1U])) hi--;
  *out_lo = lo;
  *out_hi = hi;
}

SP_EXPORT("sp_prim_str_is_number") sp_val sp_prim_str_is_number(sp_val s) {
  sp_str *ss = sp_req_str(s);
  size_t lo = 0U;
  size_t hi = 0U;
  sp_trim_ws(ss->data, ss->len, &lo, &hi);
  if (lo >= hi) return SP_FALSE;
  sp_val dummy = SP_UNINIT;
  return SP_BOOL(sp_parse_pyret_num_str(ss->data + lo, hi - lo, &dummy) == 1);
}

SP_EXPORT("sp_prim_str_parse_num") sp_val sp_prim_str_parse_num(sp_val s) {
  sp_str *ss = sp_req_str(s);
  size_t lo = 0U;
  size_t hi = 0U;
  sp_trim_ws(ss->data, ss->len, &lo, &hi);
  sp_val out = SP_UNINIT;
  if (lo >= hi || sp_parse_pyret_num_str(ss->data + lo, hi - lo, &out) != 1) {
    sp_raise_err("domain-error", "string-to-number: invalid number string");
  }
  return out;
}

SP_EXPORT("sp_prim_str_to_number") sp_val sp_prim_str_to_number(sp_val s) {
  sp_str *ss = sp_req_str(s);
  size_t lo = 0U;
  size_t hi = 0U;
  sp_trim_ws(ss->data, ss->len, &lo, &hi);
  sp_val out = SP_UNINIT;
  if (lo < hi && sp_parse_pyret_num_str(ss->data + lo, hi - lo, &out) == 1) {
    return sp_rt_option_some(out);
  }
  return sp_rt_option_none();
}

SP_EXPORT("sp_prim_str_to_code_point") sp_val sp_prim_str_to_code_point(sp_val s) {
  sp_str *ss = sp_req_str(s);
  if (sp_str_check_ascii(ss)) {
    if (ss->len != 1U) {
      sp_raise_err("domain-error", "string-to-code-point: expected string of length exactly one");
    }
    return SP_FIX((int32_t)(unsigned char)ss->data[0]);
  }
  const uint16_t *u = sp_str_ensure_u16(ss);
  if (ss->u16_len != 1U) {
    sp_raise_err("domain-error", "string-to-code-point: expected string of length exactly one");
  }
  return SP_FIX((int32_t)u[0]);
}

SP_EXPORT("sp_prim_str_from_code_point") sp_val sp_prim_str_from_code_point(sp_val n) {
  if (!sp_exact_is_int(n) || SP_IS_TRUE(sp_num_lt_slow(n, SP_FIX(0)))) {
    sp_raise_err("domain-error", "string-from-code-point: expected a Natural Number (NumInteger, NumNonNegative)");
  }
  if (SP_IS_TRUE(sp_num_gt_slow(n, SP_FIX(65535)))) {
    sp_raise_err("domain-error", "string-from-code-point: Invalid code point");
  }
  uint16_t u = (uint16_t)sp_num_to_exact_i64(n, "string-from-code-point");
  return sp_str_from_u16(&u, 1U);
}

SP_EXPORT("sp_prim_str_to_code_points") sp_val sp_prim_str_to_code_points(sp_val s) {
  sp_str *ss = sp_req_str(s);
  sp_val acc = sp_rt_list_empty();
  if (sp_str_check_ascii(ss)) {
    for (uint32_t i = ss->len; i > 0U; i--) {
      acc = sp_rt_list_link(SP_FIX((int32_t)(unsigned char)ss->data[i - 1U]), acc);
    }
    return acc;
  }
  const uint16_t *u = sp_str_ensure_u16(ss);
  for (uint32_t i = ss->u16_len; i > 0U; i--) {
    acc = sp_rt_list_link(SP_FIX((int32_t)u[i - 1U]), acc);
  }
  return acc;
}

static uint32_t sp_unroll_list_to_valvec(sp_val lst, sp_valvec_obj **out_vec) {
  uint32_t cap = 16U;
  uint32_t len = 0U;
  sp_valvec_obj *vec = sp_alloc_valvec(cap);
  sp_val cur = lst;
  while (sp_has_tag(cur, SP_TAG_ADT)) {
    sp_adt *a = (sp_adt *)sp_as_obj(cur);
    if (a->is_singleton || a->nargs != 2) break;
    if (len >= cap) {
      cap *= 2U;
      sp_valvec_obj *nv = sp_alloc_valvec(cap);
      __builtin_memcpy(nv->elems, vec->elems, (size_t)len * sizeof(sp_val));
      vec = nv;
    }
    vec->elems[len++] = a->fields[0];
    cur = a->fields[1];
  }
  *out_vec = vec;
  return len;
}

SP_EXPORT("sp_prim_str_from_code_points") sp_val sp_prim_str_from_code_points(sp_val lst) {
  sp_valvec_obj *vec = NULL;
  uint32_t n = sp_unroll_list_to_valvec(lst, &vec);
  sp_bytes_obj *ubuf = sp_alloc_bytes((size_t)(n + 1U) * sizeof(uint16_t));
  uint16_t *u = (uint16_t *)(void *)ubuf->data;
  for (uint32_t i = 0; i < n; i++) {
    sp_val cp = vec->elems[i];
    if (!sp_exact_is_int(cp) || SP_IS_TRUE(sp_num_lt_slow(cp, SP_FIX(0)))) {
      sp_raise_err("domain-error", "string-from-code-point: expected a Natural Number (NumInteger, NumNonNegative)");
    }
    if (SP_IS_TRUE(sp_num_gt_slow(cp, SP_FIX(65535)))) {
      sp_raise_err("domain-error", "string-from-code-point: Invalid code point");
    }
    u[i] = (uint16_t)sp_num_to_exact_i64(cp, "string-from-code-points");
  }
  return sp_str_from_u16(u, n);
}

SP_EXPORT("sp_alloc_closure") sp_closure *sp_alloc_closure(
  void *code,
  int32_t arity,
  int32_t env_len,
  const char *name
) {
  size_t env_cnt = (size_t)(env_len > 0 ? env_len : 0);
  size_t name_extra = name ? (sp_strlen(name) + 1U) : 0U;
  sp_closure *c = (sp_closure *)sp_alloc_obj(
    SP_TAG_CLOSURE,
    sizeof(sp_closure) + env_cnt * sizeof(sp_val) + name_extra
  );
  c->code = code;
  c->arity = arity;
  c->env_len = env_len;
  for (size_t i = 0; i < env_cnt; i++) {
    c->env[i] = SP_UNINIT;
  }
  if (name) {
    char *ndst = (char *)(void *)(c->env + env_cnt);
    __builtin_memcpy(ndst, name, name_extra);
    c->name = ndst;
  } else {
    c->name = NULL;
  }
  return c;
}

SP_EXPORT("sp_mk_closure") sp_val sp_mk_closure(
  void *code,
  int32_t arity,
  int32_t env_len,
  const char *name,
  const sp_val *env
) {
  sp_closure *c = sp_alloc_closure(code, arity, env_len, name);
  if (env_len > 0 && env != NULL) {
    __builtin_memcpy(c->env, env, (size_t)env_len * sizeof(sp_val));
  }
  return SP_PTR_VAL(c);
}

SP_EXPORT("sp_alloc_meth") sp_meth *sp_alloc_meth(void *code, int32_t arity, int32_t env_len) {
  size_t env_cnt = (size_t)(env_len > 0 ? env_len : 0);
  sp_meth *m = (sp_meth *)sp_alloc_obj(
    SP_TAG_METH,
    sizeof(sp_meth) + env_cnt * sizeof(sp_val)
  );
  m->code = code;
  m->arity = arity;
  m->env_len = env_len;
  m->name = NULL;
  for (size_t i = 0; i < env_cnt; i++) {
    m->env[i] = SP_UNINIT;
  }
  return m;
}

SP_EXPORT("sp_mk_meth") sp_val sp_mk_meth(void *code, int32_t arity, int32_t env_len, const sp_val *env) {
  sp_meth *m = sp_alloc_meth(code, arity, env_len);
  if (env_len > 0 && env != NULL) {
    __builtin_memcpy(m->env, env, (size_t)env_len * sizeof(sp_val));
  }
  return SP_PTR_VAL(m);
}

static sp_val sp_bound_meth_0(sp_closure *w) {
  sp_meth *m = (sp_meth *)sp_as_obj(w->env[0]);
  return ((sp_fn1)m->code)((sp_closure *)m, w->env[1]);
}
static sp_val sp_bound_meth_1(sp_closure *w, sp_val a0) {
  sp_meth *m = (sp_meth *)sp_as_obj(w->env[0]);
  return ((sp_fn2)m->code)((sp_closure *)m, a0, w->env[1]);
}
static sp_val sp_bound_meth_2(sp_closure *w, sp_val a0, sp_val a1) {
  sp_meth *m = (sp_meth *)sp_as_obj(w->env[0]);
  return ((sp_fn3)m->code)((sp_closure *)m, a0, a1, w->env[1]);
}
static sp_val sp_bound_meth_3(sp_closure *w, sp_val a0, sp_val a1, sp_val a2) {
  sp_meth *m = (sp_meth *)sp_as_obj(w->env[0]);
  return ((sp_fn4)m->code)((sp_closure *)m, a0, a1, a2, w->env[1]);
}
static sp_val sp_bound_meth_4(sp_closure *w, sp_val a0, sp_val a1, sp_val a2, sp_val a3) {
  sp_meth *m = (sp_meth *)sp_as_obj(w->env[0]);
  return ((sp_fn5)m->code)((sp_closure *)m, a0, a1, a2, a3, w->env[1]);
}
static sp_val sp_bound_meth_5(sp_closure *w, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4) {
  sp_meth *m = (sp_meth *)sp_as_obj(w->env[0]);
  return ((sp_fn6)m->code)((sp_closure *)m, a0, a1, a2, a3, a4, w->env[1]);
}
static sp_val sp_bound_meth_6(sp_closure *w, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4, sp_val a5) {
  sp_meth *m = (sp_meth *)sp_as_obj(w->env[0]);
  sp_val argv[7] = {a0, a1, a2, a3, a4, a5, w->env[1]};
  return ((sp_fnN)m->code)((sp_closure *)m, argv);
}
static sp_val sp_bound_meth_N(sp_closure *w, const sp_val *argv) {
  sp_meth *m = (sp_meth *)sp_as_obj(w->env[0]);
  int32_t ar = m->arity;
  sp_valvec_obj *buf = sp_alloc_valvec((uint32_t)(ar + 1));
  if (ar > 0) {
    __builtin_memcpy(buf->elems, argv, (size_t)ar * sizeof(sp_val));
  }
  buf->elems[ar] = w->env[1];
  return ((sp_fnN)m->code)((sp_closure *)m, buf->elems);
}

SP_EXPORT("sp_bind_meth") sp_val sp_bind_meth(sp_meth *m, sp_val self_val) {
  void *tramp = NULL;
  switch (m->arity) {
    case 0: tramp = (void *)&sp_bound_meth_0; break;
    case 1: tramp = (void *)&sp_bound_meth_1; break;
    case 2: tramp = (void *)&sp_bound_meth_2; break;
    case 3: tramp = (void *)&sp_bound_meth_3; break;
    case 4: tramp = (void *)&sp_bound_meth_4; break;
    case 5: tramp = (void *)&sp_bound_meth_5; break;
    case 6: tramp = (void *)&sp_bound_meth_6; break;
    default: tramp = (void *)&sp_bound_meth_N; break;
  }
  sp_val env[2] = {SP_PTR_VAL(m), self_val};
  return sp_mk_closure(tramp, m->arity, 2, NULL, env);
}

static sp_closure *sp_req_closure_arity(sp_val fn_val, int32_t argc) {
  if (!sp_has_tag(fn_val, SP_TAG_CLOSURE)) {
    sp_raise_err("domain-error", "Application of non-function");
  }
  sp_closure *c = (sp_closure *)sp_as_obj(fn_val);
  if (c->arity != argc) {
    sp_raise_err("domain-error", "Function arity mismatch");
  }
  return c;
}

SP_EXPORT("sp_apply") sp_val sp_apply(sp_val fn_val, int32_t argc, const sp_val *argv) {
  sp_closure *c = sp_req_closure_arity(fn_val, argc);
  switch (argc) {
    case 0: return ((sp_fn0)c->code)(c);
    case 1: return ((sp_fn1)c->code)(c, argv[0]);
    case 2: return ((sp_fn2)c->code)(c, argv[0], argv[1]);
    case 3: return ((sp_fn3)c->code)(c, argv[0], argv[1], argv[2]);
    case 4: return ((sp_fn4)c->code)(c, argv[0], argv[1], argv[2], argv[3]);
    case 5: return ((sp_fn5)c->code)(c, argv[0], argv[1], argv[2], argv[3], argv[4]);
    case 6: return ((sp_fn6)c->code)(c, argv[0], argv[1], argv[2], argv[3], argv[4], argv[5]);
    default: return ((sp_fnN)c->code)(c, argv);
  }
}

SP_EXPORT("sp_call0") sp_val sp_call0(sp_val fn_val) {
  sp_closure *c = sp_req_closure_arity(fn_val, 0);
  return ((sp_fn0)c->code)(c);
}

SP_EXPORT("sp_call1") sp_val sp_call1(sp_val fn_val, sp_val a0) {
  sp_closure *c = sp_req_closure_arity(fn_val, 1);
  return ((sp_fn1)c->code)(c, a0);
}

SP_EXPORT("sp_call2") sp_val sp_call2(sp_val fn_val, sp_val a0, sp_val a1) {
  sp_closure *c = sp_req_closure_arity(fn_val, 2);
  return ((sp_fn2)c->code)(c, a0, a1);
}

SP_EXPORT("sp_call3") sp_val sp_call3(sp_val fn_val, sp_val a0, sp_val a1, sp_val a2) {
  sp_closure *c = sp_req_closure_arity(fn_val, 3);
  return ((sp_fn3)c->code)(c, a0, a1, a2);
}

SP_EXPORT("sp_call4") sp_val sp_call4(sp_val fn_val, sp_val a0, sp_val a1, sp_val a2, sp_val a3) {
  sp_closure *c = sp_req_closure_arity(fn_val, 4);
  return ((sp_fn4)c->code)(c, a0, a1, a2, a3);
}

SP_EXPORT("sp_call5") sp_val sp_call5(sp_val fn_val, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4) {
  sp_closure *c = sp_req_closure_arity(fn_val, 5);
  return ((sp_fn5)c->code)(c, a0, a1, a2, a3, a4);
}

SP_EXPORT("sp_call6") sp_val sp_call6(sp_val fn_val, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4, sp_val a5) {
  sp_closure *c = sp_req_closure_arity(fn_val, 6);
  return ((sp_fn6)c->code)(c, a0, a1, a2, a3, a4, a5);
}

SP_EXPORT("sp_scratch_argv") sp_val *sp_scratch_argv(int32_t count) {
  uint32_t need = (count > 0) ? (uint32_t)count : 1U;
  if (!g_scratch_argv_vec || g_scratch_argv_vec->count < need) {
    g_scratch_argv_vec = sp_alloc_valvec(need);
  }
  return g_scratch_argv_vec->elems;
}

SP_EXPORT("sp_get_singleton") sp_val sp_get_singleton(int32_t adt_id, int32_t var_idx) {
  if (g_singletons && adt_id >= 0 && (uint32_t)adt_id < g_singletons->count) {
    sp_valvec_obj *row = (sp_valvec_obj *)g_singletons->ptrs[adt_id];
    if (row && var_idx >= 0 && (uint32_t)var_idx < row->count && !SP_IS_UNINIT(row->elems[var_idx])) {
      return row->elems[var_idx];
    }
  }
  sp_raise_err("domain-error", "Invalid ADT singleton");
}

SP_EXPORT("sp_mk_adt") sp_val sp_mk_adt(int32_t adt_id, int32_t var_idx, int32_t nargs, const sp_val *args) {
  size_t cnt = (size_t)(nargs > 0 ? nargs : 0);
  sp_adt *a = (sp_adt *)sp_alloc_obj(SP_TAG_ADT, sizeof(sp_adt) + cnt * sizeof(sp_val));
  a->adt_id = adt_id;
  a->var_idx = var_idx;
  a->var_name = (adt_id >= 0 && adt_id < g_num_adts && g_adts &&
                 var_idx >= 0 && var_idx < g_adts[adt_id].nvariants &&
                 g_adts[adt_id].variants[var_idx].name)
                  ? g_adts[adt_id].variants[var_idx].name
                  : "variant";
  a->is_singleton = 0;
  a->nargs = nargs;
  a->aux_cache = SP_UNINIT;
  if (nargs > 0 && args != NULL) {
    __builtin_memcpy(a->fields, args, cnt * sizeof(sp_val));
  } else {
    for (size_t i = 0; i < cnt; i++) a->fields[i] = SP_UNINIT;
  }
  return SP_PTR_VAL(a);
}

SP_EXPORT("sp_mk_adt1") sp_val sp_mk_adt1(int32_t adt_id, int32_t var_idx, sp_val a0) {
  sp_val args[1] = {a0};
  return sp_mk_adt(adt_id, var_idx, 1, args);
}
SP_EXPORT("sp_mk_adt2") sp_val sp_mk_adt2(int32_t adt_id, int32_t var_idx, sp_val a0, sp_val a1) {
  sp_val args[2] = {a0, a1};
  return sp_mk_adt(adt_id, var_idx, 2, args);
}
SP_EXPORT("sp_mk_adt3") sp_val sp_mk_adt3(int32_t adt_id, int32_t var_idx, sp_val a0, sp_val a1, sp_val a2) {
  sp_val args[3] = {a0, a1, a2};
  return sp_mk_adt(adt_id, var_idx, 3, args);
}
SP_EXPORT("sp_mk_adt4") sp_val sp_mk_adt4(int32_t adt_id, int32_t var_idx, sp_val a0, sp_val a1, sp_val a2, sp_val a3) {
  sp_val args[4] = {a0, a1, a2, a3};
  return sp_mk_adt(adt_id, var_idx, 4, args);
}

SP_EXPORT("sp_is_adt") int32_t sp_is_adt(sp_val v, int32_t adt_id) {
  return (sp_has_tag(v, SP_TAG_ADT) && ((sp_adt *)sp_as_obj(v))->adt_id == adt_id) ? 1 : 0;
}

SP_EXPORT("sp_is_variant") int32_t sp_is_variant(sp_val v, int32_t adt_id, int32_t var_idx) {
  if (!sp_has_tag(v, SP_TAG_ADT)) return 0;
  sp_adt *a = (sp_adt *)sp_as_obj(v);
  return (a->adt_id == adt_id && a->var_idx == var_idx) ? 1 : 0;
}

SP_EXPORT("sp_adt_check_variant") sp_adt *sp_adt_check_variant(sp_val v, int32_t adt_id, int32_t var_idx) {
  if (!sp_is_variant(v, adt_id, var_idx)) {
    sp_raise_err("domain-error", "Expected ADT variant");
  }
  return (sp_adt *)sp_as_obj(v);
}

SP_EXPORT("sp_cases_miss") _Noreturn void sp_cases_miss(void) {
  sp_raise_user(sp_str_cstr("cases: unmatched variant"));
}

static int32_t sp_find_std_adt(const char *adt_name, const char *first_var) {
  for (int32_t i = 0; i < g_num_adts; i++) {
    if (g_adts && g_adts[i].name && sp_strcmp(g_adts[i].name, adt_name) == 0 &&
        g_adts[i].nvariants >= 2 &&
        g_adts[i].variants[0].name && sp_strcmp(g_adts[i].variants[0].name, first_var) == 0) {
      return i;
    }
  }
  sp_raise_err("domain-error", "Standard ADT not registered");
}

SP_EXPORT("sp_rt_list_empty") sp_val sp_rt_list_empty(void) {
  if (g_cached_list_adt < 0) g_cached_list_adt = sp_find_std_adt("List", "empty");
  return sp_get_singleton(g_cached_list_adt, 0);
}

SP_EXPORT("sp_rt_list_link") sp_val sp_rt_list_link(sp_val first, sp_val rest) {
  if (g_cached_list_adt < 0) g_cached_list_adt = sp_find_std_adt("List", "empty");
  return sp_mk_adt2(g_cached_list_adt, 1, first, rest);
}

sp_val sp_rt_list_from_array(size_t n, const sp_val *items) {
  sp_val acc = sp_rt_list_empty();
  for (size_t i = n; i > 0U; i--) {
    acc = sp_rt_list_link(items[i - 1U], acc);
  }
  return acc;
}

SP_EXPORT("sp_rt_option_none") sp_val sp_rt_option_none(void) {
  if (g_cached_option_adt < 0) g_cached_option_adt = sp_find_std_adt("Option", "none");
  return sp_get_singleton(g_cached_option_adt, 0);
}

SP_EXPORT("sp_rt_option_some") sp_val sp_rt_option_some(sp_val v) {
  if (g_cached_option_adt < 0) g_cached_option_adt = sp_find_std_adt("Option", "none");
  return sp_mk_adt1(g_cached_option_adt, 1, v);
}

SP_EXPORT("sp_mk_tuple") sp_val sp_mk_tuple(int32_t len, const sp_val *elems) {
  size_t cnt = (size_t)(len > 0 ? len : 0);
  sp_tuple *t = (sp_tuple *)sp_alloc_obj(SP_TAG_TUPLE, sizeof(sp_tuple) + cnt * sizeof(sp_val));
  t->len = len;
  if (cnt > 0U && elems != NULL) {
    __builtin_memcpy(t->elems, elems, cnt * sizeof(sp_val));
  } else {
    for (size_t i = 0; i < cnt; i++) t->elems[i] = SP_UNINIT;
  }
  return SP_PTR_VAL(t);
}

SP_EXPORT("sp_mk_record") sp_val sp_mk_record(int32_t len, const sp_field_entry *fields) {
  size_t cnt = (size_t)(len > 0 ? len : 0);
  size_t names_bytes = 0U;
  for (size_t i = 0; i < cnt; i++) {
    names_bytes += sp_strlen(fields[i].name) + 1U;
  }
  sp_record *r = (sp_record *)sp_alloc_obj(
    SP_TAG_RECORD,
    sizeof(sp_record) + cnt * sizeof(sp_field_entry) + names_bytes
  );
  r->len = len;
  char *str_dst = (char *)(void *)(r->fields + cnt);
  for (size_t i = 0; i < cnt; i++) {
    const char *nm = fields[i].name ? fields[i].name : "";
    size_t nlen = sp_strlen(nm) + 1U;
    __builtin_memcpy(str_dst, nm, nlen);
    r->fields[i].name = str_dst;
    r->fields[i].pad32 = 0U;
    r->fields[i].val = fields[i].val;
    str_dst += nlen;
  }
  return SP_PTR_VAL(r);
}

bool sp_record_lookup(sp_val obj, const char *field, sp_val *out_val) {
  if (!sp_has_tag(obj, SP_TAG_RECORD)) return false;
  sp_record *r = (sp_record *)sp_as_obj(obj);
  for (int32_t i = 0; i < r->len; i++) {
    if (sp_strcmp(r->fields[i].name, field) == 0) {
      if (out_val) *out_val = r->fields[i].val;
      return true;
    }
  }
  return false;
}

SP_EXPORT("sp_get_field") sp_val sp_get_field(sp_val obj, const char *field) {
  if (!sp_has_tag(obj, SP_TAG_RECORD)) {
    sp_raise_err("field-not-found", "Field lookup on non-record");
  }
  sp_record *r = (sp_record *)sp_as_obj(obj);
  for (int32_t i = 0; i < r->len; i++) {
    if (sp_strcmp(r->fields[i].name, field) == 0) {
      sp_val val = r->fields[i].val;
      if (sp_has_tag(val, SP_TAG_METH)) {
        return sp_bind_meth((sp_meth *)sp_as_obj(val), obj);
      }
      return val;
    }
  }
  sp_raise_err("field-not-found", field);
}

static bool sp_cstr_in_list(const char *k, int32_t n, const char *const *list) {
  for (int32_t i = 0; i < n; i++) {
    if (sp_strcmp(k, list[i]) == 0) return true;
  }
  return false;
}

SP_EXPORT("sp_rec_extend") sp_val sp_rec_extend(
  sp_val base,
  int32_t nupdates,
  const sp_field_entry *updates,
  int32_t nlate,
  const char *const *late_meths
) {
  if (!sp_has_tag(base, SP_TAG_RECORD)) {
    sp_raise_err("domain-error", "Record extension requires a record");
  }
  for (int32_t i = 0; i < nupdates; i++) {
    for (int32_t j = 0; j < i; j++) {
      if (sp_strcmp(updates[i].name, updates[j].name) == 0) {
        sp_raise_err("domain-error", "Duplicate field in record extension");
      }
    }
  }
  sp_record *br = (sp_record *)sp_as_obj(base);
  size_t max_fields = (size_t)(br->len + nupdates);
  sp_bytes_obj *tbuf = sp_alloc_bytes((max_fields > 0U ? max_fields : 1U) * sizeof(sp_field_entry));
  sp_field_entry *tmp = (sp_field_entry *)(void *)tbuf->data;
  int32_t out_n = 0;

  for (int32_t i = 0; i < br->len; i++) {
    const char *bk = br->fields[i].name;
    int32_t upd_idx = -1;
    for (int32_t u = 0; u < nupdates; u++) {
      if (sp_strcmp(updates[u].name, bk) == 0) {
        upd_idx = u;
        break;
      }
    }
    tmp[out_n].name = bk;
    tmp[out_n].pad32 = 0U;
    if (upd_idx >= 0) {
      tmp[out_n].val = updates[upd_idx].val;
    } else {
      sp_val orig = br->fields[i].val;
      if (sp_cstr_in_list(bk, nlate, late_meths)) {
        tmp[out_n].val = orig;
      } else {
        tmp[out_n].val = sp_has_tag(orig, SP_TAG_METH)
                           ? sp_bind_meth((sp_meth *)sp_as_obj(orig), base)
                           : orig;
      }
    }
    out_n++;
  }

  for (int32_t u = 0; u < nupdates; u++) {
    bool existed = false;
    for (int32_t i = 0; i < br->len; i++) {
      if (sp_strcmp(br->fields[i].name, updates[u].name) == 0) {
        existed = true;
        break;
      }
    }
    if (!existed) {
      tmp[out_n].name = updates[u].name;
      tmp[out_n].pad32 = 0U;
      tmp[out_n].val = updates[u].val;
      out_n++;
    }
  }

  return sp_mk_record(out_n, tmp);
}

static sp_row *sp_alloc_row_raw(int32_t ncols, const sp_val *cols, const sp_val *vals) {
  for (int32_t i = 0; i < ncols; i++) {
    sp_str *ci = sp_req_str(cols[i]);
    for (int32_t j = 0; j < i; j++) {
      if (sp_str_eq_raw(ci, sp_req_str(cols[j]))) {
        sp_raise_err("domain-error", "Duplicate row column");
      }
    }
  }
  sp_row *rw = (sp_row *)sp_alloc_obj(SP_TAG_ROW, sizeof(sp_row));
  uint32_t nc = (uint32_t)(ncols > 0 ? ncols : 0);
  rw->ncols = ncols;
  rw->cols = sp_alloc_valvec(nc);
  rw->vals = sp_alloc_valvec(nc);
  if (nc > 0U) {
    __builtin_memcpy(rw->cols->elems, cols, (size_t)nc * sizeof(sp_val));
    __builtin_memcpy(rw->vals->elems, vals, (size_t)nc * sizeof(sp_val));
  }
  return rw;
}

static sp_row *sp_req_row(sp_val v) {
  if (!sp_has_tag(v, SP_TAG_ROW)) sp_raise_err("domain-error", "Expected Row");
  return (sp_row *)sp_as_obj(v);
}

SP_EXPORT("sp_mk_row") sp_val sp_mk_row(int32_t ncols, const sp_field_entry *fields) {
  uint32_t nc = (uint32_t)(ncols > 0 ? ncols : 0);
  sp_valvec_obj *cols = sp_alloc_valvec(nc);
  sp_valvec_obj *vals = sp_alloc_valvec(nc);
  for (uint32_t i = 0; i < nc; i++) {
    cols->elems[i] = sp_str_cstr(fields[i].name);
    vals->elems[i] = fields[i].val;
  }
  return SP_PTR_VAL(sp_alloc_row_raw(ncols, cols->elems, vals->elems));
}

SP_EXPORT("sp_mk_row1") sp_val sp_mk_row1(sp_val col, sp_val val) {
  sp_req_str(col);
  return SP_PTR_VAL(sp_alloc_row_raw(1, &col, &val));
}

SP_EXPORT("sp_row_get") sp_val sp_row_get(sp_val row, sp_val col) {
  sp_row *rw = sp_req_row(row);
  sp_str *cs = sp_req_str(col);
  for (int32_t i = 0; i < rw->ncols; i++) {
    if (sp_str_eq_raw(sp_req_str(rw->cols->elems[i]), cs)) {
      return rw->vals->elems[i];
    }
  }
  sp_raise_err("field-not-found", cs->data);
}

SP_EXPORT("sp_row_has") sp_val sp_row_has(sp_val row, sp_val col) {
  sp_row *rw = sp_req_row(row);
  sp_str *cs = sp_req_str(col);
  for (int32_t i = 0; i < rw->ncols; i++) {
    if (sp_str_eq_raw(sp_req_str(rw->cols->elems[i]), cs)) {
      return SP_TRUE;
    }
  }
  return SP_FALSE;
}

SP_EXPORT("sp_row_col_count") sp_val sp_row_col_count(sp_val row) {
  return SP_FIX(sp_req_row(row)->ncols);
}

SP_EXPORT("sp_row_col_name_n") sp_val sp_row_col_name_n(sp_val row, sp_val idx) {
  sp_row *rw = sp_req_row(row);
  if (!sp_exact_is_int(idx)) sp_raise_err("domain-error", "Row column index must be integer");
  if (SP_IS_TRUE(sp_num_lt_slow(idx, SP_FIX(0))) || SP_IS_TRUE(sp_num_ge_slow(idx, SP_FIX(rw->ncols)))) {
    sp_raise_err("index-out-of-bounds", "Row column index out of bounds");
  }
  int64_t i = sp_num_to_exact_i64(idx, "row-col-name-n");
  return rw->cols->elems[i];
}

SP_EXPORT("sp_row_extend") sp_val sp_row_extend(sp_val row, sp_val col, sp_val val) {
  sp_row *rw = sp_req_row(row);
  sp_req_str(col);
  uint32_t nc = (uint32_t)(rw->ncols + 1);
  sp_valvec_obj *cols = sp_alloc_valvec(nc);
  sp_valvec_obj *vals = sp_alloc_valvec(nc);
  if (rw->ncols > 0) {
    __builtin_memcpy(cols->elems, rw->cols->elems, (size_t)rw->ncols * sizeof(sp_val));
    __builtin_memcpy(vals->elems, rw->vals->elems, (size_t)rw->ncols * sizeof(sp_val));
  }
  cols->elems[rw->ncols] = col;
  vals->elems[rw->ncols] = val;
  return SP_PTR_VAL(sp_alloc_row_raw(rw->ncols + 1, cols->elems, vals->elems));
}

SP_EXPORT("sp_row_select") sp_val sp_row_select(sp_val row, int32_t ncols, const sp_val *cols) {
  sp_row *rw = sp_req_row(row);
  uint32_t nc = (uint32_t)(ncols > 0 ? ncols : 0);
  sp_valvec_obj *vals = sp_alloc_valvec(nc);
  for (int32_t i = 0; i < ncols; i++) {
    sp_str *cs = sp_req_str(cols[i]);
    int32_t found = -1;
    for (int32_t j = 0; j < rw->ncols; j++) {
      if (sp_str_eq_raw(sp_req_str(rw->cols->elems[j]), cs)) {
        found = j;
        break;
      }
    }
    if (found < 0) sp_raise_err("field-not-found", cs->data);
    vals->elems[i] = rw->vals->elems[found];
  }
  return SP_PTR_VAL(sp_alloc_row_raw(ncols, cols, vals->elems));
}

static sp_table *sp_alloc_table_raw(int32_t ncols, const sp_val *cols, int32_t nrows) {
  for (int32_t i = 0; i < ncols; i++) {
    sp_str *ci = sp_req_str(cols[i]);
    for (int32_t j = 0; j < i; j++) {
      if (sp_str_eq_raw(ci, sp_req_str(cols[j]))) {
        sp_raise_err("domain-error", "Duplicate table column");
      }
    }
  }
  sp_table *t = (sp_table *)sp_alloc_obj(SP_TAG_TABLE, sizeof(sp_table));
  uint32_t nc = (uint32_t)(ncols > 0 ? ncols : 0);
  uint32_t nr = (uint32_t)(nrows > 0 ? nrows : 0);
  t->ncols = ncols;
  t->nrows = nrows;
  t->cols = sp_alloc_valvec(nc);
  if (nc > 0U && cols != NULL) {
    __builtin_memcpy(t->cols->elems, cols, (size_t)nc * sizeof(sp_val));
  }
  t->rows = sp_alloc_ptrvec(nr);
  return t;
}

static sp_table *sp_req_table(sp_val v) {
  if (!sp_has_tag(v, SP_TAG_TABLE)) sp_raise_err("domain-error", "Expected Table");
  return (sp_table *)sp_as_obj(v);
}

static int32_t sp_table_find_col(sp_table *t, sp_str *col) {
  for (int32_t i = 0; i < t->ncols; i++) {
    if (sp_str_eq_raw(sp_req_str(t->cols->elems[i]), col)) return i;
  }
  return -1;
}

SP_EXPORT("sp_mk_table") sp_val sp_mk_table(
  int32_t ncols,
  const char *const *cols,
  int32_t nrows,
  const sp_val *flat_cells
) {
  uint32_t nc = (uint32_t)(ncols > 0 ? ncols : 0);
  sp_valvec_obj *col_vals = sp_alloc_valvec(nc);
  for (uint32_t c = 0; c < nc; c++) {
    col_vals->elems[c] = sp_str_cstr(cols[c]);
  }
  sp_table *t = sp_alloc_table_raw(ncols, col_vals->elems, nrows);
  for (int32_t r = 0; r < nrows; r++) {
    sp_valvec_obj *rv = sp_alloc_valvec(nc);
    if (nc > 0U && flat_cells != NULL) {
      __builtin_memcpy(rv->elems, flat_cells + (size_t)r * (size_t)nc, (size_t)nc * sizeof(sp_val));
    }
    t->rows->ptrs[r] = (sp_obj *)rv;
  }
  return SP_PTR_VAL(t);
}

SP_EXPORT("sp_table_empty1") sp_val sp_table_empty1(sp_val col) {
  sp_req_str(col);
  return SP_PTR_VAL(sp_alloc_table_raw(1, &col, 0));
}

SP_EXPORT("sp_table_empty_from_row") sp_val sp_table_empty_from_row(sp_val row) {
  sp_row *rw = sp_req_row(row);
  return SP_PTR_VAL(sp_alloc_table_raw(rw->ncols, rw->cols->elems, 0));
}

SP_EXPORT("sp_table_len") sp_val sp_table_len(sp_val tbl) {
  return SP_FIX(sp_req_table(tbl)->nrows);
}

SP_EXPORT("sp_table_col_count") sp_val sp_table_col_count(sp_val tbl) {
  return SP_FIX(sp_req_table(tbl)->ncols);
}

SP_EXPORT("sp_table_col_name_n") sp_val sp_table_col_name_n(sp_val tbl, sp_val idx) {
  sp_table *t = sp_req_table(tbl);
  if (!sp_exact_is_int(idx)) sp_raise_err("domain-error", "Table column index must be integer");
  if (SP_IS_TRUE(sp_num_lt_slow(idx, SP_FIX(0))) || SP_IS_TRUE(sp_num_ge_slow(idx, SP_FIX(t->ncols)))) {
    sp_raise_err("index-out-of-bounds", "Table column index out of bounds");
  }
  int64_t c = sp_num_to_exact_i64(idx, "table-col-name-n");
  return t->cols->elems[c];
}

SP_EXPORT("sp_table_row_n") sp_val sp_table_row_n(sp_val tbl, sp_val idx) {
  sp_table *t = sp_req_table(tbl);
  if (!sp_exact_is_int(idx)) sp_raise_err("domain-error", "Table row index must be integer");
  if (SP_IS_TRUE(sp_num_lt_slow(idx, SP_FIX(0))) || SP_IS_TRUE(sp_num_ge_slow(idx, SP_FIX(t->nrows)))) {
    sp_raise_err("index-out-of-bounds", "Table row index out of bounds");
  }
  int64_t r = sp_num_to_exact_i64(idx, "table-row-n");
  sp_valvec_obj *rv = (sp_valvec_obj *)t->rows->ptrs[r];
  return SP_PTR_VAL(sp_alloc_row_raw(t->ncols, t->cols->elems, rv->elems));
}

SP_EXPORT("sp_table_cell") sp_val sp_table_cell(sp_val tbl, sp_val row_idx, sp_val col) {
  sp_table *t = sp_req_table(tbl);
  if (!sp_exact_is_int(row_idx)) sp_raise_err("domain-error", "Table row index must be integer");
  int32_t c = sp_table_find_col(t, sp_req_str(col));
  if (c < 0) sp_raise_err("field-not-found", "Table column not found");
  if (SP_IS_TRUE(sp_num_lt_slow(row_idx, SP_FIX(0))) || SP_IS_TRUE(sp_num_ge_slow(row_idx, SP_FIX(t->nrows)))) {
    sp_raise_err("index-out-of-bounds", "Table row index out of bounds");
  }
  int64_t r = sp_num_to_exact_i64(row_idx, "table-cell");
  return ((sp_valvec_obj *)t->rows->ptrs[r])->elems[c];
}

SP_EXPORT("sp_table_cell_index") sp_val sp_table_cell_index(sp_val tbl, sp_val row_idx, sp_val col_idx) {
  sp_table *t = sp_req_table(tbl);
  if (!sp_exact_is_int(row_idx) || !sp_exact_is_int(col_idx)) {
    sp_raise_err("domain-error", "Table cell indices must be integers");
  }
  if (SP_IS_TRUE(sp_num_lt_slow(row_idx, SP_FIX(0))) || SP_IS_TRUE(sp_num_ge_slow(row_idx, SP_FIX(t->nrows))) ||
      SP_IS_TRUE(sp_num_lt_slow(col_idx, SP_FIX(0))) || SP_IS_TRUE(sp_num_ge_slow(col_idx, SP_FIX(t->ncols)))) {
    sp_raise_err("index-out-of-bounds", "Table cell index out of bounds");
  }
  int64_t r = sp_num_to_exact_i64(row_idx, "table-cell-index");
  int64_t c = sp_num_to_exact_i64(col_idx, "table-cell-index");
  return ((sp_valvec_obj *)t->rows->ptrs[r])->elems[c];
}

SP_EXPORT("sp_table_row") sp_val sp_table_row(sp_val tbl, int32_t nargs, const sp_val *args) {
  sp_table *t = sp_req_table(tbl);
  if (nargs != t->ncols) sp_raise_err("domain-error", "Table.row arity mismatch");
  return SP_PTR_VAL(sp_alloc_row_raw(t->ncols, t->cols->elems, args));
}

SP_EXPORT("sp_table_empty") sp_val sp_table_empty(sp_val tbl) {
  sp_table *t = sp_req_table(tbl);
  return SP_PTR_VAL(sp_alloc_table_raw(t->ncols, t->cols->elems, 0));
}

SP_EXPORT("sp_table_add_row") sp_val sp_table_add_row(sp_val tbl, sp_val row) {
  sp_table *t = sp_req_table(tbl);
  sp_row *rw = sp_req_row(row);
  if (rw->ncols != t->ncols) sp_raise_err("domain-error", "table-add-row: column count mismatch");
  for (int32_t c = 0; c < t->ncols; c++) {
    if (!sp_str_eq_raw(sp_req_str(t->cols->elems[c]), sp_req_str(rw->cols->elems[c]))) {
      sp_raise_err("domain-error", "table-add-row: row-name / column order mismatch");
    }
  }
  sp_table *out = sp_alloc_table_raw(t->ncols, t->cols->elems, t->nrows + 1);
  uint32_t nc = (uint32_t)(t->ncols > 0 ? t->ncols : 0);
  for (int32_t r = 0; r < t->nrows; r++) {
    sp_valvec_obj *cp = sp_alloc_valvec(nc);
    if (nc > 0U) {
      __builtin_memcpy(cp->elems, ((sp_valvec_obj *)t->rows->ptrs[r])->elems, (size_t)nc * sizeof(sp_val));
    }
    out->rows->ptrs[r] = (sp_obj *)cp;
  }
  sp_valvec_obj *last = sp_alloc_valvec(nc);
  if (nc > 0U) {
    __builtin_memcpy(last->elems, rw->vals->elems, (size_t)nc * sizeof(sp_val));
  }
  out->rows->ptrs[t->nrows] = (sp_obj *)last;
  return SP_PTR_VAL(out);
}

SP_EXPORT("sp_table_stack") sp_val sp_table_stack(sp_val t1_val, sp_val t2_val) {
  sp_table *t1 = sp_req_table(t1_val);
  sp_table *t2 = sp_req_table(t2_val);
  if (t1->ncols != t2->ncols) sp_raise_err("domain-error", "table-stack column count mismatch");
  uint32_t nc = (uint32_t)(t1->ncols > 0 ? t1->ncols : 0);
  sp_bytes_obj *pbuf = sp_alloc_bytes((size_t)(nc > 0U ? nc : 1U) * sizeof(int32_t));
  int32_t *perm = (int32_t *)(void *)pbuf->data;
  for (int32_t c = 0; c < t1->ncols; c++) {
    int32_t idx = sp_table_find_col(t2, sp_req_str(t1->cols->elems[c]));
    if (idx < 0) {
      sp_raise_err("field-not-found", "table-stack missing column");
    }
    perm[c] = idx;
  }
  sp_table *out = sp_alloc_table_raw(t1->ncols, t1->cols->elems, t1->nrows + t2->nrows);
  for (int32_t r = 0; r < t1->nrows; r++) {
    sp_valvec_obj *cp = sp_alloc_valvec(nc);
    if (nc > 0U) {
      __builtin_memcpy(cp->elems, ((sp_valvec_obj *)t1->rows->ptrs[r])->elems, (size_t)nc * sizeof(sp_val));
    }
    out->rows->ptrs[r] = (sp_obj *)cp;
  }
  for (int32_t r = 0; r < t2->nrows; r++) {
    sp_valvec_obj *cp = sp_alloc_valvec(nc);
    sp_valvec_obj *src = (sp_valvec_obj *)t2->rows->ptrs[r];
    for (int32_t c = 0; c < t1->ncols; c++) {
      cp->elems[c] = src->elems[perm[c]];
    }
    out->rows->ptrs[t1->nrows + r] = (sp_obj *)cp;
  }
  return SP_PTR_VAL(out);
}

SP_EXPORT("sp_table_hconcat") sp_val sp_table_hconcat(sp_val t1_val, sp_val t2_val) {
  sp_table *t1 = sp_req_table(t1_val);
  sp_table *t2 = sp_req_table(t2_val);
  if (t1->nrows != t2->nrows) sp_raise_err("domain-error", "table-hconcat row count mismatch");
  int32_t total_cols = t1->ncols + t2->ncols;
  uint32_t tc = (uint32_t)(total_cols > 0 ? total_cols : 0);
  sp_valvec_obj *cols = sp_alloc_valvec(tc);
  if (t1->ncols > 0) {
    __builtin_memcpy(cols->elems, t1->cols->elems, (size_t)t1->ncols * sizeof(sp_val));
  }
  if (t2->ncols > 0) {
    __builtin_memcpy(cols->elems + t1->ncols, t2->cols->elems, (size_t)t2->ncols * sizeof(sp_val));
  }
  sp_table *out = sp_alloc_table_raw(total_cols, cols->elems, t1->nrows);
  for (int32_t r = 0; r < t1->nrows; r++) {
    sp_valvec_obj *cp = sp_alloc_valvec(tc);
    if (t1->ncols > 0) {
      __builtin_memcpy(cp->elems, ((sp_valvec_obj *)t1->rows->ptrs[r])->elems, (size_t)t1->ncols * sizeof(sp_val));
    }
    if (t2->ncols > 0) {
      __builtin_memcpy(cp->elems + t1->ncols, ((sp_valvec_obj *)t2->rows->ptrs[r])->elems, (size_t)t2->ncols * sizeof(sp_val));
    }
    out->rows->ptrs[r] = (sp_obj *)cp;
  }
  return SP_PTR_VAL(out);
}

SP_EXPORT("sp_table_replace_col") sp_val sp_table_replace_col(sp_val tbl, sp_val col, sp_val vals_tbl) {
  sp_table *t = sp_req_table(tbl);
  sp_table *vt = sp_req_table(vals_tbl);
  int32_t cidx = sp_table_find_col(t, sp_req_str(col));
  if (cidx < 0) sp_raise_err("field-not-found", "table-replace-col column not found");
  if (vt->ncols != 1 || vt->nrows != t->nrows) {
    sp_raise_err("domain-error", "table-replace-col shape mismatch");
  }
  sp_table *out = sp_alloc_table_raw(t->ncols, t->cols->elems, t->nrows);
  uint32_t nc = (uint32_t)t->ncols;
  for (int32_t r = 0; r < t->nrows; r++) {
    sp_valvec_obj *cp = sp_alloc_valvec(nc);
    __builtin_memcpy(cp->elems, ((sp_valvec_obj *)t->rows->ptrs[r])->elems, (size_t)nc * sizeof(sp_val));
    cp->elems[cidx] = ((sp_valvec_obj *)vt->rows->ptrs[r])->elems[0];
    out->rows->ptrs[r] = (sp_obj *)cp;
  }
  return SP_PTR_VAL(out);
}

SP_EXPORT("sp_table_drop") sp_val sp_table_drop(sp_val tbl, sp_val col) {
  sp_table *t = sp_req_table(tbl);
  int32_t cidx = sp_table_find_col(t, sp_req_str(col));
  if (cidx < 0) sp_raise_err("field-not-found", "table-drop column not found");
  int32_t nc_i = t->ncols - 1;
  uint32_t nc = (uint32_t)(nc_i > 0 ? nc_i : 0);
  sp_valvec_obj *cols = sp_alloc_valvec(nc);
  for (int32_t c = 0, dst = 0; c < t->ncols; c++) {
    if (c != cidx) cols->elems[dst++] = t->cols->elems[c];
  }
  sp_table *out = sp_alloc_table_raw(nc_i, cols->elems, t->nrows);
  for (int32_t r = 0; r < t->nrows; r++) {
    sp_valvec_obj *cp = sp_alloc_valvec(nc);
    sp_valvec_obj *src = (sp_valvec_obj *)t->rows->ptrs[r];
    for (int32_t c = 0, dst = 0; c < t->ncols; c++) {
      if (c != cidx) cp->elems[dst++] = src->elems[c];
    }
    out->rows->ptrs[r] = (sp_obj *)cp;
  }
  return SP_PTR_VAL(out);
}

SP_EXPORT("sp_table_rename") sp_val sp_table_rename(sp_val tbl, sp_val old_col, sp_val new_col) {
  sp_table *t = sp_req_table(tbl);
  int32_t cidx = sp_table_find_col(t, sp_req_str(old_col));
  if (cidx < 0) sp_raise_err("field-not-found", "table-rename column not found");
  if (sp_table_find_col(t, sp_req_str(new_col)) >= 0) {
    sp_raise_err("domain-error", "table-rename: target column already exists");
  }
  uint32_t nc = (uint32_t)t->ncols;
  sp_valvec_obj *cols = sp_alloc_valvec(nc);
  if (nc > 0U) __builtin_memcpy(cols->elems, t->cols->elems, (size_t)nc * sizeof(sp_val));
  cols->elems[cidx] = new_col;
  sp_table *out = sp_alloc_table_raw(t->ncols, cols->elems, t->nrows);
  for (int32_t r = 0; r < t->nrows; r++) {
    sp_valvec_obj *cp = sp_alloc_valvec(nc);
    if (nc > 0U) {
      __builtin_memcpy(cp->elems, ((sp_valvec_obj *)t->rows->ptrs[r])->elems, (size_t)nc * sizeof(sp_val));
    }
    out->rows->ptrs[r] = (sp_obj *)cp;
  }
  return SP_PTR_VAL(out);
}

SP_EXPORT("sp_table_select") sp_val sp_table_select(sp_val tbl, int32_t ncols, const sp_val *cols) {
  sp_table *t = sp_req_table(tbl);
  if (ncols == 0) {
    return SP_PTR_VAL(sp_alloc_table_raw(0, NULL, 0));
  }
  uint32_t nc = (uint32_t)ncols;
  sp_bytes_obj *ibuf = sp_alloc_bytes((size_t)nc * sizeof(int32_t));
  int32_t *idxs = (int32_t *)(void *)ibuf->data;
  for (int32_t i = 0; i < ncols; i++) {
    int32_t idx = sp_table_find_col(t, sp_req_str(cols[i]));
    if (idx < 0) {
      sp_raise_err("field-not-found", "table-select column not found");
    }
    idxs[i] = idx;
  }
  sp_table *out = sp_alloc_table_raw(ncols, cols, t->nrows);
  for (int32_t r = 0; r < t->nrows; r++) {
    sp_valvec_obj *cp = sp_alloc_valvec(nc);
    sp_valvec_obj *src = (sp_valvec_obj *)t->rows->ptrs[r];
    for (int32_t c = 0; c < ncols; c++) {
      cp->elems[c] = src->elems[idxs[c]];
    }
    out->rows->ptrs[r] = (sp_obj *)cp;
  }
  return SP_PTR_VAL(out);
}

static bool sp_is_special_store_init(sp_val init) {
  if (sp_has_tag(init, SP_TAG_TUPLE)) {
    sp_tuple *t = (sp_tuple *)sp_as_obj(init);
    if (t->len >= 1 && sp_has_tag(t->elems[0], SP_TAG_STR)) {
      sp_str *s = (sp_str *)sp_as_obj(t->elems[0]);
      return s->len >= 8U && memcmp(s->data, "__pyret_", 8U) == 0;
    }
  }
  if (sp_has_tag(init, SP_TAG_ADT)) {
    sp_adt *a = (sp_adt *)sp_as_obj(init);
    if (!a->is_singleton && a->nargs >= 1 && sp_has_tag(a->fields[0], SP_TAG_TUPLE)) {
      sp_tuple *t = (sp_tuple *)sp_as_obj(a->fields[0]);
      if (t->len == 1 && sp_has_tag(t->elems[0], SP_TAG_STR)) {
        sp_str *s = (sp_str *)sp_as_obj(t->elems[0]);
        return s->len >= 8U && memcmp(s->data, "__pyret_", 8U) == 0;
      }
    }
  }
  return false;
}

SP_EXPORT("sp_alloc_ref") sp_val sp_alloc_ref(sp_val init) {
  uint64_t id = g_next_store_id++;
  sp_ref *r = (sp_ref *)sp_alloc_obj_id(SP_TAG_REF, sizeof(sp_ref), id);
  r->has_val = 1U;
  r->val = init;
  if (sp_has_tag(init, SP_TAG_TUPLE)) {
    sp_tuple *t = (sp_tuple *)sp_as_obj(init);
    if (t->len == 1 && sp_cstr_eq_val(t->elems[0], "__pyret_top_outputs_sentinel__")) {
      r->is_top_outputs = 1U;
    }
  }
  sp_val rv = SP_PTR_VAL(r);
  if (id < 256ULL || sp_is_special_store_init(init)) {
    sp_store_push(rv);
  }
  return rv;
}

SP_EXPORT("sp_alloc_uninit") sp_val sp_alloc_uninit(void) {
  uint64_t id = g_next_store_id++;
  sp_ref *r = (sp_ref *)sp_alloc_obj_id(SP_TAG_REF, sizeof(sp_ref), id);
  r->has_val = 0U;
  r->val = SP_UNINIT;
  sp_val rv = SP_PTR_VAL(r);
  if (id < 256ULL) {
    sp_store_push(rv);
  }
  return rv;
}

SP_EXPORT("sp_deref") sp_val sp_deref(sp_val rv) {
  if (!sp_has_tag(rv, SP_TAG_REF)) sp_raise_err("domain-error", "deref: expected Ref");
  sp_ref *r = (sp_ref *)sp_as_obj(rv);
  if (!r->has_val) sp_raise_err("uninitialized", "Attempted to read an uninitialized binding");
  return r->val;
}

SP_EXPORT("sp_set_ref") sp_val sp_set_ref(sp_val rv, sp_val v) {
  if (!sp_has_tag(rv, SP_TAG_REF)) sp_raise_err("domain-error", "set-ref: expected Ref");
  sp_ref *r = (sp_ref *)sp_as_obj(rv);
  r->has_val = 1U;
  r->val = v;
  return SP_NOTHING;
}

SP_EXPORT("sp_get_store_ref") sp_val sp_get_store_ref(int32_t loc) {
  if (g_store_vec && loc >= 0 && (uint32_t)loc < g_store_len &&
      sp_has_tag(g_store_vec->elems[loc], SP_TAG_REF)) {
    return g_store_vec->elems[loc];
  }
  sp_raise_err("domain-error", "Invalid store ref location");
}

SP_EXPORT("sp_get_store_arr") sp_val sp_get_store_arr(int32_t loc) {
  if (g_store_vec && loc >= 0 && (uint32_t)loc < g_store_len &&
      sp_has_tag(g_store_vec->elems[loc], SP_TAG_ARRAY)) {
    return g_store_vec->elems[loc];
  }
  sp_raise_err("domain-error", "Invalid store array location");
}

SP_EXPORT("sp_set_cur_loc") void sp_set_cur_loc(const char *loc) {
  g_cur_loc = loc;
  (void)g_cur_loc;
}

static sp_array *sp_req_raw_array(sp_val arr, const char *who) {
  if (!sp_has_tag(arr, SP_TAG_ARRAY)) {
    sp_raise_err("domain-error", who ? who : "Expected RawArray");
  }
  return (sp_array *)sp_as_obj(arr);
}

SP_EXPORT("sp_mk_raw_array") sp_val sp_mk_raw_array(uint32_t len, const sp_val *elems) {
  uint64_t id = g_next_store_id++;
  sp_array *a = (sp_array *)sp_alloc_obj_id(SP_TAG_ARRAY, sizeof(sp_array), id);
  a->len = len;
  a->data = sp_alloc_valvec(len);
  if (len > 0U && elems != NULL) {
    __builtin_memcpy(a->data->elems, elems, (size_t)len * sizeof(sp_val));
  }
  sp_val av = SP_PTR_VAL(a);
  if (id < 256ULL) {
    sp_store_push(av);
  }
  return av;
}

SP_EXPORT("sp_raw_array_of") sp_val sp_raw_array_of(sp_val init, sp_val count) {
  if (!sp_exact_is_int(count)) {
    sp_raise_err("domain-error", "raw-array-of: expected an exact integer count (NumInteger)");
  }
  if (SP_IS_TRUE(sp_num_lt_slow(count, SP_FIX(0)))) {
    sp_raise_err("domain-error", "raw-array-of: count cannot be negative (NumNonNegative)");
  }
  if (SP_IS_TRUE(sp_num_ge_slow(count, SP_FIX(50000000)))) {
    sp_raise_err("domain-error", "raw-array-of: count is larger than maximum array length");
  }
  uint32_t n = (uint32_t)sp_num_to_exact_i64(count, "raw-array-of");
  uint64_t id = g_next_store_id++;
  sp_array *a = (sp_array *)sp_alloc_obj_id(SP_TAG_ARRAY, sizeof(sp_array), id);
  a->len = n;
  a->data = sp_alloc_valvec(n);
  for (uint32_t i = 0; i < n; i++) {
    a->data->elems[i] = init;
  }
  sp_val av = SP_PTR_VAL(a);
  if (id < 256ULL) {
    sp_store_push(av);
  }
  return av;
}

SP_EXPORT("sp_raw_array_get") sp_val sp_raw_array_get(sp_val arr, sp_val idx) {
  sp_array *a = sp_req_raw_array(arr, "raw-array-get: expected a RawArray");
  if (!sp_exact_is_int(idx)) {
    sp_raise_err("domain-error", "raw-array-get: expected an integer (NumInteger)");
  }
  if (SP_IS_TRUE(sp_num_lt_slow(idx, SP_FIX(0)))) {
    sp_raise_err("index-out-of-bounds", "raw-array-get: index cannot be negative (NumNonNegative)");
  }
  if (SP_IS_TRUE(sp_num_ge_slow(idx, sp_exact_i64((int64_t)a->len)))) {
    sp_raise_err("index-out-of-bounds", "raw-array-get: index too large for array");
  }
  uint32_t i = (uint32_t)sp_num_to_exact_i64(idx, "raw-array-get");
  return a->data->elems[i];
}

SP_EXPORT("sp_raw_array_set") sp_val sp_raw_array_set(sp_val arr, sp_val idx, sp_val val) {
  sp_array *a = sp_req_raw_array(arr, "raw-array-set: expected a RawArray");
  if (!sp_exact_is_int(idx)) {
    sp_raise_err("domain-error", "raw-array-set: expected an integer (NumInteger)");
  }
  if (SP_IS_TRUE(sp_num_lt_slow(idx, SP_FIX(0)))) {
    sp_raise_err("index-out-of-bounds", "raw-array-set: index cannot be negative (NumNonNegative)");
  }
  if (SP_IS_TRUE(sp_num_ge_slow(idx, sp_exact_i64((int64_t)a->len)))) {
    sp_raise_err("index-out-of-bounds", "raw-array-set: index too large for array");
  }
  uint32_t i = (uint32_t)sp_num_to_exact_i64(idx, "raw-array-set");
  a->data->elems[i] = val;
  return arr;
}

SP_EXPORT("sp_raw_array_len") sp_val sp_raw_array_len(sp_val arr) {
  sp_array *a = sp_req_raw_array(arr, "Expected RawArray");
  return sp_exact_i64((int64_t)a->len);
}

SP_EXPORT("sp_raw_array_to_list") sp_val sp_raw_array_to_list(sp_val arr) {
  sp_array *a = sp_req_raw_array(arr, "raw-array-to-list: expected a RawArray");
  return sp_rt_list_from_array(a->len, a->data->elems);
}

SP_EXPORT("sp_raw_array_from_list") sp_val sp_raw_array_from_list(sp_val lst) {
  sp_valvec_obj *vec = NULL;
  uint32_t n = sp_unroll_list_to_valvec(lst, &vec);
  return sp_mk_raw_array(n, vec->elems);
}

SP_EXPORT("sp_raw_array_concat") sp_val sp_raw_array_concat(sp_val a, sp_val b) {
  sp_array *aa = sp_req_raw_array(a, "raw-array-concat: expected a RawArray");
  sp_array *ab = sp_req_raw_array(b, "raw-array-concat: expected a RawArray");
  uint64_t total64 = (uint64_t)aa->len + (uint64_t)ab->len;
  if (total64 >= 50000000ULL) {
    sp_raise_err("domain-error", "raw-array-concat: length is larger than maximum array length");
  }
  uint32_t total = (uint32_t)total64;
  sp_val rv = sp_mk_raw_array(total, NULL);
  sp_array *out = (sp_array *)sp_as_obj(rv);
  if (aa->len > 0U) {
    __builtin_memcpy(out->data->elems, aa->data->elems, (size_t)aa->len * sizeof(sp_val));
  }
  if (ab->len > 0U) {
    __builtin_memcpy(out->data->elems + aa->len, ab->data->elems, (size_t)ab->len * sizeof(sp_val));
  }
  return rv;
}

SP_EXPORT("sp_raw_array_slice") sp_val sp_raw_array_slice(sp_val arr, sp_val lo, sp_val hi) {
  sp_array *a = sp_req_raw_array(arr, "raw-array-slice: expected a RawArray");
  if (!sp_exact_is_int(lo) || !sp_exact_is_int(hi)) {
    sp_raise_err("domain-error", "raw-array-slice: expected integer indices (NumInteger)");
  }
  if (SP_IS_TRUE(sp_num_lt_slow(lo, SP_FIX(0))) ||
      SP_IS_TRUE(sp_num_lt_slow(hi, lo)) ||
      SP_IS_TRUE(sp_num_gt_slow(hi, sp_exact_i64((int64_t)a->len)))) {
    sp_raise_err("index-out-of-bounds", "raw-array-slice: index out of bounds");
  }
  uint32_t l = (uint32_t)sp_num_to_exact_i64(lo, "raw-array-slice");
  uint32_t h = (uint32_t)sp_num_to_exact_i64(hi, "raw-array-slice");
  return sp_mk_raw_array(h - l, a->data->elems + l);
}

SP_EXPORT("sp_raw_array_duplicate") sp_val sp_raw_array_duplicate(sp_val arr) {
  sp_array *a = sp_req_raw_array(arr, "raw-array-duplicate: expected a RawArray");
  return sp_mk_raw_array(a->len, a->data->elems);
}

static bool sp_sort_num_take_left(sp_val x, sp_val y, bool is_asc) {
  if (SP_IS_TRUE(sp_num_lt_slow(x, y))) return is_asc;
  if (SP_IS_TRUE(sp_num_gt_slow(x, y))) return !is_asc;
  return true;
}

SP_EXPORT("sp_raw_array_sort_nums") sp_val sp_raw_array_sort_nums(sp_val arr, sp_val asc) {
  sp_array *a = sp_req_raw_array(arr, "raw-array-sort-nums: expected a RawArray");
  bool is_asc = SP_IS_TRUE(asc);
  uint32_t n = a->len;
  for (uint32_t i = 0; i < n; i++) {
    if (!sp_is_num_val(a->data->elems[i])) {
      sp_raise_err("domain-error", "raw-array-sort-nums: expected Number elements");
    }
  }
  if (n <= 1U) return arr;
  sp_valvec_obj *tmp = sp_alloc_valvec(n);
  sp_val *src = a->data->elems;
  sp_val *dst = tmp->elems;
  for (uint32_t width = 1U; width < n; width *= 2U) {
    for (uint32_t i = 0U; i < n; i += 2U * width) {
      uint32_t mid = (i + width < n) ? (i + width) : n;
      uint32_t end = (i + 2U * width < n) ? (i + 2U * width) : n;
      uint32_t p = i;
      uint32_t q = mid;
      for (uint32_t k = i; k < end; k++) {
        if (p < mid && (q >= end || sp_sort_num_take_left(src[p], src[q], is_asc))) {
          dst[k] = src[p++];
        } else {
          dst[k] = src[q++];
        }
      }
    }
    sp_val *swp = src;
    src = dst;
    dst = swp;
  }
  if (src != a->data->elems) {
    __builtin_memcpy(a->data->elems, src, (size_t)n * sizeof(sp_val));
  }
  return arr;
}

typedef struct sp_cycle_node {
  int ns;
  uint64_t id;
  int *assigned_ptr;
  struct sp_cycle_node *prev;
} sp_cycle_node;

static sp_cycle_node *sp_find_cycle(sp_cycle_node *top, int ns, uint64_t id) {
  for (sp_cycle_node *cur = top; cur != NULL; cur = cur->prev) {
    if (cur->ns == ns && cur->id == id) return cur;
  }
  return NULL;
}

static void sp_escape_pyret_str(sp_sbuf *sb, sp_str *s) {
  static const char HEX[16] = {
    '0', '1', '2', '3', '4', '5', '6', '7',
    '8', '9', 'A', 'B', 'C', 'D', 'E', 'F'
  };
  sp_sb_putc(sb, '"');
  if (sp_str_check_ascii(s)) {
    for (uint32_t i = 0; i < s->len; i++) {
      unsigned char c = (unsigned char)s->data[i];
      if (c == 9U) sp_sb_puts(sb, "\\t");
      else if (c == 10U) sp_sb_puts(sb, "\\n");
      else if (c == 13U) sp_sb_puts(sb, "\\r");
      else if (c == 34U) sp_sb_puts(sb, "\\\"");
      else if (c == 92U) sp_sb_puts(sb, "\\\\");
      else if (c >= 32U && c <= 126U) sp_sb_putc(sb, (char)c);
      else {
        char u[6] = {'\\', 'u', '0', '0', HEX[(c >> 4) & 0xFU], HEX[c & 0xFU]};
        sp_sb_puts_n(sb, u, 6U);
      }
    }
  } else {
    const uint16_t *u16 = sp_str_ensure_u16(s);
    for (uint32_t i = 0; i < s->u16_len; i++) {
      uint16_t c = u16[i];
      if (c == 9U) sp_sb_puts(sb, "\\t");
      else if (c == 10U) sp_sb_puts(sb, "\\n");
      else if (c == 13U) sp_sb_puts(sb, "\\r");
      else if (c == 34U) sp_sb_puts(sb, "\\\"");
      else if (c == 92U) sp_sb_puts(sb, "\\\\");
      else if (c >= 32U && c <= 126U) sp_sb_putc(sb, (char)c);
      else {
        char u[6] = {
          '\\', 'u',
          HEX[(c >> 12) & 0xFU],
          HEX[(c >> 8) & 0xFU],
          HEX[(c >> 4) & 0xFU],
          HEX[c & 0xFU]
        };
        sp_sb_puts_n(sb, u, 6U);
      }
    }
  }
  sp_sb_putc(sb, '"');
}

static uint32_t sp_unroll_seq(sp_val seq, sp_valvec_obj **out_items) {
  if (sp_has_tag(seq, SP_TAG_ARRAY)) {
    sp_array *a = (sp_array *)sp_as_obj(seq);
    *out_items = a->data;
    return a->len;
  }
  return sp_unroll_list_to_valvec(seq, out_items);
}

static void sp_format_inner(
  sp_sbuf *sb,
  sp_val v,
  bool is_repr,
  sp_cycle_node *active,
  int *next_cycle,
  bool in_adt_field
);

static void sp_render_skeleton(
  sp_sbuf *sb,
  sp_val skel,
  bool is_repr,
  sp_cycle_node *active,
  int *next_cycle
) {
  if (!sp_has_tag(skel, SP_TAG_ADT)) {
    sp_format_inner(sb, skel, is_repr, active, next_cycle, false);
    return;
  }
  sp_adt *a = (sp_adt *)sp_as_obj(skel);
  const char *vn = a->var_name ? a->var_name : "";
  if (sp_strcmp(vn, "vs-str") == 0 && a->nargs >= 1 && sp_has_tag(a->fields[0], SP_TAG_STR)) {
    sp_str *s = (sp_str *)sp_as_obj(a->fields[0]);
    sp_sb_puts_n(sb, s->data, s->len);
    return;
  }
  if (sp_strcmp(vn, "vs-value") == 0 && a->nargs >= 1) {
    sp_format_inner(sb, a->fields[0], is_repr, active, next_cycle, false);
    return;
  }
  if (sp_strcmp(vn, "vs-collection") == 0 && a->nargs >= 2) {
    sp_str *nm = sp_req_str(a->fields[0]);
    sp_valvec_obj *items = NULL;
    uint32_t n = sp_unroll_seq(a->fields[1], &items);
    sp_sb_putc(sb, '[');
    sp_sb_puts_n(sb, nm->data, nm->len);
    sp_sb_puts(sb, ": ");
    for (uint32_t i = 0; i < n; i++) {
      if (i > 0U) sp_sb_puts(sb, ", ");
      sp_render_skeleton(sb, items->elems[i], true, active, next_cycle);
    }
    sp_sb_putc(sb, ']');
    return;
  }
  if (sp_strcmp(vn, "vs-constr") == 0 && a->nargs >= 2) {
    sp_str *nm = sp_req_str(a->fields[0]);
    sp_valvec_obj *items = NULL;
    uint32_t n = sp_unroll_seq(a->fields[1], &items);
    sp_sb_puts_n(sb, nm->data, nm->len);
    sp_sb_putc(sb, '(');
    for (uint32_t i = 0; i < n; i++) {
      if (i > 0U) sp_sb_puts(sb, ", ");
      sp_render_skeleton(sb, items->elems[i], true, active, next_cycle);
    }
    sp_sb_putc(sb, ')');
    return;
  }
  if (sp_strcmp(vn, "vs-seq") == 0 && a->nargs >= 1) {
    sp_valvec_obj *items = NULL;
    uint32_t n = sp_unroll_seq(a->fields[0], &items);
    for (uint32_t i = 0; i < n; i++) {
      sp_render_skeleton(sb, items->elems[i], is_repr, active, next_cycle);
    }
    return;
  }
  if (sp_strcmp(vn, "vs-matrix") == 0 && a->nargs >= 3) {
    int64_t rc = sp_num_to_exact_i64(a->fields[0], "vs-matrix");
    int64_t cc = sp_num_to_exact_i64(a->fields[1], "vs-matrix");
    sp_sb_puts(sb, "[matrix(");
    sp_sb_put_i64(sb, rc);
    sp_sb_puts(sb, ", ");
    sp_sb_put_i64(sb, cc);
    sp_sb_puts(sb, "): ");
    sp_valvec_obj *items = NULL;
    uint32_t n = sp_unroll_seq(a->fields[2], &items);
    for (uint32_t i = 0; i < n; i++) {
      if (i > 0U) sp_sb_puts(sb, ", ");
      sp_render_skeleton(sb, items->elems[i], true, active, next_cycle);
    }
    sp_sb_putc(sb, ']');
    return;
  }
  if (sp_strcmp(vn, "vs-row") == 0 && a->nargs >= 2) {
    sp_valvec_obj *hdrs = NULL;
    sp_valvec_obj *vals = NULL;
    uint32_t nh = sp_unroll_seq(a->fields[0], &hdrs);
    uint32_t nv = sp_unroll_seq(a->fields[1], &vals);
    sp_sb_puts(sb, "row: ");
    for (uint32_t i = 0; i < nh; i++) {
      if (i > 0U) sp_sb_puts(sb, ", ");
      sp_str *hs = sp_req_str(hdrs->elems[i]);
      sp_sb_puts_n(sb, hs->data, hs->len);
      sp_sb_puts(sb, ": ");
      if (i < nv) sp_render_skeleton(sb, vals->elems[i], true, active, next_cycle);
    }
    return;
  }
  if ((sp_strcmp(vn, "vs-table") == 0 || sp_strcmp(vn, "vs-table-truncated") == 0) && a->nargs >= 2) {
    sp_valvec_obj *hdrs = NULL;
    sp_valvec_obj *rows = NULL;
    uint32_t nh = sp_unroll_seq(a->fields[0], &hdrs);
    uint32_t nr = sp_unroll_seq(a->fields[1], &rows);
    sp_sb_puts(sb, "table: ");
    for (uint32_t i = 0; i < nh; i++) {
      if (i > 0U) sp_sb_puts(sb, ", ");
      sp_str *hs = sp_req_str(hdrs->elems[i]);
      sp_sb_puts_n(sb, hs->data, hs->len);
    }
    if (nr == 0U) {
      sp_sb_puts(sb, " end");
    } else {
      for (uint32_t r = 0; r < nr; r++) {
        sp_sb_puts(sb, "\n  row: ");
        sp_valvec_obj *cells = NULL;
        uint32_t nc = sp_unroll_seq(rows->elems[r], &cells);
        for (uint32_t c = 0; c < nc; c++) {
          if (c > 0U) sp_sb_puts(sb, ", ");
          sp_render_skeleton(sb, cells->elems[c], true, active, next_cycle);
        }
      }
      if (sp_strcmp(vn, "vs-table-truncated") == 0) sp_sb_puts(sb, "\n  ...");
      sp_sb_puts(sb, "\nend");
    }
    return;
  }
  sp_format_inner(sb, skel, is_repr, active, next_cycle, false);
}

static void sp_format_inner(
  sp_sbuf *sb,
  sp_val v,
  bool is_repr,
  sp_cycle_node *active,
  int *next_cycle,
  bool in_adt_field
) {
  if (v == SP_NOTHING) {
    sp_sb_puts(sb, "nothing");
    return;
  }
  if (v == SP_TRUE) {
    sp_sb_puts(sb, "true");
    return;
  }
  if (v == SP_FALSE) {
    sp_sb_puts(sb, "false");
    return;
  }
  if (sp_is_num_val(v)) {
    sp_bytes_obj *nb = sp_num_format_bytes(v);
    sp_sb_puts_n(sb, (const char *)nb->data, nb->byte_len);
    return;
  }
  if (SP_IS_HOST(v)) {
    sp_sb_puts(sb, "<opaque>");
    return;
  }
  if (sp_has_tag(v, SP_TAG_STR)) {
    sp_str *s = (sp_str *)sp_as_obj(v);
    if (is_repr) sp_escape_pyret_str(sb, s);
    else sp_sb_puts_n(sb, s->data, s->len);
    return;
  }
  if (sp_has_tag(v, SP_TAG_CLOSURE)) {
    sp_closure *c = (sp_closure *)sp_as_obj(v);
    if (is_repr && c->name && c->name[0] != '\0') {
      sp_sb_puts(sb, "<function:");
      sp_sb_puts(sb, c->name);
      sp_sb_putc(sb, '>');
    } else {
      sp_sb_puts(sb, "<function>");
    }
    return;
  }
  if (sp_has_tag(v, SP_TAG_METH)) {
    sp_sb_puts(sb, "<method>");
    return;
  }
  if (sp_has_tag(v, SP_TAG_IMM_DICT)) {
    sp_sb_puts(sb, "<opaque:ImmDict>");
    return;
  }
  if (sp_has_tag(v, SP_TAG_MUT_DICT)) {
    sp_sb_puts(sb, "<opaque:MutDict>");
    return;
  }
  if (sp_has_tag(v, SP_TAG_REF)) {
    sp_ref *r = (sp_ref *)sp_as_obj(v);
    sp_cycle_node *hit = sp_find_cycle(active, 1, r->hdr.alloc_id);
    if (hit) {
      if (*hit->assigned_ptr == 0) *hit->assigned_ptr = (*next_cycle)++;
      sp_sb_puts(sb, "<cyclic-ref-");
      sp_sb_put_i64(sb, (int64_t)(*hit->assigned_ptr));
      sp_sb_putc(sb, '>');
      return;
    }
    if (!r->has_val) {
      sp_sb_puts(sb, "<uninitialized-ref>");
      return;
    }
    int assigned = 0;
    sp_cycle_node node = {1, r->hdr.alloc_id, &assigned, active};
    sp_sbuf inner;
    sp_sb_init(&inner);
    sp_format_inner(&inner, r->val, is_repr, &node, next_cycle, false);
    if (g_has_hooks_active && is_repr && !in_adt_field) {
      sp_sb_puts(sb, "ref(");
      sp_sb_puts_n(sb, (const char *)inner.obj->data, inner.len);
      sp_sb_putc(sb, ')');
    } else {
      sp_sb_puts_n(sb, (const char *)inner.obj->data, inner.len);
    }
    return;
  }
  if (sp_has_tag(v, SP_TAG_ARRAY)) {
    sp_array *a = (sp_array *)sp_as_obj(v);
    sp_cycle_node *hit = sp_find_cycle(active, 1, a->hdr.alloc_id);
    if (hit) {
      if (*hit->assigned_ptr == 0) *hit->assigned_ptr = (*next_cycle)++;
      sp_sb_puts(sb, "<cyclic-array-");
      sp_sb_put_i64(sb, (int64_t)(*hit->assigned_ptr));
      sp_sb_putc(sb, '>');
      return;
    }
    int assigned = 0;
    sp_cycle_node node = {1, a->hdr.alloc_id, &assigned, active};
    sp_sb_puts(sb, "[raw-array: ");
    for (uint32_t i = 0; i < a->len; i++) {
      if (i > 0U) sp_sb_puts(sb, ", ");
      sp_format_inner(sb, a->data->elems[i], true, &node, next_cycle, false);
    }
    sp_sb_putc(sb, ']');
    return;
  }
  if (sp_has_tag(v, SP_TAG_TUPLE)) {
    sp_tuple *t = (sp_tuple *)sp_as_obj(v);
    if (g_has_hooks_active && is_repr && t->len == 2 &&
        sp_cstr_eq_val(t->elems[0], "__pyret_fun_arity_req__") &&
        sp_has_tag(t->elems[1], SP_TAG_CLOSURE)) {
      sp_sb_put_i64(sb, (int64_t)((sp_closure *)sp_as_obj(t->elems[1]))->arity);
      return;
    }
    if (g_has_hooks_active && is_repr && t->len == 4 &&
        sp_cstr_eq_val(t->elems[0], "__pyret_narrow_box__") &&
        sp_has_tag(t->elems[2], SP_TAG_ADT)) {
      sp_adt *box = (sp_adt *)sp_as_obj(t->elems[2]);
      if (box->nargs == 1 && sp_has_tag(box->fields[0], SP_TAG_REF)) {
        sp_val target = t->elems[3];
        if ((sp_cstr_eq_val(t->elems[1], "table") && sp_has_tag(target, SP_TAG_TABLE)) ||
            (sp_cstr_eq_val(t->elems[1], "row") && sp_has_tag(target, SP_TAG_ROW)) ||
            (sp_cstr_eq_val(t->elems[1], "adt") && sp_has_tag(target, SP_TAG_ADT))) {
          sp_set_ref(box->fields[0], target);
        }
        return;
      }
    }
    sp_sb_puts(sb, "{ ");
    for (int32_t i = 0; i < t->len; i++) {
      if (i > 0) sp_sb_puts(sb, "; ");
      sp_format_inner(sb, t->elems[i], is_repr, active, next_cycle, false);
    }
    sp_sb_puts(sb, " }");
    return;
  }
  if (sp_has_tag(v, SP_TAG_RECORD)) {
    sp_record *r = (sp_record *)sp_as_obj(v);
    sp_val out_m = SP_UNINIT;
    if (sp_record_lookup(v, "_output", &out_m)) {
      sp_cycle_node *hit = sp_find_cycle(active, 2, r->hdr.alloc_id);
      if (hit) {
        if (*hit->assigned_ptr == 0) *hit->assigned_ptr = (*next_cycle)++;
        sp_sb_puts(sb, "<cyclic-object-");
        sp_sb_put_i64(sb, (int64_t)(*hit->assigned_ptr));
        sp_sb_putc(sb, '>');
        return;
      }
      int assigned = 0;
      sp_cycle_node node = {2, r->hdr.alloc_id, &assigned, active};
      sp_val bound = sp_get_field(v, "_output");
      sp_val skel = sp_call0(bound);
      sp_render_skeleton(sb, skel, is_repr, &node, next_cycle);
      return;
    }
    sp_sb_putc(sb, '{');
    for (int32_t i = 0; i < r->len; i++) {
      if (i > 0) sp_sb_puts(sb, ", ");
      sp_sb_puts(sb, r->fields[i].name);
      sp_sb_puts(sb, ": ");
      sp_format_inner(sb, r->fields[i].val, is_repr, active, next_cycle, false);
    }
    sp_sb_putc(sb, '}');
    return;
  }
  if (sp_has_tag(v, SP_TAG_ROW)) {
    sp_row *rw = (sp_row *)sp_as_obj(v);
    sp_sb_puts(sb, "row: ");
    for (int32_t i = 0; i < rw->ncols; i++) {
      if (i > 0) sp_sb_puts(sb, ", ");
      sp_str *cs = sp_req_str(rw->cols->elems[i]);
      sp_sb_puts_n(sb, cs->data, cs->len);
      sp_sb_puts(sb, ": ");
      sp_format_inner(sb, rw->vals->elems[i], true, active, next_cycle, false);
    }
    return;
  }
  if (sp_has_tag(v, SP_TAG_TABLE)) {
    sp_table *t = (sp_table *)sp_as_obj(v);
    sp_sb_puts(sb, "table: ");
    for (int32_t c = 0; c < t->ncols; c++) {
      if (c > 0) sp_sb_puts(sb, ", ");
      sp_str *cs = sp_req_str(t->cols->elems[c]);
      sp_sb_puts_n(sb, cs->data, cs->len);
    }
    if (t->nrows == 0) {
      sp_sb_puts(sb, " end");
    } else {
      for (int32_t r = 0; r < t->nrows; r++) {
        sp_sb_puts(sb, "\n  row: ");
        sp_valvec_obj *rv = (sp_valvec_obj *)t->rows->ptrs[r];
        for (int32_t c = 0; c < t->ncols; c++) {
          if (c > 0) sp_sb_puts(sb, ", ");
          sp_format_inner(sb, rv->elems[c], true, active, next_cycle, false);
        }
      }
      sp_sb_puts(sb, "\nend");
    }
    return;
  }
  if (sp_has_tag(v, SP_TAG_ADT)) {
    sp_adt *a = (sp_adt *)sp_as_obj(v);
    if (a->adt_id >= 0 && a->adt_id < g_num_adts &&
        g_adt_output_hooks && !SP_IS_UNINIT(g_adt_output_hooks->elems[a->adt_id])) {
      int ns = a->is_singleton ? 3 : 2;
      uint64_t cid = a->is_singleton
                       ? (((uint64_t)(uint32_t)a->adt_id << 32) | (uint32_t)a->var_idx)
                       : a->hdr.alloc_id;
      sp_cycle_node *hit = sp_find_cycle(active, ns, cid);
      if (hit) {
        if (*hit->assigned_ptr == 0) *hit->assigned_ptr = (*next_cycle)++;
        sp_sb_puts(sb, "<cyclic-object-");
        sp_sb_put_i64(sb, (int64_t)(*hit->assigned_ptr));
        sp_sb_putc(sb, '>');
        return;
      }
      int assigned = 0;
      sp_cycle_node node = {ns, cid, &assigned, active};
      sp_val skel = sp_call1(g_adt_output_hooks->elems[a->adt_id], v);
      sp_render_skeleton(sb, skel, is_repr, &node, next_cycle);
      return;
    }
    sp_sb_puts(sb, a->var_name ? a->var_name : "variant");
    if (!a->is_singleton) {
      sp_sb_putc(sb, '(');
      for (int32_t i = 0; i < a->nargs; i++) {
        if (i > 0) sp_sb_puts(sb, ", ");
        sp_format_inner(sb, a->fields[i], is_repr, active, next_cycle, true);
      }
      sp_sb_putc(sb, ')');
    }
    return;
  }
  sp_sb_puts(sb, "<opaque>");
}

static sp_bytes_obj *sp_format_val_bytes(sp_val v, bool is_repr) {
  sp_sync_hooks_from_store();
  sp_sbuf sb;
  sp_sb_init(&sb);
  int next_cycle = 1;
  sp_format_inner(&sb, v, is_repr, NULL, &next_cycle, false);
  sb.obj->byte_len = sb.len;
  return sb.obj;
}

SP_EXPORT("sp_prim_to_string") sp_val sp_prim_to_string(sp_val v) {
  sp_bytes_obj *b = sp_format_val_bytes(v, false);
  return sp_str_lit((const char *)b->data, b->byte_len);
}

SP_EXPORT("sp_prim_to_repr") sp_val sp_prim_to_repr(sp_val v) {
  sp_bytes_obj *b = sp_format_val_bytes(v, true);
  return sp_str_lit((const char *)b->data, b->byte_len);
}

typedef struct {
  int code;
  const char *reason;
} sp_kleene;

typedef struct sp_seen_pair {
  int ns;
  uint64_t id_a;
  uint64_t id_b;
  struct sp_seen_pair *prev;
} sp_seen_pair;

typedef enum {
  SP_LEAF_EXACT = 0,
  SP_LEAF_SMOOTH = 1,
  SP_LEAF_ABS = 2,
  SP_LEAF_REL = 3
} sp_num_leaf_kind;

typedef struct {
  bool is_now;
  sp_num_leaf_kind leaf_kind;
  sp_val tol;
  sp_seen_pair *seen;
} sp_eq_ctx;

static sp_kleene sp_k_combine(sp_kleene x, sp_kleene y) {
  if (x.code == 0 || y.code == 0) return (sp_kleene){0, ""};
  if (x.code == -1) return x;
  if (y.code == -1) return y;
  return (sp_kleene){1, ""};
}

static bool sp_seen_has(sp_seen_pair *top, int ns, uint64_t a, uint64_t b) {
  for (sp_seen_pair *cur = top; cur != NULL; cur = cur->prev) {
    if (cur->ns == ns && cur->id_a == a && cur->id_b == b) return true;
  }
  return false;
}

static sp_kleene sp_eval_num_leaf(const sp_eq_ctx *ctx, sp_val a, sp_val b) {
  if (ctx->leaf_kind == SP_LEAF_EXACT) {
    if (SP_IS_ROUGH(a) || SP_IS_ROUGH(b)) {
      return (sp_kleene){-1, "Roughnums cannot be compared for exact equality"};
    }
    return SP_IS_TRUE(sp_num_equal_slow(a, b)) ? (sp_kleene){1, ""} : (sp_kleene){0, ""};
  }
  sp_val ok = SP_FALSE;
  if (ctx->leaf_kind == SP_LEAF_SMOOTH) ok = sp_prim_num_within3(ctx->tol, a, b);
  else if (ctx->leaf_kind == SP_LEAF_ABS) ok = sp_prim_num_within_abs3(ctx->tol, a, b);
  else ok = sp_prim_num_within_rel3(ctx->tol, a, b);
  return SP_IS_TRUE(ok) ? (sp_kleene){1, ""} : (sp_kleene){0, ""};
}

static sp_kleene sp_compare_kleene(sp_val a0, sp_val b0, const sp_eq_ctx *ctx);

static sp_val sp_eq_cb_fn(sp_closure *self, sp_val x, sp_val y) {
  const sp_eq_ctx *ctx = (const sp_eq_ctx *)(uintptr_t)(uint32_t)SP_UNFIX(self->env[0]);
  sp_kleene kr = sp_compare_kleene(x, y, ctx);
  if (SP_IS_UNINIT(g_eq_equal)) return SP_BOOL(kr.code == 1);
  if (kr.code == 1) return g_eq_equal;
  if (kr.code == 0) return sp_call3(g_eq_not_equal, sp_str_lit("", 0U), x, y);
  return sp_call3(
    g_eq_unknown,
    sp_str_cstr((kr.reason && kr.reason[0] != '\0') ? kr.reason : "Values cannot be compared for equality"),
    x,
    y
  );
}

static sp_kleene sp_eq_res_to_kleene(sp_val er) {
  if (sp_has_tag(er, SP_TAG_ADT)) {
    sp_adt *a = (sp_adt *)sp_as_obj(er);
    const char *vn = a->var_name ? a->var_name : "";
    if (sp_strcmp(vn, "Equal") == 0) return (sp_kleene){1, ""};
    if (sp_strcmp(vn, "NotEqual") == 0) return (sp_kleene){0, ""};
    if (sp_strcmp(vn, "Unknown") == 0) {
      const char *rsn = (a->nargs >= 1 && sp_has_tag(a->fields[0], SP_TAG_STR))
                          ? ((sp_str *)sp_as_obj(a->fields[0]))->data
                          : "Values cannot be compared for equality";
      return (sp_kleene){-1, rsn};
    }
  }
  if (er == SP_TRUE) return (sp_kleene){1, ""};
  return (sp_kleene){0, ""};
}

static sp_kleene sp_compare_kleene(sp_val a0, sp_val b0, const sp_eq_ctx *ctx) {
  sp_val cur_a = a0;
  sp_val cur_b = b0;
  sp_kleene acc = {1, ""};
  for (;;) {
    if (sp_has_tag(cur_a, SP_TAG_CLOSURE) && sp_has_tag(cur_b, SP_TAG_CLOSURE)) {
      return sp_k_combine(acc, (sp_kleene){-1, "Functions cannot be compared for equality"});
    }
    if (sp_has_tag(cur_a, SP_TAG_METH) && sp_has_tag(cur_b, SP_TAG_METH)) {
      return sp_k_combine(acc, (sp_kleene){-1, "Methods cannot be compared for equality"});
    }
    if (sp_is_num_val(cur_a) && sp_is_num_val(cur_b)) {
      return sp_k_combine(acc, sp_eval_num_leaf(ctx, cur_a, cur_b));
    }
    if (sp_has_tag(cur_a, SP_TAG_STR) && sp_has_tag(cur_b, SP_TAG_STR)) {
      return sp_str_eq_raw((sp_str *)sp_as_obj(cur_a), (sp_str *)sp_as_obj(cur_b))
               ? acc
               : (sp_kleene){0, ""};
    }
    if (SP_IS_BOOL(cur_a) && SP_IS_BOOL(cur_b)) {
      return (cur_a == cur_b) ? acc : (sp_kleene){0, ""};
    }
    if (cur_a == SP_NOTHING && cur_b == SP_NOTHING) return acc;

    if (SP_IS_HOST(cur_a) && SP_IS_HOST(cur_b)) {
      return (cur_a == cur_b) ? acc : (sp_kleene){0, ""};
    }

    if (sp_has_tag(cur_a, SP_TAG_IMM_DICT) && sp_has_tag(cur_b, SP_TAG_IMM_DICT)) {
      return (sp_as_obj(cur_a)->alloc_id == sp_as_obj(cur_b)->alloc_id) ? acc : (sp_kleene){0, ""};
    }
    if (sp_has_tag(cur_a, SP_TAG_MUT_DICT) && sp_has_tag(cur_b, SP_TAG_MUT_DICT)) {
      return (sp_as_obj(cur_a)->alloc_id == sp_as_obj(cur_b)->alloc_id) ? acc : (sp_kleene){0, ""};
    }

    if (sp_has_tag(cur_a, SP_TAG_REF) && sp_has_tag(cur_b, SP_TAG_REF)) {
      sp_ref *ra = (sp_ref *)sp_as_obj(cur_a);
      sp_ref *rb = (sp_ref *)sp_as_obj(cur_b);
      if (!ctx->is_now) {
        return (ra->hdr.alloc_id == rb->hdr.alloc_id) ? acc : (sp_kleene){0, ""};
      }
      if (ra->hdr.alloc_id == rb->hdr.alloc_id ||
          sp_seen_has(ctx->seen, 1, ra->hdr.alloc_id, rb->hdr.alloc_id)) {
        return acc;
      }
      if (!ra->has_val || !rb->has_val) {
        sp_raise_err("uninitialized", "Attempted to compare an uninitialized ref");
      }
      sp_seen_pair node = {1, ra->hdr.alloc_id, rb->hdr.alloc_id, ctx->seen};
      sp_eq_ctx nctx = *ctx;
      nctx.seen = &node;
      return sp_k_combine(acc, sp_compare_kleene(ra->val, rb->val, &nctx));
    }

    if (sp_has_tag(cur_a, SP_TAG_ARRAY) && sp_has_tag(cur_b, SP_TAG_ARRAY)) {
      sp_array *aa = (sp_array *)sp_as_obj(cur_a);
      sp_array *ab = (sp_array *)sp_as_obj(cur_b);
      if (!ctx->is_now) {
        return (aa->hdr.alloc_id == ab->hdr.alloc_id) ? acc : (sp_kleene){0, ""};
      }
      if (aa->hdr.alloc_id == ab->hdr.alloc_id ||
          sp_seen_has(ctx->seen, 2, aa->hdr.alloc_id, ab->hdr.alloc_id)) {
        return acc;
      }
      if (aa->len != ab->len) return (sp_kleene){0, ""};
      sp_seen_pair node = {2, aa->hdr.alloc_id, ab->hdr.alloc_id, ctx->seen};
      sp_eq_ctx nctx = *ctx;
      nctx.seen = &node;
      for (uint32_t i = 0; i < aa->len; i++) {
        acc = sp_k_combine(acc, sp_compare_kleene(aa->data->elems[i], ab->data->elems[i], &nctx));
        if (acc.code == 0) return acc;
      }
      return acc;
    }

    if (sp_has_tag(cur_a, SP_TAG_TUPLE) && sp_has_tag(cur_b, SP_TAG_TUPLE)) {
      sp_tuple *ta = (sp_tuple *)sp_as_obj(cur_a);
      sp_tuple *tb = (sp_tuple *)sp_as_obj(cur_b);
      if (ta->hdr.alloc_id == tb->hdr.alloc_id) return acc;
      if (ta->len != tb->len) return (sp_kleene){0, ""};
      for (int32_t i = 0; i < ta->len; i++) {
        acc = sp_k_combine(acc, sp_compare_kleene(ta->elems[i], tb->elems[i], ctx));
        if (acc.code == 0) return acc;
      }
      return acc;
    }

    if (sp_has_tag(cur_a, SP_TAG_RECORD) && sp_has_tag(cur_b, SP_TAG_RECORD)) {
      sp_record *ra = (sp_record *)sp_as_obj(cur_a);
      sp_record *rb = (sp_record *)sp_as_obj(cur_b);
      if (ra->hdr.alloc_id == rb->hdr.alloc_id) return acc;
      sp_val eq_a = SP_UNINIT;
      sp_val eq_b = SP_UNINIT;
      bool has_a = sp_record_lookup(cur_a, "_equals", &eq_a);
      bool has_b = sp_record_lookup(cur_b, "_equals", &eq_b);
      if (has_a != has_b) return (sp_kleene){0, ""};
      if (has_a) {
        if (sp_seen_has(ctx->seen, 3, ra->hdr.alloc_id, rb->hdr.alloc_id)) return acc;
        sp_seen_pair node = {3, ra->hdr.alloc_id, rb->hdr.alloc_id, ctx->seen};
        sp_eq_ctx nctx = *ctx;
        nctx.seen = &node;
        sp_val env[2] = {SP_FIX((int32_t)(uintptr_t)&nctx), nctx.tol};
        sp_val cb = sp_mk_closure((void *)&sp_eq_cb_fn, 2, 2, NULL, env);
        sp_val bound = sp_get_field(cur_a, "_equals");
        return sp_k_combine(acc, sp_eq_res_to_kleene(sp_call2(bound, cur_b, cb)));
      }
      if (ra->len != rb->len) return (sp_kleene){0, ""};
      for (int32_t i = 0; i < ra->len; i++) {
        sp_val vb = SP_UNINIT;
        if (!sp_record_lookup(cur_b, ra->fields[i].name, &vb)) return (sp_kleene){0, ""};
      }
      for (int32_t i = 0; i < ra->len; i++) {
        sp_val vb = SP_UNINIT;
        sp_record_lookup(cur_b, ra->fields[i].name, &vb);
        acc = sp_k_combine(acc, sp_compare_kleene(ra->fields[i].val, vb, ctx));
        if (acc.code == 0) return acc;
      }
      return acc;
    }

    if (sp_has_tag(cur_a, SP_TAG_ADT) && sp_has_tag(cur_b, SP_TAG_ADT)) {
      sp_adt *aa = (sp_adt *)sp_as_obj(cur_a);
      sp_adt *ab = (sp_adt *)sp_as_obj(cur_b);
      if (aa->adt_id != ab->adt_id) return (sp_kleene){0, ""};
      if (!aa->is_singleton && !ab->is_singleton && aa->hdr.alloc_id == ab->hdr.alloc_id) return acc;
      if (aa->adt_id >= 0 && aa->adt_id < g_num_adts &&
          g_adt_equals_hooks && !SP_IS_UNINIT(g_adt_equals_hooks->elems[aa->adt_id])) {
        if ((aa->is_singleton && ab->is_singleton && aa->var_idx == ab->var_idx) ||
            (!aa->is_singleton && !ab->is_singleton &&
             sp_seen_has(ctx->seen, 4, aa->hdr.alloc_id, ab->hdr.alloc_id))) {
          return acc;
        }
        sp_seen_pair node = {4, aa->hdr.alloc_id, ab->hdr.alloc_id, ctx->seen};
        sp_eq_ctx nctx = *ctx;
        if (!aa->is_singleton && !ab->is_singleton) nctx.seen = &node;
        sp_val env[2] = {SP_FIX((int32_t)(uintptr_t)&nctx), nctx.tol};
        sp_val cb = sp_mk_closure((void *)&sp_eq_cb_fn, 2, 2, NULL, env);
        sp_val er = sp_call3(g_adt_equals_hooks->elems[aa->adt_id], cur_a, cur_b, cb);
        return sp_k_combine(acc, sp_eq_res_to_kleene(er));
      }
      if (aa->var_idx != ab->var_idx || aa->nargs != ab->nargs) return (sp_kleene){0, ""};
      if (aa->nargs == 0) return acc;
      if (aa->nargs == 2) {
        acc = sp_k_combine(acc, sp_compare_kleene(aa->fields[0], ab->fields[0], ctx));
        if (acc.code == 0) return acc;
        cur_a = aa->fields[1];
        cur_b = ab->fields[1];
        continue;
      }
      for (int32_t i = 0; i < aa->nargs; i++) {
        acc = sp_k_combine(acc, sp_compare_kleene(aa->fields[i], ab->fields[i], ctx));
        if (acc.code == 0) return acc;
      }
      return acc;
    }

    if (sp_has_tag(cur_a, SP_TAG_ROW) && sp_has_tag(cur_b, SP_TAG_ROW)) {
      sp_row *ra = (sp_row *)sp_as_obj(cur_a);
      sp_row *rb = (sp_row *)sp_as_obj(cur_b);
      if (ra->hdr.alloc_id == rb->hdr.alloc_id) return acc;
      if (ra->ncols != rb->ncols) return (sp_kleene){0, ""};
      for (int32_t i = 0; i < ra->ncols; i++) {
        if (!sp_str_eq_raw(sp_req_str(ra->cols->elems[i]), sp_req_str(rb->cols->elems[i]))) {
          return (sp_kleene){0, ""};
        }
      }
      for (int32_t i = 0; i < ra->ncols; i++) {
        acc = sp_k_combine(acc, sp_compare_kleene(ra->vals->elems[i], rb->vals->elems[i], ctx));
        if (acc.code == 0) return acc;
      }
      return acc;
    }

    if (sp_has_tag(cur_a, SP_TAG_TABLE) && sp_has_tag(cur_b, SP_TAG_TABLE)) {
      sp_table *ta = (sp_table *)sp_as_obj(cur_a);
      sp_table *tb = (sp_table *)sp_as_obj(cur_b);
      if (ta->hdr.alloc_id == tb->hdr.alloc_id) return acc;
      if (ta->ncols != tb->ncols || ta->nrows != tb->nrows) return (sp_kleene){0, ""};
      for (int32_t c = 0; c < ta->ncols; c++) {
        if (!sp_str_eq_raw(sp_req_str(ta->cols->elems[c]), sp_req_str(tb->cols->elems[c]))) {
          return (sp_kleene){0, ""};
        }
      }
      for (int32_t r = 0; r < ta->nrows; r++) {
        sp_valvec_obj *rva = (sp_valvec_obj *)ta->rows->ptrs[r];
        sp_valvec_obj *rvb = (sp_valvec_obj *)tb->rows->ptrs[r];
        for (int32_t c = 0; c < ta->ncols; c++) {
          acc = sp_k_combine(acc, sp_compare_kleene(rva->elems[c], rvb->elems[c], ctx));
          if (acc.code == 0) return acc;
        }
      }
      return acc;
    }

    return (sp_kleene){0, ""};
  }
}

int sp_eq3_values(sp_val a, sp_val b, bool is_now) {
  sp_sync_hooks_from_store();
  sp_eq_ctx ctx = {is_now, SP_LEAF_EXACT, SP_FIX(0), NULL};
  return sp_compare_kleene(a, b, &ctx).code;
}

static sp_val sp_kleene_to_bool(sp_kleene kr) {
  if (kr.code == 1) return SP_TRUE;
  if (kr.code == 0) return SP_FALSE;
  sp_raise_err(
    "equality-failure",
    (kr.reason && kr.reason[0] != '\0') ? kr.reason : "Values cannot be compared for equality"
  );
}

SP_EXPORT("sp_prim_equal_always") sp_val sp_prim_equal_always(sp_val a, sp_val b) {
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) return SP_BOOL(a == b);
  if (SP_IS_BOOL(a) && SP_IS_BOOL(b)) return SP_BOOL(a == b);
  if (a == SP_NOTHING && b == SP_NOTHING) return SP_TRUE;
  sp_sync_hooks_from_store();
  sp_eq_ctx ctx = {false, SP_LEAF_EXACT, SP_FIX(0), NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

SP_EXPORT("sp_prim_not_equal_always") sp_val sp_prim_not_equal_always(sp_val a, sp_val b) {
  return (sp_prim_equal_always(a, b) == SP_TRUE) ? SP_FALSE : SP_TRUE;
}

SP_EXPORT("sp_prim_equal_now") sp_val sp_prim_equal_now(sp_val a, sp_val b) {
  sp_sync_hooks_from_store();
  sp_eq_ctx ctx = {true, SP_LEAF_EXACT, SP_FIX(0), NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

SP_EXPORT("sp_prim_identical") sp_val sp_prim_identical(sp_val a, sp_val b) {
  if (sp_has_tag(a, SP_TAG_CLOSURE) && sp_has_tag(b, SP_TAG_CLOSURE)) {
    sp_raise_err("equality-failure", "Functions cannot be compared for identity");
  }
  if (sp_has_tag(a, SP_TAG_METH) && sp_has_tag(b, SP_TAG_METH)) {
    sp_raise_err("equality-failure", "Methods cannot be compared for identity");
  }
  if (sp_is_num_val(a) && sp_is_num_val(b)) {
    bool ar = SP_IS_ROUGH(a);
    bool br = SP_IS_ROUGH(b);
    if (ar && br) sp_raise_err("equality-failure", "Roughnums cannot be compared for identity");
    if (ar || br) return SP_FALSE;
    return sp_num_equal_slow(a, b);
  }
  if (sp_has_tag(a, SP_TAG_STR) && sp_has_tag(b, SP_TAG_STR)) {
    return SP_BOOL(sp_str_eq_raw((sp_str *)sp_as_obj(a), (sp_str *)sp_as_obj(b)));
  }
  if (SP_IS_BOOL(a) && SP_IS_BOOL(b)) return SP_BOOL(a == b);
  if (a == SP_NOTHING && b == SP_NOTHING) return SP_TRUE;
  if (SP_IS_HOST(a) && SP_IS_HOST(b)) return SP_BOOL(a == b);
  if (SP_IS_PTR(a) && SP_IS_PTR(b)) {
    sp_obj *oa = sp_as_obj(a);
    sp_obj *ob = sp_as_obj(b);
    if (oa->tag != ob->tag) return SP_FALSE;
    if (oa->tag == (uint8_t)SP_TAG_ADT) {
      sp_adt *aa = (sp_adt *)oa;
      sp_adt *ab = (sp_adt *)ob;
      if (aa->is_singleton && ab->is_singleton) {
        return SP_BOOL(aa->adt_id == ab->adt_id && aa->var_idx == ab->var_idx);
      }
      if (aa->is_singleton != ab->is_singleton) return SP_FALSE;
    }
    return SP_BOOL(oa->alloc_id == ob->alloc_id);
  }
  return SP_FALSE;
}

static sp_val sp_get_default_rough_tol(void) {
  if (SP_IS_UNINIT(g_default_rough_tol)) {
    g_default_rough_tol = sp_exact_lit("1", "1000000");
  }
  return g_default_rough_tol;
}

SP_EXPORT("sp_prim_roughly_equal") sp_val sp_prim_roughly_equal(sp_val a, sp_val b) {
  return sp_prim_within3(sp_get_default_rough_tol(), a, b);
}

SP_EXPORT("sp_prim_roughly_equal_now") sp_val sp_prim_roughly_equal_now(sp_val a, sp_val b) {
  return sp_prim_within_now3(sp_get_default_rough_tol(), a, b);
}

SP_EXPORT("sp_prim_within3") sp_val sp_prim_within3(sp_val tol, sp_val a, sp_val b) {
  sp_sync_hooks_from_store();
  sp_prim_check_non_neg_tol(tol);
  sp_eq_ctx ctx = {false, SP_LEAF_SMOOTH, tol, NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

SP_EXPORT("sp_prim_within_abs3") sp_val sp_prim_within_abs3(sp_val tol, sp_val a, sp_val b) {
  sp_sync_hooks_from_store();
  sp_prim_check_non_neg_tol(tol);
  sp_eq_ctx ctx = {false, SP_LEAF_ABS, tol, NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

SP_EXPORT("sp_prim_within_rel3") sp_val sp_prim_within_rel3(sp_val tol, sp_val a, sp_val b) {
  sp_sync_hooks_from_store();
  sp_prim_check_non_neg_tol(tol);
  sp_eq_ctx ctx = {false, SP_LEAF_REL, tol, NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

SP_EXPORT("sp_prim_within_now3") sp_val sp_prim_within_now3(sp_val tol, sp_val a, sp_val b) {
  sp_sync_hooks_from_store();
  sp_prim_check_non_neg_tol(tol);
  sp_eq_ctx ctx = {true, SP_LEAF_SMOOTH, tol, NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

SP_EXPORT("sp_prim_within_abs_now3") sp_val sp_prim_within_abs_now3(sp_val tol, sp_val a, sp_val b) {
  sp_sync_hooks_from_store();
  sp_prim_check_non_neg_tol(tol);
  sp_eq_ctx ctx = {true, SP_LEAF_ABS, tol, NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

SP_EXPORT("sp_prim_within_rel_now3") sp_val sp_prim_within_rel_now3(sp_val tol, sp_val a, sp_val b) {
  sp_sync_hooks_from_store();
  sp_prim_check_non_neg_tol(tol);
  sp_eq_ctx ctx = {true, SP_LEAF_REL, tol, NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

SP_EXPORT("sp_prim_is_boolean") sp_val sp_prim_is_boolean(sp_val v) {
  return SP_BOOL(SP_IS_BOOL(v));
}
SP_EXPORT("sp_prim_is_number") sp_val sp_prim_is_number(sp_val v) {
  return SP_BOOL(sp_is_num_val(v));
}
SP_EXPORT("sp_prim_is_string") sp_val sp_prim_is_string(sp_val v) {
  return SP_BOOL(sp_has_tag(v, SP_TAG_STR));
}
SP_EXPORT("sp_prim_is_nothing") sp_val sp_prim_is_nothing(sp_val v) {
  return SP_BOOL(v == SP_NOTHING);
}
SP_EXPORT("sp_prim_is_function") sp_val sp_prim_is_function(sp_val v) {
  return SP_BOOL(sp_has_tag(v, SP_TAG_CLOSURE));
}
SP_EXPORT("sp_prim_is_tuple") sp_val sp_prim_is_tuple(sp_val v) {
  return SP_BOOL(sp_has_tag(v, SP_TAG_TUPLE));
}
SP_EXPORT("sp_prim_is_object") sp_val sp_prim_is_object(sp_val v) {
  return SP_BOOL(sp_has_tag(v, SP_TAG_RECORD) || sp_has_tag(v, SP_TAG_ADT));
}
SP_EXPORT("sp_prim_is_table") sp_val sp_prim_is_table(sp_val v) {
  return SP_BOOL(sp_has_tag(v, SP_TAG_TABLE));
}
SP_EXPORT("sp_prim_is_row") sp_val sp_prim_is_row(sp_val v) {
  return SP_BOOL(sp_has_tag(v, SP_TAG_ROW));
}
SP_EXPORT("sp_prim_is_raw_array") sp_val sp_prim_is_raw_array(sp_val v) {
  return SP_BOOL(sp_has_tag(v, SP_TAG_ARRAY));
}
SP_EXPORT("sp_prim_is_ref") sp_val sp_prim_is_ref(sp_val v) {
  return SP_BOOL(sp_has_tag(v, SP_TAG_REF));
}

SP_EXPORT("sp_prim_has_field") sp_val sp_prim_has_field(sp_val v, sp_val field) {
  if (!sp_has_tag(v, SP_TAG_RECORD)) {
    sp_raise_err("domain-error", "has-field: expected an object");
  }
  sp_str *fs = sp_req_str(field);
  return SP_BOOL(sp_record_lookup(v, fs->data, NULL));
}

SP_EXPORT("sp_prim_print_val") sp_val sp_prim_print_val(sp_val v) {
  if (g_canonical_json_mode) {
    return SP_NOTHING;
  }
  if (sp_has_tag(v, SP_TAG_TUPLE)) {
    sp_tuple *t = (sp_tuple *)sp_as_obj(v);
    if (t->len == 2 && sp_cstr_eq_val(t->elems[0], "__pyret_display__")) {
      sp_bytes_obj *b = sp_format_val_bytes(t->elems[1], false);
      if (b->byte_len > 0U) {
        sp_host_write(1, (const char *)b->data, b->byte_len);
      }
      return SP_NOTHING;
    }
    if (t->len == 3 && sp_cstr_eq_val(t->elems[0], "__pyret_spy__") &&
        sp_has_tag(t->elems[2], SP_TAG_TUPLE)) {
      if (sp_has_tag(t->elems[1], SP_TAG_STR)) {
        sp_str *msg = (sp_str *)sp_as_obj(t->elems[1]);
        if (msg->len > 0U) {
          sp_host_write(1, msg->data, msg->len);
          sp_host_write(1, ":\n", 2U);
        }
      }
      sp_tuple *items = (sp_tuple *)sp_as_obj(t->elems[2]);
      for (int32_t i = 0; i < items->len; i++) {
        if (sp_has_tag(items->elems[i], SP_TAG_TUPLE)) {
          sp_tuple *it = (sp_tuple *)sp_as_obj(items->elems[i]);
          if (it->len == 3) {
            sp_str *nm = sp_req_str(it->elems[0]);
            sp_bytes_obj *rp = sp_format_val_bytes(it->elems[2], true);
            sp_sbuf line;
            sp_sb_init(&line);
            sp_sb_puts(&line, "Spying ");
            sp_sb_puts_n(&line, nm->data, nm->len);
            sp_sb_puts(&line, ": ");
            sp_sb_puts_n(&line, (const char *)rp->data, rp->byte_len);
            sp_sb_putc(&line, '\n');
            sp_host_write(1, (const char *)line.obj->data, line.len);
          }
        }
      }
      return SP_NOTHING;
    }
  }
  sp_bytes_obj *b = sp_format_val_bytes(v, false);
  if (b->byte_len > 0U) {
    sp_host_write(1, (const char *)b->data, b->byte_len);
  }
  return SP_NOTHING;
}

SP_EXPORT("sp_prim_display_val") sp_val sp_prim_display_val(sp_val v) {
  if (g_canonical_json_mode) return SP_NOTHING;
  sp_bytes_obj *b = sp_format_val_bytes(v, false);
  if (b->byte_len > 0U) {
    sp_host_write(1, (const char *)b->data, b->byte_len);
  }
  return SP_NOTHING;
}

SP_EXPORT("sp_prim_print_error") sp_val sp_prim_print_error(sp_val v) {
  if (g_canonical_json_mode) return SP_NOTHING;
  sp_bytes_obj *b = sp_format_val_bytes(v, false);
  if (b->byte_len > 0U) {
    sp_host_write(2, (const char *)b->data, b->byte_len);
  }
  return SP_NOTHING;
}

SP_EXPORT("sp_prim_display_error") sp_val sp_prim_display_error(sp_val v) {
  if (g_canonical_json_mode) return SP_NOTHING;
  sp_bytes_obj *b = sp_format_val_bytes(v, false);
  if (b->byte_len > 0U) {
    sp_host_write(2, (const char *)b->data, b->byte_len);
  }
  return SP_NOTHING;
}

SP_EXPORT("sp_prim_time_now") sp_val sp_prim_time_now(void) {
  return sp_host_sys_op(SP_SYS_TIME_NOW, SP_NOTHING, SP_NOTHING);
}

SP_EXPORT("sp_prim_io_input") sp_val sp_prim_io_input(void) {
  return sp_host_sys_op(SP_SYS_IO_INPUT, SP_NOTHING, SP_NOTHING);
}

SP_EXPORT("sp_prim_io_prompt") sp_val sp_prim_io_prompt(sp_val msg) {
  sp_req_str(msg);
  return sp_host_sys_op(SP_SYS_IO_PROMPT, msg, SP_NOTHING);
}

SP_EXPORT("sp_prim_fs_read_file") sp_val sp_prim_fs_read_file(sp_val p) {
  sp_req_str(p);
  return sp_host_sys_op(SP_SYS_FS_READ_FILE, p, SP_NOTHING);
}

SP_EXPORT("sp_prim_fs_write_file") sp_val sp_prim_fs_write_file(sp_val p, sp_val content) {
  sp_req_str(p);
  sp_req_str(content);
  return sp_host_sys_op(SP_SYS_FS_WRITE_FILE, p, content);
}

SP_EXPORT("sp_prim_fs_append_file") sp_val sp_prim_fs_append_file(sp_val p, sp_val content) {
  sp_req_str(p);
  sp_req_str(content);
  return sp_host_sys_op(SP_SYS_FS_APPEND_FILE, p, content);
}

SP_EXPORT("sp_prim_fs_exists") sp_val sp_prim_fs_exists(sp_val p) {
  sp_req_str(p);
  return sp_host_sys_op(SP_SYS_FS_EXISTS, p, SP_NOTHING);
}

SP_EXPORT("sp_prim_fs_is_file") sp_val sp_prim_fs_is_file(sp_val p) {
  sp_req_str(p);
  return sp_host_sys_op(SP_SYS_FS_IS_FILE, p, SP_NOTHING);
}

SP_EXPORT("sp_prim_fs_is_dir") sp_val sp_prim_fs_is_dir(sp_val p) {
  sp_req_str(p);
  return sp_host_sys_op(SP_SYS_FS_IS_DIR, p, SP_NOTHING);
}

SP_EXPORT("sp_prim_fs_create_dir") sp_val sp_prim_fs_create_dir(sp_val p) {
  sp_req_str(p);
  return sp_host_sys_op(SP_SYS_FS_CREATE_DIR, p, SP_NOTHING);
}

SP_EXPORT("sp_prim_fs_list_files") sp_val sp_prim_fs_list_files(sp_val p) {
  sp_req_str(p);
  sp_val res = sp_host_sys_op(SP_SYS_FS_LIST_FILES, p, SP_NOTHING);
  if (sp_has_tag(res, SP_TAG_ADT)) {
    return sp_raw_array_from_list(res);
  }
  return res;
}

SP_EXPORT("sp_prim_fs_stat_times") sp_val sp_prim_fs_stat_times(sp_val p) {
  sp_req_str(p);
  sp_val res = sp_host_sys_op(SP_SYS_FS_STAT_TIMES, p, SP_NOTHING);
  if (sp_has_tag(res, SP_TAG_TUPLE)) {
    sp_tuple *t = (sp_tuple *)sp_as_obj(res);
    if (t->len == 3) {
      sp_val elems[4] = {t->elems[0], t->elems[2], t->elems[1], SP_FIX(0)};
      return sp_mk_tuple(4, elems);
    }
  }
  return res;
}

SP_EXPORT("sp_prim_fs_real_path") sp_val sp_prim_fs_real_path(sp_val p) {
  sp_req_str(p);
  return sp_host_sys_op(SP_SYS_FS_REAL_PATH, p, SP_NOTHING);
}

static sp_bytes_obj *sp_posix_normalize_bytes(const char *p, size_t plen) {
  if (!p || plen == 0U) {
    sp_bytes_obj *b = sp_alloc_bytes(1U);
    b->data[0] = '.';
    b->data[1] = '\0';
    return b;
  }
  bool abs_path = (p[0] == '/');
  sp_bytes_obj *sbuf = sp_alloc_bytes((plen + 2U) * sizeof(uint32_t) * 2U);
  uint32_t *seg_off = (uint32_t *)(void *)sbuf->data;
  uint32_t *seg_len = seg_off + (plen + 2U);
  uint32_t n = 0U;

  size_t i = 0U;
  while (i < plen) {
    while (i < plen && p[i] == '/') i++;
    if (i >= plen) break;
    size_t start = i;
    while (i < plen && p[i] != '/') i++;
    size_t slen = i - start;
    if (slen == 1U && p[start] == '.') {
      continue;
    }
    if (slen == 2U && p[start] == '.' && p[start + 1U] == '.') {
      if (n > 0U && !(seg_len[n - 1U] == 2U && p[seg_off[n - 1U]] == '.' && p[seg_off[n - 1U] + 1U] == '.')) {
        n--;
      } else if (!abs_path) {
        seg_off[n] = (uint32_t)start;
        seg_len[n] = 2U;
        n++;
      }
    } else {
      seg_off[n] = (uint32_t)start;
      seg_len[n] = (uint32_t)slen;
      n++;
    }
  }

  sp_sbuf sb;
  sp_sb_init(&sb);
  if (abs_path) sp_sb_putc(&sb, '/');
  for (uint32_t k = 0; k < n; k++) {
    if (k > 0U) sp_sb_putc(&sb, '/');
    sp_sb_puts_n(&sb, p + seg_off[k], seg_len[k]);
  }
  if (sb.len == 0U) sp_sb_putc(&sb, '.');
  sb.obj->byte_len = sb.len;
  return sb.obj;
}

SP_EXPORT("sp_prim_path_normalize") sp_val sp_prim_path_normalize(sp_val p) {
  sp_str *ps = sp_req_str(p);
  sp_bytes_obj *nb = sp_posix_normalize_bytes(ps->data, ps->len);
  return sp_str_lit((const char *)nb->data, nb->byte_len);
}

SP_EXPORT("sp_prim_path_join") sp_val sp_prim_path_join(sp_val a, sp_val b) {
  sp_str *sa = sp_req_str(a);
  sp_str *sb = sp_req_str(b);
  if (sa->len == 0U) return sp_prim_path_normalize(b);
  if (sb->len == 0U) return sp_prim_path_normalize(a);
  sp_sbuf buf;
  sp_sb_init(&buf);
  sp_sb_puts_n(&buf, sa->data, sa->len);
  sp_sb_putc(&buf, '/');
  sp_sb_puts_n(&buf, sb->data, sb->len);
  sp_bytes_obj *nb = sp_posix_normalize_bytes((const char *)buf.obj->data, buf.len);
  return sp_str_lit((const char *)nb->data, nb->byte_len);
}

SP_EXPORT("sp_prim_path_resolve") sp_val sp_prim_path_resolve(sp_val p) {
  sp_str *ps = sp_req_str(p);
  if (ps->len > 0U && ps->data[0] == '/') {
    return sp_prim_path_normalize(p);
  }
  return sp_host_sys_op(SP_SYS_PATH_RESOLVE, p, SP_NOTHING);
}

SP_EXPORT("sp_prim_path_dirname") sp_val sp_prim_path_dirname(sp_val p) {
  sp_str *ps = sp_req_str(p);
  sp_bytes_obj *nb = sp_posix_normalize_bytes(ps->data, ps->len);
  const char *norm = (const char *)nb->data;
  uint32_t nlen = nb->byte_len;
  int64_t last_slash = -1;
  for (uint32_t i = 0; i < nlen; i++) {
    if (norm[i] == '/') last_slash = (int64_t)i;
  }
  if (last_slash < 0) return sp_str_lit(".", 1U);
  if (last_slash == 0) return sp_str_lit("/", 1U);
  return sp_str_lit(norm, (uint32_t)last_slash);
}

SP_EXPORT("sp_prim_path_basename") sp_val sp_prim_path_basename(sp_val p, sp_val ext) {
  sp_str *ps = sp_req_str(p);
  sp_str *es = sp_req_str(ext);
  sp_bytes_obj *nb = sp_posix_normalize_bytes(ps->data, ps->len);
  const char *norm = (const char *)nb->data;
  uint32_t nlen = nb->byte_len;
  if (nlen == 1U && norm[0] == '/') return sp_str_lit("", 0U);
  int64_t last_slash = -1;
  for (uint32_t i = 0; i < nlen; i++) {
    if (norm[i] == '/') last_slash = (int64_t)i;
  }
  const char *base = (last_slash >= 0) ? (norm + last_slash + 1) : norm;
  uint32_t blen = (last_slash >= 0) ? (nlen - (uint32_t)(last_slash + 1)) : nlen;
  if (es->len > 0U && blen > es->len && memcmp(base + (blen - es->len), es->data, es->len) == 0) {
    blen -= es->len;
  }
  return sp_str_lit(base, blen);
}

SP_EXPORT("sp_prim_path_extname") sp_val sp_prim_path_extname(sp_val p) {
  sp_str *bs = sp_req_str(sp_prim_path_basename(p, sp_str_lit("", 0U)));
  int64_t last_dot = -1;
  for (uint32_t i = 0; i < bs->len; i++) {
    if (bs->data[i] == '.') last_dot = (int64_t)i;
  }
  if (last_dot <= 0) return sp_str_lit("", 0U);
  return sp_str_lit(bs->data + last_dot, bs->len - (uint32_t)last_dot);
}

static uint32_t sp_split_path_segs(const char *p, uint32_t len, uint32_t *offs, uint32_t *lens) {
  uint32_t n = 0U;
  uint32_t i = 0U;
  while (i < len) {
    while (i < len && p[i] == '/') i++;
    if (i >= len) break;
    uint32_t start = i;
    while (i < len && p[i] != '/') i++;
    offs[n] = start;
    lens[n] = i - start;
    n++;
  }
  return n;
}

SP_EXPORT("sp_prim_path_relative") sp_val sp_prim_path_relative(sp_val from, sp_val to) {
  sp_str *sf = sp_req_str(sp_prim_path_resolve(from));
  sp_str *st = sp_req_str(sp_prim_path_resolve(to));
  if (sp_str_eq_raw(sf, st)) return sp_str_lit("", 0U);

  sp_bytes_obj *fbuf = sp_alloc_bytes((size_t)(sf->len + 2U) * sizeof(uint32_t) * 2U);
  uint32_t *foff = (uint32_t *)(void *)fbuf->data;
  uint32_t *flen = foff + (sf->len + 2U);
  uint32_t nf = sp_split_path_segs(sf->data, sf->len, foff, flen);

  sp_bytes_obj *tbuf = sp_alloc_bytes((size_t)(st->len + 2U) * sizeof(uint32_t) * 2U);
  uint32_t *toff = (uint32_t *)(void *)tbuf->data;
  uint32_t *tlen = toff + (st->len + 2U);
  uint32_t nt = sp_split_path_segs(st->data, st->len, toff, tlen);

  uint32_t common = 0U;
  while (common < nf && common < nt &&
         flen[common] == tlen[common] &&
         memcmp(sf->data + foff[common], st->data + toff[common], flen[common]) == 0) {
    common++;
  }

  sp_sbuf sb;
  sp_sb_init(&sb);
  for (uint32_t i = common; i < nf; i++) {
    if (sb.len > 0U) sp_sb_putc(&sb, '/');
    sp_sb_puts(&sb, "..");
  }
  for (uint32_t i = common; i < nt; i++) {
    if (sb.len > 0U) sp_sb_putc(&sb, '/');
    sp_sb_puts_n(&sb, st->data + toff[i], tlen[i]);
  }
  return sp_str_lit((const char *)sb.obj->data, sb.len);
}

SP_EXPORT("sp_prim_path_is_absolute") sp_val sp_prim_path_is_absolute(sp_val p) {
  sp_str *ps = sp_req_str(p);
  return SP_BOOL(ps->len > 0U && ps->data[0] == '/');
}

SP_EXPORT("sp_prim_path_sep") sp_val sp_prim_path_sep(void) {
  return sp_str_lit("/", 1U);
}

SP_EXPORT("sp_prim_sys_exit") sp_val sp_prim_sys_exit(sp_val code, sp_val quiet) {
  int32_t ec = (int32_t)sp_num_to_exact_i64(code, "sys-exit");
  bool q = SP_IS_TRUE(quiet);
  sp_sbuf tag_sb;
  sp_sb_init(&tag_sb);
  sp_sb_puts(&tag_sb, q ? "__pyret_exit_quiet__:" : "__pyret_exit__:");
  sp_sb_put_i64(&tag_sb, (int64_t)ec);
  sp_val payload = sp_str_lit((const char *)tag_sb.obj->data, tag_sb.len);

  sp_sbuf msg_sb;
  sp_sb_init(&msg_sb);
  if (!q) {
    sp_sb_puts(&msg_sb, "Exited with code ");
    sp_sb_put_i64(&msg_sb, (int64_t)ec);
  }
  msg_sb.obj->byte_len = msg_sb.len;

  sp_exn *e = sp_alloc_exn_raw("user-raise", msg_sb.obj, payload);
  e->is_exit = 1U;
  e->quiet_exit = q ? 1U : 0U;
  e->exit_code = ec;
  sp_wasm_throw(SP_PTR_VAL(e));
  __builtin_unreachable();
}

SP_EXPORT("sp_prim_sys_get_cli_args") sp_val sp_prim_sys_get_cli_args(void) {
  sp_val res = sp_host_sys_op(SP_SYS_CLI_ARGS, SP_NOTHING, SP_NOTHING);
  if (sp_has_tag(res, SP_TAG_ADT)) {
    return sp_raw_array_from_list(res);
  }
  return res;
}

SP_EXPORT("sp_prim_unmodeled_host") sp_val sp_prim_unmodeled_host(void) {
  sp_raise_err("unmodeled-host", "Unmodeled host operation");
}

static sp_val sp_ffi_unmod_0(sp_closure *c) {
  sp_raise_err("unmodeled-host", c->name);
}
static sp_val sp_ffi_unmod_1(sp_closure *c, sp_val a0) {
  (void)a0;
  sp_raise_err("unmodeled-host", c->name);
}
static sp_val sp_ffi_unmod_2(sp_closure *c, sp_val a0, sp_val a1) {
  (void)a0; (void)a1;
  sp_raise_err("unmodeled-host", c->name);
}
static sp_val sp_ffi_unmod_3(sp_closure *c, sp_val a0, sp_val a1, sp_val a2) {
  (void)a0; (void)a1; (void)a2;
  sp_raise_err("unmodeled-host", c->name);
}
static sp_val sp_ffi_unmod_4(sp_closure *c, sp_val a0, sp_val a1, sp_val a2, sp_val a3) {
  (void)a0; (void)a1; (void)a2; (void)a3;
  sp_raise_err("unmodeled-host", c->name);
}
static sp_val sp_ffi_unmod_5(sp_closure *c, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4) {
  (void)a0; (void)a1; (void)a2; (void)a3; (void)a4;
  sp_raise_err("unmodeled-host", c->name);
}
static sp_val sp_ffi_unmod_6(sp_closure *c, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4, sp_val a5) {
  (void)a0; (void)a1; (void)a2; (void)a3; (void)a4; (void)a5;
  sp_raise_err("unmodeled-host", c->name);
}
static sp_val sp_ffi_unmod_N(sp_closure *c, const sp_val *argv) {
  (void)argv;
  sp_raise_err("unmodeled-host", c->name);
}

SP_EXPORT("sp_ffi_unmodeled_closure") sp_val sp_ffi_unmodeled_closure(int32_t arity, const char *name) {
  void *fn = NULL;
  switch (arity) {
    case 0: fn = (void *)&sp_ffi_unmod_0; break;
    case 1: fn = (void *)&sp_ffi_unmod_1; break;
    case 2: fn = (void *)&sp_ffi_unmod_2; break;
    case 3: fn = (void *)&sp_ffi_unmod_3; break;
    case 4: fn = (void *)&sp_ffi_unmod_4; break;
    case 5: fn = (void *)&sp_ffi_unmod_5; break;
    case 6: fn = (void *)&sp_ffi_unmod_6; break;
    default: fn = (void *)&sp_ffi_unmod_N; break;
  }
  return sp_mk_closure(fn, arity, 0, name, NULL);
}

static inline sp_val sp_ffi_dispatch(int32_t slot, int32_t argc, const sp_val *argv) {
  if (slot < 0) {
    return sp_host_ffi_call_async(-(slot + 1), argc, argv);
  }
  return sp_host_ffi_call(slot, argc, argv);
}

static sp_val sp_ffi_host_0(sp_closure *c) {
  int32_t slot = SP_UNFIX(c->env[0]);
  return sp_ffi_dispatch(slot, 0, NULL);
}
static sp_val sp_ffi_host_1(sp_closure *c, sp_val a0) {
  int32_t slot = SP_UNFIX(c->env[0]);
  sp_val argv[1] = {a0};
  return sp_ffi_dispatch(slot, 1, argv);
}
static sp_val sp_ffi_host_2(sp_closure *c, sp_val a0, sp_val a1) {
  int32_t slot = SP_UNFIX(c->env[0]);
  sp_val argv[2] = {a0, a1};
  return sp_ffi_dispatch(slot, 2, argv);
}
static sp_val sp_ffi_host_3(sp_closure *c, sp_val a0, sp_val a1, sp_val a2) {
  int32_t slot = SP_UNFIX(c->env[0]);
  sp_val argv[3] = {a0, a1, a2};
  return sp_ffi_dispatch(slot, 3, argv);
}
static sp_val sp_ffi_host_4(sp_closure *c, sp_val a0, sp_val a1, sp_val a2, sp_val a3) {
  int32_t slot = SP_UNFIX(c->env[0]);
  sp_val argv[4] = {a0, a1, a2, a3};
  return sp_ffi_dispatch(slot, 4, argv);
}
static sp_val sp_ffi_host_5(sp_closure *c, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4) {
  int32_t slot = SP_UNFIX(c->env[0]);
  sp_val argv[5] = {a0, a1, a2, a3, a4};
  return sp_ffi_dispatch(slot, 5, argv);
}
static sp_val sp_ffi_host_6(sp_closure *c, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4, sp_val a5) {
  int32_t slot = SP_UNFIX(c->env[0]);
  sp_val argv[6] = {a0, a1, a2, a3, a4, a5};
  return sp_ffi_dispatch(slot, 6, argv);
}
static sp_val sp_ffi_host_N(sp_closure *c, const sp_val *argv) {
  int32_t slot = SP_UNFIX(c->env[0]);
  return sp_ffi_dispatch(slot, c->arity, argv);
}

SP_EXPORT("sp_ffi_host_closure") sp_val sp_ffi_host_closure(int32_t slot, int32_t arity, const char *name) {
  void *fn = NULL;
  switch (arity) {
    case 0: fn = (void *)&sp_ffi_host_0; break;
    case 1: fn = (void *)&sp_ffi_host_1; break;
    case 2: fn = (void *)&sp_ffi_host_2; break;
    case 3: fn = (void *)&sp_ffi_host_3; break;
    case 4: fn = (void *)&sp_ffi_host_4; break;
    case 5: fn = (void *)&sp_ffi_host_5; break;
    case 6: fn = (void *)&sp_ffi_host_6; break;
    default: fn = (void *)&sp_ffi_host_N; break;
  }
  sp_val env[1] = {SP_FIX(slot)};
  return sp_mk_closure(fn, arity, 1, name, env);
}

static void sp_json_escape_str(sp_sbuf *sb, const char *data, size_t len) {
  static const char HEX_LC[16] = {
    '0', '1', '2', '3', '4', '5', '6', '7',
    '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'
  };
  sp_sb_putc(sb, '"');
  for (size_t i = 0; i < len; i++) {
    unsigned char c = (unsigned char)data[i];
    switch (c) {
      case '"': sp_sb_puts(sb, "\\\""); break;
      case '\\': sp_sb_puts(sb, "\\\\"); break;
      case '\b': sp_sb_puts(sb, "\\b"); break;
      case '\f': sp_sb_puts(sb, "\\f"); break;
      case '\n': sp_sb_puts(sb, "\\n"); break;
      case '\r': sp_sb_puts(sb, "\\r"); break;
      case '\t': sp_sb_puts(sb, "\\t"); break;
      default:
        if (c < 0x20U) {
          char u[6] = {'\\', 'u', '0', '0', HEX_LC[(c >> 4) & 0xFU], HEX_LC[c & 0xFU]};
          sp_sb_puts_n(sb, u, 6U);
        } else {
          sp_sb_putc(sb, (char)c);
        }
        break;
    }
  }
  sp_sb_putc(sb, '"');
}

typedef struct sp_arr_seen {
  uint64_t id;
  struct sp_arr_seen *prev;
} sp_arr_seen;

static void sp_emit_canonical_json(sp_sbuf *sb, sp_val v, sp_arr_seen *seen) {
  if (v == SP_NOTHING) {
    sp_sb_puts(sb, "{\"kind\":\"nothing\"}");
    return;
  }
  if (SP_IS_BOOL(v)) {
    sp_sb_puts(sb, v == SP_TRUE ? "{\"kind\":\"bool\",\"val\":true}" : "{\"kind\":\"bool\",\"val\":false}");
    return;
  }
  if (SP_IS_ROUGH(v)) {
    sp_sb_puts(sb, "{\"kind\":\"num\",\"val\":{\"tag\":\"rough\",\"bits\":\"");
    sp_sb_put_u64(sb, (uint64_t)v);
    sp_sb_puts(sb, "\"}}");
    return;
  }
  if (SP_IS_FIX(v)) {
    sp_sb_puts(sb, "{\"kind\":\"num\",\"val\":{\"tag\":\"exact\",\"num\":\"");
    sp_sb_put_i64(sb, (int64_t)SP_UNFIX(v));
    sp_sb_puts(sb, "\",\"den\":\"1\"}}");
    return;
  }
  if (sp_has_tag(v, SP_TAG_BIGINT) || sp_has_tag(v, SP_TAG_BIGRAT)) {
    sp_str *ns = sp_req_str(sp_exact_num_str(v));
    sp_str *ds = sp_req_str(sp_exact_den_str(v));
    sp_sb_puts(sb, "{\"kind\":\"num\",\"val\":{\"tag\":\"exact\",\"num\":\"");
    sp_sb_puts_n(sb, ns->data, ns->len);
    sp_sb_puts(sb, "\",\"den\":\"");
    sp_sb_puts_n(sb, ds->data, ds->len);
    sp_sb_puts(sb, "\"}}");
    return;
  }
  if (sp_has_tag(v, SP_TAG_STR)) {
    sp_str *s = (sp_str *)sp_as_obj(v);
    sp_sb_puts(sb, "{\"kind\":\"str\",\"val\":");
    sp_json_escape_str(sb, s->data, s->len);
    sp_sb_putc(sb, '}');
    return;
  }
  if (sp_has_tag(v, SP_TAG_CLOSURE)) {
    sp_sb_puts(sb, "{\"kind\":\"fun\"}");
    return;
  }
  if (sp_has_tag(v, SP_TAG_METH)) {
    sp_sb_puts(sb, "{\"kind\":\"meth\"}");
    return;
  }
  if (sp_has_tag(v, SP_TAG_REF)) {
    sp_sb_puts(sb, "{\"kind\":\"ref\"}");
    return;
  }
  if (sp_has_tag(v, SP_TAG_ARRAY)) {
    sp_array *a = (sp_array *)sp_as_obj(v);
    for (sp_arr_seen *cur = seen; cur != NULL; cur = cur->prev) {
      if (cur->id == a->hdr.alloc_id) {
        sp_sb_puts(sb, "{\"kind\":\"cycle\"}");
        return;
      }
    }
    sp_arr_seen node = {a->hdr.alloc_id, seen};
    sp_sb_puts(sb, "{\"kind\":\"raw-array\",\"elems\":[");
    for (uint32_t i = 0; i < a->len; i++) {
      if (i > 0U) sp_sb_putc(sb, ',');
      sp_emit_canonical_json(sb, a->data->elems[i], &node);
    }
    sp_sb_puts(sb, "]}");
    return;
  }
  if (sp_has_tag(v, SP_TAG_TUPLE)) {
    sp_tuple *t = (sp_tuple *)sp_as_obj(v);
    sp_sb_puts(sb, "{\"kind\":\"tuple\",\"elems\":[");
    for (int32_t i = 0; i < t->len; i++) {
      if (i > 0) sp_sb_putc(sb, ',');
      sp_emit_canonical_json(sb, t->elems[i], seen);
    }
    sp_sb_puts(sb, "]}");
    return;
  }
  if (sp_has_tag(v, SP_TAG_RECORD)) {
    sp_record *r = (sp_record *)sp_as_obj(v);
    size_t cnt = (size_t)(r->len > 0 ? r->len : 0);
    sp_bytes_obj *sbuf = sp_alloc_bytes((cnt > 0U ? cnt : 1U) * sizeof(sp_field_entry));
    sp_field_entry *sorted = (sp_field_entry *)(void *)sbuf->data;
    if (cnt > 0U) {
      __builtin_memcpy(sorted, r->fields, cnt * sizeof(sp_field_entry));
      for (size_t i = 1U; i < cnt; i++) {
        sp_field_entry key = sorted[i];
        size_t j = i;
        while (j > 0U && sp_strcmp(sorted[j - 1U].name, key.name) > 0) {
          sorted[j] = sorted[j - 1U];
          j--;
        }
        sorted[j] = key;
      }
    }
    sp_sb_puts(sb, "{\"kind\":\"record\",\"fields\":[");
    for (size_t i = 0; i < cnt; i++) {
      if (i > 0U) sp_sb_putc(sb, ',');
      sp_sb_puts(sb, "{\"name\":");
      sp_json_escape_str(sb, sorted[i].name, sp_strlen(sorted[i].name));
      sp_sb_puts(sb, ",\"val\":");
      sp_emit_canonical_json(sb, sorted[i].val, seen);
      sp_sb_putc(sb, '}');
    }
    sp_sb_puts(sb, "]}");
    return;
  }
  if (sp_has_tag(v, SP_TAG_ROW)) {
    sp_row *rw = (sp_row *)sp_as_obj(v);
    sp_sb_puts(sb, "{\"kind\":\"row\",\"fields\":[");
    for (int32_t i = 0; i < rw->ncols; i++) {
      if (i > 0) sp_sb_putc(sb, ',');
      sp_str *cs = sp_req_str(rw->cols->elems[i]);
      sp_sb_puts(sb, "{\"name\":");
      sp_json_escape_str(sb, cs->data, cs->len);
      sp_sb_puts(sb, ",\"val\":");
      sp_emit_canonical_json(sb, rw->vals->elems[i], seen);
      sp_sb_putc(sb, '}');
    }
    sp_sb_puts(sb, "]}");
    return;
  }
  if (sp_has_tag(v, SP_TAG_TABLE)) {
    sp_table *t = (sp_table *)sp_as_obj(v);
    sp_sb_puts(sb, "{\"kind\":\"table\",\"cols\":[");
    for (int32_t c = 0; c < t->ncols; c++) {
      if (c > 0) sp_sb_putc(sb, ',');
      sp_str *cs = sp_req_str(t->cols->elems[c]);
      sp_json_escape_str(sb, cs->data, cs->len);
    }
    sp_sb_puts(sb, "],\"rows\":[");
    for (int32_t r = 0; r < t->nrows; r++) {
      if (r > 0) sp_sb_putc(sb, ',');
      sp_sb_putc(sb, '[');
      sp_valvec_obj *rv = (sp_valvec_obj *)t->rows->ptrs[r];
      for (int32_t c = 0; c < t->ncols; c++) {
        if (c > 0) sp_sb_putc(sb, ',');
        sp_emit_canonical_json(sb, rv->elems[c], seen);
      }
      sp_sb_putc(sb, ']');
    }
    sp_sb_puts(sb, "]}");
    return;
  }
  if (sp_has_tag(v, SP_TAG_ADT)) {
    sp_adt *a = (sp_adt *)sp_as_obj(v);
    sp_sb_puts(sb, "{\"kind\":\"adt\",\"adtId\":");
    sp_sb_put_i64(sb, (int64_t)a->adt_id);
    sp_sb_puts(sb, ",\"varIdx\":");
    sp_sb_put_i64(sb, (int64_t)a->var_idx);
    sp_sb_puts(sb, ",\"fields\":[");
    for (int32_t i = 0; i < a->nargs; i++) {
      if (i > 0) sp_sb_putc(sb, ',');
      sp_emit_canonical_json(sb, a->fields[i], seen);
    }
    sp_sb_puts(sb, "]}");
    return;
  }
  if (sp_has_tag(v, SP_TAG_IMM_DICT)) {
    sp_sb_puts(sb, "{\"kind\":\"opaque\",\"tag\":\"ImmDict\"}");
    return;
  }
  if (sp_has_tag(v, SP_TAG_MUT_DICT)) {
    sp_sb_puts(sb, "{\"kind\":\"opaque\",\"tag\":\"MutDict\"}");
    return;
  }
  if (SP_IS_HOST(v)) {
    sp_sb_puts(sb, "{\"kind\":\"opaque\",\"tag\":\"host\"}");
    return;
  }
  sp_sb_puts(sb, "{\"kind\":\"nothing\"}");
}

typedef struct {
  const char *block_name;
  const char *loc;
  bool passed;
  const char *message;
} sp_check_item;

static int32_t sp_print_check_summary(void) {
  if (!g_store_vec || g_store_len == 0U) return 0;
  uint32_t cap = 32U;
  sp_bytes_obj *ibuf = sp_alloc_bytes((size_t)cap * sizeof(sp_check_item));
  sp_check_item *rev = (sp_check_item *)(void *)ibuf->data;
  uint32_t len = 0U;
  bool found = false;

  for (uint32_t i = 0; i < g_store_len; i++) {
    sp_val c = g_store_vec->elems[i];
    if (!sp_has_tag(c, SP_TAG_REF)) continue;
    sp_ref *r = (sp_ref *)sp_as_obj(c);
    if (!r->has_val) continue;
    sp_val cur = r->val;
    len = 0U;
    bool ok = false;
    while (sp_has_tag(cur, SP_TAG_TUPLE)) {
      sp_tuple *t = (sp_tuple *)sp_as_obj(cur);
      if (t->len == 1 && sp_cstr_eq_val(t->elems[0], "__pyret_check_log_sentinel__")) {
        ok = true;
        break;
      }
      if (t->len == 2 && sp_has_tag(t->elems[0], SP_TAG_TUPLE)) {
        sp_tuple *rec = (sp_tuple *)sp_as_obj(t->elems[0]);
        if (rec->len == 4 || rec->len == 7) {
          if (len >= cap) {
            cap *= 2U;
            sp_bytes_obj *nb = sp_alloc_bytes((size_t)cap * sizeof(sp_check_item));
            __builtin_memcpy(nb->data, rev, (size_t)len * sizeof(sp_check_item));
            ibuf = nb;
            rev = (sp_check_item *)(void *)ibuf->data;
          }
          rev[len].block_name = sp_has_tag(rec->elems[0], SP_TAG_STR)
                                  ? ((sp_str *)sp_as_obj(rec->elems[0]))->data
                                  : "";
          rev[len].loc = sp_has_tag(rec->elems[1], SP_TAG_STR)
                           ? ((sp_str *)sp_as_obj(rec->elems[1]))->data
                           : "";
          rev[len].passed = (rec->elems[2] == SP_TRUE);
          rev[len].message = sp_has_tag(rec->elems[3], SP_TAG_STR)
                               ? ((sp_str *)sp_as_obj(rec->elems[3]))->data
                               : "";
          len++;
          cur = t->elems[1];
          continue;
        }
      }
      break;
    }
    if (ok) {
      found = true;
      break;
    }
  }

  if (!found || len == 0U) {
    return 0;
  }

  uint32_t passed = 0U;
  uint32_t failed = 0U;
  for (uint32_t i = 0; i < len; i++) {
    if (rev[i].passed) passed++;
    else failed++;
  }

  sp_sbuf out;
  sp_sb_init(&out);
  if (failed == 0U) {
    if (len == 1U) {
      sp_sb_puts(&out, "Looks shipshape, your test passed, mate!\n");
    } else {
      sp_sb_puts(&out, "Looks shipshape, all ");
      sp_sb_put_u64(&out, (uint64_t)len);
      sp_sb_puts(&out, " tests passed, mate!\n");
    }
  } else {
    for (uint32_t idx = len; idx > 0U; idx--) {
      const sp_check_item *it = &rev[idx - 1U];
      if (!it->passed) {
        sp_sb_puts(&out, "Check block: ");
        sp_sb_puts(&out, it->block_name);
        sp_sb_puts(&out, "\n  Test at ");
        sp_sb_puts(&out, it->loc);
        sp_sb_puts(&out, " failed: ");
        sp_sb_puts(&out, it->message);
        sp_sb_putc(&out, '\n');
      }
    }
    sp_sb_put_u64(&out, (uint64_t)passed);
    sp_sb_puts(&out, " passed, ");
    sp_sb_put_u64(&out, (uint64_t)failed);
    sp_sb_puts(&out, " failed in ");
    sp_sb_put_u64(&out, (uint64_t)len);
    sp_sb_puts(&out, " total tests.\n");
  }

  sp_host_write(1, (const char *)out.obj->data, out.len);
  return failed > 0U ? 1 : 0;
}

SP_EXPORT("sp_rt_finish") int32_t sp_rt_finish(sp_val main_val) {
  if (g_canonical_json_mode) {
    sp_sbuf sb;
    sp_sb_init(&sb);
    sp_sb_puts(&sb, "{\"status\":\"val\",\"value\":");
    sp_emit_canonical_json(&sb, main_val, NULL);
    sp_sb_puts(&sb, "}\n");
    sp_host_write(1, (const char *)sb.obj->data, sb.len);
    return 0;
  }
  return sp_print_check_summary();
}
