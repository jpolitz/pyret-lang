#include "pyret_native_rt.h"

#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <limits.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>
#include <glib.h>

sp_try_frame *sp_cur_try = NULL;
const char *sp_cur_loc = NULL;

static uint64_t g_next_alloc_id = 1;
static uint64_t g_next_store_id = 0;

static int32_t g_num_adts = 0;
static const sp_adt_meta *g_adts = NULL;
static sp_val **g_singletons = NULL;

static sp_val *g_store_cells = NULL;
static size_t g_store_len = 0;
static size_t g_store_cap = 0;
static size_t g_scanned_hook_cells = 0;

static sp_val *g_adt_output_hooks = NULL;
static sp_val *g_adt_equals_hooks = NULL;
static sp_val g_eq_equal = 0;
static sp_val g_eq_not_equal = 0;
static sp_val g_eq_unknown = 0;
static bool g_has_hooks_active = false;

static bool g_canonical_json_mode = false;
static char **g_cli_args = NULL;
static int g_cli_argc = 0;

static int32_t g_cached_list_adt = -1;
static int32_t g_cached_option_adt = -1;
static int32_t g_cached_image_adt = -2;

static void *sp_xmalloc(size_t sz) {
  void *p = malloc(sz ? sz : 1);
  if (!p) {
    fputs("Out of memory\n", stderr);
    abort();
  }
  return p;
}

static void *sp_xcalloc(size_t n, size_t sz) {
  void *p = calloc(n ? n : 1, sz ? sz : 1);
  if (!p) {
    fputs("Out of memory\n", stderr);
    abort();
  }
  return p;
}

static void *sp_xrealloc(void *ptr, size_t sz) {
  void *p = realloc(ptr, sz ? sz : 1);
  if (!p) {
    fputs("Out of memory\n", stderr);
    abort();
  }
  return p;
}

static char *sp_xstrdup(const char *s) {
  size_t len = s ? strlen(s) : 0;
  char *out = (char *)sp_xmalloc(len + 1);
  if (len > 0) memcpy(out, s, len);
  out[len] = '\0';
  return out;
}

#define SP_SLAB_BYTES (4U * 1024U * 1024U)
static uint8_t *g_slab_cur = NULL;
static uint8_t *g_slab_end = NULL;

static sp_obj *sp_alloc_obj_id(sp_tag t, size_t bytes, uint64_t id) {
  size_t aligned = (bytes + 7U) & ~(size_t)7U;
  sp_obj *o;
  if (__builtin_expect(aligned <= 65536U, 1)) {
    if (__builtin_expect((size_t)(g_slab_end - g_slab_cur) < aligned, 0)) {
      g_slab_cur = (uint8_t *)sp_xcalloc(1, SP_SLAB_BYTES);
      g_slab_end = g_slab_cur + SP_SLAB_BYTES;
    }
    o = (sp_obj *)(void *)g_slab_cur;
    g_slab_cur += aligned;
  } else {
    o = (sp_obj *)sp_xcalloc(1, aligned);
  }
  o->tag = (uint8_t)t;
  o->alloc_id = id;
  return o;
}

static sp_obj *sp_alloc_obj(sp_tag t, size_t bytes) {
  return sp_alloc_obj_id(t, bytes, g_next_alloc_id++);
}

static void sp_store_push(sp_val cell) {
  if (g_store_len == g_store_cap) {
    g_store_cap = g_store_cap ? (g_store_cap * 2) : 256;
    g_store_cells = (sp_val *)sp_xrealloc(g_store_cells, g_store_cap * sizeof(sp_val));
  }
  g_store_cells[g_store_len++] = cell;
}

static bool sp_cstr_eq_val(sp_val v, const char *lit) {
  if (!sp_has_tag(v, SP_TAG_STR)) return false;
  sp_str *s = (sp_str *)sp_as_obj(v);
  size_t llen = strlen(lit);
  return s->len == llen && memcmp(s->data, lit, llen) == 0;
}

static void sp_sync_hooks_from_store(void) {
  while (g_scanned_hook_cells < g_store_len) {
    sp_val c = g_store_cells[g_scanned_hook_cells++];
    if (!sp_has_tag(c, SP_TAG_REF)) continue;
    sp_ref *r = (sp_ref *)sp_as_obj(c);
    if (!r->has_val || !sp_has_tag(r->val, SP_TAG_TUPLE)) continue;
    sp_tuple *t = (sp_tuple *)sp_as_obj(r->val);
    if (t->len == 4 && sp_cstr_eq_val(t->elems[0], "__pyret_adt_hook__")) {
      int64_t aid = SP_IS_FIX(t->elems[1]) ? SP_UNFIX(t->elems[1]) : -1;
      if (aid >= 0 && aid < g_num_adts) {
        if (sp_cstr_eq_val(t->elems[2], "_output")) {
          g_adt_output_hooks[aid] = t->elems[3];
          g_has_hooks_active = true;
        } else if (sp_cstr_eq_val(t->elems[2], "_equals")) {
          g_adt_equals_hooks[aid] = t->elems[3];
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

void sp_rt_init(int argc, char **argv, int32_t num_adts, const sp_adt_meta *adts) {
  g_num_adts = num_adts;
  g_adts = adts;
  if (num_adts > 0) {
    g_singletons = (sp_val **)sp_xcalloc((size_t)num_adts, sizeof(sp_val *));
    g_adt_output_hooks = (sp_val *)sp_xcalloc((size_t)num_adts, sizeof(sp_val));
    g_adt_equals_hooks = (sp_val *)sp_xcalloc((size_t)num_adts, sizeof(sp_val));
    for (int32_t i = 0; i < num_adts; i++) {
      int32_t nv = adts[i].nvariants;
      if (nv > 0) {
        g_singletons[i] = (sp_val *)sp_xcalloc((size_t)nv, sizeof(sp_val));
        for (int32_t j = 0; j < nv; j++) {
          if (adts[i].variants[j].is_singleton) {
            sp_adt *s = (sp_adt *)sp_alloc_obj(SP_TAG_ADT, sizeof(sp_adt));
            s->adt_id = i;
            s->var_idx = j;
            s->var_name = adts[i].variants[j].name;
            s->is_singleton = 1;
            s->nargs = 0;
            s->cached_raster = 0;
            g_singletons[i][j] = (sp_val)(uintptr_t)s;
          }
        }
      }
    }
  }

  g_cli_args = (char **)sp_xcalloc((size_t)(argc > 0 ? argc : 1), sizeof(char *));
  g_cli_argc = 0;
  for (int i = 0; i < argc; i++) {
    if (i > 0 && strcmp(argv[i], "--sp-canonical-json") == 0) {
      g_canonical_json_mode = true;
    } else {
      g_cli_args[g_cli_argc++] = argv[i];
    }
  }
}

static char *sp_format_val_cstr(sp_val v, bool is_repr);

_Noreturn void sp_raise_err(const char *tag, const char *msg) {
  if (!sp_cur_try) {
    fprintf(stderr, "Uncaught Static Pyret dynamic error [%s]: %s\n", tag ? tag : "error", msg ? msg : "");
    exit(1);
  }
  sp_cur_try->err_tag = tag;
  sp_cur_try->err_msg = sp_xstrdup(msg ? msg : tag);
  sp_cur_try->err_payload = sp_str_cstr(msg ? msg : tag);
  sp_cur_try->is_exit = 0;
  longjmp(sp_cur_try->buf, 1);
}

_Noreturn void sp_raise_user(sp_val val) {
  sp_sync_hooks_from_store();
  char *msg = sp_format_val_cstr(val, false);
  if (!sp_cur_try) {
    fprintf(stderr, "The run ended in error: %s\n", msg);
    free(msg);
    exit(1);
  }
  sp_cur_try->err_tag = "user-raise";
  sp_cur_try->err_msg = msg;
  sp_cur_try->err_payload = val;
  sp_cur_try->is_exit = 0;
  longjmp(sp_cur_try->buf, 1);
}

sp_val sp_run_try_catch(sp_val body_thunk, sp_val handler_fn) {
  sp_try_frame frame;
  memset(&frame, 0, sizeof(frame));
  frame.prev = sp_cur_try;
  sp_cur_try = &frame;
  if (setjmp(frame.buf) == 0) {
    sp_val res = sp_call0(body_thunk);
    sp_cur_try = frame.prev;
    return res;
  }
  sp_cur_try = frame.prev;
  sp_sync_hooks_from_store();
  bool catchable =
    strcmp(frame.err_tag, "unmodeled-host") != 0 &&
    strcmp(frame.err_tag, "user-break") != 0 &&
    (g_has_hooks_active || strcmp(frame.err_tag, "host-io") != 0);
  if (!catchable) {
    if (!sp_cur_try) {
      fprintf(stderr, "The run ended in error: %s\n", frame.err_msg ? frame.err_msg : frame.err_tag);
      exit(1);
    }
    sp_cur_try->err_tag = frame.err_tag;
    sp_cur_try->err_msg = frame.err_msg;
    sp_cur_try->err_payload = frame.err_payload;
    sp_cur_try->is_exit = frame.is_exit;
    sp_cur_try->exit_code = frame.exit_code;
    sp_cur_try->quiet_exit = frame.quiet_exit;
    longjmp(sp_cur_try->buf, 1);
  }
  sp_val tag_str = sp_str_cstr(frame.err_tag);
  return sp_call2(handler_fn, tag_str, frame.err_payload);
}

static uint64_t sp_double_to_bits(double d) {
  uint64_t b = 0;
  memcpy(&b, &d, sizeof(uint64_t));
  return b;
}

static double sp_bits_to_double(uint64_t b) {
  double d = 0.0;
  memcpy(&d, &b, sizeof(double));
  return d;
}

static bool sp_is_rough(sp_val v) {
  return sp_has_tag(v, SP_TAG_ROUGH);
}

static bool sp_is_exact(sp_val v) {
  return SP_IS_FIX(v) || sp_has_tag(v, SP_TAG_BIGRAT);
}

static bool sp_is_num(sp_val v) {
  return SP_IS_FIX(v) || sp_has_tag(v, SP_TAG_BIGRAT) || sp_has_tag(v, SP_TAG_ROUGH);
}

static bool sp_is_exact_zero(sp_val v) {
  return v == SP_FIX(0);
}

static bool sp_is_exact_one(sp_val v) {
  return v == SP_FIX(1);
}

static bool sp_is_exact_neg_one(sp_val v) {
  return v == SP_FIX(-1);
}

static bool sp_equals_any_zero(sp_val v) {
  if (v == SP_FIX(0)) return true;
  if (sp_has_tag(v, SP_TAG_ROUGH)) return ((sp_rough *)sp_as_obj(v))->d == 0.0;
  return false;
}

static sp_val sp_finish_mpq(mpq_t q) {
  mpq_canonicalize(q);
  if (mpz_cmp_ui(mpq_denref(q), 1UL) == 0 && mpz_fits_slong_p(mpq_numref(q))) {
    int64_t n = (int64_t)mpz_get_si(mpq_numref(q));
    if (n >= SP_FIX_MIN && n <= SP_FIX_MAX) {
      mpq_clear(q);
      return SP_FIX(n);
    }
  }
  sp_bigrat *b = (sp_bigrat *)sp_alloc_obj(SP_TAG_BIGRAT, sizeof(sp_bigrat));
  mpq_init(b->q);
  mpq_swap(b->q, q);
  mpq_clear(q);
  return (sp_val)(uintptr_t)b;
}

sp_val sp_exact_lit(const char *num_dec, const char *den_dec) {
  mpq_t q;
  mpq_init(q);
  if (mpz_set_str(mpq_numref(q), num_dec, 10) != 0) {
    mpq_clear(q);
    sp_raise_err("domain-error", "Invalid exact numerator");
  }
  if (mpz_set_str(mpq_denref(q), den_dec, 10) != 0 || mpz_sgn(mpq_denref(q)) == 0) {
    mpq_clear(q);
    sp_raise_err("domain-error", "Invalid exact denominator");
  }
  if (mpz_sgn(mpq_denref(q)) < 0) {
    mpz_neg(mpq_numref(q), mpq_numref(q));
    mpz_neg(mpq_denref(q), mpq_denref(q));
  }
  return sp_finish_mpq(q);
}

sp_val sp_rough_bits(uint64_t bits) {
  double d = sp_bits_to_double(bits);
  if (isnan(d) || isinf(d)) {
    sp_raise_err("domain-error", "Roughnum overflow or NaN");
  }
  sp_rough *r = (sp_rough *)sp_alloc_obj(SP_TAG_ROUGH, sizeof(sp_rough));
  r->d = d;
  return (sp_val)(uintptr_t)r;
}

sp_val sp_rough_double(double d) {
  if (isnan(d) || isinf(d)) {
    sp_raise_err("domain-error", "Roughnum overflow or NaN");
  }
  sp_rough *r = (sp_rough *)sp_alloc_obj(SP_TAG_ROUGH, sizeof(sp_rough));
  r->d = d;
  return (sp_val)(uintptr_t)r;
}

static double sp_exact_mpz_to_double(const mpz_t num_in, const mpz_t den_in) {
  if (mpz_sgn(num_in) == 0) return 0.0;
  bool neg = mpz_sgn(num_in) < 0;
  mpz_t an, d, num, den, q, rem, half;
  mpz_inits(an, d, num, den, q, rem, half, NULL);
  mpz_abs(an, num_in);
  mpz_set(d, den_in);
  if (mpz_sgn(d) == 0) mpz_set_ui(d, 1UL);

  int64_t bn = (int64_t)mpz_sizeinbase(an, 2);
  int64_t bd = (int64_t)mpz_sizeinbase(d, 2);
  int64_t shift = 55 - (bn - bd);
  if (shift >= 0) {
    mpz_mul_2exp(num, an, (mp_bitcnt_t)shift);
    mpz_set(den, d);
  } else {
    mpz_set(num, an);
    mpz_mul_2exp(den, d, (mp_bitcnt_t)(-shift));
  }
  mpz_tdiv_qr(q, rem, num, den);
  bool sticky = mpz_sgn(rem) != 0;
  int64_t bq = mpz_sgn(q) == 0 ? 0 : (int64_t)mpz_sizeinbase(q, 2);
  int64_t e2 = bq - 1 - shift;
  double result;
  if (e2 > 1023) {
    result = neg ? -INFINITY : INFINITY;
  } else if (e2 < -1075) {
    result = neg ? -0.0 : 0.0;
  } else {
    int64_t keep = 53 < (1075 + e2) ? 53 : (1075 + e2);
    int64_t drop = bq - keep;
    if (drop > 0) {
      mpz_t q2, shifted;
      mpz_inits(q2, shifted, NULL);
      mpz_fdiv_q_2exp(q2, q, (mp_bitcnt_t)drop);
      mpz_mul_2exp(shifted, q2, (mp_bitcnt_t)drop);
      mpz_sub(rem, q, shifted);
      mpz_set_ui(half, 1UL);
      mpz_mul_2exp(half, half, (mp_bitcnt_t)(drop - 1));
      int cmp = mpz_cmp(rem, half);
      if (cmp > 0 || (cmp == 0 && (sticky || mpz_odd_p(q2)))) {
        mpz_add_ui(q2, q2, 1UL);
      }
      mpz_set(q, q2);
      mpz_clears(q2, shifted, NULL);
    }
    if (mpz_sgn(q) == 0) {
      result = neg ? -0.0 : 0.0;
    } else {
      double base = mpz_get_d(q);
      int64_t s = e2 - keep + 1;
      double scaled = ldexp(base, (int)s);
      result = neg ? -scaled : scaled;
    }
  }
  mpz_clears(an, d, num, den, q, rem, half, NULL);
  return result;
}

double sp_num_to_double(sp_val v) {
  if (SP_IS_FIX(v)) {
    int64_t n = SP_UNFIX(v);
    if (n >= -(1LL << 53) && n <= (1LL << 53)) return (double)n;
    mpz_t zn, zd;
    mpz_init_set_si(zn, (long)n);
    mpz_init_set_ui(zd, 1UL);
    double r = sp_exact_mpz_to_double(zn, zd);
    mpz_clears(zn, zd, NULL);
    return r;
  }
  if (sp_has_tag(v, SP_TAG_ROUGH)) {
    return ((sp_rough *)sp_as_obj(v))->d;
  }
  if (sp_has_tag(v, SP_TAG_BIGRAT)) {
    sp_bigrat *b = (sp_bigrat *)sp_as_obj(v);
    return sp_exact_mpz_to_double(mpq_numref(b->q), mpq_denref(b->q));
  }
  sp_raise_err("domain-error", "Expected a Number");
}

int64_t sp_num_to_exact_i64(sp_val v, const char *who) {
  if (SP_IS_FIX(v)) return SP_UNFIX(v);
  if (sp_has_tag(v, SP_TAG_BIGRAT)) {
    sp_bigrat *b = (sp_bigrat *)sp_as_obj(v);
    if (mpz_cmp_ui(mpq_denref(b->q), 1UL) == 0 && mpz_fits_slong_p(mpq_numref(b->q))) {
      return (int64_t)mpz_get_si(mpq_numref(b->q));
    }
  }
  sp_raise_err("domain-error", who ? who : "Expected an exact integer");
}

static void sp_exact_to_mpq_init(sp_val v, mpq_t out) {
  mpq_init(out);
  if (SP_IS_FIX(v)) {
    mpq_set_si(out, (long)SP_UNFIX(v), 1UL);
    return;
  }
  if (sp_has_tag(v, SP_TAG_BIGRAT)) {
    mpq_set(out, ((sp_bigrat *)sp_as_obj(v))->q);
    return;
  }
  mpq_clear(out);
  sp_raise_err("domain-error", "Expected exact number");
}

static char *sp_float_bits_to_js_cstr(uint64_t bits) {
  uint64_t mag = bits & 0x7FFFFFFFFFFFFFFFULL;
  if (mag == 0) return sp_xstrdup("0");
  bool neg = (bits >> 63) == 1;
  uint32_t bexp = (uint32_t)((bits >> 52) & 0x7FFULL);
  uint64_t frac = bits & 0xFFFFFFFFFFFFFULL;
  if (bexp == 0x7FFU) {
    if (frac != 0) return sp_xstrdup("NaN");
    return sp_xstrdup(neg ? "-Infinity" : "Infinity");
  }
  uint64_t f;
  int64_t e;
  bool unequal_gap;
  if (bexp == 0) {
    f = frac;
    e = -1074;
    unequal_gap = false;
  } else {
    f = (1ULL << 52) + frac;
    e = (int64_t)bexp - 1075;
    unequal_gap = (frac == 0 && bexp > 1);
  }
  bool even = (f & 1ULL) == 0;
  mpz_t r, s, mp, mm, tmp, tmp2, sc;
  mpz_inits(r, s, mp, mm, tmp, tmp2, sc, NULL);
  mpz_import(r, 1, 1, sizeof(uint64_t), 0, 0, &f);
  if (!unequal_gap) {
    if (e >= 0) {
      mpz_set_ui(mp, 1UL);
      mpz_mul_2exp(mp, mp, (mp_bitcnt_t)e);
      mpz_set(mm, mp);
      mpz_mul(r, r, mp);
      mpz_mul_2exp(r, r, 1);
      mpz_set_ui(s, 2UL);
    } else {
      mpz_mul_2exp(r, r, 1);
      mpz_set_ui(s, 1UL);
      mpz_mul_2exp(s, s, (mp_bitcnt_t)(1 - e));
      mpz_set_ui(mp, 1UL);
      mpz_set_ui(mm, 1UL);
    }
  } else {
    if (e >= 0) {
      mpz_set_ui(mm, 1UL);
      mpz_mul_2exp(mm, mm, (mp_bitcnt_t)e);
      mpz_mul_2exp(mp, mm, 1);
      mpz_mul(r, r, mm);
      mpz_mul_2exp(r, r, 2);
      mpz_set_ui(s, 4UL);
    } else {
      mpz_mul_2exp(r, r, 2);
      mpz_set_ui(s, 1UL);
      mpz_mul_2exp(s, s, (mp_bitcnt_t)(2 - e));
      mpz_set_ui(mp, 2UL);
      mpz_set_ui(mm, 1UL);
    }
  }
  int64_t f_log2 = 0;
  {
    uint64_t tf = f;
    while (tf > 1) {
      tf >>= 1;
      f_log2++;
    }
  }
  int64_t bit_est = f_log2 + e;
  int64_t k = (bit_est * 30103) / 100000;
  if (bit_est < 0 && ((bit_est * 30103) % 100000 != 0)) {
    k--;
  }
  if (k >= 0) {
    mpz_ui_pow_ui(sc, 10UL, (unsigned long)k);
    mpz_mul(s, s, sc);
  } else {
    mpz_ui_pow_ui(sc, 10UL, (unsigned long)(-k));
    mpz_mul(r, r, sc);
    mpz_mul(mp, mp, sc);
    mpz_mul(mm, mm, sc);
  }
  for (int iter = 0; iter < 12; iter++) {
    mpz_add(tmp, r, mp);
    int cmp = mpz_cmp(tmp, s);
    if (even ? (cmp >= 0) : (cmp > 0)) {
      mpz_mul_ui(s, s, 10UL);
      k++;
    } else {
      break;
    }
  }
  for (int iter = 0; iter < 12; iter++) {
    mpz_mul_ui(tmp, r, 10UL);
    mpz_mul_ui(tmp2, mp, 10UL);
    mpz_add(tmp2, tmp2, tmp);
    int cmp = mpz_cmp(tmp2, s);
    if (mpz_cmp(tmp, s) < 0 && (even ? (cmp < 0) : (cmp <= 0))) {
      mpz_set(r, tmp);
      mpz_mul_ui(mp, mp, 10UL);
      mpz_mul_ui(mm, mm, 10UL);
      k--;
    } else {
      break;
    }
  }
  char digits[64];
  int ndigits = 0;
  for (int fuel = 0; fuel < 32; fuel++) {
    mpz_mul_ui(r, r, 10UL);
    mpz_mul_ui(mp, mp, 10UL);
    mpz_mul_ui(mm, mm, 10UL);
    mpz_tdiv_qr(tmp, r, r, s);
    unsigned long d = mpz_get_ui(tmp);
    int c1 = mpz_cmp(r, mm);
    bool tc1 = even ? (c1 <= 0) : (c1 < 0);
    mpz_add(tmp2, r, mp);
    int c2 = mpz_cmp(tmp2, s);
    bool tc2 = even ? (c2 >= 0) : (c2 > 0);
    if (!tc1 && !tc2) {
      digits[ndigits++] = (char)('0' + d);
    } else if (tc1 && !tc2) {
      digits[ndigits++] = (char)('0' + d);
      break;
    } else if (!tc1 && tc2) {
      digits[ndigits++] = (char)('0' + d + 1);
      break;
    } else {
      mpz_mul_2exp(tmp2, r, 1);
      int hc = mpz_cmp(tmp2, s);
      unsigned long chosen = (hc < 0) ? d : (hc > 0 ? (d + 1) : ((d % 2 == 0) ? d : (d + 1)));
      digits[ndigits++] = (char)('0' + chosen);
      break;
    }
  }
  if (ndigits == 0) {
    digits[ndigits++] = '0';
  }
  digits[ndigits] = '\0';
  mpz_clears(r, s, mp, mm, tmp, tmp2, sc, NULL);

  char buf[128];
  int pos = 0;
  if (neg) buf[pos++] = '-';
  if (ndigits <= k && k <= 21) {
    memcpy(buf + pos, digits, (size_t)ndigits);
    pos += ndigits;
    for (int64_t z = ndigits; z < k; z++) buf[pos++] = '0';
  } else if (0 < k && k < ndigits && k <= 21) {
    memcpy(buf + pos, digits, (size_t)k);
    pos += (int)k;
    buf[pos++] = '.';
    memcpy(buf + pos, digits + k, (size_t)(ndigits - k));
    pos += (ndigits - (int)k);
  } else if (-5 <= k && k <= 0) {
    buf[pos++] = '0';
    buf[pos++] = '.';
    for (int64_t z = 0; z < -k; z++) buf[pos++] = '0';
    memcpy(buf + pos, digits, (size_t)ndigits);
    pos += ndigits;
  } else {
    buf[pos++] = digits[0];
    if (ndigits > 1) {
      buf[pos++] = '.';
      memcpy(buf + pos, digits + 1, (size_t)(ndigits - 1));
      pos += ndigits - 1;
    }
    int64_t ev = k - 1;
    pos += snprintf(buf + pos, sizeof(buf) - (size_t)pos, "e%c%lld", ev >= 0 ? '+' : '-', (long long)(ev >= 0 ? ev : -ev));
  }
  buf[pos] = '\0';
  return sp_xstrdup(buf);
}

static bool sp_all_digits_range(const char *s, size_t lo, size_t hi) {
  if (lo >= hi) return false;
  for (size_t i = lo; i < hi; i++) {
    if (s[i] < '0' || s[i] > '9') return false;
  }
  return true;
}

static bool sp_parse_dec_rational_mpq(const char *s, size_t len, mpq_t out_q) {
  size_t pos = 0;
  bool neg = false;
  if (pos < len && (s[pos] == '-' || s[pos] == '+')) {
    neg = (s[pos] == '-');
    pos++;
  }
  if (pos >= len) return false;
  size_t e_idx = len;
  for (size_t i = pos; i < len; i++) {
    if (s[i] == 'e' || s[i] == 'E') {
      e_idx = i;
      break;
    }
  }
  long exp_val = 0;
  if (e_idx < len) {
    size_t ep = e_idx + 1;
    bool eneg = false;
    if (ep < len && (s[ep] == '-' || s[ep] == '+')) {
      eneg = (s[ep] == '-');
      ep++;
    }
    if (!sp_all_digits_range(s, ep, len)) return false;
    for (size_t i = ep; i < len; i++) {
      exp_val = exp_val * 10 + (s[i] - '0');
      if (exp_val > 1000000L) return false;
    }
    if (eneg) exp_val = -exp_val;
  }
  size_t dot_idx = e_idx;
  for (size_t i = pos; i < e_idx; i++) {
    if (s[i] == '.') {
      dot_idx = i;
      break;
    }
  }
  size_t frac_len = 0;
  char *digits_buf = (char *)sp_xmalloc(e_idx - pos + 2);
  size_t dpos = 0;
  if (dot_idx == e_idx) {
    if (!sp_all_digits_range(s, pos, e_idx)) {
      free(digits_buf);
      return false;
    }
    memcpy(digits_buf, s + pos, e_idx - pos);
    dpos = e_idx - pos;
  } else {
    if (!sp_all_digits_range(s, pos, dot_idx) || !sp_all_digits_range(s, dot_idx + 1, e_idx)) {
      free(digits_buf);
      return false;
    }
    memcpy(digits_buf, s + pos, dot_idx - pos);
    dpos = dot_idx - pos;
    frac_len = e_idx - (dot_idx + 1);
    memcpy(digits_buf + dpos, s + dot_idx + 1, frac_len);
    dpos += frac_len;
  }
  digits_buf[dpos] = '\0';

  mpz_t num, den, p10;
  mpz_inits(num, den, p10, NULL);
  mpz_set_str(num, digits_buf, 10);
  free(digits_buf);
  if (neg) mpz_neg(num, num);
  mpz_ui_pow_ui(den, 10UL, (unsigned long)frac_len);
  if (exp_val > 0) {
    mpz_ui_pow_ui(p10, 10UL, (unsigned long)exp_val);
    mpz_mul(num, num, p10);
  } else if (exp_val < 0) {
    mpz_ui_pow_ui(p10, 10UL, (unsigned long)(-exp_val));
    mpz_mul(den, den, p10);
  }
  mpz_set(mpq_numref(out_q), num);
  mpz_set(mpq_denref(out_q), den);
  mpq_canonicalize(out_q);
  mpz_clears(num, den, p10, NULL);
  return true;
}

static int sp_parse_pyret_num_str(const char *s, size_t len, sp_val *out_val) {
  if (len == 0) return 0;
  bool is_tilde = false;
  size_t off = 0;
  if (s[0] == '~') {
    is_tilde = true;
    off = 1;
    if (off >= len) return 0;
  }
  const char *body = s + off;
  size_t blen = len - off;
  size_t slash = blen;
  for (size_t i = 0; i < blen; i++) {
    if (body[i] == '/') {
      slash = i;
      break;
    }
  }
  mpq_t q;
  mpq_init(q);
  if (slash < blen) {
    size_t np = 0;
    bool neg = false;
    if (np < slash && (body[np] == '-' || body[np] == '+')) {
      neg = (body[np] == '-');
      np++;
    }
    if (!sp_all_digits_range(body, np, slash) || !sp_all_digits_range(body, slash + 1, blen)) {
      mpq_clear(q);
      return 0;
    }
    char *nbuf = (char *)sp_xmalloc(slash - np + 1);
    memcpy(nbuf, body + np, slash - np);
    nbuf[slash - np] = '\0';
    char *dbuf = (char *)sp_xmalloc(blen - slash);
    memcpy(dbuf, body + slash + 1, blen - slash - 1);
    dbuf[blen - slash - 1] = '\0';
    mpz_set_str(mpq_numref(q), nbuf, 10);
    mpz_set_str(mpq_denref(q), dbuf, 10);
    free(nbuf);
    free(dbuf);
    if (mpz_sgn(mpq_denref(q)) == 0) {
      mpq_clear(q);
      return 0;
    }
    if (neg) mpz_neg(mpq_numref(q), mpq_numref(q));
    mpq_canonicalize(q);
  } else {
    if (!sp_parse_dec_rational_mpq(body, blen, q)) {
      mpq_clear(q);
      return 0;
    }
  }
  if (is_tilde) {
    double d = sp_exact_mpz_to_double(mpq_numref(q), mpq_denref(q));
    mpq_clear(q);
    if (isnan(d) || isinf(d)) return -1;
    *out_val = sp_rough_double(d);
    return 1;
  }
  *out_val = sp_finish_mpq(q);
  return 1;
}

static void sp_rough_bits_to_mpq_init(uint64_t bits, mpq_t out_q) {
  char *js_str = sp_float_bits_to_js_cstr(bits);
  mpq_init(out_q);
  if (!sp_parse_dec_rational_mpq(js_str, strlen(js_str), out_q)) {
    free(js_str);
    mpq_clear(out_q);
    sp_raise_err("domain-error", "Cannot convert Roughnum to exact rational");
  }
  free(js_str);
}

static void sp_any_num_to_mpq_init(sp_val v, mpq_t out_q) {
  if (sp_is_exact(v)) {
    sp_exact_to_mpq_init(v, out_q);
    return;
  }
  if (sp_is_rough(v)) {
    sp_rough_bits_to_mpq_init(sp_double_to_bits(((sp_rough *)sp_as_obj(v))->d), out_q);
    return;
  }
  sp_raise_err("domain-error", "Expected Number");
}

static sp_val sp_num_negate(sp_val v) {
  if (SP_IS_FIX(v)) {
    int64_t n = SP_UNFIX(v);
    if (-n >= SP_FIX_MIN && -n <= SP_FIX_MAX) return SP_FIX(-n);
  }
  if (sp_is_rough(v)) {
    return sp_rough_double(-((sp_rough *)sp_as_obj(v))->d);
  }
  mpq_t q;
  sp_exact_to_mpq_init(v, q);
  mpq_neg(q, q);
  return sp_finish_mpq(q);
}

sp_val sp_num_add_slow(sp_val a, sp_val b) {
  if (sp_is_exact_zero(a)) return b;
  if (sp_is_exact_zero(b)) return a;
  if (sp_is_rough(a) || sp_is_rough(b)) {
    return sp_rough_double(sp_num_to_double(a) + sp_num_to_double(b));
  }
  mpq_t qa, qb, qr;
  sp_exact_to_mpq_init(a, qa);
  sp_exact_to_mpq_init(b, qb);
  mpq_init(qr);
  mpq_add(qr, qa, qb);
  mpq_clears(qa, qb, NULL);
  return sp_finish_mpq(qr);
}

sp_val sp_num_sub_slow(sp_val a, sp_val b) {
  if (sp_is_exact_zero(a)) return sp_num_negate(b);
  if (sp_is_exact_zero(b)) return a;
  if (sp_is_rough(a) || sp_is_rough(b)) {
    return sp_rough_double(sp_num_to_double(a) - sp_num_to_double(b));
  }
  mpq_t qa, qb, qr;
  sp_exact_to_mpq_init(a, qa);
  sp_exact_to_mpq_init(b, qb);
  mpq_init(qr);
  mpq_sub(qr, qa, qb);
  mpq_clears(qa, qb, NULL);
  return sp_finish_mpq(qr);
}

sp_val sp_num_mul_slow(sp_val a, sp_val b) {
  if (sp_is_exact_zero(a) || sp_is_exact_zero(b)) return SP_FIX(0);
  if (sp_is_exact_one(a)) return b;
  if (sp_is_exact_one(b)) return a;
  if (sp_is_exact_neg_one(a)) return sp_num_negate(b);
  if (sp_is_exact_neg_one(b)) return sp_num_negate(a);
  if (sp_is_rough(a) || sp_is_rough(b)) {
    return sp_rough_double(sp_num_to_double(a) * sp_num_to_double(b));
  }
  mpq_t qa, qb, qr;
  sp_exact_to_mpq_init(a, qa);
  sp_exact_to_mpq_init(b, qb);
  mpq_init(qr);
  mpq_mul(qr, qa, qb);
  mpq_clears(qa, qb, NULL);
  return sp_finish_mpq(qr);
}

sp_val sp_num_div(sp_val a, sp_val b) {
  if (sp_equals_any_zero(b)) {
    sp_raise_err("div-by-zero", "Division by zero");
  }
  if (sp_is_exact_zero(a)) return SP_FIX(0);
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) {
    int64_t na = SP_UNFIX(a);
    int64_t nb = SP_UNFIX(b);
    if (nb != -1 && (na % nb) == 0) {
      int64_t q = na / nb;
      if (q >= SP_FIX_MIN && q <= SP_FIX_MAX) return SP_FIX(q);
    }
  }
  if (sp_is_rough(a) || sp_is_rough(b)) {
    return sp_rough_double(sp_num_to_double(a) / sp_num_to_double(b));
  }
  mpq_t qa, qb, qr;
  sp_exact_to_mpq_init(a, qa);
  sp_exact_to_mpq_init(b, qb);
  mpq_init(qr);
  mpq_div(qr, qa, qb);
  mpq_clears(qa, qb, NULL);
  return sp_finish_mpq(qr);
}

static int sp_exact_cmp(sp_val a, sp_val b) {
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) {
    int64_t x = SP_UNFIX(a), y = SP_UNFIX(b);
    return (x < y) ? -1 : ((x > y) ? 1 : 0);
  }
  mpq_t qa, qb;
  sp_exact_to_mpq_init(a, qa);
  sp_exact_to_mpq_init(b, qb);
  int c = mpq_cmp(qa, qb);
  mpq_clears(qa, qb, NULL);
  return c;
}

sp_val sp_num_lt_slow(sp_val a, sp_val b) {
  if (sp_is_rough(a) || sp_is_rough(b)) return SP_BOOL(sp_num_to_double(a) < sp_num_to_double(b));
  return SP_BOOL(sp_exact_cmp(a, b) < 0);
}

sp_val sp_num_le_slow(sp_val a, sp_val b) {
  if (sp_is_rough(a) || sp_is_rough(b)) return SP_BOOL(sp_num_to_double(a) <= sp_num_to_double(b));
  return SP_BOOL(sp_exact_cmp(a, b) <= 0);
}

sp_val sp_num_gt_slow(sp_val a, sp_val b) {
  if (sp_is_rough(a) || sp_is_rough(b)) return SP_BOOL(sp_num_to_double(a) > sp_num_to_double(b));
  return SP_BOOL(sp_exact_cmp(a, b) > 0);
}

sp_val sp_num_ge_slow(sp_val a, sp_val b) {
  if (sp_is_rough(a) || sp_is_rough(b)) return SP_BOOL(sp_num_to_double(a) >= sp_num_to_double(b));
  return SP_BOOL(sp_exact_cmp(a, b) >= 0);
}

sp_val sp_num_equal_slow(sp_val a, sp_val b) {
  if (sp_is_rough(a) || sp_is_rough(b)) {
    sp_raise_err("equality-failure", "Roughnums cannot be compared for equality");
  }
  if (SP_IS_FIX(a) || SP_IS_FIX(b)) return SP_BOOL(a == b);
  sp_bigrat *ba = (sp_bigrat *)sp_as_obj(a);
  sp_bigrat *bb = (sp_bigrat *)sp_as_obj(b);
  return SP_BOOL(mpq_equal(ba->q, bb->q) != 0);
}

sp_val sp_prim_num_max(sp_val a, sp_val b) {
  return SP_IS_TRUE(sp_num_ge(a, b)) ? a : b;
}

sp_val sp_prim_num_min(sp_val a, sp_val b) {
  return SP_IS_TRUE(sp_num_le(a, b)) ? a : b;
}

sp_val sp_prim_num_abs(sp_val n) {
  if (SP_IS_FIX(n)) {
    int64_t x = SP_UNFIX(n);
    if (x >= 0) return n;
    if (-x <= SP_FIX_MAX) return SP_FIX(-x);
  }
  if (sp_is_rough(n)) {
    return sp_rough_double(fabs(((sp_rough *)sp_as_obj(n))->d));
  }
  mpq_t q;
  sp_exact_to_mpq_init(n, q);
  mpq_abs(q, q);
  return sp_finish_mpq(q);
}

sp_val sp_prim_num_sqr(sp_val n) {
  return sp_num_mul(n, n);
}

sp_val sp_prim_num_sqrt(sp_val n) {
  if (SP_IS_TRUE(sp_num_lt(n, SP_FIX(0)))) {
    sp_raise_err("domain-error", "sqrt: expected non-negative number (NumNonNegative)");
  }
  if (sp_is_rough(n)) {
    return sp_rough_double(sqrt(((sp_rough *)sp_as_obj(n))->d));
  }
  mpq_t q;
  sp_exact_to_mpq_init(n, q);
  if (mpz_perfect_square_p(mpq_numref(q)) && mpz_perfect_square_p(mpq_denref(q))) {
    mpq_t rq;
    mpq_init(rq);
    mpz_sqrt(mpq_numref(rq), mpq_numref(q));
    mpz_sqrt(mpq_denref(rq), mpq_denref(q));
    mpq_clear(q);
    return sp_finish_mpq(rq);
  }
  double f = sp_exact_mpz_to_double(mpq_numref(q), mpq_denref(q));
  mpq_clear(q);
  return sp_rough_double(sqrt(f));
}

sp_val sp_prim_num_sin(sp_val n) {
  if (sp_is_exact_zero(n)) return SP_FIX(0);
  return sp_rough_double(sin(sp_num_to_double(n)));
}

sp_val sp_prim_num_cos(sp_val n) {
  if (sp_is_exact_zero(n)) return SP_FIX(1);
  return sp_rough_double(cos(sp_num_to_double(n)));
}

sp_val sp_prim_num_tan(sp_val n) {
  if (sp_is_exact_zero(n)) return SP_FIX(0);
  return sp_rough_double(tan(sp_num_to_double(n)));
}

sp_val sp_prim_num_asin(sp_val n) {
  if (sp_is_exact_zero(n)) return SP_FIX(0);
  if (SP_IS_TRUE(sp_num_lt(n, SP_FIX(-1))) || SP_IS_TRUE(sp_num_gt(n, SP_FIX(1)))) {
    sp_raise_err("domain-error", "asin: out of domain");
  }
  return sp_rough_double(asin(sp_num_to_double(n)));
}

sp_val sp_prim_num_acos(sp_val n) {
  if (sp_is_exact_one(n)) return SP_FIX(0);
  if (SP_IS_TRUE(sp_num_lt(n, SP_FIX(-1))) || SP_IS_TRUE(sp_num_gt(n, SP_FIX(1)))) {
    sp_raise_err("domain-error", "acos: out of domain");
  }
  return sp_rough_double(acos(sp_num_to_double(n)));
}

sp_val sp_prim_num_atan(sp_val n) {
  if (sp_is_exact_zero(n)) return SP_FIX(0);
  return sp_rough_double(atan(sp_num_to_double(n)));
}

sp_val sp_prim_num_atan2(sp_val y, sp_val x) {
  if (sp_equals_any_zero(x) && sp_equals_any_zero(y)) {
    sp_raise_err("domain-error", "atan2: out of domain (0, 0)");
  }
  if (sp_is_exact_zero(y) && SP_IS_TRUE(sp_num_gt(x, SP_FIX(0)))) {
    return SP_FIX(0);
  }
  double fy = sp_num_to_double(y);
  double fx = sp_num_to_double(x);
  if (!isfinite(fy) || !isfinite(fx)) {
    sp_val ay = sp_prim_num_abs(y);
    sp_val ax = sp_prim_num_abs(x);
    sp_val m = SP_IS_TRUE(sp_num_gt(ay, ax)) ? ay : ax;
    fy = sp_num_to_double(sp_num_div(y, m));
    fx = sp_num_to_double(sp_num_div(x, m));
  }
  double res = atan2(fy, fx);
  if (res < 0.0) res += 2.0 * sp_bits_to_double(0x400921fb54442d18ULL);
  return sp_rough_double(res);
}

sp_val sp_prim_num_exp(sp_val n) {
  if (sp_is_exact_zero(n)) return SP_FIX(1);
  double r = exp(sp_num_to_double(n));
  if (isnan(r) || isinf(r)) sp_raise_err("domain-error", "exp: argument too large");
  return sp_rough_double(r);
}

static double sp_big_mpz_log(const mpz_t z) {
  size_t bits = mpz_sizeinbase(z, 2);
  if (bits <= 900) return log(mpz_get_d(z));
  size_t shift = bits - 53;
  mpz_t top;
  mpz_init(top);
  mpz_tdiv_q_2exp(top, z, (mp_bitcnt_t)shift);
  double r = log(mpz_get_d(top)) + (double)shift * log(2.0);
  mpz_clear(top);
  return r;
}

sp_val sp_prim_num_log(sp_val n) {
  if (sp_is_exact_one(n)) return SP_FIX(0);
  if (SP_IS_TRUE(sp_num_le(n, SP_FIX(0)))) {
    sp_raise_err("domain-error", "log: expected positive number (NumPositive)");
  }
  if (sp_is_rough(n)) {
    return sp_rough_double(log(((sp_rough *)sp_as_obj(n))->d));
  }
  mpq_t q;
  sp_exact_to_mpq_init(n, q);
  double f = sp_exact_mpz_to_double(mpq_numref(q), mpq_denref(q));
  if (f > 0.0 && isfinite(f)) {
    mpq_clear(q);
    return sp_rough_double(log(f));
  }
  double r = sp_big_mpz_log(mpq_numref(q)) - sp_big_mpz_log(mpq_denref(q));
  mpq_clear(q);
  return sp_rough_double(r);
}

sp_val sp_prim_num_expt(sp_val x, sp_val y) {
  if (sp_is_exact_zero(x)) {
    if (sp_is_rough(y)) {
      double fy = ((sp_rough *)sp_as_obj(y))->d;
      if (fy == 0.0) sp_raise_err("domain-error", "expt: 0 ^ ~0 is undefined");
      if (fy < 0.0) sp_raise_err("div-by-zero", "expt: division by zero");
      return SP_FIX(0);
    }
    if (SP_IS_TRUE(sp_num_equal(y, SP_FIX(0)))) return SP_FIX(1);
    if (SP_IS_TRUE(sp_num_lt(y, SP_FIX(0)))) sp_raise_err("div-by-zero", "expt: division by zero");
    return SP_FIX(0);
  }
  if (sp_is_exact_one(x) || sp_is_exact_zero(y)) return SP_FIX(1);
  if (sp_is_exact(x) && sp_is_exact(y)) {
    mpq_t qx, qy;
    sp_exact_to_mpq_init(x, qx);
    sp_exact_to_mpq_init(y, qy);
    bool neg_exp = mpz_sgn(mpq_numref(qy)) < 0;
    mpz_t ay;
    mpz_init(ay);
    mpz_abs(ay, mpq_numref(qy));
    if (neg_exp) {
      mpq_inv(qx, qx);
    }
    if (mpz_cmp_ui(mpq_denref(qy), 1UL) == 0) {
      if (!mpz_fits_ulong_p(ay)) {
        mpz_clear(ay);
        mpq_clears(qx, qy, NULL);
        sp_raise_err("domain-error", "Exponent too large");
      }
      unsigned long exp_u = mpz_get_ui(ay);
      mpq_t res;
      mpq_init(res);
      bool neg_base = mpz_sgn(mpq_numref(qx)) < 0;
      mpz_abs(mpq_numref(qx), mpq_numref(qx));
      mpz_pow_ui(mpq_numref(res), mpq_numref(qx), exp_u);
      mpz_pow_ui(mpq_denref(res), mpq_denref(qx), exp_u);
      if (neg_base && (exp_u & 1UL)) mpz_neg(mpq_numref(res), mpq_numref(res));
      mpz_clear(ay);
      mpq_clears(qx, qy, NULL);
      return sp_finish_mpq(res);
    }
    if (mpz_cmp_ui(mpq_denref(qy), 8UL) <= 0 && mpz_fits_ulong_p(ay)) {
      unsigned long k = mpz_get_ui(mpq_denref(qy));
      unsigned long e_u = mpz_get_ui(ay);
      bool neg_base = mpz_sgn(mpq_numref(qx)) < 0;
      if (neg_base && (k % 2UL == 0)) {
        mpz_clear(ay);
        mpq_clears(qx, qy, NULL);
        sp_raise_err("domain-error", "Even root of negative base");
      }
      mpz_t pn, pd, rn, rd;
      mpz_inits(pn, pd, rn, rd, NULL);
      mpz_abs(pn, mpq_numref(qx));
      mpz_pow_ui(pn, pn, e_u);
      mpz_pow_ui(pd, mpq_denref(qx), e_u);
      int exact_n = mpz_root(rn, pn, k);
      int exact_d = mpz_root(rd, pd, k);
      if (exact_n && exact_d) {
        mpq_t res;
        mpq_init(res);
        if (neg_base && (e_u & 1UL)) mpz_neg(rn, rn);
        mpz_set(mpq_numref(res), rn);
        mpz_set(mpq_denref(res), rd);
        mpz_clears(pn, pd, rn, rd, ay, NULL);
        mpq_clears(qx, qy, NULL);
        return sp_finish_mpq(res);
      }
      mpz_abs(mpq_numref(qx), mpq_numref(qx));
      double mag = pow(sp_exact_mpz_to_double(mpq_numref(qx), mpq_denref(qx)), (double)e_u / (double)k);
      mpz_clears(pn, pd, rn, rd, ay, NULL);
      mpq_clears(qx, qy, NULL);
      return sp_rough_double((neg_base && (e_u & 1UL)) ? -mag : mag);
    }
    if (mpz_sgn(mpq_numref(qx)) < 0) {
      mpz_clear(ay);
      mpq_clears(qx, qy, NULL);
      sp_raise_err("domain-error", "Fractional power of negative base");
    }
    double fx = sp_exact_mpz_to_double(mpq_numref(qx), mpq_denref(qx));
    double fy = sp_exact_mpz_to_double(ay, mpq_denref(qy));
    mpz_clear(ay);
    mpq_clears(qx, qy, NULL);
    return sp_rough_double(pow(fx, fy));
  }
  double fx = sp_num_to_double(x);
  double fy = sp_num_to_double(y);
  if (fx == 0.0 && fy < 0.0) sp_raise_err("div-by-zero", "expt: division by zero");
  return sp_rough_double(pow(fx, fy));
}

sp_val sp_prim_num_modulo(sp_val a, sp_val b) {
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) {
    int64_t m = SP_UNFIX(a);
    int64_t n = SP_UNFIX(b);
    if (n == 0) sp_raise_err("domain-error", "modulo: second argument is zero");
    if (m == INT64_MIN && n == -1) return SP_FIX(0);
    int64_t r = m % n;
    int64_t ans = (n < 0) ? (r <= 0 ? r : r + n) : (r < 0 ? r + n : r);
    return SP_FIX(ans);
  }
  if (!sp_is_exact(a) || !sp_is_exact(b)) {
    sp_raise_err("domain-error", "modulo: expected integer (NumInteger)");
  }
  mpq_t qa, qb;
  sp_exact_to_mpq_init(a, qa);
  sp_exact_to_mpq_init(b, qb);
  if (mpz_cmp_ui(mpq_denref(qa), 1UL) != 0 || mpz_cmp_ui(mpq_denref(qb), 1UL) != 0) {
    mpq_clears(qa, qb, NULL);
    sp_raise_err("domain-error", "modulo: expected integer (NumInteger)");
  }
  if (mpz_sgn(mpq_numref(qb)) == 0) {
    mpq_clears(qa, qb, NULL);
    sp_raise_err("domain-error", "modulo: second argument is zero");
  }
  mpq_t qr;
  mpq_init(qr);
  mpz_fdiv_r(mpq_numref(qr), mpq_numref(qa), mpq_numref(qb));
  if (mpz_sgn(mpq_numref(qb)) < 0 && mpz_sgn(mpq_numref(qr)) > 0) {
    mpz_add(mpq_numref(qr), mpq_numref(qr), mpq_numref(qb));
  }
  mpz_set_ui(mpq_denref(qr), 1UL);
  mpq_clears(qa, qb, NULL);
  return sp_finish_mpq(qr);
}

static void sp_float_bits_exact_mpq_init(uint64_t bits, mpq_t out_q) {
  mpq_init(out_q);
  uint64_t mag = bits & 0x7FFFFFFFFFFFFFFFULL;
  if (mag == 0) return;
  bool neg = (bits >> 63) == 1;
  uint32_t bexp = (uint32_t)((bits >> 52) & 0x7FFULL);
  uint64_t frac = bits & 0xFFFFFFFFFFFFFULL;
  uint64_t f = (bexp == 0) ? frac : ((1ULL << 52) + frac);
  int64_t e = (bexp == 0) ? -1074 : ((int64_t)bexp - 1075);
  mpz_import(mpq_numref(out_q), 1, 1, sizeof(uint64_t), 0, 0, &f);
  if (neg) mpz_neg(mpq_numref(out_q), mpq_numref(out_q));
  if (e >= 0) {
    mpz_mul_2exp(mpq_numref(out_q), mpq_numref(out_q), (mp_bitcnt_t)e);
    mpz_set_ui(mpq_denref(out_q), 1UL);
  } else {
    mpz_set_ui(mpq_denref(out_q), 1UL);
    mpz_mul_2exp(mpq_denref(out_q), mpq_denref(out_q), (mp_bitcnt_t)(-e));
    mpq_canonicalize(out_q);
  }
}

sp_val sp_prim_num_remainder(sp_val a, sp_val b) {
  if (sp_equals_any_zero(b)) sp_raise_err("div-by-zero", "num-remainder by zero");
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) {
    int64_t m = SP_UNFIX(a), n = SP_UNFIX(b);
    return SP_FIX((m == INT64_MIN && n == -1) ? 0 : (m % n));
  }
  bool rough_out = sp_is_rough(a) || sp_is_rough(b);
  mpq_t qa, qb;
  if (!rough_out) {
    sp_exact_to_mpq_init(a, qa);
    sp_exact_to_mpq_init(b, qb);
  } else {
    double fx = sp_num_to_double(a);
    double fy = sp_num_to_double(b);
    if (!isfinite(fx) || !isfinite(fy)) sp_raise_err("domain-error", "Non-finite remainder");
    sp_float_bits_exact_mpq_init(sp_double_to_bits(fx), qa);
    sp_float_bits_exact_mpq_init(sp_double_to_bits(fy), qb);
  }
  mpz_t g, lcm, xn, yn, rem;
  mpz_inits(g, lcm, xn, yn, rem, NULL);
  mpz_gcd(g, mpq_denref(qa), mpq_denref(qb));
  mpz_divexact(lcm, mpq_denref(qa), g);
  mpz_mul(lcm, lcm, mpq_denref(qb));
  mpz_divexact(xn, lcm, mpq_denref(qa));
  mpz_mul(xn, xn, mpq_numref(qa));
  mpz_divexact(yn, lcm, mpq_denref(qb));
  mpz_mul(yn, yn, mpq_numref(qb));
  mpz_tdiv_r(rem, xn, yn);
  mpq_clears(qa, qb, NULL);
  if (rough_out) {
    double fx = sp_num_to_double(a);
    double r = (mpz_sgn(rem) == 0 && signbit(fx)) ? -0.0 : sp_exact_mpz_to_double(rem, lcm);
    mpz_clears(g, lcm, xn, yn, rem, NULL);
    return sp_rough_double(r);
  }
  mpq_t res;
  mpq_init(res);
  mpz_set(mpq_numref(res), rem);
  mpz_set(mpq_denref(res), lcm);
  mpz_clears(g, lcm, xn, yn, rem, NULL);
  return sp_finish_mpq(res);
}

static void sp_nv_to_round_mpq_init(sp_val nv, mpq_t out_q) {
  if (sp_is_exact(nv)) {
    sp_exact_to_mpq_init(nv, out_q);
    return;
  }
  uint64_t bits = sp_double_to_bits(sp_num_to_double(nv));
  sp_float_bits_exact_mpq_init(bits, out_q);
  if (mpz_cmp_ui(mpq_denref(out_q), 1UL) == 0) {
    bool fits_js = false;
    if (mpz_fits_slong_p(mpq_numref(out_q))) {
      int64_t m = (int64_t)mpz_get_si(mpq_numref(out_q));
      fits_js = (m >= SP_JS_FIX_MIN && m <= SP_JS_FIX_MAX);
    }
    if (!fits_js) {
      mpq_clear(out_q);
      sp_rough_bits_to_mpq_init(bits, out_q);
    }
  }
}

sp_val sp_prim_num_floor(sp_val n) {
  if (SP_IS_FIX(n)) return n;
  mpq_t q, res;
  sp_nv_to_round_mpq_init(n, q);
  mpq_init(res);
  mpz_fdiv_q(mpq_numref(res), mpq_numref(q), mpq_denref(q));
  mpz_set_ui(mpq_denref(res), 1UL);
  mpq_clear(q);
  return sp_finish_mpq(res);
}

sp_val sp_prim_num_ceiling(sp_val n) {
  if (SP_IS_FIX(n)) return n;
  mpq_t q, res;
  sp_nv_to_round_mpq_init(n, q);
  mpq_init(res);
  mpz_cdiv_q(mpq_numref(res), mpq_numref(q), mpq_denref(q));
  mpz_set_ui(mpq_denref(res), 1UL);
  mpq_clear(q);
  return sp_finish_mpq(res);
}

sp_val sp_prim_num_truncate(sp_val n) {
  if (SP_IS_FIX(n)) return n;
  mpq_t q, res;
  sp_nv_to_round_mpq_init(n, q);
  mpq_init(res);
  mpz_tdiv_q(mpq_numref(res), mpq_numref(q), mpq_denref(q));
  mpz_set_ui(mpq_denref(res), 1UL);
  mpq_clear(q);
  return sp_finish_mpq(res);
}

static sp_val sp_round_core(sp_val n, bool ties_to_even) {
  if (SP_IS_FIX(n)) return n;
  mpq_t q, res;
  sp_nv_to_round_mpq_init(n, q);
  bool neg = mpz_sgn(mpq_numref(q)) < 0;
  mpz_t am, quo, rem, rem2;
  mpz_inits(am, quo, rem, rem2, NULL);
  mpz_abs(am, mpq_numref(q));
  mpz_tdiv_qr(quo, rem, am, mpq_denref(q));
  mpz_mul_2exp(rem2, rem, 1);
  int c = mpz_cmp(rem2, mpq_denref(q));
  if (ties_to_even ? (c > 0 || (c == 0 && mpz_odd_p(quo))) : (c >= 0)) {
    mpz_add_ui(quo, quo, 1UL);
  }
  if (neg) mpz_neg(quo, quo);
  mpq_init(res);
  mpz_set(mpq_numref(res), quo);
  mpz_set_ui(mpq_denref(res), 1UL);
  mpz_clears(am, quo, rem, rem2, NULL);
  mpq_clear(q);
  return sp_finish_mpq(res);
}

sp_val sp_prim_num_round(sp_val n) {
  return sp_round_core(n, false);
}

sp_val sp_prim_num_round_even(sp_val n) {
  return sp_round_core(n, true);
}

static sp_val sp_round_digits_with(sp_val (*op)(sp_val), sp_val n, sp_val d) {
  if (!SP_IS_TRUE(sp_prim_num_is_integer(d))) {
    sp_raise_err("domain-error", "expected an integer (NumInteger)");
  }
  sp_val ten = sp_prim_num_expt(SP_FIX(10), d);
  sp_val prod = sp_num_mul(n, ten);
  sp_val rnd = op(prod);
  return sp_num_div(rnd, ten);
}

static sp_val sp_round_place_with(sp_val (*op)(sp_val), sp_val n, sp_val p) {
  if (!SP_IS_TRUE(sp_prim_num_is_integer(p))) {
    sp_raise_err("domain-error", "expected an integer (NumInteger)");
  }
  sp_val ten = sp_prim_num_expt(SP_FIX(10), p);
  sp_val quot = sp_num_div(n, ten);
  sp_val rnd = op(quot);
  return sp_num_mul(rnd, ten);
}

sp_val sp_prim_num_floor_digits(sp_val n, sp_val d) { return sp_round_digits_with(sp_prim_num_floor, n, d); }
sp_val sp_prim_num_ceiling_digits(sp_val n, sp_val d) { return sp_round_digits_with(sp_prim_num_ceiling, n, d); }
sp_val sp_prim_num_truncate_digits(sp_val n, sp_val d) { return sp_round_digits_with(sp_prim_num_truncate, n, d); }
sp_val sp_prim_num_round_digits(sp_val n, sp_val d) { return sp_round_digits_with(sp_prim_num_round, n, d); }
sp_val sp_prim_num_round_even_digits(sp_val n, sp_val d) { return sp_round_digits_with(sp_prim_num_round_even, n, d); }

sp_val sp_prim_num_floor_place(sp_val n, sp_val p) { return sp_round_place_with(sp_prim_num_floor, n, p); }
sp_val sp_prim_num_ceiling_place(sp_val n, sp_val p) { return sp_round_place_with(sp_prim_num_ceiling, n, p); }
sp_val sp_prim_num_truncate_place(sp_val n, sp_val p) { return sp_round_place_with(sp_prim_num_truncate, n, p); }
sp_val sp_prim_num_round_place(sp_val n, sp_val p) { return sp_round_place_with(sp_prim_num_round, n, p); }
sp_val sp_prim_num_round_even_place(sp_val n, sp_val p) { return sp_round_place_with(sp_prim_num_round_even, n, p); }

sp_val sp_prim_num_exact(sp_val n) {
  if (sp_is_exact(n)) return n;
  mpq_t q;
  sp_rough_bits_to_mpq_init(sp_double_to_bits(sp_num_to_double(n)), q);
  return sp_finish_mpq(q);
}

sp_val sp_prim_num_to_roughnum(sp_val n) {
  return sp_rough_double(sp_num_to_double(n));
}

sp_val sp_prim_num_to_fixnum(sp_val n) {
  double f = sp_num_to_double(n);
  if (isnan(f) || isinf(f)) sp_raise_err("domain-error", "num-to-fixnum overflow");
  mpq_t q;
  sp_float_bits_exact_mpq_init(sp_double_to_bits(f), q);
  if (mpz_cmp_ui(mpq_denref(q), 1UL) == 0 && mpz_fits_slong_p(mpq_numref(q))) {
    int64_t m = (int64_t)mpz_get_si(mpq_numref(q));
    if (m >= SP_JS_FIX_MIN && m <= SP_JS_FIX_MAX) {
      mpq_clear(q);
      return SP_FIX(m);
    }
  }
  mpq_clear(q);
  return sp_rough_double(f);
}

sp_val sp_prim_num_is_integer(sp_val n) {
  if (SP_IS_FIX(n)) return SP_TRUE;
  if (sp_has_tag(n, SP_TAG_BIGRAT)) {
    return SP_BOOL(mpz_cmp_ui(mpq_denref(((sp_bigrat *)sp_as_obj(n))->q), 1UL) == 0);
  }
  return SP_FALSE;
}

sp_val sp_prim_num_is_rational(sp_val n) {
  return SP_BOOL(sp_is_exact(n));
}

sp_val sp_prim_num_is_roughnum(sp_val n) {
  return SP_BOOL(sp_is_rough(n));
}

sp_val sp_prim_num_is_fixnum(sp_val n) {
  if (!SP_IS_FIX(n)) return SP_FALSE;
  int64_t m = SP_UNFIX(n);
  return SP_BOOL(m >= SP_JS_FIX_MIN && m <= SP_JS_FIX_MAX);
}

sp_val sp_prim_num_is_positive(sp_val n) { return sp_num_gt(n, SP_FIX(0)); }
sp_val sp_prim_num_is_negative(sp_val n) { return sp_num_lt(n, SP_FIX(0)); }
sp_val sp_prim_num_is_non_positive(sp_val n) { return sp_num_le(n, SP_FIX(0)); }
sp_val sp_prim_num_is_non_negative(sp_val n) { return sp_num_ge(n, SP_FIX(0)); }

sp_val sp_prim_check_non_neg_tol(sp_val n) {
  if (SP_IS_TRUE(sp_num_lt(n, SP_FIX(0)))) {
    sp_raise_err("domain-error", "negative tolerance");
  }
  return n;
}

static bool sp_num_within_abs_bool(sp_val tol, sp_val x, sp_val y) {
  sp_prim_check_non_neg_tol(tol);
  if (sp_is_rough(tol) && sp_double_to_bits(((sp_rough *)sp_as_obj(tol))->d) == 1ULL && (sp_is_rough(x) || sp_is_rough(y))) {
    sp_val diff = sp_num_sub(x, y);
    if (sp_double_to_bits(fabs(sp_num_to_double(diff))) == 1ULL) {
      sp_raise_err("domain-error", "roughnum tolerance too small");
    }
  }
  mpq_t qx, qy, qt, err;
  sp_any_num_to_mpq_init(x, qx);
  sp_any_num_to_mpq_init(y, qy);
  sp_any_num_to_mpq_init(tol, qt);
  mpq_init(err);
  mpq_sub(err, qx, qy);
  mpq_abs(err, err);
  bool ok = mpq_cmp(err, qt) <= 0;
  mpq_clears(qx, qy, qt, err, NULL);
  return ok;
}

static bool sp_num_within_rel_core_bool(bool smoothed, sp_val tol, sp_val x, sp_val y) {
  sp_prim_check_non_neg_tol(tol);
  if (!smoothed && sp_equals_any_zero(x) && sp_equals_any_zero(y)) {
    return true;
  }
  mpq_t qx, qy, qt, err, ax, ay, mn, one, prod;
  sp_any_num_to_mpq_init(x, qx);
  sp_any_num_to_mpq_init(y, qy);
  sp_any_num_to_mpq_init(tol, qt);
  mpq_inits(err, ax, ay, mn, one, prod, NULL);
  mpq_sub(err, qx, qy);
  mpq_abs(err, err);
  mpq_abs(ax, qx);
  mpq_abs(ay, qy);
  mpq_set(mn, mpq_cmp(ax, ay) <= 0 ? ax : ay);
  mpq_set_ui(one, 1UL, 1UL);
  if (smoothed) {
    mpq_add(mn, mn, one);
  }
  bool ok;
  if (mpq_cmp(qt, one) <= 0) {
    mpq_mul(prod, qt, mn);
    if (sp_is_rough(tol) && (sp_is_rough(x) || sp_is_rough(y))) {
      double adf = sp_exact_mpz_to_double(mpq_numref(prod), mpq_denref(prod));
      double ef = fabs(sp_exact_mpz_to_double(mpq_numref(err), mpq_denref(err)));
      if (sp_double_to_bits(adf) == 1ULL && sp_double_to_bits(ef) == 1ULL) {
        mpq_clears(qx, qy, qt, err, ax, ay, mn, one, prod, NULL);
        sp_raise_err("domain-error", "roughnum tolerance too small");
      }
    }
    ok = mpq_cmp(err, prod) <= 0;
  } else {
    if (mpq_sgn(mn) == 0) {
      if (mpq_sgn(err) == 0) {
        ok = true;
      } else {
        mpq_clears(qx, qy, qt, err, ax, ay, mn, one, prod, NULL);
        sp_raise_err("div-by-zero", "relative tolerance division by zero");
      }
    } else {
      mpq_div(prod, err, mn);
      ok = mpq_cmp(prod, qt) <= 0;
    }
  }
  mpq_clears(qx, qy, qt, err, ax, ay, mn, one, prod, NULL);
  return ok;
}

sp_val sp_prim_num_within3(sp_val tol, sp_val x, sp_val y) {
  return SP_BOOL(sp_num_within_rel_core_bool(true, tol, x, y));
}

sp_val sp_prim_num_within_abs3(sp_val tol, sp_val x, sp_val y) {
  return SP_BOOL(sp_num_within_abs_bool(tol, x, y));
}

sp_val sp_prim_num_within_rel3(sp_val tol, sp_val x, sp_val y) {
  return SP_BOOL(sp_num_within_rel_core_bool(false, tol, x, y));
}

static char *sp_num_to_cstr(sp_val n) {
  if (SP_IS_FIX(n)) {
    char buf[32];
    snprintf(buf, sizeof(buf), "%lld", (long long)SP_UNFIX(n));
    return sp_xstrdup(buf);
  }
  if (sp_has_tag(n, SP_TAG_ROUGH)) {
    char *js = sp_float_bits_to_js_cstr(sp_double_to_bits(((sp_rough *)sp_as_obj(n))->d));
    size_t len = strlen(js);
    char *out = (char *)sp_xmalloc(len + 2);
    out[0] = '~';
    memcpy(out + 1, js, len + 1);
    free(js);
    return out;
  }
  if (sp_has_tag(n, SP_TAG_BIGRAT)) {
    sp_bigrat *b = (sp_bigrat *)sp_as_obj(n);
    if (mpz_cmp_ui(mpq_denref(b->q), 1UL) == 0) {
      return mpz_get_str(NULL, 10, mpq_numref(b->q));
    }
    return mpq_get_str(NULL, 10, b->q);
  }
  sp_raise_err("domain-error", "Expected Number");
}

sp_val sp_prim_num_to_string(sp_val n) {
  char *s = sp_num_to_cstr(n);
  sp_val v = sp_str_cstr(s);
  free(s);
  return v;
}

sp_val sp_prim_num_to_string_digits(sp_val n, sp_val d) {
  if (!SP_IS_TRUE(sp_prim_num_is_integer(d))) {
    sp_raise_err("domain-error", "num-to-string-digits: expected an integer (NumInteger)");
  }
  int64_t dig = sp_num_to_exact_i64(d, "num-to-string-digits");
  if (dig < -10000 || dig > 10000) {
    sp_raise_err("domain-error", "digits out of range");
  }
  sp_val ten = sp_prim_num_expt(SP_FIX(10), d);
  sp_val prod = sp_num_mul(n, ten);
  sp_val rnd = sp_prim_num_round(prod);
  mpq_t qr;
  sp_exact_to_mpq_init(rnd, qr);
  if (dig <= 0) {
    mpz_t sc, val;
    mpz_inits(sc, val, NULL);
    mpz_ui_pow_ui(sc, 10UL, (unsigned long)(-dig));
    mpz_mul(val, mpq_numref(qr), sc);
    char *str = mpz_get_str(NULL, 10, val);
    mpz_clears(sc, val, NULL);
    mpq_clear(qr);
    sp_val res = sp_str_cstr(str);
    free(str);
    return res;
  }
  size_t w = (size_t)dig;
  bool neg = mpz_sgn(mpq_numref(qr)) < 0;
  mpz_t am, sc, quo, rem;
  mpz_inits(am, sc, quo, rem, NULL);
  mpz_abs(am, mpq_numref(qr));
  mpz_ui_pow_ui(sc, 10UL, (unsigned long)w);
  mpz_tdiv_qr(quo, rem, am, sc);
  char *qstr = mpz_get_str(NULL, 10, quo);
  char *rstr = mpz_get_str(NULL, 10, rem);
  size_t qlen = strlen(qstr);
  size_t rlen = (mpz_sgn(rem) == 0) ? 0 : strlen(rstr);
  size_t total = (neg ? 1 : 0) + qlen + 1 + w;
  char *out = (char *)sp_xmalloc(total + 1);
  size_t pos = 0;
  if (neg) out[pos++] = '-';
  memcpy(out + pos, qstr, qlen);
  pos += qlen;
  out[pos++] = '.';
  if (rlen == 0) {
    memset(out + pos, '0', w);
  } else {
    size_t pad = (w > rlen) ? (w - rlen) : 0;
    if (pad > 0) memset(out + pos, '0', pad);
    memcpy(out + pos + pad, rstr, rlen);
  }
  out[total] = '\0';
  free(qstr);
  free(rstr);
  mpz_clears(am, sc, quo, rem, NULL);
  mpq_clear(qr);
  sp_val res = sp_str_lit(out, total);
  free(out);
  return res;
}

sp_val sp_str_lit(const char *utf8, size_t len) {
  sp_str *s = (sp_str *)sp_alloc_obj(SP_TAG_STR, sizeof(sp_str) + len + 1);
  s->len = len;
  uint8_t ascii = 1;
  for (size_t i = 0; i < len; i++) {
    unsigned char c = (unsigned char)utf8[i];
    s->data[i] = (char)c;
    if (c >= 0x80U) ascii = 0;
  }
  s->data[len] = '\0';
  s->is_ascii = ascii;
  s->u16_len = ascii ? len : 0;
  s->u16 = NULL;
  return (sp_val)(uintptr_t)s;
}

sp_val sp_str_cstr(const char *utf8) {
  return sp_str_lit(utf8 ? utf8 : "", utf8 ? strlen(utf8) : 0);
}

const char *sp_str_bytes(sp_val v, size_t *out_len) {
  if (!sp_has_tag(v, SP_TAG_STR)) {
    sp_raise_err("domain-error", "Expected String");
  }
  sp_str *s = (sp_str *)sp_as_obj(v);
  if (out_len) *out_len = s->len;
  return s->data;
}

uint32_t sp_str_hash(sp_str *s) {
  if (s->has_hash) return s->hash;
  int32_t h = 0;
  for (size_t i = 0; i < s->len; i++) {
    h = (int32_t)((uint32_t)h * 31U + (uint32_t)(unsigned char)s->data[i]);
  }
  uint32_t u = (uint32_t)h;
  uint32_t smi = ((u >> 1) & 0x40000000U) | (u & 0xBFFFFFFFU);
  s->hash = smi;
  s->has_hash = 1;
  return smi;
}

bool sp_str_eq_raw(sp_str *a, sp_str *b) {
  if (a == b) return true;
  if (a->len != b->len) return false;
  if (a->has_hash && b->has_hash && a->hash != b->hash) return false;
  return memcmp(a->data, b->data, a->len) == 0;
}

static void sp_str_ensure_u16(sp_str *s) {
  if (s->u16 != NULL) return;
  uint16_t *buf = (uint16_t *)sp_xmalloc((s->len + 1) * sizeof(uint16_t));
  size_t ulen = 0;
  size_t i = 0;
  const unsigned char *p = (const unsigned char *)s->data;
  while (i < s->len) {
    uint32_t cp;
    unsigned char b0 = p[i];
    if (b0 < 0x80U) {
      cp = b0;
      i += 1;
    } else if ((b0 & 0xE0U) == 0xC0U && i + 1 < s->len) {
      cp = ((uint32_t)(b0 & 0x1FU) << 6) | (uint32_t)(p[i + 1] & 0x3FU);
      i += 2;
    } else if ((b0 & 0xF0U) == 0xE0U && i + 2 < s->len) {
      cp = ((uint32_t)(b0 & 0x0FU) << 12) | ((uint32_t)(p[i + 1] & 0x3FU) << 6) | (uint32_t)(p[i + 2] & 0x3FU);
      i += 3;
    } else if ((b0 & 0xF8U) == 0xF0U && i + 3 < s->len) {
      cp = ((uint32_t)(b0 & 0x07U) << 18) | ((uint32_t)(p[i + 1] & 0x3FU) << 12) |
           ((uint32_t)(p[i + 2] & 0x3FU) << 6) | (uint32_t)(p[i + 3] & 0x3FU);
      i += 4;
    } else {
      cp = 0xFFFDU;
      i += 1;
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
  s->u16 = buf;
  s->u16_len = ulen;
}

static sp_val sp_str_from_u16(const uint16_t *u, size_t n) {
  char *out = (char *)sp_xmalloc(n * 4 + 1);
  size_t pos = 0;
  size_t i = 0;
  while (i < n) {
    uint32_t w = u[i];
    uint32_t cp;
    if (w >= 0xD800U && w <= 0xDBFFU && i + 1 < n && u[i + 1] >= 0xDC00U && u[i + 1] <= 0xDFFFU) {
      cp = 0x10000U + (((w - 0xD800U) << 10) | (uint32_t)(u[i + 1] - 0xDC00U));
      i += 2;
    } else if (w >= 0xD800U && w <= 0xDFFFU) {
      cp = 0x100000U + w;
      i += 1;
    } else {
      cp = w;
      i += 1;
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
  sp_val res = sp_str_lit(out, pos);
  free(out);
  return res;
}

static sp_str *sp_req_str(sp_val v) {
  if (!sp_has_tag(v, SP_TAG_STR)) sp_raise_err("domain-error", "Expected String");
  return (sp_str *)sp_as_obj(v);
}

sp_val sp_prim_str_append(sp_val a, sp_val b) {
  sp_str *sa = sp_req_str(a);
  sp_str *sb = sp_req_str(b);
  if (sa->len == 0) return b;
  if (sb->len == 0) return a;
  size_t total = sa->len + sb->len;
  sp_str *out = (sp_str *)sp_alloc_obj(SP_TAG_STR, sizeof(sp_str) + total + 1);
  out->len = total;
  memcpy(out->data, sa->data, sa->len);
  memcpy(out->data + sa->len, sb->data, sb->len);
  out->data[total] = '\0';
  out->is_ascii = sa->is_ascii & sb->is_ascii;
  out->u16_len = out->is_ascii ? total : 0;
  return (sp_val)(uintptr_t)out;
}

sp_val sp_prim_str_equal(sp_val a, sp_val b) {
  return SP_BOOL(sp_str_eq_raw(sp_req_str(a), sp_req_str(b)));
}

static int sp_str_cmp_u16(sp_str *a, sp_str *b) {
  if (a->is_ascii && b->is_ascii) {
    size_t mn = a->len < b->len ? a->len : b->len;
    int c = mn > 0 ? memcmp(a->data, b->data, mn) : 0;
    if (c != 0) return c;
    return (a->len < b->len) ? -1 : ((a->len > b->len) ? 1 : 0);
  }
  sp_str_ensure_u16(a);
  sp_str_ensure_u16(b);
  size_t mn = a->u16_len < b->u16_len ? a->u16_len : b->u16_len;
  for (size_t i = 0; i < mn; i++) {
    if (a->u16[i] != b->u16[i]) return (a->u16[i] < b->u16[i]) ? -1 : 1;
  }
  return (a->u16_len < b->u16_len) ? -1 : ((a->u16_len > b->u16_len) ? 1 : 0);
}

sp_val sp_prim_str_lt(sp_val a, sp_val b) { return SP_BOOL(sp_str_cmp_u16(sp_req_str(a), sp_req_str(b)) < 0); }
sp_val sp_prim_str_le(sp_val a, sp_val b) { return SP_BOOL(sp_str_cmp_u16(sp_req_str(a), sp_req_str(b)) <= 0); }
sp_val sp_prim_str_gt(sp_val a, sp_val b) { return SP_BOOL(sp_str_cmp_u16(sp_req_str(a), sp_req_str(b)) > 0); }
sp_val sp_prim_str_ge(sp_val a, sp_val b) { return SP_BOOL(sp_str_cmp_u16(sp_req_str(a), sp_req_str(b)) >= 0); }

sp_val sp_prim_str_length(sp_val s) {
  sp_str *ss = sp_req_str(s);
  if (ss->is_ascii) return SP_FIX((int64_t)ss->len);
  sp_str_ensure_u16(ss);
  return SP_FIX((int64_t)ss->u16_len);
}

sp_val sp_prim_str_repeat(sp_val s, sp_val n) {
  sp_str *ss = sp_req_str(s);
  if (!SP_IS_TRUE(sp_prim_num_is_integer(n))) sp_raise_err("domain-error", "string-repeat: expected an integer (NumInteger)");
  int64_t cnt = sp_num_to_exact_i64(n, "string-repeat");
  if (cnt < 0 || cnt > 10000000) sp_raise_err("domain-error", "string-repeat: count cannot be negative (NumNonNegative)");
  if (cnt == 0 || ss->len == 0) return sp_str_lit("", 0);
  if (cnt == 1) return s;
  size_t total = ss->len * (size_t)cnt;
  sp_str *out = (sp_str *)sp_alloc_obj(SP_TAG_STR, sizeof(sp_str) + total + 1);
  out->len = total;
  for (int64_t i = 0; i < cnt; i++) {
    memcpy(out->data + (size_t)i * ss->len, ss->data, ss->len);
  }
  out->data[total] = '\0';
  out->is_ascii = ss->is_ascii;
  out->u16_len = out->is_ascii ? total : 0;
  return (sp_val)(uintptr_t)out;
}

sp_val sp_prim_str_substring(sp_val s, sp_val lo, sp_val hi) {
  sp_str *ss = sp_req_str(s);
  if (!SP_IS_TRUE(sp_prim_num_is_integer(lo)) || !SP_IS_TRUE(sp_prim_num_is_integer(hi))) {
    sp_raise_err("domain-error", "string-substring: expected an integer (NumInteger)");
  }
  int64_t l = sp_num_to_exact_i64(lo, "string-substring");
  int64_t h = sp_num_to_exact_i64(hi, "string-substring");
  if (ss->is_ascii) {
    if (l < 0 || h < l || (size_t)h > ss->len) sp_raise_err("index-out-of-bounds", "string-substring out of bounds");
    return sp_str_lit(ss->data + l, (size_t)(h - l));
  }
  sp_str_ensure_u16(ss);
  if (l < 0 || h < l || (size_t)h > ss->u16_len) sp_raise_err("index-out-of-bounds", "string-substring out of bounds");
  return sp_str_from_u16(ss->u16 + l, (size_t)(h - l));
}

sp_val sp_prim_str_char_at(sp_val s, sp_val idx) {
  sp_str *ss = sp_req_str(s);
  if (!SP_IS_TRUE(sp_prim_num_is_integer(idx))) sp_raise_err("domain-error", "string-char-at: expected an integer (NumInteger)");
  int64_t i = sp_num_to_exact_i64(idx, "string-char-at");
  if (ss->is_ascii) {
    if (i < 0 || (size_t)i >= ss->len) sp_raise_err("index-out-of-bounds", "string-char-at out of bounds");
    return sp_str_lit(ss->data + i, 1);
  }
  sp_str_ensure_u16(ss);
  if (i < 0 || (size_t)i >= ss->u16_len) sp_raise_err("index-out-of-bounds", "string-char-at out of bounds");
  return sp_str_from_u16(ss->u16 + i, 1);
}

static int64_t sp_u16_index_of(sp_str *hay, sp_str *needle) {
  if (needle->len == 0) return 0;
  if (hay->is_ascii && needle->is_ascii) {
    if (needle->len > hay->len) return -1;
    for (size_t i = 0; i + needle->len <= hay->len; i++) {
      if (hay->data[i] == needle->data[0] && memcmp(hay->data + i, needle->data, needle->len) == 0) {
        return (int64_t)i;
      }
    }
    return -1;
  }
  sp_str_ensure_u16(hay);
  sp_str_ensure_u16(needle);
  if (needle->u16_len > hay->u16_len) return -1;
  for (size_t i = 0; i + needle->u16_len <= hay->u16_len; i++) {
    if (memcmp(hay->u16 + i, needle->u16, needle->u16_len * sizeof(uint16_t)) == 0) {
      return (int64_t)i;
    }
  }
  return -1;
}

sp_val sp_prim_str_contains(sp_val s, sp_val needle) {
  return SP_BOOL(sp_u16_index_of(sp_req_str(s), sp_req_str(needle)) >= 0);
}

sp_val sp_prim_str_starts_with(sp_val s, sp_val pref) {
  sp_str *ss = sp_req_str(s);
  sp_str *pp = sp_req_str(pref);
  if (pp->len == 0) return SP_TRUE;
  if (ss->is_ascii && pp->is_ascii) {
    return SP_BOOL(pp->len <= ss->len && memcmp(ss->data, pp->data, pp->len) == 0);
  }
  sp_str_ensure_u16(ss);
  sp_str_ensure_u16(pp);
  return SP_BOOL(pp->u16_len <= ss->u16_len && memcmp(ss->u16, pp->u16, pp->u16_len * sizeof(uint16_t)) == 0);
}

sp_val sp_prim_str_ends_with(sp_val s, sp_val suf) {
  sp_str *ss = sp_req_str(s);
  sp_str *pp = sp_req_str(suf);
  if (pp->len == 0) return SP_TRUE;
  if (ss->is_ascii && pp->is_ascii) {
    return SP_BOOL(pp->len <= ss->len && memcmp(ss->data + (ss->len - pp->len), pp->data, pp->len) == 0);
  }
  sp_str_ensure_u16(ss);
  sp_str_ensure_u16(pp);
  return SP_BOOL(pp->u16_len <= ss->u16_len &&
                 memcmp(ss->u16 + (ss->u16_len - pp->u16_len), pp->u16, pp->u16_len * sizeof(uint16_t)) == 0);
}

sp_val sp_prim_str_index_of(sp_val s, sp_val needle) {
  return SP_FIX(sp_u16_index_of(sp_req_str(s), sp_req_str(needle)));
}

sp_val sp_prim_str_find(sp_val s, sp_val needle) {
  sp_str *ss = sp_req_str(s);
  sp_str *nn = sp_req_str(needle);
  int64_t idx = sp_u16_index_of(ss, nn);
  if (idx < 0) {
    size_t mlen = ss->len + nn->len + 48;
    char *msg = (char *)sp_xmalloc(mlen);
    snprintf(msg, mlen, "string-find: \"%s\" not found in \"%s\"", nn->data, ss->data);
    sp_raise_err("domain-error", msg);
  }
  return SP_FIX(idx);
}

sp_val sp_prim_str_replace(sp_val s, sp_val find, sp_val repl) {
  sp_str *ss = sp_req_str(s);
  sp_str *ff = sp_req_str(find);
  sp_str *rr = sp_req_str(repl);
  sp_str_ensure_u16(ss);
  sp_str_ensure_u16(ff);
  sp_str_ensure_u16(rr);
  if (ff->u16_len == 0) {
    if (ss->u16_len == 0) return sp_str_lit("", 0);
    size_t out_cap = ss->u16_len + (ss->u16_len - 1) * rr->u16_len;
    uint16_t *out = (uint16_t *)sp_xmalloc(out_cap * sizeof(uint16_t));
    size_t pos = 0;
    out[pos++] = ss->u16[0];
    for (size_t i = 1; i < ss->u16_len; i++) {
      if (rr->u16_len > 0) {
        memcpy(out + pos, rr->u16, rr->u16_len * sizeof(uint16_t));
        pos += rr->u16_len;
      }
      out[pos++] = ss->u16[i];
    }
    sp_val res = sp_str_from_u16(out, pos);
    free(out);
    return res;
  }
  size_t cap = ss->u16_len + 16;
  uint16_t *out = (uint16_t *)sp_xmalloc(cap * sizeof(uint16_t));
  size_t pos = 0;
  size_t i = 0;
  while (i < ss->u16_len) {
    if (i + ff->u16_len <= ss->u16_len &&
        memcmp(ss->u16 + i, ff->u16, ff->u16_len * sizeof(uint16_t)) == 0) {
      if (pos + rr->u16_len > cap) {
        cap = (pos + rr->u16_len) * 2 + 16;
        out = (uint16_t *)sp_xrealloc(out, cap * sizeof(uint16_t));
      }
      if (rr->u16_len > 0) {
        memcpy(out + pos, rr->u16, rr->u16_len * sizeof(uint16_t));
        pos += rr->u16_len;
      }
      i += ff->u16_len;
    } else {
      if (pos + 1 > cap) {
        cap = cap * 2 + 16;
        out = (uint16_t *)sp_xrealloc(out, cap * sizeof(uint16_t));
      }
      out[pos++] = ss->u16[i++];
    }
  }
  sp_val res = sp_str_from_u16(out, pos);
  free(out);
  return res;
}

sp_val sp_prim_str_to_upper(sp_val s) {
  sp_str *ss = sp_req_str(s);
  if (ss->is_ascii) {
    sp_str *out = (sp_str *)sp_alloc_obj(SP_TAG_STR, sizeof(sp_str) + ss->len + 1);
    out->len = ss->len;
    for (size_t i = 0; i < ss->len; i++) {
      char c = ss->data[i];
      out->data[i] = (c >= 'a' && c <= 'z') ? (char)(c - 32) : c;
    }
    out->data[ss->len] = '\0';
    out->is_ascii = 1;
    out->u16_len = ss->len;
    return (sp_val)(uintptr_t)out;
  }
  gchar *up = g_utf8_strup(ss->data, (gssize)ss->len);
  sp_val res = sp_str_cstr(up);
  g_free(up);
  return res;
}

sp_val sp_prim_str_to_lower(sp_val s) {
  sp_str *ss = sp_req_str(s);
  if (ss->is_ascii) {
    sp_str *out = (sp_str *)sp_alloc_obj(SP_TAG_STR, sizeof(sp_str) + ss->len + 1);
    out->len = ss->len;
    for (size_t i = 0; i < ss->len; i++) {
      char c = ss->data[i];
      out->data[i] = (c >= 'A' && c <= 'Z') ? (char)(c + 32) : c;
    }
    out->data[ss->len] = '\0';
    out->is_ascii = 1;
    out->u16_len = ss->len;
    return (sp_val)(uintptr_t)out;
  }
  gchar *lo = g_utf8_strdown(ss->data, (gssize)ss->len);
  sp_val res = sp_str_cstr(lo);
  g_free(lo);
  return res;
}

static void sp_trim_ws(const char *s, size_t len, size_t *out_lo, size_t *out_hi) {
  size_t lo = 0, hi = len;
  while (lo < hi && isspace((unsigned char)s[lo])) lo++;
  while (hi > lo && isspace((unsigned char)s[hi - 1])) hi--;
  *out_lo = lo;
  *out_hi = hi;
}

sp_val sp_prim_str_is_number(sp_val s) {
  sp_str *ss = sp_req_str(s);
  size_t lo, hi;
  sp_trim_ws(ss->data, ss->len, &lo, &hi);
  if (lo >= hi) return SP_FALSE;
  sp_val dummy = 0;
  return SP_BOOL(sp_parse_pyret_num_str(ss->data + lo, hi - lo, &dummy) == 1);
}

sp_val sp_prim_str_parse_num(sp_val s) {
  sp_str *ss = sp_req_str(s);
  size_t lo, hi;
  sp_trim_ws(ss->data, ss->len, &lo, &hi);
  sp_val out = 0;
  if (lo >= hi || sp_parse_pyret_num_str(ss->data + lo, hi - lo, &out) != 1) {
    sp_raise_err("domain-error", "string-to-number: invalid number string");
  }
  return out;
}

sp_val sp_prim_str_to_code_point(sp_val s) {
  sp_str *ss = sp_req_str(s);
  if (ss->is_ascii) {
    if (ss->len != 1) sp_raise_err("domain-error", "string-to-code-point: expected string of length exactly one");
    return SP_FIX((unsigned char)ss->data[0]);
  }
  sp_str_ensure_u16(ss);
  if (ss->u16_len != 1) sp_raise_err("domain-error", "string-to-code-point: expected string of length exactly one");
  return SP_FIX((int64_t)ss->u16[0]);
}

sp_val sp_prim_str_from_code_point(sp_val n) {
  if (!SP_IS_TRUE(sp_prim_num_is_integer(n)) || SP_IS_TRUE(sp_num_lt(n, SP_FIX(0)))) {
    sp_raise_err("domain-error", "string-from-code-point: expected a Natural Number (NumInteger, NumNonNegative)");
  }
  if (SP_IS_TRUE(sp_num_gt(n, SP_FIX(65535)))) {
    sp_raise_err("domain-error", "string-from-code-point: Invalid code point");
  }
  uint16_t u = (uint16_t)sp_num_to_exact_i64(n, "string-from-code-point");
  return sp_str_from_u16(&u, 1);
}

sp_closure *sp_alloc_closure(void *code, int32_t arity, int32_t env_len, const char *name) {
  sp_closure *c = (sp_closure *)sp_alloc_obj(
    SP_TAG_CLOSURE,
    sizeof(sp_closure) + (size_t)(env_len > 0 ? env_len : 0) * sizeof(sp_val)
  );
  c->code = code;
  c->arity = arity;
  c->env_len = env_len;
  c->name = name;
  return c;
}

sp_val sp_mk_closure(void *code, int32_t arity, int32_t env_len, const char *name, const sp_val *env) {
  sp_closure *c = sp_alloc_closure(code, arity, env_len, name);
  if (env_len > 0 && env) {
    memcpy(c->env, env, (size_t)env_len * sizeof(sp_val));
  }
  return (sp_val)(uintptr_t)c;
}

sp_meth *sp_alloc_meth(void *code, int32_t arity, int32_t env_len) {
  sp_meth *m = (sp_meth *)sp_alloc_obj(
    SP_TAG_METH,
    sizeof(sp_meth) + (size_t)(env_len > 0 ? env_len : 0) * sizeof(sp_val)
  );
  m->code = code;
  m->arity = arity;
  m->env_len = env_len;
  return m;
}

sp_val sp_mk_meth(void *code, int32_t arity, int32_t env_len, const sp_val *env) {
  sp_meth *m = sp_alloc_meth(code, arity, env_len);
  if (env_len > 0 && env) {
    memcpy(m->env, env, (size_t)env_len * sizeof(sp_val));
  }
  return (sp_val)(uintptr_t)m;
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
  sp_val *buf = (sp_val *)sp_xmalloc((size_t)(ar + 1) * sizeof(sp_val));
  if (ar > 0) memcpy(buf, argv, (size_t)ar * sizeof(sp_val));
  buf[ar] = w->env[1];
  sp_val res = ((sp_fnN)m->code)((sp_closure *)m, buf);
  free(buf);
  return res;
}

sp_val sp_bind_meth(sp_meth *m, sp_val self_val) {
  void *tramp = NULL;
  switch (m->arity) {
    case 0: tramp = (void *)sp_bound_meth_0; break;
    case 1: tramp = (void *)sp_bound_meth_1; break;
    case 2: tramp = (void *)sp_bound_meth_2; break;
    case 3: tramp = (void *)sp_bound_meth_3; break;
    case 4: tramp = (void *)sp_bound_meth_4; break;
    case 5: tramp = (void *)sp_bound_meth_5; break;
    case 6: tramp = (void *)sp_bound_meth_6; break;
    default: tramp = (void *)sp_bound_meth_N; break;
  }
  sp_val env[2] = {(sp_val)(uintptr_t)m, self_val};
  return sp_mk_closure(tramp, m->arity, 2, NULL, env);
}

sp_val sp_apply(sp_val fn_val, int32_t argc, const sp_val *argv) {
  if (!sp_has_tag(fn_val, SP_TAG_CLOSURE)) {
    sp_raise_err("domain-error", "Application of non-function");
  }
  sp_closure *c = (sp_closure *)sp_as_obj(fn_val);
  if (c->arity != argc) {
    sp_raise_err("domain-error", "Function arity mismatch");
  }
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

sp_val sp_get_singleton(int32_t adt_id, int32_t var_idx) {
  return g_singletons[adt_id][var_idx];
}

sp_val sp_mk_adt(int32_t adt_id, int32_t var_idx, int32_t nargs, const sp_val *args) {
  sp_adt *a = (sp_adt *)sp_alloc_obj(SP_TAG_ADT, sizeof(sp_adt) + (size_t)nargs * sizeof(sp_val));
  a->adt_id = adt_id;
  a->var_idx = var_idx;
  a->var_name = (adt_id >= 0 && adt_id < g_num_adts && var_idx >= 0 && var_idx < g_adts[adt_id].nvariants)
                  ? g_adts[adt_id].variants[var_idx].name
                  : "variant";
  a->is_singleton = 0;
  a->nargs = nargs;
  a->cached_raster = 0;
  if (nargs > 0 && args) {
    memcpy(a->fields, args, (size_t)nargs * sizeof(sp_val));
  }
  return (sp_val)(uintptr_t)a;
}

sp_val sp_mk_adt1(int32_t adt_id, int32_t var_idx, sp_val a0) {
  sp_val args[1] = {a0};
  return sp_mk_adt(adt_id, var_idx, 1, args);
}
sp_val sp_mk_adt2(int32_t adt_id, int32_t var_idx, sp_val a0, sp_val a1) {
  sp_val args[2] = {a0, a1};
  return sp_mk_adt(adt_id, var_idx, 2, args);
}
sp_val sp_mk_adt3(int32_t adt_id, int32_t var_idx, sp_val a0, sp_val a1, sp_val a2) {
  sp_val args[3] = {a0, a1, a2};
  return sp_mk_adt(adt_id, var_idx, 3, args);
}
sp_val sp_mk_adt4(int32_t adt_id, int32_t var_idx, sp_val a0, sp_val a1, sp_val a2, sp_val a3) {
  sp_val args[4] = {a0, a1, a2, a3};
  return sp_mk_adt(adt_id, var_idx, 4, args);
}

static int32_t sp_find_std_adt(const char *adt_name, const char *first_var) {
  for (int32_t i = 0; i < g_num_adts; i++) {
    if (strcmp(g_adts[i].name, adt_name) == 0 &&
        g_adts[i].nvariants >= 2 &&
        strcmp(g_adts[i].variants[0].name, first_var) == 0) {
      return i;
    }
  }
  sp_raise_err("domain-error", "Standard ADT not registered");
}

bool sp_is_image_adt(sp_val v) {
  if (!sp_has_tag(v, SP_TAG_ADT)) return false;
  if (g_cached_image_adt == -2) {
    g_cached_image_adt = -1;
    for (int32_t i = 0; i < g_num_adts; i++) {
      if (strcmp(g_adts[i].name, "Image") == 0 &&
          g_adts[i].nvariants >= 14 &&
          strcmp(g_adts[i].variants[0].name, "img-empty") == 0) {
        g_cached_image_adt = i;
        break;
      }
    }
  }
  return ((sp_adt *)sp_as_obj(v))->adt_id == g_cached_image_adt;
}

sp_val sp_rt_list_empty(void) {
  if (g_cached_list_adt < 0) g_cached_list_adt = sp_find_std_adt("List", "empty");
  return sp_get_singleton(g_cached_list_adt, 0);
}

sp_val sp_rt_list_link(sp_val first, sp_val rest) {
  if (g_cached_list_adt < 0) g_cached_list_adt = sp_find_std_adt("List", "empty");
  return sp_mk_adt2(g_cached_list_adt, 1, first, rest);
}

sp_val sp_rt_list_from_array(size_t n, const sp_val *items) {
  sp_val acc = sp_rt_list_empty();
  for (size_t i = n; i > 0; i--) {
    acc = sp_rt_list_link(items[i - 1], acc);
  }
  return acc;
}

sp_val sp_rt_option_none(void) {
  if (g_cached_option_adt < 0) g_cached_option_adt = sp_find_std_adt("Option", "none");
  return sp_get_singleton(g_cached_option_adt, 0);
}

sp_val sp_rt_option_some(sp_val v) {
  if (g_cached_option_adt < 0) g_cached_option_adt = sp_find_std_adt("Option", "none");
  return sp_mk_adt1(g_cached_option_adt, 1, v);
}

sp_val sp_mk_tuple(int32_t len, const sp_val *elems) {
  sp_tuple *t = (sp_tuple *)sp_alloc_obj(SP_TAG_TUPLE, sizeof(sp_tuple) + (size_t)len * sizeof(sp_val));
  t->len = len;
  if (len > 0 && elems) memcpy(t->elems, elems, (size_t)len * sizeof(sp_val));
  return (sp_val)(uintptr_t)t;
}

sp_val sp_mk_record(int32_t len, const sp_field_entry *fields) {
  sp_record *r = (sp_record *)sp_alloc_obj(SP_TAG_RECORD, sizeof(sp_record) + (size_t)len * sizeof(sp_field_entry));
  r->len = len;
  for (int32_t i = 0; i < len; i++) {
    r->fields[i].name = sp_xstrdup(fields[i].name);
    r->fields[i].val = fields[i].val;
  }
  return (sp_val)(uintptr_t)r;
}

bool sp_record_lookup(sp_val obj, const char *field, sp_val *out_val) {
  if (!sp_has_tag(obj, SP_TAG_RECORD)) return false;
  sp_record *r = (sp_record *)sp_as_obj(obj);
  for (int32_t i = 0; i < r->len; i++) {
    if (strcmp(r->fields[i].name, field) == 0) {
      if (out_val) *out_val = r->fields[i].val;
      return true;
    }
  }
  return false;
}

sp_val sp_get_field(sp_val obj, const char *field) {
  if (!sp_has_tag(obj, SP_TAG_RECORD)) {
    sp_raise_err("field-not-found", "Field lookup on non-record");
  }
  sp_record *r = (sp_record *)sp_as_obj(obj);
  for (int32_t i = 0; i < r->len; i++) {
    if (strcmp(r->fields[i].name, field) == 0) {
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
    if (strcmp(k, list[i]) == 0) return true;
  }
  return false;
}

sp_val sp_rec_extend(sp_val base, int32_t nupdates, const sp_field_entry *updates, int32_t nlate, const char *const *late_meths) {
  if (!sp_has_tag(base, SP_TAG_RECORD)) {
    sp_raise_err("domain-error", "Record extension requires a record");
  }
  for (int32_t i = 0; i < nupdates; i++) {
    for (int32_t j = 0; j < i; j++) {
      if (strcmp(updates[i].name, updates[j].name) == 0) {
        sp_raise_err("domain-error", "Duplicate field in record extension");
      }
    }
  }
  sp_record *br = (sp_record *)sp_as_obj(base);
  sp_field_entry *tmp = (sp_field_entry *)sp_xmalloc((size_t)(br->len + nupdates) * sizeof(sp_field_entry));
  int32_t out_n = 0;
  for (int32_t i = 0; i < br->len; i++) {
    const char *bk = br->fields[i].name;
    int32_t upd_idx = -1;
    for (int32_t u = 0; u < nupdates; u++) {
      if (strcmp(updates[u].name, bk) == 0) {
        upd_idx = u;
        break;
      }
    }
    tmp[out_n].name = bk;
    if (upd_idx >= 0) {
      tmp[out_n].val = updates[upd_idx].val;
    } else {
      sp_val orig = br->fields[i].val;
      if (sp_cstr_in_list(bk, nlate, late_meths)) {
        tmp[out_n].val = orig;
      } else {
        tmp[out_n].val = sp_has_tag(orig, SP_TAG_METH) ? sp_bind_meth((sp_meth *)sp_as_obj(orig), base) : orig;
      }
    }
    out_n++;
  }
  for (int32_t u = 0; u < nupdates; u++) {
    bool existed = false;
    for (int32_t i = 0; i < br->len; i++) {
      if (strcmp(br->fields[i].name, updates[u].name) == 0) {
        existed = true;
        break;
      }
    }
    if (!existed) {
      tmp[out_n].name = updates[u].name;
      tmp[out_n].val = updates[u].val;
      out_n++;
    }
  }
  sp_val res = sp_mk_record(out_n, tmp);
  free(tmp);
  return res;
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
  rw->ncols = ncols;
  rw->cols = (sp_val *)sp_xmalloc((size_t)(ncols > 0 ? ncols : 1) * sizeof(sp_val));
  rw->vals = (sp_val *)sp_xmalloc((size_t)(ncols > 0 ? ncols : 1) * sizeof(sp_val));
  if (ncols > 0) {
    memcpy(rw->cols, cols, (size_t)ncols * sizeof(sp_val));
    memcpy(rw->vals, vals, (size_t)ncols * sizeof(sp_val));
  }
  return rw;
}

sp_val sp_mk_row(int32_t ncols, const sp_field_entry *fields) {
  sp_val *cols = (sp_val *)sp_xmalloc((size_t)(ncols > 0 ? ncols : 1) * sizeof(sp_val));
  sp_val *vals = (sp_val *)sp_xmalloc((size_t)(ncols > 0 ? ncols : 1) * sizeof(sp_val));
  for (int32_t i = 0; i < ncols; i++) {
    cols[i] = sp_str_cstr(fields[i].name);
    vals[i] = fields[i].val;
  }
  sp_row *rw = sp_alloc_row_raw(ncols, cols, vals);
  free(cols);
  free(vals);
  return (sp_val)(uintptr_t)rw;
}

sp_val sp_mk_row1(sp_val col, sp_val val) {
  sp_req_str(col);
  sp_row *rw = sp_alloc_row_raw(1, &col, &val);
  return (sp_val)(uintptr_t)rw;
}

static sp_row *sp_req_row(sp_val v) {
  if (!sp_has_tag(v, SP_TAG_ROW)) sp_raise_err("domain-error", "Expected Row");
  return (sp_row *)sp_as_obj(v);
}

sp_val sp_row_get(sp_val row, sp_val col) {
  sp_row *rw = sp_req_row(row);
  sp_str *cs = sp_req_str(col);
  for (int32_t i = 0; i < rw->ncols; i++) {
    if (sp_str_eq_raw(sp_req_str(rw->cols[i]), cs)) return rw->vals[i];
  }
  sp_raise_err("field-not-found", cs->data);
}

sp_val sp_row_has(sp_val row, sp_val col) {
  sp_row *rw = sp_req_row(row);
  sp_str *cs = sp_req_str(col);
  for (int32_t i = 0; i < rw->ncols; i++) {
    if (sp_str_eq_raw(sp_req_str(rw->cols[i]), cs)) return SP_TRUE;
  }
  return SP_FALSE;
}

sp_val sp_row_col_count(sp_val row) {
  return SP_FIX(sp_req_row(row)->ncols);
}

sp_val sp_row_col_name_n(sp_val row, sp_val idx) {
  sp_row *rw = sp_req_row(row);
  if (!SP_IS_TRUE(sp_prim_num_is_integer(idx))) sp_raise_err("domain-error", "Row column index must be integer");
  int64_t i = sp_num_to_exact_i64(idx, "row-col-name-n");
  if (i < 0 || i >= rw->ncols) sp_raise_err("index-out-of-bounds", "Row column index out of bounds");
  return rw->cols[i];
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
  t->ncols = ncols;
  t->nrows = nrows;
  t->cols = (sp_val *)sp_xmalloc((size_t)(ncols > 0 ? ncols : 1) * sizeof(sp_val));
  if (ncols > 0) memcpy(t->cols, cols, (size_t)ncols * sizeof(sp_val));
  t->rows = (sp_val **)sp_xmalloc((size_t)(nrows > 0 ? nrows : 1) * sizeof(sp_val *));
  return t;
}

static sp_table *sp_req_table(sp_val v) {
  if (!sp_has_tag(v, SP_TAG_TABLE)) sp_raise_err("domain-error", "Expected Table");
  return (sp_table *)sp_as_obj(v);
}

static int32_t sp_table_find_col(sp_table *t, sp_str *col) {
  for (int32_t i = 0; i < t->ncols; i++) {
    if (sp_str_eq_raw(sp_req_str(t->cols[i]), col)) return i;
  }
  return -1;
}

sp_val sp_mk_table(int32_t ncols, const char *const *cols, int32_t nrows, const sp_val *flat_cells) {
  sp_val *col_vals = (sp_val *)sp_xmalloc((size_t)(ncols > 0 ? ncols : 1) * sizeof(sp_val));
  for (int32_t c = 0; c < ncols; c++) col_vals[c] = sp_str_cstr(cols[c]);
  sp_table *t = sp_alloc_table_raw(ncols, col_vals, nrows);
  free(col_vals);
  for (int32_t r = 0; r < nrows; r++) {
    t->rows[r] = (sp_val *)sp_xmalloc((size_t)(ncols > 0 ? ncols : 1) * sizeof(sp_val));
    if (ncols > 0 && flat_cells) {
      memcpy(t->rows[r], flat_cells + (size_t)r * (size_t)ncols, (size_t)ncols * sizeof(sp_val));
    }
  }
  return (sp_val)(uintptr_t)t;
}

sp_val sp_table_empty1(sp_val col) {
  sp_req_str(col);
  return (sp_val)(uintptr_t)sp_alloc_table_raw(1, &col, 0);
}

sp_val sp_table_empty_from_row(sp_val row) {
  sp_row *rw = sp_req_row(row);
  return (sp_val)(uintptr_t)sp_alloc_table_raw(rw->ncols, rw->cols, 0);
}

sp_val sp_table_len(sp_val tbl) { return SP_FIX(sp_req_table(tbl)->nrows); }
sp_val sp_table_col_count(sp_val tbl) { return SP_FIX(sp_req_table(tbl)->ncols); }

sp_val sp_table_col_name_n(sp_val tbl, sp_val idx) {
  sp_table *t = sp_req_table(tbl);
  if (!SP_IS_TRUE(sp_prim_num_is_integer(idx))) sp_raise_err("domain-error", "Table column index must be integer");
  int64_t c = sp_num_to_exact_i64(idx, "table-col-name-n");
  if (c < 0 || c >= t->ncols) sp_raise_err("index-out-of-bounds", "Table column index out of bounds");
  return t->cols[c];
}

sp_val sp_table_row_n(sp_val tbl, sp_val idx) {
  sp_table *t = sp_req_table(tbl);
  if (!SP_IS_TRUE(sp_prim_num_is_integer(idx))) sp_raise_err("domain-error", "Table row index must be integer");
  int64_t r = sp_num_to_exact_i64(idx, "table-row-n");
  if (r < 0 || r >= t->nrows) sp_raise_err("index-out-of-bounds", "Table row index out of bounds");
  return (sp_val)(uintptr_t)sp_alloc_row_raw(t->ncols, t->cols, t->rows[r]);
}

sp_val sp_table_cell(sp_val tbl, sp_val row_idx, sp_val col) {
  sp_table *t = sp_req_table(tbl);
  if (!SP_IS_TRUE(sp_prim_num_is_integer(row_idx))) sp_raise_err("domain-error", "Table row index must be integer");
  int64_t r = sp_num_to_exact_i64(row_idx, "table-cell");
  if (r < 0 || r >= t->nrows) sp_raise_err("index-out-of-bounds", "Table row index out of bounds");
  int32_t c = sp_table_find_col(t, sp_req_str(col));
  if (c < 0) sp_raise_err("field-not-found", "Table column not found");
  return t->rows[r][c];
}

sp_val sp_table_cell_index(sp_val tbl, sp_val row_idx, sp_val col_idx) {
  sp_table *t = sp_req_table(tbl);
  if (!SP_IS_TRUE(sp_prim_num_is_integer(row_idx)) || !SP_IS_TRUE(sp_prim_num_is_integer(col_idx))) {
    sp_raise_err("domain-error", "Table cell indices must be integers");
  }
  int64_t r = sp_num_to_exact_i64(row_idx, "table-cell-index");
  int64_t c = sp_num_to_exact_i64(col_idx, "table-cell-index");
  if (r < 0 || r >= t->nrows || c < 0 || c >= t->ncols) {
    sp_raise_err("index-out-of-bounds", "Table cell index out of bounds");
  }
  return t->rows[r][c];
}

sp_val sp_table_row(sp_val tbl, int32_t nargs, const sp_val *args) {
  sp_table *t = sp_req_table(tbl);
  if (nargs != t->ncols) sp_raise_err("domain-error", "Table.row arity mismatch");
  return (sp_val)(uintptr_t)sp_alloc_row_raw(t->ncols, t->cols, args);
}

sp_val sp_table_empty(sp_val tbl) {
  sp_table *t = sp_req_table(tbl);
  return (sp_val)(uintptr_t)sp_alloc_table_raw(t->ncols, t->cols, 0);
}

sp_val sp_table_add_row(sp_val tbl, sp_val row) {
  sp_table *t = sp_req_table(tbl);
  sp_row *rw = sp_req_row(row);
  if (rw->ncols != t->ncols) sp_raise_err("domain-error", "table-add-row: column count mismatch");
  for (int32_t c = 0; c < t->ncols; c++) {
    if (!sp_str_eq_raw(sp_req_str(t->cols[c]), sp_req_str(rw->cols[c]))) {
      sp_raise_err("domain-error", "table-add-row: row-name / column order mismatch");
    }
  }
  sp_val *new_row = (sp_val *)sp_xmalloc((size_t)(t->ncols > 0 ? t->ncols : 1) * sizeof(sp_val));
  if (t->ncols > 0) memcpy(new_row, rw->vals, (size_t)t->ncols * sizeof(sp_val));
  sp_table *out = sp_alloc_table_raw(t->ncols, t->cols, t->nrows + 1);
  for (int32_t r = 0; r < t->nrows; r++) {
    out->rows[r] = (sp_val *)sp_xmalloc((size_t)(t->ncols > 0 ? t->ncols : 1) * sizeof(sp_val));
    if (t->ncols > 0) memcpy(out->rows[r], t->rows[r], (size_t)t->ncols * sizeof(sp_val));
  }
  out->rows[t->nrows] = new_row;
  return (sp_val)(uintptr_t)out;
}

sp_val sp_table_stack(sp_val t1_val, sp_val t2_val) {
  sp_table *t1 = sp_req_table(t1_val);
  sp_table *t2 = sp_req_table(t2_val);
  if (t1->ncols != t2->ncols) sp_raise_err("domain-error", "table-stack column count mismatch");
  int32_t *perm = (int32_t *)sp_xmalloc((size_t)(t1->ncols > 0 ? t1->ncols : 1) * sizeof(int32_t));
  for (int32_t c = 0; c < t1->ncols; c++) {
    int32_t idx = sp_table_find_col(t2, sp_req_str(t1->cols[c]));
    if (idx < 0) {
      free(perm);
      sp_raise_err("field-not-found", "table-stack missing column");
    }
    perm[c] = idx;
  }
  sp_table *out = sp_alloc_table_raw(t1->ncols, t1->cols, t1->nrows + t2->nrows);
  for (int32_t r = 0; r < t1->nrows; r++) {
    out->rows[r] = (sp_val *)sp_xmalloc((size_t)(t1->ncols > 0 ? t1->ncols : 1) * sizeof(sp_val));
    if (t1->ncols > 0) memcpy(out->rows[r], t1->rows[r], (size_t)t1->ncols * sizeof(sp_val));
  }
  for (int32_t r = 0; r < t2->nrows; r++) {
    out->rows[t1->nrows + r] = (sp_val *)sp_xmalloc((size_t)(t1->ncols > 0 ? t1->ncols : 1) * sizeof(sp_val));
    for (int32_t c = 0; c < t1->ncols; c++) {
      out->rows[t1->nrows + r][c] = t2->rows[r][perm[c]];
    }
  }
  free(perm);
  return (sp_val)(uintptr_t)out;
}

sp_val sp_table_hconcat(sp_val t1_val, sp_val t2_val) {
  sp_table *t1 = sp_req_table(t1_val);
  sp_table *t2 = sp_req_table(t2_val);
  if (t1->nrows != t2->nrows) sp_raise_err("domain-error", "table-hconcat row count mismatch");
  int32_t total_cols = t1->ncols + t2->ncols;
  sp_val *cols = (sp_val *)sp_xmalloc((size_t)(total_cols > 0 ? total_cols : 1) * sizeof(sp_val));
  if (t1->ncols > 0) memcpy(cols, t1->cols, (size_t)t1->ncols * sizeof(sp_val));
  if (t2->ncols > 0) memcpy(cols + t1->ncols, t2->cols, (size_t)t2->ncols * sizeof(sp_val));
  sp_table *out = sp_alloc_table_raw(total_cols, cols, t1->nrows);
  free(cols);
  for (int32_t r = 0; r < t1->nrows; r++) {
    out->rows[r] = (sp_val *)sp_xmalloc((size_t)(total_cols > 0 ? total_cols : 1) * sizeof(sp_val));
    if (t1->ncols > 0) memcpy(out->rows[r], t1->rows[r], (size_t)t1->ncols * sizeof(sp_val));
    if (t2->ncols > 0) memcpy(out->rows[r] + t1->ncols, t2->rows[r], (size_t)t2->ncols * sizeof(sp_val));
  }
  return (sp_val)(uintptr_t)out;
}

sp_val sp_table_replace_col(sp_val tbl, sp_val col, sp_val vals_tbl) {
  sp_table *t = sp_req_table(tbl);
  sp_table *vt = sp_req_table(vals_tbl);
  int32_t cidx = sp_table_find_col(t, sp_req_str(col));
  if (cidx < 0) sp_raise_err("field-not-found", "table-replace-col column not found");
  if (vt->ncols != 1 || vt->nrows != t->nrows) sp_raise_err("domain-error", "table-replace-col shape mismatch");
  sp_table *out = sp_alloc_table_raw(t->ncols, t->cols, t->nrows);
  for (int32_t r = 0; r < t->nrows; r++) {
    out->rows[r] = (sp_val *)sp_xmalloc((size_t)t->ncols * sizeof(sp_val));
    memcpy(out->rows[r], t->rows[r], (size_t)t->ncols * sizeof(sp_val));
    out->rows[r][cidx] = vt->rows[r][0];
  }
  return (sp_val)(uintptr_t)out;
}

sp_val sp_table_drop(sp_val tbl, sp_val col) {
  sp_table *t = sp_req_table(tbl);
  int32_t cidx = sp_table_find_col(t, sp_req_str(col));
  if (cidx < 0) sp_raise_err("field-not-found", "table-drop column not found");
  int32_t nc = t->ncols - 1;
  sp_val *cols = (sp_val *)sp_xmalloc((size_t)(nc > 0 ? nc : 1) * sizeof(sp_val));
  for (int32_t c = 0, dst = 0; c < t->ncols; c++) {
    if (c != cidx) cols[dst++] = t->cols[c];
  }
  sp_table *out = sp_alloc_table_raw(nc, cols, t->nrows);
  free(cols);
  for (int32_t r = 0; r < t->nrows; r++) {
    out->rows[r] = (sp_val *)sp_xmalloc((size_t)(nc > 0 ? nc : 1) * sizeof(sp_val));
    for (int32_t c = 0, dst = 0; c < t->ncols; c++) {
      if (c != cidx) out->rows[r][dst++] = t->rows[r][c];
    }
  }
  return (sp_val)(uintptr_t)out;
}

sp_val sp_table_rename(sp_val tbl, sp_val old_col, sp_val new_col) {
  sp_table *t = sp_req_table(tbl);
  int32_t cidx = sp_table_find_col(t, sp_req_str(old_col));
  if (cidx < 0) sp_raise_err("field-not-found", "table-rename column not found");
  if (sp_table_find_col(t, sp_req_str(new_col)) >= 0) {
    sp_raise_err("domain-error", "table-rename: target column already exists");
  }
  sp_val *cols = (sp_val *)sp_xmalloc((size_t)(t->ncols > 0 ? t->ncols : 1) * sizeof(sp_val));
  if (t->ncols > 0) memcpy(cols, t->cols, (size_t)t->ncols * sizeof(sp_val));
  cols[cidx] = new_col;
  sp_table *out = sp_alloc_table_raw(t->ncols, cols, t->nrows);
  free(cols);
  for (int32_t r = 0; r < t->nrows; r++) {
    out->rows[r] = (sp_val *)sp_xmalloc((size_t)(t->ncols > 0 ? t->ncols : 1) * sizeof(sp_val));
    if (t->ncols > 0) memcpy(out->rows[r], t->rows[r], (size_t)t->ncols * sizeof(sp_val));
  }
  return (sp_val)(uintptr_t)out;
}

sp_val sp_table_select(sp_val tbl, int32_t ncols, const sp_val *cols) {
  sp_table *t = sp_req_table(tbl);
  int32_t *idxs = (int32_t *)sp_xmalloc((size_t)(ncols > 0 ? ncols : 1) * sizeof(int32_t));
  for (int32_t i = 0; i < ncols; i++) {
    int32_t idx = sp_table_find_col(t, sp_req_str(cols[i]));
    if (idx < 0) {
      free(idxs);
      sp_raise_err("field-not-found", "table-select column not found");
    }
    idxs[i] = idx;
  }
  sp_table *out = sp_alloc_table_raw(ncols, cols, t->nrows);
  for (int32_t r = 0; r < t->nrows; r++) {
    out->rows[r] = (sp_val *)sp_xmalloc((size_t)(ncols > 0 ? ncols : 1) * sizeof(sp_val));
    for (int32_t c = 0; c < ncols; c++) {
      out->rows[r][c] = t->rows[r][idxs[c]];
    }
  }
  free(idxs);
  return (sp_val)(uintptr_t)out;
}

static bool sp_is_special_store_init(sp_val init) {
  if (sp_has_tag(init, SP_TAG_TUPLE)) {
    sp_tuple *t = (sp_tuple *)sp_as_obj(init);
    if (t->len >= 1 && sp_has_tag(t->elems[0], SP_TAG_STR)) {
      sp_str *s = (sp_str *)sp_as_obj(t->elems[0]);
      return s->len >= 8 && memcmp(s->data, "__pyret_", 8) == 0;
    }
  }
  return false;
}

sp_val sp_alloc_ref(sp_val init) {
  uint64_t id = g_next_store_id++;
  sp_ref *r = (sp_ref *)sp_alloc_obj_id(SP_TAG_REF, sizeof(sp_ref), id);
  r->has_val = 1;
  r->val = init;
  if (sp_has_tag(init, SP_TAG_TUPLE)) {
    sp_tuple *t = (sp_tuple *)sp_as_obj(init);
    if (t->len == 1 && sp_cstr_eq_val(t->elems[0], "__pyret_top_outputs_sentinel__")) {
      r->is_top_outputs = 1;
    }
  }
  sp_val rv = (sp_val)(uintptr_t)r;
  if (id < 256 || sp_is_special_store_init(init)) {
    sp_store_push(rv);
  }
  return rv;
}

sp_val sp_alloc_uninit(void) {
  uint64_t id = g_next_store_id++;
  sp_ref *r = (sp_ref *)sp_alloc_obj_id(SP_TAG_REF, sizeof(sp_ref), id);
  r->has_val = 0;
  r->val = SP_UNINIT;
  sp_val rv = (sp_val)(uintptr_t)r;
  if (id < 256) sp_store_push(rv);
  return rv;
}

sp_val sp_deref(sp_val rv) {
  if (!sp_has_tag(rv, SP_TAG_REF)) sp_raise_err("domain-error", "deref: expected Ref");
  sp_ref *r = (sp_ref *)sp_as_obj(rv);
  if (!r->has_val) sp_raise_err("uninitialized", "Attempted to read an uninitialized binding");
  return r->val;
}

sp_val sp_set_ref(sp_val rv, sp_val v) {
  if (!sp_has_tag(rv, SP_TAG_REF)) sp_raise_err("domain-error", "set-ref: expected Ref");
  sp_ref *r = (sp_ref *)sp_as_obj(rv);
  r->has_val = 1;
  r->val = v;
  return SP_NOTHING;
}

sp_val sp_get_store_ref(int32_t loc) {
  if (loc >= 0 && (size_t)loc < g_store_len && sp_has_tag(g_store_cells[loc], SP_TAG_REF)) {
    return g_store_cells[loc];
  }
  sp_raise_err("domain-error", "Invalid store ref location");
}

sp_val sp_mk_raw_array(size_t len, const sp_val *elems) {
  uint64_t id = g_next_store_id++;
  sp_array *a = (sp_array *)sp_alloc_obj_id(SP_TAG_ARRAY, sizeof(sp_array), id);
  a->len = len;
  a->data = (sp_val *)sp_xmalloc((len > 0 ? len : 1) * sizeof(sp_val));
  if (len > 0 && elems) memcpy(a->data, elems, len * sizeof(sp_val));
  sp_val av = (sp_val)(uintptr_t)a;
  if (id < 256) sp_store_push(av);
  return av;
}

sp_val sp_raw_array_of(sp_val init, sp_val count) {
  if (!SP_IS_TRUE(sp_prim_num_is_integer(count))) {
    sp_raise_err("domain-error", "raw-array-of: expected an exact integer count (NumInteger)");
  }
  if (SP_IS_TRUE(sp_num_lt(count, SP_FIX(0)))) {
    sp_raise_err("domain-error", "raw-array-of: count cannot be negative (NumNonNegative)");
  }
  if (SP_IS_TRUE(sp_num_ge(count, SP_FIX(50000000)))) {
    sp_raise_err("domain-error", "raw-array-of: count is larger than maximum array length");
  }
  int64_t n = sp_num_to_exact_i64(count, "raw-array-of");
  uint64_t id = g_next_store_id++;
  sp_array *a = (sp_array *)sp_alloc_obj_id(SP_TAG_ARRAY, sizeof(sp_array), id);
  a->len = (size_t)n;
  a->data = (sp_val *)sp_xmalloc(((size_t)n > 0 ? (size_t)n : 1) * sizeof(sp_val));
  for (int64_t i = 0; i < n; i++) a->data[i] = init;
  sp_val av = (sp_val)(uintptr_t)a;
  if (id < 256) sp_store_push(av);
  return av;
}

sp_val sp_raw_array_get(sp_val arr, sp_val idx) {
  if (!sp_has_tag(arr, SP_TAG_ARRAY)) sp_raise_err("domain-error", "raw-array-get: expected a RawArray");
  if (!SP_IS_TRUE(sp_prim_num_is_integer(idx))) {
    sp_raise_err("domain-error", "raw-array-get: expected an integer (NumInteger)");
  }
  if (SP_IS_TRUE(sp_num_lt(idx, SP_FIX(0)))) {
    sp_raise_err("index-out-of-bounds", "raw-array-get: index cannot be negative (NumNonNegative)");
  }
  sp_array *a = (sp_array *)sp_as_obj(arr);
  if (SP_IS_TRUE(sp_num_ge(idx, SP_FIX((int64_t)a->len)))) {
    sp_raise_err("index-out-of-bounds", "raw-array-get: index too large for array");
  }
  int64_t i = sp_num_to_exact_i64(idx, "raw-array-get");
  return a->data[i];
}

sp_val sp_raw_array_set(sp_val arr, sp_val idx, sp_val val) {
  if (!sp_has_tag(arr, SP_TAG_ARRAY)) sp_raise_err("domain-error", "raw-array-set: expected a RawArray");
  if (!SP_IS_TRUE(sp_prim_num_is_integer(idx))) {
    sp_raise_err("domain-error", "raw-array-set: expected an integer (NumInteger)");
  }
  if (SP_IS_TRUE(sp_num_lt(idx, SP_FIX(0)))) {
    sp_raise_err("index-out-of-bounds", "raw-array-set: index cannot be negative (NumNonNegative)");
  }
  sp_array *a = (sp_array *)sp_as_obj(arr);
  if (SP_IS_TRUE(sp_num_ge(idx, SP_FIX((int64_t)a->len)))) {
    sp_raise_err("index-out-of-bounds", "raw-array-set: index too large for array");
  }
  int64_t i = sp_num_to_exact_i64(idx, "raw-array-set");
  a->data[i] = val;
  return arr;
}

sp_val sp_raw_array_len(sp_val arr) {
  if (!sp_has_tag(arr, SP_TAG_ARRAY)) sp_raise_err("domain-error", "Expected RawArray");
  return SP_FIX((int64_t)((sp_array *)sp_as_obj(arr))->len);
}

sp_val sp_get_store_arr(int32_t loc) {
  if (loc >= 0 && (size_t)loc < g_store_len && sp_has_tag(g_store_cells[loc], SP_TAG_ARRAY)) {
    return g_store_cells[loc];
  }
  sp_raise_err("domain-error", "Invalid store array location");
}

sp_val sp_mk_opaque(const char *type_name, void *ptr) {
  sp_opaque *o = (sp_opaque *)sp_alloc_obj(SP_TAG_OPAQUE, sizeof(sp_opaque));
  o->type_name = type_name;
  o->ptr = ptr;
  return (sp_val)(uintptr_t)o;
}

void *sp_unwrap_opaque(sp_val v, const char *type_name) {
  if (!sp_has_tag(v, SP_TAG_OPAQUE)) sp_raise_err("domain-error", "Expected opaque value");
  sp_opaque *o = (sp_opaque *)sp_as_obj(v);
  if (type_name && strcmp(o->type_name, type_name) != 0) {
    sp_raise_err("domain-error", "Opaque type mismatch");
  }
  return o->ptr;
}

typedef struct {
  char *buf;
  size_t len;
  size_t cap;
} sp_sbuf;

static void sp_sb_init(sp_sbuf *sb) {
  sb->cap = 128;
  sb->len = 0;
  sb->buf = (char *)sp_xmalloc(sb->cap);
  sb->buf[0] = '\0';
}

static void sp_sb_puts_n(sp_sbuf *sb, const char *s, size_t n) {
  if (n == 0) return;
  if (sb->len + n + 1 > sb->cap) {
    while (sb->len + n + 1 > sb->cap) sb->cap *= 2;
    sb->buf = (char *)sp_xrealloc(sb->buf, sb->cap);
  }
  memcpy(sb->buf + sb->len, s, n);
  sb->len += n;
  sb->buf[sb->len] = '\0';
}

static void sp_sb_puts(sp_sbuf *sb, const char *s) {
  if (s) sp_sb_puts_n(sb, s, strlen(s));
}

static void sp_sb_putc(sp_sbuf *sb, char c) {
  sp_sb_puts_n(sb, &c, 1);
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
  sp_sb_putc(sb, '"');
  for (size_t i = 0; i < s->len; i++) {
    unsigned char c = (unsigned char)s->data[i];
    switch (c) {
      case '\\': sp_sb_puts(sb, "\\\\"); break;
      case '"': sp_sb_puts(sb, "\\\""); break;
      case '\n': sp_sb_puts(sb, "\\n"); break;
      case '\r': sp_sb_puts(sb, "\\r"); break;
      case '\t': sp_sb_puts(sb, "\\t"); break;
      default: sp_sb_putc(sb, (char)c); break;
    }
  }
  sp_sb_putc(sb, '"');
}

static size_t sp_unroll_seq(sp_val seq, sp_val **out_items) {
  if (sp_has_tag(seq, SP_TAG_ARRAY)) {
    sp_array *a = (sp_array *)sp_as_obj(seq);
    sp_val *cp = (sp_val *)sp_xmalloc((a->len > 0 ? a->len : 1) * sizeof(sp_val));
    if (a->len > 0) memcpy(cp, a->data, a->len * sizeof(sp_val));
    *out_items = cp;
    return a->len;
  }
  size_t cap = 16, len = 0;
  sp_val *items = (sp_val *)sp_xmalloc(cap * sizeof(sp_val));
  sp_val cur = seq;
  while (sp_has_tag(cur, SP_TAG_ADT)) {
    sp_adt *a = (sp_adt *)sp_as_obj(cur);
    if (a->is_singleton || a->nargs != 2) break;
    if (len == cap) {
      cap *= 2;
      items = (sp_val *)sp_xrealloc(items, cap * sizeof(sp_val));
    }
    items[len++] = a->fields[0];
    cur = a->fields[1];
  }
  *out_items = items;
  return len;
}

static void sp_format_inner(sp_sbuf *sb, sp_val v, bool is_repr, sp_cycle_node *active, int *next_cycle, bool in_adt_field);

static void sp_render_skeleton(sp_sbuf *sb, sp_val skel, bool is_repr, sp_cycle_node *active, int *next_cycle) {
  if (!sp_has_tag(skel, SP_TAG_ADT)) {
    sp_format_inner(sb, skel, is_repr, active, next_cycle, false);
    return;
  }
  sp_adt *a = (sp_adt *)sp_as_obj(skel);
  const char *vn = a->var_name;
  if (strcmp(vn, "vs-str") == 0 && a->nargs >= 1 && sp_has_tag(a->fields[0], SP_TAG_STR)) {
    sp_str *s = (sp_str *)sp_as_obj(a->fields[0]);
    sp_sb_puts_n(sb, s->data, s->len);
    return;
  }
  if (strcmp(vn, "vs-value") == 0 && a->nargs >= 1) {
    sp_format_inner(sb, a->fields[0], is_repr, active, next_cycle, false);
    return;
  }
  if (strcmp(vn, "vs-collection") == 0 && a->nargs >= 2) {
    sp_str *nm = sp_req_str(a->fields[0]);
    sp_val *items = NULL;
    size_t n = sp_unroll_seq(a->fields[1], &items);
    sp_sb_putc(sb, '[');
    sp_sb_puts_n(sb, nm->data, nm->len);
    sp_sb_puts(sb, ": ");
    for (size_t i = 0; i < n; i++) {
      if (i > 0) sp_sb_puts(sb, ", ");
      sp_render_skeleton(sb, items[i], true, active, next_cycle);
    }
    sp_sb_putc(sb, ']');
    free(items);
    return;
  }
  if (strcmp(vn, "vs-constr") == 0 && a->nargs >= 2) {
    sp_str *nm = sp_req_str(a->fields[0]);
    sp_val *items = NULL;
    size_t n = sp_unroll_seq(a->fields[1], &items);
    sp_sb_puts_n(sb, nm->data, nm->len);
    sp_sb_putc(sb, '(');
    for (size_t i = 0; i < n; i++) {
      if (i > 0) sp_sb_puts(sb, ", ");
      sp_render_skeleton(sb, items[i], true, active, next_cycle);
    }
    sp_sb_putc(sb, ')');
    free(items);
    return;
  }
  if (strcmp(vn, "vs-seq") == 0 && a->nargs >= 1) {
    sp_val *items = NULL;
    size_t n = sp_unroll_seq(a->fields[0], &items);
    for (size_t i = 0; i < n; i++) {
      sp_render_skeleton(sb, items[i], is_repr, active, next_cycle);
    }
    free(items);
    return;
  }
  if (strcmp(vn, "vs-matrix") == 0 && a->nargs >= 3) {
    int64_t rc = sp_num_to_exact_i64(a->fields[0], "vs-matrix");
    int64_t cc = sp_num_to_exact_i64(a->fields[1], "vs-matrix");
    char hdr[64];
    snprintf(hdr, sizeof(hdr), "[matrix(%lld, %lld): ", (long long)rc, (long long)cc);
    sp_sb_puts(sb, hdr);
    sp_val *items = NULL;
    size_t n = sp_unroll_seq(a->fields[2], &items);
    for (size_t i = 0; i < n; i++) {
      if (i > 0) sp_sb_puts(sb, ", ");
      sp_render_skeleton(sb, items[i], true, active, next_cycle);
    }
    sp_sb_putc(sb, ']');
    free(items);
    return;
  }
  if (strcmp(vn, "vs-row") == 0 && a->nargs >= 2) {
    sp_val *hdrs = NULL, *vals = NULL;
    size_t nh = sp_unroll_seq(a->fields[0], &hdrs);
    size_t nv = sp_unroll_seq(a->fields[1], &vals);
    sp_sb_puts(sb, "row: ");
    for (size_t i = 0; i < nh; i++) {
      if (i > 0) sp_sb_puts(sb, ", ");
      sp_str *hs = sp_req_str(hdrs[i]);
      sp_sb_puts_n(sb, hs->data, hs->len);
      sp_sb_puts(sb, ": ");
      if (i < nv) sp_render_skeleton(sb, vals[i], true, active, next_cycle);
    }
    free(hdrs);
    free(vals);
    return;
  }
  if ((strcmp(vn, "vs-table") == 0 || strcmp(vn, "vs-table-truncated") == 0) && a->nargs >= 2) {
    sp_val *hdrs = NULL, *rows = NULL;
    size_t nh = sp_unroll_seq(a->fields[0], &hdrs);
    size_t nr = sp_unroll_seq(a->fields[1], &rows);
    sp_sb_puts(sb, "table: ");
    for (size_t i = 0; i < nh; i++) {
      if (i > 0) sp_sb_puts(sb, ", ");
      sp_str *hs = sp_req_str(hdrs[i]);
      sp_sb_puts_n(sb, hs->data, hs->len);
    }
    if (nr == 0) {
      sp_sb_puts(sb, " end");
    } else {
      for (size_t r = 0; r < nr; r++) {
        sp_sb_puts(sb, "\n  row: ");
        sp_val *cells = NULL;
        size_t nc = sp_unroll_seq(rows[r], &cells);
        for (size_t c = 0; c < nc; c++) {
          if (c > 0) sp_sb_puts(sb, ", ");
          sp_render_skeleton(sb, cells[c], true, active, next_cycle);
        }
        free(cells);
      }
      if (strcmp(vn, "vs-table-truncated") == 0) sp_sb_puts(sb, "\n  ...");
      sp_sb_puts(sb, "\nend");
    }
    free(hdrs);
    free(rows);
    return;
  }
  sp_format_inner(sb, skel, is_repr, active, next_cycle, false);
}

static void sp_format_inner(sp_sbuf *sb, sp_val v, bool is_repr, sp_cycle_node *active, int *next_cycle, bool in_adt_field) {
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
  if (sp_is_num(v)) {
    char *ns = sp_num_to_cstr(v);
    sp_sb_puts(sb, ns);
    free(ns);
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
  if (sp_has_tag(v, SP_TAG_OPAQUE)) {
    sp_opaque *o = (sp_opaque *)sp_as_obj(v);
    sp_sb_puts(sb, "<opaque:");
    sp_sb_puts(sb, o->type_name ? o->type_name : "");
    sp_sb_putc(sb, '>');
    return;
  }
  if (sp_has_tag(v, SP_TAG_REF)) {
    sp_ref *r = (sp_ref *)sp_as_obj(v);
    sp_cycle_node *hit = sp_find_cycle(active, 1, r->hdr.alloc_id);
    if (hit) {
      if (*hit->assigned_ptr == 0) *hit->assigned_ptr = (*next_cycle)++;
      char cbuf[48];
      snprintf(cbuf, sizeof(cbuf), "<cyclic-ref-%d>", *hit->assigned_ptr);
      sp_sb_puts(sb, cbuf);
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
      sp_sb_puts_n(sb, inner.buf, inner.len);
      sp_sb_putc(sb, ')');
    } else {
      sp_sb_puts_n(sb, inner.buf, inner.len);
    }
    free(inner.buf);
    return;
  }
  if (sp_has_tag(v, SP_TAG_ARRAY)) {
    sp_array *a = (sp_array *)sp_as_obj(v);
    sp_cycle_node *hit = sp_find_cycle(active, 1, a->hdr.alloc_id);
    if (hit) {
      if (*hit->assigned_ptr == 0) *hit->assigned_ptr = (*next_cycle)++;
      char cbuf[48];
      snprintf(cbuf, sizeof(cbuf), "<cyclic-array-%d>", *hit->assigned_ptr);
      sp_sb_puts(sb, cbuf);
      return;
    }
    int assigned = 0;
    sp_cycle_node node = {1, a->hdr.alloc_id, &assigned, active};
    sp_sb_puts(sb, "[raw-array: ");
    for (size_t i = 0; i < a->len; i++) {
      if (i > 0) sp_sb_puts(sb, ", ");
      sp_format_inner(sb, a->data[i], true, &node, next_cycle, false);
    }
    sp_sb_putc(sb, ']');
    return;
  }
  if (sp_has_tag(v, SP_TAG_TUPLE)) {
    sp_tuple *t = (sp_tuple *)sp_as_obj(v);
    if (g_has_hooks_active && is_repr && t->len == 2 &&
        sp_cstr_eq_val(t->elems[0], "__pyret_fun_arity_req__") &&
        sp_has_tag(t->elems[1], SP_TAG_CLOSURE)) {
      char abuf[32];
      snprintf(abuf, sizeof(abuf), "%d", ((sp_closure *)sp_as_obj(t->elems[1]))->arity);
      sp_sb_puts(sb, abuf);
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
    sp_val out_m = 0;
    if (sp_record_lookup(v, "_output", &out_m)) {
      sp_cycle_node *hit = sp_find_cycle(active, 2, r->hdr.alloc_id);
      if (hit) {
        if (*hit->assigned_ptr == 0) *hit->assigned_ptr = (*next_cycle)++;
        char cbuf[48];
        snprintf(cbuf, sizeof(cbuf), "<cyclic-object-%d>", *hit->assigned_ptr);
        sp_sb_puts(sb, cbuf);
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
      sp_str *cs = sp_req_str(rw->cols[i]);
      sp_sb_puts_n(sb, cs->data, cs->len);
      sp_sb_puts(sb, ": ");
      sp_format_inner(sb, rw->vals[i], true, active, next_cycle, false);
    }
    return;
  }
  if (sp_has_tag(v, SP_TAG_TABLE)) {
    sp_table *t = (sp_table *)sp_as_obj(v);
    sp_sb_puts(sb, "table: ");
    for (int32_t c = 0; c < t->ncols; c++) {
      if (c > 0) sp_sb_puts(sb, ", ");
      sp_str *cs = sp_req_str(t->cols[c]);
      sp_sb_puts_n(sb, cs->data, cs->len);
    }
    if (t->nrows == 0) {
      sp_sb_puts(sb, " end");
    } else {
      for (int32_t r = 0; r < t->nrows; r++) {
        sp_sb_puts(sb, "\n  row: ");
        for (int32_t c = 0; c < t->ncols; c++) {
          if (c > 0) sp_sb_puts(sb, ", ");
          sp_format_inner(sb, t->rows[r][c], true, active, next_cycle, false);
        }
      }
      sp_sb_puts(sb, "\nend");
    }
    return;
  }
  if (sp_has_tag(v, SP_TAG_ADT)) {
    sp_adt *a = (sp_adt *)sp_as_obj(v);
    if (a->adt_id >= 0 && a->adt_id < g_num_adts && g_adt_output_hooks[a->adt_id] != 0) {
      int ns = a->is_singleton ? 3 : 2;
      uint64_t cid = a->is_singleton ? (((uint64_t)(uint32_t)a->adt_id << 32) | (uint32_t)a->var_idx) : a->hdr.alloc_id;
      sp_cycle_node *hit = sp_find_cycle(active, ns, cid);
      if (hit) {
        if (*hit->assigned_ptr == 0) *hit->assigned_ptr = (*next_cycle)++;
        char cbuf[48];
        snprintf(cbuf, sizeof(cbuf), "<cyclic-object-%d>", *hit->assigned_ptr);
        sp_sb_puts(sb, cbuf);
        return;
      }
      int assigned = 0;
      sp_cycle_node node = {ns, cid, &assigned, active};
      sp_val skel = sp_call1(g_adt_output_hooks[a->adt_id], v);
      sp_render_skeleton(sb, skel, is_repr, &node, next_cycle);
      return;
    }
    sp_sb_puts(sb, a->var_name);
    if (!a->is_singleton) {
      sp_sb_putc(sb, '(');
      for (int32_t i = 0; i < a->nargs; i++) {
        if (i > 0) sp_sb_puts(sb, ", ");
        sp_format_inner(sb, a->fields[i], is_repr, active, next_cycle, true);
      }
      sp_sb_putc(sb, ')');
    }
  }
}

static char *sp_format_val_cstr(sp_val v, bool is_repr) {
  sp_sync_hooks_from_store();
  sp_sbuf sb;
  sp_sb_init(&sb);
  int next_cycle = 1;
  sp_format_inner(&sb, v, is_repr, NULL, &next_cycle, false);
  return sb.buf;
}

sp_val sp_prim_to_string(sp_val v) {
  char *s = sp_format_val_cstr(v, false);
  sp_val res = sp_str_cstr(s);
  free(s);
  return res;
}

sp_val sp_prim_to_repr(sp_val v) {
  char *s = sp_format_val_cstr(v, true);
  sp_val res = sp_str_cstr(s);
  free(s);
  return res;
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
    if (sp_is_rough(a) || sp_is_rough(b)) {
      return (sp_kleene){-1, "Roughnums cannot be compared for exact equality"};
    }
    return SP_IS_TRUE(sp_num_equal(a, b)) ? (sp_kleene){1, ""} : (sp_kleene){0, ""};
  }
  bool ok = false;
  if (ctx->leaf_kind == SP_LEAF_SMOOTH) ok = sp_num_within_rel_core_bool(true, ctx->tol, a, b);
  else if (ctx->leaf_kind == SP_LEAF_ABS) ok = sp_num_within_abs_bool(ctx->tol, a, b);
  else ok = sp_num_within_rel_core_bool(false, ctx->tol, a, b);
  return ok ? (sp_kleene){1, ""} : (sp_kleene){0, ""};
}

static sp_kleene sp_compare_kleene(sp_val a, sp_val b, const sp_eq_ctx *ctx);

static sp_val sp_eq_cb_fn(sp_closure *self, sp_val x, sp_val y) {
  const sp_eq_ctx *ctx = (const sp_eq_ctx *)(uintptr_t)self->env[0];
  sp_kleene kr = sp_compare_kleene(x, y, ctx);
  if (g_eq_equal == 0) return SP_BOOL(kr.code == 1);
  if (kr.code == 1) return g_eq_equal;
  if (kr.code == 0) return sp_call3(g_eq_not_equal, sp_str_lit("", 0), x, y);
  return sp_call3(g_eq_unknown, sp_str_cstr(kr.reason ? kr.reason : "Values cannot be compared for equality"), x, y);
}

static sp_kleene sp_eq_res_to_kleene(sp_val er) {
  if (sp_has_tag(er, SP_TAG_ADT)) {
    sp_adt *a = (sp_adt *)sp_as_obj(er);
    if (strcmp(a->var_name, "Equal") == 0) return (sp_kleene){1, ""};
    if (strcmp(a->var_name, "NotEqual") == 0) return (sp_kleene){0, ""};
    if (strcmp(a->var_name, "Unknown") == 0) {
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
    if (sp_is_num(cur_a) && sp_is_num(cur_b)) {
      return sp_k_combine(acc, sp_eval_num_leaf(ctx, cur_a, cur_b));
    }
    if (sp_has_tag(cur_a, SP_TAG_STR) && sp_has_tag(cur_b, SP_TAG_STR)) {
      return sp_str_eq_raw((sp_str *)sp_as_obj(cur_a), (sp_str *)sp_as_obj(cur_b)) ? acc : (sp_kleene){0, ""};
    }
    if (SP_IS_BOOL(cur_a) && SP_IS_BOOL(cur_b)) {
      return (cur_a == cur_b) ? acc : (sp_kleene){0, ""};
    }
    if (cur_a == SP_NOTHING && cur_b == SP_NOTHING) return acc;

    if (sp_has_tag(cur_a, SP_TAG_REF) && sp_has_tag(cur_b, SP_TAG_REF)) {
      sp_ref *ra = (sp_ref *)sp_as_obj(cur_a);
      sp_ref *rb = (sp_ref *)sp_as_obj(cur_b);
      if (!ctx->is_now) {
        return (ra->hdr.alloc_id == rb->hdr.alloc_id) ? acc : (sp_kleene){0, ""};
      }
      if (ra->hdr.alloc_id == rb->hdr.alloc_id || sp_seen_has(ctx->seen, 1, ra->hdr.alloc_id, rb->hdr.alloc_id)) {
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
      if (aa->hdr.alloc_id == ab->hdr.alloc_id || sp_seen_has(ctx->seen, 2, aa->hdr.alloc_id, ab->hdr.alloc_id)) {
        return acc;
      }
      if (aa->len != ab->len) return (sp_kleene){0, ""};
      sp_seen_pair node = {2, aa->hdr.alloc_id, ab->hdr.alloc_id, ctx->seen};
      sp_eq_ctx nctx = *ctx;
      nctx.seen = &node;
      for (size_t i = 0; i < aa->len; i++) {
        acc = sp_k_combine(acc, sp_compare_kleene(aa->data[i], ab->data[i], &nctx));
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
      sp_val eq_a = 0, eq_b = 0;
      bool has_a = sp_record_lookup(cur_a, "_equals", &eq_a);
      bool has_b = sp_record_lookup(cur_b, "_equals", &eq_b);
      if (has_a != has_b) return (sp_kleene){0, ""};
      if (has_a) {
        if (sp_seen_has(ctx->seen, 3, ra->hdr.alloc_id, rb->hdr.alloc_id)) return acc;
        sp_seen_pair node = {3, ra->hdr.alloc_id, rb->hdr.alloc_id, ctx->seen};
        sp_eq_ctx nctx = *ctx;
        nctx.seen = &node;
        sp_val env[1] = {(sp_val)(uintptr_t)&nctx};
        sp_val cb = sp_mk_closure((void *)sp_eq_cb_fn, 2, 1, NULL, env);
        sp_val bound = sp_get_field(cur_a, "_equals");
        return sp_k_combine(acc, sp_eq_res_to_kleene(sp_call2(bound, cur_b, cb)));
      }
      if (ra->len != rb->len) return (sp_kleene){0, ""};
      for (int32_t i = 0; i < ra->len; i++) {
        sp_val vb = 0;
        if (!sp_record_lookup(cur_b, ra->fields[i].name, &vb)) return (sp_kleene){0, ""};
      }
      for (int32_t i = 0; i < ra->len; i++) {
        sp_val vb = 0;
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
      if (aa->adt_id >= 0 && aa->adt_id < g_num_adts && g_adt_equals_hooks[aa->adt_id] != 0) {
        if ((aa->is_singleton && ab->is_singleton && aa->var_idx == ab->var_idx) ||
            (!aa->is_singleton && !ab->is_singleton && sp_seen_has(ctx->seen, 4, aa->hdr.alloc_id, ab->hdr.alloc_id))) {
          return acc;
        }
        sp_seen_pair node = {4, aa->hdr.alloc_id, ab->hdr.alloc_id, ctx->seen};
        sp_eq_ctx nctx = *ctx;
        if (!aa->is_singleton && !ab->is_singleton) nctx.seen = &node;
        sp_val env[1] = {(sp_val)(uintptr_t)&nctx};
        sp_val cb = sp_mk_closure((void *)sp_eq_cb_fn, 2, 1, NULL, env);
        sp_val er = sp_call3(g_adt_equals_hooks[aa->adt_id], cur_a, cur_b, cb);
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
        if (!sp_str_eq_raw(sp_req_str(ra->cols[i]), sp_req_str(rb->cols[i]))) return (sp_kleene){0, ""};
      }
      for (int32_t i = 0; i < ra->ncols; i++) {
        acc = sp_k_combine(acc, sp_compare_kleene(ra->vals[i], rb->vals[i], ctx));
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
        if (!sp_str_eq_raw(sp_req_str(ta->cols[c]), sp_req_str(tb->cols[c]))) return (sp_kleene){0, ""};
      }
      for (int32_t r = 0; r < ta->nrows; r++) {
        for (int32_t c = 0; c < ta->ncols; c++) {
          acc = sp_k_combine(acc, sp_compare_kleene(ta->rows[r][c], tb->rows[r][c], ctx));
          if (acc.code == 0) return acc;
        }
      }
      return acc;
    }

    if (sp_has_tag(cur_a, SP_TAG_OPAQUE) && sp_has_tag(cur_b, SP_TAG_OPAQUE)) {
      return (sp_as_obj(cur_a)->alloc_id == sp_as_obj(cur_b)->alloc_id) ? acc : (sp_kleene){0, ""};
    }

    return (sp_kleene){0, ""};
  }
}

static sp_val sp_kleene_to_bool(sp_kleene kr) {
  if (kr.code == 1) return SP_TRUE;
  if (kr.code == 0) return SP_FALSE;
  sp_raise_err("equality-failure", kr.reason ? kr.reason : "Values cannot be compared for equality");
}

sp_val sp_prim_equal_always(sp_val a, sp_val b) {
  if ((a & b & 1ULL) != 0ULL) return SP_BOOL(a == b);
  if (SP_IS_BOOL(a) && SP_IS_BOOL(b)) return SP_BOOL(a == b);
  if (a == SP_NOTHING && b == SP_NOTHING) return SP_TRUE;
  sp_sync_hooks_from_store();
  sp_eq_ctx ctx = {false, SP_LEAF_EXACT, SP_FIX(0), NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

sp_val sp_prim_not_equal_always(sp_val a, sp_val b) {
  return sp_prim_bool_not(sp_prim_equal_always(a, b));
}

sp_val sp_prim_equal_now(sp_val a, sp_val b) {
  sp_sync_hooks_from_store();
  sp_eq_ctx ctx = {true, SP_LEAF_EXACT, SP_FIX(0), NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

sp_val sp_prim_identical(sp_val a, sp_val b) {
  if (sp_has_tag(a, SP_TAG_CLOSURE) && sp_has_tag(b, SP_TAG_CLOSURE)) {
    sp_raise_err("equality-failure", "Functions cannot be compared for identity");
  }
  if (sp_has_tag(a, SP_TAG_METH) && sp_has_tag(b, SP_TAG_METH)) {
    sp_raise_err("equality-failure", "Methods cannot be compared for identity");
  }
  if (sp_is_num(a) && sp_is_num(b)) {
    bool ar = sp_is_rough(a), br = sp_is_rough(b);
    if (ar && br) sp_raise_err("equality-failure", "Roughnums cannot be compared for identity");
    if (ar || br) return SP_FALSE;
    return sp_num_equal(a, b);
  }
  if (sp_has_tag(a, SP_TAG_STR) && sp_has_tag(b, SP_TAG_STR)) {
    return SP_BOOL(sp_str_eq_raw((sp_str *)sp_as_obj(a), (sp_str *)sp_as_obj(b)));
  }
  if (SP_IS_BOOL(a) && SP_IS_BOOL(b)) return SP_BOOL(a == b);
  if (a == SP_NOTHING && b == SP_NOTHING) return SP_TRUE;
  if (SP_IS_PTR(a) && SP_IS_PTR(b)) {
    sp_obj *oa = sp_as_obj(a);
    sp_obj *ob = sp_as_obj(b);
    if (oa->tag != ob->tag) return SP_FALSE;
    if (oa->tag == SP_TAG_ADT) {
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

static sp_val sp_default_rough_tol(void) {
  static sp_val cached = 0;
  if (cached == 0) cached = sp_exact_lit("1", "1000000");
  return cached;
}

sp_val sp_prim_roughly_equal(sp_val a, sp_val b) {
  return sp_prim_within3(sp_default_rough_tol(), a, b);
}

sp_val sp_prim_roughly_equal_now(sp_val a, sp_val b) {
  return sp_prim_within_now3(sp_default_rough_tol(), a, b);
}

sp_val sp_prim_within3(sp_val tol, sp_val a, sp_val b) {
  sp_sync_hooks_from_store();
  sp_prim_check_non_neg_tol(tol);
  sp_eq_ctx ctx = {false, SP_LEAF_SMOOTH, tol, NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

sp_val sp_prim_within_abs3(sp_val tol, sp_val a, sp_val b) {
  sp_sync_hooks_from_store();
  sp_prim_check_non_neg_tol(tol);
  sp_eq_ctx ctx = {false, SP_LEAF_ABS, tol, NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

sp_val sp_prim_within_rel3(sp_val tol, sp_val a, sp_val b) {
  sp_sync_hooks_from_store();
  sp_prim_check_non_neg_tol(tol);
  sp_eq_ctx ctx = {false, SP_LEAF_REL, tol, NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

sp_val sp_prim_within_now3(sp_val tol, sp_val a, sp_val b) {
  sp_sync_hooks_from_store();
  sp_prim_check_non_neg_tol(tol);
  sp_eq_ctx ctx = {true, SP_LEAF_SMOOTH, tol, NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

sp_val sp_prim_within_abs_now3(sp_val tol, sp_val a, sp_val b) {
  sp_sync_hooks_from_store();
  sp_prim_check_non_neg_tol(tol);
  sp_eq_ctx ctx = {true, SP_LEAF_ABS, tol, NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

sp_val sp_prim_within_rel_now3(sp_val tol, sp_val a, sp_val b) {
  sp_sync_hooks_from_store();
  sp_prim_check_non_neg_tol(tol);
  sp_eq_ctx ctx = {true, SP_LEAF_REL, tol, NULL};
  return sp_kleene_to_bool(sp_compare_kleene(a, b, &ctx));
}

sp_val sp_prim_is_boolean(sp_val v) { return SP_BOOL(SP_IS_BOOL(v)); }
sp_val sp_prim_is_number(sp_val v) { return SP_BOOL(sp_is_num(v)); }
sp_val sp_prim_is_string(sp_val v) { return SP_BOOL(sp_has_tag(v, SP_TAG_STR)); }
sp_val sp_prim_is_nothing(sp_val v) { return SP_BOOL(v == SP_NOTHING); }
sp_val sp_prim_is_function(sp_val v) { return SP_BOOL(sp_has_tag(v, SP_TAG_CLOSURE)); }
sp_val sp_prim_is_tuple(sp_val v) { return SP_BOOL(sp_has_tag(v, SP_TAG_TUPLE)); }
sp_val sp_prim_is_object(sp_val v) { return SP_BOOL(sp_has_tag(v, SP_TAG_RECORD) || sp_has_tag(v, SP_TAG_ADT)); }
sp_val sp_prim_is_table(sp_val v) { return SP_BOOL(sp_has_tag(v, SP_TAG_TABLE)); }
sp_val sp_prim_is_row(sp_val v) { return SP_BOOL(sp_has_tag(v, SP_TAG_ROW)); }
sp_val sp_prim_is_raw_array(sp_val v) { return SP_BOOL(sp_has_tag(v, SP_TAG_ARRAY)); }
sp_val sp_prim_is_ref(sp_val v) { return SP_BOOL(sp_has_tag(v, SP_TAG_REF)); }

sp_val sp_prim_has_field(sp_val v, sp_val field) {
  if (!sp_has_tag(v, SP_TAG_RECORD)) sp_raise_err("domain-error", "has-field: expected an object");
  sp_str *fs = sp_req_str(field);
  return SP_BOOL(sp_record_lookup(v, fs->data, NULL));
}

sp_val sp_prim_print_val(sp_val v) {
  if (g_canonical_json_mode) {
    return SP_NOTHING;
  }
  if (sp_has_tag(v, SP_TAG_TUPLE)) {
    sp_tuple *t = (sp_tuple *)sp_as_obj(v);
    if (t->len == 2 && sp_cstr_eq_val(t->elems[0], "__pyret_display__")) {
      char *s = sp_format_val_cstr(t->elems[1], false);
      fputs(s, stdout);
      free(s);
      return SP_NOTHING;
    }
    if (t->len == 3 && sp_cstr_eq_val(t->elems[0], "__pyret_spy__") && sp_has_tag(t->elems[2], SP_TAG_TUPLE)) {
      if (sp_has_tag(t->elems[1], SP_TAG_STR)) {
        sp_str *msg = (sp_str *)sp_as_obj(t->elems[1]);
        if (msg->len > 0) {
          fwrite(msg->data, 1, msg->len, stdout);
          fputs(":\n", stdout);
        }
      }
      sp_tuple *items = (sp_tuple *)sp_as_obj(t->elems[2]);
      for (int32_t i = 0; i < items->len; i++) {
        if (sp_has_tag(items->elems[i], SP_TAG_TUPLE)) {
          sp_tuple *it = (sp_tuple *)sp_as_obj(items->elems[i]);
          if (it->len == 3) {
            sp_str *nm = sp_req_str(it->elems[0]);
            char *rp = sp_format_val_cstr(it->elems[2], true);
            fprintf(stdout, "Spying %s: %s\n", nm->data, rp);
            free(rp);
          }
        }
      }
      return SP_NOTHING;
    }
  }
  char *s = sp_format_val_cstr(v, false);
  fputs(s, stdout);
  free(s);
  return SP_NOTHING;
}

sp_val sp_prim_time_now(void) {
  struct timespec ts;
  clock_gettime(CLOCK_REALTIME, &ts);
  int64_t ms = (int64_t)ts.tv_sec * 1000LL + (int64_t)(ts.tv_nsec / 1000000L);
  return SP_FIX(ms);
}

sp_val sp_prim_io_input(void) {
  char *line = NULL;
  size_t cap = 0;
  ssize_t n = getline(&line, &cap, stdin);
  if (n <= 0) {
    free(line);
    return sp_str_lit("", 0);
  }
  while (n > 0 && (line[n - 1] == '\n' || line[n - 1] == '\r')) n--;
  sp_val res = sp_str_lit(line, (size_t)n);
  free(line);
  return res;
}

sp_val sp_prim_io_prompt(sp_val msg) {
  sp_str *s = sp_req_str(msg);
  if (!g_canonical_json_mode && s->len > 0) {
    fwrite(s->data, 1, s->len, stdout);
    fflush(stdout);
  }
  return sp_prim_io_input();
}

sp_val sp_prim_fs_read_file(sp_val p) {
  sp_str *ps = sp_req_str(p);
  FILE *f = fopen(ps->data, "rb");
  if (!f) sp_raise_err("host-io", "Failed to read file");
  size_t cap = 4096, len = 0;
  char *buf = (char *)sp_xmalloc(cap);
  for (;;) {
    if (len + 4096 > cap) {
      cap *= 2;
      buf = (char *)sp_xrealloc(buf, cap);
    }
    size_t nr = fread(buf + len, 1, 4096, f);
    len += nr;
    if (nr < 4096) {
      if (ferror(f)) {
        fclose(f);
        free(buf);
        sp_raise_err("host-io", "Error reading file");
      }
      break;
    }
  }
  fclose(f);
  sp_val res = sp_str_lit(buf, len);
  free(buf);
  return res;
}

static void sp_write_file_mode(sp_val p, sp_val content, const char *mode) {
  sp_str *ps = sp_req_str(p);
  sp_str *cs = sp_req_str(content);
  FILE *f = fopen(ps->data, mode);
  if (!f) sp_raise_err("host-io", "Failed to open file for writing");
  if (cs->len > 0 && fwrite(cs->data, 1, cs->len, f) != cs->len) {
    fclose(f);
    sp_raise_err("host-io", "Failed to write file");
  }
  fclose(f);
}

sp_val sp_prim_fs_write_file(sp_val p, sp_val content) {
  sp_write_file_mode(p, content, "wb");
  return SP_NOTHING;
}

sp_val sp_prim_fs_append_file(sp_val p, sp_val content) {
  sp_write_file_mode(p, content, "ab");
  return SP_NOTHING;
}

sp_val sp_prim_fs_exists(sp_val p) {
  struct stat st;
  return SP_BOOL(stat(sp_req_str(p)->data, &st) == 0);
}

sp_val sp_prim_fs_is_file(sp_val p) {
  struct stat st;
  return SP_BOOL(stat(sp_req_str(p)->data, &st) == 0 && S_ISREG(st.st_mode));
}

sp_val sp_prim_fs_is_dir(sp_val p) {
  struct stat st;
  return SP_BOOL(stat(sp_req_str(p)->data, &st) == 0 && S_ISDIR(st.st_mode));
}

sp_val sp_prim_fs_create_dir(sp_val p) {
  const char *raw = sp_req_str(p)->data;
  char *tmp = sp_xstrdup(raw);
  for (char *q = tmp + 1; *q; q++) {
    if (*q == '/') {
      *q = '\0';
      mkdir(tmp, 0755);
      *q = '/';
    }
  }
  if (mkdir(tmp, 0755) != 0 && errno != EEXIST) {
    free(tmp);
    sp_raise_err("host-io", "Failed to create directory");
  }
  free(tmp);
  return SP_NOTHING;
}

static int sp_cmp_cstr_ptr(const void *a, const void *b) {
  return strcmp(*(const char *const *)a, *(const char *const *)b);
}

sp_val sp_prim_fs_list_files(sp_val p) {
  DIR *d = opendir(sp_req_str(p)->data);
  if (!d) sp_raise_err("host-io", "Failed to list directory");
  size_t cap = 16, n = 0;
  char **names = (char **)sp_xmalloc(cap * sizeof(char *));
  struct dirent *ent;
  while ((ent = readdir(d)) != NULL) {
    if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
    if (n == cap) {
      cap *= 2;
      names = (char **)sp_xrealloc(names, cap * sizeof(char *));
    }
    names[n++] = sp_xstrdup(ent->d_name);
  }
  closedir(d);
  if (n > 1) qsort(names, n, sizeof(char *), sp_cmp_cstr_ptr);
  sp_val *vals = (sp_val *)sp_xmalloc((n > 0 ? n : 1) * sizeof(sp_val));
  for (size_t i = 0; i < n; i++) {
    vals[i] = sp_str_cstr(names[i]);
    free(names[i]);
  }
  free(names);
  sp_val res = sp_mk_raw_array(n, vals);
  free(vals);
  return res;
}

sp_val sp_prim_fs_stat_times(sp_val p) {
  struct stat st;
  if (stat(sp_req_str(p)->data, &st) != 0) sp_raise_err("host-io", "stat failed");
  int64_t mtime = (int64_t)st.st_mtim.tv_sec * 1000LL + (int64_t)(st.st_mtim.tv_nsec / 1000000L);
  int64_t atime = (int64_t)st.st_atim.tv_sec * 1000LL + (int64_t)(st.st_atim.tv_nsec / 1000000L);
  int64_t ctime_ms = (int64_t)st.st_ctim.tv_sec * 1000LL + (int64_t)(st.st_ctim.tv_nsec / 1000000L);
  sp_val elems[4] = {SP_FIX(ctime_ms), SP_FIX(atime), SP_FIX(mtime), SP_FIX((int64_t)st.st_size)};
  return sp_mk_tuple(4, elems);
}

sp_val sp_prim_fs_real_path(sp_val p) {
  char *rp = realpath(sp_req_str(p)->data, NULL);
  if (!rp) sp_raise_err("host-io", "realpath failed");
  sp_val res = sp_str_cstr(rp);
  free(rp);
  return res;
}

static char *sp_posix_normalize_cstr(const char *p) {
  if (!p || p[0] == '\0') return sp_xstrdup(".");
  bool abs_path = (p[0] == '/');
  char *copy = sp_xstrdup(p);
  char **segs = (char **)sp_xmalloc((strlen(p) + 2) * sizeof(char *));
  int n = 0;
  char *save = NULL;
  for (char *tok = strtok_r(copy, "/", &save); tok != NULL; tok = strtok_r(NULL, "/", &save)) {
    if (strcmp(tok, ".") == 0 || tok[0] == '\0') continue;
    if (strcmp(tok, "..") == 0) {
      if (n > 0 && strcmp(segs[n - 1], "..") != 0) {
        n--;
      } else if (!abs_path) {
        segs[n++] = "..";
      }
    } else {
      segs[n++] = tok;
    }
  }
  sp_sbuf sb;
  sp_sb_init(&sb);
  if (abs_path) sp_sb_putc(&sb, '/');
  for (int i = 0; i < n; i++) {
    if (i > 0) sp_sb_putc(&sb, '/');
    sp_sb_puts(&sb, segs[i]);
  }
  if (sb.len == 0) sp_sb_putc(&sb, '.');
  free(segs);
  free(copy);
  return sb.buf;
}

sp_val sp_prim_path_normalize(sp_val p) {
  char *n = sp_posix_normalize_cstr(sp_req_str(p)->data);
  sp_val res = sp_str_cstr(n);
  free(n);
  return res;
}

sp_val sp_prim_path_join(sp_val a, sp_val b) {
  sp_str *sa = sp_req_str(a);
  sp_str *sb = sp_req_str(b);
  if (sa->len == 0) return sp_prim_path_normalize(b);
  if (sb->len == 0) return sp_prim_path_normalize(a);
  sp_sbuf buf;
  sp_sb_init(&buf);
  sp_sb_puts_n(&buf, sa->data, sa->len);
  sp_sb_putc(&buf, '/');
  sp_sb_puts_n(&buf, sb->data, sb->len);
  char *norm = sp_posix_normalize_cstr(buf.buf);
  free(buf.buf);
  sp_val res = sp_str_cstr(norm);
  free(norm);
  return res;
}

sp_val sp_prim_path_resolve(sp_val p) {
  sp_str *ps = sp_req_str(p);
  if (ps->len > 0 && ps->data[0] == '/') {
    return sp_prim_path_normalize(p);
  }
  char cwd[PATH_MAX];
  if (!getcwd(cwd, sizeof(cwd))) sp_raise_err("host-io", "getcwd failed");
  return sp_prim_path_join(sp_str_cstr(cwd), p);
}

sp_val sp_prim_path_dirname(sp_val p) {
  char *norm = sp_posix_normalize_cstr(sp_req_str(p)->data);
  char *slash = strrchr(norm, '/');
  sp_val res;
  if (!slash) {
    res = sp_str_cstr(".");
  } else if (slash == norm) {
    res = sp_str_cstr("/");
  } else {
    *slash = '\0';
    res = sp_str_cstr(norm);
  }
  free(norm);
  return res;
}

sp_val sp_prim_path_basename(sp_val p, sp_val ext) {
  char *norm = sp_posix_normalize_cstr(sp_req_str(p)->data);
  sp_str *es = sp_req_str(ext);
  const char *base = strrchr(norm, '/');
  base = base ? (base + 1) : norm;
  size_t blen = strlen(base);
  if (es->len > 0 && blen >= es->len && memcmp(base + (blen - es->len), es->data, es->len) == 0) {
    blen -= es->len;
  }
  sp_val res = sp_str_lit(base, blen);
  free(norm);
  return res;
}

sp_val sp_prim_path_extname(sp_val p) {
  const char *raw = sp_req_str(p)->data;
  const char *base = strrchr(raw, '/');
  base = base ? (base + 1) : raw;
  const char *dot = strrchr(base, '.');
  if (!dot || dot == base) return sp_str_lit("", 0);
  return sp_str_cstr(dot);
}

sp_val sp_prim_path_relative(sp_val from, sp_val to) {
  sp_str *sf = sp_req_str(sp_prim_path_resolve(from));
  sp_str *st = sp_req_str(sp_prim_path_resolve(to));
  if (sp_str_eq_raw(sf, st)) return sp_str_lit("", 0);
  char *cf = sp_xstrdup(sf->data);
  char *ct = sp_xstrdup(st->data);
  char **af = (char **)sp_xmalloc((sf->len + 2) * sizeof(char *));
  char **at = (char **)sp_xmalloc((st->len + 2) * sizeof(char *));
  int nf = 0, nt = 0;
  char *sv = NULL;
  for (char *tok = strtok_r(cf, "/", &sv); tok; tok = strtok_r(NULL, "/", &sv)) af[nf++] = tok;
  sv = NULL;
  for (char *tok = strtok_r(ct, "/", &sv); tok; tok = strtok_r(NULL, "/", &sv)) at[nt++] = tok;
  int common = 0;
  while (common < nf && common < nt && strcmp(af[common], at[common]) == 0) common++;
  sp_sbuf sb;
  sp_sb_init(&sb);
  for (int i = common; i < nf; i++) {
    if (sb.len > 0) sp_sb_putc(&sb, '/');
    sp_sb_puts(&sb, "..");
  }
  for (int i = common; i < nt; i++) {
    if (sb.len > 0) sp_sb_putc(&sb, '/');
    sp_sb_puts(&sb, at[i]);
  }
  free(af);
  free(at);
  free(cf);
  free(ct);
  sp_val res = sp_str_cstr(sb.buf);
  free(sb.buf);
  return res;
}

sp_val sp_prim_path_is_absolute(sp_val p) {
  sp_str *ps = sp_req_str(p);
  return SP_BOOL(ps->len > 0 && ps->data[0] == '/');
}

sp_val sp_prim_path_sep(void) {
  return sp_str_lit("/", 1);
}

sp_val sp_prim_sys_exit(sp_val code, sp_val quiet) {
  int32_t ec = (int32_t)sp_num_to_exact_i64(code, "sys-exit");
  bool q = SP_IS_TRUE(quiet);
  char tag_buf[64];
  snprintf(tag_buf, sizeof(tag_buf), "%s%d", q ? "__pyret_exit_quiet__:" : "__pyret_exit__:", (int)ec);
  if (!sp_cur_try) {
    if (!q) {
      if (ec == 0) fprintf(stdout, "Exited successfully with exit code 0\n");
      else fprintf(stderr, "Exited with exit code %d\n", (int)ec);
    }
    exit(ec);
  }
  char msg_buf[64];
  if (q) msg_buf[0] = '\0';
  else snprintf(msg_buf, sizeof(msg_buf), "Exited with code %d", (int)ec);
  sp_cur_try->err_tag = "user-raise";
  sp_cur_try->err_msg = sp_xstrdup(msg_buf);
  sp_cur_try->err_payload = sp_str_cstr(tag_buf);
  sp_cur_try->is_exit = 1;
  sp_cur_try->exit_code = ec;
  sp_cur_try->quiet_exit = q ? 1 : 0;
  longjmp(sp_cur_try->buf, 1);
}

sp_val sp_prim_sys_get_cli_args(void) {
  sp_val *vals = (sp_val *)sp_xmalloc((size_t)(g_cli_argc > 0 ? g_cli_argc : 1) * sizeof(sp_val));
  for (int i = 0; i < g_cli_argc; i++) vals[i] = sp_str_cstr(g_cli_args[i]);
  sp_val res = sp_mk_raw_array((size_t)g_cli_argc, vals);
  free(vals);
  return res;
}

sp_val sp_prim_unmodeled_host(void) {
  sp_raise_err("unmodeled-host", "Unmodeled host operation");
}

static sp_val sp_ffi_unmod_0(sp_closure *c) { sp_raise_err("unmodeled-host", c->name); }
static sp_val sp_ffi_unmod_1(sp_closure *c, sp_val a0) { (void)a0; sp_raise_err("unmodeled-host", c->name); }
static sp_val sp_ffi_unmod_2(sp_closure *c, sp_val a0, sp_val a1) { (void)a0; (void)a1; sp_raise_err("unmodeled-host", c->name); }
static sp_val sp_ffi_unmod_3(sp_closure *c, sp_val a0, sp_val a1, sp_val a2) { (void)a0; (void)a1; (void)a2; sp_raise_err("unmodeled-host", c->name); }
static sp_val sp_ffi_unmod_4(sp_closure *c, sp_val a0, sp_val a1, sp_val a2, sp_val a3) { (void)a0; (void)a1; (void)a2; (void)a3; sp_raise_err("unmodeled-host", c->name); }
static sp_val sp_ffi_unmod_5(sp_closure *c, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4) { (void)a0; (void)a1; (void)a2; (void)a3; (void)a4; sp_raise_err("unmodeled-host", c->name); }
static sp_val sp_ffi_unmod_6(sp_closure *c, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4, sp_val a5) { (void)a0; (void)a1; (void)a2; (void)a3; (void)a4; (void)a5; sp_raise_err("unmodeled-host", c->name); }
static sp_val sp_ffi_unmod_N(sp_closure *c, const sp_val *argv) { (void)argv; sp_raise_err("unmodeled-host", c->name); }

sp_val sp_ffi_unmodeled_closure(int32_t arity, const char *name) {
  void *fn = NULL;
  switch (arity) {
    case 0: fn = (void *)sp_ffi_unmod_0; break;
    case 1: fn = (void *)sp_ffi_unmod_1; break;
    case 2: fn = (void *)sp_ffi_unmod_2; break;
    case 3: fn = (void *)sp_ffi_unmod_3; break;
    case 4: fn = (void *)sp_ffi_unmod_4; break;
    case 5: fn = (void *)sp_ffi_unmod_5; break;
    case 6: fn = (void *)sp_ffi_unmod_6; break;
    default: fn = (void *)sp_ffi_unmod_N; break;
  }
  return sp_mk_closure(fn, arity, 0, name, NULL);
}

static void sp_json_escape_str(sp_sbuf *sb, const char *data, size_t len) {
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
          char u[8];
          snprintf(u, sizeof(u), "\\u%04x", (unsigned)c);
          sp_sb_puts(sb, u);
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

static int sp_cmp_field_entry(const void *a, const void *b) {
  const sp_field_entry *fa = (const sp_field_entry *)a;
  const sp_field_entry *fb = (const sp_field_entry *)b;
  return strcmp(fa->name, fb->name);
}

static void sp_emit_canonical_json(sp_sbuf *sb, sp_val v, sp_arr_seen *seen) {
  if (v == SP_NOTHING) {
    sp_sb_puts(sb, "{\"kind\":\"nothing\"}");
    return;
  }
  if (SP_IS_BOOL(v)) {
    sp_sb_puts(sb, v == SP_TRUE ? "{\"kind\":\"bool\",\"val\":true}" : "{\"kind\":\"bool\",\"val\":false}");
    return;
  }
  if (SP_IS_FIX(v)) {
    char buf[96];
    snprintf(buf, sizeof(buf), "{\"kind\":\"num\",\"val\":{\"tag\":\"exact\",\"num\":\"%lld\",\"den\":\"1\"}}", (long long)SP_UNFIX(v));
    sp_sb_puts(sb, buf);
    return;
  }
  if (sp_has_tag(v, SP_TAG_BIGRAT)) {
    sp_bigrat *b = (sp_bigrat *)sp_as_obj(v);
    char *ns = mpz_get_str(NULL, 10, mpq_numref(b->q));
    char *ds = mpz_sgn(mpq_numref(b->q)) == 0 ? sp_xstrdup("1") : mpz_get_str(NULL, 10, mpq_denref(b->q));
    sp_sb_puts(sb, "{\"kind\":\"num\",\"val\":{\"tag\":\"exact\",\"num\":\"");
    sp_sb_puts(sb, ns);
    sp_sb_puts(sb, "\",\"den\":\"");
    sp_sb_puts(sb, ds);
    sp_sb_puts(sb, "\"}}");
    free(ns);
    free(ds);
    return;
  }
  if (sp_has_tag(v, SP_TAG_ROUGH)) {
    uint64_t bits = sp_double_to_bits(((sp_rough *)sp_as_obj(v))->d);
    char buf[96];
    snprintf(buf, sizeof(buf), "{\"kind\":\"num\",\"val\":{\"tag\":\"rough\",\"bits\":\"%llu\"}}", (unsigned long long)bits);
    sp_sb_puts(sb, buf);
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
    for (size_t i = 0; i < a->len; i++) {
      if (i > 0) sp_sb_putc(sb, ',');
      sp_emit_canonical_json(sb, a->data[i], &node);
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
    sp_field_entry *sorted = (sp_field_entry *)sp_xmalloc((size_t)(r->len > 0 ? r->len : 1) * sizeof(sp_field_entry));
    if (r->len > 0) {
      memcpy(sorted, r->fields, (size_t)r->len * sizeof(sp_field_entry));
      qsort(sorted, (size_t)r->len, sizeof(sp_field_entry), sp_cmp_field_entry);
    }
    sp_sb_puts(sb, "{\"kind\":\"record\",\"fields\":[");
    for (int32_t i = 0; i < r->len; i++) {
      if (i > 0) sp_sb_putc(sb, ',');
      sp_sb_puts(sb, "{\"name\":");
      sp_json_escape_str(sb, sorted[i].name, strlen(sorted[i].name));
      sp_sb_puts(sb, ",\"val\":");
      sp_emit_canonical_json(sb, sorted[i].val, seen);
      sp_sb_putc(sb, '}');
    }
    sp_sb_puts(sb, "]}");
    free(sorted);
    return;
  }
  if (sp_has_tag(v, SP_TAG_ROW)) {
    sp_row *rw = (sp_row *)sp_as_obj(v);
    sp_sb_puts(sb, "{\"kind\":\"row\",\"fields\":[");
    for (int32_t i = 0; i < rw->ncols; i++) {
      if (i > 0) sp_sb_putc(sb, ',');
      sp_str *cs = sp_req_str(rw->cols[i]);
      sp_sb_puts(sb, "{\"name\":");
      sp_json_escape_str(sb, cs->data, cs->len);
      sp_sb_puts(sb, ",\"val\":");
      sp_emit_canonical_json(sb, rw->vals[i], seen);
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
      sp_str *cs = sp_req_str(t->cols[c]);
      sp_json_escape_str(sb, cs->data, cs->len);
    }
    sp_sb_puts(sb, "],\"rows\":[");
    for (int32_t r = 0; r < t->nrows; r++) {
      if (r > 0) sp_sb_putc(sb, ',');
      sp_sb_putc(sb, '[');
      for (int32_t c = 0; c < t->ncols; c++) {
        if (c > 0) sp_sb_putc(sb, ',');
        sp_emit_canonical_json(sb, t->rows[r][c], seen);
      }
      sp_sb_putc(sb, ']');
    }
    sp_sb_puts(sb, "]}");
    return;
  }
  if (sp_has_tag(v, SP_TAG_ADT)) {
    sp_adt *a = (sp_adt *)sp_as_obj(v);
    char hdr[64];
    snprintf(hdr, sizeof(hdr), "{\"kind\":\"adt\",\"adtId\":%d,\"varIdx\":%d,\"fields\":[", a->adt_id, a->var_idx);
    sp_sb_puts(sb, hdr);
    for (int32_t i = 0; i < a->nargs; i++) {
      if (i > 0) sp_sb_putc(sb, ',');
      sp_emit_canonical_json(sb, a->fields[i], seen);
    }
    sp_sb_puts(sb, "]}");
    return;
  }
  if (sp_has_tag(v, SP_TAG_OPAQUE)) {
    sp_opaque *o = (sp_opaque *)sp_as_obj(v);
    sp_sb_puts(sb, "{\"kind\":\"opaque\",\"tag\":");
    sp_json_escape_str(sb, o->type_name ? o->type_name : "", o->type_name ? strlen(o->type_name) : 0);
    sp_sb_putc(sb, '}');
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

static int sp_print_check_summary(void) {
  sp_check_item *rev = NULL;
  size_t len = 0, cap = 0;
  bool found = false;
  for (size_t i = 0; i < g_store_len; i++) {
    sp_val c = g_store_cells[i];
    if (!sp_has_tag(c, SP_TAG_REF)) continue;
    sp_ref *r = (sp_ref *)sp_as_obj(c);
    if (!r->has_val) continue;
    sp_val cur = r->val;
    len = 0;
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
          if (len == cap) {
            cap = cap ? cap * 2 : 32;
            rev = (sp_check_item *)sp_xrealloc(rev, cap * sizeof(sp_check_item));
          }
          rev[len].block_name = sp_has_tag(rec->elems[0], SP_TAG_STR) ? ((sp_str *)sp_as_obj(rec->elems[0]))->data : "";
          rev[len].loc = sp_has_tag(rec->elems[1], SP_TAG_STR) ? ((sp_str *)sp_as_obj(rec->elems[1]))->data : "";
          rev[len].passed = (rec->elems[2] == SP_TRUE);
          rev[len].message = sp_has_tag(rec->elems[3], SP_TAG_STR) ? ((sp_str *)sp_as_obj(rec->elems[3]))->data : "";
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
  if (!found || len == 0) {
    free(rev);
    return 0;
  }
  size_t passed = 0, failed = 0;
  for (size_t i = 0; i < len; i++) {
    if (rev[i].passed) passed++;
    else failed++;
  }
  if (failed == 0) {
    if (len == 1) fprintf(stdout, "Looks shipshape, your test passed, mate!\n");
    else fprintf(stdout, "Looks shipshape, all %zu tests passed, mate!\n", len);
  } else {
    for (size_t idx = len; idx > 0; idx--) {
      const sp_check_item *it = &rev[idx - 1];
      if (!it->passed) {
        fprintf(stdout, "Check block: %s\n  Test at %s failed: %s\n", it->block_name, it->loc, it->message);
      }
    }
    fprintf(stdout, "%zu passed, %zu failed in %zu total tests.\n", passed, failed, len);
  }
  free(rev);
  return failed > 0 ? 1 : 0;
}

int sp_rt_finish(sp_val main_val) {
  if (g_canonical_json_mode) {
    sp_sbuf sb;
    sp_sb_init(&sb);
    sp_sb_puts(&sb, "{\"status\":\"val\",\"value\":");
    sp_emit_canonical_json(&sb, main_val, NULL);
    sp_sb_puts(&sb, "}\n");
    fwrite(sb.buf, 1, sb.len, stdout);
    fflush(stdout);
    free(sb.buf);
    return 0;
  }
  return sp_print_check_summary();
}

int sp_rt_run_main(sp_val (*entry_fn)(void)) {
  sp_try_frame root;
  memset(&root, 0, sizeof(root));
  root.prev = NULL;
  sp_cur_try = &root;
  if (setjmp(root.buf) == 0) {
    sp_val ans = entry_fn();
    sp_cur_try = NULL;
    return sp_rt_finish(ans);
  }
  sp_cur_try = NULL;
  if (g_canonical_json_mode) {
    sp_sbuf sb;
    sp_sb_init(&sb);
    sp_sb_puts(&sb, "{\"status\":\"dyn-err\",\"err\":");
    const char *tag = root.err_tag ? root.err_tag : "user-raise";
    sp_json_escape_str(&sb, tag, strlen(tag));
    sp_sb_puts(&sb, "}\n");
    fwrite(sb.buf, 1, sb.len, stdout);
    fflush(stdout);
    free(sb.buf);
    return 0;
  }
  sp_print_check_summary();
  if (root.is_exit) {
    if (!root.quiet_exit) {
      if (root.exit_code == 0) fprintf(stdout, "Exited successfully with exit code 0\n");
      else fprintf(stderr, "Exited with exit code %d\n", (int)root.exit_code);
    }
    return (int)root.exit_code;
  }
  fprintf(stderr, "The run ended in error: %s\n", root.err_msg ? root.err_msg : (root.err_tag ? root.err_tag : "error"));
  return 1;
}
