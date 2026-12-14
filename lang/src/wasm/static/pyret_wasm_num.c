#include "pyret_wasm_rt.h"

typedef struct {
  sp_bigint *num;
  sp_bigint *den;
} sp_rat_parts;

static bool g_rng_seeded = false;
static uint64_t g_rng_state = 123456789ULL;

static inline uint64_t sp_double_to_bits(double d) {
  uint64_t b = 0;
  __builtin_memcpy(&b, &d, sizeof(uint64_t));
  return b;
}

static inline double sp_bits_to_double(uint64_t b) {
  double d = 0.0;
  __builtin_memcpy(&d, &b, sizeof(double));
  return d;
}

static inline bool sp_bits_is_nan_or_inf(uint64_t b) {
  return (b & 0x7FF0000000000000ULL) == 0x7FF0000000000000ULL;
}

static inline bool sp_double_isfinite(double d) {
  return !sp_bits_is_nan_or_inf(sp_double_to_bits(d));
}

static inline bool sp_double_signbit(double d) {
  return (sp_double_to_bits(d) >> 63) != 0;
}

static double sp_ldexp_double(double base, int64_t exp) {
  if (base == 0.0 || !sp_double_isfinite(base)) return base;
  while (exp > 0) {
    int64_t step = exp > 1023 ? 1023 : exp;
    uint64_t pbits = (uint64_t)(1023 + step) << 52;
    base *= sp_bits_to_double(pbits);
    exp -= step;
    if (!sp_double_isfinite(base)) break;
  }
  while (exp < 0) {
    int64_t step = (-exp) > 1022 ? 1022 : (-exp);
    uint64_t pbits = (uint64_t)(1023 - step) << 52;
    base *= sp_bits_to_double(pbits);
    exp += step;
    if (base == 0.0) break;
  }
  return base;
}

typedef struct {
  sp_obj hdr;
  int32_t sign;
  uint32_t len;
  uint32_t limbs[1];
} sp_static_bi1;

static sp_static_bi1 g_static_bi_zero = {
  { SP_TAG_BIGINT, 0U, 0U, 32U, 0ULL }, 0, 0U, { 0U }
};

static sp_static_bi1 g_static_bi_pos_one = {
  { SP_TAG_BIGINT, 0U, 0U, 32U, 0ULL }, 1, 1U, { 1U }
};

static sp_static_bi1 g_static_bi_neg_one = {
  { SP_TAG_BIGINT, 0U, 0U, 32U, 0ULL }, -1, 1U, { 1U }
};

static sp_bigint *bi_alloc(uint32_t cap) {
  sp_bigint *z = (sp_bigint *)sp_alloc_obj(
    SP_TAG_BIGINT,
    sizeof(sp_bigint) + (size_t)cap * sizeof(uint32_t)
  );
  z->sign = 0;
  z->len = 0;
  return z;
}

static void bi_trim(sp_bigint *z) {
  while (z->len > 0 && z->limbs[z->len - 1] == 0U) {
    z->len--;
  }
  if (z->len == 0 && z->sign != 0) {
    z->sign = 0;
  }
}

static sp_bigint *bi_zero(void) {
  return (sp_bigint *)(void *)&g_static_bi_zero;
}

static sp_bigint *bi_from_u32(int32_t sign, uint32_t v) {
  if (v == 0U || sign == 0) return bi_zero();
  if (v == 1U) {
    return (sp_bigint *)(void *)(sign < 0 ? &g_static_bi_neg_one : &g_static_bi_pos_one);
  }
  sp_bigint *z = bi_alloc(1);
  z->sign = sign < 0 ? -1 : 1;
  z->len = 1;
  z->limbs[0] = v;
  return z;
}

static sp_bigint *bi_one(void) {
  return (sp_bigint *)(void *)&g_static_bi_pos_one;
}

static sp_bigint *bi_from_u64(int32_t sign, uint64_t mag) {
  if (mag == 0ULL || sign == 0) return bi_zero();
  uint32_t lo = (uint32_t)mag;
  uint32_t hi = (uint32_t)(mag >> 32);
  if (hi == 0U) return bi_from_u32(sign, lo);
  sp_bigint *z = bi_alloc(2);
  z->sign = sign < 0 ? -1 : 1;
  z->len = 2;
  z->limbs[0] = lo;
  z->limbs[1] = hi;
  return z;
}

static sp_bigint *bi_from_i64(int64_t n) {
  if (n == 0) return bi_zero();
  if (n < 0) {
    uint64_t mag = 0ULL - (uint64_t)n;
    return bi_from_u64(-1, mag);
  }
  return bi_from_u64(1, (uint64_t)n);
}

static sp_bigint *bi_clone_sign(const sp_bigint *a, int32_t new_sign) {
  if (a->len == 0 || new_sign == 0) return bi_zero();
  int32_t ns = new_sign < 0 ? -1 : 1;
  if (a->len == 1 && a->limbs[0] == 1U) {
    return (sp_bigint *)(void *)(ns < 0 ? &g_static_bi_neg_one : &g_static_bi_pos_one);
  }
  sp_bigint *z = bi_alloc(a->len);
  z->sign = ns;
  z->len = a->len;
  __builtin_memcpy(z->limbs, a->limbs, (size_t)a->len * sizeof(uint32_t));
  return z;
}

static inline sp_bigint *bi_abs(const sp_bigint *a) {
  if (a->len == 0) return bi_zero();
  if (a->sign > 0) return (sp_bigint *)a;
  return bi_clone_sign(a, 1);
}

static inline sp_bigint *bi_neg(const sp_bigint *a) {
  if (a->len == 0) return bi_zero();
  return bi_clone_sign(a, -a->sign);
}

static inline bool bi_is_zero(const sp_bigint *a) {
  return a->len == 0;
}

static inline bool bi_is_pos_one(const sp_bigint *a) {
  return a->sign == 1 && a->len == 1 && a->limbs[0] == 1U;
}

static inline bool bi_is_odd(const sp_bigint *a) {
  return a->len > 0 && ((a->limbs[0] & 1U) != 0U);
}

static bool bi_fits_u32(const sp_bigint *a, uint32_t *out) {
  if (a->len == 0) {
    *out = 0U;
    return true;
  }
  if (a->sign > 0 && a->len == 1) {
    *out = a->limbs[0];
    return true;
  }
  return false;
}

static bool bi_fits_i64(const sp_bigint *a, int64_t *out) {
  if (a->len == 0) {
    *out = 0;
    return true;
  }
  if (a->len > 2) return false;
  uint64_t mag = (uint64_t)a->limbs[0] | (a->len == 2 ? ((uint64_t)a->limbs[1] << 32) : 0ULL);
  if (a->sign > 0) {
    if (mag > 0x7FFFFFFFFFFFFFFFULL) return false;
    *out = (int64_t)mag;
    return true;
  }
  if (mag > 0x8000000000000000ULL) return false;
  if (mag == 0x8000000000000000ULL) {
    *out = (-9223372036854775807LL - 1LL);
  } else {
    *out = -(int64_t)mag;
  }
  return true;
}

static sp_val bi_to_val(sp_bigint *z) {
  bi_trim(z);
  if (z->len == 0) return SP_FIX(0);
  if (z->len == 1) {
    uint32_t w = z->limbs[0];
    if (z->sign > 0 && w <= 0x7FFFFFFFU) {
      return SP_FIX((int32_t)w);
    }
    if (z->sign < 0 && w <= 0x80000000U) {
      int32_t sv = (w == 0x80000000U) ? (-2147483647 - 1) : -(int32_t)w;
      return SP_FIX(sv);
    }
  }
  return SP_PTR_VAL(z);
}

static uint32_t bi_bitlen(const sp_bigint *a) {
  if (a->len == 0) return 0U;
  uint32_t top = a->limbs[a->len - 1];
  return (a->len - 1U) * 32U + (32U - (uint32_t)__builtin_clz(top));
}

static int bi_ucmp(const sp_bigint *a, const sp_bigint *b) {
  if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
  for (uint32_t i = a->len; i > 0; i--) {
    uint32_t x = a->limbs[i - 1];
    uint32_t y = b->limbs[i - 1];
    if (x != y) return (x < y) ? -1 : 1;
  }
  return 0;
}

static int bi_cmp(const sp_bigint *a, const sp_bigint *b) {
  if (a->sign != b->sign) return (a->sign < b->sign) ? -1 : 1;
  if (a->sign == 0) return 0;
  int uc = bi_ucmp(a, b);
  return a->sign > 0 ? uc : -uc;
}

static sp_bigint *bi_uadd(const sp_bigint *a, const sp_bigint *b, int32_t sign) {
  if (a->len < b->len) {
    const sp_bigint *t = a;
    a = b;
    b = t;
  }
  if (a->len == 0) return bi_zero();
  sp_bigint *z = bi_alloc(a->len + 1U);
  uint64_t carry = 0ULL;
  for (uint32_t i = 0; i < b->len; i++) {
    uint64_t s = (uint64_t)a->limbs[i] + (uint64_t)b->limbs[i] + carry;
    z->limbs[i] = (uint32_t)s;
    carry = s >> 32;
  }
  for (uint32_t i = b->len; i < a->len; i++) {
    uint64_t s = (uint64_t)a->limbs[i] + carry;
    z->limbs[i] = (uint32_t)s;
    carry = s >> 32;
  }
  z->len = a->len;
  if (carry != 0ULL) {
    z->limbs[z->len++] = (uint32_t)carry;
  }
  z->sign = sign;
  bi_trim(z);
  return z;
}

static sp_bigint *bi_usub(const sp_bigint *a, const sp_bigint *b, int32_t sign) {
  sp_bigint *z = bi_alloc(a->len);
  uint64_t borrow = 0ULL;
  for (uint32_t i = 0; i < b->len; i++) {
    uint64_t d = (uint64_t)a->limbs[i] - (uint64_t)b->limbs[i] - borrow;
    z->limbs[i] = (uint32_t)d;
    borrow = (d >> 63) & 1ULL;
  }
  for (uint32_t i = b->len; i < a->len; i++) {
    uint64_t d = (uint64_t)a->limbs[i] - borrow;
    z->limbs[i] = (uint32_t)d;
    borrow = (d >> 63) & 1ULL;
  }
  z->len = a->len;
  z->sign = sign;
  bi_trim(z);
  return z;
}

static sp_bigint *bi_add(const sp_bigint *a, const sp_bigint *b) {
  if (a->len == 0) return (sp_bigint *)b;
  if (b->len == 0) return (sp_bigint *)a;
  if (a->sign == b->sign) {
    return bi_uadd(a, b, a->sign);
  }
  int c = bi_ucmp(a, b);
  if (c == 0) return bi_zero();
  if (c > 0) return bi_usub(a, b, a->sign);
  return bi_usub(b, a, b->sign);
}

static sp_bigint *bi_sub(const sp_bigint *a, const sp_bigint *b) {
  if (b->len == 0) return (sp_bigint *)a;
  if (a->len == 0) return bi_neg(b);
  if (a->sign != b->sign) {
    return bi_uadd(a, b, a->sign);
  }
  int c = bi_ucmp(a, b);
  if (c == 0) return bi_zero();
  if (c > 0) return bi_usub(a, b, a->sign);
  return bi_usub(b, a, -a->sign);
}

static sp_bigint *bi_umul_add_u32(const sp_bigint *a, uint32_t m, uint32_t addend) {
  if (a->len == 0 || m == 0U) {
    return addend == 0U ? bi_zero() : bi_from_u32(1, addend);
  }
  sp_bigint *z = bi_alloc(a->len + 1U);
  uint64_t carry = addend;
  for (uint32_t i = 0; i < a->len; i++) {
    uint64_t p = (uint64_t)a->limbs[i] * (uint64_t)m + carry;
    z->limbs[i] = (uint32_t)p;
    carry = p >> 32;
  }
  z->len = a->len;
  if (carry != 0ULL) {
    z->limbs[z->len++] = (uint32_t)carry;
  }
  z->sign = a->sign != 0 ? a->sign : 1;
  bi_trim(z);
  return z;
}

static sp_bigint *bi_mul(const sp_bigint *a, const sp_bigint *b) {
  if (a->len == 0 || b->len == 0) return bi_zero();
  sp_bigint *z = bi_alloc(a->len + b->len);
  z->len = a->len + b->len;
  z->sign = (a->sign == b->sign) ? 1 : -1;
  for (uint32_t i = 0; i < a->len; i++) {
    uint64_t ai = a->limbs[i];
    if (ai == 0ULL) continue;
    uint64_t carry = 0ULL;
    for (uint32_t j = 0; j < b->len; j++) {
      uint64_t p = ai * (uint64_t)b->limbs[j] + (uint64_t)z->limbs[i + j] + carry;
      z->limbs[i + j] = (uint32_t)p;
      carry = p >> 32;
    }
    z->limbs[i + b->len] = (uint32_t)((uint64_t)z->limbs[i + b->len] + carry);
  }
  bi_trim(z);
  return z;
}

static sp_bigint *bi_shl_bits(const sp_bigint *a, uint32_t bits) {
  if (a->len == 0 || bits == 0U) return (sp_bigint *)a;
  uint32_t word_shift = bits >> 5;
  uint32_t bit_shift = bits & 31U;
  sp_bigint *z = bi_alloc(a->len + word_shift + (bit_shift ? 1U : 0U));
  z->sign = a->sign;
  if (bit_shift == 0U) {
    __builtin_memcpy(z->limbs + word_shift, a->limbs, (size_t)a->len * sizeof(uint32_t));
    z->len = a->len + word_shift;
  } else {
    uint32_t carry = 0U;
    for (uint32_t i = 0; i < a->len; i++) {
      uint32_t cur = a->limbs[i];
      z->limbs[word_shift + i] = (cur << bit_shift) | carry;
      carry = cur >> (32U - bit_shift);
    }
    z->len = a->len + word_shift;
    if (carry != 0U) {
      z->limbs[z->len++] = carry;
    }
  }
  bi_trim(z);
  return z;
}

static sp_bigint *bi_ushr_bits(const sp_bigint *a, uint32_t bits) {
  if (a->len == 0) return bi_zero();
  if (bits == 0U) return bi_abs(a);
  uint32_t word_shift = bits >> 5;
  if (word_shift >= a->len) return bi_zero();
  uint32_t bit_shift = bits & 31U;
  uint32_t out_len = a->len - word_shift;
  sp_bigint *z = bi_alloc(out_len);
  z->sign = 1;
  z->len = out_len;
  if (bit_shift == 0U) {
    __builtin_memcpy(z->limbs, a->limbs + word_shift, (size_t)out_len * sizeof(uint32_t));
  } else {
    for (uint32_t i = 0; i < out_len; i++) {
      uint32_t lo = a->limbs[word_shift + i] >> bit_shift;
      uint32_t hi = (i + 1U < out_len) ? (a->limbs[word_shift + i + 1U] << (32U - bit_shift)) : 0U;
      z->limbs[i] = lo | hi;
    }
  }
  bi_trim(z);
  return z;
}

static sp_bigint *bi_udivmod_u32(const sp_bigint *a, uint32_t d, uint32_t *out_rem) {
  if (a->len == 0) {
    if (out_rem) *out_rem = 0U;
    return bi_zero();
  }
  sp_bigint *q = bi_alloc(a->len);
  q->len = a->len;
  q->sign = 1;
  uint64_t rem = 0ULL;
  for (uint32_t i = a->len; i > 0; i--) {
    uint64_t cur = (rem << 32) | (uint64_t)a->limbs[i - 1];
    q->limbs[i - 1] = (uint32_t)(cur / (uint64_t)d);
    rem = cur % (uint64_t)d;
  }
  bi_trim(q);
  if (out_rem) *out_rem = (uint32_t)rem;
  return q;
}

static void bi_udivmod(const sp_bigint *u, const sp_bigint *v, sp_bigint **out_q, sp_bigint **out_r) {
  if (v->len == 0) {
    sp_raise_err("div-by-zero", "Division by zero");
  }
  if (u->len == 0) {
    if (out_q) *out_q = bi_zero();
    if (out_r) *out_r = bi_zero();
    return;
  }
  int cmp = bi_ucmp(u, v);
  if (cmp < 0) {
    if (out_q) *out_q = bi_zero();
    if (out_r) *out_r = bi_abs(u);
    return;
  }
  if (cmp == 0) {
    if (out_q) *out_q = bi_one();
    if (out_r) *out_r = bi_zero();
    return;
  }
  if (v->len == 1) {
    uint32_t rem32 = 0U;
    sp_bigint *q = bi_udivmod_u32(u, v->limbs[0], &rem32);
    if (out_q) *out_q = q;
    if (out_r) *out_r = bi_from_u32(1, rem32);
    return;
  }

  uint32_t m = u->len;
  uint32_t n = v->len;
  uint32_t s = (uint32_t)__builtin_clz(v->limbs[n - 1]);

  sp_bytes_obj *vn_buf = sp_alloc_bytes((size_t)n * sizeof(uint32_t));
  sp_bytes_obj *un_buf = sp_alloc_bytes((size_t)(m + 1U) * sizeof(uint32_t));
  uint32_t *vn = (uint32_t *)(void *)vn_buf->data;
  uint32_t *un = (uint32_t *)(void *)un_buf->data;

  if (s > 0U) {
    for (uint32_t i = n - 1U; i > 0U; i--) {
      vn[i] = (v->limbs[i] << s) | (v->limbs[i - 1U] >> (32U - s));
    }
    vn[0] = v->limbs[0] << s;

    un[m] = u->limbs[m - 1U] >> (32U - s);
    for (uint32_t i = m - 1U; i > 0U; i--) {
      un[i] = (u->limbs[i] << s) | (u->limbs[i - 1U] >> (32U - s));
    }
    un[0] = u->limbs[0] << s;
  } else {
    __builtin_memcpy(vn, v->limbs, (size_t)n * sizeof(uint32_t));
    __builtin_memcpy(un, u->limbs, (size_t)m * sizeof(uint32_t));
    un[m] = 0U;
  }

  uint32_t qlen = m - n + 1U;
  sp_bigint *q = out_q ? bi_alloc(qlen) : NULL;
  if (q) {
    q->len = qlen;
    q->sign = 1;
  }

  for (uint32_t jj = qlen; jj > 0U; jj--) {
    uint32_t j = jj - 1U;
    uint64_t num_hi = ((uint64_t)un[j + n] << 32) | (uint64_t)un[j + n - 1U];
    uint64_t qhat = num_hi / (uint64_t)vn[n - 1U];
    uint64_t rhat = num_hi % (uint64_t)vn[n - 1U];

    while (qhat >= 0x100000000ULL ||
           (qhat * (uint64_t)vn[n - 2U] > ((rhat << 32) | (uint64_t)un[j + n - 2U]))) {
      qhat--;
      rhat += (uint64_t)vn[n - 1U];
      if (rhat >= 0x100000000ULL) break;
    }

    uint64_t mul_carry = 0ULL;
    uint64_t sub_borrow = 0ULL;
    for (uint32_t i = 0; i < n; i++) {
      uint64_t p = qhat * (uint64_t)vn[i] + mul_carry;
      mul_carry = p >> 32;
      uint32_t p_lo = (uint32_t)p;
      uint64_t diff = (uint64_t)un[j + i] - (uint64_t)p_lo - sub_borrow;
      un[j + i] = (uint32_t)diff;
      sub_borrow = (diff >> 63) & 1ULL;
    }
    uint64_t diff_top = (uint64_t)un[j + n] - mul_carry - sub_borrow;
    un[j + n] = (uint32_t)diff_top;
    bool underflow = ((diff_top >> 63) & 1ULL) != 0ULL;

    if (underflow) {
      qhat--;
      uint64_t c = 0ULL;
      for (uint32_t i = 0; i < n; i++) {
        uint64_t sum = (uint64_t)un[j + i] + (uint64_t)vn[i] + c;
        un[j + i] = (uint32_t)sum;
        c = sum >> 32;
      }
      un[j + n] = (uint32_t)((uint64_t)un[j + n] + c);
    }

    if (q) {
      q->limbs[j] = (uint32_t)qhat;
    }
  }

  if (q) {
    bi_trim(q);
    *out_q = q;
  }

  if (out_r) {
    sp_bigint *r = bi_alloc(n);
    r->len = n;
    r->sign = 1;
    if (s > 0U) {
      for (uint32_t i = 0; i + 1U < n; i++) {
        r->limbs[i] = (un[i] >> s) | (un[i + 1U] << (32U - s));
      }
      r->limbs[n - 1U] = un[n - 1U] >> s;
    } else {
      __builtin_memcpy(r->limbs, un, (size_t)n * sizeof(uint32_t));
    }
    bi_trim(r);
    *out_r = r;
  }
}

static void bi_tdiv_qr(const sp_bigint *a, const sp_bigint *b, sp_bigint **out_q, sp_bigint **out_r) {
  sp_bigint *q = NULL;
  sp_bigint *r = NULL;
  bi_udivmod(a, b, out_q ? &q : NULL, out_r ? &r : NULL);
  if (out_q) {
    int32_t qs = (a->sign == b->sign) ? 1 : -1;
    if (q->len > 0 && q->sign != qs) q = bi_clone_sign(q, qs);
    *out_q = q;
  }
  if (out_r) {
    if (r->len > 0 && r->sign != a->sign) r = bi_clone_sign(r, a->sign);
    *out_r = r;
  }
}

static sp_bigint *bi_fdiv_q(const sp_bigint *a, const sp_bigint *b) {
  sp_bigint *q = NULL;
  sp_bigint *r = NULL;
  bi_tdiv_qr(a, b, &q, &r);
  if (r->len > 0 && ((a->sign < 0) != (b->sign < 0))) {
    sp_bigint *one = bi_one();
    q = bi_sub(q, one);
  }
  return q;
}

static sp_bigint *bi_cdiv_q(const sp_bigint *a, const sp_bigint *b) {
  sp_bigint *q = NULL;
  sp_bigint *r = NULL;
  bi_tdiv_qr(a, b, &q, &r);
  if (r->len > 0 && ((a->sign < 0) == (b->sign < 0))) {
    sp_bigint *one = bi_one();
    q = bi_add(q, one);
  }
  return q;
}

static uint64_t u64_gcd(uint64_t a, uint64_t b) {
  while (b != 0ULL) {
    uint64_t t = a % b;
    a = b;
    b = t;
  }
  return a;
}

static sp_bigint *bi_gcd(const sp_bigint *a, const sp_bigint *b) {
  if (a->len == 0) return bi_abs(b);
  if (b->len == 0) return bi_abs(a);
  sp_bigint *u = bi_abs(a);
  sp_bigint *v = bi_abs(b);
  while (v->len != 0) {
    if (u->len <= 2 && v->len <= 2) {
      uint64_t uu = (uint64_t)u->limbs[0] | (u->len == 2 ? ((uint64_t)u->limbs[1] << 32) : 0ULL);
      uint64_t vv = (uint64_t)v->limbs[0] | (v->len == 2 ? ((uint64_t)v->limbs[1] << 32) : 0ULL);
      return bi_from_u64(1, u64_gcd(uu, vv));
    }
    sp_bigint *rem = NULL;
    bi_udivmod(u, v, NULL, &rem);
    u = v;
    v = rem;
  }
  return u;
}

static sp_bigint *bi_pow_u32(const sp_bigint *base, uint32_t exp) {
  if (exp == 0U) return bi_one();
  if (base->len == 0) return bi_zero();
  if (exp == 1U) return bi_clone_sign(base, base->sign);
  int32_t res_sign = (base->sign < 0 && (exp & 1U) != 0U) ? -1 : 1;
  sp_bigint *cur = bi_abs(base);
  sp_bigint *acc = bi_one();
  uint32_t e = exp;
  while (e > 0U) {
    if ((e & 1U) != 0U) {
      acc = bi_mul(acc, cur);
    }
    e >>= 1;
    if (e > 0U) {
      cur = bi_mul(cur, cur);
    }
  }
  if (acc->len > 0 && acc->sign != res_sign) acc = bi_clone_sign(acc, res_sign);
  return acc;
}

static sp_bigint *bi_pow10(uint32_t exp) {
  if (exp == 0U) return bi_one();
  sp_bigint *ten = bi_from_u32(1, 10U);
  return bi_pow_u32(ten, exp);
}

static sp_bigint *bi_nth_root(const sp_bigint *m, uint32_t k, bool *out_exact) {
  if (m->len == 0) {
    if (out_exact) *out_exact = true;
    return bi_zero();
  }
  if (bi_is_pos_one(m) || k <= 1U) {
    if (out_exact) *out_exact = true;
    return bi_abs(m);
  }
  uint32_t bits = bi_bitlen(m);
  uint32_t init_shift = (bits + k - 1U) / k;
  sp_bigint *x = bi_shl_bits(bi_one(), init_shift);
  for (;;) {
    sp_bigint *xk1 = (k == 2U) ? x : bi_pow_u32(x, k - 1U);
    sp_bigint *q = NULL;
    bi_udivmod(m, xk1, &q, NULL);
    sp_bigint *x_next;
    if (k == 2U) {
      x_next = bi_ushr_bits(bi_uadd(x, q, 1), 1U);
    } else {
      sp_bigint *kx = bi_umul_add_u32(x, k - 1U, 0U);
      sp_bigint *sum = bi_uadd(kx, q, 1);
      x_next = bi_udivmod_u32(sum, k, NULL);
    }
    if (bi_ucmp(x_next, x) >= 0) break;
    x = x_next;
  }
  if (out_exact) {
    sp_bigint *pk = bi_pow_u32(x, k);
    *out_exact = (bi_ucmp(pk, m) == 0);
  }
  return x;
}

static bool bi_parse_dec_range(const char *s, size_t len, sp_bigint **out) {
  size_t pos = 0;
  int32_t sign = 1;
  if (pos < len && (s[pos] == '-' || s[pos] == '+')) {
    if (s[pos] == '-') sign = -1;
    pos++;
  }
  if (pos >= len) return false;
  for (size_t i = pos; i < len; i++) {
    if (s[i] < '0' || s[i] > '9') return false;
  }
  while (pos < len && s[pos] == '0') pos++;
  if (pos >= len) {
    *out = bi_zero();
    return true;
  }
  sp_bigint *acc = bi_zero();
  while (pos < len) {
    size_t rem = len - pos;
    size_t chunk_len = rem > 9U ? 9U : rem;
    uint32_t mul = 1U;
    uint32_t val = 0U;
    for (size_t i = 0; i < chunk_len; i++) {
      mul *= 10U;
      val = val * 10U + (uint32_t)(s[pos + i] - '0');
    }
    acc = bi_umul_add_u32(acc, mul, val);
    pos += chunk_len;
  }
  if (acc->len > 0 && acc->sign != sign) acc = bi_clone_sign(acc, sign);
  *out = acc;
  return true;
}

static size_t sp_u64_to_dec(uint64_t v, char *buf) {
  if (v == 0ULL) {
    buf[0] = '0';
    return 1U;
  }
  char rev[24];
  size_t n = 0;
  while (v > 0ULL) {
    rev[n++] = (char)('0' + (v % 10ULL));
    v /= 10ULL;
  }
  for (size_t i = 0; i < n; i++) {
    buf[i] = rev[n - 1U - i];
  }
  return n;
}

static size_t sp_i64_to_dec(int64_t v, char *buf) {
  if (v < 0) {
    buf[0] = '-';
    uint64_t mag = 0ULL - (uint64_t)v;
    return 1U + sp_u64_to_dec(mag, buf + 1);
  }
  return sp_u64_to_dec((uint64_t)v, buf);
}

static sp_bytes_obj *bi_format_dec_bytes(const sp_bigint *z) {
  if (z->len == 0) {
    sp_bytes_obj *b = sp_alloc_bytes(1);
    b->data[0] = '0';
    b->data[1] = '\0';
    return b;
  }
  if (z->len <= 2) {
    uint64_t mag = (uint64_t)z->limbs[0] | (z->len == 2 ? ((uint64_t)z->limbs[1] << 32) : 0ULL);
    char tmp[32];
    size_t pos = 0;
    if (z->sign < 0) tmp[pos++] = '-';
    pos += sp_u64_to_dec(mag, tmp + pos);
    sp_bytes_obj *b = sp_alloc_bytes(pos);
    __builtin_memcpy(b->data, tmp, pos);
    b->data[pos] = '\0';
    return b;
  }
  uint32_t max_chunks = z->len * 2U + 2U;
  sp_bytes_obj *cbuf = sp_alloc_bytes((size_t)max_chunks * sizeof(uint32_t));
  uint32_t *chunks = (uint32_t *)(void *)cbuf->data;
  uint32_t nchunks = 0U;
  sp_bigint *cur = bi_abs(z);
  while (cur->len > 0) {
    uint32_t rem = 0U;
    cur = bi_udivmod_u32(cur, 1000000000U, &rem);
    chunks[nchunks++] = rem;
  }
  char head_buf[16];
  size_t head_len = sp_u64_to_dec((uint64_t)chunks[nchunks - 1U], head_buf);
  size_t total_len = (z->sign < 0 ? 1U : 0U) + head_len + (size_t)(nchunks - 1U) * 9U;
  sp_bytes_obj *out = sp_alloc_bytes(total_len);
  size_t pos = 0;
  if (z->sign < 0) out->data[pos++] = '-';
  __builtin_memcpy(out->data + pos, head_buf, head_len);
  pos += head_len;
  for (uint32_t i = nchunks - 1U; i > 0U; i--) {
    uint32_t c = chunks[i - 1U];
    for (int d = 8; d >= 0; d--) {
      out->data[pos + (size_t)d] = (uint8_t)('0' + (c % 10U));
      c /= 10U;
    }
    pos += 9U;
  }
  out->data[pos] = '\0';
  return out;
}

static sp_rat_parts rat_from_exact(sp_val v) {
  if (SP_IS_FIX(v)) {
    sp_rat_parts p;
    p.num = bi_from_i64((int64_t)SP_UNFIX(v));
    p.den = bi_one();
    return p;
  }
  if (sp_has_tag(v, SP_TAG_BIGINT)) {
    sp_rat_parts p;
    p.num = (sp_bigint *)sp_as_obj(v);
    p.den = bi_one();
    return p;
  }
  if (sp_has_tag(v, SP_TAG_BIGRAT)) {
    sp_bigrat *r = (sp_bigrat *)sp_as_obj(v);
    sp_rat_parts p;
    p.num = r->num;
    p.den = r->den;
    return p;
  }
  sp_raise_err("domain-error", "Expected exact number");
}

static sp_rat_parts rat_reduce_parts(sp_bigint *num, sp_bigint *den) {
  if (den->len == 0) {
    sp_raise_err("div-by-zero", "Division by zero");
  }
  if (num->len == 0) {
    sp_rat_parts p = {bi_zero(), bi_one()};
    return p;
  }
  if (den->sign < 0) {
    num = bi_neg(num);
    den = bi_abs(den);
  }
  if (!bi_is_pos_one(den)) {
    sp_bigint *g = bi_gcd(num, den);
    if (!bi_is_pos_one(g)) {
      int32_t ns = num->sign;
      sp_bigint *qn = NULL;
      sp_bigint *qd = NULL;
      bi_udivmod(num, g, &qn, NULL);
      bi_udivmod(den, g, &qd, NULL);
      if (qn->len > 0 && qn->sign != ns) qn = bi_clone_sign(qn, ns);
      num = qn;
      den = qd;
    }
  }
  sp_rat_parts p = {num, den};
  return p;
}

static sp_val rat_parts_to_val(sp_rat_parts p) {
  if (bi_is_pos_one(p.den)) {
    return bi_to_val(p.num);
  }
  sp_bigrat *r = (sp_bigrat *)sp_alloc_obj(SP_TAG_BIGRAT, sizeof(sp_bigrat));
  r->num = p.num;
  r->den = p.den;
  return SP_PTR_VAL(r);
}

static sp_val rat_canonical_val(sp_bigint *num, sp_bigint *den) {
  return rat_parts_to_val(rat_reduce_parts(num, den));
}

static sp_rat_parts rat_add_parts(sp_rat_parts a, sp_rat_parts b) {
  if (bi_is_zero(a.num)) return b;
  if (bi_is_zero(b.num)) return a;
  if (bi_is_pos_one(a.den) && bi_is_pos_one(b.den)) {
    sp_rat_parts r = {bi_add(a.num, b.num), bi_one()};
    return r;
  }
  sp_bigint *n = bi_add(bi_mul(a.num, b.den), bi_mul(b.num, a.den));
  sp_bigint *d = bi_mul(a.den, b.den);
  return rat_reduce_parts(n, d);
}

static sp_rat_parts rat_sub_parts(sp_rat_parts a, sp_rat_parts b) {
  if (bi_is_zero(b.num)) return a;
  if (bi_is_zero(a.num)) {
    sp_rat_parts r = {bi_neg(b.num), b.den};
    return r;
  }
  if (bi_is_pos_one(a.den) && bi_is_pos_one(b.den)) {
    sp_rat_parts r = {bi_sub(a.num, b.num), bi_one()};
    return r;
  }
  sp_bigint *n = bi_sub(bi_mul(a.num, b.den), bi_mul(b.num, a.den));
  sp_bigint *d = bi_mul(a.den, b.den);
  return rat_reduce_parts(n, d);
}

static sp_rat_parts rat_mul_parts(sp_rat_parts a, sp_rat_parts b) {
  if (bi_is_zero(a.num) || bi_is_zero(b.num)) {
    sp_rat_parts r = {bi_zero(), bi_one()};
    return r;
  }
  if (bi_is_pos_one(a.den) && bi_is_pos_one(b.den)) {
    sp_rat_parts r = {bi_mul(a.num, b.num), bi_one()};
    return r;
  }
  return rat_reduce_parts(bi_mul(a.num, b.num), bi_mul(a.den, b.den));
}

static sp_rat_parts rat_div_parts(sp_rat_parts a, sp_rat_parts b) {
  if (bi_is_zero(b.num)) {
    sp_raise_err("div-by-zero", "Division by zero");
  }
  if (bi_is_zero(a.num)) {
    sp_rat_parts r = {bi_zero(), bi_one()};
    return r;
  }
  return rat_reduce_parts(bi_mul(a.num, b.den), bi_mul(a.den, b.num));
}

static int rat_cmp_parts(sp_rat_parts a, sp_rat_parts b) {
  if (a.num->sign != b.num->sign) {
    return (a.num->sign < b.num->sign) ? -1 : 1;
  }
  if (a.num->sign == 0) return 0;
  if (bi_is_pos_one(a.den) && bi_is_pos_one(b.den)) {
    return bi_cmp(a.num, b.num);
  }
  return bi_cmp(bi_mul(a.num, b.den), bi_mul(b.num, a.den));
}

static double sp_exact_bi_to_double(const sp_bigint *num_in, const sp_bigint *den_in) {
  if (num_in->len == 0) return 0.0;
  bool neg = num_in->sign < 0;
  if (num_in->len <= 2 && den_in->len <= 2) {
    uint64_t an64 = (uint64_t)num_in->limbs[0] | (num_in->len == 2 ? ((uint64_t)num_in->limbs[1] << 32) : 0ULL);
    uint64_t d64 = den_in->len == 0 ? 1ULL : ((uint64_t)den_in->limbs[0] | (den_in->len == 2 ? ((uint64_t)den_in->limbs[1] << 32) : 0ULL));
    if (an64 <= (1ULL << 53) && d64 <= (1ULL << 53)) {
      double qd = (double)an64 / (double)d64;
      return neg ? -qd : qd;
    }
  }
  sp_bigint *an = bi_abs(num_in);
  sp_bigint *d = den_in->len == 0 ? bi_one() : bi_abs(den_in);

  int64_t bn = (int64_t)bi_bitlen(an);
  int64_t bd = (int64_t)bi_bitlen(d);
  int64_t shift = 55 - (bn - bd);
  sp_bigint *num = shift >= 0 ? bi_shl_bits(an, (uint32_t)shift) : an;
  sp_bigint *den = shift >= 0 ? d : bi_shl_bits(d, (uint32_t)(-shift));

  sp_bigint *q = NULL;
  sp_bigint *rem = NULL;
  bi_udivmod(num, den, &q, &rem);
  bool sticky = rem->len != 0;
  int64_t bq = q->len == 0 ? 0 : (int64_t)bi_bitlen(q);
  int64_t e2 = bq - 1 - shift;

  if (e2 > 1023) {
    return sp_bits_to_double(neg ? 0xFFF0000000000000ULL : 0x7FF0000000000000ULL);
  }
  if (e2 < -1075) {
    return neg ? -0.0 : 0.0;
  }

  int64_t keep = 53 < (1075 + e2) ? 53 : (1075 + e2);
  int64_t drop = bq - keep;
  if (drop > 0) {
    sp_bigint *q2 = bi_ushr_bits(q, (uint32_t)drop);
    sp_bigint *shifted = bi_shl_bits(q2, (uint32_t)drop);
    sp_bigint *dropped_rem = bi_sub(q, shifted);
    sp_bigint *half = bi_shl_bits(bi_one(), (uint32_t)(drop - 1));
    int cmp = bi_cmp(dropped_rem, half);
    if (cmp > 0 || (cmp == 0 && (sticky || bi_is_odd(q2)))) {
      q2 = bi_add(q2, bi_one());
    }
    q = q2;
  }
  if (q->len == 0) {
    return neg ? -0.0 : 0.0;
  }
  uint64_t q64 = (uint64_t)q->limbs[0] | (q->len >= 2 ? ((uint64_t)q->limbs[1] << 32) : 0ULL);
  double base = (double)q64;
  int64_t sc = e2 - keep + 1;
  double scaled = sp_ldexp_double(base, sc);
  return neg ? -scaled : scaled;
}

static sp_bytes_obj *sp_cstr_to_bytes(const char *lit) {
  size_t len = sp_strlen(lit);
  sp_bytes_obj *b = sp_alloc_bytes(len);
  __builtin_memcpy(b->data, lit, len);
  b->data[len] = '\0';
  return b;
}

static sp_bytes_obj *sp_float_bits_to_js_bytes(uint64_t bits) {
  uint64_t mag = bits & 0x7FFFFFFFFFFFFFFFULL;
  if (mag == 0ULL) return sp_cstr_to_bytes("0");
  bool neg = (bits >> 63) == 1ULL;
  uint32_t bexp = (uint32_t)((bits >> 52) & 0x7FFULL);
  uint64_t frac = bits & 0xFFFFFFFFFFFFFULL;
  if (bexp == 0x7FFU) {
    if (frac != 0ULL) return sp_cstr_to_bytes("NaN");
    return sp_cstr_to_bytes(neg ? "-Infinity" : "Infinity");
  }

  uint64_t f;
  int64_t e;
  bool unequal_gap;
  if (bexp == 0U) {
    f = frac;
    e = -1074;
    unequal_gap = false;
  } else {
    f = (1ULL << 52) + frac;
    e = (int64_t)bexp - 1075;
    unequal_gap = (frac == 0ULL && bexp > 1U);
  }
  bool even = (f & 1ULL) == 0ULL;

  sp_bigint *r = bi_from_u64(1, f);
  sp_bigint *s;
  sp_bigint *mp;
  sp_bigint *mm;

  if (!unequal_gap) {
    if (e >= 0) {
      mp = bi_shl_bits(bi_one(), (uint32_t)e);
      mm = mp;
      r = bi_shl_bits(bi_mul(r, mp), 1U);
      s = bi_from_u32(1, 2U);
    } else {
      r = bi_shl_bits(r, 1U);
      s = bi_shl_bits(bi_one(), (uint32_t)(1 - e));
      mp = bi_one();
      mm = bi_one();
    }
  } else {
    if (e >= 0) {
      mm = bi_shl_bits(bi_one(), (uint32_t)e);
      mp = bi_shl_bits(mm, 1U);
      r = bi_shl_bits(bi_mul(r, mm), 2U);
      s = bi_from_u32(1, 4U);
    } else {
      r = bi_shl_bits(r, 2U);
      s = bi_shl_bits(bi_one(), (uint32_t)(2 - e));
      mp = bi_from_u32(1, 2U);
      mm = bi_one();
    }
  }

  int64_t f_log2 = 0;
  {
    uint64_t tf = f;
    while (tf > 1ULL) {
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
    sp_bigint *sc = bi_pow10((uint32_t)k);
    s = bi_mul(s, sc);
  } else {
    sp_bigint *sc = bi_pow10((uint32_t)(-k));
    r = bi_mul(r, sc);
    mp = bi_mul(mp, sc);
    mm = bi_mul(mm, sc);
  }

  for (int iter = 0; iter < 12; iter++) {
    sp_bigint *tmp = bi_add(r, mp);
    int cmp = bi_cmp(tmp, s);
    if (even ? (cmp >= 0) : (cmp > 0)) {
      s = bi_umul_add_u32(s, 10U, 0U);
      k++;
    } else {
      break;
    }
  }

  for (int iter = 0; iter < 12; iter++) {
    sp_bigint *r10 = bi_umul_add_u32(r, 10U, 0U);
    sp_bigint *mp10 = bi_umul_add_u32(mp, 10U, 0U);
    sp_bigint *sum = bi_add(r10, mp10);
    int cmp = bi_cmp(sum, s);
    if (bi_cmp(r10, s) < 0 && (even ? (cmp < 0) : (cmp <= 0))) {
      r = r10;
      mp = mp10;
      mm = bi_umul_add_u32(mm, 10U, 0U);
      k--;
    } else {
      break;
    }
  }

  char digits[64];
  int ndigits = 0;
  for (int fuel = 0; fuel < 32; fuel++) {
    r = bi_umul_add_u32(r, 10U, 0U);
    mp = bi_umul_add_u32(mp, 10U, 0U);
    mm = bi_umul_add_u32(mm, 10U, 0U);
    sp_bigint *dq = NULL;
    sp_bigint *rem = NULL;
    bi_udivmod(r, s, &dq, &rem);
    r = rem;
    uint32_t d = dq->len > 0 ? dq->limbs[0] : 0U;

    int c1 = bi_cmp(r, mm);
    bool tc1 = even ? (c1 <= 0) : (c1 < 0);
    int c2 = bi_cmp(bi_add(r, mp), s);
    bool tc2 = even ? (c2 >= 0) : (c2 > 0);

    if (!tc1 && !tc2) {
      digits[ndigits++] = (char)('0' + d);
    } else if (tc1 && !tc2) {
      digits[ndigits++] = (char)('0' + d);
      break;
    } else if (!tc1 && tc2) {
      digits[ndigits++] = (char)('0' + d + 1U);
      break;
    } else {
      sp_bigint *r2 = bi_shl_bits(r, 1U);
      int hc = bi_cmp(r2, s);
      uint32_t chosen = (hc < 0) ? d : (hc > 0 ? (d + 1U) : (((d & 1U) == 0U) ? d : (d + 1U)));
      digits[ndigits++] = (char)('0' + chosen);
      break;
    }
  }
  if (ndigits == 0) {
    digits[ndigits++] = '0';
  }
  digits[ndigits] = '\0';

  char buf[128];
  size_t pos = 0;
  if (neg) buf[pos++] = '-';
  if ((int64_t)ndigits <= k && k <= 21) {
    __builtin_memcpy(buf + pos, digits, (size_t)ndigits);
    pos += (size_t)ndigits;
    for (int64_t z = ndigits; z < k; z++) buf[pos++] = '0';
  } else if (0 < k && k < (int64_t)ndigits && k <= 21) {
    __builtin_memcpy(buf + pos, digits, (size_t)k);
    pos += (size_t)k;
    buf[pos++] = '.';
    __builtin_memcpy(buf + pos, digits + k, (size_t)(ndigits - (int)k));
    pos += (size_t)(ndigits - (int)k);
  } else if (-5 <= k && k <= 0) {
    buf[pos++] = '0';
    buf[pos++] = '.';
    for (int64_t z = 0; z < -k; z++) buf[pos++] = '0';
    __builtin_memcpy(buf + pos, digits, (size_t)ndigits);
    pos += (size_t)ndigits;
  } else {
    buf[pos++] = digits[0];
    if (ndigits > 1) {
      buf[pos++] = '.';
      __builtin_memcpy(buf + pos, digits + 1, (size_t)(ndigits - 1));
      pos += (size_t)(ndigits - 1);
    }
    int64_t ev = k - 1;
    buf[pos++] = 'e';
    buf[pos++] = (ev >= 0) ? '+' : '-';
    uint64_t aev = (ev >= 0) ? (uint64_t)ev : (uint64_t)(-ev);
    pos += sp_u64_to_dec(aev, buf + pos);
  }
  buf[pos] = '\0';

  sp_bytes_obj *out = sp_alloc_bytes(pos);
  __builtin_memcpy(out->data, buf, pos + 1U);
  return out;
}

static bool sp_all_digits_range(const char *s, size_t lo, size_t hi) {
  if (lo >= hi) return false;
  for (size_t i = lo; i < hi; i++) {
    if (s[i] < '0' || s[i] > '9') return false;
  }
  return true;
}

static bool sp_parse_dec_rational_parts(const char *s, size_t len, sp_rat_parts *out_q) {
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
  int64_t exp_val = 0;
  if (e_idx < len) {
    size_t ep = e_idx + 1U;
    bool eneg = false;
    if (ep < len && (s[ep] == '-' || s[ep] == '+')) {
      eneg = (s[ep] == '-');
      ep++;
    }
    if (!sp_all_digits_range(s, ep, len)) return false;
    for (size_t i = ep; i < len; i++) {
      exp_val = exp_val * 10 + (int64_t)(s[i] - '0');
      if (exp_val > 1000000LL) return false;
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
  sp_bytes_obj *dbuf = sp_alloc_bytes((e_idx - pos) + 2U);
  char *digits_buf = (char *)(void *)dbuf->data;
  size_t dpos = 0;
  if (dot_idx == e_idx) {
    if (!sp_all_digits_range(s, pos, e_idx)) return false;
    __builtin_memcpy(digits_buf, s + pos, e_idx - pos);
    dpos = e_idx - pos;
  } else {
    if (!sp_all_digits_range(s, pos, dot_idx) || !sp_all_digits_range(s, dot_idx + 1U, e_idx)) {
      return false;
    }
    __builtin_memcpy(digits_buf, s + pos, dot_idx - pos);
    dpos = dot_idx - pos;
    frac_len = e_idx - (dot_idx + 1U);
    __builtin_memcpy(digits_buf + dpos, s + dot_idx + 1U, frac_len);
    dpos += frac_len;
  }
  digits_buf[dpos] = '\0';

  sp_bigint *num = NULL;
  if (!bi_parse_dec_range(digits_buf, dpos, &num)) return false;
  if (neg && num->len > 0) num = bi_clone_sign(num, -1);

  int64_t net_exp = exp_val - (int64_t)frac_len;
  sp_bigint *den = bi_one();
  if (net_exp > 0) {
    num = bi_mul(num, bi_pow10((uint32_t)net_exp));
  } else if (net_exp < 0) {
    den = bi_pow10((uint32_t)(-net_exp));
  }
  *out_q = rat_reduce_parts(num, den);
  return true;
}

int sp_parse_pyret_num_str(const char *s, size_t len, sp_val *out_val) {
  if (len == 0) return 0;
  bool is_tilde = false;
  size_t off = 0;
  if (s[0] == '~') {
    is_tilde = true;
    off = 1U;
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
  sp_rat_parts q;
  if (slash < blen) {
    size_t np = 0;
    bool neg = false;
    if (np < slash && (body[np] == '-' || body[np] == '+')) {
      neg = (body[np] == '-');
      np++;
    }
    if (!sp_all_digits_range(body, np, slash) || !sp_all_digits_range(body, slash + 1U, blen)) {
      return 0;
    }
    sp_bigint *num = NULL;
    sp_bigint *den = NULL;
    if (!bi_parse_dec_range(body + np, slash - np, &num)) return 0;
    if (!bi_parse_dec_range(body + slash + 1U, blen - slash - 1U, &den)) return 0;
    if (den->len == 0) return 0;
    if (neg && num->len > 0) num = bi_clone_sign(num, -1);
    q = rat_reduce_parts(num, den);
  } else {
    if (!sp_parse_dec_rational_parts(body, blen, &q)) {
      return 0;
    }
  }
  if (is_tilde) {
    double d = sp_exact_bi_to_double(q.num, q.den);
    if (!sp_double_isfinite(d)) return -1;
    *out_val = sp_rough_double(d);
    return 1;
  }
  *out_val = rat_parts_to_val(q);
  return 1;
}

static sp_rat_parts sp_float_bits_exact_rat(uint64_t bits) {
  uint64_t mag = bits & 0x7FFFFFFFFFFFFFFFULL;
  if (mag == 0ULL) {
    sp_rat_parts z = {bi_zero(), bi_one()};
    return z;
  }
  bool neg = (bits >> 63) == 1ULL;
  uint32_t bexp = (uint32_t)((bits >> 52) & 0x7FFULL);
  uint64_t frac = bits & 0xFFFFFFFFFFFFFULL;
  uint64_t f = (bexp == 0U) ? frac : ((1ULL << 52) + frac);
  int64_t e = (bexp == 0U) ? -1074 : ((int64_t)bexp - 1075);
  sp_bigint *num = bi_from_u64(neg ? -1 : 1, f);
  if (e >= 0) {
    sp_rat_parts r = {bi_shl_bits(num, (uint32_t)e), bi_one()};
    return r;
  }
  sp_bigint *den = bi_shl_bits(bi_one(), (uint32_t)(-e));
  return rat_reduce_parts(num, den);
}

static sp_rat_parts sp_rough_bits_to_dec_rat(uint64_t bits) {
  sp_bytes_obj *js = sp_float_bits_to_js_bytes(bits);
  sp_rat_parts q;
  if (!sp_parse_dec_rational_parts((const char *)js->data, js->byte_len, &q)) {
    sp_raise_err("domain-error", "Cannot convert Roughnum to exact rational");
  }
  return q;
}

static sp_rat_parts sp_any_num_to_rat(sp_val v) {
  if (sp_is_exact_val(v)) {
    return rat_from_exact(v);
  }
  if (SP_IS_ROUGH(v)) {
    return sp_rough_bits_to_dec_rat((uint64_t)v);
  }
  sp_raise_err("domain-error", "Expected Number");
}

bool sp_is_rough_val(sp_val v) {
  return SP_IS_ROUGH(v);
}

bool sp_is_exact_val(sp_val v) {
  return SP_IS_FIX(v) || sp_has_tag(v, SP_TAG_BIGINT) || sp_has_tag(v, SP_TAG_BIGRAT);
}

bool sp_is_num_val(sp_val v) {
  return SP_IS_ROUGH(v) || sp_is_exact_val(v);
}

bool sp_equals_any_zero(sp_val v) {
  if (v == SP_FIX(0)) return true;
  if (SP_IS_ROUGH(v)) return sp_unbox_rough(v) == 0.0;
  return false;
}

static inline bool sp_is_exact_zero(sp_val v) {
  return v == SP_FIX(0);
}

static inline bool sp_is_exact_one(sp_val v) {
  return v == SP_FIX(1);
}

static inline bool sp_is_exact_neg_one(sp_val v) {
  return v == SP_FIX(-1);
}

SP_EXPORT("sp_exact_i64") sp_val sp_exact_i64(int64_t n) {
  if (n >= SP_FIX_MIN && n <= SP_FIX_MAX) {
    return SP_FIX((int32_t)n);
  }
  return bi_to_val(bi_from_i64(n));
}

SP_EXPORT("sp_exact_lit") sp_val sp_exact_lit(const char *num_dec, const char *den_dec) {
  sp_bigint *num = NULL;
  sp_bigint *den = NULL;
  if (!num_dec || !bi_parse_dec_range(num_dec, sp_strlen(num_dec), &num)) {
    sp_raise_err("domain-error", "Invalid exact numerator");
  }
  if (!den_dec || !bi_parse_dec_range(den_dec, sp_strlen(den_dec), &den) || den->len == 0) {
    sp_raise_err("domain-error", "Invalid exact denominator");
  }
  return rat_canonical_val(num, den);
}

SP_EXPORT("sp_rough_bits") sp_val sp_rough_bits(uint64_t bits) {
  if (sp_bits_is_nan_or_inf(bits)) {
    sp_raise_err("domain-error", "Roughnum overflow or NaN");
  }
  return (sp_val)bits;
}

SP_EXPORT("sp_rough_double") sp_val sp_rough_double(double d) {
  uint64_t bits = sp_double_to_bits(d);
  if (sp_bits_is_nan_or_inf(bits)) {
    sp_raise_err("domain-error", "Roughnum overflow or NaN");
  }
  return (sp_val)bits;
}

SP_EXPORT("sp_num_to_double") double sp_num_to_double(sp_val v) {
  if (SP_IS_ROUGH(v)) {
    return sp_unbox_rough(v);
  }
  if (SP_IS_FIX(v)) {
    return (double)SP_UNFIX(v);
  }
  if (sp_has_tag(v, SP_TAG_BIGINT)) {
    sp_bigint *z = (sp_bigint *)sp_as_obj(v);
    int64_t i64 = 0;
    if (bi_fits_i64(z, &i64) && i64 >= -(1LL << 53) && i64 <= (1LL << 53)) {
      return (double)i64;
    }
    return sp_exact_bi_to_double(z, bi_one());
  }
  if (sp_has_tag(v, SP_TAG_BIGRAT)) {
    sp_bigrat *r = (sp_bigrat *)sp_as_obj(v);
    return sp_exact_bi_to_double(r->num, r->den);
  }
  sp_raise_err("domain-error", "Expected a Number");
}

SP_EXPORT("sp_num_to_exact_i64") int64_t sp_num_to_exact_i64(sp_val v, const char *who) {
  if (SP_IS_FIX(v)) {
    return (int64_t)SP_UNFIX(v);
  }
  if (sp_has_tag(v, SP_TAG_BIGINT)) {
    int64_t out = 0;
    if (bi_fits_i64((sp_bigint *)sp_as_obj(v), &out)) {
      return out;
    }
  }
  sp_raise_err("domain-error", who ? who : "Expected an exact integer");
}

SP_EXPORT("sp_exact_is_int") int32_t sp_exact_is_int(sp_val v) {
  return (SP_IS_FIX(v) || sp_has_tag(v, SP_TAG_BIGINT)) ? 1 : 0;
}

SP_EXPORT("sp_exact_num_str") sp_val sp_exact_num_str(sp_val v) {
  if (SP_IS_FIX(v)) {
    char buf[32];
    size_t n = sp_i64_to_dec((int64_t)SP_UNFIX(v), buf);
    return sp_str_lit(buf, (uint32_t)n);
  }
  if (sp_has_tag(v, SP_TAG_BIGINT)) {
    sp_bytes_obj *b = bi_format_dec_bytes((sp_bigint *)sp_as_obj(v));
    return sp_str_lit((const char *)b->data, b->byte_len);
  }
  if (sp_has_tag(v, SP_TAG_BIGRAT)) {
    sp_bytes_obj *b = bi_format_dec_bytes(((sp_bigrat *)sp_as_obj(v))->num);
    return sp_str_lit((const char *)b->data, b->byte_len);
  }
  sp_raise_err("domain-error", "Expected exact number");
}

SP_EXPORT("sp_exact_den_str") sp_val sp_exact_den_str(sp_val v) {
  if (SP_IS_FIX(v) || sp_has_tag(v, SP_TAG_BIGINT)) {
    return sp_str_lit("1", 1U);
  }
  if (sp_has_tag(v, SP_TAG_BIGRAT)) {
    sp_bytes_obj *b = bi_format_dec_bytes(((sp_bigrat *)sp_as_obj(v))->den);
    return sp_str_lit((const char *)b->data, b->byte_len);
  }
  sp_raise_err("domain-error", "Expected exact number");
}

sp_bytes_obj *sp_num_format_bytes(sp_val n) {
  if (SP_IS_FIX(n)) {
    char buf[32];
    size_t len = sp_i64_to_dec((int64_t)SP_UNFIX(n), buf);
    sp_bytes_obj *b = sp_alloc_bytes(len);
    __builtin_memcpy(b->data, buf, len);
    b->data[len] = '\0';
    return b;
  }
  if (SP_IS_ROUGH(n)) {
    sp_bytes_obj *js = sp_float_bits_to_js_bytes((uint64_t)n);
    sp_bytes_obj *out = sp_alloc_bytes(js->byte_len + 1U);
    out->data[0] = '~';
    __builtin_memcpy(out->data + 1, js->data, js->byte_len + 1U);
    return out;
  }
  if (sp_has_tag(n, SP_TAG_BIGINT)) {
    return bi_format_dec_bytes((sp_bigint *)sp_as_obj(n));
  }
  if (sp_has_tag(n, SP_TAG_BIGRAT)) {
    sp_bigrat *r = (sp_bigrat *)sp_as_obj(n);
    sp_bytes_obj *nb = bi_format_dec_bytes(r->num);
    sp_bytes_obj *db = bi_format_dec_bytes(r->den);
    size_t total = (size_t)nb->byte_len + 1U + (size_t)db->byte_len;
    sp_bytes_obj *out = sp_alloc_bytes(total);
    __builtin_memcpy(out->data, nb->data, nb->byte_len);
    out->data[nb->byte_len] = '/';
    __builtin_memcpy(out->data + nb->byte_len + 1U, db->data, db->byte_len + 1U);
    return out;
  }
  sp_raise_err("domain-error", "Expected Number");
}

static sp_val sp_num_negate(sp_val v) {
  if (SP_IS_FIX(v)) {
    int64_t n = (int64_t)SP_UNFIX(v);
    return sp_exact_i64(-n);
  }
  if (SP_IS_ROUGH(v)) {
    return sp_rough_double(-sp_unbox_rough(v));
  }
  if (sp_has_tag(v, SP_TAG_BIGINT)) {
    return bi_to_val(bi_neg((sp_bigint *)sp_as_obj(v)));
  }
  if (sp_has_tag(v, SP_TAG_BIGRAT)) {
    sp_bigrat *r = (sp_bigrat *)sp_as_obj(v);
    sp_bigrat *out = (sp_bigrat *)sp_alloc_obj(SP_TAG_BIGRAT, sizeof(sp_bigrat));
    out->num = bi_neg(r->num);
    out->den = r->den;
    return SP_PTR_VAL(out);
  }
  sp_raise_err("domain-error", "Expected Number");
}

static inline uint64_t sp_u64_abs_i64(int64_t v) {
  return v < 0 ? (0ULL - (uint64_t)v) : (uint64_t)v;
}

static inline uint32_t sp_u64_bitlen(uint64_t v) {
  return v == 0ULL ? 0U : (64U - (uint32_t)__builtin_clzll(v));
}

static bool sp_try_srat64(sp_val v, int64_t *out_n, uint64_t *out_d) {
  if (SP_IS_FIX(v)) {
    *out_n = (int64_t)SP_UNFIX(v);
    *out_d = 1ULL;
    return true;
  }
  if (!SP_IS_PTR(v)) return false;
  sp_obj *o = sp_as_obj(v);
  if (o->tag == SP_TAG_BIGINT) {
    if (!bi_fits_i64((sp_bigint *)o, out_n)) return false;
    *out_d = 1ULL;
    return true;
  }
  if (o->tag == SP_TAG_BIGRAT) {
    sp_bigrat *r = (sp_bigrat *)o;
    if (!bi_fits_i64(r->num, out_n)) return false;
    if (r->den->len == 0 || r->den->len > 2) return false;
    *out_d = (uint64_t)r->den->limbs[0] | (r->den->len == 2 ? ((uint64_t)r->den->limbs[1] << 32) : 0ULL);
    return true;
  }
  return false;
}

static sp_val sp_srat_reduced_to_val(int32_t sign, uint64_t anum, uint64_t rden) {
  if (anum == 0ULL || sign == 0) return SP_FIX(0);
  if (rden == 1ULL) {
    if (sign > 0 && anum <= 0x7FFFFFFFULL) return SP_FIX((int32_t)anum);
    if (sign < 0 && anum <= 0x80000000ULL) {
      int32_t sv = (anum == 0x80000000ULL) ? (-2147483647 - 1) : -(int32_t)anum;
      return SP_FIX(sv);
    }
    return SP_PTR_VAL(bi_from_u64(sign, anum));
  }
  sp_bigint *bn = bi_from_u64(sign, anum);
  sp_bigint *bd = bi_from_u64(1, rden);
  sp_bigrat *r = (sp_bigrat *)sp_alloc_obj(SP_TAG_BIGRAT, sizeof(sp_bigrat));
  r->num = bn;
  r->den = bd;
  return SP_PTR_VAL(r);
}

static bool sp_srat64_add_sub(sp_val a, sp_val b, bool is_sub, sp_val *out_val) {
  int64_t na = 0;
  uint64_t da = 1ULL;
  int64_t nb = 0;
  uint64_t db = 1ULL;
  if (!sp_try_srat64(a, &na, &da) || !sp_try_srat64(b, &nb, &db)) return false;
  uint64_t g0 = (da == db) ? da : ((da == 1ULL || db == 1ULL) ? 1ULL : u64_gcd(da, db));
  uint64_t da1 = da / g0;
  uint64_t db1 = db / g0;
  uint64_t ana = sp_u64_abs_i64(na);
  uint64_t anb = sp_u64_abs_i64(nb);
  if (sp_u64_bitlen(ana) + sp_u64_bitlen(db1) > 62U) return false;
  if (sp_u64_bitlen(anb) + sp_u64_bitlen(da1) > 62U) return false;
  if (sp_u64_bitlen(da1) + sp_u64_bitlen(db) > 63U) return false;
  int64_t p = na * (int64_t)db1;
  int64_t q = nb * (int64_t)da1;
  int64_t num = is_sub ? (p - q) : (p + q);
  if (num == 0) {
    *out_val = SP_FIX(0);
    return true;
  }
  uint64_t raw_den = da1 * db;
  uint64_t anum = sp_u64_abs_i64(num);
  uint64_t g1 = (raw_den == 1ULL) ? 1ULL : u64_gcd(anum, raw_den);
  *out_val = sp_srat_reduced_to_val(num < 0 ? -1 : 1, anum / g1, raw_den / g1);
  return true;
}

static bool sp_srat64_mul_div(sp_val a, sp_val b, bool is_div, sp_val *out_val) {
  int64_t na = 0;
  uint64_t da = 1ULL;
  int64_t nb = 0;
  uint64_t db = 1ULL;
  if (!sp_try_srat64(a, &na, &da) || !sp_try_srat64(b, &nb, &db)) return false;
  if (is_div) {
    if (nb == 0) sp_raise_err("div-by-zero", "Division by zero");
    uint64_t tmp_mag = sp_u64_abs_i64(nb);
    int32_t b_sgn = nb < 0 ? -1 : 1;
    if (db > 0x7FFFFFFFFFFFFFFFULL) return false;
    nb = b_sgn < 0 ? -(int64_t)db : (int64_t)db;
    db = tmp_mag;
  }
  if (na == 0 || nb == 0) {
    *out_val = SP_FIX(0);
    return true;
  }
  int32_t sign = ((na < 0) == (nb < 0)) ? 1 : -1;
  uint64_t ana = sp_u64_abs_i64(na);
  uint64_t anb = sp_u64_abs_i64(nb);
  uint64_t g1 = (db == 1ULL) ? 1ULL : u64_gcd(ana, db);
  uint64_t g2 = (da == 1ULL) ? 1ULL : u64_gcd(anb, da);
  ana /= g1;
  uint64_t db1 = db / g1;
  anb /= g2;
  uint64_t da1 = da / g2;
  if (sp_u64_bitlen(ana) + sp_u64_bitlen(anb) > 63U) return false;
  if (sp_u64_bitlen(da1) + sp_u64_bitlen(db1) > 63U) return false;
  *out_val = sp_srat_reduced_to_val(sign, ana * anb, da1 * db1);
  return true;
}

SP_EXPORT("sp_num_add_slow") sp_val sp_num_add_slow(sp_val a, sp_val b) {
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) {
    return sp_exact_i64((int64_t)SP_UNFIX(a) + (int64_t)SP_UNFIX(b));
  }
  if (!sp_is_num_val(a) || !sp_is_num_val(b)) {
    sp_raise_err("domain-error", "Expected Number");
  }
  if (sp_is_exact_zero(a)) return b;
  if (sp_is_exact_zero(b)) return a;
  if (SP_IS_ROUGH(a) || SP_IS_ROUGH(b)) {
    return sp_rough_double(sp_num_to_double(a) + sp_num_to_double(b));
  }
  sp_val fast = SP_UNINIT;
  if (sp_srat64_add_sub(a, b, false, &fast)) return fast;
  return rat_parts_to_val(rat_add_parts(rat_from_exact(a), rat_from_exact(b)));
}

SP_EXPORT("sp_num_sub_slow") sp_val sp_num_sub_slow(sp_val a, sp_val b) {
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) {
    return sp_exact_i64((int64_t)SP_UNFIX(a) - (int64_t)SP_UNFIX(b));
  }
  if (!sp_is_num_val(a) || !sp_is_num_val(b)) {
    sp_raise_err("domain-error", "Expected Number");
  }
  if (sp_is_exact_zero(a)) return sp_num_negate(b);
  if (sp_is_exact_zero(b)) return a;
  if (SP_IS_ROUGH(a) || SP_IS_ROUGH(b)) {
    return sp_rough_double(sp_num_to_double(a) - sp_num_to_double(b));
  }
  sp_val fast = SP_UNINIT;
  if (sp_srat64_add_sub(a, b, true, &fast)) return fast;
  return rat_parts_to_val(rat_sub_parts(rat_from_exact(a), rat_from_exact(b)));
}

SP_EXPORT("sp_num_mul_slow") sp_val sp_num_mul_slow(sp_val a, sp_val b) {
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) {
    return sp_exact_i64((int64_t)SP_UNFIX(a) * (int64_t)SP_UNFIX(b));
  }
  if (!sp_is_num_val(a) || !sp_is_num_val(b)) {
    sp_raise_err("domain-error", "Expected Number");
  }
  if (sp_is_exact_zero(a) || sp_is_exact_zero(b)) return SP_FIX(0);
  if (sp_is_exact_one(a)) return b;
  if (sp_is_exact_one(b)) return a;
  if (sp_is_exact_neg_one(a)) return sp_num_negate(b);
  if (sp_is_exact_neg_one(b)) return sp_num_negate(a);
  if (SP_IS_ROUGH(a) || SP_IS_ROUGH(b)) {
    return sp_rough_double(sp_num_to_double(a) * sp_num_to_double(b));
  }
  sp_val fast = SP_UNINIT;
  if (sp_srat64_mul_div(a, b, false, &fast)) return fast;
  return rat_parts_to_val(rat_mul_parts(rat_from_exact(a), rat_from_exact(b)));
}

SP_EXPORT("sp_num_div") sp_val sp_num_div(sp_val a, sp_val b) {
  if (!sp_is_num_val(a) || !sp_is_num_val(b)) {
    sp_raise_err("domain-error", "Expected Number");
  }
  if (sp_equals_any_zero(b)) {
    sp_raise_err("div-by-zero", "Division by zero");
  }
  if (sp_is_exact_zero(a)) return SP_FIX(0);
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) {
    int64_t na = (int64_t)SP_UNFIX(a);
    int64_t nb = (int64_t)SP_UNFIX(b);
    if ((na % nb) == 0) {
      return sp_exact_i64(na / nb);
    }
  }
  if (SP_IS_ROUGH(a) || SP_IS_ROUGH(b)) {
    return sp_rough_double(sp_num_to_double(a) / sp_num_to_double(b));
  }
  sp_val fast = SP_UNINIT;
  if (sp_srat64_mul_div(a, b, true, &fast)) return fast;
  return rat_parts_to_val(rat_div_parts(rat_from_exact(a), rat_from_exact(b)));
}

int sp_exact_cmp(sp_val a, sp_val b) {
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) {
    int32_t x = SP_UNFIX(a);
    int32_t y = SP_UNFIX(b);
    return (x < y) ? -1 : ((x > y) ? 1 : 0);
  }
  int64_t na = 0;
  uint64_t da = 1ULL;
  int64_t nb = 0;
  uint64_t db = 1ULL;
  if (sp_try_srat64(a, &na, &da) && sp_try_srat64(b, &nb, &db)) {
    if ((na < 0) != (nb < 0)) return na < 0 ? -1 : 1;
    if (na == 0 && nb == 0) return 0;
    if (na == 0) return nb > 0 ? -1 : 1;
    if (nb == 0) return na > 0 ? 1 : -1;
    uint64_t g0 = (da == db) ? da : ((da == 1ULL || db == 1ULL) ? 1ULL : u64_gcd(da, db));
    uint64_t da1 = da / g0;
    uint64_t db1 = db / g0;
    uint64_t ana = sp_u64_abs_i64(na);
    uint64_t anb = sp_u64_abs_i64(nb);
    if (sp_u64_bitlen(ana) + sp_u64_bitlen(db1) <= 63U &&
        sp_u64_bitlen(anb) + sp_u64_bitlen(da1) <= 63U) {
      uint64_t pa = ana * db1;
      uint64_t pb = anb * da1;
      if (pa == pb) return 0;
      int uc = (pa < pb) ? -1 : 1;
      return na < 0 ? -uc : uc;
    }
  }
  return rat_cmp_parts(rat_from_exact(a), rat_from_exact(b));
}

SP_EXPORT("sp_num_lt_slow") sp_val sp_num_lt_slow(sp_val a, sp_val b) {
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) return SP_BOOL(SP_UNFIX(a) < SP_UNFIX(b));
  if (SP_IS_ROUGH(a) || SP_IS_ROUGH(b)) return SP_BOOL(sp_num_to_double(a) < sp_num_to_double(b));
  return SP_BOOL(sp_exact_cmp(a, b) < 0);
}

SP_EXPORT("sp_num_le_slow") sp_val sp_num_le_slow(sp_val a, sp_val b) {
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) return SP_BOOL(SP_UNFIX(a) <= SP_UNFIX(b));
  if (SP_IS_ROUGH(a) || SP_IS_ROUGH(b)) return SP_BOOL(sp_num_to_double(a) <= sp_num_to_double(b));
  return SP_BOOL(sp_exact_cmp(a, b) <= 0);
}

SP_EXPORT("sp_num_gt_slow") sp_val sp_num_gt_slow(sp_val a, sp_val b) {
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) return SP_BOOL(SP_UNFIX(a) > SP_UNFIX(b));
  if (SP_IS_ROUGH(a) || SP_IS_ROUGH(b)) return SP_BOOL(sp_num_to_double(a) > sp_num_to_double(b));
  return SP_BOOL(sp_exact_cmp(a, b) > 0);
}

SP_EXPORT("sp_num_ge_slow") sp_val sp_num_ge_slow(sp_val a, sp_val b) {
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) return SP_BOOL(SP_UNFIX(a) >= SP_UNFIX(b));
  if (SP_IS_ROUGH(a) || SP_IS_ROUGH(b)) return SP_BOOL(sp_num_to_double(a) >= sp_num_to_double(b));
  return SP_BOOL(sp_exact_cmp(a, b) >= 0);
}

SP_EXPORT("sp_num_equal_slow") sp_val sp_num_equal_slow(sp_val a, sp_val b) {
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) return SP_BOOL(a == b);
  if (!sp_is_num_val(a) || !sp_is_num_val(b)) {
    sp_raise_err("domain-error", "Expected Number");
  }
  if (SP_IS_ROUGH(a) || SP_IS_ROUGH(b)) {
    sp_raise_err("equality-failure", "Roughnums cannot be compared for equality");
  }
  if (SP_IS_FIX(a) || SP_IS_FIX(b)) return SP_BOOL(a == b);
  if (sp_has_tag(a, SP_TAG_BIGINT) && sp_has_tag(b, SP_TAG_BIGINT)) {
    return SP_BOOL(bi_cmp((sp_bigint *)sp_as_obj(a), (sp_bigint *)sp_as_obj(b)) == 0);
  }
  if (sp_has_tag(a, SP_TAG_BIGRAT) && sp_has_tag(b, SP_TAG_BIGRAT)) {
    sp_bigrat *ra = (sp_bigrat *)sp_as_obj(a);
    sp_bigrat *rb = (sp_bigrat *)sp_as_obj(b);
    return SP_BOOL(bi_cmp(ra->num, rb->num) == 0 && bi_cmp(ra->den, rb->den) == 0);
  }
  return SP_FALSE;
}

SP_EXPORT("sp_prim_num_max") sp_val sp_prim_num_max(sp_val a, sp_val b) {
  return SP_IS_TRUE(sp_num_ge_slow(a, b)) ? a : b;
}

SP_EXPORT("sp_prim_num_min") sp_val sp_prim_num_min(sp_val a, sp_val b) {
  return SP_IS_TRUE(sp_num_le_slow(a, b)) ? a : b;
}

SP_EXPORT("sp_prim_num_abs") sp_val sp_prim_num_abs(sp_val n) {
  if (SP_IS_FIX(n)) {
    int64_t x = (int64_t)SP_UNFIX(n);
    return x >= 0 ? n : sp_exact_i64(-x);
  }
  if (SP_IS_ROUGH(n)) {
    return sp_rough_double(__builtin_fabs(sp_unbox_rough(n)));
  }
  if (sp_has_tag(n, SP_TAG_BIGINT)) {
    sp_bigint *z = (sp_bigint *)sp_as_obj(n);
    return z->sign >= 0 ? n : bi_to_val(bi_abs(z));
  }
  if (sp_has_tag(n, SP_TAG_BIGRAT)) {
    sp_bigrat *r = (sp_bigrat *)sp_as_obj(n);
    if (r->num->sign >= 0) return n;
    sp_bigrat *out = (sp_bigrat *)sp_alloc_obj(SP_TAG_BIGRAT, sizeof(sp_bigrat));
    out->num = bi_abs(r->num);
    out->den = r->den;
    return SP_PTR_VAL(out);
  }
  sp_raise_err("domain-error", "Expected Number");
}

SP_EXPORT("sp_prim_num_sqr") sp_val sp_prim_num_sqr(sp_val n) {
  return sp_num_mul_slow(n, n);
}

static double sp_big_bi_sqrt_double(const sp_bigint *n) {
  if (n->len == 0) return 0.0;
  uint32_t bn = bi_bitlen(n);
  uint32_t k = (bn / 2U < 56U) ? (56U - bn / 2U) : 0U;
  sp_bigint *m = bi_shl_bits(n, 2U * k);
  bool exact = false;
  sp_bigint *s = bi_nth_root(m, 2U, &exact);
  bool sticky = !exact;
  int64_t bs = s->len == 0 ? 0 : (int64_t)bi_bitlen(s);
  int64_t e2 = bs - 1 - (int64_t)k;
  if (e2 > 1023) return sp_bits_to_double(0x7FF0000000000000ULL);
  int64_t keep = 53 < (1075 + e2) ? 53 : (1075 + e2);
  int64_t drop = bs - keep;
  sp_bigint *q = s;
  if (drop > 0) {
    sp_bigint *q2 = bi_ushr_bits(s, (uint32_t)drop);
    sp_bigint *rem = bi_sub(s, bi_shl_bits(q2, (uint32_t)drop));
    sp_bigint *half = bi_shl_bits(bi_one(), (uint32_t)(drop - 1));
    int cmp = bi_cmp(rem, half);
    if (cmp > 0 || (cmp == 0 && (sticky || bi_is_odd(q2)))) {
      q2 = bi_add(q2, bi_one());
    }
    q = q2;
  }
  uint64_t q64 = q->len == 0 ? 0ULL : ((uint64_t)q->limbs[0] | (q->len >= 2 ? ((uint64_t)q->limbs[1] << 32) : 0ULL));
  return sp_ldexp_double((double)q64, e2 - keep + 1);
}

SP_EXPORT("sp_prim_num_sqrt") sp_val sp_prim_num_sqrt(sp_val n) {
  if (SP_IS_TRUE(sp_num_lt_slow(n, SP_FIX(0)))) {
    sp_raise_err("domain-error", "sqrt: expected non-negative number (NumNonNegative)");
  }
  if (SP_IS_ROUGH(n)) {
    return sp_rough_double(__builtin_sqrt(sp_unbox_rough(n)));
  }
  if (sp_is_exact_zero(n)) return SP_FIX(0);
  sp_rat_parts q = rat_from_exact(n);
  bool exact_n = false;
  bool exact_d = false;
  sp_bigint *rn = bi_nth_root(q.num, 2U, &exact_n);
  sp_bigint *rd = bi_is_pos_one(q.den) ? bi_one() : bi_nth_root(q.den, 2U, &exact_d);
  if (bi_is_pos_one(q.den)) exact_d = true;
  if (exact_n && exact_d) {
    return rat_canonical_val(rn, rd);
  }
  double f = sp_exact_bi_to_double(q.num, q.den);
  if (f > 0.0 && sp_double_isfinite(f)) {
    return sp_rough_double(__builtin_sqrt(f));
  }
  return sp_rough_double(sp_big_bi_sqrt_double(q.num) / sp_big_bi_sqrt_double(q.den));
}

SP_EXPORT("sp_prim_num_sin") sp_val sp_prim_num_sin(sp_val n) {
  if (sp_is_exact_zero(n)) return SP_FIX(0);
  return sp_rough_double(sp_host_sin(sp_num_to_double(n)));
}

SP_EXPORT("sp_prim_num_cos") sp_val sp_prim_num_cos(sp_val n) {
  if (sp_is_exact_zero(n)) return SP_FIX(1);
  return sp_rough_double(sp_host_cos(sp_num_to_double(n)));
}

SP_EXPORT("sp_prim_num_tan") sp_val sp_prim_num_tan(sp_val n) {
  if (sp_is_exact_zero(n)) return SP_FIX(0);
  return sp_rough_double(sp_host_tan(sp_num_to_double(n)));
}

SP_EXPORT("sp_prim_num_asin") sp_val sp_prim_num_asin(sp_val n) {
  if (sp_is_exact_zero(n)) return SP_FIX(0);
  if (SP_IS_TRUE(sp_num_lt_slow(n, SP_FIX(-1))) || SP_IS_TRUE(sp_num_gt_slow(n, SP_FIX(1)))) {
    sp_raise_err("domain-error", "asin: out of domain");
  }
  return sp_rough_double(sp_host_asin(sp_num_to_double(n)));
}

SP_EXPORT("sp_prim_num_acos") sp_val sp_prim_num_acos(sp_val n) {
  if (sp_is_exact_one(n)) return SP_FIX(0);
  if (SP_IS_TRUE(sp_num_lt_slow(n, SP_FIX(-1))) || SP_IS_TRUE(sp_num_gt_slow(n, SP_FIX(1)))) {
    sp_raise_err("domain-error", "acos: out of domain");
  }
  return sp_rough_double(sp_host_acos(sp_num_to_double(n)));
}

SP_EXPORT("sp_prim_num_atan") sp_val sp_prim_num_atan(sp_val n) {
  if (sp_is_exact_zero(n)) return SP_FIX(0);
  return sp_rough_double(sp_host_atan(sp_num_to_double(n)));
}

SP_EXPORT("sp_prim_num_atan2") sp_val sp_prim_num_atan2(sp_val y, sp_val x) {
  if (sp_equals_any_zero(x) && sp_equals_any_zero(y)) {
    sp_raise_err("domain-error", "atan2: out of domain (0, 0)");
  }
  if (sp_is_exact_zero(y) && SP_IS_TRUE(sp_num_gt_slow(x, SP_FIX(0)))) {
    return SP_FIX(0);
  }
  double fy = sp_num_to_double(y);
  double fx = sp_num_to_double(x);
  if (!sp_double_isfinite(fy) || !sp_double_isfinite(fx)) {
    sp_val ay = sp_prim_num_abs(y);
    sp_val ax = sp_prim_num_abs(x);
    sp_val m = SP_IS_TRUE(sp_num_gt_slow(ay, ax)) ? ay : ax;
    fy = sp_num_to_double(sp_num_div(y, m));
    fx = sp_num_to_double(sp_num_div(x, m));
  }
  double res = sp_host_atan2(fy, fx);
  if (res < 0.0) res += 2.0 * sp_bits_to_double(0x400921fb54442d18ULL);
  return sp_rough_double(res);
}

SP_EXPORT("sp_prim_num_exp") sp_val sp_prim_num_exp(sp_val n) {
  if (sp_is_exact_zero(n)) return SP_FIX(1);
  double r = sp_host_exp(sp_num_to_double(n));
  if (!sp_double_isfinite(r)) sp_raise_err("domain-error", "exp: argument too large");
  return sp_rough_double(r);
}

static double sp_big_bi_log(const sp_bigint *z) {
  uint32_t bits = bi_bitlen(z);
  if (bits <= 900U) return sp_host_log(sp_exact_bi_to_double(z, bi_one()));
  uint32_t shift = bits - 53U;
  sp_bigint *top = bi_ushr_bits(z, shift);
  return sp_host_log(sp_exact_bi_to_double(top, bi_one())) + (double)shift * sp_host_log(2.0);
}

SP_EXPORT("sp_prim_num_log") sp_val sp_prim_num_log(sp_val n) {
  if (sp_is_exact_one(n)) return SP_FIX(0);
  if (SP_IS_TRUE(sp_num_le_slow(n, SP_FIX(0)))) {
    sp_raise_err("domain-error", "log: expected positive number (NumPositive)");
  }
  if (SP_IS_ROUGH(n)) {
    return sp_rough_double(sp_host_log(sp_unbox_rough(n)));
  }
  sp_rat_parts q = rat_from_exact(n);
  double f = sp_exact_bi_to_double(q.num, q.den);
  if (f > 0.0 && sp_double_isfinite(f)) {
    return sp_rough_double(sp_host_log(f));
  }
  return sp_rough_double(sp_big_bi_log(q.num) - sp_big_bi_log(q.den));
}

SP_EXPORT("sp_prim_num_expt") sp_val sp_prim_num_expt(sp_val x, sp_val y) {
  if (!sp_is_num_val(x) || !sp_is_num_val(y)) {
    sp_raise_err("domain-error", "Expected Number");
  }
  if (sp_is_exact_zero(x)) {
    if (SP_IS_ROUGH(y)) {
      double fy = sp_unbox_rough(y);
      if (fy == 0.0) sp_raise_err("domain-error", "expt: 0 ^ ~0 is undefined");
      if (fy < 0.0) sp_raise_err("div-by-zero", "expt: division by zero");
      return SP_FIX(0);
    }
    if (sp_is_exact_zero(y)) return SP_FIX(1);
    if (SP_IS_TRUE(sp_num_lt_slow(y, SP_FIX(0)))) sp_raise_err("div-by-zero", "expt: division by zero");
    return SP_FIX(0);
  }
  if (sp_is_exact_one(x) || sp_is_exact_zero(y)) return SP_FIX(1);
  if (sp_is_exact_val(x) && sp_is_exact_val(y)) {
    sp_rat_parts qx = rat_from_exact(x);
    sp_rat_parts qy = rat_from_exact(y);
    bool neg_exp = qy.num->sign < 0;
    sp_bigint *ay = bi_abs(qy.num);
    if (neg_exp) {
      int32_t sgn = qx.num->sign;
      sp_bigint *new_num = bi_clone_sign(qx.den, sgn);
      sp_bigint *new_den = bi_abs(qx.num);
      qx.num = new_num;
      qx.den = new_den;
    }
    if (bi_is_pos_one(qy.den)) {
      uint32_t exp_u = 0U;
      if (!bi_fits_u32(ay, &exp_u)) {
        sp_raise_err("domain-error", "Exponent too large");
      }
      bool neg_base = qx.num->sign < 0;
      sp_bigint *rn = bi_pow_u32(bi_abs(qx.num), exp_u);
      sp_bigint *rd = bi_pow_u32(qx.den, exp_u);
      if (neg_base && ((exp_u & 1U) != 0U) && rn->len > 0) rn = bi_clone_sign(rn, -1);
      return rat_canonical_val(rn, rd);
    }
    uint32_t k = 0U;
    uint32_t e_u = 0U;
    if (bi_fits_u32(qy.den, &k) && k <= 8U && bi_fits_u32(ay, &e_u)) {
      bool neg_base = qx.num->sign < 0;
      if (neg_base && ((k & 1U) == 0U)) {
        sp_raise_err("domain-error", "Even root of negative base");
      }
      sp_bigint *pn = bi_pow_u32(bi_abs(qx.num), e_u);
      sp_bigint *pd = bi_pow_u32(qx.den, e_u);
      bool exact_n = false;
      bool exact_d = false;
      sp_bigint *rn = bi_nth_root(pn, k, &exact_n);
      sp_bigint *rd = bi_nth_root(pd, k, &exact_d);
      if (exact_n && exact_d) {
        if (neg_base && ((e_u & 1U) != 0U) && rn->len > 0) rn = bi_clone_sign(rn, -1);
        return rat_canonical_val(rn, rd);
      }
      double mag = sp_host_pow(sp_exact_bi_to_double(bi_abs(qx.num), qx.den), (double)e_u / (double)k);
      return sp_rough_double((neg_base && ((e_u & 1U) != 0U)) ? -mag : mag);
    }
    if (qx.num->sign < 0) {
      sp_raise_err("domain-error", "Fractional power of negative base");
    }
    double fx = sp_exact_bi_to_double(qx.num, qx.den);
    double fy = sp_exact_bi_to_double(ay, qy.den);
    return sp_rough_double(sp_host_pow(fx, fy));
  }
  double fx = sp_num_to_double(x);
  double fy = sp_num_to_double(y);
  if (fx == 0.0 && fy < 0.0) sp_raise_err("div-by-zero", "expt: division by zero");
  return sp_rough_double(sp_host_pow(fx, fy));
}

SP_EXPORT("sp_prim_num_modulo") sp_val sp_prim_num_modulo(sp_val a, sp_val b) {
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) {
    int64_t m = (int64_t)SP_UNFIX(a);
    int64_t n = (int64_t)SP_UNFIX(b);
    if (n == 0) sp_raise_err("domain-error", "modulo: second argument is zero");
    int64_t r = m % n;
    int64_t ans = (n < 0) ? (r <= 0 ? r : r + n) : (r < 0 ? r + n : r);
    return sp_exact_i64(ans);
  }
  if (!sp_exact_is_int(a) || !sp_exact_is_int(b)) {
    sp_raise_err("domain-error", "modulo: expected integer (NumInteger)");
  }
  sp_bigint *za = rat_from_exact(a).num;
  sp_bigint *zb = rat_from_exact(b).num;
  if (zb->len == 0) {
    sp_raise_err("domain-error", "modulo: second argument is zero");
  }
  sp_bigint *r = NULL;
  bi_tdiv_qr(za, zb, NULL, &r);
  if (zb->sign < 0) {
    if (r->sign > 0) r = bi_add(r, zb);
  } else {
    if (r->sign < 0) r = bi_add(r, zb);
  }
  return bi_to_val(r);
}

SP_EXPORT("sp_prim_num_remainder") sp_val sp_prim_num_remainder(sp_val a, sp_val b) {
  if (!sp_is_num_val(a) || !sp_is_num_val(b)) {
    sp_raise_err("domain-error", "Expected Number");
  }
  if (sp_equals_any_zero(b)) sp_raise_err("div-by-zero", "num-remainder by zero");
  if (SP_IS_FIX(a) && SP_IS_FIX(b)) {
    int64_t m = (int64_t)SP_UNFIX(a);
    int64_t n = (int64_t)SP_UNFIX(b);
    return sp_exact_i64(m % n);
  }
  bool rough_out = SP_IS_ROUGH(a) || SP_IS_ROUGH(b);
  sp_rat_parts qa;
  sp_rat_parts qb;
  double fx = 0.0;
  if (!rough_out) {
    qa = rat_from_exact(a);
    qb = rat_from_exact(b);
  } else {
    fx = sp_num_to_double(a);
    double fy = sp_num_to_double(b);
    if (!sp_double_isfinite(fx) || !sp_double_isfinite(fy)) {
      sp_raise_err("domain-error", "Non-finite remainder");
    }
    qa = sp_float_bits_exact_rat(sp_double_to_bits(fx));
    qb = sp_float_bits_exact_rat(sp_double_to_bits(fy));
  }
  sp_bigint *g = bi_gcd(qa.den, qb.den);
  sp_bigint *da_div_g = NULL;
  sp_bigint *db_div_g = NULL;
  bi_udivmod(qa.den, g, &da_div_g, NULL);
  bi_udivmod(qb.den, g, &db_div_g, NULL);
  sp_bigint *lcm = bi_mul(da_div_g, qb.den);
  sp_bigint *xn = bi_mul(qa.num, db_div_g);
  sp_bigint *yn = bi_mul(qb.num, da_div_g);
  sp_bigint *rem = NULL;
  bi_tdiv_qr(xn, yn, NULL, &rem);
  if (rough_out) {
    double r = (rem->len == 0 && sp_double_signbit(fx)) ? -0.0 : sp_exact_bi_to_double(rem, lcm);
    return sp_rough_double(r);
  }
  return rat_canonical_val(rem, lcm);
}

static sp_rat_parts sp_nv_to_round_rat(sp_val nv) {
  if (sp_is_exact_val(nv)) {
    return rat_from_exact(nv);
  }
  if (!SP_IS_ROUGH(nv)) {
    sp_raise_err("domain-error", "Expected Number");
  }
  uint64_t bits = (uint64_t)nv;
  sp_rat_parts q = sp_float_bits_exact_rat(bits);
  if (bi_is_pos_one(q.den)) {
    int64_t m = 0;
    bool fits_js = bi_fits_i64(q.num, &m) && m >= SP_JS_FIX_MIN && m <= SP_JS_FIX_MAX;
    if (!fits_js) {
      return sp_rough_bits_to_dec_rat(bits);
    }
  }
  return q;
}

SP_EXPORT("sp_prim_num_floor") sp_val sp_prim_num_floor(sp_val n) {
  if (SP_IS_FIX(n) || sp_has_tag(n, SP_TAG_BIGINT)) return n;
  if (SP_IS_ROUGH(n)) {
    double f = sp_unbox_rough(n);
    if (f >= -9000000000000000.0 && f <= 9000000000000000.0) {
      int64_t t = (int64_t)f;
      if ((double)t > f) t--;
      return sp_exact_i64(t);
    }
  } else {
    int64_t na = 0;
    uint64_t da = 1ULL;
    if (sp_try_srat64(n, &na, &da)) {
      uint64_t ana = sp_u64_abs_i64(na);
      uint64_t q = ana / da;
      uint64_t r = ana % da;
      int64_t res = na < 0 ? (-(int64_t)q - (r != 0ULL ? 1LL : 0LL)) : (int64_t)q;
      return sp_exact_i64(res);
    }
  }
  sp_rat_parts q = sp_nv_to_round_rat(n);
  return bi_to_val(bi_fdiv_q(q.num, q.den));
}

SP_EXPORT("sp_prim_num_ceiling") sp_val sp_prim_num_ceiling(sp_val n) {
  if (SP_IS_FIX(n) || sp_has_tag(n, SP_TAG_BIGINT)) return n;
  if (SP_IS_ROUGH(n)) {
    double f = sp_unbox_rough(n);
    if (f >= -9000000000000000.0 && f <= 9000000000000000.0) {
      int64_t t = (int64_t)f;
      if ((double)t < f) t++;
      return sp_exact_i64(t);
    }
  } else {
    int64_t na = 0;
    uint64_t da = 1ULL;
    if (sp_try_srat64(n, &na, &da)) {
      uint64_t ana = sp_u64_abs_i64(na);
      uint64_t q = ana / da;
      uint64_t r = ana % da;
      int64_t res = na < 0 ? -(int64_t)q : ((int64_t)q + (r != 0ULL ? 1LL : 0LL));
      return sp_exact_i64(res);
    }
  }
  sp_rat_parts q = sp_nv_to_round_rat(n);
  return bi_to_val(bi_cdiv_q(q.num, q.den));
}

SP_EXPORT("sp_prim_num_truncate") sp_val sp_prim_num_truncate(sp_val n) {
  if (SP_IS_FIX(n) || sp_has_tag(n, SP_TAG_BIGINT)) return n;
  if (SP_IS_ROUGH(n)) {
    double f = sp_unbox_rough(n);
    if (f >= -9000000000000000.0 && f <= 9000000000000000.0) {
      return sp_exact_i64((int64_t)f);
    }
  } else {
    int64_t na = 0;
    uint64_t da = 1ULL;
    if (sp_try_srat64(n, &na, &da)) {
      uint64_t ana = sp_u64_abs_i64(na);
      uint64_t q = ana / da;
      return sp_exact_i64(na < 0 ? -(int64_t)q : (int64_t)q);
    }
  }
  sp_rat_parts q = sp_nv_to_round_rat(n);
  sp_bigint *quo = NULL;
  bi_tdiv_qr(q.num, q.den, &quo, NULL);
  return bi_to_val(quo);
}

static sp_val sp_round_core(sp_val n, bool ties_to_even) {
  if (SP_IS_FIX(n) || sp_has_tag(n, SP_TAG_BIGINT)) return n;
  if (SP_IS_ROUGH(n)) {
    uint64_t bits = (uint64_t)n;
    uint64_t mag = bits & 0x7FFFFFFFFFFFFFFFULL;
    if (mag == 0ULL) return SP_FIX(0);
    bool neg = (bits >> 63) != 0ULL;
    uint32_t bexp = (uint32_t)((bits >> 52) & 0x7FFULL);
    if (bexp < 1022U) return SP_FIX(0);
    uint64_t frac = bits & 0xFFFFFFFFFFFFFULL;
    uint64_t f_mant = (1ULL << 52) | frac;
    if (bexp <= 1074U) {
      uint32_t k = 1075U - bexp;
      uint64_t quo = (k == 53U) ? 0ULL : (f_mant >> k);
      uint64_t rem = (k == 53U) ? f_mant : (f_mant & ((1ULL << k) - 1ULL));
      uint64_t half = 1ULL << (k - 1U);
      if (ties_to_even ? (rem > half || (rem == half && (quo & 1ULL) != 0ULL)) : (rem >= half)) {
        quo++;
      }
      return sp_exact_i64(neg ? -(int64_t)quo : (int64_t)quo);
    }
    double f = sp_unbox_rough(n);
    if (f >= -9000000000000000.0 && f <= 9000000000000000.0) {
      return sp_exact_i64((int64_t)f);
    }
  } else {
    int64_t na = 0;
    uint64_t da = 1ULL;
    if (sp_try_srat64(n, &na, &da) && da <= 0x7FFFFFFFFFFFFFFFULL) {
      bool neg = na < 0;
      uint64_t ana = sp_u64_abs_i64(na);
      uint64_t quo = ana / da;
      uint64_t rem = ana % da;
      uint64_t rem2 = rem << 1U;
      int c = (rem2 < da) ? -1 : ((rem2 > da) ? 1 : 0);
      if (ties_to_even ? (c > 0 || (c == 0 && (quo & 1ULL) != 0ULL)) : (c >= 0)) {
        quo++;
      }
      if (quo <= 0x7FFFFFFFFFFFFFFFULL) {
        return sp_exact_i64(neg ? -(int64_t)quo : (int64_t)quo);
      }
    }
  }
  sp_rat_parts q = sp_nv_to_round_rat(n);
  bool neg = q.num->sign < 0;
  sp_bigint *am = bi_abs(q.num);
  sp_bigint *quo = NULL;
  sp_bigint *rem = NULL;
  bi_udivmod(am, q.den, &quo, &rem);
  sp_bigint *rem2 = bi_shl_bits(rem, 1U);
  int c = bi_cmp(rem2, q.den);
  if (ties_to_even ? (c > 0 || (c == 0 && bi_is_odd(quo))) : (c >= 0)) {
    quo = bi_add(quo, bi_one());
  }
  if (neg && quo->len > 0) quo = bi_clone_sign(quo, -1);
  return bi_to_val(quo);
}

SP_EXPORT("sp_prim_num_round") sp_val sp_prim_num_round(sp_val n) {
  return sp_round_core(n, false);
}

SP_EXPORT("sp_prim_num_round_even") sp_val sp_prim_num_round_even(sp_val n) {
  return sp_round_core(n, true);
}

static sp_val sp_round_digits_with(sp_val (*op)(sp_val), sp_val n, sp_val d) {
  if (!sp_exact_is_int(d)) {
    sp_raise_err("domain-error", "expected an integer (NumInteger)");
  }
  sp_val ten = sp_prim_num_expt(SP_FIX(10), d);
  sp_val prod = sp_num_mul_slow(n, ten);
  sp_val rnd = op(prod);
  return sp_num_div(rnd, ten);
}

static sp_val sp_round_place_with(sp_val (*op)(sp_val), sp_val n, sp_val p) {
  if (!sp_exact_is_int(p)) {
    sp_raise_err("domain-error", "expected an integer (NumInteger)");
  }
  sp_val ten = sp_prim_num_expt(SP_FIX(10), p);
  sp_val quot = sp_num_div(n, ten);
  sp_val rnd = op(quot);
  return sp_num_mul_slow(rnd, ten);
}

SP_EXPORT("sp_prim_num_floor_digits") sp_val sp_prim_num_floor_digits(sp_val n, sp_val d) {
  return sp_round_digits_with(sp_prim_num_floor, n, d);
}
SP_EXPORT("sp_prim_num_ceiling_digits") sp_val sp_prim_num_ceiling_digits(sp_val n, sp_val d) {
  return sp_round_digits_with(sp_prim_num_ceiling, n, d);
}
SP_EXPORT("sp_prim_num_truncate_digits") sp_val sp_prim_num_truncate_digits(sp_val n, sp_val d) {
  return sp_round_digits_with(sp_prim_num_truncate, n, d);
}
SP_EXPORT("sp_prim_num_round_digits") sp_val sp_prim_num_round_digits(sp_val n, sp_val d) {
  return sp_round_digits_with(sp_prim_num_round, n, d);
}
SP_EXPORT("sp_prim_num_round_even_digits") sp_val sp_prim_num_round_even_digits(sp_val n, sp_val d) {
  return sp_round_digits_with(sp_prim_num_round_even, n, d);
}

SP_EXPORT("sp_prim_num_floor_place") sp_val sp_prim_num_floor_place(sp_val n, sp_val p) {
  return sp_round_place_with(sp_prim_num_floor, n, p);
}
SP_EXPORT("sp_prim_num_ceiling_place") sp_val sp_prim_num_ceiling_place(sp_val n, sp_val p) {
  return sp_round_place_with(sp_prim_num_ceiling, n, p);
}
SP_EXPORT("sp_prim_num_truncate_place") sp_val sp_prim_num_truncate_place(sp_val n, sp_val p) {
  return sp_round_place_with(sp_prim_num_truncate, n, p);
}
SP_EXPORT("sp_prim_num_round_place") sp_val sp_prim_num_round_place(sp_val n, sp_val p) {
  return sp_round_place_with(sp_prim_num_round, n, p);
}
SP_EXPORT("sp_prim_num_round_even_place") sp_val sp_prim_num_round_even_place(sp_val n, sp_val p) {
  return sp_round_place_with(sp_prim_num_round_even, n, p);
}

SP_EXPORT("sp_prim_num_exact") sp_val sp_prim_num_exact(sp_val n) {
  if (sp_is_exact_val(n)) return n;
  if (!SP_IS_ROUGH(n)) sp_raise_err("domain-error", "Expected Number");
  return rat_parts_to_val(sp_rough_bits_to_dec_rat((uint64_t)n));
}

SP_EXPORT("sp_prim_num_to_roughnum") sp_val sp_prim_num_to_roughnum(sp_val n) {
  return sp_rough_double(sp_num_to_double(n));
}

SP_EXPORT("sp_prim_num_to_fixnum") sp_val sp_prim_num_to_fixnum(sp_val n) {
  double f = sp_num_to_double(n);
  if (!sp_double_isfinite(f)) {
    sp_raise_err("domain-error", "num-to-fixnum overflow");
  }
  sp_rat_parts q = sp_float_bits_exact_rat(sp_double_to_bits(f));
  if (bi_is_pos_one(q.den)) {
    int64_t m = 0;
    if (bi_fits_i64(q.num, &m) && m >= SP_JS_FIX_MIN && m <= SP_JS_FIX_MAX) {
      return sp_exact_i64(m);
    }
  }
  return sp_rough_double(f);
}

SP_EXPORT("sp_prim_num_is_integer") sp_val sp_prim_num_is_integer(sp_val n) {
  if (!sp_is_num_val(n)) sp_raise_err("domain-error", "Expected Number");
  return SP_BOOL(SP_IS_FIX(n) || sp_has_tag(n, SP_TAG_BIGINT));
}

SP_EXPORT("sp_prim_num_is_rational") sp_val sp_prim_num_is_rational(sp_val n) {
  if (!sp_is_num_val(n)) sp_raise_err("domain-error", "Expected Number");
  return SP_BOOL(sp_is_exact_val(n));
}

SP_EXPORT("sp_prim_num_is_roughnum") sp_val sp_prim_num_is_roughnum(sp_val n) {
  if (!sp_is_num_val(n)) sp_raise_err("domain-error", "Expected Number");
  return SP_BOOL(SP_IS_ROUGH(n));
}

SP_EXPORT("sp_prim_num_is_fixnum") sp_val sp_prim_num_is_fixnum(sp_val n) {
  if (!sp_is_num_val(n)) sp_raise_err("domain-error", "Expected Number");
  if (SP_IS_FIX(n)) return SP_TRUE;
  if (sp_has_tag(n, SP_TAG_BIGINT)) {
    int64_t m = 0;
    if (bi_fits_i64((sp_bigint *)sp_as_obj(n), &m)) {
      return SP_BOOL(m >= SP_JS_FIX_MIN && m <= SP_JS_FIX_MAX);
    }
  }
  return SP_FALSE;
}

SP_EXPORT("sp_prim_num_is_positive") sp_val sp_prim_num_is_positive(sp_val n) {
  return sp_num_gt_slow(n, SP_FIX(0));
}
SP_EXPORT("sp_prim_num_is_negative") sp_val sp_prim_num_is_negative(sp_val n) {
  return sp_num_lt_slow(n, SP_FIX(0));
}
SP_EXPORT("sp_prim_num_is_non_positive") sp_val sp_prim_num_is_non_positive(sp_val n) {
  return sp_num_le_slow(n, SP_FIX(0));
}
SP_EXPORT("sp_prim_num_is_non_negative") sp_val sp_prim_num_is_non_negative(sp_val n) {
  return sp_num_ge_slow(n, SP_FIX(0));
}

SP_EXPORT("sp_prim_check_non_neg_tol") sp_val sp_prim_check_non_neg_tol(sp_val n) {
  if (SP_IS_TRUE(sp_num_lt_slow(n, SP_FIX(0)))) {
    sp_raise_err("domain-error", "negative tolerance");
  }
  return n;
}

static bool sp_num_within_abs_bool(sp_val tol, sp_val x, sp_val y) {
  sp_prim_check_non_neg_tol(tol);
  if (SP_IS_ROUGH(tol) && (uint64_t)tol == 1ULL && (SP_IS_ROUGH(x) || SP_IS_ROUGH(y))) {
    sp_val diff = sp_num_sub_slow(x, y);
    if (sp_double_to_bits(__builtin_fabs(sp_num_to_double(diff))) == 1ULL) {
      sp_raise_err("domain-error", "roughnum tolerance too small");
    }
  }
  sp_rat_parts qx = sp_any_num_to_rat(x);
  sp_rat_parts qy = sp_any_num_to_rat(y);
  sp_rat_parts qt = sp_any_num_to_rat(tol);
  sp_rat_parts err = rat_sub_parts(qx, qy);
  err.num = bi_abs(err.num);
  return rat_cmp_parts(err, qt) <= 0;
}

static bool sp_num_within_rel_core_bool(bool smoothed, sp_val tol, sp_val x, sp_val y) {
  sp_prim_check_non_neg_tol(tol);
  if (!smoothed && sp_equals_any_zero(x) && sp_equals_any_zero(y)) {
    return true;
  }
  sp_rat_parts qx = sp_any_num_to_rat(x);
  sp_rat_parts qy = sp_any_num_to_rat(y);
  sp_rat_parts qt = sp_any_num_to_rat(tol);
  sp_rat_parts err = rat_sub_parts(qx, qy);
  err.num = bi_abs(err.num);
  sp_rat_parts ax = {bi_abs(qx.num), qx.den};
  sp_rat_parts ay = {bi_abs(qy.num), qy.den};
  sp_rat_parts mn = (rat_cmp_parts(ax, ay) <= 0) ? ax : ay;
  sp_rat_parts one = {bi_one(), bi_one()};
  if (smoothed) {
    mn = rat_add_parts(mn, one);
  }
  if (rat_cmp_parts(qt, one) <= 0) {
    sp_rat_parts prod = rat_mul_parts(qt, mn);
    if (SP_IS_ROUGH(tol) && (SP_IS_ROUGH(x) || SP_IS_ROUGH(y))) {
      double adf = sp_exact_bi_to_double(prod.num, prod.den);
      double ef = __builtin_fabs(sp_exact_bi_to_double(err.num, err.den));
      if (sp_double_to_bits(adf) == 1ULL && sp_double_to_bits(ef) == 1ULL) {
        sp_raise_err("domain-error", "roughnum tolerance too small");
      }
    }
    return rat_cmp_parts(err, prod) <= 0;
  }
  if (mn.num->len == 0) {
    if (err.num->len == 0) return true;
    sp_raise_err("div-by-zero", "relative tolerance division by zero");
  }
  sp_rat_parts ratio = rat_div_parts(err, mn);
  return rat_cmp_parts(ratio, qt) <= 0;
}

SP_EXPORT("sp_prim_num_within3") sp_val sp_prim_num_within3(sp_val tol, sp_val x, sp_val y) {
  return SP_BOOL(sp_num_within_rel_core_bool(true, tol, x, y));
}

SP_EXPORT("sp_prim_num_within_abs3") sp_val sp_prim_num_within_abs3(sp_val tol, sp_val x, sp_val y) {
  return SP_BOOL(sp_num_within_abs_bool(tol, x, y));
}

SP_EXPORT("sp_prim_num_within_rel3") sp_val sp_prim_num_within_rel3(sp_val tol, sp_val x, sp_val y) {
  return SP_BOOL(sp_num_within_rel_core_bool(false, tol, x, y));
}

SP_EXPORT("sp_prim_num_random_seed") sp_val sp_prim_num_random_seed(sp_val seed) {
  if (!sp_is_num_val(seed)) {
    sp_raise_err("domain-error", "num-random-seed: expected Number");
  }
  sp_val tr = sp_prim_num_abs(sp_prim_num_truncate(seed));
  sp_val mod = sp_prim_num_modulo(sp_num_add_slow(tr, SP_FIX(1)), SP_FIX(2147483647));
  int64_t st = sp_num_to_exact_i64(mod, "num-random-seed");
  g_rng_seeded = true;
  g_rng_state = (st > 0) ? (uint64_t)st : 1ULL;
  return SP_NOTHING;
}

SP_EXPORT("sp_prim_num_random") sp_val sp_prim_num_random(sp_val max_val) {
  if (!sp_is_num_val(max_val) || SP_IS_TRUE(sp_num_le_slow(max_val, SP_FIX(0)))) {
    sp_raise_err("domain-error", "num-random: expected positive number");
  }
  if (!g_rng_seeded) {
    if (SP_IS_FIX(max_val)) {
      int32_t m = SP_UNFIX(max_val);
      int32_t r = sp_host_random_int(m);
      if (r < 0) r = 0;
      if (r >= m) r = r % m;
      return SP_FIX(r);
    }
    int32_t r31 = sp_host_random_int(2147483647);
    if (r31 < 0) r31 = 0;
    if (sp_exact_is_int(max_val)) {
      int32_t r31_b = sp_host_random_int(2147483647);
      if (r31_b < 0) r31_b = 0;
      uint64_t comb = ((uint64_t)(uint32_t)r31 << 31) ^ (uint64_t)(uint32_t)r31_b;
      sp_val big_r = bi_to_val(bi_from_u64(1, comb));
      return sp_prim_num_modulo(big_r, max_val);
    }
    sp_val frac = sp_num_div(SP_FIX(r31), SP_FIX(2147483647));
    return sp_prim_num_floor(sp_num_mul_slow(sp_prim_num_exact(max_val), frac));
  }
  g_rng_state = (g_rng_state * 48271ULL + 12345ULL) % 2147483647ULL;
  sp_val next_st = SP_FIX((int32_t)g_rng_state);
  if (sp_exact_is_int(max_val)) {
    return sp_prim_num_modulo(next_st, max_val);
  }
  sp_val frac = sp_num_div(next_st, SP_FIX(2147483647));
  return sp_prim_num_floor(sp_num_mul_slow(sp_prim_num_exact(max_val), frac));
}

SP_EXPORT("sp_prim_num_to_string") sp_val sp_prim_num_to_string(sp_val n) {
  sp_bytes_obj *b = sp_num_format_bytes(n);
  return sp_str_lit((const char *)b->data, b->byte_len);
}

static const uint64_t g_pow10_u64[19] = {
  1ULL,
  10ULL,
  100ULL,
  1000ULL,
  10000ULL,
  100000ULL,
  1000000ULL,
  10000000ULL,
  100000000ULL,
  1000000000ULL,
  10000000000ULL,
  100000000000ULL,
  1000000000000ULL,
  10000000000000ULL,
  100000000000000ULL,
  1000000000000000ULL,
  10000000000000000ULL,
  100000000000000000ULL,
  1000000000000000000ULL
};

SP_EXPORT("sp_prim_num_to_string_digits") sp_val sp_prim_num_to_string_digits(sp_val n, sp_val d) {
  if (!sp_exact_is_int(d)) {
    sp_raise_err("domain-error", "num-to-string-digits: expected an integer (NumInteger)");
  }
  int64_t dig = sp_num_to_exact_i64(d, "num-to-string-digits");
  if (dig < -10000 || dig > 10000) {
    sp_raise_err("domain-error", "digits out of range");
  }
  sp_val ten = (dig >= 0 && dig <= 9) ? SP_FIX((int32_t)g_pow10_u64[dig]) : sp_prim_num_expt(SP_FIX(10), d);
  sp_val prod = sp_num_mul_slow(n, ten);
  sp_val rnd = sp_prim_num_round(prod);
  if (dig > 0 && dig <= 18) {
    int64_t m64 = 0;
    bool has_m64 = false;
    if (SP_IS_FIX(rnd)) {
      m64 = (int64_t)SP_UNFIX(rnd);
      has_m64 = true;
    } else if (sp_has_tag(rnd, SP_TAG_BIGINT)) {
      has_m64 = bi_fits_i64((sp_bigint *)sp_as_obj(rnd), &m64);
    }
    if (has_m64) {
      bool neg = m64 < 0;
      uint64_t am64 = sp_u64_abs_i64(m64);
      uint64_t sc64 = g_pow10_u64[dig];
      uint64_t q64 = am64 / sc64;
      uint64_t r64 = am64 % sc64;
      char buf[64];
      size_t pos = 0U;
      if (neg) buf[pos++] = '-';
      pos += sp_u64_to_dec(q64, buf + pos);
      buf[pos++] = '.';
      uint32_t w = (uint32_t)dig;
      for (uint32_t k = w; k > 0U; k--) {
        buf[pos + k - 1U] = (char)('0' + (r64 % 10ULL));
        r64 /= 10ULL;
      }
      pos += w;
      return sp_str_lit(buf, (uint32_t)pos);
    }
  }
  sp_bigint *m = rat_from_exact(rnd).num;
  if (dig <= 0) {
    sp_bigint *sc = bi_pow10((uint32_t)(-dig));
    sp_bigint *val = bi_mul(m, sc);
    sp_bytes_obj *b = bi_format_dec_bytes(val);
    return sp_str_lit((const char *)b->data, b->byte_len);
  }
  uint32_t w = (uint32_t)dig;
  bool neg = m->sign < 0;
  sp_bigint *am = bi_abs(m);
  sp_bigint *sc = bi_pow10(w);
  sp_bigint *quo = NULL;
  sp_bigint *rem = NULL;
  bi_udivmod(am, sc, &quo, &rem);
  sp_bytes_obj *qb = bi_format_dec_bytes(quo);
  sp_bytes_obj *rb = rem->len == 0 ? NULL : bi_format_dec_bytes(rem);
  uint32_t qlen = qb->byte_len;
  uint32_t rlen = rb ? rb->byte_len : 0U;
  uint32_t total = (neg ? 1U : 0U) + qlen + 1U + w;
  sp_val out_val = SP_UNINIT;
  char *out = sp_str_alloc_uninit(total, &out_val);
  uint32_t pos = 0U;
  if (neg) out[pos++] = '-';
  __builtin_memcpy(out + pos, qb->data, qlen);
  pos += qlen;
  out[pos++] = '.';
  if (rlen == 0U) {
    __builtin_memset(out + pos, '0', w);
  } else {
    uint32_t pad = (w > rlen) ? (w - rlen) : 0U;
    if (pad > 0U) __builtin_memset(out + pos, '0', pad);
    __builtin_memcpy(out + pos + pad, rb->data, rlen);
  }
  return out_val;
}
