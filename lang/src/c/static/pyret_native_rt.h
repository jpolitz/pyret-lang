#ifndef PYRET_NATIVE_RT_H
#define PYRET_NATIVE_RT_H

#define _POSIX_C_SOURCE 200809L
#define _XOPEN_SOURCE 700

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <setjmp.h>
#include <math.h>
#include <gmp.h>

typedef uint64_t sp_val;

#define SP_NOTHING ((sp_val)0x02ULL)
#define SP_FALSE   ((sp_val)0x0aULL)
#define SP_TRUE    ((sp_val)0x12ULL)
#define SP_UNINIT  ((sp_val)0x1aULL)

#define SP_FIX_MIN (-(1LL << 61))
#define SP_FIX_MAX ((1LL << 61) - 1LL)
#define SP_JS_FIX_MIN (-9000000000000000LL)
#define SP_JS_FIX_MAX (9000000000000000LL)

#define SP_IS_FIX(v)     (((v) & 1ULL) != 0ULL)
#define SP_FIX(n)        ((((uint64_t)(int64_t)(n)) << 1) | 1ULL)
#define SP_UNFIX(v)      (((int64_t)(v)) >> 1)
#define SP_BOOL(b)       ((b) ? SP_TRUE : SP_FALSE)
#define SP_IS_BOOL(v)    (((v) == SP_TRUE) || ((v) == SP_FALSE))
#define SP_IS_TRUE(v)    ((v) == SP_TRUE)
#define SP_IS_NOTHING(v) ((v) == SP_NOTHING)
#define SP_IS_PTR(v)     ((((v) & 7ULL) == 0ULL) && ((v) != 0ULL))

typedef enum {
  SP_TAG_BIGRAT = 1,
  SP_TAG_ROUGH = 2,
  SP_TAG_STR = 3,
  SP_TAG_CLOSURE = 4,
  SP_TAG_METH = 5,
  SP_TAG_ADT = 6,
  SP_TAG_TUPLE = 7,
  SP_TAG_RECORD = 8,
  SP_TAG_ROW = 9,
  SP_TAG_TABLE = 10,
  SP_TAG_REF = 11,
  SP_TAG_ARRAY = 12,
  SP_TAG_OPAQUE = 13
} sp_tag;

typedef struct sp_obj {
  uint8_t tag;
  uint8_t flags;
  uint16_t aux;
  uint32_t pad;
  uint64_t alloc_id;
} sp_obj;

static inline sp_obj *sp_as_obj(sp_val v) {
  return (sp_obj *)(uintptr_t)v;
}

static inline bool sp_has_tag(sp_val v, sp_tag t) {
  return SP_IS_PTR(v) && sp_as_obj(v)->tag == (uint8_t)t;
}

typedef struct {
  sp_obj hdr;
  mpq_t q;
} sp_bigrat;

typedef struct {
  sp_obj hdr;
  double d;
} sp_rough;

typedef struct {
  sp_obj hdr;
  size_t len;
  uint32_t hash;
  uint8_t has_hash;
  uint8_t is_ascii;
  size_t u16_len;
  uint16_t *u16;
  char data[];
} sp_str;

struct sp_closure;

typedef sp_val (*sp_fn0)(struct sp_closure *self);
typedef sp_val (*sp_fn1)(struct sp_closure *self, sp_val a0);
typedef sp_val (*sp_fn2)(struct sp_closure *self, sp_val a0, sp_val a1);
typedef sp_val (*sp_fn3)(struct sp_closure *self, sp_val a0, sp_val a1, sp_val a2);
typedef sp_val (*sp_fn4)(struct sp_closure *self, sp_val a0, sp_val a1, sp_val a2, sp_val a3);
typedef sp_val (*sp_fn5)(struct sp_closure *self, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4);
typedef sp_val (*sp_fn6)(struct sp_closure *self, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4, sp_val a5);
typedef sp_val (*sp_fnN)(struct sp_closure *self, const sp_val *argv);

typedef struct sp_closure {
  sp_obj hdr;
  void *code;
  int32_t arity;
  int32_t env_len;
  const char *name;
  sp_val env[];
} sp_closure;

typedef struct {
  sp_obj hdr;
  void *code;
  int32_t arity;
  int32_t env_len;
  const char *name;
  sp_val env[];
} sp_meth;

typedef struct {
  sp_obj hdr;
  int32_t adt_id;
  int32_t var_idx;
  const char *var_name;
  uint8_t is_singleton;
  int32_t nargs;
  sp_val cached_raster;
  sp_val fields[];
} sp_adt;

typedef struct {
  sp_obj hdr;
  int32_t len;
  sp_val elems[];
} sp_tuple;

typedef struct {
  const char *name;
  sp_val val;
} sp_field_entry;

typedef struct {
  sp_obj hdr;
  int32_t len;
  sp_field_entry fields[];
} sp_record;

typedef struct {
  sp_obj hdr;
  int32_t ncols;
  sp_val *cols;
  sp_val *vals;
} sp_row;

typedef struct {
  sp_obj hdr;
  int32_t ncols;
  int32_t nrows;
  sp_val *cols;
  sp_val **rows;
} sp_table;

typedef struct {
  sp_obj hdr;
  uint8_t has_val;
  uint8_t is_top_outputs;
  sp_val val;
} sp_ref;

typedef struct {
  sp_obj hdr;
  size_t len;
  sp_val *data;
} sp_array;

typedef struct {
  sp_obj hdr;
  const char *type_name;
  void *ptr;
} sp_opaque;

typedef struct {
  const char *name;
  uint8_t is_singleton;
  int32_t nfields;
} sp_variant_meta;

typedef struct {
  const char *name;
  int32_t nvariants;
  const sp_variant_meta *variants;
} sp_adt_meta;

typedef struct sp_try_frame {
  jmp_buf buf;
  struct sp_try_frame *prev;
  const char *err_tag;
  sp_val err_payload;
  const char *err_msg;
  uint8_t is_exit;
  int32_t exit_code;
  uint8_t quiet_exit;
} sp_try_frame;

extern sp_try_frame *sp_cur_try;
extern const char *sp_cur_loc;

void sp_rt_init(int argc, char **argv, int32_t num_adts, const sp_adt_meta *adts);
int sp_rt_finish(sp_val main_val);
int sp_rt_run_main(sp_val (*entry_fn)(void));

_Noreturn void sp_raise_err(const char *tag, const char *msg);
_Noreturn void sp_raise_user(sp_val val);
sp_val sp_run_try_catch(sp_val body_thunk, sp_val handler_fn);

sp_val sp_exact_lit(const char *num_dec, const char *den_dec);
sp_val sp_rough_bits(uint64_t bits);
sp_val sp_rough_double(double d);
double sp_num_to_double(sp_val v);
int64_t sp_num_to_exact_i64(sp_val v, const char *who);

sp_val sp_str_lit(const char *utf8, size_t len);
sp_val sp_str_cstr(const char *utf8);
const char *sp_str_bytes(sp_val v, size_t *out_len);
uint32_t sp_str_hash(sp_str *s);
bool sp_str_eq_raw(sp_str *a, sp_str *b);

sp_closure *sp_alloc_closure(void *code, int32_t arity, int32_t env_len, const char *name);
sp_val sp_mk_closure(void *code, int32_t arity, int32_t env_len, const char *name, const sp_val *env);
sp_meth *sp_alloc_meth(void *code, int32_t arity, int32_t env_len);
sp_val sp_mk_meth(void *code, int32_t arity, int32_t env_len, const sp_val *env);
sp_val sp_bind_meth(sp_meth *m, sp_val self_val);
sp_val sp_apply(sp_val fn_val, int32_t argc, const sp_val *argv);

sp_val sp_get_singleton(int32_t adt_id, int32_t var_idx);
sp_val sp_mk_adt(int32_t adt_id, int32_t var_idx, int32_t nargs, const sp_val *args);
sp_val sp_mk_adt1(int32_t adt_id, int32_t var_idx, sp_val a0);
sp_val sp_mk_adt2(int32_t adt_id, int32_t var_idx, sp_val a0, sp_val a1);
sp_val sp_mk_adt3(int32_t adt_id, int32_t var_idx, sp_val a0, sp_val a1, sp_val a2);
sp_val sp_mk_adt4(int32_t adt_id, int32_t var_idx, sp_val a0, sp_val a1, sp_val a2, sp_val a3);

static inline bool sp_is_adt_raw(sp_val v, int32_t adt_id) {
  return sp_has_tag(v, SP_TAG_ADT) && ((sp_adt *)sp_as_obj(v))->adt_id == adt_id;
}

static inline bool sp_is_variant_raw(sp_val v, int32_t adt_id, int32_t var_idx) {
  if (!sp_has_tag(v, SP_TAG_ADT)) return false;
  sp_adt *a = (sp_adt *)sp_as_obj(v);
  return a->adt_id == adt_id && a->var_idx == var_idx;
}

static inline int32_t sp_adt_var(sp_val v) {
  return ((sp_adt *)sp_as_obj(v))->var_idx;
}

static inline sp_val sp_adt_field(sp_val v, int32_t idx) {
  return ((sp_adt *)sp_as_obj(v))->fields[idx];
}

sp_val sp_mk_tuple(int32_t len, const sp_val *elems);
static inline sp_val sp_tuple_get(sp_val tup, int32_t idx) {
  return ((sp_tuple *)sp_as_obj(tup))->elems[idx];
}

sp_val sp_mk_record(int32_t len, const sp_field_entry *fields);
sp_val sp_rec_extend(sp_val base, int32_t nupdates, const sp_field_entry *updates, int32_t nlate, const char *const *late_meths);
sp_val sp_get_field(sp_val obj, const char *field);
bool sp_record_lookup(sp_val obj, const char *field, sp_val *out_val);

sp_val sp_mk_row(int32_t ncols, const sp_field_entry *fields);
sp_val sp_mk_row1(sp_val col, sp_val val);
sp_val sp_row_get(sp_val row, sp_val col);
sp_val sp_row_has(sp_val row, sp_val col);
sp_val sp_row_col_count(sp_val row);
sp_val sp_row_col_name_n(sp_val row, sp_val idx);

sp_val sp_mk_table(int32_t ncols, const char *const *cols, int32_t nrows, const sp_val *flat_cells);
sp_val sp_table_empty1(sp_val col);
sp_val sp_table_empty_from_row(sp_val row);
sp_val sp_table_len(sp_val tbl);
sp_val sp_table_col_count(sp_val tbl);
sp_val sp_table_col_name_n(sp_val tbl, sp_val idx);
sp_val sp_table_row_n(sp_val tbl, sp_val idx);
sp_val sp_table_cell(sp_val tbl, sp_val row_idx, sp_val col);
sp_val sp_table_cell_index(sp_val tbl, sp_val row_idx, sp_val col_idx);
sp_val sp_table_row(sp_val tbl, int32_t nargs, const sp_val *args);
sp_val sp_table_empty(sp_val tbl);
sp_val sp_table_add_row(sp_val tbl, sp_val row);
sp_val sp_table_stack(sp_val t1, sp_val t2);
sp_val sp_table_hconcat(sp_val t1, sp_val t2);
sp_val sp_table_replace_col(sp_val tbl, sp_val col, sp_val vals_tbl);
sp_val sp_table_drop(sp_val tbl, sp_val col);
sp_val sp_table_rename(sp_val tbl, sp_val old_col, sp_val new_col);
sp_val sp_table_select(sp_val tbl, int32_t ncols, const sp_val *cols);

sp_val sp_alloc_ref(sp_val init);
sp_val sp_alloc_uninit(void);
sp_val sp_deref(sp_val r);
sp_val sp_set_ref(sp_val r, sp_val v);
sp_val sp_get_store_ref(int32_t loc);

sp_val sp_mk_raw_array(size_t len, const sp_val *elems);
sp_val sp_raw_array_of(sp_val init, sp_val count);
sp_val sp_raw_array_get(sp_val arr, sp_val idx);
sp_val sp_raw_array_set(sp_val arr, sp_val idx, sp_val val);
sp_val sp_raw_array_len(sp_val arr);
sp_val sp_get_store_arr(int32_t loc);

sp_val sp_mk_opaque(const char *type_name, void *ptr);
void *sp_unwrap_opaque(sp_val v, const char *type_name);

sp_val sp_rt_list_empty(void);
sp_val sp_rt_list_link(sp_val first, sp_val rest);
sp_val sp_rt_list_from_array(size_t n, const sp_val *items);
sp_val sp_rt_option_none(void);
sp_val sp_rt_option_some(sp_val v);

sp_val sp_num_add_slow(sp_val a, sp_val b);
sp_val sp_num_sub_slow(sp_val a, sp_val b);
sp_val sp_num_mul_slow(sp_val a, sp_val b);
sp_val sp_num_div(sp_val a, sp_val b);
sp_val sp_num_lt_slow(sp_val a, sp_val b);
sp_val sp_num_le_slow(sp_val a, sp_val b);
sp_val sp_num_gt_slow(sp_val a, sp_val b);
sp_val sp_num_ge_slow(sp_val a, sp_val b);
sp_val sp_num_equal_slow(sp_val a, sp_val b);

static inline sp_val sp_num_add(sp_val a, sp_val b) {
  if (__builtin_expect((a & b & 1ULL) != 0ULL, 1)) {
    __int128 r = (__int128)SP_UNFIX(a) + (__int128)SP_UNFIX(b);
    if (__builtin_expect(r >= SP_FIX_MIN && r <= SP_FIX_MAX, 1)) {
      return SP_FIX((int64_t)r);
    }
  }
  return sp_num_add_slow(a, b);
}

static inline sp_val sp_num_sub(sp_val a, sp_val b) {
  if (__builtin_expect((a & b & 1ULL) != 0ULL, 1)) {
    __int128 r = (__int128)SP_UNFIX(a) - (__int128)SP_UNFIX(b);
    if (__builtin_expect(r >= SP_FIX_MIN && r <= SP_FIX_MAX, 1)) {
      return SP_FIX((int64_t)r);
    }
  }
  return sp_num_sub_slow(a, b);
}

static inline sp_val sp_num_mul(sp_val a, sp_val b) {
  if (__builtin_expect((a & b & 1ULL) != 0ULL, 1)) {
    __int128 r = (__int128)SP_UNFIX(a) * (__int128)SP_UNFIX(b);
    if (__builtin_expect(r >= SP_FIX_MIN && r <= SP_FIX_MAX, 1)) {
      return SP_FIX((int64_t)r);
    }
  }
  return sp_num_mul_slow(a, b);
}

static inline sp_val sp_num_lt(sp_val a, sp_val b) {
  if (__builtin_expect((a & b & 1ULL) != 0ULL, 1)) {
    return SP_BOOL(SP_UNFIX(a) < SP_UNFIX(b));
  }
  return sp_num_lt_slow(a, b);
}

static inline sp_val sp_num_le(sp_val a, sp_val b) {
  if (__builtin_expect((a & b & 1ULL) != 0ULL, 1)) {
    return SP_BOOL(SP_UNFIX(a) <= SP_UNFIX(b));
  }
  return sp_num_le_slow(a, b);
}

static inline sp_val sp_num_gt(sp_val a, sp_val b) {
  if (__builtin_expect((a & b & 1ULL) != 0ULL, 1)) {
    return SP_BOOL(SP_UNFIX(a) > SP_UNFIX(b));
  }
  return sp_num_gt_slow(a, b);
}

static inline sp_val sp_num_ge(sp_val a, sp_val b) {
  if (__builtin_expect((a & b & 1ULL) != 0ULL, 1)) {
    return SP_BOOL(SP_UNFIX(a) >= SP_UNFIX(b));
  }
  return sp_num_ge_slow(a, b);
}

static inline sp_val sp_num_equal(sp_val a, sp_val b) {
  if (__builtin_expect((a & b & 1ULL) != 0ULL, 1)) {
    return SP_BOOL(a == b);
  }
  return sp_num_equal_slow(a, b);
}

static inline sp_val sp_call0(sp_val fn) {
  sp_closure *c = (sp_closure *)sp_as_obj(fn);
  if (__builtin_expect(c->arity == 0, 1)) return ((sp_fn0)c->code)(c);
  return sp_apply(fn, 0, NULL);
}

static inline sp_val sp_call1(sp_val fn, sp_val a0) {
  sp_closure *c = (sp_closure *)sp_as_obj(fn);
  if (__builtin_expect(c->arity == 1, 1)) return ((sp_fn1)c->code)(c, a0);
  sp_val argv[1] = {a0};
  return sp_apply(fn, 1, argv);
}

static inline sp_val sp_call2(sp_val fn, sp_val a0, sp_val a1) {
  sp_closure *c = (sp_closure *)sp_as_obj(fn);
  if (__builtin_expect(c->arity == 2, 1)) return ((sp_fn2)c->code)(c, a0, a1);
  sp_val argv[2] = {a0, a1};
  return sp_apply(fn, 2, argv);
}

static inline sp_val sp_call3(sp_val fn, sp_val a0, sp_val a1, sp_val a2) {
  sp_closure *c = (sp_closure *)sp_as_obj(fn);
  if (__builtin_expect(c->arity == 3, 1)) return ((sp_fn3)c->code)(c, a0, a1, a2);
  sp_val argv[3] = {a0, a1, a2};
  return sp_apply(fn, 3, argv);
}

static inline sp_val sp_call4(sp_val fn, sp_val a0, sp_val a1, sp_val a2, sp_val a3) {
  sp_closure *c = (sp_closure *)sp_as_obj(fn);
  if (__builtin_expect(c->arity == 4, 1)) return ((sp_fn4)c->code)(c, a0, a1, a2, a3);
  sp_val argv[4] = {a0, a1, a2, a3};
  return sp_apply(fn, 4, argv);
}

static inline sp_val sp_call5(sp_val fn, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4) {
  sp_closure *c = (sp_closure *)sp_as_obj(fn);
  if (__builtin_expect(c->arity == 5, 1)) return ((sp_fn5)c->code)(c, a0, a1, a2, a3, a4);
  sp_val argv[5] = {a0, a1, a2, a3, a4};
  return sp_apply(fn, 5, argv);
}

static inline sp_val sp_call6(sp_val fn, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4, sp_val a5) {
  sp_closure *c = (sp_closure *)sp_as_obj(fn);
  if (__builtin_expect(c->arity == 6, 1)) return ((sp_fn6)c->code)(c, a0, a1, a2, a3, a4, a5);
  sp_val argv[6] = {a0, a1, a2, a3, a4, a5};
  return sp_apply(fn, 6, argv);
}

sp_val sp_prim_num_max(sp_val a, sp_val b);
sp_val sp_prim_num_min(sp_val a, sp_val b);
sp_val sp_prim_num_abs(sp_val n);
sp_val sp_prim_num_sqr(sp_val n);
sp_val sp_prim_num_sqrt(sp_val n);
sp_val sp_prim_num_sin(sp_val n);
sp_val sp_prim_num_cos(sp_val n);
sp_val sp_prim_num_tan(sp_val n);
sp_val sp_prim_num_asin(sp_val n);
sp_val sp_prim_num_acos(sp_val n);
sp_val sp_prim_num_atan(sp_val n);
sp_val sp_prim_num_atan2(sp_val y, sp_val x);
sp_val sp_prim_num_exp(sp_val n);
sp_val sp_prim_num_log(sp_val n);
sp_val sp_prim_num_expt(sp_val x, sp_val y);
sp_val sp_prim_num_modulo(sp_val a, sp_val b);
sp_val sp_prim_num_remainder(sp_val a, sp_val b);
sp_val sp_prim_num_floor(sp_val n);
sp_val sp_prim_num_ceiling(sp_val n);
sp_val sp_prim_num_truncate(sp_val n);
sp_val sp_prim_num_round(sp_val n);
sp_val sp_prim_num_round_even(sp_val n);
sp_val sp_prim_num_floor_digits(sp_val n, sp_val d);
sp_val sp_prim_num_ceiling_digits(sp_val n, sp_val d);
sp_val sp_prim_num_truncate_digits(sp_val n, sp_val d);
sp_val sp_prim_num_round_digits(sp_val n, sp_val d);
sp_val sp_prim_num_round_even_digits(sp_val n, sp_val d);
sp_val sp_prim_num_floor_place(sp_val n, sp_val p);
sp_val sp_prim_num_ceiling_place(sp_val n, sp_val p);
sp_val sp_prim_num_truncate_place(sp_val n, sp_val p);
sp_val sp_prim_num_round_place(sp_val n, sp_val p);
sp_val sp_prim_num_round_even_place(sp_val n, sp_val p);
sp_val sp_prim_num_exact(sp_val n);
sp_val sp_prim_num_to_roughnum(sp_val n);
sp_val sp_prim_num_to_fixnum(sp_val n);
sp_val sp_prim_num_is_integer(sp_val n);
sp_val sp_prim_num_is_rational(sp_val n);
sp_val sp_prim_num_is_roughnum(sp_val n);
sp_val sp_prim_num_is_fixnum(sp_val n);
sp_val sp_prim_num_is_positive(sp_val n);
sp_val sp_prim_num_is_negative(sp_val n);
sp_val sp_prim_num_is_non_positive(sp_val n);
sp_val sp_prim_num_is_non_negative(sp_val n);
sp_val sp_prim_check_non_neg_tol(sp_val n);
sp_val sp_prim_num_within3(sp_val tol, sp_val x, sp_val y);
sp_val sp_prim_num_within_abs3(sp_val tol, sp_val x, sp_val y);
sp_val sp_prim_num_within_rel3(sp_val tol, sp_val x, sp_val y);
sp_val sp_prim_num_to_string(sp_val n);
sp_val sp_prim_num_to_string_digits(sp_val n, sp_val d);

sp_val sp_prim_str_append(sp_val a, sp_val b);
sp_val sp_prim_str_equal(sp_val a, sp_val b);
sp_val sp_prim_str_lt(sp_val a, sp_val b);
sp_val sp_prim_str_le(sp_val a, sp_val b);
sp_val sp_prim_str_gt(sp_val a, sp_val b);
sp_val sp_prim_str_ge(sp_val a, sp_val b);
sp_val sp_prim_str_length(sp_val s);
sp_val sp_prim_str_repeat(sp_val s, sp_val n);
sp_val sp_prim_str_substring(sp_val s, sp_val lo, sp_val hi);
sp_val sp_prim_str_char_at(sp_val s, sp_val idx);
sp_val sp_prim_str_replace(sp_val s, sp_val find, sp_val repl);
sp_val sp_prim_str_contains(sp_val s, sp_val needle);
sp_val sp_prim_str_starts_with(sp_val s, sp_val pref);
sp_val sp_prim_str_ends_with(sp_val s, sp_val suf);
sp_val sp_prim_str_index_of(sp_val s, sp_val needle);
sp_val sp_prim_str_find(sp_val s, sp_val needle);
sp_val sp_prim_str_to_upper(sp_val s);
sp_val sp_prim_str_to_lower(sp_val s);
sp_val sp_prim_str_is_number(sp_val s);
sp_val sp_prim_str_parse_num(sp_val s);
sp_val sp_prim_str_to_code_point(sp_val s);
sp_val sp_prim_str_from_code_point(sp_val n);

static inline sp_val sp_prim_bool_not(sp_val b) {
  return (b == SP_TRUE) ? SP_FALSE : SP_TRUE;
}

sp_val sp_prim_equal_always(sp_val a, sp_val b);
sp_val sp_prim_not_equal_always(sp_val a, sp_val b);
sp_val sp_prim_equal_now(sp_val a, sp_val b);
sp_val sp_prim_identical(sp_val a, sp_val b);
sp_val sp_prim_roughly_equal(sp_val a, sp_val b);
sp_val sp_prim_roughly_equal_now(sp_val a, sp_val b);
sp_val sp_prim_within3(sp_val tol, sp_val a, sp_val b);
sp_val sp_prim_within_abs3(sp_val tol, sp_val a, sp_val b);
sp_val sp_prim_within_rel3(sp_val tol, sp_val a, sp_val b);
sp_val sp_prim_within_now3(sp_val tol, sp_val a, sp_val b);
sp_val sp_prim_within_abs_now3(sp_val tol, sp_val a, sp_val b);
sp_val sp_prim_within_rel_now3(sp_val tol, sp_val a, sp_val b);

sp_val sp_prim_to_string(sp_val v);
sp_val sp_prim_to_repr(sp_val v);
sp_val sp_prim_is_boolean(sp_val v);
sp_val sp_prim_is_number(sp_val v);
sp_val sp_prim_is_string(sp_val v);
sp_val sp_prim_is_nothing(sp_val v);
sp_val sp_prim_is_function(sp_val v);
sp_val sp_prim_is_tuple(sp_val v);
sp_val sp_prim_is_object(sp_val v);
sp_val sp_prim_is_table(sp_val v);
sp_val sp_prim_is_row(sp_val v);
sp_val sp_prim_is_raw_array(sp_val v);
sp_val sp_prim_is_ref(sp_val v);
sp_val sp_prim_has_field(sp_val v, sp_val field);
sp_val sp_prim_print_val(sp_val v);

sp_val sp_prim_time_now(void);
sp_val sp_prim_io_input(void);
sp_val sp_prim_io_prompt(sp_val msg);
sp_val sp_prim_fs_read_file(sp_val p);
sp_val sp_prim_fs_write_file(sp_val p, sp_val content);
sp_val sp_prim_fs_append_file(sp_val p, sp_val content);
sp_val sp_prim_fs_exists(sp_val p);
sp_val sp_prim_fs_is_file(sp_val p);
sp_val sp_prim_fs_is_dir(sp_val p);
sp_val sp_prim_fs_create_dir(sp_val p);
sp_val sp_prim_fs_list_files(sp_val p);
sp_val sp_prim_fs_stat_times(sp_val p);
sp_val sp_prim_fs_real_path(sp_val p);

sp_val sp_prim_path_join(sp_val a, sp_val b);
sp_val sp_prim_path_resolve(sp_val p);
sp_val sp_prim_path_relative(sp_val from, sp_val to);
sp_val sp_prim_path_normalize(sp_val p);
sp_val sp_prim_path_dirname(sp_val p);
sp_val sp_prim_path_basename(sp_val p, sp_val ext);
sp_val sp_prim_path_extname(sp_val p);
sp_val sp_prim_path_is_absolute(sp_val p);
sp_val sp_prim_path_sep(void);

sp_val sp_prim_sys_exit(sp_val code, sp_val quiet);
sp_val sp_prim_sys_get_cli_args(void);
sp_val sp_prim_unmodeled_host(void);

sp_val sp_ffi_unmodeled_closure(int32_t arity, const char *name);

sp_val sp_ffi_image_url(sp_closure *self, sp_val url);
sp_val sp_ffi_image_file(sp_closure *self, sp_val path);
sp_val sp_ffi_save_image(sp_closure *self, sp_val img, sp_val path);
sp_val sp_ffi_measure_text(sp_closure *self, const sp_val *argv);
sp_val sp_ffi_rasterize(sp_closure *self, sp_val img);
sp_val sp_ffi_color_at(sp_closure *self, sp_val img, sp_val x, sp_val y);
sp_val sp_ffi_images_difference(sp_closure *self, sp_val img1, sp_val img2);
sp_val sp_ffi_images_equal(sp_closure *self, sp_val img1, sp_val img2);
bool sp_is_image_adt(sp_val v);

sp_val sp_ffi_sdict_imm_empty(sp_closure *self);
sp_val sp_ffi_sdict_imm_from_raw_pairs(sp_closure *self, sp_val pairs);
sp_val sp_ffi_sdict_imm_from_list_pairs(sp_closure *self, sp_val pairs);
sp_val sp_ffi_sdict_imm_from_keys_val(sp_closure *self, sp_val keys, sp_val val);
sp_val sp_ffi_sdict_imm_get(sp_closure *self, sp_val box, sp_val key);
sp_val sp_ffi_sdict_imm_get_value(sp_closure *self, sp_val box, sp_val key);
sp_val sp_ffi_sdict_imm_has_key(sp_closure *self, sp_val box, sp_val key);
sp_val sp_ffi_sdict_imm_count(sp_closure *self, sp_val box);
sp_val sp_ffi_sdict_imm_set(sp_closure *self, sp_val box, sp_val key, sp_val val);
sp_val sp_ffi_sdict_imm_remove(sp_closure *self, sp_val box, sp_val key);
sp_val sp_ffi_sdict_imm_merge_imm(sp_closure *self, sp_val b1, sp_val b2);
sp_val sp_ffi_sdict_imm_merge_mut(sp_closure *self, sp_val b1, sp_val b2);
sp_val sp_ffi_sdict_imm_keys_list(sp_closure *self, sp_val box);
sp_val sp_ffi_sdict_imm_keys_raw(sp_closure *self, sp_val box);
sp_val sp_ffi_sdict_imm_items(sp_closure *self, sp_val box);
sp_val sp_ffi_sdict_imm_to_mut(sp_closure *self, sp_val box);
sp_val sp_ffi_sdict_imm_same_keys(sp_closure *self, sp_val b1, sp_val b2);
sp_val sp_ffi_sdict_imm_each(sp_closure *self, sp_val box, sp_val fn);
sp_val sp_ffi_sdict_imm_each_key(sp_closure *self, sp_val box, sp_val fn);
sp_val sp_ffi_sdict_imm_map_keys(sp_closure *self, sp_val box, sp_val fn);
sp_val sp_ffi_sdict_imm_fold_keys_method(sp_closure *self, sp_val box, sp_val fn, sp_val init);

sp_val sp_ffi_sdict_mut_empty(sp_closure *self);
sp_val sp_ffi_sdict_mut_from_raw_pairs(sp_closure *self, sp_val pairs);
sp_val sp_ffi_sdict_mut_from_list_pairs(sp_closure *self, sp_val pairs);
sp_val sp_ffi_sdict_mut_get(sp_closure *self, sp_val box, sp_val key);
sp_val sp_ffi_sdict_mut_get_value(sp_closure *self, sp_val box, sp_val key);
sp_val sp_ffi_sdict_mut_has_key(sp_closure *self, sp_val box, sp_val key);
sp_val sp_ffi_sdict_mut_count(sp_closure *self, sp_val box);
sp_val sp_ffi_sdict_mut_set(sp_closure *self, sp_val box, sp_val key, sp_val val);
sp_val sp_ffi_sdict_mut_remove(sp_closure *self, sp_val box, sp_val key);
sp_val sp_ffi_sdict_mut_merge_mut(sp_closure *self, sp_val b1, sp_val b2);
sp_val sp_ffi_sdict_mut_merge_imm(sp_closure *self, sp_val b1, sp_val b2);
sp_val sp_ffi_sdict_mut_clone(sp_closure *self, sp_val box);
sp_val sp_ffi_sdict_mut_to_imm(sp_closure *self, sp_val box);
sp_val sp_ffi_sdict_mut_keys_list(sp_closure *self, sp_val box);
sp_val sp_ffi_sdict_mut_keys_raw(sp_closure *self, sp_val box);
sp_val sp_ffi_sdict_mut_items(sp_closure *self, sp_val box);
sp_val sp_ffi_sdict_mut_same_keys(sp_closure *self, sp_val b1, sp_val b2);
sp_val sp_ffi_sdict_mut_each(sp_closure *self, sp_val box, sp_val fn);
sp_val sp_ffi_sdict_mut_each_key(sp_closure *self, sp_val box, sp_val fn);
sp_val sp_ffi_sdict_mut_map_keys(sp_closure *self, sp_val box, sp_val fn);
sp_val sp_ffi_sdict_mut_fold_keys_method(sp_closure *self, sp_val box, sp_val fn, sp_val init);

sp_val sp_ffi_csv_parse_string(sp_closure *self, sp_val str, sp_val opts);
sp_val sp_ffi_csv_read_options(sp_closure *self, sp_val opts);
sp_val sp_ffi_csv_fetch_url(sp_closure *self, sp_val url);

#endif
