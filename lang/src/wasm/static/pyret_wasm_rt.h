#ifndef PYRET_WASM_RT_H
#define PYRET_WASM_RT_H

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

typedef uint64_t sp_val;

#define SP_NAN_LIMIT    0xFFF8000000000000ULL
#define SP_TAG_FIX_BASE 0xFFF8000000000000ULL
#define SP_TAG_IMM_BASE 0xFFF9000000000000ULL
#define SP_TAG_PTR_BASE 0xFFFA000000000000ULL
#define SP_TAG_HST_BASE 0xFFFB000000000000ULL

#define SP_HI_FIX 0xFFF80000U
#define SP_HI_IMM 0xFFF90000U
#define SP_HI_PTR 0xFFFA0000U
#define SP_HI_HST 0xFFFB0000U

#define SP_NOTHING (SP_TAG_IMM_BASE | 0ULL)
#define SP_FALSE   (SP_TAG_IMM_BASE | 1ULL)
#define SP_TRUE    (SP_TAG_IMM_BASE | 2ULL)
#define SP_UNINIT  (SP_TAG_IMM_BASE | 3ULL)

#define SP_FIX_MIN (-2147483647LL - 1LL)
#define SP_FIX_MAX (2147483647LL)
#define SP_JS_FIX_MIN (-9000000000000000LL)
#define SP_JS_FIX_MAX (9000000000000000LL)

#define SP_IS_ROUGH(v)   (((uint64_t)(v)) < SP_NAN_LIMIT)
#define SP_IS_FIX(v)     (((uint32_t)(((uint64_t)(v)) >> 32)) == SP_HI_FIX)
#define SP_FIX(n)        (SP_TAG_FIX_BASE | (uint64_t)(uint32_t)(int32_t)(n))
#define SP_UNFIX(v)      ((int32_t)(uint32_t)(v))
#define SP_BOOL(b)       ((b) ? SP_TRUE : SP_FALSE)
#define SP_IS_BOOL(v)    (((v) == SP_TRUE) || ((v) == SP_FALSE))
#define SP_IS_TRUE(v)    ((v) == SP_TRUE)
#define SP_IS_NOTHING(v) ((v) == SP_NOTHING)
#define SP_IS_UNINIT(v)  ((v) == SP_UNINIT)
#define SP_IS_PTR(v)     (((uint32_t)(((uint64_t)(v)) >> 32)) == SP_HI_PTR)
#define SP_IS_HOST(v)    (((uint32_t)(((uint64_t)(v)) >> 32)) == SP_HI_HST)
#define SP_PTR_VAL(p)    (SP_TAG_PTR_BASE | (uint64_t)(uint32_t)(uintptr_t)(p))
#define SP_HOST_VAL(id)  (SP_TAG_HST_BASE | (uint64_t)(uint32_t)(id))
#define SP_HOST_ID(v)    ((uint32_t)(v))

typedef enum {
  SP_TAG_BIGINT = 1,
  SP_TAG_BIGRAT = 2,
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
  SP_TAG_EXN = 13,
  SP_TAG_BYTES = 14,
  SP_TAG_VALVEC = 15,
  SP_TAG_PTRVEC = 16,
  SP_TAG_HAMT_INODE = 17,
  SP_TAG_HAMT_LNODE = 18,
  SP_TAG_HAMT_CNODE = 19,
  SP_TAG_IMM_DICT = 20,
  SP_TAG_MUT_DICT = 21
} sp_tag;

typedef struct sp_obj {
  uint8_t tag;
  uint8_t gc_mark;
  uint16_t aux;
  uint32_t alloc_bytes;
  uint64_t alloc_id;
} sp_obj;

static inline sp_obj *sp_as_obj(sp_val v) {
  return (sp_obj *)(uintptr_t)(uint32_t)v;
}

static inline bool sp_has_tag(sp_val v, sp_tag t) {
  return SP_IS_PTR(v) && sp_as_obj(v)->tag == (uint8_t)t;
}

static inline double sp_unbox_rough(sp_val v) {
  double d;
  __builtin_memcpy(&d, &v, sizeof(double));
  return d;
}

typedef struct {
  sp_obj hdr;
  uint32_t byte_len;
  uint32_t pad32;
  uint8_t data[];
} sp_bytes_obj;

typedef struct {
  sp_obj hdr;
  uint32_t count;
  uint32_t pad32;
  sp_val elems[];
} sp_valvec_obj;

typedef struct {
  sp_obj hdr;
  uint32_t count;
  uint32_t pad32;
  sp_obj *ptrs[];
} sp_ptrvec_obj;

typedef struct {
  sp_obj hdr;
  int32_t sign;
  uint32_t len;
  uint32_t limbs[];
} sp_bigint;

typedef struct {
  sp_obj hdr;
  sp_bigint *num;
  sp_bigint *den;
} sp_bigrat;

typedef struct {
  sp_obj hdr;
  uint32_t len;
  uint32_t hash;
  uint8_t has_hash;
  uint8_t is_ascii;
  uint16_t pad16;
  uint32_t u16_len;
  sp_bytes_obj *u16_buf;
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
  int32_t is_singleton;
  int32_t nargs;
  uint32_t pad32;
  sp_val aux_cache;
  sp_val fields[];
} sp_adt;

typedef struct {
  sp_obj hdr;
  int32_t len;
  uint32_t pad32;
  sp_val elems[];
} sp_tuple;

typedef struct {
  const char *name;
  uint32_t pad32;
  sp_val val;
} sp_field_entry;

typedef struct {
  sp_obj hdr;
  int32_t len;
  uint32_t pad32;
  sp_field_entry fields[];
} sp_record;

typedef struct {
  sp_obj hdr;
  int32_t ncols;
  sp_valvec_obj *cols;
  sp_valvec_obj *vals;
} sp_row;

typedef struct {
  sp_obj hdr;
  int32_t ncols;
  int32_t nrows;
  sp_valvec_obj *cols;
  sp_ptrvec_obj *rows;
} sp_table;

typedef struct {
  sp_obj hdr;
  uint8_t has_val;
  uint8_t is_top_outputs;
  uint16_t pad16;
  uint32_t pad32;
  sp_val val;
} sp_ref;

typedef struct {
  sp_obj hdr;
  uint32_t len;
  sp_valvec_obj *data;
} sp_array;

typedef struct {
  sp_obj hdr;
  const char *err_tag;
  sp_bytes_obj *err_msg_buf;
  sp_val err_payload;
  uint8_t is_exit;
  uint8_t quiet_exit;
  uint16_t pad16;
  int32_t exit_code;
} sp_exn;

typedef struct {
  const char *name;
  uint8_t is_singleton;
  uint8_t pad[3];
  int32_t nfields;
} sp_variant_meta;

typedef struct {
  const char *name;
  int32_t nvariants;
  const sp_variant_meta *variants;
} sp_adt_meta;

_Static_assert(sizeof(sp_obj) == 16, "sp_obj must be 16 bytes");
_Static_assert(offsetof(sp_closure, env) == 32, "sp_closure.env must be at 32");
_Static_assert(offsetof(sp_meth, env) == 32, "sp_meth.env must be at 32");
_Static_assert(offsetof(sp_adt, fields) == 48, "sp_adt.fields must be at 48");
_Static_assert(offsetof(sp_tuple, elems) == 24, "sp_tuple.elems must be at 24");
_Static_assert(offsetof(sp_ref, val) == 24, "sp_ref.val must be at 24");
_Static_assert(sizeof(sp_field_entry) == 16, "sp_field_entry must be 16 bytes");
_Static_assert(offsetof(sp_record, fields) == 24, "sp_record.fields must be at 24");

#define SP_IMPORT(name) __attribute__((import_module("host"), import_name(name)))
#define SP_EXPORT(name) __attribute__((export_name(name), used))

SP_IMPORT("sin") double sp_host_sin(double x);
SP_IMPORT("cos") double sp_host_cos(double x);
SP_IMPORT("tan") double sp_host_tan(double x);
SP_IMPORT("asin") double sp_host_asin(double x);
SP_IMPORT("acos") double sp_host_acos(double x);
SP_IMPORT("atan") double sp_host_atan(double x);
SP_IMPORT("atan2") double sp_host_atan2(double y, double x);
SP_IMPORT("exp") double sp_host_exp(double x);
SP_IMPORT("log") double sp_host_log(double x);
SP_IMPORT("pow") double sp_host_pow(double x, double y);
SP_IMPORT("random_int") int32_t sp_host_random_int(int32_t max_excl);
SP_IMPORT("write") void sp_host_write(int32_t fd, const char *ptr, uint32_t len);
SP_IMPORT("str_case") sp_val sp_host_str_case(int32_t is_upper, const char *ptr, uint32_t len);
SP_IMPORT("sys_op") sp_val sp_host_sys_op(int32_t op, sp_val a, sp_val b);
SP_IMPORT("ffi_call") sp_val sp_host_ffi_call(int32_t slot, int32_t argc, const sp_val *argv);
SP_IMPORT("ffi_call_async") sp_val sp_host_ffi_call_async(int32_t slot, int32_t argc, const sp_val *argv);
SP_IMPORT("gc_mark_host") void sp_host_gc_mark(uint32_t handle_id);
SP_IMPORT("gc_sweep_host") void sp_host_gc_sweep(void);

enum {
  SP_SYS_TIME_NOW = 1,
  SP_SYS_IO_INPUT = 2,
  SP_SYS_IO_PROMPT = 3,
  SP_SYS_FS_READ_FILE = 4,
  SP_SYS_FS_WRITE_FILE = 5,
  SP_SYS_FS_APPEND_FILE = 6,
  SP_SYS_FS_EXISTS = 7,
  SP_SYS_FS_IS_FILE = 8,
  SP_SYS_FS_IS_DIR = 9,
  SP_SYS_FS_CREATE_DIR = 10,
  SP_SYS_FS_LIST_FILES = 11,
  SP_SYS_FS_STAT_TIMES = 12,
  SP_SYS_FS_REAL_PATH = 13,
  SP_SYS_PATH_RESOLVE = 14,
  SP_SYS_CLI_ARGS = 15,
  SP_SYS_CSV_FETCH_URL = 16,
  SP_SYS_INIT_JS_FFI = 17
};

size_t sp_strlen(const char *s);
int sp_strcmp(const char *a, const char *b);
int sp_strncmp(const char *a, const char *b, size_t n);

sp_obj *sp_alloc_obj(sp_tag t, size_t bytes);
sp_obj *sp_alloc_obj_id(sp_tag t, size_t bytes, uint64_t id);
sp_bytes_obj *sp_alloc_bytes(size_t byte_len);
sp_valvec_obj *sp_alloc_valvec(uint32_t count);
sp_ptrvec_obj *sp_alloc_ptrvec(uint32_t count);
uint64_t sp_next_id(void);

SP_EXPORT("sp_wasm_throw") __attribute__((noinline)) void sp_wasm_throw(sp_val exn_val);
SP_EXPORT("sp_raise_err") _Noreturn void sp_raise_err(const char *tag, const char *msg);
SP_EXPORT("sp_raise_user") _Noreturn void sp_raise_user(sp_val val);
SP_EXPORT("sp_SyncHooks") void sp_sync_hooks_export(void);
SP_EXPORT("sp_adt_name_ptr") const char *sp_adt_name_ptr(int32_t adt_id);
SP_EXPORT("sp_variant_name_ptr") const char *sp_variant_name_ptr(int32_t adt_id, int32_t var_idx);
SP_EXPORT("sp_variant_is_singleton") int32_t sp_variant_is_singleton(int32_t adt_id, int32_t var_idx);

SP_EXPORT("sp_rt_init") void sp_rt_init(uint32_t static_end_addr, int32_t num_adts, const sp_adt_meta *adts, int32_t num_global_roots, sp_val *global_roots_base);
SP_EXPORT("sp_rt_set_canonical_mode") void sp_rt_set_canonical_mode(int32_t enabled);
SP_EXPORT("sp_rt_finish") int32_t sp_rt_finish(sp_val main_val);
SP_EXPORT("sp_gc_safepoint") void sp_gc_safepoint(sp_val extra_root);
SP_EXPORT("sp_catch_unwrap") sp_val sp_catch_unwrap(sp_val exn_val, sp_val handler_fn);
SP_EXPORT("sp_exn_format_uncaught") sp_val sp_exn_format_uncaught(sp_val exn_val, int32_t *out_exit_code, int32_t *out_is_quiet);

SP_EXPORT("sp_exact_lit") sp_val sp_exact_lit(const char *num_dec, const char *den_dec);
SP_EXPORT("sp_exact_i64") sp_val sp_exact_i64(int64_t n);
SP_EXPORT("sp_rough_bits") sp_val sp_rough_bits(uint64_t bits);
SP_EXPORT("sp_rough_double") sp_val sp_rough_double(double d);
SP_EXPORT("sp_num_to_double") double sp_num_to_double(sp_val v);
SP_EXPORT("sp_num_to_exact_i64") int64_t sp_num_to_exact_i64(sp_val v, const char *who);
SP_EXPORT("sp_exact_is_int") int32_t sp_exact_is_int(sp_val v);
SP_EXPORT("sp_exact_num_str") sp_val sp_exact_num_str(sp_val v);
SP_EXPORT("sp_exact_den_str") sp_val sp_exact_den_str(sp_val v);

int sp_parse_pyret_num_str(const char *s, size_t len, sp_val *out_val);
sp_bytes_obj *sp_num_format_bytes(sp_val n);
bool sp_is_rough_val(sp_val v);
bool sp_is_exact_val(sp_val v);
bool sp_is_num_val(sp_val v);
bool sp_equals_any_zero(sp_val v);
int sp_exact_cmp(sp_val a, sp_val b);

SP_EXPORT("sp_num_add_slow") sp_val sp_num_add_slow(sp_val a, sp_val b);
SP_EXPORT("sp_num_sub_slow") sp_val sp_num_sub_slow(sp_val a, sp_val b);
SP_EXPORT("sp_num_mul_slow") sp_val sp_num_mul_slow(sp_val a, sp_val b);
SP_EXPORT("sp_num_div") sp_val sp_num_div(sp_val a, sp_val b);
SP_EXPORT("sp_num_lt_slow") sp_val sp_num_lt_slow(sp_val a, sp_val b);
SP_EXPORT("sp_num_le_slow") sp_val sp_num_le_slow(sp_val a, sp_val b);
SP_EXPORT("sp_num_gt_slow") sp_val sp_num_gt_slow(sp_val a, sp_val b);
SP_EXPORT("sp_num_ge_slow") sp_val sp_num_ge_slow(sp_val a, sp_val b);
SP_EXPORT("sp_num_equal_slow") sp_val sp_num_equal_slow(sp_val a, sp_val b);

SP_EXPORT("sp_prim_num_max") sp_val sp_prim_num_max(sp_val a, sp_val b);
SP_EXPORT("sp_prim_num_min") sp_val sp_prim_num_min(sp_val a, sp_val b);
SP_EXPORT("sp_prim_num_abs") sp_val sp_prim_num_abs(sp_val n);
SP_EXPORT("sp_prim_num_sqr") sp_val sp_prim_num_sqr(sp_val n);
SP_EXPORT("sp_prim_num_sqrt") sp_val sp_prim_num_sqrt(sp_val n);
SP_EXPORT("sp_prim_num_sin") sp_val sp_prim_num_sin(sp_val n);
SP_EXPORT("sp_prim_num_cos") sp_val sp_prim_num_cos(sp_val n);
SP_EXPORT("sp_prim_num_tan") sp_val sp_prim_num_tan(sp_val n);
SP_EXPORT("sp_prim_num_asin") sp_val sp_prim_num_asin(sp_val n);
SP_EXPORT("sp_prim_num_acos") sp_val sp_prim_num_acos(sp_val n);
SP_EXPORT("sp_prim_num_atan") sp_val sp_prim_num_atan(sp_val n);
SP_EXPORT("sp_prim_num_atan2") sp_val sp_prim_num_atan2(sp_val y, sp_val x);
SP_EXPORT("sp_prim_num_exp") sp_val sp_prim_num_exp(sp_val n);
SP_EXPORT("sp_prim_num_log") sp_val sp_prim_num_log(sp_val n);
SP_EXPORT("sp_prim_num_expt") sp_val sp_prim_num_expt(sp_val x, sp_val y);
SP_EXPORT("sp_prim_num_modulo") sp_val sp_prim_num_modulo(sp_val a, sp_val b);
SP_EXPORT("sp_prim_num_remainder") sp_val sp_prim_num_remainder(sp_val a, sp_val b);
SP_EXPORT("sp_prim_num_floor") sp_val sp_prim_num_floor(sp_val n);
SP_EXPORT("sp_prim_num_ceiling") sp_val sp_prim_num_ceiling(sp_val n);
SP_EXPORT("sp_prim_num_truncate") sp_val sp_prim_num_truncate(sp_val n);
SP_EXPORT("sp_prim_num_round") sp_val sp_prim_num_round(sp_val n);
SP_EXPORT("sp_prim_num_round_even") sp_val sp_prim_num_round_even(sp_val n);
SP_EXPORT("sp_prim_num_floor_digits") sp_val sp_prim_num_floor_digits(sp_val n, sp_val d);
SP_EXPORT("sp_prim_num_ceiling_digits") sp_val sp_prim_num_ceiling_digits(sp_val n, sp_val d);
SP_EXPORT("sp_prim_num_truncate_digits") sp_val sp_prim_num_truncate_digits(sp_val n, sp_val d);
SP_EXPORT("sp_prim_num_round_digits") sp_val sp_prim_num_round_digits(sp_val n, sp_val d);
SP_EXPORT("sp_prim_num_round_even_digits") sp_val sp_prim_num_round_even_digits(sp_val n, sp_val d);
SP_EXPORT("sp_prim_num_floor_place") sp_val sp_prim_num_floor_place(sp_val n, sp_val p);
SP_EXPORT("sp_prim_num_ceiling_place") sp_val sp_prim_num_ceiling_place(sp_val n, sp_val p);
SP_EXPORT("sp_prim_num_truncate_place") sp_val sp_prim_num_truncate_place(sp_val n, sp_val p);
SP_EXPORT("sp_prim_num_round_place") sp_val sp_prim_num_round_place(sp_val n, sp_val p);
SP_EXPORT("sp_prim_num_round_even_place") sp_val sp_prim_num_round_even_place(sp_val n, sp_val p);
SP_EXPORT("sp_prim_num_exact") sp_val sp_prim_num_exact(sp_val n);
SP_EXPORT("sp_prim_num_to_roughnum") sp_val sp_prim_num_to_roughnum(sp_val n);
SP_EXPORT("sp_prim_num_to_fixnum") sp_val sp_prim_num_to_fixnum(sp_val n);
SP_EXPORT("sp_prim_num_is_integer") sp_val sp_prim_num_is_integer(sp_val n);
SP_EXPORT("sp_prim_num_is_rational") sp_val sp_prim_num_is_rational(sp_val n);
SP_EXPORT("sp_prim_num_is_roughnum") sp_val sp_prim_num_is_roughnum(sp_val n);
SP_EXPORT("sp_prim_num_is_fixnum") sp_val sp_prim_num_is_fixnum(sp_val n);
SP_EXPORT("sp_prim_num_is_positive") sp_val sp_prim_num_is_positive(sp_val n);
SP_EXPORT("sp_prim_num_is_negative") sp_val sp_prim_num_is_negative(sp_val n);
SP_EXPORT("sp_prim_num_is_non_positive") sp_val sp_prim_num_is_non_positive(sp_val n);
SP_EXPORT("sp_prim_num_is_non_negative") sp_val sp_prim_num_is_non_negative(sp_val n);
SP_EXPORT("sp_prim_check_non_neg_tol") sp_val sp_prim_check_non_neg_tol(sp_val n);
SP_EXPORT("sp_prim_num_within3") sp_val sp_prim_num_within3(sp_val tol, sp_val x, sp_val y);
SP_EXPORT("sp_prim_num_within_abs3") sp_val sp_prim_num_within_abs3(sp_val tol, sp_val x, sp_val y);
SP_EXPORT("sp_prim_num_within_rel3") sp_val sp_prim_num_within_rel3(sp_val tol, sp_val x, sp_val y);
SP_EXPORT("sp_prim_num_random") sp_val sp_prim_num_random(sp_val max_val);
SP_EXPORT("sp_prim_num_random_seed") sp_val sp_prim_num_random_seed(sp_val seed);
SP_EXPORT("sp_prim_num_to_string") sp_val sp_prim_num_to_string(sp_val n);
SP_EXPORT("sp_prim_num_to_string_digits") sp_val sp_prim_num_to_string_digits(sp_val n, sp_val d);

SP_EXPORT("sp_str_lit") sp_val sp_str_lit(const char *utf8, uint32_t len);
SP_EXPORT("sp_str_alloc_uninit") char *sp_str_alloc_uninit(uint32_t len, sp_val *out_val);
sp_val sp_str_cstr(const char *utf8);
const char *sp_str_bytes(sp_val v, size_t *out_len);
uint32_t sp_str_hash(sp_str *s);
bool sp_str_eq_raw(sp_str *a, sp_str *b);

SP_EXPORT("sp_prim_str_append") sp_val sp_prim_str_append(sp_val a, sp_val b);
SP_EXPORT("sp_prim_str_equal") sp_val sp_prim_str_equal(sp_val a, sp_val b);
SP_EXPORT("sp_prim_str_lt") sp_val sp_prim_str_lt(sp_val a, sp_val b);
SP_EXPORT("sp_prim_str_le") sp_val sp_prim_str_le(sp_val a, sp_val b);
SP_EXPORT("sp_prim_str_gt") sp_val sp_prim_str_gt(sp_val a, sp_val b);
SP_EXPORT("sp_prim_str_ge") sp_val sp_prim_str_ge(sp_val a, sp_val b);
SP_EXPORT("sp_prim_str_length") sp_val sp_prim_str_length(sp_val s);
SP_EXPORT("sp_prim_str_repeat") sp_val sp_prim_str_repeat(sp_val s, sp_val n);
SP_EXPORT("sp_prim_str_substring") sp_val sp_prim_str_substring(sp_val s, sp_val lo, sp_val hi);
SP_EXPORT("sp_prim_str_char_at") sp_val sp_prim_str_char_at(sp_val s, sp_val idx);
SP_EXPORT("sp_prim_str_contains") sp_val sp_prim_str_contains(sp_val s, sp_val needle);
SP_EXPORT("sp_prim_str_starts_with") sp_val sp_prim_str_starts_with(sp_val s, sp_val pref);
SP_EXPORT("sp_prim_str_ends_with") sp_val sp_prim_str_ends_with(sp_val s, sp_val suf);
SP_EXPORT("sp_prim_str_index_of") sp_val sp_prim_str_index_of(sp_val s, sp_val needle);
SP_EXPORT("sp_prim_str_find") sp_val sp_prim_str_find(sp_val s, sp_val needle);
SP_EXPORT("sp_prim_str_replace") sp_val sp_prim_str_replace(sp_val s, sp_val find, sp_val repl);
SP_EXPORT("sp_prim_str_split") sp_val sp_prim_str_split(sp_val s, sp_val sep, sp_val all);
SP_EXPORT("sp_prim_str_explode") sp_val sp_prim_str_explode(sp_val s);
SP_EXPORT("sp_prim_str_to_upper") sp_val sp_prim_str_to_upper(sp_val s);
SP_EXPORT("sp_prim_str_to_lower") sp_val sp_prim_str_to_lower(sp_val s);
SP_EXPORT("sp_prim_str_is_number") sp_val sp_prim_str_is_number(sp_val s);
SP_EXPORT("sp_prim_str_parse_num") sp_val sp_prim_str_parse_num(sp_val s);
SP_EXPORT("sp_prim_str_to_number") sp_val sp_prim_str_to_number(sp_val s);
SP_EXPORT("sp_prim_str_to_code_point") sp_val sp_prim_str_to_code_point(sp_val s);
SP_EXPORT("sp_prim_str_from_code_point") sp_val sp_prim_str_from_code_point(sp_val n);
SP_EXPORT("sp_prim_str_to_code_points") sp_val sp_prim_str_to_code_points(sp_val s);
SP_EXPORT("sp_prim_str_from_code_points") sp_val sp_prim_str_from_code_points(sp_val lst);

SP_EXPORT("sp_alloc_closure") sp_closure *sp_alloc_closure(void *code, int32_t arity, int32_t env_len, const char *name);
SP_EXPORT("sp_mk_closure") sp_val sp_mk_closure(void *code, int32_t arity, int32_t env_len, const char *name, const sp_val *env);
SP_EXPORT("sp_alloc_meth") sp_meth *sp_alloc_meth(void *code, int32_t arity, int32_t env_len);
SP_EXPORT("sp_mk_meth") sp_val sp_mk_meth(void *code, int32_t arity, int32_t env_len, const sp_val *env);
SP_EXPORT("sp_bind_meth") sp_val sp_bind_meth(sp_meth *m, sp_val self_val);
SP_EXPORT("sp_apply") sp_val sp_apply(sp_val fn_val, int32_t argc, const sp_val *argv);
SP_EXPORT("sp_call0") sp_val sp_call0(sp_val fn_val);
SP_EXPORT("sp_call1") sp_val sp_call1(sp_val fn_val, sp_val a0);
SP_EXPORT("sp_call2") sp_val sp_call2(sp_val fn_val, sp_val a0, sp_val a1);
SP_EXPORT("sp_call3") sp_val sp_call3(sp_val fn_val, sp_val a0, sp_val a1, sp_val a2);
SP_EXPORT("sp_call4") sp_val sp_call4(sp_val fn_val, sp_val a0, sp_val a1, sp_val a2, sp_val a3);
SP_EXPORT("sp_call5") sp_val sp_call5(sp_val fn_val, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4);
SP_EXPORT("sp_call6") sp_val sp_call6(sp_val fn_val, sp_val a0, sp_val a1, sp_val a2, sp_val a3, sp_val a4, sp_val a5);
SP_EXPORT("sp_scratch_argv") sp_val *sp_scratch_argv(int32_t count);

SP_EXPORT("sp_get_singleton") sp_val sp_get_singleton(int32_t adt_id, int32_t var_idx);
SP_EXPORT("sp_mk_adt") sp_val sp_mk_adt(int32_t adt_id, int32_t var_idx, int32_t nargs, const sp_val *args);
SP_EXPORT("sp_mk_adt1") sp_val sp_mk_adt1(int32_t adt_id, int32_t var_idx, sp_val a0);
SP_EXPORT("sp_mk_adt2") sp_val sp_mk_adt2(int32_t adt_id, int32_t var_idx, sp_val a0, sp_val a1);
SP_EXPORT("sp_mk_adt3") sp_val sp_mk_adt3(int32_t adt_id, int32_t var_idx, sp_val a0, sp_val a1, sp_val a2);
SP_EXPORT("sp_mk_adt4") sp_val sp_mk_adt4(int32_t adt_id, int32_t var_idx, sp_val a0, sp_val a1, sp_val a2, sp_val a3);
SP_EXPORT("sp_is_adt") int32_t sp_is_adt(sp_val v, int32_t adt_id);
SP_EXPORT("sp_is_variant") int32_t sp_is_variant(sp_val v, int32_t adt_id, int32_t var_idx);
SP_EXPORT("sp_adt_check_variant") sp_adt *sp_adt_check_variant(sp_val v, int32_t adt_id, int32_t var_idx);
SP_EXPORT("sp_cases_miss") _Noreturn void sp_cases_miss(void);

SP_EXPORT("sp_rt_list_empty") sp_val sp_rt_list_empty(void);
SP_EXPORT("sp_rt_list_link") sp_val sp_rt_list_link(sp_val first, sp_val rest);
sp_val sp_rt_list_from_array(size_t n, const sp_val *items);
SP_EXPORT("sp_rt_option_none") sp_val sp_rt_option_none(void);
SP_EXPORT("sp_rt_option_some") sp_val sp_rt_option_some(sp_val v);

SP_EXPORT("sp_mk_tuple") sp_val sp_mk_tuple(int32_t len, const sp_val *elems);
SP_EXPORT("sp_mk_record") sp_val sp_mk_record(int32_t len, const sp_field_entry *fields);
SP_EXPORT("sp_get_field") sp_val sp_get_field(sp_val obj, const char *field);
bool sp_record_lookup(sp_val obj, const char *field, sp_val *out_val);
SP_EXPORT("sp_rec_extend") sp_val sp_rec_extend(sp_val base, int32_t nupdates, const sp_field_entry *updates, int32_t nlate, const char *const *late_meths);

SP_EXPORT("sp_mk_row") sp_val sp_mk_row(int32_t ncols, const sp_field_entry *fields);
SP_EXPORT("sp_mk_row1") sp_val sp_mk_row1(sp_val col, sp_val val);
SP_EXPORT("sp_row_get") sp_val sp_row_get(sp_val row, sp_val col);
SP_EXPORT("sp_row_has") sp_val sp_row_has(sp_val row, sp_val col);
SP_EXPORT("sp_row_col_count") sp_val sp_row_col_count(sp_val row);
SP_EXPORT("sp_row_col_name_n") sp_val sp_row_col_name_n(sp_val row, sp_val idx);
SP_EXPORT("sp_row_extend") sp_val sp_row_extend(sp_val row, sp_val col, sp_val val);
SP_EXPORT("sp_row_select") sp_val sp_row_select(sp_val row, int32_t ncols, const sp_val *cols);

SP_EXPORT("sp_mk_table") sp_val sp_mk_table(int32_t ncols, const char *const *cols, int32_t nrows, const sp_val *flat_cells);
SP_EXPORT("sp_table_empty1") sp_val sp_table_empty1(sp_val col);
SP_EXPORT("sp_table_empty_from_row") sp_val sp_table_empty_from_row(sp_val row);
SP_EXPORT("sp_table_len") sp_val sp_table_len(sp_val tbl);
SP_EXPORT("sp_table_col_count") sp_val sp_table_col_count(sp_val tbl);
SP_EXPORT("sp_table_col_name_n") sp_val sp_table_col_name_n(sp_val tbl, sp_val idx);
SP_EXPORT("sp_table_row_n") sp_val sp_table_row_n(sp_val tbl, sp_val idx);
SP_EXPORT("sp_table_cell") sp_val sp_table_cell(sp_val tbl, sp_val row_idx, sp_val col);
SP_EXPORT("sp_table_cell_index") sp_val sp_table_cell_index(sp_val tbl, sp_val row_idx, sp_val col_idx);
SP_EXPORT("sp_table_row") sp_val sp_table_row(sp_val tbl, int32_t nargs, const sp_val *args);
SP_EXPORT("sp_table_empty") sp_val sp_table_empty(sp_val tbl);
SP_EXPORT("sp_table_add_row") sp_val sp_table_add_row(sp_val tbl, sp_val row);
SP_EXPORT("sp_table_stack") sp_val sp_table_stack(sp_val t1_val, sp_val t2_val);
SP_EXPORT("sp_table_hconcat") sp_val sp_table_hconcat(sp_val t1_val, sp_val t2_val);
SP_EXPORT("sp_table_replace_col") sp_val sp_table_replace_col(sp_val tbl, sp_val col, sp_val vals_tbl);
SP_EXPORT("sp_table_drop") sp_val sp_table_drop(sp_val tbl, sp_val col);
SP_EXPORT("sp_table_rename") sp_val sp_table_rename(sp_val tbl, sp_val old_col, sp_val new_col);
SP_EXPORT("sp_table_select") sp_val sp_table_select(sp_val tbl, int32_t ncols, const sp_val *cols);

SP_EXPORT("sp_alloc_ref") sp_val sp_alloc_ref(sp_val init);
SP_EXPORT("sp_alloc_uninit") sp_val sp_alloc_uninit(void);
SP_EXPORT("sp_deref") sp_val sp_deref(sp_val rv);
SP_EXPORT("sp_set_ref") sp_val sp_set_ref(sp_val rv, sp_val v);
SP_EXPORT("sp_get_store_ref") sp_val sp_get_store_ref(int32_t loc);
SP_EXPORT("sp_get_store_arr") sp_val sp_get_store_arr(int32_t loc);
SP_EXPORT("sp_set_cur_loc") void sp_set_cur_loc(const char *loc);

SP_EXPORT("sp_mk_raw_array") sp_val sp_mk_raw_array(uint32_t len, const sp_val *elems);
SP_EXPORT("sp_raw_array_of") sp_val sp_raw_array_of(sp_val init, sp_val count);
SP_EXPORT("sp_raw_array_get") sp_val sp_raw_array_get(sp_val arr, sp_val idx);
SP_EXPORT("sp_raw_array_set") sp_val sp_raw_array_set(sp_val arr, sp_val idx, sp_val val);
SP_EXPORT("sp_raw_array_len") sp_val sp_raw_array_len(sp_val arr);
SP_EXPORT("sp_raw_array_to_list") sp_val sp_raw_array_to_list(sp_val arr);
SP_EXPORT("sp_raw_array_from_list") sp_val sp_raw_array_from_list(sp_val lst);
SP_EXPORT("sp_raw_array_concat") sp_val sp_raw_array_concat(sp_val a, sp_val b);
SP_EXPORT("sp_raw_array_slice") sp_val sp_raw_array_slice(sp_val arr, sp_val lo, sp_val hi);
SP_EXPORT("sp_raw_array_duplicate") sp_val sp_raw_array_duplicate(sp_val arr);
SP_EXPORT("sp_raw_array_sort_nums") sp_val sp_raw_array_sort_nums(sp_val arr, sp_val asc);

SP_EXPORT("sp_prim_to_string") sp_val sp_prim_to_string(sp_val v);
SP_EXPORT("sp_prim_to_repr") sp_val sp_prim_to_repr(sp_val v);
SP_EXPORT("sp_prim_equal_always") sp_val sp_prim_equal_always(sp_val a, sp_val b);
SP_EXPORT("sp_prim_not_equal_always") sp_val sp_prim_not_equal_always(sp_val a, sp_val b);
SP_EXPORT("sp_prim_equal_now") sp_val sp_prim_equal_now(sp_val a, sp_val b);
SP_EXPORT("sp_prim_identical") sp_val sp_prim_identical(sp_val a, sp_val b);
SP_EXPORT("sp_prim_roughly_equal") sp_val sp_prim_roughly_equal(sp_val a, sp_val b);
SP_EXPORT("sp_prim_roughly_equal_now") sp_val sp_prim_roughly_equal_now(sp_val a, sp_val b);
SP_EXPORT("sp_prim_within3") sp_val sp_prim_within3(sp_val tol, sp_val a, sp_val b);
SP_EXPORT("sp_prim_within_abs3") sp_val sp_prim_within_abs3(sp_val tol, sp_val a, sp_val b);
SP_EXPORT("sp_prim_within_rel3") sp_val sp_prim_within_rel3(sp_val tol, sp_val a, sp_val b);
SP_EXPORT("sp_prim_within_now3") sp_val sp_prim_within_now3(sp_val tol, sp_val a, sp_val b);
SP_EXPORT("sp_prim_within_abs_now3") sp_val sp_prim_within_abs_now3(sp_val tol, sp_val a, sp_val b);
SP_EXPORT("sp_prim_within_rel_now3") sp_val sp_prim_within_rel_now3(sp_val tol, sp_val a, sp_val b);

SP_EXPORT("sp_prim_is_boolean") sp_val sp_prim_is_boolean(sp_val v);
SP_EXPORT("sp_prim_is_number") sp_val sp_prim_is_number(sp_val v);
SP_EXPORT("sp_prim_is_string") sp_val sp_prim_is_string(sp_val v);
SP_EXPORT("sp_prim_is_nothing") sp_val sp_prim_is_nothing(sp_val v);
SP_EXPORT("sp_prim_is_function") sp_val sp_prim_is_function(sp_val v);
SP_EXPORT("sp_prim_is_tuple") sp_val sp_prim_is_tuple(sp_val v);
SP_EXPORT("sp_prim_is_object") sp_val sp_prim_is_object(sp_val v);
SP_EXPORT("sp_prim_is_table") sp_val sp_prim_is_table(sp_val v);
SP_EXPORT("sp_prim_is_row") sp_val sp_prim_is_row(sp_val v);
SP_EXPORT("sp_prim_is_raw_array") sp_val sp_prim_is_raw_array(sp_val v);
SP_EXPORT("sp_prim_is_ref") sp_val sp_prim_is_ref(sp_val v);
SP_EXPORT("sp_prim_has_field") sp_val sp_prim_has_field(sp_val v, sp_val field);

SP_EXPORT("sp_prim_print_val") sp_val sp_prim_print_val(sp_val v);
SP_EXPORT("sp_prim_display_val") sp_val sp_prim_display_val(sp_val v);
SP_EXPORT("sp_prim_print_error") sp_val sp_prim_print_error(sp_val v);
SP_EXPORT("sp_prim_display_error") sp_val sp_prim_display_error(sp_val v);

SP_EXPORT("sp_prim_time_now") sp_val sp_prim_time_now(void);
SP_EXPORT("sp_prim_io_input") sp_val sp_prim_io_input(void);
SP_EXPORT("sp_prim_io_prompt") sp_val sp_prim_io_prompt(sp_val msg);
SP_EXPORT("sp_prim_fs_read_file") sp_val sp_prim_fs_read_file(sp_val p);
SP_EXPORT("sp_prim_fs_write_file") sp_val sp_prim_fs_write_file(sp_val p, sp_val content);
SP_EXPORT("sp_prim_fs_append_file") sp_val sp_prim_fs_append_file(sp_val p, sp_val content);
SP_EXPORT("sp_prim_fs_exists") sp_val sp_prim_fs_exists(sp_val p);
SP_EXPORT("sp_prim_fs_is_file") sp_val sp_prim_fs_is_file(sp_val p);
SP_EXPORT("sp_prim_fs_is_dir") sp_val sp_prim_fs_is_dir(sp_val p);
SP_EXPORT("sp_prim_fs_create_dir") sp_val sp_prim_fs_create_dir(sp_val p);
SP_EXPORT("sp_prim_fs_list_files") sp_val sp_prim_fs_list_files(sp_val p);
SP_EXPORT("sp_prim_fs_stat_times") sp_val sp_prim_fs_stat_times(sp_val p);
SP_EXPORT("sp_prim_fs_real_path") sp_val sp_prim_fs_real_path(sp_val p);
SP_EXPORT("sp_prim_path_normalize") sp_val sp_prim_path_normalize(sp_val p);
SP_EXPORT("sp_prim_path_join") sp_val sp_prim_path_join(sp_val a, sp_val b);
SP_EXPORT("sp_prim_path_resolve") sp_val sp_prim_path_resolve(sp_val p);
SP_EXPORT("sp_prim_path_dirname") sp_val sp_prim_path_dirname(sp_val p);
SP_EXPORT("sp_prim_path_basename") sp_val sp_prim_path_basename(sp_val p, sp_val ext);
SP_EXPORT("sp_prim_path_extname") sp_val sp_prim_path_extname(sp_val p);
SP_EXPORT("sp_prim_path_relative") sp_val sp_prim_path_relative(sp_val from, sp_val to);
SP_EXPORT("sp_prim_path_is_absolute") sp_val sp_prim_path_is_absolute(sp_val p);
SP_EXPORT("sp_prim_path_sep") sp_val sp_prim_path_sep(void);
SP_EXPORT("sp_prim_sys_exit") sp_val sp_prim_sys_exit(sp_val code, sp_val quiet);
SP_EXPORT("sp_prim_sys_get_cli_args") sp_val sp_prim_sys_get_cli_args(void);
SP_EXPORT("sp_prim_unmodeled_host") sp_val sp_prim_unmodeled_host(void);
SP_EXPORT("sp_ffi_unmodeled_closure") sp_val sp_ffi_unmodeled_closure(int32_t arity, const char *name);
SP_EXPORT("sp_ffi_host_closure") sp_val sp_ffi_host_closure(int32_t slot, int32_t arity, const char *name);

int sp_eq3_values(sp_val a, sp_val b, bool is_now);
void sp_gc_trace_strdict_obj(sp_obj *o, void (*mark_val)(sp_val), void (*mark_obj)(sp_obj *));

SP_EXPORT("sp_wasm_builtin_ffi") sp_val sp_wasm_builtin_ffi(int32_t mod_kind, const char *name);

SP_EXPORT("sp_ffi_sdict_imm_empty") sp_val sp_ffi_sdict_imm_empty(sp_closure *self);
SP_EXPORT("sp_ffi_sdict_imm_from_raw_pairs") sp_val sp_ffi_sdict_imm_from_raw_pairs(sp_closure *self, sp_val pairs);
SP_EXPORT("sp_ffi_sdict_imm_from_list_pairs") sp_val sp_ffi_sdict_imm_from_list_pairs(sp_closure *self, sp_val pairs);
SP_EXPORT("sp_ffi_sdict_imm_from_keys_val") sp_val sp_ffi_sdict_imm_from_keys_val(sp_closure *self, sp_val keys, sp_val val);
SP_EXPORT("sp_ffi_sdict_imm_get") sp_val sp_ffi_sdict_imm_get(sp_closure *self, sp_val box, sp_val key);
SP_EXPORT("sp_ffi_sdict_imm_get_value") sp_val sp_ffi_sdict_imm_get_value(sp_closure *self, sp_val box, sp_val key);
SP_EXPORT("sp_ffi_sdict_imm_has_key") sp_val sp_ffi_sdict_imm_has_key(sp_closure *self, sp_val box, sp_val key);
SP_EXPORT("sp_ffi_sdict_imm_count") sp_val sp_ffi_sdict_imm_count(sp_closure *self, sp_val box);
SP_EXPORT("sp_ffi_sdict_imm_set") sp_val sp_ffi_sdict_imm_set(sp_closure *self, sp_val box, sp_val key, sp_val val);
SP_EXPORT("sp_ffi_sdict_imm_remove") sp_val sp_ffi_sdict_imm_remove(sp_closure *self, sp_val box, sp_val key);
SP_EXPORT("sp_ffi_sdict_imm_merge_imm") sp_val sp_ffi_sdict_imm_merge_imm(sp_closure *self, sp_val b1, sp_val b2);
SP_EXPORT("sp_ffi_sdict_imm_merge_mut") sp_val sp_ffi_sdict_imm_merge_mut(sp_closure *self, sp_val b1, sp_val b2);
SP_EXPORT("sp_ffi_sdict_imm_keys_list") sp_val sp_ffi_sdict_imm_keys_list(sp_closure *self, sp_val box);
SP_EXPORT("sp_ffi_sdict_imm_keys_raw") sp_val sp_ffi_sdict_imm_keys_raw(sp_closure *self, sp_val box);
SP_EXPORT("sp_ffi_sdict_imm_items") sp_val sp_ffi_sdict_imm_items(sp_closure *self, sp_val box);
SP_EXPORT("sp_ffi_sdict_imm_to_mut") sp_val sp_ffi_sdict_imm_to_mut(sp_closure *self, sp_val box);
SP_EXPORT("sp_ffi_sdict_imm_same_keys") sp_val sp_ffi_sdict_imm_same_keys(sp_closure *self, sp_val b1, sp_val b2);
SP_EXPORT("sp_ffi_sdict_imm_each") sp_val sp_ffi_sdict_imm_each(sp_closure *self, sp_val box, sp_val fn);
SP_EXPORT("sp_ffi_sdict_imm_each_key") sp_val sp_ffi_sdict_imm_each_key(sp_closure *self, sp_val box, sp_val fn);
SP_EXPORT("sp_ffi_sdict_imm_map_keys") sp_val sp_ffi_sdict_imm_map_keys(sp_closure *self, sp_val box, sp_val fn);
SP_EXPORT("sp_ffi_sdict_imm_fold_keys_method") sp_val sp_ffi_sdict_imm_fold_keys_method(sp_closure *self, sp_val box, sp_val fn, sp_val init);

SP_EXPORT("sp_ffi_sdict_mut_empty") sp_val sp_ffi_sdict_mut_empty(sp_closure *self);
SP_EXPORT("sp_ffi_sdict_mut_from_raw_pairs") sp_val sp_ffi_sdict_mut_from_raw_pairs(sp_closure *self, sp_val pairs);
SP_EXPORT("sp_ffi_sdict_mut_from_list_pairs") sp_val sp_ffi_sdict_mut_from_list_pairs(sp_closure *self, sp_val pairs);
SP_EXPORT("sp_ffi_sdict_mut_get") sp_val sp_ffi_sdict_mut_get(sp_closure *self, sp_val box, sp_val key);
SP_EXPORT("sp_ffi_sdict_mut_get_value") sp_val sp_ffi_sdict_mut_get_value(sp_closure *self, sp_val box, sp_val key);
SP_EXPORT("sp_ffi_sdict_mut_has_key") sp_val sp_ffi_sdict_mut_has_key(sp_closure *self, sp_val box, sp_val key);
SP_EXPORT("sp_ffi_sdict_mut_count") sp_val sp_ffi_sdict_mut_count(sp_closure *self, sp_val box);
SP_EXPORT("sp_ffi_sdict_mut_set") sp_val sp_ffi_sdict_mut_set(sp_closure *self, sp_val box, sp_val key, sp_val val);
SP_EXPORT("sp_ffi_sdict_mut_remove") sp_val sp_ffi_sdict_mut_remove(sp_closure *self, sp_val box, sp_val key);
SP_EXPORT("sp_ffi_sdict_mut_merge_mut") sp_val sp_ffi_sdict_mut_merge_mut(sp_closure *self, sp_val b1, sp_val b2);
SP_EXPORT("sp_ffi_sdict_mut_merge_imm") sp_val sp_ffi_sdict_mut_merge_imm(sp_closure *self, sp_val b1, sp_val b2);
SP_EXPORT("sp_ffi_sdict_mut_clone") sp_val sp_ffi_sdict_mut_clone(sp_closure *self, sp_val box);
SP_EXPORT("sp_ffi_sdict_mut_to_imm") sp_val sp_ffi_sdict_mut_to_imm(sp_closure *self, sp_val box);
SP_EXPORT("sp_ffi_sdict_mut_keys_list") sp_val sp_ffi_sdict_mut_keys_list(sp_closure *self, sp_val box);
SP_EXPORT("sp_ffi_sdict_mut_keys_raw") sp_val sp_ffi_sdict_mut_keys_raw(sp_closure *self, sp_val box);
SP_EXPORT("sp_ffi_sdict_mut_items") sp_val sp_ffi_sdict_mut_items(sp_closure *self, sp_val box);
SP_EXPORT("sp_ffi_sdict_mut_same_keys") sp_val sp_ffi_sdict_mut_same_keys(sp_closure *self, sp_val b1, sp_val b2);
SP_EXPORT("sp_ffi_sdict_mut_each") sp_val sp_ffi_sdict_mut_each(sp_closure *self, sp_val box, sp_val fn);
SP_EXPORT("sp_ffi_sdict_mut_each_key") sp_val sp_ffi_sdict_mut_each_key(sp_closure *self, sp_val box, sp_val fn);
SP_EXPORT("sp_ffi_sdict_mut_map_keys") sp_val sp_ffi_sdict_mut_map_keys(sp_closure *self, sp_val box, sp_val fn);
SP_EXPORT("sp_ffi_sdict_mut_fold_keys_method") sp_val sp_ffi_sdict_mut_fold_keys_method(sp_closure *self, sp_val box, sp_val fn, sp_val init);

SP_EXPORT("sp_ffi_csv_parse_string") sp_val sp_ffi_csv_parse_string(sp_closure *self, sp_val str, sp_val opts);
SP_EXPORT("sp_ffi_csv_read_options") sp_val sp_ffi_csv_read_options(sp_closure *self, sp_val opts);
SP_EXPORT("sp_ffi_csv_fetch_url") sp_val sp_ffi_csv_fetch_url(sp_closure *self, sp_val url);

#endif
