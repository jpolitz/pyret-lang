#include <lean/lean.h>
#include <emscripten/emscripten.h>
#include <string.h>
#include <stdlib.h>

extern void lean_initialize_runtime_module(void);
extern void lean_io_mark_end_initialization(void);
extern lean_object* initialize_static_x2dpyret_StaticPyret_WasmEntry(uint8_t builtin);
extern lean_object* sp_handle_request(lean_object* req);

static int g_sp_ready = 0;

EMSCRIPTEN_KEEPALIVE
char* sp_call(const char* input) {
  if (!g_sp_ready) {
    lean_initialize_runtime_module();
    lean_object* res = initialize_static_x2dpyret_StaticPyret_WasmEntry(1);
    if (lean_io_result_is_error(res)) {
      lean_dec_ref(res);
      char* err = (char*)malloc(26);
      memcpy(err, "(err \"lean-init-failed\")", 25);
      err[25] = '\0';
      return err;
    }
    lean_dec_ref(res);
    lean_io_mark_end_initialization();
    g_sp_ready = 1;
  }
  lean_object* req = lean_mk_string_from_bytes(input, strlen(input));
  lean_object* resp = sp_handle_request(req);
  const char* cstr = lean_string_cstr(resp);
  size_t sz = lean_string_size(resp);
  char* out = (char*)malloc(sz);
  memcpy(out, cstr, sz);
  lean_dec_ref(resp);
  return out;
}
