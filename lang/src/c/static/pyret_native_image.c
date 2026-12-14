#include "pyret_native_rt.h"

#include <cairo/cairo.h>
#include <pango/pangocairo.h>
#include <errno.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static cairo_surface_t *g_measure_surf = NULL;
static cairo_t *g_measure_cr = NULL;

static void sp_ensure_measure_ctx(void) {
  if (!g_measure_cr) {
    g_measure_surf = cairo_image_surface_create(CAIRO_FORMAT_ARGB32, 1, 1);
    g_measure_cr = cairo_create(g_measure_surf);
  }
}

static void sp_extract_color(sp_val c_val, double extra_alpha, double *r_out, double *g_out, double *b_out, double *a_out) {
  if (!sp_has_tag(c_val, SP_TAG_ADT)) {
    *r_out = 0.0;
    *g_out = 0.0;
    *b_out = 0.0;
    *a_out = 1.0;
    return;
  }
  sp_adt *c = (sp_adt *)sp_as_obj(c_val);
  if (c->nargs < 4) {
    *r_out = 0.0;
    *g_out = 0.0;
    *b_out = 0.0;
    *a_out = 1.0;
    return;
  }
  double r = fmin(255.0, fmax(0.0, round(sp_num_to_double(c->fields[0])))) / 255.0;
  double g = fmin(255.0, fmax(0.0, round(sp_num_to_double(c->fields[1])))) / 255.0;
  double b = fmin(255.0, fmax(0.0, round(sp_num_to_double(c->fields[2])))) / 255.0;
  double a0 = fmin(1.0, fmax(0.0, sp_num_to_double(c->fields[3])));
  double mul = fmin(1.0, fmax(0.0, extra_alpha));
  *r_out = r;
  *g_out = g;
  *b_out = b;
  *a_out = fmin(1.0, fmax(0.0, a0 * mul));
}

static void sp_get_image_dims(sp_val img_val, double *w_out, double *h_out) {
  if (!sp_is_image_adt(img_val)) {
    *w_out = 0.0;
    *h_out = 0.0;
    return;
  }
  sp_adt *img = (sp_adt *)sp_as_obj(img_val);
  if (img->var_idx == 0 || img->nargs < 2) {
    *w_out = 0.0;
    *h_out = 0.0;
    return;
  }
  *w_out = fmax(0.0, sp_num_to_double(img->fields[0]));
  *h_out = fmax(0.0, sp_num_to_double(img->fields[1]));
}

static PangoFontDescription *sp_make_pango_font(double sz, const char *face, const char *family, const char *style, const char *weight) {
  PangoFontDescription *desc = pango_font_description_new();
  const char *fam = "Sans";
  if (face && face[0] != '\0') {
    fam = face;
  } else if (family && family[0] != '\0') {
    if (g_ascii_strcasecmp(family, "roman") == 0 || g_ascii_strcasecmp(family, "serif") == 0) fam = "Serif";
    else if (g_ascii_strcasecmp(family, "modern") == 0 || g_ascii_strcasecmp(family, "monospace") == 0) fam = "Monospace";
    else fam = "Sans";
  }
  pango_font_description_set_family(desc, fam);

  PangoStyle pstyle = PANGO_STYLE_NORMAL;
  if (style) {
    if (g_ascii_strcasecmp(style, "italic") == 0) pstyle = PANGO_STYLE_ITALIC;
    else if (g_ascii_strcasecmp(style, "slant") == 0 || g_ascii_strcasecmp(style, "oblique") == 0) pstyle = PANGO_STYLE_OBLIQUE;
  }
  pango_font_description_set_style(desc, pstyle);

  PangoWeight pweight = PANGO_WEIGHT_NORMAL;
  if (weight) {
    if (g_ascii_strcasecmp(weight, "bold") == 0) pweight = PANGO_WEIGHT_BOLD;
    else if (g_ascii_strcasecmp(weight, "light") == 0 || g_ascii_strcasecmp(weight, "lighter") == 0) pweight = PANGO_WEIGHT_LIGHT;
  }
  pango_font_description_set_weight(desc, pweight);
  pango_font_description_set_absolute_size(desc, sz * (double)PANGO_SCALE);
  return desc;
}

static void sp_draw_image_node(cairo_t *cr, sp_val img_val) {
  if (!sp_is_image_adt(img_val)) return;
  sp_adt *img = (sp_adt *)sp_as_obj(img_val);
  if (img->var_idx == 0 || img->nargs < 2) return;
  const sp_val *f = img->fields;
  double w = fmax(0.0, sp_num_to_double(f[0]));
  double h = fmax(0.0, sp_num_to_double(f[1]));

  switch (img->var_idx) {
    case 1: {
      size_t mlen = 0;
      const char *mode = sp_str_bytes(f[4], &mlen);
      double alpha = sp_num_to_double(f[5]);
      double r, g, b, a;
      sp_extract_color(f[6], alpha, &r, &g, &b, &a);
      bool is_solid = strcmp(mode, "outline") != 0;
      double adj = is_solid ? 0.0 : 0.5;
      double ew = fmax(0.0, w - 2.0 * adj);
      double eh = fmax(0.0, h - 2.0 * adj);
      double ax = adj, ay = adj;
      double hb = (ew * 0.5) * 0.5522848;
      double vb = (eh * 0.5) * 0.5522848;
      double ex = ax + ew, ey = ay + eh;
      double mx = ax + ew * 0.5, my = ay + eh * 0.5;
      cairo_save(cr);
      cairo_new_path(cr);
      cairo_move_to(cr, ax, my);
      cairo_curve_to(cr, ax, my - vb, mx - hb, ay, mx, ay);
      cairo_curve_to(cr, mx + hb, ay, ex, my - vb, ex, my);
      cairo_curve_to(cr, ex, my + vb, mx + hb, ey, mx, ey);
      cairo_curve_to(cr, mx - hb, ey, ax, my + vb, ax, my);
      cairo_close_path(cr);
      cairo_set_source_rgba(cr, r, g, b, a);
      if (is_solid) {
        cairo_fill(cr);
      } else {
        cairo_set_line_width(cr, 1.0);
        cairo_stroke(cr);
      }
      cairo_restore(cr);
      return;
    }
    case 2: {
      double px = sp_num_to_double(f[2]);
      double py = sp_num_to_double(f[3]);
      double rad = fmax(0.0, sp_num_to_double(f[4]));
      double ang_deg = sp_num_to_double(f[5]);
      double ang_rad = (fmod(ang_deg, 360.0) * M_PI) / 180.0;
      const char *mode = sp_str_bytes(f[6], NULL);
      double alpha = sp_num_to_double(f[7]);
      double r, g, b, a;
      sp_extract_color(f[8], alpha, &r, &g, &b, &a);
      bool is_solid = strcmp(mode, "outline") != 0;
      double adj = is_solid ? 0.0 : 0.5;
      cairo_save(cr);
      cairo_new_path(cr);
      cairo_move_to(cr, px, py);
      cairo_arc_negative(cr, px, py, fmax(0.0, rad - 2.0 * adj), 0.0, -ang_rad);
      cairo_close_path(cr);
      cairo_set_source_rgba(cr, r, g, b, a);
      if (is_solid) {
        cairo_fill(cr);
      } else {
        cairo_set_line_width(cr, 1.0);
        cairo_stroke(cr);
      }
      cairo_restore(cr);
      return;
    }
    case 3: {
      const char *mode = sp_str_bytes(f[4], NULL);
      double alpha = sp_num_to_double(f[5]);
      double r, g, b, a;
      sp_extract_color(f[6], alpha, &r, &g, &b, &a);
      cairo_save(cr);
      cairo_new_path(cr);
      cairo_set_source_rgba(cr, r, g, b, a);
      if (strcmp(mode, "outline") == 0) {
        cairo_rectangle(cr, 0.5, 0.5, fmax(0.0, w - 1.0), fmax(0.0, h - 1.0));
        cairo_set_line_width(cr, 1.0);
        cairo_stroke(cr);
      } else {
        cairo_rectangle(cr, 0.0, 0.0, w, h);
        cairo_fill(cr);
      }
      cairo_restore(cr);
      return;
    }
    case 4: {
      sp_val cur = f[4];
      size_t cap = 16, npts = 0;
      sp_val *pts = (sp_val *)malloc(cap * sizeof(sp_val));
      if (!pts) return;
      while (sp_has_tag(cur, SP_TAG_ADT)) {
        sp_adt *nd = (sp_adt *)sp_as_obj(cur);
        if (nd->is_singleton || nd->nargs != 2) break;
        if (npts == cap) {
          cap *= 2;
          sp_val *next = (sp_val *)realloc(pts, cap * sizeof(sp_val));
          if (!next) {
            free(pts);
            return;
          }
          pts = next;
        }
        pts[npts++] = nd->fields[0];
        cur = nd->fields[1];
      }
      if (npts == 0) {
        free(pts);
        return;
      }
      size_t ppc = (size_t)fmax(1.0, round(sp_num_to_double(f[5])));
      const char *mode = sp_str_bytes(f[6], NULL);
      double alpha = sp_num_to_double(f[7]);
      double r, g, b, a;
      sp_extract_color(f[8], alpha, &r, &g, &b, &a);
      bool is_solid = strcmp(mode, "outline") != 0;
      double mid_x = w * 0.5, mid_y = h * 0.5;
      cairo_save(cr);
      cairo_set_source_rgba(cr, r, g, b, a);
      for (size_t start = 0; start < npts; start += ppc) {
        size_t end = (start + ppc < npts) ? (start + ppc) : npts;
        cairo_new_path(cr);
        for (size_t i = start; i < end; i++) {
          double vx = 0.0, vy = 0.0;
          if (sp_has_tag(pts[i], SP_TAG_TUPLE)) {
            sp_tuple *tp = (sp_tuple *)sp_as_obj(pts[i]);
            if (tp->len >= 2) {
              vx = sp_num_to_double(tp->elems[0]);
              vy = sp_num_to_double(tp->elems[1]);
            }
          }
          if (!is_solid) {
            if (w > 0.0) vx += (vx < mid_x) ? 0.5 : -0.5;
            if (h > 0.0) vy += (vy < mid_y) ? 0.5 : -0.5;
          }
          if (i == start) cairo_move_to(cr, vx, vy);
          else cairo_line_to(cr, vx, vy);
        }
        cairo_close_path(cr);
        if (is_solid) {
          cairo_fill(cr);
        } else {
          cairo_set_line_width(cr, 1.0);
          cairo_stroke(cr);
        }
      }
      cairo_restore(cr);
      free(pts);
      return;
    }
    case 5: {
      double x1 = sp_num_to_double(f[4]);
      double y1 = sp_num_to_double(f[5]);
      double x2 = sp_num_to_double(f[6]);
      double y2 = sp_num_to_double(f[7]);
      double r, g, b, a;
      sp_extract_color(f[8], 1.0, &r, &g, &b, &a);
      cairo_save(cr);
      cairo_new_path(cr);
      cairo_set_source_rgba(cr, r, g, b, a);
      cairo_set_line_width(cr, 1.0);
      cairo_move_to(cr, x1, y1);
      cairo_line_to(cr, x2, y2);
      cairo_stroke(cr);
      cairo_restore(cr);
      return;
    }
    case 6: {
      double base = sp_num_to_double(f[4]);
      size_t tlen = 0;
      const char *txt = sp_str_bytes(f[5], &tlen);
      double sz = sp_num_to_double(f[6]);
      if (!(sz > 0.0) || tlen == 0) return;
      double r, g, b, a;
      sp_extract_color(f[7], 1.0, &r, &g, &b, &a);
      const char *face = sp_str_bytes(f[8], NULL);
      const char *family = sp_str_bytes(f[9], NULL);
      const char *style = sp_str_bytes(f[10], NULL);
      const char *weight = sp_str_bytes(f[11], NULL);
      bool underline = (f[12] == SP_TRUE);

      cairo_save(cr);
      PangoLayout *layout = pango_cairo_create_layout(cr);
      PangoFontDescription *desc = sp_make_pango_font(sz, face, family, style, weight);
      pango_layout_set_font_description(layout, desc);
      pango_layout_set_text(layout, txt, (int)tlen);
      double pango_base = (double)pango_layout_get_baseline(layout) / (double)PANGO_SCALE;
      cairo_set_source_rgba(cr, r, g, b, a);
      cairo_move_to(cr, 0.0, base - pango_base);
      pango_cairo_show_layout(cr, layout);
      if (underline) {
        cairo_new_path(cr);
        cairo_move_to(cr, 0.0, base + 0.5);
        cairo_line_to(cr, w, base + 0.5);
        cairo_set_line_width(cr, 1.0);
        cairo_stroke(cr);
      }
      pango_font_description_free(desc);
      g_object_unref(layout);
      cairo_restore(cr);
      return;
    }
    case 7: {
      sp_val top_img = f[5];
      double top_dx = sp_num_to_double(f[6]);
      double top_dy = sp_num_to_double(f[7]);
      sp_val bot_img = f[8];
      double bot_dx = sp_num_to_double(f[9]);
      double bot_dy = sp_num_to_double(f[10]);
      bool clip_to_bot = (f[11] == SP_TRUE);
      cairo_save(cr);
      if (clip_to_bot) {
        cairo_new_path(cr);
        cairo_rectangle(cr, 0.0, 0.0, w, h);
        cairo_clip(cr);
      }
      cairo_save(cr);
      cairo_translate(cr, bot_dx, bot_dy);
      sp_draw_image_node(cr, bot_img);
      cairo_restore(cr);
      cairo_save(cr);
      cairo_translate(cr, top_dx, top_dy);
      sp_draw_image_node(cr, top_img);
      cairo_restore(cr);
      cairo_restore(cr);
      return;
    }
    case 8: {
      double deg = sp_num_to_double(f[4]);
      double tx = sp_num_to_double(f[5]);
      double ty = sp_num_to_double(f[6]);
      sp_val inner = f[7];
      cairo_save(cr);
      cairo_translate(cr, tx, ty);
      cairo_rotate(cr, (-deg * M_PI) / 180.0);
      sp_draw_image_node(cr, inner);
      cairo_restore(cr);
      return;
    }
    case 9: {
      double sx = sp_num_to_double(f[4]);
      double sy = sp_num_to_double(f[5]);
      if (sx == 0.0 || sy == 0.0) return;
      sp_val inner = f[6];
      cairo_save(cr);
      cairo_scale(cr, sx, sy);
      if (sx < 0.0) cairo_translate(cr, w / sx, 0.0);
      if (sy < 0.0) cairo_translate(cr, 0.0, h / sy);
      sp_draw_image_node(cr, inner);
      cairo_restore(cr);
      return;
    }
    case 10: {
      double cx = sp_num_to_double(f[4]);
      double cy = sp_num_to_double(f[5]);
      double cw = fmax(0.0, sp_num_to_double(f[6]));
      double ch = fmax(0.0, sp_num_to_double(f[7]));
      sp_val inner = f[8];
      cairo_save(cr);
      cairo_new_path(cr);
      cairo_rectangle(cr, 0.0, 0.0, cw, ch);
      cairo_clip(cr);
      cairo_translate(cr, -cx, -cy);
      sp_draw_image_node(cr, inner);
      cairo_restore(cr);
      return;
    }
    case 11: {
      sp_val inner = f[4];
      cairo_save(cr);
      sp_draw_image_node(cr, inner);
      cairo_new_path(cr);
      cairo_set_source_rgba(cr, 0.0, 0.0, 0.0, 1.0);
      cairo_set_line_width(cr, 1.0);
      cairo_rectangle(cr, 0.5, 0.5, fmax(0.0, w - 1.0), fmax(0.0, h - 1.0));
      cairo_stroke(cr);
      cairo_restore(cr);
      return;
    }
    case 12: {
      double px = sp_num_to_double(f[2]);
      double py = sp_num_to_double(f[3]);
      bool draw_mark = (f[5] == SP_TRUE);
      sp_val inner = f[6];
      cairo_save(cr);
      sp_draw_image_node(cr, inner);
      if (draw_mark) {
        cairo_new_path(cr);
        cairo_set_source_rgba(cr, 0.0, 0.0, 0.0, 1.0);
        cairo_set_line_width(cr, 1.5);
        cairo_move_to(cr, px - 5.0, py);
        cairo_line_to(cr, px + 5.0, py);
        cairo_move_to(cr, px, py - 5.0);
        cairo_line_to(cr, px, py + 5.0);
        cairo_stroke(cr);
        cairo_new_path(cr);
        cairo_set_source_rgba(cr, 1.0, 1.0, 1.0, 1.0);
        cairo_set_line_width(cr, 0.75);
        cairo_move_to(cr, px - 5.0, py);
        cairo_line_to(cr, px + 5.0, py);
        cairo_move_to(cr, px, py - 5.0);
        cairo_line_to(cr, px, py + 5.0);
        cairo_stroke(cr);
      }
      cairo_restore(cr);
      return;
    }
    case 13: {
      int bw = (int)fmax(1.0, round(w));
      int bh = (int)fmax(1.0, round(h));
      if (!sp_has_tag(f[4], SP_TAG_ARRAY)) return;
      sp_array *arr = (sp_array *)sp_as_obj(f[4]);
      cairo_surface_t *sub = cairo_image_surface_create(CAIRO_FORMAT_ARGB32, bw, bh);
      cairo_surface_flush(sub);
      unsigned char *dst_bytes = cairo_image_surface_get_data(sub);
      int stride = cairo_image_surface_get_stride(sub);
      size_t total = (size_t)bw * (size_t)bh;
      size_t lim = total < arr->len ? total : arr->len;
      for (size_t i = 0; i < lim; i++) {
        uint64_t pk = SP_IS_FIX(arr->data[i])
                        ? (uint64_t)SP_UNFIX(arr->data[i])
                        : (uint64_t)floor(sp_num_to_double(arr->data[i]));
        uint32_t r = (uint32_t)((pk >> 24) & 0xFFULL);
        uint32_t g = (uint32_t)((pk >> 16) & 0xFFULL);
        uint32_t b = (uint32_t)((pk >> 8) & 0xFFULL);
        uint32_t a = (uint32_t)(pk & 0xFFULL);
        uint32_t pr = (r * a + 127U) / 255U;
        uint32_t pg = (g * a + 127U) / 255U;
        uint32_t pb = (b * a + 127U) / 255U;
        size_t y = i / (size_t)bw;
        size_t x = i % (size_t)bw;
        uint32_t *row = (uint32_t *)(dst_bytes + y * (size_t)stride);
        row[x] = (a << 24) | (pr << 16) | (pg << 8) | pb;
      }
      cairo_surface_mark_dirty(sub);
      cairo_save(cr);
      cairo_set_source_surface(cr, sub, 0.0, 0.0);
      cairo_paint(cr);
      cairo_restore(cr);
      cairo_surface_destroy(sub);
      return;
    }
    default:
      return;
  }
}

static cairo_surface_t *sp_render_image_surface(sp_val img_val, int *out_w, int *out_h) {
  double dw = 0.0, dh = 0.0;
  sp_get_image_dims(img_val, &dw, &dh);
  int cw = (int)round(dw);
  int ch = (int)round(dh);
  if (cw <= 0 || ch <= 0) {
    *out_w = 0;
    *out_h = 0;
    return NULL;
  }
  *out_w = cw;
  *out_h = ch;
  cairo_surface_t *surf = cairo_image_surface_create(CAIRO_FORMAT_ARGB32, cw, ch);
  cairo_t *cr = cairo_create(surf);
  cairo_set_operator(cr, CAIRO_OPERATOR_CLEAR);
  cairo_paint(cr);
  cairo_set_operator(cr, CAIRO_OPERATOR_OVER);
  sp_draw_image_node(cr, img_val);
  cairo_destroy(cr);
  cairo_surface_flush(surf);
  return surf;
}

static sp_val sp_surface_to_packed_tuple(cairo_surface_t *surf, int w, int h) {
  if (!surf || w <= 0 || h <= 0) {
    sp_val arr = sp_mk_raw_array(0, NULL);
    sp_val elems[3] = {SP_FIX(0), SP_FIX(0), arr};
    return sp_mk_tuple(3, elems);
  }
  cairo_surface_flush(surf);
  cairo_format_t fmt = cairo_image_surface_get_format(surf);
  const unsigned char *data = cairo_image_surface_get_data(surf);
  int stride = cairo_image_surface_get_stride(surf);
  size_t total = (size_t)w * (size_t)h;
  sp_val *packed = (sp_val *)malloc(total * sizeof(sp_val));
  if (!packed) sp_raise_err("host-io", "Out of memory rasterizing image");
  for (int y = 0; y < h; y++) {
    const uint32_t *row = (const uint32_t *)(data + (size_t)y * (size_t)stride);
    for (int x = 0; x < w; x++) {
      uint32_t px = row[x];
      uint32_t a = (fmt == CAIRO_FORMAT_RGB24) ? 255U : ((px >> 24) & 0xFFU);
      uint32_t pr = (px >> 16) & 0xFFU;
      uint32_t pg = (px >> 8) & 0xFFU;
      uint32_t pb = px & 0xFFU;
      uint32_t r, g, b;
      if (a == 0U) {
        r = g = b = 0U;
      } else if (a == 255U) {
        r = pr;
        g = pg;
        b = pb;
      } else {
        r = (pr * 255U + a / 2U) / a;
        g = (pg * 255U + a / 2U) / a;
        b = (pb * 255U + a / 2U) / a;
        if (r > 255U) r = 255U;
        if (g > 255U) g = 255U;
        if (b > 255U) b = 255U;
      }
      uint64_t pk = ((uint64_t)r << 24) | ((uint64_t)g << 16) | ((uint64_t)b << 8) | (uint64_t)a;
      packed[(size_t)y * (size_t)w + (size_t)x] = SP_FIX((int64_t)pk);
    }
  }
  sp_val arr = sp_mk_raw_array(total, packed);
  free(packed);
  sp_val elems[3] = {SP_FIX(w), SP_FIX(h), arr};
  return sp_mk_tuple(3, elems);
}

static void sp_mkdir_parents(const char *filepath) {
  char *copy = strdup(filepath);
  if (!copy) return;
  char *last_slash = strrchr(copy, '/');
  if (last_slash && last_slash != copy) {
    *last_slash = '\0';
    for (char *p = copy + 1; *p; p++) {
      if (*p == '/') {
        *p = '\0';
        mkdir(copy, 0755);
        *p = '/';
      }
    }
    mkdir(copy, 0755);
  }
  free(copy);
}

sp_val sp_ffi_image_file(sp_closure *self, sp_val path) {
  (void)self;
  const char *p = sp_str_bytes(path, NULL);
  cairo_surface_t *surf = cairo_image_surface_create_from_png(p);
  if (!surf || cairo_surface_status(surf) != CAIRO_STATUS_SUCCESS) {
    if (surf) cairo_surface_destroy(surf);
    sp_raise_err("host-io", "Failed to load PNG image file");
  }
  int w = cairo_image_surface_get_width(surf);
  int h = cairo_image_surface_get_height(surf);
  sp_val tup = sp_surface_to_packed_tuple(surf, w, h);
  cairo_surface_destroy(surf);
  return tup;
}

sp_val sp_ffi_image_url(sp_closure *self, sp_val url) {
  size_t ulen = 0;
  const char *u = sp_str_bytes(url, &ulen);
  if (ulen > 7 && strncmp(u, "file://", 7) == 0) {
    return sp_ffi_image_file(self, sp_str_cstr(u + 7));
  }
  if ((ulen > 7 && strncmp(u, "http://", 7) == 0) || (ulen > 8 && strncmp(u, "https://", 8) == 0)) {
    char tmpl[] = "/tmp/pyret-img-XXXXXX";
    int fd = mkstemp(tmpl);
    if (fd >= 0) {
      close(fd);
      pid_t pid = fork();
      if (pid == 0) {
        char *const args[] = {"curl", "-fsSL", "--max-time", "10", "-o", tmpl, (char *)u, NULL};
        execvp("curl", args);
        _exit(127);
      } else if (pid > 0) {
        int status = 0;
        waitpid(pid, &status, 0);
        if (WIFEXITED(status) && WEXITSTATUS(status) == 0) {
          cairo_surface_t *surf = cairo_image_surface_create_from_png(tmpl);
          unlink(tmpl);
          if (surf && cairo_surface_status(surf) == CAIRO_STATUS_SUCCESS) {
            int w = cairo_image_surface_get_width(surf);
            int h = cairo_image_surface_get_height(surf);
            sp_val tup = sp_surface_to_packed_tuple(surf, w, h);
            cairo_surface_destroy(surf);
            return tup;
          }
          if (surf) cairo_surface_destroy(surf);
        } else {
          unlink(tmpl);
        }
      } else {
        unlink(tmpl);
      }
    }
  }
  sp_raise_err("host-io", "Failed to load image from URL");
}

sp_val sp_ffi_save_image(sp_closure *self, sp_val img, sp_val path) {
  (void)self;
  const char *p = sp_str_bytes(path, NULL);
  sp_mkdir_parents(p);
  int w = 0, h = 0;
  cairo_surface_t *surf = sp_render_image_surface(img, &w, &h);
  if (!surf) {
    surf = cairo_image_surface_create(CAIRO_FORMAT_ARGB32, 1, 1);
  }
  cairo_status_t st = cairo_surface_write_to_png(surf, p);
  cairo_surface_destroy(surf);
  if (st != CAIRO_STATUS_SUCCESS) {
    sp_raise_err("host-io", "Failed to write PNG image");
  }
  return SP_NOTHING;
}

sp_val sp_ffi_measure_text(sp_closure *self, const sp_val *argv) {
  (void)self;
  size_t tlen = 0;
  const char *txt = sp_str_bytes(argv[0], &tlen);
  double sz = sp_num_to_double(argv[1]);
  if (!(sz > 0.0) || tlen == 0) {
    sp_val z[3] = {SP_FIX(0), SP_FIX(0), SP_FIX(0)};
    return sp_mk_tuple(3, z);
  }
  const char *face = sp_str_bytes(argv[2], NULL);
  const char *family = sp_str_bytes(argv[3], NULL);
  const char *style = sp_str_bytes(argv[4], NULL);
  const char *weight = sp_str_bytes(argv[5], NULL);

  sp_ensure_measure_ctx();
  PangoLayout *layout = pango_cairo_create_layout(g_measure_cr);
  PangoFontDescription *desc = sp_make_pango_font(sz, face, family, style, weight);
  pango_layout_set_font_description(layout, desc);
  pango_layout_set_text(layout, txt, (int)tlen);
  PangoRectangle ink, logical;
  pango_layout_get_pixel_extents(layout, &ink, &logical);
  int base_px = (pango_layout_get_baseline(layout) + PANGO_SCALE / 2) / PANGO_SCALE;
  int w = logical.width > 0 ? logical.width : 1;
  int asc = ink.height > 0 ? (base_px - ink.y) : base_px;
  if (asc < 0) asc = 0;
  int descent = ink.height > 0 ? ((ink.y + ink.height) - base_px) : 0;
  if (descent < 0) descent = 0;
  int h = asc + descent;
  if (h <= 0) h = 1;
  pango_font_description_free(desc);
  g_object_unref(layout);

  sp_val elems[3] = {SP_FIX(w), SP_FIX(h), SP_FIX(asc)};
  return sp_mk_tuple(3, elems);
}

sp_val sp_ffi_rasterize(sp_closure *self, sp_val img) {
  (void)self;
  if (sp_is_image_adt(img)) {
    sp_adt *a = (sp_adt *)sp_as_obj(img);
    if (a->var_idx == 13 && a->nargs >= 5) {
      sp_val elems[3] = {a->fields[0], a->fields[1], a->fields[4]};
      return sp_mk_tuple(3, elems);
    }
    if (a->cached_raster != 0) {
      return a->cached_raster;
    }
    int w = 0, h = 0;
    cairo_surface_t *surf = sp_render_image_surface(img, &w, &h);
    sp_val tup = sp_surface_to_packed_tuple(surf, w, h);
    if (surf) cairo_surface_destroy(surf);
    a->cached_raster = tup;
    return tup;
  }
  sp_val arr = sp_mk_raw_array(0, NULL);
  sp_val elems[3] = {SP_FIX(0), SP_FIX(0), arr};
  return sp_mk_tuple(3, elems);
}

sp_val sp_ffi_color_at(sp_closure *self, sp_val img, sp_val x_val, sp_val y_val) {
  int64_t px = (int64_t)floor(sp_num_to_double(x_val));
  int64_t py = (int64_t)floor(sp_num_to_double(y_val));
  sp_val tup_val = sp_ffi_rasterize(self, img);
  sp_tuple *tup = (sp_tuple *)sp_as_obj(tup_val);
  int64_t w = (int64_t)round(sp_num_to_double(tup->elems[0]));
  int64_t h = (int64_t)round(sp_num_to_double(tup->elems[1]));
  if (px < 0 || py < 0 || px >= w || py >= h) return SP_FIX(0);
  sp_array *arr = (sp_array *)sp_as_obj(tup->elems[2]);
  size_t idx = (size_t)py * (size_t)w + (size_t)px;
  if (idx >= arr->len) return SP_FIX(0);
  return arr->data[idx];
}

sp_val sp_ffi_images_difference(sp_closure *self, sp_val img1, sp_val img2) {
  double dw1 = 0.0, dh1 = 0.0, dw2 = 0.0, dh2 = 0.0;
  sp_get_image_dims(img1, &dw1, &dh1);
  sp_get_image_dims(img2, &dw2, &dh2);
  int64_t w1 = (int64_t)llround(dw1), h1 = (int64_t)llround(dh1);
  int64_t w2 = (int64_t)llround(dw2), h2 = (int64_t)llround(dh2);
  if (w1 != w2 || h1 != h2) {
    char msg[128];
    snprintf(msg, sizeof(msg), "different-size([%lld, %lld], [%lld, %lld])", (long long)w1, (long long)h1, (long long)w2, (long long)h2);
    sp_val elems[3] = {SP_FALSE, sp_str_cstr(msg), SP_FIX(0)};
    return sp_mk_tuple(3, elems);
  }
  if (w1 <= 0 || h1 <= 0) {
    sp_val elems[3] = {SP_TRUE, sp_str_lit("", 0), sp_rough_double(0.0)};
    return sp_mk_tuple(3, elems);
  }
  sp_tuple *r1 = (sp_tuple *)sp_as_obj(sp_ffi_rasterize(self, img1));
  sp_tuple *r2 = (sp_tuple *)sp_as_obj(sp_ffi_rasterize(self, img2));
  sp_array *a1 = (sp_array *)sp_as_obj(r1->elems[2]);
  sp_array *a2 = (sp_array *)sp_as_obj(r2->elems[2]);
  if (a1->len != a2->len) {
    sp_val elems[3] = {SP_FALSE, sp_str_cstr("different-size-dom"), SP_FIX(0)};
    return sp_mk_tuple(3, elems);
  }
  double sq = 0.0;
  for (size_t i = 0; i < a1->len; i++) {
    uint64_t p1 = SP_IS_FIX(a1->data[i]) ? (uint64_t)SP_UNFIX(a1->data[i]) : (uint64_t)sp_num_to_double(a1->data[i]);
    uint64_t p2 = SP_IS_FIX(a2->data[i]) ? (uint64_t)SP_UNFIX(a2->data[i]) : (uint64_t)sp_num_to_double(a2->data[i]);
    for (int shift = 0; shift <= 24; shift += 8) {
      double d = (double)((p1 >> shift) & 0xFFULL) - (double)((p2 >> shift) & 0xFFULL);
      sq += d * d;
    }
  }
  double total_ch = (double)(a1->len * 4);
  double rms = total_ch > 0.0 ? sqrt(sq / total_ch) : 0.0;
  sp_val elems[3] = {SP_TRUE, sp_str_lit("", 0), sp_rough_double(rms)};
  return sp_mk_tuple(3, elems);
}

sp_val sp_ffi_images_equal(sp_closure *self, sp_val img1, sp_val img2) {
  if (!sp_is_image_adt(img1) || !sp_is_image_adt(img2)) return SP_FALSE;
  sp_adt *i1 = (sp_adt *)sp_as_obj(img1);
  sp_adt *i2 = (sp_adt *)sp_as_obj(img2);
  if (!i1->is_singleton && !i2->is_singleton && i1->hdr.alloc_id == i2->hdr.alloc_id) return SP_TRUE;
  sp_tuple *r1 = (sp_tuple *)sp_as_obj(sp_ffi_rasterize(self, img1));
  sp_tuple *r2 = (sp_tuple *)sp_as_obj(sp_ffi_rasterize(self, img2));
  if (r1->elems[0] != r2->elems[0] || r1->elems[1] != r2->elems[1]) return SP_FALSE;
  sp_array *a1 = (sp_array *)sp_as_obj(r1->elems[2]);
  sp_array *a2 = (sp_array *)sp_as_obj(r2->elems[2]);
  if (a1->len != a2->len) return SP_FALSE;
  for (size_t i = 0; i < a1->len; i++) {
    if (a1->data[i] != a2->data[i]) return SP_FALSE;
  }
  return SP_TRUE;
}
