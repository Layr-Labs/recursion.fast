/* Compact-front transcoding between the prover tiers' frame (OLD_F bytes: 48768-byte front of
   fixed-width fields + payload) and the submitted frame (NEW_F bytes: stored words, escape-coded
   bit stream, payload). Pure functions, no libc. */
#include "tables.h"
typedef unsigned long u64;
typedef unsigned char u8;

static u64 rf_rd_le(const u8 *p, int w) { u64 v = 0; for (int i = w - 1; i >= 0; i--) v = (v << 8) | p[i]; return v; }
static void rf_wr_le(u8 *p, int w, u64 v) { for (int i = 0; i < w; i++) { p[i] = (u8)v; v >>= 8; } }

static int rf_put(u8 *n, u64 *bit, u64 v, int t) {
  if (*bit + (u64)t > 8UL * NB) return -1;
  for (int i = 0; i < t; i++) {
    u64 b = *bit + i;
    if ((v >> i) & 1) n[STREAM + b / 8] |= (u8)(1u << (b % 8));
  }
  *bit += t;
  return 0;
}

static u64 rf_get(const u8 *n, u64 *bit, int t) {
  u64 v = 0;
  for (int i = 0; i < t; i++) {
    u64 b = *bit + i, at = STREAM + b / 8;
    if (at < NEW_F && ((n[at] >> (b % 8)) & 1)) v |= 1UL << i;
  }
  *bit += t;
  return v;
}

/* old (OLD_F bytes) -> new (NEW_F bytes); 0 on success */
static int rf_old_to_new(const u8 *o, u8 *n) {
  for (long i = 0; i < NEW_F; i++) n[i] = 0;
  u64 bit = 0;
  for (int j = 0; j < NWORDS; j++) {
    const u8 *src = o + W_OLDOFF[j];
    int w = W_OLDW[j], k = W_KIND[j];
    if (k == 0) { for (int b = 0; b < 8; b++) n[W_ARG[j] + b] = src[b]; }
    else if (k == 2) { for (int b = 0; b < 8; b++) if (n[W_ARG[j] + b] != src[b]) return -2; }
    else {
      u64 v = rf_rd_le(src, w);
      const u8 *sp = SP[W_ARG[j]];
      int t1 = sp[0], t2 = sp[1], t3 = sp[2];
      u64 m1 = (1UL << t1) - 1, m2 = t2 ? (1UL << t2) - 1 : 0;
      if (v < m1) { if (rf_put(n, &bit, v, t1)) return -4; }
      else {
        v -= m1;
        if (rf_put(n, &bit, m1, t1)) return -4;
        if (t2 && v < m2) { if (rf_put(n, &bit, v, t2)) return -4; }
        else {
          if (t2) { if (rf_put(n, &bit, m2, t2)) return -4; v -= m2; }
          if (t3 < 64 && (v >> t3)) return -3;
          if (rf_put(n, &bit, v, t3)) return -4;
        }
      }
    }
  }
  for (long i = 0; i < CAP; i++) n[PAYLOAD + i] = o[OLD_FRONT + i];
  return 0;
}

/* new (NEW_F bytes) -> old (OLD_F bytes); 0 on success */
static int rf_new_to_old(const u8 *n, u8 *o) {
  for (long i = 0; i < OLD_F; i++) o[i] = 0;
  u64 bit = 0;
  for (int j = 0; j < NWORDS; j++) {
    u8 *dst = o + W_OLDOFF[j];
    int w = W_OLDW[j], k = W_KIND[j];
    if (k != 1) { for (int b = 0; b < 8; b++) dst[b] = n[W_ARG[j] + b]; }
    else {
      const u8 *sp = SP[W_ARG[j]];
      int t1 = sp[0], t2 = sp[1], t3 = sp[2];
      u64 m1 = (1UL << t1) - 1, m2 = t2 ? (1UL << t2) - 1 : 0;
      u64 v = rf_get(n, &bit, t1);
      if (v == m1) {
        u64 f2 = t2 ? rf_get(n, &bit, t2) : 0;
        v += f2;
        if (f2 == m2) v += rf_get(n, &bit, t3);
      }
      if (w < 8 && (v >> (8 * w))) return -5;
      rf_wr_le(dst, w, v);
    }
  }
  for (long i = 0; i < CAP; i++) o[OLD_FRONT + i] = n[PAYLOAD + i];
  return 0;
}
