/* y4conv.h: the W and Y4 layouts of the compact proof, and the conversions between whole signed-proof
   files (harness/FORMAT.md: u64 |pi|, pi, u64 m, m entries `u64 |q|, q, 32-byte answer`, u64 j and
   the 4,768-byte signature). Pure functions: no system call, no state. Tables: y4tab.h.

   W  proof field (RF_W_F = 151,288 B, what the prover tiers pack and expand):
        7,982 stored words | nonce stream 480 B | payload 86,952 B
   Y4 proof field (RF_Y_F = 150,112 B, what the files hold):
        7,831 stored words | checkpoint 32 B | nonce stream 480 B | payload 86,952 B
   Y4 leaves out RF_NDER = 150 stored words (75 field elements) that the verifier's own queries
   repeat: word rf_der[k].w of W equals the 8 trace bytes at rf_der[k].src from the first trace
   entry, inside a query. The sources of 114 of them lie before the checkpoint's source; those of
   the last 36 (the nine tail rounds, W's last stored words) lie after it: in the files seen, in
   the queries of the trace's last nine entries (`32-byte state, the round's 32 bytes, 8-byte
   nonce`). It also leaves out the stored words of the runs rf_zero (here one word: W stores the
   first word of the 21 lane values outside the digest, which the prover sends as zeros, and
   repeats it for the other 41 and for the 18 words of the three vacuous rounds' messages): Y4
   carries a W proof only if they are zero (rf_w_check returns -6 otherwise), and Y4 -> W writes
   zeros there. The checkpoint is the answer of trace entry
   RF_CK_ENTRY, which is at
   RF_CK_SRC from the first trace entry. The trace and the signature are the same bytes in both.
   The numbers are those of y4tab.h (wire-spec.json); nothing below depends on them, nor on where
   the sources lie relative to the checkpoint's.

   Y4 carries the entire nonce stream of the W proof.

   A file is converted only when it is exactly one such file (rf_w_check, rf_y_check with `whole`);
   the two conversions are then inverse to each other, byte for byte. Y4 -> W changes only the proof
   field and reads the trace only up to RF_SRC_END, where the last source ends (the checkpoint's or
   a derived word's), so it also works from the first RF_Y_PREFIX bytes of a file (rf_y_check
   without `whole`), and in place (rf_y_expand). With the tail rounds that prefix is nearly the
   file: all but 4,816 bytes of the files seen (the last nonce and answer, `u64 j`, the signature). */
#include <string.h>
#include "y4tab.h"

typedef unsigned char u8;
typedef unsigned long u64;

#define RF_DELTA (RF_W_F - RF_Y_F)      /* Difference in bytes between the two signed files. */
#define RF_QCAP (1UL << 20)             /* the contract's queryCap */
#define RF_QV (1UL << 16)               /* the contract's bound on the trace's length */

static u64 rf_le(const u8 *p) { u64 x; memcpy(&x, p, 8); return x; }
static void rf_put(u8 *p, u64 x) { memcpy(p, &x, 8); }

/* `t`, n bytes: what follows the proof field in a file, all of it (`whole`) or its beginning. 1 if
   it starts with `u64 m` and trace entries of the shape both layouts rely on: the answer of entry
   RF_CK_ENTRY at RF_CK_SRC, and every derived word inside a query; and, with `whole`, if it is
   exactly m entries, `u64 j` and a signature. rf_der is in the order of the trace: a source that
   starts before the end of entry i, and in no earlier entry, has to lie in the query of entry i.

   Without `whole` at least the first 8 + RF_SRC_END bytes have to be there and only they are read:
   the entries up to RF_CK_ENTRY and up to the one that holds the last derived word, whichever is
   later. Every source ends at RF_SRC_END at the latest and the 8-byte length of its entry lies in
   front of it, so whatever passes with `whole` passes without, on these bytes alone. The last
   entry read may end beyond them (the rest of its query, its answer): its length is then bounded
   by RF_QCAP only, and m only from below. What the beginning of a file cannot show is not
   checked: a file that passes without `whole` need not pass with it (as before, when nothing
   behind the checkpoint's entry was read). */
static int rf_trace_ok(const u8 *t, u64 n, int whole) {
  if (!whole) {
    if (n < 8 + RF_SRC_END) return 0;
    n = 8 + RF_SRC_END;
  }
  if (n < 8) return 0;
  u64 m = rf_le(t), off = 8;            /* off: the next entry; off - 8 from the first trace entry */
  unsigned k = 0;
  if (m > RF_QV || m <= RF_CK_ENTRY) return 0;
  for (u64 i = 0; i < m; i++) {
    if (!whole && i > RF_CK_ENTRY && k == RF_NDER) return 1;   /* every source is placed */
    if (off > n || n - off < 8) return 0;
    u64 ql = rf_le(t + off), q = off;   /* q: the query's offset from the first trace entry */
    if (ql > RF_QCAP || (whole && n - off - 8 < ql + 32)) return 0;
    if (i == RF_CK_ENTRY && q + ql != RF_CK_SRC) return 0;
    for (; k < RF_NDER && rf_der[k].src < q + ql + 32; k++)
      if (rf_der[k].src < q || rf_der[k].src + 8 > q + ql) return 0;
    off += 8 + ql + 32;
  }
  return k == RF_NDER && (!whole || n - off == RF_SIG_TAIL);
}

/* `f`, n bytes. 0: exactly one signed proof in the W layout that Y4 carries without loss.
   1: not a W proof (another proof length). -1: the W proof length, but not one whole signed-proof
   file of the expected shape. -3: a derived word differs
   from its trace bytes. -6: a word of the zero runs is not zero. */
static int rf_w_check(const u8 *f, u64 n) {
  if (n < 8 || rf_le(f) != RF_W_F) return 1;
  if (n < 8 + RF_W_F + 8 || !rf_trace_ok(f + 8 + RF_W_F, n - 8 - RF_W_F, 1)) return -1;
  const u8 *t0 = f + 8 + RF_W_F + 8;
  for (unsigned k = 0; k < RF_NDER; k++)
    if (memcmp(f + 8 + 8 * rf_der[k].w, t0 + rf_der[k].src, 8)) return -3;
  for (unsigned z = 0; z < RF_NZERO; z++)
    for (const u8 *p = f + 8 + 8 * rf_zero[z].w, *e = p + 8 * (u64)rf_zero[z].n; p < e; p++)
      if (*p) return -6;
  return 0;
}

/* The Y4 file (n - RF_DELTA bytes) of a W file that passed rf_w_check, as the 8-byte length `hdr`
   and pieces of `f` itself, in order (a `struct iovec` array for writev). Returns their number. */
struct rf_iov { const void *base; u64 len; };
#define RF_NIOV (RF_NRUN + 4)
static unsigned rf_w_to_y_iov(const u8 *f, u64 n, u8 *hdr, struct rf_iov *v) {
  const u8 *st = f + 8 + 8 * RF_W_STORED;
  unsigned c = 0;
  rf_put(hdr, RF_Y_F);
  v[c++] = (struct rf_iov){hdr, 8};
  for (unsigned r = 0; r < RF_NRUN; r++)
    v[c++] = (struct rf_iov){f + 8 + 8 * rf_run[r].w, 8 * (u64)rf_run[r].n};
  v[c++] = (struct rf_iov){f + 8 + RF_W_F + 8 + RF_CK_SRC, RF_CK_BYTES};
  v[c++] = (struct rf_iov){st, RF_Y_STREAM};
  v[c++] = (struct rf_iov){st + RF_W_STREAM, n - (8 + 8 * RF_W_STORED + RF_W_STREAM)};
  return c;                             /* the last piece: the payload, the trace, the signature */
}

/* What Y4 -> W reads of a file: the proof field and the trace up to the end of the last source
   (the checkpoint's, or a derived word's when one lies after it). */
#define RF_Y_PREFIX (8 + RF_Y_F + 8 + RF_SRC_END)

/* `f`, n bytes: a file (`whole`), or the beginning of one, at least RF_Y_PREFIX bytes of it (only
   the first RF_Y_PREFIX bytes are then read: the result does not depend on how much more is there).
   0: a signed proof in the Y4 layout (exactly one, with `whole`). 1: not a Y4 proof (another proof
   length). -1: the Y4 proof length, but not of the expected shape. -4: the checkpoint is not the
   answer of trace entry RF_CK_ENTRY. */
static int rf_y_check(const u8 *f, u64 n, int whole) {
  if (n < 8 || rf_le(f) != RF_Y_F) return 1;
  if (n < RF_Y_PREFIX || !rf_trace_ok(f + 8 + RF_Y_F, n - 8 - RF_Y_F, whole)) return -1;
  if (memcmp(f + 8 + 8 * RF_Y_STORED, f + 8 + RF_Y_F + 8 + RF_CK_SRC, RF_CK_BYTES)) return -4;
  return 0;
}

/* Y4 -> W in place. `b` + RF_DELTA holds the first RF_Y_PREFIX bytes (or more) of a Y4 file that
   passed rf_y_check; afterwards `b` holds as many bytes plus RF_DELTA of its W file. With the Y4 file
   RF_DELTA bytes into the buffer, its payload, trace and signature are already where the W file has
   them; the kept stored words and the stream move (rf_mv, an order safe for the overlaps), the
   zero runs are cleared, the derived words come from the trace (which no move
   touches; no source lies beyond RF_Y_PREFIX), and the checkpoint is dropped. */
static void rf_y_expand(u8 *b) {
  const u8 *t0 = b + 8 + RF_W_F + 8;    /* the first trace entry */
  rf_put(b, RF_W_F);
  for (unsigned k = 0; k < RF_NMV; k++) memmove(b + rf_mv[k].dst, b + rf_mv[k].src, rf_mv[k].len);
  for (unsigned z = 0; z < RF_NZERO; z++) memset(b + 8 + 8 * rf_zero[z].w, 0, 8 * (u64)rf_zero[z].n);
  for (unsigned k = 0; k < RF_NDER; k++) memcpy(b + 8 + 8 * rf_der[k].w, t0 + rf_der[k].src, 8);
}
