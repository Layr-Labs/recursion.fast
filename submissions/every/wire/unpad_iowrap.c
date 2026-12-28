/* recursion.fast every-track exact-byte unpadding I/O shim (Stage 2A SmallCapsDense2).
 *
 * Bridges a fixed-size 146,132-byte Stage-2A prover (e.g. b7c5b1a862) to the exact-byte
 * canonical unpadded Stage-2A Lean verifier (0460d969d5: SmallCapsDense2.lean / SmallCapsS2V.lean)
 * without touching Q (identical Keccak-256 b93cad97...) or the 946 Lean modules.
 *
 * - On the first write to `proof.bin`: if the write is one complete signed-proof file carrying
 *   a 146,132-byte proof (`u64 |pi| || pi || trace || sig`), computes:
 *     1) `payloadByteW2 = 55112 + ceil(codedEndBitW2 / 8)` from the 739 coded nonces,
 *     2) `payloadExactLen` of the 3-level compressed Merkle multiproof from the trace's
 *        position-draw answers (L0: 75 @ ht=20, L1: 46 @ ht=18, L2: 29 @ ht=17, L2 tail=16),
 *   verifies canonical high bits and that every stripped byte is zero (fail-closed), and writes
 *   the exact unpadded signed proof (`payloadByteW2 + payloadExactLen` bytes for `pi`, trace and
 *   signature unchanged) via `writev`.
 * - On read-only open of `prev.bin`: if `|pi|` is in `[76424, 146131]`, presents a virtual
 *   re-padded 146,132-byte view on `read`, `lseek`, `lseek64`, and `statx`.
 *
 * Static-link safe on x86-64 Linux (GCC 13/14, glibc): raw syscalls only, no heap allocation,
 * only `memcpy`/`memset`/`memcmp` and `__errno_location` from libc.
 */
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;

/* Stage-2A constants from SmallCapsDense2.lean & Lvm6FormatP17.lean. */
#define RF_PACKED_BYTES 146132UL
#define RF_MIN_PACKED   76424UL
#define RF_SHORT_FRONT  55508UL
#define RF_STREAM_BYTE  55112UL
#define RF_STREAM_RES   396UL
#define RF_OPEN_FRAME   90624UL
#define RF_TRACE_LEN    3217UL
#define RF_SIG_TAIL     (8UL + 32UL * (133UL + 16UL)) /* 4776 B */
#define RF_QCAP         (1UL << 20)
#define RF_QV           (1UL << 16)

/* Trace indices of the three `.pos` draw blocks in stage2A (qS = 3217). */
#define RF_POS0_START   824UL
#define RF_POS0_DRAWS   13UL
#define RF_POS1_START   2061UL
#define RF_POS1_DRAWS   7UL
#define RF_POS2_START   2768UL
#define RF_POS2_DRAWS   5UL

/* Exact `codedRuns2` table from SmallCapsDense2.lean (130 runs, 739 coded nonces). */
struct rf_code_run { u8 n, t1, t2, t3; };
static const struct rf_code_run rf_coded_runs[130] = {
    { 1, 21,  0, 32}, { 1,  7,  7, 16}, { 1,  2,  3,  8}, { 1,  4,  5,  8},
    {32,  2,  3,  8}, { 1,  5,  6, 16}, {17,  2,  3,  8}, { 1,  8,  8, 16},
    {14,  3,  4,  8}, { 1,  2,  3,  8}, {12,  3,  4,  8}, { 1,  8,  8, 16},
    {14,  3,  4,  8}, { 2,  2,  3,  8}, {10,  3,  4,  8}, { 1,  8,  8, 16},
    {14,  3,  4,  8}, { 2,  2,  3,  8}, {10,  3,  4,  8}, { 1,  8,  8, 16},
    {14,  3,  4,  8}, { 1,  2,  3,  8}, {10,  3,  4,  8}, { 1,  8,  8, 16},
    {14,  3,  4,  8}, { 1,  2,  3,  8}, {10,  3,  4,  8}, { 1,  8,  8, 16},
    {14,  3,  4,  8}, { 1,  2,  3,  8}, { 2,  3,  4,  8}, { 1,  2,  3,  8},
    { 9,  3,  4,  8}, { 1,  8,  8, 16}, {14,  3,  4,  8}, { 1,  2,  3,  8},
    {10,  3,  4,  8}, { 1,  8,  8, 16}, {14,  3,  4,  8}, { 1,  2,  3,  8},
    {10,  3,  4,  8}, { 1,  8,  8, 16}, {14,  3,  4,  8}, { 1,  2,  3,  8},
    {10,  3,  4,  8}, { 1,  8,  8, 16}, {14,  3,  4,  8}, { 1,  2,  3,  8},
    { 3,  3,  4,  8}, { 1,  2,  3,  8}, { 8,  3,  4,  8}, { 1,  8,  8, 16},
    {14,  3,  4,  8}, { 1,  2,  3,  8}, {10,  3,  4,  8}, { 1,  8,  8, 16},
    {14,  3,  4,  8}, { 1,  2,  3,  8}, {10,  3,  4,  8}, { 1,  8,  8, 16},
    {14,  3,  4,  8}, { 1,  2,  3,  8}, {10,  3,  4,  8}, { 1,  8,  8, 16},
    {14,  3,  4,  8}, { 1,  2,  3,  8}, { 4,  3,  4,  8}, { 1,  2,  3,  8},
    { 7,  3,  4,  8}, { 1,  8,  8, 16}, {14,  3,  4,  8}, { 1,  2,  3,  8},
    {10,  3,  4,  8}, { 1,  8,  8, 16}, {14,  3,  4,  8}, { 1,  2,  3,  8},
    {10,  3,  4,  8}, { 1,  8,  8, 16}, {14,  3,  4,  8}, { 1,  2,  3,  8},
    {10,  3,  4,  8}, { 1,  8,  8, 16}, {14,  3,  4,  8}, { 1,  2,  3,  8},
    { 5,  3,  4,  8}, { 1,  2,  3,  8}, { 6,  3,  4,  8}, { 1,  8,  8, 16},
    {14,  3,  4,  8}, { 1,  2,  3,  8}, {10,  3,  4,  8}, { 1,  8,  8, 16},
    {14,  3,  4,  8}, { 2,  2,  3,  8}, {10,  3,  4,  8}, { 1,  8,  8, 16},
    {14,  3,  4,  8}, { 2,  2,  3,  8}, { 3,  3,  4,  8}, { 1,  2,  3,  8},
    { 8,  3,  4,  8}, { 1,  8,  8, 16}, {14,  3,  4,  8}, { 2,  2,  3,  8},
    { 3,  3,  4,  8}, { 1,  2,  3,  8}, { 8,  3,  4,  8}, { 1,  8,  8, 16},
    {14,  3,  4,  8}, { 2,  2,  3,  8}, {11,  3,  4,  8}, { 1,  8,  8, 16},
    {14,  3,  4,  8}, { 2,  2,  3,  8}, { 5,  3,  4,  8}, { 2,  2,  3,  8},
    { 1,  8,  8, 16}, {13,  3,  4,  8}, { 1, 17,  0, 32}, { 2, 13,  0, 32},
    { 3, 11, 11, 16}, { 1, 20,  0, 32}, { 1, 21,  0, 32}, { 4, 11, 11, 16},
    { 2, 20,  0, 32}, { 4, 11, 11, 16}, { 1, 20,  0, 32}, { 2,  3,  4,  8},
    { 3,  3,  4, 16}, { 4,  3,  4,  8}
};

static u64 rf_le(const u8 *p) { u64 x; memcpy(&x, p, 8); return x; }
static void rf_put(u8 *p, u64 x) { memcpy(p, &x, 8); }

/* Exact equivalent of `SmallCaps2.codedEndBitW2` on `stream` (at least RF_STREAM_RES + 8 bytes
 * readable; `stream_avail` is the readable length from `RF_STREAM_BYTE`). Returns 1 on valid
 * canonical stream and sets `*out_payload_byte = RF_STREAM_BYTE + ceil(bits / 8)`. */
static int rf_stream_end(const u8 *stream, u64 stream_avail, u64 *out_payload_byte) {
    u64 p = 0;
    for (unsigned r = 0; r < 130; r++) {
        u8 cnt = rf_coded_runs[r].n;
        u8 t1 = rf_coded_runs[r].t1;
        u8 t2 = rf_coded_runs[r].t2;
        u8 t3 = rf_coded_runs[r].t3;
        u64 o1 = (1ULL << t1) - 1ULL;
        u64 o2 = t2 ? ((1ULL << t2) - 1ULL) : 0ULL;
        for (unsigned j = 0; j < cnt; j++) {
            u64 widx = (p >> 6) & 1023ULL;
            if (8ULL * (widx + 2ULL) > stream_avail) return 0;
            u64 lo = rf_le(stream + 8ULL * widx);
            u64 hi = rf_le(stream + 8ULL * (widx + 1ULL));
            unsigned s = (unsigned)(p & 63ULL);
            u64 w = (lo >> s) | (s ? (hi << (64U - s)) : 0ULL);
            u64 f1 = w & o1;
            u64 step = t1;
            if (f1 == o1) {
                u64 f2 = (w >> t1) & o2;
                step += t2;
                if (f2 == o2) step += t3;
            }
            p += step;
            if (p > 8ULL * RF_STREAM_RES) return 0;
        }
    }
    unsigned rem = (unsigned)(p & 7ULL);
    if (rem != 0) {
        u64 last_idx = p >> 3;
        if (last_idx >= stream_avail) return 0;
        if ((stream[last_idx] >> rem) != 0) return 0;
    }
    *out_payload_byte = RF_STREAM_BYTE + ((p + 7ULL) >> 3);
    return 1;
}

/* Exact byte count consumed by `Multiproof.openCompressed` for one WHIR level. */
static u64 rf_level_bytes(const u32 *ps, unsigned t, unsigned depth, unsigned leaf_wire_bytes) {
    u32 known[256];
    unsigned nk = 0;
    /* 1. Unique leaves (`readRows`). */
    for (unsigned j = 0; j < t; j++) {
        u32 p = ps[j];
        int found = 0;
        for (unsigned k = 0; k < nk; k++)
            if (known[k] == p) { found = 1; break; }
        if (!found) known[nk++] = p;
    }
    u64 bytes = (u64)nk * (u64)leaf_wire_bytes;
    /* 2. Unique siblings across `depth` levels (`climb` / `readSiblings`). */
    u64 n_sibs = 0;
    for (unsigned lvl = 0; lvl < depth; lvl++) {
        nk = 0;
        for (unsigned j = 0; j < t; j++) {
            u32 key = ps[j] >> lvl;
            int found = 0;
            for (unsigned k = 0; k < nk; k++)
                if (known[k] == key) { found = 1; break; }
            if (!found) known[nk++] = key;
        }
        for (unsigned j = 0; j < t; j++) {
            u32 sib = (ps[j] >> lvl) ^ 1U;
            int found = 0;
            for (unsigned k = 0; k < nk; k++)
                if (known[k] == sib) { found = 1; break; }
            if (!found) {
                known[nk++] = sib;
                n_sibs++;
            }
        }
    }
    /* 252-bit siblings packed in 63-byte pairs (32 B first, 31 B second), nibble reset per level. */
    bytes += (n_sibs * 63ULL + 1ULL) / 2ULL;
    return bytes;
}

static void rf_extract_pos(const u8 *ans, unsigned ht, unsigned cnt, u32 *out, unsigned *pos_n) {
    unsigned __int128 N = ((unsigned __int128)rf_le(ans + 8) << 64) | (unsigned __int128)rf_le(ans);
    u32 mask = (1U << ht) - 1U;
    for (unsigned j = 0; j < cnt; j++)
        out[(*pos_n)++] = (u32)((N >> (j * ht)) & mask);
}

/* Walk the trace in a complete signed-proof buffer `t` (len `tn`) and compute exact 3-level
 * multiproof payload byte length. Returns 1 iff `t` is a valid 3,217-entry stage2A trace + sig. */
static int rf_trace_payload_len(const u8 *t, u64 tn, u64 *out_payload_len) {
    if (tn < 8UL + RF_SIG_TAIL) return 0;
    u64 m = rf_le(t);
    if (m != RF_TRACE_LEN || m > RF_QV) return 0;
    u32 ps0[80], ps1[56], ps2[40];
    unsigned n0 = 0, n1 = 0, n2 = 0;
    u64 off = 8;
    for (u64 i = 0; i < m; i++) {
        if (off > tn || tn - off < 8UL) return 0;
        u64 ql = rf_le(t + off);
        if (ql > RF_QCAP || tn - off - 8UL < ql + 32UL) return 0;
        const u8 *ans = t + off + 8UL + ql;
        if (i >= RF_POS0_START && i < RF_POS0_START + RF_POS0_DRAWS) {
            unsigned rem = 75U - n0;
            rf_extract_pos(ans, 20, rem < 6U ? rem : 6U, ps0, &n0);
        } else if (i >= RF_POS1_START && i < RF_POS1_START + RF_POS1_DRAWS) {
            unsigned rem = 46U - n1;
            rf_extract_pos(ans, 18, rem < 7U ? rem : 7U, ps1, &n1);
        } else if (i >= RF_POS2_START && i < RF_POS2_START + RF_POS2_DRAWS) {
            unsigned rem = 29U - n2;
            rf_extract_pos(ans, 17, rem < 7U ? rem : 7U, ps2, &n2);
        }
        off += 8UL + ql + 32UL;
    }
    if (tn - off != RF_SIG_TAIL) return 0;
    if (n0 != 75U || n1 != 46U || n2 != 29U) return 0;
    u64 b0 = rf_level_bytes(ps0, 75, 15, 192);
    u64 b1 = rf_level_bytes(ps1, 46, 14, 256);
    u64 b2 = rf_level_bytes(ps2, 29, 14, 240); /* L2 rowTailOf tailBytes = 16 -> 256 - 16 = 240 */
    *out_payload_len = b0 + b1 + b2;
    return 1;
}

#ifndef RF_UNPAD_UNIT_TEST

extern int *__errno_location(void);

#define SYS_read        0
#define SYS_write       1
#define SYS_close       3
#define SYS_fstat       5
#define SYS_lseek       8
#define SYS_pread64     17
#define SYS_writev      20
#define SYS_sched_yield 24
#define SYS_openat      257
#define SYS_statx       332
#define AT_FDCWD_       (-100)
#define AT_EMPTY_PATH_  0x1000
#define STATX_SIZE_     0x200
#define O_ACCMODE_      03
#define O_CREAT_        0100
#define O_TMPFILE_      020200000
#define RF_PASS         (-4096L)

static long rf_sys(long n, long a, long b, long c, long d, long e, long f) {
    long r;
    register long r10 __asm__("r10") = d;
    register long r8 __asm__("r8") = e;
    register long r9 __asm__("r9") = f;
    __asm__ volatile("syscall"
                     : "=a"(r)
                     : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                     : "rcx", "r11", "memory");
    return r;
}

static long rf_ret(long r) {
    if (r < 0 && r > -4096L) { *__errno_location() = (int)-r; return -1; }
    return r;
}

static int rf_named(const char *p, const char *s) {
    size_t lp = 0, ls = 0;
    while (p[lp]) lp++;
    while (s[ls]) ls++;
    if (lp < ls || memcmp(p + lp - ls, s, ls)) return 0;
    return lp == ls || p[lp - ls - 1] == '/';
}

static int rf_lk;
static void rf_lock(void) {
    unsigned spins = 0;
    while (__atomic_exchange_n(&rf_lk, 1, __ATOMIC_ACQUIRE)) {
        if (++spins & 63U) __builtin_ia32_pause();
        else rf_sys(SYS_sched_yield, 0, 0, 0, 0, 0, 0);
    }
}
static void rf_unlock(void) { __atomic_store_n(&rf_lk, 0, __ATOMIC_RELEASE); }

static int rf_pread_all(int fd, u8 *b, u64 n, u64 at) {
    while (n) {
        long r = rf_sys(SYS_pread64, fd, (long)b, (long)n, (long)at, 0, 0);
        if (r == -4 /* EINTR */) continue;
        if (r <= 0) return -1;
        b += r; n -= (u64)r; at += (u64)r;
    }
    return 0;
}

/* Virtual re-padded 146,132-byte view of an unpadded `prev.bin` file. */
#define RF_SLOTS 4
struct rf_view {
    int fd;
    u64 pi_len;        /* raw file's |pi| in [RF_MIN_PACKED, RF_PACKED_BYTES - 1] */
    u64 payload_byte;  /* raw file's payload start inside pi */
    u64 payload_len;   /* pi_len - payload_byte */
    u64 delta;         /* RF_PACKED_BYTES - pi_len */
    u64 pos;           /* current virtual read cursor */
};
static struct rf_view rf_views[RF_SLOTS] = {
    {-1, 0, 0, 0, 0, 0}, {-1, 0, 0, 0, 0, 0}, {-1, 0, 0, 0, 0, 0}, {-1, 0, 0, 0, 0, 0}
};

static struct rf_view *rf_find(int fd) {
    if (fd < 0) return 0;
    for (int i = 0; i < RF_SLOTS; i++)
        if (__atomic_load_n(&rf_views[i].fd, __ATOMIC_ACQUIRE) == fd) return &rf_views[i];
    return 0;
}

static void rf_drop(int fd) {
    struct rf_view *v = rf_find(fd);
    if (!v) return;
    rf_lock();
    if (v->fd == fd) __atomic_store_n(&v->fd, -1, __ATOMIC_RELEASE);
    rf_unlock();
}

static void rf_prev_open(int fd) {
    u8 head[8];
    if (rf_pread_all(fd, head, 8, 0)) return;
    u64 pi_len = rf_le(head);
    if (pi_len < RF_MIN_PACKED || pi_len >= RF_PACKED_BYTES) return;
    u8 sbuf[RF_STREAM_RES + 16];
    if (rf_pread_all(fd, sbuf, sizeof(sbuf), 8UL + RF_STREAM_BYTE)) return;
    u64 payload_byte = 0;
    if (!rf_stream_end(sbuf, sizeof(sbuf), &payload_byte)) return;
    if (payload_byte > RF_SHORT_FRONT || payload_byte > pi_len) return;
    u64 payload_len = pi_len - payload_byte;
    if (payload_len > RF_OPEN_FRAME) return;
    rf_lock();
    for (int i = 0; i < RF_SLOTS; i++) {
        if (rf_views[i].fd < 0) {
            rf_views[i].pi_len = pi_len;
            rf_views[i].payload_byte = payload_byte;
            rf_views[i].payload_len = payload_len;
            rf_views[i].delta = RF_PACKED_BYTES - pi_len;
            rf_views[i].pos = 0;
            __atomic_store_n(&rf_views[i].fd, fd, __ATOMIC_RELEASE);
            break;
        }
    }
    rf_unlock();
}

static long rf_view_read(struct rf_view *v, u8 *b, u64 n) {
    u64 done = 0;
    const u64 s1 = 8UL;
    const u64 s2 = 8UL + v->payload_byte;
    const u64 s3 = 8UL + RF_SHORT_FRONT;
    const u64 s4 = 8UL + RF_SHORT_FRONT + v->payload_len;
    const u64 s5 = 8UL + RF_PACKED_BYTES;
    u8 hdr[8];
    rf_put(hdr, RF_PACKED_BYTES);

    while (done < n) {
        u64 p = v->pos;
        u64 rem = n - done;
        if (p < s1) {
            u64 k = s1 - p < rem ? s1 - p : rem;
            memcpy(b + done, hdr + p, k);
            done += k; v->pos += k;
        } else if (p < s2) {
            u64 k = s2 - p < rem ? s2 - p : rem;
            long r;
            do r = rf_sys(SYS_pread64, v->fd, (long)(b + done), (long)k, (long)p, 0, 0);
            while (r == -4);
            if (r < 0) return done ? (long)done : r;
            if (r == 0) break;
            done += (u64)r; v->pos += (u64)r;
        } else if (p < s3) {
            u64 k = s3 - p < rem ? s3 - p : rem;
            memset(b + done, 0, k);
            done += k; v->pos += k;
        } else if (p < s4) {
            u64 k = s4 - p < rem ? s4 - p : rem;
            u64 raw_off = (8UL + v->payload_byte) + (p - s3);
            long r;
            do r = rf_sys(SYS_pread64, v->fd, (long)(b + done), (long)k, (long)raw_off, 0, 0);
            while (r == -4);
            if (r < 0) return done ? (long)done : r;
            if (r == 0) break;
            done += (u64)r; v->pos += (u64)r;
        } else if (p < s5) {
            u64 k = s5 - p < rem ? s5 - p : rem;
            memset(b + done, 0, k);
            done += k; v->pos += k;
        } else {
            u64 raw_off = p - v->delta;
            long r;
            do r = rf_sys(SYS_pread64, v->fd, (long)(b + done), (long)rem, (long)raw_off, 0, 0);
            while (r == -4);
            if (r < 0) return done ? (long)done : r;
            if (r == 0) break;
            done += (u64)r; v->pos += (u64)r;
        }
    }
    return (long)done;
}

struct rf_iov { const void *base; u64 len; };
static int rf_proof_fd = -1;

static long rf_writev_all(int fd, struct rf_iov *v, unsigned c) {
    while (c) {
        long r = rf_sys(SYS_writev, fd, (long)v, (long)c, 0, 0, 0);
        if (r == -4 /* EINTR */) continue;
        if (r < 0) return r;
        if (r == 0) return -5 /* EIO */;
        while (c && (u64)r >= v->len) { r -= (long)v->len; v++; c--; }
        if (c && r) { v->base = (const u8 *)v->base + r; v->len -= (u64)r; }
    }
    return 0;
}

static long rf_proof_write(int fd, const u8 *f, u64 n) {
    if (n < 8UL + RF_PACKED_BYTES + 8UL + RF_SIG_TAIL) return RF_PASS;
    if (rf_le(f) != RF_PACKED_BYTES) return RF_PASS;
    if (rf_sys(SYS_lseek, fd, 0, 1 /* CUR */, 0, 0, 0) != 0) return RF_PASS;
    if (rf_sys(SYS_lseek, fd, 0, 2 /* END */, 0, 0, 0) != 0) {
        rf_sys(SYS_lseek, fd, 0, 0 /* SET */, 0, 0, 0);
        return RF_PASS;
    }

    const u8 *pi = f + 8UL;
    u64 payload_byte = 0;
    if (!rf_stream_end(pi + RF_STREAM_BYTE, RF_PACKED_BYTES - RF_STREAM_BYTE, &payload_byte))
        return RF_PASS;
    if (payload_byte > RF_SHORT_FRONT) return RF_PASS;

    u64 payload_len = 0;
    if (!rf_trace_payload_len(f + 8UL + RF_PACKED_BYTES, n - (8UL + RF_PACKED_BYTES), &payload_len))
        return RF_PASS;
    if (payload_len > RF_OPEN_FRAME) return RF_PASS;

    u64 new_pi_len = payload_byte + payload_len;
    if (new_pi_len < RF_MIN_PACKED || new_pi_len > RF_PACKED_BYTES) return RF_PASS;

    /* Fail-closed verification: every stripped byte in stream pad and payload pad must be zero. */
    for (u64 i = payload_byte; i < RF_SHORT_FRONT; i++)
        if (pi[i] != 0) return RF_PASS;
    for (u64 i = RF_SHORT_FRONT + payload_len; i < RF_PACKED_BYTES; i++)
        if (pi[i] != 0) return RF_PASS;

    u8 hdr[8];
    rf_put(hdr, new_pi_len);
    struct rf_iov iov[4];
    iov[0] = (struct rf_iov){hdr, 8UL};
    iov[1] = (struct rf_iov){pi, payload_byte};
    iov[2] = (struct rf_iov){pi + RF_SHORT_FRONT, payload_len};
    iov[3] = (struct rf_iov){f + 8UL + RF_PACKED_BYTES, n - (8UL + RF_PACKED_BYTES)};
    long r = rf_writev_all(fd, iov, 4);
    return r < 0 ? r : (long)n;
}

static int rf_open(const char *path, int flags, long mode) {
    long fd = rf_sys(SYS_openat, AT_FDCWD_, (long)path, flags, mode, 0, 0);
    if (fd >= 0) {
        int acc = flags & O_ACCMODE_, stale = (int)fd;
        rf_drop((int)fd);
        __atomic_compare_exchange_n(&rf_proof_fd, &stale, -1, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
        if (acc == 0 && rf_named(path, "prev.bin")) rf_prev_open((int)fd);
        else if ((acc == 1 || acc == 2) && rf_named(path, "proof.bin"))
            __atomic_store_n(&rf_proof_fd, (int)fd, __ATOMIC_SEQ_CST);
    }
    return (int)rf_ret(fd);
}

int open(const char *path, int flags, ...) {
    long mode = 0;
    if ((flags & O_CREAT_) || (flags & O_TMPFILE_) == O_TMPFILE_) {
        va_list ap; va_start(ap, flags); mode = va_arg(ap, unsigned); va_end(ap);
    }
    return rf_open(path, flags, mode);
}

int open64(const char *path, int flags, ...) {
    long mode = 0;
    if ((flags & O_CREAT_) || (flags & O_TMPFILE_) == O_TMPFILE_) {
        va_list ap; va_start(ap, flags); mode = va_arg(ap, unsigned); va_end(ap);
    }
    return rf_open(path, flags, mode);
}

long read(int fd, void *b, unsigned long n) {
    struct rf_view *v = rf_find(fd);
    if (v) {
        long r = RF_PASS;
        rf_lock();
        if (v->fd == fd) r = rf_view_read(v, (u8 *)b, n);
        rf_unlock();
        if (r != RF_PASS) return rf_ret(r);
    }
    return rf_ret(rf_sys(SYS_read, fd, (long)b, (long)n, 0, 0, 0));
}

long lseek64(int fd, long off, int whence) {
    struct rf_view *v = rf_find(fd);
    if (v) {
        long r = RF_PASS;
        rf_lock();
        if (v->fd == fd) {
            long st[18], base = whence == 0 ? 0 : whence == 1 ? (long)v->pos : -1;
            if (whence == 2 && rf_sys(SYS_fstat, fd, (long)st, 0, 0, 0, 0) == 0)
                base = st[6] + (long)v->delta;
            if (base < 0 || (off < 0 ? off < -base : off > 0x7fffffffffffffffL - base)) r = -22;
            else { v->pos = (u64)(base + off); r = (long)v->pos; }
        }
        rf_unlock();
        if (r != RF_PASS) return rf_ret(r);
    }
    return rf_ret(rf_sys(SYS_lseek, fd, off, whence, 0, 0, 0));
}

long lseek(int fd, long off, int whence) { return lseek64(fd, off, whence); }

int statx(int dirfd, const char *path, int flags, unsigned mask, void *buf) {
    long r = rf_sys(SYS_statx, dirfd, (long)path, flags, mask, (long)buf, 0);
    if (r == 0 && (flags & AT_EMPTY_PATH_) && (!path || !path[0])) {
        struct rf_view *v = rf_find(dirfd);
        if (v) {
            u64 delta = 0;
            int hit = 0;
            rf_lock();
            if (v->fd == dirfd) {
                delta = v->delta;
                hit = 1;
            }
            rf_unlock();
            if (hit) {
                unsigned got;
                u64 size;
                memcpy(&got, buf, 4);
                memcpy(&size, (u8 *)buf + 40, 8);
                size += delta;
                if (got & STATX_SIZE_) memcpy((u8 *)buf + 40, &size, 8);
            }
        }
    }
    return (int)rf_ret(r);
}

long write(int fd, const void *b, unsigned long n) {
    if (fd >= 0 && fd == __atomic_load_n(&rf_proof_fd, __ATOMIC_RELAXED)) {
        int first = fd;
        if (__atomic_compare_exchange_n(&rf_proof_fd, &first, -1, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) {
            long r = rf_proof_write(fd, (const u8 *)b, n);
            if (r != RF_PASS) return rf_ret(r);
        }
    }
    return rf_ret(rf_sys(SYS_write, fd, (long)b, (long)n, 0, 0, 0));
}

int close(int fd) {
    int mine = fd;
    rf_drop(fd);
    if (fd >= 0) __atomic_compare_exchange_n(&rf_proof_fd, &mine, -1, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
    return (int)rf_ret(rf_sys(SYS_close, fd, 0, 0, 0, 0, 0));
}

#endif /* !RF_UNPAD_UNIT_TEST */
