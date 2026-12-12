/* recursion.fast every-track I/O transcoder (hunt 5).
   The prover tiers read and write the compact proof in their own frame (OLD_F bytes). This file
   overrides glibc's weak `open`, `open64`, `read`, `lseek`, `write` and `close` so that `prev.bin` reads as
   the tiers' frame, and `proof.bin` is written in the submitted frame (NEW_F bytes, the
   escape-coded nonce stream of the Lean verifier `SmallCapsDense.expandFront`). Every other file
   and descriptor passes straight through. No libc call except __errno_location. */
#include <stdarg.h>
#include "conv.h"

extern int *__errno_location(void);

#define SYS_read 0
#define SYS_write 1
#define SYS_close 3
#define SYS_lseek 8
#define SYS_mmap 9
#define SYS_munmap 11
#define SYS_openat 257
#define AT_FDCWD_ (-100)
#define O_WRONLY_ 01
#define O_RDWR_ 02
#define O_CREAT_ 0100
#define O_TRUNC_ 01000
#define O_CLOEXEC_ 02000000
#define O_TMPFILE_ 020200000

static long rf_sys(long n, long a, long b, long c, long d, long e, long f) {
  long r;
  register long r10 __asm__("r10") = d;
  register long r8 __asm__("r8") = e;
  register long r9 __asm__("r9") = f;
  __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                   : "rcx", "r11", "memory");
  return r;
}
static long rf_ret(long r) { if (r < 0 && r > -4096) { *__errno_location() = (int)-r; return -1; } return r; }

static int rf_ends(const char *p, const char *s) {
  int lp = 0, ls = 0;
  while (p[lp]) lp++;
  while (s[ls]) ls++;
  if (lp < ls) return 0;
  for (int i = 0; i < ls; i++) if (p[lp - ls + i] != s[i]) return 0;
  return lp == ls || p[lp - ls - 1] == '/';
}

static u8 *rf_map(u64 n) {
  long r = rf_sys(SYS_mmap, 0, (long)n, 3 /*RW*/, 0x22 /*PRIVATE|ANON*/, -1, 0);
  return (r < 0 && r > -4096) ? 0 : (u8 *)r;
}

static int rf_write_all(int fd, const u8 *b, u64 n) {
  while (n) {
    long r = rf_sys(SYS_write, fd, (long)b, (long)n, 0, 0, 0);
    if (r == -4 /*EINTR*/) continue;
    if (r <= 0) return -1;
    b += r; n -= (u64)r;
  }
  return 0;
}

/* prev.bin: the descriptor of the real file is kept; its first 8 + NEW_F bytes are served from
   the expanded header below (8 + OLD_F bytes), the rest of the file (the trace and signature) is
   read in place with pread at the shifted offset. */
#define SYS_pread64 17
static int rf_vfd = -1;
static u64 rf_vpos = 0, rf_vsize = 0;
static u8 rf_vhead[8 + OLD_F];
static u8 rf_vin[8 + NEW_F];

static int rf_open_prev(long fd) {
  long size = rf_sys(SYS_lseek, fd, 0, 2 /*END*/, 0, 0, 0);
  if (size < 8 + NEW_F || rf_sys(SYS_lseek, fd, 0, 0, 0, 0, 0) != 0) return -1;
  u64 got = 0;
  while (got < 8 + NEW_F) {
    long r = rf_sys(SYS_pread64, fd, (long)(rf_vin + got), (long)(8 + NEW_F - got), (long)got, 0, 0);
    if (r == -4) continue;
    if (r <= 0) return -1;
    got += (u64)r;
  }
  if (rf_rd_le(rf_vin, 8) != NEW_F || rf_new_to_old(rf_vin + 8, rf_vhead + 8)) return -1;
  rf_wr_le(rf_vhead, 8, OLD_F);
  rf_vfd = (int)fd; rf_vpos = 0; rf_vsize = (u64)size - NEW_F + OLD_F;
  return 0;
}

static long rf_vread(void *b, u64 n) {
  u8 *d = (u8 *)b;
  u64 done = 0;
  if (rf_vpos < 8 + OLD_F) {
    u64 k = 8 + OLD_F - rf_vpos;
    if (k > n) k = n;
    for (u64 i = 0; i < k; i++) d[i] = rf_vhead[rf_vpos + i];
    rf_vpos += k; done = k;
  }
  if (done < n && rf_vpos >= 8 + OLD_F) {
    long r;
    do r = rf_sys(SYS_pread64, rf_vfd, (long)(d + done), (long)(n - done),
                  (long)(rf_vpos - OLD_F + NEW_F), 0, 0);
    while (r == -4);
    if (r < 0) return done ? (long)done : r;
    rf_vpos += (u64)r; done += (u64)r;
  }
  return (long)done;
}

/* proof.bin: collected until its proof field is complete, then transcoded. */
static int rf_proof_fd = -1;
static int rf_proof_done = 0;
static u8 *rf_buf = 0;
static u64 rf_len = 0, rf_cap = 0;

static void rf_say(const char *m) {
  int n = 0;
  while (m[n]) n++;
  rf_sys(SYS_write, 2, (long)m, n, 0, 0, 0);
}

/* 0: nothing to do yet or written; -1: the proof cannot be written in the submitted frame. */
static int rf_flush(int force) {
  if (rf_proof_done) return 0;
  if (rf_len >= 8) {
    u64 pl = rf_rd_le(rf_buf, 8);
    if (pl == OLD_F && rf_len >= 8 + OLD_F) {
      static u8 nf[NEW_F + 8];
      rf_proof_done = 1;
      int r = rf_old_to_new(rf_buf + 8, nf + 8);
      if (r) {
        rf_say(r == -2 ? "iowrap: proof.bin: a repeated front word differs from its first copy\n"
               : r == -3 ? "iowrap: proof.bin: a coded field exceeds its code\n"
               : "iowrap: proof.bin: the coded stream exceeds its budget\n");
        return -1;
      }
      rf_wr_le(nf, 8, NEW_F);
      if (rf_write_all(rf_proof_fd, nf, 8 + NEW_F)) return -1;
      return rf_write_all(rf_proof_fd, rf_buf + 8 + OLD_F, rf_len - 8 - OLD_F);
    }
    if (pl != OLD_F) force = 1;
  }
  if (force) {
    rf_proof_done = 1;
    if (rf_len >= 8 && rf_rd_le(rf_buf, 8) == OLD_F) { rf_say("iowrap: proof.bin: incomplete proof field\n"); return -1; }
    return rf_write_all(rf_proof_fd, rf_buf, rf_len);
  }
  return 0;
}

static int rf_open(const char *path, int flags, long mode) {
  long fd = rf_sys(SYS_openat, AT_FDCWD_, (long)path, flags, mode, 0, 0);
  if (fd >= 0 && rf_ends(path, "prev.bin") && !(flags & (O_WRONLY_ | O_RDWR_)) && rf_open_prev(fd))
    rf_say("iowrap: prev.bin: not a proof in the submitted frame; read unchanged\n");
  if (fd >= 0 && rf_ends(path, "proof.bin") && (flags & (O_WRONLY_ | O_RDWR_))) {
    rf_proof_fd = (int)fd; rf_proof_done = 0; rf_len = 0;
  }
  return (int)rf_ret(fd);
}

int open(const char *path, int flags, ...) {
  long mode = 0;
  if ((flags & O_CREAT_) || (flags & O_TMPFILE_) == O_TMPFILE_) {
    va_list ap; va_start(ap, flags); mode = va_arg(ap, int); va_end(ap);
  }
  return rf_open(path, flags, mode);
}

int open64(const char *path, int flags, ...) {
  long mode = 0;
  if ((flags & O_CREAT_) || (flags & O_TMPFILE_) == O_TMPFILE_) {
    va_list ap; va_start(ap, flags); mode = va_arg(ap, int); va_end(ap);
  }
  return rf_open(path, flags, mode);
}

long write(int fd, const void *b, unsigned long n) {
  if (fd >= 0 && fd == rf_proof_fd && !rf_proof_done && rf_len == 0 && n >= 8 + OLD_F &&
      rf_rd_le((const u8 *)b, 8) == OLD_F) {
    /* the whole proof field in one call: transcode it from the caller's buffer */
    static u8 nf[NEW_F + 8];
    const u8 *s = (const u8 *)b;
    rf_proof_done = 1;
    int r = rf_old_to_new(s + 8, nf + 8);
    if (r) {
      rf_say(r == -2 ? "iowrap: proof.bin: a repeated front word differs from its first copy\n"
             : r == -3 ? "iowrap: proof.bin: a coded field exceeds its code\n"
             : "iowrap: proof.bin: the coded stream exceeds its budget\n");
      return rf_ret(-5);
    }
    rf_wr_le(nf, 8, NEW_F);
    if (rf_write_all(fd, nf, 8 + NEW_F) || rf_write_all(fd, s + 8 + OLD_F, n - 8 - OLD_F)) return rf_ret(-5);
    return (long)n;
  }
  if (fd >= 0 && fd == rf_proof_fd && !rf_proof_done) {
    if (rf_len + n > rf_cap) {
      u64 nc = (rf_len + n) * 2 + (1UL << 20);
      u8 *nb = rf_map(nc);
      if (!nb) return rf_ret(-12);
      for (u64 i = 0; i < rf_len; i++) nb[i] = rf_buf[i];
      if (rf_buf) rf_sys(SYS_munmap, (long)rf_buf, (long)rf_cap, 0, 0, 0, 0);
      rf_buf = nb; rf_cap = nc;
    }
    const u8 *s = (const u8 *)b;
    for (u64 i = 0; i < n; i++) rf_buf[rf_len + i] = s[i];
    rf_len += n;
    if (rf_flush(0)) return rf_ret(-5);
    return (long)n;
  }
  return rf_ret(rf_sys(SYS_write, fd, (long)b, (long)n, 0, 0, 0));
}

long read(int fd, void *b, unsigned long n) {
  if (fd >= 0 && fd == rf_vfd) return rf_ret(rf_vread(b, n));
  return rf_ret(rf_sys(SYS_read, fd, (long)b, (long)n, 0, 0, 0));
}

long lseek64(int fd, long off, int whence) {
  if (fd >= 0 && fd == rf_vfd) {
    long base = whence == 0 ? 0 : whence == 1 ? (long)rf_vpos : whence == 2 ? (long)rf_vsize : -1;
    if (base < 0 || base + off < 0) return rf_ret(-22);
    rf_vpos = (u64)(base + off);
    return (long)rf_vpos;
  }
  return rf_ret(rf_sys(SYS_lseek, fd, off, whence, 0, 0, 0));
}

long lseek(int fd, long off, int whence) { return lseek64(fd, off, whence); }

int close(int fd) {
  if (fd >= 0 && fd == rf_vfd) rf_vfd = -1;
  if (fd >= 0 && fd == rf_proof_fd) {
    int bad = rf_flush(1);
    rf_proof_fd = -1;
    if (bad) { rf_sys(SYS_close, fd, 0, 0, 0, 0, 0); return (int)rf_ret(-5); }
  }
  return (int)rf_ret(rf_sys(SYS_close, fd, 0, 0, 0, 0, 0));
}
