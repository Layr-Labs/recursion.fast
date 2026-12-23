/* recursion.fast every-track I/O transport (Y4), linked into the prover as prover/iowrap.s.

   The prover tiers pack and expand the compact proof in their own layout, W (151,288 bytes). This
   file overrides glibc's weak `open`, `open64`, `read`, `lseek`, `lseek64`, `write`, `close` and
   its `statx` in the static link so that the two proof files of a request hold the shorter Y4
   layout (150,112 bytes, y4conv.h) while the tiers keep reading and writing W:

     prev.bin  opened read-only: if the file starts with the Y4 proof length, the descriptor reads
               (and seeks, and reports its size through statx) as the W file it stands for. The
               file is checked and expanded at the first read: in the caller's buffer when that
               read takes the whole beginning at once, as the tiers do, and through a static image
               otherwise. The beginning is what the expansion reads, RF_Y_PREFIX bytes: with the
               tail rounds' sources at the end of the trace, all of a file but its last 4,816
               bytes. The tiers ask for the whole file in one read (its size from statx), which is
               more. A file that turns out not to be a Y4 file is read as it is.
     proof.bin opened for writing: if the first `write` to it carries exactly one whole signed proof
               in the W layout, at the start of an empty file, the Y4 file is written instead and
               the caller's count is returned.

   Everything else passes through byte for byte: other names, other descriptors, a prev.bin that is
   not a Y4 file, a proof.bin that is not written as one whole W file (the answer-tape proof), and
   every later write. The tiers were observed (strace) to read prev.bin with `statx` and `read`
   after an `open`, and to write proof.bin with one `write`; nothing here depends on `close` being
   called.

   Raw system calls; from libc only memcpy/memmove/memset/memcmp/strlen and __errno_location. Static
   buffers only, no allocation. Other descriptors cost a few comparisons per call. The few shared
   words are read atomically and changed under a spin lock, so the calls are safe from any thread
   and before `go`. */
#include <stdarg.h>
#include "y4conv.h"

extern int *__errno_location(void);

#define SYS_read 0
#define SYS_write 1
#define SYS_close 3
#define SYS_fstat 5
#define SYS_lseek 8
#define SYS_pread64 17
#define SYS_writev 20
#define SYS_sched_yield 24
#define SYS_openat 257
#define SYS_statx 332
#define AT_FDCWD_ (-100)
#define AT_EMPTY_PATH_ 0x1000
#define STATX_SIZE_ 0x200
#define O_ACCMODE_ 03
#define O_CREAT_ 0100
#define O_TMPFILE_ 020200000
#define RF_PASS (-4096)

static long rf_sys(long n, long a, long b, long c, long d, long e, long f) {
  long r;
  register long r10 __asm__("r10") = d;
  register long r8 __asm__("r8") = e;
  register long r9 __asm__("r9") = f;
  __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                   : "rcx", "r11", "memory");
  return r;
}
static long rf_ret(long r) {
  if (r < 0 && r > -4096) { *__errno_location() = (int)-r; return -1; }
  return r;
}

static void rf_say(const char *m) {
  unsigned long n = 0;
  while (m[n]) n++;
  rf_sys(SYS_write, 2, (long)m, (long)n, 0, 0, 0);
}

/* `p` names the file `s`: it is `s`, or ends in `/s`. */
static int rf_named(const char *p, const char *s) {
  unsigned long lp = 0, ls = 0;
  while (p[lp]) lp++;
  while (s[ls]) ls++;
  if (lp < ls || memcmp(p + lp - ls, s, ls)) return 0;
  return lp == ls || p[lp - ls - 1] == '/';
}

static int rf_lk;
static void rf_lock(void) {
  unsigned spins = 0;
  while (__atomic_exchange_n(&rf_lk, 1, __ATOMIC_ACQUIRE)) {
    if (++spins & 63) __builtin_ia32_pause();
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

/* prev.bin: a descriptor whose file starts with the Y4 proof length reads as the W file. Byte p of
   the W file, from RF_HEAD on, is byte p - RF_DELTA of the file, read in place with pread; the
   first RF_HEAD bytes are expanded from the file's first RF_Y_PREFIX bytes (y4conv.h), which reach
   far into the trace (the expansion reads derived words there); RF_IMG is that prefix as it lies
   in a buffer for the expansion in place, and the least a read must ask for to be served in the
   caller's buffer. `pos` is the
   position in the W file; the kernel's own file position of the descriptor stays 0. `img`: the
   slot's `rf_img` holds the expanded beginning (only a caller that does not read the beginning in
   one piece needs it). A slot is free when its `fd` is -1; `fd` is read without the lock to find a
   slot, and everything else is read and changed under it. */
#define RF_SLOTS 4
#define RF_HEAD (8 + RF_W_F)
#define RF_IMG (RF_DELTA + RF_Y_PREFIX)
struct rf_view { int fd, img; u64 pos; };
static struct rf_view rf_view[RF_SLOTS] = {{-1, 0, 0}, {-1, 0, 0}, {-1, 0, 0}, {-1, 0, 0}};
static u8 rf_img[RF_SLOTS][RF_IMG];

static struct rf_view *rf_find(int fd) {
  if (fd < 0) return 0;
  for (int i = 0; i < RF_SLOTS; i++)
    if (__atomic_load_n(&rf_view[i].fd, __ATOMIC_RELAXED) == fd) return &rf_view[i];
  return 0;
}

/* Forget the view of `fd`, if it has one. */
static void rf_drop(int fd) {
  struct rf_view *v = rf_find(fd);
  if (!v) return;
  rf_lock();
  if (v->fd == fd) __atomic_store_n(&v->fd, -1, __ATOMIC_RELAXED);
  rf_unlock();
}

/* Start-up (the first open, long before `go`): take here the page faults of what a request may
   touch later, the tables and the image of slot 0, so that the timed part takes none for them.
   The tiers' own reading needs no image (rf_view_read expands in their buffer); the image serves
   a caller that reads prev.bin in pieces. */
static int rf_warm;
static void rf_warm_up(void) {
  unsigned s = 0;
  rf_lock();
  if (!rf_warm) {
    for (unsigned k = 0; k < RF_NDER; k++) s += rf_der[k].src;
    for (unsigned k = 0; k < RF_NRUN; k++) s += rf_run[k].n;
    for (unsigned k = 0; k < RF_NZERO; k++) s += rf_zero[k].n;
    for (unsigned k = 0; k < RF_NMV; k++) s += rf_mv[k].len;
    __asm__ volatile("" : : "r"(s));
    for (u64 i = 0; i < RF_IMG; i += 4096) rf_img[0][i] = 0;
    __atomic_store_n(&rf_warm, 1, __ATOMIC_RELAXED);
  }
  rf_unlock();
}

static void rf_prev_open(int fd) {
  u8 head[8];
  int full = 1;
  if (rf_pread_all(fd, head, 8, 0) || rf_le(head) != RF_Y_F) return;   /* not Y4: read unchanged */
  rf_lock();
  for (int i = 0; i < RF_SLOTS; i++)
    if (rf_view[i].fd < 0) {
      rf_view[i].img = 0; rf_view[i].pos = 0;
      __atomic_store_n(&rf_view[i].fd, fd, __ATOMIC_RELAXED);
      full = 0;
      break;
    }
  rf_unlock();
  if (full) rf_say("iowrap: prev.bin: more than 4 Y4 files open at once; read unchanged\n");
}

/* The file of the view `v` is not a Y4 file after all (under the lock): the view is dropped and
   the descriptor continues as the file itself, at the same position. */
static long rf_view_fail(struct rf_view *v) {
  int fd = v->fd;
  __atomic_store_n(&v->fd, -1, __ATOMIC_RELAXED);
  if (v->pos) rf_sys(SYS_lseek, fd, (long)v->pos, 0 /* SET */, 0, 0, 0);
  rf_say("iowrap: prev.bin: the Y4 proof length, but not a Y4 file; read unchanged\n");
  return RF_PASS;
}

/* Read from the view `v` (under the lock): the bytes, a negative error with nothing read, or
   RF_PASS when the view was dropped. Like the kernel's read it may return fewer bytes than asked:
   at most one pread follows the expanded beginning. */
static long rf_view_read(struct rf_view *v, u8 *b, u64 n) {
  u64 done = 0;
  long r;
  if (v->pos < RF_HEAD) {
    if (!v->img && v->pos == 0 && n >= RF_IMG) {
      /* the whole beginning in one read: the file's bytes go RF_DELTA bytes into the caller's
         buffer, where all but the stored words and the stream already are in place */
      do r = rf_sys(SYS_pread64, v->fd, (long)(b + RF_DELTA), (long)(n - RF_DELTA), 0, 0, 0);
      while (r == -4 /* EINTR */);
      if (r < 0) return r;
      if (r >= (long)RF_Y_PREFIX) {
        if (rf_y_check(b + RF_DELTA, RF_Y_PREFIX, 0)) return rf_view_fail(v);
        rf_y_expand(b);
        v->pos = RF_DELTA + (u64)r;
        return (long)v->pos;
      }
      /* fewer bytes than the beginning: a short file, or a short read; the image below decides */
    }
    u8 *im = rf_img[v - rf_view];
    if (!v->img) {
      if (rf_pread_all(v->fd, im + RF_DELTA, RF_Y_PREFIX, 0) || rf_y_check(im + RF_DELTA, RF_Y_PREFIX, 0))
        return rf_view_fail(v);
      rf_y_expand(im);
      v->img = 1;
    }
    done = RF_HEAD - v->pos < n ? RF_HEAD - v->pos : n;
    memcpy(b, im + v->pos, done);
    v->pos += done;
    if (done == n) return (long)done;
  }
  do r = rf_sys(SYS_pread64, v->fd, (long)(b + done), (long)(n - done), (long)(v->pos - RF_DELTA), 0, 0);
  while (r == -4 /* EINTR */);
  if (r < 0) return done ? (long)done : r;
  v->pos += (u64)r;
  return (long)(done + (u64)r);
}

/* proof.bin: the descriptor whose first write is looked at; -1 for none. */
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

/* The first write to proof.bin. RF_PASS: the caller's bytes are to be written as they are. */
static long rf_proof_write(int fd, const u8 *b, u64 n) {
  int c = rf_w_check(b, n);
  if (c > 0) return RF_PASS;            /* not the W layout (the answer-tape proof): nothing to say */
  if (c == 0 && rf_sys(SYS_lseek, fd, 0, 1 /* CUR */, 0, 0, 0) != 0) c = -5;
  if (c == 0 && rf_sys(SYS_lseek, fd, 0, 2 /* END */, 0, 0, 0) != 0) {
    rf_sys(SYS_lseek, fd, 0, 0 /* SET */, 0, 0, 0);
    c = -5;
  }
  if (c < 0) {
    rf_say(c == -1 ? "iowrap: proof.bin: the W proof length, but the write is not one whole W file; written unchanged\n"
           : c == -2 ? "iowrap: proof.bin: the last 8 stream bytes are not zero; written unchanged (W)\n"
           : c == -3 ? "iowrap: proof.bin: a derived word differs from its trace bytes; written unchanged (W)\n"
           : c == -6 ? "iowrap: proof.bin: a lane value outside the digest is not zero; written unchanged (W)\n"
           : "iowrap: proof.bin: not at the start of an empty file; written unchanged (W)\n");
    return RF_PASS;
  }
  u8 hdr[8];
  struct rf_iov v[RF_NIOV];
  long r = rf_writev_all(fd, v, rf_w_to_y_iov(b, n, hdr, v));
  return r < 0 ? r : (long)n;
}

static int rf_open(const char *path, int flags, long mode) {
  if (!__atomic_load_n(&rf_warm, __ATOMIC_RELAXED)) rf_warm_up();
  long fd = rf_sys(SYS_openat, AT_FDCWD_, (long)path, flags, mode, 0, 0);
  if (fd >= 0) {
    int acc = flags & O_ACCMODE_, stale = (int)fd;
    rf_drop((int)fd);                   /* a number the kernel hands out anew has no view */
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
      long st[18], base = whence == 0 ? 0 : whence == 1 ? (long)v->pos : -1;   /* st: a struct stat */
      if (whence == 2 && rf_sys(SYS_fstat, fd, (long)st, 0, 0, 0, 0) == 0) base = st[6] + RF_DELTA;
      if (base < 0 || (off < 0 ? off < -base : off > 0x7fffffffffffffffL - base)) r = -22 /* EINVAL */;
      else { v->pos = (u64)(base + off); r = (long)v->pos; }
    }
    rf_unlock();
    if (r != RF_PASS) return rf_ret(r);
  }
  return rf_ret(rf_sys(SYS_lseek, fd, off, whence, 0, 0, 0));
}

long lseek(int fd, long off, int whence) { return lseek64(fd, off, whence); }

/* The size of a descriptor that reads as the W file is the W file's (the tiers size their read by
   it). `buf` is a struct statx: stx_mask at 0, stx_size at 40. */
int statx(int dirfd, const char *path, int flags, unsigned mask, void *buf) {
  long r = rf_sys(SYS_statx, dirfd, (long)path, flags, mask, (long)buf, 0);
  if (r == 0 && (flags & AT_EMPTY_PATH_) && (!path || !path[0]) && rf_find(dirfd)) {
    unsigned got;
    u64 size;
    memcpy(&got, buf, 4);
    memcpy(&size, (u8 *)buf + 40, 8);
    size += RF_DELTA;
    if (got & STATX_SIZE_) memcpy((u8 *)buf + 40, &size, 8);
  }
  return (int)rf_ret(r);
}

long write(int fd, const void *b, unsigned long n) {
  if (fd >= 0 && fd == __atomic_load_n(&rf_proof_fd, __ATOMIC_RELAXED)) {
    int first = fd;                     /* only the first write to it is looked at */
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
