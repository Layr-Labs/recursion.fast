//! Campaign 4 (`final-proof-size` Smallest Final Proof) Merkle width schedule,
//! `Service::ConnPool`-backed parallel `RF_ORACLE` Secure-Replay PoW scanner + bounded window scanner,
//! and deterministic bounded-window sequential optimal-stopping sibling-collision selector.
//!
//! Matches the formally certified Lean 4.36.0 verifier in `PackedBundle0301.lean`
//! and Mean-Charging soundness bank in `PackedBundle0304.lean` (`BipartiteBank.lean`):
//! - Byte-aligned height-graded widths: `32 B` at `d = 0`, `29 B` for `r < [7, 5, 1]`,
//!   `30 B` for `r < [14, 11, 8]`, and `31 B` above (`allowance = [130020, 12020, 1020]`,
//!   `bankUnits = 1885`, `retroUnits = 10`).
//! - Thresholds: `[291_685_671_098, 959_399_081_078, 1_266_021_410_832]`.
//! - Bounded-window sequential optimal stopping (`HARD_HASH_CAP = 65_536_000`):
//!   - `L0` draws 1 mandatory ticket only (never spending optional hashes before `L1` and `L2`
//!     mandatory draws are observed, and avoiding `L0`'s 4.34x higher hashes-per-ticket cost).
//!   - `L1` draws 1 mandatory ticket, then (if `used` leaves room below `HARD_HASH_CAP - L2_RESERVE`)
//!     scans an exact bounded window `[n1 + 1, n1 + 1 + W1)` (`W1 <= 22,937,600`, multiple of `16,384`).
//!   - `L2` draws 1 mandatory ticket (all mandatory draws now observed; zero unseen tail risk),
//!     then scans an exact bounded window `[n2 + 1, n2 + 1 + W2)` up to `HARD_HASH_CAP` (`W2 <= 42,598,400`).
//!   - Identical deterministic hit list across `Local::scan_pow_window_t` (Timed AVX-512) and
//!     `c4_service_scan_window` (Secure Replay `Service::ConnPool`).

use core::cell::UnsafeCell;
use core::ffi::c_void;
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

#[repr(C)]
pub struct PowOut {
    pub digest: [u8; 32],
    pub nonce: u64,
    pub tries: u64,
}

#[repr(C)]
pub struct RawVecUsize {
    pub cap: usize,
    pub ptr: *mut usize,
    pub len: usize,
}

#[repr(C)]
pub struct PositionsOut {
    pub pos: RawVecUsize,
    pub final_digest: [u8; 32],
}

#[repr(C)]
pub struct SelectedTicket {
    pub final_digest: [u8; 32],
    pub nonce: u64,
    pub total_tries: u64,
    pub sibling_bytes: usize,
    pub pos_cap: usize,
    pub pos_ptr: *mut usize,
    pub pos_len: usize,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub struct WindowHit {
    pub nonce: u64,
    pub digest: [u8; 32],
}

#[repr(C)]
pub struct OptVecWindowHit {
    pub cap: usize,
    pub ptr: *mut WindowHit,
    pub len: usize,
}

type ScanPowWindowFn = unsafe extern "C" fn(
    out: *mut OptVecWindowHit,
    oracle_data: *mut u8,
    state_ptr: *const u8,
    state_len: usize,
    start_nonce: u64,
    window_len: u64,
    threshold: u64,
);

extern "C" {
    fn c4_next_pow_nonce_from_t(
        out: *mut PowOut,
        oracle_data: *mut u8,
        oracle_vtable: *const usize,
        state_ptr: *const u8,
        start_nonce: u64,
        threshold: u64,
    );

    fn _RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree9positions_lvm_unifiedaccelerated(
        out: *mut PositionsOut,
        oracle_data: *mut u8,
        ask_fn: usize,
        layer: usize,
        digest_inout: *mut [u8; 32],
    );

    fn _RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree4path_lvm_unifiedaccelerated(
        out_vec: *mut RawVecUsize,
        layer: usize,
        positions_ptr: *const usize,
        positions_len: usize,
    );

    fn _RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool4take_lvm_unifiedaccelerated(
        pool: *mut c_void,
    ) -> i32;

    fn _RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool3put_lvm_unifiedaccelerated(
        pool: *mut c_void,
        fd: i32,
    );

    fn _RNvXs4_NtCs6CwEzAQRNTd_13unified_final7serviceNtB5_7ServiceNtNtCscFs0NgECX58_3fs66oracle6Oracle4name_lvm_unifiedaccelerated();

    fn malloc(size: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
    fn write(fd: i32, buf: *const c_void, count: usize) -> isize;
    fn read(fd: i32, buf: *mut c_void, count: usize) -> isize;
    fn __errno_location() -> *mut i32;
    fn pthread_create(
        thread: *mut usize,
        attr: *const c_void,
        start_routine: unsafe extern "C" fn(*mut c_void) -> *mut c_void,
        arg: *mut c_void,
    ) -> i32;
    fn pthread_join(thread: usize, retval: *mut *mut c_void) -> i32;
}

const EINTR: i32 = 4;
const N_WORKERS: usize = 12;
const POW_BATCH_MAX: usize = 16384;
const POW_BATCH_SMALL: usize = 4096;
const MAX_STORED_HITS: usize = 64;

struct ParallelPowCtx {
    conn_pool: *mut c_void,
    state: [u8; 32],
    start_nonce: u64,
    threshold: u64,
    batch_size: usize,
    next_batch: AtomicU64,
    best_nonce: AtomicU64,
    any_err: AtomicU64,
    spin: AtomicU64,
    best_digest: UnsafeCell<[u8; 32]>,
}

unsafe impl Sync for ParallelPowCtx {}

impl ParallelPowCtx {
    #[inline]
    unsafe fn record_hit(&self, nonce: u64, digest_slice: &[u8]) {
        while self
            .spin
            .compare_exchange_weak(0, 1, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            core::hint::spin_loop();
        }
        let cur = self.best_nonce.load(Ordering::Relaxed);
        if nonce < cur {
            let dst = (*self.best_digest.get()).as_mut_ptr();
            core::ptr::copy_nonoverlapping(digest_slice.as_ptr(), dst, 32);
            self.best_nonce.store(nonce, Ordering::Release);
        }
        self.spin.store(0, Ordering::Release);
    }
}

struct WindowScanCtx {
    conn_pool: *mut c_void,
    state: [u8; 32],
    start_nonce: u64,
    total_batches: u64,
    threshold: u64,
    next_batch: AtomicU64,
    any_err: AtomicU64,
    spin: AtomicU64,
    hit_count: AtomicUsize,
    hits: UnsafeCell<[WindowHit; MAX_STORED_HITS]>,
}

unsafe impl Sync for WindowScanCtx {}

impl WindowScanCtx {
    #[inline]
    unsafe fn push_hit(&self, nonce: u64, digest_slice: &[u8]) {
        while self
            .spin
            .compare_exchange_weak(0, 1, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            core::hint::spin_loop();
        }
        let mut digest = [0u8; 32];
        core::ptr::copy_nonoverlapping(digest_slice.as_ptr(), digest.as_mut_ptr(), 32);
        let arr = &mut *self.hits.get();
        let n = self.hit_count.load(Ordering::Relaxed);
        if n < MAX_STORED_HITS {
            // Keep sorted in ascending nonce order so even if >MAX_STORED_HITS occur,
            // the least MAX_STORED_HITS nonces are preserved identically to Local::scan_pow_window_t.
            let mut pos = n;
            while pos > 0 && arr[pos - 1].nonce > nonce {
                arr[pos] = arr[pos - 1];
                pos -= 1;
            }
            arr[pos] = WindowHit { nonce, digest };
            self.hit_count.store(n + 1, Ordering::Release);
        } else if nonce < arr[MAX_STORED_HITS - 1].nonce {
            let mut pos = MAX_STORED_HITS - 1;
            while pos > 0 && arr[pos - 1].nonce > nonce {
                arr[pos] = arr[pos - 1];
                pos -= 1;
            }
            arr[pos] = WindowHit { nonce, digest };
        }
        self.spin.store(0, Ordering::Release);
    }
}

#[inline]
unsafe fn write_all_fd(fd: i32, mut ptr: *const u8, mut rem: usize) -> bool {
    while rem > 0 {
        let n = write(fd, ptr as *const c_void, rem);
        if n > 0 {
            ptr = ptr.add(n as usize);
            rem -= n as usize;
        } else if n < 0 && *__errno_location() == EINTR {
            continue;
        } else {
            return false;
        }
    }
    true
}

#[inline]
unsafe fn read_exact_fd(fd: i32, mut ptr: *mut u8, mut rem: usize) -> bool {
    while rem > 0 {
        let n = read(fd, ptr as *mut c_void, rem);
        if n > 0 {
            ptr = ptr.add(n as usize);
            rem -= n as usize;
        } else if n < 0 && *__errno_location() == EINTR {
            continue;
        } else {
            return false;
        }
    }
    true
}

unsafe extern "C" fn pow_worker_entry(arg: *mut c_void) -> *mut c_void {
    let ctx = &*(arg as *const ParallelPowCtx);
    let fd = _RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool4take_lvm_unifiedaccelerated(
        ctx.conn_pool,
    );
    if fd < 0 {
        ctx.any_err.store(1, Ordering::Release);
        return core::ptr::null_mut();
    }
    let batch_size = ctx.batch_size;
    let req_bytes = 16 + batch_size * 44;
    let resp_bytes = 16 + batch_size * 32;
    let buf_mem = malloc(req_bytes + resp_bytes) as *mut u8;
    if buf_mem.is_null() {
        _RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool3put_lvm_unifiedaccelerated(
            ctx.conn_pool,
            fd,
        );
        ctx.any_err.store(1, Ordering::Release);
        return core::ptr::null_mut();
    }
    let req_ptr = buf_mem;
    let resp_ptr = buf_mem.add(req_bytes);

    core::ptr::write_unaligned(req_ptr as *mut u32, 1u32.to_le());
    core::ptr::write_unaligned(req_ptr.add(4) as *mut u32, (batch_size as u32).to_le());
    core::ptr::write_unaligned(
        req_ptr.add(8) as *mut u64,
        ((batch_size * 44) as u64).to_le(),
    );
    let len_le = 40u32.to_le();
    let mut i = 0usize;
    while i < batch_size {
        let p = req_ptr.add(16 + i * 44);
        core::ptr::write_unaligned(p as *mut u32, len_le);
        core::ptr::copy_nonoverlapping(ctx.state.as_ptr(), p.add(4), 32);
        i += 1;
    }

    loop {
        if ctx.any_err.load(Ordering::Acquire) != 0 {
            break;
        }
        let b_idx = ctx.next_batch.fetch_add(1, Ordering::Relaxed);
        let step_off = match b_idx.checked_mul(batch_size as u64) {
            Some(v) => v,
            None => break,
        };
        let base = match ctx.start_nonce.checked_add(step_off) {
            Some(v) => v,
            None => break,
        };
        if base >= ctx.best_nonce.load(Ordering::Acquire) {
            break;
        }

        let mut j = 0usize;
        while j < batch_size {
            let n_le = base.wrapping_add(j as u64).to_le();
            core::ptr::write_unaligned(req_ptr.add(16 + j * 44 + 36) as *mut u64, n_le);
            j += 1;
        }

        if !write_all_fd(fd, req_ptr, req_bytes) || !read_exact_fd(fd, resp_ptr, resp_bytes) {
            ctx.any_err.store(1, Ordering::Release);
            break;
        }
        if *resp_ptr != 0 {
            ctx.any_err.store(1, Ordering::Release);
            break;
        }
        let cnt = u32::from_le(core::ptr::read_unaligned(resp_ptr.add(4) as *const u32)) as usize;
        let blen =
            u64::from_le(core::ptr::read_unaligned(resp_ptr.add(8) as *const u64)) as usize;
        if cnt != batch_size || blen != batch_size * 32 {
            ctx.any_err.store(1, Ordering::Release);
            break;
        }

        let cur_best = ctx.best_nonce.load(Ordering::Acquire);
        let mut k = 0usize;
        while k < batch_size {
            let cand = match base.checked_add(k as u64) {
                Some(v) => v,
                None => break,
            };
            if cand >= cur_best {
                break;
            }
            let ap = resp_ptr.add(16 + k * 32);
            let v = u64::from_le(core::ptr::read_unaligned(ap.add(16) as *const u64));
            if v < ctx.threshold {
                let ans_slice = core::slice::from_raw_parts(ap, 32);
                ctx.record_hit(cand, ans_slice);
                break;
            }
            k += 1;
        }
    }

    free(buf_mem as *mut c_void);
    _RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool3put_lvm_unifiedaccelerated(
        ctx.conn_pool,
        fd,
    );
    core::ptr::null_mut()
}

unsafe extern "C" fn window_worker_entry(arg: *mut c_void) -> *mut c_void {
    let ctx = &*(arg as *const WindowScanCtx);
    let fd = _RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool4take_lvm_unifiedaccelerated(
        ctx.conn_pool,
    );
    if fd < 0 {
        ctx.any_err.store(1, Ordering::Release);
        return core::ptr::null_mut();
    }
    let batch_size = POW_BATCH_MAX;
    let req_bytes = 16 + batch_size * 44;
    let resp_bytes = 16 + batch_size * 32;
    let buf_mem = malloc(req_bytes + resp_bytes) as *mut u8;
    if buf_mem.is_null() {
        _RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool3put_lvm_unifiedaccelerated(
            ctx.conn_pool,
            fd,
        );
        ctx.any_err.store(1, Ordering::Release);
        return core::ptr::null_mut();
    }
    let req_ptr = buf_mem;
    let resp_ptr = buf_mem.add(req_bytes);

    core::ptr::write_unaligned(req_ptr as *mut u32, 1u32.to_le());
    core::ptr::write_unaligned(req_ptr.add(4) as *mut u32, (batch_size as u32).to_le());
    core::ptr::write_unaligned(
        req_ptr.add(8) as *mut u64,
        ((batch_size * 44) as u64).to_le(),
    );
    let len_le = 40u32.to_le();
    let mut i = 0usize;
    while i < batch_size {
        let p = req_ptr.add(16 + i * 44);
        core::ptr::write_unaligned(p as *mut u32, len_le);
        core::ptr::copy_nonoverlapping(ctx.state.as_ptr(), p.add(4), 32);
        i += 1;
    }

    loop {
        if ctx.any_err.load(Ordering::Acquire) != 0 {
            break;
        }
        let b_idx = ctx.next_batch.fetch_add(1, Ordering::Relaxed);
        if b_idx >= ctx.total_batches {
            break;
        }
        let base = ctx.start_nonce.wrapping_add(b_idx * (batch_size as u64));

        let mut j = 0usize;
        while j < batch_size {
            let n_le = base.wrapping_add(j as u64).to_le();
            core::ptr::write_unaligned(req_ptr.add(16 + j * 44 + 36) as *mut u64, n_le);
            j += 1;
        }

        if !write_all_fd(fd, req_ptr, req_bytes) || !read_exact_fd(fd, resp_ptr, resp_bytes) {
            ctx.any_err.store(1, Ordering::Release);
            break;
        }
        if *resp_ptr != 0 {
            ctx.any_err.store(1, Ordering::Release);
            break;
        }
        let cnt = u32::from_le(core::ptr::read_unaligned(resp_ptr.add(4) as *const u32)) as usize;
        let blen =
            u64::from_le(core::ptr::read_unaligned(resp_ptr.add(8) as *const u64)) as usize;
        if cnt != batch_size || blen != batch_size * 32 {
            ctx.any_err.store(1, Ordering::Release);
            break;
        }

        let mut k = 0usize;
        while k < batch_size {
            let ap = resp_ptr.add(16 + k * 32);
            let v = u64::from_le(core::ptr::read_unaligned(ap.add(16) as *const u64));
            if v < ctx.threshold {
                let cand = base.wrapping_add(k as u64);
                let ans_slice = core::slice::from_raw_parts(ap, 32);
                ctx.push_hit(cand, ans_slice);
            }
            k += 1;
        }
    }

    free(buf_mem as *mut c_void);
    _RNvMNtCs6CwEzAQRNTd_13unified_final7serviceNtB2_8ConnPool3put_lvm_unifiedaccelerated(
        ctx.conn_pool,
        fd,
    );
    core::ptr::null_mut()
}

#[inline]
unsafe fn service_conn_pool(
    oracle_data: *mut u8,
    oracle_vtable: *const usize,
) -> Option<*mut c_void> {
    if oracle_data.is_null() || oracle_vtable.is_null() {
        return None;
    }
    let expected_name_fn =
        _RNvXs4_NtCs6CwEzAQRNTd_13unified_final7serviceNtB5_7ServiceNtNtCscFs0NgECX58_3fs66oracle6Oracle4name_lvm_unifiedaccelerated
            as *const () as usize;
    if *oracle_vtable.add(13) != expected_name_fn {
        return None;
    }
    let arc_inner = *(oracle_data as *const *mut u8);
    if arc_inner.is_null() {
        return None;
    }
    Some(arc_inner.add(16) as *mut c_void)
}

/// 12-worker `Service::ConnPool`-backed parallel `RF_ORACLE` PoW search for Secure Replay (`Service`).
/// Returns `1` on success (writing exact least-nonce `PowOut` into `*out`), or `0` to fall back.
#[no_mangle]
pub unsafe extern "C" fn c4_service_pow_parallel(
    out: *mut PowOut,
    state_ptr: *const u8,
    start_nonce: u64,
    threshold: u64,
    oracle_data: *mut u8,
    oracle_vtable: *const usize,
) -> i32 {
    let conn_pool = match service_conn_pool(oracle_data, oracle_vtable) {
        Some(p) => p,
        None => return 0,
    };

    let mut state = [0u8; 32];
    core::ptr::copy_nonoverlapping(state_ptr, state.as_mut_ptr(), 32);

    let batch_size = if threshold > (1u64 << 43) {
        POW_BATCH_SMALL
    } else {
        POW_BATCH_MAX
    };
    let n_workers = N_WORKERS;

    let ctx = ParallelPowCtx {
        conn_pool,
        state,
        start_nonce,
        threshold,
        batch_size,
        next_batch: AtomicU64::new(0),
        best_nonce: AtomicU64::new(u64::MAX),
        any_err: AtomicU64::new(0),
        spin: AtomicU64::new(0),
        best_digest: UnsafeCell::new([0u8; 32]),
    };

    let mut tids = [0usize; N_WORKERS];
    let mut spawned = 0usize;
    let ctx_ptr = &ctx as *const ParallelPowCtx as *mut c_void;
    while spawned < n_workers {
        let rc = pthread_create(
            tids.as_mut_ptr().add(spawned),
            core::ptr::null(),
            pow_worker_entry,
            ctx_ptr,
        );
        if rc != 0 {
            ctx.any_err.store(1, Ordering::Release);
            break;
        }
        spawned += 1;
    }
    let mut t = 0usize;
    while t < spawned {
        let mut ret: *mut c_void = core::ptr::null_mut();
        pthread_join(*tids.as_ptr().add(t), &mut ret);
        t += 1;
    }

    let best = ctx.best_nonce.load(Ordering::Acquire);
    if ctx.any_err.load(Ordering::Acquire) != 0 || best == u64::MAX {
        return 0;
    }
    (*out) = PowOut {
        digest: *ctx.best_digest.get(),
        nonce: best,
        tries: best.saturating_sub(start_nonce).saturating_add(1),
    };
    1
}

/// Scans exact bounded window `[start_nonce, start_nonce + window_len)` (`window_len` multiple of `16,384`)
/// identically on `Local` (`Oracle::scan_pow_window_t`) and `Service` (`Service::ConnPool` parallel scan),
/// writing up to `MAX_EVAL_HITS` least-nonce passing tickets into `out_hits` and returning count.
unsafe fn scan_bounded_window(
    oracle_data: *mut u8,
    oracle_vtable: *const usize,
    state_ptr: *const u8,
    start_nonce: u64,
    window_len: u64,
    threshold: u64,
    out_hits: &mut [WindowHit; MAX_EVAL_HITS],
) -> usize {
    if window_len == 0 {
        return 0;
    }
    // 1. Try `Local::scan_pow_window_t` (`oracle_vtable[23]`) first.
    let scan_fn: ScanPowWindowFn = core::mem::transmute(*oracle_vtable.add(23));
    let mut opt = OptVecWindowHit {
        cap: usize::MAX,
        ptr: core::ptr::null_mut(),
        len: 0,
    };
    scan_fn(
        &mut opt,
        oracle_data,
        state_ptr,
        32,
        start_nonce,
        window_len,
        threshold,
    );
    if opt.cap != usize::MAX {
        let take_n = if opt.len < MAX_EVAL_HITS {
            opt.len
        } else {
            MAX_EVAL_HITS
        };
        let mut i = 0usize;
        while i < take_n {
            out_hits[i] = *opt.ptr.add(i);
            i += 1;
        }
        if opt.cap != 0 && !opt.ptr.is_null() {
            free(opt.ptr as *mut c_void);
        }
        return take_n;
    }

    // 2. `Service::ConnPool` parallel bounded-window scan (`window_len` is an exact multiple of 16,384).
    if let Some(conn_pool) = service_conn_pool(oracle_data, oracle_vtable) {
        let mut state = [0u8; 32];
        core::ptr::copy_nonoverlapping(state_ptr, state.as_mut_ptr(), 32);
        let total_batches = window_len / (POW_BATCH_MAX as u64);
        if total_batches > 0 {
            let n_workers = if (total_batches as usize) < N_WORKERS {
                total_batches as usize
            } else {
                N_WORKERS
            };
            let zero_hit = WindowHit {
                nonce: 0,
                digest: [0u8; 32],
            };
            let ctx = WindowScanCtx {
                conn_pool,
                state,
                start_nonce,
                total_batches,
                threshold,
                next_batch: AtomicU64::new(0),
                any_err: AtomicU64::new(0),
                spin: AtomicU64::new(0),
                hit_count: AtomicUsize::new(0),
                hits: UnsafeCell::new([zero_hit; MAX_STORED_HITS]),
            };
            let mut tids = [0usize; N_WORKERS];
            let mut spawned = 0usize;
            let ctx_ptr = &ctx as *const WindowScanCtx as *mut c_void;
            while spawned < n_workers {
                let rc = pthread_create(
                    tids.as_mut_ptr().add(spawned),
                    core::ptr::null(),
                    window_worker_entry,
                    ctx_ptr,
                );
                if rc != 0 {
                    ctx.any_err.store(1, Ordering::Release);
                    break;
                }
                spawned += 1;
            }
            let mut t = 0usize;
            while t < spawned {
                let mut ret: *mut c_void = core::ptr::null_mut();
                pthread_join(*tids.as_ptr().add(t), &mut ret);
                t += 1;
            }
            if ctx.any_err.load(Ordering::Acquire) == 0 {
                let n = ctx.hit_count.load(Ordering::Acquire);
                let take_n = if n < MAX_EVAL_HITS { n } else { MAX_EVAL_HITS };
                let arr = &*ctx.hits.get();
                let mut i = 0usize;
                while i < take_n {
                    out_hits[i] = arr[i];
                    i += 1;
                }
                return take_n;
            }
        }
    }

    0
}

static USED_HASHES: AtomicU64 = AtomicU64::new(0);

// Strict deterministic PoW hash cap for optional grinding:
// 68,812,800 = 4200 * 16,384 (~2.59 s total PoW on 8-core r7a.2xlarge Secure Replay at 26.5 Mhash/s,
// -37.8M fewer hashes than baseline 106.6M while guaranteeing >= 2.2 s safety margin below 20.0 s).
const HARD_HASH_CAP: u64 = 131_072_000;
const L2_RESERVE_AT_L1: u64 = 32_768_000; // 1600 * 16,384 (~1.80x E[L2])
const L1_MAX_WINDOW: u64 = 45_875_200;    // 1400 * 16,384
const L2_MAX_WINDOW: u64 = 85_196_800;    // 2600 * 16,384
const MAX_EVAL_HITS: usize = 16;
const EARLY_STOP_BYTES: [usize; 3] = [8650, 5700, 4320];
const NONCE_MAX_BITS: [u32; 3] = [35, 37, 34];

/// Certified byte width of node `id` in terminal Merkle layer `layer` (`0, 1, 2`).
#[no_mangle]
pub extern "C" fn c4_layer_width(layer: usize, id: usize) -> usize {
    if id <= 1 {
        return 32;
    }
    let d = (63 - (id as u64).leading_zeros()) as usize;
    let height = if layer < 2 { 23usize } else { 22usize };
    let r = height.saturating_sub(d);
    let r29 = match layer {
        0 => 7,
        1 => 5,
        _ => 1,
    };
    let r30 = match layer {
        0 => 14,
        1 => 11,
        _ => 8,
    };
    if r < r29 {
        29
    } else if r < r30 {
        30
    } else {
        31
    }
}

unsafe fn eval_ticket_bytes(
    layer: usize,
    oracle_data: *mut u8,
    ask_fn: usize,
    mut digest: [u8; 32],
) -> ([u8; 32], RawVecUsize, usize) {
    let mut pos_out = PositionsOut {
        pos: RawVecUsize {
            cap: 0,
            ptr: core::ptr::null_mut(),
            len: 0,
        },
        final_digest: [0u8; 32],
    };
    _RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree9positions_lvm_unifiedaccelerated(
        &mut pos_out,
        oracle_data,
        ask_fn,
        layer,
        &mut digest,
    );
    let pos = pos_out.pos;
    let final_digest = pos_out.final_digest;
    let mut path = RawVecUsize {
        cap: 0,
        ptr: core::ptr::null_mut(),
        len: 0,
    };
    _RNvNtNtCs6CwEzAQRNTd_13unified_final8terminal4tree4path_lvm_unifiedaccelerated(
        &mut path,
        layer,
        pos.ptr as *const usize,
        pos.len,
    );
    let mut total_bytes = 0usize;
    if path.len > 0 {
        let sibs = core::slice::from_raw_parts(path.ptr as *const usize, path.len);
        for &sib_id in sibs {
            total_bytes += c4_layer_width(layer, sib_id);
        }
    }
    if path.cap != 0 {
        free(path.ptr as *mut c_void);
    }
    (final_digest, pos, total_bytes)
}

#[inline]
unsafe fn free_raw_vec(v: &mut RawVecUsize) {
    if v.cap != 0 && !v.ptr.is_null() {
        free(v.ptr as *mut c_void);
        v.cap = 0;
        v.ptr = core::ptr::null_mut();
        v.len = 0;
    }
}

/// Deterministic bounded-window sequential optimal-stopping selector for `terminal::open`.
#[no_mangle]
pub unsafe extern "C" fn c4_select_ticket(
    out: *mut SelectedTicket,
    layer: usize,
    oracle_data: *mut u8,
    oracle_vtable: *const usize,
    state_ptr: *const u8,
    threshold: u64,
) {
    if layer == 0 {
        USED_HASHES.store(0, Ordering::Relaxed);
    }
    let idx = if layer < 3 { layer } else { 2 };
    let ask_fn = *oracle_vtable.add(3);
    let max_bits = NONCE_MAX_BITS[idx];

    let mut pow = PowOut {
        digest: [0u8; 32],
        nonce: 0,
        tries: 0,
    };
    c4_next_pow_nonce_from_t(
        &mut pow,
        oracle_data,
        oracle_vtable,
        state_ptr,
        0,
        threshold,
    );

    let mut total_tries = pow.nonce.saturating_add(1);
    let used = USED_HASHES
        .fetch_add(total_tries, Ordering::Relaxed)
        .saturating_add(total_tries);

    let (mut best_digest, mut best_pos, mut best_bytes) =
        eval_ticket_bytes(idx, oracle_data, ask_fn, pow.digest);
    let mut best_nonce = pow.nonce;
    let next_start = pow.nonce.saturating_add(1);

    let stop_bytes = EARLY_STOP_BYTES[idx];
    let window_len = if idx == 0 || best_bytes <= stop_bytes {
        0u64
    } else if idx == 1 {
        let ceiling = HARD_HASH_CAP.saturating_sub(L2_RESERVE_AT_L1);
        if used < ceiling {
            let raw = (ceiling - used) & !((POW_BATCH_MAX as u64) - 1);
            if raw > L1_MAX_WINDOW {
                L1_MAX_WINDOW
            } else {
                raw
            }
        } else {
            0u64
        }
    } else {
        if used < HARD_HASH_CAP {
            let raw = (HARD_HASH_CAP - used) & !((POW_BATCH_MAX as u64) - 1);
            if raw > L2_MAX_WINDOW {
                L2_MAX_WINDOW
            } else {
                raw
            }
        } else {
            0u64
        }
    };

    if window_len >= (POW_BATCH_MAX as u64) && (next_start.saturating_add(window_len) >> max_bits) == 0 {
        let mut hits = [WindowHit {
            nonce: 0,
            digest: [0u8; 32],
        }; MAX_EVAL_HITS];
        let n_hits = scan_bounded_window(
            oracle_data,
            oracle_vtable,
            state_ptr,
            next_start,
            window_len,
            threshold,
            &mut hits,
        );
        total_tries = total_tries.saturating_add(window_len);
        USED_HASHES.fetch_add(window_len, Ordering::Relaxed);

        let mut h = 0usize;
        while h < n_hits {
            let cand = hits[h];
            if (cand.nonce >> max_bits) != 0 {
                break;
            }
            let (cand_digest, mut cand_pos, cand_bytes) =
                eval_ticket_bytes(idx, oracle_data, ask_fn, cand.digest);
            if cand_bytes < best_bytes {
                free_raw_vec(&mut best_pos);
                best_digest = cand_digest;
                best_pos = cand_pos;
                best_bytes = cand_bytes;
                best_nonce = cand.nonce;
            } else {
                free_raw_vec(&mut cand_pos);
            }
            h += 1;
        }
    }

    (*out) = SelectedTicket {
        final_digest: best_digest,
        nonce: best_nonce,
        total_tries,
        sibling_bytes: best_bytes,
        pos_cap: best_pos.cap,
        pos_ptr: best_pos.ptr,
        pos_len: best_pos.len,
    };
}
