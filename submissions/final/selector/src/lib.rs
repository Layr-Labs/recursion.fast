//! Terminal opening selection & 1-bit Merkle sibling bit-stream transport.
//! Terminal opening selection, 9-coeff Vandermonde trace packing, & 1-bit Merkle sibling bit-stream transport.
//! Builds on eylonyogev 7624574e & 690b6874, carni-ships e2a865ba & 8be9866f, and GumbiiDigital cc9ae0a8.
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
pub struct RawVecU8 {
    pub cap: usize,
    pub ptr: *mut u8,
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
    fn realloc(ptr: *mut c_void, size: usize) -> *mut c_void;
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
const N_WORKERS: usize = 8;
const POW_BATCH_MAX: usize = 16384;
const POW_BATCH_SMALL: usize = 4096;
const MAX_STORED_HITS: usize = 64;

const LAYER_COUNT: [usize; 3] = [13_631_488, 4_980_736, 3_407_872];
const LAYER_HEIGHT: [usize; 3] = [24, 23, 22];
const MAX_SIB_STREAM_BYTES: usize = 32768;

struct SibPackerCell(UnsafeCell<SibPacker>);
unsafe impl Sync for SibPackerCell {}

struct SibPacker {
    buf: [u8; MAX_SIB_STREAM_BYTES],
    bit_len: usize,
    unpack_ptr: *const u8,
    unpack_byte_len: usize,
    unpack_bit_pos: usize,
}

static SIB_PACKER: SibPackerCell = SibPackerCell(UnsafeCell::new(SibPacker {
    buf: [0u8; MAX_SIB_STREAM_BYTES],
    bit_len: 0,
    unpack_ptr: core::ptr::null(),
    unpack_byte_len: 0,
    unpack_bit_pos: 0,
}));

/// Certified width code `bw` of node `id` in terminal Merkle layer `layer` (`0, 1, 2`),
/// matching `PackedBundle0301.lean::Layer.width`.
#[no_mangle]
pub extern "C" fn c4_merkle_bw(layer: usize, id: usize) -> usize {
    if id <= 1 {
        return 32;
    }
    let idx = if layer < 3 { layer } else { 2 };
    let d = (63 - (id as u64).leading_zeros()) as usize;
    let r = unsafe { (*LAYER_HEIGHT.as_ptr().add(idx)).saturating_sub(d) };
    match idx {
        0 => {
            const T0: [u8; 16] = [4, 4, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19];
            if r < 16 { unsafe { *T0.as_ptr().add(r) as usize } } else { 31 }
        }
        1 => {
            const T1: [u8; 13] = [5, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19];
            if r < 13 { unsafe { *T1.as_ptr().add(r) as usize } } else { 31 }
        }
        _ => {
            const T2: [u8; 10] = [7, 8, 9, 10, 11, 12, 13, 15, 17, 19];
            if r < 10 { unsafe { *T2.as_ptr().add(r) as usize } } else { 31 }
        }
    }
}

/// Legacy symbol alias kept for compatibility.
#[no_mangle]
pub extern "C" fn c4_layer_width(layer: usize, id: usize) -> usize {
    c4_merkle_bw(layer, id)
}

/// Certified bit width `nb in {227..248, 256}` of node `id` in terminal Merkle layer `layer`.
#[no_mangle]
pub extern "C" fn c4_merkle_bits(layer: usize, id: usize) -> usize {
    let bw = c4_merkle_bw(layer, id);
    if bw < 23 {
        225 + bw
    } else {
        8 * bw
    }
}

/// Certified 1-byte domain/truncation header tag (`128 + drop` internal, `160 + drop` leaf),
/// matching `PackedBundle0301.lean::Layer.header` and `PackedIndexKeys.lean::nodeTag`.
#[no_mangle]
pub extern "C" fn c4_merkle_tag(layer: usize, id: usize) -> u8 {
    let idx = if layer < 3 { layer } else { 2 };
    let count = unsafe { *LAYER_COUNT.as_ptr().add(idx) };
    let base = if id < count { 128usize } else { 160usize };
    let drop_bits = 256 - c4_merkle_bits(idx, id);
    (base + drop_bits) as u8
}

/// Trims word 3 (`u64_le` at `+24` and `+56`) of a 64-byte `(left32 || right32)` child pair in place.
/// Accepts either byte width `<= 32` or exact bit width `192..=256`.
#[no_mangle]
pub unsafe extern "C" fn c4_trim_pair64(buf64: *mut u8, width_arg: usize) {
    let nb = if width_arg <= 32 {
        width_arg.saturating_mul(8)
    } else {
        width_arg
    };
    if nb >= 256 {
        return;
    }
    let mask = if nb <= 192 {
        0u64
    } else {
        (!0u64) << (256 - nb)
    };
    let w_left = u64::from_le(core::ptr::read_unaligned(buf64.add(24) as *const u64));
    core::ptr::write_unaligned(buf64.add(24) as *mut u64, (w_left & mask).to_le());
    let w_right = u64::from_le(core::ptr::read_unaligned(buf64.add(56) as *const u64));
    core::ptr::write_unaligned(buf64.add(56) as *mut u64, (w_right & mask).to_le());
}

#[inline]
unsafe fn push_bits_le(
    buf_ptr: *mut u8,
    bit_pos: &mut usize,
    mut val: u64,
    mut nbits: usize,
) {
    let mut p = *bit_pos;
    while nbits > 0 {
        let byte_idx = p >> 3;
        let bit_off = p & 7;
        let room = 8 - bit_off;
        let take = if nbits < room { nbits } else { room };
        let mask = ((1u16 << take) - 1) as u8;
        let chunk = (val as u8) & mask;
        let dst = buf_ptr.add(byte_idx);
        *dst |= chunk << bit_off;
        p += take;
        nbits -= take;
        val >>= take;
    }
    *bit_pos = p;
}

#[inline]
unsafe fn read_bits_le(slice_ptr: *const u8, bit_pos: &mut usize, mut nbits: usize) -> u64 {
    let mut p = *bit_pos;
    let mut out = 0u64;
    let mut shift = 0usize;
    while nbits > 0 {
        let byte_idx = p >> 3;
        let bit_off = p & 7;
        let room = 8 - bit_off;
        let take = if nbits < room { nbits } else { room };
        let mask = ((1u16 << take) - 1) as u64;
        let chunk = ((*slice_ptr.add(byte_idx) >> bit_off) as u64) & mask;
        out |= chunk << shift;
        p += take;
        shift += take;
        nbits -= take;
    }
    *bit_pos = p;
    out
}

/// Bit-packs all Merkle siblings of `layer` into the continuous `L0 + L1 + L2` bit stream,
/// appends this layer's incremental byte delta `ceil(new_bits/8) - ceil(prev_bits/8)` to `*vec_ptr`,
/// and returns the updated `(*vec_ptr).len`.
#[no_mangle]
pub unsafe extern "C" fn c4_pack_layer_siblings_into_vec(
    vec_ptr: *mut RawVecU8,
    layer: usize,
    nodes_ptr: *const [u8; 32],
    nodes_len: usize,
    path_ptr: *const usize,
    path_len: usize,
) -> usize {
    let st = &mut *SIB_PACKER.0.get();
    let buf_ptr = st.buf.as_mut_ptr();
    if layer == 0 {
        let clear_bytes = ((st.bit_len + 7) >> 3).min(MAX_SIB_STREAM_BYTES);
        if clear_bytes > 0 {
            core::ptr::write_bytes(buf_ptr, 0, clear_bytes);
        }
        st.bit_len = 0;
    }
    let prev_bytes = (st.bit_len + 7) >> 3;
    if path_len > 0 && !path_ptr.is_null() {
        let mut s_idx = 0usize;
        while s_idx < path_len {
            let sib_id = *path_ptr.add(s_idx);
            s_idx += 1;
            if sib_id >= nodes_len {
                break;
            }
            let d_ptr = (*nodes_ptr.add(sib_id)).as_ptr();
            let nb = c4_merkle_bits(layer, sib_id);
            let mut b = 0usize;
            while b < 24 {
                push_bits_le(buf_ptr, &mut st.bit_len, *d_ptr.add(b) as u64, 8);
                b += 1;
            }
            let w3 = u64::from_le(core::ptr::read_unaligned(d_ptr.add(24) as *const u64));
            let drop_bits = 256 - nb;
            let top_w3 = if drop_bits == 0 { w3 } else { w3 >> drop_bits };
            push_bits_le(buf_ptr, &mut st.bit_len, top_w3, nb - 192);
        }
    }
    let new_bytes = (st.bit_len + 7) >> 3;
    let delta = new_bytes.saturating_sub(prev_bytes);
    let cur_len = (*vec_ptr).len;
    if delta > 0 {
        let needed = cur_len + delta;
        if (*vec_ptr).cap < needed {
            let doubled = (*vec_ptr).cap.saturating_mul(2);
            let new_cap = if doubled > needed { doubled } else { needed };
            let new_ptr = if (*vec_ptr).cap == 0 {
                malloc(new_cap)
            } else {
                realloc((*vec_ptr).ptr as *mut c_void, new_cap)
            } as *mut u8;
            if new_ptr.is_null() {
                return (*vec_ptr).len;
            }
            (*vec_ptr).ptr = new_ptr;
            (*vec_ptr).cap = new_cap;
        }
        core::ptr::copy_nonoverlapping(
            buf_ptr.add(prev_bytes),
            (*vec_ptr).ptr.add(cur_len),
            delta,
        );
        (*vec_ptr).len = needed;
    }
    (*vec_ptr).len
}

/// Copies the continuous bit-packed `L0 + L1 + L2` sibling stream (with cross-layer boundary bytes
/// merged and final partial byte zero-padded) into `dst[0..len]`.
#[no_mangle]
pub unsafe extern "C" fn c4_sib_copy_packed(dst: *mut u8, len: usize) {
    let st = &*SIB_PACKER.0.get();
    let total_bytes = (st.bit_len + 7) >> 3;
    let copy_len = if len < total_bytes { len } else { total_bytes };
    if copy_len > 0 && !dst.is_null() {
        core::ptr::copy_nonoverlapping(st.buf.as_ptr(), dst, copy_len);
    }
}

/// Initializes bit-stream unpacking for `terminal::prove` witness capture (`proof + 20728`).
#[no_mangle]
pub unsafe extern "C" fn c4_sib_unpack_init(ptr: *const u8, byte_len: usize) {
    let st = &mut *SIB_PACKER.0.get();
    st.unpack_ptr = ptr;
    st.unpack_byte_len = byte_len;
    st.unpack_bit_pos = 0;
}

/// Unpacks the next bit-packed Merkle sibling for `(layer, node_id)` into `out32[0..32]`
/// (matching `PackedBundle0301.lean::Layer.sibling`) and updates `*rem_bytes_out`.
#[no_mangle]
pub unsafe extern "C" fn c4_sib_unpack_next(
    layer: usize,
    node_id: usize,
    out32: *mut u8,
    rem_bytes_out: *mut usize,
) -> i32 {
    let st = &mut *SIB_PACKER.0.get();
    if st.unpack_ptr.is_null() {
        return 0;
    }
    let nb = c4_merkle_bits(layer, node_id);
    if st.unpack_bit_pos.saturating_add(nb) > st.unpack_byte_len.saturating_mul(8) {
        return 0;
    }
    let mut i = 0usize;
    while i < 24 {
        let b = read_bits_le(st.unpack_ptr, &mut st.unpack_bit_pos, 8) as u8;
        *out32.add(i) = b;
        i += 1;
    }
    let top_w3 = read_bits_le(st.unpack_ptr, &mut st.unpack_bit_pos, nb - 192);
    let drop_bits = 256 - nb;
    let w3 = if drop_bits == 0 {
        top_w3
    } else {
        top_w3 << drop_bits
    };
    core::ptr::write_unaligned(out32.add(24) as *mut u64, w3.to_le());
    let consumed_bytes = (st.unpack_bit_pos + 7) >> 3;
    *rem_bytes_out = st.unpack_byte_len.saturating_sub(consumed_bytes);
    1
}

/// Builds the 69-byte trimmed parent query `left_trimmed(32B) || right_trimmed(32B) || header(5B)`
/// for `Capture` witness generation in `terminal::prove`.
#[no_mangle]
pub unsafe extern "C" fn c4_build_parent_vec69(
    vec_out: *mut RawVecU8,
    layer: usize,
    parent_id: usize,
    left32: *const u8,
    right32: *const u8,
) {
    let buf = malloc(69) as *mut u8;
    if buf.is_null() {
        (*vec_out) = RawVecU8 {
            cap: 0,
            ptr: 1usize as *mut u8,
            len: 0,
        };
        return;
    }
    core::ptr::copy_nonoverlapping(left32, buf, 32);
    core::ptr::copy_nonoverlapping(right32, buf.add(32), 32);
    let child_nb = c4_merkle_bits(layer, parent_id.saturating_mul(2));
    c4_trim_pair64(buf, child_nb);
    *buf.add(64) = c4_merkle_tag(layer, parent_id);
    let idx = if layer < 3 { layer } else { 2 };
    let nid = ((idx as u32) << 29).wrapping_add(parent_id as u32);
    core::ptr::write_unaligned(buf.add(65) as *mut u32, nid.to_le());
    (*vec_out) = RawVecU8 {
        cap: 69,
        ptr: buf,
        len: 69,
    };
}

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
        let mut count = 0usize;
        let out_ptr = out_hits.as_mut_ptr();
        let mut i = 0usize;
        while i < opt.len {
            let item = *opt.ptr.add(i);
            if count < MAX_EVAL_HITS {
                let mut pos = count;
                while pos > 0 && (*out_ptr.add(pos - 1)).nonce > item.nonce {
                    *out_ptr.add(pos) = *out_ptr.add(pos - 1);
                    pos -= 1;
                }
                *out_ptr.add(pos) = item;
                count += 1;
            } else if item.nonce < (*out_ptr.add(MAX_EVAL_HITS - 1)).nonce {
                let mut pos = MAX_EVAL_HITS - 1;
                while pos > 0 && (*out_ptr.add(pos - 1)).nonce > item.nonce {
                    *out_ptr.add(pos) = *out_ptr.add(pos - 1);
                    pos -= 1;
                }
                *out_ptr.add(pos) = item;
            }
            i += 1;
        }
        if opt.cap != 0 && !opt.ptr.is_null() {
            free(opt.ptr as *mut c_void);
        }
        return count;
    }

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
                    *out_hits.as_mut_ptr().add(i) = *arr.as_ptr().add(i);
                    i += 1;
                }
                return take_n;
            }
        }
    }

    0
}

// 3-layer bit-exact separable Bellman DP optimal-stopping policy on 524,288-nonce windows.
// Expanded to CAP_WINDOWS = 176 (92,274,688 nonces) using the +3.5..4.5s Step-16 headroom freed
// by our 8-worker zero-reallocation parallel sumcheck prover, with downstream window reserves
// and unclamped L0/L1/L2 thresholds.
static USED_HASHES: AtomicU64 = AtomicU64::new(0);
static PREFIX_BITS: AtomicUsize = AtomicUsize::new(0);

const MAX_EVAL_HITS: usize = 8;
const NONCE_MAX_BITS: [u32; 3] = [30, 30, 34];
const STEP_WORK: u64 = 524_288;
const CAP_WINDOWS: u64 = 176;

static B0_MIN: [u32; 177] = [
    999999, 69797, 70228, 70491, 70669, 70798, 70899, 70972, 71027, 71071, 71105, 71131, 71151,
    71164, 71172, 71177, 71178, 71163, 71135, 71106, 71077, 71049, 71022, 70995, 70970, 70945,
    70921, 70894, 70867, 70842, 70817, 70795, 70773, 70752, 70732, 70712, 70692, 70672, 70652,
    70632, 70612, 70594, 70576, 70558, 70541, 70524, 70508, 70493, 70477, 70462, 70447, 70432,
    70417, 70402, 70387, 70372, 70357, 70342, 70328, 70315, 70301, 70289, 70276, 70264, 70251,
    70239, 70228, 70216, 70204, 70193, 70181, 70169, 70157, 70145, 70133, 70122, 70110, 70099,
    70088, 70077, 70066, 70056, 70046, 70036, 70026, 70016, 70007, 69998, 69988, 69979, 69970,
    69961, 69952, 69943, 69934, 69925, 69915, 69906, 69897, 69888, 69879, 69870, 69861, 69853,
    69844, 69836, 69827, 69819, 69811, 69804, 69796, 69789, 69781, 69774, 69767, 69760, 69753,
    69746, 69739, 69732, 69725, 69718, 69711, 69704, 69697, 69691, 69684, 69677, 69670, 69663,
    69656, 69649, 69643, 69637, 69631, 69625, 69619, 69613, 69607, 69601, 69595, 69589, 69583,
    69577, 69571, 69565, 69559, 69553, 69547, 69541, 69535, 69529, 69523, 69517, 69511, 69505,
    69499, 69493, 69487, 69481, 69475, 69469, 69463, 69457, 69451, 69445, 69439, 69433, 69427,
    69421, 69415, 69409, 69403, 69397, 69391, 69385, 69379,
];
static B1_MIN: [u32; 177] = [
    999999, 49213, 49539, 49743, 49887, 50002, 50090, 50158, 50219, 50270, 50310, 50341, 50367,
    50389, 50406, 50421, 50433, 50442, 50449, 50453, 50455, 50456, 50442, 50420, 50396, 50372,
    50350, 50330, 50307, 50286, 50263, 50241, 50220, 50197, 50174, 50154, 50132, 50111, 50093,
    50074, 50055, 50035, 50015, 49995, 49976, 49955, 49936, 49919, 49902, 49886, 49870, 49854,
    49839, 49824, 49810, 49795, 49780, 49765, 49750, 49735, 49720, 49706, 49692, 49678, 49665,
    49653, 49641, 49629, 49618, 49607, 49596, 49586, 49575, 49565, 49555, 49544, 49533, 49523,
    49512, 49502, 49491, 49481, 49471, 49461, 49452, 49443, 49433, 49425, 49416, 49408, 49399,
    49391, 49384, 49376, 49369, 49361, 49354, 49347, 49340, 49333, 49326, 49320, 49313, 49306,
    49299, 49292, 49285, 49279, 49272, 49265, 49258, 49251, 49244, 49238, 49231, 49225, 49218,
    49212, 49206, 49200, 49194, 49188, 49182, 49176, 49171, 49165, 49160, 49154, 49149, 49144,
    49139, 49134, 49129, 49124, 49119, 49114, 49109, 49104, 49099, 49094, 49089, 49084, 49079,
    49074, 49069, 49064, 49059, 49054, 49049, 49044, 49039, 49034, 49029, 49024, 49019, 49014,
    49009, 49004, 48999, 48994, 48989, 48984, 48979, 48974, 48969, 48964, 48959, 48954, 48949,
    48944, 48939, 48934, 48929, 48924, 48919, 48914, 48909,
];
static B2_MIN: [u32; 177] = [
    999999, 36960, 36840, 36750, 36680, 36620, 36570, 36525, 36485, 36450, 36420, 36392, 36366,
    36342, 36320, 36300, 36281, 36263, 36246, 36230, 36215, 36201, 36188, 36175, 36163, 36151,
    36140, 36130, 36120, 36110, 36101, 36092, 36084, 36076, 36068, 36060, 36053, 36046, 36039,
    36032, 36026, 36020, 36014, 36008, 36002, 35997, 35992, 35987, 35982, 35977, 35972, 35968,
    35964, 35960, 35956, 35952, 35948, 35944, 35940, 35936, 35933, 35930, 35927, 35924, 35921,
    35918, 35915, 35912, 35909, 35906, 35903, 35900, 35898, 35896, 35894, 35892, 35890, 35888,
    35886, 35884, 35882, 35880, 35878, 35876, 35874, 35872, 35870, 35868, 35866, 35864, 35862,
    35860, 35858, 35856, 35854, 35852, 35850, 35848, 35846, 35844, 35842, 35840, 35838, 35836,
    35834, 35832, 35830, 35828, 35826, 35824, 35822, 35820, 35818, 35816, 35814, 35812, 35810,
    35808, 35806, 35804, 35802, 35800, 35798, 35796, 35794, 35792, 35790, 35788, 35786, 35784,
    35782, 35780, 35778, 35776, 35774, 35772, 35770, 35768, 35766, 35764, 35762, 35760, 35758,
    35756, 35754, 35752, 35750, 35748, 35746, 35744, 35742, 35740, 35738, 35736, 35734, 35732,
    35730, 35728, 35726, 35724, 35722, 35720, 35718, 35716, 35714, 35712, 35710, 35708, 35706,
    35704, 35702, 35700, 35698, 35696, 35694, 35692, 35690,
];

#[inline]
fn continue_window_bits(layer: usize, best_bits: usize, used: u64) -> bool {
    let hard_cap = CAP_WINDOWS * STEP_WORK;
    if used.saturating_add(STEP_WORK) > hard_cap {
        return false;
    }
    let rem_w = ((hard_cap - used) / STEP_WORK) as usize;
    if rem_w == 0 || rem_w > CAP_WINDOWS as usize {
        return false;
    }
    if layer == 0 {
        let l0_cap = if best_bits > 70_400 { 88 } else { 76 } * STEP_WORK;
        if used.saturating_add(STEP_WORK) > l0_cap {
            return false;
        }
        let min_b = (unsafe { *B0_MIN.as_ptr().add(rem_w) as usize }).saturating_sub(50);
        best_bits >= min_b
    } else if layer == 1 {
        let l1_cap = if best_bits > 49_600 { 148 } else { 138 } * STEP_WORK;
        if used.saturating_add(STEP_WORK) > l1_cap {
            return false;
        }
        let min_b = (unsafe { *B1_MIN.as_ptr().add(rem_w) as usize }).saturating_sub(35);
        best_bits >= min_b
    } else {
        let min_b = (unsafe { *B2_MIN.as_ptr().add(rem_w) as usize }).saturating_sub(30);
        best_bits >= min_b
    }
}

unsafe fn eval_ticket_bits(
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
    let mut total_bits = 0usize;
    if path.len > 0 {
        let sibs = core::slice::from_raw_parts(path.ptr as *const usize, path.len);
        for &sib_id in sibs {
            total_bits += c4_merkle_bits(layer, sib_id);
        }
    }
    if path.cap != 0 {
        free(path.ptr as *mut c_void);
    }
    (final_digest, pos, total_bits)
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

/// Deterministic 3-layer bit-exact bounded-window optimal-stopping selector for `terminal::open`.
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
        PREFIX_BITS.store(0, Ordering::Relaxed);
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
    let mut used = USED_HASHES
        .fetch_add(total_tries, Ordering::Relaxed)
        .saturating_add(total_tries);

    let (mut best_digest, mut best_pos, mut best_bits) =
        eval_ticket_bits(idx, oracle_data, ask_fn, pow.digest);
    let mut best_nonce = pow.nonce;
    let mut next_start = pow.nonce.saturating_add(1);
    let prefix_bits = PREFIX_BITS.load(Ordering::Relaxed);
    let window_len = STEP_WORK;
    while continue_window_bits(idx, best_bits, used)
        && (next_start.saturating_add(window_len) >> max_bits) == 0
    {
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
        next_start = next_start.saturating_add(window_len);
        used = used.saturating_add(window_len);
        USED_HASHES.store(used, Ordering::Relaxed);

        let mut h_idx = 0usize;
        while h_idx < n_hits {
            let cand = *hits.as_ptr().add(h_idx);
            h_idx += 1;
            if (cand.nonce >> max_bits) != 0 {
                break;
            }
            let (cand_digest, mut cand_pos, cand_bits) =
                eval_ticket_bits(idx, oracle_data, ask_fn, cand.digest);
            let better = if idx == 2 {
                let cand_end_bytes = (prefix_bits + cand_bits + 7) >> 3;
                let best_end_bytes = (prefix_bits + best_bits + 7) >> 3;
                cand_end_bytes < best_end_bytes
                    || (cand_end_bytes == best_end_bytes && cand_bits < best_bits)
            } else {
                cand_bits < best_bits
            };
            if better {
                free_raw_vec(&mut best_pos);
                best_digest = cand_digest;
                best_pos = cand_pos;
                best_bits = cand_bits;
                best_nonce = cand.nonce;
            } else {
                free_raw_vec(&mut cand_pos);
            }
        }
    }

    let new_prefix_bits = prefix_bits.saturating_add(best_bits);
    PREFIX_BITS.store(new_prefix_bits, Ordering::Relaxed);
    let prev_bytes = (prefix_bits + 7) >> 3;
    let new_bytes = (new_prefix_bits + 7) >> 3;
    (*out) = SelectedTicket {
        final_digest: best_digest,
        nonce: best_nonce,
        total_tries,
        sibling_bytes: new_bytes.saturating_sub(prev_bytes),
        pos_cap: best_pos.cap,
        pos_ptr: best_pos.ptr,
        pos_len: best_pos.len,
    };
}

// The terminal prover returns (Vec<u8>, Vec<(Vec<u8>, [u8;32])>).
// These layouts are for the supplied x86_64 Linux object, whose format routines
// read the query pointer at +8, length at +16 and answer at +24, stride 56.
// The original allocation capacities are retained for the Rust destructor.
#[repr(C)]
pub struct PolyItem {
    capacity: usize,
    query: *const u8,
    len: usize,
    answer: [u8; 32],
}
const _: () = assert!(core::mem::size_of::<PolyItem>() == 56);

// Byte lengths of Tag-3 Chain.schedule[1..279] plus the final commitment.
// The 32-byte previous digest is counted separately. Generated from Lean.
static POLY_SEGMENTS: [u16; 279] = [
    840, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 104, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8,
    8, 8, 8, 8, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 72,
    72, 72, 72, 72, 120, 72, 72, 72, 152, 8, 8, 40, 40, 40, 40, 40, 40, 40, 40, 40,
    40, 40, 40, 40, 40, 40, 56, 56, 56, 56, 56, 56, 72, 56, 56, 72, 40, 40, 40, 40,
    40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 56, 56, 56, 56, 56, 56, 56, 56, 56,
    72, 24, 496, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56, 168, 0, 0,
    0, 0, 0, 200, 0, 0, 0, 0, 216, 0, 0, 0, 232, 0, 104, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 96, 8, 0, 0, 4104, 168, 0, 0, 0, 0, 0, 200, 0, 0, 0, 0,
    216, 0, 0, 0, 232, 0, 104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 8, 0, 0,
    3080, 168, 0, 0, 0, 0, 0, 200, 0, 0, 0, 0, 216, 0, 0, 0, 232, 0, 2112,
];

/// Move the transcript chain to the front before the terminal signature.
/// Every query and answer is preserved. All other requests remain in their
/// original order. The verifier performs the same initial walk and consumes
/// the saved answers on exact query equality. Only the proof Vec is shortened.
///
/// Safety: the four arguments are two valid, disjoint, exclusively borrowed
/// slices owned by the terminal result. All items contain live query buffers.
/// The caller retains the original allocations and signs the reordered list.
#[no_mangle]
pub unsafe extern "C" fn c4_poly_pack(
    proof: *mut u8, len: usize, items: *mut PolyItem, count: usize,
) -> usize {
    const POS: usize = 17472;
    if count < 280 || len < 20728 || proof.is_null() || items.is_null() {
        return 0;
    }
    for (k, &payload) in POLY_SEGMENTS.iter().enumerate() {
        let i = k + 1;
        let prior = (*items.add(k)).answer;
        let mut j = i;
        while j < count {
            let item = &*items.add(j);
            if item.len == payload as usize + 32
                && core::ptr::read_unaligned(item.query.cast::<[u8; 32]>()) == prior {
                break;
            }
            j += 1;
        }
        if j == count { return 0; }
        if i != j {
            let saved = core::ptr::read(items.add(j));
            core::ptr::copy(items.add(i), items.add(i+1), j-i);
            core::ptr::write(items.add(i), saved);
        }
    }
    let final_commitment = &*items.add(279);
    if final_commitment.len != 2144 { return 0; }
    let missing = core::slice::from_raw_parts(proof.add(POS), 144);
    let payload = core::slice::from_raw_parts(final_commitment.query.add(32+1024), 144);
    if missing != payload { return 0; }
    core::ptr::copy_nonoverlapping(final_commitment.answer.as_ptr(), proof.add(POS), 32);
    core::ptr::copy_nonoverlapping(proof.add(len-112), proof.add(POS+32), 112);
    len-112
}

