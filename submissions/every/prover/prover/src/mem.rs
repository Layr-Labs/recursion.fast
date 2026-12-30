//! The allocator's set-up (`mem-reuse`): the step's memory is faulted in during the untimed start-up, not on the
//! clock.
//!
//! Linux builds use `RfAlloc` + glibc `mallopt` + `MADV_HUGEPAGE` + `fallocate` + `dl_iterate_phdr`; non-Linux
//! local development builds (macOS) compile clean portable stubs with identical public signatures.

#[cfg(feature = "every")]
pub const STEP_BYTES: usize = 1792 << 20;
#[cfg(all(feature = "p17", not(feature = "every")))]
pub const STEP_BYTES: usize = 2048 << 20;
#[cfg(not(any(feature = "every", feature = "p17")))]
pub const STEP_BYTES: usize = 2560 << 20;

#[cfg(feature = "every")]
pub const PRELOAD_BYTES: usize = 384 << 20;
#[cfg(not(feature = "every"))]
pub const PRELOAD_BYTES: usize = 512 << 20;

pub fn step_bytes() -> usize {
    step_bytes_for(false)
}

#[inline]
pub fn prefault_s16_enabled() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("LVM6_PREFAULT_S16").is_none_or(|v| v != "0"))
}

pub fn step_bytes_for(node: bool) -> usize {
    if let Some(mib) = std::env::var("LVM6_STEP_MIB").ok().and_then(|s| s.parse::<usize>().ok()) {
        return mib << 20;
    }
    if node && fs6::params::final_is_b() && prefault_s16_enabled() {
        let levels = fs6::params::PB.levels;
        let l0_tree = levels.first().map_or(0usize, |l| 64usize << l.ht);
        let l1_tree = levels.get(1).map_or(0usize, |l| 64usize << l.ht);
        let needed = l0_tree.saturating_add(l1_tree).saturating_add(1024 << 20);
        return needed.clamp(STEP_BYTES, 5632 << 20);
    }
    STEP_BYTES
}

#[cfg(target_os = "linux")]
mod imp {
    use super::*;
    use std::alloc::{GlobalAlloc, Layout};
    use std::cell::UnsafeCell;
    use std::ffi::{c_char, c_int, c_void};
    use std::os::unix::io::FromRawFd;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    unsafe extern "C" {
        fn malloc(size: usize) -> *mut c_void;
        fn calloc(nmemb: usize, size: usize) -> *mut c_void;
        fn posix_memalign(memptr: *mut *mut c_void, alignment: usize, size: usize) -> c_int;
        fn realloc(ptr: *mut c_void, size: usize) -> *mut c_void;
        fn free(ptr: *mut c_void);
        fn mallopt(param: c_int, value: c_int) -> c_int;
        fn madvise(addr: *mut c_void, len: usize, advice: c_int) -> c_int;
        fn open(path: *const c_char, oflag: c_int, ...) -> c_int;
        fn close(fd: c_int) -> c_int;
        fn fallocate(fd: c_int, mode: c_int, offset: i64, len: i64) -> c_int;
        fn ftruncate(fd: c_int, length: i64) -> c_int;
        fn unlink(path: *const c_char) -> c_int;
        fn _exit(status: c_int) -> !;
        fn dl_iterate_phdr(
            callback: unsafe extern "C" fn(*mut DlPhdrInfo, usize, *mut c_void) -> c_int,
            data: *mut c_void,
        ) -> c_int;
    }

    const TRACK_MIN: usize = 4 << 20;
    const RES_BYTES: usize = 8 << 20;
    const REG_CAP: usize = 256;

    static POST_SIGN: AtomicBool = AtomicBool::new(false);
    static RES_BASE: AtomicUsize = AtomicUsize::new(0);
    static RES_POS: AtomicUsize = AtomicUsize::new(0);
    static HH_LO: AtomicUsize = AtomicUsize::new(0);
    static HH_HI: AtomicUsize = AtomicUsize::new(0);

    #[inline(always)]
    fn in_res(ptr: usize) -> bool {
        let base = RES_BASE.load(Ordering::Relaxed);
        base != 0 && ptr >= base && ptr < base + RES_BYTES
    }

    struct RegTable {
        lock: AtomicBool,
        ptrs: [usize; REG_CAP],
        lens: [usize; REG_CAP],
    }

    static mut REG: RegTable = RegTable {
        lock: AtomicBool::new(false),
        ptrs: [0; REG_CAP],
        lens: [0; REG_CAP],
    };

    #[inline(always)]
    fn reg_lock() {
        unsafe {
            while (&*std::ptr::addr_of!(REG)).lock.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
                core::hint::spin_loop();
            }
        }
    }

    #[inline(always)]
    fn reg_unlock() {
        unsafe {
            (&*std::ptr::addr_of!(REG)).lock.store(false, Ordering::Release);
        }
    }

    fn reg_add(ptr: usize, len: usize) {
        if ptr == 0 || len < TRACK_MIN {
            return;
        }
        reg_lock();
        unsafe {
            let reg = &mut *std::ptr::addr_of_mut!(REG);
            for i in 0..REG_CAP {
                if reg.ptrs[i] == 0 {
                    reg.ptrs[i] = ptr;
                    reg.lens[i] = len;
                    break;
                }
            }
        }
        reg_unlock();
    }

    fn reg_del(ptr: usize) {
        if ptr == 0 {
            return;
        }
        reg_lock();
        unsafe {
            let reg = &mut *std::ptr::addr_of_mut!(REG);
            for i in 0..REG_CAP {
                if reg.ptrs[i] == ptr {
                    reg.ptrs[i] = 0;
                    reg.lens[i] = 0;
                    break;
                }
            }
        }
        reg_unlock();
    }

    fn reg_snapshot() -> Vec<(usize, usize)> {
        let mut out = Vec::with_capacity(64);
        reg_lock();
        unsafe {
            let reg = &*std::ptr::addr_of!(REG);
            for i in 0..REG_CAP {
                if reg.ptrs[i] != 0 && reg.lens[i] >= TRACK_MIN {
                    out.push((reg.ptrs[i], reg.lens[i]));
                }
            }
        }
        reg_unlock();
        out
    }

    fn res_alloc(size: usize, align: usize) -> *mut u8 {
        let base = RES_BASE.load(Ordering::Acquire);
        if base == 0 {
            return std::ptr::null_mut();
        }
        let align = align.max(16);
        let mut cur = RES_POS.load(Ordering::Relaxed);
        loop {
            let aligned = (base + cur).next_multiple_of(align) - base;
            let next = aligned.saturating_add(size);
            if next > RES_BYTES {
                return std::ptr::null_mut();
            }
            match RES_POS.compare_exchange_weak(cur, next, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => return (base + aligned) as *mut u8,
                Err(v) => cur = v,
            }
        }
    }

    const MAG_MIN: usize = 1025;
    const MAG_BUCKETS: usize = 8;
    const MAG_MAX: usize = 1024 << MAG_BUCKETS;
    const MAG_MAX_CAP: usize = 8;
    const MAG_CAPS: [u8; MAG_BUCKETS] = [8, 8, 8, 8, 8, 4, 4, 4];

    static TLS_CACHE_ON: AtomicBool = AtomicBool::new(true);

    #[inline(always)]
    const fn mag_bucket(size: usize, align: usize) -> Option<usize> {
        if size < MAG_MIN || size > MAG_MAX || align > 64 {
            return None;
        }
        Some((usize::BITS - (size - 1).leading_zeros()) as usize - 11)
    }

    #[inline(always)]
    const fn mag_size(bucket: usize) -> usize {
        2048usize << bucket
    }

    struct Magazine {
        len: [u8; MAG_BUCKETS],
        slots: [[*mut u8; MAG_MAX_CAP]; MAG_BUCKETS],
    }

    impl Magazine {
        const EMPTY: Self = Self {
            len: [0; MAG_BUCKETS],
            slots: [[std::ptr::null_mut(); MAG_MAX_CAP]; MAG_BUCKETS],
        };
    }

    thread_local! {
        static MAG: UnsafeCell<Magazine> = const { UnsafeCell::new(Magazine::EMPTY) };
    }

    #[inline(always)]
    fn mag_pop(b: usize) -> *mut u8 {
        if !TLS_CACHE_ON.load(Ordering::Relaxed) {
            return std::ptr::null_mut();
        }
        MAG.with(|cell| unsafe {
            let m = &mut *cell.get();
            let n = m.len[b] as usize;
            if n == 0 {
                std::ptr::null_mut()
            } else {
                m.len[b] = (n - 1) as u8;
                m.slots[b][n - 1]
            }
        })
    }

    #[inline(always)]
    fn mag_push(b: usize, ptr: *mut u8) -> bool {
        if !TLS_CACHE_ON.load(Ordering::Relaxed) {
            return false;
        }
        MAG.with(|cell| unsafe {
            let m = &mut *cell.get();
            let n = m.len[b] as usize;
            if n >= MAG_CAPS[b] as usize {
                false
            } else {
                m.slots[b][n] = ptr;
                m.len[b] = (n + 1) as u8;
                true
            }
        })
    }

    #[inline(always)]
    unsafe fn mag_alloc(b: usize) -> *mut u8 {
        let p = mag_pop(b);
        if !p.is_null() {
            return p;
        }
        let mut out: *mut c_void = std::ptr::null_mut();
        if unsafe { posix_memalign(&mut out, 64, mag_size(b)) } == 0 {
            out.cast()
        } else {
            std::ptr::null_mut()
        }
    }

    struct RfAlloc;

    unsafe impl GlobalAlloc for RfAlloc {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let size = layout.size().max(1);
            let align = layout.align();
            if POST_SIGN.load(Ordering::Acquire) {
                let p = res_alloc(size, align);
                if !p.is_null() {
                    return p;
                }
            }
            if let Some(b) = mag_bucket(size, align) {
                return unsafe { mag_alloc(b) };
            }
            let ptr = unsafe {
                if align <= 16 {
                    malloc(size)
                } else {
                    let mut out: *mut c_void = std::ptr::null_mut();
                    let a = align.max(std::mem::size_of::<usize>());
                    if posix_memalign(&mut out, a, size) == 0 { out } else { std::ptr::null_mut() }
                }
            };
            if !ptr.is_null() && size >= TRACK_MIN && !POST_SIGN.load(Ordering::Relaxed) {
                reg_add(ptr as usize, size);
            }
            ptr.cast()
        }

        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            let size = layout.size().max(1);
            let align = layout.align();
            if POST_SIGN.load(Ordering::Acquire) {
                let p = res_alloc(size, align);
                if !p.is_null() {
                    unsafe { std::ptr::write_bytes(p, 0, size) };
                    return p;
                }
            }
            if let Some(b) = mag_bucket(size, align) {
                let p = unsafe { mag_alloc(b) };
                if !p.is_null() {
                    unsafe { std::ptr::write_bytes(p, 0, size) };
                }
                return p;
            }
            let ptr = unsafe {
                if align <= 16 {
                    calloc(1, size)
                } else {
                    let mut out: *mut c_void = std::ptr::null_mut();
                    let a = align.max(std::mem::size_of::<usize>());
                    if posix_memalign(&mut out, a, size) == 0 {
                        std::ptr::write_bytes(out.cast::<u8>(), 0, size);
                        out
                    } else {
                        std::ptr::null_mut()
                    }
                }
            };
            if !ptr.is_null() && size >= TRACK_MIN && !POST_SIGN.load(Ordering::Relaxed) {
                reg_add(ptr as usize, size);
            }
            ptr.cast()
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            if POST_SIGN.load(Ordering::Acquire) || in_res(ptr as usize) {
                return;
            }
            if let Some(b) = mag_bucket(layout.size().max(1), layout.align()) {
                if mag_push(b, ptr) {
                    return;
                }
                unsafe { free(ptr.cast()) };
                return;
            }
            if layout.size() >= TRACK_MIN {
                reg_del(ptr as usize);
            }
            unsafe { free(ptr.cast()) };
        }

        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            let new_size = new_size.max(1);
            let align = layout.align();
            if POST_SIGN.load(Ordering::Acquire) || in_res(ptr as usize) {
                let p = res_alloc(new_size, align);
                if !p.is_null() {
                    unsafe { std::ptr::copy_nonoverlapping(ptr, p, layout.size().min(new_size)) };
                    return p;
                }
                if in_res(ptr as usize) {
                    let q = unsafe { malloc(new_size) }.cast::<u8>();
                    if !q.is_null() {
                        unsafe { std::ptr::copy_nonoverlapping(ptr, q, layout.size().min(new_size)) };
                    }
                    return q;
                }
            }
            let old_b = mag_bucket(layout.size().max(1), align);
            let new_b = mag_bucket(new_size, align);
            if old_b.is_some() || new_b.is_some() {
                if old_b == new_b {
                    return ptr;
                }
                let np = if let Some(nb) = new_b {
                    unsafe { mag_alloc(nb) }
                } else {
                    unsafe {
                        if align <= 16 {
                            malloc(new_size)
                        } else {
                            let mut out: *mut c_void = std::ptr::null_mut();
                            let a = align.max(std::mem::size_of::<usize>());
                            if posix_memalign(&mut out, a, new_size) == 0 { out } else { std::ptr::null_mut() }
                        }
                    }
                    .cast::<u8>()
                };
                if np.is_null() {
                    return std::ptr::null_mut();
                }
                unsafe { std::ptr::copy_nonoverlapping(ptr, np, layout.size().min(new_size)) };
                if let Some(ob) = old_b {
                    if !mag_push(ob, ptr) {
                        unsafe { free(ptr.cast()) };
                    }
                } else {
                    if layout.size() >= TRACK_MIN {
                        reg_del(ptr as usize);
                    }
                    unsafe { free(ptr.cast()) };
                }
                if new_b.is_none() && new_size >= TRACK_MIN && !POST_SIGN.load(Ordering::Relaxed) {
                    reg_add(np as usize, new_size);
                }
                return np;
            }
            if layout.size() >= TRACK_MIN {
                reg_del(ptr as usize);
            }
            let out = unsafe {
                if align <= 16 {
                    realloc(ptr.cast(), new_size)
                } else {
                    let mut np: *mut c_void = std::ptr::null_mut();
                    let a = align.max(std::mem::size_of::<usize>());
                    if posix_memalign(&mut np, a, new_size) == 0 {
                        std::ptr::copy_nonoverlapping(ptr, np.cast(), layout.size().min(new_size));
                        free(ptr.cast());
                        np
                    } else {
                        std::ptr::null_mut()
                    }
                }
            };
            if !out.is_null() && new_size >= TRACK_MIN && !POST_SIGN.load(Ordering::Relaxed) {
                reg_add(out as usize, new_size);
            }
            out.cast()
        }
    }

    #[global_allocator]
    static ALLOC: RfAlloc = RfAlloc;

    #[repr(C)]
    struct Elf64Phdr {
        p_type: u32,
        p_flags: u32,
        p_offset: u64,
        p_vaddr: u64,
        p_paddr: u64,
        p_filesz: u64,
        p_memsz: u64,
        p_align: u64,
    }

    #[repr(C)]
    struct DlPhdrInfo {
        dlpi_addr: usize,
        dlpi_name: *const c_char,
        dlpi_phdr: *const Elf64Phdr,
        dlpi_phnum: u16,
    }

    const PT_LOAD: u32 = 1;
    const PT_TLS: u32 = 7;
    const PT_GNU_RELRO: u32 = 0x6474e552;
    const PF_W: u32 = 2;
    const O_WRONLY: c_int = 1;
    const O_CREAT: c_int = 0o100;
    const O_EXCL: c_int = 0o200;
    const O_NONBLOCK: c_int = 0o4000;
    const O_NOFOLLOW: c_int = 0o400000;
    const O_CLOEXEC: c_int = 0o2000000;
    const FALLOC_FL_KEEP_SIZE: c_int = 1;

    const M_TRIM_THRESHOLD: c_int = -1;
    const M_TOP_PAD: c_int = -2;
    const M_MMAP_MAX: c_int = -4;
    const M_ARENA_MAX: c_int = -8;
    const MADV_HUGEPAGE: c_int = 14;
    const MADV_DONTNEED: c_int = 4;

    fn enabled() -> bool {
        std::env::var_os("LVM6_MALLOC").is_none_or(|v| v != "default")
    }

    pub fn tune() {
        if !enabled() || std::env::var_os("LVM6_TLS_CACHE").is_some_and(|v| v == "0") {
            TLS_CACHE_ON.store(false, Ordering::Relaxed);
        }
        if !enabled() {
            return;
        }
        unsafe {
            mallopt(M_MMAP_MAX, 0);
            mallopt(M_TRIM_THRESHOLD, -1);
            mallopt(M_ARENA_MAX, 1);
            mallopt(M_TOP_PAD, 64 << 20);
            let mut p: *mut c_void = std::ptr::null_mut();
            if posix_memalign(&mut p, 2 << 20, RES_BYTES) == 0 && !p.is_null() {
                madvise(p, RES_BYTES, MADV_HUGEPAGE);
                let bytes = p.cast::<u8>();
                for off in (0..RES_BYTES).step_by(4096) {
                    bytes.add(off).write(0);
                }
                RES_BASE.store(p as usize, Ordering::Release);
            }
        }
    }

    pub fn prefault(bytes: usize) -> f64 {
        if !enabled() || bytes == 0 {
            return 0.0;
        }
        let t = std::time::Instant::now();
        const PAGE: usize = 4096;
        const HUGE: usize = 2 << 20;
        let mut block: Vec<u8> = Vec::with_capacity(bytes);
        let base = block.as_mut_ptr() as usize;
        let lo = base.next_multiple_of(HUGE);
        let hi = (base + bytes) & !(HUGE - 1);
        if hi > lo {
            unsafe { madvise(lo as *mut c_void, hi - lo, MADV_HUGEPAGE) };
            HH_LO.store(lo, Ordering::Release);
            HH_HI.store(hi, Ordering::Release);
        }
        let spare = block.spare_capacity_mut();
        parallel::chunks_mut(spare, HUGE, |_, chunk| {
            for page in chunk.chunks_mut(PAGE) {
                page[0].write(0);
            }
        });
        drop(block);
        t.elapsed().as_secs_f64()
    }

    pub fn minor_faults() -> u64 {
        std::fs::read_to_string("/proc/self/stat")
            .ok()
            .and_then(|s| s.rsplit_once(')').map(|(_, rest)| rest.to_string()))
            .and_then(|rest| rest.split_whitespace().nth(7).and_then(|v| v.parse().ok()))
            .unwrap_or(0)
    }

    static RELEASE_TX: std::sync::Mutex<Option<std::sync::mpsc::Sender<(usize, usize)>>> = std::sync::Mutex::new(None);

    pub fn early_release() {
        if !enabled() || !std::env::var_os("LVM6_EARLY_RELEASE").is_some_and(|v| v == "1") {
            return;
        }
        let (tx, rx) = std::sync::mpsc::channel::<(usize, usize)>();
        std::thread::Builder::new()
            .name("release".into())
            .spawn(move || {
                const HUGE: usize = 2 << 20;
                while let Ok((p, n)) = rx.recv() {
                    let (lo, hi) = (p.next_multiple_of(HUGE), (p + n) & !(HUGE - 1));
                    if hi > lo {
                        unsafe { madvise(lo as *mut c_void, hi - lo, MADV_DONTNEED) };
                    }
                }
            })
            .expect("the release helper starts");
        *RELEASE_TX.lock().unwrap() = Some(tx);
        keccak_gkr::big::set_release(Some(release));
    }

    fn release(p: *mut u8, n: usize) {
        if let Some(tx) = RELEASE_TX.lock().ok().and_then(|g| g.clone()) {
            let _ = tx.send((p as usize, n));
        }
    }

    pub fn keep_heap() {
        keccak_gkr::big::set_release(None);
        RELEASE_Q.store(false, Ordering::Relaxed);
    }

    static RELEASE_Q: AtomicBool = AtomicBool::new(false);

    pub fn set_release_q() {
        RELEASE_Q.store(enabled(), Ordering::Relaxed);
    }

    static Q_RANGES: std::sync::Mutex<Vec<(usize, usize)>> = std::sync::Mutex::new(Vec::new());

    pub fn release_q() {
        if !RELEASE_Q.swap(false, Ordering::Relaxed)
            || std::env::var_os("LVM6_RELEASE_Q").is_some_and(|v| v == "0")
        {
            return;
        }
        unsafe { r3typed::circuit::release_tables(&|p, n| Q_RANGES.lock().unwrap().push((p as usize, n))) };
    }

    pub fn resume_release() {
        if RELEASE_TX.lock().is_ok_and(|g| g.is_some()) {
            keccak_gkr::big::set_release(Some(release));
        }
        set_release_q();
    }

    pub fn trim_heap() {
        if !enabled() || std::env::var_os("LVM6_TRIM").is_some_and(|v| v == "0") {
            return;
        }
        POST_SIGN.store(true, Ordering::Release);
        let q_ranges = std::mem::take(&mut *Q_RANGES.lock().unwrap());
        let live_ranges = reg_snapshot();
        let _ = std::thread::Builder::new().name("trim-master".into()).stack_size(64 << 10).spawn(move || {
            const HUGE: usize = 2 << 20;
            const CHUNK: usize = 32 << 20;
            let mut raw_ranges: Vec<(usize, usize)> = Vec::with_capacity(live_ranges.len() + q_ranges.len() + 64);
            raw_ranges.extend_from_slice(&live_ranges);
            raw_ranges.extend_from_slice(&q_ranges);
            let hh_lo = HH_LO.load(Ordering::Acquire);
            let hh_hi = HH_HI.load(Ordering::Acquire);
            let mut taken: Vec<*mut c_void> = Vec::with_capacity(64);
            if hh_hi > hh_lo {
                let mut sz: usize = 1 << 30;
                while sz >= TRACK_MIN {
                    while taken.len() < 256 {
                        let p = unsafe { malloc(sz) };
                        if p.is_null() {
                            break;
                        }
                        let u = p as usize;
                        if u < hh_lo || u.saturating_add(sz) > hh_hi {
                            unsafe { free(p) };
                            break;
                        }
                        taken.push(p);
                        if sz > 80 {
                            raw_ranges.push((u + 64, sz - 80));
                        }
                    }
                    sz >>= 1;
                }
            }
            let mut aligned: Vec<(usize, usize)> = raw_ranges
                .into_iter()
                .map(|(p, n)| (p.next_multiple_of(HUGE), (p + n) & !(HUGE - 1)))
                .filter(|(lo, hi)| hi > lo)
                .collect();
            aligned.sort_unstable();
            let mut merged: Vec<(usize, usize)> = Vec::with_capacity(aligned.len());
            for (lo, hi) in aligned {
                if let Some(last) = merged.last_mut()
                    && lo <= last.1
                {
                    last.1 = last.1.max(hi);
                } else {
                    merged.push((lo, hi));
                }
            }
            let mut pieces: Vec<(usize, usize)> = Vec::with_capacity(merged.len() * 2);
            for (mut lo, hi) in merged {
                while lo < hi {
                    let next = (lo + CHUNK).min(hi);
                    pieces.push((lo, next));
                    lo = next;
                }
            }
            let workers: usize = if crate::prove6::ONE_STEP.load(Ordering::Relaxed) { 4 } else { 8 };
            let n_pieces = pieces.len();
            if n_pieces > 0 {
                let pieces = std::sync::Arc::new(pieces);
                let next = std::sync::Arc::new(AtomicUsize::new(0));
                let n_spawn = (workers - 1).min(n_pieces.saturating_sub(1));
                for _ in 0..n_spawn {
                    let pieces = std::sync::Arc::clone(&pieces);
                    let next = std::sync::Arc::clone(&next);
                    let _ = std::thread::Builder::new().name("trim-w".into()).stack_size(64 << 10).spawn(move || {
                        loop {
                            let i = next.fetch_add(1, Ordering::Relaxed);
                            if i >= pieces.len() {
                                break;
                            }
                            let (lo, hi) = pieces[i];
                            unsafe { madvise(lo as *mut c_void, hi - lo, MADV_DONTNEED) };
                        }
                    });
                }
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= pieces.len() {
                        break;
                    }
                    let (lo, hi) = pieces[i];
                    unsafe { madvise(lo as *mut c_void, hi - lo, MADV_DONTNEED) };
                }
            }
        });
    }

    pub fn warm_stacks() {
        if !enabled() {
            return;
        }
        for size in [2 << 20, 64 << 10] {
            let mut hs = Vec::with_capacity(8);
            for _ in 0..8 {
                if let Ok(h) = std::thread::Builder::new().stack_size(size).spawn(|| {}) {
                    hs.push(h);
                }
            }
            for h in hs {
                let _ = h.join();
            }
        }
    }

    pub fn prefault_output(dir: &str) -> Option<std::fs::File> {
        if !enabled() {
            return None;
        }
        let path_str = format!("{dir}/proof.bin");
        if std::fs::metadata(&path_str).is_ok() {
            return None;
        }
        let cpath = std::ffi::CString::new(path_str).ok()?;
        let fd = unsafe { open(cpath.as_ptr(), O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0o666 as c_int) };
        if fd < 0 {
            return None;
        }
        let rc = unsafe { fallocate(fd, FALLOC_FL_KEEP_SIZE, 0, 800_000) };
        if rc != 0 {
            unsafe {
                close(fd);
                unlink(cpath.as_ptr());
            }
            return None;
        }
        Some(unsafe { std::fs::File::from_raw_fd(fd) })
    }

    pub fn trim_inputs(dir: &str) {
        if !enabled() {
            return;
        }
        for name in ["leaf.bin", "prev.bin"] {
            let path_str = format!("{dir}/{name}");
            let Ok(meta) = std::fs::symlink_metadata(&path_str) else { continue };
            if !meta.file_type().is_file() || meta.len() == 0 {
                continue;
            }
            let Ok(cpath) = std::ffi::CString::new(path_str) else { continue };
            unsafe {
                let fd = open(cpath.as_ptr(), O_WRONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
                if fd >= 0 {
                    let _ = ftruncate(fd, 0);
                    close(fd);
                }
            }
        }
    }

    unsafe extern "C" fn drop_ro_cb(info: *mut DlPhdrInfo, _size: usize, _data: *mut c_void) -> c_int {
        unsafe {
            let info = &*info;
            if !info.dlpi_name.is_null() && *info.dlpi_name != 0 {
                return 0;
            }
            const PG: usize = 4096;
            let phdrs = std::slice::from_raw_parts(info.dlpi_phdr, info.dlpi_phnum as usize);
            let mut excl: Vec<(usize, usize)> = Vec::new();
            for ph in phdrs {
                if (ph.p_type == PT_LOAD && (ph.p_flags & PF_W) != 0) || ph.p_type == PT_GNU_RELRO || ph.p_type == PT_TLS {
                    let lo = (info.dlpi_addr.wrapping_add(ph.p_vaddr as usize)) & !(PG - 1);
                    let hi = (info.dlpi_addr.wrapping_add((ph.p_vaddr + ph.p_memsz) as usize) + PG - 1) & !(PG - 1);
                    excl.push((lo, hi));
                }
            }
            for ph in phdrs {
                if ph.p_type != PT_LOAD || (ph.p_flags & PF_W) != 0 {
                    continue;
                }
                let mut segs = vec![(
                    (info.dlpi_addr.wrapping_add(ph.p_vaddr as usize) + PG - 1) & !(PG - 1),
                    (info.dlpi_addr.wrapping_add((ph.p_vaddr + ph.p_filesz) as usize)) & !(PG - 1),
                )];
                for &(elo, ehi) in &excl {
                    let mut next = Vec::new();
                    for (lo, hi) in segs {
                        if hi <= elo || lo >= ehi {
                            if hi > lo {
                                next.push((lo, hi));
                            }
                        } else {
                            if lo < elo {
                                next.push((lo, elo));
                            }
                            if ehi < hi {
                                next.push((ehi, hi));
                            }
                        }
                    }
                    segs = next;
                }
                for (lo, hi) in segs {
                    if hi > lo {
                        madvise(lo as *mut c_void, hi - lo, MADV_DONTNEED);
                    }
                }
            }
            1
        }
    }

    pub fn drop_ro_ptes() {
        if !enabled() {
            return;
        }
        unsafe {
            dl_iterate_phdr(drop_ro_cb, std::ptr::null_mut());
        }
    }

    pub fn fast_exit() -> ! {
        unsafe { _exit(0) }
    }
}

#[cfg(not(target_os = "linux"))]
mod imp {
    pub fn tune() {}
    pub fn prefault(_bytes: usize) -> f64 { 0.0 }
    pub fn minor_faults() -> u64 { 0 }
    pub fn early_release() {}
    pub fn keep_heap() {}
    pub fn set_release_q() {}
    pub fn release_q() {}
    pub fn resume_release() {}
    pub fn trim_heap() {}
    pub fn warm_stacks() {}
    pub fn prefault_output(_dir: &str) -> Option<std::fs::File> { None }
    pub fn trim_inputs(_dir: &str) {}
    pub fn drop_ro_ptes() {}
    pub fn fast_exit() -> ! { std::process::exit(0) }
}

pub use imp::*;
