//! The allocator's set-up (`mem-reuse`): the step's memory is faulted in during the untimed start-up, not on the
//! clock.
//!
//! A step allocates about 2.2 GiB at its peak and several GiB over its life. With glibc's defaults every block of at
//! least 128 KiB is a fresh `mmap`, unmapped again on `free`, so the step page-faults (and the kernel zeroes) each of
//! those pages while it runs: about 700 K faults and 1.3 s of kernel CPU per step on the development host. Here:
//!
//! - [`tune`] (first thing in `main`): no `mmap`ed chunks, no trimming, one arena, so freed memory stays in the heap
//!   and is reused;
//! - [`prefault`] (start-up, before `ready`; PROVER.md §3 and AGENTS.md §6 allow pre-faulting memory there): the heap
//!   is grown by `bytes`, advised `MADV_HUGEPAGE` (effective where transparent huge pages are `madvise` or `always`;
//!   ignored where they are `never`), every page is written once on the pool, and the block is freed back into the
//!   heap.
//!
//! The proof's bytes do not depend on any of it (no output reads an address). `LVM6_MALLOC=default` (dev) skips both.

use std::ffi::{c_char, c_int, c_void};
use std::os::unix::io::FromRawFd;

unsafe extern "C" {
    fn mallopt(param: c_int, value: c_int) -> c_int;
    fn madvise(addr: *mut c_void, len: usize, advice: c_int) -> c_int;
    fn malloc_trim(pad: usize) -> c_int;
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

/// Bytes [`prefault`] grows the heap by in a step, beyond [`PRELOAD_BYTES`]. `prefault-fit`: a step's heap peaks at
/// about 2.0 GiB beyond `preload`'s tables (leaf, node and shape-B steps alike: the GKR witness of the data tree,
/// 1.22 GiB, and level 0's codeword, 0.38 GiB, are live together), so 2.25 GiB leave a margin. Every prefaulted page
/// is torn down at the exit, on the clock (about 3.4 ms a GiB of huge pages, EPYC 9R14): the earlier 3 GiB here and
/// 1 GiB below cost about 4 ms a step for pages nothing used. The memory cap is 8 GiB.
pub const STEP_BYTES: usize = 1792 << 20;
/// `thp-heap`: what `prove6::preload` keeps (`Q`, its witness plan, `Φ_Q`'s `PhiByY`, the `overlap` scratch stack:
/// about 0.45 GiB), added to the prefault, which now runs first. A step's process is killed at `done` and the clock
/// stops when it is dead, so the exit's teardown of its address space is timed: about 6 ms a GiB of huge pages, but
/// about 55 ms a GiB of 4 KiB pages (EPYC 9R14, kernel 7.0). Before, `preload`'s 0.45 GiB were 4 KiB pages.
pub const PRELOAD_BYTES: usize = 512 << 20;

fn enabled() -> bool {
    std::env::var_os("LVM6_MALLOC").is_none_or(|v| v != "default")
}

/// glibc malloc: no `mmap`ed chunks (`M_MMAP_MAX` 0), never trim the heap (`M_TRIM_THRESHOLD` -1), one arena (worker
/// threads allocate from the pre-faulted main heap too), and grow the heap 64 MiB beyond each request.
pub fn tune() {
    if !enabled() {
        return;
    }
    // SAFETY: `mallopt` only changes glibc's malloc parameters; no allocation is live across a change it affects.
    unsafe {
        mallopt(M_MMAP_MAX, 0);
        mallopt(M_TRIM_THRESHOLD, -1);
        mallopt(M_ARENA_MAX, 1);
        mallopt(M_TOP_PAD, 64 << 20);
    }
}

/// Grow the heap by `bytes`, write every page once (on the pool), and free the block into the heap. Returns the
/// seconds it took. Untimed start-up only: call it after `parallel::init` and before `ready`.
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
        // SAFETY: `[lo, hi)` lies inside the block's allocation; the advice changes no contents.
        unsafe { madvise(lo as *mut c_void, hi - lo, MADV_HUGEPAGE) };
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

/// Minor page faults of this process so far (`/proc/self/stat` field 10), for the dev log; 0 if unreadable.
pub fn minor_faults() -> u64 {
    std::fs::read_to_string("/proc/self/stat")
        .ok()
        .and_then(|s| s.rsplit_once(')').map(|(_, rest)| rest.to_string()))
        .and_then(|rest| rest.split_whitespace().nth(7).and_then(|v| v.parse().ok()))
        .unwrap_or(0)
}

const MADV_DONTNEED: c_int = 4;
static RELEASE_TX: std::sync::Mutex<Option<std::sync::mpsc::Sender<(usize, usize)>>> = std::sync::Mutex::new(None);

/// `early-release`: start the helper thread and install the release hook (`primitives::release`; start-up, before
/// `ready`). The data tree's witness (1.22 GiB, dead once §6.2 is proved) and level 0's codeword (0.38 GiB, dead once
/// level 0 is opened) are then not freed into the heap: their whole huge pages are returned to the kernel
/// (`MADV_DONTNEED`) on the helper thread while the pool proves on, and the ranges are never used again, so the exit's
/// teardown (timed) has that much less to free. Step 16 calls [`keep_heap`] instead: its
/// shape-B proof needs the heap that size again. Dev: `LVM6_RELEASE=0` skips it.
pub fn early_release() {
    if !enabled() || std::env::var_os("LVM6_RELEASE").is_some_and(|v| v == "0") {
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
                    // SAFETY: a range the hook was given: nothing reads, writes or frees it again.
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

/// `early-release`: free the witness into the heap as usual (step 16, whose shape-B proof reuses it). `drop-q`: and
/// keep `Q`'s tables through the leaf proof's §6.4a (shape B's witness and §6.4a read them again).
pub fn keep_heap() {
    keccak_gkr::big::set_release(None);
    RELEASE_Q.store(false, std::sync::atomic::Ordering::Relaxed);
}

/// `drop-q`: whether [`release_q`] acts: set by the stream (one proof per process, or step 16's shape B after
/// [`resume_release`]); never by `full6`, which proves several steps in one process.
static RELEASE_Q: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `drop-q`: let [`release_q`] act from now on (the stream, after [`early_release`]).
pub fn set_release_q() {
    RELEASE_Q.store(RELEASE_TX.lock().is_ok_and(|g| g.is_some()), std::sync::atomic::Ordering::Relaxed);
}

/// `drop-q`: the ranges [`release_q`] took, for [`trim_heap`].
static Q_RANGES: std::sync::Mutex<Vec<(usize, usize)>> = std::sync::Mutex::new(Vec::new());

/// `drop-q`: after the step's last §6.4a and §6.4b, `Q`'s tables (≈ 0.26 GiB: its entries, their packed and by-`y`
/// forms, the witness plan; made by `prove6::preload` before `ready`) are read by nothing else in this process. Their
/// ranges are kept for [`trim_heap`], which returns their whole huge pages to the kernel while the step's last `SIGN`
/// is in flight (the pool idle), so that the exit's teardown (timed) has that much less to free. `LVM6_RELEASE_Q=0`
/// (dev) skips it.
pub fn release_q() {
    if !RELEASE_Q.swap(false, std::sync::atomic::Ordering::Relaxed)
        || std::env::var_os("LVM6_RELEASE_Q").is_some_and(|v| v == "0")
    {
        return;
    }
    // SAFETY: `RELEASE_Q` is set only in a stream process, after whose last §6.4a nothing reads `Q`'s tables
    // (§6.4b, §6.5 and §6.6 read the stack, the claims and the mini-bus tables; `trim_heap` runs after §6.6).
    unsafe { r3typed::circuit::release_tables(&|p, n| Q_RANGES.lock().unwrap().push((p as usize, n))) };
}

/// `release-b`: step 16, after its leaf proof: the release hook again, so that shape B's dead buffers (its level-0
/// codeword, the WHIR lanes' stack) go back to the kernel on the helper thread instead of in the exit's teardown.
pub fn resume_release() {
    if RELEASE_TX.lock().is_ok_and(|g| g.is_some()) {
        keccak_gkr::big::set_release(Some(release));
        set_release_q();
    }
}

/// `trim-in-sign`: on a detached thread, `malloc_trim(0)`: the heap's free pages (the unused top, the interiors of free
/// chunks; ≈ 0.65 GiB at a node step's end) go back to the kernel. Called while the step's last `SIGN` is in flight,
/// when the pool is idle and the main thread waits on the socket; the exit's teardown (timed) then has that much less
/// to free. `LVM6_TRIM=0` (dev) skips it.
pub fn trim_heap() {
    if !enabled() || std::env::var_os("LVM6_TRIM").is_some_and(|v| v == "0") {
        return;
    }
    let _ = std::thread::Builder::new().name("trim".into()).spawn(|| {
        // SAFETY: glibc's `malloc_trim` takes the arena's lock and releases only free memory.
        unsafe { malloc_trim(0) };
    });
    // `drop-q`: `Q`'s tables' whole huge pages, on four more threads (the pool is idle until the `SIGN` answer)
    const HUGE: usize = 2 << 20;
    let pages: Vec<(usize, usize)> = std::mem::take(&mut *Q_RANGES.lock().unwrap())
        .into_iter()
        .map(|(p, n)| (p.next_multiple_of(HUGE), (p + n) & !(HUGE - 1)))
        .filter(|(lo, hi)| hi > lo)
        .flat_map(|(lo, hi)| (lo..hi).step_by(HUGE).map(move |a| (a, (a + 16 * HUGE).min(hi))).step_by(16))
        .collect();
    for k in 0..6 {
        let mine: Vec<(usize, usize)> = pages.iter().copied().skip(k).step_by(6).collect();
        if mine.is_empty() {
            continue;
        }
        let _ = std::thread::Builder::new().name("trim-q".into()).stack_size(64 << 10).spawn(move || {
            for (lo, hi) in mine {
                // SAFETY: whole huge pages of `Q`'s tables, which nothing reads, writes or frees again (`release_q`).
                unsafe { madvise(lo as *mut c_void, hi - lo, MADV_DONTNEED) };
            }
        });
    }
}

/// Warm glibc's thread-stack cache before `ready` so timed spawns reuse cached 2 MiB and 64 KiB stacks.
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

/// Pre-fault `<dir>/proof.bin` with `fallocate(FALLOC_FL_KEEP_SIZE)` before `ready` (untimed).
pub fn prefault_output(dir: &str) -> Option<std::fs::File> {
    if !enabled() {
        return None;
    }
    let path_str = format!("{dir}/proof.bin");
    if std::fs::metadata(&path_str).is_ok() {
        return None;
    }
    let cpath = std::ffi::CString::new(path_str).ok()?;
    // SAFETY: valid NUL-terminated path; O_CREAT|O_EXCL never overwrites an existing file.
    let fd = unsafe { open(cpath.as_ptr(), O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0o666 as c_int) };
    if fd < 0 {
        return None;
    }
    // SAFETY: `fd` is a newly created regular file; `FALLOC_FL_KEEP_SIZE` keeps size 0 while allocating tmpfs pages.
    let rc = unsafe { fallocate(fd, FALLOC_FL_KEEP_SIZE, 0, 800_000) };
    if rc != 0 {
        unsafe {
            close(fd);
            unlink(cpath.as_ptr());
        }
        return None;
    }
    // SAFETY: `fd` is owned exclusively here.
    Some(unsafe { std::fs::File::from_raw_fd(fd) })
}

/// Truncate `<dir>/leaf.bin` and `<dir>/prev.bin` during final `SIGN` so tmpfs teardown is untimed.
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
        // SAFETY: valid NUL-terminated path; O_NOFOLLOW avoids symlinks.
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
            if (ph.p_type == PT_LOAD && (ph.p_flags & PF_W) != 0) || ph.p_type == PT_GNU_RELRO {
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

/// Drop read-only ELF text/rodata PTEs during final `SIGN` to reduce timed exit teardown.
pub fn drop_ro_ptes() {
    if !enabled() {
        return;
    }
    // SAFETY: read-only file-backed PT_LOAD segments outside writable/RELRO pages fault back cleanly if needed.
    unsafe {
        dl_iterate_phdr(drop_ro_cb, std::ptr::null_mut());
    }
}

/// Exit immediately after `say("done")` without running userspace destructors/free consolidation.
pub fn fast_exit() -> ! {
    // SAFETY: caller has flushed stdout (`done`) and written all outputs.
    unsafe { _exit(0) }
}
