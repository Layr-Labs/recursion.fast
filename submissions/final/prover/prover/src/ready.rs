//! `fault-ready` (U): page faults the timed part would take, taken before `ready` instead (PROVER.md §3: start-up is
//! untimed; AGENTS.md §6: "pre-fault memory, build tables, map and page in" are allowed there). None of it depends on
//! the request's inputs, and nothing here changes a byte any output reads.
//!
//! Measured on a node step (perf `page-faults` after `go`, stage5): ~300 minor faults: ~110 on the binary's text and
//! read-only data (first execution of the proving code), ~150 on the pool workers' stacks (their first deep frames,
//! ~21 pages each), ~28 on the main thread's stack, ~10 on `.data`/`.bss`. Here, before `ready`:
//!
//! - [`touch_stacks`]: `LVM6_FR_STACK_KIB` (default 128) KiB of stack written on every pool thread and on the main
//!   thread: about the depth the timed part uses, so the exit (timed) frees no more stack pages than before;
//! - [`populate_image`]: the writable segment's pages after RELRO (`.data`, `.bss`) made private now
//!   (`MADV_POPULATE_WRITE`, contents unchanged). The read-only segments are NOT populated by default
//!   (`LVM6_FR_RO=1`, dev): mapping all 31 MB of the four tiers' text and rodata removes ~110 faults but leaves
//!   ~7,600 PTEs for the exit's teardown, which measured slower than the faults it saves.
//!
//! `LVM6_FAULT_READY=0` (dev) skips all of it.

use std::ffi::{c_char, c_int, c_void};

unsafe extern "C" {
    fn madvise(addr: *mut c_void, len: usize, advice: c_int) -> c_int;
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
const PT_GNU_RELRO: u32 = 0x6474_e552;
const PF_W: u32 = 2;
const MADV_POPULATE_READ: c_int = 22;
const MADV_POPULATE_WRITE: c_int = 23;
const PG: usize = 4096;

fn enabled() -> bool {
    std::env::var_os("LVM6_FAULT_READY").is_none_or(|v| v != "0")
        && std::env::var_os("LVM6_MALLOC").is_none_or(|v| v != "default")
}

unsafe extern "C" fn populate_cb(info: *mut DlPhdrInfo, _size: usize, data: *mut c_void) -> c_int {
    unsafe {
        let info = &*info;
        if !info.dlpi_name.is_null() && *info.dlpi_name != 0 {
            return 0;
        }
        let phdrs = std::slice::from_raw_parts(info.dlpi_phdr, info.dlpi_phnum as usize);
        // the writable segment starts with the RELRO pages, read-only by now: `MADV_POPULATE_WRITE` would stop there
        let relro_end = phdrs
            .iter()
            .filter(|ph| ph.p_type == PT_GNU_RELRO)
            .map(|ph| (info.dlpi_addr.wrapping_add((ph.p_vaddr + ph.p_memsz) as usize) + PG - 1) & !(PG - 1))
            .max()
            .unwrap_or(0);
        for ph in phdrs {
            if ph.p_type != PT_LOAD {
                continue;
            }
            let writable = (ph.p_flags & PF_W) != 0;
            let mut lo = info.dlpi_addr.wrapping_add(ph.p_vaddr as usize) & !(PG - 1);
            if writable {
                lo = lo.max(relro_end);
            }
            // the writable segment's `.bss` reaches `p_memsz`; a read-only one ends with its file bytes
            let end = if writable { ph.p_memsz } else { ph.p_filesz };
            let hi = (info.dlpi_addr.wrapping_add((ph.p_vaddr + end) as usize) + PG - 1) & !(PG - 1);
            if hi <= lo {
                continue;
            }
            if !writable && !*(data as *const bool) {
                continue;
            }
            let advice = if writable { MADV_POPULATE_WRITE } else { MADV_POPULATE_READ };
            // an older kernel refuses the advice: then the faults stay where they were (nothing else changes)
            let _ = madvise(lo as *mut c_void, hi - lo, advice);
        }
        1
    }
}

/// Map every page of the executable's loaded segments now.
pub fn populate_image() {
    if !enabled() {
        return;
    }
    let mut ro = std::env::var_os("LVM6_FR_RO").is_some_and(|v| v == "1");
    // SAFETY: the callback only reads the program headers and `ro`, and advises the executable's own mappings.
    unsafe {
        dl_iterate_phdr(populate_cb, (&raw mut ro).cast());
    }
}

/// Write about `kib` KiB of this thread's stack below the caller, as the stack grows: one 2 KiB frame a level (under
/// the stack-probe size, so nothing deeper than asked is touched).
#[inline(never)]
fn touch_stack(kib: usize) {
    let mut b = [0u8; 2048];
    let p = std::hint::black_box(b.as_mut_ptr());
    // SAFETY: inside `b`.
    unsafe { p.write_volatile(0) };
    if kib > 2 {
        touch_stack(kib - 2);
    }
    std::hint::black_box(&mut b);
}

/// Fault in the stacks the timed part runs on: every pool thread's and the main thread's (`LVM6_FR_CACHED=1`, dev:
/// also eight cached 2 MiB thread stacks, which the timed part's helper threads reuse).
pub fn touch_stacks() {
    if !enabled() {
        return;
    }
    let kib = std::env::var("LVM6_FR_STACK_KIB").ok().and_then(|v| v.parse().ok()).unwrap_or(128usize);
    if kib == 0 {
        return;
    }
    parallel::on_every_thread(|| touch_stack(kib));
    touch_stack(kib);
    if std::env::var_os("LVM6_FR_CACHED").is_some_and(|v| v == "1") {
        let hs: Vec<_> =
            (0..8).filter_map(|_| std::thread::Builder::new().stack_size(2 << 20).spawn(move || touch_stack(kib)).ok()).collect();
        for h in hs {
            let _ = h.join();
        }
    }
}
