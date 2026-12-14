//! The client of the oracle service (`service/PROTOCOL.md`): `QUERY` batches, `SIGN`, `VK` over the Unix socket
//! named by `RF_ORACLE`. Adapted from season 1 (`archive/season-1/wide-packs/prover/src/service.rs`: framing, pool,
//! `fatal`, the SIGN response parser), with the v6 changes plus `wide-service-full` (Idea 052 Part B):
//! - **no connection before `go`**: `Service::connect` only records the path; the first connection and the persistent
//!   `IoPool` are created lazily on the first request (the socket does not exist before `go`; PROVER.md §3).
//! - `vk` comes from `/work/vk.hex` (the `VK` op stays for dev tools only).
//! - `SIGN` is one request at a time, waited for (`sign`): the service assigns one-time indices in completion
//!   order and a replay refuses any other order, so the order must be the inputs' (no `sign_during` overlap).
//! - writes use `write(2)` (`write_all`); `sendmsg` is refused in a request.
//! - `wide-service-full` (`LVM6_WIDE_SERVICE=28|8`, default `28`, clamped `1..=28`): lazy persistent I/O thread pool
//!   widening ALL THREE secure-run phases — PoW search (`batch_nonces_then`), internal Merkle levels (`batch_rows` /
//!   `batch_pairs_trimmed`), AND async leaf-row hashing (`submit_rows` / `flush_rows` over a bounded `2 * W` buffer
//!   ring) — while keeping total open connections strictly `<= 29 (+ 1 SIGN + 1 svc_last = 31 < 32 service cap)` and
//!   leaving the timed `Local` path 100% untouched.
//!
//! Every error (a refusal, a closed connection) aborts the process with the service's message: a refused call
//! has no answers, so the proof cannot be made. No request is ever retried.

use std::cell::Cell;
use std::collections::VecDeque;
use std::fs::File;
use std::io::{IoSliceMut, Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::net::UnixStream;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::thread::JoinHandle;

use crate::format::Sig;
use crate::keccak::Digest;
use crate::oracle::{Builder, Oracle};

pub const OP_QUERY: u8 = 1;
pub const OP_SIGN: u8 = 2;
pub const OP_VK: u8 = 3;
/// The service's caps (PROTOCOL.md §3).
pub const BODY_CAP: usize = 1 << 24;
pub const QUERY_CAP: usize = 1 << 20;
pub const QUERY_ITEMS_CAP: usize = 1 << 18;
pub const SIGN_ITEMS_CAP: usize = 1 << 16;
/// Connections one client opens at most. A request holds the oracle client (`<= 29`) plus at most two short-lived
/// `SIGN` clients (`svc` and `svc_leaf`/`svc_last`, 1 connection each), so `29 + 2 = 31 < 32` service cap.
pub const MAX_CONNS: usize = 29;
/// A `QUERY` batch: at most this many items and about this many body bytes (PROTOCOL.md §4: 256–4096 items).
pub const BATCH_ITEMS: usize = 4096;
pub const BATCH_BYTES: usize = 256 << 10;

/// Persistent I/O pool width for `wide-service-full` (`LVM6_WIDE_SERVICE`, falling back to `LVM6_CONNS`, else
/// `max(16, available_parallelism)` clamped `1..=28`). Using 16 connections keeps two `rf-oracle` workers pipelined
/// per core on 8C EPYC and saturates all 16 SMT threads on 8C/16T hosts without over-subscribing 8-core pinned runs,
/// while staying strictly below `MAX_CONNS = 29` (`+ 2` SIGN clients = `31 < 32` service cap).
pub fn wide_service_conns() -> usize {
    static W: OnceLock<usize> = OnceLock::new();
    *W.get_or_init(|| {
        std::env::var("LVM6_WIDE_SERVICE")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .or_else(|| std::env::var("LVM6_CONNS").ok().and_then(|v| v.parse::<usize>().ok()))
            .unwrap_or_else(|| {
                std::thread::available_parallelism()
                    .map(usize::from)
                    .unwrap_or(16)
                    .max(16)
            })
            .clamp(1, 28)
    })
}

/// Whether async leaf-row pipelining (`InlineMerkle::sink_rows` -> `submit_rows`) is enabled (`LVM6_WIDE_SERVICE_ASYNC`,
/// default `true` whenever `wide_width > 1`).
#[inline]
fn wide_service_async_enabled() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("LVM6_WIDE_SERVICE_ASYNC").map(|v| v != "0").unwrap_or(true))
}

/// Optional `LVM6_BATCH_ITEMS` / `LVM6_BATCH_KIB` overrides, if set.
fn batch_env() -> (Option<usize>, Option<usize>) {
    static L: OnceLock<(Option<usize>, Option<usize>)> = OnceLock::new();
    *L.get_or_init(|| {
        let env = |k: &str| std::env::var(k).ok().and_then(|v| v.parse::<usize>().ok());
        (
            env("LVM6_BATCH_ITEMS").map(|v| v.clamp(1, QUERY_ITEMS_CAP)),
            env("LVM6_BATCH_KIB").map(|v| (v << 10).clamp(1 << 10, BODY_CAP >> 1)),
        )
    })
}

/// The batch limits in use: `BATCH_ITEMS`/`BATCH_BYTES`, or `LVM6_BATCH_ITEMS` / `LVM6_BATCH_KIB`.
fn batch_limits() -> (usize, usize) {
    let (items, bytes) = batch_env();
    (items.unwrap_or(BATCH_ITEMS), bytes.unwrap_or(BATCH_BYTES))
}

/// Cache-optimal power-of-two batch item count for fixed-width `QUERY` batches (matching Zen 4 L2 cache
/// peak throughput on `rf-oracle`: 2048 for 64–128 B, 1024 for 256 B, 512 for 368–512 B).
#[inline]
fn fixed_batch_count(width: usize) -> usize {
    let stride = 4 + width;
    let (env_items, env_bytes) = batch_env();
    if env_items.is_some() || env_bytes.is_some() {
        let items = env_items.unwrap_or(BATCH_ITEMS);
        let bytes = env_bytes.unwrap_or(BATCH_BYTES);
        return items.min(bytes.div_ceil(stride)).min(BODY_CAP / stride).max(1);
    }
    let count = if width <= 128 {
        2048
    } else if width <= 256 {
        1024
    } else if width <= 512 {
        512
    } else {
        BATCH_ITEMS.min(BATCH_BYTES.div_ceil(stride))
    };
    count.min(BODY_CAP / stride).max(1)
}

/// Print the error and exit with status 3.
pub fn fatal(msg: &str) -> ! {
    eprintln!("lvm6-prover: oracle service: {msg}");
    std::process::exit(3)
}

fn status_name(s: u8) -> &'static str {
    match s {
        1 => "BAD",
        2 => "CAP",
        3 => "EXHAUSTED",
        4 => "MISMATCH",
        _ => "unknown status",
    }
}

fn what(op: u8) -> &'static str {
    match op {
        OP_QUERY => "QUERY",
        OP_SIGN => "SIGN",
        _ => "VK",
    }
}

struct Pool {
    idle: Vec<UnixStream>,
    open: usize,
}

/// Shared connection pool owned via `Arc` so persistent `IoPool` workers can borrow connections without any
/// `'static` leak or lifetime unsafety on `Service`.
struct ConnPool {
    path: String,
    /// For a socket path too long for `sun_path` (108 bytes): its directory, held open, and the name, connected
    /// to as `/proc/self/fd/<fd>/<name>` (local dev runs; in the sandbox the path is `/run/rf/oracle.sock`).
    dir: Option<(File, String)>,
    pool: Mutex<Pool>,
    cv: Condvar,
    requests: AtomicU64,
}

impl ConnPool {
    fn open_stream(&self) -> UnixStream {
        let r = match &self.dir {
            None => UnixStream::connect(&self.path),
            Some((d, name)) => UnixStream::connect(format!("/proc/self/fd/{}/{name}", d.as_raw_fd())),
        };
        r.unwrap_or_else(|e| fatal(&format!("connect {}: {e}", self.path)))
    }

    fn take(&self) -> UnixStream {
        let mut p = self.pool.lock().unwrap();
        loop {
            if let Some(c) = p.idle.pop() {
                return c;
            }
            if p.open < MAX_CONNS {
                p.open += 1;
                drop(p);
                return self.open_stream();
            }
            p = self.cv.wait(p).unwrap();
        }
    }

    fn put(&self, c: UnixStream) {
        self.pool.lock().unwrap().idle.push(c);
        self.cv.notify_one();
    }

    /// Write the request `req` (a 16-byte header slot, filled here, then the body).
    fn send(conn: &mut UnixStream, op: u8, count: usize, req: &mut [u8]) {
        let body_len = req.len() - 16;
        req[0] = op;
        req[1..4].fill(0);
        req[4..8].copy_from_slice(&(count as u32).to_le_bytes());
        req[8..16].copy_from_slice(&(body_len as u64).to_le_bytes());
        conn.write_all(req)
            .unwrap_or_else(|e| fatal(&format!("{} ({count} items, {body_len} bytes): write: {e}", what(op))));
    }

    /// Read the response into a freshly allocated buffer (used by `SIGN` and `VK`).
    fn recv(&self, conn: &mut UnixStream, op: u8, count: usize, body_len: usize) -> Vec<u8> {
        let mut hdr = [0u8; 16];
        conn.read_exact(&mut hdr)
            .unwrap_or_else(|e| fatal(&format!("{} ({count} items, {body_len} bytes): read: {e}", what(op))));
        let n = u64::from_le_bytes(hdr[8..16].try_into().unwrap()) as usize;
        let mut body = vec![0u8; n];
        conn.read_exact(&mut body).unwrap_or_else(|e| fatal(&format!("{}: read body: {e}", what(op))));
        self.requests.fetch_add(1, Ordering::Relaxed);
        if hdr[0] != 0 {
            fatal(&format!(
                "{} ({count} items, {body_len} bytes) refused with status {} {}: {}",
                what(op),
                hdr[0],
                status_name(hdr[0]),
                String::from_utf8_lossy(&body)
            ));
        }
        body
    }

    /// Read a `QUERY` response directly into `out_bytes` (`32 * count` bytes) via single-syscall `read_vectored`.
    fn recv_into(&self, conn: &mut UnixStream, op: u8, count: usize, body_len: usize, out_bytes: &mut [u8]) {
        let mut hdr = [0u8; 16];
        let total = 16 + out_bytes.len();
        let mut got = 0usize;
        while got < total {
            let n = if got < 16 {
                let mut iovs = [IoSliceMut::new(&mut hdr[got..]), IoSliceMut::new(out_bytes)];
                conn.read_vectored(&mut iovs)
            } else {
                conn.read(&mut out_bytes[got - 16..])
            };
            match n {
                Ok(0) => fatal(&format!("{} ({count} items, {body_len} bytes): unexpected EOF", what(op))),
                Ok(k) => got += k,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => fatal(&format!("{} ({count} items, {body_len} bytes): read: {e}", what(op))),
            }
        }
        let n = u64::from_le_bytes(hdr[8..16].try_into().unwrap()) as usize;
        self.requests.fetch_add(1, Ordering::Relaxed);
        if hdr[0] != 0 {
            fatal(&format!(
                "{} ({count} items, {body_len} bytes) refused with status {} {}",
                what(op),
                hdr[0],
                status_name(hdr[0]),
            ));
        }
        if n != out_bytes.len() {
            fatal(&format!("QUERY: {n} answer bytes for {count} queries (expected {})", out_bytes.len()));
        }
    }
}

thread_local! {
    static IN_IO_WORKER: Cell<bool> = const { Cell::new(false) };
}

struct RowJob {
    out: parallel::SendPtr<Digest>,
    count: usize,
    req: Vec<u8>,
}

struct WideSlot {
    /// Type-erased borrowed `&(dyn Fn(usize) + Sync)` valid while `state.wide.is_some()` (until `remaining == 0`).
    f: *const (dyn Fn(usize) + Sync + 'static),
    next: usize,
    n: usize,
    remaining: usize,
}

// SAFETY: `f` points to a `Sync` closure kept alive on the `run_wide` caller's stack until `state.wide` is cleared
// after all `n` chunks finish executing.
unsafe impl Send for WideSlot {}

struct IoState {
    row_jobs: VecDeque<RowJob>,
    free_bufs: Vec<Vec<u8>>,
    in_flight: usize,
    wide: Option<WideSlot>,
    shutdown: bool,
}

/// Persistent `W`-thread I/O pool (lazy-initialized ONLY when `Service` performs wide/async work).
/// Handles both async `RowJob`s (bounded ring of `2 * W` pre-allocated request buffers) and sync scoped `run_wide`
/// dispatches without spawning per-batch threads.
struct IoPool {
    state: Mutex<IoState>,
    work_cv: Condvar,
    free_cv: Condvar,
    flush_cv: Condvar,
    wide_cv: Condvar,
    wide_lock: Mutex<()>,
    buf_cap: usize,
    workers: Mutex<Vec<JoinHandle<()>>>,
}

struct WideDoneGuard<'a>(&'a IoPool);

impl Drop for WideDoneGuard<'_> {
    fn drop(&mut self) {
        let mut st = self.0.state.lock().unwrap();
        if let Some(slot) = st.wide.as_mut() {
            slot.remaining -= 1;
            if slot.remaining == 0 {
                st.wide = None;
                self.0.wide_cv.notify_all();
            }
        }
    }
}

impl IoPool {
    fn new(width: usize, conn: Arc<ConnPool>) -> Arc<Self> {
        let (_, batch_bytes) = batch_limits();
        let buf_cap = batch_bytes + (1 << 14);
        let ring_len = 2 * width;
        let mut free_bufs = Vec::with_capacity(ring_len);
        for _ in 0..ring_len {
            free_bufs.push(Vec::with_capacity(buf_cap));
        }
        let pool = Arc::new(Self {
            state: Mutex::new(IoState {
                row_jobs: VecDeque::with_capacity(ring_len),
                free_bufs,
                in_flight: 0,
                wide: None,
                shutdown: false,
            }),
            work_cv: Condvar::new(),
            free_cv: Condvar::new(),
            flush_cv: Condvar::new(),
            wide_cv: Condvar::new(),
            wide_lock: Mutex::new(()),
            buf_cap,
            workers: Mutex::new(Vec::with_capacity(width)),
        });
        let mut handles = pool.workers.lock().unwrap();
        for idx in 0..width {
            let p = Arc::clone(&pool);
            let c = Arc::clone(&conn);
            let h = std::thread::Builder::new()
                .name(format!("rf-io-{idx}"))
                .spawn(move || Self::worker_loop(p, c))
                .unwrap_or_else(|e| fatal(&format!("spawn rf-io-{idx}: {e}")));
            handles.push(h);
        }
        drop(handles);
        pool
    }

    fn worker_loop(pool: Arc<Self>, conn_pool: Arc<ConnPool>) {
        IN_IO_WORKER.with(|flag| flag.set(true));
        let max_keep = pool.buf_cap + (1 << 16);
        loop {
            enum Work {
                Row(RowJob),
                Wide(*const (dyn Fn(usize) + Sync + 'static), usize),
                Exit,
            }
            let work = {
                let mut st = pool.state.lock().unwrap();
                loop {
                    if let Some(job) = st.row_jobs.pop_front() {
                        break Work::Row(job);
                    }
                    if let Some(slot) = st.wide.as_mut() {
                        if slot.next < slot.n {
                            let c = slot.next;
                            slot.next += 1;
                            let f = slot.f;
                            break Work::Wide(f, c);
                        }
                    }
                    if st.shutdown && st.in_flight == 0 && st.wide.is_none() {
                        break Work::Exit;
                    }
                    st = pool.work_cv.wait(st).unwrap();
                }
            };
            match work {
                Work::Exit => break,
                Work::Row(mut job) => {
                    let mut conn = conn_pool.take();
                    ConnPool::send(&mut conn, OP_QUERY, job.count, &mut job.req);
                    // SAFETY: `submit_rows` caller guarantees `job.out[0..job.count]` is disjoint and remains live
                    // until `flush_rows()` observes `in_flight == 0` below.
                    let out_bytes = unsafe { std::slice::from_raw_parts_mut(job.out.0.cast::<u8>(), 32 * job.count) };
                    conn_pool.recv_into(&mut conn, OP_QUERY, job.count, job.req.len() - 16, out_bytes);
                    conn_pool.put(conn);

                    job.req.clear();
                    if job.req.capacity() > max_keep {
                        job.req.shrink_to(pool.buf_cap);
                    }
                    let mut st = pool.state.lock().unwrap();
                    st.free_bufs.push(job.req);
                    pool.free_cv.notify_one();
                    st.in_flight -= 1;
                    if st.in_flight == 0 {
                        pool.flush_cv.notify_all();
                    }
                }
                Work::Wide(f_ptr, c) => {
                    let _done = WideDoneGuard(&pool);
                    // SAFETY: `f_ptr` stays valid until `WideDoneGuard::drop` decrements `remaining` to 0.
                    unsafe { (&*f_ptr)(c) };
                }
            }
        }
    }

    fn pop_buf(&self) -> Vec<u8> {
        let mut st = self.state.lock().unwrap();
        loop {
            if let Some(buf) = st.free_bufs.pop() {
                return buf;
            }
            st = self.free_cv.wait(st).unwrap();
        }
    }

    fn push_row_job(&self, job: RowJob) {
        let mut st = self.state.lock().unwrap();
        st.in_flight += 1;
        st.row_jobs.push_back(job);
        self.work_cv.notify_one();
    }

    fn flush_rows(&self) {
        let mut st = self.state.lock().unwrap();
        while st.in_flight > 0 {
            st = self.flush_cv.wait(st).unwrap();
        }
    }

    fn run_wide(&self, n_chunks: usize, f: &(dyn Fn(usize) + Sync)) -> bool {
        if n_chunks == 0 {
            return true;
        }
        if IN_IO_WORKER.with(Cell::get) {
            return false;
        }
        let _wide_guard = self.wide_lock.lock().unwrap();
        // SAFETY: we erase only the closure's borrow lifetime and block on `wide_cv` below until `state.wide`
        // becomes `None` (every worker finished calling `f` and dropped `WideDoneGuard`).
        let f_erased: *const (dyn Fn(usize) + Sync + 'static) =
            unsafe { std::mem::transmute::<*const (dyn Fn(usize) + Sync + '_), *const (dyn Fn(usize) + Sync + 'static)>(f) };
        let mut st = self.state.lock().unwrap();
        st.wide = Some(WideSlot { f: f_erased, next: 0, n: n_chunks, remaining: n_chunks });
        self.work_cv.notify_all();
        while st.wide.is_some() {
            st = self.wide_cv.wait(st).unwrap();
        }
        true
    }

    fn shutdown(&self) {
        self.flush_rows();
        {
            let mut st = self.state.lock().unwrap();
            st.shutdown = true;
            self.work_cv.notify_all();
        }
        let mut handles = self.workers.lock().unwrap();
        for h in handles.drain(..) {
            let _ = h.join();
        }
    }
}

pub struct Service {
    conn: Arc<ConnPool>,
    wide_width: usize,
    io_pool: OnceLock<Arc<IoPool>>,
    pub signs: AtomicU64,
}

impl Drop for Service {
    fn drop(&mut self) {
        if let Some(pool) = self.io_pool.get() {
            pool.shutdown();
        }
    }
}

impl Service {
    /// The client of the socket at `path`. Opens nothing and spawns no threads: call it after `go`, and the first
    /// request connects lazily.
    pub fn connect(path: &str) -> Result<Service, String> {
        Self::connect_with_width(path, wide_service_conns())
    }

    fn connect_with_width(path: &str, wide_width: usize) -> Result<Service, String> {
        let dir = if path.len() >= 100 {
            let p = std::path::Path::new(path);
            let (parent, name) = (p.parent().ok_or("RF_ORACLE: no directory")?, p.file_name().ok_or("RF_ORACLE: no name")?);
            let d = File::open(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
            Some((d, name.to_string_lossy().into_owned()))
        } else {
            None
        };
        Ok(Service {
            conn: Arc::new(ConnPool {
                path: path.to_string(),
                dir,
                pool: Mutex::new(Pool { idle: vec![], open: 0 }),
                cv: Condvar::new(),
                requests: AtomicU64::new(0),
            }),
            wide_width: wide_width.clamp(1, 28),
            io_pool: OnceLock::new(),
            signs: AtomicU64::new(0),
        })
    }

    #[inline]
    fn io_pool(&self) -> &Arc<IoPool> {
        self.io_pool.get_or_init(|| IoPool::new(self.wide_width, Arc::clone(&self.conn)))
    }

    fn call(&self, op: u8, count: usize, req: &mut [u8]) -> Vec<u8> {
        self.call_then(op, count, req, || {})
    }

    /// [`Self::call`] that runs `sent` once the request is written, while the service works on it.
    fn call_then(&self, op: u8, count: usize, req: &mut [u8], sent: impl FnOnce()) -> Vec<u8> {
        let mut conn = self.conn.take();
        ConnPool::send(&mut conn, op, count, req);
        sent();
        let body = self.conn.recv(&mut conn, op, count, req.len() - 16);
        self.conn.put(conn);
        body
    }

    #[inline]
    fn push_item(req: &mut Vec<u8>, q: &[u8]) {
        if q.len() > QUERY_CAP {
            fatal(&format!("a query of {} bytes is above queryCap ({QUERY_CAP})", q.len()));
        }
        req.extend_from_slice(&(q.len() as u32).to_le_bytes());
        req.extend_from_slice(q);
    }

    /// `SIGN` the queries, one request, waited for: their answers (computed by the service) and the signature.
    pub fn sign(&self, qs: &[&[u8]]) -> (Vec<Digest>, Sig) {
        self.sign_then(qs, || {})
    }

    /// [`Self::sign`] that runs `sent` once the request is written (`trim-in-sign`).
    pub fn sign_then(&self, qs: &[&[u8]], sent: impl FnOnce()) -> (Vec<Digest>, Sig) {
        let mut req = vec![0u8; 16];
        for q in qs {
            Self::push_item(&mut req, q);
        }
        let m = qs.len();
        if req.len() - 16 > BODY_CAP || m > SIGN_ITEMS_CAP {
            fatal(&format!(
                "SIGN of {m} queries ({} body bytes) is above the service's caps ({SIGN_ITEMS_CAP} items, {BODY_CAP} bytes)",
                req.len() - 16
            ));
        }
        let body = self.call_then(OP_SIGN, m, &mut req, sent);
        self.signs.fetch_add(1, Ordering::Relaxed);
        if body.len() != 32 * m + 4772 {
            fatal(&format!("SIGN: response of {} bytes, expected {}", body.len(), 32 * m + 4772));
        }
        let s = &body[32 * m..];
        let idx = u32::from_le_bytes(s[..4].try_into().unwrap()) as u64;
        let d = |k: usize| -> Digest { s[4 + 32 * k..36 + 32 * k].try_into().unwrap() };
        let sig = Sig { idx, ots: (0..133).map(d).collect(), path: (133..149).map(d).collect() };
        (body[..32 * m].chunks_exact(32).map(|a| a.try_into().unwrap()).collect(), sig)
    }

    /// The service's public key (dev tools; a request reads `/work/vk.hex`).
    pub fn vk(&self) -> Digest {
        let mut req = vec![0u8; 16];
        let body = self.call(OP_VK, 0, &mut req);
        body.as_slice().try_into().unwrap_or_else(|_| fatal("VK: not 32 bytes"))
    }

    /// `out[i] = H(q_i)` on one connection, in `QUERY` batches of at most `BATCH_ITEMS` items and about
    /// `BATCH_BYTES` body bytes, reading answers directly into `out`.
    fn batches(&self, out: &mut [Digest], build: &Builder) {
        let n = out.len();
        if n == 0 {
            return;
        }
        let (batch_items, batch_bytes) = batch_limits();
        let mut conn = self.conn.take();
        let mut req: Vec<u8> = Vec::with_capacity(batch_bytes + (1 << 16));
        let mut buf = Vec::new();
        let mut i = 0;
        while i < n {
            req.clear();
            req.resize(16, 0);
            let start = i;
            while i < n && i - start < batch_items && (i == start || req.len() - 16 < batch_bytes) {
                buf.clear();
                build(i, &mut buf);
                if req.len() - 16 + 4 + buf.len() > BODY_CAP && i > start {
                    break;
                }
                Self::push_item(&mut req, &buf);
                i += 1;
            }
            let count = i - start;
            ConnPool::send(&mut conn, OP_QUERY, count, &mut req);
            self.conn
                .recv_into(&mut conn, OP_QUERY, count, req.len() - 16, out[start..i].as_flattened_mut());
        }
        self.conn.put(conn);
    }

    /// Build fixed-size QUERY items directly into double-buffered request slabs so building chunk `c + 1`
    /// overlaps with `rf-oracle` hashing chunk `c`. Replies go straight into `out` via `read_vectored`.
    fn fixed_queries(&self, out: &mut [Digest], width: usize, fill: impl Fn(usize, &mut [u8])) {
        if width > QUERY_CAP {
            fatal(&format!("a query of {width} bytes is above queryCap ({QUERY_CAP})"));
        }
        if out.is_empty() {
            return;
        }
        let stride = 4 + width;
        let count = fixed_batch_count(width);
        let len_bytes = (width as u32).to_le_bytes();
        let build_req = |req: &mut Vec<u8>, start: usize, n: usize| {
            let total = 16 + stride * n;
            if req.len() < total {
                req.resize(total, 0);
            }
            let body = &mut req[16..total];
            for j in 0..n {
                let slot = &mut body[j * stride..(j + 1) * stride];
                slot[..4].copy_from_slice(&len_bytes);
                fill(start + j, &mut slot[4..]);
            }
        };
        thread_local! {
            static REQS: std::cell::RefCell<(Vec<u8>, Vec<u8>)> = const { std::cell::RefCell::new((Vec::new(), Vec::new())) };
        }
        let mut conn = self.conn.take();
        REQS.with_borrow_mut(|(req_a, req_b)| {
            let mut chunks = out.chunks_mut(count).enumerate();
            let Some((c0, mut cur_ans)) = chunks.next() else {
                return;
            };
            let mut cur_n = cur_ans.len();
            build_req(req_a, c0 * count, cur_n);
            let mut cur_is_a = true;
            loop {
                let cur_total = 16 + stride * cur_n;
                if cur_is_a {
                    ConnPool::send(&mut conn, OP_QUERY, cur_n, &mut req_a[..cur_total]);
                } else {
                    ConnPool::send(&mut conn, OP_QUERY, cur_n, &mut req_b[..cur_total]);
                }
                let next_chunk = chunks.next();
                if let Some((cn, ref next_ans)) = next_chunk {
                    let next_req = if cur_is_a { &mut *req_b } else { &mut *req_a };
                    build_req(next_req, cn * count, next_ans.len());
                }
                self.conn.recv_into(&mut conn, OP_QUERY, cur_n, cur_total - 16, cur_ans.as_flattened_mut());
                match next_chunk {
                    Some((_, next_ans)) => {
                        cur_ans = next_ans;
                        cur_n = cur_ans.len();
                        cur_is_a = !cur_is_a;
                    }
                    None => break,
                }
            }
        });
        self.conn.put(conn);
    }

    /// Direct framing for strided rows (`ask_rows_here`): double-buffered direct-write with cache-optimal batches.
    fn batches_rows(&self, out: &mut [Digest], data: &[u8], stride: usize, off: usize, len: usize) {
        self.fixed_queries(out, len, |j, dst| {
            dst.copy_from_slice(&data[j * stride + off..][..len]);
        });
    }

    /// Direct framing for nonce windows (`ask_nonces_here`): double-buffered direct-write with cache-optimal batches.
    fn batches_nonces(&self, prefix: &[u8], first: u64, out: &mut [Digest]) {
        let p = prefix.len();
        self.fixed_queries(out, p + 8, |j, dst| {
            dst[..p].copy_from_slice(prefix);
            dst[p..].copy_from_slice(&first.wrapping_add(j as u64).to_le_bytes());
        });
    }

    /// Direct framing for trimmed Merkle child pairs (`ask_pairs_trimmed_here`): trims in-register into double-buffered slabs.
    fn batches_pairs_trimmed(&self, out: &mut [Digest], prev: &[Digest]) {
        debug_assert_eq!(prev.len(), 2 * out.len());
        self.fixed_queries(out, 64, |j, dst| {
            let mut l = prev[2 * j];
            let mut r = prev[2 * j + 1];
            fs6::merkle::trim_digest(&mut l);
            fs6::merkle::trim_digest(&mut r);
            dst[..32].copy_from_slice(&l);
            dst[32..64].copy_from_slice(&r);
        });
    }
}

impl Oracle for Service {
    fn ask(&self, q: &[u8]) -> Digest {
        let mut out = [[0u8; 32]];
        self.batches(&mut out, &|_, buf: &mut Vec<u8>| buf.extend_from_slice(q));
        out[0]
    }
    fn ask_many_here(&self, out: &mut [Digest], build: &Builder) {
        self.batches(out, build);
    }
    fn ask_rows_here(&self, out: &mut [Digest], data: &[u8], stride: usize, off: usize, len: usize) {
        self.batches_rows(out, data, stride, off, len);
    }
    fn ask_nonces_here(&self, prefix: &[u8], first: u64, out: &mut [Digest]) {
        self.batches_nonces(prefix, first, out);
    }
    fn ask_pairs_trimmed_here(&self, out: &mut [Digest], prev: &[Digest]) {
        self.batches_pairs_trimmed(out, prev);
    }
    fn name(&self) -> &'static str {
        "service"
    }
    fn wide_conns(&self) -> Option<usize> {
        Some(self.wide_width)
    }
    fn run_wide(&self, n_chunks: usize, f: &(dyn Fn(usize) + Sync)) -> bool {
        if self.wide_width <= 1 {
            return false;
        }
        self.io_pool().run_wide(n_chunks, f)
    }
    unsafe fn submit_rows(
        &self,
        out_ptr: *mut Digest,
        k: usize,
        data: &[u8],
        stride: usize,
        off: usize,
        len: usize,
    ) -> bool {
        if k == 0 {
            return true;
        }
        if self.wide_width <= 1 || !wide_service_async_enabled() {
            return false;
        }
        if len > QUERY_CAP {
            fatal(&format!("a query of {len} bytes is above queryCap ({QUERY_CAP})"));
        }
        let batch_n = fixed_batch_count(len);
        let stride_req = 4 + len;
        let len_le = (len as u32).to_le_bytes();
        let pool = self.io_pool();
        let mut i = 0;
        while i < k {
            let count = (k - i).min(batch_n);
            let total = 16 + stride_req * count;
            let mut req = pool.pop_buf();
            if req.len() < total {
                req.resize(total, 0);
            } else {
                req.truncate(total);
            }
            let body = &mut req[16..total];
            for j in 0..count {
                let slot = &mut body[j * stride_req..(j + 1) * stride_req];
                slot[..4].copy_from_slice(&len_le);
                slot[4..].copy_from_slice(&data[(i + j) * stride + off..][..len]);
            }
            // SAFETY: caller guarantees `out_ptr` is valid for `k` disjoint writes until `flush_rows()` returns.
            let dst = parallel::SendPtr(unsafe { out_ptr.add(i) });
            pool.push_row_job(RowJob { out: dst, count, req });
            i += count;
        }
        true
    }
    fn flush_rows(&self) {
        if let Some(pool) = self.io_pool.get() {
            pool.flush_rows();
        }
    }
    fn least_pow_nonce(&self, prefix: &[u8], from: u64, g: u32) -> Option<(u64, Digest, u64)> {
        if !(1..=64).contains(&g) {
            return None;
        }
        self.least_pow_nonce_t(prefix, from, 1u64 << (64 - g))
    }
    fn least_pow_nonce_t(&self, prefix: &[u8], from: u64, t_pow: u64) -> Option<(u64, Digest, u64)> {
        let g = fs6::codec::t_floor_bits(t_pow);
        if g < 8 || self.wide_width <= 1 {
            return None;
        }
        let width = prefix.len() + 8;
        if width > QUERY_CAP {
            return None;
        }
        let chunk: usize = fixed_batch_count(width).min((1usize << g.saturating_sub(3)).clamp(64, 2048));
        let stride = 4 + width;
        let len_le = (width as u32).to_le_bytes();
        let next = AtomicU64::new(0);
        let best = AtomicU64::new(u64::MAX);
        let hit: Mutex<Option<(u64, Digest)>> = Mutex::new(None);
        let asked = AtomicU64::new(0);
        let workers = self.wide_width;
        std::thread::scope(|sc| {
            for _ in 0..workers {
                let next = &next;
                let best = &best;
                let hit = &hit;
                let asked = &asked;
                sc.spawn(move || {
                    let mut conn = self.conn.take();
                    let mut req = vec![0u8; 16 + stride * chunk];
                    for j in 0..chunk {
                        let slot = &mut req[16 + j * stride..16 + (j + 1) * stride];
                        slot[..4].copy_from_slice(&len_le);
                        slot[4..4 + prefix.len()].copy_from_slice(prefix);
                    }
                    let mut ans = vec![[0u8; 32]; chunk];
                    loop {
                        let c = next.fetch_add(1, Ordering::Relaxed);
                        let lo = from.saturating_add(c.saturating_mul(chunk as u64));
                        if lo >= best.load(Ordering::Acquire) || lo == u64::MAX {
                            break;
                        }
                        let n = (u64::MAX - lo).min(chunk as u64) as usize;
                        let total = 16 + stride * n;
                        for j in 0..n {
                            let off = 16 + j * stride + 4 + prefix.len();
                            req[off..off + 8].copy_from_slice(&lo.wrapping_add(j as u64).to_le_bytes());
                        }
                        ConnPool::send(&mut conn, OP_QUERY, n, &mut req[..total]);
                        self.conn.recv_into(&mut conn, OP_QUERY, n, total - 16, ans[..n].as_flattened_mut());
                        asked.fetch_add(n as u64, Ordering::Relaxed);
                        if let Some(i) = ans[..n].iter().position(|a| fs6::codec::pow_ok_t(a, t_pow)) {
                            let v = lo + i as u64;
                            let mut h = hit.lock().unwrap();
                            if v < best.load(Ordering::Acquire) {
                                best.store(v, Ordering::Release);
                                *h = Some((v, ans[i]));
                            }
                            break;
                        }
                    }
                    self.conn.put(conn);
                });
            }
        });
        let (v, d) = hit.into_inner().unwrap().expect("a passing nonce below 2^64");
        Some((v, d, asked.into_inner()))
    }
    fn find_pow_matching(
        &self,
        prefix: &[u8],
        from: u64,
        g: u32,
        max_tries: usize,
        target: usize,
        n_extra: usize,
        n_pos: usize,
        eval: &(dyn Fn(&dyn Oracle, Digest, &mut [Digest], &mut [usize]) -> usize + Sync),
    ) -> Option<(u64, Digest, Option<(Vec<Digest>, Vec<usize>)>, usize, u64)> {
        self.find_pow_matching_t(prefix, from, 1u64 << (64 - g), u64::MAX, max_tries, target, n_extra, n_pos, eval)
    }
    fn find_pow_matching_t(
        &self,
        prefix: &[u8],
        from: u64,
        t_pow: u64,
        until: u64,
        max_tries: usize,
        target: usize,
        n_extra: usize,
        n_pos: usize,
        eval: &(dyn Fn(&dyn Oracle, Digest, &mut [Digest], &mut [usize]) -> usize + Sync),
    ) -> Option<(u64, Digest, Option<(Vec<Digest>, Vec<usize>)>, usize, u64)> {
        let g = fs6::codec::t_floor_bits(t_pow);
        if g < 8 || max_tries <= 1 || self.wide_width <= 1 {
            return None;
        }
        let width = prefix.len() + 8;
        if width > QUERY_CAP {
            return None;
        }
        let chunk: usize = fixed_batch_count(width);
        let stride = 4 + width;
        let len_le = (width as u32).to_le_bytes();
        let next = AtomicU64::new(0);
        let stop = AtomicU64::new(u64::MAX);
        struct State {
            hits: Vec<(u64, Digest, usize)>,
            best_ok: Option<(u64, Vec<Digest>, Vec<usize>)>,
            best_any: Option<(u64, usize, Vec<Digest>, Vec<usize>)>,
        }
        let state = Mutex::new(State { hits: Vec::new(), best_ok: None, best_any: None });
        let asked = AtomicU64::new(0);
        let workers = self.wide_width;
        std::thread::scope(|sc| {
            for _ in 0..workers {
                let next = &next;
                let stop = &stop;
                let state = &state;
                let asked = &asked;
                sc.spawn(move || {
                    let mut conn = self.conn.take();
                    let mut req = vec![0u8; 16 + stride * chunk];
                    for j in 0..chunk {
                        let slot = &mut req[16 + j * stride..16 + (j + 1) * stride];
                        slot[..4].copy_from_slice(&len_le);
                        slot[4..4 + prefix.len()].copy_from_slice(prefix);
                    }
                    let mut ans = vec![[0u8; 32]; chunk];
                    let mut extra_buf = vec![[0u8; 32]; n_extra];
                    let mut pos_buf = vec![0usize; n_pos];
                    'outer: loop {
                        let c = next.fetch_add(1, Ordering::Relaxed);
                        let lo = from.saturating_add(c.saturating_mul(chunk as u64));
                        if lo >= stop.load(Ordering::Acquire) || lo == u64::MAX {
                            break;
                        }
                        let n = (u64::MAX - lo).min(chunk as u64) as usize;
                        let total = 16 + stride * n;
                        for j in 0..n {
                            let off = 16 + j * stride + 4 + prefix.len();
                            req[off..off + 8].copy_from_slice(&lo.wrapping_add(j as u64).to_le_bytes());
                        }
                        ConnPool::send(&mut conn, OP_QUERY, n, &mut req[..total]);
                        self.conn.recv_into(&mut conn, OP_QUERY, n, total - 16, ans[..n].as_flattened_mut());
                        asked.fetch_add(n as u64, Ordering::Relaxed);
                        for (i, &d) in ans[..n].iter().enumerate() {
                            let v = lo + i as u64;
                            if v >= stop.load(Ordering::Acquire) {
                                break 'outer;
                            }
                            if !fs6::codec::pow_ok_t(&d, t_pow) {
                                continue;
                            }
                            // Release conn while `eval` queries extra draws so open conns never exceed `workers`.
                            self.conn.put(conn);
                            let sz = eval(self, d, &mut extra_buf, &mut pos_buf);
                            conn = self.conn.take();
                            let mut guard = state.lock().unwrap();
                            guard.hits.push((v, d, sz));
                            if v >= until {
                                stop.fetch_min(v, Ordering::AcqRel);
                                break 'outer;
                            }
                            stop.fetch_min(until, Ordering::AcqRel);
                            if sz <= target {
                                if guard.best_ok.as_ref().is_none_or(|b| v < b.0) {
                                    guard.best_ok = Some((v, extra_buf.clone(), pos_buf.clone()));
                                }
                                stop.fetch_min(v, Ordering::AcqRel);
                                break 'outer;
                            }
                            if guard.best_ok.is_none()
                                && guard.best_any.as_ref().is_none_or(|b| (sz, v) < (b.1, b.0))
                            {
                                guard.best_any = Some((v, sz, extra_buf.clone(), pos_buf.clone()));
                            }
                            if guard.hits.len() >= max_tries {
                                guard.hits.sort_unstable_by_key(|h| h.0);
                                let kth = guard.hits[max_tries - 1].0;
                                stop.fetch_min(kth, Ordering::AcqRel);
                                if v >= kth {
                                    break 'outer;
                                }
                            }
                        }
                    }
                    self.conn.put(conn);
                });
            }
        });
        let mut st_out = state.into_inner().unwrap();
        st_out.hits.sort_unstable_by_key(|h| h.0);
        let in_range = st_out.hits.partition_point(|h| h.0 < until);
        let limit = in_range.max(1).min(st_out.hits.len()).min(max_tries);
        let chosen = st_out.hits[..limit]
            .iter()
            .find(|h| h.2 <= target)
            .or_else(|| st_out.hits[..limit].iter().min_by_key(|h| (h.2, h.0)))
            .copied()
            .expect("at least one passing nonce below 2^64");
        let cached = if let Some((v, extra, pos)) = st_out.best_ok
            && v == chosen.0
        {
            Some((extra, pos))
        } else if let Some((v, _, extra, pos)) = st_out.best_any
            && v == chosen.0
        {
            Some((extra, pos))
        } else {
            None
        };
        Some((chosen.0, chosen.1, cached, chosen.2, asked.into_inner()))
    }
}

#[cfg(test)]
mod wide_service_tests {
    use super::*;
    use std::os::unix::net::UnixListener;
    use std::sync::atomic::{AtomicBool, AtomicUsize};

    const TEST_KEY: [u8; 32] = [0x6B; 32];

    fn spawn_mock_server() -> (String, Arc<AtomicBool>, JoinHandle<()>) {
        static SEQ: AtomicUsize = AtomicUsize::new(0);
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let path = format!("/tmp/lvm6_wide_svc_{}_{id}.sock", std::process::id());
        let _ = std::fs::remove_file(&path);
        let listener = UnixListener::bind(&path).expect("bind mock unix socket");
        listener.set_nonblocking(true).expect("set_nonblocking");
        let stop = Arc::new(AtomicBool::new(false));
        let stop_bg = Arc::clone(&stop);
        let path_bg = path.clone();
        let handle = std::thread::spawn(move || {
            let mut clients = Vec::new();
            while !stop_bg.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        clients.push(std::thread::spawn(move || {
                            let local = fs6::oracle::Local::keyed(&TEST_KEY);
                            let mut hdr = [0u8; 16];
                            let mut body = Vec::new();
                            let mut resp = Vec::new();
                            while stream.read_exact(&mut hdr).is_ok() {
                                let op = hdr[0];
                                assert_eq!(op, OP_QUERY);
                                let count = u32::from_le_bytes(hdr[4..8].try_into().unwrap()) as usize;
                                let body_len = u64::from_le_bytes(hdr[8..16].try_into().unwrap()) as usize;
                                body.resize(body_len, 0);
                                stream.read_exact(&mut body).expect("read mock body");
                                resp.clear();
                                resp.resize(16 + 32 * count, 0);
                                resp[4..8].copy_from_slice(&(count as u32).to_le_bytes());
                                resp[8..16].copy_from_slice(&((32 * count) as u64).to_le_bytes());
                                let mut pos = 0usize;
                                for j in 0..count {
                                    let qlen = u32::from_le_bytes(body[pos..pos + 4].try_into().unwrap()) as usize;
                                    pos += 4;
                                    let d = local.ask(&body[pos..pos + qlen]);
                                    pos += qlen;
                                    resp[16 + 32 * j..16 + 32 * (j + 1)].copy_from_slice(&d);
                                }
                                assert_eq!(pos, body_len);
                                stream.write_all(&resp).expect("write mock resp");
                            }
                        }));
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        std::thread::sleep(std::time::Duration::from_millis(1));
                    }
                    Err(_) => break,
                }
            }
            for c in clients {
                let _ = c.join();
            }
            let _ = std::fs::remove_file(&path_bg);
        });
        (path, stop, handle)
    }

    #[test]
    fn wide_service_matches_local_all_phases() {
        let (path, stop, server) = spawn_mock_server();
        let local = fs6::oracle::Local::keyed(&TEST_KEY);
        for width in [1usize, 8, 28] {
            let svc = Service::connect_with_width(&path, width).expect("connect mock service");

            // 0. Generic `oracle::batch` (`ask_many_here` -> `run_wide`)
            let n_gen = 600usize;
            let mut got_g = vec![[0u8; 32]; n_gen];
            let mut exp_g = vec![[0u8; 32]; n_gen];
            let gen_q = |i: usize, b: &mut Vec<u8>| {
                b.extend_from_slice(&(i as u64).to_le_bytes());
                for j in 0..(i % 17) {
                    b.push((i ^ j) as u8);
                }
            };
            fs6::oracle::batch(&svc, &mut got_g, &gen_q);
            fs6::oracle::batch(&local, &mut exp_g, &gen_q);
            assert_eq!(got_g, exp_g, "oracle::batch mismatch at width={width}");

            // 1. PoW nonce search (`batch_nonces_then` -> `run_wide`)
            let prefix = b"wide-service-pow-prefix-0123456789abcdef";
            let n_nonces = 5000usize;
            let mut got_n = vec![[0u8; 32]; n_nonces];
            let mut exp_n = vec![[0u8; 32]; n_nonces];
            fs6::oracle::batch_nonces(&svc, prefix, 12345, &mut got_n);
            fs6::oracle::batch_nonces(&local, prefix, 12345, &mut exp_n);
            assert_eq!(got_n, exp_n, "batch_nonces mismatch at width={width}");

            // 2. Strided rows (`batch_rows` -> `run_wide`) + trimmed pairs (`batch_pairs_trimmed` -> `run_wide`)
            let n_rows = 2048usize;
            let stride = 256usize;
            let data: Vec<u8> = (0..n_rows * stride).map(|i| (i.wrapping_mul(37) ^ (i >> 7)) as u8).collect();
            let mut got_r = vec![[0u8; 32]; n_rows];
            let mut exp_r = vec![[0u8; 32]; n_rows];
            fs6::oracle::batch_rows(&svc, &mut got_r, &data, stride, 0, 256);
            fs6::oracle::batch_rows(&local, &mut exp_r, &data, stride, 0, 256);
            assert_eq!(got_r, exp_r, "batch_rows mismatch at width={width}");

            let mut got_p = vec![[0u8; 32]; n_rows / 2];
            let mut exp_p = vec![[0u8; 32]; n_rows / 2];
            fs6::oracle::batch_pairs_trimmed(&svc, &mut got_p, &got_r);
            fs6::oracle::batch_pairs_trimmed(&local, &mut exp_p, &exp_r);
            assert_eq!(got_p, exp_p, "batch_pairs_trimmed mismatch at width={width}");

            // 3. Multi-threaded async `InlineMerkle::sink_rows` (`submit_rows`) + `finish` (`flush_rows`)
            //    for both full and 228-bit truncated trees!
            for truncated in [false, true] {
                let ht = 11u32; // 2048 leaves
                let lv = 2u32;
                let im_svc = fs6::merkle::InlineMerkle::new_pruned(ht, lv, truncated, 0);
                let im_loc = fs6::merkle::InlineMerkle::new_pruned(ht, lv, truncated, 0);
                std::thread::scope(|sc| {
                    for t in 0..8usize {
                        let im_s = &im_svc;
                        let im_l = &im_loc;
                        let svc_r: &dyn Oracle = &svc;
                        let loc_r: &dyn Oracle = &local;
                        let d = &data;
                        sc.spawn(move || {
                            let first = t * 256;
                            im_s.sink_rows(svc_r, first, &d[first * stride..], stride, 0, 256, 256);
                            im_l.sink_rows(loc_r, first, &d[first * stride..], stride, 0, 256, 256);
                        });
                    }
                });
                let tree_svc = im_svc.finish(&svc);
                let tree_loc = im_loc.finish(&local);
                assert_eq!(
                    tree_svc.into_levels(),
                    tree_loc.into_levels(),
                    "InlineMerkle levels mismatch at width={width} truncated={truncated}"
                );
            }
            drop(svc);
        }
        stop.store(true, Ordering::Relaxed);
        server.join().expect("join mock server");
    }
}
