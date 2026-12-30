//! The lvm6 SNARK prover for one step (WP R3): FORMAT6 v2.5.2 end to end, leaf mode (`b = 0`, step 1) or node mode
//! (`b = 1`, steps 2 … 16). `HDR`, the witness of every block (tree, `STREAM`, sponge rows, typed memory, mini-bus
//! columns), §6.1 commitment, §6.2 tree batch (R2), §6.3 sponge batch, §6.4a typed phases, §6.4b mini-bus, §6.5 ring
//! switching and the `λ₀` batch of the 53 stack claims, §6.6 opening. The caller signs the returned trace (the
//! stream driver's last `SIGN`, or the toy signer in dev).
//!
//! Node mode's `STREAM` (slot 33, CD-circuit.md §0): from word 0 the child's trace stream `0x54 ‖ Σ (enc64 |q| ‖ q ‖ a)`
//! (the bytes `traceDigest` hashes) with its Keccak padding (`PadOkB`: `0x01` at byte `L`, `0x80` in the last byte of
//! block `⌊L/136⌋`), 8 bytes a word; `σ'` at word `sB` (`2^18` at `P18`, `2^17` at `P17`), `σ_leaf` at `sB + 597`,
//! both in `readSig`'s order (`format::put_sig`: index, 133 chain values, 16 path nodes). Every other cell is zero
//! (§2.1).
//!
//! R9: the shape is the build's (`fs6::params::SHAPE`: `P18`, or `P17` with the feature `p17`).

use std::time::Instant;

use keccak_gkr::tree::{self, Tree};
use primitives::field::F64;
use primitives::transcript::ProverState;
use r3core::claim::{PClaim, check_all};
use r3core::layout;
use r3core::open6;

use crate::format::{Sig, Signed, put_sig};
#[cfg(debug_assertions)]
use crate::keccak::data_root;
use crate::keccak::{leaf_stmt, node_stmt};
use fs6::Digest;

/// STUB tables of the mini-bus (`r3mb::stub`) until CD's exist; `refv-full` rebuilds them from the same seed.
pub const MB_SEED: u64 = 1;

/// Result of the stream driver's background `prev.bin` load, parse, statement check, and `accOut` extraction.
pub struct PrevData {
    pub c_prev: Digest,
    pub signed: std::sync::Arc<Signed>,
    pub acc_out: Option<r3typed::Acc>,
    pub sig_job: Option<std::thread::JoinHandle<()>>,
}

/// A node-mode child whose `prev.bin` load + `accOut` computation runs concurrently with `Tree::new_fast_outputs`.
pub struct PendingChild<'a> {
    pub prev_job: std::thread::JoinHandle<PrevData>,
    pub sigma_leaf: &'a SigmaLeaf,
    /// Optional child signature index identifying the final step (used when `!fs6::params::final_is_b()`).
    pub final_idx: Option<u64>,
}

/// The previous step, for node mode.
pub struct Child<'a> {
    /// The child's statement `c'` (`prev.stmt`).
    pub c_prev: Digest,
    /// The child's signed proof `(π', tr', σ')` (`prev.bin`).
    pub signed: &'a Signed,
    /// This step's `σ_leaf` (the zero-item `SIGN`, FORMAT6 §8).
    pub sigma_leaf: &'a SigmaLeaf,
    /// The child's `accOut` (this step's `accIn`).
    pub acc_out: r3typed::Acc,
}

/// `sign-early`: `σ_leaf`, possibly still being signed on another thread; [`SigmaLeaf::get`] waits for it (only
/// `STREAM`'s writer reads it, on the witness thread, well after the proof has begun).
pub struct SigmaLeaf {
    cell: std::sync::OnceLock<Sig>,
    job: std::sync::Mutex<Option<std::thread::JoinHandle<Sig>>>,
}

impl SigmaLeaf {
    pub fn ready(sig: Sig) -> Self {
        Self { cell: std::sync::OnceLock::from(sig), job: std::sync::Mutex::new(None) }
    }

    pub fn pending(job: std::thread::JoinHandle<Sig>) -> Self {
        Self { cell: std::sync::OnceLock::new(), job: std::sync::Mutex::new(Some(job)) }
    }

    pub fn get(&self) -> &Sig {
        self.cell.get_or_init(|| {
            let job = self.job.lock().unwrap().take().expect("σ_leaf: a job or a value");
            job.join().unwrap_or_else(|e| std::panic::resume_unwind(e))
        })
    }
}

/// Which parts to prove (dev: all four in a real proof) and whether to check every stack claim natively.
#[derive(Clone, Copy, Debug)]
pub struct Opts {
    pub sponge: bool,
    pub typed: bool,
    pub mb: bool,
    pub check: bool,
    /// P17F: the final step's WHIR shape (node mode only): `HDR` carries `MAGIC_F`, the opening runs at this shape.
    pub fin: Option<fs6::params::Shape>,
}

impl Default for Opts {
    fn default() -> Self {
        Self { sponge: true, typed: true, mb: !cfg!(any(feature = "every", feature = "p17")), check: false, fin: None }
    }
}

pub struct Proved {
    pub pi: Vec<u8>,
    pub trace: fs6::Trace,
    /// The statement `c` and the data root `h`.
    pub c: Digest,
    pub h: Digest,
    /// This proof's `accOut` (the next step's `accIn`).
    pub acc_out: Option<r3typed::Acc>,
    pub claims: usize,
    pub times: Vec<(&'static str, f64)>,
}

/// Dev (instruction counts by prefix, R3-node.md §5): `LVM6_STOP_AFTER=<phase>` ends the process right after that
/// phase of the first proof made (`witness`, `commit`, `tree`, `rest`), so an SDE icount of the prefix can be taken.
/// It never changes a byte of a proof that is written.
fn stop_after(phase: &str) {
    if std::env::var("LVM6_STOP_AFTER").is_ok_and(|v| v == phase) {
        eprintln!("LVM6_STOP_AFTER={phase}: exit");
        std::process::exit(0);
    }
}

/// The trace stream `0x54 ‖ Σ (enc64 |q| ‖ q ‖ a)` with its Keccak-256 padding to whole 136-byte blocks.
pub fn trace_stream(tr: &fs6::Trace) -> Vec<u8> {
    let mut b = vec![0x54u8];
    for (q, a) in tr {
        b.extend_from_slice(&(q.len() as u64).to_le_bytes());
        b.extend_from_slice(q);
        b.extend_from_slice(a);
    }
    let l = b.len();
    let blocks = l / 136 + 1;
    b.resize(136 * blocks, 0);
    b[l] ^= 0x01;
    b[136 * blocks - 1] ^= 0x80;
    b
}

/// Write the domain tag, framed trace entries and Keccak padding into consecutive STREAM words.
fn write_trace(dst: &mut [F64], tr: &fs6::Trace) -> usize {
    use std::io::Write;
    // SAFETY: F64 is transparent over u64. All bit patterns are valid, and the
    // mutable byte slice covers exactly the borrowed words.
    let bytes = unsafe {
        std::slice::from_raw_parts_mut(dst.as_mut_ptr().cast::<u8>(), std::mem::size_of_val(dst))
    };
    let capacity = bytes.len();
    let mut tail = bytes;
    tail.write_all(&[0x54]).expect("STREAM tag fits");
    for (query, answer) in tr {
        tail.write_all(&(query.len() as u64).to_le_bytes()).expect("STREAM length fits");
        tail.write_all(query).expect("STREAM query fits");
        tail.write_all(answer).expect("STREAM answer fits");
    }
    let used = capacity - tail.len();
    let pad = 136 - used % 136;
    let suffix = &mut tail[..pad];
    suffix.fill(0);
    suffix[0] = 0x01;
    suffix[pad - 1] |= 0x80;
    let padded = used + pad;
    #[cfg(target_endian = "big")]
    for word in &mut dst[..padded / 8] {
        word.0 = word.0.swap_bytes();
    }
    padded
}

/// Node mode's `STREAM` words into the stack; returns the byte length of the padded trace stream.
pub fn write_stream(stack: &mut [F64], child: &Child) -> usize {
    write_stream_at(stack, 0, child)
}

/// Like [`write_stream`], writing into the upper stack slice `stack = &mut full_stack[base..]`.
fn write_stream_at(stack: &mut [F64], base: usize, child: &Child) -> usize {
    assert!(base + stack.len() <= 1 << layout::STACK_LOG);
    let start = layout::stream_idx(0) - base;
    let raw_len = write_trace(&mut stack[start..start + layout::STREAM_SIG], &child.signed.tr);
    let mut sig_bytes = Vec::with_capacity(597 * 8);
    for (sig_base, sig) in [(layout::STREAM_SIG, &child.signed.sig), (layout::STREAM_SIG_LEAF, child.sigma_leaf.get())] {
        sig_bytes.clear();
        put_sig(&mut sig_bytes, sig);
        assert_eq!(sig_bytes.len(), 597 * 8);
        let offset = layout::stream_idx(sig_base) - base;
        for (dst, bytes) in stack[offset..offset + 597].iter_mut().zip(sig_bytes.as_chunks::<8>().0) {
            *dst = F64(u64::from_le_bytes(*bytes));
        }
    }
    raw_len
}

/// R8: load the circuit `Q` in use and compute its witness plan (`r3typed::witness::prewarm`), so that a step's
/// timed part does neither: the stream calls it before `ready`, `full6` before step 1. `LVM6_NO_PRELOAD=1` (dev) skips
/// it (the step then loads `Q` and plans as before R8; the proof is the same).
pub fn preload() {
    if std::env::var_os("LVM6_NO_PRELOAD").is_some_and(|v| v == "1") {
        return;
    }
    let t = Instant::now();
    let c = r3typed::circuit();
    let tl = t.elapsed().as_secs_f64();
    let tp = r3typed::witness::prewarm(&r3sponge::cont_rows());
    // H4: `Q`'s entries grouped by `y` for §6.4a's `Φ_Q` evaluations (`Circuit::phi_q_many_by_y`)
    let t = Instant::now();
    c.phi_prepare();
    if fs6::params::B_ACC8 {
        r3typed::accsum::prepare(c);
    }
    // `leaf-acc`: step 1's `accIn = (0^43, Φ_Q(0^43))`, a constant of `Q` (memoized by `Acc::leaf`)
    let _ = r3typed::Acc::leaf(c);
    let ty = t.elapsed().as_secs_f64();
    // `overlap`: the scratch stack, zeroed before `ready`
    let mut sc = SCRATCH.lock().unwrap();
    if sc.is_none() {
        *sc = Some(open6::zeroed_f64_par(1 << layout::STACK_LOG));
    }
    drop(sc);
    // `zeroed-z` / `zeroed-k`: typed witness `z` (16 MiB) and relayout `k` (4 MiB, unused in Strike 2A), zeroed here (untimed)
    r3typed::witness::give_zeroed_z(r3typed::witness::zeroed_z());
    if r3typed::prove::HAS_RELAYOUT {
        r3typed::prove::give_zeroed_k(r3typed::prove::zeroed_k());
    }
    // `warm-ntt`: every pool thread's NTT scratch at its largest size (`2^19` words: the deep pass's task at P17S
    // and in shape B), grown and zeroed here (before `ready`, untimed) instead of in the step's first encode.
    // Pre-build public NTT twiddle tables for SHAPE and PB before `ready` (untimed, zero input dependency)
    // so the OnceLock initialization stays off the timed path across all 16 step processes.
    for level in fs6::params::SHAPE.levels {
        let _ = pcs::ntt::AdditiveNttF64::standard(level.ht as usize);
    }
    keccak_gkr::prover::prewarm();
    let _ = verifier::subdomain::expand(0);
    let _ = verifier::subdomain::contract(0);
    let _ = fs6::sub32_l0::expand32(0);
    let _ = fs6::sub32_l0::contract64(0);
    let _ = r3core::frob::tau64();
    if fs6::params::final_is_b() {
        let _domain = verifier::subdomain::enter(true);
        for level in fs6::params::PB.levels {
            let _ = pcs::ntt::AdditiveNttF64::standard(level.ht as usize);
        }
        open6::prewarm_recall_policy();
    }
    parallel::on_every_thread(|| pcs::ntt::warm_scratch(1 << 19));
    #[cfg(any(feature = "every", feature = "p17"))]
    if r3typed::witness::pt04_enabled() {
        r3typed::witness::set_par_solve(true);
    }
    eprintln!("preload: Q {} entries in {tl:.3} s, witness plan {tp:.3} s, Φ_Q by y {ty:.3} s", c.ents.len());
}

enum ChildInput<'a, 'b> {
    Leaf,
    Ready(&'b Child<'a>),
    Pending(PendingChild<'a>),
}

enum MainChildMeta {
    Leaf,
    Ready { c_prev: Digest, acc_in: r3typed::Acc },
    Pending { final_idx: Option<u64> },
}

/// Ensures the background `tree-fill` worker always finishes before `stack` or `witness` can be dropped.
struct FillGuard(Option<std::thread::JoinHandle<()>>);

impl FillGuard {
    fn join(mut self) {
        if let Some(h) = self.0.take() {
            h.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
        }
    }
}

impl Drop for FillGuard {
    fn drop(&mut self) {
        if let Some(h) = self.0.take() {
            let _ = h.join();
        }
    }
}

fn spawn_tree_fill(tree_fill: &std::sync::Arc<keccak_gkr::witness::TreeFill>) -> FillGuard {
    let handle = (!tree_fill.is_done()).then(|| {
        let bg = std::sync::Arc::clone(tree_fill);
        std::thread::Builder::new()
            .name("tree-fill".into())
            .stack_size(2 << 20)
            .spawn(move || bg.run_until_done())
            .expect("tree-fill thread starts")
    });
    FillGuard(handle)
}

/// The buffer contains the file bytes. On x86 the tree consumes this allocation directly.
fn build_tree(blocks: Vec<[u64; 4]>) -> (Tree, Digest) {
    #[cfg(debug_assertions)]
    let expected = data_root(primitives::cast_slice(&blocks));
    #[cfg(target_endian = "big")]
    let blocks = {
        let mut blocks = blocks;
        for w in blocks.as_flattened_mut() { *w = w.swap_bytes(); }
        blocks
    };
    #[cfg(any(feature = "every", feature = "p17"))]
    let tr = Tree::new_digests_only(blocks);
    #[cfg(not(any(feature = "every", feature = "p17")))]
    let tr = Tree::new_fast_outputs(blocks);
    let h = tr.root();
    #[cfg(debug_assertions)]
    assert_eq!(h, expected, "D(1) is the contract's dataRoot");
    (tr, h)
}

#[allow(clippy::too_many_arguments)]
fn build_hdr(
    sh: fs6::params::Shape,
    n: u64,
    h: &Digest,
    vk: &Digest,
    is_node: bool,
    c_prev: Digest,
    acc_in: &r3typed::Acc,
    fin: Option<fs6::params::Shape>,
    opts: &Opts,
) -> (fs6::params::Shape, Vec<u8>, Digest) {
    let acc_hdr = opts.typed.then(|| acc_in.to_hdr());
    let b = u64::from(is_node);
    // P17F: the final step's header carries `MAGIC_F` (the seed's domain separation); `Q` reads the header with
    // version 1's magic (`hdr_q`), as `V` does (`hdrBytes` of the parsed view).
    let (wsh, magic) = match fin {
        Some(f) => {
            assert!(is_node, "P17F is the final step's shape: node mode only");
            (f, fs6::schedule::MAGIC_F)
        }
        None => (sh, fs6::schedule::MAGIC),
    };
    let hdr = fs6::schedule::header_magic(&magic, &sh, b, n, h, &c_prev, vk, acc_hdr.as_deref());
    let leaf = leaf_stmt(h, n);
    let c = if is_node { node_stmt(&c_prev, &leaf) } else { leaf };
    (wsh, hdr, c)
}

fn run_upper<'c>(
    stack: &mut [F64],
    base: usize,
    child_in: ChildInput<'_, '_>,
    circ: &'c r3typed::circuit::Circuit,
    hdr_rx: std::sync::mpsc::Receiver<Vec<u8>>,
    prev_tx: std::sync::mpsc::Sender<(Digest, r3typed::Acc, u64)>,
    opts: &Opts,
) -> Upper<'c> {
    match child_in {
        ChildInput::Leaf => {
            drop(prev_tx);
            witness_upper_at(stack, base, None, circ, hdr_rx, opts)
        }
        ChildInput::Ready(ch) => {
            drop(prev_tx);
            witness_upper_at(stack, base, Some(ch), circ, hdr_rx, opts)
        }
        ChildInput::Pending(pending) => {
            let prev = pending.prev_job.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
            let acc_out = prev.acc_out.clone().unwrap_or_else(|| child_acc_out(&prev.signed));
            let sig_idx = prev.signed.sig.idx;
            let _ = prev_tx.send((prev.c_prev, acc_out.clone(), sig_idx));
            drop(prev_tx);
            let ch = Child {
                c_prev: prev.c_prev,
                signed: &prev.signed,
                sigma_leaf: pending.sigma_leaf,
                acc_out,
            };
            let mut u = witness_upper_at(stack, base, Some(&ch), circ, hdr_rx, opts);
            u.prev = Some(prev);
            u
        }
    }
}

/// One step's proof: `xs` the `n·32` data bytes (`n = 2^log_blocks`: `2^18` at `P18`, `2^17` at `P17`), `vk` the
/// stream's key, `child` in node mode.
pub fn prove6(n: u64, xs: &[u8], vk: &Digest, child: Option<&Child>, opts: &Opts) -> Proved {
    let input = match child {
        Some(ch) => ChildInput::Ready(ch),
        None => ChildInput::Leaf,
    };
    let mut blocks = vec![[0u64; 4]; xs.len() / 32];
    primitives::cast_slice_mut(&mut blocks).copy_from_slice(xs);
    prove6_core(n, blocks, vk, input, opts).0
}

/// Stream leaf, including the right child of the last fold.
pub fn prove_leaf(n: u64, blocks: Vec<[u64; 4]>, vk: &Digest, opts: &Opts) -> Proved {
    prove6_core(n, blocks, vk, ChildInput::Leaf, opts).0
}

/// Stream node-mode entry point overlapping `prev.bin` load + `child_acc_out` with tree construction.
pub fn prove6_pending(n: u64, blocks: Vec<[u64; 4]>, vk: &Digest, pending: PendingChild<'_>, opts: &Opts) -> (Proved, PrevData) {
    let (pr, prev) = prove6_core(n, blocks, vk, ChildInput::Pending(pending), opts);
    (pr, prev.expect("PendingChild returns PrevData"))
}

#[cfg(feature = "every")]
struct Stage2Coordinator<'e> {
    sp_w: &'e r3sponge::SpongeWitness,
    ty_w: &'e r3typed::witness::TypedWitness<'e>,
    acc_in: &'e r3typed::Acc,
    stack: &'e [F64],
    sp: Option<r3sponge::SpongeStage2Driver<'e>>,
    ty: Option<r3typed::TypedStage2Driver<'e>>,
    active_mu: Vec<(fs6::schedule::Stage2Rider, primitives::field::F128)>,
    cur_layer: Option<usize>,
}

#[cfg(feature = "every")]
impl<'e> keccak_gkr::prover::Stage2Host for Stage2Coordinator<'e> {
    fn preamble(&mut self, ps: &mut ProverState) {
        let ty = r3typed::start_typed_stage2(ps, self.ty_w, self.acc_in);
        let sp = r3sponge::start_sponge_stage2(&r3core::layout::SP17, ps, self.sp_w, self.stack);
        self.ty = Some(ty);
        self.sp = Some(sp);
    }

    fn begin_round(&mut self, ps: &mut ProverState, step: usize, h: usize) -> ([primitives::field::F128; 4], usize) {
        use fs6::schedule::{STAGE2A_PH, Stage2Rider};
        use primitives::field::F128;
        if self.cur_layer != Some(step) {
            self.active_mu.clear();
            self.cur_layer = Some(step);
        }
        let sp = self.sp.as_mut().expect("Stage2Coordinator: sp initialized");
        let ty = self.ty.as_mut().expect("Stage2Coordinator: ty initialized");
        for s in &STAGE2A_PH {
            if s.layer == step && s.h0 == h {
                ps.grind(1);
                let mu = ps.sample();
                if s.k0 == 0 {
                    match s.r {
                        Stage2Rider::Zc | Stage2Rider::Wire => {
                            let _ = ty.start_rider(s.r);
                        }
                        _ => {
                            let _ = sp.start_rider(s.r);
                        }
                    }
                }
                self.active_mu.push((s.r, mu));
            }
        }
        let mut deg = if step == 0 || h < 6 { 3usize } else { 2usize };
        let mut poly = [F128::ZERO; 4];
        for s in &STAGE2A_PH {
            if s.layer == step && s.h0 <= h && h < s.h0 + s.n {
                deg = deg.max(s.r.deg());
                let mu = self
                    .active_mu
                    .iter()
                    .rev()
                    .find(|&&(r, _)| r == s.r)
                    .expect("active rider mu")
                    .1;
                let rp = match s.r {
                    Stage2Rider::Zc | Stage2Rider::Wire => ty.round_poly(s.r),
                    _ => sp.round_poly(s.r),
                };
                for k in 0..4 {
                    poly[k] += mu * rp[k];
                }
            }
        }
        (poly, deg + 1)
    }

    fn end_round(&mut self, ps: &mut ProverState, step: usize, h: usize, challenge: primitives::field::F128) {
        use fs6::schedule::{STAGE2A_PH, Stage2Rider};
        let sp = self.sp.as_mut().expect("Stage2Coordinator: sp initialized");
        let ty = self.ty.as_mut().expect("Stage2Coordinator: ty initialized");
        // 1. Bind `challenge` into every rider active on `(step, h)` that does NOT end on `(step, h)`.
        for s in &STAGE2A_PH {
            if s.layer == step && s.h0 <= h && h < s.h0 + s.n {
                let is_end = s.h0 + s.n == h + 1 && s.k0 + s.n == s.r.len();
                if !is_end {
                    match s.r {
                        Stage2Rider::Zc | Stage2Rider::Wire => ty.bind_and_maybe_end(ps, s.r, challenge, false),
                        _ => sp.bind_and_maybe_end(ps, s.r, challenge, false),
                    }
                }
            }
        }
        // 2. Bind `challenge` and emit `ends` for every rider ending on `(step, h)`, in `STAGE2A_PH` order.
        for s in &STAGE2A_PH {
            if s.layer == step && s.h0 + s.n == h + 1 && s.k0 + s.n == s.r.len() {
                match s.r {
                    Stage2Rider::Zc | Stage2Rider::Wire => ty.bind_and_maybe_end(ps, s.r, challenge, true),
                    _ => sp.bind_and_maybe_end(ps, s.r, challenge, true),
                }
            }
        }
    }

    fn inflight_claims(&self, step: usize) -> Vec<primitives::field::F128> {
        use fs6::schedule::{STAGE2A_PH, Stage2Rider};
        let sp = self.sp.as_ref().expect("Stage2Coordinator: sp initialized");
        let ty = self.ty.as_ref().expect("Stage2Coordinator: ty initialized");
        STAGE2A_PH
            .iter()
            .filter(|s| s.layer == step && s.k0 + s.n < s.r.len())
            .map(|s| match s.r {
                Stage2Rider::Zc | Stage2Rider::Wire => ty.held_claim(s.r),
                _ => sp.held_claim(s.r),
            })
            .collect()
    }
}

fn prove6_core(n: u64, blocks: Vec<[u64; 4]>, vk: &Digest, child_in: ChildInput<'_, '_>, opts: &Opts) -> (Proved, Option<PrevData>) {
    let sh = fs6::params::SHAPE;
    assert_eq!(n, 1 << sh.log_blocks, "the SNARK branch has one leaf size (BLUEPRINT §2.1)");
    assert_eq!(blocks.len() as u64, n);
    fs6::set_v6(true);
    let o = crate::oracle::get();
    let mut times: Vec<(&'static str, f64)> = Vec::new();

    // `overlap`: non-tree witness blocks (STREAM, sponge Y, typed T/X, mini-bus; slots >= 33) run on a background
    // thread while the main thread builds the data tree (`Tree::new_fast_outputs`) and slots 0..32 (`witness_deferred`).
    // In single-step stream mode (`ONE_STEP && !opts.check`), one pre-zeroed 128 MiB stack is split disjointly at slot
    // 33 (`split_at_mut`), avoiding the second 128 MiB allocation and 26 MiB copy. `TreeFill` (rounds 13..=24) spawns
    // immediately after rounds 1..=12 finish, and parallel `SpongeChain::finish_into` runs on the main thread right
    // after `up.join()` with zero pool contention.
    let t = Instant::now();
    let circ = r3typed::circuit();
    let one_step = ONE_STEP.load(std::sync::atomic::Ordering::Relaxed);
    let dev_diag = std::env::var_os("LVM6_TY_TIE_PROBE").is_some()
        || std::env::var_os("LVM6_TY_DIAG").is_some()
        || std::env::var_os("LVM6_X_CHECK").is_some();
    let use_single = one_step
        && !opts.check
        && !dev_diag
        && std::env::var_os("LVM6_SINGLE_STACK").is_none_or(|v| v != "0");

    let ready_prev_len = match &child_in {
        ChildInput::Ready(ch) => ch.signed.pi.len(),
        _ => 0,
    };
    let main_meta = match &child_in {
        ChildInput::Leaf => MainChildMeta::Leaf,
        ChildInput::Ready(ch) => MainChildMeta::Ready { c_prev: ch.c_prev, acc_in: ch.acc_out.clone() },
        ChildInput::Pending(p) => MainChildMeta::Pending { final_idx: p.final_idx },
    };

    let mut buf = take_scratch();
    let (hdr_tx, hdr_rx) = std::sync::mpsc::channel::<Vec<u8>>();
    let (prev_tx, prev_rx) = std::sync::mpsc::channel::<(Digest, r3typed::Acc, u64)>();

    let (tr, h, hdr, c, acc_in, wsh, witness, stack, tree_fill, fill_guard, sp_w, ty_w, mb_w, prev_data) = if use_single {
        let (tr, h, hdr, c, acc_in, wsh, witness, tree_fill, fill_guard, sp_w, ty_w, mb_w, prev_data) = {
            let (tree_slice, stack_hi) = buf.split_at_mut(UPPER_BASE);
            let (tr, h, hdr, c, acc_in, wsh, witness, tree_fill, fill_guard, upper, stack_hi) = std::thread::scope(|sc| {
                // owned here: if this thread panics before sending, the witness thread's `recv` fails instead of waiting
                let hdr_tx = hdr_tx;
                let up = sc.spawn(move || {
                    let u = run_upper(stack_hi, UPPER_BASE, child_in, circ, hdr_rx, prev_tx, opts);
                    (u, stack_hi)
                });
                let (tr, h) = build_tree(blocks);
                let (is_node, c_prev, acc_in, fin) = match main_meta {
                    MainChildMeta::Leaf => (false, [0u8; 32], r3typed::Acc::leaf(circ), opts.fin),
                    MainChildMeta::Ready { c_prev, acc_in } => (true, c_prev, acc_in, opts.fin),
                    MainChildMeta::Pending { final_idx } => match prev_rx.recv() {
                        Ok((c_prev, acc_in, sig_idx)) => {
                            let fin = opts.fin.or_else(|| {
                                final_idx
                                    .is_some_and(|idx| sig_idx == idx)
                                    .then(fs6::params::final_shape)
                                    .flatten()
                            });
                            (true, c_prev, acc_in, fin)
                        }
                        Err(_) => {
                            let _ = up.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
                            unreachable!("prev_tx dropped without panic");
                        }
                    },
                };
                let (wsh, hdr, c) = build_hdr(sh, n, &h, vk, is_node, c_prev, &acc_in, fin, opts);
                hdr_tx.send(fs6::schedule::hdr_pub(&hdr)).expect("the witness thread waits for HDR");
                drop(hdr_tx);
                // SAFETY: `buf` stays pinned on the heap until `open6::open`; `fill_guard` joins `tree-fill` before
                // `buf` or `witness` can drop or `prove_tree_live` runs; `stack_lo` (slots `0..33`) is disjoint from
                // `stack_hi` (slots `33..64`) and is not mutated again.
                let (witness, tree_fill) = unsafe { tr.witness_deferred_into(tree_slice) };
                let tree_fill = std::sync::Arc::new(tree_fill);
                let fill_guard = spawn_tree_fill(&tree_fill);
                let (upper, stack_hi) = up.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
                (tr, h, hdr, c, acc_in, wsh, witness, tree_fill, fill_guard, upper, stack_hi)
            });
            let Upper { sp_c, ty_w, mb_w, prev } = upper;
            let sp_w = sp_c.map(|c| {
                let r = c.sp_range();
                c.finish_into(&mut stack_hi[r.start - UPPER_BASE..r.end - UPPER_BASE])
            });
            (tr, h, hdr, c, acc_in, wsh, witness, tree_fill, fill_guard, sp_w, ty_w, mb_w, prev)
        };
        (tr, h, hdr, c, acc_in, wsh, witness, buf, tree_fill, fill_guard, sp_w, ty_w, mb_w, prev_data)
    } else {
        let mut scratch = buf;
        std::thread::scope(|sc| {
            let hdr_tx = hdr_tx;
            let up = sc.spawn(move || {
                let u = run_upper(&mut scratch, 0, child_in, circ, hdr_rx, prev_tx, opts);
                (u, scratch)
            });
            let (tr, h) = build_tree(blocks);
            let (is_node, c_prev, acc_in, fin) = match main_meta {
                MainChildMeta::Leaf => (false, [0u8; 32], r3typed::Acc::leaf(circ), opts.fin),
                MainChildMeta::Ready { c_prev, acc_in } => (true, c_prev, acc_in, opts.fin),
                MainChildMeta::Pending { final_idx } => match prev_rx.recv() {
                    Ok((c_prev, acc_in, sig_idx)) => {
                        let fin = opts.fin.or_else(|| {
                            final_idx
                                .is_some_and(|idx| sig_idx == idx)
                                .then(fs6::params::final_shape)
                                .flatten()
                        });
                        (true, c_prev, acc_in, fin)
                    }
                    Err(_) => {
                        let _ = up.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
                        unreachable!("prev_tx dropped without panic");
                    }
                },
            };
            let (wsh, hdr, c) = build_hdr(sh, n, &h, vk, is_node, c_prev, &acc_in, fin, opts);
            hdr_tx.send(fs6::schedule::hdr_pub(&hdr)).expect("the witness thread waits for HDR");
            drop(hdr_tx);
            #[cfg(not(any(feature = "every", feature = "p17")))]
            let zero_end = if opts.check { 64 } else if one_step { 33 } else { wsh.lanes };
            #[cfg(any(feature = "every", feature = "p17"))]
            let zero_end = if opts.check { 16 } else if one_step { 8 } else { 16 };
            let (witness, mut stack, tree_fill) = tr.witness_deferred(zero_end);
            let tree_fill = std::sync::Arc::new(tree_fill);
            let (fill_guard, sp_w, ty_w, mb_w, prev_data) = {
                let (_, stack_hi) = stack.split_at_mut(UPPER_BASE);
                let fill_guard = spawn_tree_fill(&tree_fill);
                let (upper, mut scratch) = up.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
                if one_step && !opts.check {
                    let len = (wsh.lanes - UPPER.start) << layout::ROW_LOG;
                    const CH: usize = 1 << 15;
                    parallel::chunks_mut(&mut stack_hi[..len], CH, |i, dst| {
                        dst.copy_from_slice(&scratch[UPPER_BASE + i * CH..][..dst.len()]);
                    });
                    primitives::release::give(scratch);
                } else {
                    swap_upper_hi(stack_hi, &mut scratch);
                    put_scratch(scratch);
                }
                let Upper { sp_c, ty_w, mb_w, prev } = upper;
                let sp_w = sp_c.map(|c| {
                    let r = c.sp_range();
                    c.finish_into(&mut stack_hi[r.start - UPPER_BASE..r.end - UPPER_BASE])
                });
                (fill_guard, sp_w, ty_w, mb_w, prev)
            };
            (tr, h, hdr, c, acc_in, wsh, witness, stack, tree_fill, fill_guard, sp_w, ty_w, mb_w, prev_data)
        })
    };
    assert_eq!(stack.len(), 1 << layout::STACK_LOG);
    times.push(("witness", t.elapsed().as_secs_f64()));
    stop_after("witness");

    // §6.1.
    // A second `tree-fill` worker for the commit only: the fill is bound by memory writes and
    // `commit0` by compute, so with one worker 35-45 % of the fill was left for §6.2's `claim_all` on the critical
    // path; started here rather than with the first worker, it does not slow the witness stage. Which thread fills a
    // block does not change its contents, so the proof bytes do not depend on it.
    let fill_more = spawn_tree_fill(&tree_fill);
    let t = Instant::now();
    let c0 = open6::commit0(o, &wsh, &stack);
    times.push(("commit", t.elapsed().as_secs_f64()));
    stop_after("commit");
    let mut ps = ProverState::v6(fs6::Transcript::start(o, &hdr).forbid(wsh.forbidden_lengths()));
    let mut claims: Vec<PClaim> = vec![open6::commitment(ps.chain().unwrap(), &wsh, &c0, &stack)];

    // §6.2 (and §6.3 + §6.4a riding under `every` when both `opts.sponge && opts.typed`).
    let t = Instant::now();
    tree_fill.claim_all();
    fill_guard.join();
    fill_more.join();
    // P17 uses slots 0..43 (slots 43..64 are always zero); P18 uses slots 0..46.
    #[cfg(any(feature = "every", feature = "p17"))]
    let live_slots = layout::LANES;
    #[cfg(not(any(feature = "every", feature = "p17")))]
    let live_slots = if layout::ROW_LOG == 18 { 43 } else { layout::LANES };

    #[cfg(feature = "every")]
    let mut stage2_out = None;
    #[cfg(feature = "every")]
    let (op, rode_stage2) = if let (Some(sp_ref), Some(ty_ref)) = (sp_w.as_ref(), ty_w.as_ref()) {
        let mut coord = Stage2Coordinator {
            sp_w: sp_ref,
            ty_w: ty_ref,
            acc_in: &acc_in,
            stack: &stack,
            sp: None,
            ty: None,
            active_mu: Vec::new(),
            cur_layer: None,
        };
        let op = tree::prove_tree_stage2a(&mut ps, &tr, &witness, &stack, live_slots, &mut coord);
        let sp_claims = coord.sp.expect("sp driver").into_claims();
        let (ty_claims, ty_acc) = coord.ty.expect("ty driver").into_output();
        stage2_out = Some((sp_claims, ty_claims, ty_acc));
        (op, true)
    } else {
        (tree::prove_tree_raw(&mut ps, &tr, &witness, &stack, live_slots), false)
    };
    #[cfg(not(feature = "every"))]
    let op = tree::prove_tree_raw(&mut ps, &tr, &witness, &stack, live_slots);

    drop(witness);
    // `early-release`: `Tree`'s 117 MiB buffers (`inputs`, `outputs`, `digests`, `blocks`) are dead from here on
    primitives::release::give(tr.inputs);
    primitives::release::give(tr.outputs);
    primitives::release::give(tr.digests);
    primitives::release::give(tr.blocks);
    let hw: [u64; 4] = std::array::from_fn(|m| u64::from_le_bytes(h[8 * m..8 * m + 8].try_into().unwrap()));
    let wiring = op.wiring_claims(&hw);
    let mut ring = PClaim::ring("1 tree ring", 0, op.inputs.point.clone(), op.inputs.slices.clone(), 0);
    if live_slots == 43 || cfg!(any(feature = "every", feature = "p17")) {
        ring.lanes = Some(r3core::claim::LaneValues::Ring(op.input_lanes, op.shifted));
    }
    claims.push(ring);
    if let Some(out) = op.outputs {
        let mut middle = PClaim::point("2 tree c_out", 0, out.point, out.value);
        if live_slots == 43 {
            middle.lanes = Some(r3core::claim::LaneValues::Point(op.middle_lanes));
        }
        claims.push(middle);
    }
    for (k, (p, v)) in wiring.into_iter().enumerate() {
        let base_idx = if cfg!(any(feature = "every", feature = "p17")) { 2 } else { 3 };
        let name = if k < 8 { format!("{} wiring slot {k}", base_idx + k) } else { format!("{} root {}", base_idx + k, k - 8) };
        claims.push(PClaim::point(name, 0, p, v));
    }
    times.push(("6.2 tree", t.elapsed().as_secs_f64()));
    stop_after("tree");

    #[cfg(feature = "every")]
    let acc_out = if rode_stage2 {
        let (sp_claims, ty_claims, ty_acc) = stage2_out.take().expect("stage2A outputs");
        claims.extend(sp_claims);
        claims.extend(ty_claims);
        drop(sp_w);
        Some(ty_acc)
    } else {
        if let Some(w) = &sp_w {
            let t = Instant::now();
            claims.extend(r3sponge::prove_sponge(&mut ps, w, &stack).claims);
            times.push(("6.3 sponge", t.elapsed().as_secs_f64()));
        }
        drop(sp_w);
        let mut acc = None;
        if let Some(w) = &ty_w {
            let t = Instant::now();
            let out = r3typed::prove_typed(&mut ps, w, &stack, &acc_in);
            claims.extend(out.claims);
            acc = Some(out.acc_out);
            times.push(("6.4a typed", t.elapsed().as_secs_f64()));
        }
        acc
    };

    #[cfg(not(feature = "every"))]
    let acc_out = {
        // §6.3.
        if let Some(w) = &sp_w {
            let t = Instant::now();
            claims.extend(r3sponge::prove_sponge(&mut ps, w, &stack).claims);
            times.push(("6.3 sponge", t.elapsed().as_secs_f64()));
        }
        drop(sp_w);

        // §6.4a, §6.4b.
        let mut acc = None;
        if let Some(w) = &ty_w {
            let t = Instant::now();
            let out = r3typed::prove_typed(&mut ps, w, &stack, &acc_in);
            claims.extend(out.claims);
            acc = Some(out.acc_out);
            times.push(("6.4a typed", t.elapsed().as_secs_f64()));
        }
        #[cfg(not(any(feature = "every", feature = "p17")))]
        if let Some(w) = &mb_w {
            let t = Instant::now();
            claims.extend(r3mb::prove_minibus(&mut ps, w, &stack).claims);
            times.push(("6.4b mb", t.elapsed().as_secs_f64()));
        }
        acc
    };
    if let Some(w) = ty_w {
        primitives::release::give(w.z);
    }
    drop(mb_w);
    // `drop-q` (mem.rs): `Q`'s tables are dead in a stream step from here on
    crate::mem::release_q();
    stop_after("rest");

    if opts.check {
        let t = Instant::now();
        let bad = check_all(&claims, &stack);
        assert!(bad.is_empty(), "stack claims fail natively: {bad:?}");
        times.push(("check", t.elapsed().as_secs_f64()));
    }

    // §6.5, §6.6.
    let t = Instant::now();
    let n_claims = claims.len();
    #[cfg(not(any(feature = "every", feature = "p17")))]
    let (pi, trace) = {
        let ot = open6::open(ps.chain().unwrap(), &wsh, stack, c0, &claims, opts.check);
        times.push(("6.5 batch", ot.batch));
        for (i, s) in ot.levels.iter().enumerate() {
            times.push((["6.6 L0", "6.6 L1", "6.6 L2", "6.6 L3", "6.6 L4+tail"][i.min(4)], *s));
        }
        times.push(("open", t.elapsed().as_secs_f64()));
        let (body, trace) = ps.into_v6();
        ([hdr, body].concat(), trace)
    };
    #[cfg(all(feature = "p17", not(feature = "every")))]
    let (pi, trace) = {
        let (ot, positions) = open6::open_p17_fallback(ps.chain().unwrap(), &wsh, stack, c0, &claims, opts.check);
        times.push(("6.5 batch", ot.batch));
        for (i, s) in ot.levels.iter().enumerate() {
            times.push((["6.6 L0", "6.6 L1", "6.6 L2+tail"][i.min(2)], *s));
        }
        times.push(("open", t.elapsed().as_secs_f64()));
        let (body, trace) = ps.into_v6();
        let front = [hdr, body].concat();
        let pi = if opts.sponge && opts.typed {
            crate::smallcaps::encode_fallback(&front, &trace, &positions)
        } else {
            front
        };
        (pi, trace)
    };
    #[cfg(feature = "every")]
    let (pi, trace) = {
        let raw_prev_len = prev_data.as_ref().map_or(ready_prev_len, |p| p.signed.pi.len());
        let prev_compact_len = if opts.sponge && opts.typed && crate::smallcaps::is_compact_len(raw_prev_len) {
            raw_prev_len
        } else {
            0
        };
        let bits_fn = |body: &[u8]| crate::smallcaps::coded_bits_prefix(&hdr, body);
        let (ot, payload, positions) = open6::open_every_with_ctx(
            ps.chain().unwrap(),
            &wsh,
            stack,
            c0,
            &claims,
            opts.check,
            (opts.sponge && opts.typed).then_some(&bits_fn as &dyn Fn(&[u8]) -> usize),
            prev_compact_len,
        );
        times.push(("6.5 batch", ot.batch));
        for (i, s) in ot.levels.iter().enumerate() {
            times.push((["6.6 L0", "6.6 L1", "6.6 L2+tail"][i.min(2)], *s));
        }
        times.push(("open", t.elapsed().as_secs_f64()));
        let (body, trace) = ps.into_v6();
        let front = [hdr, body].concat();
        let pi = if opts.sponge && opts.typed {
            crate::smallcaps::pack(&front, &payload, &trace, &positions)
        } else {
            [front, payload].concat()
        };
        (pi, trace)
    };
    (Proved { pi, trace, c, h, acc_out, claims: n_claims, times }, prev_data)
}

/// The child's `accOut` (this step's `accIn`), from its signed proof alone (the stream driver reads only `prev.bin`):
/// `r3typed::acc_out_from_proof` (accIn from its `HDR`, `h` from its `BODY`, `κ, r_x, r_y, t` from its trace answers,
/// positions from `fs6::schedule`).
pub fn child_acc_out(signed: &Signed) -> r3typed::Acc {
    #[cfg(feature = "every")]
    {
        if crate::smallcaps::is_compact_len(signed.pi.len()) {
            let front = crate::smallcaps::expand_front(&signed.pi).expect("SmallCapsS2 front");
            return r3typed::acc_out_from_stage2a(&front, &signed.tr);
        }
        return r3typed::acc_out_from_stage2a(&signed.pi[..crate::smallcaps::FRONT_BYTES], &signed.tr);
    }
    #[cfg(not(feature = "every"))]
    r3typed::acc_out_from_proof(&signed.pi, &signed.tr)
}

/// Dev (R7, `LVM6_X_CHECK`): the sponge message cells `X` of rows `split + i` against σ′'s honest Keccak blocks
/// (chain steps, the WOTS leaf's 32 blocks, the 16 path nodes), printed.
fn x_check(stack: &[F64], ch: &Child) {
    use crate::format::{TAG_SIG_NODE, TAG_WOTS, TAG_WOTS_LEAF, WOTS_LEN, trace_digest, wots_digits};
    use r3core::layout::{MSG_LANES, x_idx};
    let blocks = |m: &[u8]| -> Vec<[u64; MSG_LANES]> {
        let mut b = m.to_vec();
        let l = b.len();
        let n = l / 136 + 1;
        b.resize(136 * n, 0);
        b[l] ^= 1;
        b[136 * n - 1] ^= 0x80;
        b.chunks(136).map(|c| std::array::from_fn(|k| u64::from_le_bytes(c[8 * k..8 * k + 8].try_into().unwrap()))).collect()
    };
    let x = |i: usize| -> [u64; MSG_LANES] { std::array::from_fn(|l| stack[x_idx(i, l)].0) };
    let sig = &ch.signed.sig;
    let m = trace_digest(&ch.signed.tr);
    let d = wots_digits(&m);
    let j = sig.idx;
    // honest chain steps (from ots[c] at pos d_c), every pos
    let mut steps = std::collections::HashMap::new();
    let mut ends = Vec::new();
    for c in 0..WOTS_LEN {
        let mut v = sig.ots[c];
        for pos in d[c]..3 {
            let pre = [&[TAG_WOTS][..], &j.to_le_bytes(), &[c as u8, pos as u8], &v].concat();
            steps.insert(blocks(&pre)[0], (c, pos));
            v = keccak256::hash(&pre);
        }
        ends.push(v);
    }
    let mut hits = 0;
    let mut first_miss = Vec::new();
    for i in 0..399 {
        match steps.get(&x(i)) {
            Some(_) => hits += 1,
            None if first_miss.len() < 6 => first_miss.push(i),
            None => {}
        }
    }
    eprintln!("x_check: digits d[128..133] = {:?} (honest, checksum {})", &d[128..], d[..128].iter().map(|v| 3 - v).sum::<u32>());
    for i in 381..399 {
        let w = x(i);
        eprintln!("x_check: row {i}: chain {} pos {} lane0 {:#x} honest {:?}", w[1] >> 8 & 0xff, w[1] >> 16 & 0xff, w[0], steps.get(&w));
    }
    eprintln!("x_check: chain rows 0..399: {hits} match an honest step (honest steps {}), first misses {first_miss:?}", steps.len());
    let leaf = [&[TAG_WOTS_LEAF][..], &j.to_le_bytes(), &ends.concat()].concat();
    let lb = blocks(&leaf);
    let lm: Vec<usize> = (0..lb.len()).filter(|&k| x(399 + k) != lb[k]).collect();
    eprintln!("x_check: leaf blocks {}: mismatching {:?}", lb.len(), &lm[..lm.len().min(10)]);
    if let Some(&k) = lm.first() {
        eprintln!("x_check: block {k} want {:x?}\n          got  {:x?}", lb[k], x(399 + k));
    }
    let mut cur = keccak256::hash(&leaf);
    let mut kk = j;
    for (t, sib) in sig.path.iter().enumerate() {
        let pre = if kk % 2 == 0 { [&[TAG_SIG_NODE][..], &cur, sib].concat() } else { [&[TAG_SIG_NODE][..], sib, &cur].concat() };
        let ok = x(399 + lb.len() + t) == blocks(&pre)[0];
        if !ok || t == 0 {
            eprintln!("x_check: path node {t} (row i {}): {}", 399 + lb.len() + t, if ok { "ok" } else { "MISMATCH" });
        }
        cur = keccak256::hash(&pre);
        kk /= 2;
    }
}

/// `overlap`: the stack slots the non-tree witness blocks occupy:
/// - Strike 2B (`every`): half-slots `16..32` (`[2^21, 2^22)`: `SP`, `X`, `STREAM`, `Y`, `com`);
/// - Legacy (`not(every)`): slots `33..43` (`P17`) or `33..46` (`P18`).
#[cfg(not(any(feature = "every", feature = "p17")))]
const UPPER: std::ops::Range<usize> = 33..if layout::ROW_LOG == 18 { 43 } else { layout::LANES };
#[cfg(any(feature = "every", feature = "p17"))]
const UPPER: std::ops::Range<usize> = 16..32;
const UPPER_BASE: usize = UPPER.start << layout::ROW_LOG;

/// `overlap`: the non-tree blocks' witnesses (`sp_c` is finished on the main thread after `up.join()`).
struct Upper<'c> {
    sp_c: Option<r3sponge::SpongeChain>,
    ty_w: Option<r3typed::witness::TypedWitness<'c>>,
    mb_w: Option<r3mb::MbWitness>,
    prev: Option<PrevData>,
}

static SCRATCH: std::sync::Mutex<Option<Vec<F64>>> = std::sync::Mutex::new(None);

/// `overlap`: the zeroed scratch stack (allocated by [`preload`] before `ready`, or here).
fn take_scratch() -> Vec<F64> {
    SCRATCH.lock().unwrap().take().unwrap_or_else(|| open6::zeroed_f64_par(1 << layout::STACK_LOG))
}

/// `zero-early` (step 16): the zeroed scratch stack if one is kept (`ONE_STEP` off), for one of shape B's copies.
pub(crate) fn kept_scratch() -> Option<Vec<F64>> {
    SCRATCH.lock().unwrap().take()
}

fn put_scratch(s: Vec<F64>) {
    if std::env::var_os("LVM6_SCRATCH_CHECK").is_some() {
        assert!(s.iter().all(|&w| w == F64::ZERO), "overlap: the scratch stack is zero after the swap");
    }
    if ONE_STEP.load(std::sync::atomic::Ordering::Relaxed) {
        // `release-more`: a stream process proves one step, so the scratch is dead: to the release hook (freed into
        // the heap if there is none, as in step 16)
        return primitives::release::give(s);
    }
    *SCRATCH.lock().unwrap() = Some(s);
}

/// `release-more`: set by the stream (one step per process): the scratch stack is not kept for a next step.
pub static ONE_STEP: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

struct SyncPtr(*mut F64);
unsafe impl Sync for SyncPtr {}
unsafe impl Send for SyncPtr {}

/// Swap slots [`UPPER`] of `stack_hi` (starting at `UPPER_BASE`) with `scratch` (full stack), on the pool.
fn swap_upper_hi(stack_hi: &mut [F64], scratch: &mut [F64]) {
    let len = (UPPER.end - UPPER.start) << layout::ROW_LOG;
    assert!(stack_hi.len() >= len && scratch.len() >= UPPER_BASE + len);
    const CH: usize = 1 << 14;
    let sp = SyncPtr(scratch[UPPER_BASE..UPPER_BASE + len].as_mut_ptr());
    parallel::chunks_mut(&mut stack_hi[..len], CH, |i, c| {
        let sp = &sp;
        // SAFETY: chunk `i` of `scratch[UPPER_BASE..UPPER_BASE + len]` is touched by task `i` only, and lies inside the slice.
        let o = unsafe { std::slice::from_raw_parts_mut(sp.0.add(i * CH), c.len()) };
        c.swap_with_slice(o);
    });
}

/// `overlap`: `STREAM`, the sponge rows (`Y` only — `SP` is finished on the main thread after `up.join()`), the typed
/// witness and the mini-bus columns on the upper stack slice `stack = &mut full_stack[base..]` (zero on entry).
fn witness_upper_at<'c>(
    stack: &mut [F64],
    base: usize,
    child: Option<&Child>,
    circ: &'c r3typed::circuit::Circuit,
    hdr_rx: std::sync::mpsc::Receiver<Vec<u8>>,
    opts: &Opts,
) -> Upper<'c> {
    // Every other block before the commitment and before §6.2 (which reads all 64 slots): STREAM, then the sponge
    // rows (they absorb STREAM and X), then T (its `KS` region reads Y), then the mini-bus columns.
    if let Some(ch) = child {
        let raw_len = write_stream_at(stack, base, ch);
        if opts.sponge {
            assert_eq!(raw_len / 136, r3sponge::witness::TRACE_ROWS, "the child's trace stream has B = TRACE_ROWS blocks");
        }
    }
    let mut sp_c = opts.sponge.then(|| r3sponge::SpongeChain::run_at(&r3core::layout::SP17, stack, base, &r3sponge::cont_rows()));
    let hdr_q = hdr_rx.recv().expect("HDR from the tree thread");
    // v4c: the witness runs on the base `Q` (`wcircuit`); `circ` (the relation circuit) is what is proved
    let rel = circ;
    let circ = r3typed::circuit::wcircuit();
    // Dev (`LVM6_TY_TIE_PROBE`, node mode): the accumulator tie rows of `Q`, the witness on this header and on two
    // headers with `accIn` altered (on copies of the stack).
    if base == 0 && opts.typed && child.is_some() && std::env::var_os("LVM6_TY_TIE_PROBE").is_some() {
        eprintln!("typed tie probe: {:?}", r3typed::witness::acc_tie_probe(circ, stack, &hdr_q));
    }
    // R7: if `Q` reads the sponge message cells `X` through `ks` (KSA), the typed witness runs the rows from `split`
    // itself (`X` from their copy rows), then `X` is written and the sponge rows are generated again.
    let link = opts.typed.then(|| r3typed::witness::sponge_link_kept(circ, &r3sponge::cont_rows())).flatten();
    let ty_w = opts.typed.then(|| {
        r3typed::witness::witness_linked_at(circ, stack, base, &r3typed::pub_lanes(&hdr_q), link.as_deref()).unwrap_or_else(|e| {
            // dev (R7): every violated row with its words, sources and values
            if base == 0 && std::env::var_os("LVM6_TY_DIAG").is_some() {
                eprintln!("{}", r3typed::witness::diagnose(circ, stack, &r3typed::pub_lanes(&hdr_q), link.as_deref().cloned()));
            }
            if base == 0
                && let (Some(ch), Some(l)) = (child.filter(|_| std::env::var_os("LVM6_X_CHECK").is_some()), link.as_deref())
            {
                let mut st = stack.to_vec();
                r3typed::witness::x_writes_dev(circ, stack, &r3typed::pub_lanes(&hdr_q), l).iter().for_each(|&(i, v)| st[i] = v);
                x_check(&st, ch);
            }
            panic!("typed witness: {e:?}")
        })
    });
    // v4c: zero the inlined words in `z` and `T` (the relation reads none of them); prove on the relation circuit
    let ty_w = ty_w.map(|w| {
        let mut w: r3typed::TypedWitness<'c> = w;
        r3typed::circuit::zero_inlined(&mut w.z, stack, base);
        w.circ = rel;
        w
    });
    if let Some(w) = ty_w.as_ref().filter(|w| !w.x_writes.is_empty()) {
        w.x_writes.iter().for_each(|&(i, v)| stack[i - base] = v);
        if opts.sponge {
            sp_c.as_mut().unwrap().rerun_at(stack, base);
        }
        if base == 0 && let Some(ch) = child.filter(|_| std::env::var_os("LVM6_X_CHECK").is_some()) {
            x_check(stack, ch);
        }
        // the `ks` words the typed witness used are the stack's now (dev runs without the sponge part skip it)
        for r in circ.regs_of(r3typed::circuit::Src::Ks).filter(|_| opts.sponge) {
            for k in 0..r.len() {
                assert_eq!(stack[r.stack_idx(k) - base], w.z[r.base + k], "ks word {} after the sponge rows", r.base + k);
            }
        }
    }
    let mb_w = (!cfg!(any(feature = "every", feature = "p17")) && opts.mb).then(|| {
        // R7: the blob's MINIBUS tables (their value columns are `T`/`STREAM` words already written), else the stub
        let w = r3mb::export::witness_in_use_at(MB_SEED, stack, base);
        w.write_at(stack, base);
        w
    });
    Upper { sp_c, ty_w, mb_w, prev: None }
}
