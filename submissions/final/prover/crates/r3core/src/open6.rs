//! FORMAT6 v2.4 §6.1 (the commitment and its OOD claim), §6.5 (ring switching and the `λ₀` batch of the stack
//! claims) and §6.6 (the affine-fold WHIR opening), prover side, on the v6 hash chain (`fs6::Transcript`).
//!
//! The mathematics is R1's KAT generator (`tools/refv/src/prover.rs`, accepted by refv at `P18`), which is
//! leanVM's experimental prover transcribed naively: the RS encodes are `pcs::ntt::AdditiveNttF64` (vendored,
//! unchanged); the fold tables, the glue of the OOD and query claims and the tail sumcheck are `pcs::whir`'s
//! `Dense::table`/`Dense::fold`/`glue`/`tail_sumcheck`. What is new here (R3): the batched weight. Claim `k` of
//! §6.5's list has coefficient `λ₀^k`; the weight of every claim is built densely over the whole stack (a ring
//! claim's `Φ(eq(point, ·))` through byte tables of the `F₂`-linear `Φ`), and the opening runs on
//! `w = Σ_k λ₀^k W_k` with target `Σ_k λ₀^k value_k`.
//!
//! Memory at `P18`: the stack as `E` (512 MiB) and the weight (512 MiB) in the transposed layout of `Dense`
//! (coefficient `c` = stack row, lane = slot), level 0's codeword (2^21 × 48 words, 768 MiB) and its tree.

use fs6::{Digest, Oracle, Transcript, Tree6};
use pcs::ntt::AdditiveNttF64;
use primitives::field::{F64, F128};
use verifier::{K, Subspace};

use crate::claim::{PClaim, RingMap, Weight};
use crate::layout::{LANES, ROW_LOG, ROWS, STACK_LOG};

#[inline]
fn fs_f(x: F128) -> fs6::E {
    [x.c0, x.c1]
}
#[inline]
fn f_of(x: fs6::E) -> F128 {
    F128::new(x[0], x[1])
}

/// A committed codeword: rows of `rw` words, a leaf being words `off .. off + n` of its row, and its tree.
pub struct Committed {
    cw: Store,
    rw: usize,
    off: usize,
    n: usize,
    tree: Tree6,
}

/// What a commitment keeps of its codeword.
enum Store {
    /// Every row.
    Whole(Vec<F64>),
    /// `defer-deep`: the encode's state before its deep layers, which a read finishes on the rows it opens.
    Deferred(pcs::open6::Deferred),
    Packed43(pcs::open6::Deferred),
    /// Shape B transforms one representative per group of equal columns.
    Distinct(pcs::open6::Deferred),
}

impl Store {
    /// Its buffer, for the release hook.
    fn into_words(self) -> Vec<F64> {
        match self {
            Store::Whole(w) => w,
            Store::Deferred(d) | Store::Distinct(d) | Store::Packed43(d) => d.into_words(),
        }
    }
}

impl Committed {
    // `fused-commit`: the unfused form, which `encode_commit` reproduces (kept as its reference)
    #[allow(dead_code)]
    fn build(o: &dyn Oracle, l: &fs6::params::Level, cw: Vec<F64>, rw: usize, off: usize, n: usize) -> Self {
        // H4: a leaf is words `off .. off + n` of its row, hashed in place (`Tree6::build_rows`): the codeword's
        // bytes are the words' little-endian bytes (`F64` is `repr(transparent)` over `u64`; little-endian targets).
        const { assert!(cfg!(target_endian = "little")) };
        // SAFETY: `F64` is `repr(transparent)` over `u64`, so `cw` is `8·len` initialized bytes, borrowed here only.
        let bytes = unsafe { std::slice::from_raw_parts(cw.as_ptr().cast::<u8>(), 8 * cw.len()) };
        assert_eq!(cw.len(), rw << l.ht, "2^ht rows");
        let tree = Tree6::build_rows(o, l.ht, l.lv, bytes, 8 * rw, 8 * off, 8 * n);
        Self { cw: Store::Whole(cw), rw, off, n, tree }
    }

    /// True when opening needs the lane-major message (`LaneKeep::Nothing`).
    fn needs_msg(&self) -> bool {
        matches!(&self.cw, Store::Deferred(d) if d.needs_msg())
    }

    /// The rows at the sorted, distinct `positions` (`rw` words each, back to back), if they are not kept whole.
    fn opened_rows(&self, msg: &[F64], positions: &[usize]) -> Option<Vec<F64>> {
        match &self.cw {
            Store::Whole(_) => None,
            Store::Deferred(d) => Some(d.rows(msg, positions)),
            Store::Packed43(code) => {
                let encoded = code.rows(msg, positions);
                let mut rows = vec![F64::ZERO; positions.len() * 48];
                expand_intermediate(&encoded, &mut rows);
                Some(rows)
            }
            Store::Distinct(d) => {
                let mut rows = vec![F64::ZERO; positions.len() * 48];
                let columns = public_columns();
                let encoded = d.rows(msg, positions);
                for ((&position, input), output) in positions.iter().zip(encoded.chunks_exact(32)).zip(rows.chunks_exact_mut(48)) {
                    expand_row(input, &columns[2 * position..][..2], output);
                }
                Some(rows)
            }
        }
    }

    /// Leaf `p`: from the whole codeword, or from `rows`, the rows at `positions` ([`Self::opened_rows`]).
    fn leaf(&self, p: usize, b: &mut Vec<u8>, read: Option<(&[usize], &[F64])>) {
        let row = match (&self.cw, read) {
            (Store::Whole(cw), _) => &cw[p * self.rw..][..self.rw],
            (_, Some((positions, rows))) => {
                let k = positions.binary_search(&p).expect("an opened row was read");
                &rows[k * self.rw..][..self.rw]
            }
            (_, None) => panic!("a deferred codeword's rows are read first"),
        };
        for w in &row[self.off..self.off + self.n] {
            b.extend_from_slice(&w.0.to_le_bytes());
        }
    }

    pub fn cap(&self) -> &[Digest] {
        self.tree.cap()
    }
}

/// `mem-reuse`: `vec![F64(0); n]`, zeroed on the pool. A block of the reused heap (prover `mem.rs`) is not known to
/// be zero, so `calloc` would clear it with one thread's `memset` (384 MiB for level 0's codeword).
pub fn zeroed_f64_par(n: usize) -> Vec<F64> {
    let mut v: Vec<F64> = Vec::with_capacity(n);
    parallel::chunks_mut(&mut v.spare_capacity_mut()[..n], 1 << 15, |_, c| {
        for w in c {
            w.write(F64(0));
        }
    });
    // SAFETY: every one of the `n` elements was written above
    unsafe { v.set_len(n) };
    v
}

/// H4: a codeword buffer of `n` words whose first `msg` words the caller writes (the message block) and whose rest
/// the in-place encode writes before reading (`pcs::ntt`'s `Source::InPlace`: the first pass builds the replicas
/// from block 0), so nothing is zeroed. Dev `LVM6_H4_POISON=1`: the rest is filled with a pattern instead, to show
/// the encode never reads it (the proofs stay byte-identical).
fn codeword_buffer(n: usize, msg: usize) -> Vec<F64> {
    // SAFETY: the caller writes `..msg` before any read, and the encode writes `msg..` before reading it.
    let mut cw: Vec<F64> = unsafe { primitives::uninit_vec(n) };
    if std::env::var_os("LVM6_H4_POISON").is_some_and(|v| v == "1") {
        parallel::chunks_mut(&mut cw[msg..], 1 << 15, |c, s| {
            for (j, w) in s.iter_mut().enumerate() {
                *w = F64(0xA5A5_5A5A_0F0F_F0F0 ^ ((c << 15) + j) as u64);
            }
        });
    }
    cw
}

/// Level 0 of the stack `q` (`2^25` words, slot `s` of row `r` at `r + 2^19·s`): lane `t` of the codeword is slot
/// `LANES−1−t`, after `rw − LANES` zero lanes (`pcs::whir::commit`), so a leaf is slot 45 first, slot 0 last
/// (FORMAT6 §5). R1's `commit0`.
pub fn commit0(o: &dyn Oracle, sh: &fs6::params::Shape, q: &[F64]) -> Committed {
    commit0_impl(o, sh, q, false)
}

/// Truncated-Merkle variant of [`commit0`] for Compact Shape B (`TruncatedDigest`).
pub fn commit0_truncated(o: &dyn Oracle, sh: &fs6::params::Shape, q: &[F64]) -> Committed {
    commit0_impl(o, sh, q, true)
}

/// Number of leading stack lanes that can be nonzero for `sh` (P17S: slots 43..45 are always zero; l54 also projects only the first 43).
#[inline]
fn live_lanes(sh: &fs6::params::Shape) -> usize {
    if fs6::params::B_SWAP && *sh == fs6::params::PB {
        // C36 (32-word result pages, trace tails in use): lanes 41..=45 hold only unreferenced result pages
        41
    } else if sh.lanes == 46 && sh.log_blocks == 17 && sh.stack_log == 24 {
        43
    } else if sh.lanes == 26 && sh.stack_log == 23 {
        25
    } else {
        sh.lanes
    }
}

const REPRESENTATIVES: [usize; 32] = [
    40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25,
    24, 23, 19, 18, 17, 16, 15, 11, 10, 9, 8, 7, 3, 2, 1, 0,
];

pub fn public_columns() -> &'static [F64] {
    static COLUMNS: std::sync::OnceLock<Vec<F64>> = std::sync::OnceLock::new();
    COLUMNS.get_or_init(|| {
        let _domain = verifier::subdomain::enter(true);
        let level = &fs6::params::PB.levels[0];
        let height = level.ht as usize;
        let rate = level.log_inv_rate as usize;
        assert_eq!(height, 17 + rate);
        let mut columns = zeroed_f64_par(2 << height);
        for (index, pair) in columns[..2 << 17].chunks_exact_mut(2).enumerate() {
            pair[0] = F64(fs6::fixed::coefficient(14, index).unwrap());
            pair[1] = F64(fs6::fixed::coefficient(22, index).unwrap());
        }
        AdditiveNttF64::standard(height).encode_interleaved_in_place(&mut columns, 2, rate);
        columns
    })
}

#[inline]
fn expand_row(input: &[F64], public: &[F64], output: &mut [F64]) {
    output[..7].fill(F64::ZERO);
    output[7..25].copy_from_slice(&input[..18]);
    output[25..28].fill(public[1]);
    output[28..33].copy_from_slice(&input[18..23]);
    output[33..36].fill(public[0]);
    output[36..41].copy_from_slice(&input[23..28]);
    output[41..44].fill(public[0]);
    output[44..].copy_from_slice(&input[28..]);
}

fn commit_distinct(o: &dyn Oracle, l: &fs6::params::Level, q: &[F64], r: usize, truncated: bool) -> Committed {
    const N: usize = 1 << 17;
    assert_eq!(l.ht as usize, 17 + r);
    let lane = |i: usize| &q[i * N..][..N];
    for i in [4, 5, 6, 12, 13] {
        assert!(lane(i) == lane(14), "equal transposed sponge columns");
    }
    for i in [20, 21] {
        assert!(lane(i) == lane(22), "equal transposed sponge columns");
    }
    assert!(q[41 * N..46 * N].iter().all(|&v| v == F64::ZERO));
    for slot in [14, 22] {
        assert!(lane(slot).iter().enumerate().all(|(index, value)| Some(value.0) == fs6::fixed::coefficient(slot, index)));
    }
    assert!(verifier::subdomain::active());
    for binary_lane in [29, 31, 33] {
        assert!(lane(binary_lane).iter().all(|word| word.0 <= 1));
    }
    let columns = public_columns();
    let mut msg = codeword_buffer(N * 32, N * 32);
    parallel::chunks_mut(&mut msg, 64 * 32, |t, tile| {
        for (j, &slot) in REPRESENTATIVES.iter().enumerate() {
            for (row, &v) in tile.chunks_exact_mut(32).zip(&lane(slot)[64 * t..]) {
                row[j] = v;
            }
        }
    });
    let merkle = fs6::merkle::InlineMerkle::new_pruned(l.ht, l.lv, truncated, merkle_skip(o, l));
    let sink = |first: usize, block: &[F64]| {
        // Keep each 192 KiB expanded tile on its worker until hashing finishes.
        thread_local! {
            static TILE: std::cell::RefCell<Vec<F64>> = const { std::cell::RefCell::new(Vec::new()) };
        }
        TILE.with_borrow_mut(|tile| {
            tile.resize(512 * 48 + 8, F64::ZERO);
            let pad = tile.as_ptr().align_offset(64);
            for (i, rows) in block.chunks(512 * 32).enumerate() {
                let k = rows.len() / 32;
                let full = &mut tile[pad..][..k * 48];
                let public = &columns[2 * (first + i * 512)..][..2 * k];
                for ((input, pair), output) in rows.chunks_exact(32).zip(public.chunks_exact(2)).zip(full.chunks_exact_mut(48)) {
                    expand_row(input, pair, output);
                }
                let bytes = primitives::cast_slice::<F64, u8>(full);
                merkle.sink_rows(o, first + i * 512, bytes, 384, 16, 368, k);
            }
        });
    };
    let held = std::env::var("LVM6_COSET_HELD").ok().and_then(|s| s.parse().ok()).unwrap_or(16);
    let d = pcs::open6::Deferred::encode_coset(msg, 32, r, held, &sink);
    Committed { cw: Store::Distinct(d), rw: 48, off: 2, n: 46, tree: merkle.finish(o) }
}

fn expand_intermediate(packed: &[F64], padded: &mut [F64]) {
    assert_eq!(packed.len() * 48, padded.len() * 43);
    for (input, output) in packed.chunks_exact(43).zip(padded.chunks_exact_mut(48)) {
        output[5..].copy_from_slice(input);
    }
}

fn commit_intermediate(oracle: &dyn Oracle, level: &fs6::params::Level, message: &[F64], truncated: bool) -> Committed {
    let skip = merkle_skip(oracle, level).min(5);
    let merkle = fs6::merkle::InlineMerkle::new_pruned(level.ht, level.lv, truncated, skip);
    let sink = |first: usize, packed: &[F64]| {
        let mut tile = [F64::ZERO; 256 * 48];
        for (index, rows) in packed.chunks(256 * 43).enumerate() {
            let count = rows.len() / 43;
            let full = &mut tile[..count * 48];
            expand_intermediate(rows, full);
            merkle.sink_rows(oracle, first + index * 256, primitives::cast_slice(full), 384, 16, 368, count);
        }
    };
    let code = pcs::open6::Deferred::encode_lane_major(message, 43, 43, 2, pcs::open6::LaneKeep::BeforeDeep, &sink);
    Committed { cw: Store::Packed43(code), rw: 48, off: 2, n: 46, tree: merkle.finish(oracle) }
}

fn commit0_impl(o: &dyn Oracle, sh: &fs6::params::Shape, q: &[F64], truncated: bool) -> Committed {
    let l = &sh.levels[0];
    let (m, r) = (l.log_msg_cols as usize, l.log_inv_rate as usize);
    // H6 / l18-k645: the shape's own `M`, `m`, and lanes (P17S: M=24, m=18, lanes=46; shape B: M=23, m=17, lanes=46)
    assert_eq!(q.len(), 1 << sh.stack_log);
    assert!(sh.lanes <= (1 << l.fold) && m + l.fold == sh.stack_log as usize);
    // `exact-rows`: a codeword row is the leaf's `lanes` words (was padded with zero lanes to a multiple of 8, which
    // the interleaved NTT encoded as zeros and the leaves never read: P17S 46 of 48 words, shape B 46 of 64). The
    // NTT's columns are independent, so every leaf's words are the same.
    if fs6::params::B_SWAP && *sh == fs6::params::PB && sh.lanes == 46 && m == 17 && r >= 5 {
        return commit_distinct(o, l, q, r, truncated);
    }
    if (m, r, sh.lanes, live_lanes(sh), l.ht) == (18, 2, 46, 43, 20) {
        return commit_intermediate(o, l, &q[..43 << m], truncated);
    }
    let rw = sh.lanes;
    let z = rw - sh.lanes;
    let msg_len = (1usize << m) * rw;
    const TILE: usize = 64;
    let fill_msg = |dst: &mut [F64]| {
        parallel::chunks_mut(dst, TILE * rw, |t, rows| {
            let c0 = t * TILE;
            let k = rows.len() / rw;
            let mut j = 0usize;
            while j < z {
                for i in 0..k {
                    rows[i * rw + j] = F64(0);
                }
                j += 1;
            }
            #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
            while j + 8 <= rw {
                let mut i0 = 0usize;
                while i0 + 8 <= k {
                    let block: [core::arch::x86_64::__m512i; 8] = std::array::from_fn(|lane| {
                        let slot = sh.lanes - 1 - (j + lane - z);
                        primitives::simd::load(&q[c0 + i0 + (slot << m)..][..8], 0)
                    });
                    let cols = primitives::simd::transpose8(block);
                    for (r, &v) in cols.iter().enumerate() {
                        primitives::simd::store(&mut rows[(i0 + r) * rw + j..][..8], 0, v);
                    }
                    i0 += 8;
                }
                for lane in 0..8 {
                    let src = &q[c0 + ((sh.lanes - 1 - (j + lane - z)) << m)..][..k];
                    for i in i0..k {
                        rows[i * rw + j + lane] = src[i];
                    }
                }
                j += 8;
            }
            while j < rw {
                let src = &q[c0 + ((sh.lanes - 1 - (j - z)) << m)..][..k];
                for (i, &v) in src.iter().enumerate() {
                    rows[i * rw + j] = v;
                }
                j += 1;
            }
        });
    };
    if r <= 3 {
        let rw8 = sh.lanes.next_multiple_of(8);
        let z8 = rw8 - sh.lanes;
        let live = live_lanes(sh);
        encode_commit_lane_major(o, l, &q[..live << m], live, rw8, z8, sh.lanes, m + r, r, pcs::open6::LaneKeep::BeforeDeep, truncated)
    } else if r >= 5 || std::env::var("LVM6_B_MODE").is_ok_and(|v| v == "coset") {
        let mut msg = codeword_buffer(msg_len, msg_len);
        fill_msg(&mut msg);
        let held = std::env::var("LVM6_COSET_HELD").ok().and_then(|s| s.parse().ok()).unwrap_or(16);
        encode_commit_coset(o, l, msg, rw, z, sh.lanes, m + r, r, held, truncated)
    } else {
        let mut cw = codeword_buffer((1usize << (m + r)) * rw, msg_len);
        fill_msg(&mut cw[..msg_len]);
        encode_commit_in_place_deferred(o, l, cw, rw, z, sh.lanes, m + r, r, truncated)
    }
}

/// Pruned bottom-level count for `InlineMerkle` on the local oracle (keeps bottom `skip` levels in L1 scratch,
/// cutting DRAM Merkle writes by `2^skip`, and rebuilds opened subtrees on demand). Disabled on the service oracle.
#[inline]
fn merkle_skip(o: &dyn Oracle, l: &fs6::params::Level) -> usize {
    if o.name() != "local" || l.ht < 18 {
        return 0;
    }
    let h = (l.ht - l.lv) as usize;
    // Match `k >> skip >= 8` (full 8-way AVX-512 in `InlineMerkle::sink_rows`, zero scalar fallback):
    // B has 512, 1024 and 256 rows per sink call. In particular
    // the 64-word final level must stop at five to avoid short groups.
    if l.ht == 22 {
        7.min(h)
    } else if l.ht == 21 && l.log_msg_cols == 8 && l.fold == 5 {
        5.min(h)
    } else if l.ht >= 20 {
        6.min(h)
    } else {
        5.min(h)
    }
}

#[allow(clippy::too_many_arguments)]
fn encode_commit_lane_major(
    o: &dyn Oracle,
    l: &fs6::params::Level,
    msg: &[F64],
    n_lanes: usize,
    rw: usize,
    off: usize,
    leaf_n: usize,
    log_d: usize,
    r: usize,
    keep: pcs::open6::LaneKeep,
    truncated: bool,
) -> Committed {
    let rows = 1usize << log_d;
    assert_eq!((rows, (msg.len() / n_lanes) << r), (1usize << l.ht, rows), "a leaf per codeword row");
    let merkle = fs6::merkle::InlineMerkle::new_pruned(l.ht, l.lv, truncated, merkle_skip(o, l));
    let sink = |first: usize, block: &[F64]| {
        let k = block.len() / rw;
        assert!(block.len() == k * rw && first + k <= rows);
        let bytes = unsafe { std::slice::from_raw_parts(block.as_ptr().cast::<u8>(), 8 * block.len()) };
        merkle.sink_rows(o, first, bytes, 8 * rw, 8 * off, 8 * leaf_n, k);
    };
    let d = pcs::open6::Deferred::encode_lane_major(msg, n_lanes, rw, r, keep, &sink);
    let tree = merkle.finish(o);
    Committed { cw: Store::Deferred(d), rw, off, n: leaf_n, tree }
}

#[allow(clippy::too_many_arguments)]
fn encode_commit_in_place_deferred(
    o: &dyn Oracle,
    l: &fs6::params::Level,
    cw: Vec<F64>,
    rw: usize,
    off: usize,
    n: usize,
    log_d: usize,
    r: usize,
    truncated: bool,
) -> Committed {
    let rows = 1usize << log_d;
    assert_eq!((rows, cw.len()), (1usize << l.ht, rows * rw), "a leaf per codeword row");
    let merkle = fs6::merkle::InlineMerkle::new_pruned(l.ht, l.lv, truncated, merkle_skip(o, l));
    let sink = |first: usize, block: &[F64]| {
        let k = block.len() / rw;
        assert!(block.len() == k * rw && first + k <= rows);
        // SAFETY: `F64` is `repr(transparent)` over `u64` (little-endian).
        let bytes = unsafe { std::slice::from_raw_parts(block.as_ptr().cast::<u8>(), 8 * block.len()) };
        merkle.sink_rows(o, first, bytes, 8 * rw, 8 * off, 8 * n, k);
    };
    let d = pcs::open6::Deferred::encode_in_place(cw, rw, r, &sink);
    let tree = merkle.finish(o);
    Committed { cw: Store::Deferred(d), rw, off, n, tree }
}

#[allow(clippy::too_many_arguments)]
fn encode_commit_coset(
    o: &dyn Oracle,
    l: &fs6::params::Level,
    msg: Vec<F64>,
    rw: usize,
    off: usize,
    n: usize,
    log_d: usize,
    r: usize,
    held: usize,
    truncated: bool,
) -> Committed {
    let rows = 1usize << log_d;
    assert_eq!((rows, msg.len() << r), (1usize << l.ht, rows * rw), "a leaf per codeword row");
    let merkle = fs6::merkle::InlineMerkle::new_pruned(l.ht, l.lv, truncated, merkle_skip(o, l));
    let sink = |first: usize, block: &[F64]| {
        let k = block.len() / rw;
        assert!(block.len() == k * rw && first + k <= rows);
        let bytes = unsafe { std::slice::from_raw_parts(block.as_ptr().cast::<u8>(), 8 * block.len()) };
        merkle.sink_rows(o, first, bytes, 8 * rw, 8 * off, 8 * n, k);
    };
    let d = pcs::open6::Deferred::encode_coset(msg, rw, r, held, &sink);
    let tree = merkle.finish(o);
    Committed { cw: Store::Deferred(d), rw, off, n, tree }
}


/// Level `i ≥ 1`: the low part of the folded lane, `2^k` interleaved lanes of `E`, lane `u` at bytes `16u` of the
/// leaf (`pcs::whir::ligero_commit_ext`). R1's `commit_e`.
fn commit_e(o: &dyn Oracle, sh: &fs6::params::Shape, i: usize, p_low: &[F128], truncated: bool) -> Committed {
    let l = &sh.levels[i];
    let (cols, k, r) = (l.log_msg_cols as usize, l.fold, l.log_inv_rate as usize);
    assert_eq!(p_low.len(), 1 << (cols + k));
    let rw = 2 << k;
    let msg = 2 * p_low.len();
    assert_eq!(msg, (1usize << cols) * rw, "p_low fills the message block");
    // `defer-deep`: the message is `p_low`'s words as they are (`E` = two `K` words, low first: what the copy into
    // the codeword's first rows wrote before), and the deep layers are not written back
    let words: &[F64] = primitives::cast_slice(p_low);
    encode_commit_deferred(o, l, words, rw, cols + r, r, truncated)
}

/// `fused-commit`: the in-place encode of `cw` (`2^log_d` rows of `rw` words, the message in its first
/// `2^(log_d − r)` rows), each finished block of rows hashed on the pool task that finished it, while it is in cache
/// (leaf `p` = words `off .. off + n` of row `p`: the queries of [`Committed::build`], through the same oracle), then
/// the levels above: the same commitment as the encode followed by `Committed::build`, without a second sweep of
/// the codeword.
#[allow(dead_code, clippy::too_many_arguments)]
fn encode_commit(
    o: &dyn Oracle,
    l: &fs6::params::Level,
    mut cw: Vec<F64>,
    rw: usize,
    off: usize,
    n: usize,
    log_d: usize,
    r: usize,
    truncated: bool,
) -> Committed {
    let rows = 1usize << log_d;
    assert_eq!((rows, cw.len()), (1usize << l.ht, rows * rw), "a leaf per codeword row");
    let merkle = if truncated {
        fs6::merkle::InlineMerkle::new_truncated(l.ht, l.lv)
    } else {
        fs6::merkle::InlineMerkle::new(l.ht, l.lv)
    };
    let sink = |first: usize, block: &[F64]| {
        let k = block.len() / rw;
        assert!(block.len() == k * rw && first + k <= rows);
        // SAFETY: `F64` is `repr(transparent)` over `u64` (little-endian, as `Committed::build`).
        let bytes = unsafe { std::slice::from_raw_parts(block.as_ptr().cast::<u8>(), 8 * block.len()) };
        merkle.sink_rows(o, first, bytes, 8 * rw, 8 * off, 8 * n, k);
    };
    AdditiveNttF64::standard(log_d).encode_interleaved_in_place_with(&mut cw, rw, r, &sink);
    let tree = merkle.finish(o);
    Committed { cw: Store::Whole(cw), rw, off, n, tree }
}

/// `defer-deep`: [`encode_commit`] of a message held apart, whose deep layers are not written back (leanVM's own
/// `whir::ligero_commit_ext` under `primitives::REBUILD_OVER_STORE`): each finished block is hashed from the deep
/// pass's scratch, and an opening finishes the deep layers again on the rows it reads. The same rows, so the same
/// leaves and tree.
fn encode_commit_deferred(
    o: &dyn Oracle,
    l: &fs6::params::Level,
    msg: &[F64],
    rw: usize,
    log_d: usize,
    r: usize,
    truncated: bool,
) -> Committed {
    let rows = 1usize << log_d;
    assert_eq!((rows, msg.len() << r), (1usize << l.ht, rows * rw), "a leaf per codeword row");
    let merkle = fs6::merkle::InlineMerkle::new_pruned(l.ht, l.lv, truncated, merkle_skip(o, l));
    let sink = |first: usize, block: &[F64]| {
        let k = block.len() / rw;
        assert!(block.len() == k * rw && first + k <= rows);
        // SAFETY: as in `encode_commit`.
        let bytes = unsafe { std::slice::from_raw_parts(block.as_ptr().cast::<u8>(), 8 * block.len()) };
        merkle.sink_rows(o, first, bytes, 8 * rw, 0, 8 * rw, k);
    };
    let d = pcs::open6::Deferred::encode(msg, rw, r, &sink);
    let tree = merkle.finish(o);
    Committed { cw: Store::Deferred(d), rw, off: 0, n: rw, tree }
}

/// §6.1 after the commitment: `CAP(0)` · `B` · `G(g_ood[0])`, `D(24)` → `z₀` · `E(1)` → `y₀`. Returns claim 0.
pub fn commitment(tr: &mut Transcript, sh: &fs6::params::Shape, c0: &Committed, q: &[F64]) -> PClaim {
    tr.absorb_cap(c0.cap());
    tr.bind();
    let mut z0 = vec![ground_pb(tr, sh, fs6::params::PbGroup::Ood(0), sh.levels[0].grind_ood)];
    z0.extend(tr.draws(sh.stack_log as usize - 1));
    let z0: Vec<F128> = z0.into_iter().map(|x| F128::new(x[0], x[1])).collect();
    let live_len = (live_lanes(sh) << (sh.levels[0].log_msg_cols as usize)).min(q.len());
    let (y0, lanes) = primitives::multilinear::mle_eval_lanes(&q[..live_len], &z0, sh.levels[0].log_msg_cols as usize);
    tr.absorb_e(&[[y0.c0, y0.c1]]);
    let mut claim = PClaim::point("0 ood", 0, z0, y0);
    claim.lanes = Some(crate::claim::LaneValues::Point(lanes));
    claim
}

/// L11a B_FRAC: `G` of a shape-B WHIR group at its fractional threshold ([`fs6::params::pb_t`]); otherwise (another
/// shape, B_FRAC off, a grind-0 two-sample OOD group) at `2^(64−g)`.
fn ground_pb(tr: &mut Transcript, sh: &fs6::params::Shape, k: fs6::params::PbGroup, g: u32) -> fs6::E {
    match if *sh == fs6::params::PB { fs6::params::pb_t(k) } else { None } {
        Some(t) => tr.ground_t(t),
        None => tr.ground(g),
    }
}

/// L11a B_FRAC: the query group's threshold of shape B's level `i` (`None`: `2^(64 − grind_query)`).
fn query_t(sh: &fs6::params::Shape, i: usize) -> Option<u64> {
    if *sh == fs6::params::PB { fs6::params::pb_t(fs6::params::PbGroup::Query(i)) } else { None }
}

/// L11a B_OOD2 (dev negative test): `LVM6_B_TAMPER_OOD=i:s` adds 1 to the absorbed answer of level `i`'s OOD sample `s`
/// (the prover's own claims stay honest), so `V`'s terminal check must reject. Read only in a B_OOD2 build.
fn ood_tamper(i: usize, s: usize) -> F128 {
    let hit = fs6::params::B_OOD2
        && std::env::var("LVM6_B_TAMPER_OOD").is_ok_and(|v| v == format!("{i}:{s}"));
    if hit { F128::ONE } else { F128::ZERO }
}

/// §6.1 of shape B with B_OOD2 at level 0: `CAP(0)` · `B` · `G(g)`, `D(2M − 1 − m)` → `z₀`, `z₀'` (`z₀'` shares `z₀`'s
/// first `m = B_OOD2_L0M` coordinates) · `E(2)` → `y₀, y₀'`. Returns claims 0 and 1. Without it, [`commitment`].
pub fn commitment_b(tr: &mut Transcript, sh: &fs6::params::Shape, c0: &Committed, q: &[F64]) -> Vec<PClaim> {
    if fs6::params::pb_ood_samples(0) == 1 {
        return vec![commitment(tr, sh, c0, q)];
    }
    tr.absorb_cap(c0.cap());
    tr.bind();
    let mu = sh.stack_log as usize;
    let m = fs6::params::B_OOD2_L0M;
    let mut d = vec![tr.ground(sh.levels[0].grind_ood)];
    d.extend(tr.draws(2 * mu - 1 - m));
    let d: Vec<F128> = d.into_iter().map(|x| F128::new(x[0], x[1])).collect();
    let z0 = d[..mu].to_vec();
    let z1: Vec<F128> = z0[..m].iter().chain(&d[mu..]).copied().collect();
    let live_len = (live_lanes(sh) << (sh.levels[0].log_msg_cols as usize)).min(q.len());
    let (y0, y1) = primitives::multilinear::mle_eval_pair_par(&q[..live_len], &z0, &z1, m);
    let (t0, t1) = (y0 + ood_tamper(0, 0), y1 + ood_tamper(0, 1));
    tr.absorb_e(&[[t0.c0, t0.c1], [t1.c0, t1.c1]]);
    vec![PClaim::point("0 ood", 0, z0, y0), PClaim::point("1 ood2", 0, z1, y1)]
}

// ------------------------------------------------------------------------------------------- the batched weight

/// `Φ` as 16 byte tables: `Φ(v) = ⊕_j T_j[byte j of (c₀ ‖ c₁)]` (`Φ` is `F₂`-linear).
fn phi_tables(c: &[F128; 64]) -> Vec<[F128; 256]> {
    (0..16)
        .map(|j| {
            let mut t = [F128::ZERO; 256];
            for bit in 0..8 {
                let b = 8 * j + bit;
                let v = if b < 64 { F128::new(1 << b, 0) } else { F128::new(0, 1 << (b - 64)) };
                let img = RingMap::apply(c, v);
                let step = 1usize << bit;
                for x in 0..step {
                    t[x + step] = t[x] + img;
                }
            }
            t
        })
        .collect()
}

#[inline]
fn phi_by_tables(t: &[[F128; 256]], v: F128) -> F128 {
    let mut acc = F128::ZERO;
    for j in 0..8 {
        acc += t[j][(v.c0 >> (8 * j)) as usize & 0xff];
        acc += t[8 + j][(v.c1 >> (8 * j)) as usize & 0xff];
    }
    acc
}

/// The weight of `claim` on its block, times `scale`, in block order (`2^μ` entries).
fn block_weight(claim: &PClaim, scale: F128, maps: &[RingMap; 2]) -> Vec<F128> {
    match &claim.weight {
        Weight::Point { point, .. } => {
            let mut t = primitives::multilinear::eq_table(point);
            parallel::chunks_mut(&mut t, 1 << 12, |_, ch| ch.iter_mut().for_each(|x| *x *= scale));
            t
        }
        Weight::Ring { point, map, .. } => {
            let tabs = phi_tables(&maps[*map].coefficients());
            let mut t = primitives::multilinear::eq_table(point);
            parallel::chunks_mut(&mut t, 1 << 12, |_, ch| ch.iter_mut().for_each(|x| *x = scale * phi_by_tables(&tabs, *x)));
            t
        }
        Weight::Points { off, mu, terms } => {
            let base = off << mu;
            let mut t = vec![F128::ZERO; 1 << mu];
            for (offset, point, coef) in terms {
                let s = scale * *coef;
                if s.is_zero() {
                    continue;
                }
                let eq = primitives::multilinear::eq_table(point);
                let at = *offset - base;
                for (o, e) in t[at..at + eq.len()].iter_mut().zip(eq) {
                    *o += s * e;
                }
            }
            t
        }
        Weight::Dense { mu, fill, .. } => {
            let mut t = vec![F128::ZERO; 1 << mu];
            fill(scale, &mut t);
            t
        }
    }
}

/// `w` in `Dense`'s layout (`w[r·64 + slot]` = weight at stack index `r + 2^19·slot`): `Σ_k λ₀^k W_k`.
fn batched_weight(claims: &[PClaim], lambda0: F128, maps: &[RingMap; 2]) -> (Vec<F128>, F128) {
    let mut w = vec![F128::ZERO; 1 << STACK_LOG];
    let (mut scale, mut target) = (F128::ONE, F128::ZERO);
    // Point claims on whole slots (`μ ≥ 19`) factor as `eq_row(p[..19], r)·coef(slot)`: grouped by row point, one
    // pass per group adds `eq_row[r]·coef[s]` (the wiring claims share `(ρ, 0)`, the root claims `0^19`).
    let mut groups: Vec<(Vec<F128>, [F128; 64])> = Vec::new();
    for c in claims {
        target += scale * c.batch_value(maps);
        if let Weight::Point { off, point } = &c.weight
            && point.len() >= ROW_LOG
        {
            let (off, mu) = (*off, point.len());
            let gi = match groups.iter().position(|(p, _)| p[..] == point[..ROW_LOG]) {
                Some(i) => i,
                None => {
                    groups.push((point[..ROW_LOG].to_vec(), [F128::ZERO; 64]));
                    groups.len() - 1
                }
            };
            let eq_hi = primitives::multilinear::eq_table(&point[ROW_LOG..]);
            for s in 0..64usize {
                if s >> (mu - ROW_LOG) == off {
                    groups[gi].1[s] += scale * eq_hi[s & ((1 << (mu - ROW_LOG)) - 1)];
                }
            }
            scale *= lambda0;
            continue;
        }
        let (off, mu) = c.weight.block();
        let bw = block_weight(c, scale, maps);
        let base = off << mu;
        let (lo, hi) = (base, base + (1 << mu));
        let (s_lo, s_hi) = (lo >> ROW_LOG, (hi - 1) >> ROW_LOG);
        parallel::chunks_mut(&mut w, 64, |r, row| {
            for s in s_lo..=s_hi {
                let x = r + (s << ROW_LOG);
                if x >= lo && x < hi {
                    row[s] += bw[x - base];
                }
            }
        });
        scale *= lambda0;
    }
    for (rp, coef) in &groups {
        let eq_row = primitives::multilinear::eq_table(rp);
        let coef: Vec<(usize, F128)> = coef.iter().enumerate().filter(|(_, c)| **c != F128::ZERO).map(|(s, &c)| (s, c)).collect();
        parallel::chunks_mut(&mut w, 64, |r, row| {
            if eq_row[r] != F128::ZERO {
                let er = eq_row[r];
                for &(s, c) in &coef {
                    row[s] += er * c;
                }
            }
        });
    }
    (w, target)
}

// ------------------------------------------------------------------------------------------- WHIR (R1's Dense)

/// One fold round's challenges: `P = G + (α + β X) F` (`L:whir.rs:150`).
#[derive(Clone, Copy, Debug)]
struct FoldRound {
    alpha: F128,
    beta: F128,
}

impl FoldRound {
    /// The claim after the round from the table `[v_G, v_F, t₀, t₁]` (`L:whir.rs:304`).
    fn next_claim(&self, claim: F128, t: &[F128]) -> F128 {
        let (u0, w, c0, c1) = (t[0], t[1], t[2], t[3]);
        let (a, b) = (self.alpha, self.beta);
        u0 + b * c0 + a * (u0 + claim + a * w + b * (c0 + c1))
    }
}

/// `a_i = W_(i+1)(β_(i+1)) / W_i(β_i)²` (`L:whir.rs` test `times_x`).
fn x_constants(n: usize) -> Vec<K> {
    let roots = verifier::subspace_roots(n + 1);
    (0..n).map(|i| roots[i + 1] * roots[i].square().inv()).collect()
}

/// Fill unused shape-B assignment cells to make the signature half of STREAM
/// equal to C1 + X*C0 + a constant in the additive NTT basis. C0 and C1 are
/// the first two committed result lanes of this copy. Only the first 1194
/// words of the signature lane are used by the circuit. In this range the
/// odd coefficients of both result lanes are free (see NOTES).
pub fn fill_signature_lane(com: &mut [F64], sig: &mut [F64]) {
    const N: usize = 1 << 17;
    const USED: usize = 2 * 597;
    let (a, b) = com[..2 * N].split_at_mut(N);
    assert_eq!(sig.len(), N);
    assert_eq!(a[N - 1], F64::ZERO);
    let mut lead = [F64::ONE; 18];
    for (i, c) in x_constants(17).iter().enumerate() {
        lead[i + 1] = lead[i] * F64(c.0);
    }
    let inv = lead.map(F64::inv);
    // Accumulate X*C0 from high degree to low. For odd j, the leading
    // coefficient of X*B_j fixes position j+1. All other terms have
    // index <= j, so later choices cannot spoil an even position.
    let mut prod = vec![F64::ZERO; N];
    for j in (0..N - 1).rev() {
        let t = j.trailing_ones() as usize;
        if j < USED - 1 && j & 1 == 1 {
            assert_eq!(a[j], F64::ZERO);
            a[j] = (sig[j + 1] + b[j + 1] + prod[j + 1]) * inv[t];
        }
        if a[j] != F64::ZERO {
            prod[j + 1] += a[j] * lead[t];
            for k in 0..t {
                prod[j & !((1 << k) - 1)] += a[j] * lead[k];
            }
        }
    }
    for j in (1..USED).step_by(2) {
        assert_eq!(b[j], F64::ZERO);
        b[j] = sig[j] + prod[j];
    }
    for j in 1..USED {
        assert_eq!(sig[j], b[j] + prod[j]);
    }
    for j in USED..N {
        sig[j] = b[j] + prod[j];
    }
}

/// `X · H` in the novel basis (refv `arith::times_x_strided`).
fn times_x_strided(h: &[F128], first: usize, stride: usize, count: usize, a: &[K]) -> Vec<F128> {
    let mut out = vec![F128::ZERO; count + 1];
    for c in 0..count {
        let v = h[first + stride * c];
        let t = c.trailing_ones() as usize;
        let mut prod = K(1);
        for (j, &aj) in a.iter().enumerate().take(t) {
            out[c & !((1 << j) - 1)] += v.mul_base(F64(prod.0));
            prod = prod * aj;
        }
        out[c + 1] += v.mul_base(F64(prod.0));
    }
    out
}

/// `X_c(x) = Π_{i: c_i = 1} What_i(x)` for `c < count` (`L:whir.rs:126`).
fn novel_basis(what: &[K], count: usize) -> Vec<K> {
    let mut basis = vec![K(1)];
    for &v in what {
        if basis.len() >= count {
            break;
        }
        let doubled: Vec<K> = basis.iter().map(|&b| b * v).collect();
        basis.extend(doubled);
    }
    basis.truncate(count);
    basis
}

/// Lanes in the clear, coefficient by coefficient: coefficient `c` of lane `l` at `c·stride + l`.
struct Dense {
    f: Vec<F128>,
    w: Vec<F128>,
    stride: usize,
}

impl Dense {
    fn xf(&self) -> Vec<Vec<F128>> {
        let (s, ncols) = (self.stride, self.f.len() / self.stride);
        let a = x_constants((usize::BITS - ncols.leading_zeros()) as usize + 2);
        parallel::map_collect(s / 2, |m| times_x_strided(&self.f, 2 * m, s, ncols, &a))
    }

    /// `[v_G, v_F, t₀, t₁]`. The lane pairs are summed in a fixed order (deterministic).
    fn table(&self, xf: &[Vec<F128>]) -> [F128; 4] {
        let (s, f, w) = (self.stride, &self.f, &self.w);
        let low = w.len() / s;
        let parts = parallel::map_collect(s / 2, |m| {
            let mut acc = [F128::ZERO; 4];
            for c in 0..low {
                let (w0, w1, ff, g, x) = (w[c * s + 2 * m], w[c * s + 2 * m + 1], f[c * s + 2 * m], f[c * s + 2 * m + 1], xf[m][c]);
                acc[0] += w0 * g;
                acc[1] += (w0 + w1) * ff;
                acc[2] += w0 * x;
                acc[3] += w1 * x;
            }
            acc
        });
        parts.into_iter().fold([F128::ZERO; 4], |a, b| std::array::from_fn(|k| a[k] + b[k]))
    }

    fn fold(&mut self, xf: &[Vec<F128>], r: FoldRound) {
        let (s, pairs) = (self.stride, self.stride / 2);
        let ncols = self.f.len() / s;
        let f = &self.f;
        let mut next = vec![F128::ZERO; (ncols + 1) * pairs];
        parallel::chunks_mut(&mut next, pairs, |c, out| {
            for (m, o) in out.iter_mut().enumerate() {
                let bx = r.beta * xf[m][c];
                *o = if c == ncols { bx } else { f[c * s + 2 * m + 1] + r.alpha * f[c * s + 2 * m] + bx };
            }
        });
        let mut w = vec![F128::ZERO; self.w.len() / 2];
        let old = &self.w;
        parallel::chunks_mut(&mut w, 1 << 12, |c, out| {
            for (j, o) in out.iter_mut().enumerate() {
                let i = (c << 12) + j;
                *o = old[2 * i] + r.alpha * (old[2 * i] + old[2 * i + 1]);
            }
        });
        (self.f, self.w, self.stride) = (next, w, pairs);
    }

    fn claim(&self) -> F128 {
        let parts = parallel::map_collect(self.w.len().div_ceil(1 << 14), |c| {
            let lo = c << 14;
            let hi = (lo + (1 << 14)).min(self.w.len());
            (lo..hi).fold(F128::ZERO, |a, i| a + self.w[i] * self.f[i])
        });
        parts.into_iter().fold(F128::ZERO, |a, b| a + b)
    }
}

fn draw_positions(tr: &mut Transcript, l: &fs6::params::Level) -> Vec<usize> {
    let mut draws = vec![tr.ground(l.grind_query)];
    draws.extend(tr.draws(l.position_draws() - 1));
    fs6::merkle::positions(&draws, l.ht, l.queries)
}

/// Prepare rows and (for pruned trees) the on-demand bottom-`skip` [`fs6::merkle::SubtreeCache`] for `pos`.
fn prepare_open(
    o: &dyn Oracle,
    cur: &Committed,
    msg: &[F64],
    pos: &[usize],
) -> (Vec<usize>, Option<Vec<F64>>, Option<fs6::merkle::SubtreeCache>) {
    let skip = cur.tree.skip();
    if skip == 0 {
        let mut sorted = pos.to_vec();
        sorted.sort_unstable();
        sorted.dedup();
        let rows = cur.opened_rows(msg, &sorted);
        return (sorted, rows, None);
    }
    let mut subs: Vec<usize> = pos.iter().map(|&p| p >> skip).collect();
    subs.sort_unstable();
    subs.dedup();
    let leaf_n = 1usize << skip;
    let mut all_pos = Vec::with_capacity(subs.len() * leaf_n);
    for &sub in &subs {
        let base = sub << skip;
        for j in 0..leaf_n {
            all_pos.push(base + j);
        }
    }
    let rows = cur.opened_rows(msg, &all_pos);
    const { assert!(cfg!(target_endian = "little")) };
    let cache = if let Some(ref r) = rows {
        // SAFETY: `F64` is `repr(transparent)` over `u64` (little-endian).
        let bytes = unsafe { std::slice::from_raw_parts(r.as_ptr().cast::<u8>(), 8 * r.len()) };
        let sub_bytes = leaf_n * 8 * cur.rw;
        fs6::merkle::SubtreeCache::build_from_rows(
            o,
            skip,
            cur.tree.truncated,
            &subs,
            8 * cur.rw,
            8 * cur.off,
            8 * cur.n,
            &|i| &bytes[i * sub_bytes..(i + 1) * sub_bytes],
        )
    } else if let Store::Whole(ref cw) = cur.cw {
        fs6::merkle::SubtreeCache::build_from_rows(
            o,
            skip,
            cur.tree.truncated,
            &subs,
            8 * cur.rw,
            8 * cur.off,
            8 * cur.n,
            &|i| {
                let base = (subs[i] << skip) * cur.rw;
                let slice = &cw[base..base + leaf_n * cur.rw];
                // SAFETY: `F64` is `repr(transparent)` over `u64` (little-endian).
                unsafe { std::slice::from_raw_parts(slice.as_ptr().cast::<u8>(), 8 * slice.len()) }
            },
        )
    } else {
        unreachable!("Deferred Store always yields Some(rows)");
    };
    (all_pos, rows, Some(cache))
}

fn open_level(tr: &mut Transcript, cur: &Committed, msg: &[F64], pos: &[usize]) {
    let o = tr.oracle();
    let (sorted, rows, cache) = prepare_open(o, cur, msg, pos);
    let read = rows.as_deref().map(|r| (&sorted[..], r));
    for &p in pos {
        tr.open_cached(&cur.tree, &[p], &|p, b: &mut Vec<u8>| cur.leaf(p, b, read), cache.as_ref());
    }
}

fn open_level_compact(
    tr: &mut Transcript,
    cur: &Committed,
    msg: &[F64],
    pos: &[usize],
    zeros: usize,
    tail_omit: usize,
    payload: &mut Vec<u8>,
) {
    let o = tr.oracle();
    let (sorted, rows, cache) = prepare_open(o, cur, msg, pos);
    let read = rows.as_deref().map(|r| (&sorted[..], r));
    let word = |buf: &[u8], offset| F64(u64::from_le_bytes(buf[offset..offset + 8].try_into().unwrap()));
    let constants = (zeros == 24 && !fs6::params::B_SWAP).then(|| [word(payload, 0), word(payload, 8)]);
    let leaf = |p, b: &mut Vec<u8>| {
        cur.leaf(p, b, read);
        if let Some([ca, cb]) = constants {
            // Check both dropped words against the full NTT result before packing.
            let x = F64(p as u64);
            assert_eq!(word(b, 144), ca + word(b, 128) + x * word(b, 136));
            assert_eq!(word(b, 0), cb + word(b, 64) + x * word(b, 72));
        }
    };
    tr.open_compact_cached(&cur.tree, pos, zeros, tail_omit, &leaf, payload, cache.as_ref());
}

// ------------------------------------------------------------------------- R5: leanVM's opening machinery

/// §6.5's list as leanVM's opening terms (`pcs::open6`), claim `k` scaled by `λ₀^k`, and the batched target.
/// A point claim is a point term; a ring claim a ring term with its map's 128 coordinate weights; a dense weight is
/// cut into the stack's blocks of `2^low_vars` words, each block `v₀·N` (`v₀` its first nonzero entry), the blocks
/// of one lane with the same `N` making one lane term (`low = N`, `gamma(h) = v₀` of block `h`).
pub struct Terms6 {
    pub points: Vec<pcs::open6::PointTerm>,
    pub lanes: Vec<pcs::open6::LaneTerm>,
    pub rings: Vec<pcs::open6::RingTerm>,
    pub target: F128,
}

/// C34: the batched weight on the transposed stack (`Lvm6SpongeTranspose.transposeBits`): `W'(x) = W(τ x)`, `τ` the
/// conditional exchange of address bits. Regions, by the address's top bits: `[0, 2^21)` exchanges bits 10..14 with
/// 17..21, `[2^21, 3·2^20)` bits 10..13 with 17..20, `[6·2^19, 7·2^19)` bits 11..13 with 17..19; the rest
/// (`[7·2^19, 2^23)`) is unchanged. A point or ring term is cut where it crosses regions (its top coordinates
/// become scalars) and its coordinates are exchanged inside a moved region; a lane term moves block by block.
fn transpose_terms(terms: &mut Terms6) {
    use pcs::open6::{LaneTerm, PointTerm, RingTerm};
    /// `(region base, log size, first low bit, bits exchanged)` of the moved regions.
    const MOVED: [(usize, usize, usize, usize); 3] = [(0, 21, 10, 4), (1 << 21, 20, 10, 3), (6 << 19, 19, 11, 2)];
    const FIXED_FROM: usize = 7 << 19;
    // the pieces `(offset, point, factor)` of `eq(point, ·)` on `[offset, offset + 2^|point|)`
    fn pieces(offset: usize, point: &[F128], factor: F128, out: &mut Vec<(usize, Vec<F128>, F128)>) {
        let size = 1usize << point.len();
        // a term is an aligned block (`initial_basis6` asks the same of every term it is given)
        assert!(offset.is_multiple_of(size) && offset + size <= 1 << 23, "an aligned block of the stack");
        if offset >= FIXED_FROM {
            out.push((offset, point.to_vec(), factor));
            return;
        }
        if let Some(&(base, log, low, width)) = MOVED.iter().find(|r| r.0 <= offset && offset + size <= r.0 + (1 << r.1)) {
            let mut moved = point.to_vec();
            for bit in point.len()..log {
                moved.push(if offset & (1 << bit) == 0 { F128::ZERO } else { F128::ONE });
            }
            for bit in low..low + width {
                moved.swap(bit, bit + 17 - low);
            }
            out.push((base, moved, factor));
            return;
        }
        // the block spans several regions: cut it on its top coordinate
        let (top, rest) = point.split_last().expect("a block inside no region has a coordinate");
        pieces(offset, rest, factor * (F128::ONE + *top), out);
        pieces(offset + size / 2, rest, factor * *top, out);
    }
    for term in std::mem::take(&mut terms.points) {
        let mut parts = Vec::new();
        pieces(term.offset, &term.point, term.lambda, &mut parts);
        terms.points.extend(parts.into_iter().map(|(offset, point, lambda)| PointTerm { offset, point, lambda }));
    }
    for term in std::mem::take(&mut terms.rings) {
        let mut parts = Vec::new();
        pieces(term.offset, &term.point, F128::ONE, &mut parts);
        for (offset, point, factor) in parts {
            let weights = if factor == F128::ONE {
                term.weights
            } else {
                // `Phi(factor · e_idx)` by `F₂`-linearity on the coordinate basis
                std::array::from_fn(|idx| {
                    let scaled = pcs::open6::coordinate_basis(idx) * factor;
                    let mut sum = F128::ZERO;
                    for (limb, mut mask) in [scaled.c0, scaled.c1].into_iter().enumerate() {
                        while mask != 0 {
                            sum += term.weights[64 * limb + mask.trailing_zeros() as usize];
                            mask &= mask - 1;
                        }
                    }
                    sum
                })
            };
            terms.rings.push(RingTerm { offset, point, weights });
        }
    }
    for term in std::mem::take(&mut terms.lanes) {
        // a lane's gamma index is its address bits 10..17
        let Some(&(base, _, low, width)) = MOVED.iter().find(|r| r.0 <= term.lane << 17 && term.lane << 17 < r.0 + (1 << r.1)) else {
            terms.lanes.push(term);
            continue;
        };
        assert_eq!(term.gamma.len(), 128);
        let (shift, mask) = (low - 10, (1usize << width) - 1);
        let old = term.lane - (base >> 17);
        for lane in 0..1usize << width {
            let mut gamma = vec![F128::ZERO; 128];
            let mut any = false;
            for index in (0..128).filter(|index| (index >> shift) & mask == lane) {
                let value = term.gamma[index];
                any |= !value.is_zero();
                gamma[index & !(mask << shift) | (old << shift)] = value;
            }
            if any {
                terms.lanes.push(LaneTerm { lane: (base >> 17) + lane, gamma, low: term.low.clone(), lambda: term.lambda });
            }
        }
    }
}

pub fn terms6(claims: &[PClaim], lambda0: F128, maps: &[RingMap; 2]) -> Terms6 {
    terms6_where_for(ROW_LOG, LANES, claims, lambda0, maps, &|_| true)
}

/// [`terms6`] for an explicit L0 lane log-width `row_log` and committed lane count `max_lanes`.
pub fn terms6_for(row_log: usize, max_lanes: usize, claims: &[PClaim], lambda0: F128, maps: &[RingMap; 2]) -> Terms6 {
    terms6_where_for(row_log, max_lanes, claims, lambda0, maps, &|_| true)
}

/// [`terms6`] over the claims `keep` selects (the others keep their power of `λ₀` but add nothing).
pub fn terms6_where(claims: &[PClaim], lambda0: F128, maps: &[RingMap; 2], keep: &dyn Fn(&PClaim) -> bool) -> Terms6 {
    terms6_where_for(ROW_LOG, LANES, claims, lambda0, maps, keep)
}

fn terms6_where_for(
    row_log: usize,
    max_lanes: usize,
    claims: &[PClaim],
    lambda0: F128,
    maps: &[RingMap; 2],
    keep: &dyn Fn(&PClaim) -> bool,
) -> Terms6 {
    use pcs::open6::{DEGREE_E, PointTerm, RingTerm};
    let mut t = Terms6 { points: Vec::new(), lanes: Vec::new(), rings: Vec::new(), target: F128::ZERO };
    let mut index = LaneIndex::new();
    let mut scale = F128::ONE;
    let low = pcs::open6::low_vars(row_log);
    let (bl, nb) = (1usize << low, 1usize << (row_log - low));
    // Accumulator for sub-block (`|point| < low`) or unaligned `Weight::Points` terms, keyed by global block `b`.
    let mut small_blocks: std::collections::BTreeMap<usize, Vec<F128>> = std::collections::BTreeMap::new();
    let max_dense = claims.iter().filter(|c| keep(c)).filter_map(|c| match &c.weight {
        Weight::Dense { mu, .. } => Some(1usize << mu),
        _ => None,
    });
    // `zero-where-read`: not zeroed here; each claim zeroes the blocks it fills and reads, just before (was a zero fill
    // of the whole table, up to 128 MiB, then a clear of the touched blocks after each claim)
    // SAFETY: `F128` is plain; a claim reads only words it zeroed first (below).
    let mut buf: Vec<F128> = unsafe { primitives::uninit_vec(max_dense.max().unwrap_or(0)) };
    for c in claims {
        if !keep(c) {
            scale *= lambda0;
            continue;
        }
        t.target += scale * c.batch_value(maps);
        match &c.weight {
            Weight::Point { off, point } => {
                t.points.push(PointTerm { offset: off << point.len(), point: point.clone(), lambda: scale })
            }
            Weight::Ring { off, point, map, .. } => {
                let coef = maps[*map].coefficients();
                let weights: [F128; DEGREE_E] =
                    std::array::from_fn(|w| scale * RingMap::apply(&coef, pcs::open6::coordinate_basis(w)));
                t.rings.push(RingTerm { offset: off << point.len(), point: point.clone(), weights });
            }
            Weight::Points { terms, .. } => {
                for (offset, point, coef) in terms {
                    let lambda = scale * *coef;
                    if lambda.is_zero() {
                        continue;
                    }
                    let m = point.len();
                    if m >= low && offset.is_multiple_of(1usize << m) {
                        t.points.push(PointTerm { offset: *offset, point: point.clone(), lambda });
                    } else if m >= low && offset.is_multiple_of(bl) {
                        // Block-aligned multi-block eq: every 2^low block shares `low = eq(point[..low])`.
                        let eq_lo = primitives::multilinear::eq_table(&point[..low]);
                        if let Some(&v0) = eq_lo.iter().find(|v| !v.is_zero()) {
                            let inv = v0.inv();
                            let inv8 = primitives::field::F128x8::splat(inv);
                            let mut norm: Vec<F128> = unsafe { primitives::uninit_vec(bl) };
                            for (dst, chunk) in norm.as_chunks_mut::<8>().0.iter_mut().zip(eq_lo.as_chunks::<8>().0) {
                                *dst = (primitives::field::F128x8::from_array(chunk) * inv8).to_array();
                            }
                            let hash = block_hash(&norm);
                            let eq_hi = primitives::multilinear::eq_table(&point[low..]);
                            let b0 = offset >> low;
                            let mut cur_lane = usize::MAX;
                            let mut cur_term = usize::MAX;
                            for (h, &eh) in eq_hi.iter().enumerate() {
                                let w = lambda * eh * v0;
                                if w.is_zero() {
                                    continue;
                                }
                                let b = b0 + h;
                                let (lane, hb) = (b / nb, b % nb);
                                if lane != cur_lane {
                                    cur_lane = lane;
                                    let bucket = index.entry((lane, hash)).or_default();
                                    cur_term = match bucket.iter().copied().find(|&i| t.lanes[i].low == norm) {
                                        Some(i) => i,
                                        None => {
                                            t.lanes.push(pcs::open6::LaneTerm {
                                                lane,
                                                low: norm.clone(),
                                                gamma: vec![F128::ZERO; nb],
                                                lambda: F128::ONE,
                                            });
                                            let i = t.lanes.len() - 1;
                                            bucket.push(i);
                                            i
                                        }
                                    };
                                }
                                t.lanes[cur_term].gamma[hb] += w;
                            }
                        }
                    } else {
                        let eq = primitives::multilinear::eq_table(point);
                        let mut pos = 0usize;
                        while pos < eq.len() {
                            let g = offset + pos;
                            let b = g >> low;
                            let in_b = g & (bl - 1);
                            let take = (bl - in_b).min(eq.len() - pos);
                            let blk = small_blocks.entry(b).or_insert_with(|| vec![F128::ZERO; bl]);
                            for k in 0..take {
                                blk[in_b + k] += lambda * eq[pos + k];
                            }
                            pos += take;
                        }
                    }
                }
            }
            Weight::Dense { off, mu, fill, support } => {
                // `batch-zero`: every dense claim fills the one zeroed buffer, and the blocks it made nonzero are
                // cleared after (was `vec![F128::ZERO; 2^mu]` a claim: one thread's memset of the reused heap, up to
                // 128 MiB, ≈ 9 ms a node step and ≈ 21 ms in shape B; the mini-bus weights are sparse)
                let w = &mut buf[..1 << mu];
                let cands = dense_blocks(row_log, off << mu, w.len(), support.as_deref());
                match support {
                    // `sparse-support`: the fill writes only inside its support's blocks, and only they are read
                    Some(_) => clear_blocks(row_log, off << mu, w, &cands),
                    None => parallel::chunks_mut(w, 1 << 14, |_, c| c.fill(F128::ZERO)),
                }
                fill(scale, w);
                dense_lane_terms(row_log, max_lanes, off << mu, w, &cands, &mut t.lanes, &mut index);
            }
        }
        scale *= lambda0;
    }
    for (b, mut blk) in small_blocks {
        let Some(&v0) = blk.iter().find(|v| !v.is_zero()) else {
            continue;
        };
        let inv = v0.inv();
        let inv8 = primitives::field::F128x8::splat(inv);
        for chunk in blk.as_chunks_mut::<8>().0 {
            *chunk = (primitives::field::F128x8::from_array(chunk) * inv8).to_array();
        }
        let hash = block_hash(&blk);
        let (lane, hb) = (b / nb, b % nb);
        let bucket = index.entry((lane, hash)).or_default();
        let i = match bucket.iter().copied().find(|&i| t.lanes[i].low == blk) {
            Some(i) => i,
            None => {
                t.lanes.push(pcs::open6::LaneTerm {
                    lane,
                    low: blk,
                    gamma: vec![F128::ZERO; nb],
                    lambda: F128::ONE,
                });
                let i = t.lanes.len() - 1;
                bucket.push(i);
                i
            }
        };
        t.lanes[i].gamma[hb] += v0;
    }
    t
}

/// `(lane, hash of N)` to the terms with that key (`mem-reuse`: was `(lane, N)` to its term, with `N` hashed by
/// SipHash on the dispatcher). The hash is only a bucket: a term is found by comparing `N` exactly, so every
/// block finds the same term, and a new `N` is appended in the same order, as before.
type LaneIndex = std::collections::HashMap<(usize, u64), Vec<usize>>;

/// A cheap hash of a normalized block (`mem-reuse`; computed on the pool, used only as a bucket of [`LaneIndex`]).
fn block_hash(n: &[F128]) -> u64 {
    n.iter().fold(0x9E37_79B9_7F4A_7C15u64, |h, x| {
        let h = (h ^ x.c0).wrapping_mul(0xBF58_476D_1CE4_E5B9).rotate_left(27);
        (h ^ x.c1).wrapping_mul(0x94D0_49BB_1331_11EB).rotate_left(31)
    })
}

/// Zero the blocks `touched` (block indices as [`dense_blocks`] gives them) of `w`, the weight on stack words
/// `[base, base + |w|)` (`batch-zero`; `zero-where-read`: before the fill).
fn clear_blocks(row_log: usize, base: usize, w: &mut [F128], touched: &[usize]) {
    let low = pcs::open6::low_vars(row_log);
    let ptr = parallel::SendPtr(w.as_mut_ptr());
    let len = w.len();
    parallel::for_each(touched.len(), |k| {
        let lo = (touched[k] << low).max(base) - base;
        let hi = (((touched[k] + 1) << low) - base).min(len);
        // SAFETY: the blocks are distinct, so their ranges of `w` are disjoint, and inside it.
        unsafe { std::slice::from_raw_parts_mut(ptr.add(lo), hi - lo).fill(F128::ZERO) };
    });
}

/// A dense weight `w` on the stack words `[base, base + |w|)` as lane terms (appended; `index` keys
/// `(lane, N)` to its term, across the claims). Returns the blocks (of `2^low_vars` words) with a nonzero word.
/// The blocks (of `2^low_vars` words) of a dense weight on the stack words `[base, base + len)` that can be nonzero, in
/// increasing order: all of them, or (`sparse-support`) those meeting the claim's support.
fn dense_blocks(row_log: usize, base: usize, len: usize, support: Option<&[(usize, usize)]>) -> Vec<usize> {
    let low = pcs::open6::low_vars(row_log);
    let (b0, b1) = (base >> low, (base + len - 1) >> low);
    match support {
        None => (b0..=b1).collect(),
        Some(rs) => {
            let mut v: Vec<usize> = rs
                .iter()
                .filter(|r| r.1 > 0)
                .flat_map(|&(s, l)| (base + s) >> low..=(base + s + l - 1) >> low)
                .collect();
            v.sort_unstable();
            v.dedup();
            v
        }
    }
}

/// A dense weight `w` on the stack words `[base, base + |w|)`, nonzero only in the blocks `cands` (in increasing order,
/// [`dense_blocks`]), as lane terms (appended; `index` keys `(lane, N)` to its term, across the claims).
fn dense_lane_terms(
    row_log: usize,
    max_lanes: usize,
    base: usize,
    w: &[F128],
    cands: &[usize],
    out: &mut Vec<pcs::open6::LaneTerm>,
    index: &mut LaneIndex,
) {
    let low = pcs::open6::low_vars(row_log);
    let (bl, nb) = (1usize << low, 1usize << (row_log - low));
    let blocks = parallel::map_collect(cands.len(), |k| {
        let b = cands[k];
        let at = |x: usize| {
            let i = (b << low) + x;
            if i >= base && i < base + w.len() { w[i - base] } else { F128::ZERO }
        };
        let v0 = (0..bl).map(at).find(|v| !v.is_zero())?;
        let lo = b << low;
        let inv = v0.inv();
        let n = if lo >= base && lo + bl <= base + w.len() && bl.is_multiple_of(8) {
            let src = &w[lo - base..lo - base + bl];
            let inv8 = primitives::field::F128x8::splat(inv);
            // SAFETY: `F128` is plain and every chunk is written below.
            let mut out: Vec<F128> = unsafe { primitives::uninit_vec(bl) };
            for (dst, chunk) in out.as_chunks_mut::<8>().0.iter_mut().zip(src.as_chunks::<8>().0) {
                *dst = (primitives::field::F128x8::from_array(chunk) * inv8).to_array();
            }
            out
        } else {
            (0..bl).map(|x| at(x) * inv).collect::<Vec<F128>>()
        };
        let hash = block_hash(&n);
        Some((b, v0, n, hash))
    });
    let blocks: Vec<(usize, F128, Vec<F128>, u64)> = blocks.into_iter().flatten().collect();
    // `same-block`: per block, the first of this claim's blocks with its key `(lane, hash)`, and (on the pool) whether
    // its normalized block equals that one's. A region's blocks are all one normalized block, which the loop below
    // compared word by word, one thread, against the bucket's term (≈ 16 KiB a block). A block equal to its key's
    // first block finds the same term (the bucket's first term equal to it, which later appends do not change).
    let mut first = std::collections::HashMap::new();
    let lead: Vec<usize> = blocks.iter().enumerate().map(|(k, x)| *first.entry((x.0 / nb, x.3)).or_insert(k)).collect();
    let same = parallel::map_collect(blocks.len(), |k| lead[k] != k && blocks[k].2 == blocks[lead[k]].2);
    let mut term = vec![usize::MAX; blocks.len()];
    for (k, (b, v0, n, hash)) in blocks.into_iter().enumerate() {
        let (lane, h) = (b / nb, b % nb);
        assert!(lane < max_lanes, "a dense weight on an uncommitted lane");
        let i = if same[k] {
            term[lead[k]]
        } else {
            let bucket = index.entry((lane, hash)).or_default();
            match bucket.iter().copied().find(|&i| out[i].low == n) {
                Some(i) => i,
                None => {
                    out.push(pcs::open6::LaneTerm { lane, low: n, gamma: vec![F128::ZERO; nb], lambda: F128::ONE });
                    bucket.push(out.len() - 1);
                    out.len() - 1
                }
            }
        };
        term[k] = i;
        out[i].gamma[h] += v0;
    }
}

/// Dev (`LVM6_OPEN=cmp`): level 0's first table, naive dense weight against the terms, per claim kind.
fn dev_compare(q: &[F64], claims: &[PClaim], lambda0: F128, maps: &[RingMap; 2]) {
    let kinds: [(&str, &dyn Fn(&PClaim) -> bool); 4] = [
        ("point", &|c| matches!(c.weight, Weight::Point { .. })),
        ("ring", &|c| matches!(c.weight, Weight::Ring { .. })),
        ("dense", &|c| matches!(c.weight, Weight::Dense { .. } | Weight::Points { .. })),
        ("all", &|_| true),
    ];
    for (name, keep) in kinds {
        let mut w = vec![F128::ZERO; 1 << STACK_LOG];
        let mut scale = F128::ONE;
        for c in claims {
            if keep(c) {
                let (off, mu) = c.weight.block();
                let bw = block_weight(c, scale, maps);
                let base = off << mu;
                for (j, &x) in bw.iter().enumerate() {
                    let i = base + j;
                    w[(i & (ROWS - 1)) * 64 + (i >> ROW_LOG)] += x;
                }
            }
            scale *= lambda0;
        }
        let mut d = Dense { f: vec![F128::ZERO; 64 << ROW_LOG], w, stride: 64 };
        parallel::chunks_mut(&mut d.f, 64, |c, row| {
            for (l, x) in row.iter_mut().enumerate().take(LANES) {
                *x = F128::new(q[c + (l << ROW_LOG)].0, 0);
            }
        });
        let naive = d.table(&d.xf());
        drop(d);
        let t6 = terms6_where(claims, lambda0, maps, keep);
        let mut l0 = pcs::open6::Level0::new(q[..LANES << ROW_LOG].to_vec(), STACK_LOG, ROW_LOG, &t6.points, &t6.lanes, &t6.rings, false);
        let terms = l0.table();
        eprintln!(
            "cmp {name}: points {} lanes {} rings {}: {}",
            t6.points.len(),
            t6.lanes.len(),
            t6.rings.len(),
            if naive == terms { "EQUAL".to_string() } else { format!("DIFFER naive {naive:?} terms {terms:?}") }
        );
    }
}

fn dot_e(a: &[F128], b: &[F128]) -> F128 {
    use primitives::field::{F128x8, Prod8};
    assert_eq!(a.len(), b.len());
    parallel::map_reduce(
        a.len().div_ceil(1 << 14),
        || F128::ZERO,
        |c| {
            let (lo, hi) = (c << 14, ((c + 1) << 14).min(a.len()));
            let (ac, ar) = a[lo..hi].as_chunks::<8>();
            let (bc, br) = b[lo..hi].as_chunks::<8>();
            let mut acc = Prod8::ZERO;
            for (x, y) in ac.iter().zip(bc) {
                acc ^= F128x8::from_array(x).mul_unreduced(F128x8::from_array(y));
            }
            let mut s = acc.reduce();
            for (&x, &y) in ar.iter().zip(br) {
                s += x * y;
            }
            s
        },
        |x, y| x + y,
    )
}

/// §6.5 and §6.6: `B`, the group `G(g_batch)`, `D(32)` (tree map, sponge map, `λ₀`), then the opening of `q`
/// (consumed) against `Σ_k λ₀^k claims[k]`. `claims` is §6.5's list in order (claim 0 = the OOD claim).
///
/// R5: the same messages as R1's naive dense opening (`LVM6_OPEN=naive`, kept), computed with leanVM's own
/// machinery (`pcs::open6`): level 0's rounds on the terms of the batched weight (never written out over the
/// stack), the later levels' rounds with `whir::Dense`, the queries' weight with `induce_basis_auto`.
/// With `check`, asserts after every level's rounds that the running claim is `⟨w, f⟩` (level 0's also checks
/// the terms against the target) and that the query weight is the novel basis at a query.
pub fn open(
    tr: &mut Transcript,
    sh: &fs6::params::Shape,
    q: Vec<F64>,
    c0: Committed,
    claims: &[PClaim],
    check: bool,
) -> OpenTimes {
    if std::env::var("LVM6_OPEN").is_ok_and(|v| v == "naive") {
        return open_naive(tr, sh, q, c0, claims, check);
    }
    open_impl(tr, sh, q, c0, claims, check, None)
}

/// Compact Shape-B opening (`CompactBCodec.openCompressed`): draws positions with budget-cascading adaptive PoW
/// across the WHIR levels so the pruned 29-byte multiproof payload fits `payload_cap`, and zero-pads the
/// returned payload buffer to `payload_cap`; l49: at the final shape's capacity, to the least admissible size
/// (`fs6::params::compact_payload_len`).
pub fn open_compact(
    tr: &mut Transcript,
    sh: &fs6::params::Shape,
    q: Vec<F64>,
    c0: Committed,
    claims: &[PClaim],
    check: bool,
    payload_cap: usize,
) -> (OpenTimes, Vec<u8>) {
    let mut payload = Vec::with_capacity(payload_cap);
    if sh.lanes == 50 {
        for c in 0..2 {
            let s = crate::layout::b::stream_base(c) + (1 << 17);
            let b = crate::layout::b::com_base(c) + (1 << 17);
            payload.extend_from_slice(&(q[s] + q[b]).0.to_le_bytes());
        }
    }
    let times = open_impl(tr, sh, q, c0, claims, check, Some((&mut payload, payload_cap)));
    assert!(
        payload.len() <= payload_cap,
        "compact payload {} exceeds capacity {payload_cap}",
        payload.len()
    );
    let len = if payload_cap == fs6::params::PB_COMPACT_PAYLOAD {
        fs6::params::compact_payload_len(payload.len()).expect("within the capacity")
    } else {
        payload_cap
    };
    payload.resize(len, 0);
    (times, payload)
}

/// Budget-cascading `(reserve_after, max_tries)` per level for 3-level B1 Shape B compact openings
/// (29-byte siblings, L0 200-B wire leaf, L1 512-B wire leaf, L2 496-B wire leaf, `payload_cap = 65,280`).
///
/// L8 (a) (`B_LABEL228` alone): the same cascade with the reserves moved by the later levels' mean 228-bit saving
/// (L1 194.3 B, L2 144.8 B), at `payload_cap = 64,608` (equal expected grind hashes, `tools/l8-sim/caps.py`).
/// L8 (b) (`B_DRAWS`): 081de799's priced thresholds on this ladder (draw prices `2^22 : 2^20 : 2^16`): level 0 accepts
/// a batch of at most `T0` bytes, level 1 one of at most `L1_T(rem)` (the optimal-stopping threshold of the remaining
/// capacity rounded down to 8; 0: none fits, take the first), the final level fits the rest
/// (`tools/l8-sim/tables.py`, generated from 400,000 sampled position sets per level, checked on another 400,000).
fn compact_level_budget(i: usize, n_levels: usize, rem: usize) -> (usize, usize) {
    debug_assert_eq!(n_levels, 3);
    // The terminal cost is the least admissible size, so a shorter last path can pay too.
    // Each sorted run starts at an exact remaining byte count (no eight-byte rounding).
    if fs6::params::PB_SLACK_LADDER && fs6::params::B_FRAC && fs6::params::B_FOLDG {
        const L1: &[(u16, u16)] = &[
            (0, 0), (28975, 15265), (29003, 15293), (29004, 15294), (29032, 15322),
            (29060, 15350), (29061, 15322), (29089, 15350), (29090, 15351), (29146, 15379),
            (29174, 15407), (29175, 15408), (29202, 15435), (29203, 15407), (29204, 15408),
            (29231, 15435), (29232, 15436), (29288, 15464), (29289, 15465), (29316, 15492),
            (29317, 15464), (29318, 15465), (29345, 15492), (29346, 15493), (29402, 15521),
            (29403, 15522), (29430, 15549), (29431, 15521), (29432, 15522), (29459, 15549),
            (29460, 15550), (29516, 15578), (29517, 15579), (29544, 15606), (29545, 15578),
            (29546, 15579), (29573, 15606), (29574, 15607), (29630, 15635), (29631, 15636),
            (29658, 15663), (29659, 15635), (29660, 15636), (29687, 15663), (29688, 15664),
            (29744, 15692), (29745, 15693), (29756, 15692), (29757, 15693), (29772, 15664),
            (29773, 15692), (29774, 15693), (29801, 15720), (29802, 15693), (29829, 15720),
            (29830, 15721), (29858, 15749), (29859, 15721), (29887, 15749), (29888, 15750),
            (29915, 15749), (29916, 15750), (29943, 15777), (29944, 15778), (29972, 15777),
            (29973, 15778), (30001, 15806), (30002, 15807), (30012, 15806), (30013, 15807),
            (30029, 15806), (30030, 15807), (30057, 15834), (30058, 15807), (30086, 15834),
            (30087, 15835), (30143, 15863), (30144, 15864), (30155, 15863), (30156, 15864),
            (30172, 15863), (30173, 15864), (30211, 15891), (30212, 15864), (30228, 15891),
            (30229, 15892), (30297, 15920), (30298, 15921), (30314, 15920), (30315, 15921),
            (30326, 15920), (30327, 15921), (30371, 15948), (30372, 15949), (30382, 15948),
            (30383, 15949), (30457, 15977), (30458, 15978), (30468, 15977), (30469, 15978),
            (30496, 16005), (30497, 15977), (30498, 15978), (30525, 16005), (30526, 16006),
            (30582, 16034), (30583, 16035), (30610, 16006), (30611, 16034), (30612, 16035),
            (30639, 16062), (30640, 16035), (30667, 16062), (30668, 16063), (30696, 16091),
            (30697, 16063), (30725, 16091), (30726, 16092), (30753, 16091), (30754, 16092),
            (30781, 16119), (30782, 16120), (30810, 16148), (30811, 16120), (30839, 16148),
            (30840, 16149), (30867, 16148), (30868, 16149), (30895, 16176), (30896, 16177),
            (30924, 16176), (30925, 16177), (30953, 16205), (30954, 16206), (30981, 16205),
            (30982, 16206), (31009, 16233), (31010, 16234), (31038, 16233), (31039, 16234),
            (31067, 16262), (31068, 16263), (31095, 16262), (31096, 16263), (31123, 16290),
            (31124, 16291), (31152, 16290), (31153, 16291), (31181, 16319), (31182, 16320),
            (31209, 16319), (31210, 16320), (31237, 16347), (31238, 16348), (31266, 16347),
            (31267, 16348), (31295, 16376), (31296, 16377), (31323, 16376), (31324, 16377),
            (31351, 16404), (31352, 16405), (31380, 16404), (31381, 16405), (31409, 16433),
            (31410, 16434), (31437, 16433), (31438, 16434), (31465, 16461), (31466, 16462),
            (31494, 16461), (31495, 16462), (31523, 16490), (31524, 16491), (31551, 16490),
            (31552, 16491), (31579, 16518), (31580, 16491), (31608, 16518), (31609, 16519),
            (31665, 16547), (31666, 16548), (31693, 16575), (31694, 16547), (31695, 16548),
            (31722, 16575), (31723, 16576), (31750, 16575), (31751, 16576), (31779, 16604),
            (31807, 16576), (31808, 16604), (31847, 16632), (31848, 16604), (31864, 16632),
            (31865, 16633), (31893, 16632), (31894, 16633), (31922, 16661), (31978, 16689),
            (31979, 16661), (32007, 16689), (32008, 16690), (32018, 16689), (32019, 16690),
            (32093, 16718), (32132, 16746), (32133, 16718), (32161, 16746), (32162, 16747),
            (32189, 16746), (32190, 16747), (32247, 16775), (32303, 16803), (32304, 16804),
            (32332, 16803), (32333, 16804), (32361, 16832), (32417, 16860), (32418, 16861),
            (32446, 16860), (32447, 16861), (32475, 16889), (32531, 16917), (32532, 16918),
            (32560, 16917), (32561, 16918), (32589, 16946), (32645, 16974), (32646, 16975),
            (32674, 16974), (32675, 16975), (32703, 17003), (32731, 17031), (32732, 17032),
            (32759, 17031), (32760, 17032), (32788, 17060), (32816, 17032), (32817, 17060),
            (32845, 17088), (32846, 17089), (32873, 17088), (32874, 17089), (32902, 17117),
            (32930, 17145), (32931, 17117), (32959, 17145), (32960, 17146), (32988, 17174),
            (33044, 17202), (33045, 17203), (33073, 17202), (33074, 17203), (33102, 17231),
            (33158, 17259), (33159, 17260), (33187, 17288), (33208, 17260), (33216, 17288),
            (33244, 17316), (33301, 17345), (33358, 17373), (33415, 17402), (33436, 17373),
            (33444, 17402), (33692, 17430), (33693, 17402), (33749, 17430), (33978, 17459),
            (34091, 17487), (34149, 17516), (34205, 17544), (34291, 17573), (34319, 17601),
            (34377, 17630), (34405, 17658), (34434, 17687), (34490, 17715), (34519, 17744),
            (34547, 17772), (34576, 17801), (34604, 17829), (34633, 17858), (34661, 17886),
            (34690, 17915), (34718, 17943), (34747, 17972), (34775, 18000),
        ];
        const L2: &[(u16, u16)] = &[
            (0, 0), (13711, 13710), (13739, 0), (13740, 13739), (13767, 0),
            (13768, 13767), (13796, 0), (13797, 13796), (13824, 0), (13825, 13824),
            (13853, 0), (13854, 13853), (13881, 0), (13882, 13881), (13910, 0),
            (13911, 13910), (13938, 0), (13939, 13938), (13967, 0), (13968, 13967),
            (13978, 0), (13979, 13978), (13995, 0), (13996, 13995), (14007, 0),
            (14008, 14007), (14024, 0), (14025, 14024), (14035, 0), (14036, 14035),
            (14052, 0), (14053, 14052), (14064, 0), (14065, 14064), (14081, 0),
            (14082, 14081), (14092, 0), (14093, 14092), (14109, 0), (14110, 14109),
            (14121, 0), (14122, 14121), (14138, 0), (14139, 14138), (14149, 0),
            (14150, 14149), (14166, 0), (14167, 14166), (14178, 0), (14179, 14178),
            (14195, 0), (14196, 14195), (14206, 0), (14207, 14206), (14223, 0),
            (14224, 14223), (14235, 0), (14236, 14235), (14252, 0), (14253, 14252),
            (14263, 0), (14264, 14263), (14280, 0), (14281, 14280), (14292, 0),
            (14293, 14292), (14309, 0), (14310, 14309), (14320, 0), (14321, 14320),
            (14337, 0), (14338, 14337), (14349, 0), (14350, 14349), (14360, 0),
            (14361, 14360), (14366, 0), (14367, 14366), (14377, 0), (14378, 14377),
            (14389, 0), (14390, 14389), (14394, 0), (14395, 14394), (14406, 0),
            (14407, 14406), (14417, 0), (14418, 14417), (14423, 0), (14424, 14423),
            (14434, 0), (14435, 14434), (14446, 0), (14447, 14446), (14451, 0),
            (14452, 14451), (14463, 0), (14464, 14463), (14474, 0), (14475, 14474),
            (14480, 0), (14481, 14480), (14491, 0), (14492, 14491), (14503, 0),
            (14504, 14503), (14508, 0), (14509, 14508), (14520, 0), (14521, 14520),
            (14531, 0), (14532, 14531), (14537, 0), (14538, 14537), (14548, 0),
            (14549, 14548), (14560, 0), (14561, 14560), (14565, 0), (14566, 14565),
            (14577, 0), (14578, 14577), (14588, 0), (14589, 14588), (14594, 0),
            (14595, 14594), (14605, 0), (14606, 14605), (14617, 0), (14618, 14617),
            (14622, 0), (14623, 14622), (14634, 0), (14635, 14634), (14645, 0),
            (14646, 14645), (14651, 0), (14652, 14651), (14662, 0), (14663, 14662),
            (14674, 0), (14675, 14674), (14679, 0), (14680, 14679), (14691, 0),
            (14692, 14691), (14702, 0), (14703, 14702), (14708, 0), (14709, 14708),
            (14719, 0), (14720, 14719), (14731, 0), (14732, 14731), (14748, 0),
            (14749, 14748), (14759, 0), (14760, 14759), (14776, 0), (14777, 14776),
            (14788, 0), (14789, 14788), (14805, 0), (14806, 14805), (14816, 0),
            (14817, 14816), (14833, 0), (14834, 14833), (14845, 0), (14846, 14845),
            (14862, 0), (14863, 14862), (14873, 0), (14874, 14873), (14890, 0),
            (14891, 14890), (14902, 0), (14903, 14902), (14919, 0), (14920, 14919),
            (14930, 0), (14931, 14930), (14947, 0), (14948, 14947), (14959, 0),
            (14960, 14959), (14976, 0), (14977, 14976), (14987, 0), (14988, 14987),
            (15004, 0), (15005, 15004), (15016, 0), (15017, 15016), (15033, 0),
            (15034, 15033), (15044, 0), (15045, 15044), (15061, 0), (15062, 15061),
            (15073, 0), (15074, 15073), (15090, 0), (15091, 15090), (15101, 0),
            (15102, 15101), (15118, 0), (15119, 15118), (15130, 0), (15131, 15130),
            (15147, 0), (15148, 15147), (15158, 0), (15159, 15158), (15175, 0),
            (15176, 15175), (15187, 0), (15188, 15187), (15204, 0), (15205, 15204),
            (15215, 0), (15216, 15215), (15232, 0), (15233, 15232), (15244, 0),
            (15245, 15244), (15261, 0), (15262, 15261), (15272, 0), (15273, 15272),
            (15289, 0), (15290, 15289), (15301, 0), (15302, 15301), (15318, 0),
            (15319, 15318), (15329, 0), (15330, 15329), (15346, 0), (15347, 15346),
            (15358, 0), (15359, 15358), (15375, 0), (15376, 15375), (15386, 0),
            (15387, 15386), (15403, 0), (15404, 15403), (15415, 0), (15416, 15415),
            (15432, 0), (15433, 15432), (15443, 0), (15444, 15443), (15460, 0),
            (15461, 15460), (15472, 0), (15473, 15472), (15489, 0), (15490, 15489),
            (15500, 0), (15501, 15500), (15517, 0), (15518, 15517), (15529, 0),
            (15530, 15529), (15546, 0), (15547, 15546), (15557, 0), (15558, 15557),
            (15574, 0), (15575, 15574), (15586, 0), (15587, 15586), (15603, 0),
            (15604, 15603), (15614, 0), (15615, 15614), (15631, 0), (15632, 15631),
            (15643, 0), (15644, 15643), (15660, 0), (15661, 15660), (15671, 0),
            (15672, 15671), (15688, 0), (15689, 15688), (15700, 0), (15701, 15700),
            (15728, 0), (15729, 15728), (15757, 0), (15758, 15757), (15785, 0),
            (15786, 15785), (15814, 0), (15815, 15814), (15842, 0), (15843, 15842),
            (15871, 0), (15872, 15871), (15899, 0), (15900, 15899), (15928, 0),
            (15929, 15928), (15956, 0), (15957, 15956), (15985, 0), (15986, 15985),
            (16013, 0), (16014, 16013), (16042, 0), (16043, 16042), (16070, 0),
            (16071, 16070), (16099, 0), (16100, 16099), (16120, 16070), (16149, 16099),
            (16177, 16070), (16206, 16099), (16234, 16042), (16262, 16070), (16291, 16099),
            (16319, 16070), (16348, 16099), (16376, 16070), (16405, 16099), (16433, 16070),
            (16462, 16099), (16490, 16127), (16491, 16042), (16519, 16070), (16548, 16099),
            (16576, 16127), (16604, 16070), (16633, 16099), (16661, 16127), (16690, 16156),
            (16718, 16070), (16747, 16099), (16775, 16127), (16804, 16156), (16832, 16184),
            (16861, 16213), (16889, 16241), (16918, 16270), (16946, 16298), (16975, 16327),
            (17003, 16355), (17032, 16384), (17060, 16412), (17089, 16441), (17117, 16469),
            (17146, 16498), (17174, 16526), (17203, 16555), (17231, 16583), (17260, 16612),
        ];
        if i == 0 {
            return (rem.min(25_474), 256);
        }
        let (runs, tries) = if i == 1 { (L1, 4096) } else { (L2, 1_000_000) };
        let k = runs.partition_point(|&(start, _)| usize::from(start) <= rem);
        let target = runs[k - 1].1;
        return (if target == 0 { rem } else { rem.min(usize::from(target)) }, tries);
    }
    if fs6::params::B_DRAWS {
        // generated by tools/l8-sim/tables.py (C 64,888 with 29-byte labels, 64,232 with 228-bit labels)
        const T0_29: usize = 26108;
        const L1_T_29: &[(usize, usize)] = &[(24888, 0), (36992, 21308), (37184, 21501), (37192, 21511), (37240, 21559), (37272, 21588), (37280, 21598), (37296, 21617), (37312, 21627), (37328, 21646), (37336, 21656), (37360, 21675), (37416, 21704), (37424, 21714), (37448, 21733), (37456, 21743), (37472, 21762), (37480, 21772), (37504, 21762), (37512, 21772), (37528, 21791), (37592, 21820), (37648, 21849), (37704, 21878), (37760, 21907), (37768, 21849), (37792, 21878), (37824, 21849), (37848, 21878), (37856, 21849), (37880, 21878), (37912, 21907), (37968, 21936), (38000, 21965), (38088, 21994), (38144, 22023), (38200, 22052), (38256, 22081), (38288, 22110), (38344, 22139), (38408, 22168), (38464, 22197), (38520, 22226), (38576, 22255), (38608, 22284), (38664, 22313), (38720, 22342), (38752, 22371), (38808, 22400), (38840, 22429), (38896, 22458), (38952, 22487), (38984, 22516), (39040, 22545), (39072, 22574), (39128, 22603), (39160, 22632), (39184, 22661), (39248, 22690), (39272, 22719), (39304, 22748), (39336, 22777), (39392, 22806), (39416, 22835), (39448, 22864), (39480, 22893), (39504, 22922), (39536, 22951), (39568, 22980), (39592, 23009), (39624, 23038)];
        const T0_228: usize = 25782;
        const L1_T_228: &[(usize, usize)] = &[(24232, 0), (36672, 21126), (36872, 21326), (36928, 21382), (36960, 21411), (36992, 21440), (37016, 21468), (37048, 21496), (37104, 21525), (37128, 21554), (37160, 21582), (37184, 21581), (37192, 21582), (37216, 21610), (37272, 21638), (37328, 21667), (37384, 21695), (37448, 21724), (37456, 21667), (37480, 21695), (37504, 21667), (37528, 21695), (37544, 21667), (37560, 21695), (37600, 21724), (37656, 21752), (37680, 21781), (37768, 21809), (37824, 21838), (37880, 21866), (37944, 21895), (37968, 21923), (38024, 21952), (38080, 21980), (38136, 22009), (38200, 22037), (38256, 22066), (38280, 22094), (38336, 22123), (38392, 22151), (38424, 22180), (38480, 22208), (38512, 22237), (38568, 22265), (38624, 22294), (38656, 22322), (38712, 22351), (38736, 22379), (38792, 22408), (38824, 22436), (38856, 22465), (38912, 22493), (38936, 22522), (38968, 22550), (38992, 22579), (39048, 22607), (39080, 22636), (39112, 22664), (39136, 22693), (39168, 22721), (39192, 22750), (39224, 22778), (39248, 22807), (39280, 22835)];
        // l31: heights [23,22,21], queries [36,24,17], wire rows [376,256,496].
        // Grinds [21,22,20], row and label cap 64,536, 400k fit + 400k validation. See NOTES.
        const T0_C2: usize = 30978;
        const L1_T_C2: &[(usize, usize)] = &[
            (25112, 0), (31072, 16034), (31384, 16347), (31496, 16462), (31552, 16519), (31608, 16547),
            (31640, 16576), (31672, 16547), (31696, 16576), (31728, 16604), (31752, 16632), (31792, 16661),
            (31824, 16690), (31840, 16632), (31928, 16661), (31968, 16690), (32040, 16718), (32064, 16746),
            (32072, 16747), (32080, 16718), (32128, 16747), (32168, 16775), (32248, 16804), (32336, 16832),
            (32360, 16804), (32368, 16832), (32392, 16861), (32448, 16889), (32504, 16918), (32560, 16946),
            (32624, 16975), (32680, 17003), (32704, 17032), (32760, 17060), (32816, 17088), (32880, 17117),
            (32936, 17145), (32960, 17174), (33016, 17202), (33080, 17231), (33104, 17259), (33160, 17288),
            (33216, 17316), (33248, 17345), (33272, 17316), (33280, 17345), (33304, 17373), (33360, 17402),
            (33392, 17430), (33448, 17459), (33472, 17487), (33536, 17516), (33560, 17544), (33616, 17573),
            (33648, 17601), (33672, 17630), (33728, 17658), (33760, 17687), (33792, 17715), (33816, 17744),
            (33848, 17772), (33904, 17801), (33928, 17829), (33960, 17858), (33992, 17886), (34016, 17915),
            (34048, 17943), (34072, 17972),
        ];
        // l33: eight fewer bytes on each of 36 distinct L0 rows; L1 and L2 see the same remainder
        // l54: 32 fewer bytes on each row than l31 (43 words instead of 47)
        const T0_SWAP: usize = T0_C2 - 36 * (376 - fs6::params::PB_L0_WIRE);
        // L37s slack ladders (B_J0 + B_OOD2 + B_FRAC and/or B_FOLDG): the same form at the re-optimised ladder's prices and
        // Development variants use the original 368-byte tables shifted by the omitted words.
        const T0_DROP: usize = 36 * (368 - fs6::params::PB_L0_WIRE);
        const T0_FRAC_OOD: usize = 30776 - T0_DROP;
        const L1_T_FRAC_OOD: &[(usize, usize)] = &[(23760, 0), (31328, 16462), (31352, 16490), (31384, 16519), (31416, 16547), (31440, 16575), (31472, 16604), (31496, 16462), (31528, 16490), (31552, 16519), (31608, 16547), (31672, 16575), (31696, 16604), (31752, 16633), (31784, 16604), (31808, 16633), (31840, 16604), (31864, 16632), (31872, 16604), (31896, 16633), (31928, 16661), (31952, 16690), (31968, 16661), (31992, 16690), (32024, 16718), (32096, 16747), (32104, 16746), (32112, 16747), (32192, 16775), (32296, 16803), (32336, 16832), (32360, 16803), (32368, 16832), (32424, 16861), (32448, 16889), (32504, 16918), (32560, 16946), (32624, 16975), (32680, 17003), (32736, 17032), (32792, 17060), (32816, 17088), (32824, 17089), (32880, 17117), (32936, 17145), (32992, 17174), (33016, 17202), (33080, 17231), (33136, 17259), (33192, 17288), (33216, 17316), (33280, 17345), (33336, 17373), (33360, 17402), (33416, 17430), (33448, 17459), (33504, 17487), (33536, 17516), (33592, 17544), (33616, 17573), (33672, 17601), (33704, 17630), (33728, 17658), (33792, 17687), (33816, 17715), (33848, 17744), (33872, 17772), (33904, 17801), (33928, 17829), (33960, 17858), (33992, 17886), (34016, 17915), (34072, 17943), (34104, 17972), (34128, 18000)];
        // tmp/l37s/sim/tabgen37.py: INT_FOLDG, C 64336, prices 2^[21.0, 21.0, 20.0]
        const T0_INT_FOLDG: usize = 30804 - T0_DROP;
        const L1_T_INT_FOLDG: &[(usize, usize)] = &[(23760, 0), (31328, 16462), (31352, 16490), (31384, 16519), (31416, 16547), (31440, 16575), (31472, 16604), (31496, 16462), (31528, 16490), (31584, 16519), (31608, 16547), (31616, 16519), (31640, 16547), (31672, 16575), (31728, 16604), (31752, 16575), (31784, 16547), (31840, 16575), (31872, 16604), (31896, 16633), (31928, 16661), (31936, 16633), (31968, 16661), (32024, 16690), (32064, 16718), (32080, 16690), (32104, 16718), (32112, 16690), (32128, 16718), (32168, 16747), (32280, 16775), (32336, 16803), (32392, 16832), (32448, 16861), (32504, 16889), (32560, 16917), (32568, 16918), (32624, 16946), (32648, 16975), (32704, 17003), (32760, 17032), (32824, 17060), (32880, 17089), (32936, 17117), (32960, 17145), (33016, 17174), (33080, 17202), (33136, 17231), (33160, 17259), (33216, 17288), (33272, 17316), (33336, 17345), (33360, 17373), (33416, 17402), (33448, 17430), (33504, 17459), (33560, 17487), (33592, 17516), (33648, 17544), (33672, 17573), (33704, 17601), (33760, 17630), (33792, 17658), (33816, 17687), (33872, 17715), (33904, 17744), (33928, 17772), (33960, 17801), (33992, 17829), (34016, 17858), (34048, 17886), (34072, 17915), (34104, 17943), (34128, 17972), (34160, 18000)];
        let (t0, l1) = if fs6::params::PB_SLACK_LADDER {
            match (fs6::params::B_FRAC, fs6::params::B_FOLDG) {
                (true, false) => (T0_FRAC_OOD, L1_T_FRAC_OOD),
                _ => (T0_INT_FOLDG, L1_T_INT_FOLDG),
            }
        } else if fs6::params::B_C2 && fs6::params::B_SWAP {
            (T0_SWAP, L1_T_C2)
        } else if fs6::params::B_C2 {
            (T0_C2, L1_T_C2)
        } else if fs6::params::B_LABEL228 {
            (T0_228, L1_T_228)
        } else {
            (T0_29, L1_T_29)
        };
        return match i {
            0 => (t0, 256),
            1 => {
                let k = l1.partition_point(|&(start, _)| start <= rem - rem % 8);
                let t = if k == 0 { 0 } else { l1[k - 1].1 };
                (if t == 0 { rem } else { t.min(rem) }, 4096)
            }
            _ => (rem, 1_000_000),
        };
    }
    if i + 1 == n_levels {
        (rem, 100_000)
    } else {
        let (reserve, max_tries) = match (i, fs6::params::B_LABEL228) {
            (0, false) => (39_097, 3),
            (_, false) => (16_581, 3),
            (0, true) => (38_758, 3),
            (_, true) => (16_436, 3),
        };
        (rem.saturating_sub(reserve), max_tries)
    }
}

fn open_impl(
    tr: &mut Transcript,
    sh: &fs6::params::Shape,
    mut q: Vec<F64>,
    c0: Committed,
    claims: &[PClaim],
    check: bool,
    mut compact: Option<(&mut Vec<u8>, usize)>,
) -> OpenTimes {
    let o = tr.oracle();
    let mut times = OpenTimes::default();
    let t = std::time::Instant::now();
    assert!(claims.len() <= sh.j0, "more than J₀ stack claims");
    assert!(!fs6::params::B_FRAC || *sh != fs6::params::PB || compact.is_some(), "B_FRAC: shape B opens compact");
    tr.bind();
    let mut v = vec![ground_pb(tr, sh, fs6::params::PbGroup::Batch, sh.grind_batch)];
    v.extend(tr.draws(32));
    let v: Vec<F128> = v.into_iter().map(|x| F128::new(x[0], x[1])).collect();
    let maps = [RingMap::from_draws(&v[0..16]), RingMap::from_draws(&v[16..32])];
    let lambda0 = v[32];
    if std::env::var("LVM6_OPEN").is_ok_and(|v| v == "cmp") {
        dev_compare(&q, claims, lambda0, &maps);
    }
    let l0_m = sh.levels[0].log_msg_cols as usize;
    let mut t6 = terms6_for(l0_m, sh.lanes, claims, lambda0, &maps);
    if fs6::params::B_SWAP && *sh == fs6::params::PB {
        transpose_terms(&mut t6);
    }
    let keep_lanes = live_lanes(sh);
    q.truncate(keep_lanes << l0_m);
    let mut l0 = pcs::open6::Level0::new(q, sh.stack_log as usize, l0_m, &t6.points, &t6.lanes, &t6.rings, c0.needs_msg());
    // The shape-B weights have been transposed. Reuse logical slots only for P17S.
    for c in claims {
        use crate::claim::LaneValues;
        if fs6::params::B_SWAP && *sh == fs6::params::PB {
            assert!(c.lanes.is_none());
            continue;
        }
        match (&c.weight, &c.lanes) {
            (_, None) => (),
            (Weight::Point { point, off: 0 }, Some(LaneValues::Point(v))) if v.len() == keep_lanes => l0.reuse_point(point, v),
            (Weight::Ring { point, off: 0, .. }, Some(LaneValues::Ring(v, x))) if v.len() == keep_lanes => l0.reuse_ring(point, v, x),
            _ => panic!("lane projections must cover the live prefix"),
        }
    }
    let mut level0 = Some(l0);
    let mut claim = t6.target;
    times.batch = t.elapsed().as_secs_f64();

    let mut cur = c0;
    let n_levels = sh.levels.len();
    let mut carried: Option<(Vec<F128>, Vec<F128>)> = None;
    let mut l0_stack: Vec<F64> = Vec::new();
    let laps_on = std::env::var_os("LVM6_R5_LAPS").is_some();
    for (i, l) in sh.levels.iter().enumerate() {
        let t = std::time::Instant::now();
        let mut lt = laps_on.then(std::time::Instant::now);
        let mut laps: Vec<(&str, f64)> = Vec::new();
        let mut lap = |n: &'static str, laps: &mut Vec<(&str, f64)>| {
            if let Some(prev) = lt.as_mut() {
                laps.push((n, prev.elapsed().as_secs_f64()));
                *prev = std::time::Instant::now();
            }
        };
        let mut round = |tb: pcs::open6::Table, claim: &mut F128| {
            tr.absorb_e(&tb.map(fs_f));
            let alpha = f_of(ground_pb(tr, sh, fs6::params::PbGroup::Fold(i), l.grind_fold));
            let beta = f_of(tr.draw());
            *claim = FoldRound { alpha, beta }.next_claim(*claim, &tb);
            (alpha, beta)
        };
        let (mut f, mut w) = match level0.take() {
            Some(mut l0) => {
                for _ in 0..l.fold {
                    let (a, b) = round(l0.table(), &mut claim);
                    l0.fold(a, b);
                }
                let (p, w, st) = l0.finish_with_stack();
                l0_stack = st;
                (p, w)
            }
            None => {
                let (f, w) = carried.take().expect("a level's lane");
                let mut r = pcs::open6::Rounds::new(f, w, 1 << l.fold);
                for _ in 0..l.fold {
                    let (a, b) = round(r.table(), &mut claim);
                    r.fold(a, b);
                }
                r.into_parts()
            }
        };
        let mu = l.log_msg_cols as usize;
        assert_eq!((f.len(), w.len()), ((1 << mu) + l.fold, 1 << mu));
        lap("rounds", &mut laps);
        if check {
            assert_eq!(claim, dot_e(&f[..1 << mu], &w), "level {i}: the rounds keep the claim");
        }
        if i + 1 == n_levels {
            tr.absorb_e(&f.iter().copied().map(fs_f).collect::<Vec<_>>());
            if *sh == fs6::params::PB {
                tr.bind();
            }
            if let Some((ref mut payload, cap)) = compact {
                let rem = cap.saturating_sub(payload.len());
                let (target, max_tries) = compact_level_budget(i, n_levels, rem);
                let zeros = match (i, sh.lanes) { (0, 46 | 50) => fs6::params::PB_L0_OMIT, (0, 26) => 8, _ => 0 };
                let tail_omit = 16usize;
                let (pos, _sz) = tr.draw_positions_adaptive_t(l, query_t(sh, i), zeros, tail_omit, target, max_tries);
                open_level_compact(tr, &cur, if i == 0 { &l0_stack } else { &[] }, &pos, zeros, tail_omit, payload);
            } else {
                let pos = draw_positions(tr, l);
                open_level(tr, &cur, if i == 0 { &l0_stack } else { &[] }, &pos);
            }
            f.truncate(1 << mu);
            let (mut fv, mut wv) = (f, w);
            for _ in 0..sh.tail_rounds {
                let (mut c0, mut c2) = (F128::ZERO, F128::ZERO);
                for k in 0..fv.len() / 2 {
                    c0 += fv[2 * k] * wv[2 * k];
                    c2 += (fv[2 * k] + fv[2 * k + 1]) * (wv[2 * k] + wv[2 * k + 1]);
                }
                tr.absorb_e(&[c0, c2].map(fs_f));
                let r = f_of(tr.ground(sh.grind_tail));
                claim = c0 + r * (claim + c2) + r * r * c2;
                let fold = |v: &[F128]| v.chunks_exact(2).map(|p| p[0] + r * (p[0] + p[1])).collect::<Vec<F128>>();
                (fv, wv) = (fold(&fv), fold(&wv));
            }
            if check {
                assert_eq!(claim, fv[0] * wv[0], "the tail keeps the claim");
            }
            times.levels.push(t.elapsed().as_secs_f64());
            break;
        }
        let high = f.split_off(1 << mu);
        let next = commit_e(o, sh, i + 1, &f, compact.is_some());
        lap("commit", &mut laps);
        tr.absorb_e(&high.iter().copied().map(fs_f).collect::<Vec<_>>());
        tr.absorb_cap(next.tree.cap());
        tr.bind();
        let nl = &sh.levels[i + 1];
        let mut z = vec![f_of(ground_pb(tr, sh, fs6::params::PbGroup::Ood(i + 1), nl.grind_ood))];
        z.extend(tr.draws(mu - 1).into_iter().map(f_of));
        let eqz = primitives::multilinear::eq_table(&z);
        let y = dot_e(&f, &eqz);
        // L11a B_OOD2: the second sample `z'` (`ν` more draws) and its answer, sent with the first
        let ood2 = (fs6::params::pb_ood_samples(i + 1) == 2 && *sh == fs6::params::PB).then(|| {
            let z2: Vec<F128> = tr.draws(mu).into_iter().map(f_of).collect();
            let eqz2 = primitives::multilinear::eq_table(&z2);
            let y2 = dot_e(&f, &eqz2);
            tr.absorb_e(&[fs_f(y + ood_tamper(i + 1, 0)), fs_f(y2 + ood_tamper(i + 1, 1))]);
            (eqz2, y2)
        });
        if ood2.is_none() {
            tr.absorb_e(&[fs_f(y)]);
        }
        lap("ood", &mut laps);
        let (pos, lambda) = if let Some((ref mut payload, cap)) = compact {
            let rem = cap.saturating_sub(payload.len());
            let (target, max_tries) = compact_level_budget(i, n_levels, rem);
            let zeros = match (i, sh.lanes) { (0, 46 | 50) => fs6::params::PB_L0_OMIT, (0, 26) => 8, _ => 0 };
            let (pos, _sz) = tr.draw_positions_adaptive_t(l, query_t(sh, i), zeros, 0, target, max_tries);
            let lambda = f_of(tr.draw());
            open_level_compact(tr, &cur, if i == 0 { &l0_stack } else { &[] }, &pos, zeros, 0, payload);
            (pos, lambda)
        } else {
            let pos = draw_positions(tr, l);
            let lambda = f_of(tr.draw());
            open_level(tr, &cur, if i == 0 { &l0_stack } else { &[] }, &pos);
            (pos, lambda)
        };
        if i == 0 {
            primitives::release::give(std::mem::take(&mut l0_stack));
        }
        lap("open", &mut laps);
        // Glue (`pcs::whir::glue`): `λ`·(eq(z), y), `λ²`·(Σ_q λ^q X_·(x_q), Σ_q λ^q P_low(x_q)).
        let log_rate = l.ht as usize - mu;
        let basis = pcs::open6::induce(mu, log_rate, &pos, &primitives::field::powers(lambda, pos.len()));
        let l2 = lambda * lambda;
        if check {
            let one = pcs::open6::induce(mu, log_rate, &pos[..1], &[F128::ONE]);
            let nb = novel_basis(&Subspace::new(mu).at(K(verifier::subdomain::point(pos[0] as u64))), 1 << mu);
            assert!(one.iter().zip(&nb).all(|(&a, &b)| a == F128::new(b.0, 0)), "level {i}: induce = the novel basis");
        }
        // L11a B_OOD2: `λ·eq(z) + λ²·eq(z') + λ³·(queries)`: the second OOD claim takes `λ²` and the query batch `λ³`
        if let Some((eqz2, y2)) = &ood2 {
            let l3 = l2 * lambda;
            if check {
                claim += lambda * y + l2 * *y2 + l3 * dot_e(&f, &basis);
            }
            parallel::chunks_mut(&mut w, 1 << 12, |c, out| {
                let base = c << 12;
                for (k, o) in out.iter_mut().enumerate() {
                    *o += lambda * eqz[base + k] + l2 * eqz2[base + k] + l3 * basis[base + k];
                }
            });
            if check {
                assert_eq!(claim, dot_e(&f, &w), "level {i}: the glue keeps the claim (two OOD samples)");
            }
            lap("glue", &mut laps);
            if laps_on {
                eprintln!("r5 open level {i} laps {laps:?}"); // dev (R5)
            }
            carried = Some((f, w));
            let done = std::mem::replace(&mut cur, next);
            primitives::release::give(done.cw.into_words());
            for lvl in done.tree.into_levels() {
                if lvl.capacity() * 32 >= (1 << 20) {
                    primitives::release::give(lvl);
                }
            }
            times.levels.push(t.elapsed().as_secs_f64());
            continue;
        }
        // The running claim (never sent; tracked for `check` and kept right without it).
        if check {
            claim += lambda * y + l2 * dot_e(&f, &basis);
        }
        let lv = primitives::field::F128x8::splat(lambda);
        let l2v = primitives::field::F128x8::splat(l2);
        parallel::chunks_mut(&mut w, 1 << 12, |c, out| {
            let base = c << 12;
            let len = out.len();
            let (oc, or) = out.as_chunks_mut::<8>();
            let (ec, er) = eqz[base..base + len].as_chunks::<8>();
            let (bc, br) = basis[base..base + len].as_chunks::<8>();
            for ((o, e), b) in oc.iter_mut().zip(ec).zip(bc) {
                let add = (lv.mul_unreduced(primitives::field::F128x8::from_array(e))
                    ^ l2v.mul_unreduced(primitives::field::F128x8::from_array(b)))
                .reduce_lanes();
                *o = (primitives::field::F128x8::from_array(o) + add).to_array();
            }
            for ((o, &e), &b) in or.iter_mut().zip(er).zip(br) {
                *o += lambda * e + l2 * b;
            }
        });
        if check {
            assert_eq!(claim, dot_e(&f, &w), "level {i}: the glue keeps the claim");
        }
        lap("glue", &mut laps);
        if laps_on {
            eprintln!("r5 open level {i} laps {laps:?}"); // dev (R5)
        }
        carried = Some((f, w));
        let done = std::mem::replace(&mut cur, next);
        // `early-release`: level `i`'s codeword and large Merkle tree levels are dead from here on
        primitives::release::give(done.cw.into_words());
        for lvl in done.tree.into_levels() {
            if lvl.capacity() * 32 >= (1 << 20) {
                primitives::release::give(lvl);
            }
        }
        times.levels.push(t.elapsed().as_secs_f64());
    }
    primitives::release::give(cur.cw.into_words());
    for lvl in cur.tree.into_levels() {
        if lvl.capacity() * 32 >= (1 << 20) {
            primitives::release::give(lvl);
        }
    }
    times
}

/// Seconds per sub-phase of the opening.
#[derive(Clone, Debug, Default)]
pub struct OpenTimes {
    pub batch: f64,
    pub levels: Vec<f64>,
}

/// §6.5 and §6.6: `B`, the group `G(g_batch)`, `D(32)` (tree map, sponge map, `λ₀`), then the opening of `q`
/// (consumed) against `Σ_k λ₀^k claims[k]`. `claims` is §6.5's list in order (claim 0 = the OOD claim).
/// With `check`, asserts after every level that the running claim is `⟨w, f⟩` and that the folded weight is the
/// batched weight's extension at the terminal point (the dev form of `V_S`'s terminal check).
fn open_naive(
    tr: &mut Transcript,
    sh: &fs6::params::Shape,
    q: Vec<F64>,
    c0: Committed,
    claims: &[PClaim],
    check: bool,
) -> OpenTimes {
    let o = tr.oracle();
    let mut times = OpenTimes::default();
    let t = std::time::Instant::now();
    assert!(!fs6::params::B_OOD2, "LVM6_OPEN=naive has no B_OOD2");
    assert!(!fs6::params::B_FRAC, "LVM6_OPEN=naive has no B_FRAC");
    assert!(claims.len() <= sh.j0, "more than J₀ stack claims");
    // §6.5.
    tr.bind();
    let mut v = vec![tr.ground(sh.grind_batch)];
    v.extend(tr.draws(32));
    let v: Vec<F128> = v.into_iter().map(|x| F128::new(x[0], x[1])).collect();
    let maps = [RingMap::from_draws(&v[0..16]), RingMap::from_draws(&v[16..32])];
    let lambda0 = v[32];
    let (w, target) = batched_weight(claims, lambda0, &maps);
    let m = ROW_LOG;
    let mut d = Dense { f: vec![F128::ZERO; 64 << m], w, stride: 64 };
    parallel::chunks_mut(&mut d.f, 64, |c, row| {
        for (l, x) in row.iter_mut().enumerate().take(LANES) {
            *x = F128::new(q[c + (l << m)].0, 0);
        }
    });
    drop(q);
    let mut claim = target;
    if check {
        assert_eq!(claim, d.claim(), "§6.5: the batched claims hold on the stack");
    }
    times.batch = t.elapsed().as_secs_f64();

    let mut cur = c0;
    let n_levels = sh.levels.len();
    let mut point: Vec<F128> = Vec::new(); // the fold challenges' terminal point is checked by `V_S`; kept for `check`
    for (i, l) in sh.levels.iter().enumerate() {
        let t = std::time::Instant::now();
        for _ in 0..l.fold {
            let xf = d.xf();
            let tb = d.table(&xf);
            tr.absorb_e(&tb.map(fs_f));
            let alpha = f_of(tr.ground(l.grind_fold));
            let beta = f_of(tr.draw());
            let r = FoldRound { alpha, beta };
            claim = r.next_claim(claim, &tb);
            d.fold(&xf, r);
            point.push(alpha);
        }
        let mu = l.log_msg_cols as usize;
        assert_eq!((d.stride, d.f.len(), d.w.len()), (1, (1 << mu) + l.fold, 1 << mu));
        if check {
            assert_eq!(claim, d.claim(), "level {i}: the rounds keep the claim");
        }
        if i + 1 == n_levels {
            let fin = d.f.clone();
            tr.absorb_e(&fin.iter().copied().map(fs_f).collect::<Vec<_>>());
            if *sh == fs6::params::PB {
                tr.bind();
            }
            let pos = draw_positions(tr, l);
            open_level(tr, &cur, &[], &pos);
            let (mut fv, mut wv) = (d.f[..1 << mu].to_vec(), d.w.clone());
            for _ in 0..sh.tail_rounds {
                let (mut c0, mut c2) = (F128::ZERO, F128::ZERO);
                for k in 0..fv.len() / 2 {
                    c0 += fv[2 * k] * wv[2 * k];
                    c2 += (fv[2 * k] + fv[2 * k + 1]) * (wv[2 * k] + wv[2 * k + 1]);
                }
                tr.absorb_e(&[c0, c2].map(fs_f));
                let r = f_of(tr.ground(sh.grind_tail));
                claim = c0 + r * (claim + c2) + r * r * c2;
                let fold = |v: &[F128]| v.chunks_exact(2).map(|p| p[0] + r * (p[0] + p[1])).collect::<Vec<F128>>();
                (fv, wv) = (fold(&fv), fold(&wv));
            }
            if check {
                assert_eq!(claim, fv[0] * wv[0], "the tail keeps the claim");
            }
            times.levels.push(t.elapsed().as_secs_f64());
            break;
        }
        let high = d.f.split_off(1 << mu);
        let next = commit_e(o, sh, i + 1, &d.f, false);
        tr.absorb_e(&high.iter().copied().map(fs_f).collect::<Vec<_>>());
        tr.absorb_cap(next.tree.cap());
        tr.bind();
        let nl = &sh.levels[i + 1];
        let mut z = vec![f_of(tr.ground(nl.grind_ood))];
        z.extend(tr.draws(mu - 1).into_iter().map(f_of));
        let eqz = primitives::multilinear::eq_table(&z);
        let y = d.f.iter().zip(&eqz).fold(F128::ZERO, |a, (&x, &e)| a + x * e);
        tr.absorb_e(&[fs_f(y)]);
        let pos = draw_positions(tr, l);
        let lambda = f_of(tr.draw());
        open_level(tr, &cur, &[], &pos);
        // Glue (`pcs::whir::glue`): `λ`·(eq(z), y), `λ²`·(Σ_q λ^q X_·(x_q), Σ_q λ^q P_low(x_q)).
        let sub = Subspace::new(mu);
        let mut wq = lambda * lambda;
        let mut add = vec![F128::ZERO; 1 << mu];
        let mut enforced = F128::ZERO;
        for &p in &pos {
            let basis = novel_basis(&sub.at(K(verifier::subdomain::point(p as u64))), 1 << mu);
            enforced += wq * d.f.iter().zip(&basis).fold(F128::ZERO, |a, (&x, &b)| a + x.mul_base(F64(b.0)));
            for (x, &b) in add.iter_mut().zip(&basis) {
                *x += wq.mul_base(F64(b.0));
            }
            wq *= lambda;
        }
        claim += lambda * y + enforced;
        for ((w, &ez), &a) in d.w.iter_mut().zip(&eqz).zip(&add) {
            *w += lambda * ez + a;
        }
        d.stride = 1 << nl.fold;
        if check {
            assert_eq!(claim, d.claim(), "level {i}: the glue keeps the claim");
        }
        cur = next;
        times.levels.push(t.elapsed().as_secs_f64());
    }
    let _ = point;
    times
}

