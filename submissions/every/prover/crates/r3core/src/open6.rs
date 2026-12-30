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

use crate::claim::{PClaim, RingMap, Weight, batch_scales, claim_count, phi_by_tables, phi_tables};
use crate::layout::{LANES, ROW_LOG, ROWS, STACK_LOG};

/// Power-of-two lane stride of the stack (`32` for Strike 2B `M = 22, ROW_LOG = 17`, `64` otherwise).
const PAD_LANES: usize = 1 << (STACK_LOG - ROW_LOG);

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
    /// Shape B transforms one representative per group of equal columns.
    Distinct(pcs::open6::Deferred, SpongeColumns),
    /// Mask24: 24-lane L0 codeword on `stage2A` (`{9,11,13,15,21,22,23,31}` omitted -> `192 B` leaf).
    Masked24(pcs::open6::Deferred),
    /// Dossier 108 Part C: Zero-Lean Masked-Zero 27-lane L0 codeword on `EV-KING-544` (`{9,11,13,15,31}` omitted).
    Masked27(pcs::open6::Deferred),
    /// Terminal rows with the empty result lanes (leaf words `1 ..= TERMINAL_ZERO_WORDS`) omitted during encoding.
    TerminalLive(pcs::open6::Deferred),
}

impl Store {
    /// Its buffer, for the release hook.
    fn into_words(self) -> Vec<F64> {
        match self {
            Store::Whole(w) => w,
            Store::Deferred(d)
            | Store::Distinct(d, _)
            | Store::Masked24(d)
            | Store::Masked27(d)
            | Store::TerminalLive(d) => d.into_words(),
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
            Store::Distinct(d, sponge) => {
                let mut rows = vec![F64::ZERO; positions.len() * 48];
                let dynamic = d.rows(msg, positions);
                for ((s, d), &pos) in dynamic.chunks_exact(32).zip(rows.chunks_exact_mut(48)).zip(positions) {
                    expand_row(s, d, sponge.prefix(pos, 0));
                }
                Some(rows)
            }
            Store::TerminalLive(d) => {
                let compact = d.rows(msg, positions);
                let mut raw = vec![F64::ZERO; positions.len() * 43];
                restore_terminal_rows(&compact, &mut raw);
                Some(raw)
            }
            Store::Masked24(d) => Some(d.rows(msg, positions)),
            Store::Masked27(d) if fs6::params::MASK27 => Some(d.rows(msg, positions)),
            Store::Masked27(d) => {
                let compact = d.rows(msg, positions);
                // SAFETY: every word of `rows` is overwritten by `expand_27_to_32` below.
                let mut rows: Vec<F64> = unsafe { primitives::uninit_vec(positions.len() * 32) };
                for (s, d) in compact.chunks_exact(27).zip(rows.chunks_exact_mut(32)) {
                    expand_27_to_32(s, d);
                }
                Some(rows)
            }
        }
    }

    /// Leaf `p`: from the whole codeword, or from `rows`, the rows at `positions` ([`Self::opened_rows`]).
    fn leaf(&self, p: usize, b: &mut Vec<u8>, read: Option<(&[usize], &[F64])>) {
        let row = match (&self.cw, read) {
            (Store::Whole(cw), _) => &cw[p * self.rw..][..self.rw],
            (
                Store::Deferred(_) | Store::Distinct(..) | Store::Masked24(_) | Store::Masked27(_) | Store::TerminalLive(_),
                Some((positions, rows)),
            ) => {
                let k = positions.binary_search(&p).expect("an opened row was read");
                &rows[k * self.rw..][..self.rw]
            }
            (
                Store::Deferred(_) | Store::Distinct(..) | Store::Masked24(_) | Store::Masked27(_) | Store::TerminalLive(_),
                None,
            ) => {
                panic!("a deferred codeword's rows are read first")
            }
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
    let mode = if cfg!(any(feature = "every", feature = "p17")) {
        fs6::merkle::MerkleMode::Trim228
    } else {
        fs6::merkle::MerkleMode::Full
    };
    commit0_impl(o, sh, q, mode)
}

/// Truncated-Merkle variant of [`commit0`] (legacy 228-bit `Trim228`).
pub fn commit0_truncated(o: &dyn Oracle, sh: &fs6::params::Shape, q: &[F64]) -> Committed {
    commit0_impl(o, sh, q, fs6::merkle::MerkleMode::Trim228)
}

/// Bipartite 224-bit Merkle variant of [`commit0`] for Step 16 Compact Shape B (`BipartiteMerkle.lean`).
pub fn commit0_bipartite(o: &dyn Oracle, sh: &fs6::params::Shape, q: &[F64]) -> Committed {
    commit0_impl(o, sh, q, fs6::merkle::MerkleMode::Graded(0))
}

/// Number of leading stack lanes that can be nonzero for `sh` (P17S: slots 43..45 are always zero; l54 also projects only the first 43).
#[inline]
fn live_lanes(sh: &fs6::params::Shape) -> usize {
    if fs6::params::B_SWAP && *sh == fs6::params::PB {
        42
    } else if !cfg!(feature = "every") && sh.lanes == 46 && sh.log_blocks == 17 && sh.stack_log == 24 {
        43
    } else if sh.lanes == 26 && sh.stack_log == 23 {
        25
    } else {
        sh.lanes
    }
}

// B32. Slots 42..45 vanish. Ten other slots repeat one of three
// sponge columns, each constant on aligned groups of 1024 coefficients.
const REPRESENTATIVES: [usize; 32] = [
    41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 25,
    24, 23, 19, 18, 17, 16, 15, 11, 10, 9, 8, 7, 3, 2, 1, 0,
];

struct SpongeColumns {
    ntt: AdditiveNttF64,
    height: usize,
    high: Vec<[F64; 3]>,
}

impl SpongeColumns {
    fn new(height: usize, columns: [&[F64]; 3]) -> Self {
        let ntt = AdditiveNttF64::standard(height);
        let mut high = vec![[F64::ZERO; 3]; 1 << (height - 10)];
        for (j, lane) in columns.iter().enumerate() {
            for (i, block) in lane.chunks_exact(1024).enumerate() {
                assert!(block.iter().all(|&x| x == block[0]));
                high[i][j] = block[0];
            }
        }
        // Replicate over the cosets and perform the seven high layers.
        for i in 128..high.len() {
            high[i] = high[i % 128];
        }
        for layer in height - 17..height - 10 {
            for (b, block) in high.chunks_exact_mut(1 << (height - 10 - layer)).enumerate() {
                let w = ntt.twiddle(layer, b);
                let (lo, hi) = block.split_at_mut(block.len() / 2);
                for (u, v) in lo.iter_mut().zip(hi) {
                    for j in 0..3 {
                        u[j] += w * v[j];
                        v[j] += u[j];
                    }
                }
            }
        }
        Self { ntt, height, high }
    }

    // For repeated coefficients the butterfly on (a,a) gives
    // ((1+w)a, wa). Follow one path until log_rows layers remain.
    fn prefix(&self, pos: usize, log_rows: usize) -> [F64; 3] {
        let mut v = self.high[pos >> 10];
        for bits in (log_rows + 1..=10).rev() {
            let w = self.ntt.twiddle(self.height - bits, pos >> bits);
            let f = if (pos >> (bits - 1)) & 1 == 0 { w + F64::ONE } else { w };
            v = v.map(|x| x * f);
        }
        v
    }

    fn tile(&self, first: usize, src: &[F64], dst: &mut [F64]) {
        let n = src.len() / 32;
        assert!(n.is_power_of_two() && n <= 512 && first % n == 0 && dst.len() == n * 48);
        let log = n.trailing_zeros() as usize;
        let mut fixed = [[F64::ZERO; 3]; 512];
        fixed[0] = self.prefix(first, log);
        // Expand parents from the end to keep the live frontier in place.
        for bits in (1..=log).rev() {
            for i in (0..n >> bits).rev() {
                let w = self.ntt.twiddle(self.height - bits, (first >> bits) + i);
                let a = fixed[i];
                let b = a.map(|x| x * w);
                fixed[2 * i] = [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
                fixed[2 * i + 1] = b;
            }
        }
        for ((s, d), &f) in src.chunks_exact(32).zip(dst.chunks_exact_mut(48)).zip(&fixed) {
            expand_row(s, d, f);
        }
    }
}

// Restore descending slots 45..0 after two alignment words.
#[inline(always)]
fn expand_row(s: &[F64], d: &mut [F64], [first, middle, last]: [F64; 3]) {
    d[..6].fill(F64::ZERO);
    d[6..21].copy_from_slice(&s[..15]);
    d[21] = last;
    d[22..25].copy_from_slice(&s[15..18]);
    d[25..28].fill(middle);
    d[28..33].copy_from_slice(&s[18..23]);
    d[33..36].fill(first);
    d[36..41].copy_from_slice(&s[23..28]);
    d[41..44].fill(first);
    d[44..].copy_from_slice(&s[28..]);
}

fn commit_distinct(
    o: &dyn Oracle,
    l: &fs6::params::Level,
    q: &[F64],
    r: usize,
    mode: fs6::merkle::MerkleMode,
) -> Committed {
    const N: usize = 1 << 17;
    assert_eq!(l.ht as usize, 17 + r);
    let lane = |i: usize| &q[i * N..][..N];
    for i in [4, 5, 6, 12, 13] {
        assert!(lane(i) == lane(14), "equal transposed sponge columns");
    }
    for i in [20, 21] {
        assert!(lane(i) == lane(22), "equal transposed sponge columns");
    }
    assert!(q[42 * N..46 * N].iter().all(|&v| v == F64::ZERO));
    let sponge = SpongeColumns::new(17 + r, [lane(14), lane(22), lane(26)]);
    let mut msg = codeword_buffer(N * 32, N * 32);
    parallel::chunks_mut(&mut msg, 64 * 32, |t, tile| {
        for (j, &slot) in REPRESENTATIVES.iter().enumerate() {
            for (row, &v) in tile.chunks_exact_mut(32).zip(&lane(slot)[64 * t..]) {
                row[j] = v;
            }
        }
    });
    let merkle = fs6::merkle::InlineMerkle::new_pruned_mode(l.ht, l.lv, mode, merkle_skip(o, l));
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
                sponge.tile(first + i * 512, rows, full);
                let bytes = primitives::cast_slice::<F64, u8>(full);
                merkle.sink_rows(o, first + i * 512, bytes, 384, 16, 368, k);
            }
        });
    };
    let held = std::env::var("LVM6_COSET_HELD").ok().and_then(|s| s.parse().ok()).unwrap_or(16);
    let d = pcs::open6::Deferred::encode_coset(msg, 32, r, held, &sink);
    Committed { cw: Store::Distinct(d, sponge), rw: 48, off: 2, n: 46, tree: merkle.finish(o) }
}

/// The terminal leaf's zero words (leaf words `1 ..= TZ`, half-slots `42 − 1 … 42 − TZ`) and its live words.
const TZ: usize = fs6::sub32_l0::PB_L0_ZERO_WORDS;
const TLIVE: usize = fs6::sub32_l0::PB_L0_LIVE_WORDS;

/// The raw position-bound leaf hashes word 0, the zero words and the words after them.
fn restore_terminal_rows(compact: &[F64], raw: &mut [F64]) {
    assert_eq!(compact.len() / TLIVE * 43, raw.len());
    for (src, dst) in compact.chunks_exact(TLIVE).zip(raw.chunks_exact_mut(43)) {
        dst.fill(F64::ZERO);
        for (col, raw) in fs6::sub32_l0::TERMINAL_RAW_WORDS.into_iter().enumerate() {
            dst[raw] = src[col];
        }
    }
}

/// Shape B's level 0 with the zero half-slots left out of the transform (the NTT acts lane by lane): the live
/// columns in leaf order (half-slot 42, then `41 − TZ` down to 0), the zero words restored at the Merkle sink (the
/// keyed hash absorbs them at their places) and at opening reads.
fn commit_terminal_live(
    o: &dyn Oracle, l: &fs6::params::Level, q: &[F64], mode: fs6::merkle::MerkleMode,
) -> Committed {
    const ROWS: usize = 1 << 16;
    let mut msg = vec![F64::ZERO; TLIVE * ROWS];
    parallel::chunks_mut(&mut msg, 64 * TLIVE, |tile, chunk| {
        for col in 0..TLIVE {
            let slot = 42 - fs6::sub32_l0::TERMINAL_RAW_WORDS[col];
            let start = slot * ROWS + tile * 64;
            for (row, &v) in chunk.chunks_exact_mut(TLIVE).zip(&q[start..]) {
                row[col] = v;
            }
        }
    });
    let merkle = fs6::merkle::InlineMerkle::new_pruned_mode(l.ht, l.lv, mode, merkle_skip(o, l));
    let sink = |first: usize, compact: &[F64]| {
        merkle.sink_terminal_live(o, first, primitives::cast_slice(compact));
    };
    let held = std::env::var("LVM6_COSET_HELD").ok().and_then(|s| s.parse().ok()).unwrap_or(64);
    let enc = pcs::open6::Deferred::encode_coset(msg, TLIVE, l.log_inv_rate as usize, held, &sink);
    Committed { cw: Store::TerminalLive(enc), rw: 43, off: 0, n: 43, tree: merkle.finish(o) }
}

fn commit0_impl(o: &dyn Oracle, sh: &fs6::params::Shape, q: &[F64], mode: fs6::merkle::MerkleMode) -> Committed {
    let l = &sh.levels[0];
    let (m, r) = (l.log_msg_cols as usize, l.log_inv_rate as usize);
    // H6 / l18-k645: the shape's own `M`, `m`, and lanes (P17S: M=24, m=18, lanes=46; shape B: M=23, m=17, lanes=46)
    assert_eq!(q.len(), 1 << sh.stack_log);
    assert!(sh.lanes <= (1 << l.fold) && m + l.fold == sh.stack_log as usize);
    // `exact-rows`: a codeword row is the leaf's `lanes` words (was padded with zero lanes to a multiple of 8, which
    // the interleaved NTT encoded as zeros and the leaves never read: P17S 46 of 48 words, shape B 46 of 64). The
    // NTT's columns are independent, so every leaf's words are the same.
    if fs6::params::B_SWAP && *sh == fs6::params::PB && sh.lanes == 46 && m == 17 && r >= 5 {
        return commit_distinct(o, l, q, r, mode);
    }
    if *sh == fs6::params::PB && (sh.lanes, m, r) == (43, 16, 7)
        && mode == fs6::merkle::MerkleMode::Graded(0)
        && q[(42 - TZ) << m..42 << m].iter().all(|&word| word == F64::ZERO)
        && q[19 << m..25 << m].iter().all(|&word| word == F64::ZERO)
        // dev: `LVM6_TERMINAL_FULL=1` keeps the 43-column transform (the same tree and proof, as a control)
        && std::env::var_os("LVM6_TERMINAL_FULL").is_none()
    {
        return commit_terminal_live(o, l, q, mode);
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
    let keep = match std::env::var("LVM6_L0_KEEP").as_deref() {
        Ok("nothing") => pcs::open6::LaneKeep::Nothing,
        _ => pcs::open6::LaneKeep::BeforeDeep,
    };
    if fs6::params::MASK24 && *sh == fs6::params::P17_EVERY {
        assert!(
            m == 17 && r >= 3 && r == sh.levels[0].log_inv_rate as usize && sh.lanes == 32,
            "Mask24: the P17_EVERY level 0"
        );
        assert!(
            ev544_zero_slots_24_clear(q, m),
            "Mask24: half-slots {{9, 11, 13, 15, 21, 22, 23, 31}} are zero"
        );
        return encode_commit_lane_major_masked24(o, l, q, m, r, mode);
    }
    if fs6::params::MASK27 && *sh == fs6::params::P17_EVERY {
        // Mask27 is the proof format of an `every` build: the L0 leaf holds the 27 live half-slots only
        assert!(
            m == 17 && r >= 3 && r == sh.levels[0].log_inv_rate as usize && sh.lanes == 32,
            "Mask27: the P17_EVERY level 0"
        );
        assert!(ev544_zero_slots_clear(q, m), "Mask27: half-slots {{9, 11, 13, 15, 31}} are zero");
        return encode_commit_lane_major_masked27(o, l, q, m, r, mode);
    }
    if keep == pcs::open6::LaneKeep::BeforeDeep
        && *sh == fs6::params::P17_EVERY
        && sh.lanes == 32
        && m == 17
        && r >= 3
        && r == sh.levels[0].log_inv_rate as usize
        && pack28_mask_l0_enabled()
        && ev544_zero_slots_clear(q, m)
    {
        return encode_commit_lane_major_masked27(o, l, q, m, r, mode);
    }
    if r <= 4 {
        let rw8 = sh.lanes.next_multiple_of(8);
        let z8 = rw8 - sh.lanes;
        let live = live_lanes(sh);
        encode_commit_lane_major(o, l, &q[..live << m], live, rw8, z8, sh.lanes, m + r, r, keep, mode)
    } else if r >= 5 || std::env::var("LVM6_B_MODE").is_ok_and(|v| v == "coset") {
        let mut msg = codeword_buffer(msg_len, msg_len);
        fill_msg(&mut msg);
        let held = std::env::var("LVM6_COSET_HELD").ok().and_then(|s| s.parse().ok()).unwrap_or(16);
        encode_commit_coset(o, l, msg, rw, z, sh.lanes, m + r, r, held, mode)
    } else {
        let mut cw = codeword_buffer((1usize << (m + r)) * rw, msg_len);
        fill_msg(&mut cw[..msg_len]);
        encode_commit_in_place_deferred(o, l, cw, rw, z, sh.lanes, m + r, r, mode)
    }
}

/// Pruned bottom-level count for `InlineMerkle` on the local oracle (keeps bottom `skip` levels in L1 scratch,
/// cutting DRAM Merkle writes by `2^skip`, and rebuilds opened subtrees on demand). Disabled on the service oracle.
/// Override with `LVM6_MERKLE_SKIP=N` (`0` disables pruning for A/B testing).
#[inline]
fn merkle_skip(o: &dyn Oracle, l: &fs6::params::Level) -> usize {
    if o.name() != "local" {
        return 0;
    }
    let h = (l.ht - l.lv) as usize;
    if let Ok(v) = std::env::var("LVM6_MERKLE_SKIP")
        && let Ok(n) = v.parse::<usize>()
    {
        // Cap to 5 on small L2 (`log_msg_cols <= 8`, `k = 256` rows per sink call) so `k >> skip >= 8`.
        let max_s = if l.log_msg_cols <= 8 { 5.min(h) } else { h };
        return n.min(max_s);
    }
    if l.ht < 17 {
        return 0;
    }
    // Match `k >> skip >= 8` (full 8-way AVX-512 in `InlineMerkle::sink_rows`, zero scalar fallback):
    // - L2 (`log_msg_cols <= 8`, `k = 256` rows/coset): `skip = 5` -> `256 >> 5 = 8`.
    // - `60L` Shape-B L0 (`ht = 22, m = 16, leaf_bytes = 480, k = 512`): `skip = 6` -> `512 >> 6 = 8` (NOT 7!).
    // - `P17_EVERY` (`EV-KING-544`, `ht = [20, 18, 17]`): `skip = [6, 5, 5]`.
    if l.log_msg_cols <= 8 {
        return 5.min(h);
    }
    if l.ht == 22 && l.leaf_bytes <= 256 {
        7.min(h)
    } else if l.ht >= 19 {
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
    mode: fs6::merkle::MerkleMode,
) -> Committed {
    let rows = 1usize << log_d;
    assert_eq!((rows, (msg.len() / n_lanes) << r), (1usize << l.ht, rows), "a leaf per codeword row");
    let merkle = fs6::merkle::InlineMerkle::new_pruned_mode(l.ht, l.lv, mode, merkle_skip(o, l));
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

/// Hoisted toggle (`LVM6_PACK28_MASK_L0=1|0`, default `1`) for Dossier 108 Part C:
/// Zero-Lean Masked-Zero L0 Additive NTT skipping the 5 identically-zero half-slots `{9,11,13,15,31}` on `EV-KING-544`.
#[inline]
fn pack28_mask_l0_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("LVM6_PACK28_MASK_L0").is_none_or(|v| v != "0"))
}

/// The 24 live half-slots of `stage2A` (`Mask24`) in descending codeword order
/// (omitting `{31, 23, 22, 21, 15, 13, 11, 9}`).
const EV544_LIVE_SLOTS_24: [usize; 24] = [
    30, 29, 28, 27, 26, 25, 24,
    20, 19, 18, 17, 16,
    14, 12, 10, 8,
    7, 6, 5, 4, 3, 2, 1, 0,
];

const EV544_ZERO_SLOTS_24: [usize; 8] = [9, 11, 13, 15, 21, 22, 23, 31];

#[inline]
fn ev544_zero_slots_24_clear(q: &[F64], m: usize) -> bool {
    let len = 1usize << m;
    let acc = parallel::map_reduce(
        EV544_ZERO_SLOTS_24.len(),
        || 0u64,
        |idx| {
            let slice = &q[EV544_ZERO_SLOTS_24[idx] << m..][..len];
            let mut or = 0u64;
            for ch in slice.as_chunks::<8>().0 {
                or |= ch[0].0 | ch[1].0 | ch[2].0 | ch[3].0 | ch[4].0 | ch[5].0 | ch[6].0 | ch[7].0;
            }
            or
        },
        |a, b| a | b,
    );
    acc == 0
}

fn encode_commit_lane_major_masked24(
    o: &dyn Oracle,
    l: &fs6::params::Level,
    q: &[F64],
    m: usize,
    r: usize,
    mode: fs6::merkle::MerkleMode,
) -> Committed {
    let msg_rows = 1usize << m;
    let rows = 1usize << (m + r);
    assert_eq!(rows, 1usize << l.ht);
    assert_eq!(l.leaf_bytes, 24 * 8);
    let merkle = fs6::merkle::InlineMerkle::new_pruned_mode(l.ht, l.lv, mode, merkle_skip(o, l));
    let sink = |first: usize, block: &[F64]| {
        let k = block.len() / 24;
        assert!(block.len() == k * 24 && first + k <= rows);
        // SAFETY: `F64` is `repr(transparent)` over `u64`, so `block` is `8·len` initialized bytes.
        let bytes = unsafe { std::slice::from_raw_parts(block.as_ptr().cast::<u8>(), 8 * block.len()) };
        merkle.sink_rows(o, first, bytes, 192, 0, 192, k);
    };
    let d = pcs::open6::Deferred::encode_lane_major_selected(q, msg_rows, &EV544_LIVE_SLOTS_24, r, &sink);
    let tree = merkle.finish(o);
    Committed { cw: Store::Masked24(d), rw: 24, off: 0, n: 24, tree }
}

/// The 27 live half-slots of `EV-KING-544` in descending codeword order (omitting `{31, 15, 13, 11, 9}`).
const EV544_LIVE_SLOTS: [usize; 27] = [
    30, 29, 28, 27, 26, 25, 24,
    23, 22, 21, 20, 19, 18, 17, 16,
    14, 12, 10, 8,
    7, 6, 5, 4, 3, 2, 1, 0,
];

const EV544_ZERO_SLOTS: [usize; 5] = [9, 11, 13, 15, 31];

/// Check the omitted coefficient lanes before selecting the 27-column transform.
#[inline]
fn ev544_zero_slots_clear(q: &[F64], m: usize) -> bool {
    let len = 1usize << m;
    let acc = parallel::map_reduce(
        EV544_ZERO_SLOTS.len(),
        || 0u64,
        |idx| {
            let slice = &q[EV544_ZERO_SLOTS[idx] << m..][..len];
            let mut or = 0u64;
            for ch in slice.as_chunks::<8>().0 {
                or |= ch[0].0 | ch[1].0 | ch[2].0 | ch[3].0 | ch[4].0 | ch[5].0 | ch[6].0 | ch[7].0;
            }
            or
        },
        |a, b| a | b,
    );
    acc == 0
}

/// Expand one 27-word compact `EV-KING-544` L0 codeword row into a 32-word wire row
/// (inserting zeros at descending row positions `{0, 16, 18, 20, 22}` = half-slots `{31, 15, 13, 11, 9}`).
#[inline(always)]
fn expand_27_to_32(src: &[F64], dst: &mut [F64]) {
    debug_assert_eq!(src.len(), 27);
    debug_assert_eq!(dst.len(), 32);
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    // SAFETY: AVX-512F enabled; `src` has 27 words (offsets 0..8, 7..15, 15..23, 19..27 all <= 27), `dst` has 32.
    unsafe {
        use core::arch::x86_64::*;
        let s = src.as_ptr();
        let d = dst.as_mut_ptr();
        let v0 = _mm512_maskz_expand_epi64(0xFE, _mm512_loadu_si512(s.cast()));
        let v1 = _mm512_loadu_si512(s.add(7).cast());
        let v2 = _mm512_maskz_expand_epi64(0xAA, _mm512_loadu_si512(s.add(15).cast()));
        let v3 = _mm512_loadu_si512(s.add(19).cast());
        _mm512_storeu_si512(d.cast(), v0);
        _mm512_storeu_si512(d.add(8).cast(), v1);
        _mm512_storeu_si512(d.add(16).cast(), v2);
        _mm512_storeu_si512(d.add(24).cast(), v3);
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        dst[0] = F64::ZERO;
        dst[1..16].copy_from_slice(&src[0..15]);
        dst[16] = F64::ZERO;
        dst[17] = src[15];
        dst[18] = F64::ZERO;
        dst[19] = src[16];
        dst[20] = F64::ZERO;
        dst[21] = src[17];
        dst[22] = F64::ZERO;
        dst[23] = src[18];
        dst[24..32].copy_from_slice(&src[19..27]);
    }
}

fn encode_commit_lane_major_masked27(
    o: &dyn Oracle,
    l: &fs6::params::Level,
    q: &[F64],
    m: usize,
    r: usize,
    mode: fs6::merkle::MerkleMode,
) -> Committed {
    let msg_rows = 1usize << m;
    let rows = 1usize << (m + r);
    assert_eq!(rows, 1usize << l.ht);
    let merkle = fs6::merkle::InlineMerkle::new_pruned_mode(l.ht, l.lv, mode, merkle_skip(o, l));
    if fs6::params::MASK27 {
        // Mask27: a leaf is the compact row itself (27 words, 216 bytes), hashed as the NTT hands it over
        assert_eq!(l.leaf_bytes, 27 * 8);
        let sink = |first: usize, block: &[F64]| {
            let k = block.len() / 27;
            assert!(block.len() == k * 27 && first + k <= rows);
            // SAFETY: `F64` is `repr(transparent)` over `u64`, so `block` is `8·len` initialized bytes, borrowed here only.
            let bytes = unsafe { std::slice::from_raw_parts(block.as_ptr().cast::<u8>(), 8 * block.len()) };
            merkle.sink_rows(o, first, bytes, 216, 0, 216, k);
        };
        let d = pcs::open6::Deferred::encode_lane_major_selected(q, msg_rows, &EV544_LIVE_SLOTS, r, &sink);
        let tree = merkle.finish(o);
        return Committed { cw: Store::Masked27(d), rw: 27, off: 0, n: 27, tree };
    }
    let sink = |first: usize, block: &[F64]| {
        thread_local! {
            static EXP_TILE: std::cell::RefCell<Vec<F64>> = const { std::cell::RefCell::new(Vec::new()) };
        }
        const CHUNK_ROWS: usize = 1024;
        let total_k = block.len() / 27;
        assert!(block.len() == total_k * 27 && first + total_k <= rows);
        EXP_TILE.with_borrow_mut(|tile| {
            let need = CHUNK_ROWS * 32 + 8;
            if tile.len() < need {
                tile.resize(need, F64::ZERO);
            }
            let pad = tile.as_ptr().align_offset(64);
            for (ci, chunk) in block.chunks(CHUNK_ROWS * 27).enumerate() {
                let k = chunk.len() / 27;
                let dst = &mut tile[pad..][..k * 32];
                for (s, d) in chunk.chunks_exact(27).zip(dst.chunks_exact_mut(32)) {
                    expand_27_to_32(s, d);
                }
                let bytes = unsafe { std::slice::from_raw_parts(dst.as_ptr().cast::<u8>(), 8 * dst.len()) };
                merkle.sink_rows(o, first + ci * CHUNK_ROWS, bytes, 256, 0, 256, k);
            }
        });
    };
    let d = pcs::open6::Deferred::encode_lane_major_selected(q, msg_rows, &EV544_LIVE_SLOTS, r, &sink);
    let tree = merkle.finish(o);
    Committed { cw: Store::Masked27(d), rw: 32, off: 0, n: 32, tree }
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
    mode: fs6::merkle::MerkleMode,
) -> Committed {
    let rows = 1usize << log_d;
    assert_eq!((rows, cw.len()), (1usize << l.ht, rows * rw), "a leaf per codeword row");
    let merkle = fs6::merkle::InlineMerkle::new_pruned_mode(l.ht, l.lv, mode, merkle_skip(o, l));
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
    mode: fs6::merkle::MerkleMode,
) -> Committed {
    let rows = 1usize << log_d;
    assert_eq!((rows, msg.len() << r), (1usize << l.ht, rows * rw), "a leaf per codeword row");
    let merkle = fs6::merkle::InlineMerkle::new_pruned_mode(l.ht, l.lv, mode, merkle_skip(o, l));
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
fn commit_e(o: &dyn Oracle, sh: &fs6::params::Shape, i: usize, p_low: &[F128], mode: fs6::merkle::MerkleMode) -> Committed {
    let l = &sh.levels[i];
    let (cols, k, r) = (l.log_msg_cols as usize, l.fold, l.log_inv_rate as usize);
    assert_eq!(p_low.len(), 1 << (cols + k));
    let rw = 2 << k;
    let msg = 2 * p_low.len();
    assert_eq!(msg, (1usize << cols) * rw, "p_low fills the message block");
    // `defer-deep`: the message is `p_low`'s words as they are (`E` = two `K` words, low first: what the copy into
    // the codeword's first rows wrote before), and the deep layers are not written back
    let words: &[F64] = primitives::cast_slice(p_low);
    encode_commit_deferred(o, l, words, rw, cols + r, r, mode)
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
    mode: fs6::merkle::MerkleMode,
) -> Committed {
    let rows = 1usize << log_d;
    assert_eq!((rows, cw.len()), (1usize << l.ht, rows * rw), "a leaf per codeword row");
    let merkle = fs6::merkle::InlineMerkle::new_pruned_mode(l.ht, l.lv, mode, 0);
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
    mode: fs6::merkle::MerkleMode,
) -> Committed {
    let rows = 1usize << log_d;
    assert_eq!((rows, msg.len() << r), (1usize << l.ht, rows * rw), "a leaf per codeword row");
    let merkle = fs6::merkle::InlineMerkle::new_pruned_mode(l.ht, l.lv, mode, merkle_skip(o, l));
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
    // Both compressed commitments have already checked these columns in the original stack.
    let zero_lanes = match &c0.cw {
        Store::Masked24(_) => EV544_ZERO_SLOTS_24.iter().fold(0u64, |mask, &i| mask | (1 << i)),
        Store::Masked27(_) => EV544_ZERO_SLOTS.iter().fold(0u64, |mask, &i| mask | (1 << i)),
        Store::TerminalLive(_) => ((1u64 << TZ) - 1) << (42 - TZ),
        _ => 0,
    };
    let (y0, lanes) = primitives::multilinear::mle_eval_lanes_masked(
        &q[..live_len], &z0, sh.levels[0].log_msg_cols as usize, zero_lanes,
    );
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
    let lane_vars = sh.levels[0].log_msg_cols as usize;
    let use_reuse = {
        static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *ON.get_or_init(|| std::env::var_os("LVM6_PACK26_OOD2").is_none_or(|v| v != "0"))
    };
    if use_reuse && !(fs6::params::B_SWAP && *sh == fs6::params::PB) {
        let ((y0, lanes0), (y1, lanes1)) =
            primitives::multilinear::mle_eval_pair_lanes(&q[..live_len], &z0, &z1, m, lane_vars);
        let (t0, t1) = (y0 + ood_tamper(0, 0), y1 + ood_tamper(0, 1));
        tr.absorb_e(&[[t0.c0, t0.c1], [t1.c0, t1.c1]]);
        let mut c0_cl = PClaim::point("0 ood", 0, z0, y0);
        let mut c1_cl = PClaim::point("1 ood2", 0, z1, y1);
        c0_cl.lanes = Some(crate::claim::LaneValues::Point(lanes0));
        c1_cl.lanes = Some(crate::claim::LaneValues::Point(lanes1));
        return vec![c0_cl, c1_cl];
    }
    let (y0, y1) = primitives::multilinear::mle_eval_pair_par(&q[..live_len], &z0, &z1, m);
    let (t0, t1) = (y0 + ood_tamper(0, 0), y1 + ood_tamper(0, 1));
    tr.absorb_e(&[[t0.c0, t0.c1], [t1.c0, t1.c1]]);
    vec![PClaim::point("0 ood", 0, z0, y0), PClaim::point("1 ood2", 0, z1, y1)]
}

// ------------------------------------------------------------------------------------------- the batched weight

/// The weight of `claim` on the committed stack's cells of its block, times `scale`: [`block_weight`], and for a D2
/// claim (stated on the logical stack `q ∘ dup_addr`) pushed by definition: a duplicated cell's weight moves to its
/// twin, `W'(a) = [a not duplicated]·W(a) + [a + 4096 duplicated]·W(a + 4096)`.
fn block_weight_committed(claim: &PClaim, scale: F128, maps: &[RingMap; 2]) -> Vec<F128> {
    let mut w = block_weight(claim, scale, maps);
    if claim.dup {
        assert_eq!(claim.weight.block().0, 0, "D2: a duplicated claim's block starts the stack");
        for a in (0..w.len()).filter(|&a| crate::layout::b::dup_cell(a)) {
            let v = std::mem::replace(&mut w[a], F128::ZERO);
            w[a - 4096] += v;
        }
    }
    w
}

/// Dev (`check`, shape B): the batched weight as the opening runs it (`t`: point, lane and ring terms) against the
/// claims' weights cell by cell ([`block_weight_committed`]), as multilinear polynomials at a point drawn from the
/// batch's challenges; and, for each D2 claim, the cell-wise pushed weight against Lean's closed form
/// (`Dup.pushR`, [`PClaim::weight_at`]).
fn dev_check_terms_b(t: &Terms6, claims: &[PClaim], lambda0: F128, maps: &[RingMap; 2]) {
    use crate::claim::{eq_eval, mle_ext, selector};
    let m = crate::layout::b::STACK_LOG;
    // RF6: no ring map is drawn; the test point is made of `λ₀`'s conjugates then
    let z: Vec<F128> = if fs6::params::B_FROB6 {
        let mut p = lambda0 + F128::new(3, 5);
        (0..m)
            .map(|i| {
                p = p.square() + F128::new(i as u64 + 1, 0);
                p
            })
            .collect()
    } else {
        (0..m).map(|i| maps[0].f[i % 8] * maps[0].g[(3 * i + 1) % 8] + lambda0 * maps[0].f[(5 * i + 2) % 8]).collect()
    };
    let mut total = vec![F128::ZERO; 1 << m];
    let (mut ring_part, mut n_dup) = (F128::ZERO, 0);
    let scales = batch_scales(claims, lambda0);
    for (c, &scale) in claims.iter().zip(&scales) {
        let (off, mu) = c.weight.block();
        let w = block_weight_committed(c, F128::ONE, maps);
        if c.dup {
            let cellwise = selector(off, &z[mu..]) * mle_ext(&w, &z[..mu]);
            assert_eq!(cellwise, c.weight_at(&z, maps), "D2: `{}`: the cell-wise pushed weight is Lean's pushR of the claim's weight", c.label);
            assert_ne!(cellwise, c.weight_at_plain(&z, maps), "D2: `{}`: the pushed weight differs from the unpushed one", c.label);
            n_dup += 1;
        }
        if matches!(c.weight, Weight::Ring { .. } | Weight::RingCoef { .. } | Weight::SlotRing { .. }) {
            // the opening holds a ring term on its own block (the pushed part of a D2 ring is in the lane terms)
            ring_part += scale * c.weight_at_plain(&z, maps);
        }
        for (d, &x) in total[off << mu..].iter_mut().zip(&w) {
            *d += scale * x;
        }
    }
    let by_def = mle_ext(&total, &z);
    let low = pcs::open6::low_vars(16);
    let points = t.points.iter().fold(F128::ZERO, |a, p| {
        let k = p.point.len();
        a + p.lambda * selector(p.offset >> k, &z[k..]) * eq_eval(&p.point, &z[..k])
    });
    let lanes = t.lanes.iter().fold(F128::ZERO, |a, l| {
        a + l.lambda * mle_ext(&l.low, &z[..low]) * mle_ext(&l.gamma, &z[low..16]) * selector(l.lane, &z[16..])
    });
    assert_eq!(points + lanes + ring_part, by_def, "the opening's terms are the claims' weights on the committed stack");
    eprintln!("B-TERMS ok: points {} + lanes {} + rings {} equal the cell-wise batched weight at a random point; {n_dup} pushed claims equal Lean's pushR", t.points.len(), t.lanes.len(), t.rings.len());
}

/// The 64 coefficients of a ring-type claim's `Φ`: its ring map's, or its own (RF6, [`Weight::RingCoef`]).
fn ring_coefficients(claim: &PClaim, maps: &[RingMap; 2]) -> [F128; 64] {
    match &claim.weight {
        Weight::Ring { map, .. } => maps[*map].coefficients(),
        Weight::RingCoef { coef, .. } => **coef,
        _ => panic!("not a ring-type claim"),
    }
}

/// The weight of `claim` on its block, times `scale`, in block order (`2^μ` entries).
fn block_weight(claim: &PClaim, scale: F128, maps: &[RingMap; 2]) -> Vec<F128> {
    match &claim.weight {
        Weight::Point { point, .. } => {
            let mut t = primitives::multilinear::eq_table(point);
            parallel::chunks_mut(&mut t, 1 << 12, |_, ch| ch.iter_mut().for_each(|x| *x *= scale));
            t
        }
        Weight::Ring { point, .. } | Weight::RingCoef { point, .. } => {
            let tabs = phi_tables(&ring_coefficients(claim, maps));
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
        Weight::SlotRing { a, coefs, .. } => {
            let eq = primitives::multilinear::eq_table(a);
            let n = eq.len();
            let mut t = vec![F128::ZERO; n << 8];
            parallel::chunks_mut(&mut t[..coefs.len() * n], n, |o, ch| {
                let tabs = phi_tables(&coefs[o]);
                for (d, &e) in ch.iter_mut().zip(&eq) {
                    *d = scale * phi_by_tables(&tabs, e);
                }
            });
            t
        }
        Weight::PointsDense { off, mu, terms, fill, .. } => {
            let base = off << mu;
            let mut t = vec![F128::ZERO; 1 << mu];
            fill(scale, &mut t);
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
    }
}

/// `w` in `Dense`'s layout (`w[r·PAD_LANES + slot]` = weight at stack index `r + 2^ROW_LOG·slot`): `Σ_k λ₀^k W_k`.
fn batched_weight(claims: &[PClaim], lambda0: F128, maps: &[RingMap; 2]) -> (Vec<F128>, F128) {
    let mut w = vec![F128::ZERO; 1 << STACK_LOG];
    let mut target = F128::ZERO;
    let scales = batch_scales(claims, lambda0);
    // Point claims on whole slots (`μ ≥ ROW_LOG`) factor as `eq_row(p[..ROW_LOG], r)·coef(slot)`: grouped by row
    // point, one pass per group adds `eq_row[r]·coef[s]` (the wiring claims share `(ρ, 0)`, the root claims `0^ROW_LOG`).
    let mut groups: Vec<(Vec<F128>, [F128; PAD_LANES])> = Vec::new();
    for (c, &scale) in claims.iter().zip(&scales) {
        target += scale * c.batch_value(maps);
        if let Weight::Point { off, point } = &c.weight
            && point.len() >= ROW_LOG
        {
            let (off, mu) = (*off, point.len());
            let gi = match groups.iter().position(|(p, _)| p[..] == point[..ROW_LOG]) {
                Some(i) => i,
                None => {
                    groups.push((point[..ROW_LOG].to_vec(), [F128::ZERO; PAD_LANES]));
                    groups.len() - 1
                }
            };
            let eq_hi = primitives::multilinear::eq_table(&point[ROW_LOG..]);
            for s in 0..PAD_LANES {
                if s >> (mu - ROW_LOG) == off {
                    groups[gi].1[s] += scale * eq_hi[s & ((1 << (mu - ROW_LOG)) - 1)];
                }
            }
            continue;
        }
        let (off, mu) = c.weight.block();
        let bw = block_weight(c, scale, maps);
        let base = off << mu;
        let (lo, hi) = (base, base + (1 << mu));
        let (s_lo, s_hi) = (lo >> ROW_LOG, (hi - 1) >> ROW_LOG);
        parallel::chunks_mut(&mut w, PAD_LANES, |r, row| {
            for s in s_lo..=s_hi {
                let x = r + (s << ROW_LOG);
                if x >= lo && x < hi {
                    row[s] += bw[x - base];
                }
            }
        });
    }
    for (rp, coef) in &groups {
        let eq_row = primitives::multilinear::eq_table(rp);
        let coef: Vec<(usize, F128)> = coef.iter().enumerate().filter(|(_, c)| **c != F128::ZERO).map(|(s, &c)| (s, c)).collect();
        parallel::chunks_mut(&mut w, PAD_LANES, |r, row| {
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
        fs6::merkle::SubtreeCache::build_from_rows_mode(
            o,
            skip,
            cur.tree.mode,
            &subs,
            8 * cur.rw,
            8 * cur.off,
            8 * cur.n,
            &|i| &bytes[i * sub_bytes..(i + 1) * sub_bytes],
        )
    } else if let Store::Whole(ref cw) = cur.cw {
        fs6::merkle::SubtreeCache::build_from_rows_mode(
            o,
            skip,
            cur.tree.mode,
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

fn open_level_physical(tr: &mut Transcript, cur: &Committed, msg: &[F64], pos: &[usize]) {
    let o = tr.oracle();
    let (sorted, rows, cache) = prepare_open(o, cur, msg, pos);
    let read = rows.as_deref().map(|r| (&sorted[..], r));
    tr.open_physical_cached(&cur.tree, pos, &|p, b: &mut Vec<u8>| cur.leaf(p, b, read), cache.as_ref());
}

fn open_level_compact(
    tr: &mut Transcript,
    cur: &Committed,
    msg: &[F64],
    pos: &[usize],
    zeros: usize,
    tail_omit: usize,
    payload: &mut Vec<u8>,
    pending_shared: &mut Option<usize>,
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
    tr.open_compact_cached_shared(
        &cur.tree,
        pos,
        zeros,
        tail_omit,
        &leaf,
        payload,
        cache.as_ref(),
        pending_shared,
    );
    // `MultiproofCodec.climb` resets `{ r with nib := none }` at the top of every level (`left = 0`).
    *pending_shared = None;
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
            assert!(term.lane_weights.is_none(), "C34: a ring with lane weights is not transposed");
            terms.rings.push(RingTerm { offset, point, weights, lane_weights: None });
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
    let scales = batch_scales(claims, lambda0);
    let low = pcs::open6::low_vars(row_log);
    let (bl, nb) = (1usize << low, 1usize << (row_log - low));
    // Accumulator for sub-block (`|point| < low`) or unaligned `Weight::Points` terms, keyed by global block `b`.
    let mut small_blocks: std::collections::BTreeMap<usize, Vec<F128>> = std::collections::BTreeMap::new();
    // rf-l67: collect the many short aligned result pieces by 1024-word block.
    // A worker can build and normalize a whole block independently. Keep the
    // original accumulator for unaligned terms and any overlapping claims.
    // D2: a duplicated claim's point terms as terms of the committed stack (`dup_push_terms`)
    let pushed: Vec<Vec<(usize, Vec<F128>, F128)>> = claims
        .iter()
        .map(|c| match &c.weight {
            Weight::Points { terms, .. } | Weight::PointsDense { terms, .. } if c.dup && keep(c) => dup_push_terms(terms),
            _ => Vec::new(),
        })
        .collect();
    let mut short = std::collections::BTreeMap::<usize, Vec<(usize, &[F128], F128)>>::new();
    let max_dense = claims.iter().filter(|c| keep(c)).filter_map(|c| match &c.weight {
        Weight::Dense { mu, .. } | Weight::PointsDense { mu, .. } => Some(1usize << mu),
        _ => None,
    });
    // `zero-where-read`: not zeroed here; each claim zeroes the blocks it fills and reads, just before (was a zero fill
    // of the whole table, up to 128 MiB, then a clear of the touched blocks after each claim)
    // SAFETY: `F128` is plain; a claim reads only words it zeroed first (below).
    let mut buf: Vec<F128> = unsafe { primitives::uninit_vec(max_dense.max().unwrap_or(0)) };
    for (ci, c) in claims.iter().enumerate() {
        let scale = scales[ci];
        if !keep(c) {
            continue;
        }
        if c.dup {
            assert!(row_log == 16 && low == 10 && c.weight.block().0 == 0, "D2: a duplicated claim sits at the base of shape B's stack");
            assert!(!matches!(c.weight, Weight::Point { .. }), "D2: no single-point duplicated claim");
        }
        t.target += scale * c.batch_value(maps);
        match &c.weight {
            Weight::Point { off, point } => {
                t.points.push(PointTerm { offset: off << point.len(), point: point.clone(), lambda: scale })
            }
            Weight::Ring { off, point, .. } | Weight::RingCoef { off, point, .. } => {
                let coef = ring_coefficients(c, maps);
                let weights: [F128; DEGREE_E] =
                    std::array::from_fn(|w| scale * RingMap::apply(&coef, pcs::open6::coordinate_basis(w)));
                if c.dup {
                    // D2 (Lean `ProgB.ringOfD`): on a duplicated cell `a` the ring's weight is cancelled and added at
                    // `a − 4096`: the same 512 words `Φ(eq(point, a))` on the upper halves of blocks `8k + 7` and
                    // `8k + 3` of every sub-slot `k < 225` (characteristic 2), one lane term a sub-slot
                    for (k, v0, blk, hash) in dup_ring_blocks(point, &weights).into_iter().flatten() {
                        let (b3, b7) = (8 * k + 3, 8 * k + 7);
                        let i = lane_term_of(&mut t.lanes, &mut index, b3 / nb, nb, blk, hash);
                        t.lanes[i].gamma[b3 % nb] += v0;
                        t.lanes[i].gamma[b7 % nb] += v0;
                    }
                }
                t.rings.push(RingTerm { offset: off << point.len(), point: point.clone(), weights, lane_weights: None });
            }
            Weight::SlotRing { off, a, coefs } => {
                // `noslot`: one ring term per position `c` of a sub-slot inside a lane (`2^(row_log − 13)` of them),
                // its 128 coordinate weights lane by lane: `Φ_o(e_w)` of sub-slot `o = 8·lane + c`
                let m = a.len();
                assert!(row_log >= m && *off == 0, "noslot: the slot bundle sits at the base of shape B's stack");
                let per = 1usize << (row_log - m);
                let phis: Vec<[F128; DEGREE_E]> = parallel::map_collect(coefs.len(), |o| {
                    std::array::from_fn(|w| scale * RingMap::apply(&coefs[o], pcs::open6::coordinate_basis(w)))
                });
                for c in 0..per {
                    let lw: Vec<[F128; DEGREE_E]> = (0..coefs.len().div_ceil(per))
                        .map(|l| phis.get(per * l + c).copied().unwrap_or([F128::ZERO; DEGREE_E]))
                        .collect();
                    t.rings.push(RingTerm { offset: c << m, point: a.clone(), weights: [F128::ZERO; DEGREE_E], lane_weights: Some(lw) });
                }
                if c.dup {
                    // D2 as for a ring claim (`dup_ring_blocks`): sub-slot `o`'s duplicated rows cancelled and added
                    // to their twins, one lane term a sub-slot
                    for (k, v0, blk, hash) in dup_slot_blocks(a, &phis).into_iter().flatten() {
                        let (b3, b7) = (8 * k + 3, 8 * k + 7);
                        let i = lane_term_of(&mut t.lanes, &mut index, b3 / nb, nb, blk, hash);
                        t.lanes[i].gamma[b3 % nb] += v0;
                        t.lanes[i].gamma[b7 % nb] += v0;
                    }
                }
            }
            Weight::Points { .. } | Weight::Dense { .. } | Weight::PointsDense { .. } => {}
        }
        // Y1: a claim's point terms, then its dense part (`PointsDense` has both)
        let pts = match &c.weight {
            Weight::Points { terms, .. } | Weight::PointsDense { terms, .. } => Some(if c.dup { &pushed[ci] } else { terms }),
            _ => None,
        };
        let dense = match &c.weight {
            Weight::Dense { off, mu, fill, support } => Some((off, mu, fill, support.as_deref())),
            Weight::PointsDense { off, mu, fill, support, .. } => Some((off, mu, fill, Some(&support[..]))),
            _ => None,
        };
        {
            if let Some(terms) = pts {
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
                    } else if row_log == 17 && low == 10 && m < low && terms.len() >= 4096 && offset.is_multiple_of(1 << m) {
                        short.entry(offset >> low).or_default().push((offset & (bl - 1), point, lambda));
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
            if let Some((off, mu, fill, support)) = dense {
                // `batch-zero`: every dense claim fills the one zeroed buffer, and the blocks it made nonzero are
                // cleared after (was `vec![F128::ZERO; 2^mu]` a claim: one thread's memset of the reused heap, up to
                // 128 MiB, ≈ 9 ms a node step and ≈ 21 ms in shape B; the mini-bus weights are sparse)
                let w = &mut buf[..1 << mu];
                let mut cands = dense_blocks(row_log, off << mu, w.len(), support);
                // D2: the blocks `8k + 7` (`k < 225`) hold the duplicated rows in their upper halves; their weight
                // moves to the same rows of block `8k + 3`, which is then read too
                let dup_src = |b: usize| b % 8 == 7 && b >> 3 < crate::layout::b::DUP_SLOTS;
                if c.dup && support.is_some() {
                    let extra: Vec<usize> = cands.iter().copied().filter(|&b| dup_src(b)).map(|b| b - 4).collect();
                    cands.extend(extra);
                    cands.sort_unstable();
                    cands.dedup();
                }
                match support {
                    // `sparse-support`: the fill writes only inside its support's blocks, and only they are read
                    Some(_) => clear_blocks(row_log, off << mu, w, &cands),
                    None => parallel::chunks_mut(w, 1 << 14, |_, c| c.fill(F128::ZERO)),
                }
                fill(scale, w);
                if c.dup {
                    for &b in cands.iter().filter(|&&b| dup_src(b)) {
                        let (dst, src) = w.split_at_mut((b << low) + bl / 2);
                        let dst = &mut dst[((b - 4) << low) + bl / 2..][..bl / 2];
                        for (d, s) in dst.iter_mut().zip(&mut src[..bl / 2]) {
                            *d += *s;
                            *s = F128::ZERO;
                        }
                    }
                }
                dense_lane_terms(row_log, max_lanes, off << mu, w, &cands, &mut t.lanes, &mut index);
            }
        }
    }
    let jobs: Vec<_> = short.into_iter().collect();
    let built = parallel::map_collect(jobs.len(), |i| {
        let (b, pieces) = &jobs[i];
        let mut blk = vec![F128::ZERO; bl];
        if let Some(prior) = small_blocks.get(b) {
            blk.copy_from_slice(prior);
        }
        let mut tmp = [F128::ZERO; 512];
        for &(at, pt, scalar) in pieces {
            let len = 1 << pt.len();
            primitives::multilinear::fill_eq_table(pt, scalar, &mut tmp[..len]);
            for (dst, &v) in blk[at..at + len].iter_mut().zip(&tmp) {
                *dst += v;
            }
        }
        normalized_block(*b, blk)
    });
    for (b, _) in jobs {
        small_blocks.remove(&b);
    }
    let other = small_blocks.into_iter().map(|(b, blk)| normalized_block(b, blk));
    for (b, v0, blk, hash) in other.chain(built).flatten() {
        let (lane, hb) = (b / nb, b % nb);
        let i = lane_term_of(&mut t.lanes, &mut index, lane, nb, blk, hash);
        t.lanes[i].gamma[hb] += v0;
    }
    t
}

/// The lane term of lane `lane` with the normalized block `blk` (hash `hash`): the one there, or a new one.
fn lane_term_of(lanes: &mut Vec<pcs::open6::LaneTerm>, index: &mut LaneIndex, lane: usize, nb: usize, blk: Vec<F128>, hash: u64) -> usize {
    let bucket = index.entry((lane, hash)).or_default();
    match bucket.iter().copied().find(|&i| lanes[i].low == blk) {
        Some(i) => i,
        None => {
            lanes.push(pcs::open6::LaneTerm { lane, low: blk, gamma: vec![F128::ZERO; nb], lambda: F128::ONE });
            let i = lanes.len() - 1;
            bucket.push(i);
            i
        }
    }
}

/// D2 (Lean `Dup.pushW`): the point terms `coef·eq(point, ·)` on `[offset, offset + 2^|point|)` of a claim stated on
/// the logical stack, as point terms of the committed stack. A term inside one sub-slot `k < 225` whose block meets
/// the duplicated rows (`x ≥ 7680`: bits 9 … 12 of the row set) is `coef·eq(g, ·)` on the sub-slot, `g` its
/// coordinates then its offset's bits; its part on those rows is `coef·g₉g₁₀g₁₁g₁₂·eq(g[..9], x mod 512)`, which is
/// cancelled there and added on the rows `x − 4096`: two terms with the selector coordinates `1, 1, 1, b`
/// (`eq(1, ·)` is the bit, `eq(0, ·)` its complement). A term inside the duplicated rows just moves.
fn dup_push_terms(terms: &[(usize, Vec<F128>, F128)]) -> Vec<(usize, Vec<F128>, F128)> {
    use crate::layout::b::DUP_SLOTS;
    let mut out = Vec::with_capacity(terms.len() + 2 * terms.len());
    for (offset, point, coef) in terms {
        let (offset, m) = (*offset, point.len());
        assert!(offset.is_multiple_of(1 << m), "D2: an aligned point term");
        if offset >= DUP_SLOTS << 13 {
            out.push((offset, point.clone(), *coef));
            continue;
        }
        assert!(m <= 13 && offset + (1 << m) <= DUP_SLOTS << 13, "D2: a point term inside one sponge sub-slot");
        if (m.max(9)..13).any(|i| offset >> i & 1 == 0) {
            // no duplicated row in the block
            out.push((offset, point.clone(), *coef));
        } else if m <= 9 {
            out.push((offset - 4096, point.clone(), *coef));
        } else {
            let c = point[9..m].iter().fold(*coef, |a, &x| a * x);
            out.push((offset, point.clone(), *coef));
            for b in [F128::ZERO, F128::ONE] {
                let sel = [&point[..9], &[F128::ONE, F128::ONE, F128::ONE, b][..]].concat();
                out.push((offset >> 13 << 13, sel, c));
            }
        }
    }
    out
}

/// D2: a duplicated ring claim's weight on the duplicated rows, sub-slot by sub-slot: for `k < 225` the block of
/// `2^10` words whose upper half is `Φ(eq(point, k·2^13 + 7680 + i))`, `i < 512`, normalized as [`normalized_block`]
/// does (`(k, first nonzero word, block, hash)`; `None`: all zero). `weights` is `Φ` on `E`'s coordinate basis.
/// `noslot`: [`dup_ring_blocks`] for the slot bundle: sub-slot `o`'s block `Φ_o(eq(a, ·))` on its duplicated rows.
fn dup_slot_blocks(a: &[F128], phis: &[[F128; pcs::open6::DEGREE_E]]) -> Vec<Option<(usize, F128, Vec<F128>, u64)>> {
    assert_eq!(a.len(), 13, "D2: the slot bundle's instance point");
    let eq_lo = primitives::multilinear::eq_table(&a[..9]);
    let rows: F128 = a[9..13].iter().copied().product();
    parallel::map_collect(phis.len(), |k| {
        let weights = &phis[k];
        let mut tab = vec![[F128::ZERO; 256]; 16];
        for (j, t) in tab.iter_mut().enumerate() {
            for b in 1usize..256 {
                t[b] = t[b & (b - 1)] + weights[8 * j + b.trailing_zeros() as usize];
            }
        }
        let phi = |v: F128| {
            let bytes = (u128::from(v.c0) | u128::from(v.c1) << 64).to_le_bytes();
            bytes.iter().zip(&tab).fold(F128::ZERO, |acc, (&b, t)| acc + t[b as usize])
        };
        let mut blk = vec![F128::ZERO; 1024];
        for (d, &e) in blk[512..].iter_mut().zip(&eq_lo) {
            *d = phi(rows * e);
        }
        normalized_block(k, blk)
    })
}

fn dup_ring_blocks(point: &[F128], weights: &[F128; pcs::open6::DEGREE_E]) -> Vec<Option<(usize, F128, Vec<F128>, u64)>> {
    use crate::layout::b::DUP_SLOTS;
    assert_eq!(point.len(), 21, "D2: the sponge ring claim's point");
    // `Φ` byte by byte (it is `F₂`-linear)
    let mut tab = vec![[F128::ZERO; 256]; 16];
    for (j, t) in tab.iter_mut().enumerate() {
        for b in 1usize..256 {
            t[b] = t[b & (b - 1)] + weights[8 * j + b.trailing_zeros() as usize];
        }
    }
    let phi = |v: F128| {
        let bytes = (u128::from(v.c0) | u128::from(v.c1) << 64).to_le_bytes();
        bytes.iter().zip(&tab).fold(F128::ZERO, |a, (&b, t)| a + t[b as usize])
    };
    let eq_lo = primitives::multilinear::eq_table(&point[..9]);
    let eq_slot = primitives::multilinear::eq_table(&point[13..]);
    let rows: F128 = point[9..13].iter().copied().product();
    parallel::map_collect(DUP_SLOTS, |k| {
        let c = rows * eq_slot[k];
        let mut blk = vec![F128::ZERO; 1024];
        for (d, &e) in blk[512..].iter_mut().zip(&eq_lo) {
            *d = phi(c * e);
        }
        normalized_block(k, blk)
    })
}

/// `(lane, hash of N)` to the terms with that key (`mem-reuse`: was `(lane, N)` to its term, with `N` hashed by
/// SipHash on the dispatcher). The hash is only a bucket: a term is found by comparing `N` exactly, so every
/// block finds the same term, and a new `N` is appended in the same order, as before.
type LaneIndex = std::collections::HashMap<(usize, u64), Vec<usize>>;

fn normalized_block(b: usize, mut blk: Vec<F128>) -> Option<(usize, F128, Vec<F128>, u64)> {
    let v0 = *blk.iter().find(|v| !v.is_zero())?;
    let inv8 = primitives::field::F128x8::splat(v0.inv());
    for chunk in blk.as_chunks_mut::<8>().0 {
        *chunk = (primitives::field::F128x8::from_array(chunk) * inv8).to_array();
    }
    let hash = block_hash(&blk);
    Some((b, v0, blk, hash))
}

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
        ("ring", &|c| matches!(c.weight, Weight::Ring { .. } | Weight::RingCoef { .. } | Weight::SlotRing { .. })),
        ("dense", &|c| matches!(c.weight, Weight::Dense { .. } | Weight::Points { .. } | Weight::PointsDense { .. })),
        ("all", &|_| true),
    ];
    for (name, keep) in kinds {
        let mut w = vec![F128::ZERO; 1 << STACK_LOG];
        let scales = batch_scales(claims, lambda0);
        for (c, &scale) in claims.iter().zip(&scales) {
            if keep(c) {
                let (off, mu) = c.weight.block();
                let bw = block_weight_committed(c, scale, maps);
                let base = off << mu;
                for (j, &x) in bw.iter().enumerate() {
                    let i = base + j;
                    w[(i & (ROWS - 1)) * PAD_LANES + (i >> ROW_LOG)] += x;
                }
            }
        }
        let mut d = Dense { f: vec![F128::ZERO; PAD_LANES << ROW_LOG], w, stride: PAD_LANES };
        parallel::chunks_mut(&mut d.f, PAD_LANES, |c, row| {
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
    open_impl(tr, sh, q, c0, claims, check, OpenMode::Raw)
}

/// Fast `P17` Steps 1..15 opening for `SmallCapsFallback` (`VSc6` in `CONV-CROWN-24`): takes the first passing
/// query nonce per level (zero adaptive PoW overhead), records exact `physicalOrder` leaf + trimmed parent queries
/// into `tr.trace` without writing to `tr.body`, and returns `(times, positions)` for `smallcaps::encode_fallback`.
pub fn open_p17_fallback(
    tr: &mut Transcript,
    sh: &fs6::params::Shape,
    q: Vec<F64>,
    c0: Committed,
    claims: &[PClaim],
    check: bool,
) -> (OpenTimes, Vec<Vec<usize>>) {
    let mut positions = Vec::with_capacity(sh.levels.len());
    let times = open_impl(tr, sh, q, c0, claims, check, OpenMode::Fallback(&mut positions));
    (times, positions)
}

/// SmallCaps 3-level `P17_EVERY` opening (`MultiproofCodec.openCompressed`, Strike 2B `EVERY_PAYLOAD_CAP = 83,712`,
/// `L0_LIM = 38,476`, `L1_CUM = 62,312`).
pub fn open_every(
    tr: &mut Transcript,
    sh: &fs6::params::Shape,
    q: Vec<F64>,
    c0: Committed,
    claims: &[PClaim],
    check: bool,
) -> (OpenTimes, Vec<u8>, Vec<Vec<usize>>) {
    open_every_with_ctx(tr, sh, q, c0, claims, check, None, 0)
}

/// SmallCaps 3-level `P17_EVERY` opening conditioned on exact in-flight `SmallCapsDense2` `NonceCode` prefix bits
/// (`coded_bits_fn`) and previous step wire byte length (`prev_pi_len`, `0` on `first`) for joint 16-step `L_infinity`
/// (`max_{1 <= i <= 16} |π_i|`) space-time optimal stopping.
#[allow(clippy::too_many_arguments)]
pub fn open_every_with_ctx(
    tr: &mut Transcript,
    sh: &fs6::params::Shape,
    q: Vec<F64>,
    c0: Committed,
    claims: &[PClaim],
    check: bool,
    coded_bits_fn: Option<&dyn Fn(&[u8]) -> usize>,
    prev_pi_len: usize,
) -> (OpenTimes, Vec<u8>, Vec<Vec<usize>>) {
    let mut payload = Vec::with_capacity(fs6::params::EVERY_PAYLOAD_CAP);
    let mut positions = Vec::with_capacity(sh.levels.len());
    let times = open_impl(
        tr,
        sh,
        q,
        c0,
        claims,
        check,
        OpenMode::Compact(CompactCtx {
            payload: &mut payload,
            cap: fs6::params::EVERY_PAYLOAD_CAP,
            every: true,
            positions: Some(&mut positions),
            h_rem: 0,
            pending_shared: None,
            coded_bits_fn,
            prev_pi_len,
        }),
    );
    (times, payload, positions)
}

enum OpenMode<'a> {
    Raw,
    Fallback(&'a mut Vec<Vec<usize>>),
    Compact(CompactCtx<'a>),
}

struct CompactCtx<'a> {
    payload: &'a mut Vec<u8>,
    cap: usize,
    every: bool,
    positions: Option<&'a mut Vec<Vec<usize>>>,
    /// Remaining raw PoW candidate budget for Step 16 Score-Optimal Recall-HJB (`L0 -> L1 -> L2`).
    h_rem: u64,
    /// Shared 252-bit nibble cursor across `L0 -> L1 -> L2` for `MultiproofCodec.Reader` (`every` feature).
    pending_shared: Option<usize>,
    /// Optional prefix bit-length evaluator over `Transcript::body_bytes()` for `SmallCapsDense2` `every` openings.
    coded_bits_fn: Option<&'a dyn Fn(&[u8]) -> usize>,
    /// Wire byte length `|π_{i-1}|` of the child proof on `step` (`0` on `first`).
    prev_pi_len: usize,
}

#[inline]
fn every_c3c_pi_target() -> usize {
    static TGT: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *TGT.get_or_init(|| {
        std::env::var("LVM6_C3C_PI")
            .ok()
            .and_then(|s| s.trim().parse::<usize>().ok())
            .filter(|&v| (140_000..=fs6::params::EVERY_PACKED_LEN).contains(&v))
            .unwrap_or(fs6::params::EVERY_PI_TARGET)
    })
}

#[inline]
fn every_max_tries_env() -> Option<[usize; 3]> {
    static MAX_TRIES_ENV: std::sync::OnceLock<Option<[usize; 3]>> = std::sync::OnceLock::new();
    *MAX_TRIES_ENV.get_or_init(|| {
        let s = std::env::var("LVM6_EVERY_MAX_TRIES").ok()?;
        let parts: Vec<usize> = s.split(',').filter_map(|p| p.trim().parse().ok()).collect();
        match parts.as_slice() {
            &[n] => Some([n, n, n]),
            &[a, b, c] => Some([a, b, c]),
            _ => None,
        }
    })
}

/// Joint 3-level `(L0, L1, L2)` `L_infinity` Recall-HJB position draw for `P17_EVERY` (`252`-bit `MultiproofCodec`):
/// scans `24,576`-nonce (`3 * 8,192`) `PowTemplate` sub-windows identically on `Local` and `Service`, charging the
/// exact `+4`-byte `NonceCode` Tier-3 jump above `(1 << 21) - 1` (`L0`) and `(1 << 20) - 1` (`L1`, `L2`) while
/// conditioning all three thresholds on the exact `SmallCapsDense2` prefix bit-length emitted so far and `|π_{i-1}|`.
#[allow(clippy::too_many_arguments)]
#[inline]
pub(crate) const fn every_hjb_window_multipliers() -> [u64; 3] {
    [48, 48, 64]
}

#[inline]
pub(crate) const fn every_hjb_ceilings() -> (isize, isize) {
    (44_750, 73_050)
}

fn draw_every_positions(
    tr: &mut Transcript,
    sh: &fs6::params::Shape,
    i: usize,
    l: &fs6::params::Level,
    zeros: usize,
    tail_omit: usize,
    used: usize,
    coded_bits_fn: Option<&dyn Fn(&[u8]) -> usize>,
    prev_pi_len: usize,
) -> Vec<usize> {
    if let Some(tries) = every_max_tries_env() {
        let target = match i {
            0 => fs6::params::EVERY_L0_LIM,
            1 => fs6::params::EVERY_L1_CUM.saturating_sub(used),
            _ => fs6::params::EVERY_L2_CUM.saturating_sub(used),
        };
        return tr
            .draw_positions_adaptive_t(l, query_t(sh, i), zeros, tail_omit, target, tries[i])
            .0;
    }
    const W: u64 = 24_576;
    const K64: u64 = 65_536;
    const BITS: usize = fs6::merkle::LABEL_BITS; // 252
    const TIER1_L0: u64 = (1u64 << 21) - 1;
    const TIER1_L12: u64 = (1u64 << 20) - 1;

    let pi_floor = every_c3c_pi_target();
    let pi_base_tgt = pi_floor.max(prev_pi_len).min(fs6::params::EVERY_PACKED_LEN);
    let prev_lift = pi_base_tgt.saturating_sub(pi_floor) as isize;
    let bits_so_far = coded_bits_fn.map(|f| f(tr.body_bytes()));

    let [m0, m1, m2] = every_hjb_window_multipliers();
    let (ceil_l0, ceil_l1) = every_hjb_ceilings();
    match i {
        0 => {
            let adj: isize = match bits_so_far {
                Some(b) => (((b + 204 + 7) / 8) as isize - 356) / 2 - prev_lift / 3,
                None => -(prev_lift / 3),
            };
            let base_l0 = (fs6::params::EVERY_L0_LIM as isize - adj).clamp(43_000, ceil_l0) as usize;
            let h_max = m0 * K64;
            tr.draw_positions_recall_pen_t(
                l,
                query_t(sh, i),
                zeros,
                tail_omit,
                BITS,
                W,
                h_max,
                base_l0,
                TIER1_L0,
                &|h_rem| {
                    let spent = h_max - h_rem;
                    if spent <= h_max / 3 {
                        base_l0
                    } else if spent <= (2 * h_max) / 3 {
                        base_l0 + 70
                    } else {
                        base_l0 + 150
                    }
                },
            )
            .0
        }
        1 => {
            let adj: isize = match bits_so_far {
                Some(b) => ((b + 118 + 7) / 8) as isize - 356 - (2 * prev_lift) / 3,
                None => -((2 * prev_lift) / 3),
            };
            let base_l1 = (fs6::params::EVERY_L1_CUM as isize - adj).clamp(71_200, ceil_l1) as usize;
            let h_max = m1 * K64;
            let stop_imm = base_l1.saturating_sub(used);
            tr.draw_positions_recall_pen_t(
                l,
                query_t(sh, i),
                zeros,
                tail_omit,
                BITS,
                W,
                h_max,
                stop_imm,
                TIER1_L12,
                &|h_rem| {
                    let spent = h_max - h_rem;
                    let cum: usize = if spent <= h_max / 3 {
                        base_l1
                    } else if spent <= (2 * h_max) / 3 {
                        base_l1 + 55
                    } else {
                        base_l1 + 115
                    };
                    cum.saturating_sub(used)
                },
            )
            .0
        }
        _ => {
            let cur_base = match bits_so_far {
                Some(b) => fs6::params::EVERY_STREAM_OFFSET + (b + 55 + 7) / 8,
                None => fs6::params::EVERY_FRONT_PACKED,
            };
            let h_max = 256 * K64;
            let soft_lim = m2 * K64;
            let stop_imm = pi_base_tgt.saturating_sub(cur_base + used);
            let hard_cap = fs6::params::EVERY_PAYLOAD_CAP
                .saturating_sub(used)
                .min(fs6::params::EVERY_PACKED_LEN.saturating_sub(cur_base + used));
            tr.draw_positions_recall_pen_t(
                l,
                query_t(sh, i),
                zeros,
                tail_omit,
                BITS,
                W,
                h_max,
                stop_imm,
                TIER1_L12,
                &|h_rem| {
                    let spent = h_max - h_rem;
                    if spent <= soft_lim / 3 {
                        pi_base_tgt.saturating_sub(cur_base + used).min(hard_cap)
                    } else if spent <= (2 * soft_lim) / 3 {
                        (pi_base_tgt + 35).saturating_sub(cur_base + used).min(hard_cap)
                    } else if spent <= soft_lim {
                        (pi_base_tgt + 80).saturating_sub(cur_base + used).min(hard_cap)
                    } else {
                        hard_cap
                    }
                },
            )
            .0
        }
    }
}

/// Compact Shape-B opening (`CompactBCodec.openCompressed`): draws positions via Score-Optimal deterministic
/// Recall-HJB (or fixed-budget fallback when `LVM6_C5_POLICY=fixed` / `LVM6_RECALL_HJB=0`) across the 3 WHIR
/// levels so the pruned 224-bit bipartite multiproof payload fits `sizesBC` (`68,196..70,884 B`), and zero-pads
/// the returned payload buffer to the least admissible size (`fs6::params::compact_payload_len`).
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
    let times = open_impl(
        tr,
        sh,
        q,
        c0,
        claims,
        check,
        OpenMode::Compact(CompactCtx {
            payload: &mut payload,
            cap: payload_cap,
            every: false,
            positions: None,
            h_rem: c5_budget_init(),
            pending_shared: None,
            coded_bits_fn: None,
            prev_pi_len: 0,
        }),
    );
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

/// Deterministic Step-16 (`EV544-C5-232221`, `b = 224`) query opening policy (`LVM6_C5_POLICY=hjb|fixed`).
/// Legacy `LVM6_RECALL_HJB=0` also selects `Fixed` when `LVM6_C5_POLICY` is unset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum C5Policy {
    Graded,
    /// Score-optimal deterministic window-counted Recall-HJB (`window = 65,536`, `LVM6_RECALL_H_MAX` default `14_000_000`).
    Hjb,
    /// Fixed-budget fallback (`LVM6_C5_POLICY=fixed` / `LVM6_RECALL_HJB=0`).
    Fixed,
}

#[inline]
pub fn c5_policy() -> C5Policy {
    static POL: std::sync::OnceLock<C5Policy> = std::sync::OnceLock::new();
    *POL.get_or_init(|| {
        if let Ok(v) = std::env::var("LVM6_C5_POLICY") {
            return match v.as_str() {
                "fixed" | "off" | "0" => C5Policy::Fixed,
                "graded" => C5Policy::Graded,
                _ => C5Policy::Hjb,
            };
        }
        if std::env::var("LVM6_RECALL_HJB").ok().as_deref() == Some("0") {
            C5Policy::Fixed
        } else {
            C5Policy::Graded
        }
    })
}

/// Hard total raw-hash budget across Step 16 L0 + L1 + L2 (`LVM6_RECALL_H_MAX`, default `14_000_000`:
/// `~18-25 ms` timed overhead and `< 0.75 s` `--secure` -> total `secure16 ~ 4.9 s << 20 s`).
#[inline]
pub fn recall_h_max() -> u64 {
    static H: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *H.get_or_init(|| {
        std::env::var("LVM6_RECALL_H_MAX")
            .ok()
            .and_then(|s| s.parse::<u64>().ok())
            .filter(|&v| v >= 1_000_000)
            .unwrap_or(14_000_000)
    })
}

#[inline]
fn c5_budget_init() -> u64 {
    match c5_policy() {
        C5Policy::Hjb => recall_h_max(),
        C5Policy::Fixed | C5Policy::Graded => 0,
    }
}

/// Exact discrete PMF of pruned compact batch byte length for one WHIR level.
struct PrunedDist {
    vals: Vec<usize>,
    probs: Vec<f64>,
    min_val: usize,
    worst: usize,
}

/// Exact tree DP for the pruned compact batch size of `q` i.i.d. uniform leaf draws in `0..2^ht`
/// (`lv = 0`, `wire_leaf` bytes per unique leaf, `label_bytes` aligned bytes per unique sibling).
fn exact_pruned_dist(ht: usize, q: usize, wire_leaf: usize, label_bytes: usize) -> PrunedDist {
    let mut step = wire_leaf;
    let mut g = label_bytes;
    while g != 0 {
        let r = step % g;
        step = g;
        g = r;
    }
    let step = step.max(1);
    let max_bytes = q * (wire_leaf + ht * label_bytes);
    let n_slots = max_bytes / step + 1;
    let mut binom = vec![vec![0.0f64; q + 1]; q + 1];
    binom[0][0] = 1.0;
    for m in 1..=q {
        binom[m][0] = binom[m - 1][0] * 0.5;
        for k in 1..=m {
            binom[m][k] = 0.5 * (binom[m - 1][k - 1] + binom[m - 1][k]);
        }
    }
    let mut dp: Vec<Vec<(usize, f64)>> = vec![Vec::new(); q + 1];
    for m in 1..=q {
        dp[m] = vec![(wire_leaf / step, 1.0)];
    }
    let lbl = label_bytes / step;
    let mut acc = vec![0.0f64; n_slots];
    let mut touched: Vec<usize> = Vec::with_capacity(2048);
    for _h in 1..=ht {
        let mut next: Vec<Vec<(usize, f64)>> = vec![Vec::new(); q + 1];
        next[1] = dp[1].iter().map(|&(v, p)| (v + lbl, p)).collect();
        for m in 2..=q {
            touched.clear();
            let mut lo = n_slots;
            let mut hi = 0usize;
            let p_empty = 2.0 * binom[m][0];
            for &(v, p) in &dp[m] {
                let add = p_empty * p;
                if add > 0.0 {
                    let idx = v + lbl;
                    if acc[idx] == 0.0 {
                        touched.push(idx);
                        if idx < lo { lo = idx; }
                        if idx > hi { hi = idx; }
                    }
                    acc[idx] += add;
                }
            }
            for k in 1..=(m / 2) {
                let w = if 2 * k == m { binom[m][k] } else { 2.0 * binom[m][k] };
                for &(vl, pl) in &dp[k] {
                    let wp = w * pl;
                    for &(vr, pr) in &dp[m - k] {
                        let add = wp * pr;
                        if add >= 1e-22 {
                            let idx = vl + vr;
                            if acc[idx] == 0.0 {
                                touched.push(idx);
                                if idx < lo { lo = idx; }
                                if idx > hi { hi = idx; }
                            }
                            acc[idx] += add;
                        }
                    }
                }
            }
            let mut sum = 0.0f64;
            let mut entries: Vec<(usize, f64)> = Vec::with_capacity(touched.len());
            if lo <= hi {
                for idx in lo..=hi {
                    let p = acc[idx];
                    if p != 0.0 {
                        acc[idx] = 0.0;
                        if p >= 1e-16 {
                            sum += p;
                            entries.push((idx, p));
                        }
                    }
                }
            }
            if sum > 0.0 {
                let inv = 1.0 / sum;
                for &mut (_, ref mut p) in &mut entries {
                    *p *= inv;
                }
            }
            next[m] = entries;
        }
        dp = next;
    }
    let entries = std::mem::take(&mut dp[q]);
    let vals: Vec<usize> = entries.iter().map(|&(v, _)| v * step).collect();
    let probs: Vec<f64> = entries.iter().map(|&(_, p)| p).collect();
    let min_val = vals.first().copied().unwrap_or(0);
    let worst = vals.last().copied().unwrap_or(0);
    PrunedDist { vals, probs, min_val, worst }
}

/// Idea 084 Optimal-Stopping-With-Recall 2D HJB policy for Step 16 `PB` (`EV544-C5-232221`, `b = 224` bipartite).
struct RecallPolicy {
    k_bins: usize,
    dh: f64,
    tiers: [usize; 6],
    worst: [usize; 3],
    min_b2: usize,
    t0_stop: Vec<usize>,
    /// Sorted by `b0`: `(b0_bytes, stop_row[0..=k_bins])`.
    t1_stop: Vec<(usize, Vec<usize>)>,
    #[cfg_attr(not(test), allow(dead_code))]
    dp_mean_payload: f64,
}

impl RecallPolicy {
    #[inline]
    fn bin(&self, h_rem: u64) -> usize {
        ((h_rem as f64 / self.dh).round() as usize).min(self.k_bins)
    }

    #[inline]
    fn tier_of(&self, total_payload: usize) -> usize {
        for &t in &self.tiers {
            if total_payload <= t {
                return t;
            }
        }
        self.tiers[5]
    }

    #[inline]
    fn t0_threshold(&self, h_rem: u64) -> usize {
        self.t0_stop[self.bin(h_rem)]
    }

    #[inline]
    fn t1_threshold(&self, b0: usize, h_rem: u64) -> usize {
        if b0 + self.worst[1] + self.worst[2] <= self.tiers[0] {
            return self.worst[1];
        }
        let k = self.bin(h_rem);
        let idx = self.t1_stop.partition_point(|&(v, _)| v < b0);
        if idx < self.t1_stop.len() {
            self.t1_stop[idx].1[k]
        } else {
            self.t1_stop.last().unwrap().1[k]
        }
    }
}

/// Solve the exact Idea 084 Recall-HJB 2D dynamic program for `PB` (`EV544-C5-232221`) in `< 15 ms`.
fn solve_recall_hjb(h_max: u64, k_bins: usize) -> RecallPolicy {
    let pb = &fs6::params::PB;
    let dists = [
        exact_pruned_dist(pb.levels[0].path(), pb.levels[0].queries, pb.levels[0].leaf_bytes - fs6::params::PB_L0_OMIT, 28),
        exact_pruned_dist(pb.levels[1].path(), pb.levels[1].queries, pb.levels[1].leaf_bytes, 28),
        exact_pruned_dist(pb.levels[2].path(), pb.levels[2].queries, pb.levels[2].leaf_bytes - 16, 28),
    ];
    solve_recall_hjb_with_dists(&dists, h_max, k_bins)
}

fn solve_recall_hjb_with_dists(dists: &[PrunedDist; 3], h_max: u64, k_bins: usize) -> RecallPolicy {
    let worst = [dists[0].worst, dists[1].worst, dists[2].worst];
    let cap = worst[0] + worst[1] + worst[2];
    debug_assert_eq!(cap, fs6::params::PB_COMPACT_PAYLOAD);
    let cuts = fs6::params::PB_COMPACT_CUTS;
    let mut tiers = [0usize; 6];
    for i in 0..6 {
        tiers[i] = cap - cuts[5 - i];
    }
    let h_q = [
        (u64::MAX as f64 + 1.0) / (fs6::params::PB_POW.query[0] as f64),
        (u64::MAX as f64 + 1.0) / (fs6::params::PB_POW.query[1] as f64),
        (u64::MAX as f64 + 1.0) / (fs6::params::PB_POW.query[2] as f64),
    ];
    let dh = (h_max as f64) / (k_bins as f64);
    let stride = k_bins + 1;

    // Exact closed-form Level 2 value function V2(u01, k).
    let u01_base = tiers[0].saturating_sub(worst[2]);
    let u01_max = worst[0] + worst[1];
    let u01_span = u01_max - u01_base + 1;
    let mut v2_flat = vec![0.0f64; u01_span * stride];
    let d2 = &dists[2];
    for off in 0..u01_span {
        let u01 = u01_base + off;
        let mut p_tier = [0.0f64; 5];
        for m in 0..5 {
            let lim = tiers[m].saturating_sub(u01);
            let mut cdf = 0.0;
            for (j, &v) in d2.vals.iter().enumerate() {
                if v <= lim {
                    cdf += d2.probs[j];
                } else {
                    break;
                }
            }
            p_tier[m] = cdf.min(1.0);
        }
        let row = &mut v2_flat[off * stride..(off + 1) * stride];
        for k in 0..=k_bins {
            let lam = (k as f64 * dh) / h_q[2];
            let e_lam = (-lam).exp();
            let mut val = tiers[0] as f64;
            for m in 0..5 {
                let p = p_tier[m];
                let p_miss = (-p * lam).exp() - p * e_lam;
                val += ((tiers[m + 1] - tiers[m]) as f64) * p_miss;
            }
            row[k] = val;
        }
    }
    let v2_at = |u01: usize, k: usize| -> f64 {
        if u01 <= u01_base {
            tiers[0] as f64
        } else {
            v2_flat[(u01 - u01_base) * stride + k]
        }
    };

    let build_step_trans = |d: &PrunedDist, h_mean: f64| -> (Vec<f64>, Vec<f64>) {
        let lam = dh / h_mean;
        let mut q_stay = vec![0.0f64; d.vals.len()];
        let mut p_min = vec![0.0f64; d.vals.len()];
        let mut f_prev = 0.0f64;
        for i in 0..d.vals.len() {
            let f_cur = (f_prev + d.probs[i]).min(1.0);
            let e_prev = (-lam * f_prev).exp();
            let e_cur = (-lam * f_cur).exp();
            q_stay[i] = e_prev;
            p_min[i] = e_prev - e_cur;
            f_prev = f_cur;
        }
        (q_stay, p_min)
    };

    // Level 1 backward induction: V1_entry(b0, k) and T1_stop(b0, k).
    let n0 = dists[0].vals.len();
    let n1 = dists[1].vals.len();
    let (q_stay1, p_min1) = build_step_trans(&dists[1], h_q[1]);
    let r1 = (-dh / h_q[1]).exp();
    let one_m_r1 = 1.0 - r1;
    let mut v1_entry = vec![0.0f64; n0 * stride];
    let mut t1_stop = Vec::with_capacity(n0);

    for (i0, &b0) in dists[0].vals.iter().enumerate() {
        let mut w_prev = vec![0.0f64; n1];
        let mut w_cur = vec![0.0f64; n1];
        let mut stop_row = vec![0usize; stride];

        for (i1, &b1) in dists[1].vals.iter().enumerate() {
            w_prev[i1] = v2_at(b0 + b1, 0);
        }
        stop_row[0] = worst[1];
        let mut e_entry0 = 0.0;
        for i1 in 0..n1 {
            e_entry0 += dists[1].probs[i1] * w_prev[i1];
        }
        v1_entry[i0 * stride] = e_entry0;

        for k in 1..=k_bins {
            let mut pref = 0.0;
            let mut e_w_curr = 0.0;
            let mut e_w_prev = 0.0;
            let mut max_stop = 0usize;
            for i1 in 0..n1 {
                let cont_val = q_stay1[i1] * w_prev[i1] + pref;
                let stop_val = v2_at(b0 + dists[1].vals[i1], k);
                pref += p_min1[i1] * w_prev[i1];
                if stop_val <= cont_val + 1e-12 {
                    w_cur[i1] = stop_val;
                    max_stop = dists[1].vals[i1];
                } else {
                    w_cur[i1] = cont_val;
                }
                e_w_curr += dists[1].probs[i1] * w_cur[i1];
                e_w_prev += dists[1].probs[i1] * w_prev[i1];
            }
            stop_row[k] = max_stop;
            v1_entry[i0 * stride + k] =
                r1 * v1_entry[i0 * stride + k - 1] + one_m_r1 * (0.5 * (e_w_curr + e_w_prev));
            std::mem::swap(&mut w_prev, &mut w_cur);
        }
        t1_stop.push((b0, stop_row));
    }

    // Level 0 backward induction: W0(best_b0, k) and T0_stop(k).
    let (q_stay0, p_min0) = build_step_trans(&dists[0], h_q[0]);
    let r0 = (-dh / h_q[0]).exp();
    let one_m_r0 = 1.0 - r0;
    let mut w0_prev = vec![0.0f64; n0];
    let mut w0_cur = vec![0.0f64; n0];
    let mut t0_stop = vec![0usize; stride];

    for i0 in 0..n0 {
        w0_prev[i0] = v1_entry[i0 * stride];
    }
    t0_stop[0] = worst[0];
    let mut v0_entry = vec![0.0f64; stride];
    let mut e0 = 0.0;
    for i0 in 0..n0 {
        e0 += dists[0].probs[i0] * w0_prev[i0];
    }
    v0_entry[0] = e0;

    for k in 1..=k_bins {
        let mut pref = 0.0;
        let mut e_w_curr = 0.0;
        let mut e_w_prev = 0.0;
        let mut max_stop = 0usize;
        for i0 in 0..n0 {
            let cont_val = q_stay0[i0] * w0_prev[i0] + pref;
            let stop_val = v1_entry[i0 * stride + k];
            pref += p_min0[i0] * w0_prev[i0];
            if stop_val <= cont_val + 1e-12 {
                w0_cur[i0] = stop_val;
                max_stop = dists[0].vals[i0];
            } else {
                w0_cur[i0] = cont_val;
            }
            e_w_curr += dists[0].probs[i0] * w0_cur[i0];
            e_w_prev += dists[0].probs[i0] * w0_prev[i0];
        }
        t0_stop[k] = max_stop;
        v0_entry[k] = r0 * v0_entry[k - 1] + one_m_r0 * (0.5 * (e_w_curr + e_w_prev));
        std::mem::swap(&mut w0_prev, &mut w0_cur);
    }

    RecallPolicy {
        k_bins,
        dh,
        tiers,
        worst,
        min_b2: dists[2].min_val,
        t0_stop,
        t1_stop,
        dp_mean_payload: v0_entry[k_bins],
    }
}

fn recall_policy() -> &'static RecallPolicy {
    static POL: std::sync::OnceLock<RecallPolicy> = std::sync::OnceLock::new();
    POL.get_or_init(|| solve_recall_hjb(recall_h_max(), 320))
}

/// Pre-solve the static Step-16 Recall-HJB policy before `ready` (untimed, zero input dependency)
/// so its initialization stays 100% off the timed Step-16 critical path.
pub fn prewarm_recall_policy() {
    if matches!(c5_policy(), C5Policy::Hjb) {
        let _ = recall_policy();
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum C5MtMode {
    /// Fixed-budget fallback default (`LVM6_C5_MT_MODE=fast`, used when `LVM6_C5_POLICY=fixed`).
    Fast,
    /// Slightly tighter fixed-budget fallback (`LVM6_C5_MT_MODE=med`).
    Med,
    /// Size-focused fixed-budget fallback (`LVM6_C5_MT_MODE=tight`).
    Tight,
    /// Single-try baseline (`LVM6_C5_MT_MODE=onetry`).
    OneTry,
}

fn c5_mt_mode() -> C5MtMode {
    static MODE: std::sync::OnceLock<C5MtMode> = std::sync::OnceLock::new();
    *MODE.get_or_init(|| match std::env::var("LVM6_C5_MT_MODE").ok().as_deref() {
        Some("med") => C5MtMode::Med,
        Some("tight") => C5MtMode::Tight,
        Some("onetry") | Some("0") => C5MtMode::OneTry,
        _ => C5MtMode::Fast,
    })
}

/// Fixed-budget fallback `(target_bytes, max_tries)` for `EV544-C5-232221` (`LVM6_C5_POLICY=fixed`):
/// `ht=[23,22,21]`, `q=[31,22,17]`, wire leaves `[432,256,240] B`, 224-bit 28 B aligned siblings,
/// worst-case sum `29,044 + 16,384 + 12,116 = 57,544 B == PB_COMPACT_PAYLOAD` (0% overflow),
/// `cuts=[0, 2128, 2268, 2408, 2548, 2688]` -> wire tiers `[70884, 68756, 68616, 68476, 68336, 68196] B`.
fn compact_level_budget_mode(i: usize, n_levels: usize, rem: usize, mode: C5MtMode) -> (usize, usize) {
    debug_assert_eq!(n_levels, 3);
    const CAP: usize = fs6::params::PB_COMPACT_PAYLOAD; // 57,544 B
    const L2_WORST: usize = 12_116;
    let (l0_t, l0_m, l1_u2_lo, l1_u2_mid, l1_floor, l1_ceil, l1_m, l2_tight, l2_mid, l2_loose, l2_m): (
        usize, usize, usize, usize, usize, usize, usize, usize, usize, usize, usize,
    ) = match mode {
        C5MtMode::Fast => (28_100, 3, 43_620, 43_760, 15_520, 15_960, 4, 11_480, 11_420, 11_320, 32),
        C5MtMode::Med => (28_040, 4, 43_560, 43_700, 15_460, 15_920, 6, 11_450, 11_390, 11_300, 48),
        C5MtMode::Tight => (27_860, 32, 43_420, 43_560, 15_320, 15_800, 32, 11_350, 11_300, 11_240, 96),
        C5MtMode::OneTry => (29_044, 1, 45_428, 45_428, 16_384, 16_384, 1, 12_116, 12_116, 12_116, 1),
    };
    match i {
        0 => (l0_t.min(rem), l0_m),
        1 => {
            let safe_ceil = if rem > L2_WORST { rem - L2_WORST } else { rem };
            let u0 = CAP.saturating_sub(rem);
            for u2_tgt in [l1_u2_lo, l1_u2_mid, l1_u2_mid + 140, l1_u2_mid + 280] {
                if let Some(t1) = u2_tgt.checked_sub(u0) {
                    if t1 >= l1_floor {
                        return (t1.min(l1_ceil).min(safe_ceil), l1_m);
                    }
                }
            }
            (l1_ceil.min(safe_ceil), l1_m)
        }
        _ => {
            for (cut, thr) in [
                (2_688usize, l2_tight),
                (2_548, l2_tight),
                (2_408, l2_mid),
                (2_268, l2_mid),
                (2_128, l2_loose),
            ] {
                if rem >= cut + thr {
                    return (rem - cut, l2_m);
                }
            }
            (rem, l2_m)
        }
    }
}

fn compact_level_budget(i: usize, n_levels: usize, rem: usize) -> (usize, usize) {
    compact_level_budget_mode(i, n_levels, rem, c5_mt_mode())
}

fn open_impl(
    tr: &mut Transcript,
    sh: &fs6::params::Shape,
    mut q: Vec<F64>,
    c0: Committed,
    claims: &[PClaim],
    check: bool,
    mut mode: OpenMode<'_>,
) -> OpenTimes {
    let o = tr.oracle();
    let mut times = OpenTimes::default();
    let t = std::time::Instant::now();
    assert!(claim_count(claims) <= sh.j0, "more than J₀ stack claims");
    assert!(!fs6::params::B_FRAC || *sh != fs6::params::PB || matches!(mode, OpenMode::Compact(_)), "B_FRAC: shape B opens compact");
    let frob6 = fs6::params::B_FROB6 && *sh == fs6::params::PB;
    if !frob6 {
        tr.bind();
    }
    let (maps, lambda0) = if frob6 {
        // RF6 (`ringPartB = [.G gRing]`): `λ₀` alone, no bind (the bus's last `G(1)` left the buffer empty) and no ring
        // map: the bundle claim carries its 64 coefficients (`Weight::RingCoef`), and no slice claim is left
        assert!(tr.pending() == 0 && tr.in_group(), "RF6: the batch group follows the bus's last challenge");
        assert!(!claims.iter().any(|c| matches!(c.weight, Weight::Ring { .. })), "RF6: no slice claim");
        let l0 = f_of(ground_pb(tr, sh, fs6::params::PbGroup::Batch, sh.grind_batch));
        let none = RingMap { f: [F128::ZERO; 8], g: [F128::ZERO; 8] };
        ([none, none], l0)
    } else if *sh == fs6::params::PB {
        // CONV-CROWN-24 Shape B (`ringPartB`): 17 draws = 1 sponge ring-switch map (`map = 1`) + `λ₀`.
        let mut v = vec![ground_pb(tr, sh, fs6::params::PbGroup::Batch, sh.grind_batch)];
        v.extend(tr.draws(16));
        let v: Vec<F128> = v.into_iter().map(|x| F128::new(x[0], x[1])).collect();
        let m = RingMap::from_draws(&v[0..16]);
        ([m, m], v[16])
    } else {
        let mut v = vec![ground_pb(tr, sh, fs6::params::PbGroup::Batch, sh.grind_batch)];
        v.extend(tr.draws(32));
        let v: Vec<F128> = v.into_iter().map(|x| F128::new(x[0], x[1])).collect();
        ([RingMap::from_draws(&v[0..16]), RingMap::from_draws(&v[16..32])], v[32])
    };
    if std::env::var("LVM6_OPEN").is_ok_and(|v| v == "cmp") {
        dev_compare(&q, claims, lambda0, &maps);
    }
    let l0_m = sh.levels[0].log_msg_cols as usize;
    let t_terms = std::time::Instant::now();
    let mut t6 = terms6_for(l0_m, sh.lanes, claims, lambda0, &maps);
    if std::env::var_os("LVM6_R5_LAPS").is_some() {
        eprintln!("r5 batch terms {:.6} s: points {} lanes {} rings {}", t_terms.elapsed().as_secs_f64(), t6.points.len(), t6.lanes.len(), t6.rings.len()); // dev (R5)
    }
    if check && *sh == fs6::params::PB && !fs6::params::B_SWAP {
        dev_check_terms_b(&t6, claims, lambda0, &maps);
    }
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
    if std::env::var_os("LVM6_R5_LAPS").is_some() {
        eprintln!("r5 batch total {:.6} s", times.batch); // dev (R5)
    }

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
            if *sh == fs6::params::PB || *sh == fs6::params::P17_EVERY {
                tr.bind();
            }
            match mode {
                OpenMode::Compact(ref mut ctx) => {
                    let used = ctx.payload.len();
                    let rem = ctx.cap.saturating_sub(used);
                    let zeros = 0usize;
                    let tail_omit = 16usize;
                    let pos = if ctx.every {
                        draw_every_positions(
                            tr,
                            sh,
                            i,
                            l,
                            zeros,
                            tail_omit,
                            used,
                            ctx.coded_bits_fn,
                            ctx.prev_pi_len,
                        )
                    } else if *sh == fs6::params::PB {
                        match c5_policy() {
                        C5Policy::Graded => {
                            tr.draw_graded_positions(l, query_t(sh, i).expect("graded PoW threshold"),
                                                     i, l.leaf_bytes - zeros - tail_omit, used).0
                        }
                            C5Policy::Hjb => {
                                let pol = recall_policy();
                                let best_possible_tier = pol.tier_of(used + pol.min_b2);
                                let stop_imm = best_possible_tier.saturating_sub(used);
                                let (pos, _sz, spent) = tr.draw_positions_recall_t(
                                    l,
                                    query_t(sh, i),
                                    zeros,
                                    tail_omit,
                                    224,
                                    fs6::transcript::window(l.grind_query),
                                    ctx.h_rem,
                                    stop_imm,
                                    &|_| stop_imm,
                                );
                                ctx.h_rem = ctx.h_rem.saturating_sub(spent);
                                pos
                            }
                            C5Policy::Fixed => {
                                let (target, max_tries) = compact_level_budget(i, n_levels, rem);
                                let (pos, _sz) = tr.draw_positions_adaptive_t_bits(
                                    l,
                                    query_t(sh, i),
                                    zeros,
                                    tail_omit,
                                    224,
                                    target,
                                    max_tries,
                                );
                                pos
                            }
                        }
                    } else {
                        let (target, max_tries) = compact_level_budget(i, n_levels, rem);
                        let (pos, _sz) = tr.draw_positions_adaptive_t_bits(
                            l,
                            query_t(sh, i),
                            zeros,
                            tail_omit,
                            224,
                            target,
                            max_tries,
                        );
                        pos
                    };
                    open_level_compact(
                        tr,
                        &cur,
                        if i == 0 { &l0_stack } else { &[] },
                        &pos,
                        zeros,
                        tail_omit,
                        ctx.payload,
                        &mut ctx.pending_shared,
                    );
                    if let Some(ref mut ps_out) = ctx.positions {
                        ps_out.push(pos);
                    }
                }
                OpenMode::Fallback(ref mut ps_out) => {
                    let pos = draw_positions(tr, l);
                    open_level_physical(tr, &cur, if i == 0 { &l0_stack } else { &[] }, &pos);
                    ps_out.push(pos);
                }
                OpenMode::Raw => {
                    let pos = draw_positions(tr, l);
                    open_level(tr, &cur, if i == 0 { &l0_stack } else { &[] }, &pos);
                }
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
                assert_eq!(claim, dot_e(&fv, &wv), "the tail keeps the claim");
            }
            times.levels.push(t.elapsed().as_secs_f64());
            break;
        }
        let high = f.split_off(1 << mu);
        let next_mode = match mode {
            OpenMode::Raw => fs6::merkle::MerkleMode::Full,
            OpenMode::Fallback(_) => fs6::merkle::MerkleMode::Trim228,
            OpenMode::Compact(ref ctx) => {
                if ctx.every {
                    fs6::merkle::MerkleMode::Trim228
                } else {
                    fs6::merkle::MerkleMode::Graded(i+1)
                }
            }
        };
        let next = commit_e(o, sh, i + 1, &f, next_mode);
        lap("commit", &mut laps);
        tr.absorb_e(&high.iter().copied().map(fs_f).collect::<Vec<_>>());
        if *sh == fs6::params::P17_EVERY {
            tr.bind();
        }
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
        let (pos, lambda) = match mode {
            OpenMode::Compact(ref mut ctx) => {
                let used = ctx.payload.len();
                let rem = ctx.cap.saturating_sub(used);
                // Mask24/Mask27: level 0's wire row is its whole 192B/216B leaf (before it, the 256B leaf less zero word 0)
                let zeros = if ctx.every && i == 0 && !fs6::params::MASK24 && !fs6::params::MASK27 {
                    8usize
                } else {
                    0usize
                };
                let tail_omit = if !ctx.every && i == 0 { fs6::params::PB_L0_OMIT } else { 0 };
                let pos = if ctx.every {
                    draw_every_positions(
                        tr,
                        sh,
                        i,
                        l,
                        zeros,
                        tail_omit,
                        used,
                        ctx.coded_bits_fn,
                        ctx.prev_pi_len,
                    )
                } else if *sh == fs6::params::PB {
                    match c5_policy() {
                        C5Policy::Graded => {
                            tr.draw_graded_positions(l, query_t(sh, i).expect("graded PoW threshold"),
                                                     i, l.leaf_bytes - zeros - tail_omit, used).0
                        }
                        C5Policy::Hjb => {
                            let pol = recall_policy();
                            let w = fs6::transcript::window(l.grind_query);
                            let (pos, _sz, spent) = if i == 0 {
                                let stop_imm = pol.tiers[0].saturating_sub(pol.worst[1] + pol.worst[2]);
                                tr.draw_positions_recall_t(
                                    l,
                                    query_t(sh, i),
                                    zeros,
                                    tail_omit,
                                    224,
                                    w,
                                    ctx.h_rem,
                                    stop_imm,
                                    &|h_rem| pol.t0_threshold(h_rem),
                                )
                            } else {
                                let stop_imm = pol.tiers[0].saturating_sub(used + pol.worst[2]);
                                tr.draw_positions_recall_t(
                                    l,
                                    query_t(sh, i),
                                    zeros,
                                    tail_omit,
                                    224,
                                    w,
                                    ctx.h_rem,
                                    stop_imm,
                                    &|h_rem| pol.t1_threshold(used, h_rem),
                                )
                            };
                            ctx.h_rem = ctx.h_rem.saturating_sub(spent);
                            pos
                        }
                        C5Policy::Fixed => {
                            let (target, max_tries) = compact_level_budget(i, n_levels, rem);
                            let (pos, _sz) = tr.draw_positions_adaptive_t_bits(
                                l,
                                query_t(sh, i),
                                zeros,
                                tail_omit,
                                224,
                                target,
                                max_tries,
                            );
                            pos
                        }
                    }
                } else {
                    let (target, max_tries) = compact_level_budget(i, n_levels, rem);
                    let (pos, _sz) = tr.draw_positions_adaptive_t_bits(
                        l,
                        query_t(sh, i),
                        zeros,
                        tail_omit,
                        224,
                        target,
                        max_tries,
                    );
                    pos
                };
                let lambda = f_of(tr.draw());
                open_level_compact(
                    tr,
                    &cur,
                    if i == 0 { &l0_stack } else { &[] },
                    &pos,
                    zeros,
                    tail_omit,
                    ctx.payload,
                    &mut ctx.pending_shared,
                );
                if let Some(ref mut ps_out) = ctx.positions {
                    ps_out.push(pos.clone());
                }
                (pos, lambda)
            }
            OpenMode::Fallback(ref mut ps_out) => {
                let pos = draw_positions(tr, l);
                let lambda = f_of(tr.draw());
                open_level_physical(tr, &cur, if i == 0 { &l0_stack } else { &[] }, &pos);
                ps_out.push(pos.clone());
                (pos, lambda)
            }
            OpenMode::Raw => {
                let pos = draw_positions(tr, l);
                let lambda = f_of(tr.draw());
                open_level(tr, &cur, if i == 0 { &l0_stack } else { &[] }, &pos);
                (pos, lambda)
            }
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
            let nb = novel_basis(&Subspace::new(mu).at(verifier::K(verifier::subdomain::point(pos[0] as u64))), 1 << mu);
            assert!(one.iter().zip(&nb).all(|(&a, &b)| a == F128::new(b.0, 0)), "level {i}: induce = the novel basis");
        }
        // L11a B_OOD2: `λ·eq(z) + λ²·eq(z') + λ³·(queries)`: the second OOD claim takes `λ²` and the query batch `λ³`
        if let Some((eqz2, y2)) = &ood2 {
            let l3 = l2 * lambda;
            let query_sum = l3 * dot_e(&f, &basis);
            if *sh == fs6::params::PB {
                tr.absorb_e(&[fs_f(query_sum)]);
            }
            if check {
                claim += lambda * y + l2 * *y2 + query_sum;
            }
            glue_2ood(&mut w, &eqz, eqz2, &basis, lambda, l2, l3, use_pack13_glue());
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
    let mut d = Dense { f: vec![F128::ZERO; PAD_LANES << m], w, stride: PAD_LANES };
    parallel::chunks_mut(&mut d.f, PAD_LANES, |c, row| {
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
            if *sh == fs6::params::PB || *sh == fs6::params::P17_EVERY {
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
                assert_eq!(claim, dot_e(&fv, &wv), "the tail keeps the claim");
            }
            times.levels.push(t.elapsed().as_secs_f64());
            break;
        }
        let high = d.f.split_off(1 << mu);
        let next = commit_e(o, sh, i + 1, &d.f, fs6::merkle::MerkleMode::Full);
        tr.absorb_e(&high.iter().copied().map(fs_f).collect::<Vec<_>>());
        if *sh == fs6::params::P17_EVERY {
            tr.bind();
        }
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
            let basis = novel_basis(&sub.at(K(p as u64)), 1 << mu);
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

/// Hoisted toggle (`LVM6_PACK13_GLUE=1|0`, fallback `LVM6_PACK13_GLUE2`, default `1`) for Idea 078 C3:
/// 8-wide 3-way `F128x8::mul_unreduced` XOR fusion in 2-OOD `glue` (`24x` fewer `GF(2^128)` reductions).
#[inline]
fn use_pack13_glue() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| {
        if let Some(v) = std::env::var_os("LVM6_PACK13_GLUE") {
            v != "0"
        } else if let Some(v) = std::env::var_os("LVM6_PACK13_GLUE2") {
            v != "0"
        } else {
            true
        }
    })
}

/// Accumulate `w[k] += lambda * eqz[k] + l2 * eqz2[k] + l3 * basis[k]` in parallel.
fn glue_2ood(
    w: &mut [F128],
    eqz: &[F128],
    eqz2: &[F128],
    basis: &[F128],
    lambda: F128,
    l2: F128,
    l3: F128,
    pack13: bool,
) {
    assert_eq!(w.len(), eqz.len());
    assert_eq!(w.len(), eqz2.len());
    assert_eq!(w.len(), basis.len());
    if pack13 {
        let lv = primitives::field::F128x8::splat(lambda);
        let l2v = primitives::field::F128x8::splat(l2);
        let l3v = primitives::field::F128x8::splat(l3);
        parallel::chunks_mut(w, 1 << 12, |c, out| {
            let base = c << 12;
            let len = out.len();
            let (oc, or) = out.as_chunks_mut::<8>();
            let (e1c, e1r) = eqz[base..base + len].as_chunks::<8>();
            let (e2c, e2r) = eqz2[base..base + len].as_chunks::<8>();
            let (bc, br) = basis[base..base + len].as_chunks::<8>();
            for (((o, e1), e2), b) in oc.iter_mut().zip(e1c).zip(e2c).zip(bc) {
                let add = (lv.mul_unreduced(primitives::field::F128x8::from_array(e1))
                    ^ l2v.mul_unreduced(primitives::field::F128x8::from_array(e2))
                    ^ l3v.mul_unreduced(primitives::field::F128x8::from_array(b)))
                .reduce_lanes();
                (primitives::field::F128x8::from_array(o) + add).store_into(o);
            }
            for (((o, &e1), &e2), &b) in or.iter_mut().zip(e1r).zip(e2r).zip(br) {
                *o += lambda * e1 + l2 * e2 + l3 * b;
            }
        });
    } else {
        parallel::chunks_mut(w, 1 << 12, |c, out| {
            let base = c << 12;
            for (k, o) in out.iter_mut().enumerate() {
                *o += lambda * eqz[base + k] + l2 * eqz2[base + k] + l3 * basis[base + k];
            }
        });
    }
}

#[cfg(test)]
mod ev544_c5_budget_tests {
    use super::*;

    #[test]
    fn pack13_glue_2ood_matches_scalar() {
        let mut seed = 0x078C_3333_9999_1234u64;
        let mut next = || {
            seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        };
        let mut f = || F128::new(next(), next());
        for &len in &[0usize, 1, 7, 8, 9, 15, 16, 4096, 4103, 8192] {
            let init: Vec<F128> = (0..len).map(|_| f()).collect();
            let eqz: Vec<F128> = (0..len).map(|_| f()).collect();
            let eqz2: Vec<F128> = (0..len).map(|_| f()).collect();
            let basis: Vec<F128> = (0..len).map(|_| f()).collect();
            let lambda = f();
            let l2 = lambda * lambda;
            let l3 = l2 * lambda;
            let mut w_base = init.clone();
            let mut w_fast = init;
            glue_2ood(&mut w_base, &eqz, &eqz2, &basis, lambda, l2, l3, false);
            glue_2ood(&mut w_fast, &eqz, &eqz2, &basis, lambda, l2, l3, true);
            assert_eq!(w_fast, w_base, "2-OOD glue mismatch len={len}");
        }
    }

    #[cfg(not(feature = "every"))]
    #[test]
    fn compact_level_budget_respects_cap_and_merkle_skip_keeps_8way_avx512() {
        let cap = fs6::params::PB_COMPACT_PAYLOAD;
        assert_eq!(cap, 57_544);
        for mode in [C5MtMode::Fast, C5MtMode::Med, C5MtMode::Tight, C5MtMode::OneTry] {
            let (t0, m0) = compact_level_budget_mode(0, 3, cap, mode);
            let (t1, m1) = compact_level_budget_mode(1, 3, cap - t0, mode);
            let (t2, m2) = compact_level_budget_mode(2, 3, cap - t0 - t1, mode);
            assert!(t0 + t1 + t2 <= cap, "C5 budget overflow ({mode:?}): {t0}+{t1}+{t2} > {cap}");
            assert!(m0 <= 48 && m1 <= 48 && m2 <= 96, "max_tries must fit nonce bit widths");
            // Sweep realistic L0/L1 outcomes to verify monotonicity and zero cap overflow.
            for u0 in [27_644usize, 28_100, 28_484, 29_044] {
                let (b1, _) = compact_level_budget_mode(1, 3, cap - u0, mode);
                assert!(u0 + b1 + 12_116 <= cap, "L1 target leaves < L2_WORST ({mode:?}, u0={u0}, b1={b1})");
                for u1 in [15_264usize, 15_800, 16_384] {
                    let rem2 = cap - u0 - u1;
                    let (b2, _) = compact_level_budget_mode(2, 3, rem2, mode);
                    assert!(b2 <= rem2, "L2 target exceeds rem2 ({mode:?})");
                }
            }
        }
        let o = fs6::oracle::Local::keyed(&[0u8; 32]);
        // Verify EV544-C5-232221 (`ht=[23, 22, 21]`, `leaf_bytes=[480, 256, 256]`) uses skip=[6, 7, 5].
        assert_eq!(merkle_skip(&o, &fs6::params::PB.levels[0]), 6);
        assert_eq!(merkle_skip(&o, &fs6::params::PB.levels[1]), 7);
        assert_eq!(merkle_skip(&o, &fs6::params::PB.levels[2]), 5);
        // Verify stage2A P17_EVERY (`ht=[20, 18, 17]`) uses skip=[6, 5, 5].
        assert_eq!(merkle_skip(&o, &fs6::params::P17_EVERY.levels[0]), 6);
        assert_eq!(merkle_skip(&o, &fs6::params::P17_EVERY.levels[1]), 5);
        assert_eq!(merkle_skip(&o, &fs6::params::P17_EVERY.levels[2]), 5);
    }

    #[cfg(not(feature = "every"))]
    #[test]
    fn recall_hjb_score_optimal_mc_10k_verified() {
        let sf = fs6::params::PB_COMPACT_SHORT_FRONT;
        let pb = &fs6::params::PB;
        let dists = [
            exact_pruned_dist(pb.levels[0].path(), pb.levels[0].queries, pb.levels[0].leaf_bytes - fs6::params::PB_L0_OMIT, 28),
            exact_pruned_dist(pb.levels[1].path(), pb.levels[1].queries, pb.levels[1].leaf_bytes, 28),
            exact_pruned_dist(pb.levels[2].path(), pb.levels[2].queries, pb.levels[2].leaf_bytes - 16, 28),
        ];
        assert_eq!([dists[0].worst, dists[1].worst, dists[2].worst], [29_044, 16_384, 12_116]);
        assert_eq!(dists[0].worst + dists[1].worst + dists[2].worst, fs6::params::PB_COMPACT_PAYLOAD);
        let cdfs: [Vec<f64>; 3] = std::array::from_fn(|ell| {
            let mut c = Vec::with_capacity(dists[ell].probs.len());
            let mut s = 0.0;
            for &p in &dists[ell].probs {
                s += p;
                c.push(s);
            }
            *c.last_mut().unwrap() = 1.0;
            c
        });
        let h_q = [
            (u64::MAX as f64 + 1.0) / (fs6::params::PB_POW.query[0] as f64),
            (u64::MAX as f64 + 1.0) / (fs6::params::PB_POW.query[1] as f64),
            (u64::MAX as f64 + 1.0) / (fs6::params::PB_POW.query[2] as f64),
        ];

        for h_max in [10_000_000u64, 14_000_000u64, 18_000_000u64, 24_000_000u64, 30_000_000u64] {
            let pol = solve_recall_hjb_with_dists(&dists, h_max, 320);
            assert_eq!(pol.worst, [29_044, 16_384, 12_116]);
            assert_eq!(pol.tiers, [54_856, 54_996, 55_136, 55_276, 55_416, 57_544]);
            let dp_total = sf as f64 + pol.dp_mean_payload;

            let mut rng = 0x2322_2100_5EED_1234u64 ^ h_max;
            let mut next_u01 = || -> f64 {
                rng = rng.wrapping_add(0x9E37_79B9_7F4A_7C15);
                let mut z = rng;
                z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                z ^= z >> 31;
                ((z >> 11) as f64 + 0.5) * (1.0 / ((1u64 << 53) as f64))
            };
            let trials = 10_000usize;
            let mut bucket_counts = [0usize; 6];
            let mut sum_total = 0u64;
            let mut max_hashes = 0u64;
            let mut sum_hashes = 0u64;
            let mut all_hashes = Vec::with_capacity(trials);
            let w = 65_536u64;
            let mut run_level = |ell: usize, h_rem_start: u64, stop_imm: usize, thresh: &dyn Fn(u64) -> usize| -> (usize, u64) {
                let mut h_spent = 0u64;
                let mut best = usize::MAX;
                let mut next_hit = ((-next_u01().ln()) * h_q[ell]).ceil() as u64;
                loop {
                    h_spent += w;
                    let h_rem = h_rem_start.saturating_sub(h_spent);
                    while next_hit < h_spent {
                        let u = next_u01();
                        let idx = cdfs[ell].partition_point(|&c| c < u).min(dists[ell].vals.len() - 1);
                        let v = dists[ell].vals[idx];
                        if v < best {
                            best = v;
                        }
                        if stop_imm > 0 && best <= stop_imm {
                            return (best, h_spent);
                        }
                        next_hit += ((-next_u01().ln()) * h_q[ell]).ceil().max(1.0) as u64;
                    }
                    if best != usize::MAX && (h_rem == 0 || best <= thresh(h_rem)) {
                        return (best, h_spent);
                    }
                }
            };
            for _ in 0..trials {
                let mut h_rem = h_max;
                let stop_imm0 = pol.tiers[0].saturating_sub(pol.worst[1] + pol.worst[2]);
                let (b0, s0) = run_level(0, h_rem, stop_imm0, &|hr| pol.t0_threshold(hr));
                h_rem = h_rem.saturating_sub(s0);
                let stop_imm1 = pol.tiers[0].saturating_sub(b0 + pol.worst[2]);
                let (b1, s1) = run_level(1, h_rem, stop_imm1, &|hr| pol.t1_threshold(b0, hr));
                h_rem = h_rem.saturating_sub(s1);
                let u01 = b0 + b1;
                let stop_imm2 = pol.tier_of(u01 + pol.min_b2).saturating_sub(u01);
                let (b2, s2) = run_level(2, h_rem, stop_imm2, &|_| stop_imm2);
                let total_h = s0 + s1 + s2;
                sum_hashes += total_h;
                all_hashes.push(total_h);
                if total_h > max_hashes {
                    max_hashes = total_h;
                }
                let payload = u01 + b2;
                assert!(payload <= fs6::params::PB_COMPACT_PAYLOAD, "0% overflow invariant");
                let b_idx = pol.tiers.iter().position(|&t| payload <= t).unwrap();
                bucket_counts[b_idx] += 1;
                sum_total += (sf + pol.tiers[b_idx]) as u64;
            }
            all_hashes.sort_unstable();
            let p99_h = all_hashes[(trials * 99) / 100];
            let mc_total = (sum_total as f64) / (trials as f64);
            let mean_h = (sum_hashes as f64) / (trials as f64);
            // Reference EPYC 16-step timed baseline ~5.48 s excl. Step-16 query grind (~550M H/s AVX-512),
            // plus `--secure` step-16 baseline ~4.15 s @ 19.041M H/s on `rf-oracle`.
            let est_timed_s = 5.48 + mean_h / 550_000_000.0;
            let est_score = est_timed_s * mc_total;
            let mean_sec16_s = 4.15 + mean_h / 19_041_000.0;
            let max_sec16_s = 4.15 + (max_hashes as f64) / 19_041_000.0;
            eprintln!(
                "RECALL_HJB_C5_232221 (H_MAX={h_max}): DP={dp_total:.2} B MC={mc_total:.2} B mean_H={:.2}M p99_H={:.2}M max_H={:.2}M est_P={est_timed_s:.4}s est_Score={est_score:.0} mean_sec16={mean_sec16_s:.3}s max_sec16={max_sec16_s:.3}s buckets(68196..70884)={bucket_counts:?}",
                mean_h * 1e-6,
                (p99_h as f64) * 1e-6,
                (max_hashes as f64) * 1e-6,
            );
            assert!((mc_total - dp_total).abs() < 25.0, "DP={dp_total:.2} vs MC={mc_total:.2} diverged");
            assert!(max_sec16_s < 10.0, "max --secure16 time {max_sec16_s:.3}s << 20.0 s");
        }
    }
}

#[cfg(feature = "p17")]
pub mod balanced {
//! Balanced v1 terminal equations. Coefficients use the reference novel
//! basis and the same coefficient-major lane order as open6::Dense.
#[cfg(test)]
use super::K;
use super::{F64, F128, Transcript};

pub struct Block {
    pub active: &'static [usize],
    pub seed: u64,
    pub fold: &'static [u64],
}

pub struct Level {
    pub log_k: usize,
    pub folds: usize,
    pub height: usize,
    pub queries: usize,
    pub query_t: u64,
    pub row_bytes: usize,
    pub blocks: &'static [Block],
}

// Generated from balanced.json by prepare.py
pub const BATCH_T: u64 = 4553139223271571456;
pub const BELLMAN_TRIES: [usize; 3] = [1, 8, 1];
pub const LEVELS: [Level; 3] = [
    Level { log_k: 16, folds: 6, height: 24, queries: 18, query_t: 5297000000000, row_bytes: 208, blocks: &[Block { active: &[6, 7, 8, 9, 10, 11], seed: 2643331914816587, fold: &[2528819340889514, 2412259191137256, 2197991418427019, 1849741711668320, 1384774702941475, 1372771304219965] }] },
    Level { log_k: 12, folds: 4, height: 23, queries: 13, query_t: 80947000000000, row_bytes: 256, blocks: &[Block { active: &[6, 7, 8, 9], seed: 141182611574312293, fold: &[131025589158894142, 116747159571065934, 86315435512257278, 70318752482958632] }] },
    Level { log_k: 8, folds: 4, height: 22, queries: 10, query_t: 54000000000000, row_bytes: 256, blocks: &[Block { active: &[6, 7, 8, 9], seed: 1517713074423857152, fold: &[1214170459539085721, 1071326876063899166, 791850299699403731, 607085229769542860] }] }
];


/// X_i(z) for i in [0,count). Includes the high coefficients produced by
/// the affine folds, even when count is not a power of two.
pub fn basis(z: F128, count: usize) -> Vec<F128> {
    let bits = count.next_power_of_two().trailing_zeros() as usize;
    let roots = verifier::subspace_roots(bits);
    let mut w = z;
    let mut result = Vec::with_capacity(count);
    if count > 0 {
        result.push(F128::ONE);
    }
    for root in &roots[..bits] {
        let factor = w.mul_base(F64(root.inv().0));
        for j in 0..result.len().min(count - result.len()) {
            result.push(result[j] * factor);
        }
        w = w * w + w.mul_base(F64(root.0));
    }
    result
}

#[derive(Clone, Debug)]
pub struct Sample {
    pub z: F128,
    // At a fold the low bit selects F (0) or G (1).
    pub weights: Vec<F128>,
    pub target: F128,
}

impl Sample {
    pub fn from_draws(z: F128, weights: Vec<F128>) -> Self {
        Self {
            z,
            weights,
            target: F128::ZERO,
        }
    }

    /// Each row contributes G + u F. Higher bits contract the remaining pairs.
    fn lane_weights(us: &[F128]) -> Vec<F128> {
        let mut v = vec![F128::ONE; 1 << us.len()];
        for (i, &u) in us.iter().enumerate() {
            let n = 1 << i;
            for k in 0..n {
                v[n + k] = v[k];
                v[k] = v[k] * u;
            }
        }
        v
    }

    pub fn evaluate(&self, coeffs: &[F128]) -> F128 {
        let lanes = Self::lane_weights(&self.weights);
        assert_eq!(coeffs.len() % lanes.len(), 0);
        let xs = basis(self.z, coeffs.len() / lanes.len());
        coeffs
            .chunks_exact(lanes.len())
            .zip(xs)
            .fold(F128::ZERO, |acc, (row, x)| {
                acc + x * row
                    .iter()
                    .zip(&lanes)
                    .fold(F128::ZERO, |a, (&v, &w)| a + v * w)
            })
    }

    /// Supply before the fold challenge. Read only the F lanes.
    pub fn advice(&self, coeffs: &[F128]) -> F128 {
        let lanes = Self::lane_weights(&self.weights[1..]);
        let stride = 2 * lanes.len();
        assert_eq!(coeffs.len() % stride, 0);
        let xs = basis(self.z, coeffs.len() / stride);
        coeffs
            .chunks_exact(stride)
            .zip(xs)
            .fold(F128::ZERO, |acc, (row, x)| {
                acc + x * lanes
                    .iter()
                    .enumerate()
                    .fold(F128::ZERO, |a, (i, &w)| a + row[2 * i] * w)
            })
    }

    pub fn advance(&mut self, advice: F128, alpha: F128, beta: F128) {
        let u = self.weights.remove(0);
        self.target += (alpha + beta * self.z + u) * advice;
    }

    /// Add a retired equation to the dense running functional. The caller
    /// allocates all current coefficients including the high part.
    pub fn retire(&self, rho: F128, weight: &mut [F128], claim: &mut F128) {
        let lanes = Self::lane_weights(&self.weights);
        assert_eq!(weight.len() % lanes.len(), 0);
        let xs = basis(self.z, weight.len() / lanes.len());
        for (row, x) in weight.chunks_exact_mut(lanes.len()).zip(xs) {
            for (dst, &u) in row.iter_mut().zip(&lanes) {
                *dst += (rho * x) * u;
            }
        }
        *claim += rho * self.target;
    }
}

/// A seed group starts with the ground draw. Additional samples inside a
/// block consume draws in the preceding fold group, before any new advice.
pub fn draw_samples(
    tr: &mut Transcript,
    first: Option<F128>,
    count: usize,
    bits: usize,
) -> Vec<Sample> {
    assert!(first.is_none() || count > 0);
    let mut initial = first;
    (0..count)
        .map(|_| {
            let z = initial
                .take()
                .unwrap_or_else(|| F128::from_limbs(tr.draw()));
            Sample::from_draws(
                z,
                tr.draws(bits).into_iter().map(F128::from_limbs).collect(),
            )
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::super::{Dense, FoldRound, Subspace, novel_basis};
    use super::*;

    fn element(i: usize) -> F128 {
        let x = (i as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15);
        F128::new(x, x.rotate_left(19))
    }

    #[test]
    fn balanced_basis_agrees_with_reference() {
        for len in [1, 2, 3, 259, 4100, 65542] {
            let z = K(0x84baf109357fdc23);
            let want = novel_basis(&Subspace::new(17).at(z), len);
            let got = basis(F128::new(z.0, 0), len);
            assert_eq!(got.len(), len);
            for (v, w) in got.iter().zip(want) {
                assert_eq!(v.to_limbs(), [w.0, 0]);
            }
        }
    }

    #[test]
    fn balanced_all_folds_and_retirements() {
        let mut words = 0;
        for l in &LEVELS {
            let stride = 1 << l.folds;
            let mut dense = Dense {
                f: (0..stride * 31).map(element).collect(),
                w: (0..stride * 31).map(|j| element(j + 11000)).collect(),
                stride,
            };
            let mut claim = dense.claim();
            let mut round = 0;
            for (bi, block) in l.blocks.iter().enumerate() {
                let mut live = Vec::new();
                for &width in block.active {
                    while live.len() < width {
                        let j = 20000 + 1000 * round + 20 * live.len();
                        let mut check = Sample::from_draws(
                            element(j),
                            (1..=l.folds - round).map(|i| element(j + i)).collect(),
                        );
                        check.target = check.evaluate(&dense.f);
                        live.push(check);
                        words += 1;
                    }
                    let advice: Vec<_> = live.iter().map(|s| s.advice(&dense.f)).collect();
                    words += advice.len();
                    let xf = dense.xf();
                    let table = dense.table(&xf);
                    let r = FoldRound {
                        alpha: element(60000 + 2 * round),
                        beta: element(60001 + 2 * round),
                    };
                    claim = r.next_claim(claim, &table);
                    dense.fold(&xf, r);
                    assert_eq!(claim, dense.claim());
                    for (s, a) in live.iter_mut().zip(advice) {
                        s.advance(a, r.alpha, r.beta);
                        assert_eq!(s.target, s.evaluate(&dense.f));
                        assert_ne!(s.target + F128::ONE, s.evaluate(&dense.f));
                    }
                    round += 1;
                }
                if bi + 1 < l.blocks.len() {
                    dense.w.resize(dense.f.len(), F128::ZERO);
                    for (i, s) in live.iter().enumerate() {
                        s.retire(element(80000 + i), &mut dense.w, &mut claim);
                    }
                    assert_eq!(claim, dense.claim());
                }
            }
            assert_eq!(round, l.folds);
            assert_eq!(dense.stride, 1);
        }
        assert_eq!(words, 140);
    }
}

/// First two entries of this live set also isolate the tuple for the incoming
/// glue. Call after binding the commitment, before the next batching challenge.
pub fn seed_block(tr: &mut Transcript, block: &Block, bits: usize, f: &[F128]) -> Vec<Sample> {
    let z = F128::from_limbs(tr.ground_t(block.seed));
    let mut live = draw_samples(tr, Some(z), block.active[0], bits);
    answer(tr, &mut live, f);
    live
}

fn answer(tr: &mut Transcript, live: &mut [Sample], f: &[F128]) {
    let ys = parallel::map_collect(live.len(), |i| live[i].evaluate(f));
    for (sample, y) in live.iter_mut().zip(ys) {
        sample.target = y;
        tr.absorb_e(&[y.to_limbs()]);
    }
}

pub struct Folded {
    pub polynomial: Vec<F128>,
    pub weight: Vec<F128>,
    pub claim: F128,
    pub checks: Vec<Sample>,
    pub challenges: Vec<(F128, F128)>,
}

/// Prover side of the folded claim. Keep a zero-padded input through degree
/// d so retirement constrains the whole relaxed list, including its high part.
pub fn prove_folds(
    tr: &mut Transcript,
    l: &Level,
    mut f: Vec<F128>,
    mut w: Vec<F128>,
    mut claim: F128,
    mut live: Vec<Sample>,
) -> Folded {
    let stride = 1 << l.folds;
    let length = (1 << l.log_k) + l.folds;
    assert_eq!(f.len(), stride << l.log_k);
    assert!(w.len() == f.len() || w.len() == stride * length);
    f.resize(stride * length, F128::ZERO);
    w.resize(stride * length, F128::ZERO);
    let mut d = super::Dense { f, w, stride };
    let mut challenges = Vec::with_capacity(l.folds);
    for (bi, block) in l.blocks.iter().enumerate() {
        if bi != 0 {
            live = seed_block(tr, block, l.folds - challenges.len(), &d.f);
        }
        for (j, &t) in block.fold.iter().enumerate() {
            assert_eq!(live.len(), block.active[j]);
            let xf = d.xf();
            let table = d.table(&xf);
            tr.absorb_e(&table.map(F128::to_limbs));
            let advice = parallel::map_collect(live.len(), |i| live[i].advice(&d.f));
            for a in &advice {
                tr.absorb_e(&[a.to_limbs()]);
            }
            let alpha = F128::from_limbs(tr.ground_t(t));
            let beta = F128::from_limbs(tr.draw());
            let round = super::FoldRound { alpha, beta };
            challenges.push((alpha, beta));
            claim = round.next_claim(claim, &table);
            d.fold(&xf, round);
            let overflow = d.f.split_off(d.stride * length);
            assert!(overflow.iter().all(|&x| x == F128::ZERO));
            for (s, a) in live.iter_mut().zip(advice) {
                s.advance(a, alpha, beta);
            }
            if let Some(&next) = block.active.get(j + 1) {
                let mut new = draw_samples(tr, None, next - live.len(), l.folds - challenges.len());
                answer(tr, &mut new, &d.f);
                live.extend(new);
            } else if bi + 1 < l.blocks.len() {
                for s in live.drain(..) {
                    s.retire(F128::from_limbs(tr.draw()), &mut d.w, &mut claim);
                }
            }
        }
    }
    assert_eq!(d.stride, 1);
    Folded {
        polynomial: d.f,
        weight: d.w,
        claim,
        checks: live,
        challenges,
    }
}

mod reader {
    use super::*;
    use fs6::codec;
    // Replay the raw message and nonce stream without access to the prover state.
    pub(super) struct Reader<'a> {
        pub(super) o: &'a dyn Oracle,
        pub(super) body: &'a [u8],
        pub(super) state: fs6::Digest,
        pub(super) pending: Vec<u8>,
    }
    impl Reader<'_> {
        pub(super) fn word(&mut self) -> Option<F128> {
            let (field, rest) = self.body.split_at_checked(16)?;
            self.body = rest;
            self.pending.extend_from_slice(field);
            Some(F128::from_limbs(codec::get_e(field)))
        }
        pub(super) fn group(&mut self, t: u64) -> Option<F128> {
            let (nonce, rest) = self.body.split_at_checked(8)?;
            self.body = rest;
            let mut query = self.state.to_vec();
            query.append(&mut self.pending);
            query.extend_from_slice(nonce);
            self.state = self.o.ask(&query);
            (codec::pow_lane(&self.state) < t).then(|| F128::from_limbs(codec::chi(&self.state)))
        }
        pub(super) fn draw(&mut self) -> F128 {
            assert!(self.pending.is_empty());
            self.state = self.o.ask(&self.state);
            F128::from_limbs(codec::chi(&self.state))
        }
        pub(super) fn samples(
            &mut self,
            count: usize,
            bits: usize,
            mut first: Option<F128>,
        ) -> Option<Vec<Sample>> {
            let mut new = Vec::new();
            for _ in 0..count {
                let z = first.take().unwrap_or_else(|| self.draw());
                new.push(Sample::from_draws(
                    z,
                    (0..bits).map(|_| self.draw()).collect(),
                ));
            }
            for s in &mut new {
                s.target = self.word()?;
            }
            Some(new)
        }
    }

    pub(super) fn dot(w: &[F128], f: &[F128]) -> F128 {
        w.iter().zip(f).fold(F128::ZERO, |a, (&u, &v)| a + u * v)
    }

    impl Reader<'_> {
        pub(super) fn seed(&mut self, l: &Level) -> Option<Vec<Sample>> {
            let block = &l.blocks[0];
            let z = self.group(block.seed)?;
            self.samples(block.active[0], l.folds, Some(z))
        }
        pub(super) fn rounds(
            &mut self,
            l: &Level,
            mut w: Vec<F128>,
            mut claim: F128,
            mut live: Vec<Sample>,
        ) -> Option<Folded> {
            let rd = self;
            let mut challenges = Vec::new();
            let mut bits = l.folds;
            w.resize(((1 << l.log_k) + l.folds) << bits, F128::ZERO);
            for (bi, block) in l.blocks.iter().enumerate() {
                if bi != 0 {
                    let z = rd.group(block.seed)?;
                    live = rd.samples(block.active[0], bits, Some(z))?;
                }
                for (j, &t) in block.fold.iter().enumerate() {
                    let (u, v, c0, c1) = (rd.word()?, rd.word()?, rd.word()?, rd.word()?);
                    let a: Vec<_> = (0..live.len()).map(|_| rd.word()).collect::<Option<_>>()?;
                    let alpha = rd.group(t)?;
                    let beta = rd.draw();
                    challenges.push((alpha, beta));
                    claim = u
                        + alpha * (claim + u)
                        + alpha * alpha * v
                        + beta * c0
                        + alpha * beta * (c0 + c1);
                    bits -= 1;
                    w = w
                        .chunks_exact(2)
                        .map(|p| p[0] + alpha * (p[0] + p[1]))
                        .collect();
                    for (s, advice) in live.iter_mut().zip(a) {
                        let g = s.target + s.weights.remove(0) * advice;
                        s.target = g + (alpha + s.z * beta) * advice;
                    }
                    if let Some(&next) = block.active.get(j + 1) {
                        live.extend(rd.samples(next - live.len(), bits, None)?);
                    } else if bi + 1 < l.blocks.len() {
                        for s in &live {
                            s.retire(rd.draw(), &mut w, &mut claim);
                        }
                    }
                }
            }
            (bits == 0).then_some(Folded {
                polynomial: vec![],
                weight: w,
                claim,
                checks: live,
                challenges,
            })
        }
    }

    pub(super) fn cap(rd: &mut Reader) -> Option<fs6::Digest> {
        let (bytes, rest) = rd.body.split_at_checked(32)?;
        rd.body = rest;
        rd.pending.extend_from_slice(bytes);
        bytes.try_into().ok()
    }

    pub(super) fn finish(
        mut rd: Reader,
        levels: &[Level; 3],
        mut root: fs6::Digest,
        mut samples: Vec<Sample>,
        mut remaining: &[u8],
        mut w: Vec<F128>,
        mut claim: F128,
    ) -> Option<()> {
        let o = rd.o;
        for (i, l) in levels.iter().enumerate() {
            let out = rd.rounds(l, w, claim, samples)?;
            let n = l.folds + if i == 2 { 1 << l.log_k } else { 0 };
            let high: Vec<_> = (0..n).map(|_| rd.word()).collect::<Option<_>>()?;
            let mut next = None;
            samples = Vec::new();
            if i < 2 {
                next = Some(cap(&mut rd)?);
                samples = rd.seed(&levels[i + 1])?;
            }
            let mut pos = Vec::new();
            let mut draw = rd.group(l.query_t)?;
            let mut drawn = 1usize;
            while pos.len() < l.queries {
                let [a, b] = draw.to_limbs();
                let mut x = a as u128 | ((b as u128) << 64);
                for _ in 0..128 / l.height {
                    pos.push(x as usize & ((1 << l.height) - 1));
                    x >>= l.height;
                    if pos.len() == l.queries {
                        break;
                    }
                }
                if pos.len() < l.queries {
                    draw = rd.draw();
                    drawn += 1;
                }
            }
            let target_draws = [5usize, 3, 2][i];
            while drawn < target_draws {
                let _ = rd.draw();
                drawn += 1;
            }
            let nbytes = tree::opening_bytes(l, &pos)?;
            let (payload, rest) = remaining.split_at_checked(nbytes)?;
            remaining = rest;
            let (opened, _) = tree::verify(o, i, l.height, root, &pos, payload)?;
            let mut rows = Vec::new();
            for (row, p) in opened.iter().zip(pos) {
                let x = domain::point(o, i, p)?.0;
                rows.push((x, fold_row(x, &expand_row(i, row)?, &out.challenges)?));
            }
            if i == 2 {
                return (remaining.is_empty()
                    && rd.body.is_empty()
                    && dot(&out.weight, &high) == out.claim
                    && out.checks.iter().all(|s| s.target == s.evaluate(&high))
                    && rows
                        .iter()
                        .all(|&(x, y)| dot(&basis(F128::new(x.0, 0), n), &high) == y))
                .then_some(());
            }
            (w, claim) = switch_claim(
                l,
                out.weight,
                out.claim,
                &out.checks,
                &high,
                &rows,
                rd.draw(),
            )?;
            root = next?;
        }
        None
    }
}

/// Check a packed node against the claims produced by the recursive front
/// end. The caller must validate the signature and the front-end equations.
/// The proof contains the chain first, followed by authentication queries.
pub fn replay_node(
    pi: &[u8],
    trace: &Trace,
    vk: &fs6::Digest,
    statement: &fs6::Digest,
    claims: &[PClaim],
) -> Option<()> {
    use fs6::schedule::{self, Item};
    // Select the same P17 novel basis roots as the node prover.
    let _domain = verifier::subdomain::enter(true);
    use std::sync::atomic::{AtomicUsize, Ordering};
    struct Walk<'a> {
        trace: &'a Trace,
        chain: AtomicUsize,
        auth: AtomicUsize,
        failed: std::sync::atomic::AtomicBool,
    }
    impl Oracle for Walk<'_> {
        fn name(&self) -> &'static str {
            "balanced-trace"
        }
        fn ask(&self, q: &[u8]) -> fs6::Digest {
            let cursor = if matches!(q.len(), 16 | 64 | 209 | 257) {
                &self.auth
            } else {
                &self.chain
            };
            let k = cursor.fetch_add(1, Ordering::Relaxed);
            if let Some((expected, d)) = self.trace.get(k)
                && q == expected
            {
                return *d;
            }
            self.failed.store(true, Ordering::Relaxed);
            [0; 32]
        }
    }
    if trace.len() > 16384
        || trace
            .iter()
            .any(|(q, _)| q.len() > fs6::transcript::QUERY_CAP)
    {
        return None;
    }
    let boundary = trace.iter().position(|(q, _)| q.len() == 209)?;
    let o = Walk {
        trace,
        chain: AtomicUsize::new(0),
        auth: AtomicUsize::new(boundary),
        failed: std::sync::atomic::AtomicBool::new(false),
    };
    let sh = &fs6::params::PB;
    let (front, payload) = wire::unpack(pi)?;
    let (hdr, body) = front.split_at_checked(sh.hdr_len())?;
    if hdr[..8] != schedule::MAGIC_B {
        return None;
    }
    let mut regular = hdr.to_vec();
    regular[..8].copy_from_slice(&schedule::MAGIC);
    let (parsed, _) = schedule::parse_header(sh, &regular)?;
    if !schedule::hdr_ok(vk, statement, &parsed) {
        return None;
    }
    let mut rd = reader::Reader {
        o: &o,
        body,
        state: Transcript::start(&o, hdr).state(),
        pending: vec![],
    };
    rd.word()?;
    let root = reader::cap(&mut rd)?;
    let mut bind = rd.state.to_vec();
    bind.append(&mut rd.pending);
    rd.state = o.ask(&bind);
    let samples = rd.seed(&LEVELS[0])?;
    for (name, items) in schedule::fixed_parts_b(sh).into_iter().skip(2) {
        if name == "6.5" {
            break;
        }
        for item in items {
            match item {
                Item::G(g) if g > 0 && g <= 32 => {
                    rd.group(1u64 << (64 - g))?;
                }
                Item::D(k) => {
                    if !rd.pending.is_empty() {
                        return None;
                    }
                    for _ in 0..k {
                        rd.draw();
                    }
                }
                Item::E(n) => {
                    for _ in 0..n {
                        rd.word()?;
                    }
                }
                Item::B => {
                    let mut b = rd.state.to_vec();
                    b.append(&mut rd.pending);
                    rd.state = o.ask(&b);
                }
                _ => return None,
            }
        }
    }
    let lambda = rd.group(BATCH_T)?;
    let (w, claim) = weight(claims, lambda);
    reader::finish(rd, &LEVELS, root, samples, payload, w, claim)?;
    (!o.failed.into_inner()
        && o.chain.into_inner() == boundary
        && o.auth.into_inner() == trace.len())
    .then_some(())
}


#[cfg(test)]
mod transcript_tests {
    use super::*;
    use fs6::{Oracle, oracle::Local};

    use super::reader::*;
    fn replay(mut rd: Reader, l: &Level, w: Vec<F128>, claim: F128, poly: &[F128]) -> Option<()> {
        let live = rd.seed(l)?;
        let out = rd.rounds(l, w, claim, live)?;
        (rd.body.is_empty()
            && out.checks.iter().all(|s| s.target == s.evaluate(poly))
            && dot(&out.weight, poly) == out.claim)
            .then_some(())
    }
    fn fixture_levels() -> [Level; 3] {
    if std::env::var_os("BALANCED_FULL").is_some() {
        return LEVELS;
    }
    std::array::from_fn(|i| Level {
        log_k: [9, 5, 1][i],
        height: [10, 8, 7][i],
        query_t: u64::MAX / 4,
        ..LEVELS[i]
    })
}

fn terminal_fixture(
    o: &dyn Oracle,
    mut f: Vec<F128>,
    mut w: Vec<F128>,
    mut claim: F128,
) -> (Vec<u8>, Vec<Vec<u8>>) {
    let levels = fixture_levels();
    let mut tr = Transcript::start(o, b"balanced-test");
    let commit = |i: usize, f: &[F128]| {
        let h = levels[i].height;
        let start = std::time::Instant::now();
        let c = tree::Commitment::encode_and_commit(o, i, f, h).unwrap();
        eprintln!("level={i} streaming domain+encode+tree={:?}", start.elapsed());
        c
    };
    let mut cur = commit(0, &f);
    tr.absorb_cap(&[cur.root()]);
    let mut samples = seed_block(&mut tr, &levels[0].blocks[0], levels[0].folds, &f);
    let mut payloads = Vec::new();
    for (i, l) in levels.iter().enumerate() {
        let mut out = prove_folds(&mut tr, l, f, w, claim, samples);
        let mut next = None;
        let high = if i < 2 {
            out.polynomial.split_off(1 << l.log_k)
        } else {
            out.polynomial.clone()
        };
        tr.absorb_e(&high.iter().copied().map(F128::to_limbs).collect::<Vec<_>>());
        f = out.polynomial;
        samples = Vec::new();
        if i < 2 {
            let n = commit(i + 1, &f);
            tr.absorb_cap(&[n.root()]);
            let nl = &levels[i + 1];
            samples = seed_block(&mut tr, &nl.blocks[0], nl.folds, &f);
            next = Some(n);
        }
        let nonce_bits = [27u32, 23, 26][i];
        let n_draws = [5usize, 3, 2][i];
        let positions = tr.draw_balanced_positions(
            l.height as u32,
            l.queries,
            n_draws,
            l.query_t,
            nonce_bits,
            BELLMAN_TRIES[i],
            0,
            &|pos| tree::opening_bytes(l, pos).unwrap_or(usize::MAX),
        );
        payloads.push(cur.open_with(o, &positions).unwrap());
        if i == 2 {
            break;
        }
        let lambda = F128::from_limbs(tr.draw());
        let rows: Vec<_> = positions
            .iter()
            .map(|&p| {
                let x = domain::point(o, i, p).unwrap().0;
                let xs = basis(F128::new(x.0, 0), f.len() + high.len());
                (x, dot(&xs, &f) + dot(&xs[f.len()..], &high))
            })
            .collect();
        (w, claim) =
            switch_claim(l, out.weight, out.claim, &out.checks, &high, &rows, lambda).unwrap();
        assert_eq!(dot(&w, &f), claim);
        cur = next.unwrap();
    }
    (tr.finish().0, payloads)
}

fn replay_fixture(
    o: &dyn Oracle,
    body: &[u8],
    remaining: &[u8],
    w: Vec<F128>,
    claim: F128,
) -> Option<()> {
    let levels = fixture_levels();
    let mut rd = Reader {
        o,
        body,
        state: Transcript::start(o, b"balanced-test").state(),
        pending: vec![],
    };
    let root = cap(&mut rd)?;
    let samples = rd.seed(&levels[0])?;
    finish(rd, &levels, root, samples, remaining, w, claim)
}

// The raw body and each multiproof have deterministic lengths given
// the dimensions and sampled positions. No per-level length hints are sent.
fn raw_size(levels: &[Level; 3]) -> usize {
    let mut size = 0;
    for (i, l) in levels.iter().enumerate() {
        size += 32 + 8; // cap and query nonce
        size += 16 * (l.folds + if i == 2 { 1 << l.log_k } else { 0 });
        for b in l.blocks {
            let fields = b.active.last().copied().unwrap()
                + b.active.iter().sum::<usize>()
                + 4 * b.fold.len();
            size += 16 * fields + 8 * (b.fold.len() + 1);
        }
    }
    size
}

#[test]
fn balanced_terminal_fixture() {
    let _domain = verifier::subdomain::enter(true);
    let o = Local::keyed(&[0x61; 32]);
    let full = std::env::var_os("BALANCED_FULL").is_some();
    let log = if full { 22 } else { 15 };
    let mut f = vec![F128::ZERO; 1 << log];
    for (r, row) in f.chunks_exact_mut(64).enumerate() {
        for j in fs6::sub32_l0::TERMINAL_RAW_WORDS {
            row[42 - j] = F128::new((17 * r + 11 * j + 1) as u64, 0);
        }
    }
    let w: Vec<_> = (0..1 << log)
        .map(|j| F128::new(31 * j + 7, 17 * j + 11))
        .collect();
    let claim = dot(&w, &f);
    let start = std::time::Instant::now();
    let (mut body, mut payloads) = terminal_fixture(&o, f, w.clone(), claim);
    eprintln!(
        "terminal={:?} raw_body={} payloads={:?}",
        start.elapsed(),
        body.len(),
        payloads.iter().map(Vec::len).collect::<Vec<_>>()
    );
    let replay_start = std::time::Instant::now();
    let verify_wire = |bytes: &[u8], c| {
        let Some((b, rest)) = bytes.split_at_checked(raw_size(&fixture_levels())) else {
            return false;
        };
        replay_fixture(&o, b, rest, w.clone(), c).is_some()
    };
    let verify = |b: &[u8], p: &[Vec<u8>], c| {
        let mut wire = b.to_vec();
        for item in p {
            wire.extend_from_slice(item);
        }
        verify_wire(&wire, c)
    };
    assert_eq!(body.len(), raw_size(&fixture_levels()));
    assert!(verify(&body, &payloads, claim));
    eprintln!("dense replay={:?}", replay_start.elapsed());
    if full {
        if let Some(path) = std::env::var_os("BALANCED_DUMP") {
            let mut raw = body.clone();
            for p in &payloads {
                raw.extend_from_slice(p);
            }
            std::fs::write(path, raw).unwrap();
        }
        return;
    }
    let mut raw = body.clone();
    for p in &payloads {
        raw.extend_from_slice(p);
    }
    assert!(!verify_wire(&raw[..raw.len() - 1], claim));
    raw.push(0);
    assert!(!verify_wire(&raw, claim));
    assert!(!verify(&body, &payloads, claim + F128::ONE));
    for j in [0, 48, body.len() / 2, body.len() - 12] {
        body[j] ^= 1;
        assert!(!verify(&body, &payloads, claim));
        body[j] ^= 1;
    }
    for i in 0..3 {
        payloads[i][0] ^= 1;
        assert!(!verify(&body, &payloads, claim));
        payloads[i][0] ^= 1;
    }
}


    fn run(full: bool) {
        let oracle = Local::keyed(&[0x1b; 32]);
        let mut size = 0;
        for (i, spec) in LEVELS.iter().enumerate() {
            let l = Level {
                log_k: if full { spec.log_k } else { 5 },
                ..*spec
            };
            let n = 1 << (l.log_k + l.folds);
            let f: Vec<_> = (0..n)
                .map(|j| F128::new((17 * j + 5) as u64, (7 * j + 1) as u64))
                .collect();
            let w: Vec<_> = (0..n)
                .map(|j| F128::new((29 * j + 11) as u64, (31 * j + 1) as u64))
                .collect();
            let claim = dot(&w, &f);
            let mut tr = Transcript::start(&oracle, &[0x7d, i as u8]);
            let state = tr.state();
            let start = std::time::Instant::now();
            let live = seed_block(&mut tr, &l.blocks[0], l.folds, &f);
            let out = prove_folds(&mut tr, &l, f, w.clone(), claim, live);
            let (body, trace) = tr.finish();
            eprintln!(
                "level={i} bytes={} queries={} fold_time={:?}",
                body.len(),
                trace.len(),
                start.elapsed()
            );
            size += body.len();
            assert!(trace.iter().all(|(q, a)| oracle.ask(q) == *a));
            let verify = |body: &[u8]| {
                replay(
                    Reader {
                        o: &oracle,
                        body,
                        state,
                        pending: Vec::new(),
                    },
                    &l,
                    w.clone(),
                    claim,
                    &out.polynomial,
                )
                .is_some()
            };
            assert!(verify(&body));
            if !full {
                for offset in [
                    0,
                    8,
                    8 + 16 * l.blocks[0].active[0],
                    body.len() - 9,
                    body.len() - 1,
                ] {
                    let mut changed = body.clone();
                    changed[offset] ^= 1;
                    assert!(!verify(&changed));
                }
                assert!(!verify(&body[..body.len() - 1]));
                let mut padded = body;
                padded.push(0);
                assert!(!verify(&padded));
            }
        }
        // 140 check fields, four table fields per fold, 17 raw u64 nonces.
        assert_eq!(size, 140 * 16 + 14 * 64 + 17 * 8);
    }

    #[test]
    fn balanced_wire_replay() {
        run(false);
    }

    #[test]
    #[ignore = "full-sized terminal coefficient vectors, release mode"]
    fn balanced_full_folds() {
        run(true);
    }
}

/// Fold an authenticated interleaved evaluation at the domain point x.
/// Lane zero is F. Pair order is least significant bit first.
pub fn fold_row(x: F64, row: &[F128], rounds: &[(F128, F128)]) -> Option<F128> {
    if row.len() != 1usize.checked_shl(rounds.len() as u32)? {
        return None;
    }
    let mut values = row.to_vec();
    for &(a, b) in rounds {
        let factor = a + b.mul_base(x);
        for j in 0..values.len() / 2 {
            values[j] = values[2 * j + 1] + factor * values[2 * j];
        }
        values.truncate(values.len() / 2);
    }
    values.first().copied()
}

/// Apply the same linear combination to the running equation, the live
/// equations, and the authenticated row equations. Remove the disclosed
/// high part only after combining, so retired checks also constrain it.
pub fn switch_claim(
    l: &Level,
    mut weight: Vec<F128>,
    mut claim: F128,
    live: &[Sample],
    high: &[F128],
    rows: &[(F64, F128)],
    lambda: F128,
) -> Option<(Vec<F128>, F128)> {
    let k = 1 << l.log_k;
    if weight.len() != k + l.folds
        || high.len() != l.folds
        || rows.len() != l.queries
        || live.len() != *l.blocks.last()?.active.last()?
        || live.iter().any(|s| !s.weights.is_empty())
    {
        return None;
    }
    let mut power = lambda;
    for s in live {
        s.retire(power, &mut weight, &mut claim);
        power = power * lambda;
    }
    for &(x, y) in rows {
        let xs = basis(F128::new(x.0, 0), weight.len());
        for (u, v) in weight.iter_mut().zip(xs) {
            *u += power * v;
        }
        claim += power * y;
        power = power * lambda;
    }
    for (&u, &v) in weight[k..].iter().zip(high) {
        claim += u * v;
    }
    weight.truncate(k);
    Some((weight, claim))
}

#[cfg(test)]
mod switches {
    use super::*;
    use fs6::oracle::Local;
    fn dot(a: &[F128], b: &[F128]) -> F128 {
        assert_eq!(a.len(), b.len());
        a.iter().zip(b).fold(F128::ZERO, |z, (&x, &y)| z + x * y)
    }

    #[test]
    fn balanced_chain() {
        let o = Local::keyed(&[21; 32]);
        let mut tr = Transcript::start(&o, &[0x76, 0x31]);
        let mut f: Vec<_> = (0..1 << 15)
            .map(|i| F128::new(31 * i + 5, 23 * i + 1))
            .collect();
        let mut w: Vec<_> = (0..1 << 15)
            .map(|i| F128::new(7 * i + 4, 11 * i + 5))
            .collect();
        let mut claim = dot(&f, &w);
        for (i, spec) in LEVELS.iter().enumerate() {
            let l = Level {
                log_k: [9, 5, 1][i],
                ..*spec
            };
            let k = 1 << l.log_k;
            let stride = 1 << l.folds;
            let samples = seed_block(&mut tr, &l.blocks[0], l.folds, &f);
            let mut out = prove_folds(&mut tr, &l, f.clone(), w, claim, samples);
            assert_eq!(dot(&out.weight, &out.polynomial), out.claim);
            let mut rows = Vec::new();
            for j in 0..l.queries {
                let x = F64((101 * j + 7) as u64);
                let mut row = vec![F128::ZERO; stride];
                let xs =
                    super::super::novel_basis(&super::super::Subspace::new(l.log_k).at(K(x.0)), k);
                for (coeffs, t) in f.chunks_exact(stride).zip(xs) {
                    for (dst, &c) in row.iter_mut().zip(coeffs) {
                        *dst += c.mul_base(F64(t.0));
                    }
                }
                let y = fold_row(x, &row, &out.challenges).unwrap();
                assert_eq!(
                    y,
                    dot(&basis(F128::new(x.0, 0), k + l.folds), &out.polynomial)
                );
                rows.push((x, y));
            }
            for s in &out.checks {
                assert_eq!(s.target, s.evaluate(&out.polynomial));
            }
            if i == 2 {
                break;
            }
            let mut high = out.polynomial.split_off(k);
            f = out.polynomial;
            let glue = |h: &[F128], r: &[(F64, F128)]| {
                switch_claim(
                    &l,
                    out.weight.clone(),
                    out.claim,
                    &out.checks,
                    h,
                    r,
                    F128::new(0x739ab, 13),
                )
            };
            (w, claim) = glue(&high, &rows).unwrap();
            assert_eq!(dot(&w, &f), claim);
            assert!(glue(&high, &rows[1..]).is_none());
            rows[0].1 += F128::ONE;
            assert_ne!(glue(&high, &rows).unwrap().1, claim);
            rows[0].1 += F128::ONE;
            high[0] += F128::ONE;
            assert_ne!(glue(&high, &rows).unwrap().1, claim);
        }
    }
}

/// Indexed public domain. The short 16-byte requests are disjoint from
/// the 7-byte seed request and all state-prefixed transcript queries.
/// Four consecutive rows use distinct 64-bit limbs of the same digest.
pub mod domain {
    use super::{F64, LEVELS};
    use fs6::{Digest, Oracle, oracle};

    fn prefix(level: usize) -> Option<[u8; 8]> {
        LEVELS.get(level)?;
        let mut p = *b"BEEPv1D\0";
        p[7] = level as u8;
        Some(p)
    }
    fn lane(d: &Digest, j: usize) -> F64 {
        F64(u64::from_le_bytes(d[8 * j..8 * j + 8].try_into().unwrap()))
    }

    pub fn query(level: usize, index: usize) -> Option<[u8; 16]> {
        if index >= 1 << LEVELS.get(level)?.height {
            return None;
        }
        let mut q = [0; 16];
        q[..8].copy_from_slice(&prefix(level)?);
        q[8..].copy_from_slice(&((index / 4) as u64).to_le_bytes());
        Some(q)
    }

    /// The caller records just these queries and answers in the verification trace.
    pub fn point(o: &dyn Oracle, level: usize, index: usize) -> Option<(F64, [u8; 16], Digest)> {
        let q = query(level, index)?;
        let d = oracle::ask(o, &q);
        Some((lane(&d, index % 4), q, d))
    }

    /// Block-aligned prover path. Keep oracle scratch bounded even for a
    /// whole level. Never resample collisions or map points into a subfield.
    pub fn fill(o: &dyn Oracle, level: usize, start: usize, out: &mut [F64]) -> Option<()> {
        let p = prefix(level)?;
        if start % 4 != 0
            || out.len() % 4 != 0
            || start.checked_add(out.len())? > 1 << LEVELS[level].height
        {
            return None;
        }
        const GROUPS: usize = 32768;
        let mut digests = vec![[0; 32]; GROUPS.min(out.len() / 4)];
        for (i, chunk) in out.chunks_mut(4 * GROUPS).enumerate() {
            let ds = &mut digests[..chunk.len() / 4];
            oracle::batch_nonces(o, &p, (start / 4 + i * GROUPS) as u64, ds);
            for (row, d) in chunk.chunks_exact_mut(4).zip(ds) {
                for (j, x) in row.iter_mut().enumerate() {
                    *x = lane(d, j);
                }
            }
        }
        Some(())
    }

    #[test]
    fn balanced_domain() {
        let o = oracle::Local::keyed(&[0x95; 32]);
        for (i, l) in LEVELS.iter().enumerate() {
            let n = 1 << l.height;
            assert!(query(i, n).is_none());
            assert_ne!(query(i, 0), query((i + 1) % 3, 0));
            for start in [0, n - 12] {
                let mut xs = [F64::ZERO; 12];
                fill(&o, i, start, &mut xs).unwrap();
                for (j, x) in xs.iter().enumerate() {
                    let (y, q, d) = point(&o, i, start + j).unwrap();
                    assert_eq!(x.0, y.0);
                    assert_eq!(o.ask(&q), d);
                    assert_eq!(q[7], i as u8);
                    assert_eq!(
                        u64::from_le_bytes(q[8..].try_into().unwrap()) as usize,
                        (start + j) / 4
                    );
                }
            }
        }
        assert!(query(3, 0).is_none());
    }
}

/// Blocked multipoint evaluation. The input basis is normalized using the
/// reference subspace roots. The internal convolution FFT uses Cantor points.
pub mod crt {
    use super::F64 as F;
    const ONE: F = F(1);
    const ZERO: F = F(0);

    /// Expand the normalized subspace basis into ordinary monomials.
    pub fn monomial(a: &mut [F]) {
        assert!(a.len().is_power_of_two());
        let log = a.len().ilog2() as usize;
        let roots = verifier::subspace_roots(log);
        let mut w = vec![ONE];
        for (j, r) in roots[..log].iter().enumerate() {
            let h = 1 << j;
            let inv = F(r.inv().0);
            let mut next = vec![ZERO; w.len() + 1];
            for (i, &c) in w.iter().enumerate() {
                next[i] += c * F(r.0);
                next[i + 1] += c * c;
            }
            for block in a.chunks_exact_mut(2 * h) {
                // Ascending order preserves unread coefficients in the high half.
                for i in 0..h {
                    let c = block[h + i] * inv;
                    block[h + i] = c;
                    for (d, &v) in w[..j].iter().enumerate() {
                        block[i + (1 << d)] += c * v;
                    }
                }
            }
            w = next;
        }
    }

    fn cantor(n: usize) -> Vec<F> {
        let mut b = [ZERO; 64];
        b[63] = F(1 << 61);
        for j in (1..64).rev() {
            b[j - 1] = b[j] * b[j] + b[j];
        }
        assert_eq!(b[0], ONE);
        let mut t = vec![ZERO; n];
        for i in 1..n {
            t[i] = t[i & (i - 1)] + b[i.trailing_zeros() as usize];
        }
        t
    }

    const EVAL: usize = 0;
    const INTERP: usize = 1;
    const EVAL_T: usize = 2;
    const INTERP_T: usize = 3;
    fn fft<const OP: usize>(a: &mut [F], t: &[F]) {
        let down = OP == EVAL || OP == INTERP_T;
        let mut h = if down { a.len() / 2 } else { 1 };
        while h > 0 && h < a.len() {
            for (i, block) in a.chunks_exact_mut(2 * h).enumerate() {
                let c = t[2 * i];
                let (lo, hi) = block.split_at_mut(h);
                for (x, y) in lo.iter_mut().zip(hi) {
                    match OP {
                        EVAL => {
                            *x += *y * c;
                            *y += *x;
                        }
                        INTERP => {
                            *y += *x;
                            *x += *y * c;
                        }
                        EVAL_T => {
                            *x += *y;
                            *y += *x * c;
                        }
                        INTERP_T => {
                            *y += *x * c;
                            *x += *y;
                        }
                        _ => unreachable!(),
                    }
                }
            }
            h = if down { h / 2 } else { 2 * h };
        }
    }

    fn lower(h: usize, mut f: impl FnMut(usize)) {
        let m = h.ilog2();
        let mut j = m;
        while j > 0 {
            j = (j - 1) & m;
            f(1 << j);
        }
    }
    fn convert<const TRANSPOSE: bool>(a: &mut [F]) {
        let h = a.len() / 2;
        if h == 0 {
            return;
        }
        for i in (0..h).rev() {
            lower(h, |d| {
                if TRANSPOSE {
                    a[h + i] += a[i + d]
                } else {
                    a[i + d] += a[h + i]
                }
            });
        }
        convert::<TRANSPOSE>(&mut a[..h]);
        convert::<TRANSPOSE>(&mut a[h..]);
    }
    fn expand(a: &mut [F]) {
        let h = a.len() / 2;
        if h == 0 {
            return;
        }
        expand(&mut a[..h]);
        expand(&mut a[h..]);
        for i in 0..h {
            lower(h, |d| a[i + d] += a[h + i]);
        }
    }
    fn spectrum(a: &mut [F], t: &[F]) {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
        if !cfg!(test) || std::env::var_os("BALANCED_SCALAR").is_none() {
            unsafe {
                packed512::convert_horizontal_false(a);
                packed512::fft_horizontal::<true>(a, t);
            }
            return;
        }
        convert::<false>(a);
        fft::<EVAL>(a, t);
    }
    fn invert(a: &mut [F], t: &[F]) {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
        if !cfg!(test) || std::env::var_os("BALANCED_SCALAR").is_none() {
            unsafe {
                packed512::fft_horizontal::<false>(a, t);
                packed512::expand_horizontal(a);
            }
            return;
        }
        fft::<INTERP>(a, t);
        expand(a);
    }
    std::thread_local! {
        static RECIP_BUF: std::cell::RefCell<(Vec<F>, Vec<F>)> = const { std::cell::RefCell::new((Vec::new(), Vec::new())) };
    }
    fn reciprocal(p: &[F], t: &[F]) -> Vec<F> {
        let total = p.len();
        let mut out = vec![ZERO; total];
        if total == 0 {
            return out;
        }
        out[0] = ONE;
        RECIP_BUF.with(|cell| {
            let mut bufs = cell.borrow_mut();
            let (a_buf, b_buf) = &mut *bufs;
            if a_buf.len() < 2 * total {
                a_buf.resize(2 * total, ZERO);
                b_buf.resize(2 * total, ZERO);
            }
            #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
            let use512 = !cfg!(test) || std::env::var_os("BALANCED_SCALAR").is_none();
            let mut m = 2;
            while m <= total {
                let half = m / 2;
                let a = &mut a_buf[..2 * m];
                let b = &mut b_buf[..2 * m];
                a.fill(ZERO);
                b[..m].copy_from_slice(&p[..m]);
                b[m..].fill(ZERO);
                for i in 0..half {
                    let v = out[i];
                    a[2 * i] = v * v;
                }
                spectrum(a, t);
                spectrum(b, t);
                #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
                if use512 {
                    unsafe {
                        packed512::mul_slices_inplace(a, b);
                    }
                } else {
                    for (x, y) in a.iter_mut().zip(b.iter()) {
                        *x = *x * *y;
                    }
                }
                #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq")))]
                for (x, y) in a.iter_mut().zip(b.iter()) {
                    *x = *x * *y;
                }
                invert(a, t);
                out[..m].copy_from_slice(&a[..m]);
                m *= 2;
            }
        });
        out
    }

#[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
mod packed512 {
    use super::{F, lower};
    use std::arch::x86_64::*;
    type V = __m512i;

    #[inline(always)]
    unsafe fn table512() -> V {
        unsafe {
            let t128 = _mm_setr_epi8(
                0, 27, 45, 54, 90, 65, 119, 108, -81, -76, -126, -103, -11, -18, -40, -61,
            );
            _mm512_broadcast_i32x4(t128)
        }
    }

    #[inline(always)]
    unsafe fn mul_vec(x: V, y: V, _r27: V, ov_table: V) -> V {
        unsafe {
            let a = _mm512_clmulepi64_epi128::<0x00>(x, y);
            let b = _mm512_clmulepi64_epi128::<0x11>(x, y);
            let lo = _mm512_unpacklo_epi64(a, b);
            let hi = _mm512_unpackhi_epi64(a, b);
            let s1 = _mm512_slli_epi64::<1>(hi);
            let s3 = _mm512_slli_epi64::<3>(hi);
            let s4 = _mm512_slli_epi64::<4>(hi);
            let ov = _mm512_shuffle_epi8(ov_table, _mm512_srli_epi64::<60>(hi));
            let t0 = _mm512_ternarylogic_epi64::<0x96>(lo, hi, s1);
            let t1 = _mm512_ternarylogic_epi64::<0x96>(s3, s4, ov);
            _mm512_xor_si512(t0, t1)
        }
    }

    #[inline(always)]
    unsafe fn mul_c(x: V, c: F, r27: V, table: V) -> V {
        unsafe { mul_vec(x, _mm512_set1_epi64(c.0 as i64), r27, table) }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn fft512<const OP: usize>(a: &mut [V], t: &[F]) {
        unsafe {
            let n = a.len();
            if n <= 1 {
                return;
            }
            let r27 = _mm512_set1_epi64(27);
            let tab = table512();
            let log = n.trailing_zeros() as usize;

            if OP == 0 {
                let mut rem = log;
                if log > 10 {
                    if ((rem - 10) & 1) == 1 {
                        let h = 1 << (rem - 1);
                        let (lo, hi) = a.split_at_mut(h);
                        for j in 0..h {
                            hi[j] = _mm512_xor_si512(hi[j], lo[j]);
                        }
                        rem -= 1;
                    }
                    while rem > 10 {
                        let h = 1 << (rem - 2);
                        {
                            let c_r = _mm512_set1_epi64(t[2].0 as i64);
                            let p = a.as_mut_ptr();
                            for j in 0..h {
                                let x0 = *p.add(j);
                                let mut x1 = *p.add(h + j);
                                let mut x2 = *p.add(2 * h + j);
                                let mut x3 = *p.add(3 * h + j);
                                x2 = _mm512_xor_si512(x2, x0);
                                x3 = _mm512_xor_si512(x3, x1);
                                x1 = _mm512_xor_si512(x1, x0);
                                x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                                x3 = _mm512_xor_si512(x3, x2);
                                *p.add(j) = x0;
                                *p.add(h + j) = x1;
                                *p.add(2 * h + j) = x2;
                                *p.add(3 * h + j) = x3;
                            }
                        }
                        for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                            let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                            let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                            let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                            let p = chunk.as_mut_ptr();
                            for j in 0..h {
                                let mut x0 = *p.add(j);
                                let mut x1 = *p.add(h + j);
                                let mut x2 = *p.add(2 * h + j);
                                let mut x3 = *p.add(3 * h + j);
                                x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                                x2 = _mm512_xor_si512(x2, x0);
                                x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                                x3 = _mm512_xor_si512(x3, x1);
                                x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                                x1 = _mm512_xor_si512(x1, x0);
                                x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                                x3 = _mm512_xor_si512(x3, x2);
                                *p.add(j) = x0;
                                *p.add(h + j) = x1;
                                *p.add(2 * h + j) = x2;
                                *p.add(3 * h + j) = x3;
                            }
                        }
                        rem -= 2;
                    }
                    fft512::<0>(&mut a[..1024], t);
                    for (tile_idx, tile) in a.chunks_exact_mut(1024).enumerate().skip(1) {
                        for step in (0..5).rev() {
                            let h = 1 << (2 * step);
                            let g_base = tile_idx << (8 - 2 * step);
                            for (lg, chunk) in tile.chunks_exact_mut(4 * h).enumerate() {
                                let g = g_base + lg;
                                let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                                let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                                let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                                let p = chunk.as_mut_ptr();
                                for j in 0..h {
                                    let mut x0 = *p.add(j);
                                    let mut x1 = *p.add(h + j);
                                    let mut x2 = *p.add(2 * h + j);
                                    let mut x3 = *p.add(3 * h + j);
                                    x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                                    x2 = _mm512_xor_si512(x2, x0);
                                    x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                                    x3 = _mm512_xor_si512(x3, x1);
                                    x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                                    x1 = _mm512_xor_si512(x1, x0);
                                    x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                                    x3 = _mm512_xor_si512(x3, x2);
                                    *p.add(j) = x0;
                                    *p.add(h + j) = x1;
                                    *p.add(2 * h + j) = x2;
                                    *p.add(3 * h + j) = x3;
                                }
                            }
                        }
                    }
                    return;
                }
                if rem > 2 && (rem & 1) == 1 {
                    let h = 1 << (rem - 1);
                    let (lo, hi) = a.split_at_mut(h);
                    for j in 0..h {
                        hi[j] = _mm512_xor_si512(hi[j], lo[j]);
                    }
                    rem -= 1;
                }
                while rem >= 4 {
                    let h = 1 << (rem - 2);
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let p = a.as_mut_ptr();
                        for j in 0..h {
                            let x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            x2 = _mm512_xor_si512(x2, x0);
                            x3 = _mm512_xor_si512(x3, x1);
                            x1 = _mm512_xor_si512(x1, x0);
                            x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                            x3 = _mm512_xor_si512(x3, x2);
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    }
                    for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let p = chunk.as_mut_ptr();
                        for j in 0..h {
                            let mut x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                            x2 = _mm512_xor_si512(x2, x0);
                            x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                            x3 = _mm512_xor_si512(x3, x1);
                            x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                            x1 = _mm512_xor_si512(x1, x0);
                            x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                            x3 = _mm512_xor_si512(x3, x2);
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    }
                    rem -= 2;
                }
                if rem == 2 {
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let (x0, mut x1, mut x2, mut x3) = (a[0], a[1], a[2], a[3]);
                        x2 = _mm512_xor_si512(x2, x0);
                        x3 = _mm512_xor_si512(x3, x1);
                        x1 = _mm512_xor_si512(x1, x0);
                        x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                        x3 = _mm512_xor_si512(x3, x2);
                        a[0] = x0; a[1] = x1; a[2] = x2; a[3] = x3;
                    }
                    for (g, chunk) in a.chunks_exact_mut(4).enumerate().skip(1) {
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let (mut x0, mut x1, mut x2, mut x3) = (chunk[0], chunk[1], chunk[2], chunk[3]);
                        x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                        x2 = _mm512_xor_si512(x2, x0);
                        x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                        x3 = _mm512_xor_si512(x3, x1);
                        x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                        x1 = _mm512_xor_si512(x1, x0);
                        x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                        x3 = _mm512_xor_si512(x3, x2);
                        chunk[0] = x0; chunk[1] = x1; chunk[2] = x2; chunk[3] = x3;
                    }
                } else if rem == 1 {
                    a[1] = _mm512_xor_si512(a[1], a[0]);
                }
            } else if OP == 3 {
                let mut rem = log;
                if log > 10 {
                    if ((rem - 10) & 1) == 1 {
                        let h = 1 << (rem - 1);
                        let (lo, hi) = a.split_at_mut(h);
                        for j in 0..h {
                            lo[j] = _mm512_xor_si512(lo[j], hi[j]);
                        }
                        rem -= 1;
                    }
                    while rem > 10 {
                        let h = 1 << (rem - 2);
                        {
                            let c_r = _mm512_set1_epi64(t[2].0 as i64);
                            let p = a.as_mut_ptr();
                            for j in 0..h {
                                let mut x0 = *p.add(j);
                                let mut x1 = *p.add(h + j);
                                let mut x2 = *p.add(2 * h + j);
                                let mut x3 = *p.add(3 * h + j);
                                x0 = _mm512_xor_si512(x0, x2);
                                x1 = _mm512_xor_si512(x1, x3);
                                x0 = _mm512_xor_si512(x0, x1);
                                x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                                x2 = _mm512_xor_si512(x2, x3);
                                *p.add(j) = x0;
                                *p.add(h + j) = x1;
                                *p.add(2 * h + j) = x2;
                                *p.add(3 * h + j) = x3;
                            }
                        }
                        for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                            let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                            let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                            let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                            let p = chunk.as_mut_ptr();
                            for j in 0..h {
                                let mut x0 = *p.add(j);
                                let mut x1 = *p.add(h + j);
                                let mut x2 = *p.add(2 * h + j);
                                let mut x3 = *p.add(3 * h + j);
                                x2 = _mm512_xor_si512(x2, mul_vec(x0, c0, r27, tab));
                                x0 = _mm512_xor_si512(x0, x2);
                                x3 = _mm512_xor_si512(x3, mul_vec(x1, c0, r27, tab));
                                x1 = _mm512_xor_si512(x1, x3);
                                x1 = _mm512_xor_si512(x1, mul_vec(x0, c_l, r27, tab));
                                x0 = _mm512_xor_si512(x0, x1);
                                x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                                x2 = _mm512_xor_si512(x2, x3);
                                *p.add(j) = x0;
                                *p.add(h + j) = x1;
                                *p.add(2 * h + j) = x2;
                                *p.add(3 * h + j) = x3;
                            }
                        }
                        rem -= 2;
                    }
                    fft512::<3>(&mut a[..1024], t);
                    for (tile_idx, tile) in a.chunks_exact_mut(1024).enumerate().skip(1) {
                        for step in (0..5).rev() {
                            let h = 1 << (2 * step);
                            let g_base = tile_idx << (8 - 2 * step);
                            for (lg, chunk) in tile.chunks_exact_mut(4 * h).enumerate() {
                                let g = g_base + lg;
                                let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                                let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                                let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                                let p = chunk.as_mut_ptr();
                                for j in 0..h {
                                    let mut x0 = *p.add(j);
                                    let mut x1 = *p.add(h + j);
                                    let mut x2 = *p.add(2 * h + j);
                                    let mut x3 = *p.add(3 * h + j);
                                    x2 = _mm512_xor_si512(x2, mul_vec(x0, c0, r27, tab));
                                    x0 = _mm512_xor_si512(x0, x2);
                                    x3 = _mm512_xor_si512(x3, mul_vec(x1, c0, r27, tab));
                                    x1 = _mm512_xor_si512(x1, x3);
                                    x1 = _mm512_xor_si512(x1, mul_vec(x0, c_l, r27, tab));
                                    x0 = _mm512_xor_si512(x0, x1);
                                    x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                                    x2 = _mm512_xor_si512(x2, x3);
                                    *p.add(j) = x0;
                                    *p.add(h + j) = x1;
                                    *p.add(2 * h + j) = x2;
                                    *p.add(3 * h + j) = x3;
                                }
                            }
                        }
                    }
                    return;
                }
                if rem > 2 && (rem & 1) == 1 {
                    let h = 1 << (rem - 1);
                    let (lo, hi) = a.split_at_mut(h);
                    for j in 0..h {
                        lo[j] = _mm512_xor_si512(lo[j], hi[j]);
                    }
                    rem -= 1;
                }
                while rem >= 4 {
                    let h = 1 << (rem - 2);
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let p = a.as_mut_ptr();
                        for j in 0..h {
                            let mut x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            x0 = _mm512_xor_si512(x0, x2);
                            x1 = _mm512_xor_si512(x1, x3);
                            x0 = _mm512_xor_si512(x0, x1);
                            x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                            x2 = _mm512_xor_si512(x2, x3);
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    }
                    for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let p = chunk.as_mut_ptr();
                        for j in 0..h {
                            let mut x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            x2 = _mm512_xor_si512(x2, mul_vec(x0, c0, r27, tab));
                            x0 = _mm512_xor_si512(x0, x2);
                            x3 = _mm512_xor_si512(x3, mul_vec(x1, c0, r27, tab));
                            x1 = _mm512_xor_si512(x1, x3);
                            x1 = _mm512_xor_si512(x1, mul_vec(x0, c_l, r27, tab));
                            x0 = _mm512_xor_si512(x0, x1);
                            x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                            x2 = _mm512_xor_si512(x2, x3);
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    }
                    rem -= 2;
                }
                if rem == 2 {
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let mut x0 = a[0];
                        let mut x1 = a[1];
                        let mut x2 = a[2];
                        let mut x3 = a[3];
                        x0 = _mm512_xor_si512(x0, x2);
                        x1 = _mm512_xor_si512(x1, x3);
                        x0 = _mm512_xor_si512(x0, x1);
                        x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                        x2 = _mm512_xor_si512(x2, x3);
                        a[0] = x0; a[1] = x1; a[2] = x2; a[3] = x3;
                    }
                    for (g, chunk) in a.chunks_exact_mut(4).enumerate().skip(1) {
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let mut x0 = chunk[0];
                        let mut x1 = chunk[1];
                        let mut x2 = chunk[2];
                        let mut x3 = chunk[3];
                        x2 = _mm512_xor_si512(x2, mul_vec(x0, c0, r27, tab));
                        x0 = _mm512_xor_si512(x0, x2);
                        x3 = _mm512_xor_si512(x3, mul_vec(x1, c0, r27, tab));
                        x1 = _mm512_xor_si512(x1, x3);
                        x1 = _mm512_xor_si512(x1, mul_vec(x0, c_l, r27, tab));
                        x0 = _mm512_xor_si512(x0, x1);
                        x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                        x2 = _mm512_xor_si512(x2, x3);
                        chunk[0] = x0; chunk[1] = x1; chunk[2] = x2; chunk[3] = x3;
                    }
                } else if rem == 1 {
                    a[0] = _mm512_xor_si512(a[0], a[1]);
                }
            } else {
                let mut done = 0;
                if log > 10 {
                    fft512::<OP>(&mut a[..1024], t);
                    for (tile_idx, tile) in a.chunks_exact_mut(1024).enumerate().skip(1) {
                        for step in 0..5 {
                            let h = 1 << (2 * step);
                            let g_base = tile_idx << (8 - 2 * step);
                            for (lg, chunk) in tile.chunks_exact_mut(4 * h).enumerate() {
                                let g = g_base + lg;
                                let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                                let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                                let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                                let p = chunk.as_mut_ptr();
                                for j in 0..h {
                                    let mut x0 = *p.add(j);
                                    let mut x1 = *p.add(h + j);
                                    let mut x2 = *p.add(2 * h + j);
                                    let mut x3 = *p.add(3 * h + j);
                                    if OP == 1 {
                                        x1 = _mm512_xor_si512(x1, x0);
                                        x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                                        x3 = _mm512_xor_si512(x3, x2);
                                        x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                                        x2 = _mm512_xor_si512(x2, x0);
                                        x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                                        x3 = _mm512_xor_si512(x3, x1);
                                        x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                                    } else {
                                        x0 = _mm512_xor_si512(x0, x1);
                                        x1 = _mm512_xor_si512(x1, mul_vec(x0, c_l, r27, tab));
                                        x2 = _mm512_xor_si512(x2, x3);
                                        x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                                        x0 = _mm512_xor_si512(x0, x2);
                                        x2 = _mm512_xor_si512(x2, mul_vec(x0, c0, r27, tab));
                                        x1 = _mm512_xor_si512(x1, x3);
                                        x3 = _mm512_xor_si512(x3, mul_vec(x1, c0, r27, tab));
                                    }
                                    *p.add(j) = x0;
                                    *p.add(h + j) = x1;
                                    *p.add(2 * h + j) = x2;
                                    *p.add(3 * h + j) = x3;
                                }
                            }
                        }
                    }
                    done = 10;
                } else if log >= 2 {
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let mut x0 = a[0];
                        let mut x1 = a[1];
                        let mut x2 = a[2];
                        let mut x3 = a[3];
                        if OP == 1 {
                            x1 = _mm512_xor_si512(x1, x0);
                            x3 = _mm512_xor_si512(x3, x2);
                            x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                            x2 = _mm512_xor_si512(x2, x0);
                            x3 = _mm512_xor_si512(x3, x1);
                        } else {
                            x0 = _mm512_xor_si512(x0, x1);
                            x2 = _mm512_xor_si512(x2, x3);
                            x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                            x0 = _mm512_xor_si512(x0, x2);
                            x1 = _mm512_xor_si512(x1, x3);
                        }
                        a[0] = x0; a[1] = x1; a[2] = x2; a[3] = x3;
                    }
                    for (g, chunk) in a.chunks_exact_mut(4).enumerate().skip(1) {
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let mut x0 = chunk[0];
                        let mut x1 = chunk[1];
                        let mut x2 = chunk[2];
                        let mut x3 = chunk[3];
                        if OP == 1 {
                            x1 = _mm512_xor_si512(x1, x0);
                            x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                            x3 = _mm512_xor_si512(x3, x2);
                            x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                            x2 = _mm512_xor_si512(x2, x0);
                            x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                            x3 = _mm512_xor_si512(x3, x1);
                            x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                        } else {
                            x0 = _mm512_xor_si512(x0, x1);
                            x1 = _mm512_xor_si512(x1, mul_vec(x0, c_l, r27, tab));
                            x2 = _mm512_xor_si512(x2, x3);
                            x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                            x0 = _mm512_xor_si512(x0, x2);
                            x2 = _mm512_xor_si512(x2, mul_vec(x0, c0, r27, tab));
                            x1 = _mm512_xor_si512(x1, x3);
                            x3 = _mm512_xor_si512(x3, mul_vec(x1, c0, r27, tab));
                        }
                        chunk[0] = x0; chunk[1] = x1; chunk[2] = x2; chunk[3] = x3;
                    }
                    done = 2;
                }
                while done + 2 <= log {
                    let h = 1 << done;
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let p = a.as_mut_ptr();
                        for j in 0..h {
                            let mut x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            if OP == 1 {
                                x1 = _mm512_xor_si512(x1, x0);
                                x3 = _mm512_xor_si512(x3, x2);
                                x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                                x2 = _mm512_xor_si512(x2, x0);
                                x3 = _mm512_xor_si512(x3, x1);
                            } else {
                                x0 = _mm512_xor_si512(x0, x1);
                                x2 = _mm512_xor_si512(x2, x3);
                                x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                                x0 = _mm512_xor_si512(x0, x2);
                                x1 = _mm512_xor_si512(x1, x3);
                            }
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    }
                    for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let p = chunk.as_mut_ptr();
                        for j in 0..h {
                            let mut x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            if OP == 1 {
                                x1 = _mm512_xor_si512(x1, x0);
                                x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                                x3 = _mm512_xor_si512(x3, x2);
                                x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                                x2 = _mm512_xor_si512(x2, x0);
                                x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                                x3 = _mm512_xor_si512(x3, x1);
                                x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                            } else {
                                x0 = _mm512_xor_si512(x0, x1);
                                x1 = _mm512_xor_si512(x1, mul_vec(x0, c_l, r27, tab));
                                x2 = _mm512_xor_si512(x2, x3);
                                x3 = _mm512_xor_si512(x3, mul_vec(x2, c_r, r27, tab));
                                x0 = _mm512_xor_si512(x0, x2);
                                x2 = _mm512_xor_si512(x2, mul_vec(x0, c0, r27, tab));
                                x1 = _mm512_xor_si512(x1, x3);
                                x3 = _mm512_xor_si512(x3, mul_vec(x1, c0, r27, tab));
                            }
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    }
                    done += 2;
                }
                if done < log {
                    let h = 1 << done;
                    let (lo, hi) = a.split_at_mut(h);
                    if OP == 1 {
                        for j in 0..h {
                            hi[j] = _mm512_xor_si512(hi[j], lo[j]);
                        }
                    } else {
                        for j in 0..h {
                            lo[j] = _mm512_xor_si512(lo[j], hi[j]);
                        }
                    }
                }
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub unsafe fn fft_horizontal<const DOWN: bool>(a: &mut [F], t: &[F]) {
        unsafe {
            let n = a.len();
            if n <= 1 {
                return;
            }
            let r27 = _mm512_set1_epi64(27);
            let tab = table512();
            let mut h = if DOWN { n / 2 } else { 1 };
            while h > 0 && h < n {
                if h >= 8 {
                    {
                        let p = a.as_mut_ptr() as *mut i64;
                        let mut j = 0;
                        while j < h {
                            let x = _mm512_loadu_si512(p.add(j) as *const _);
                            let y = _mm512_loadu_si512(p.add(h + j) as *const _);
                            _mm512_storeu_si512(p.add(h + j) as *mut _, _mm512_xor_si512(x, y));
                            j += 8;
                        }
                    }
                    for (i, block) in a.chunks_exact_mut(2 * h).enumerate().skip(1) {
                        let vc = _mm512_set1_epi64(t[2 * i].0 as i64);
                        let p = block.as_mut_ptr() as *mut i64;
                        let mut j = 0;
                        while j < h {
                            let mut x = _mm512_loadu_si512(p.add(j) as *const _);
                            let mut y = _mm512_loadu_si512(p.add(h + j) as *const _);
                            if DOWN {
                                x = _mm512_xor_si512(x, mul_vec(y, vc, r27, tab));
                                y = _mm512_xor_si512(y, x);
                            } else {
                                y = _mm512_xor_si512(y, x);
                                x = _mm512_xor_si512(x, mul_vec(y, vc, r27, tab));
                            }
                            _mm512_storeu_si512(p.add(j) as *mut _, x);
                            _mm512_storeu_si512(p.add(h + j) as *mut _, y);
                            j += 8;
                        }
                    }
                } else {
                    {
                        let (lo, hi) = a[..2 * h].split_at_mut(h);
                        for (x, y) in lo.iter_mut().zip(hi) {
                            *y += *x;
                        }
                    }
                    for (i, block) in a.chunks_exact_mut(2 * h).enumerate().skip(1) {
                        let c = t[2 * i];
                        let (lo, hi) = block.split_at_mut(h);
                        for (x, y) in lo.iter_mut().zip(hi) {
                            if DOWN {
                                *x += *y * c;
                                *y += *x;
                            } else {
                                *y += *x;
                                *x += *y * c;
                            }
                        }
                    }
                }
                h = if DOWN { h / 2 } else { h * 2 };
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub unsafe fn mul_slices(dst: &mut [F], u: &[F], v: &[F]) {
        unsafe {
            let n = dst.len();
            let r27 = _mm512_set1_epi64(27);
            let tab = table512();
            let mut j = 0;
            while j + 8 <= n {
                let xu = _mm512_loadu_si512(u.as_ptr().add(j) as *const _);
                let xv = _mm512_loadu_si512(v.as_ptr().add(j) as *const _);
                _mm512_storeu_si512(dst.as_mut_ptr().add(j) as *mut _, mul_vec(xu, xv, r27, tab));
                j += 8;
            }
            while j < n {
                dst[j] = u[j] * v[j];
                j += 1;
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub unsafe fn mul_slices_inplace(a: &mut [F], b: &[F]) {
        unsafe {
            let n = a.len();
            let r27 = _mm512_set1_epi64(27);
            let tab = table512();
            let mut j = 0;
            while j + 8 <= n {
                let xa = _mm512_loadu_si512(a.as_ptr().add(j) as *const _);
                let xb = _mm512_loadu_si512(b.as_ptr().add(j) as *const _);
                _mm512_storeu_si512(a.as_mut_ptr().add(j) as *mut _, mul_vec(xa, xb, r27, tab));
                j += 8;
            }
            while j < n {
                a[j] = a[j] * b[j];
                j += 1;
            }
        }
    }

    #[inline(always)]
    unsafe fn fft512_tile1(tile: &mut [V], t: &[F], tile_offset: usize, r27: V, tab: V) {
        unsafe {
            let n = tile.len();
            let log = n.trailing_zeros() as usize;
            let mut done = 0;
            if log >= 2 {
                let g_base = tile_offset >> 2;
                for (g_loc, chunk) in tile.chunks_exact_mut(4).enumerate() {
                    let g = g_base + g_loc;
                    let x0 = chunk[0];
                    let mut x1 = chunk[1];
                    let mut x2 = chunk[2];
                    let mut x3 = chunk[3];
                    if g == 0 {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        x1 = _mm512_xor_si512(x1, x0);
                        x3 = _mm512_xor_si512(x3, x2);
                        x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                        x2 = _mm512_xor_si512(x2, x0);
                        x3 = _mm512_xor_si512(x3, x1);
                        chunk[0] = x0;
                    } else {
                        let mut x0 = x0;
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        x1 = _mm512_xor_si512(x1, x0);
                        x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                        x3 = _mm512_xor_si512(x3, x2);
                        x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                        x2 = _mm512_xor_si512(x2, x0);
                        x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                        x3 = _mm512_xor_si512(x3, x1);
                        x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                        chunk[0] = x0;
                    }
                    chunk[1] = x1;
                    chunk[2] = x2;
                    chunk[3] = x3;
                }
                done = 2;
            }
            while done + 2 <= log {
                let h = 1 << done;
                let g_base = tile_offset / (4 * h);
                for (g_loc, chunk) in tile.chunks_exact_mut(4 * h).enumerate() {
                    let g = g_base + g_loc;
                    let p = chunk.as_mut_ptr();
                    if g == 0 {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        for j in 0..h {
                            let x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            x1 = _mm512_xor_si512(x1, x0);
                            x3 = _mm512_xor_si512(x3, x2);
                            x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                            x2 = _mm512_xor_si512(x2, x0);
                            x3 = _mm512_xor_si512(x3, x1);
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    } else {
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        for j in 0..h {
                            let mut x0 = *p.add(j);
                            let mut x1 = *p.add(h + j);
                            let mut x2 = *p.add(2 * h + j);
                            let mut x3 = *p.add(3 * h + j);
                            x1 = _mm512_xor_si512(x1, x0);
                            x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                            x3 = _mm512_xor_si512(x3, x2);
                            x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                            x2 = _mm512_xor_si512(x2, x0);
                            x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                            x3 = _mm512_xor_si512(x3, x1);
                            x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                            *p.add(j) = x0;
                            *p.add(h + j) = x1;
                            *p.add(2 * h + j) = x2;
                            *p.add(3 * h + j) = x3;
                        }
                    }
                }
                done += 2;
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn fft512_top1(a: &mut [V], t: &[F], start_done: usize) {
        unsafe {
            let n = a.len();
            let log = n.trailing_zeros() as usize;
            let r27 = _mm512_set1_epi64(27);
            let tab = table512();
            let mut done = start_done;
            while done + 2 <= log {
                let h = 1 << done;
                {
                    let c_r = _mm512_set1_epi64(t[2].0 as i64);
                    let p = a.as_mut_ptr();
                    for j in 0..h {
                        let x0 = *p.add(j);
                        let mut x1 = *p.add(h + j);
                        let mut x2 = *p.add(2 * h + j);
                        let mut x3 = *p.add(3 * h + j);
                        x1 = _mm512_xor_si512(x1, x0);
                        x3 = _mm512_xor_si512(x3, x2);
                        x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                        x2 = _mm512_xor_si512(x2, x0);
                        x3 = _mm512_xor_si512(x3, x1);
                        *p.add(j) = x0;
                        *p.add(h + j) = x1;
                        *p.add(2 * h + j) = x2;
                        *p.add(3 * h + j) = x3;
                    }
                }
                for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                    let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                    let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                    let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                    let p = chunk.as_mut_ptr();
                    for j in 0..h {
                        let mut x0 = *p.add(j);
                        let mut x1 = *p.add(h + j);
                        let mut x2 = *p.add(2 * h + j);
                        let mut x3 = *p.add(3 * h + j);
                        x1 = _mm512_xor_si512(x1, x0);
                        x0 = _mm512_xor_si512(x0, mul_vec(x1, c_l, r27, tab));
                        x3 = _mm512_xor_si512(x3, x2);
                        x2 = _mm512_xor_si512(x2, mul_vec(x3, c_r, r27, tab));
                        x2 = _mm512_xor_si512(x2, x0);
                        x0 = _mm512_xor_si512(x0, mul_vec(x2, c0, r27, tab));
                        x3 = _mm512_xor_si512(x3, x1);
                        x1 = _mm512_xor_si512(x1, mul_vec(x3, c0, r27, tab));
                        *p.add(j) = x0;
                        *p.add(h + j) = x1;
                        *p.add(2 * h + j) = x2;
                        *p.add(3 * h + j) = x3;
                    }
                }
                done += 2;
            }
            if done < log {
                let h = 1 << done;
                let (lo, hi) = a.split_at_mut(h);
                for j in 0..h {
                    hi[j] = _mm512_xor_si512(hi[j], lo[j]);
                }
            }
        }
    }

    #[inline(always)]
    fn lower_offsets(h: usize, out: &mut [usize; 16]) -> (usize, usize) {
        let mut cnt = 0;
        let mut max_d = 0;
        lower(h, |d| {
            out[cnt] = d;
            cnt += 1;
            if d > max_d {
                max_d = d;
            }
        });
        (cnt, max_d)
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub unsafe fn expand_horizontal(a: &mut [F]) {
        unsafe {
            let n = a.len();
            if n <= 2048 {
                let mut ds = [0usize; 16];
                let mut h = 2;
                while h < n {
                    let (cnt, max_d) = lower_offsets(h, &mut ds);
                    if cnt > 0 {
                        for chunk in a.chunks_exact_mut(2 * h) {
                            let p = chunk.as_mut_ptr();
                            for j in 1..max_d {
                                let mut acc = (*p.add(j)).0;
                                for &d in &ds[..cnt] {
                                    if j >= d {
                                        acc ^= (*p.add(h + j - d)).0;
                                    }
                                }
                                (*p.add(j)).0 = acc;
                            }
                            let mut j = max_d;
                            while j + 8 <= h {
                                let mut acc = _mm512_loadu_si512(p.add(j) as *const _);
                                for &d in &ds[..cnt] {
                                    acc = _mm512_xor_si512(acc, _mm512_loadu_si512(p.add(h + j - d) as *const _));
                                }
                                _mm512_storeu_si512(p.add(j) as *mut _, acc);
                                j += 8;
                            }
                            while j < h {
                                let mut acc = (*p.add(j)).0;
                                for &d in &ds[..cnt] {
                                    acc ^= (*p.add(h + j - d)).0;
                                }
                                (*p.add(j)).0 = acc;
                                j += 1;
                            }
                            for off in 0..max_d {
                                let mut acc = (*p.add(h + off)).0;
                                for &d in &ds[..cnt] {
                                    if off < d {
                                        acc ^= (*p.add(2 * h + off - d)).0;
                                    }
                                }
                                (*p.add(h + off)).0 = acc;
                            }
                        }
                    }
                    h *= 2;
                }
                return;
            }
            let h = n / 2;
            expand_horizontal(&mut a[..h]);
            expand_horizontal(&mut a[h..]);
            let mut ds = [0usize; 16];
            let (cnt, max_d) = lower_offsets(h, &mut ds);
            if cnt > 0 {
                let p = a.as_mut_ptr();
                for j in 1..max_d {
                    let mut acc = (*p.add(j)).0;
                    for &d in &ds[..cnt] {
                        if j >= d {
                            acc ^= (*p.add(h + j - d)).0;
                        }
                    }
                    (*p.add(j)).0 = acc;
                }
                let mut j = max_d;
                while j + 8 <= h {
                    let mut acc = _mm512_loadu_si512(p.add(j) as *const _);
                    for &d in &ds[..cnt] {
                        acc = _mm512_xor_si512(acc, _mm512_loadu_si512(p.add(h + j - d) as *const _));
                    }
                    _mm512_storeu_si512(p.add(j) as *mut _, acc);
                    j += 8;
                }
                while j < h {
                    let mut acc = (*p.add(j)).0;
                    for &d in &ds[..cnt] {
                        acc ^= (*p.add(h + j - d)).0;
                    }
                    (*p.add(j)).0 = acc;
                    j += 1;
                }
                for off in 0..max_d {
                    let mut acc = (*p.add(h + off)).0;
                    for &d in &ds[..cnt] {
                        if off < d {
                            acc ^= (*p.add(2 * h + off - d)).0;
                        }
                    }
                    (*p.add(h + off)).0 = acc;
                }
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub unsafe fn convert_horizontal_false(a: &mut [F]) {
        unsafe {
            let n = a.len();
            if n <= 1 {
                return;
            }
            let h = n / 2;
            let mut ds = [0usize; 16];
            let (cnt, max_d) = lower_offsets(h, &mut ds);
            if cnt > 0 {
                let p = a.as_mut_ptr();
                // Notice convert<false> runs i from h-1 down to 0: a[i + d] ^= a[h + i]!
                // First update boundary j in [h, h + max_d) BEFORE touching a[0..h] (wait: i goes h-1 down to 0,
                // so boundary updates at i >= h - max_d happen FIRST in convert<false>, meaning smaller i' < i
                // never read those boundary indices i' + h < h + i = j - d + h < j! Even simpler: in convert<false>,
                // as i decreases from h-1 down to 0, when i writes to a[i + d] with i + d >= h, let i' = i + d - h < i!
                // Wait: in convert<false>, i' < i WILL LATER READ a[h + i'] = a[i + d] AFTER i MODIFIED IT!!
                // Good catch! Only `i + d < h` is non-aliased; for the tiny tail `i >= h - max_d` (<= 16 elements!),
                // run the exact sequential scalar loop `for i in ((h - max_d)..h).rev()`, THEN for `j in [1, h)` gather 8-wide!
                let split_i = h.saturating_sub(max_d);
                for i in (split_i..h).rev() {
                    let v = (*p.add(h + i)).0;
                    for &d in &ds[..cnt] {
                        (*p.add(i + d)).0 ^= v;
                    }
                }
                // Now remaining i in 0..split_i ONLY have i + d < split_i + max_d <= h, so they ONLY write to a[0..h)
                // and ONLY read unmodified a[h .. h + split_i)!
                if split_i > 0 {
                    for j in 1..max_d.min(h) {
                        let mut acc = (*p.add(j)).0;
                        for &d in &ds[..cnt] {
                            if j >= d && j - d < split_i {
                                acc ^= (*p.add(h + j - d)).0;
                            }
                        }
                        (*p.add(j)).0 = acc;
                    }
                    let end_vec = split_i; // for j < split_i, j - d < split_i is AUTOMATICALLY true!
                    let mut j = max_d;
                    while j + 8 <= end_vec {
                        let mut acc = _mm512_loadu_si512(p.add(j) as *const _);
                        for &d in &ds[..cnt] {
                            acc = _mm512_xor_si512(acc, _mm512_loadu_si512(p.add(h + j - d) as *const _));
                        }
                        _mm512_storeu_si512(p.add(j) as *mut _, acc);
                        j += 8;
                    }
                    while j < h {
                        let mut acc = (*p.add(j)).0;
                        for &d in &ds[..cnt] {
                            if j >= d && j - d < split_i {
                                acc ^= (*p.add(h + j - d)).0;
                            }
                        }
                        (*p.add(j)).0 = acc;
                        j += 1;
                    }
                }
            }
            if h >= 2 {
                convert_horizontal_false(&mut a[..h]);
                convert_horizontal_false(&mut a[h..]);
            }
        }
    }

    #[inline(always)]
    unsafe fn expand512_step(p: *mut V, h: usize, ds: &[usize], max_d: usize) {
        unsafe {
            for j in 1..max_d {
                let mut acc = *p.add(j);
                for &d in ds {
                    if j >= d {
                        acc = _mm512_xor_si512(acc, *p.add(h + j - d));
                    }
                }
                *p.add(j) = acc;
            }
            for j in max_d..h {
                let mut acc = *p.add(j);
                for &d in ds {
                    acc = _mm512_xor_si512(acc, *p.add(h + j - d));
                }
                *p.add(j) = acc;
            }
            for off in 0..max_d {
                let mut acc = *p.add(h + off);
                for &d in ds {
                    if off < d {
                        acc = _mm512_xor_si512(acc, *p.add(2 * h + off - d));
                    }
                }
                *p.add(h + off) = acc;
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn expand512(a: &mut [V]) {
        unsafe {
            let n = a.len();
            let mut ds = [0usize; 16];
            if n <= 1024 {
                let mut h = 2;
                while h < n {
                    let (cnt, max_d) = lower_offsets(h, &mut ds);
                    if cnt > 0 {
                        for chunk in a.chunks_exact_mut(2 * h) {
                            expand512_step(chunk.as_mut_ptr(), h, &ds[..cnt], max_d);
                        }
                    }
                    h *= 2;
                }
                return;
            }
            let h = n / 2;
            expand512(&mut a[..h]);
            expand512(&mut a[h..]);
            let (cnt, max_d) = lower_offsets(h, &mut ds);
            if cnt > 0 {
                expand512_step(a.as_mut_ptr(), h, &ds[..cnt], max_d);
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn convert512(a: &mut [V]) {
        unsafe {
            let n = a.len();
            if n <= 1024 {
                let mut h = n / 2;
                while h >= 2 {
                    for chunk in a.chunks_exact_mut(2 * h) {
                        let p = chunk.as_mut_ptr();
                        for i in (0..h).rev() {
                            let mut acc = *p.add(i + h);
                            lower(h, |d| {
                                acc = _mm512_xor_si512(acc, *p.add(i + d));
                            });
                            *p.add(i + h) = acc;
                        }
                    }
                    h /= 2;
                }
                return;
            }
            let h = n / 2;
            if h.ilog2() > 0 {
                let p = a.as_mut_ptr();
                for i in (0..h).rev() {
                    let mut acc = *p.add(i + h);
                    lower(h, |d| {
                        acc = _mm512_xor_si512(acc, *p.add(i + d));
                    });
                    *p.add(i + h) = acc;
                }
            }
            convert512(&mut a[..h]);
            convert512(&mut a[h..]);
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn descend512(
        data: &mut [V],
        tmp: &mut [V],
        layers_flat: &[F],
        layer_stride: usize,
        t: &[F],
        depth: usize,
        offset: usize,
        r27: V,
        tab: V,
    ) {
        unsafe {
            let n = data.len();
            debug_assert_eq!(n, 2 << depth);
            if n <= 1024 {
                for d in (0..=depth).rev() {
                    let h = 1 << d;
                    let layer_slice = &layers_flat[d * layer_stride + 2 * offset..][..2 * n];
                    if h == 1 {
                        for (x, pair) in data.chunks_exact_mut(2).zip(layer_slice.chunks_exact(4)) {
                            let (a, b) = (x[0], x[1]);
                            x[0] = _mm512_xor_si512(b, mul_c(a, pair[2], r27, tab));
                            x[1] = _mm512_xor_si512(b, mul_c(a, pair[0], r27, tab));
                        }
                        continue;
                    }
                    if h == 2 {
                        for (x, pair) in data.chunks_exact_mut(4).zip(layer_slice.chunks_exact(8)) {
                            let (a, b, c, d0) = (x[0], x[1], x[2], x[3]);
                            for (dst, src) in [(0, 4), (2, 0)] {
                                let p0 = pair[src];
                                let pq = pair[src + 1];
                                let q0 = p0 + pq;
                                x[dst] = _mm512_xor_si512(
                                    c,
                                    _mm512_xor_si512(
                                        mul_c(a, p0, r27, tab),
                                        mul_c(b, q0, r27, tab),
                                    ),
                                );
                                x[dst + 1] = _mm512_xor_si512(
                                    d0,
                                    _mm512_xor_si512(
                                        mul_c(b, pq, r27, tab),
                                        mul_c(c, q0, r27, tab),
                                    ),
                                );
                            }
                        }
                        continue;
                    }
                    if h == 4 {
                        let c2 = _mm512_set1_epi64(t[2].0 as i64);
                        let c4 = _mm512_set1_epi64(t[4].0 as i64);
                        let c6 = _mm512_set1_epi64(t[6].0 as i64);
                        for (x, pair) in data.chunks_exact_mut(8).zip(layer_slice.chunks_exact(16)) {
                            let (mut x0, mut x1, mut x2, mut x3) = (x[0], x[1], x[2], x[3]);
                            let (mut x4, mut x5, mut x6, mut x7) = (x[4], x[5], x[6], x[7]);
                            x0 = _mm512_xor_si512(x0, x4);
                            x1 = _mm512_xor_si512(x1, x5);
                            x2 = _mm512_xor_si512(x2, x6);
                            x3 = _mm512_xor_si512(x3, x7);

                            x0 = _mm512_xor_si512(x0, x2);
                            x1 = _mm512_xor_si512(x1, x3);
                            x0 = _mm512_xor_si512(x0, x1);
                            x3 = _mm512_xor_si512(x3, mul_vec(x2, c2, r27, tab));
                            x2 = _mm512_xor_si512(x2, x3);

                            x6 = _mm512_xor_si512(x6, mul_vec(x4, c2, r27, tab));
                            x4 = _mm512_xor_si512(x4, x6);
                            x7 = _mm512_xor_si512(x7, mul_vec(x5, c2, r27, tab));
                            x5 = _mm512_xor_si512(x5, x7);
                            x5 = _mm512_xor_si512(x5, mul_vec(x4, c4, r27, tab));
                            x4 = _mm512_xor_si512(x4, x5);
                            x7 = _mm512_xor_si512(x7, mul_vec(x6, c6, r27, tab));
                            x6 = _mm512_xor_si512(x6, x7);

                            let (mut u0, mut u1, mut u2, mut u3) = (
                                mul_c(x0, pair[0], r27, tab),
                                mul_c(x1, pair[1], r27, tab),
                                mul_c(x2, pair[2], r27, tab),
                                mul_c(x3, pair[3], r27, tab),
                            );
                            let (mut u4, mut u5, mut u6, mut u7) = (
                                mul_c(x4, pair[4], r27, tab),
                                mul_c(x5, pair[5], r27, tab),
                                mul_c(x6, pair[6], r27, tab),
                                mul_c(x7, pair[7], r27, tab),
                            );
                            x0 = mul_c(x0, pair[8], r27, tab);
                            x1 = mul_c(x1, pair[9], r27, tab);
                            x2 = mul_c(x2, pair[10], r27, tab);
                            x3 = mul_c(x3, pair[11], r27, tab);
                            x4 = mul_c(x4, pair[12], r27, tab);
                            x5 = mul_c(x5, pair[13], r27, tab);
                            x6 = mul_c(x6, pair[14], r27, tab);
                            x7 = mul_c(x7, pair[15], r27, tab);

                            x0 = _mm512_xor_si512(x0, x1);
                            x2 = _mm512_xor_si512(x2, x3);
                            x3 = _mm512_xor_si512(x3, mul_vec(x2, c2, r27, tab));
                            x0 = _mm512_xor_si512(x0, x2);
                            x1 = _mm512_xor_si512(x1, x3);

                            x4 = _mm512_xor_si512(x4, x5);
                            x5 = _mm512_xor_si512(x5, mul_vec(x4, c4, r27, tab));
                            x6 = _mm512_xor_si512(x6, x7);
                            x7 = _mm512_xor_si512(x7, mul_vec(x6, c6, r27, tab));
                            x4 = _mm512_xor_si512(x4, x6);
                            x6 = _mm512_xor_si512(x6, mul_vec(x4, c2, r27, tab));
                            x5 = _mm512_xor_si512(x5, x7);
                            x7 = _mm512_xor_si512(x7, mul_vec(x5, c2, r27, tab));

                            x[0] = _mm512_xor_si512(x0, x4);
                            x[1] = _mm512_xor_si512(x1, x5);
                            x[2] = _mm512_xor_si512(x2, x6);
                            x[3] = _mm512_xor_si512(x3, x7);

                            u0 = _mm512_xor_si512(u0, u1);
                            u2 = _mm512_xor_si512(u2, u3);
                            u3 = _mm512_xor_si512(u3, mul_vec(u2, c2, r27, tab));
                            u0 = _mm512_xor_si512(u0, u2);
                            u1 = _mm512_xor_si512(u1, u3);

                            u4 = _mm512_xor_si512(u4, u5);
                            u5 = _mm512_xor_si512(u5, mul_vec(u4, c4, r27, tab));
                            u6 = _mm512_xor_si512(u6, u7);
                            u7 = _mm512_xor_si512(u7, mul_vec(u6, c6, r27, tab));
                            u4 = _mm512_xor_si512(u4, u6);
                            u6 = _mm512_xor_si512(u6, mul_vec(u4, c2, r27, tab));
                            u5 = _mm512_xor_si512(u5, u7);
                            u7 = _mm512_xor_si512(u7, mul_vec(u5, c2, r27, tab));

                            x[4] = _mm512_xor_si512(u0, u4);
                            x[5] = _mm512_xor_si512(u1, u5);
                            x[6] = _mm512_xor_si512(u2, u6);
                            x[7] = _mm512_xor_si512(u3, u7);
                        }
                        continue;
                    }
                    for (x, pair) in data.chunks_exact_mut(2 * h).zip(layer_slice.chunks_exact(4 * h)) {
                        let (u, v) = pair.split_at(2 * h);
                        fft512::<3>(x, t);
                        for j in 0..2 * h {
                            let xj = x[j];
                            tmp[j] = mul_c(xj, u[j], r27, tab);
                            x[j] = mul_c(xj, v[j], r27, tab);
                        }
                        fft512::<2>(x, t);
                        fft512::<2>(&mut tmp[..2 * h], t);
                        x[h..].copy_from_slice(&tmp[..h]);
                    }
                }
                return;
            }
            let h = 1 << depth;
            let pair = &layers_flat[depth * layer_stride + 2 * offset..][..4 * h];
            let (u, v) = pair.split_at(2 * h);
            fft512::<3>(data, t);
            for j in 0..2 * h {
                let xj = data[j];
                tmp[j] = mul_c(xj, u[j], r27, tab);
                data[j] = mul_c(xj, v[j], r27, tab);
            }
            fft512::<2>(data, t);
            fft512::<2>(&mut tmp[..2 * h], t);
            data[h..].copy_from_slice(&tmp[..h]);
            descend512(&mut data[..h], tmp, layers_flat, layer_stride, t, depth - 1, offset, r27, tab);
            descend512(&mut data[h..], tmp, layers_flat, layer_stride, t, depth - 1, offset + h, r27, tab);
        }
    }

    #[inline(always)]
    unsafe fn mul_half_vec(x: V, y: V, ov_table: V) -> V {
        unsafe {
            // Single-VPCLMULQDQ 4-lane multiply on even qword lanes (0, 2, 4, 6), zero vpermt2q shuffles!
            let prod = _mm512_clmulepi64_epi128::<0x00>(x, y);
            let hi = _mm512_bsrli_epi128::<8>(prod);
            let s1 = _mm512_slli_epi64::<1>(hi);
            let s3 = _mm512_slli_epi64::<3>(hi);
            let s4 = _mm512_slli_epi64::<4>(hi);
            let ov = _mm512_shuffle_epi8(ov_table, _mm512_srli_epi64::<60>(hi));
            let t0 = _mm512_ternarylogic_epi64::<0x96>(prod, hi, s1);
            let t1 = _mm512_ternarylogic_epi64::<0x96>(s3, s4, ov);
            _mm512_xor_si512(t0, t1)
        }
    }

    #[inline(always)]
    unsafe fn mul_half_c(x: V, c: F, table: V) -> V {
        unsafe { mul_half_vec(x, _mm512_set1_epi64(c.0 as i64), table) }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn fft512_half<const OP: usize>(a: &mut [V], t: &[F]) {
        unsafe {
            let n = a.len();
            if n <= 1 {
                return;
            }
            let tab = table512();
            let log = n.trailing_zeros() as usize;
            if OP == 3 {
                let mut rem = log;
                if log > 10 {
                    if ((rem - 10) & 1) == 1 {
                        let h = 1 << (rem - 1);
                        let (lo, hi) = a.split_at_mut(h);
                        for j in 0..h {
                            lo[j] = _mm512_xor_si512(lo[j], hi[j]);
                        }
                        rem -= 1;
                    }
                    while rem > 10 {
                        let h = 1 << (rem - 2);
                        {
                            let c_r = _mm512_set1_epi64(t[2].0 as i64);
                            let p = a.as_mut_ptr();
                            for j in 0..h {
                                let (mut x0, mut x1, mut x2, mut x3) = (*p.add(j), *p.add(h + j), *p.add(2 * h + j), *p.add(3 * h + j));
                                x0 = _mm512_xor_si512(x0, x2);
                                x1 = _mm512_xor_si512(x1, x3);
                                x0 = _mm512_xor_si512(x0, x1);
                                x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                                x2 = _mm512_xor_si512(x2, x3);
                                *p.add(j) = x0; *p.add(h + j) = x1; *p.add(2 * h + j) = x2; *p.add(3 * h + j) = x3;
                            }
                        }
                        for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                            let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                            let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                            let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                            let p = chunk.as_mut_ptr();
                            for j in 0..h {
                                let (mut x0, mut x1, mut x2, mut x3) = (*p.add(j), *p.add(h + j), *p.add(2 * h + j), *p.add(3 * h + j));
                                x2 = _mm512_xor_si512(x2, mul_half_vec(x0, c0, tab));
                                x0 = _mm512_xor_si512(x0, x2);
                                x3 = _mm512_xor_si512(x3, mul_half_vec(x1, c0, tab));
                                x1 = _mm512_xor_si512(x1, x3);
                                x1 = _mm512_xor_si512(x1, mul_half_vec(x0, c_l, tab));
                                x0 = _mm512_xor_si512(x0, x1);
                                x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                                x2 = _mm512_xor_si512(x2, x3);
                                *p.add(j) = x0; *p.add(h + j) = x1; *p.add(2 * h + j) = x2; *p.add(3 * h + j) = x3;
                            }
                        }
                        rem -= 2;
                    }
                    fft512_half::<3>(&mut a[..1024], t);
                    for (tile_idx, tile) in a.chunks_exact_mut(1024).enumerate().skip(1) {
                        for step in (0..5).rev() {
                            let h = 1 << (2 * step);
                            let g_base = tile_idx << (8 - 2 * step);
                            for (lg, chunk) in tile.chunks_exact_mut(4 * h).enumerate() {
                                let g = g_base + lg;
                                let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                                let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                                let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                                let p = chunk.as_mut_ptr();
                                for j in 0..h {
                                    let (mut x0, mut x1, mut x2, mut x3) = (*p.add(j), *p.add(h + j), *p.add(2 * h + j), *p.add(3 * h + j));
                                    x2 = _mm512_xor_si512(x2, mul_half_vec(x0, c0, tab));
                                    x0 = _mm512_xor_si512(x0, x2);
                                    x3 = _mm512_xor_si512(x3, mul_half_vec(x1, c0, tab));
                                    x1 = _mm512_xor_si512(x1, x3);
                                    x1 = _mm512_xor_si512(x1, mul_half_vec(x0, c_l, tab));
                                    x0 = _mm512_xor_si512(x0, x1);
                                    x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                                    x2 = _mm512_xor_si512(x2, x3);
                                    *p.add(j) = x0; *p.add(h + j) = x1; *p.add(2 * h + j) = x2; *p.add(3 * h + j) = x3;
                                }
                            }
                        }
                    }
                    return;
                }
                if rem > 2 && (rem & 1) == 1 {
                    let h = 1 << (rem - 1);
                    let (lo, hi) = a.split_at_mut(h);
                    for j in 0..h {
                        lo[j] = _mm512_xor_si512(lo[j], hi[j]);
                    }
                    rem -= 1;
                }
                while rem >= 4 {
                    let h = 1 << (rem - 2);
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let p = a.as_mut_ptr();
                        for j in 0..h {
                            let (mut x0, mut x1, mut x2, mut x3) = (*p.add(j), *p.add(h + j), *p.add(2 * h + j), *p.add(3 * h + j));
                            x0 = _mm512_xor_si512(x0, x2);
                            x1 = _mm512_xor_si512(x1, x3);
                            x0 = _mm512_xor_si512(x0, x1);
                            x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                            x2 = _mm512_xor_si512(x2, x3);
                            *p.add(j) = x0; *p.add(h + j) = x1; *p.add(2 * h + j) = x2; *p.add(3 * h + j) = x3;
                        }
                    }
                    for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let p = chunk.as_mut_ptr();
                        for j in 0..h {
                            let (mut x0, mut x1, mut x2, mut x3) = (*p.add(j), *p.add(h + j), *p.add(2 * h + j), *p.add(3 * h + j));
                            x2 = _mm512_xor_si512(x2, mul_half_vec(x0, c0, tab));
                            x0 = _mm512_xor_si512(x0, x2);
                            x3 = _mm512_xor_si512(x3, mul_half_vec(x1, c0, tab));
                            x1 = _mm512_xor_si512(x1, x3);
                            x1 = _mm512_xor_si512(x1, mul_half_vec(x0, c_l, tab));
                            x0 = _mm512_xor_si512(x0, x1);
                            x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                            x2 = _mm512_xor_si512(x2, x3);
                            *p.add(j) = x0; *p.add(h + j) = x1; *p.add(2 * h + j) = x2; *p.add(3 * h + j) = x3;
                        }
                    }
                    rem -= 2;
                }
                if rem == 2 {
                    let c_r = _mm512_set1_epi64(t[2].0 as i64);
                    let (mut x0, mut x1, mut x2, mut x3) = (a[0], a[1], a[2], a[3]);
                    x0 = _mm512_xor_si512(x0, x2);
                    x1 = _mm512_xor_si512(x1, x3);
                    x0 = _mm512_xor_si512(x0, x1);
                    x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                    x2 = _mm512_xor_si512(x2, x3);
                    a[0] = x0; a[1] = x1; a[2] = x2; a[3] = x3;
                    for (g, chunk) in a.chunks_exact_mut(4).enumerate().skip(1) {
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let (mut x0, mut x1, mut x2, mut x3) = (chunk[0], chunk[1], chunk[2], chunk[3]);
                        x2 = _mm512_xor_si512(x2, mul_half_vec(x0, c0, tab));
                        x0 = _mm512_xor_si512(x0, x2);
                        x3 = _mm512_xor_si512(x3, mul_half_vec(x1, c0, tab));
                        x1 = _mm512_xor_si512(x1, x3);
                        x1 = _mm512_xor_si512(x1, mul_half_vec(x0, c_l, tab));
                        x0 = _mm512_xor_si512(x0, x1);
                        x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                        x2 = _mm512_xor_si512(x2, x3);
                        chunk[0] = x0; chunk[1] = x1; chunk[2] = x2; chunk[3] = x3;
                    }
                } else if rem == 1 {
                    a[0] = _mm512_xor_si512(a[0], a[1]);
                }
            } else {
                let mut done = 0;
                if log > 10 {
                    fft512_half::<OP>(&mut a[..1024], t);
                    for (tile_idx, tile) in a.chunks_exact_mut(1024).enumerate().skip(1) {
                        for step in 0..5 {
                            let h = 1 << (2 * step);
                            let g_base = tile_idx << (8 - 2 * step);
                            for (lg, chunk) in tile.chunks_exact_mut(4 * h).enumerate() {
                                let g = g_base + lg;
                                let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                                let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                                let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                                let p = chunk.as_mut_ptr();
                                for j in 0..h {
                                    let mut x0 = *p.add(j);
                                    let mut x1 = *p.add(h + j);
                                    let mut x2 = *p.add(2 * h + j);
                                    let mut x3 = *p.add(3 * h + j);
                                    if OP == 1 {
                                        x1 = _mm512_xor_si512(x1, x0);
                                        x0 = _mm512_xor_si512(x0, mul_half_vec(x1, c_l, tab));
                                        x3 = _mm512_xor_si512(x3, x2);
                                        x2 = _mm512_xor_si512(x2, mul_half_vec(x3, c_r, tab));
                                        x2 = _mm512_xor_si512(x2, x0);
                                        x0 = _mm512_xor_si512(x0, mul_half_vec(x2, c0, tab));
                                        x3 = _mm512_xor_si512(x3, x1);
                                        x1 = _mm512_xor_si512(x1, mul_half_vec(x3, c0, tab));
                                    } else {
                                        x0 = _mm512_xor_si512(x0, x1);
                                        x1 = _mm512_xor_si512(x1, mul_half_vec(x0, c_l, tab));
                                        x2 = _mm512_xor_si512(x2, x3);
                                        x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                                        x0 = _mm512_xor_si512(x0, x2);
                                        x2 = _mm512_xor_si512(x2, mul_half_vec(x0, c0, tab));
                                        x1 = _mm512_xor_si512(x1, x3);
                                        x3 = _mm512_xor_si512(x3, mul_half_vec(x1, c0, tab));
                                    }
                                    *p.add(j) = x0;
                                    *p.add(h + j) = x1;
                                    *p.add(2 * h + j) = x2;
                                    *p.add(3 * h + j) = x3;
                                }
                            }
                        }
                    }
                    done = 10;
                } else if log >= 2 {
                    let c_r = _mm512_set1_epi64(t[2].0 as i64);
                    let (mut x0, mut x1, mut x2, mut x3) = (a[0], a[1], a[2], a[3]);
                    if OP == 1 {
                        x1 = _mm512_xor_si512(x1, x0);
                        x3 = _mm512_xor_si512(x3, x2);
                        x2 = _mm512_xor_si512(x2, mul_half_vec(x3, c_r, tab));
                        x2 = _mm512_xor_si512(x2, x0);
                        x3 = _mm512_xor_si512(x3, x1);
                    } else {
                        x0 = _mm512_xor_si512(x0, x1);
                        x2 = _mm512_xor_si512(x2, x3);
                        x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                        x0 = _mm512_xor_si512(x0, x2);
                        x1 = _mm512_xor_si512(x1, x3);
                    }
                    a[0] = x0; a[1] = x1; a[2] = x2; a[3] = x3;
                    for (g, chunk) in a.chunks_exact_mut(4).enumerate().skip(1) {
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let (mut x0, mut x1, mut x2, mut x3) = (chunk[0], chunk[1], chunk[2], chunk[3]);
                        if OP == 1 {
                            x1 = _mm512_xor_si512(x1, x0);
                            x0 = _mm512_xor_si512(x0, mul_half_vec(x1, c_l, tab));
                            x3 = _mm512_xor_si512(x3, x2);
                            x2 = _mm512_xor_si512(x2, mul_half_vec(x3, c_r, tab));
                            x2 = _mm512_xor_si512(x2, x0);
                            x0 = _mm512_xor_si512(x0, mul_half_vec(x2, c0, tab));
                            x3 = _mm512_xor_si512(x3, x1);
                            x1 = _mm512_xor_si512(x1, mul_half_vec(x3, c0, tab));
                        } else {
                            x0 = _mm512_xor_si512(x0, x1);
                            x1 = _mm512_xor_si512(x1, mul_half_vec(x0, c_l, tab));
                            x2 = _mm512_xor_si512(x2, x3);
                            x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                            x0 = _mm512_xor_si512(x0, x2);
                            x2 = _mm512_xor_si512(x2, mul_half_vec(x0, c0, tab));
                            x1 = _mm512_xor_si512(x1, x3);
                            x3 = _mm512_xor_si512(x3, mul_half_vec(x1, c0, tab));
                        }
                        chunk[0] = x0; chunk[1] = x1; chunk[2] = x2; chunk[3] = x3;
                    }
                    done = 2;
                }
                while done + 2 <= log {
                    let h = 1 << done;
                    {
                        let c_r = _mm512_set1_epi64(t[2].0 as i64);
                        let p = a.as_mut_ptr();
                        for j in 0..h {
                            let (mut x0, mut x1, mut x2, mut x3) = (*p.add(j), *p.add(h + j), *p.add(2 * h + j), *p.add(3 * h + j));
                            if OP == 1 {
                                x1 = _mm512_xor_si512(x1, x0);
                                x3 = _mm512_xor_si512(x3, x2);
                                x2 = _mm512_xor_si512(x2, mul_half_vec(x3, c_r, tab));
                                x2 = _mm512_xor_si512(x2, x0);
                                x3 = _mm512_xor_si512(x3, x1);
                            } else {
                                x0 = _mm512_xor_si512(x0, x1);
                                x2 = _mm512_xor_si512(x2, x3);
                                x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                                x0 = _mm512_xor_si512(x0, x2);
                                x1 = _mm512_xor_si512(x1, x3);
                            }
                            *p.add(j) = x0; *p.add(h + j) = x1; *p.add(2 * h + j) = x2; *p.add(3 * h + j) = x3;
                        }
                    }
                    for (g, chunk) in a.chunks_exact_mut(4 * h).enumerate().skip(1) {
                        let c_l = _mm512_set1_epi64(t[4 * g].0 as i64);
                        let c_r = _mm512_set1_epi64(t[4 * g + 2].0 as i64);
                        let c0 = _mm512_set1_epi64(t[2 * g].0 as i64);
                        let p = chunk.as_mut_ptr();
                        for j in 0..h {
                            let (mut x0, mut x1, mut x2, mut x3) = (*p.add(j), *p.add(h + j), *p.add(2 * h + j), *p.add(3 * h + j));
                            if OP == 1 {
                                x1 = _mm512_xor_si512(x1, x0);
                                x0 = _mm512_xor_si512(x0, mul_half_vec(x1, c_l, tab));
                                x3 = _mm512_xor_si512(x3, x2);
                                x2 = _mm512_xor_si512(x2, mul_half_vec(x3, c_r, tab));
                                x2 = _mm512_xor_si512(x2, x0);
                                x0 = _mm512_xor_si512(x0, mul_half_vec(x2, c0, tab));
                                x3 = _mm512_xor_si512(x3, x1);
                                x1 = _mm512_xor_si512(x1, mul_half_vec(x3, c0, tab));
                            } else {
                                x0 = _mm512_xor_si512(x0, x1);
                                x1 = _mm512_xor_si512(x1, mul_half_vec(x0, c_l, tab));
                                x2 = _mm512_xor_si512(x2, x3);
                                x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c_r, tab));
                                x0 = _mm512_xor_si512(x0, x2);
                                x2 = _mm512_xor_si512(x2, mul_half_vec(x0, c0, tab));
                                x1 = _mm512_xor_si512(x1, x3);
                                x3 = _mm512_xor_si512(x3, mul_half_vec(x1, c0, tab));
                            }
                            *p.add(j) = x0; *p.add(h + j) = x1; *p.add(2 * h + j) = x2; *p.add(3 * h + j) = x3;
                        }
                    }
                    done += 2;
                }
                if done < log {
                    let h = 1 << done;
                    let (lo, hi) = a.split_at_mut(h);
                    if OP == 1 {
                        for j in 0..h {
                            hi[j] = _mm512_xor_si512(hi[j], lo[j]);
                        }
                    } else {
                        for j in 0..h {
                            lo[j] = _mm512_xor_si512(lo[j], hi[j]);
                        }
                    }
                }
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn descend512_half(
        data: &mut [V],
        tmp: &mut [V],
        layers_flat: &[F],
        layer_stride: usize,
        t: &[F],
        depth: usize,
        offset: usize,
        tab: V,
    ) {
        unsafe {
            let n = data.len();
            if n <= 1024 {
                for d in (0..=depth).rev() {
                    let h = 1 << d;
                    let layer_slice = &layers_flat[d * layer_stride + 2 * offset..][..2 * n];
                    if h == 1 {
                        for (x, pair) in data.chunks_exact_mut(2).zip(layer_slice.chunks_exact(4)) {
                            let (a, b) = (x[0], x[1]);
                            x[0] = _mm512_xor_si512(b, mul_half_c(a, pair[2], tab));
                            x[1] = _mm512_xor_si512(b, mul_half_c(a, pair[0], tab));
                        }
                        continue;
                    }
                    if h == 2 {
                        for (x, pair) in data.chunks_exact_mut(4).zip(layer_slice.chunks_exact(8)) {
                            let (a, b, c, d0) = (x[0], x[1], x[2], x[3]);
                            for (dst, src) in [(0, 4), (2, 0)] {
                                let p0 = pair[src];
                                let pq = pair[src + 1];
                                let q0 = p0 + pq;
                                x[dst] = _mm512_ternarylogic_epi64::<0x96>(c, mul_half_c(a, p0, tab), mul_half_c(b, q0, tab));
                                x[dst + 1] = _mm512_ternarylogic_epi64::<0x96>(d0, mul_half_c(b, pq, tab), mul_half_c(c, q0, tab));
                            }
                        }
                        continue;
                    }
                    if h == 4 {
                        let c2 = _mm512_set1_epi64(t[2].0 as i64);
                        let c4 = _mm512_set1_epi64(t[4].0 as i64);
                        let c6 = _mm512_set1_epi64(t[6].0 as i64);
                        for (x, pair) in data.chunks_exact_mut(8).zip(layer_slice.chunks_exact(16)) {
                            let (mut x0, mut x1, mut x2, mut x3) = (x[0], x[1], x[2], x[3]);
                            let (mut x4, mut x5, mut x6, mut x7) = (x[4], x[5], x[6], x[7]);
                            x0 = _mm512_xor_si512(x0, x4); x1 = _mm512_xor_si512(x1, x5);
                            x2 = _mm512_xor_si512(x2, x6); x3 = _mm512_xor_si512(x3, x7);
                            x0 = _mm512_xor_si512(x0, x2); x1 = _mm512_xor_si512(x1, x3);
                            x0 = _mm512_xor_si512(x0, x1);
                            x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c2, tab));
                            x2 = _mm512_xor_si512(x2, x3);
                            x6 = _mm512_xor_si512(x6, mul_half_vec(x4, c2, tab)); x4 = _mm512_xor_si512(x4, x6);
                            x7 = _mm512_xor_si512(x7, mul_half_vec(x5, c2, tab)); x5 = _mm512_xor_si512(x5, x7);
                            x5 = _mm512_xor_si512(x5, mul_half_vec(x4, c4, tab)); x4 = _mm512_xor_si512(x4, x5);
                            x7 = _mm512_xor_si512(x7, mul_half_vec(x6, c6, tab)); x6 = _mm512_xor_si512(x6, x7);

                            let (mut u0, mut u1, mut u2, mut u3) = (
                                mul_half_c(x0, pair[0], tab), mul_half_c(x1, pair[1], tab),
                                mul_half_c(x2, pair[2], tab), mul_half_c(x3, pair[3], tab),
                            );
                            let (mut u4, mut u5, mut u6, mut u7) = (
                                mul_half_c(x4, pair[4], tab), mul_half_c(x5, pair[5], tab),
                                mul_half_c(x6, pair[6], tab), mul_half_c(x7, pair[7], tab),
                            );
                            x0 = mul_half_c(x0, pair[8], tab);  x1 = mul_half_c(x1, pair[9], tab);
                            x2 = mul_half_c(x2, pair[10], tab); x3 = mul_half_c(x3, pair[11], tab);
                            x4 = mul_half_c(x4, pair[12], tab); x5 = mul_half_c(x5, pair[13], tab);
                            x6 = mul_half_c(x6, pair[14], tab); x7 = mul_half_c(x7, pair[15], tab);

                            x0 = _mm512_xor_si512(x0, x1); x2 = _mm512_xor_si512(x2, x3);
                            x3 = _mm512_xor_si512(x3, mul_half_vec(x2, c2, tab));
                            x0 = _mm512_xor_si512(x0, x2); x1 = _mm512_xor_si512(x1, x3);
                            x4 = _mm512_xor_si512(x4, x5); x5 = _mm512_xor_si512(x5, mul_half_vec(x4, c4, tab));
                            x6 = _mm512_xor_si512(x6, x7); x7 = _mm512_xor_si512(x7, mul_half_vec(x6, c6, tab));
                            x4 = _mm512_xor_si512(x4, x6); x6 = _mm512_xor_si512(x6, mul_half_vec(x4, c2, tab));
                            x5 = _mm512_xor_si512(x5, x7); x7 = _mm512_xor_si512(x7, mul_half_vec(x5, c2, tab));
                            x[0] = _mm512_xor_si512(x0, x4); x[1] = _mm512_xor_si512(x1, x5);
                            x[2] = _mm512_xor_si512(x2, x6); x[3] = _mm512_xor_si512(x3, x7);

                            u0 = _mm512_xor_si512(u0, u1); u2 = _mm512_xor_si512(u2, u3);
                            u3 = _mm512_xor_si512(u3, mul_half_vec(u2, c2, tab));
                            u0 = _mm512_xor_si512(u0, u2); u1 = _mm512_xor_si512(u1, u3);
                            u4 = _mm512_xor_si512(u4, u5); u5 = _mm512_xor_si512(u5, mul_half_vec(u4, c4, tab));
                            u6 = _mm512_xor_si512(u6, u7); u7 = _mm512_xor_si512(u7, mul_half_vec(u6, c6, tab));
                            u4 = _mm512_xor_si512(u4, u6); u6 = _mm512_xor_si512(u6, mul_half_vec(u4, c2, tab));
                            u5 = _mm512_xor_si512(u5, u7); u7 = _mm512_xor_si512(u7, mul_half_vec(u5, c2, tab));
                            x[4] = _mm512_xor_si512(u0, u4); x[5] = _mm512_xor_si512(u1, u5);
                            x[6] = _mm512_xor_si512(u2, u6); x[7] = _mm512_xor_si512(u3, u7);
                        }
                        continue;
                    }
                    for (x, pair) in data.chunks_exact_mut(2 * h).zip(layer_slice.chunks_exact(4 * h)) {
                        let (u, v) = pair.split_at(2 * h);
                        fft512_half::<3>(x, t);
                        for j in 0..2 * h {
                            let xj = x[j];
                            tmp[j] = mul_half_c(xj, u[j], tab);
                            x[j] = mul_half_c(xj, v[j], tab);
                        }
                        fft512_half::<2>(x, t);
                        fft512_half::<2>(&mut tmp[..2 * h], t);
                        x[h..].copy_from_slice(&tmp[..h]);
                    }
                }
                return;
            }
            let h = 1 << depth;
            let pair = &layers_flat[depth * layer_stride + 2 * offset..][..4 * h];
            let (u, v) = pair.split_at(2 * h);
            fft512_half::<3>(data, t);
            for j in 0..2 * h {
                let xj = data[j];
                tmp[j] = mul_half_c(xj, u[j], tab);
                data[j] = mul_half_c(xj, v[j], tab);
            }
            fft512_half::<2>(data, t);
            fft512_half::<2>(&mut tmp[..2 * h], t);
            data[h..].copy_from_slice(&tmp[..h]);
            descend512_half(&mut data[..h], tmp, layers_flat, layer_stride, t, depth - 1, offset, tab);
            descend512_half(&mut data[h..], tmp, layers_flat, layer_stride, t, depth - 1, offset + h, tab);
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn convert512_false(a: &mut [V]) {
        unsafe {
            let n = a.len();
            if n <= 1024 {
                let mut h = n / 2;
                while h >= 2 {
                    for chunk in a.chunks_exact_mut(2 * h) {
                        let p = chunk.as_mut_ptr();
                        for i in (0..h).rev() {
                            let v = *p.add(h + i);
                            lower(h, |d| {
                                let dst = p.add(i + d);
                                *dst = _mm512_xor_si512(*dst, v);
                            });
                        }
                    }
                    h /= 2;
                }
                return;
            }
            let h = n / 2;
            let p = a.as_mut_ptr();
            for i in (0..h).rev() {
                let v = *p.add(h + i);
                lower(h, |d| {
                    let dst = p.add(i + d);
                    *dst = _mm512_xor_si512(*dst, v);
                });
            }
            convert512_false(&mut a[..h]);
            convert512_false(&mut a[h..]);
        }
    }

    struct Tree8Buf {
        work8: Vec<V>,
        uv8: Vec<V>,
        inv8: Vec<V>,
        a8: Vec<V>,
        b8: Vec<V>,
        layers_all: Vec<F>,
        inv_all: Vec<F>,
        rows_b: Vec<F>,
    }
    impl Tree8Buf {
        const fn new() -> Self {
            Self {
                work8: Vec::new(),
                uv8: Vec::new(),
                inv8: Vec::new(),
                a8: Vec::new(),
                b8: Vec::new(),
                layers_all: Vec::new(),
                inv_all: Vec::new(),
                rows_b: Vec::new(),
            }
        }
        fn clear_allocs(&mut self) {
            *self = Self::new();
        }
    }

    std::thread_local! {
        static SCRATCH512: std::cell::RefCell<Vec<V>> = const { std::cell::RefCell::new(Vec::new()) };
        static TREE8_BUF: std::cell::RefCell<Tree8Buf> = const { std::cell::RefCell::new(Tree8Buf::new()) };
    }

    pub fn shrink_tree8_scratch() {
        TREE8_BUF.with(|cell| cell.borrow_mut().clear_allocs());
        SCRATCH512.with(|cell| *cell.borrow_mut() = Vec::new());
    }

    #[inline(always)]
    unsafe fn scatter_lanes8(src: &[V], dst_all: &mut [F], per_block: usize, off: usize) {
        unsafe {
            let len = src.len();
            let chunks = len / 8;
            for c in 0..chunks {
                let base = 8 * c;
                let mut tile = [[0u64; 8]; 8];
                for r in 0..8 {
                    let lanes: [u64; 8] = std::mem::transmute(src[base + r]);
                    for b in 0..8 {
                        tile[b][r] = lanes[b];
                    }
                }
                for b in 0..8 {
                    let p = dst_all.as_mut_ptr().add(b * per_block + off + base);
                    _mm512_storeu_si512(p as *mut _, _mm512_loadu_si512(tile[b].as_ptr() as *const _));
                }
            }
            for r in (8 * chunks)..len {
                let lanes: [u64; 8] = std::mem::transmute(src[r]);
                for b in 0..8 {
                    dst_all[b * per_block + off + r] = F(lanes[b]);
                }
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub unsafe fn evaluate_blocks8(
        packs8: &[Vec<[u64; 8]>],
        tail4: &[(usize, usize, Vec<[u64; 4]>)],
        width: usize,
        t: &[F],
        points8: &[F],
        on_block: &mut dyn FnMut(usize, &[F]),
    ) {
        unsafe {
            let k = t.len() / 2;
            debug_assert_eq!(points8.len(), 8 * k);
            let log_k = k.trailing_zeros() as usize;
            let per_block = log_k * 2 * k;
            let zero_v = _mm512_setzero_si512();
            let one_v = _mm512_set1_epi64(1);
            let r27 = zero_v;
            let tab = table512();

            TREE8_BUF.with(|cell| {
                let mut tb = cell.borrow_mut();
                if tb.work8.len() < k + 1 {
                    tb.work8.resize(k + 1, zero_v);
                }
                if tb.uv8.len() < 2 * k {
                    tb.uv8.resize(2 * k, zero_v);
                }
                if tb.inv8.len() < 2 * k {
                    tb.inv8.resize(2 * k, zero_v);
                }
                if tb.a8.len() < 2 * k {
                    tb.a8.resize(2 * k, zero_v);
                }
                if tb.b8.len() < 2 * k {
                    tb.b8.resize(2 * k, zero_v);
                }
                if tb.layers_all.len() < 8 * per_block {
                    tb.layers_all.resize(8 * per_block, F(0));
                }
                if tb.inv_all.len() < 8 * 2 * k {
                    tb.inv_all.resize(8 * 2 * k, F(0));
                }
                if tb.rows_b.len() < k * width {
                    tb.rows_b.resize(k * width, F(0));
                }

                let Tree8Buf {
                    work8,
                    uv8,
                    inv8,
                    a8,
                    b8,
                    layers_all,
                    inv_all,
                    rows_b,
                } = &mut *tb;

                for j in 0..k {
                    work8[j] = _mm512_setr_epi64(
                        points8[j].0 as i64,
                        points8[k + j].0 as i64,
                        points8[2 * k + j].0 as i64,
                        points8[3 * k + j].0 as i64,
                        points8[4 * k + j].0 as i64,
                        points8[5 * k + j].0 as i64,
                        points8[6 * k + j].0 as i64,
                        points8[7 * k + j].0 as i64,
                    );
                }

                for depth in 0..log_k {
                    let h = 1 << depth;
                    let depth_off = depth * 2 * k;
                    for (pair_idx, dst) in work8[..k].chunks_exact_mut(2 * h).enumerate() {
                        let (u, v) = uv8[..4 * h].split_at_mut(2 * h);
                        u[..h].copy_from_slice(&dst[..h]);
                        u[h] = one_v;
                        u[h + 1..2 * h].fill(zero_v);
                        v[..h].copy_from_slice(&dst[h..2 * h]);
                        v[h] = one_v;
                        v[h + 1..2 * h].fill(zero_v);
                        fft512::<0>(u, t);
                        fft512::<0>(v, t);
                        for j in 0..2 * h {
                            dst[j] = mul_vec(u[j], v[j], r27, tab);
                        }
                        fft512::<1>(dst, t);
                        scatter_lanes8(&uv8[..4 * h], layers_all, per_block, depth_off + pair_idx * 4 * h);
                    }
                }

                expand512(&mut work8[..k]);
                lower(k, |d| work8[d] = _mm512_xor_si512(work8[d], one_v));
                work8[k] = one_v;
                work8[..=k].reverse();

                inv8[0] = one_v;
                inv8[1..2 * k].fill(zero_v);
                let mut m = 2;
                while m <= k {
                    let half = m / 2;
                    a8[..2 * m].fill(zero_v);
                    for i in 0..half {
                        let v = inv8[i];
                        a8[2 * i] = mul_vec(v, v, r27, tab);
                    }
                    b8[..m].copy_from_slice(&work8[..m]);
                    b8[m..2 * m].fill(zero_v);
                    convert512_false(&mut a8[..2 * m]);
                    fft512::<0>(&mut a8[..2 * m], t);
                    convert512_false(&mut b8[..2 * m]);
                    fft512::<0>(&mut b8[..2 * m], t);
                    for j in 0..2 * m {
                        a8[j] = mul_vec(a8[j], b8[j], r27, tab);
                    }
                    fft512::<1>(&mut a8[..2 * m], t);
                    expand512(&mut a8[..2 * m]);
                    inv8[..m].copy_from_slice(&a8[..m]);
                    m *= 2;
                }
                inv8[k..2 * k].fill(zero_v);
                convert512_false(&mut inv8[..2 * k]);
                fft512::<0>(&mut inv8[..2 * k], t);
                scatter_lanes8(&inv8[..2 * k], inv_all, 2 * k, 0);

                for b in 0..8 {
                    let inv_slice = &inv_all[b * 2 * k..(b + 1) * 2 * k];
                    let layers_slice = if per_block > 0 {
                        &layers_all[b * per_block..(b + 1) * per_block]
                    } else {
                        &[]
                    };
                    let out_rows = &mut rows_b[..k * width];
                    evaluate_packs(packs8, tail4, width, t, inv_slice, layers_slice, log_k, out_rows);
                    on_block(b, out_rows);
                }
            });
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub unsafe fn evaluate_packs(
        packs8: &[Vec<[u64; 8]>],
        tail4: &[(usize, usize, Vec<[u64; 4]>)],
        width: usize,
        t: &[F],
        inverse: &[F],
        layers_flat: &[F],
        log_k: usize,
        rows: &mut [F],
    ) {
        unsafe {
            let k = t.len() / 2;
            let r27 = _mm512_setzero_si512();
            let tab = table512();

            SCRATCH512.with(|cell| {
                let mut sa_vec = cell.borrow_mut();
                if sa_vec.len() < 2 * k {
                    sa_vec.resize(2 * k, _mm512_setzero_si512());
                }
                let scratch = &mut sa_vec[..2 * k];
                const TILE: usize = 1024;

                for (g, pack) in packs8.iter().enumerate() {
                    if 2 * k >= TILE {
                        for (t_idx, (dst_tile, src_tile)) in scratch
                            .chunks_exact_mut(TILE)
                            .zip(pack.chunks_exact(TILE))
                            .enumerate()
                        {
                            let off = t_idx * TILE;
                            let inv_tile = &inverse[off..off + TILE];
                            for j in 0..TILE {
                                let x = _mm512_loadu_si512(src_tile[j].as_ptr() as *const _);
                                dst_tile[j] = mul_c(x, inv_tile[j], r27, tab);
                            }
                            fft512_tile1(dst_tile, t, off, r27, tab);
                        }
                        fft512_top1(scratch, t, 10);
                    } else {
                        for j in 0..2 * k {
                            let x = _mm512_loadu_si512(pack[j].as_ptr() as *const _);
                            scratch[j] = mul_c(x, inverse[j], r27, tab);
                        }
                        fft512::<1>(scratch, t);
                    }
                    expand512(scratch);
                    let (data, tmp) = scratch.split_at_mut(k);
                    convert512(data);
                    if log_k > 0 {
                        descend512(data, tmp, layers_flat, 2 * k, t, log_k - 1, 0, r27, tab);
                    }
                    let base_col = 8 * g;
                    for (row, &y) in rows.chunks_exact_mut(width).zip(data.iter()) {
                        _mm512_storeu_si512(row.as_mut_ptr().add(base_col) as *mut _, y);
                    }
                }

                // Single-VPCLMULQDQ zero-shuffle 4-lane AVX-512 evaluator for <=4 tail columns!
                for (base_col, active_cols, pack4) in tail4 {
                    for j in 0..2 * k {
                        let p = &pack4[j];
                        let x = _mm512_setr_epi64(p[0] as i64, 0, p[1] as i64, 0, p[2] as i64, 0, p[3] as i64, 0);
                        scratch[j] = mul_half_c(x, inverse[j], tab);
                    }
                    fft512_half::<1>(scratch, t);
                    expand512(scratch);
                    let (data, tmp) = scratch.split_at_mut(k);
                    convert512(data);
                    if log_k > 0 {
                        descend512_half(data, tmp, layers_flat, 2 * k, t, log_k - 1, 0, tab);
                    }
                    for (row, &y) in rows.chunks_exact_mut(width).zip(data.iter()) {
                        let arr: [u64; 8] = std::mem::transmute(y);
                        for c in 0..*active_cols {
                            row[*base_col + c] = F(arr[2 * c]);
                        }
                    }
                }
            });
        }
    }
}

    /// Four independent columns use one product tree. Dispatch once per block
/// to keep the portable assembly variant executable on older CPUs.
#[cfg(target_arch = "x86_64")]
mod packed {
    use super::{F, lower};
    use std::arch::x86_64::*;
    type V = __m256i;

    #[inline(always)]
    unsafe fn mul(x: V, c: F) -> V {
        unsafe {
            let y = _mm256_set1_epi64x(c.0 as i64);
            let a = _mm256_clmulepi64_epi128::<0>(x, y);
            let b = _mm256_clmulepi64_epi128::<1>(x, y);
            let lo = _mm256_unpacklo_epi64(a, b);
            let hi = _mm256_unpackhi_epi64(a, b);
            let s1 = _mm256_slli_epi64::<1>(hi);
            let s3 = _mm256_slli_epi64::<3>(hi);
            let s4 = _mm256_slli_epi64::<4>(hi);
            let table = _mm256_setr_epi8(
                0, 27, 45, 54, 90, 65, 119, 108, -81, -76, -126, -103, -11, -18, -40, -61,
                0, 27, 45, 54, 90, 65, 119, 108, -81, -76, -126, -103, -11, -18, -40, -61,
            );
            let ov = _mm256_shuffle_epi8(table, _mm256_srli_epi64::<60>(hi));
            _mm256_xor_si256(
                _mm256_xor_si256(_mm256_xor_si256(lo, hi), _mm256_xor_si256(s1, s3)),
                _mm256_xor_si256(s4, ov),
            )
        }
    }

    #[inline(always)]
    unsafe fn fft<const OP: usize>(a: &mut [V], t: &[F]) {
        unsafe {
            let mut h = if OP == 3 { a.len() / 2 } else { 1 };
            while h > 0 && h < a.len() {
                // The first butterfly group always has twiddle zero.
                let (lo, hi) = a[..2 * h].split_at_mut(h);
                for (x, y) in lo.iter_mut().zip(hi) {
                    if OP == 1 {
                        *y = _mm256_xor_si256(*y, *x);
                    } else {
                        *x = _mm256_xor_si256(*x, *y);
                    }
                }
                for (i, pair) in a.chunks_exact_mut(2 * h).enumerate().skip(1) {
                    let c = t[2 * i];
                    let (l, r) = pair.split_at_mut(h);
                    for (x, y) in l.iter_mut().zip(r) {
                        if OP == 1 {
                            *y = _mm256_xor_si256(*y, *x);
                            *x = _mm256_xor_si256(*x, mul(*y, c));
                        } else if OP == 2 {
                            *x = _mm256_xor_si256(*x, *y);
                            *y = _mm256_xor_si256(*y, mul(*x, c));
                        } else {
                            *y = _mm256_xor_si256(*y, mul(*x, c));
                            *x = _mm256_xor_si256(*x, *y);
                        }
                    }
                }
                h = if OP == 3 { h / 2 } else { h * 2 };
            }
        }
    }

    std::thread_local! {
        static SCRATCH256: std::cell::RefCell<Vec<V>> = const { std::cell::RefCell::new(Vec::new()) };
    }

    #[target_feature(enable = "avx2,vpclmulqdq")]
    unsafe fn expand256(a: &mut [V]) {
        unsafe {
            let n = a.len();
            if n <= 1024 {
                let mut h = 2;
                while h < n {
                    for chunk in a.chunks_exact_mut(2 * h) {
                        for i in 0..h {
                            let v = chunk[i + h];
                            lower(h, |d| chunk[i + d] = _mm256_xor_si256(chunk[i + d], v));
                        }
                    }
                    h *= 2;
                }
                return;
            }
            let h = n / 2;
            expand256(&mut a[..h]);
            expand256(&mut a[h..]);
            if h.ilog2() > 0 {
                for i in 0..h {
                    let v = a[i + h];
                    lower(h, |d| a[i + d] = _mm256_xor_si256(a[i + d], v));
                }
            }
        }
    }

    #[target_feature(enable = "avx2,vpclmulqdq")]
    unsafe fn convert256(a: &mut [V]) {
        unsafe {
            let n = a.len();
            if n <= 1024 {
                let mut h = n / 2;
                while h >= 2 {
                    for chunk in a.chunks_exact_mut(2 * h) {
                        for i in (0..h).rev() {
                            let mut acc = chunk[i + h];
                            lower(h, |d| acc = _mm256_xor_si256(acc, chunk[i + d]));
                            chunk[i + h] = acc;
                        }
                    }
                    h /= 2;
                }
                return;
            }
            let h = n / 2;
            if h.ilog2() > 0 {
                for i in (0..h).rev() {
                    let mut acc = a[i + h];
                    lower(h, |d| acc = _mm256_xor_si256(acc, a[i + d]));
                    a[i + h] = acc;
                }
            }
            convert256(&mut a[..h]);
            convert256(&mut a[h..]);
        }
    }

    #[target_feature(enable = "avx2,vpclmulqdq")]
    unsafe fn descend256(
        data: &mut [V],
        tmp: &mut [V],
        layers_flat: &[F],
        layer_stride: usize,
        t: &[F],
        depth: usize,
        offset: usize,
    ) {
        unsafe {
            let n = data.len();
            if n <= 1024 {
                for d in (0..=depth).rev() {
                    let h = 1 << d;
                    let layer_slice = &layers_flat[d * layer_stride + 2 * offset..][..2 * n];
                    if h == 1 {
                        for (x, pair) in data.chunks_exact_mut(2).zip(layer_slice.chunks_exact(4)) {
                            let (a, b) = (x[0], x[1]);
                            x[0] = _mm256_xor_si256(b, mul(a, pair[2]));
                            x[1] = _mm256_xor_si256(b, mul(a, pair[0]));
                        }
                        continue;
                    }
                    if h == 2 {
                        for (x, pair) in data.chunks_exact_mut(4).zip(layer_slice.chunks_exact(8)) {
                            let (a, b, c, d0) = (x[0], x[1], x[2], x[3]);
                            for (dst, src) in [(0, 4), (2, 0)] {
                                let p = pair[src];
                                let pq = pair[src + 1];
                                let q = p + pq;
                                x[dst] = _mm256_xor_si256(c, _mm256_xor_si256(mul(a, p), mul(b, q)));
                                x[dst + 1] = _mm256_xor_si256(d0, _mm256_xor_si256(mul(b, pq), mul(c, q)));
                            }
                        }
                        continue;
                    }
                    for (x, pair) in data.chunks_exact_mut(2 * h).zip(layer_slice.chunks_exact(4 * h)) {
                        let (u, v) = pair.split_at(2 * h);
                        fft::<3>(x, t);
                        for j in 0..2 * h {
                            tmp[j] = mul(x[j], u[j]);
                            x[j] = mul(x[j], v[j]);
                        }
                        fft::<2>(x, t);
                        fft::<2>(&mut tmp[..2 * h], t);
                        x[h..].copy_from_slice(&tmp[..h]);
                    }
                }
                return;
            }
            let h = 1 << depth;
            let pair = &layers_flat[depth * layer_stride + 2 * offset..][..4 * h];
            let (u, v) = pair.split_at(2 * h);
            fft::<3>(data, t);
            for j in 0..2 * h {
                tmp[j] = mul(data[j], u[j]);
                data[j] = mul(data[j], v[j]);
            }
            fft::<2>(data, t);
            fft::<2>(&mut tmp[..2 * h], t);
            data[h..].copy_from_slice(&tmp[..h]);
            descend256(&mut data[..h], tmp, layers_flat, layer_stride, t, depth - 1, offset);
            descend256(&mut data[h..], tmp, layers_flat, layer_stride, t, depth - 1, offset + h);
        }
    }

    // SAFETY: caller checks both features. All vector storage is owned and
    // aligned. Scalar row writes copy only the active lanes in the last pack.
    #[target_feature(enable = "avx2,vpclmulqdq")]
    pub unsafe fn evaluate_packs(
        packs4: &[(usize, usize, Vec<[u64; 4]>)],
        width: usize,
        t: &[F],
        inverse: &[F],
        layers_flat: &[F],
        log_k: usize,
        rows: &mut [F],
    ) {
        unsafe {
            if packs4.is_empty() {
                return;
            }
            let k = t.len() / 2;
            SCRATCH256.with(|cell| {
                let mut scratch_vec = cell.borrow_mut();
                if scratch_vec.len() < 2 * k {
                    scratch_vec.resize(2 * k, _mm256_setzero_si256());
                }
                let scratch = &mut scratch_vec[..2 * k];
                for (base_col, active_cols, pack) in packs4 {
                    for j in 0..2 * k {
                        let x = _mm256_loadu_si256(pack[j].as_ptr() as *const _);
                        scratch[j] = mul(x, inverse[j]);
                    }
                    fft::<1>(scratch, t);
                    expand256(scratch);
                    let (data, tmp) = scratch.split_at_mut(k);
                    convert256(data);
                    if log_k > 0 {
                        descend256(data, tmp, layers_flat, 2 * k, t, log_k - 1, 0);
                    }
                    if *active_cols == 4 {
                        for (row, &y) in rows.chunks_exact_mut(width).zip(data.iter()) {
                            _mm256_storeu_si256(row.as_mut_ptr().add(*base_col) as *mut _, y);
                        }
                    } else {
                        for (row, &y) in rows.chunks_exact_mut(width).zip(data.iter()) {
                            let a: [u64; 4] = std::mem::transmute(y);
                            for j in 0..*active_cols {
                                row[*base_col + j] = F(a[j]);
                            }
                        }
                    }
                }
            });
        }
    }
}

    std::thread_local! {
        static BLOCK_BUF: std::cell::RefCell<(Vec<F>, Vec<F>)> = const { std::cell::RefCell::new((Vec::new(), Vec::new())) };
    }

    pub fn shrink_scratch() {
        BLOCK_BUF.with(|cell| *cell.borrow_mut() = (Vec::new(), Vec::new()));
        RECIP_BUF.with(|cell| *cell.borrow_mut() = (Vec::new(), Vec::new()));
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
        packed512::shrink_tree8_scratch();
    }

    #[allow(dead_code)]
    pub struct Prepared {
        twiddles: Vec<F>,
        columns: Vec<Vec<F>>,
        packs8: Vec<Vec<[u64; 8]>>,
        tail4_for_512: Vec<(usize, usize, Vec<[u64; 4]>)>,
        packs4_all: Vec<(usize, usize, Vec<[u64; 4]>)>,
    }
    impl Prepared {
        pub fn new(columns: &[Vec<F>]) -> Self {
            let k = columns[0].len();
            assert!(k.is_power_of_two() && k <= 65536);
            let t = cantor(2 * k);
            let cols = parallel::map_collect(columns.len(), |i| {
                let mut a = columns[i].clone();
                assert_eq!(a.len(), k);
                monomial(&mut a);
                a.reverse();
                a.resize(2 * k, ZERO);
                spectrum(&mut a, &t);
                a
            });
            let mut packs8 = Vec::new();
            let mut tail4_for_512 = Vec::new();
            let mut col_off = 0;
            for chunk in cols.chunks(8) {
                if chunk.len() == 8 || chunk.len() > 4 {
                    let mut pack = vec![[0u64; 8]; 2 * k];
                    for (lane, col) in chunk.iter().enumerate() {
                        for j in 0..2 * k {
                            pack[j][lane] = col[j].0;
                        }
                    }
                    if chunk.len() == 8 {
                        packs8.push(pack);
                    } else {
                        // Split >4 tail into one 4-pack + one <=4-pack in AVX2 so active_cols is respected!
                        let (lo, hi) = chunk.split_at(4);
                        let mut p_lo = vec![[0u64; 4]; 2 * k];
                        for (lane, col) in lo.iter().enumerate() {
                            for j in 0..2 * k {
                                p_lo[j][lane] = col[j].0;
                            }
                        }
                        tail4_for_512.push((col_off, 4, p_lo));
                        let mut p_hi = vec![[0u64; 4]; 2 * k];
                        for (lane, col) in hi.iter().enumerate() {
                            for j in 0..2 * k {
                                p_hi[j][lane] = col[j].0;
                            }
                        }
                        tail4_for_512.push((col_off + 4, hi.len(), p_hi));
                    }
                } else {
                    let mut p4 = vec![[0u64; 4]; 2 * k];
                    for (lane, col) in chunk.iter().enumerate() {
                        for j in 0..2 * k {
                            p4[j][lane] = col[j].0;
                        }
                    }
                    tail4_for_512.push((col_off, chunk.len(), p4));
                }
                col_off += chunk.len();
            }
            let mut packs4_all = Vec::new();
            for (g, chunk) in cols.chunks(4).enumerate() {
                let mut p4 = vec![[0u64; 4]; 2 * k];
                for (lane, col) in chunk.iter().enumerate() {
                    for j in 0..2 * k {
                        p4[j][lane] = col[j].0;
                    }
                }
                packs4_all.push((4 * g, chunk.len(), p4));
            }
            Self {
                twiddles: t,
                columns: cols,
                packs8,
                tail4_for_512,
                packs4_all,
            }
        }

        /// The product tree needs no differences of points as divisors.
        /// Repeated points and zero are valid and preserve their row indices.
        pub fn block(&self, points: &[F], rows: &mut [F]) {
            let k = points.len();
            let log_k = k.trailing_zeros() as usize;
            let t = &self.twiddles;
            assert_eq!(2 * k, t.len());
            let width = self.columns.len();
            assert_eq!(rows.len(), k * width);
            #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
            let use_avx512 = !cfg!(test) || std::env::var_os("BALANCED_SCALAR").is_none();

            BLOCK_BUF.with(|cell| {
                let mut bufs = cell.borrow_mut();
                let (work_buf, layers_buf) = &mut *bufs;
                work_buf.clear();
                work_buf.extend_from_slice(points);
                let needed_layers = log_k * 2 * k;
                if layers_buf.len() < needed_layers {
                    layers_buf.resize(needed_layers, ZERO);
                }
                let layers_flat = &mut layers_buf[..needed_layers];

                let mut depth = 0;
                let mut h = 1;
                while h < k {
                    let layer = &mut layers_flat[depth * 2 * k..(depth + 1) * 2 * k];
                    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
                    if use_avx512 && 2 * h >= 8 {
                        for (dst, pair) in work_buf[..k]
                            .chunks_exact_mut(2 * h)
                            .zip(layer.chunks_exact_mut(4 * h))
                        {
                            let (u, v) = pair.split_at_mut(2 * h);
                            u[..h].copy_from_slice(&dst[..h]);
                            u[h] = ONE;
                            u[h + 1..].fill(ZERO);
                            v[..h].copy_from_slice(&dst[h..]);
                            v[h] = ONE;
                            v[h + 1..].fill(ZERO);
                            unsafe {
                                packed512::fft_horizontal::<true>(u, t);
                                packed512::fft_horizontal::<true>(v, t);
                                packed512::mul_slices(dst, u, v);
                                packed512::fft_horizontal::<false>(dst, t);
                            }
                        }
                        depth += 1;
                        h *= 2;
                        continue;
                    }
                    for (dst, pair) in work_buf[..k]
                        .chunks_exact_mut(2 * h)
                        .zip(layer.chunks_exact_mut(4 * h))
                    {
                        let (u, v) = pair.split_at_mut(2 * h);
                        u[..h].copy_from_slice(&dst[..h]);
                        u[h] = ONE;
                        u[h + 1..].fill(ZERO);
                        v[..h].copy_from_slice(&dst[h..]);
                        v[h] = ONE;
                        v[h + 1..].fill(ZERO);
                        fft::<EVAL>(u, t);
                        fft::<EVAL>(v, t);
                        for j in 0..2 * h {
                            dst[j] = u[j] * v[j];
                        }
                        fft::<INTERP>(dst, t);
                    }
                    depth += 1;
                    h *= 2;
                }
                expand(&mut work_buf[..k]);
                lower(k, |d| work_buf[d] += ONE);
                work_buf.push(ONE);
                work_buf.reverse();
                let mut inverse = reciprocal(&work_buf[..k], t);
                inverse.resize(2 * k, ZERO);
                spectrum(&mut inverse, t);

                #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
                if use_avx512 {
                    unsafe {
                        packed512::evaluate_packs(&self.packs8, &self.tail4_for_512, width, t, &inverse, layers_flat, log_k, rows);
                    }
                    return;
                }
                #[cfg(target_arch = "x86_64")]
                if (!cfg!(test) || std::env::var_os("BALANCED_SCALAR").is_none())
                    && std::is_x86_feature_detected!("avx2")
                    && std::is_x86_feature_detected!("vpclmulqdq")
                {
                    unsafe {
                        packed::evaluate_packs(&self.packs4_all, width, t, &inverse, layers_flat, log_k, rows);
                    }
                    return;
                }
                let mut scratch = vec![ZERO; 2 * k];
                for (col, prepared) in self.columns.iter().enumerate() {
                    for j in 0..2 * k {
                        scratch[j] = prepared[j] * inverse[j];
                    }
                    invert(&mut scratch, t);
                    let (data, tmp) = scratch.split_at_mut(k);
                    convert::<true>(data);
                    for d in (0..log_k).rev() {
                        let hh = 1 << d;
                        let layer = &layers_flat[d * 2 * k..(d + 1) * 2 * k];
                        for (x, pair) in data.chunks_exact_mut(2 * hh).zip(layer.chunks_exact(4 * hh)) {
                            let (u, v) = pair.split_at(2 * hh);
                            fft::<INTERP_T>(x, t);
                            for j in 0..2 * hh {
                                tmp[j] = x[j] * u[j];
                                x[j] = x[j] * v[j];
                            }
                            fft::<EVAL_T>(x, t);
                            fft::<EVAL_T>(&mut tmp[..2 * hh], t);
                            x[hh..].copy_from_slice(&tmp[..hh]);
                        }
                    }
                    for (row, &y) in rows.chunks_exact_mut(width).zip(data.iter()) {
                        row[col] = y;
                    }
                }
            });
        }

        pub fn blocks8(&self, points8: &[F], mut on_block: impl FnMut(usize, &[F])) {
            let k = self.twiddles.len() / 2;
            let width = self.columns.len();
            assert_eq!(points8.len(), 8 * k);
            #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
            if !cfg!(test) || std::env::var_os("BALANCED_SCALAR").is_none() {
                unsafe {
                    packed512::evaluate_blocks8(
                        &self.packs8,
                        &self.tail4_for_512,
                        width,
                        &self.twiddles,
                        points8,
                        &mut on_block,
                    );
                }
                return;
            }
            let mut rows = vec![ZERO; k * width];
            for b in 0..8 {
                self.block(&points8[b * k..(b + 1) * k], &mut rows);
                on_block(b, &rows);
            }
        }
    }

    #[cfg(test)]
    fn check_block(log: usize) {
        use super::super::{K, Subspace, novel_basis};
        let k = 1 << log;
        let rand = |i: usize| F((i as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15));
        let cols: Vec<Vec<F>> = (0..3)
            .map(|j| (0..k).map(|i| rand(i + j * k)).collect())
            .collect();
        let mut points: Vec<_> = (0..k).map(|i| rand(4 * k + i)).collect();
        points[0] = ZERO;
        points[1] = ONE;
        points[k - 1] = points[2];
        let mut rows = vec![ZERO; 3 * k];
        let prepared = Prepared::new(&cols);
        prepared.block(&points, &mut rows);
        let sp = Subspace::new(log);
        for i in 0..k {
            if k > 256 && i > 4 && i % 2039 != 0 && i < k - 2 {
                continue;
            }
            let xs = novel_basis(&sp.at(K(points[i].0)), k);
            for j in 0..cols.len() {
                let want = cols[j]
                    .iter()
                    .zip(&xs)
                    .fold(ZERO, |a, (&v, x)| a + v * F(x.0));
                assert_eq!(rows[3 * i + j], want, "k={k} row={i} col={j}");
            }
        }
    }
    #[test]
    fn balanced_crt() {
        for j in 2..=8 {
            check_block(j);
        }
        let k = 64usize;
        let rand = |i: usize| F((i as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15));
        let cols: Vec<Vec<F>> = (0..10)
            .map(|j| (0..k).map(|i| rand(i + j * k)).collect())
            .collect();
        let points8: Vec<F> = (0..8 * k).map(|i| rand(99 * k + i)).collect();
        let prepared = Prepared::new(&cols);
        let mut ref_rows = vec![ZERO; 8 * k * 10];
        for b in 0..8 {
            prepared.block(&points8[b * k..(b + 1) * k], &mut ref_rows[b * k * 10..(b + 1) * k * 10]);
        }
        let mut got_rows = vec![ZERO; 8 * k * 10];
        prepared.blocks8(&points8, |b, out| {
            got_rows[b * k * 10..(b + 1) * k * 10].copy_from_slice(out);
        });
        assert_eq!(got_rows, ref_rows, "blocks8 8-way vertical subproduct tree mismatch");
    }
    #[test]
    #[ignore = "full-size CRT product trees"]
    fn balanced_crt_large() {
        for j in [11, 12, 16] {
            check_block(j);
        }
    }
}

/// Flatten the physical B stack into coefficient-major order.
pub fn initial(stack: &[F64]) -> Option<Vec<F128>> {
    let l = &LEVELS[0];
    let k = 1 << l.log_k;
    if stack.len() != k << l.folds {
        return None;
    }
    let mut f = vec![F128::ZERO; stack.len()];
    for (j, col) in stack.chunks_exact(k).enumerate() {
        if j >= 43 || fs6::sub32_l0::WIRE_ZERO_MASK >> j & 1 != 0 {
            if col.iter().any(|&v| v != F64::ZERO) {
                return None;
            }
        } else {
            for (r, &v) in col.iter().enumerate() {
                f[(r << l.folds) + j] = F128::new(v.0, 0);
            }
        }
    }
    Some(f)
}

fn columns(i: usize, f: &[F128]) -> Option<Vec<Vec<F64>>> {
    let l = LEVELS.get(i)?;
    let stride = 1 << l.folds;
    if f.len() % stride != 0 {
        return None;
    }
    let mut cols = vec![Vec::with_capacity(f.len() / stride); l.row_bytes / 8];
    if i == 0 {
        for row in f.chunks_exact(stride) {
            for (j, &v) in row.iter().enumerate() {
                if j >= 43 || fs6::sub32_l0::WIRE_ZERO_MASK >> j & 1 != 0 {
                    if v != F128::ZERO {
                        return None;
                    }
                }
            }
            for (column, r) in cols.iter_mut().zip(fs6::sub32_l0::TERMINAL_RAW_WORDS) {
                let [lo, hi] = row[42 - r].to_limbs();
                if hi != 0 {
                    return None;
                }
                column.push(F64(lo));
            }
        }
    } else {
        for row in f.chunks_exact(stride) {
            for (dst, v) in cols.chunks_exact_mut(2).zip(row) {
                let [lo, hi] = v.to_limbs();
                dst[0].push(F64(lo));
                dst[1].push(F64(hi));
            }
        }
    }
    Some(cols)
}
pub fn expand_row(i: usize, row: &[F64]) -> Option<Vec<F128>> {
    let l = LEVELS.get(i)?;
    if row.len() != l.row_bytes / 8 {
        return None;
    }
    if i == 0 {
        let mut lanes = vec![F128::ZERO; 1 << l.folds];
        for (&v, r) in row.iter().zip(fs6::sub32_l0::TERMINAL_RAW_WORDS) {
            lanes[42 - r] = F128::new(v.0, 0);
        }
        Some(lanes)
    } else {
        Some(
            row.chunks_exact(2)
                .map(|p| F128::new(p[0].0, p[1].0))
                .collect(),
        )
    }
}

pub fn encode(o: &dyn fs6::Oracle, i: usize, f: &[F128], height: usize) -> Option<Vec<F64>> {
    let l = LEVELS.get(i)?;
    let k = f.len() >> l.folds;
    if !k.is_power_of_two()
        || k > 1 << l.log_k
        || height > l.height
        || (1 << height) < k
        || height < 2
    {
        return None;
    }
    let width = l.row_bytes / 8;
    let prepared = crt::Prepared::new(&columns(i, f)?);
    let mut points = vec![F64::ZERO; 1 << height];
    domain::fill(o, i, 0, &mut points)?;
    let mut rows = vec![F64::ZERO; width << height];
    parallel::chunks_mut(&mut rows, width * k, |j, block| {
        prepared.block(&points[j * k..][..k], block)
    });
    Some(rows)
}

#[test]
fn balanced_row_formats() {
    let _domain = verifier::subdomain::enter(true);
    let o = fs6::oracle::Local::keyed(&[0x97; 32]);
    for (i, l) in LEVELS.iter().enumerate() {
        let stride = 1 << l.folds;
        let mut f = vec![F128::ZERO; stride * 32];
        for (j, v) in f.iter_mut().enumerate() {
            let slot = j % stride;
            if i == 0 && (slot >= 43 || fs6::sub32_l0::WIRE_ZERO_MASK >> slot & 1 != 0) {
                continue;
            }
            *v = F128::new(77 * j as u64 + 1, (i * (j + 10)) as u64);
        }
        let rows = encode(&o, i, &f, 7).unwrap();
        for (j, row) in rows.chunks_exact(l.row_bytes / 8).enumerate() {
            let x = domain::point(&o, i, j).unwrap().0;
            let xs = basis(F128::new(x.0, 0), 32);
            let mut expected = vec![F128::ZERO; stride];
            for (r, t) in f.chunks_exact(stride).zip(xs) {
                for (d, v) in expected.iter_mut().zip(r) {
                    *d += *v * t;
                }
            }
            assert_eq!(expand_row(i, row).unwrap(), expected);
        }
        if i == 0 {
            f[13] = F128::ONE;
            assert!(columns(i, &f).is_none());
        }
    }
}

/// Full digests, one root per level. Canonical ascending order within each
/// layer. Repeated positions have one payload but keep their multiplicity
/// in the claim batch.
pub mod tree {
    use super::{F64, LEVELS};
    use fs6::{Digest, Oracle, Trace, merkle::Tree6};
    use std::collections::BTreeMap;
    pub fn opening_bytes(l: &super::Level, pos: &[usize]) -> Option<usize> {
        if pos.len() != l.queries || pos.iter().any(|&p| p >= 1 << l.height) {
            return None;
        }
        let mut nodes = pos.to_vec();
        nodes.sort_unstable();
        nodes.dedup();
        let mut bytes = nodes.len() * l.row_bytes;
        for _ in 0..l.height {
            let children = nodes.len();
            for p in &mut nodes {
                *p /= 2;
            }
            nodes.dedup();
            bytes += 32 * (2 * nodes.len() - children);
        }
        Some(bytes)
    }

    pub struct Commitment {
        level: usize,
        height: usize,
        rows: Option<Vec<F64>>,
        cols: Option<(usize, Vec<Vec<F64>>)>,
        tree: Tree6,
    }
    fn leaf(i: usize, row: &[F64], buf: &mut Vec<u8>) {
        let start = buf.len();
        buf.resize(start + 1 + row.len() * 8, 0);
        buf[start] = i as u8;
        for (out, x) in buf[start+1..].chunks_exact_mut(8).zip(row) {
            out.copy_from_slice(&x.0.to_le_bytes());
        }
    }
    impl Commitment {
        pub fn new(o: &dyn Oracle, i: usize, height: usize, rows: Vec<F64>) -> Option<Self> {
            let l = LEVELS.get(i)?;
            let n = l.row_bytes / 8;
            if height == 0 || height > l.height || rows.len() != n << height {
                return None;
            }
            let tree = Tree6::build(o, height as u32, 0, &|j, b| leaf(i, &rows[j * n..][..n], b));
            Some(Self {
                level: i,
                height,
                rows: Some(rows),
                cols: None,
                tree,
            })
        }
        pub fn encode_and_commit(o: &dyn Oracle, i: usize, f: &[super::F128], height: usize) -> Option<Self> {
            let l = LEVELS.get(i)?;
            let k = f.len() >> l.folds;
            if !k.is_power_of_two()
                || k > 1 << l.log_k
                || height > l.height
                || (1 << height) < k
                || height < 2
            {
                return None;
            }
            let total_blocks = (1usize << height) / k;
            let blocks_per_task = (4096 / k).max(8);
            if total_blocks < blocks_per_task || total_blocks % blocks_per_task != 0 {
                let rows = super::encode(o, i, f, height)?;
                return Self::new(o, i, height, rows);
            }
            let width = l.row_bytes / 8;
            let raw_cols = super::columns(i, f)?;
            let prepared = super::crt::Prepared::new(&raw_cols);
            let mut points = vec![F64::ZERO; 1usize << height];
            super::domain::fill(o, i, 0, &mut points)?;

            let total_rows = 1usize << height;
            let mut level0: Vec<Digest> = Vec::with_capacity(total_rows);
            // SAFETY: Every leaf slot `0..total_rows` is populated by disjoint `blocks_per_task * k` worker tasks
            // before `o.flush_rows()` returns and before `Tree6::from_leaf_digests` reads `level0`.
            unsafe { level0.set_len(total_rows) };
            let level0_ptr = parallel::SendPtr(level0.as_mut_ptr());
            let leaf_len = 1 + 8 * width;
            let num_tasks = total_blocks / blocks_per_task;

            parallel::for_each(num_tasks, |task_idx| {
                let start_block = task_idx * blocks_per_task;
                let mut flush_row = start_block * k;
                let mut buffered = 0usize;
                let mut leaf_buf = vec![0u8; 4096 * leaf_len];

                let flush_leaves = |buf: &[u8], count: usize, row0: usize| {
                    if count == 0 {
                        return;
                    }
                    // SAFETY: `row0 .. row0 + count` lies strictly inside this task's disjoint `[start_block*k .. (start_block+blocks_per_task)*k)` range.
                    let dst = unsafe { level0_ptr.add(row0) };
                    let slice = &buf[..count * leaf_len];
                    if !unsafe { o.submit_rows(dst, count, slice, leaf_len, 0, leaf_len) } {
                        let out_digests = unsafe { std::slice::from_raw_parts_mut(dst, count) };
                        o.ask_rows_here(out_digests, slice, leaf_len, 0, leaf_len);
                    }
                };

                for g in 0..(blocks_per_task / 8) {
                    let b0 = start_block + 8 * g;
                    let pts8 = &points[b0 * k..(b0 + 8) * k];
                    prepared.blocks8(pts8, |_b, block_rows| {
                        let mut done = 0usize;
                        while done < k {
                            let take = (4096 - buffered).min(k - done);
                            for r in 0..take {
                                let dst_leaf = &mut leaf_buf[(buffered + r) * leaf_len..(buffered + r + 1) * leaf_len];
                                dst_leaf[0] = i as u8;
                                let src_row = &block_rows[(done + r) * width..(done + r + 1) * width];
                                #[cfg(target_endian = "little")]
                                unsafe {
                                    std::ptr::copy_nonoverlapping(
                                        src_row.as_ptr().cast::<u8>(),
                                        dst_leaf.as_mut_ptr().add(1),
                                        8 * width,
                                    );
                                }
                                #[cfg(not(target_endian = "little"))]
                                for (out_b, x) in dst_leaf[1..].chunks_exact_mut(8).zip(src_row) {
                                    out_b.copy_from_slice(&x.0.to_le_bytes());
                                }
                            }
                            buffered += take;
                            done += take;
                            if buffered == 4096 {
                                flush_leaves(&leaf_buf, 4096, flush_row);
                                flush_row += 4096;
                                buffered = 0;
                            }
                        }
                    });
                }
                if buffered > 0 {
                    flush_leaves(&leaf_buf, buffered, flush_row);
                }
            });

            drop(points);
            drop(prepared);
            if k > 4096 {
                parallel::for_each(parallel::num_threads(), |_| super::crt::shrink_scratch());
                super::crt::shrink_scratch();
            }
            o.flush_rows();
            let tree = Tree6::from_leaf_digests(o, height as u32, 0, level0);
            let log_k = k.trailing_zeros() as usize;
            Some(Self {
                level: i,
                height,
                rows: None,
                cols: Some((log_k, raw_cols)),
                tree,
            })
        }
        pub fn root(&self) -> Digest {
            self.tree.cap()[0]
        }
        pub fn open(&self, positions: &[usize]) -> Option<Vec<u8>> {
            let rows = self.rows.as_ref()?;
            let width = LEVELS[self.level].row_bytes / 8;
            let mut active = BTreeMap::new();
            for &p in positions {
                if p >= 1 << self.height {
                    return None;
                }
                active.entry(p).or_insert_with(|| self.tree.siblings(p));
            }
            if active.is_empty() {
                return None;
            }
            let mut body = Vec::new();
            for &p in active.keys() {
                for x in &rows[p * width..][..width] {
                    body.extend_from_slice(&x.0.to_le_bytes());
                }
            }
            for d in 0..self.height {
                for (&p, path) in &active {
                    if !active.contains_key(&(p ^ 1)) {
                        body.extend_from_slice(&path[d]);
                    }
                }
                active = active.into_iter().map(|(p, path)| (p / 2, path)).collect();
            }
            Some(body)
        }
        pub fn open_with(&self, o: &dyn Oracle, positions: &[usize]) -> Option<Vec<u8>> {
            if self.rows.is_some() {
                return self.open(positions);
            }
            let (log_k, ref raw_cols) = *self.cols.as_ref()?;
            let k = 1usize << log_k;
            let width = raw_cols.len();
            let mut active = BTreeMap::new();
            for &p in positions {
                if p >= 1 << self.height {
                    return None;
                }
                active.entry(p).or_insert_with(|| self.tree.siblings(p));
            }
            if active.is_empty() {
                return None;
            }
            let uniq: Vec<usize> = active.keys().copied().collect();
            let xs_pts: Vec<F64> = uniq
                .iter()
                .map(|&p| super::domain::point(o, self.level, p).unwrap().0)
                .collect();
            let sp = super::super::Subspace::new(log_k);
            let eval_rows: Vec<Vec<F64>> = parallel::map_collect(uniq.len(), |idx| {
                let xs = super::super::novel_basis(&sp.at(super::super::K(xs_pts[idx].0)), k);
                let mut row = vec![F64::ZERO; width];
                for (dst, col) in row.iter_mut().zip(raw_cols.iter()) {
                    let mut acc = 0u64;
                    for (&c, b) in col.iter().zip(xs.iter()) {
                        acc ^= (c * F64(b.0)).0;
                    }
                    *dst = F64(acc);
                }
                row
            });
            let mut body = Vec::new();
            for row in &eval_rows {
                for x in row {
                    body.extend_from_slice(&x.0.to_le_bytes());
                }
            }
            for d in 0..self.height {
                for (&p, path) in &active {
                    if !active.contains_key(&(p ^ 1)) {
                        body.extend_from_slice(&path[d]);
                    }
                }
                active = active.into_iter().map(|(p, path)| (p / 2, path)).collect();
            }
            Some(body)
        }
    }

    /// Replay from public data alone. Keep the trace in verifier order.
    pub fn verify(
        o: &dyn Oracle,
        i: usize,
        height: usize,
        root: Digest,
        positions: &[usize],
        mut bytes: &[u8],
    ) -> Option<(Vec<Vec<F64>>, Trace)> {
        let l = LEVELS.get(i)?;
        if height == 0 || height > l.height || positions.is_empty() || positions.len() != l.queries
        {
            return None;
        }
        let mut rows = BTreeMap::new();
        let mut trace = Vec::new();
        for &p in positions {
            if p >= 1 << height {
                return None;
            }
            rows.insert(p, Vec::new());
        }
        let mut active = BTreeMap::new();
        for (&p, row) in &mut rows {
            let (raw, rest) = bytes.split_at_checked(l.row_bytes)?;
            bytes = rest;
            for x in raw.chunks_exact(8) {
                row.push(F64(u64::from_le_bytes(x.try_into().ok()?)));
            }
            let mut q = Vec::new();
            leaf(i, row, &mut q);
            let d = o.ask(&q);
            trace.push((q, d));
            active.insert(p, d);
        }
        for _ in 0..height {
            let mut parents = BTreeMap::new();
            for (&p, d) in &active {
                if parents.contains_key(&(p / 2)) {
                    continue;
                }
                let sibling = if let Some(s) = active.get(&(p ^ 1)) {
                    *s
                } else {
                    let (s, rest) = bytes.split_at_checked(32)?;
                    bytes = rest;
                    s.try_into().ok()?
                };
                let q = if p & 1 == 0 {
                    [d.as_slice(), &sibling].concat()
                } else {
                    [sibling.as_slice(), d].concat()
                };
                let a = o.ask(&q);
                parents.insert(p / 2, a);
                trace.push((q, a));
            }
            active = parents;
        }
        if !bytes.is_empty() || active.get(&0) != Some(&root) {
            return None;
        }
        Some((positions.iter().map(|p| rows[p].clone()).collect(), trace))
    }

    #[test]
    fn balanced_multiproof() {
        let o = fs6::oracle::Local::keyed(&[7; 32]);
        for (i, l) in LEVELS.iter().enumerate() {
            let width = l.row_bytes / 8;
            let rows: Vec<_> = (0..128 * width).map(|j| F64(j as u64 + 1)).collect();
            let c = Commitment::new(&o, i, 7, rows.clone()).unwrap();
            let positions: Vec<_> = (0..l.queries)
                .map(|j| [127, 126, 37, 0, 2, 24, 3, 7, 75][j % 9])
                .collect();
            let mut b = c.open(&positions).unwrap();
            let replay = |bytes: &[u8]| verify(&o, i, 7, c.root(), &positions, bytes);
            let (opened, trace) = replay(&b).unwrap();
            for (&p, r) in positions.iter().zip(opened) {
                assert_eq!(r, &rows[p * width..][..width]);
            }
            assert!(trace.iter().all(|(q, a)| o.ask(q) == *a));
            assert!(replay(&b[1..]).is_none());
            for offset in [0, b.len() - 1] {
                b[offset] ^= 1;
                assert!(replay(&b).is_none());
                b[offset] ^= 1;
            }
            b.push(0);
            assert!(replay(&b).is_none());
        }
    }
}

use super::{PClaim, RingMap};
use fs6::{Oracle, Trace};

pub struct Start {
    pub tree: tree::Commitment,
    pub f: Vec<F128>,
}

pub fn commit_stack(o: &dyn Oracle, stack: &[F64]) -> Start {
    let f = initial(stack).expect("nonzero omitted lane");
    let h = LEVELS[0].height;
    Start {
        tree: tree::Commitment::encode_and_commit(o, 0, &f, h).unwrap(),
        f,
    }
}

pub fn bind_stack(tr: &mut Transcript, start: &Start) -> Vec<Sample> {
    tr.absorb_cap(&[start.tree.root()]);
    tr.bind();
    seed_block(tr, &LEVELS[0].blocks[0], LEVELS[0].folds, &start.f)
}

fn weight(claims: &[PClaim], lambda: F128) -> (Vec<F128>, F128) {
    let none = RingMap {
        f: [F128::ZERO; 8],
        g: [F128::ZERO; 8],
    };
    let maps = [none, none];
    let mut w = vec![F128::ZERO; 1 << 22];
    let mut claim = F128::ZERO;
    assert_eq!(super::claim_count(claims), fs6::params::PB_CLAIMS - 2);
    for (c, scale) in claims.iter().zip(super::batch_scales(claims, lambda)) {
        assert!(!matches!(c.weight, super::Weight::Ring { .. }));
        let (off, mu) = c.weight.block();
        let base = off << mu;
        let v = super::block_weight_committed(c, scale, &maps);
        assert!(base + v.len() <= w.len());
        // The layout is lane-major before transposition. Each worker owns a
        // disjoint range of coefficient rows in the dense table.
        parallel::chunks_mut(&mut w, 64 * 512, |tile, block| {
            for j in 0..64 {
                let x = (j << 16) + tile * 512;
                let lo = x.max(base);
                let hi = (x + 512).min(base + v.len());
                for k in lo..hi {
                    block[64 * (k - x) + j] += v[k - base];
                }
            }
        });
        claim += scale * c.batch_value(&maps);
    }
    (w, claim)
}

fn inner(a: &[F128], b: &[F128]) -> F128 {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(F128::ZERO, |z, (&x, &y)| z + x * y)
}

pub fn open_stack(
    tr: &mut Transcript,
    start: Start,
    mut samples: Vec<Sample>,
    claims: &[PClaim],
) -> (Vec<u8>, Trace) {
    assert_eq!(tr.pending(), 0);
    let lambda = F128::from_limbs(tr.ground_t(BATCH_T));
    let (mut w, mut claim) = weight(claims, lambda);
    let Start {
        tree: mut cur,
        mut f,
    } = start;
    assert_eq!(inner(&f, &w), claim, "batched committed stack");
    let mut auth = Trace::new();
    let mut payloads = Vec::new();
    for (i, l) in LEVELS.iter().enumerate() {
        let mut out = prove_folds(tr, l, f, w, claim, samples);
        let mut next = None;
        let high = if i < 2 {
            out.polynomial.split_off(1 << l.log_k)
        } else {
            out.polynomial.clone()
        };
        tr.absorb_e(&high.iter().copied().map(F128::to_limbs).collect::<Vec<_>>());
        f = out.polynomial;
        samples = Vec::new();
        if i < 2 {
            let nl = &LEVELS[i + 1];
            let n = tree::Commitment::encode_and_commit(tr.oracle(), i + 1, &f, nl.height).unwrap();
            tr.absorb_cap(&[n.root()]);
            samples = seed_block(tr, &nl.blocks[0], nl.folds, &f);
            next = Some(n);
        }
        let nonce_bits = [27u32, 23, 26][i];
        let n_draws = [5usize, 3, 2][i];
        let positions = tr.draw_balanced_positions(
            l.height as u32,
            l.queries,
            n_draws,
            l.query_t,
            nonce_bits,
            BELLMAN_TRIES[i],
            0,
            &|pos| tree::opening_bytes(l, pos).unwrap_or(usize::MAX),
        );
        let proof = cur.open_with(tr.oracle(), &positions).unwrap();
        let (opened, trace) =
            tree::verify(tr.oracle(), i, l.height, cur.root(), &positions, &proof).unwrap();
        auth.extend(trace);
        payloads.extend(proof);
        let mut rows = Vec::new();
        for (row, &p) in opened.iter().zip(&positions) {
            let (x, q, d) = domain::point(tr.oracle(), i, p).unwrap();
            auth.push((q.to_vec(), d));
            let y = fold_row(x, &expand_row(i, row).unwrap(), &out.challenges).unwrap();
            rows.push((x, y));
        }
        if i == 2 {
            assert_eq!(inner(&out.weight, &high), out.claim);
            assert!(out.checks.iter().all(|s| s.target == s.evaluate(&high)));
            assert!(
                rows.iter()
                    .all(|&(x, y)| inner(&basis(F128::new(x.0, 0), high.len()), &high) == y)
            );
            break;
        }
        let lambda = F128::from_limbs(tr.draw());
        (w, claim) =
            switch_claim(l, out.weight, out.claim, &out.checks, &high, &rows, lambda).unwrap();
        assert_eq!(inner(&w, &f), claim, "transition after level {i}");
        cur = next.unwrap();
    }
    (payloads, auth)
}

/// Fixed bit widths, little-endian nonce fields. Keep the existing recursive
/// front end's constant and repeated words, then replace the terminal schedule.
pub mod wire {
    use super::{BATCH_T, LEVELS};
    use fs6::diet::WireWord::{self, *};

    fn nonce(t: u64) -> WireWord {
        // At least 36 expected successes in the representable range.
        let trials = (36u128 << 64).div_ceil(t as u128);
        let width = (128 - (trials - 1).leading_zeros()) as usize;
        assert!(width <= 32);
        Nonce(width)
    }
    fn layout() -> Vec<WireWord> {
        let sh = &fs6::params::PB;
        let old = fs6::diet::wire_diet_layout();
        let at = |name| (sh.hdr_len() + fs6::schedule::part_position_b(sh, name).0) / 8;
        let mut v = old[..at("6.1")].to_vec();
        let seed = |v: &mut Vec<WireWord>, b: &super::Block| {
            v.push(nonce(b.seed));
            v.extend(std::iter::repeat_n(Data, 2 * b.active[0]));
        };
        v.extend([Data; 4]);
        seed(&mut v, &LEVELS[0].blocks[0]);
        let old_end = at("6.1") + 4 + 1 + 4;
        v.extend_from_slice(&old[old_end..at("6.5")]);
        v.push(nonce(BATCH_T));
        for (i, l) in LEVELS.iter().enumerate() {
            for (j, b) in l.blocks.iter().enumerate() {
                if j != 0 {
                    seed(&mut v, b);
                }
                for (s, &t) in b.fold.iter().enumerate() {
                    v.extend(std::iter::repeat_n(Data, 8 + 2 * b.active[s]));
                    v.push(nonce(t));
                    if let Some(&next) = b.active.get(s + 1) {
                        v.extend(std::iter::repeat_n(Data, 2 * (next - b.active[s])));
                    }
                }
            }
            v.extend(std::iter::repeat_n(Data, 2 * l.folds));
            if let Some(next) = LEVELS.get(i + 1) {
                v.extend([Data; 4]);
                seed(&mut v, &next.blocks[0]);
            } else {
                v.extend(std::iter::repeat_n(Data, 2 << l.log_k));
            }
            // Keep the certified front offsets fixed even when fewer trials suffice.
            let width = [27, 23, 26][i];
            assert!(matches!(nonce(l.query_t), Nonce(w) if w <= width));
            v.push(Nonce(width));
        }
        v
    }

    pub fn pack(raw: &[u8]) -> Option<Vec<u8>> {
        let schema = layout();
        if raw.len() != schema.len() * 8 {
            return None;
        }
        let mut out = vec![0x53, 0x42, 1];
        let (mut acc, mut bits) = (0u128, 0);
        let mut fields = Vec::new();
        for (word, kind) in raw.chunks_exact(8).zip(schema) {
            let x = u64::from_le_bytes(word.try_into().ok()?);
            match kind {
                Data => out.extend_from_slice(word),
                Const(k) if k == x => (),
                Zero if x == 0 => (),
                Nonce(w) if w <= 64 && (x as u128) >> w == 0 => {
                    acc |= (x as u128) << bits;
                    bits += w;
                    while bits >= 8 {
                        fields.push(acc as u8);
                        acc >>= 8;
                        bits -= 8;
                    }
                }
                _ => return None,
            }
        }
        if bits > 0 {
            fields.push(acc as u8);
        }
        out.extend(fields);
        Some(out)
    }

    pub fn unpack(bytes: &[u8]) -> Option<(Vec<u8>, &[u8])> {
        let schema = layout();
        let data_len = schema.iter().filter(|x| matches!(x, Data)).count() * 8;
        let (mut data, mut rest) = bytes
            .strip_prefix(&[0x53, 0x42, 1])?
            .split_at_checked(data_len)?;
        let mut raw = Vec::with_capacity(schema.len() * 8);
        let (mut acc, mut bits) = (0u128, 0);
        for kind in schema {
            let x = match kind {
                Data => {
                    let (word, tail) = data.split_at_checked(8)?;
                    data = tail;
                    u64::from_le_bytes(word.try_into().ok()?)
                }
                Const(k) => k,
                Zero => 0,
                Nonce(w) => {
                    while bits < w {
                        let (&b, tail) = rest.split_first()?;
                        rest = tail;
                        acc |= (b as u128) << bits;
                        bits += 8;
                    }
                    let val = acc & ((1u128 << w) - 1);
                    acc >>= w;
                    bits -= w;
                    val as u64
                }
                Copy(_) => return None,
            };
            raw.extend_from_slice(&x.to_le_bytes());
        }
        (acc == 0).then_some((raw, rest))
    }

    #[test]
    fn balanced_wire_layout() {
        let mut raw = Vec::new();
        for kind in layout() {
            let x = match kind {
                Data => 0xaabbccddee,
                Const(k) => k,
                Zero => 0,
                Nonce(w) => ((1u128 << w) - 1) as u64,
                Copy(_) => panic!(),
            };
            raw.extend_from_slice(&x.to_le_bytes());
        }
        let mut packed = pack(&raw).unwrap();
        assert_eq!((raw.len(), packed.len()), (14_200, 12_082));
        eprintln!("Balanced front raw={} packed={}", raw.len(), packed.len());
        assert!(unpack(&packed[..packed.len() - 1]).is_none());
        packed.push(33);
        let (expanded, tail) = unpack(&packed).unwrap();
        assert_eq!(expanded, raw);
        assert_eq!(tail, &[33]);
    }

    #[test]
    fn spot12_stage2a_lv331_hjb_windows_and_pack21_default() {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        assert!(primitives::simd::use_pack21_masked_mem());
        assert_eq!(crate::open6::every_hjb_window_multipliers(), [48, 48, 64]);
        assert_eq!(crate::open6::every_hjb_ceilings(), (44_750, 73_050));
    }
}

}
