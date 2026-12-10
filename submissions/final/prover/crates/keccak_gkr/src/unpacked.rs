//! C11 (`proto/b-nopack`): the layer without packing. No RMFE, no product polynomial `U` and no `s`: a claim's point
//! covers every instance variable, and its instance weights are an `eq` like the segment's.
//!
//! A claim on a round's output (`chi` then `iota`) is
//!
//! ```text
//!     value = sum over instances y and segments m of eq(point, (y, m)) * sum_j w[j] * out(y, m)[j]
//! ```
//!
//! `iota` shifts it by `sum_m eq(point_seg, m) * sum_{z in RC} w[z]` (the instance weights sum to one). What is left
//! is `sum_{y,m} eq(point, (y, m)) * Q(y, m)`, `Q = sum_j w[j] (u[j] + (1 + u[j + 1]) u[j + 2])`, degree 2 in each
//! variable: an eq-factored sumcheck over all `n_log + seg_log` variables, `R(2,2)` a round (`eq * h`, `h` quadratic:
//! the group `c = 3`). Then the positions, as the packed layer's step 4 at `kappa = 1`, and `beta`.
//!
//! Prover: the first [`SKIP`] rounds (the instance's low six bits, a witness word) from bit-level sums over
//! `{0, 1, infinity}^6` (729 patterns): at a pattern with an infinity only the product `u[j + 1] u[j + 2]` has a
//! quadratic part, at a binary one `Q`'s bits are `chi`'s. A word's patterns are a ternary transform of its bits
//! ([`tern_word`]), the weighted sum over positions a digit-bucket fold ([`Buckets`], `prover::Groups`'s method) on
//! the patterns of a block's eight words at a time, and the sum over words meets `eq` of the rest of the point. The
//! rounds after fold a table of field elements per word and position (byte subset-sum lookups), down to one row,
//! `Q`'s linear part a column of its own.

use primitives::field::{F128, F128Unreduced};
use primitives::hash::RC;
use primitives::multilinear::{eq_table, interp, poly_eval};
use primitives::transcript::ProverState;
use verifier::keccak::{BITS, LOCAL_BITS, along, linear_transpose};

use crate::protocol::chi_weights;
use crate::witness::{BLOCK_WORDS, LayerScratch, Witness, transpose64};

/// Word-index variables the bit-level sums cover past a word's six: 0, 1 or 2 (dev: the build-time variable
/// `LVM6_USKIP`, 6, 7 or 8). More moves work from the field-element tail to the bit level.
const EXTRA: usize = match option_env!("LVM6_USKIP") {
    Some(v) => match v.as_bytes() {
        b"7" => 1,
        b"8" => 2,
        _ => 0,
    },
    None => 0,
};
/// The instance variables the bit-level sums cover: `6 + EXTRA`.
pub const SKIP: usize = 6 + EXTRA;
/// Words of a group (the instances the bit-level sums cover), and the patterns of the extra variables.
const GROUP_WORDS: usize = 1 << EXTRA;
const E3: usize = [1, 3, 9][EXTRA];
/// `3^SKIP`.
const PATTERNS: usize = 729 * E3;
/// Patterns of a byte's three variables, and of a word's three byte-index variables.
const INNER: usize = 27;
/// `u32` slots of a lane's outer patterns: 27, then a zero slot.
const SLOTS: usize = 28;
/// The lanes of a block position's payload: a block's groups, each at its extra variables' `E3` patterns.
const LANES: usize = BLOCK_WORDS / GROUP_WORDS * E3;
/// Vectors (64 bytes) of a payload, a multiple of [`CH`]: `u32` slot `outer * LANES + lane`.
const CH: usize = 7;
const ZV: usize = (SLOTS * LANES).div_ceil(16).div_ceil(CH) * CH;

/// A 64-byte vector.
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
mod v {
    use core::arch::x86_64::*;
    pub type Z = __m512i;
    #[inline(always)]
    pub fn zero() -> Z {
        // SAFETY: AVX-512F is enabled at compile time.
        unsafe { _mm512_setzero_si512() }
    }
    #[inline(always)]
    pub fn xor(a: Z, b: Z) -> Z {
        // SAFETY: as above.
        unsafe { _mm512_xor_si512(a, b) }
    }
}
#[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
mod v {
    #[derive(Clone, Copy)]
    #[repr(C, align(64))]
    pub struct Z(pub [u64; 8]);
    // SAFETY: eight words, every bit pattern valid.
    unsafe impl primitives::Plain for Z {}
    #[inline(always)]
    pub fn zero() -> Z {
        Z([0; 8])
    }
    #[inline(always)]
    pub fn xor(a: Z, b: Z) -> Z {
        Z(std::array::from_fn(|i| a.0[i] ^ b.0[i]))
    }
}
use v::Z;

/// A claim without packing: `point` is the instance (low bit first), then the segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UClaim {
    pub value: F128,
    pub point: Vec<F128>,
    pub weights: Vec<F128>,
}

/// Whether binary index `i` (three variables) matches ternary pattern `p` (digit 2 is infinity: either bit).
const fn matches(i: usize, p: usize) -> bool {
    let mut k = 0;
    let mut q = p;
    while k < 3 {
        let d = q % 3;
        if d != 2 && d != (i >> k & 1) {
            return false;
        }
        q /= 3;
        k += 1;
    }
    true
}

/// Bit `p` of entry `x`: the multilinear extension of the byte's bits (bit `i` at index `i`) at pattern `p`, an
/// infinity digit taking the sum of the two halves (the extension's linear coefficient in that variable).
const T3: [u32; 256] = {
    let mut t = [0u32; 256];
    let mut x = 0;
    while x < 256 {
        let mut p = 0;
        while p < INNER {
            let mut v = 0u32;
            let mut i = 0;
            while i < 8 {
                if x >> i & 1 == 1 && matches(i, p) {
                    v ^= 1;
                }
                i += 1;
            }
            t[x] |= v << p;
            p += 1;
        }
        x += 1;
    }
    t
};

/// Whether ternary `p` (`digits` digits) has no infinity digit.
const fn binary(mut p: usize, digits: usize) -> bool {
    let mut k = 0;
    while k < digits {
        if p % 3 == 2 {
            return false;
        }
        p /= 3;
        k += 1;
    }
    true
}

/// Per `u32` slot of a payload, the patterns with no infinity digit: those of `Q`'s binary points, where its bits
/// are `chi`'s.
const BIN_MASK: [u32; 16 * ZV] = {
    let mut inner = 0u32;
    let mut p = 0;
    while p < INNER {
        if binary(p, 3) {
            inner |= 1 << p;
        }
        p += 1;
    }
    let mut out = [0u32; 16 * ZV];
    let mut s = 0;
    while s < SLOTS * LANES {
        let (outer, lane) = (s / LANES, s % LANES);
        if outer < INNER && binary(outer, 3) && binary(lane % E3, EXTRA) {
            out[s] = inner;
        }
        s += 1;
    }
    out
};

/// A word's ternary transform: slot `q` bit `p` is its multilinear extension (instance bit `i` at index `i`) at the
/// pattern `p + 27 q` of `{0, 1, infinity}^6`, the first variable the lowest digit.
#[inline(always)]
fn tern_word(w: u64) -> [u32; INNER] {
    let x: [u32; 8] = std::array::from_fn(|b| T3[(w >> (8 * b)) as u8 as usize]);
    // Variable 3 (bit 0 of the byte index).
    let mut y = [0u32; 12];
    for c in 0..4 {
        let (a, b) = (x[2 * c], x[2 * c + 1]);
        y[3 * c..3 * c + 3].copy_from_slice(&[a, b, a ^ b]);
    }
    // Variable 4.
    let mut z = [0u32; 18];
    for e in 0..2 {
        for d in 0..3 {
            let (a, b) = (y[6 * e + d], y[6 * e + 3 + d]);
            z[9 * e + d] = a;
            z[9 * e + 3 + d] = b;
            z[9 * e + 6 + d] = a ^ b;
        }
    }
    // Variable 5.
    let mut out = [0u32; INNER];
    for k in 0..9 {
        let (a, b) = (z[k], z[9 + k]);
        out[k] = a;
        out[9 + k] = b;
        out[18 + k] = a ^ b;
    }
    out
}

/// `SEL[e]` bit `wi`: whether word `wi` of a group enters its extension at the extra digits `e` (digit 0, 1 or
/// infinity, both, per word-index variable, the first the lowest).
const SEL: [u8; E3] = {
    let mut sel = [0u8; E3];
    let mut e = 0;
    while e < E3 {
        let mut wi = 0;
        while wi < GROUP_WORDS {
            let (mut ok, mut k, mut q) = (true, 0, e);
            while k < EXTRA {
                let d = q % 3;
                if d != 2 && d != (wi >> k & 1) {
                    ok = false;
                }
                q /= 3;
                k += 1;
            }
            if ok {
                sel[e] |= 1 << wi;
            }
            wi += 1;
        }
        e += 1;
    }
    sel
};

/// A block position's lanes: each group's words' transforms at its extra variables' patterns (lane
/// `E3 * group + e`, `e` the extra digits, the first the lowest), laid out `u32` slot `outer * LANES + lane`.
#[inline(always)]
fn tern_block(words: &[u64], out: &mut [u32; 16 * ZV]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    if EXTRA == 0 {
        // SAFETY: AVX-512F is enabled at compile time; `words` holds eight words, `out` `28 * 8` slots, and every
        // gather index is a byte, below `T3`'s 256 entries.
        unsafe { tern_block_avx512(words, out) };
        return;
    }
    let t: [[u32; INNER]; BLOCK_WORDS] = std::array::from_fn(|w| tern_word(words[w]));
    if EXTRA == 0 {
        for outer in 0..INNER {
            for w in 0..BLOCK_WORDS {
                out[outer * LANES + w] = t[w][outer];
            }
        }
    } else {
        for g in 0..BLOCK_WORDS / GROUP_WORDS {
            for (e, &sel) in SEL.iter().enumerate() {
                let lane = E3 * g + e;
                for outer in 0..INNER {
                    let mut acc = 0u32;
                    for wi in 0..GROUP_WORDS {
                        if sel >> wi & 1 == 1 {
                            acc ^= t[GROUP_WORDS * g + wi][outer];
                        }
                    }
                    out[outer * LANES + lane] = acc;
                }
            }
        }
    }
    for x in &mut out[INNER * LANES..] {
        *x = 0;
    }
}

/// [`tern_block`] at no extra variables, the eight words a vector's lanes: each byte's [`T3`] entry by a gather,
/// the transform over the byte index by vector XORs, outer pattern `q` stored as the eight lanes of slots `8 q ..`.
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
#[inline(always)]
unsafe fn tern_block_avx512(words: &[u64], out: &mut [u32; 16 * ZV]) {
    use core::arch::x86_64::*;
    unsafe {
        let w = _mm512_loadu_si512(words.as_ptr().cast());
        let mask = _mm512_set1_epi64(0xff);
        let x: [__m256i; 8] = std::array::from_fn(|b| {
            let idx = _mm512_and_si512(_mm512_srlv_epi64(w, _mm512_set1_epi64(8 * b as i64)), mask);
            _mm512_i64gather_epi32::<4>(idx, T3.as_ptr().cast())
        });
        let mut y = [_mm256_setzero_si256(); 12];
        for c in 0..4 {
            let (a, b) = (x[2 * c], x[2 * c + 1]);
            y[3 * c] = a;
            y[3 * c + 1] = b;
            y[3 * c + 2] = _mm256_xor_si256(a, b);
        }
        let mut z = [_mm256_setzero_si256(); 18];
        for e in 0..2 {
            for d in 0..3 {
                let (a, b) = (y[6 * e + d], y[6 * e + 3 + d]);
                z[9 * e + d] = a;
                z[9 * e + 3 + d] = b;
                z[9 * e + 6 + d] = _mm256_xor_si256(a, b);
            }
        }
        let o = out.as_mut_ptr().cast::<__m256i>();
        for k in 0..9 {
            let (a, b) = (z[k], z[9 + k]);
            _mm256_storeu_si256(o.add(k), a);
            _mm256_storeu_si256(o.add(9 + k), b);
            _mm256_storeu_si256(o.add(18 + k), _mm256_xor_si256(a, b));
        }
        _mm256_storeu_si256(o.add(INNER), _mm256_setzero_si256());
    }
}

/// Digits a weight splits into for the bucket fold.
const DIGITS: usize = 16;

/// The positions grouped by each byte of their weight (`prover::Groups`, for any payload).
struct Buckets {
    order: Vec<[u16; BITS]>,
    starts: Vec<[u16; 257]>,
}

impl Buckets {
    fn new(weights: &[F128]) -> Self {
        let mut order = vec![[0u16; BITS]; DIGITS];
        let mut starts = vec![[0u16; 257]; DIGITS];
        for (d, (order, starts)) in order.iter_mut().zip(&mut starts).enumerate() {
            let digits: Vec<usize> =
                weights[..BITS].iter().map(|&w| (w.to_limbs()[d / 8] >> (8 * (d % 8))) as usize & 0xff).collect();
            for &v in &digits {
                starts[v + 1] += 1;
            }
            for v in 0..256 {
                starts[v + 1] += starts[v];
            }
            let mut next = *starts;
            for (p, &v) in digits.iter().enumerate() {
                order[next[v] as usize] = p as u16;
                next[v] += 1;
            }
        }
        Self { order, starts }
    }

    /// Row `8 d + i` (vectors `ZV * row ..`) sums the payloads (`ZV` vectors per position) whose weight has bit `i`
    /// of digit `d` set, [`CH`] vectors at a time, the sums of a digit's values kept in registers.
    fn add_rows(&self, payloads: &[Z], rows: &mut [Z]) {
        for c in 0..ZV / CH {
            for (d, (order, starts)) in self.order.iter().zip(&self.starts).enumerate() {
                let mut low = [[v::zero(); CH]; 16];
                let mut high = [[v::zero(); CH]; 16];
                for (h, high) in high.iter_mut().enumerate() {
                    for (l, low) in low.iter_mut().enumerate() {
                        let val = 16 * h + l;
                        let mut acc = [v::zero(); CH];
                        for &p in &order[starts[val] as usize..starts[val + 1] as usize] {
                            // SAFETY: `order` holds positions below `BITS`, and `payloads` has `ZV` vectors each.
                            let src = unsafe { payloads.get_unchecked(p as usize * ZV + CH * c..) };
                            for (a, &x) in acc.iter_mut().zip(&src[..CH]) {
                                *a = v::xor(*a, x);
                            }
                        }
                        for k in 0..CH {
                            high[k] = v::xor(high[k], acc[k]);
                            low[k] = v::xor(low[k], acc[k]);
                        }
                    }
                }
                for (half, sums) in [&mut low, &mut high].into_iter().enumerate() {
                    for i in (0..4).rev() {
                        let (lo, hi) = sums[..2 << i].split_at_mut(1 << i);
                        let mut acc = [v::zero(); CH];
                        for (lo, hi) in lo.iter_mut().zip(&*hi) {
                            for k in 0..CH {
                                acc[k] = v::xor(acc[k], hi[k]);
                                lo[k] = v::xor(lo[k], hi[k]);
                            }
                        }
                        let row = 8 * d + 4 * half + i;
                        rows[ZV * row + CH * c..][..CH].copy_from_slice(&acc);
                    }
                }
            }
        }
    }
}

/// A task's buffers for [`skip_sums`].
struct SkipScratch {
    tern: Vec<[u32; 16 * ZV]>,
    pay: Vec<Z>,
    rows: Vec<Z>,
    layers: LayerScratch,
}

impl SkipScratch {
    fn new() -> Self {
        Self {
            tern: vec![[0; 16 * ZV]; 5],
            pay: vec![v::zero(); BITS * ZV],
            rows: vec![v::zero(); 128 * ZV],
            layers: LayerScratch::default(),
        }
    }
}

/// For every pattern `p` of `{0, 1, infinity}^SKIP`: `sum over groups G of eq(point[SKIP..], G) * Q(p, G)`, a
/// group being the instance's high bits then the segment.
fn skip_sums(witness: &Witness, rounds: &[usize], claim: &UClaim) -> Vec<F128> {
    let shape = witness.shape;
    let nb = shape.n_blocks();
    let groups_per_seg = shape.n() >> SKIP;
    let eq_rest = eq_table(&claim.point[SKIP..]);
    let buckets = Buckets::new(&claim.weights);
    let acc = parallel::map_reduce_with_state(
        rounds.len() * nb,
        SkipScratch::new,
        || vec![F128Unreduced::ZERO; PATTERNS],
        |s, acc, task| {
            let (segment, g) = (task / nb, task % nb);
            let SkipScratch { tern, pay, rows, layers } = s;
            let block = witness.layer_in(rounds[segment], g, layers);
            // A row and slice at a time: `chi` mixes its five positions, `along` moves within them.
            for y in 0..5 {
                for z in 0..64 {
                    let js: [usize; 5] = std::array::from_fn(|x| 64 * (x + 5 * y) + z);
                    for (x, t) in tern.iter_mut().enumerate() {
                        tern_block(&block[js[x] * BLOCK_WORDS..][..BLOCK_WORDS], t);
                    }
                    for x in 0..5 {
                        let (u, a, b) = (&tern[x], &tern[(x + 1) % 5], &tern[(x + 2) % 5]);
                        let p = &mut pay[js[x] * ZV..][..ZV];
                        // SAFETY: `ZV` vectors are `16 ZV` `u32`s, any bits valid.
                        let out: &mut [u32] = unsafe { std::slice::from_raw_parts_mut(p.as_mut_ptr().cast::<u32>(), 16 * ZV) };
                        for k in 0..16 * ZV {
                            out[k] = (a[k] & b[k]) ^ (BIN_MASK[k] & (u[k] ^ b[k]));
                        }
                    }
                }
            }
            buckets.add_rows(pay, rows);
            // SAFETY: `128 * ZV` vectors as words.
            let words: &[u64] = unsafe { std::slice::from_raw_parts(rows.as_ptr().cast::<u64>(), 128 * ZV * 8) };
            let first = (BLOCK_WORDS / GROUP_WORDS) * g + groups_per_seg * segment;
            for m in 0..(SLOTS * LANES).div_ceil(2) {
                let mut cols = [[0u64; 64]; 2];
                for (k, col) in cols.iter_mut().enumerate() {
                    for (b, word) in col.iter_mut().enumerate() {
                        *word = words[(64 * k + b) * ZV * 8 + m];
                    }
                    transpose64(col);
                }
                for i in 0..64 {
                    let (slot, inner) = (2 * m + i / 32, i % 32);
                    let (outer, lane) = (slot / LANES, slot % LANES);
                    if inner >= INNER || outer >= INNER {
                        continue;
                    }
                    let v = F128::new(cols[0][i], cols[1][i]);
                    let (group, e) = (lane / E3, lane % E3);
                    acc[inner + INNER * outer + 729 * e] ^= eq_rest[first + group].mul_unreduced(v);
                }
            }
        },
        |mut a, b| {
            for (x, y) in a.iter_mut().zip(b) {
                *x ^= y;
            }
            a
        },
    );
    acc.into_iter().map(F128Unreduced::reduce).collect()
}

/// The pattern index of a binary assignment of the [`SKIP`] variables.
fn ternary(b: usize) -> usize {
    (0..SKIP).fold(0, |acc, k| acc + (b >> k & 1) * 3usize.pow(k as u32))
}

/// The tail's tables, reused from layer to layer: `t` the value at the bound instance bits of every position of
/// every row (a group, then the segment), `l` per row `Q`'s linear part `sum_j (weights[j] + weights[j + 3]) t[j]`
/// (`weights[j] (t[j] + t[j + 2])`, positions `k` columns along); the `2` buffers the fold's target.
pub struct UScratch {
    t: Vec<F128>,
    l: Vec<F128>,
    t2: Vec<F128>,
    l2: Vec<F128>,
}

impl UScratch {
    pub fn new(shape: crate::witness::Shape) -> Self {
        let rows = 1usize << (shape.n_log() + shape.seg_log() - SKIP);
        // SAFETY: every pass writes the rows it reads (`table` every row, the folds the rows after them).
        unsafe {
            Self {
                t: primitives::uninit_vec(rows * BITS),
                l: primitives::uninit_vec(rows),
                t2: primitives::uninit_vec(rows / 2 * BITS),
                l2: primitives::uninit_vec(rows / 2),
            }
        }
    }
}

/// The weights a round pass reads: the claim's, `v[j] = w[j] + w[j + 3 along]` (`Q`'s linear part), and the
/// positions one and two columns along.
struct Tail<'a> {
    w: &'a [F128],
    v: Vec<F128>,
    shift: Vec<(u16, u16)>,
}

impl Tail<'_> {
    /// `Q`'s quadratic part on a pair of rows: `sum_j t[j + 1] w[j] t[j + 2]` of the first, and at their difference.
    #[inline(always)]
    fn pair(&self, t0: &[F128], t1: &[F128]) -> (F128Unreduced, F128Unreduced) {
        let (mut zero, mut inf) = (F128Unreduced::ZERO, F128Unreduced::ZERO);
        for j in 0..BITS {
            let (a, b) = (self.shift[j].0 as usize, self.shift[j].1 as usize);
            let (w0, dw) = (self.w[j] * t0[b], self.w[j] * (t0[b] + t1[b]));
            zero ^= t0[a].mul_unreduced(w0);
            inf ^= (t0[a] + t1[a]).mul_unreduced(dw);
        }
        (zero, inf)
    }

    /// `Q`'s linear part on a row.
    #[inline(always)]
    fn linear(&self, t: &[F128]) -> F128 {
        let mut acc = F128Unreduced::ZERO;
        for j in 0..BITS {
            acc ^= self.v[j].mul_unreduced(t[j]);
        }
        acc.reduce()
    }
}

/// Write the tail's tables (`UScratch`) for `rows` rows, `t` a group's bits folded at `challenges`, and return the
/// first tail round's values at `0` and infinity (`eq` its pairs' weights).
#[allow(clippy::too_many_arguments)]
fn table(witness: &Witness, rounds: &[usize], challenges: &[F128], tail: &Tail, eq: &[F128], rows: usize, sc: &mut UScratch) -> (F128, F128) {
    let shape = witness.shape;
    let nb = shape.n_blocks();
    // One 256-entry subset-sum table per byte of a group's bits.
    let lookup: Vec<[F128; 256]> = eq_table(challenges)
        .chunks_exact(8)
        .map(|w| {
            let mut sums = [F128::ZERO; 256];
            for v in 1..256usize {
                let low = v & v.wrapping_neg();
                sums[v] = sums[v ^ low] + w[low.trailing_zeros() as usize];
            }
            sums
        })
        .collect();
    let live = rounds.len() * nb;
    let per_block = BLOCK_WORDS / GROUP_WORDS;
    let (tp, lp) = (parallel::SendPtr(sc.t.as_mut_ptr()), parallel::SendPtr(sc.l.as_mut_ptr()));
    let (zero, inf) = parallel::map_reduce(
        rows / per_block,
        || (F128Unreduced::ZERO, F128Unreduced::ZERO),
        |task| {
            // SAFETY: task `task` owns rows `per_block * task ..` of each table.
            let (t, l) = unsafe { (tp.slice(task * per_block * BITS, per_block * BITS), lp.slice(task * per_block, per_block)) };
            if task >= live {
                t.fill(F128::ZERO);
                l.fill(F128::ZERO);
                return (F128Unreduced::ZERO, F128Unreduced::ZERO);
            }
            let (segment, g) = (task / nb, task % nb);
            let mut layers = LayerScratch::default();
            let block = witness.layer_in(rounds[segment], g, &mut layers);
            for (gr, (row, l)) in t.chunks_exact_mut(BITS).zip(l.iter_mut()).enumerate() {
                for (j, out) in row.iter_mut().enumerate() {
                    let words = &block[j * BLOCK_WORDS + GROUP_WORDS * gr..][..GROUP_WORDS];
                    let mut acc = F128::ZERO;
                    for (wi, &word) in words.iter().enumerate() {
                        for b in 0..8 {
                            acc += lookup[8 * wi + b][(word >> (8 * b)) as u8 as usize];
                        }
                    }
                    *out = acc;
                }
                *l = tail.linear(row);
            }
            let (mut zero, mut inf) = (F128Unreduced::ZERO, F128Unreduced::ZERO);
            for i in 0..per_block / 2 {
                let k = per_block / 2 * task + i;
                let (z, q) = tail.pair(&t[2 * i * BITS..][..BITS], &t[(2 * i + 1) * BITS..][..BITS]);
                zero ^= eq[k].mul_unreduced(z.reduce() + l[2 * i]);
                inf ^= eq[k].mul_unreduced(q.reduce());
            }
            (zero, inf)
        },
        |a, b| (a.0 ^ b.0, a.1 ^ b.1),
    );
    (zero.reduce(), inf.reduce())
}

/// Bind the first variable of `rows` rows of `src` at `c` into `dst`, and the next round's values on what is
/// written (`eq` its pairs' weights; none once one row is left).
fn fold_values(src: [&[F128]; 2], dst: [&mut [F128]; 2], rows: usize, c: F128, eq: &[F128], tail: &Tail) -> (F128, F128) {
    let half = rows / 2;
    let [ts, ls] = src;
    let [td, ld] = dst;
    for k in 0..half {
        ld[k] = interp(ls[2 * k], ls[2 * k + 1], c);
    }
    let tp = parallel::SendPtr(td.as_mut_ptr());
    // A task per pair of rows written (one row at the last fold).
    let (zero, inf) = parallel::map_reduce(
        half.div_ceil(2),
        || (F128Unreduced::ZERO, F128Unreduced::ZERO),
        |k| {
            let n = (half - 2 * k).min(2);
            // SAFETY: task `k` owns rows `2k ..` of the target.
            let t = unsafe { tp.slice(2 * k * BITS, n * BITS) };
            for i in 0..n {
                let r = 2 * (2 * k + i);
                let (t0, t1) = (&ts[r * BITS..][..BITS], &ts[(r + 1) * BITS..][..BITS]);
                for (j, out) in t[i * BITS..][..BITS].iter_mut().enumerate() {
                    *out = interp(t0[j], t1[j], c);
                }
            }
            if n < 2 {
                return (F128Unreduced::ZERO, F128Unreduced::ZERO);
            }
            let (z, i) = tail.pair(&t[..BITS], &t[BITS..]);
            (eq[k].mul_unreduced(z.reduce()), eq[k].mul_unreduced(i.reduce()))
        },
        |a, b| (a.0 ^ b.0, a.1 ^ b.1),
    );
    let lin: F128 = (0..half / 2).map(|k| eq[k] * ld[2 * k]).sum();
    (zero.reduce() + lin, inf.reduce())
}

/// Prove one unpacked layer: a claim on the states `step` layers below the outputs becomes one on the states a layer
/// further down (`tools/refv`'s `sponge::verify_layer` at no pack bits).
pub fn prove_layer(ps: &mut ProverState, witness: &Witness, sc: &mut UScratch, step: usize, claim: &UClaim) -> UClaim {
    let shape = witness.shape;
    let n_log = shape.n_log();
    let rounds: Vec<usize> = (0..shape.segments()).map(|segment| shape.round(segment, step)).collect();
    assert_eq!(claim.point.len(), n_log + shape.seg_log());
    // `iota`: the claim on `chi`'s output, without the round constants.
    let eq_seg = eq_table(&claim.point[n_log..]);
    let iota: F128 = rounds
        .iter()
        .zip(&eq_seg)
        .map(|(&r, &e)| e * (0..64).filter(|&z| RC[r - 1] >> z & 1 == 1).map(|z| claim.weights[z]).sum::<F128>())
        .sum();
    let mut value = claim.value + iota;

    // The first SKIP rounds, from the sums at every pattern.
    let mut sums = tracing::info_span!("USkip").in_scope(|| skip_sums(witness, &rounds, claim));
    {
        let eq_skip = eq_table(&claim.point[..SKIP]);
        let total: F128 = (0..1 << SKIP).map(|b| eq_skip[b] * sums[ternary(b)]).sum();
        assert_eq!(total, value, "the bit-level sums give the claim");
    }
    let mut point = Vec::with_capacity(claim.point.len());
    for i in 0..SKIP {
        let later = eq_table(&claim.point[i + 1..SKIP]);
        let mut h = [F128::ZERO; 3];
        for (b, &eq) in later.iter().enumerate() {
            for (d, h) in h.iter_mut().enumerate() {
                *h += eq * sums[d + 3 * ternary(b)];
            }
        }
        let coeffs = [h[0], h[0] + h[1] + h[2], h[2]];
        let challenge = bind(ps, &coeffs, &mut value, &mut point);
        sums = sums
            .as_chunks::<3>()
            .0
            .iter()
            .map(|v| v[0] + challenge * (v[0] + v[1]) + (challenge.square() + challenge) * v[2])
            .collect();
    }

    // The groups and segments, on tables of field elements.
    let w = &claim.weights;
    let tail = Tail {
        w,
        v: (0..BITS).map(|j| w[j] + w[along(j, 3)]).collect(),
        shift: (0..BITS).map(|j| (along(j, 1) as u16, along(j, 2) as u16)).collect(),
    };
    let mut rows = 1usize << (claim.point.len() - SKIP);
    let mut values = tracing::info_span!("UTable")
        .in_scope(|| table(witness, &rounds, &point, &tail, &eq_table(&claim.point[SKIP + 1..]), rows, sc));
    let span = tracing::info_span!("UTail").entered();
    let mut flip = false;
    for i in SKIP..claim.point.len() {
        let coeffs = round_coefficients(values.0, values.1, value, claim.point[i]);
        let challenge = bind(ps, &coeffs, &mut value, &mut point);
        let eq = eq_table(claim.point.get(i + 2..).unwrap_or(&[]));
        let UScratch { t, l, t2, l2 } = sc;
        values = if flip {
            fold_values([t2, l2], [t, l], rows, challenge, &eq, &tail)
        } else {
            fold_values([t, l], [t2, l2], rows, challenge, &eq, &tail)
        };
        flip = !flip;
        rows /= 2;
    }
    drop(span);
    let t = if flip { &sc.t2 } else { &sc.t };
    let t0 = &t[..BITS];

    // The bit positions (the packed layer's at `kappa = 1`).
    let mut tables: Vec<[F128; 4]> = (0..BITS).map(|j| [w[j], t0[j], t0[along(j, 1)], t0[along(j, 2)]]).collect();
    let mut local = Vec::with_capacity(LOCAL_BITS);
    for _ in 0..LOCAL_BITS {
        if tables.len() % 2 == 1 {
            tables.push([F128::ZERO; 4]);
        }
        let coeffs = crate::prover::local_round(&tables, F128::ONE);
        ps.add_round_poly(&coeffs, false);
        let challenge = ps.sample();
        local.push(challenge);
        tables = tables
            .as_chunks::<2>()
            .0
            .iter()
            .map(|[lo, hi]| std::array::from_fn(|k| interp(lo[k], hi[k], challenge)))
            .collect();
    }
    let t = [1, 2, 3].map(|k| tables[0][k]);
    ps.add_scalars(&t);
    ps.grind(fiat_shamir::grinding_bits(2));
    let beta = ps.sample();
    UClaim {
        value: t[0] + beta * (t[1] + beta * t[2]),
        point,
        weights: linear_transpose(&chi_weights(&eq_table(&local), beta)),
    }
}

/// Send a normalized eq round and bind its variable (`prover::bind`).
fn bind(ps: &mut ProverState, coeffs: &[F128; 3], value: &mut F128, point: &mut Vec<F128>) -> F128 {
    ps.add_round_poly(coeffs, true);
    let challenge = ps.sample();
    *value = poly_eval(coeffs, challenge);
    point.push(challenge);
    challenge
}

/// `prover::round_coefficients`.
fn round_coefficients(zero: F128, infinity: F128, value: F128, r: F128) -> [F128; 3] {
    let c1 = (value + zero) * r.inv() + infinity;
    [zero, c1, infinity]
}
