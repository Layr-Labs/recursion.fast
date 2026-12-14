//! The opening's weight as terms, and the projection of lanes onto them.
//!
//! A claim's weight is a product over the bits of the stack index `y = l * 2^lane_vars + x`, each bit
//! carrying a [`Factor`]. Splitting `x` into a low part `x_lo` of `m = min(10, lane_vars)` bits and a
//! block index `h` gives
//!
//! ```text
//!     claim:  lambda * L(l) * gamma(h) * pi(x_lo)
//!     ring:   Phi(e(x) * s(l)),   e(x) = e_lo(x_lo) * e_hi(h)
//! ```
//!
//! `Phi` is F2-linear, so a ring claim is `sum_w bit_w(e(x)) * Phi(basis_w * s(l))`. The weight is then
//! `b(l, x) = sum_t A(l, t) * K_t(x)` over one term per claim and 128 per ring claim, and the table
//! `P(l, t) = sum_x lane(l, x) * K_t(x)` of a `K`-valued lane, the stack's or one derived from it, takes the lane's
//! place in level 0's fold rounds.

use std::cell::RefCell;
use std::mem::MaybeUninit;

use primitives::bit_fold::BitFold;
use primitives::bits::bit_transpose_64bytes_into;
use primitives::field::{Acc8, F64, F128, F128x8, Weights8, dot_base, dot_base4, dot_base8, msg_lone8_ext};

use super::{RingSwitchOpen, StackClaim};
use crate::ring_switch::{RingWeight, coordinate_basis};
use crate::tensor_algebra::{DEGREE_E, transpose_s_hat};
use crate::whir::InitialBasis;

// lvm6 (R5, PATCHES.md): FORMAT6 §6.5's claim list as terms (several rings, lane terms); additive.
pub(crate) mod six;

/// Bits of a block's low part.
pub(super) const LOW_VARS: usize = 10;
/// Packing width: the bit rows of a block of words.
const ROWS: usize = 64;

/// What a weight does to one bit of the stack index.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Factor {
    /// The bit must take this value.
    Fixed(bool),
    /// `eq(p, bit)`.
    Eq(F128),
}

/// Appends `prod_i factors[i](bit i of x)` for every `x` to `out`.
fn extend_table(out: &mut Vec<F128>, factors: &[Factor]) {
    let start = out.len();
    out.reserve(1 << factors.len());
    out.push(F128::ONE);
    for &factor in factors {
        let len = out.len() - start;
        out.resize(start + 2 * len, F128::ZERO);
        for i in start..start + len {
            let v = out[i];
            match factor {
                Factor::Eq(p) => {
                    let high = v * p;
                    out[i + len] = high;
                    out[i] = v + high;
                }
                Factor::Fixed(true) => {
                    out[i + len] = v;
                    out[i] = F128::ZERO;
                }
                Factor::Fixed(false) => {}
            }
        }
    }
}

/// `prod_i factors[i](bit i of x)` for every `x`.
fn table(factors: &[Factor]) -> Vec<F128> {
    let mut out = Vec::new();
    extend_table(&mut out, factors);
    out
}

/// The factors on the low `bits` bits of the stack index of a claim at `point`, placed at `offset`.
fn point_factors(point: &[F128], offset: usize, bits: usize) -> Vec<Factor> {
    (0..bits)
        .map(|b| match point.get(b) {
            Some(&p) => Factor::Eq(p),
            None => Factor::Fixed((offset >> b) & 1 == 1),
        })
        .collect()
}

/// The claims that share one low factor list `pi`, and `pi`'s form.
struct Pattern {
    factors: Vec<Factor>,
    claims: Vec<usize>,
    low: Low,
    /// Block-active bitmap where some claim of the pattern is nonzero (`n_blocks.div_ceil(64)` words).
    active_bm: Vec<u64>,
    /// Tight `[first, end)` range of active blocks (empty if none) for O(1) sweep skipping.
    active_range: std::ops::Range<usize>,
}

/// Tight `[first, end)` range of set bits in a 64-bit word slice (empty `0..0` if all zero).
#[inline]
fn bitmap_range(words: &[u64]) -> (usize, usize) {
    let mut first = None;
    let mut end = 0usize;
    for (w, &bits) in words.iter().enumerate() {
        if bits != 0 {
            if first.is_none() {
                first = Some((w << 6) + bits.trailing_zeros() as usize);
            }
            end = (w << 6) + (64 - bits.leading_zeros() as usize);
        }
    }
    (first.unwrap_or(0), end)
}

/// Hoisted toggle (`LVM6_BASIS_LIVE_BITMAP=1|0`, default `1`) for per-`(lane, slot)` live block-active
/// bitmaps, live-only `Projection::finish`, and thread-local `PROJ_SCRATCH` reuse.
#[inline]
fn use_live_bitmap() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("LVM6_BASIS_LIVE_BITMAP").is_none_or(|v| v != "0"))
}

/// The table of `pi`: in vectors of eight for the lift, packed for the dot against a block.
struct Low {
    table: Vec<F128x8>,
    packed: Vec<Weights8>,
}

impl Low {
    fn new(factors: &[Factor]) -> Self {
        let table = table(factors);
        let packed = table.as_chunks::<8>().0.iter().map(Weights8::new).collect();
        let table = table.as_chunks::<8>().0.iter().map(F128x8::from_array).collect();
        Low { table, packed }
    }

    /// `sum_x block[x] * pi(x)`.
    fn dot(&self, block: &[F64]) -> F128 {
        dot_base(&self.packed, block).reduce()
    }

    /// Four simultaneous `sum_x blocks[j][x] * pi(x)`, sharing one weight-table scan.
    fn dot4(&self, blocks: [&[F64]; 4]) -> [F128; 4] {
        dot_base4(&self.packed, blocks).map(|u| u.reduce())
    }

    /// Eight simultaneous `sum_x blocks[j][x] * pi(x)`, sharing one weight-table scan.
    fn dot8(&self, blocks: [&[F64]; 8]) -> [F128; 8] {
        dot_base8(&self.packed, blocks).map(|u| u.reduce())
    }
}

/// Adds each ring's pending fold of an ended run of equal blocks into its `sigma`, weighted by the run's mass.
fn flush(folds: &mut [CachedFold], masses: &mut [F128], sigmas: &mut [F128]) {
    for ((fold, mass), sigma) in folds.iter_mut().zip(masses).zip(sigmas.as_chunks_mut::<ROWS>().0) {
        if fold.valid && !mass.is_zero() {
            let folded = &fold.words;
            let m = F128x8::splat(*mass);
            for (s, v) in sigma.as_chunks_mut::<8>().0.iter_mut().zip(folded.as_chunks::<8>().0) {
                *s = (F128x8::from_array(s) + F128x8::from_array(v) * m).to_array();
            }
        }
        fold.valid = false;
        *mass = F128::ZERO;
    }
}

/// For each block of `2^LOW_VARS` words of `stack`, whether it equals the block before it.
fn equal_blocks(stack: &[F64]) -> Vec<bool> {
    let blocks = primitives::cast_slice::<F64, u64>(stack)
        .as_chunks::<{ 1 << LOW_VARS }>()
        .0;
    parallel::map_collect(blocks.len(), |b| b > 0 && blocks[b] == blocks[b - 1])
}

/// A ring claim's block structure and where its terms sit.
struct Ring {
    /// Folds a bit row of a block against `e_lo`.
    fold: BitFold,
    /// `e_hi(h)` for every block.
    e_hi: Vec<F128>,
    point: Vec<F128>,
    /// Where `e` starts inside a lane block.
    x_offset: usize,
    /// The first of its 128 terms.
    first: usize,
}

/// The factored terms of the opening's weight.
pub(crate) struct Terms {
    /// Bits of a lane block.
    lane_vars: usize,
    /// Bits of a block's low part.
    low_vars: usize,
    /// Number of 64-bit bitmap words per claim (`n_blocks.div_ceil(64)`).
    bm_words: usize,
    /// `gamma(h)` of every claim, `1 << (lane_vars - low_vars)` blocks each.
    gamma: Vec<F128>,
    /// Per-claim block-active bitmap (`n_claims * bm_words` words; bit `h` set iff `gamma(c)[h] != 0`).
    claim_active: Vec<u64>,
    /// The blocks a claim's `gamma` is nonzero on, widened to whole vectors.
    ranges: Vec<std::ops::Range<usize>>,
    patterns: Vec<Pattern>,
    rings: Vec<Ring>,
    /// Tags the stack's blocks of `2^low_vars` words that equal their predecessor, or is empty.
    repeats: Vec<bool>,
}

impl Terms {
    /// The claims' terms, the first ones; the ring claims' follow.
    pub(crate) fn n_claims(&self) -> usize {
        self.ranges.len()
    }

    /// `gamma(h)` of claim `c` for every block.
    fn gamma(&self, c: usize) -> &[F128] {
        let n_blocks = 1 << (self.lane_vars - self.low_vars);
        &self.gamma[c * n_blocks..][..n_blocks]
    }

    pub(crate) fn n_terms(&self) -> usize {
        self.n_claims() + DEGREE_E * self.rings.len()
    }

    /// Locate the exact unscaled rank-one row factor, after any grouping of
    /// claims sharing the same point within a lane. The slot factors stay in A.
    pub(crate) fn point_column(&self, point: &[F128]) -> Option<usize> {
        let x = point.get(..self.lane_vars)?;
        let (lo, hi) = x.split_at(self.low_vars);
        let factors: Vec<_> = lo.iter().copied().map(Factor::Eq).collect();
        let p = self.patterns.iter().find(|p| p.factors == factors)?;
        let gamma = primitives::multilinear::eq_table_serial(hi);
        p.claims.iter().copied().find(|&c| self.gamma(c) == gamma.as_slice())
    }

    /// For a ring covering whole lanes its within-lane point determines
    /// every coordinate projection, independently of the batching map.
    pub(crate) fn ring_column(&self, point: &[F128]) -> Option<usize> {
        let x = point.get(..self.lane_vars)?;
        self.rings
            .iter()
            .find(|r| r.point.get(..self.lane_vars) == Some(x) && r.x_offset == 0)
            .map(|r| r.first)
    }

    /// Populate per-claim nonzero ranges, per-claim block bitmaps, and pattern active bitmaps/ranges.
    fn finalize_claims(&mut self) {
        let n_blocks = 1usize << (self.lane_vars - self.low_vars);
        let bm_words = n_blocks.div_ceil(64);
        self.bm_words = bm_words;
        let n_claims = self.gamma.len() / n_blocks;
        self.ranges.clear();
        self.ranges.reserve(n_claims);
        self.claim_active.clear();
        self.claim_active.resize(n_claims * bm_words, 0u64);
        for (c, gamma) in self.gamma.chunks_exact(n_blocks).enumerate() {
            let nonzero = |h: &usize| gamma[*h] != F128::ZERO;
            let first = (0..n_blocks).find(nonzero).unwrap_or(0);
            let end = (0..n_blocks).rfind(nonzero).map_or(0, |h| h + 1);
            self.ranges.push(first / 8 * 8..end.next_multiple_of(8).min(n_blocks));
            let bm = &mut self.claim_active[c * bm_words..(c + 1) * bm_words];
            for (h, &g) in gamma.iter().enumerate() {
                if g != F128::ZERO {
                    bm[h >> 6] |= 1u64 << (h & 63);
                }
            }
        }
        for pattern in &mut self.patterns {
            let mut pat_bm = vec![0u64; bm_words];
            for &c in &pattern.claims {
                let bm = &self.claim_active[c * bm_words..(c + 1) * bm_words];
                for (dst, &src) in pat_bm.iter_mut().zip(bm) {
                    *dst |= src;
                }
            }
            let (first, end) = bitmap_range(&pat_bm);
            pattern.active_range = first..end;
            pattern.active_bm = pat_bm;
        }
    }

    /// Populate `dst` with the patterns and rings some term `live` marks needs, reusing its buffers.
    fn fill_live(&self, live: &[bool], use_bitmap: bool, dst: &mut Live) {
        dst.n_patterns = 0;
        dst.rings.clear();
        let bm_words = self.bm_words;
        let extra_words = bm_words.saturating_sub(4);
        let inline_n = bm_words.min(4);
        for (pat_idx, pattern) in self.patterns.iter().enumerate() {
            if !pattern.claims.iter().any(|&c| live[c]) {
                continue;
            }
            let slot_idx = dst.n_patterns;
            if slot_idx == dst.patterns.len() {
                dst.patterns.push(LivePattern::default());
            }
            let lp = &mut dst.patterns[slot_idx];
            lp.pat_idx = pat_idx;
            lp.claims.clear();
            lp.active_bits = [0u64; 4];
            lp.active_extra.clear();
            if extra_words > 0 {
                lp.active_extra.resize(extra_words, 0u64);
            }
            if use_bitmap {
                for &c in &pattern.claims {
                    if live[c] {
                        lp.claims.push(c);
                        let bm = &self.claim_active[c * bm_words..(c + 1) * bm_words];
                        for w in 0..inline_n {
                            lp.active_bits[w] |= bm[w];
                        }
                        for w in 4..bm_words {
                            lp.active_extra[w - 4] |= bm[w];
                        }
                    }
                }
                let (first, end) = if extra_words == 0 {
                    bitmap_range(&lp.active_bits[..inline_n])
                } else {
                    let (f0, e0) = bitmap_range(&lp.active_bits);
                    let (f1, e1) = bitmap_range(&lp.active_extra);
                    if e1 == 0 {
                        (f0, e0)
                    } else if e0 == 0 {
                        (256 + f1, 256 + e1)
                    } else {
                        (f0, 256 + e1)
                    }
                };
                lp.active_range = first..end;
            } else {
                lp.claims.extend_from_slice(&pattern.claims);
                lp.active_bits[..inline_n].copy_from_slice(&pattern.active_bm[..inline_n]);
                for w in 4..bm_words {
                    lp.active_extra[w - 4] = pattern.active_bm[w];
                }
                lp.active_range = pattern.active_range.clone();
            }
            dst.n_patterns += 1;
        }
        for (r_idx, ring) in self.rings.iter().enumerate() {
            if live[ring.first..ring.first + DEGREE_E].contains(&true) {
                dst.rings.push(r_idx);
            }
        }
    }

    /// Projections of `n_lanes` lanes, `slots` rows of [`Self::n_terms`] each, for the terms `live(lane, slot)` marks, a
    /// range of blocks per task: `task(lane, blocks, feed)` hands `feed` a slot, the first block of some words of the
    /// range, the words and their repeat tags, in order of blocks per slot, [`SWEEP`] blocks or more at a time. A slot
    /// that projects no term ignores its words.
    ///
    /// A repeat tag says a block equals the block fed before it to its slot, and means nothing on the slot's first
    /// block. Tags may be empty.
    pub(crate) fn project_rows<'m>(
        &self,
        n_lanes: usize,
        slots: usize,
        live: impl Fn(usize, usize) -> &'m [bool] + Sync,
        task: impl Fn(usize, std::ops::Range<usize>, &mut RowFeed<'_>) + Sync,
    ) -> Vec<F128> {
        self.project_rows_with(n_lanes, slots, use_live_bitmap(), live, task)
    }

    fn project_rows_with<'m>(
        &self,
        n_lanes: usize,
        slots: usize,
        use_bitmap: bool,
        live: impl Fn(usize, usize) -> &'m [bool] + Sync,
        task: impl Fn(usize, std::ops::Range<usize>, &mut RowFeed<'_>) + Sync,
    ) -> Vec<F128> {
        let n_terms = self.n_terms();
        let n_blocks = 1usize << (self.lane_vars - self.low_vars);
        // Enough tasks to balance the pool, each at least one sweep of blocks where the lane allows.
        let want = (8 * parallel::num_threads()).div_ceil(n_lanes.max(1));
        let per = (n_blocks / want.next_power_of_two()).max(SWEEP.min(n_blocks));
        let n_ranges = n_blocks.div_ceil(per);
        let parts = parallel::map_collect(n_lanes * n_ranges, |t| {
            let (lane, k) = (t / n_ranges, t % n_ranges);
            let blocks = k * per..((k + 1) * per).min(n_blocks);
            let run = |sc: &mut ProjScratch| {
                if sc.slots.len() < slots {
                    sc.slots.resize_with(slots, SlotState::default);
                }
                for slot in 0..slots {
                    let st = &mut sc.slots[slot];
                    self.fill_live(live(lane, slot), use_bitmap, &mut st.live);
                    st.next = None;
                }
                task(lane, blocks.clone(), &mut RowFeed { terms: self, blocks, states: &mut sc.slots[..slots] });
                let mut out: Vec<(usize, Vec<F128>)> = Vec::new();
                for (slot, st) in sc.slots[..slots].iter_mut().enumerate() {
                    if st.next.is_some() {
                        let mut row = vec![F128::ZERO; n_terms];
                        st.proj.finish(self, &st.live, &mut row);
                        out.push((slot, row));
                    }
                }
                out
            };
            if use_bitmap {
                PROJ_SCRATCH.with(|scratch| match scratch.try_borrow_mut() {
                    Ok(mut cached) => run(&mut cached),
                    Err(_) => run(&mut ProjScratch::default()),
                })
            } else {
                let mut fresh = ProjScratch::default();
                run(&mut fresh)
            }
        });
        let mut rows = vec![F128::ZERO; n_lanes * slots * n_terms];
        for (t, part) in parts.iter().enumerate() {
            let lane_base = (t / n_ranges) * slots * n_terms;
            for (slot, row) in part {
                let dst = &mut rows[lane_base + slot * n_terms..][..n_terms];
                dst.iter_mut().zip(row).for_each(|(r, &p)| *r += p);
            }
        }
        rows
    }

    /// The repeat tags of the blocks `blocks` of lane `l`.
    pub(crate) fn lane_repeats(&self, l: usize, blocks: std::ops::Range<usize>) -> &[bool] {
        let n_blocks = 1usize << (self.lane_vars - self.low_vars);
        self.repeats
            .get(l * n_blocks + blocks.start..l * n_blocks + blocks.end)
            .unwrap_or(&[])
    }

    /// Bits of a block of the projection.
    pub(crate) fn low_vars(&self) -> usize {
        self.low_vars
    }

    /// Bits of a lane block.
    pub(crate) fn lane_vars(&self) -> usize {
        self.lane_vars
    }

    /// The weight over one lane block after level 0's rounds, rebuilt from the term table's last row `a`.
    ///
    /// `b[h * 2^m + x] = sum_claims A[c] * gamma_c(h) * pi_c(x) + sum_rings Phi'(e(x))`, where
    /// `Phi'` weighs the ring's coordinates by its 128 terms of `a`.
    ///
    /// The setup is each pattern's weight on each block, `sum_c a[c] * gamma_c(h)` over its claims, and the
    /// ring weights. A block is built at a time, and the dense patterns share one reduction per vector.
    pub(crate) fn lift(&self, a: &[F128]) -> Vec<F128> {
        let block = 1usize << self.low_vars;
        let rings: Vec<_> = self
            .rings
            .iter()
            .filter_map(|ring| {
                let vars = ring.point.len().min(self.lane_vars);
                let weights = a[ring.first..]
                    .first_chunk::<DEGREE_E>()
                    .expect("a ring claim has one term per coordinate");
                if weights.iter().all(|w| w.is_zero()) {
                    return None;
                }
                let weight = RingWeight::new(*weights, ring.point[..vars].to_vec()).fold();
                Some((weight, ring.x_offset, 1usize << vars))
            })
            .collect();
        // Most structural claims cover only a subset of the stack lanes. Select their
        // nonzero coefficients before lifting this particular lane's block weights.
        let patterns: Vec<_> = self
            .patterns
            .iter()
            .filter_map(|pattern| {
                let claims: Vec<_> = pattern
                    .claims
                    .iter()
                    .filter_map(|&c| {
                        let weight = a[c];
                        (!weight.is_zero()).then(|| (weight, self.gamma(c)))
                    })
                    .collect();
                (!claims.is_empty()).then_some((&pattern.low.table, claims))
            })
            .collect();
        // SAFETY: each output entry receives a low-pattern sum (zero if none)
        // before any ring contribution is added to it.
        unsafe {
            primitives::filled_vec(1 << self.lane_vars, |b| {
                parallel::chunks_mut(b, block, |h, out| {
                    let live: Vec<_> = patterns
                        .iter()
                        .filter_map(|(table, claims)| {
                            let weight: F128 = claims.iter().map(|(w, gamma)| *w * gamma[h]).sum();
                            (!weight.is_zero()).then(|| (table.as_slice(), F128x8::splat(weight)))
                        })
                        .collect();
                    for (k, o) in out.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                        let products = live.iter().map(|(table, w)| table[k].mul_unreduced(*w));
                        *o = products
                            .reduce(|acc, p| acc ^ p)
                            .map_or([F128::ZERO; 8], |acc| acc.reduce_lanes().to_array());
                    }
                    for (weight, offset, len) in &rings {
                        let lo = (h * block).max(*offset);
                        let hi = ((h + 1) * block).min(offset + len);
                        if lo < hi {
                            weight.add_chunk(lo - offset, &mut out[lo - h * block..hi - h * block]);
                        }
                    }
                });
            })
        }
    }
}

/// Blocks a projection sweeps at a time, one pass per table, so a pattern's packed weights or a ring's fold matrices
/// stay in L1 across the sweep while its words stay in L2.
pub(crate) const SWEEP: usize = 32;

/// One live pattern for a specific `(lane, slot)` projection, holding only its live claims and their
/// OR-ed block-active bitmap so inactive sweeps and dead claims are skipped.
#[derive(Default)]
struct LivePattern {
    pat_idx: usize,
    claims: Vec<usize>,
    /// Inline block-active bitmap covering blocks `0..256` (all P17S, Shape B, and small test lanes).
    active_bits: [u64; 4],
    /// Overflow bitmap words for `n_blocks > 256` (e.g. P18).
    active_extra: Vec<u64>,
    active_range: std::ops::Range<usize>,
}

impl LivePattern {
    #[inline(always)]
    fn word(&self, w: usize) -> u64 {
        if w < 4 {
            self.active_bits[w]
        } else {
            self.active_extra[w - 4]
        }
    }

    #[inline(always)]
    fn is_active(&self, h: usize) -> bool {
        (self.word(h >> 6) >> (h & 63)) & 1 != 0
    }

    /// True iff at least one block in `blk_lo..blk_hi` (`0 < blk_hi - blk_lo <= 64`) is active.
    #[inline(always)]
    fn any_active_in(&self, blk_lo: usize, blk_hi: usize) -> bool {
        if blk_hi <= self.active_range.start || blk_lo >= self.active_range.end {
            return false;
        }
        let w0 = blk_lo >> 6;
        let w1 = (blk_hi - 1) >> 6;
        if w0 == w1 {
            let len = blk_hi - blk_lo;
            let mask = if len == 64 {
                u64::MAX
            } else {
                ((1u64 << len) - 1) << (blk_lo & 63)
            };
            (self.word(w0) & mask) != 0
        } else {
            let m0 = u64::MAX << (blk_lo & 63);
            let m1 = u64::MAX >> (63 - ((blk_hi - 1) & 63));
            ((self.word(w0) & m0) | (self.word(w1) & m1)) != 0
        }
    }
}

/// The patterns and rings a projection computes (`'static` indices so buffers stay cached in `PROJ_SCRATCH`).
#[derive(Default)]
struct Live {
    patterns: Vec<LivePattern>,
    n_patterns: usize,
    rings: Vec<usize>,
}

impl Live {
    #[inline(always)]
    fn patterns(&self) -> &[LivePattern] {
        &self.patterns[..self.n_patterns]
    }

    #[inline(always)]
    fn is_empty(&self) -> bool {
        self.n_patterns == 0 && self.rings.is_empty()
    }
}

/// `P(l, .)` of one lane over a range of its blocks, fed the blocks in order.
///
/// A run of equal blocks shares its dots and its folds, a fold weighted by the run's `e_hi` mass, so its words are
/// read once per run.
#[derive(Default)]
struct Projection {
    blocks: std::ops::Range<usize>,
    /// Each pattern's dot with every block of the range.
    q: Vec<F128>,
    sigmas: Vec<F128>,
    dots: Vec<Option<F128>>,
    folds: Vec<CachedFold>,
    masses: Vec<F128>,
}

// Keep the output in its eventual slot. Each miss overwrites all 64
// entries, avoiding a 1 KiB copy on insertion and another on take.
struct CachedFold {
    valid: bool,
    words: [F128; ROWS],
}

#[derive(Default)]
struct SlotState {
    live: Live,
    proj: Projection,
    next: Option<usize>,
}

pub(crate) struct RowFeed<'a> {
    terms: &'a Terms,
    blocks: std::ops::Range<usize>,
    states: &'a mut [SlotState],
}

impl RowFeed<'_> {
    #[inline]
    pub(crate) fn needed(&self, slot: usize, sweep: &std::ops::Range<usize>) -> bool {
        let live = &self.states[slot].live;
        !live.rings.is_empty() || live.patterns().iter().any(|pattern| pattern.any_active_in(sweep.start, sweep.end))
    }

    #[inline]
    pub(crate) fn put(&mut self, slot: usize, start: usize, words: &[F64], repeats: &[bool]) {
        let state = &mut self.states[slot];
        if state.live.is_empty() {
            return;
        }
        match state.next {
            None => state.proj.reset(&state.live, self.blocks.clone()),
            Some(end) if end != start => {
                assert!(state.live.rings.is_empty());
                state.proj.dots.fill(None);
            }
            _ => {}
        }
        state.next = Some(start + (words.len() >> self.terms.low_vars));
        state.proj.feed(self.terms, &state.live, start, words, repeats);
    }
}

#[derive(Default)]
struct ProjScratch {
    slots: Vec<SlotState>,
}

thread_local! {
    static PROJ_SCRATCH: RefCell<ProjScratch> = RefCell::new(ProjScratch::default());
}

impl Projection {
    fn reset(&mut self, live: &Live, blocks: std::ops::Range<usize>) {
        let np = live.patterns().len();
        let nr = live.rings.len();
        self.q.clear();
        self.q.resize(blocks.len() * np, F128::ZERO);
        self.sigmas.clear();
        self.sigmas.resize(ROWS * nr, F128::ZERO);
        self.dots.clear();
        self.dots.resize(np, None);
        self.folds.resize_with(nr, || CachedFold { valid: false, words: [F128::ZERO; ROWS] });
        for fold in &mut self.folds {
            fold.valid = false;
        }
        self.masses.clear();
        self.masses.resize(nr, F128::ZERO);
        self.blocks = blocks;
    }

    /// Feeds `words`, which start at block `start` of the lane, with their repeat tags.
    fn feed(&mut self, terms: &Terms, live: &Live, start: usize, words: &[F64], repeats: &[bool]) {
        match terms.low_vars {
            6 => self.sweep::<8>(terms, live, start, words, repeats),
            7 => self.sweep::<16>(terms, live, start, words, repeats),
            8 => self.sweep::<32>(terms, live, start, words, repeats),
            9 => self.sweep::<64>(terms, live, start, words, repeats),
            _ => self.sweep::<128>(terms, live, start, words, repeats),
        }
    }

    fn sweep<const CHUNKS: usize>(
        &mut self,
        terms: &Terms,
        live: &Live,
        start: usize,
        words: &[F64],
        repeats: &[bool],
    ) {
        let low = terms.low_vars;
        assert_eq!(1 << low, 8 * CHUNKS);
        let n_blocks = words.len() >> low;
        debug_assert!(self.blocks.start <= start && start + n_blocks <= self.blocks.end);
        let block = |h: usize| &words[h << low..][..1 << low];
        let repeat = |h: usize| repeats.get(h) == Some(&true);
        let range = self.blocks.len();
        let base = start - self.blocks.start;
        let mut cols = [MaybeUninit::<[u8; ROWS]>::uninit(); CHUNKS];
        for first in (0..n_blocks).step_by(SWEEP) {
            let blocks = first..(first + SWEEP).min(n_blocks);
            let blk_lo = start + blocks.start;
            let blk_hi = start + blocks.end;
            let any_non_repeat = (blocks.start..blocks.end).any(|h| !repeat(h));
            for (p, (lp, dot)) in live.patterns().iter().zip(&mut self.dots).enumerate() {
                if !lp.any_active_in(blk_lo, blk_hi) {
                    if any_non_repeat {
                        *dot = None;
                    }
                    continue;
                }
                let pattern = &terms.patterns[lp.pat_idx];
                let mut need_h = [0usize; SWEEP];
                let mut n_need = 0usize;
                let mut writes = [(0usize, Err(F128::ZERO)); SWEEP];
                let mut n_writes = 0usize;
                let mut cur: Option<Result<usize, F128>> = dot.map(Err);
                for h in blocks.clone() {
                    if !repeat(h) {
                        cur = None;
                    }
                    if lp.is_active(start + h) {
                        let src = *cur.get_or_insert_with(|| {
                            let idx = n_need;
                            need_h[idx] = h;
                            n_need += 1;
                            Ok(idx)
                        });
                        writes[n_writes] = (h, src);
                        n_writes += 1;
                    }
                }
                if n_writes == 0 {
                    *dot = cur.map(|src| match src {
                        Err(v) => v,
                        Ok(_) => unreachable!(),
                    });
                    continue;
                }
                let mut results = [F128::ZERO; SWEEP];
                let mut i = 0;
                while i + 8 <= n_need {
                    let r = pattern.low.dot8([
                        block(need_h[i]),
                        block(need_h[i + 1]),
                        block(need_h[i + 2]),
                        block(need_h[i + 3]),
                        block(need_h[i + 4]),
                        block(need_h[i + 5]),
                        block(need_h[i + 6]),
                        block(need_h[i + 7]),
                    ]);
                    results[i..i + 8].copy_from_slice(&r);
                    i += 8;
                }
                while i + 4 <= n_need {
                    let r = pattern.low.dot4([
                        block(need_h[i]),
                        block(need_h[i + 1]),
                        block(need_h[i + 2]),
                        block(need_h[i + 3]),
                    ]);
                    results[i..i + 4].copy_from_slice(&r);
                    i += 4;
                }
                while i < n_need {
                    results[i] = pattern.low.dot(block(need_h[i]));
                    i += 1;
                }
                let q_row = &mut self.q[p * range..][..range];
                for &(h, src) in &writes[..n_writes] {
                    q_row[base + h] = match src {
                        Ok(idx) => results[idx],
                        Err(v) => v,
                    };
                }
                *dot = cur.map(|src| match src {
                    Ok(idx) => results[idx],
                    Err(v) => v,
                });
            }
            if live.rings.is_empty() {
                continue;
            }
            for h in blocks {
                if !repeat(h) {
                    flush(&mut self.folds, &mut self.masses, &mut self.sigmas);
                }
                let mut transposed = false;
                for ((&r_idx, fold), mass) in live.rings.iter().zip(&mut self.folds).zip(&mut self.masses) {
                    let ring = &terms.rings[r_idx];
                    let e_hi = ring.e_hi[start + h];
                    if e_hi == F128::ZERO {
                        continue;
                    }
                    *mass += e_hi;
                    if !fold.valid {
                        if !transposed {
                            for (col, group) in cols.iter_mut().zip(block(h).as_chunks::<8>().0) {
                                bit_transpose_64bytes_into(&primitives::cast_slice::<F64, [u8; 64]>(group)[0], col);
                            }
                            transposed = true;
                        }
                        // SAFETY: `assert_eq!(1 << low, 8 * CHUNKS)` ensures `block(h).as_chunks::<8>().0`
                        // has length `CHUNKS`, so every element of `cols` is initialized once `transposed` is true.
                        ring.fold
                            .fold_columns(unsafe { &*cols.as_ptr().cast::<[[u8; ROWS]; CHUNKS]>() }, &mut fold.words);
                        fold.valid = true;
                    }
                }
            }
        }
    }

    /// Adds the projection to `row`.
    fn finish(&mut self, terms: &Terms, live: &Live, row: &mut [F128]) {
        flush(&mut self.folds, &mut self.masses, &mut self.sigmas);
        // `P(l, c) = sum_h gamma_c(h) * Q(h)` over the live claim's blocks.
        let mine = &self.blocks;
        for (lp, q) in live.patterns().iter().zip(self.q.chunks_exact(mine.len())) {
            for &c in &lp.claims {
                let range = terms.ranges[c].start.max(mine.start)..terms.ranges[c].end.min(mine.end);
                if range.is_empty() {
                    continue;
                }
                let gamma = &terms.gamma(c)[range.clone()];
                let q = &q[range.start - mine.start..range.end - mine.start];
                let ((g8, g_r), (q8, q_r)) = (gamma.as_chunks::<8>(), q.as_chunks::<8>());
                let sum = g8.iter().zip(q8).fold(Acc8::ZERO, |mut acc, (g, q)| {
                    acc ^= msg_lone8_ext(g, q);
                    acc
                });
                row[c] += g_r.iter().zip(q_r).fold(sum.reduce(), |sum, (&g, &q)| sum + g * q);
            }
        }
        for (&r_idx, sigma) in live.rings.iter().zip(self.sigmas.as_chunks::<ROWS>().0.iter()) {
            let ring = &terms.rings[r_idx];
            for (slot, k) in row[ring.first..].iter_mut().zip(transpose_s_hat(sigma)) {
                *slot += F128::from(k);
            }
        }
    }
}

/// The opening's weight as terms: its table `A`, a row for each of the `2^(log_n - lane_vars)` lanes, and the terms,
/// which project lanes onto them and lift a row of `A`.
///
/// `stack` is the committed lanes, `lane_vars` must be at least 6, and every claim must lie inside `2^log_n` words.
pub(super) fn initial_basis(
    stack: &[F64],
    log_n: usize,
    lane_vars: usize,
    claims: &[StackClaim],
    lambdas: &[F128],
    ring: &RingSwitchOpen,
    rings: &[RingWeight],
) -> InitialBasis {
    assert_eq!(claims.len(), lambdas.len());
    assert_eq!(rings.len(), ring.claims.len());
    assert!(
        lane_vars >= ROWS.ilog2() as usize,
        "a lane block holds at least one row of bits"
    );
    let block = 1usize << lane_vars;
    assert!(stack.len().is_multiple_of(block), "the stack is whole lane blocks");
    let (low_vars, lane_bits, bits) = (lane_vars.min(LOW_VARS), log_n - lane_vars, log_n);
    let n_lanes = 1usize << lane_bits;

    // Claim terms: A(l, c) = lambda_c * L_c(l), and the pattern each claim's low factors fall in.
    let mut terms = Terms {
        lane_vars,
        low_vars,
        bm_words: 0,
        gamma: Vec::new(),
        claim_active: Vec::new(),
        ranges: Vec::new(),
        patterns: Vec::new(),
        rings: Vec::new(),
        // Padding repeats blocks, which the stack's projection skips.
        repeats: if low_vars == LOW_VARS {
            tracing::info_span!("Repeats").in_scope(|| equal_blocks(stack))
        } else {
            Vec::new()
        },
    };
    // The claims' lane weights, then the rings', each `1 << lane_bits` long.
    let mut lanes: Vec<F128> = Vec::new();
    for (c, claim) in claims.iter().enumerate() {
        let StackClaim::Point { offset, low_point, .. } = claim;
        let factors = point_factors(low_point, *offset, bits);
        let (low, rest) = factors.split_at(low_vars);
        let (mid, lane) = rest.split_at(lane_vars - low_vars);
        extend_table(&mut terms.gamma, mid);
        let at = lanes.len();
        extend_table(&mut lanes, lane);
        lanes[at..].iter_mut().for_each(|l| *l *= lambdas[c]);
        match terms.patterns.iter_mut().find(|p| p.factors == low) {
            Some(pattern) => pattern.claims.push(c),
            None => terms.patterns.push(Pattern {
                low: Low::new(low),
                factors: low.to_vec(),
                claims: vec![c],
                active_bm: Vec::new(),
                active_range: 0..0,
            }),
        }
    }
    terms.finalize_claims();
    for (i, weight) in rings.iter().enumerate() {
        let factors = point_factors(weight.point(), ring.offset, bits);
        let (low, rest) = factors.split_at(low_vars);
        let (mid, lane) = rest.split_at(lane_vars - low_vars);
        terms.rings.push(Ring {
            fold: BitFold::new(&table(low)),
            e_hi: table(mid),
            point: weight.point().to_vec(),
            x_offset: ring.offset & (block - 1),
            first: claims.len() + DEGREE_E * i,
        });
        extend_table(&mut lanes, lane);
    }

    let n_terms = terms.n_terms();
    let mut a = vec![F128::ZERO; n_lanes * n_terms];
    for (l, row) in a.chunks_exact_mut(n_terms).enumerate() {
        let weight_of = |t: usize| lanes[(t << lane_bits) + l];
        for (c, slot) in row[..claims.len()].iter_mut().enumerate() {
            *slot = weight_of(c);
        }
        for (i, (weight, ring)) in rings.iter().zip(&terms.rings).enumerate() {
            let s = weight_of(claims.len() + i);
            if s != F128::ZERO {
                for (w, slot) in row[ring.first..ring.first + DEGREE_E].iter_mut().enumerate() {
                    *slot = weight.apply(coordinate_basis(w) * s);
                }
            }
        }
    }
    InitialBasis { a, n_terms, terms }
}

#[cfg(test)]
mod live_bitmap_tests {
    use super::six::{LaneTerm, initial_basis6};
    use super::*;

    #[test]
    fn live_bitmap_matches_dense_baseline_on_sparse_and_wide_lanes() {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let next = |s: &mut u64| {
            *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = *s;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        let ext = |s: &mut u64| F128::new(next(s), next(s));

        // Test both inline (`n_blocks <= 256`) and overflow (`n_blocks = 512 > 256`) bitmaps.
        for &(lane_vars, n_lanes) in &[(15usize, 2usize), (17usize, 2usize), (19usize, 1usize)] {
            let low_vars = lane_vars.min(LOW_VARS);
            let block_len = 1usize << low_vars;
            let n_blocks = 1usize << (lane_vars - low_vars);
            let lane_len = 1usize << lane_vars;
            let log_n = lane_vars + n_lanes.trailing_zeros() as usize;

            let mut stack: Vec<F64> = (0..n_lanes * lane_len).map(|_| F64(next(&mut seed))).collect();
            // Inject repeated blocks to exercise repeat-tracking across skipped sweeps.
            for l in 0..n_lanes {
                let base = l * lane_len;
                for b in [5usize, 6, 7, 31, 32, 33, 63, 64] {
                    if b < n_blocks {
                        let (src, dst) = ((b - 1) * block_len, b * block_len);
                        stack.copy_within(base + src..base + src + block_len, base + dst);
                    }
                }
            }

            // Build multiple claims sharing the SAME `low` table with sparse/disjoint `gamma` supports.
            let shared_low_a: Vec<F128> = (0..block_len).map(|_| ext(&mut seed)).collect();
            let shared_low_b: Vec<F128> = (0..block_len).map(|_| ext(&mut seed)).collect();
            let mut lane_terms = Vec::new();
            for c in 0..8usize {
                let low = if c < 5 { shared_low_a.clone() } else { shared_low_b.clone() };
                let mut gamma = vec![F128::ZERO; n_blocks];
                if c != 4 {
                    for h in 0..n_blocks {
                        if (h / 16) % 4 == (c % 4) || (c == 0 && h == n_blocks - 1) {
                            gamma[h] = ext(&mut seed);
                        }
                    }
                }
                lane_terms.push(LaneTerm {
                    lane: c % n_lanes,
                    low,
                    gamma,
                    lambda: ext(&mut seed),
                });
            }

            let basis = initial_basis6(&stack, log_n, lane_vars, &[], &lane_terms, &[]);
            let terms = &basis.terms;
            let n_terms = terms.n_terms();
            let slots = 3usize;
            let live_masks: Vec<Vec<bool>> = (0..n_lanes * slots)
                .map(|idx| (0..n_terms).map(|c| ((idx + c) % 3) == 0).collect())
                .collect();

            let run = |use_bm: bool| {
                terms.project_rows_with(
                    n_lanes,
                    slots,
                    use_bm,
                    |l, s| &live_masks[l * slots + s],
                    |l, blocks, feed| {
                        let lane = &stack[l * lane_len..(l + 1) * lane_len];
                        for start in blocks.clone().step_by(SWEEP) {
                            let sweep = start..(start + SWEEP).min(blocks.end);
                            let words = sweep.start << low_vars..sweep.end << low_vars;
                            let reps = terms.lane_repeats(l, sweep.clone());
                            for slot in 0..slots {
                                if !use_bm || feed.needed(slot, &sweep) {
                                    feed.put(slot, start, &lane[words.clone()], if slot == 0 { reps } else { &[] });
                                }
                            }
                        }
                    },
                )
            };

            let dense = run(false);
            let fast = run(true);
            for l in 0..n_lanes {
                for s in 0..slots {
                    let mask = &live_masks[l * slots + s];
                    let off = (l * slots + s) * n_terms;
                    for c in 0..n_terms {
                        if mask[c] {
                            assert_eq!(fast[off + c], dense[off + c], "mismatch lane={l} slot={s} claim={c}");
                        }
                    }
                }
            }
        }
    }
}
