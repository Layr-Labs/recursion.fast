//! Level 0's fold rounds, on the weight's terms and the lanes' projections onto them.
//!
//! The weight is never written out over the stack: it stays `b(l, x) = sum_t A(l, t) K_t(x)`, and a round's table
//! is the rows of `A` against the projections `P(l, t) = sum_x lane(l, x) K_t(x)` of the lanes it needs (see the
//! `basis` module of `stack_open`). Round 1 projects the stack and `X` times its even lanes. A later round projects
//! `X F` and fills in missing cross terms from the newly folded lanes.
//!
//! A fold folds `A` and the projections only. Its lanes are written by the next round's table: one pass folds the
//! round's pairs `(F, G)` into `P = G + alpha F + beta X F`, writes them out as the next round's pairs, and projects
//! `X` times each pair's first. Round 1's pairs are the stack's lanes, read in place. The last fold's one lane is
//! written out at the end, and the weight is lifted for it.
//!
//! The stack's absent lanes are zero, so they take no projection, but `A` keeps a row for every lane: a claim's weight
//! may reach past the committed lanes. A lane without a partner folds against zero, its row of `A` against its
//! partner's.
//!
//! For each pair, only terms weighted by one or both rows of `A` contribute. The carried projections
//! cover every term with nonzero weight on its own lane, since interpolation of two zeros is zero.
//! When a term is weighted only by the other lane, project this lane on demand in the same pass that
//! writes its coefficients. The invariant covers point, lane and ring terms, including cancellation.
//!
//! Where the stack's blocks under a lane `X F` repeat, its blocks repeat past their first few words (one more per
//! round, from multiplying by `X`), so a block of `X F` is a repeat when those words are too.

use std::cell::RefCell;

use primitives::field::{F64, F64x8, F128, F128x8, Prod8};
use primitives::multilinear::interp;
use primitives::stream::Stream;

use crate::stack_open::{SWEEP, Terms};
use crate::whir::{FoldChallenges, FoldTable, InitialBasis};
use crate::xmul::{exponents8, mul_x_block, multiples, sums8, x_at};

/// Per-thread reusable scratch for `project_stack` and `write_pairs`, avoiding per-task heap
/// allocations and zeroing on the single global glibc arena.
#[derive(Default)]
struct LaneScratch {
    x: Vec<F64>,
    pa: Vec<F128>,
    pb: Vec<F128>,
    xf: Vec<F128>,
    limbs: [[Vec<F64>; 2]; 3],
}

thread_local! {
    static LANE_SCRATCH: RefCell<LaneScratch> = RefCell::new(LaneScratch::default());
}

#[inline(always)]
fn ensure_len<T: Copy + Default>(v: &mut Vec<T>, len: usize) {
    if v.len() < len {
        v.resize(len, T::default());
    }
}

/// The words of a block of a round-`r` lane `X F` that can differ from the block before when the stack's blocks under
/// it repeat: its first `r`. Later rounds skip no blocks.
const HEAD: usize = 8;

/// Coefficients per task where the last lane is written out.
const COLS: usize = 1 << 13;

/// A later round's projection slots per pair: the limbs of `X F`, of its first lane and of its second.
const SLOTS: usize = 6;

#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
#[inline]
unsafe fn split_f128_limbs(values: &[F128], lo: &mut [F64], hi: &mut [F64]) {
    use core::arch::x86_64::*;
    debug_assert_eq!(values.len(), lo.len());
    debug_assert_eq!(values.len(), hi.len());
    debug_assert!(values.len().is_multiple_of(8));
    unsafe {
        let idx_lo = _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14);
        let idx_hi = _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15);
        let src = values.as_ptr().cast::<u64>();
        let dlo = lo.as_mut_ptr().cast::<u64>();
        let dhi = hi.as_mut_ptr().cast::<u64>();
        let n = values.len();
        let mut i = 0usize;
        while i < n {
            let a = _mm512_loadu_si512(src.add(2 * i).cast());
            let b = _mm512_loadu_si512(src.add(2 * i + 8).cast());
            let vlo = _mm512_permutex2var_epi64(a, idx_lo, b);
            let vhi = _mm512_permutex2var_epi64(a, idx_hi, b);
            _mm512_storeu_si512(dlo.add(i).cast(), vlo);
            _mm512_storeu_si512(dhi.add(i).cast(), vhi);
            i += 8;
        }
    }
}

/// `sum_t a[t] * p[t]`.
fn dot(a: &[F128], p: &[F128]) -> F128 {
    let n = a.len().min(p.len());
    let ((a8, a_r), (p8, p_r)) = (a[..n].as_chunks::<8>(), p[..n].as_chunks::<8>());
    let mut acc = Prod8::ZERO;
    for (ac, pc) in a8.iter().zip(p8) {
        let av = F128x8::from_array(ac);
        if !av.is_all_zero() {
            acc ^= av.mul_unreduced(F128x8::from_array(pc));
        }
    }
    let mut sum = acc.reduce();
    for (&x, &y) in a_r.iter().zip(p_r) {
        if !x.is_zero() {
            sum += x * y;
        }
    }
    sum
}

/// A lane's coefficient `c`, zero past it.
fn outside<T: Copy + Default>(lane: &[T]) -> impl Fn(usize) -> T + '_ {
    |c| lane.get(c).copied().unwrap_or_default()
}

/// A round's pairs `(F, G)`.
enum Pairs {
    /// Round 1's: the committed lanes two by two.
    Stack,
    /// A later round's, `len` coefficients each, a missing `G` zero.
    Stored { f: Vec<F128>, g: Vec<F128>, len: usize },
}

/// A round's folded lanes `P = G + alpha F + beta X F`, one coefficient longer than its pairs, read anywhere.
struct Folded<'a> {
    pairs: &'a Pairs,
    stack: &'a [F64],
    lane_block: usize,
    n_stack: usize,
    ch: FoldChallenges,
    /// Pre-packed `F128x8` vectors for `exponents8(t0)` (`t0 < 32`), avoiding per-chunk `from_array` repack.
    cx_vecs: [F128x8; 32],
}

impl Folded<'_> {
    fn count(&self) -> usize {
        match self.pairs {
            Pairs::Stack => self.n_stack.div_ceil(2),
            Pairs::Stored { f, len, .. } => f.len() / len,
        }
    }

    fn len(&self) -> usize {
        1 + match self.pairs {
            Pairs::Stack => self.lane_block,
            Pairs::Stored { len, .. } => *len,
        }
    }

    fn stack_lane(&self, l: usize) -> Option<&[F64]> {
        (l < self.n_stack).then(|| &self.stack[l * self.lane_block..(l + 1) * self.lane_block])
    }

    /// `P_i[c]`, zero past the lanes.
    fn at(&self, i: usize, c: usize) -> F128 {
        let FoldChallenges { alpha, beta } = self.ch;
        match self.pairs {
            Pairs::Stack => self.stack_lane(2 * i).map_or(F128::ZERO, |f| {
                let g = self.stack_lane(2 * i + 1).map_or(F64::ZERO, |g| outside(g)(c));
                F128::from(g) + alpha.mul_base(outside(f)(c)) + beta.mul_base(x_at(f, c))
            }),
            Pairs::Stored { f, g, len } => match (f.get(i * len..(i + 1) * len), g.get(i * len..(i + 1) * len)) {
                (Some(f), Some(g)) => outside(g)(c) + alpha * outside(f)(c) + beta * x_at(f, c),
                _ => F128::ZERO,
            },
        }
    }

    /// `P_i` over the `out.len()` coefficients from `first`, a power of two that divides `first`, inside the low part.
    ///
    /// `X` multiplies column `c` by `A_t` after summing two coefficients, so a multiple of `X` enters as the sums, the
    /// `A_t` folded into its challenge.
    fn block(&self, i: usize, first: usize, out: &mut [F128]) {
        let n = out.len();
        let alpha = F128x8::splat(self.ch.alpha);
        let out = out.as_chunks_mut::<8>().0;
        let cx_vecs = &self.cx_vecs;
        match self.pairs {
            Pairs::Stack => {
                let f = self.stack_lane(2 * i).expect("a folded lane has its first");
                let (fb, f8) = (&f[first..first + n], f[first..first + n].as_chunks::<8>().0);
                if let Some(g) = self.stack_lane(2 * i + 1) {
                    let g8 = g[first..first + n].as_chunks::<8>().0;
                    for (q, o) in out.iter_mut().enumerate() {
                        let (sf, t0) = sums8(fb, q, first, outside(f));
                        let sum = alpha.mul_base_unreduced(F64x8::from_array(&f8[q]))
                            ^ cx_vecs[t0].mul_base_unreduced(F64x8::from_array(&sf));
                        *o = (sum.reduce_lanes() + F128x8::from(F64x8::from_array(&g8[q]))).to_array();
                    }
                } else {
                    for (q, o) in out.iter_mut().enumerate() {
                        let (sf, t0) = sums8(fb, q, first, outside(f));
                        let sum = alpha.mul_base_unreduced(F64x8::from_array(&f8[q]))
                            ^ cx_vecs[t0].mul_base_unreduced(F64x8::from_array(&sf));
                        *o = sum.reduce_lanes().to_array();
                    }
                }
            }
            Pairs::Stored { f, g, len } => {
                let (f, g) = (&f[i * len..(i + 1) * len], &g[i * len..(i + 1) * len]);
                let fb = &f[first..first + n];
                let (f8, g8) = (fb.as_chunks::<8>().0, g[first..first + n].as_chunks::<8>().0);
                for (q, o) in out.iter_mut().enumerate() {
                    let (sf, t0) = sums8(fb, q, first, outside(f));
                    let sum =
                        alpha.mul_unreduced(F128x8::from_array(&f8[q])) ^ cx_vecs[t0].mul_unreduced(F128x8::from_array(&sf));
                    *o = (F128x8::from_array(&g8[q]) + sum.reduce_lanes()).to_array();
                }
            }
        }
    }
}

/// What a round's table leaves for its fold: the projections of `X F` per pair, and the pairs.
struct Pending {
    pxf: Vec<F128>,
    pairs: Pairs,
}

pub(crate) struct LaneRounds {
    /// The committed lanes, read until round 2's table (or `finish` after one round), then freed unless `keep_stack`.
    stack: Vec<F64>,
    keep_stack: bool,
    lane_block: usize,
    n_stack: usize,
    terms: Terms,
    n_terms: usize,
    /// The current lanes that carry data: their count and their projections; `A` has a row for every lane.
    n_lanes: usize,
    a: Vec<F128>,
    p: Vec<F128>,
    /// (first term, per-lane rows) supplied by earlier calculations on this stack.
    cached: Vec<(usize, Vec<F128>)>,
    /// Column and P(X^j lane) for 1 <= j <= the remaining number of even folds.
    moments: Option<(usize, Vec<Vec<[F128; 128]>>)>,
    /// The pairs the last fold folded and its challenges; before round 1, the lanes are the stack's.
    folded: Option<(Pairs, FoldChallenges)>,
    pending: Option<Pending>,
    /// Rounds whose tables are taken.
    round: usize,
}

impl LaneRounds {
    pub(crate) fn new(stack: Vec<F64>, basis: InitialBasis, lane_block: usize, keep_stack: bool) -> Self {
        let InitialBasis { a, n_terms, terms } = basis;
        assert!(lane_block > 0 && stack.len().is_multiple_of(lane_block));
        assert_eq!(lane_block, 1 << terms.lane_vars());
        let n_lanes = stack.len() / lane_block;
        assert!(a.len().is_multiple_of(n_terms) && a.len() >= n_lanes * n_terms);
        Self {
            stack,
            keep_stack,
            lane_block,
            n_stack: n_lanes,
            terms,
            n_terms,
            n_lanes,
            a,
            p: Vec::new(),
            cached: Vec::new(),
            moments: None,
            folded: None,
            pending: None,
            round: 0,
        }
    }

    fn row<'a>(&self, t: &'a [F128], l: usize) -> Option<&'a [F128]> {
        t.get(l * self.n_terms..(l + 1) * self.n_terms)
    }

    fn view<'a>(&'a self, pairs: &'a Pairs, ch: FoldChallenges) -> Folded<'a> {
        let cx = multiples(ch.beta);
        let mut base = exponents8(0).map(|t| cx[t]);
        let cx_vecs = std::array::from_fn(|t0| {
            base[0] = cx[t0];
            F128x8::from_array(&base)
        });
        Folded {
            pairs,
            stack: &self.stack,
            lane_block: self.lane_block,
            n_stack: self.n_stack,
            ch,
            cx_vecs,
        }
    }

    pub(crate) fn reuse_points(&mut self, point: &[F128], words: &[F128]) {
        assert_eq!(self.round, 0);
        if words.len() == self.n_stack && let Some(c) = self.terms.point_column(point) {
            self.cached.push((c, words.to_vec()));
        }
    }

    pub(crate) fn reuse_slices(&mut self, point: &[F128], slices: &[[F128; 64]], powers: &[Vec<[F64; 128]>]) {
        assert_eq!(self.round, 0);
        if slices.len() == self.n_stack && let Some(c) = self.terms.ring_column(point) {
            let mut rows = Vec::with_capacity(slices.len() * 128);
            for slot in slices {
                rows.extend(crate::tensor_algebra::transpose_s_hat(slot).map(F128::from));
            }
            self.cached.push((c, rows));
            if self.lane_block == 1 << 18 && self.n_stack == 43 && powers.len() == self.n_stack
                && self.a.len() == self.n_terms * 64
                && powers.iter().enumerate().all(|(l, p)| p.len() == 6 - l.count_ones() as usize) {
                let levels = powers.iter().map(|p| p.iter().map(|v| v.map(F128::from)).collect()).collect();
                self.moments = Some((c, levels));
            }
        }
    }

    /// Round 1's projections, each pair's onto the terms `needs` marks for it: every lane's into `p`, and `X F`'s per
    /// pair.
    fn project_stack(&mut self, needs: &[bool]) -> Vec<F128> {
        let (nt, n, lb) = (self.n_terms, self.n_lanes, self.lane_block);
        let (stack, terms) = (&self.stack, &self.terms);
        let low = terms.low_vars();
        // The table has already removed shifted terms supplied by moments.
        // The remaining cached point projections only apply to unshifted lanes.
        let mut direct = needs.to_vec();
        for (first, data) in &self.cached {
            let width = data.len() / n;
            for lane in direct.chunks_exact_mut(nt) {
                lane[*first..*first + width].fill(false);
            }
        }
        let rows = tracing::info_span!("Project", lanes = n + n.div_ceil(2)).in_scope(|| {
            terms.project_rows(
                n,
                2,
                |l, slot| {
                    let mask = if slot == 0 { &direct[..] } else { needs };
                    &mask[l / 2 * nt..][..nt]
                },
                |l, blocks, feed| {
                    let lane = &stack[l * lb..(l + 1) * lb];
                    let tags = terms.lane_repeats(l, blocks.clone());
                    let mut x_tags = [false; SWEEP];
                    // The block before's first word of `X F`.
                    let mut last = None;
                    LANE_SCRATCH.with_borrow_mut(|sc| {
                        if l % 2 == 0 {
                            ensure_len(&mut sc.x, SWEEP << low);
                        }
                        for start in blocks.clone().step_by(SWEEP) {
                            let sweep = start..(start + SWEEP).min(blocks.end);
                            let words = sweep.start << low..sweep.end << low;
                            feed(0, start, &lane[words.clone()], terms.lane_repeats(l, sweep.clone()));
                            if l % 2 != 0 {
                                continue;
                            }
                            for (k, b) in sweep.clone().enumerate() {
                                let (first, out) = (b << low, &mut sc.x[k << low..(k + 1) << low]);
                                mul_x_block(&lane[first..first + out.len()], first, outside(lane), out);
                                x_tags[k] = last == Some(out[0]) && tags.get(b - blocks.start) == Some(&true);
                                last = Some(out[0]);
                            }
                            feed(1, start, &sc.x[..words.len()], &x_tags[..sweep.len()]);
                        }
                    });
                },
            )
        });
        self.p = rows.chunks_exact(nt).step_by(2).flatten().copied().collect();
        for (first, data) in self.cached.drain(..) {
            let width = data.len() / n;
            for (lane, src) in self.p.chunks_exact_mut(nt).zip(data.chunks_exact(width)) {
                lane[first..first + width].copy_from_slice(src);
            }
        }
        // Lane `2m`'s second slot.
        rows.chunks_exact(nt).skip(1).step_by(4).flatten().copied().collect()
    }

    /// A later round's pairs, the last fold's lanes, written out, `X F`'s projection per pair onto the terms `needs`
    /// marks for it, and each lane's onto the terms `fresh` marks for it, as `(index into p, value)`.
    fn write_pairs(&self, folded: &Folded, needs: &[bool], fresh: &[bool]) -> (Pairs, Vec<F128>, Vec<(usize, F128)>) {
        let (nt, lb, terms) = (self.n_terms, self.lane_block, &self.terms);
        let (count, len) = (folded.count(), folded.len());
        let n_pairs = count.div_ceil(2);
        let (low, block) = (terms.low_vars(), 1usize << terms.low_vars());
        // The stack lanes under a pair's `F`, and the words of `X F` a repeat of theirs leaves free.
        let (group, head) = (1usize << (self.round - 1), self.round);
        // SAFETY: the pass writes every low coefficient and the loop after it every high one, before any is read.
        let (mut f, mut g) = unsafe {
            (
                primitives::uninit_vec(n_pairs * len),
                primitives::uninit_vec(n_pairs * len),
            )
        };
        let (fp, gp) = (parallel::SendPtr(f.as_mut_ptr()), parallel::SendPtr(g.as_mut_ptr()));
        let live = |m: usize, slot: usize| match slot {
            0 | 1 => &needs[m * nt..][..nt],
            _ => &fresh[(2 * m + (slot - 2) / 2) * nt..][..nt],
        };
        let use_stream = 2 * n_pairs * len * std::mem::size_of::<F128>() >= (24 << 20);
        let rows = tracing::info_span!("Project", lanes = n_pairs).in_scope(|| {
            terms.project_rows(n_pairs, SLOTS, live, |m, blocks, feed| {
                let stream = use_stream.then(Stream::new);
                let live_slots = [0, 2, 4].map(|slot| live(m, slot).contains(&true));
                let mut tags = [false; SWEEP];
                let stacked = 2 * m * group..((2 * m + 1) * group).min(self.n_stack);
                let repeats = |b: usize| {
                    head <= HEAD
                        && stacked
                            .clone()
                            .all(|l| terms.lane_repeats(l, b..b + 1).first() == Some(&true))
                };
                // The block before's last `F` coefficient and first words of `X F`.
                let mut last: Option<(F128, [F128; HEAD])> = None;
                LANE_SCRATCH.with_borrow_mut(|sc| {
                    ensure_len(&mut sc.pa, block);
                    ensure_len(&mut sc.pb, block);
                    ensure_len(&mut sc.xf, block);
                    for (need, pair) in live_slots.iter().zip(&mut sc.limbs) {
                        if *need {
                            ensure_len(&mut pair[0], SWEEP << low);
                            ensure_len(&mut pair[1], SWEEP << low);
                        }
                    }
                    let (pa, pb, xf) = (&mut sc.pa[..block], &mut sc.pb[..block], &mut sc.xf[..block]);
                    for start in blocks.clone().step_by(SWEEP) {
                        let sweep = start..(start + SWEEP).min(blocks.end);
                        for (k, b) in sweep.clone().enumerate() {
                            let first = b << low;
                            folded.block(2 * m, first, pa);
                            if 2 * m + 1 < count {
                                folded.block(2 * m + 1, first, pb);
                            } else {
                                pb.fill(F128::ZERO);
                            }
                            // SAFETY: each task owns its blocks of its pair.
                            unsafe {
                                let fd = fp.slice(m * len + first, block);
                                let gd = gp.slice(m * len + first, block);
                                if let Some(ref s) = stream {
                                    s.copy(fd, pa);
                                    s.copy(gd, pb);
                                } else {
                                    fd.copy_from_slice(pa);
                                    gd.copy_from_slice(pb);
                                }
                            }
                            let outside = |c: usize| match last {
                                Some((before, _)) if c + 1 == first => before,
                                _ => folded.at(2 * m, c),
                            };
                            mul_x_block(pa, first, outside, xf);
                            let words: [F128; HEAD] = xf[..HEAD].try_into().expect("a block holds its head");
                            tags[k] = last.is_some_and(|(_, w)| w == words) && repeats(b);
                            last = Some((pa[block - 1], words));
                            for ((&need, [lo, hi]), values) in live_slots.iter().zip(&mut sc.limbs).zip([&*xf, &*pa, &*pb]) {
                                if need {
                                    let lo_dst = &mut lo[k << low..(k + 1) << low];
                                    let hi_dst = &mut hi[k << low..(k + 1) << low];
                                    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
                                    unsafe {
                                        split_f128_limbs(values, lo_dst, hi_dst);
                                    }
                                    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
                                    for ((lo, hi), v) in lo_dst.iter_mut().zip(hi_dst).zip(values) {
                                        let [l, h] = v.to_limbs();
                                        (*lo, *hi) = (F64(l), F64(h));
                                    }
                                }
                            }
                        }
                        let words = sweep.len() << low;
                        for (slot, (&need, [lo, hi])) in (0..).step_by(2).zip(live_slots.iter().zip(&sc.limbs)) {
                            if need {
                                // Only `X F` has repeat tags.
                                let tags = if slot == 0 { &tags[..sweep.len()] } else { &[] };
                                feed(slot, start, &lo[..words], tags);
                                feed(slot + 1, start, &hi[..words], tags);
                            }
                        }
                    }
                });
            })
        });
        for m in 0..n_pairs {
            for c in lb..len {
                f[m * len + c] = folded.at(2 * m, c);
                g[m * len + c] = folded.at(2 * m + 1, c);
            }
        }
        // A projection from its limbs' in slots `slot` and `slot + 1` of pair `m`.
        let join = |m: usize, slot: usize, t: usize| {
            rows[(m * SLOTS + slot) * nt + t] + F128::Y * rows[(m * SLOTS + slot + 1) * nt + t]
        };
        let pxf = (0..n_pairs * nt).map(|i| join(i / nt, 0, i % nt)).collect();
        let own = (0..fresh.len())
            .filter(|&i| fresh[i])
            .map(|i| {
                let (l, t) = (i / nt, i % nt);
                (i, join(l / 2, 2 + 2 * (l % 2), t))
            })
            .collect();
        (Pairs::Stored { f, g, len }, pxf, own)
    }

    /// The round's table.
    pub(crate) fn table(&mut self) -> FoldTable {
        let (nt, n_pairs) = (self.n_terms, self.n_lanes.div_ceil(2));
        self.round += 1;
        // Each table entry pairs a projection of F, G or X F with one of
        // the two rows of A. This applies to point and lane terms just as
        // it does to ring coordinates. Skip a term when both weights vanish.
        let weighs = |l: usize, t: usize| self.a.get(l * nt + t).is_some_and(|a| !a.is_zero());
        let mut needs: Vec<bool> = (0..n_pairs * nt)
            .map(|i| {
                let (m, t) = (i / nt, i % nt);
                weighs(2 * m, t) || weighs(2 * m + 1, t)
            })
            .collect();
        if let Some((col, _)) = &self.moments {
            for m in needs.chunks_exact_mut(nt) {
                m[*col..*col+128].fill(false);
            }
        }
        let (pairs, mut pxf) = match self.folded.take() {
            None => (Pairs::Stack, self.project_stack(&needs)),
            Some((pairs, ch)) => {
                // A nonzero folded weight implies at least one nonzero parent
                // weight, so its projection was computed by the previous pair.
                // If only the partner has weight, project this lane directly
                // from the folded coefficients before taking the cross terms.
                let fresh: Vec<bool> = (0..2 * n_pairs * nt)
                    .map(|i| {
                        let (l, t) = (i / nt, i % nt);
                        l < self.n_lanes && needs[l / 2 * nt + t] && !weighs(l, t)
                    })
                    .collect();
                let (written, pxf, own) = self.write_pairs(&self.view(&pairs, ch), &needs, &fresh);
                for (i, value) in own {
                    self.p[i] = value;
                }
                // Round 2 read the stack's pairs last.
                if matches!(pairs, Pairs::Stack) && !self.keep_stack {
                    // lvm6 `release-more`: dead for the rest of the process, so to the prover's release hook (its
                    // pages go back to the kernel off the critical path; freed as before without a hook)
                    primitives::release::give(std::mem::take(&mut self.stack));
                }
                (written, pxf)
            }
        };

        let zero = vec![F128::ZERO; nt];
        if let Some((col, levels)) = &self.moments {
            for (m, row) in pxf.chunks_exact_mut(nt).enumerate() {
                row[*col..*col+128].copy_from_slice(&levels[2*m][0]);
            }
        }
        let mut table = [F128::ZERO; 4];
        for m in 0..n_pairs {
            let f = self.row(&self.p, 2 * m).expect("a pair's first lane is present");
            let g = self.row(&self.p, 2 * m + 1).unwrap_or(&zero);
            let a0 = self.row(&self.a, 2 * m).expect("a pair's first lane is present");
            let a1 = self.row(&self.a, 2 * m + 1).unwrap_or(&zero);
            let xf = &pxf[m * nt..][..nt];
            for (s, v) in table
                .iter_mut()
                .zip([dot(a0, g), dot(a0, f) + dot(a1, f), dot(a0, xf), dot(a1, xf)])
            {
                *s += v;
            }
        }
        self.pending = Some(Pending { pxf, pairs });
        table
    }

    /// The round's fold: `A`'s rows at `alpha`, and the projections of the lanes `P = G + alpha F + beta X F`, which
    /// the next table writes out.
    pub(crate) fn fold(&mut self, ch: &FoldChallenges) {
        let Pending { pxf, pairs } = self.pending.take().expect("a table before its fold");
        let (nt, n_pairs) = (self.n_terms, self.n_lanes.div_ceil(2));
        let FoldChallenges { alpha, beta } = *ch;
        if let Some((_, levels)) = &mut self.moments {
            // P is linear on the low part; high coefficients never feed back.
            // Multiply the even child by X by advancing one position in its list.
            *levels = levels.chunks(2).map(|pair| {
                let f = &pair[0];
                (0..f.len()-1).map(|d| std::array::from_fn(|k| {
                    let g = pair.get(1).map_or(F128::ZERO, |g| g[d][k]);
                    g + alpha * f[d][k] + beta * f[d+1][k]
                })).collect()
            }).collect();
        }
        self.a = (0..(self.a.len() / nt).div_ceil(2) * nt)
            .map(|i| {
                let (m, t) = (i / nt, i % nt);
                let a1 = self.a.get((2 * m + 1) * nt + t).copied().unwrap_or(F128::ZERO);
                interp(self.a[2 * m * nt + t], a1, alpha)
            })
            .collect();
        let zero = vec![F128::ZERO; nt];
        let mut p = Vec::with_capacity(n_pairs * nt);
        for (m, xf) in pxf.chunks_exact(nt).enumerate() {
            let f = self.row(&self.p, 2 * m).expect("a pair's first lane is present");
            let g = self.row(&self.p, 2 * m + 1).unwrap_or(&zero);
            p.extend(f.iter().zip(g).zip(xf).map(|((&f, &g), &xf)| g + alpha * f + beta * xf));
        }
        self.p = p;
        self.folded = Some((pairs, *ch));
        self.n_lanes = n_pairs;
    }

    /// The one lane left, low coefficients then high, the weight lifted over its low coefficients, and the committed
    /// lanes if `keep_stack`.
    pub(crate) fn finish(self) -> (Vec<F128>, Vec<F128>, Vec<F64>) {
        assert_eq!(
            (self.n_lanes, self.a.len()),
            (1, self.n_terms),
            "every lane variable is folded"
        );
        let (pairs, ch) = self.folded.as_ref().expect("a fold before the end");
        let folded = self.view(pairs, *ch);
        let (len, lb) = (folded.len(), self.lane_block);
        let lane = tracing::info_span!("Lanes", len).in_scope(|| {
            let cols = COLS.min(lb);
            // SAFETY: the fill writes every element, and reads none.
            unsafe {
                primitives::filled_vec(len, |out: &mut [F128]| {
                    let (low, high) = out.split_at_mut(lb);
                    parallel::chunks_mut(low, cols, |t, out| {
                        folded.block(0, t * cols, out);
                    });
                    for (c, o) in (lb..).zip(high) {
                        *o = folded.at(0, c);
                    }
                })
            }
        });
        let w = tracing::info_span!("Lift").in_scope(|| self.terms.lift(&self.a));
        (lane, w, if self.keep_stack { self.stack } else { Vec::new() })
    }
}
