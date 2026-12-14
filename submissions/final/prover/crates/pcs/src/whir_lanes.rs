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
use std::sync::OnceLock;

use primitives::field::{F64, F64x8, F128, F128x8, Prod8};
use primitives::multilinear::interp;
use primitives::stream::Stream;

use crate::stack_open::{SWEEP, Terms};
use crate::whir::{FoldChallenges, FoldTable, InitialBasis};
use crate::xmul::{exponents8, mul_x_block, multiples, sums8, sums8_nonzero_with, x_at, x2_at, x3_at};

#[inline(always)]
fn prefetch_t0<T>(ptr: *const T) {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: `prefetcht0` never faults on any address (including past end of slice).
    unsafe {
        core::arch::x86_64::_mm_prefetch::<{ core::arch::x86_64::_MM_HINT_T0 }>(ptr.cast());
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = ptr;
}

/// Runtime control for Lazy Base4 / Base8 affine WHIR (`Pairs::Stack2` / `Pairs::Stack4`):
/// - `0`: materialize every round via `Pairs::Stored` (original Base2)
/// - `4`: Lazy Base4 (skip round 2's `Pairs::Stored` write, fold 4 base lanes directly in round 3)
/// - `8` (default): Lazy Base8 (skip round 2 & round 3's `Pairs::Stored` writes, fold 8 base lanes directly in round 4)
#[inline(always)]
fn lazy_base() -> usize {
    static BASE: OnceLock<usize> = OnceLock::new();
    *BASE.get_or_init(|| match std::env::var("LVM6_LAZY_WHIR").as_deref() {
        Ok("0") => 0,
        Ok("4") => 4,
        _ => 8,
    })
}

/// Per-thread reusable scratch for `project_stack`, `write_pairs`, and `project_lazy_pairs`,
/// avoiding per-task heap allocations and zeroing on the single global glibc arena.
#[derive(Default)]
struct LaneScratch {
    x: Vec<F64>,
    pa: Vec<F128>,
    pb: Vec<F128>,
    xf: Vec<F128>,
    limbs: [[Vec<F64>; 2]; 3],
}

/// Dedicated per-thread scratch for `Folded::block` (`Pairs::Stack2` / `Pairs::Stack4`), kept
/// separate from `LANE_SCRATCH` because `Folded::block` is called from inside `LANE_SCRATCH` borrows.
#[derive(Default)]
struct BlockScratch {
    x1: Vec<F64>,
    x2: Vec<F64>,
    acc: Vec<Prod8>,
}

thread_local! {
    static LANE_SCRATCH: RefCell<LaneScratch> = RefCell::new(LaneScratch::default());
    static BLOCK_SCRATCH: RefCell<BlockScratch> = RefCell::new(BlockScratch::default());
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

fn make_cx_vecs(c: F128) -> [F128x8; 32] {
    let cx = multiples(c);
    let mut base = exponents8(0).map(|t| cx[t]);
    std::array::from_fn(|t0| {
        base[0] = cx[t0];
        F128x8::from_array(&base)
    })
}

/// A round's pairs `(F, G)`.
enum Pairs {
    /// Round 1's: the committed lanes two by two.
    Stack,
    /// Round 2's (Lazy Base4): round 1's folded lanes, unmaterialized from `stack` + `ch1`.
    Stack2 { ch1: FoldChallenges },
    /// Round 3's (Lazy Base8): round 2's folded lanes, unmaterialized from `stack` + `ch1, ch2`.
    Stack4 { ch1: FoldChallenges, ch2: FoldChallenges },
    /// A later round's, `len` coefficients each, a missing `G` zero.
    Stored { f: Vec<F128>, g: Vec<F128>, len: usize },
}

/// Precomputed scalar and `X`-multiplied challenge vectors for direct Base4 (`Pairs::Stack2`) evaluation.
struct Stack2Plan {
    a1: F128,
    b1: F128,
    a2: F128,
    b2: F128,
    c0: F128,
    c1: F128,
    c2: F128,
    a1_v: F128x8,
    a2_v: F128x8,
    c0_v: F128x8,
    c1_v: F128x8,
    b1_x: [F128x8; 32],
    b2_x: [F128x8; 32],
    c2_x: [F128x8; 32],
}

impl Stack2Plan {
    fn new(ch1: FoldChallenges, ch2: FoldChallenges) -> Self {
        let (a1, b1) = (ch1.alpha, ch1.beta);
        let (a2, b2) = (ch2.alpha, ch2.beta);
        let c0 = a2 * a1;
        let c1 = a2 * b1 + b2 * a1;
        let c2 = b2 * b1;
        Self {
            a1,
            b1,
            a2,
            b2,
            c0,
            c1,
            c2,
            a1_v: F128x8::splat(a1),
            a2_v: F128x8::splat(a2),
            c0_v: F128x8::splat(c0),
            c1_v: F128x8::splat(c1),
            b1_x: make_cx_vecs(b1),
            b2_x: make_cx_vecs(b2),
            c2_x: make_cx_vecs(c2),
        }
    }
}

/// Precomputed polynomial coefficients and `X`-scaled vectors for direct Base8 (`Pairs::Stack4`) evaluation.
struct Stack4Plan {
    /// `c[k][d]` is the coefficient of `X^d s_{8i + k}` for `0 <= k < 8`, `0 <= d <= 3`.
    c: [[F128; 4]; 8],
    c_v: [[F128x8; 4]; 8],
    /// Highest-power `X`-multiplied vectors for `k in 0..7`: `k=0` uses `c[0][3]`, `k in {1,2,4}` use `c[k][2]`, `k in {3,5,6}` use `c[k][1]`.
    top_x: [[F128x8; 32]; 7],
}

impl Stack4Plan {
    fn new(ch1: FoldChallenges, ch2: FoldChallenges, ch3: FoldChallenges) -> Self {
        let chs = [ch1, ch2, ch3];
        let mut c = [[F128::ZERO; 4]; 8];
        for (k, row) in c.iter_mut().enumerate() {
            row[0] = F128::ONE;
            let mut deg = 0usize;
            for (r, ch) in chs.iter().enumerate() {
                if (k >> r) & 1 == 0 {
                    let (a, b) = (ch.alpha, ch.beta);
                    for j in (0..=deg).rev() {
                        let v = row[j];
                        row[j + 1] += b * v;
                        row[j] = a * v;
                    }
                    deg += 1;
                }
            }
        }
        let c_v = std::array::from_fn(|k| std::array::from_fn(|d| F128x8::splat(c[k][d])));
        let top_x = std::array::from_fn(|k| {
            let deg = 3 - k.count_ones() as usize;
            make_cx_vecs(c[k][deg])
        });
        Self { c, c_v, top_x }
    }
}

enum FoldedPlan {
    Direct([F128x8; 32]),
    Stack2(Box<Stack2Plan>),
    Stack4(Box<Stack4Plan>),
}

/// A round's folded lanes `P = G + alpha F + beta X F`, one coefficient longer than its pairs, read anywhere.
struct Folded<'a> {
    pairs: &'a Pairs,
    stack: &'a [F64],
    lane_block: usize,
    n_stack: usize,
    ch: FoldChallenges,
    plan: FoldedPlan,
}

impl Folded<'_> {
    fn count(&self) -> usize {
        match self.pairs {
            Pairs::Stack => self.n_stack.div_ceil(2),
            Pairs::Stack2 { .. } => self.n_stack.div_ceil(4),
            Pairs::Stack4 { .. } => self.n_stack.div_ceil(8),
            Pairs::Stored { f, len, .. } => f.len() / len,
        }
    }

    fn len(&self) -> usize {
        1 + match self.pairs {
            Pairs::Stack => self.lane_block,
            Pairs::Stack2 { .. } => self.lane_block + 1,
            Pairs::Stack4 { .. } => self.lane_block + 2,
            Pairs::Stored { len, .. } => *len,
        }
    }

    fn stack_lane(&self, l: usize) -> Option<&[F64]> {
        (l < self.n_stack).then(|| &self.stack[l * self.lane_block..(l + 1) * self.lane_block])
    }

    /// `P_i[c]`, zero past the lanes.
    fn at(&self, i: usize, c: usize) -> F128 {
        let FoldChallenges { alpha, beta } = self.ch;
        match (&self.pairs, &self.plan) {
            (Pairs::Stack, _) => self.stack_lane(2 * i).map_or(F128::ZERO, |f| {
                let g = self.stack_lane(2 * i + 1).map_or(F64::ZERO, |g| outside(g)(c));
                F128::from(g) + alpha.mul_base(outside(f)(c)) + beta.mul_base(x_at(f, c))
            }),
            (Pairs::Stack2 { .. }, FoldedPlan::Stack2(p)) => {
                let Some(s0) = self.stack_lane(4 * i) else {
                    return F128::ZERO;
                };
                let mut v = p.c0.mul_base(outside(s0)(c))
                    + p.c1.mul_base(x_at(s0, c))
                    + p.c2.mul_base(x2_at(s0, c));
                if let Some(s1) = self.stack_lane(4 * i + 1) {
                    v += p.a2.mul_base(outside(s1)(c)) + p.b2.mul_base(x_at(s1, c));
                }
                if let Some(s2) = self.stack_lane(4 * i + 2) {
                    v += p.a1.mul_base(outside(s2)(c)) + p.b1.mul_base(x_at(s2, c));
                }
                if let Some(s3) = self.stack_lane(4 * i + 3) {
                    v += F128::from(outside(s3)(c));
                }
                v
            }
            (Pairs::Stack4 { .. }, FoldedPlan::Stack4(p)) => {
                let mut v = F128::ZERO;
                for k in 0..8 {
                    let Some(sk) = self.stack_lane(8 * i + k) else {
                        break;
                    };
                    let deg = 3 - k.count_ones() as usize;
                    let row = &p.c[k];
                    v += row[0].mul_base(outside(sk)(c));
                    if deg >= 1 {
                        v += row[1].mul_base(x_at(sk, c));
                    }
                    if deg >= 2 {
                        v += row[2].mul_base(x2_at(sk, c));
                    }
                    if deg >= 3 {
                        v += row[3].mul_base(x3_at(sk, c));
                    }
                }
                v
            }
            (Pairs::Stored { f, g, len }, _) => match (f.get(i * len..(i + 1) * len), g.get(i * len..(i + 1) * len)) {
                (Some(f), Some(g)) => outside(g)(c) + alpha * outside(f)(c) + beta * x_at(f, c),
                _ => F128::ZERO,
            },
            _ => unreachable!(),
        }
    }

    /// `P_i` over the `out.len()` coefficients from `first`, a power of two that divides `first`, inside the low part.
    ///
    /// `X` multiplies column `c` by `A_t` after summing two coefficients, so a multiple of `X` enters as the sums, the
    /// `A_t` folded into its challenge.
    fn block(&self, i: usize, first: usize, out: &mut [F128]) {
        let n = out.len();
        if n == 0 {
            return;
        }
        assert!(n >= 8 && n.is_power_of_two() && first.is_multiple_of(n) && (n.trailing_zeros() as usize) < 32);
        let n8 = n / 8;
        let alpha = F128x8::splat(self.ch.alpha);
        let out = out.as_chunks_mut::<8>().0;
        debug_assert_eq!(out.len(), n8);
        match (&self.pairs, &self.plan) {
            (Pairs::Stack, FoldedPlan::Direct(cx_vecs)) => {
                let f = self.stack_lane(2 * i).expect("a folded lane has its first");
                let fb = &f[first..first + n];
                let f8 = fb.as_chunks::<8>().0;
                if let Some(g) = self.stack_lane(2 * i + 1) {
                    let gb = &g[first..first + n];
                    let g8 = gb.as_chunks::<8>().0;
                    let (sf0, t0) = sums8(fb, 0, first, outside(f));
                    let sum0 = alpha.mul_base_unreduced(F64x8::from_array(&f8[0]))
                        ^ cx_vecs[t0].mul_base_unreduced(F64x8::from_array(&sf0));
                    out[0] = (sum0.reduce_lanes() + F128x8::from(F64x8::from_array(&g8[0]))).to_array();
                    let (fp, gp) = (fb.as_ptr(), gb.as_ptr());
                    for q in 1..n8 {
                        prefetch_t0(fp.wrapping_add(8 * q + 64));
                        prefetch_t0(gp.wrapping_add(8 * q + 64));
                        let t0 = 3 + q.trailing_zeros() as usize;
                        let far = 8 * q + (1usize << t0) - 1;
                        // SAFETY: `n` is a power of two >= 8, `1 <= q < n8`, `far < n`, and `t0 < 32`.
                        unsafe {
                            let sf = sums8_nonzero_with(fb, q, far);
                            let sum = alpha.mul_base_unreduced(F64x8::from_array(f8.get_unchecked(q)))
                                ^ cx_vecs.get_unchecked(t0).mul_base_unreduced(F64x8::from_array(&sf));
                            *out.get_unchecked_mut(q) =
                                (sum.reduce_lanes() + F128x8::from(F64x8::from_array(g8.get_unchecked(q)))).to_array();
                        }
                    }
                } else {
                    let (sf0, t0) = sums8(fb, 0, first, outside(f));
                    let sum0 = alpha.mul_base_unreduced(F64x8::from_array(&f8[0]))
                        ^ cx_vecs[t0].mul_base_unreduced(F64x8::from_array(&sf0));
                    out[0] = sum0.reduce_lanes().to_array();
                    let fp = fb.as_ptr();
                    for q in 1..n8 {
                        prefetch_t0(fp.wrapping_add(8 * q + 64));
                        let t0 = 3 + q.trailing_zeros() as usize;
                        let far = 8 * q + (1usize << t0) - 1;
                        // SAFETY: `n` is a power of two >= 8, `1 <= q < n8`, `far < n`, and `t0 < 32`.
                        unsafe {
                            let sf = sums8_nonzero_with(fb, q, far);
                            let sum = alpha.mul_base_unreduced(F64x8::from_array(f8.get_unchecked(q)))
                                ^ cx_vecs.get_unchecked(t0).mul_base_unreduced(F64x8::from_array(&sf));
                            *out.get_unchecked_mut(q) = sum.reduce_lanes().to_array();
                        }
                    }
                }
            }
            (Pairs::Stack2 { .. }, FoldedPlan::Stack2(p)) => {
                let s0 = self.stack_lane(4 * i).expect("a folded lane has its first");
                let s0b = &s0[first..first + n];
                let s0_8 = s0b.as_chunks::<8>().0;
                BLOCK_SCRATCH.with_borrow_mut(|bsc| {
                    ensure_len(&mut bsc.x1, n);
                    let x0 = &mut bsc.x1[..n];
                    mul_x_block(s0b, first, outside(s0), x0);
                    let x0_8 = x0.as_chunks::<8>().0;
                    let x0_out = |c: usize| x_at(s0, c);
                    if let (Some(s1), Some(s2), Some(s3)) = (
                        self.stack_lane(4 * i + 1),
                        self.stack_lane(4 * i + 2),
                        self.stack_lane(4 * i + 3),
                    ) {
                        let (s1b, s2b, s3b) = (&s1[first..first + n], &s2[first..first + n], &s3[first..first + n]);
                        let (s1_8, s2_8, s3_8) = (
                            s1b.as_chunks::<8>().0,
                            s2b.as_chunks::<8>().0,
                            s3b.as_chunks::<8>().0,
                        );
                        {
                            let (sx0, t0) = sums8(x0, 0, first, x0_out);
                            let (ss1, _) = sums8(s1b, 0, first, outside(s1));
                            let (ss2, _) = sums8(s2b, 0, first, outside(s2));
                            let sum = p.c0_v.mul_base_unreduced(F64x8::from_array(&s0_8[0]))
                                ^ p.c1_v.mul_base_unreduced(F64x8::from_array(&x0_8[0]))
                                ^ p.c2_x[t0].mul_base_unreduced(F64x8::from_array(&sx0))
                                ^ p.a2_v.mul_base_unreduced(F64x8::from_array(&s1_8[0]))
                                ^ p.b2_x[t0].mul_base_unreduced(F64x8::from_array(&ss1))
                                ^ p.a1_v.mul_base_unreduced(F64x8::from_array(&s2_8[0]))
                                ^ p.b1_x[t0].mul_base_unreduced(F64x8::from_array(&ss2));
                            out[0] = (sum.reduce_lanes() + F128x8::from(F64x8::from_array(&s3_8[0]))).to_array();
                        }
                        let (p0, p1, p2, p3) = (s0b.as_ptr(), s1b.as_ptr(), s2b.as_ptr(), s3b.as_ptr());
                        for q in 1..n8 {
                            let pf = 8 * q + 64;
                            prefetch_t0(p0.wrapping_add(pf));
                            prefetch_t0(p1.wrapping_add(pf));
                            prefetch_t0(p2.wrapping_add(pf));
                            prefetch_t0(p3.wrapping_add(pf));
                            let t0 = 3 + q.trailing_zeros() as usize;
                            let far = 8 * q + (1usize << t0) - 1;
                            // SAFETY: `n` is a power of two >= 8, `1 <= q < n8`, `far < n`, and `t0 < 32`.
                            unsafe {
                                let sx0 = sums8_nonzero_with(x0, q, far);
                                let ss1 = sums8_nonzero_with(s1b, q, far);
                                let ss2 = sums8_nonzero_with(s2b, q, far);
                                let sum = p.c0_v.mul_base_unreduced(F64x8::from_array(s0_8.get_unchecked(q)))
                                    ^ p.c1_v.mul_base_unreduced(F64x8::from_array(x0_8.get_unchecked(q)))
                                    ^ p.c2_x.get_unchecked(t0).mul_base_unreduced(F64x8::from_array(&sx0))
                                    ^ p.a2_v.mul_base_unreduced(F64x8::from_array(s1_8.get_unchecked(q)))
                                    ^ p.b2_x.get_unchecked(t0).mul_base_unreduced(F64x8::from_array(&ss1))
                                    ^ p.a1_v.mul_base_unreduced(F64x8::from_array(s2_8.get_unchecked(q)))
                                    ^ p.b1_x.get_unchecked(t0).mul_base_unreduced(F64x8::from_array(&ss2));
                                *out.get_unchecked_mut(q) =
                                    (sum.reduce_lanes() + F128x8::from(F64x8::from_array(s3_8.get_unchecked(q))))
                                        .to_array();
                            }
                        }
                    } else {
                        let s1 = self.stack_lane(4 * i + 1);
                        let s2 = self.stack_lane(4 * i + 2);
                        let s3 = self.stack_lane(4 * i + 3);
                        for (q, o) in out.iter_mut().enumerate() {
                            let (sx0, t0_x0) = sums8(x0, q, first, x0_out);
                            let mut sum = p.c0_v.mul_base_unreduced(F64x8::from_array(&s0_8[q]))
                                ^ p.c1_v.mul_base_unreduced(F64x8::from_array(&x0_8[q]))
                                ^ p.c2_x[t0_x0].mul_base_unreduced(F64x8::from_array(&sx0));
                            if let Some(s1) = s1 {
                                let s1b = &s1[first..first + n];
                                let (ss1, t0_1) = sums8(s1b, q, first, outside(s1));
                                sum ^= p.a2_v.mul_base_unreduced(F64x8::from_array(&s1b.as_chunks::<8>().0[q]))
                                    ^ p.b2_x[t0_1].mul_base_unreduced(F64x8::from_array(&ss1));
                            }
                            if let Some(s2) = s2 {
                                let s2b = &s2[first..first + n];
                                let (ss2, t0_2) = sums8(s2b, q, first, outside(s2));
                                sum ^= p.a1_v.mul_base_unreduced(F64x8::from_array(&s2b.as_chunks::<8>().0[q]))
                                    ^ p.b1_x[t0_2].mul_base_unreduced(F64x8::from_array(&ss2));
                            }
                            let mut res = sum.reduce_lanes();
                            if let Some(s3) = s3 {
                                res = res + F128x8::from(F64x8::from_array(&s3[first..first + n].as_chunks::<8>().0[q]));
                            }
                            *o = res.to_array();
                        }
                    }
                });
            }
            (Pairs::Stack4 { .. }, FoldedPlan::Stack4(p)) => {
                BLOCK_SCRATCH.with_borrow_mut(|bsc| {
                    ensure_len(&mut bsc.x1, n);
                    ensure_len(&mut bsc.x2, n);
                    if bsc.acc.len() < n8 {
                        bsc.acc.resize(n8, Prod8::ZERO);
                    }
                    let acc = &mut bsc.acc[..n8];
                    let x1 = &mut bsc.x1[..n];
                    let x2 = &mut bsc.x2[..n];

                    // k = 0 (degree 3)
                    let s0 = self.stack_lane(8 * i).expect("a folded lane has its first");
                    let s0b = &s0[first..first + n];
                    mul_x_block(s0b, first, outside(s0), x1);
                    mul_x_block(x1, first, |c| x_at(s0, c), x2);
                    let (s0_8, x1_8, x2_8) = (s0b.as_chunks::<8>().0, x1.as_chunks::<8>().0, x2.as_chunks::<8>().0);
                    let x2_out = |c: usize| x2_at(s0, c);
                    {
                        let (sx2, t0) = sums8(x2, 0, first, x2_out);
                        acc[0] = p.c_v[0][0].mul_base_unreduced(F64x8::from_array(&s0_8[0]))
                            ^ p.c_v[0][1].mul_base_unreduced(F64x8::from_array(&x1_8[0]))
                            ^ p.c_v[0][2].mul_base_unreduced(F64x8::from_array(&x2_8[0]))
                            ^ p.top_x[0][t0].mul_base_unreduced(F64x8::from_array(&sx2));
                    }
                    for q in 1..n8 {
                        let t0 = 3 + q.trailing_zeros() as usize;
                        let far = 8 * q + (1usize << t0) - 1;
                        unsafe {
                            let sx2 = sums8_nonzero_with(x2, q, far);
                            *acc.get_unchecked_mut(q) = p.c_v[0][0].mul_base_unreduced(F64x8::from_array(s0_8.get_unchecked(q)))
                                ^ p.c_v[0][1].mul_base_unreduced(F64x8::from_array(x1_8.get_unchecked(q)))
                                ^ p.c_v[0][2].mul_base_unreduced(F64x8::from_array(x2_8.get_unchecked(q)))
                                ^ p.top_x[0].get_unchecked(t0).mul_base_unreduced(F64x8::from_array(&sx2));
                        }
                    }

                    // k in {1, 2, 4} (degree 2)
                    for k in [1usize, 2, 4] {
                        let Some(sk) = self.stack_lane(8 * i + k) else {
                            continue;
                        };
                        let skb = &sk[first..first + n];
                        mul_x_block(skb, first, outside(sk), x1);
                        let (sk_8, x1_8) = (skb.as_chunks::<8>().0, x1.as_chunks::<8>().0);
                        let x1_out = |c: usize| x_at(sk, c);
                        let (c0, c1, tx) = (p.c_v[k][0], p.c_v[k][1], &p.top_x[k]);
                        {
                            let (sx1, t0) = sums8(x1, 0, first, x1_out);
                            acc[0] ^= c0.mul_base_unreduced(F64x8::from_array(&sk_8[0]))
                                ^ c1.mul_base_unreduced(F64x8::from_array(&x1_8[0]))
                                ^ tx[t0].mul_base_unreduced(F64x8::from_array(&sx1));
                        }
                        for q in 1..n8 {
                            let t0 = 3 + q.trailing_zeros() as usize;
                            let far = 8 * q + (1usize << t0) - 1;
                            unsafe {
                                let sx1 = sums8_nonzero_with(x1, q, far);
                                *acc.get_unchecked_mut(q) ^= c0.mul_base_unreduced(F64x8::from_array(sk_8.get_unchecked(q)))
                                    ^ c1.mul_base_unreduced(F64x8::from_array(x1_8.get_unchecked(q)))
                                    ^ tx.get_unchecked(t0).mul_base_unreduced(F64x8::from_array(&sx1));
                            }
                        }
                    }

                    // k in {3, 5, 6} (degree 1)
                    for k in [3usize, 5, 6] {
                        let Some(sk) = self.stack_lane(8 * i + k) else {
                            continue;
                        };
                        let skb = &sk[first..first + n];
                        let sk_8 = skb.as_chunks::<8>().0;
                        let (c0, tx) = (p.c_v[k][0], &p.top_x[k]);
                        {
                            let (ssk, t0) = sums8(skb, 0, first, outside(sk));
                            acc[0] ^= c0.mul_base_unreduced(F64x8::from_array(&sk_8[0]))
                                ^ tx[t0].mul_base_unreduced(F64x8::from_array(&ssk));
                        }
                        for q in 1..n8 {
                            let t0 = 3 + q.trailing_zeros() as usize;
                            let far = 8 * q + (1usize << t0) - 1;
                            unsafe {
                                let ssk = sums8_nonzero_with(skb, q, far);
                                *acc.get_unchecked_mut(q) ^= c0.mul_base_unreduced(F64x8::from_array(sk_8.get_unchecked(q)))
                                    ^ tx.get_unchecked(t0).mul_base_unreduced(F64x8::from_array(&ssk));
                            }
                        }
                    }

                    // Finalize with k = 7 (degree 0, coeff = 1)
                    if let Some(s7) = self.stack_lane(8 * i + 7) {
                        let s7_8 = s7[first..first + n].as_chunks::<8>().0;
                        for ((o, a), s7q) in out.iter_mut().zip(acc.iter()).zip(s7_8) {
                            *o = (a.reduce_lanes() + F128x8::from(F64x8::from_array(s7q))).to_array();
                        }
                    } else {
                        for (o, a) in out.iter_mut().zip(acc.iter()) {
                            *o = a.reduce_lanes().to_array();
                        }
                    }
                });
            }
            (Pairs::Stored { f, g, len }, FoldedPlan::Direct(cx_vecs)) => {
                let (f, g) = (&f[i * len..(i + 1) * len], &g[i * len..(i + 1) * len]);
                let (fb, gb) = (&f[first..first + n], &g[first..first + n]);
                let (f8, g8) = (fb.as_chunks::<8>().0, gb.as_chunks::<8>().0);
                {
                    let (sf0, t0) = sums8(fb, 0, first, outside(f));
                    let sum0 =
                        alpha.mul_unreduced(F128x8::from_array(&f8[0])) ^ cx_vecs[t0].mul_unreduced(F128x8::from_array(&sf0));
                    out[0] = (F128x8::from_array(&g8[0]) + sum0.reduce_lanes()).to_array();
                }
                let (fp, gp) = (fb.as_ptr(), gb.as_ptr());
                for q in 1..n8 {
                    prefetch_t0(fp.wrapping_add(8 * q + 32));
                    prefetch_t0(gp.wrapping_add(8 * q + 32));
                    let t0 = 3 + q.trailing_zeros() as usize;
                    let far = 8 * q + (1usize << t0) - 1;
                    // SAFETY: `n` is a power of two >= 8, `1 <= q < n8`, `far < n`, and `t0 < 32`.
                    unsafe {
                        let sf = sums8_nonzero_with(fb, q, far);
                        let sum = alpha.mul_unreduced(F128x8::from_array(f8.get_unchecked(q)))
                            ^ cx_vecs.get_unchecked(t0).mul_unreduced(F128x8::from_array(&sf));
                        *out.get_unchecked_mut(q) =
                            (F128x8::from_array(g8.get_unchecked(q)) + sum.reduce_lanes()).to_array();
                    }
                }
            }
            _ => unreachable!(),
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
    /// `(first_term, per-lane rows)` supplied by earlier calculations on this stack.
    cached: Vec<(usize, Vec<F128>)>,
    /// Column and `P(X^j lane)` for `1 <= j <=` remaining number of even folds.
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
        let plan = match pairs {
            Pairs::Stack | Pairs::Stored { .. } => FoldedPlan::Direct(make_cx_vecs(ch.beta)),
            Pairs::Stack2 { ch1 } => FoldedPlan::Stack2(Box::new(Stack2Plan::new(*ch1, ch))),
            Pairs::Stack4 { ch1, ch2 } => FoldedPlan::Stack4(Box::new(Stack4Plan::new(*ch1, *ch2, ch))),
        };
        Folded {
            pairs,
            stack: &self.stack,
            lane_block: self.lane_block,
            n_stack: self.n_stack,
            ch,
            plan,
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
            if self.lane_block == 1 << 18
                && self.n_stack == 43
                && powers.len() == self.n_stack
                && self.a.len() == self.n_terms * 64
                && powers.iter().enumerate().all(|(l, p)| p.len() == 6 - l.count_ones() as usize)
            {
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
                            if feed.needed(0, &sweep) {
                                feed.put(0, start, &lane[words.clone()], terms.lane_repeats(l, sweep.clone()));
                            }
                            if l % 2 != 0 || !feed.needed(1, &sweep) {
                                last = None;
                                continue;
                            }
                            for (k, b) in sweep.clone().enumerate() {
                                let (first, out) = (b << low, &mut sc.x[k << low..(k + 1) << low]);
                                mul_x_block(&lane[first..first + out.len()], first, outside(lane), out);
                                x_tags[k] = last == Some(out[0]) && tags.get(b - blocks.start) == Some(&true);
                                last = Some(out[0]);
                            }
                            feed.put(1, start, &sc.x[..words.len()], &x_tags[..sweep.len()]);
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
                        let live_slots = [0, 2, 4].map(|slot| feed.needed(slot, &sweep));
                        if !live_slots[0] {
                            last = None;
                        }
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
                            if live_slots[0] {
                                let outside = |c: usize| match last {
                                    Some((before, _)) if c + 1 == first => before,
                                    _ => folded.at(2 * m, c),
                                };
                                mul_x_block(pa, first, outside, xf);
                                let words: [F128; HEAD] = xf[..HEAD].try_into().expect("a block holds its head");
                                tags[k] = last.is_some_and(|(_, w)| w == words) && repeats(b);
                                last = Some((pa[block - 1], words));
                            }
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
                                feed.put(slot, start, &lo[..words], tags);
                                feed.put(slot + 1, start, &hi[..words], tags);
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

    /// Lazy Base4/Base8 projection pass: projects `X F` (and any `fresh` cross-terms) on the fly
    /// directly from `folded` WITHOUT allocating or writing `Pairs::Stored`, skipping `pb` (`G`)
    /// computation altogether whenever no fresh odd-lane term is live.
    fn project_lazy_pairs(&self, folded: &Folded, needs: &[bool], fresh: &[bool]) -> (Vec<F128>, Vec<(usize, F128)>) {
        let (nt, terms) = (self.n_terms, &self.terms);
        let count = folded.count();
        let n_pairs = count.div_ceil(2);
        let (low, block) = (terms.low_vars(), 1usize << terms.low_vars());
        let (group, head) = (1usize << (self.round - 1), self.round);
        let live = |m: usize, slot: usize| match slot {
            0 | 1 => &needs[m * nt..][..nt],
            _ => &fresh[(2 * m + (slot - 2) / 2) * nt..][..nt],
        };
        let rows = tracing::info_span!("ProjectLazy", lanes = n_pairs).in_scope(|| {
            terms.project_rows(n_pairs, SLOTS, live, |m, blocks, feed| {
                let live_slots = [0, 2, 4].map(|slot| live(m, slot).contains(&true));
                if !live_slots[0] && !live_slots[1] && !live_slots[2] {
                    return;
                }
                let mut tags = [false; SWEEP];
                let stacked = 2 * m * group..((2 * m + 1) * group).min(self.n_stack);
                let repeats = |b: usize| {
                    head <= HEAD
                        && stacked
                            .clone()
                            .all(|l| terms.lane_repeats(l, b..b + 1).first() == Some(&true))
                };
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
                        let live_slots = [0, 2, 4].map(|slot| feed.needed(slot, &sweep));
                        if !live_slots[0] {
                            last = None;
                        }
                        if !live_slots.iter().any(|&active| active) {
                            continue;
                        }
                        for (k, b) in sweep.clone().enumerate() {
                            let first = b << low;
                            if live_slots[0] || live_slots[1] {
                                folded.block(2 * m, first, pa);
                            }
                            if live_slots[2] {
                                if 2 * m + 1 < count {
                                    folded.block(2 * m + 1, first, pb);
                                } else {
                                    pb.fill(F128::ZERO);
                                }
                            }
                            if live_slots[0] {
                                let outside = |c: usize| match last {
                                    Some((before, _)) if c + 1 == first => before,
                                    _ => folded.at(2 * m, c),
                                };
                                mul_x_block(pa, first, outside, xf);
                                let words: [F128; HEAD] = xf[..HEAD].try_into().expect("a block holds its head");
                                tags[k] = last.is_some_and(|(_, w)| w == words) && repeats(b);
                                last = Some((pa[block - 1], words));
                            }
                            for ((&need, [lo, hi]), values) in
                                live_slots.iter().zip(&mut sc.limbs).zip([&*xf, &*pa, &*pb])
                            {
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
                                let tags = if slot == 0 { &tags[..sweep.len()] } else { &[] };
                                feed.put(slot, start, &lo[..words], tags);
                                feed.put(slot + 1, start, &hi[..words], tags);
                            }
                        }
                    }
                });
            })
        });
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
        (pxf, own)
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
                m[*col..*col + 128].fill(false);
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
                let next_lazy = match (&pairs, lazy_base()) {
                    (Pairs::Stack, 4 | 8) => Some(Pairs::Stack2 { ch1: ch }),
                    (Pairs::Stack2 { ch1 }, 8) => Some(Pairs::Stack4 { ch1: *ch1, ch2: ch }),
                    _ => None,
                };
                if let Some(lazy_pairs) = next_lazy {
                    let (pxf, own) = self.project_lazy_pairs(&self.view(&pairs, ch), &needs, &fresh);
                    for (i, value) in own {
                        self.p[i] = value;
                    }
                    (lazy_pairs, pxf)
                } else {
                    let (written, pxf, own) = self.write_pairs(&self.view(&pairs, ch), &needs, &fresh);
                    for (i, value) in own {
                        self.p[i] = value;
                    }
                    // This round read the stack-backed pairs last.
                    if matches!(pairs, Pairs::Stack | Pairs::Stack2 { .. } | Pairs::Stack4 { .. }) && !self.keep_stack {
                        // lvm6 `release-more`: dead for the rest of the process, so to the prover's release hook (its
                        // pages go back to the kernel off the critical path; freed as before without a hook)
                        primitives::release::give(std::mem::take(&mut self.stack));
                    }
                    (written, pxf)
                }
            }
        };

        let zero = vec![F128::ZERO; nt];
        if let Some((col, levels)) = &self.moments {
            for (m, row) in pxf.chunks_exact_mut(nt).enumerate() {
                row[*col..*col + 128].copy_from_slice(&levels[2 * m][0]);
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
            *levels = levels
                .chunks(2)
                .map(|pair| {
                    let f = &pair[0];
                    (0..f.len() - 1)
                        .map(|d| {
                            std::array::from_fn(|k| {
                                let g = pair.get(1).map_or(F128::ZERO, |g| g[d][k]);
                                g + alpha * f[d][k] + beta * f[d + 1][k]
                            })
                        })
                        .collect()
                })
                .collect();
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
