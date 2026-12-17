//! A stack claim on the prover side: `Σ_x W(x)·q(x) = value` over the stack `q` (2^25 `K` words, `layout`), as
//! a phase hands it to §6.5's `λ₀` batch (FORMAT6 v2.4 §6.5: claim `k` has coefficient `λ₀^k`). The weight is
//! supported on one aligned block (FORMAT6's placement: `eq(bits(off), x[μ..])·W(x[..μ])`).
//!
//! [`PClaim::check`] evaluates a claim natively on the stack: the dev oracle the R3 parts use before the opening
//! (§6.6) is wired, as R2's `refv-tree` does for §6.2.

use primitives::field::{F64, F128};
use primitives::multilinear::eq_table;

/// The weight of a stack claim, on the block `[off·2^μ, (off+1)·2^μ)`.
pub enum Weight {
    /// `eq(point, ·)`, `μ = |point|`.
    Point { off: usize, point: Vec<F128> },
    /// A ring-switched claim (FORMAT6 §6.5, `L:ring_switch.rs`): the 64 bit-slice MLEs of the block at `point`
    /// (`μ = |point|`) are `slices`; after §6.5's group draws ring map `map` (0 = tree, 1 = sponge) the claim is
    /// `Σ_x Φ(eq(point, x))·q(x) = ring_target(slices)`. Its `PClaim::value` is unused (§6.5 computes it).
    Ring { off: usize, point: Vec<F128>, slices: Vec<F128>, map: usize },
    /// RF6 (shape B's Frobenius bundle, `crate::frob`): `Σ_k coef_k·eq(point, ·)^(2^k)`, i.e.
    /// `Σ_k coef_k·eq(φ^k(point), ·)` on the cube, with the 64 coefficients given (no ring map is drawn). The claim's
    /// value is `PClaim::value`.
    RingCoef { off: usize, point: Vec<F128>, coef: Box<[F128; 64]> },
    /// `noslot` (shape B's slot bundle, `crate::frob::SlotClaim`): on the block `[off·2^21, (off + 1)·2^21)`,
    /// sub-slot `o < coefs.len()` (`2^13` words) carries `Φ_o(eq(a, ·))`, `Φ_o(v) = Σ_k coefs[o][k]·v^(2^k)`
    /// (Lean `Σ_k cf_k·Σ_o υ_k(o)·eq(φ^k(a) ‖ bits(o), ·)`).
    SlotRing { off: usize, a: Vec<F128>, coefs: Vec<[F128; 64]> },
    /// A sum of aligned point claims `Σ_k coef_k · eq(point_k, ·)` at global stack offsets `offset_k`
    /// (`offset_k % 2^|point_k| == 0`), all lying inside `[off·2^μ, (off+1)·2^μ)`.
    Points { off: usize, mu: usize, terms: Vec<(usize, Vec<F128>, F128)> },
    /// Any other weight (region claims, sums of several lanes): `fill(scale, w)` ADDS `scale·W(x)` to `w[x]` for
    /// every `x < 2^μ` of the block (`w.len() == 2^μ`).
    /// `support` (`sparse-support`), when known: `(start, len)` ranges of the block outside which `fill` writes
    /// nothing, so §6.5 looks for the nonzero blocks only there (was a read of all `2^μ` words, up to 128 MiB).
    Dense { off: usize, mu: usize, fill: Box<dyn Fn(F128, &mut [F128]) + Send + Sync>, support: Option<Vec<(usize, usize)>> },
    /// Y1: the sum of a [`Weight::Points`] part (`terms`, global offsets as there) and a [`Weight::Dense`] part
    /// (`fill` on the block, writing only inside `support`), one claim (shape B's `c_tot` with `Y` virtual on the
    /// trace rows: the aligned middle states and stored `Y` rows are point terms, the next row's `S0` and message
    /// cells are filled).
    PointsDense {
        off: usize,
        mu: usize,
        terms: Vec<(usize, Vec<F128>, F128)>,
        fill: Box<dyn Fn(F128, &mut [F128]) + Send + Sync>,
        support: Vec<(usize, usize)>,
    },
}

impl Weight {
    /// `(off, μ)`.
    pub fn block(&self) -> (usize, usize) {
        match self {
            Weight::Point { off, point } | Weight::Ring { off, point, .. } | Weight::RingCoef { off, point, .. } => (*off, point.len()),
            Weight::SlotRing { off, a, .. } => (*off, a.len() + 8),
            Weight::Points { off, mu, .. } | Weight::Dense { off, mu, .. } | Weight::PointsDense { off, mu, .. } => (*off, *mu),
        }
    }
}

/// Per-lane evaluations from the same stack, before applying slot weights.
pub enum LaneValues {
    Point(Vec<F128>),
    Ring(Vec<[F128; 64]>, Vec<[F64; 128]>),
}

/// One stack claim, in §6.5's order when collected.
pub struct PClaim {
    /// For reports and failures, e.g. `"15 sponge ring"`.
    pub label: String,
    pub value: F128,
    pub weight: Weight,
    pub lanes: Option<LaneValues>,
    /// D2 (shape B's three sponge claims): the claim is stated on the logical stack `q ∘ dup_addr`
    /// (`layout::b::dup_addr`, Lean `Lvm6.Dup.dupS`): `Σ_x W(x)·q(dup_addr x) = value`. On the committed stack its
    /// weight is the pushed one (Lean `Dup.pushR W`, which is `Dup.pushW W` for a weight that vanishes on the
    /// duplicated rows of the sub-slots from 225 on): `W'(a) = [a not duplicated]·W(a) + [a + 4096 duplicated]·W(a + 4096)`.
    pub dup: bool,
    /// RF6: a further part of the previous claim in §6.5's list: the same power of `λ₀`, and the previous claim's
    /// `value` is the value of the sum (this one's is zero). Shape B's Frobenius bundle is one stack claim whose
    /// weight has a part on the sponge block (stated on the logical stack) and a part on the plane lane.
    pub joined: bool,
}

impl PClaim {
    pub fn point(label: impl Into<String>, off: usize, point: Vec<F128>, value: F128) -> Self {
        Self { dup: false, joined: false, lanes: None, label: label.into(), value, weight: Weight::Point { off, point } }
    }

    pub fn ring(label: impl Into<String>, off: usize, point: Vec<F128>, slices: Vec<F128>, map: usize) -> Self {
        assert_eq!(slices.len(), 64);
        Self { dup: false, joined: false, lanes: None, label: label.into(), value: F128::ZERO, weight: Weight::Ring { off, point, slices, map } }
    }

    pub fn points(label: impl Into<String>, off: usize, mu: usize, value: F128, terms: Vec<(usize, Vec<F128>, F128)>) -> Self {
        let lo = off << mu;
        let hi = lo + (1usize << mu);
        assert!(
            terms.iter().all(|(o, p, _)| *o >= lo && *o + (1usize << p.len()) <= hi),
            "every point term must lie inside the claim block"
        );
        Self { dup: false, joined: false, lanes: None, label: label.into(), value, weight: Weight::Points { off, mu, terms } }
    }

    pub fn dense(
        label: impl Into<String>,
        off: usize,
        mu: usize,
        value: F128,
        fill: impl Fn(F128, &mut [F128]) + Send + Sync + 'static,
    ) -> Self {
        Self { dup: false, joined: false, lanes: None, label: label.into(), value, weight: Weight::Dense { off, mu, fill: Box::new(fill), support: None } }
    }

    /// [`PClaim::dense`] whose `fill` writes only inside the `(start, len)` ranges `support` of the block.
    pub fn dense_on(
        label: impl Into<String>,
        off: usize,
        mu: usize,
        value: F128,
        support: Vec<(usize, usize)>,
        fill: impl Fn(F128, &mut [F128]) + Send + Sync + 'static,
    ) -> Self {
        assert!(support.iter().all(|&(s, l)| s + l <= 1 << mu), "a support range outside the block");
        Self { dup: false, joined: false, lanes: None, label: label.into(), value, weight: Weight::Dense { off, mu, fill: Box::new(fill), support: Some(support) } }
    }

    /// Y1: point terms plus a dense part writing only inside `support` (ranges of the block), one claim.
    pub fn points_dense(
        label: impl Into<String>,
        off: usize,
        mu: usize,
        value: F128,
        terms: Vec<(usize, Vec<F128>, F128)>,
        support: Vec<(usize, usize)>,
        fill: impl Fn(F128, &mut [F128]) + Send + Sync + 'static,
    ) -> Self {
        let lo = off << mu;
        let hi = lo + (1usize << mu);
        assert!(
            terms.iter().all(|(o, p, _)| *o >= lo && *o + (1usize << p.len()) <= hi),
            "every point term must lie inside the claim block"
        );
        assert!(support.iter().all(|&(s, l)| s + l <= 1 << mu), "a support range outside the block");
        Self { dup: false, joined: false, lanes: None, label: label.into(), value, weight: Weight::PointsDense { off, mu, terms, fill: Box::new(fill), support } }
    }

    /// RF6: a ring-type claim with explicit coefficients (see [`Weight::RingCoef`]).
    pub fn ring_coef(label: impl Into<String>, off: usize, point: Vec<F128>, coef: [F128; 64], value: F128) -> Self {
        Self { dup: false, joined: false, lanes: None, label: label.into(), value, weight: Weight::RingCoef { off, point, coef: Box::new(coef) } }
    }

    /// `noslot`: the slot bundle's claim (see [`Weight::SlotRing`]).
    pub fn slot_ring(label: impl Into<String>, off: usize, a: Vec<F128>, coefs: Vec<[F128; 64]>, value: F128) -> Self {
        Self { dup: false, joined: false, lanes: None, label: label.into(), value, weight: Weight::SlotRing { off, a, coefs } }
    }

    /// RF6: this claim as a further part of the previous one (see [`PClaim::joined`]).
    pub fn join(mut self) -> Self {
        assert!(self.value.is_zero(), "a joined part carries no value of its own");
        self.joined = true;
        self
    }

    /// D2: this claim, stated on the logical stack (see [`PClaim::dup`]).
    pub fn on_dup(mut self) -> Self {
        assert!(self.lanes.is_none(), "lane projections are of the committed stack");
        self.dup = true;
        self
    }

    /// The block's words of the stack.
    fn block<'a>(&self, stack: &'a [F64]) -> &'a [F64] {
        let (off, mu) = self.weight.block();
        &stack[off << mu..(off + 1) << mu]
    }

    /// Dev oracle: does the claim hold on `stack` (the whole `2^25`-word stack)? For a ring claim: every one of
    /// the 64 slices.
    pub fn check(&self, stack: &[F64]) -> bool {
        assert!(!self.joined, "a joined part is checked with its claim (`check_all`)");
        if let Weight::Ring { point, slices, .. } = &self.weight {
            let logical;
            let st = if self.dup {
                logical = crate::layout::b::dup_stack(stack, stack.len());
                &logical[..]
            } else {
                stack
            };
            let q = self.block(st);
            let eq = eq_table(point);
            return (0..64).all(|z| {
                let s = eq.iter().zip(q).fold(F128::ZERO, |a, (&e, w)| if w.0 >> z & 1 == 1 { a + e } else { a });
                s == slices[z]
            });
        }
        self.lhs(stack) == self.value
    }

    /// Dev oracle: `Σ_x W(x)·q(x)` of this claim's own weight on `stack`, by definition (for a D2 claim: on the
    /// logical stack `q ∘ dup_addr`, not through the pushed weight). Not for a slice claim ([`Weight::Ring`]).
    pub fn lhs(&self, stack: &[F64]) -> F128 {
        if self.dup {
            let logical = crate::layout::b::dup_stack(stack, stack.len());
            return self.lhs_on(&logical);
        }
        self.lhs_on(stack)
    }

    fn lhs_on(&self, stack: &[F64]) -> F128 {
        let q = self.block(stack);
        match &self.weight {
            Weight::Point { point, .. } => {
                let eq = eq_table(point);
                dot_base(&eq, q)
            }
            Weight::Points { terms, .. } => terms.iter().fold(F128::ZERO, |acc, (offset, point, coef)| {
                if coef.is_zero() {
                    acc
                } else {
                    let eq = eq_table(point);
                    acc + *coef * dot_base(&eq, &stack[*offset..*offset + eq.len()])
                }
            }),
            Weight::Dense { mu, fill, .. } => {
                let mut w = vec![F128::ZERO; 1 << mu];
                fill(F128::ONE, &mut w);
                dot_base(&w, q)
            }
            Weight::PointsDense { mu, terms, fill, .. } => {
                let mut w = vec![F128::ZERO; 1 << mu];
                fill(F128::ONE, &mut w);
                terms.iter().fold(dot_base(&w, q), |acc, (offset, point, coef)| {
                    if coef.is_zero() {
                        acc
                    } else {
                        let eq = eq_table(point);
                        acc + *coef * dot_base(&eq, &stack[*offset..*offset + eq.len()])
                    }
                })
            }
            Weight::RingCoef { point, coef, .. } => {
                // `Σ_k coef_k·Σ_n eq(point, n)^(2^k)·q(n)`, conjugate by conjugate (no table of `Φ`)
                let mut eq = eq_table(point);
                let mut sum = F128::ZERO;
                for &ck in coef.iter() {
                    sum += ck * dot_base(&eq, q);
                    parallel::chunks_mut(&mut eq, 1 << 12, |_, ch| ch.iter_mut().for_each(|x| *x = x.square()));
                }
                sum
            }
            Weight::SlotRing { a, coefs, .. } => {
                let eq = eq_table(a);
                let n = eq.len();
                let parts = parallel::map_collect(coefs.len(), |o| {
                    let tabs = phi_tables(&coefs[o]);
                    eq.iter().zip(&q[o * n..(o + 1) * n]).fold(F128::ZERO, |acc, (&e, w)| acc + phi_by_tables(&tabs, e).mul_base(*w))
                });
                parts.into_iter().fold(F128::ZERO, |a, b| a + b)
            }
            Weight::Ring { .. } => panic!("a slice claim has 64 values: `check`"),
        }
    }
}

/// `Σ_i w_i·q_i`.
pub fn dot_base(w: &[F128], q: &[F64]) -> F128 {
    assert_eq!(w.len(), q.len());
    let parts = parallel::map_collect(w.len().div_ceil(1 << 14), |c| {
        let lo = c << 14;
        let hi = (lo + (1 << 14)).min(w.len());
        (lo..hi).fold(F128::ZERO, |a, i| a + w[i].mul_base(q[i]))
    });
    parts.into_iter().fold(F128::ZERO, |a, b| a + b)
}

/// Native check of every claim; the labels of those that fail. A claim with joined parts ([`PClaim::joined`]) is one
/// claim: the sum of its parts' sides against its value.
pub fn check_all(claims: &[PClaim], stack: &[F64]) -> Vec<String> {
    let mut bad = Vec::new();
    let mut i = 0;
    while i < claims.len() {
        let n = 1 + claims[i + 1..].iter().take_while(|c| c.joined).count();
        let ok = if n == 1 {
            claims[i].check(stack)
        } else {
            claims[i..i + n].iter().fold(F128::ZERO, |a, c| a + c.lhs(stack)) == claims[i].value
        };
        if !ok {
            bad.push(claims[i].label.clone());
        }
        i += n;
    }
    bad
}

/// §6.5's coefficient of every claim: `λ₀^k` for the `k`-th claim, a joined part ([`PClaim::joined`]) taking its
/// claim's.
pub fn batch_scales(claims: &[PClaim], lambda0: F128) -> Vec<F128> {
    let (mut next, mut cur) = (F128::ONE, F128::ONE);
    claims
        .iter()
        .map(|c| {
            if !c.joined {
                cur = next;
                next *= lambda0;
            }
            cur
        })
        .collect()
}

/// The stack claims of a list, a claim with joined parts counted once.
pub fn claim_count(claims: &[PClaim]) -> usize {
    claims.iter().filter(|c| !c.joined).count()
}

/// An `F₂`-linear map `Φ(v) = Σ_k c_k v^(2^k)` as 16 byte tables: `Φ(v) = ⊕_j T_j[byte j of (c₀ ‖ c₁)]`.
pub(crate) fn phi_tables(c: &[F128; 64]) -> Vec<[F128; 256]> {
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
pub(crate) fn phi_by_tables(t: &[[F128; 256]], v: F128) -> F128 {
    let mut acc = F128::ZERO;
    for j in 0..8 {
        acc += t[j][(v.c0 >> (8 * j)) as usize & 0xff];
        acc += t[8 + j][(v.c1 >> (8 * j)) as usize & 0xff];
    }
    acc
}

// ------------------------------------------------------------------------------------- ring maps, weight at a point

/// One ring-switch map of §6.5's group: `f₀ … f₇`, `g₀ … g₇` (`L:ring_switch.rs:11`; refv `arith`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RingMap {
    pub f: [F128; 8],
    pub g: [F128; 8],
}

const GEN: F128 = F128::new(2, 0);

fn frobenius_8(v: F128, p: usize) -> F128 {
    (0..8 * p).fold(v, |v, _| v.square())
}

fn horner(c: &[F128], x: F128) -> F128 {
    c.iter().rev().fold(F128::ZERO, |acc, &v| acc * x + v)
}

impl RingMap {
    /// From the 16 draws `f₀ … f₇, g₀ … g₇`.
    pub fn from_draws(v: &[F128]) -> Self {
        Self { f: std::array::from_fn(|i| v[i]), g: std::array::from_fn(|i| v[8 + i]) }
    }

    /// `Φ(v) = Σ_k c_k v^(2^k)`, `c_(8p+b) = f_p g_b^(2^(8p))` (`L:ring_switch.rs:45`).
    pub fn coefficients(&self) -> [F128; 64] {
        let mut c = [F128::ZERO; 64];
        let mut pw = self.g;
        for (p, &fp) in self.f.iter().enumerate() {
            for b in 0..8 {
                c[8 * p + b] = fp * pw[b];
            }
            pw.iter_mut().for_each(|gb| *gb = frobenius_8(*gb, 1));
        }
        c
    }

    /// `Φ(v)`.
    pub fn apply(c: &[F128; 64], v: F128) -> F128 {
        let (mut acc, mut pw) = (F128::ZERO, v);
        for &ck in c {
            acc += ck * pw;
            pw = pw.square();
        }
        acc
    }

    /// `T = Σ_i x^i Φ(s_i)` (`L:ring_switch.rs:33`): the value of the ring claim of slices `s`.
    pub fn target(&self, s: &[F128]) -> F128 {
        let psi = |v: F128| {
            let (mut acc, mut pw) = (F128::ZERO, v);
            for &gb in &self.g {
                acc += gb * pw;
                pw = pw.square();
            }
            acc
        };
        let images: Vec<F128> = s.iter().map(|&v| psi(v)).collect();
        let (mut t, mut z) = (F128::ZERO, GEN);
        for p in (0..8).rev() {
            z = frobenius_8(z, 1);
            t += self.f[p] * frobenius_8(horner(&images, z), p);
        }
        t
    }

    /// `W(u) = Φ(eq(r, u))` at `r'`: `Σ_k c_k Π_n (1 + r_n^(2^k) + r'_n)` (`L:ring_switch.rs:58`).
    pub fn weight_at(c: &[F128; 64], r: &[F128], r_prime: &[F128]) -> F128 {
        assert_eq!(r.len(), r_prime.len());
        let (mut total, mut fr) = (F128::ZERO, r.to_vec());
        for &ck in c {
            let mut prod = ck;
            for (v, &ch) in fr.iter_mut().zip(r_prime) {
                prod *= F128::ONE + *v + ch;
                *v = v.square();
            }
            total += prod;
        }
        total
    }
}

/// `eq(l, r) = Π (1 + l_i + r_i)`.
pub fn eq_eval(l: &[F128], r: &[F128]) -> F128 {
    assert_eq!(l.len(), r.len());
    l.iter().zip(r).fold(F128::ONE, |acc, (&x, &y)| acc * (F128::ONE + x + y))
}

/// The placement selector `eq(bits(off), z)` (bits of `off` low first).
pub fn selector(off: usize, z: &[F128]) -> F128 {
    z.iter().enumerate().fold(F128::ONE, |acc, (k, &x)| acc * if off >> k & 1 == 1 { x } else { F128::ONE + x })
}

/// The multilinear extension of `t` at `point`, low variable first.
pub fn mle_ext(t: &[F128], point: &[F128]) -> F128 {
    assert_eq!(t.len(), 1 << point.len());
    let mut cur = t.to_vec();
    for &r in point {
        let half = cur.len() / 2;
        for i in 0..half {
            cur[i] = cur[2 * i] + r * (cur[2 * i] + cur[2 * i + 1]);
        }
        cur.truncate(half);
    }
    cur[0]
}

impl PClaim {
    /// The claim's value once §6.5's maps are drawn (`maps[0]` tree, `maps[1]` sponge).
    pub fn batch_value(&self, maps: &[RingMap; 2]) -> F128 {
        match &self.weight {
            Weight::Ring { slices, map, .. } => maps[*map].target(slices),
            _ => self.value,
        }
    }

    /// The weight's multilinear extension at a stack point `z` (25 coordinates, row variables low): what
    /// `V_S` evaluates at WHIR's terminal point. For tests and for the opening's final assertion.
    pub fn weight_at(&self, z: &[F128], maps: &[RingMap; 2]) -> F128 {
        if !self.dup {
            return self.weight_at_plain(z, maps);
        }
        // D2: Lean's `Dup.pushR W` term by term (`Lvm6DupB.lean`), on `W`'s own multilinear extension:
        // `W(z) + z₉z₁₀z₁₁·cutW W (set1 z)`,
        // `cutW W z = W z + z₂₁·W(z[21 := 1]) + (1 + z₂₁)·(z₁₈z₁₉z₂₀·W(z[18, 19, 20 := 1; 21 := 0]) +
        //   eq(bits 224 on 8, z[13 .. 21])·W(z[.. 13] ‖ bits 224 ‖ 0))`
        assert_eq!(z.len(), crate::layout::b::STACK_LOG, "a duplicated claim is a claim of shape B's stack");
        let w = |pt: &[F128]| self.weight_at_plain(pt, maps);
        let set = |pt: &[F128], at: &[(usize, F128)]| {
            let mut v = pt.to_vec();
            at.iter().for_each(|&(i, x)| v[i] = x);
            v
        };
        let (o, i) = (F128::ZERO, F128::ONE);
        let s1 = set(z, &[(9, i), (10, i), (11, i), (12, i)]);
        let bits224: Vec<F128> = (0..8).map(|k| if 224usize >> k & 1 == 1 { i } else { o }).collect();
        let cut = {
            let pt = &s1;
            let at224 = [&pt[..13], &bits224[..], &[o][..]].concat();
            w(pt) + pt[21] * w(&set(pt, &[(21, i)]))
                + (i + pt[21])
                    * (pt[18] * pt[19] * pt[20] * w(&set(pt, &[(18, i), (19, i), (20, i), (21, o)]))
                        + eq_eval(&bits224, &pt[13..21]) * w(&at224))
        };
        w(z) + z[9] * z[10] * z[11] * cut
    }

    /// The claim's own weight (on the logical stack for a [`PClaim::dup`] claim) at a stack point.
    pub fn weight_at_plain(&self, z: &[F128], maps: &[RingMap; 2]) -> F128 {
        if let Weight::Points { off, mu, terms } = &self.weight {
            if terms.iter().all(|(o, p, _)| o.is_multiple_of(1usize << p.len())) {
                return terms.iter().fold(F128::ZERO, |acc, (offset, point, coef)| {
                    let m = point.len();
                    acc + *coef * selector(*offset >> m, &z[m..]) * eq_eval(point, &z[..m])
                });
            }
            let base = off << mu;
            let mut w = vec![F128::ZERO; 1 << mu];
            for (offset, point, coef) in terms {
                if coef.is_zero() {
                    continue;
                }
                let eq = eq_table(point);
                let at = *offset - base;
                for (o, e) in w[at..at + eq.len()].iter_mut().zip(eq) {
                    *o += *coef * e;
                }
            }
            return selector(*off, &z[*mu..]) * mle_ext(&w, &z[..*mu]);
        }
        let (off, mu) = self.weight.block();
        let sel = selector(off, &z[mu..]);
        sel * match &self.weight {
            Weight::Point { point, .. } => eq_eval(point, &z[..mu]),
            Weight::Ring { point, map, .. } => RingMap::weight_at(&maps[*map].coefficients(), point, &z[..mu]),
            Weight::RingCoef { point, coef, .. } => RingMap::weight_at(coef, point, &z[..mu]),
            Weight::SlotRing { a, coefs, .. } => {
                let m = a.len();
                coefs.iter().enumerate().fold(F128::ZERO, |acc, (o, c)| {
                    let bits: Vec<F128> = (0..mu - m).map(|b| if o >> b & 1 == 1 { F128::ONE } else { F128::ZERO }).collect();
                    acc + eq_eval(&bits, &z[m..mu]) * RingMap::weight_at(c, a, &z[..m])
                })
            }
            Weight::Points { .. } => unreachable!(),
            Weight::Dense { mu, fill, .. } => {
                let mut w = vec![F128::ZERO; 1 << mu];
                fill(F128::ONE, &mut w);
                mle_ext(&w, &z[..*mu])
            }
            Weight::PointsDense { off, mu, terms, fill, .. } => {
                let base = off << mu;
                let mut w = vec![F128::ZERO; 1 << mu];
                fill(F128::ONE, &mut w);
                for (offset, point, coef) in terms {
                    if coef.is_zero() {
                        continue;
                    }
                    let eq = eq_table(point);
                    let at = *offset - base;
                    for (o, e) in w[at..at + eq.len()].iter_mut().zip(eq) {
                        *o += *coef * e;
                    }
                }
                mle_ext(&w, &z[..*mu])
            }
        }
    }
}
