//! RF8 (hunt 30, DESIGN-RF8 §2.1, §2.2, §2.4, §6.2): the accumulator rider of the final proof and its product tree.
//!
//! `Σ_{x ∈ {0,1}^43} Φ'(x)·(eq(a', x) + λ·eq(b', x)) = Φ_Q(a) + λ·Φ_Q(b)` for the two committed accumulator points
//! `a, b ∈ E^43`, with `Φ' = Φ_Q ∘ π`, `a'_k = a_{σ(k)}`, `π(r)_{σ(k)} = r_k`, `σ = ACC_PERM`. Rider round `k` binds
//! rider coordinate `k`; the weight's factor of coordinate `k` is an affine `f_k(T) = u + v·T` of the round variable:
//!
//! * a plain round: `f_k = eq(a'_k, ·)`, `u = 1 + a'_k`, `v = 1`; the round polynomial has `R(0) + R(1) = claim`;
//! * an equality-hosted round at the host's weight `τ ∉ {0, 1}`: `f_k(0) = (1 + a'_k)/(1 + τ)`, `f_k(1) = a'_k/τ`, so
//!   that `(1 + τ)·R(0) + τ·R(1) = claim` (the host's normalised round relation) with `R` still quadratic.
//!
//! After 43 rounds the claim is `Φ'(r)·(N_A + λ·N_B)`, `N_c = Π_k f^c_k(r_k)`: the 86 factors are the real leaves of
//! the product tree ([`ProdTree`], 128 leaves, index `2k + c`), whose four layers end on one linear claim on the
//! committed limbs ([`leaf_claim`]).

use crate::circuit::{Circuit, Ent, PHI_VARS};
use primitives::field::{F128, F128Unreduced};
use primitives::multilinear::{eq_table, eq_table_serial};
use std::sync::{Arc, OnceLock};

/// `σ`: rider coordinate `k` ↦ `Φ_Q` coordinate (`Φ_Q`'s point is `o` (2) ++ `x` (20) ++ `y` (21), low bit first):
/// `x[0..7), y[0..7), x[7..12), y[7..13), o[0..2), x[12..20), y[13..21)`, the low, mid and high blocks of the
/// structured plan of `Q` (Lean `accPerm`, a literal).
pub const ACC_PERM: [u8; PHI_VARS] = [
    2, 3, 4, 5, 6, 7, 8, //
    22, 23, 24, 25, 26, 27, 28, //
    9, 10, 11, 12, 13, //
    29, 30, 31, 32, 33, 34, //
    0, 1, //
    14, 15, 16, 17, 18, 19, 20, 21, //
    35, 36, 37, 38, 39, 40, 41, 42,
];
const _: () = {
    let mut seen = 0u64;
    let mut k = 0;
    while k < PHI_VARS {
        assert!((ACC_PERM[k] as usize) < PHI_VARS);
        seen |= 1 << ACC_PERM[k];
        k += 1;
    }
    assert!(seen == (1 << PHI_VARS) - 1, "ACC_PERM is a permutation");
};

/// `π`: the `Φ_Q`-order point `p` of a rider-order point `r`, `p[ACC_PERM[k]] = r[k]` (Lean `unpermAcc`).
pub fn unperm(r: &[F128]) -> Vec<F128> {
    assert_eq!(r.len(), PHI_VARS);
    let mut p = vec![F128::ZERO; PHI_VARS];
    for k in 0..PHI_VARS {
        p[ACC_PERM[k] as usize] = r[k];
    }
    p
}

/// The rider-order point of a `Φ_Q`-order point: `p'[k] = p[ACC_PERM[k]]`.
pub fn perm(p: &[F128]) -> Vec<F128> {
    assert_eq!(p.len(), PHI_VARS);
    ACC_PERM.iter().map(|&j| p[j as usize]).collect()
}

/// `phi(r) = Φ_Q(π(r))` (Lean `phiAcc`).
pub fn phi_perm(circ: &Circuit, r: &[F128]) -> F128 {
    circ.phi_q(&unperm(r))
}

/// `(1 + τ)⁻¹, τ⁻¹` of an equality host's weight. Panics on `τ ∈ {0, 1}` (`F128::inv(0) = 0` would give a wrong
/// factor silently; the verifier has a `require` there).
fn host_inv(tau: F128) -> (F128, F128) {
    assert!(!tau.is_zero() && tau != F128::ONE, "accsum: a host weight is 0 or 1 (the verifier rejects; redraw)");
    ((F128::ONE + tau).inv(), tau.inv())
}

/// The factor `f = u + v·T` of the round variable `T` for the point's coordinate `p`.
#[inline]
fn factor(p: F128, inv: Option<(F128, F128)>) -> (F128, F128) {
    match inv {
        None => (F128::ONE + p, F128::ONE),
        Some((i1, i0)) => {
            let u = (F128::ONE + p) * i1;
            (u, u + p * i0)
        }
    }
}

/// `(u_k, v_k)`, `k < pt.len()` (DESIGN §2.1 "Leaves"): `leaf_{2k+c} = u_k + v_k·X_{c,k}`. Round `k` is
/// equality-hosted at `hosts[k]` for `k < hosts.len()` (41), plain above. Panics if a host weight is 0 or 1.
pub fn leaf_coeffs(hosts: &[F128], pt: &[F128]) -> Vec<(F128, F128)> {
    assert!(hosts.len() <= pt.len());
    pt.iter()
        .enumerate()
        .map(|(k, &c)| match hosts.get(k) {
            Some(&tau) => {
                let (i1, i0) = host_inv(tau);
                let u = (F128::ONE + c) * i1;
                (u, u + c * i0)
            }
            None => (F128::ONE + c, F128::ONE),
        })
        .collect()
}

/// The leaf claim as a linear claim on the committed limbs (DESIGN §2.1 "Leaf claim"): the terms `(c, w, coef)`,
/// meaning `coef·q[cell(c, w)]` with `cell(c, w) = stream_base(c) + 51,840 + 15 + w`, `w < 86` (limb `w` of copy
/// `c`'s point: `w = 2j` is `c0` of coordinate `j`, `2j + 1` its `c1`), and the claim's value
/// `ℓ + Σ_{L<128} eqAt(z*, L)·u'_L`. 172 terms, in the order `c`, `k`, limb.
pub fn leaf_claim(zs: &[F128], ell: F128, hosts: &[F128], pt: &[F128]) -> (Vec<(usize, usize, F128)>, F128) {
    assert_eq!((zs.len(), pt.len()), (7, PHI_VARS));
    let uv = leaf_coeffs(hosts, pt);
    let e = eq_table(zs);
    let mut value = ell;
    for (l, &el) in e.iter().enumerate() {
        value += if l / 2 < PHI_VARS { el * uv[l / 2].0 } else { el };
    }
    let mut terms = Vec::with_capacity(4 * PHI_VARS);
    for c in 0..2 {
        for k in 0..PHI_VARS {
            let coef = e[2 * k + c] * uv[k].1;
            let w = 2 * ACC_PERM[k] as usize;
            terms.push((c, w, coef));
            terms.push((c, w + 1, coef.mul_by_y()));
        }
    }
    (terms, value)
}

fn poly3(c: &[F128; 3], x: F128) -> F128 {
    c[0] + x * (c[1] + x * c[2])
}

fn poly4(c: &[F128; 4], x: F128) -> F128 {
    c[0] + x * (c[1] + x * (c[2] + x * c[3]))
}

// ---------------------------------------------------------------------------------------------------------------
// The product tree (DESIGN §2.1 "Tree").

/// The binary product tree over 128 leaves: `node_7 = leaf`, `node_d(j) = node_{d+1}(j)·node_{d+1}(j + 2^d)`. The
/// prover's state of its four layers (from depth 3, 4, 5, 6): a layer from depth `d` at the point `z ∈ E^d` is the
/// plain cubic sumcheck of `Σ_{j ∈ {0,1}^d} eq(z, j)·T_{d+1}(j, 0)·T_{d+1}(j, 1) = T_d(z)`, variables bound in order
/// `0 … d − 1`. A layer: `d × (round, bind)`, then `ends`, then `next(ρ')`.
pub struct ProdTree {
    /// `lv[d − 3] = node_d`, `d = 3 … 7`.
    lv: Vec<Vec<F128>>,
    /// The current layer's depth (`3 … 6`; 7 after the last `next`, 0 before `start`).
    d: usize,
    z: Vec<F128>,
    s: Vec<F128>,
    e: Vec<F128>,
    t0: Vec<F128>,
    t1: Vec<F128>,
    claim: F128,
    msg: Option<[F128; 4]>,
}

impl ProdTree {
    /// `leaves`: 128 values, index `2k + c`.
    pub fn new(leaves: Vec<F128>) -> Self {
        assert_eq!(leaves.len(), 128);
        let mut lv = vec![leaves];
        for d in (3..7).rev() {
            let up = &lv[0];
            let node: Vec<F128> = (0..1usize << d).map(|j| up[j] * up[j + (1 << d)]).collect();
            lv.insert(0, node);
        }
        Self { lv, d: 0, z: Vec::new(), s: Vec::new(), e: Vec::new(), t0: Vec::new(), t1: Vec::new(), claim: F128::ZERO, msg: None }
    }

    /// `node_3(j)`, `j < 8`: the products of the leaves `L ≡ j (mod 8)`; `N_A = n_0 n_2 n_4 n_6`, `N_B = n_1 n_3 n_5 n_7`.
    pub fn nodes8(&self) -> [F128; 8] {
        std::array::from_fn(|j| self.lv[0][j])
    }

    fn setup(&mut self) {
        let d = self.d;
        let up = &self.lv[d + 1 - 3];
        self.e = eq_table(&self.z);
        self.t0 = up[..1 << d].to_vec();
        self.t1 = up[1 << d..].to_vec();
        self.s.clear();
        self.msg = None;
    }

    /// The first layer: depth 3 at `z ∈ E^3`, claim `T_3(z) = mle8(nodes8, z)`.
    pub fn start(&mut self, z: &[F128]) {
        assert_eq!(z.len(), 3);
        self.d = 3;
        self.z = z.to_vec();
        self.setup();
        self.claim = self.e.iter().zip(&self.lv[0]).fold(F128::ZERO, |a, (&e, &n)| a + e * n);
    }

    /// The cubic `R = c0 + c1·t + c2·t² + c3·t³` of the current round (`R(0) + R(1)` = the claim).
    pub fn round(&mut self) -> [F128; 4] {
        assert!((3..7).contains(&self.d) && self.e.len() > 1 && self.msg.is_none(), "ProdTree::round out of order");
        let mut m = [F128::ZERO; 4];
        for u in 0..self.e.len() / 2 {
            let (e0, a0, b0) = (self.e[2 * u], self.t0[2 * u], self.t1[2 * u]);
            let (de, da, db) = (e0 + self.e[2 * u + 1], a0 + self.t0[2 * u + 1], b0 + self.t1[2 * u + 1]);
            let (p0, p1, p2) = (a0 * b0, a0 * db + da * b0, da * db);
            m[0] += e0 * p0;
            m[1] += e0 * p1 + de * p0;
            m[2] += e0 * p2 + de * p1;
            m[3] += de * p2;
        }
        debug_assert_eq!(m[1] + m[2] + m[3], self.claim, "ProdTree: R(0) + R(1) is the claim");
        self.msg = Some(m);
        m
    }

    /// Bind the current round's variable to `c`.
    pub fn bind(&mut self, c: F128) {
        let m = self.msg.take().expect("ProdTree::bind before round");
        for t in [&mut self.e, &mut self.t0, &mut self.t1] {
            let half = t.len() / 2;
            for u in 0..half {
                t[u] = t[2 * u] + c * (t[2 * u] + t[2 * u + 1]);
            }
            t.truncate(half);
        }
        self.claim = poly4(&m, c);
        self.s.push(c);
    }

    /// `(t_0, t_1) = (T_{d+1}(s, 0), T_{d+1}(s, 1))` at the layer's end (the claim is then `eq(z, s)·t_0·t_1`).
    pub fn ends(&self) -> [F128; 2] {
        assert!(self.e.len() == 1 && self.s.len() == self.d, "ProdTree::ends before the layer's last bind");
        debug_assert_eq!(self.e[0] * self.t0[0] * self.t1[0], self.claim);
        [self.t0[0], self.t1[0]]
    }

    /// To the next layer at `z := s ++ [ρ']`, claim `(1 + ρ')·t_0 + ρ'·t_1`. After the fourth layer: [`Self::point`]
    /// is `z*` (7) and [`Self::claim`] is `ℓ`.
    pub fn next(&mut self, rho: F128) {
        let [a, b] = self.ends();
        self.z = std::mem::take(&mut self.s);
        self.z.push(rho);
        self.claim = (F128::ONE + rho) * a + rho * b;
        self.d += 1;
        if self.d < 7 {
            self.setup();
        } else {
            (self.e, self.t0, self.t1) = (Vec::new(), Vec::new(), Vec::new());
        }
    }

    /// The current layer's point `z` (`z*` after the last `next`).
    pub fn point(&self) -> &[F128] {
        &self.z
    }

    /// The running claim: `T_d(z)` at a layer's start, the last bound round's value inside, `ℓ` after the last `next`.
    pub fn claim(&self) -> F128 {
        self.claim
    }
}

// ---------------------------------------------------------------------------------------------------------------
// The reference rider: three passes over `Q`'s entries (the prototype; slow, the tests' oracle).

/// `Q`'s entries on the rider's cube: bits 0–42 the rider index (bit `k` = bit `ACC_PERM[k]` of `Ent::idx`), 43–63
/// the coefficient's index in `coefs`.
struct RefQ {
    w: Vec<u64>,
    coefs: Vec<F128>,
}

impl RefQ {
    fn new(circ: &Circuit) -> Self {
        let pk = circ.packed();
        // the packed word holds `x` at bits 0–19, `o` at 20–21, `y` at 22–42
        let src: [u32; PHI_VARS] = std::array::from_fn(|k| {
            let j = ACC_PERM[k] as u32;
            if j < 2 { 20 + j } else if j < 22 { j - 2 } else { j }
        });
        const CH: usize = 1 << 14;
        let n = pk.w.len();
        let mut w = vec![0u64; n];
        parallel::chunks_mut(&mut w, CH, |c, out| {
            for (o, &e) in out.iter_mut().zip(&pk.w[c * CH..]) {
                let mut r = e >> 43 << 43;
                for (k, &s) in src.iter().enumerate() {
                    r |= (e >> s & 1) << k;
                }
                *o = r;
            }
        });
        Self { w, coefs: pk.coefs.clone() }
    }

    fn get(circ: &Circuit) -> Arc<RefQ> {
        static REFQ: OnceLock<(usize, usize, Arc<RefQ>)> = OnceLock::new();
        let id = (circ.ents.as_ptr() as usize, circ.ents.len());
        let (p, l, q) = REFQ.get_or_init(|| (id.0, id.1, Arc::new(RefQ::new(circ))));
        if (*p, *l) == id { q.clone() } else { Arc::new(RefQ::new(circ)) }
    }

    /// One pass over the entries: `out[k][slot(e)] += w_k(e)`, `K` tables of `len` words, a table set a worker.
    fn pass<const K: usize>(&self, len: usize, f: impl Fn(usize, usize, usize, &dyn Fn(F128) -> F128) -> (usize, [F128; K]) + Sync) -> [Vec<F128>; K] {
        const CH: usize = 1 << 13;
        let n = self.w.len();
        let acc = parallel::fold_reduce(
            n.div_ceil(CH),
            || vec![F128::ZERO; K * len],
            |acc, c| {
                for &e in &self.w[c * CH..((c + 1) * CH).min(n)] {
                    let ci = (e >> 43) as usize;
                    let coef = |v: F128| if ci == 0 { v } else { v * self.coefs[ci] };
                    let (slot, vals) = f((e & 0x3FFF) as usize, (e >> 14 & 0x3FFF) as usize, (e >> 28 & 0x7FFF) as usize, &coef);
                    for k in 0..K {
                        acc[k * len + slot] += vals[k];
                    }
                }
            },
            |mut a, b| {
                a.iter_mut().zip(&b).for_each(|(a, &b)| *a += b);
                a
            },
        );
        std::array::from_fn(|k| acc[k * len..(k + 1) * len].to_vec())
    }
}

/// The reference rider's blocks of rider coordinates: `[0, 14)`, `[14, 28)`, `[28, 43)`.
const REF_BLOCKS: [usize; 4] = [0, 14, 28, PHI_VARS];

/// The reference prover of the 43 rounds (same interface as [`AccSum`]).
pub struct AccRef {
    q: Arc<RefQ>,
    /// `a'`, `b'` (rider order).
    pts: [Vec<F128>; 2],
    lam: F128,
    rs: Vec<F128>,
    /// `C^A_k`, `C^B_k`.
    pre: [F128; 2],
    tabs: [Vec<F128>; 2],
    /// The current round's message and factors (between `round` and `bind`).
    cur: Option<([F128; 3], [(F128, F128); 2])>,
    claim: Option<F128>,
    leaves: Vec<F128>,
}

impl AccRef {
    pub fn new(circ: &Circuit, a: &[F128], b: &[F128], lam: F128) -> Self {
        Self { q: RefQ::get(circ), pts: [perm(a), perm(b)], lam, rs: Vec::new(), pre: [F128::ONE; 2], tabs: [Vec::new(), Vec::new()], cur: None, claim: None, leaves: Vec::new() }
    }

    pub fn round(&mut self, mode: Option<F128>) -> [F128; 3] {
        let k = self.rs.len();
        assert!(k < PHI_VARS && self.cur.is_none(), "AccSum::round out of order");
        let blk = (0..3).find(|&b| k < REF_BLOCKS[b + 1]).unwrap();
        let (lo, hi) = (REF_BLOCKS[blk], REF_BLOCKS[blk + 1]);
        let (n1, n2) = (REF_BLOCKS[1], REF_BLOCKS[2]);
        let [a, b] = &self.pts;
        if k == lo {
            match blk {
                0 => {
                    let (sa2, sa3, sb2, sb3) = (eq_table(&a[n1..n2]), eq_table(&a[n2..]), eq_table(&b[n1..n2]), eq_table(&b[n2..]));
                    let [ta, tb] = self.q.pass::<2>(1 << (hi - lo), |b1, b2, b3, coef| (b1, [coef(sa2[b2] * sa3[b3]), coef(sb2[b2] * sb3[b3])]));
                    self.tabs = [ta, tb];
                }
                1 => {
                    let (e1, sa3, sb3) = (eq_table(&self.rs[..n1]), eq_table(&a[n2..]), eq_table(&b[n2..]));
                    let [ta, tb] = self.q.pass::<2>(1 << (hi - lo), |b1, b2, b3, coef| {
                        let p = coef(e1[b1]);
                        (b2, [p * sa3[b3], p * sb3[b3]])
                    });
                    self.tabs = [ta, tb];
                }
                _ => {
                    let (e1, e2) = (eq_table(&self.rs[..n1]), eq_table(&self.rs[n1..n2]));
                    let [tc] = self.q.pass::<1>(1 << (hi - lo), |b1, b2, b3, coef| (b3, [coef(e1[b1] * e2[b2])]));
                    self.tabs = [tc, Vec::new()];
                }
            }
        }
        let inv = mode.map(host_inv);
        let half = 1usize << (hi - k - 1);
        let mut msg = [F128::ZERO; 3];
        let mut fs = [(F128::ZERO, F128::ZERO); 2];
        let mut start = F128::ZERO;
        for s in 0..2 {
            let suf = eq_table(&self.pts[s][k + 1..hi]);
            let t = &self.tabs[if blk == 2 { 0 } else { s }];
            let (mut p0, mut p1) = (F128::ZERO, F128::ZERO);
            for u in 0..half {
                p0 += t[2 * u] * suf[u];
                p1 += t[2 * u + 1] * suf[u];
            }
            let (u, v) = factor(self.pts[s][k], inv);
            fs[s] = (u, v);
            let d = p0 + p1;
            let w = if s == 0 { self.pre[0] } else { self.lam * self.pre[1] };
            msg[0] += w * u * p0;
            msg[1] += w * (u * d + v * p0);
            msg[2] += w * v * d;
            start += w * ((F128::ONE + self.pts[s][k]) * p0 + self.pts[s][k] * p1);
        }
        if k == 0 {
            self.claim = Some(start);
        }
        self.cur = Some((msg, fs));
        msg
    }

    pub fn bind(&mut self, c: F128) {
        let (msg, fs) = self.cur.take().expect("AccSum::bind before round");
        for s in 0..2 {
            let f = fs[s].0 + fs[s].1 * c;
            self.pre[s] *= f;
            self.leaves.push(f);
        }
        for t in &mut self.tabs {
            let half = t.len() / 2;
            for u in 0..half {
                t[u] = t[2 * u] + c * (t[2 * u] + t[2 * u + 1]);
            }
            t.truncate(half);
        }
        self.claim = Some(poly3(&msg, c));
        self.rs.push(c);
    }

    pub fn claim(&self) -> F128 {
        self.claim.expect("AccSum::claim before the first round")
    }

    pub fn leaves(&self) -> Vec<F128> {
        assert_eq!(self.rs.len(), PHI_VARS, "AccSum::leaves before the last bind");
        let mut l = self.leaves.clone();
        l.resize(128, F128::ONE);
        l
    }
}

// ---------------------------------------------------------------------------------------------------------------
// The structured plan of `Q` on the rider's cube.

/// The blocks of rider coordinates: low `[0, 14)`, mid `[14, 25)`, high `[25, 43)`; the high block's rounds run in
/// two parts, `[25, 35)` and `[35, 43)`. With [`ACC_PERM`] these are the low, mid and high bits of `(x, y)` (and `o`)
/// of the structured `Φ_Q` plan (`PhiPlan2L`, `(7, 5, 8) × (7, 6, 8)`), on which `Q` interns well.
const LO: usize = 14;
const MID: usize = 11;
const HA: usize = 10;
const HB: usize = 8;
const _: () = assert!(LO + MID + HA + HB == PHI_VARS);
const B1: usize = LO;
const B2: usize = LO + MID;
const B3: usize = LO + MID + HA;
const BOUNDS: [usize; 5] = [0, B1, B2, B3, PHI_VARS];
const LO_N: usize = 1 << LO;
const MID_N: usize = 1 << MID;
const HA_N: usize = 1 << HA;
const HB_N: usize = 1 << HB;

/// `Q` as `Σ_{mid patterns P} (Σ_{groups g of P} L_{lo(g)}(lo)·M_g(mid))·H_P(hi)` on the rider's cube, in flat arrays:
/// `L_p(lo) = Σ_{segments} c·Σ_{items} [lo = item]` (a low pattern: a tile's entries by coefficient),
/// `M_g(mid) = Σ_{m ∈ g} [mid = m]`, `H_P(hi) = Σ_{h ∈ P's placements} [hi = h]`. Two layers of entries are interned
/// apart (a tile's key carries the layer): the aligned diagonal runs (the copy constraints, 1.3 M entries, a handful of
/// patterns) and the rest.
struct Plan {
    /// The segments' coefficients; `[0] = 1`, `[1] = Y`.
    coefs: Vec<F128>,
    /// Low pattern `p`'s segments are `pat_seg[p] .. pat_seg[p + 1]`.
    pat_seg: Vec<u32>,
    seg_coef: Vec<u32>,
    /// Segment `s`'s items are `items[seg_off[s] .. seg_off[s + 1]]` (low indices, 14 bits).
    seg_off: Vec<u32>,
    items: Vec<u16>,
    /// Mid pattern `P`'s groups are `mp_grp[P] .. mp_grp[P + 1]`.
    mp_grp: Vec<u32>,
    grp_lo: Vec<u32>,
    /// Group `g`'s mid indices (11 bits) are `mids[grp_off[g] .. grp_off[g + 1]]`.
    grp_off: Vec<u32>,
    mids: Vec<u16>,
    /// Mid pattern `P`'s placements are `highs[mp_hi[P] .. mp_hi[P + 1]]`: slots of `hi_uniq`.
    mp_hi: Vec<u32>,
    highs: Vec<u32>,
    /// The distinct high indices (18 bits), sorted.
    hi_uniq: Vec<u32>,
}

impl Plan {
    fn new(ents: &[Ent]) -> Self {
        // the rider index of an entry: bit `k` is bit `ACC_PERM[k]` of `Ent::idx`
        let mut bt = vec![[0u64; 256]; PHI_VARS.div_ceil(8)];
        for (k, &j) in ACC_PERM.iter().enumerate() {
            for v in 0..256usize {
                if v >> (j % 8) & 1 == 1 {
                    bt[j as usize / 8][v] |= 1 << k;
                }
            }
        }
        let ridx = |e: &Ent| {
            let i = e.idx();
            bt.iter().enumerate().fold(0u64, |a, (b, t)| a | t[(i >> (8 * b) & 255) as usize])
        };
        // 1. the entries, duplicates merged (a normalized circuit has none)
        let mut clean: Vec<Ent> = ents.to_vec();
        clean.sort_unstable_by_key(|e| (e.o, e.x, e.y));
        clean.dedup_by(|later, first| {
            let same = (later.o, later.x, later.y) == (first.o, first.x, first.y);
            if same {
                first.c += later.c;
            }
            same
        });
        clean.retain(|e| !e.c.is_zero());
        let n = clean.len();
        // 2. the layer of aligned diagonal runs: `≥ 64` entries `(o, x + i, y + i)` of one coefficient with
        //    `y − x ≡ 0 (mod 64)`, cut to whole 64-blocks (`PhiPlan2L`'s strip)
        let mut ord: Vec<u32> = (0..n as u32).collect();
        ord.sort_unstable_by_key(|&i| {
            let e = &clean[i as usize];
            (e.o, e.c.c0, e.c.c1, i64::from(e.y) - i64::from(e.x), e.x)
        });
        let mut diag = vec![false; n];
        let mut i = 0usize;
        while i < n {
            let e0 = clean[ord[i] as usize];
            let diff = i64::from(e0.y) - i64::from(e0.x);
            let mut j = i + 1;
            while j < n {
                let ej = &clean[ord[j] as usize];
                if ej.o != e0.o || ej.c != e0.c || i64::from(ej.y) - i64::from(ej.x) != diff || ej.x != e0.x + (j - i) as u32 {
                    break;
                }
                j += 1;
            }
            if j - i >= 64 && diff & 63 == 0 {
                let lead = ((64 - (e0.x & 63)) & 63) as usize;
                let full = (j - i - lead) / 64 * 64;
                for &idx in &ord[i + lead..i + lead + full] {
                    diag[idx as usize] = true;
                }
            }
            i = j;
        }
        drop(ord);
        // 3. tiles: key = layer ‖ high ‖ mid; a tile's entries by low index
        let mut flat: Vec<(u32, u16, u32)> = clean
            .iter()
            .enumerate()
            .map(|(i, e)| {
                let r = ridx(e);
                ((u32::from(diag[i]) << (PHI_VARS - LO)) | (r >> LO) as u32, (r & (LO_N as u64 - 1)) as u16, i as u32)
            })
            .collect();
        flat.sort_unstable();
        let mut coef_ids: std::collections::HashMap<(u64, u64), u32> = std::collections::HashMap::new();
        let mut coefs = vec![F128::ONE, F128::Y];
        coef_ids.insert((1, 0), 0);
        coef_ids.insert((0, 1), 1);
        let mut lo_map: std::collections::HashMap<Vec<(u32, u16)>, u32> = std::collections::HashMap::new();
        let (mut pat_seg, mut seg_coef, mut seg_off, mut items) = (vec![0u32], Vec::new(), vec![0u32], Vec::new());
        // `(layer ‖ high, mid, low pattern)` in key order
        let mut mid_flat: Vec<(u32, u16, u32)> = Vec::new();
        let mut pat: Vec<(u32, u16)> = Vec::new();
        let mut i = 0usize;
        while i < flat.len() {
            let key = flat[i].0;
            pat.clear();
            while i < flat.len() && flat[i].0 == key {
                let c = clean[flat[i].2 as usize].c;
                let next = coefs.len() as u32;
                let ci = *coef_ids.entry((c.c0, c.c1)).or_insert_with(|| {
                    coefs.push(c);
                    next
                });
                pat.push((ci, flat[i].1));
                i += 1;
            }
            pat.sort_unstable();
            let lo_id = match lo_map.get(&pat) {
                Some(&id) => id,
                None => {
                    let id = pat_seg.len() as u32 - 1;
                    let mut j = 0usize;
                    while j < pat.len() {
                        let ci = pat[j].0;
                        while j < pat.len() && pat[j].0 == ci {
                            items.push(pat[j].1);
                            j += 1;
                        }
                        seg_coef.push(ci);
                        seg_off.push(items.len() as u32);
                    }
                    pat_seg.push(seg_coef.len() as u32);
                    lo_map.insert(pat.clone(), id);
                    id
                }
            };
            mid_flat.push((key >> MID, (key & (MID_N as u32 - 1)) as u16, lo_id));
        }
        drop((flat, lo_map, clean));
        // 4. mid patterns: a `(layer, high)`'s tiles by low pattern; the placements of each
        let mut mid_map: std::collections::HashMap<Vec<(u32, u16)>, u32> = std::collections::HashMap::new();
        let (mut mp_grp, mut grp_lo, mut grp_off, mut mids) = (vec![0u32], Vec::new(), vec![0u32], Vec::new());
        let mut places: Vec<Vec<u32>> = Vec::new();
        let mut mpat: Vec<(u32, u16)> = Vec::new();
        let mut i = 0usize;
        while i < mid_flat.len() {
            let hk = mid_flat[i].0;
            mpat.clear();
            while i < mid_flat.len() && mid_flat[i].0 == hk {
                mpat.push((mid_flat[i].2, mid_flat[i].1));
                i += 1;
            }
            mpat.sort_unstable();
            let id = match mid_map.get(&mpat) {
                Some(&id) => id,
                None => {
                    let id = places.len() as u32;
                    let mut j = 0usize;
                    while j < mpat.len() {
                        let lo_id = mpat[j].0;
                        while j < mpat.len() && mpat[j].0 == lo_id {
                            mids.push(mpat[j].1);
                            j += 1;
                        }
                        grp_lo.push(lo_id);
                        grp_off.push(mids.len() as u32);
                    }
                    mp_grp.push(grp_lo.len() as u32);
                    mid_map.insert(mpat.clone(), id);
                    places.push(Vec::new());
                    id
                }
            };
            places[id as usize].push(hk & ((1u32 << (HA + HB)) - 1));
        }
        let mut hi_uniq: Vec<u32> = places.iter().flatten().copied().collect();
        hi_uniq.sort_unstable();
        hi_uniq.dedup();
        let (mut mp_hi, mut highs) = (vec![0u32], Vec::new());
        for p in &places {
            highs.extend(p.iter().map(|h| hi_uniq.binary_search(h).unwrap() as u32));
            mp_hi.push(highs.len() as u32);
        }
        Self { coefs, pat_seg, seg_coef, seg_off, items, mp_grp, grp_lo, grp_off, mids, mp_hi, highs, hi_uniq }
    }

    /// The plan of the circuit in use, cached (made by [`prepare`] before `ready`).
    fn get(circ: &Circuit) -> Arc<Plan> {
        static PLAN: OnceLock<(usize, usize, Arc<Plan>)> = OnceLock::new();
        let id = (circ.ents.as_ptr() as usize, circ.ents.len());
        let (p, l, pl) = PLAN.get_or_init(|| (id.0, id.1, Arc::new(Plan::new(&circ.ents))));
        if (*p, *l) == id { pl.clone() } else { Arc::new(Plan::new(&circ.ents)) }
    }

    fn n_lo(&self) -> usize {
        self.pat_seg.len() - 1
    }

    fn n_mp(&self) -> usize {
        self.mp_grp.len() - 1
    }

    fn stats(&self) -> String {
        format!(
            "low patterns {} (segments {}, items {}, coefficients {}), mid patterns {} (groups {}, mids {}), placements {} on {} tiles",
            self.n_lo(),
            self.seg_coef.len(),
            self.items.len(),
            self.coefs.len(),
            self.n_mp(),
            self.grp_lo.len(),
            self.mids.len(),
            self.highs.len(),
            self.hi_uniq.len()
        )
    }

    /// `H_P(p'_hi)` for every mid pattern `P`, `p'` a rider-order point.
    fn hv(&self, p: &[F128]) -> Vec<F128> {
        let (ea, eb) = (eq_table_serial(&p[B2..B3]), eq_table_serial(&p[B3..]));
        let es: Vec<F128> = self.hi_uniq.iter().map(|&h| ea[h as usize & (HA_N - 1)] * eb[h as usize >> HA]).collect();
        (0..self.n_mp()).map(|m| self.highs[self.mp_hi[m] as usize..self.mp_hi[m + 1] as usize].iter().fold(F128::ZERO, |a, &s| a + es[s as usize])).collect()
    }

    /// The low block's tables of `K` points at once: `T[lo][s] = Σ_{mid, hi} Φ'(lo, mid, hi)·eq(p'_s, (mid, hi))`
    /// (a transposed sweep of the plan: the low patterns' weights, then one scatter of the items).
    fn lo_tables<const K: usize>(&self, pts: [&[F128]; K], hv: [&[F128]; K]) -> Vec<[F128; K]> {
        let em: [Vec<F128>; K] = std::array::from_fn(|s| eq_table_serial(&pts[s][B1..B2]));
        let mut w = vec![[F128::ZERO; K]; self.n_lo()];
        for mp in 0..self.n_mp() {
            for g in self.mp_grp[mp] as usize..self.mp_grp[mp + 1] as usize {
                let ms = &self.mids[self.grp_off[g] as usize..self.grp_off[g + 1] as usize];
                let slot = &mut w[self.grp_lo[g] as usize];
                for s in 0..K {
                    let sum = ms.iter().fold(F128::ZERO, |a, &m| a + em[s][m as usize & (MID_N - 1)]);
                    slot[s] += sum * hv[s][mp];
                }
            }
        }
        let mut tv = vec![[F128::ZERO; K]; LO_N];
        let t: &mut [[F128; K]; LO_N] = (&mut tv[..]).try_into().unwrap();
        for (p, wp) in w.iter().enumerate() {
            for sg in self.pat_seg[p] as usize..self.pat_seg[p + 1] as usize {
                let v: [F128; K] = match self.seg_coef[sg] {
                    0 => *wp,
                    1 => wp.map(F128::mul_by_y),
                    c => wp.map(|x| self.coefs[c as usize] * x),
                };
                for &it in &self.items[self.seg_off[sg] as usize..self.seg_off[sg + 1] as usize] {
                    let slot = &mut t[it as usize & (LO_N - 1)];
                    for s in 0..K {
                        slot[s] += v[s];
                    }
                }
            }
        }
        tv
    }

    /// `L_p(r_lo)` for every low pattern (a forward sweep of the items).
    fn lo_vals(&self, r_lo: &[F128]) -> Vec<F128> {
        let wv = eq_table_serial(r_lo);
        let w: &[F128; LO_N] = (&wv[..]).try_into().unwrap();
        (0..self.n_lo())
            .map(|p| {
                let (mut plain, mut acc, mut any) = (F128::ZERO, F128Unreduced::ZERO, false);
                for sg in self.pat_seg[p] as usize..self.pat_seg[p + 1] as usize {
                    let s = self.items[self.seg_off[sg] as usize..self.seg_off[sg + 1] as usize].iter().fold(F128::ZERO, |a, &it| a + w[it as usize & (LO_N - 1)]);
                    match self.seg_coef[sg] {
                        0 => plain += s,
                        1 => plain += s.mul_by_y(),
                        c => {
                            acc ^= self.coefs[c as usize].mul_unreduced(s);
                            any = true;
                        }
                    }
                }
                if any { plain + acc.reduce() } else { plain }
            })
            .collect()
    }
}

// ---------------------------------------------------------------------------------------------------------------
// The rider (API of DESIGN §6.2).

/// What depends on one point only (`a` is known at `go`, `b` after the leaf proof of `L_16`).
pub struct AccPre {
    /// The point in rider order.
    pt: Vec<F128>,
    hv: Vec<F128>,
    t1: Vec<[F128; 1]>,
}

/// `Q`-only start-up work (idempotent, cached for the circuit in use): call it where [`Circuit::phi_prepare`] is
/// called, before `ready`. [`AccSum::new`] does it lazily otherwise (then it is timed).
pub fn prepare(circ: &Circuit) {
    let _ = Plan::get(circ);
}

/// The prover's state of the 43-round rider. Each block's rounds run on a dense table: of both points (two columns)
/// in the low, mid and first high block, common in the last.
pub struct AccSum {
    plan: Arc<Plan>,
    /// `a'`, `b'` (rider order).
    pts: [Vec<F128>; 2],
    lam: F128,
    rs: Vec<F128>,
    /// `C^A_k`, `C^B_k`.
    pre: [F128; 2],
    hv: [Vec<F128>; 2],
    tab: Vec<[F128; 2]>,
    lo_vals: Vec<F128>,
    /// `Φ'(r_lo, r_mid, ·)` on the distinct high indices.
    t3: Vec<F128>,
    /// The current round's message and factors (between `round` and `bind`).
    cur: Option<([F128; 3], [(F128, F128); 2])>,
    claim: Option<F128>,
    leaves: Vec<F128>,
    /// Seconds: `new`, the passes before rounds 14, 25, 35, the dense rounds.
    prof: [f64; 5],
}

/// `(Σ_u t[2u][c]·e[u], Σ_u t[2u + 1][c]·e[u])`.
fn dots(t: &[[F128; 2]], c: usize, e: &[F128]) -> (F128, F128) {
    let (mut a0, mut a1) = (F128Unreduced::ZERO, F128Unreduced::ZERO);
    for (u, &eu) in e.iter().enumerate() {
        a0 ^= t[2 * u][c].mul_unreduced(eu);
        a1 ^= t[2 * u + 1][c].mul_unreduced(eu);
    }
    (a0.reduce(), a1.reduce())
}

impl AccSum {
    /// The part of the work that needs one point only; `p ∈ E^43` in `Φ_Q`'s coordinate order (`Acc::pt`).
    pub fn pre(circ: &Circuit, p: &[F128]) -> AccPre {
        let plan = Plan::get(circ);
        let pt = perm(p);
        let hv = plan.hv(&pt);
        let t1 = plan.lo_tables::<1>([&pt], [&hv]);
        AccPre { pt, hv, t1 }
    }

    pub fn with_pre(circ: &Circuit, a: AccPre, b: AccPre, lam: F128) -> Self {
        let tab = a.t1.iter().zip(&b.t1).map(|(x, y)| [x[0], y[0]]).collect();
        Self::make(Plan::get(circ), [a.pt, b.pt], [a.hv, b.hv], tab, lam, 0.0)
    }

    /// `a`, `b ∈ E^43` in `Φ_Q`'s coordinate order (`Acc::pt`), `λ` the draw. (Both points' tables in one sweep.)
    pub fn new(circ: &Circuit, a: &[F128], b: &[F128], lam: F128) -> Self {
        let t = std::time::Instant::now();
        let plan = Plan::get(circ);
        let pts = [perm(a), perm(b)];
        let hv = [plan.hv(&pts[0]), plan.hv(&pts[1])];
        let tab = plan.lo_tables::<2>([&pts[0], &pts[1]], [&hv[0], &hv[1]]);
        Self::make(plan, pts, hv, tab, lam, t.elapsed().as_secs_f64())
    }

    fn make(plan: Arc<Plan>, pts: [Vec<F128>; 2], hv: [Vec<F128>; 2], tab: Vec<[F128; 2]>, lam: F128, t_new: f64) -> Self {
        Self { plan, pts, lam, rs: Vec::with_capacity(PHI_VARS), pre: [F128::ONE; 2], hv, tab, lo_vals: Vec::new(), t3: Vec::new(), cur: None, claim: None, leaves: Vec::with_capacity(128), prof: [t_new, 0.0, 0.0, 0.0, 0.0] }
    }

    /// Before round 14: the low patterns at `r_lo`; the mid block's tables
    /// `T[mid][s] = Σ_hi Φ'(r_lo, mid, hi)·eq(p'_s, hi)`.
    fn pass_mid(&mut self) {
        let pl = &*self.plan;
        let lv = pl.lo_vals(&self.rs[..B1]);
        let mut t = vec![[F128::ZERO; 2]; MID_N];
        for mp in 0..pl.n_mp() {
            let (ha, hb) = (self.hv[0][mp], self.hv[1][mp]);
            for g in pl.mp_grp[mp] as usize..pl.mp_grp[mp + 1] as usize {
                let l = lv[pl.grp_lo[g] as usize];
                let (va, vb) = (l * ha, l * hb);
                for &m in &pl.mids[pl.grp_off[g] as usize..pl.grp_off[g + 1] as usize] {
                    let slot = &mut t[m as usize & (MID_N - 1)];
                    slot[0] += va;
                    slot[1] += vb;
                }
            }
        }
        self.lo_vals = lv;
        self.tab = t;
    }

    /// Before round 25: `Φ'(r_lo, r_mid, ·)` on the distinct high indices; the first high block's tables
    /// `T[i][s] = Σ_j Φ'(r_lo, r_mid, i, j)·eq(p'_s, j)`.
    fn pass_hi(&mut self) {
        let pl = &*self.plan;
        let w = eq_table_serial(&self.rs[B1..B2]);
        let mut t3 = vec![F128::ZERO; pl.hi_uniq.len()];
        for mp in 0..pl.n_mp() {
            let mut acc = F128Unreduced::ZERO;
            for g in pl.mp_grp[mp] as usize..pl.mp_grp[mp + 1] as usize {
                let s = pl.mids[pl.grp_off[g] as usize..pl.grp_off[g + 1] as usize].iter().fold(F128::ZERO, |a, &m| a + w[m as usize & (MID_N - 1)]);
                acc ^= s.mul_unreduced(self.lo_vals[pl.grp_lo[g] as usize]);
            }
            let mv = acc.reduce();
            for &sl in &pl.highs[pl.mp_hi[mp] as usize..pl.mp_hi[mp + 1] as usize] {
                t3[sl as usize] += mv;
            }
        }
        let ey: [Vec<F128>; 2] = std::array::from_fn(|s| eq_table_serial(&self.pts[s][B3..]));
        let mut t = vec![[F128::ZERO; 2]; HA_N];
        for (&h, &v) in pl.hi_uniq.iter().zip(&t3) {
            let slot = &mut t[h as usize & (HA_N - 1)];
            slot[0] += v * ey[0][h as usize >> HA];
            slot[1] += v * ey[1][h as usize >> HA];
        }
        self.t3 = t3;
        self.tab = t;
    }

    /// Before round 35: the last block's common table `T[j] = Φ'(r_lo, r_mid, r_i, j)`.
    fn pass_last(&mut self) {
        let ea = eq_table_serial(&self.rs[B2..B3]);
        let mut t = vec![[F128::ZERO; 2]; HB_N];
        for (&h, &v) in self.plan.hi_uniq.iter().zip(&self.t3) {
            t[h as usize >> HA][0] += v * ea[h as usize & (HA_N - 1)];
        }
        self.tab = t;
    }

    /// Round `k`'s rider polynomial `R_k = c0 + c1·t + c2·t²` (DESIGN §2.2). `Some(τ)`: equality host of weight `τ`
    /// (`(1 + τ)·R(0) + τ·R(1) = P_k`); `None`: plain (`R(0) + R(1) = P_k`). Panics if `τ ∈ {0, 1}`.
    pub fn round(&mut self, mode: Option<F128>) -> [F128; 3] {
        let k = self.rs.len();
        assert!(k < PHI_VARS && self.cur.is_none(), "AccSum::round out of order");
        let blk = (0..4).find(|&b| k < BOUNDS[b + 1]).unwrap();
        if k == BOUNDS[blk] && blk > 0 {
            let t = std::time::Instant::now();
            match blk {
                1 => self.pass_mid(),
                2 => self.pass_hi(),
                _ => self.pass_last(),
            }
            self.prof[blk] = t.elapsed().as_secs_f64();
        }
        let t = std::time::Instant::now();
        let inv = mode.map(host_inv);
        let mut msg = [F128::ZERO; 3];
        let mut fs = [(F128::ZERO, F128::ZERO); 2];
        let mut start = F128::ZERO;
        for s in 0..2 {
            let p = self.pts[s][k];
            let suf = eq_table_serial(&self.pts[s][k + 1..BOUNDS[blk + 1]]);
            let (p0, p1) = dots(&self.tab, if blk == 3 { 0 } else { s }, &suf);
            let (u, v) = factor(p, inv);
            fs[s] = (u, v);
            let d = p0 + p1;
            let w = if s == 0 { self.pre[0] } else { self.lam * self.pre[1] };
            msg[0] += w * u * p0;
            msg[1] += w * (u * d + v * p0);
            msg[2] += w * v * d;
            if k == 0 {
                start += w * (p0 + p * d);
            }
        }
        if k == 0 {
            self.claim = Some(start);
        }
        self.cur = Some((msg, fs));
        self.prof[4] += t.elapsed().as_secs_f64();
        msg
    }

    /// `r_k := c` (after `round`).
    pub fn bind(&mut self, c: F128) {
        let t = std::time::Instant::now();
        let (msg, fs) = self.cur.take().expect("AccSum::bind before round");
        for s in 0..2 {
            let f = fs[s].0 + fs[s].1 * c;
            self.pre[s] *= f;
            self.leaves.push(f);
        }
        let half = self.tab.len() / 2;
        let cols = if self.rs.len() >= B3 { 1 } else { 2 };
        for u in 0..half {
            for s in 0..cols {
                let (x, y) = (self.tab[2 * u][s], self.tab[2 * u + 1][s]);
                self.tab[u][s] = x + c * (x + y);
            }
        }
        self.tab.truncate(half);
        self.claim = Some(poly3(&msg, c));
        self.rs.push(c);
        self.prof[4] += t.elapsed().as_secs_f64();
    }

    /// `P_k` for the current `k`: `R_{k−1}(r_{k−1})` after a `bind`; `P_0 = Φ_Q(a) + λ·Φ_Q(b)` once round 0 has run.
    pub fn claim(&self) -> F128 {
        self.claim.expect("AccSum::claim before the first round")
    }

    /// After 43 binds: the 128 leaves, index `2k + c` (`c = 0`: `a`, `1`: `b`): `u_k + v_k·p_c[ACC_PERM[k]]` for
    /// `k < 43`, `1` above.
    pub fn leaves(&self) -> Vec<F128> {
        assert_eq!(self.rs.len(), PHI_VARS, "AccSum::leaves before the last bind");
        let mut l = self.leaves.clone();
        l.resize(128, F128::ONE);
        l
    }

    /// After 43 binds: `Φ'(r)` as the rounds left it (a dev check against [`phi_perm`]).
    pub fn phi_end(&self) -> F128 {
        assert_eq!(self.rs.len(), PHI_VARS);
        self.tab[0][0]
    }

    /// Dev: seconds spent in `new`, in the passes before rounds 14, 25 and 35, and in the dense rounds.
    pub fn profile(&self) -> [f64; 5] {
        self.prof
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Dev: `prover accsum [seed] [reps]`: the unit tests on the embedded `Q` and the wall times.

struct Rng(u64);

impl Rng {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn el(&mut self) -> F128 {
        F128::new(self.word(), self.word())
    }

    fn els(&mut self, n: usize) -> Vec<F128> {
        (0..n).map(|_| self.el()).collect()
    }
}

/// A digest of a run's values (order-sensitive), to compare runs at different thread counts.
struct Digest(u64, u64);

impl Digest {
    fn add(&mut self, v: &[F128]) {
        for x in v {
            self.0 = (self.0.rotate_left(13) ^ x.c0).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            self.1 = (self.1.rotate_left(17) ^ x.c1).wrapping_mul(0xC2B2_AE3D_27D4_EB4F);
        }
    }
}

macro_rules! chk {
    ($ok:ident, $cond:expr, $($msg:tt)*) => {
        if !$cond {
            $ok = false;
            println!("accsum FAIL: {}", format!($($msg)*));
        }
    };
}

/// The tree's tests on `leaves`: nodes, every round, layer ends, next claims, the leaf claim at the final point.
/// Returns `(ok, z*, ℓ, nodes8)`.
fn test_tree(leaves: &[F128], rng: &mut Rng, dg: &mut Digest) -> (bool, Vec<F128>, F128, [F128; 8]) {
    let mut ok = true;
    let mut tree = ProdTree::new(leaves.to_vec());
    let n8 = tree.nodes8();
    for j in 0..8 {
        let want = (0..16).fold(F128::ONE, |a, i| a * leaves[j + 8 * i]);
        chk!(ok, n8[j] == want, "node_3({j})");
    }
    dg.add(&n8);
    // T_d at a point: the multilinear extension of node_d
    let node = |d: usize| -> Vec<F128> { (0..1usize << d).map(|j| (0..1usize << (7 - d)).fold(F128::ONE, |a, i| a * leaves[j + (i << d)])).collect() };
    let mle = |d: usize, p: &[F128]| -> F128 { eq_table(p).iter().zip(node(d)).fold(F128::ZERO, |a, (&e, n)| a + e * n) };
    let mut z = rng.els(3);
    tree.start(&z);
    chk!(ok, tree.claim() == mle(3, &z), "tree start claim");
    for d in 3..7 {
        let mut claim = tree.claim();
        chk!(ok, claim == mle(d, &z), "layer {d}: claim is T_d(z)");
        let mut s = Vec::new();
        for i in 0..d {
            let m = tree.round();
            dg.add(&m);
            chk!(ok, m[1] + m[2] + m[3] == claim, "layer {d} round {i}: R(0) + R(1)");
            let c = rng.el();
            tree.bind(c);
            claim = poly4(&m, c);
            chk!(ok, tree.claim() == claim, "layer {d} round {i}: claim after bind");
            s.push(c);
        }
        let [t0, t1] = tree.ends();
        dg.add(&[t0, t1]);
        let eqzs = z.iter().zip(&s).fold(F128::ONE, |a, (&x, &y)| a * (F128::ONE + x + y));
        chk!(ok, eqzs * t0 * t1 == claim, "layer {d}: end eq(z, s)·t0·t1");
        let (mut s0, mut s1) = (s.clone(), s.clone());
        s0.push(F128::ZERO);
        s1.push(F128::ONE);
        chk!(ok, t0 == mle(d + 1, &s0) && t1 == mle(d + 1, &s1), "layer {d}: t_b = T_(d+1)(s, b)");
        let rho = rng.el();
        tree.next(rho);
        z = s;
        z.push(rho);
        chk!(ok, tree.point() == &z[..], "layer {d}: next point");
        chk!(ok, tree.claim() == (F128::ONE + rho) * t0 + rho * t1 && tree.claim() == mle(d + 1, &z), "layer {d}: next claim");
    }
    let ell = tree.claim();
    let direct = eq_table(&z).iter().zip(leaves).fold(F128::ZERO, |a, (&e, &l)| a + e * l);
    chk!(ok, ell == direct, "leaf claim at z*");
    dg.add(&[ell]);
    (ok, z, ell, n8)
}

/// One run of the rider under `modes` with challenges `chal`, checked against `phi_q`; returns `(ok, messages, leaves)`.
fn test_rider(circ: &Circuit, a: &[F128], b: &[F128], lam: F128, modes: &[Option<F128>], chal: &[F128], ya: F128, yb: F128, reference: bool) -> (bool, Vec<[F128; 3]>, Vec<F128>) {
    enum Either {
        Fast(AccSum),
        Ref(AccRef),
    }
    let mut ok = true;
    let mut st = if reference { Either::Ref(AccRef::new(circ, a, b, lam)) } else { Either::Fast(AccSum::new(circ, a, b, lam)) };
    let mut claim = ya + lam * yb;
    let mut msgs = Vec::with_capacity(PHI_VARS);
    for k in 0..PHI_VARS {
        let m = match &mut st {
            Either::Fast(s) => s.round(modes[k]),
            Either::Ref(s) => s.round(modes[k]),
        };
        let (r0, r1) = (m[0], m[0] + m[1] + m[2]);
        let lhs = match modes[k] {
            None => r0 + r1,
            Some(tau) => (F128::ONE + tau) * r0 + tau * r1,
        };
        chk!(ok, lhs == claim, "round {k}: relation (mode {})", if modes[k].is_some() { "eq" } else { "plain" });
        let got = match &st {
            Either::Fast(s) => s.claim(),
            Either::Ref(s) => s.claim(),
        };
        chk!(ok, got == claim, "round {k}: claim()");
        match &mut st {
            Either::Fast(s) => s.bind(chal[k]),
            Either::Ref(s) => s.bind(chal[k]),
        }
        claim = poly3(&m, chal[k]);
        msgs.push(m);
    }
    let leaves = match &st {
        Either::Fast(s) => s.leaves(),
        Either::Ref(s) => s.leaves(),
    };
    chk!(ok, leaves.len() == 128 && leaves[2 * PHI_VARS..].iter().all(|&l| l == F128::ONE), "leaves: 128, 1 above 86");
    let n = |c: usize| (0..64).fold(F128::ONE, |acc, k| acc * leaves[2 * k + c]);
    chk!(ok, claim == phi_perm(circ, chal) * (n(0) + lam * n(1)), "end: phi_perm(r)·(N_A + λ·N_B)");
    // the leaves are the factors: `u_k + v_k·p_c[σ(k)]` with `(u_k, v_k)` of the round's mode
    for k in 0..PHI_VARS {
        let (u, v) = match modes[k] {
            Some(tau) => leaf_coeffs(&[tau], &[chal[k]])[0],
            None => leaf_coeffs(&[], &[chal[k]])[0],
        };
        for (c, p) in [a, b].into_iter().enumerate() {
            chk!(ok, leaves[2 * k + c] == u + v * p[ACC_PERM[k] as usize], "leaf {}", 2 * k + c);
        }
    }
    (ok, msgs, leaves)
}

pub fn run_dev(args: &[String]) -> i32 {
    let seed: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1);
    let reps: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(3);
    let with_ref = args.get(4).is_none_or(|s| s != "noref");
    let circ = crate::circuit();
    circ.phi_prepare();
    let t = std::time::Instant::now();
    prepare(circ);
    println!("accsum: {} entries, threads {}, prepare {:.1} ms", circ.ents.len(), parallel::num_threads(), 1e3 * t.elapsed().as_secs_f64());
    println!("accsum plan: {}", Plan::get(circ).stats());
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut all = true;
    for rep in 0..reps {
        let mut ok = true;
        let mut dg = Digest(seed, rep as u64);
        let (a, b, lam) = (rng.els(PHI_VARS), rng.els(PHI_VARS), rng.el());
        let chal = rng.els(PHI_VARS);
        // RF8's hosts: layer 0's 25 equality rounds, layer 1's 16, then two plain rounds
        let hosts = rng.els(41);
        let modes: Vec<Option<F128>> = (0..PHI_VARS).map(|k| hosts.get(k).copied()).collect();
        // random modes: each round plain or equality-hosted
        let rmodes: Vec<Option<F128>> = (0..PHI_VARS).map(|_| (rng.word() & 1 == 1).then(|| rng.el())).collect();
        let t = std::time::Instant::now();
        let (ya, yb) = (circ.phi_q(&a), circ.phi_q(&b));
        let t_phi = t.elapsed().as_secs_f64() / 2.0;

        // the design's modes: timed run first (no checks), then the checked run
        let t = std::time::Instant::now();
        let mut st = AccSum::new(circ, &a, &b, lam);
        let t_new = t.elapsed().as_secs_f64();
        for k in 0..PHI_VARS {
            let m = st.round(modes[k]);
            std::hint::black_box(&m);
            st.bind(chal[k]);
        }
        let lv = st.leaves();
        let t_all = t.elapsed().as_secs_f64();
        let pf = st.profile();
        chk!(ok, st.phi_end() == phi_perm(circ, &chal), "phi_end");
        // the two points' tables made apart give the same rider
        let t = std::time::Instant::now();
        let (pa, pb) = (AccSum::pre(circ, &a), AccSum::pre(circ, &b));
        let t_pre = t.elapsed().as_secs_f64() / 2.0;
        let mut st2 = AccSum::with_pre(circ, pa, pb, lam);
        let same = (0..PHI_VARS).all(|k| {
            let m = st2.round(modes[k]);
            st2.bind(chal[k]);
            m == {
                let _ = &st;
                m
            }
        });
        chk!(ok, same && st2.leaves() == lv, "with_pre");
        let pre_msgs: Vec<[F128; 3]> = {
            let mut s3 = AccSum::with_pre(circ, AccSum::pre(circ, &a), AccSum::pre(circ, &b), lam);
            (0..PHI_VARS)
                .map(|k| {
                    let m = s3.round(modes[k]);
                    s3.bind(chal[k]);
                    m
                })
                .collect()
        };
        let (ok1, msgs, leaves) = test_rider(circ, &a, &b, lam, &modes, &chal, ya, yb, false);
        chk!(ok, ok1, "rider, design modes");
        chk!(ok, pre_msgs == msgs, "with_pre: the same messages");
        chk!(ok, lv == leaves, "timed run's leaves");
        for m in &msgs {
            dg.add(m);
        }
        dg.add(&leaves);
        // leaf_coeffs on the design's hosts
        let uv = leaf_coeffs(&hosts, &chal);
        for k in 0..PHI_VARS {
            chk!(ok, leaves[2 * k] == uv[k].0 + uv[k].1 * a[ACC_PERM[k] as usize] && leaves[2 * k + 1] == uv[k].0 + uv[k].1 * b[ACC_PERM[k] as usize], "leaf_coeffs {k}");
        }
        // random modes
        let (ok2, rmsgs, rleaves) = test_rider(circ, &a, &b, lam, &rmodes, &chal, ya, yb, false);
        chk!(ok, ok2, "rider, random modes");
        for m in &rmsgs {
            dg.add(m);
        }
        dg.add(&rleaves);
        // the reference rider gives the same messages
        let mut t_ref = 0.0;
        if with_ref {
            let t = std::time::Instant::now();
            let (ok3, ref_msgs, ref_leaves) = test_rider(circ, &a, &b, lam, &modes, &chal, ya, yb, true);
            t_ref = t.elapsed().as_secs_f64();
            chk!(ok, ok3 && ref_msgs == msgs && ref_leaves == leaves, "reference rider agrees");
        }
        // the tree on the rider's leaves, and the leaf claim on the points' limbs
        let t = std::time::Instant::now();
        let (ok4, zs, ell, n8) = test_tree(&leaves, &mut rng, &mut dg);
        let t_tree = t.elapsed().as_secs_f64();
        chk!(ok, ok4, "tree");
        let end = msgs.iter().zip(&chal).fold(ya + lam * yb, |_, (m, &c)| poly3(m, c));
        chk!(ok, end == phi_perm(circ, &chal) * (n8[0] * n8[2] * n8[4] * n8[6] + lam * (n8[1] * n8[3] * n8[5] * n8[7])), "end claim from the eight nodes");
        let (terms, value) = leaf_claim(&zs, ell, &hosts, &chal);
        chk!(ok, terms.len() == 172, "leaf claim: 172 terms");
        let lhs = terms.iter().fold(F128::ZERO, |acc, &(c, w, coef)| {
            let p = [&a, &b][c][w / 2];
            acc + coef * F128::new(if w % 2 == 0 { p.c0 } else { p.c1 }, 0)
        });
        chk!(ok, lhs == value, "leaf claim on the limbs");
        dg.add(&[value]);
        println!(
            "accsum rep {rep}: ok {ok} | rider {:.2} ms (new {:.2}, passes {:.2} {:.2} {:.2}, dense {:.2}; one pre {:.2}) | reference {:.1} ms | tree+tests {:.2} ms | phi_q {:.2} ms | digest {:016x}{:016x}",
            1e3 * t_all,
            1e3 * t_new,
            1e3 * pf[1],
            1e3 * pf[2],
            1e3 * pf[3],
            1e3 * pf[4],
            1e3 * t_pre,
            1e3 * t_ref,
            1e3 * t_tree,
            1e3 * t_phi,
            dg.0,
            dg.1
        );
        all &= ok;
    }
    println!("accsum: {}", if all { "ALL OK" } else { "FAILED" });
    if all { 0 } else { 1 }
}
