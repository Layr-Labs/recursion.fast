// Modified by the submitting authors to adapt the field conventions for projected Step H messages.
// Modified for v1.1 to factor Step H evaluation weights at the seven low index bits.
// Modified for C2 to parallelize pin columns and projected plane products.
//! Terminal Step H. Coefficients are in the normalized additive basis.
//! Coefficient index = u + mu*c, so each sumcheck folds adjacent rows.
//! Adapted from the field and NTT conventions of open6/pq2.rs (MIT OR Apache-2.0).
use pcs::ntt::AdditiveNttF64;
use primitives::field::{F64 as K, F128 as E};
use verifier::subdomain::{self, contract, expand};

pub const K0: usize = 65536;
pub const TAU: usize = 8;
pub const ERR: usize = 16;
const THETA: [E; 4] = [E::ONE, E::new(2, 0), E::new(0, 1), E::new(0, 2)];

#[derive(Clone, Copy, Debug)]
pub struct Shape {
    pub nu: usize,
    pub cols: usize,
    pub ell: usize,
    pub q: [usize; 2],
    pub zeta_bits: u32,
}
pub const P1: Shape = Shape {
    nu: 10,
    cols: 546,
    ell: 152,
    q: [fs6::params::PB.levels[0].queries, fs6::params::PB.levels[1].queries],
    zeta_bits: 10,
};
pub const P1B: Shape = Shape {
    cols: 560,
    ell: 136,
    q: [31, 10],
    ..P1
};
pub const P2: Shape = Shape {
    nu: 11,
    cols: 592,
    ell: 161,
    q: [31, 9],
    zeta_bits: 11,
    ..P1
};
impl Shape {
    pub const fn mu(self) -> usize {
        1 << self.nu
    }
    pub const fn raw(self) -> usize {
        K0 + 4 * self.mu() + ERR - 1
    }
    pub const fn padded(self) -> usize {
        128 * self.cols
    }
}

fn coords(a: E) -> [K; 4] {
    let (l, h) = (contract(a.c0), contract(a.c1));
    [l, l >> 32, h, h >> 32].map(|x| K(expand(x & 0xffff_ffff)))
}
fn base(a: E) -> K {
    assert_eq!(a.c1, 0);
    assert_eq!(contract(a.c0) >> 32, 0);
    K(a.c0)
}
fn embed(a: K) -> E {
    E::new(a.0, 0)
}
fn frob(mut a: E) -> E {
    for _ in 0..32 {
        a = a.square();
    }
    a
}
fn poly(a: &[K], z: E) -> E {
    a.iter().rev().fold(E::ZERO, |v, &c| v * z + embed(c))
}
fn roots(mut b: Vec<K>) -> Vec<K> {
    for i in 0..b.len() {
        let r = b[i];
        assert_ne!(r, K::ZERO);
        for t in &mut b[i + 1..] {
            *t = t.square() + *t * r;
        }
    }
    b
}
fn standard(n: usize) -> Vec<K> {
    assert!(subdomain::active());
    roots((0..n).map(|i| K(subdomain::vector(i))).collect())
}
fn basis(roots: &[K], mut z: E) -> Vec<E> {
    let mut out = vec![E::ONE];
    for &r in roots {
        let v = z.mul_base(r.inv());
        for i in 0..out.len() {
            out.push(out[i] * v);
        }
        z = z.square() + z.mul_base(r);
    }
    out
}
fn split_roots(nu: usize, n: usize) -> Vec<K> {
    let r = standard(nu + 1);
    roots(
        (nu..nu + n)
            .map(|i| {
                let mut x = K(subdomain::vector(i));
                for &a in &r[..nu] {
                    x = x.square() + x * a;
                }
                x * r[nu].inv()
            })
            .collect(),
    )
}
fn forward(ntt: &AdditiveNttF64, v: &mut [K]) {
    assert!(v.len().is_power_of_two());
    let n = v.len().ilog2() as usize;
    for layer in 0..n {
        let half = 1 << (n - layer - 1);
        for (j, chunk) in v.chunks_exact_mut(2 * half).enumerate() {
            let t = ntt.twiddle(layer, j);
            let (lo, hi) = chunk.split_at_mut(half);
            for (a, b) in lo.iter_mut().zip(hi) {
                *a += *b * t;
                *b += *a;
            }
        }
    }
}

/// Coefficients of the minimal polynomial of z and the four degree <4 representatives.
/// Solve the basis change [1,z,z²,z³] -> [1,x,y,xy] once over B, with z⁴ as a fifth RHS.
pub struct Projection {
    pub reps: [[K; 4]; 4],
    pub minpoly: [K; 5],
    pub mask: [[K; ERR]; 4],
}
impl Projection {
    pub fn new(z: E, zs: [E; ERR]) -> Self {
        assert_ne!(z.c1, 0);
        let powers = [E::ONE, z, z.square(), z * z.square(), z.square().square()].map(coords);
        let mut m = [[K::ZERO; 9]; 4];
        for i in 0..4 {
            for j in 0..4 {
                m[i][j] = powers[j][i];
            }
            m[i][4 + i] = K::ONE;
            m[i][8] = powers[4][i];
        }
        for i in 0..4 {
            let pivot = (i..4)
                .find(|&j| m[j][i] != K::ZERO)
                .expect("z must generate E/B");
            m.swap(i, pivot);
            let inv = m[i][i].inv();
            for a in &mut m[i] {
                *a *= inv;
            }
            let row = m[i];
            for (j, r) in m.iter_mut().enumerate() {
                if i != j {
                    let t = r[i];
                    for (x, &y) in r.iter_mut().zip(&row) {
                        *x += t * y;
                    }
                }
            }
        }
        let reps = std::array::from_fn(|a| std::array::from_fn(|i| m[i][a + 4]));
        let minpoly = [m[0][8], m[1][8], m[2][8], m[3][8], K::ONE];
        let mask = THETA.map(|t| zs.map(|s| coords(s * t)[0]));
        Self {
            reps,
            minpoly,
            mask,
        }
    }
    pub fn at(&self, sg: E, xs: &[E]) -> [E; 4] {
        let m = poly(&self.minpoly, sg);
        std::array::from_fn(|a| poly(&self.reps[a], sg) + m * dot_k(&self.mask[a], &xs[..ERR]))
    }
}
fn dot_k(a: &[K], b: &[E]) -> E {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(&x, &y)| y.mul_base(x)).sum()
}
fn dot(a: &[E], b: &[E]) -> E {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(&x, &y)| x * y).sum()
}
pub fn pins(f: &[E], chi: [E; TAU]) -> [[E; TAU]; 4] {
    assert_eq!(f.len(), K0);
    let r = standard(16);
    let planes = planes(f);
    let columns = parallel::map_collect(TAU, |j| {
        let z = chi[j];
        assert_ne!(z.c1, 0);
        let x = basis(&r, z);
        planes.each_ref().map(|p| dot_k(p, &x))
    });
    std::array::from_fn(|a| std::array::from_fn(|j| columns[j][a]))
}
fn planes(f: &[E]) -> [Vec<K>; 4] {
    let mut p: [Vec<K>; 4] = std::array::from_fn(|_| vec![K::ZERO; f.len()]);
    let [p0, p1, p2, p3] = &mut p;
    let ptrs = [
        parallel::SendPtr(p0.as_mut_ptr()),
        parallel::SendPtr(p1.as_mut_ptr()),
        parallel::SendPtr(p2.as_mut_ptr()),
        parallel::SendPtr(p3.as_mut_ptr()),
    ];
    parallel::for_each_chunk(f.len(), |lo, hi| {
        let ptrs = &ptrs;
        for i in lo..hi {
            let c = coords(f[i]);
            unsafe {
                *ptrs[0].0.add(i) = c[0];
                *ptrs[1].0.add(i) = c[1];
                *ptrs[2].0.add(i) = c[2];
                *ptrs[3].0.add(i) = c[3];
            }
        }
    });
    p
}
fn inverse_transform_par(ntt: &AdditiveNttF64, data: &mut [K]) {
    assert!(data.len().is_power_of_two());
    let log_d = data.len().ilog2() as usize;
    for layer in (0..log_d).rev() {
        let block_len = 1usize << (log_d - layer);
        let half = block_len >> 1;
        if (1usize << layer) >= 8 && block_len >= 1024 {
            parallel::chunks_mut(data, block_len, |block, chunk| {
                let tw = ntt.twiddle(layer, block);
                let (lo, hi) = chunk.split_at_mut(half);
                for (u_ref, v_ref) in lo.iter_mut().zip(hi) {
                    let u = *u_ref;
                    let new_v = *v_ref + u;
                    *v_ref = new_v;
                    *u_ref = u + new_v * tw;
                }
            });
        } else if half >= 4096 {
            for (block, chunk) in data.chunks_exact_mut(block_len).enumerate() {
                let tw = ntt.twiddle(layer, block);
                let (lo, hi) = chunk.split_at_mut(half);
                let lp = parallel::SendPtr(lo.as_mut_ptr());
                let hp = parallel::SendPtr(hi.as_mut_ptr());
                parallel::for_each_chunk(half, |a, b| {
                    let (lp, hp) = (&lp, &hp);
                    for j in a..b {
                        unsafe {
                            let u = *lp.0.add(j);
                            let new_v = *hp.0.add(j) + u;
                            *hp.0.add(j) = new_v;
                            *lp.0.add(j) = u + new_v * tw;
                        }
                    }
                });
            }
        } else {
            for (block, chunk) in data.chunks_exact_mut(block_len).enumerate() {
                let tw = ntt.twiddle(layer, block);
                let (lo, hi) = chunk.split_at_mut(half);
                for (u_ref, v_ref) in lo.iter_mut().zip(hi) {
                    let u = *u_ref;
                    let new_v = *v_ref + u;
                    *v_ref = new_v;
                    *u_ref = u + new_v * tw;
                }
            }
        }
    }
}
/// Construct G by evaluating the four products on 2^17 points, then interpolating.
/// Z_l uses the first 15 novel polynomials X_l. No cyclic reduction is needed.
pub fn message(sh: Shape, f: &[E], proj: &Projection) -> Vec<K> {
    assert_eq!(f.len(), K0);
    assert!(sh.raw() <= sh.padded() && sh.padded() <= 2 * K0 && subdomain::active());
    let n = 2 * K0;
    static NTT17_P1: std::sync::OnceLock<(AdditiveNttF64, Vec<K>)> = std::sync::OnceLock::new();
    let owned_sg;
    let owned_ntt;
    let (ntt, sg): (&AdditiveNttF64, &[K]) = if sh.mu() == P1.mu() {
        let (ntt_ref, sg_ref) = NTT17_P1.get_or_init(|| {
            let ntt = AdditiveNttF64::standard(17);
            let mut sg = vec![K::ZERO; 2 * K0];
            sg[P1.mu()] = K::ONE;
            forward(&ntt, &mut sg);
            (ntt, sg)
        });
        (ntt_ref, sg_ref.as_slice())
    } else {
        owned_ntt = AdditiveNttF64::standard(17);
        let mut s = vec![K::ZERO; n];
        s[sh.mu()] = K::ONE;
        forward(&owned_ntt, &mut s);
        owned_sg = s;
        (&owned_ntt, owned_sg.as_slice())
    };
    // Transform all four planes and their four masks independently, then
    // partition by point so each worker sums the planes in the original order.
    let mut spectra = Vec::from(planes(f));
    spectra.extend(proj.mask.iter().map(|mask| mask.to_vec()));
    parallel::chunks_mut(&mut spectra, 1, |_, slot| {
        slot[0].resize(n, K::ZERO);
        forward(ntt, &mut slot[0]);
    });
    let (p, masks) = spectra.split_at(4);
    let mut g = vec![K::ZERO; n];
    parallel::fill(&mut g, |j| {
        let t = sg[j];
        let eval = |v: &[K]| v.iter().rev().fold(K::ZERO, |s, &x| s * t + x);
        let m = eval(&proj.minpoly);
        let mut value = K::ZERO;
        for a in 0..4 {
            value += p[a][j] * (eval(&proj.reps[a]) + m * masks[a][j]);
        }
        value
    });
    drop(spectra);
    inverse_transform_par(ntt, &mut g);
    assert!(g[sh.raw()..].iter().all(|&x| x == K::ZERO));
    g.truncate(sh.padded());
    g
}
/// Quadratic sumcheck over the low index bits. The linear coefficient is claim+c2.
pub fn sumcheck(
    mut f: Vec<E>,
    mut w: Vec<E>,
    rounds: usize,
    mut claim: E,
    mut coin: impl FnMut([E; 2]) -> E,
) -> (Vec<E>, Vec<E>, Vec<E>, E) {
    assert_eq!(f.len(), w.len());
    assert_eq!(f.len() % (1 << rounds), 0);
    let mut rs = Vec::with_capacity(rounds);
    for _ in 0..rounds {
        let mut c = [E::ZERO; 2];
        for (a, b) in f.chunks_exact(2).zip(w.chunks_exact(2)) {
            c[0] += a[0] * b[0];
            c[1] += (a[0] + a[1]) * (b[0] + b[1]);
        }
        let r = coin(c);
        rs.push(r);
        claim = c[0] + r * (claim + c[1] + r * c[1]);
        for a in [&mut f, &mut w] {
            for j in 0..a.len() / 2 {
                a[j] = a[2 * j] + r * (a[2 * j] + a[2 * j + 1]);
            }
            a.truncate(a.len() / 2);
        }
    }
    assert_eq!(dot(&f, &w), claim);
    (f, w, rs, claim)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn sample(i: usize) -> E {
        let x = i as u64 + 17;
        E::new(
            x.wrapping_mul(0x7e71d358a83abdd5),
            x.wrapping_mul(0xd1b54a32d192ed03),
        )
    }
    #[test]
    fn projection_round_trip() {
        let _domain = subdomain::enter(true);
        let z = sample(37);
        let p = Projection::new(z, std::array::from_fn(sample));
        assert_eq!(poly(&p.minpoly, z), E::ZERO);
        assert_eq!(p.reps.map(|a| poly(&a, z)), THETA);
        let mut q = z;
        let mut t = THETA;
        for _ in 0..4 {
            assert_eq!(poly(&p.minpoly, q), E::ZERO);
            assert_eq!(p.reps.map(|a| poly(&a, q)), t);
            q = frob(q);
            t = t.map(frob);
        }
        for a in 0..4 {
            assert_eq!(coords(THETA[a])[a], K::ONE);
        }
    }
    #[test]
    fn packed_dot_is_not_coordinate_evaluation() {
        let _domain = subdomain::enter(true);
        let chi = sample(100);
        let x = basis(&standard(2), chi);
        assert_eq!(x[0], E::ONE);
        assert_eq!(x[1], chi);
        assert_ne!(x[0] * THETA[1], x[1]);
    }
    #[test]
    fn full_size_binding() {
        let _domain = subdomain::enter(true);
        let f: Vec<_> = (0..K0).map(sample).collect();
        let w: Vec<_> = (0..K0).map(|i| sample(2 * i + 55)).collect();
        let claim = dot(&f, &w);
        let chi = std::array::from_fn(|i| sample(70 + i));
        let pi = pins(&f, chi);
        let z = sample(181);
        let p = Projection::new(z, std::array::from_fn(|i| sample(i + 200)));
        let r = standard(17);
        for sh in [P1, P2] {
            let mut j = 0;
            let (h, _, rs, _) = sumcheck(f.clone(), w.clone(), sh.nu, claim, |_| {
                j += 1;
                sample(j + 700)
            });
            let g = message(sh, &f, &p);
            assert_eq!(g.len(), sh.padded());
            for (i, &c) in chi.iter().enumerate() {
                let x = basis(&r, c);
                let psi = p.at(x[sh.mu()], &x);
                let y = dot_k(&g, &x[..g.len()]);
                assert_eq!(y, dot(&psi, &pi.map(|v| v[i])));
                assert_ne!(y + E::ONE, dot(&psi, &pi.map(|v| v[i])));
            }
            let mut eq = vec![E::ONE];
            for &u in &rs {
                for j in 0..eq.len() {
                    let a = eq[j] * u;
                    eq[j] += a;
                    eq.push(a);
                }
            }
            let sr = split_roots(sh.nu, 17 - sh.nu);
            let b = basis(&sr, z);
            let hz = dot(&h, &b[..h.len()]);
            let phi: E = g
                .chunks(sh.mu())
                .zip(&b)
                .map(|(c, &x)| dot_k(c, &eq[..c.len()]) * x)
                .sum();
            assert_eq!(hz, phi);
            let mut openings = vec![];
            for &idx in &[0u64, 21, 65535, 8188139, 21] {
                let x = basis(&r, embed(K(subdomain::point(idx))));
                let y = dot(&f, &x[..K0]);
                openings.push((idx as usize, y));
                let v: Vec<_> = coords(y).into_iter().map(embed).collect();
                let rhs = dot(&p.at(x[sh.mu()], &x), &v);
                assert_eq!(base(dot_k(&g, &x[..g.len()])), base(rhs));
            }
            let next = Next {
                sh,
                chi,
                pi: &pi,
                h: &h,
                rs: &rs,
                z,
                proj: &p,
            };
            let (weight, t) = next.claim(sample(155), &openings);
            assert_eq!(dot_k(&g, &weight), t);
            assert_ne!(weight[1], THETA[1] * weight[0]);
            // The repeated position above still occupies two different powers.
            // A zero challenge must not require recovering a basis by division.
            let (zero_w, zero_t) = next.claim(E::ZERO, &openings);
            assert_eq!(zero_t, E::ZERO);
            assert!(zero_w.iter().all(|&v| v == E::ZERO));
            openings[0].1 += E::ONE;
            let (_, bad) = next.claim(sample(155), &openings);
            assert_ne!(bad, t);
        }
    }
}

pub mod step_pq;

/// NextGen.test with no extra public rider. W is over individual B coefficients.
/// The independent caller checks the last SC0 claim using h and the folded weights.
/// A public zero val has coefficient gamma. Pins begin at gamma².
pub struct Next<'a> {
    pub sh: Shape,
    pub chi: [E; TAU],
    pub pi: &'a [[E; TAU]; 4],
    pub h: &'a [E],
    pub rs: &'a [E],
    pub z: E,
    pub proj: &'a Projection,
}

// X_(128*c+u)(x) = low[u] * high[c]. Advance the same vanishing
// polynomial recurrence across the split, including when x is zero.
const LOW: usize = 128;
fn site_basis(r: &[K], mut x: E, cols: usize) -> ([E; LOW], Vec<E>) {
    let mut low = [E::ONE; LOW];
    let mut high = vec![E::ONE; cols];
    for (i, &root) in r.iter().enumerate() {
        let factor = x.mul_base(root.inv());
        let (dst, n): (&mut [E], usize) = if i < 7 {
            (&mut low, 1 << i)
        } else {
            (&mut high, 1 << (i - 7))
        };
        // Only the prefix of the last doubling is part of the message.
        for j in 0..n.min(dst.len().saturating_sub(n)) {
            dst[n + j] = dst[j] * factor;
        }
        x = x.square() + x.mul_base(root);
    }
    (low, high)
}

// Columns are disjoint. Reduce each group of eight products lane by lane
// after summing all sites, with the existing portable and vector kernels.
fn accumulate_sites(w: &mut [E], sites: &[([E; LOW], Vec<E>)]) {
    use primitives::field::{F64x8, F128x8, Prod8};
    const TILE: usize = 8;
    parallel::chunks_mut(w, TILE * LOW, |tile, block| {
        for (offset, col) in block.chunks_exact_mut(LOW).enumerate() {
            let c = tile * TILE + offset;
            let mut sums = [Prod8::ZERO; LOW / 8];
            for (low, high) in sites {
                let v = high[c];
                let chunks = low.as_chunks::<8>().0;
                if v.c1 == 0 {
                    let factor = F64x8::splat(K(v.c0));
                    for (sum, x) in sums.iter_mut().zip(chunks) {
                        *sum ^= F128x8::from_array(x).mul_base_unreduced(factor);
                    }
                } else {
                    let factor = F128x8::splat(v);
                    for (sum, x) in sums.iter_mut().zip(chunks) {
                        *sum ^= F128x8::from_array(x).mul_unreduced(factor);
                    }
                }
            }
            for (out, sum) in col.as_chunks_mut::<8>().0.iter_mut().zip(sums) {
                *out = sum.reduce_lanes().to_array();
            }
        }
    });
}

impl Next<'_> {
    pub fn claim(&self, gamma: E, openings: &[(usize, E)]) -> (Vec<E>, E) {
        assert_eq!(self.rs.len(), self.sh.nu);
        assert_eq!(self.h.len() * self.sh.mu(), K0);
        let mut w = vec![E::ZERO; self.sh.padded()];
        let mut claim = E::ZERO;
        let mut scale = gamma.square();
        let r = standard(17);
        let mut sites = Vec::with_capacity(TAU + openings.len());
        #[cfg(test)]
        let mut dense = (vec![E::ZERO; w.len()], E::ZERO);
        let mut absorb = |x: E, a: [E; 4]| {
            let (mut low, high) = site_basis(&r, x, self.sh.cols);
            // mu is a multiple of LOW and ERR fits in low. Projection uses
            // the unscaled basis, including at gamma = 0.
            claim += scale * dot(&self.proj.at(high[self.sh.mu() / LOW], &low), &a);
            #[cfg(test)]
            {
                let b = basis(&r, x);
                for (v, &t) in dense.0.iter_mut().zip(&b) {
                    *v += scale * t;
                }
                dense.1 += scale * dot(&self.proj.at(b[self.sh.mu()], &b), &a);
            }
            for v in &mut low {
                *v *= scale;
            }
            sites.push((low, high));
            scale *= gamma;
        };
        for (j, &x) in self.chi.iter().enumerate() {
            absorb(x, self.pi.map(|a| a[j]));
        }
        for &(idx, value) in openings {
            assert!(idx < (1usize << fs6::params::PB.levels[0].ht));
            absorb(
                embed(K(subdomain::point(idx as u64))),
                coords(value).map(embed),
            );
        }
        accumulate_sites(&mut w, &sites);
        #[cfg(test)]
        assert_eq!((&w, claim), (&dense.0, dense.1));
        let split = basis(&split_roots(self.sh.nu, 17 - self.sh.nu), self.z);
        let mut eq = vec![E::ONE];
        for &x in self.rs {
            for i in 0..eq.len() {
                let u = eq[i] * x;
                eq[i] += u;
                eq.push(u);
            }
        }
        for (chunk, &b) in w.chunks_mut(self.sh.mu()).zip(&split) {
            let t = b * scale;
            for (a, &c) in chunk.iter_mut().zip(&eq) {
                *a += t * c;
            }
        }
        claim += scale * dot(self.h, &split[..self.h.len()]);
        (w, claim)
    }
}

/// Logical front slots. The upstream format ends the six folds with six E
/// high terms. The sixth is recovered as zero. Every zero grind is a zero word.
pub fn layout(sh: Shape, rounds: usize) -> Vec<fs6::diet::WireWord> {
    use fs6::diet::WireWord::{Data, Nonce, Zero};
    let mut slots = fs6::diet::wire_diet_layout();
    slots.truncate(846);
    assert_eq!(&slots[844..], &[Zero, Zero]);
    let mut append = |words, nonce| {
        slots.extend(std::iter::repeat_n(Data, words));
        slots.push(if nonce == 0 { Zero } else { Nonce(nonce) });
    };
    append(0, 0);
    for i in 0..sh.nu {
        append(4 + if i == 0 { 64 } else { 0 }, 6);
    }
    append(2 * K0 / sh.mu(), sh.zeta_bits as usize + 5);
    append(0, 0);
    append(4 + 2 * sh.ell, 29);
    // The first SC1 message follows the two words of sigmaNext.
    for i in 0..rounds {
        append(if i == 0 { 6 } else { 4 }, 6);
    }
    append(2 * sh.cols.div_ceil(16), 10);
    append(30, 8);
    append(sh.cols / 2, 29);
    slots
}

#[cfg(test)]
mod codec_tests {
    use super::*;
    use fs6::diet::{WireWord, layout_len, pack_layout, unpack_layout};
    #[test]
    fn front_matches_lengths_and_rejects_padding() {
        for (sh, expected) in [(P1, 12540), (P1B, 12340), (P2, 12421)] {
            for rounds in [15, 17] {
                let slots = layout(sh, rounds);
                let mut bytes = vec![];
                for (k, &slot) in slots.iter().enumerate() {
                    let word = match slot {
                        WireWord::Data => (k as u64 + 1).wrapping_mul(0x84bc7a30814f892b),
                        WireWord::Const(c) => c,
                        WireWord::Nonce(n) => (1u64 << n) - 1,
                        WireWord::Zero => 0,
                        WireWord::Copy(_) => unreachable!(),
                    };
                    bytes.extend(word.to_le_bytes());
                }
                let mut wire = pack_layout(&bytes, &slots);
                assert_eq!(
                    layout_len(&slots),
                    expected + if rounds == 17 { 66 } else { 0 }
                );
                assert_eq!(unpack_layout(&wire, &slots), Some(bytes));
                assert!(unpack_layout(&wire[1..], &slots).is_none());
                let n: usize = slots
                    .iter()
                    .map(|w| if let WireWord::Nonce(b) = w { *b } else { 0 })
                    .sum();
                if n % 8 != 0 {
                    *wire.last_mut().unwrap() |= 128;
                    assert!(unpack_layout(&wire, &slots).is_none());
                }
            }
        }
    }
}

pub const QUERY_T: [u64; 2] = fs6::params::PB_POW.query;
pub fn evaluate_at_positions(f: &[E], pos: &[usize]) -> Vec<(usize, E)> {
    let r = standard(16);
    pos.iter()
        .map(|&i| (i, dot(f, &basis(&r, embed(K(subdomain::point(i as u64)))))))
        .collect()
}

/// Independent schedule check including the affine-fold header, all continuations,
/// both Merkle paths and the full raw/compact length accounting.
pub fn check_p1_schedule() {
    use fs6::params::PB;
    use fs6::schedule::{Item::*, fixed_parts_b, fs_len_ok_for, tally_from};
    let shape = PB;
    let mut v: Vec<_> = fixed_parts_b(&PB)
        .into_iter()
        .take_while(|(n, _)| n != "6.6L0")
        .flat_map(|(_, items)| items)
        .collect();
    for _ in 0..6 {
        v.extend([E(4), G(12), D(1)]);
    }
    v.extend([E(6), G(0), D(7), E(32)]);
    for _ in 0..10 {
        v.extend([E(2), G(2)]);
    }
    v.extend([E(64), G(10), D(16), K(1), Cap(1), B]);
    // The sample bind starts a group. Legacy B closes a group, so split the tally here.
    let (head, pending) = tally_from(&shape, &v, 0, false).unwrap();
    assert_eq!(pending, 0);
    assert_eq!(head.chain_lengths.last(), Some(&72));
    assert!(fs_len_ok_for(&shape, &head));
    v.clear();
    v.extend([D(303), E(152), B, G(22), D(5), D(1), Open(0), E(1)]);
    for _ in 0..17 {
        v.extend([E(2), G(2)]);
    }
    v.extend([
        E(35),
        G(6),
        E(15),
        G(4),
        D(167),
        K(273),
        B,
        G(23),
        D(1),
        Open(1),
    ]);
    let (t, pending) = tally_from(&shape, &v, 0, true).unwrap();
    assert_eq!(pending, 0);
    assert_eq!(shape.hdr_len() + head.body + t.body, shape.pi_len);
    assert_eq!(head.queries + t.queries + 2, shape.qs);
    assert_eq!(head.queries + t.queries + 2 - t.opening_queries, 770);
    assert!(
        fs_len_ok_for(&shape, &t),
        "collisions {:?}",
        t.chain_lengths
            .iter()
            .enumerate()
            .filter(|(_, x)| shape.forbidden_lengths().contains(x))
            .collect::<Vec<_>>()
    );
    assert_eq!(t.opening_queries, 27 * 25 + 9 * 23);
    assert_eq!(t.chain_lengths[303 + 1 + 6 + 1], 88);
    assert_eq!(
        t.ground_bufs
            .iter()
            .filter(|&&(g, n)| (g == 22 || g == 23) && n == 8)
            .count(),
        2
    );
    let slots = layout(P1, 17);
    assert_eq!(slots, fs6::diet::wire_diet_layout());
    use fs6::diet::WireWord::{Data, Zero};
    assert_eq!(slots[1090], Zero);
    assert_eq!(&slots[1091..1095], &[Data; 4]);
    assert_eq!(
        8 + 8 * slots[..1091].iter().filter(|&&w| w == Data).count(),
        6456
    );
    assert_eq!(slots.len() * 8 + 27 * 1112 + 9 * 1216, shape.pi_len);
    assert_eq!(fs6::diet::layout_len(&slots), 12606);
}
#[test]
fn frozen_schedule() {
    check_p1_schedule();
}
