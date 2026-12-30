// Modified for parallel row evaluations and delayed reductions.
// Modified by the submitting authors to adapt the projected-quotient code for 560 columns.
// Modified for C2 to parallelize indexed samples and terminal response points.
//! H-PQ2 for non-power-of-two row lengths. Use 1024 points for interpolation,
//! retaining the actual degree bound. Based on open6/pq2.rs, MIT OR Apache-2.0.
use super::*;
use primitives::field::powers;

pub fn pack(g: &[K]) -> Vec<E> {
    assert_eq!(g.len() % 128, 0);
    g.chunks_exact(4).map(|c| dot_k(c, &THETA)).collect()
}
fn eq(rs: &[E]) -> Vec<E> {
    let mut v = vec![E::ONE];
    for &r in rs {
        for i in 0..v.len() {
            let a = v[i] * r;
            v[i] += a;
            v.push(a);
        }
    }
    v
}
fn eval_rows(f: &[E], x: &[E]) -> Vec<E> {
    use primitives::field::Prod8;
    assert_eq!(f.len(),32*x.len());
    let mut sums=[Prod8::ZERO;4];
    for (&weight,src) in x.iter().zip(f.chunks_exact(32)){
        let w=F128x8::splat(weight);
        for (acc,c) in sums.iter_mut().zip(src.as_chunks::<8>().0){
            *acc^=w.mul_unreduced(F128x8::from_array(c));
        }
    }
    sums.map(|v|v.reduce_lanes().to_array()).as_flattened().to_vec()
}

pub struct Samples {
    xi: Vec<E>,
    alpha: Vec<Vec<E>>,
    pub v: Vec<E>,
}
impl Samples {
    pub fn new(sh: Shape, f: &[E], draws: &[E]) -> Self {
        assert_eq!(draws.len(), sh.ell * 2);
        let r = standard(10);
        let samples = parallel::map_collect(sh.ell, |i| {
            let xi = draws[2 * i];
            assert_ne!(xi.c1, 0);
            let weights = powers(draws[2 * i + 1], 32);
            let row = eval_rows(f, &basis(&r, xi)[..sh.cols]);
            let value = dot(&row, &weights);
            (xi, weights, value)
        });
        let mut s = Self {
            xi: Vec::with_capacity(sh.ell),
            alpha: Vec::with_capacity(sh.ell),
            v: Vec::with_capacity(sh.ell),
        };
        for (xi, weights, value) in samples {
            s.xi.push(xi);
            s.alpha.push(weights);
            s.v.push(value);
        }
        s
    }
}
pub struct Fold {
    pub h: Vec<E>,
    pub v: Vec<E>,
    eq_row: Vec<E>,
    z: E,
}
fn reduce_v(low: &[E], cols: usize, z: E) -> Vec<E> {
    assert_eq!(low.len(), cols);
    let b = basis(&split_roots(4, 6), z);
    let mut v = vec![E::ZERO; 16];
    for (k, &a) in low.iter().enumerate() {
        v[k % 16] += a * b[k / 16];
    }
    v
}
/// Both row conventions commit exactly the same 512 bytes. The SC rows can be
/// 128 B-coordinates or 32 packed E lanes after a separate linear form reduction.
pub fn fold(
    sh: Shape,
    mut f: Vec<E>,
    mut w: Vec<E>,
    mut claim: E,
    mut coin: impl FnMut([E; 2]) -> E,
    mut challenge: impl FnMut(&[E]) -> E,
) -> Fold {
    let width = f.len() / sh.cols;
    assert!(matches!(width, 32 | 128));
    assert_eq!(f.len(), width * sh.cols);
    assert_eq!(w.len(), f.len());
    assert!(sh.cols > 0 && sh.cols <= 1024 && sh.cols % 2 == 0);
    f.resize(width * 1024, E::ZERO);
    w.resize(f.len(), E::ZERO);
    let (low, wt, rs, t) = sumcheck(f, w, width.ilog2() as usize, claim, &mut coin);
    claim = t;
    let (h, w2, r2, t2) = sumcheck(low.clone(), wt, 4, claim, &mut coin);
    // SC1-11. The h vector is checked by the verifier against the
    // public remaining weights. There are no further high-bit challenges.
    assert_eq!(dot(&h, &w2), t2);
    assert!(h[sh.cols.div_ceil(16)..].iter().all(|&v| v == E::ZERO));
    let h = h[..sh.cols.div_ceil(16)].to_vec();
    let z = challenge(&h);
    assert_ne!(z.c1, 0);
    let v = reduce_v(&low[..sh.cols], sh.cols, z);
    let x = basis(&split_roots(4, 6), z);
    assert_eq!(dot(&eq(&r2), &v), dot(&h, &x[..h.len()]));
    Fold {
        h,
        v,
        eq_row: eq(&rs),
        z,
    }
}
fn transform(a: &[E], log: usize, inverse: bool) -> Vec<E> {
    let ntt = AdditiveNttF64::standard(log);
    let mut u = vec![K::ZERO; 1 << log];
    let mut v = u.clone();
    assert!(a.len() <= u.len());
    for (i, x) in a.iter().enumerate() {
        u[i] = K(x.c0);
        v[i] = K(x.c1);
    }
    for b in [&mut u, &mut v] {
        if inverse {
            ntt.inverse_transform(b);
        } else {
            forward(&ntt, b);
        }
    }
    u.iter().zip(v).map(|(x, y)| E::new(x.0, y.0)).collect()
}
fn remainder(gamma: &[E], v: &[E], z: E) -> Vec<E> {
    let a = transform(gamma, 5, false);
    let b = transform(v, 5, false);
    let c: Vec<_> = a.iter().zip(b).map(|(&x, y)| x * y).collect();
    let p = transform(&c, 5, true);
    assert_eq!(p[31], E::ZERO);
    (0..16).map(|i| p[i] + z * p[i + 16]).collect()
}
struct Response<'a> {
    s: &'a Samples,
    fold: &'a Fold,
    gt: &'a [E],
    g0: &'a [E],
    rem: Vec<E>,
}
impl<'a> Response<'a> {
    fn new(s: &'a Samples, fold: &'a Fold, gamma: &'a [E]) -> Self {
        let (gt, g0) = gamma.split_at(s.v.len());
        assert_eq!(g0.len(), 16);
        Self {
            s,
            fold,
            gt,
            g0,
            rem: remainder(g0, &fold.v, fold.z),
        }
    }
    fn at(&self, row: &[E], x: E, b: &[E]) -> K {
        let mut num = Vec::with_capacity(self.gt.len() + 1);
        let mut den = Vec::with_capacity(num.capacity());
        for (j, &t) in self.gt.iter().enumerate() {
            num.push(t * (dot(&self.s.alpha[j], row) + self.s.v[j]));
            den.push(x + self.s.xi[j]);
        }
        let lr = if self.fold.eq_row.len() == 32 {
            dot(row, &self.fold.eq_row)
        } else {
            row.iter()
                .zip(self.fold.eq_row.chunks_exact(4))
                .map(|(&y, w)| dot_k(&coords(y), w))
                .sum()
        };
        num.push(dot(self.g0, &b[..16]) * lr + dot(&self.rem, &b[..16]));
        den.push(b[16] + self.fold.z);
        // Combine rational terms by cross multiplication. One inversion per point.
        let (mut n, mut d) = (E::ZERO, E::ONE);
        for (a, b) in num.into_iter().zip(den) {
            n = n * b + d * a;
            d *= b;
        }
        assert_ne!(d, E::ZERO);
        coords(n * d.inv())[0]
    }
}
pub fn response(sh: Shape, f: &[E], s: &Samples, fold: &Fold, gamma: &[E]) -> Vec<K> {
    let resp = Response::new(s, fold, gamma);
    let r = standard(5);
    let lanes: Vec<_> = parallel::map_collect(32, |i| {
            transform(
                &f.iter().skip(i).step_by(32).copied().collect::<Vec<_>>(),
                10,
                false,
            )
        });
    let mut g = parallel::map_collect(1024, |i| {
        let x = embed(K(subdomain::point(i as u64)));
        let row: [E; 32] = std::array::from_fn(|j| lanes[j][i]);
        resp.at(&row, x, &basis(&r, x))
    });
    AdditiveNttF64::standard(10).inverse_transform(&mut g);
    assert!(
        g[sh.cols - 1..].iter().all(|&x| x == K::ZERO),
        "projected quotient exceeds degree bound"
    );
    g.truncate(sh.cols);
    g
}

#[cfg(test)]
mod tests {
    use super::*;
    fn coin(i: usize) -> E {
        E::new(
            (i as u64 + 11).wrapping_mul(0x924ee2c447873977),
            (i as u64 + 53).wrapping_mul(0x895167caae347ee1),
        )
    }
    #[test]
    fn terminal_projection() {
        let _d = subdomain::enter(true);
        for (sh, width) in [(P1, 32), (P1, 128), (P1B, 128), (P2, 32), (P2, 128)] {
            let g: Vec<_> = (0..sh.padded())
                .map(|i| K(expand(coin(i).c0 & 0xffff_ffff)))
                .collect();
            let packed = pack(&g);
            let draws: Vec<_> = (0..2 * sh.ell).map(coin).collect();
            let samples = Samples::new(sh, &packed, &draws);
            let f = if width == 32 {
                packed.clone()
            } else {
                g.into_iter().map(embed).collect()
            };
            let w: Vec<_> = (1..=f.len()).map(coin).collect();
            let claim = dot(&f, &w);
            let mut i = 0;
            let end = fold(
                sh,
                f,
                w,
                claim,
                |_| {
                    i += 1;
                    coin(i + 400)
                },
                |_| coin(711),
            );
            assert_eq!(i, if width == 32 { 9 } else { 11 });
            let gamma: Vec<_> = (0..sh.ell + 16).map(|j| coin(900 + j)).collect();
            let ans = response(sh, &packed, &samples, &end, &gamma);
            let resp = Response::new(&samples, &end, &gamma);
            for j in [1178, 100003, 4194303] {
                let x = embed(K(subdomain::point(j)));
                let b = basis(&standard(10), x);
                let row = eval_rows(&packed, &b[..sh.cols]);
                let rhs = resp.at(&row, x, &b);
                assert_eq!(base(dot_k(&ans, &b[..sh.cols])), rhs);
                let mut corrupt = ans.clone();
                corrupt[0] += K::ONE;
                assert_ne!(base(dot_k(&corrupt, &b[..sh.cols])), rhs);
            }
        }
    }
}
