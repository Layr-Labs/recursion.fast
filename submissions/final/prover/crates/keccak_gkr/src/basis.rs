//! A field element as a binary polynomial in a challenge `s`, and back.
//!
//! In the power basis of `s`, a sum of bits weighted by powers of `s` is the bits themselves, and
//! multiplying it by a weight is a carry-less product. So the prover moves its weights into that
//! basis once, accumulates unreduced polynomials in `s`, and evaluates each total at `s` at the end.

use primitives::field::gf2_64::mul_wide;
use primitives::field::{F128, powers};

fn xor2(a: &mut [u64; 2], b: &[u64; 2]) {
    for (x, y) in a.iter_mut().zip(b) {
        *x ^= y;
    }
}

/// The map from a field element to its coefficients on `1, s, ..., s^127`.
pub struct PowerBasis {
    tables: Vec<[u64; 2]>,
    pub(crate) s128: F128,
}

/// The two value limbs and two coefficient limbs are separate streams.
/// Clear one bit in every column, including the pivot, then restore the
/// saved pivot. The inner loop is independent across consecutive words.
#[repr(align(64))]
struct Elim {
    a: [u64; 128],
    b: [u64; 128],
    c: [u64; 128],
    d: [u64; 128],
}

impl Elim {
    fn half<const HIGH: bool>(&mut self) -> Option<()> {
        let Self {a, b, c, d} = self;
        for bit in 0..64 {
            let r = (HIGH as usize) * 64 + bit;
            let flag = 1u64 << bit;
            let test = if HIGH { &*b } else { &*a };
            let p = (r..128).find(|&j| test[j] & flag != 0)?;
            let (x, y, u, v) = (a[p], b[p], c[p], d[p]);
            // The old column r moves to p. The contents of r during the
            // vector loop are immaterial, since we replace it afterwards.
            (a[p], b[p], c[p], d[p]) = (a[r], b[r], c[r], d[r]);
            for j in 0..128 {
                let test = if HIGH { b[j] } else { a[j] };
                let mask = 0u64.wrapping_sub((test & flag != 0) as u64);
                // Once the first 64 pivots are set, a[p] is always zero.
                if !HIGH { a[j] ^= x & mask; }
                b[j] ^= y & mask;
                c[j] ^= u & mask;
                d[j] ^= v & mask;
            }
            (a[r], b[r], c[r], d[r]) = (x, y, u, v);
        }
        Some(())
    }
}

/// Generate powers in independent batches. At the start of a step the
/// prefix is 1 through s^(width-1) and stride = s^width.
fn challenge_powers(s: F128) -> ([F128; 128], F128) {
    let mut p = [F128::ONE; 128];
    let mut stride = s;
    for width in [1, 2, 4, 8, 16, 32, 64] {
        let (src, dst) = p.split_at_mut(width);
        for i in 0..width {
            dst[i] = src[i] * stride;
        }
        stride = stride.square();
    }
    (p, stride)
}

impl PowerBasis {
    /// `None` when `s` lies in a proper subfield, where its powers do not span the field.
    pub fn new(s: F128) -> Option<Self> {
        let (p, power) = challenge_powers(s);
        Self::from_powers(&p, power)
    }

    /// Construct both coordinate maps from the same challenge powers.
    pub(crate) fn with_eval(s: F128) -> Option<(Self, PolyEval)> {
        let (p, power) = challenge_powers(s);
        let basis = Self::from_powers(&p, power)?;
        Some((basis, PolyEval::from_powers(&p)))
    }

    fn from_powers(p: &[F128; 128], power: F128) -> Option<Self> {
        // Column `b` holds a combination of powers, as its bits beside its coefficients. Column
        // operations keep that so, and bring the bits to the identity: column `r` then holds the
        // coefficients of the element whose only bit is `r`.
        let mut m = Elim {a:[0; 128], b:[0; 128], c:[0; 128], d:[0; 128]};
        for j in 0..128 {
            [m.a[j], m.b[j]] = p[j].to_limbs();
            if j < 64 { m.c[j] = 1 << j; } else { m.d[j] = 1 << (j - 64); }
        }
        m.half::<false>()?;
        m.half::<true>()?;
        let mut tables = Vec::with_capacity(16 * 256);
        for k in 0..16 {
            let w = std::array::from_fn(|i| F128::new(m.c[k * 8 + i], m.d[k * 8 + i]));
            append_byte(&mut tables, &w, F128::to_limbs);
        }
        Some(Self { tables, s128: power })
    }

    pub fn to_poly(&self, a: F128) -> [u64; 2] {
        let a = a.to_limbs();
        let mut p = [0u64; 2];
        for (k, table) in self.tables.as_chunks::<256>().0.iter().enumerate() {
            xor2(&mut p, &table[(a[k / 8] >> (8 * (k % 8))) as usize & 0xff]);
        }
        p
    }
}

/// All sixteen combinations of the four specified vectors.
#[inline]
fn nibble(a: F128, b: F128, c: F128, d: F128) -> [F128; 16] {
    let ab = a + b;
    let cd = c + d;
    [
        F128::ZERO, a, b, ab, c, c + a, c + b, c + ab,
        d, d + a, d + b, d + ab, cd, cd + a, cd + b, cd + ab,
    ]
}

/// Emit one complete byte table in index order, directly into its vector.
#[inline]
fn append_byte<T>(dst: &mut Vec<T>, w: &[F128; 8], encode: impl Fn(F128) -> T) {
    let lo = nibble(w[0], w[1], w[2], w[3]);
    for hi in nibble(w[4], w[5], w[6], w[7]) {
        dst.extend(lo.map(|x| encode(hi + x)));
    }
}

/// Evaluation at `s` of binary polynomials of at most `8 * n_bytes` coefficients.
pub struct PolyEval {
    tables: Vec<F128>,
}

impl PolyEval {
    pub fn new(s: F128, n_bytes: usize) -> Self {
        Self::from_powers(&powers(s, 8 * n_bytes))
    }

    fn from_powers(p: &[F128]) -> Self {
        let mut tables = Vec::with_capacity(p.len() / 8 * 256);
        for w in p.as_chunks::<8>().0 {
            append_byte(&mut tables, w, |x| x);
        }
        Self { tables }
    }

    #[inline]
    pub fn eval(&self, words: &[u64]) -> F128 {
        let mut acc = F128::ZERO;
        for (k, table) in self.tables.as_chunks::<256>().0.iter().enumerate() {
            acc += table[(words[k / 8] >> (8 * (k % 8))) as usize & 0xff];
        }
        acc
    }
}

/// The polynomial whose word `i` starts `acc[i]`.
#[inline(always)]
pub fn carry<const N: usize, const M: usize>(acc: &[u128; N]) -> [u64; M] {
    let mut out = [0u64; M];
    for (i, &x) in acc.iter().enumerate() {
        out[i] ^= x as u64;
        out[i + 1] ^= (x >> 64) as u64;
    }
    out
}

/// `acc += a * b`, on binary polynomials.
#[inline(always)]
pub fn add_mul<const A: usize, const B: usize, const N: usize>(acc: &mut [u64; N], a: &[u64; A], b: &[u64; B]) {
    for (i, &a) in a.iter().enumerate() {
        for (k, &b) in b.iter().enumerate() {
            let p = mul_wide(a, b);
            acc[i + k] ^= p as u64;
            acc[i + k + 1] ^= (p >> 64) as u64;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use primitives::test_rng::Rng;

    #[test]
    fn power_basis_round_trips_and_products_are_carryless() {
        let mut rng = Rng::new(11);
        let s = rng.ext();
        let basis = PowerBasis::new(s).expect("a generic element");
        let eval = PolyEval::new(s, 40);
        for _ in 0..50 {
            let (a, b) = (rng.ext(), rng.next_u64());
            let pa = basis.to_poly(a);
            assert_eq!(eval.eval(&[pa[0], pa[1], 0, 0, 0]), a);
            let acc: [u128; 2] = std::array::from_fn(|k| mul_wide(pa[k], b));
            let product: [u64; 3] = carry(&acc);
            let pb = eval.eval(&[b, 0, 0, 0, 0]);
            assert_eq!(eval.eval(&[product[0], product[1], product[2], 0, 0]), a * pb);
        }
        assert!(PowerBasis::new(F128::ONE).is_none());
    }
}
