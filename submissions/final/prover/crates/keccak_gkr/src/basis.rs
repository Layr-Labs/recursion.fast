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
    tables: Vec<[[u64; 2]; 256]>,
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

impl PowerBasis {
    /// `None` when `s` lies in a proper subfield, where its powers do not span the field.
    pub fn new(s: F128) -> Option<Self> {
        // Column `b` holds a combination of powers, as its bits beside its coefficients. Column
        // operations keep that so, and bring the bits to the identity: column `r` then holds the
        // coefficients of the element whose only bit is `r`.
        let mut m = Elim {a:[0; 128], b:[0; 128], c:[0; 128], d:[0; 128]};
        let mut power = F128::ONE;
        for j in 0..128 {
            [m.a[j], m.b[j]] = power.to_limbs();
            if j < 64 { m.c[j] = 1 << j; } else { m.d[j] = 1 << (j - 64); }
            power *= s;
        }
        m.half::<false>()?;
        m.half::<true>()?;
        let tables = (0..16)
            .map(|k| {
                let mut t = [[0u64; 2]; 256];
                for bit in 0..8 {
                    let j = k * 8 + bit;
                    let n = 1 << bit;
                    let (src, dst) = t.split_at_mut(n);
                    for i in 0..n {
                        dst[i] = [src[i][0] ^ m.c[j], src[i][1] ^ m.d[j]];
                    }
                }
                t
            })
            .collect();
        Some(Self { tables, s128: power })
    }

    pub fn to_poly(&self, a: F128) -> [u64; 2] {
        let a = a.to_limbs();
        let mut p = [0u64; 2];
        for (k, table) in self.tables.iter().enumerate() {
            xor2(&mut p, &table[(a[k / 8] >> (8 * (k % 8))) as usize & 0xff]);
        }
        p
    }
}

/// The sum of every subset of eight weights, indexed by the byte whose bits pick it.
fn byte_sums(weights: &[F128; 8]) -> [F128; 256] {
    let mut t = [F128::ZERO; 256];
    for (bit, &w) in weights.iter().enumerate() {
        for byte in 1usize << bit..2 << bit {
            t[byte] = t[byte - (1 << bit)] + w;
        }
    }
    t
}

/// Evaluation at `s` of binary polynomials of at most `8 * n_bytes` coefficients.
pub struct PolyEval {
    tables: Vec<[F128; 256]>,
}

impl PolyEval {
    pub fn new(s: F128, n_bytes: usize) -> Self {
        Self {
            tables: powers(s, 8 * n_bytes)
                .as_chunks::<8>()
                .0
                .iter()
                .map(byte_sums)
                .collect(),
        }
    }

    #[inline]
    pub fn eval(&self, words: &[u64]) -> F128 {
        let mut acc = F128::ZERO;
        for (k, table) in self.tables.iter().enumerate() {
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
