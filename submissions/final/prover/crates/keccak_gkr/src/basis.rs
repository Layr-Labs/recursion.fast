// Modified for TwinRows. Share a challenge power table and batch the basis conversion.
//! A field element as a binary polynomial in a challenge `s`, and back.
//!
//! In the power basis of `s`, a sum of bits weighted by powers of `s` is the bits themselves, and
//! multiplying it by a weight is a carry-less product. So the prover moves its weights into that
//! basis once, accumulates unreduced polynomials in `s`, and evaluates each total at `s` at the end.

use primitives::field::gf2_64::mul_wide;
use primitives::field::{F128, powers};

/// Hoisted toggle (`LVM6_PACK28_BASIS=1|0`, default `1`) for Dossier 106 Part 28B:
/// `2.0 KiB` GFNI `128x128` linear maps replacing `64 KiB` byte LUTs in `PowerBasis` and `PolyEval`.
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi",
    target_feature = "gfni"
))]
#[inline]
pub(crate) fn pack28_basis_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("LVM6_PACK28_BASIS").is_none_or(|v| v != "0"))
}

/// `2.0 KiB` (`32` ZMMs, `6.25%` of Zen-4 L1d) GFNI `128x128` binary linear map `F_{2^128} -> F_{2^128}`.
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi",
    target_feature = "gfni"
))]
#[repr(C, align(64))]
#[derive(Clone)]
pub(crate) struct GfniMat128 {
    lo: [[u64; 8]; 16],
    hi: [[u64; 8]; 16],
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi",
    target_feature = "gfni"
))]
impl GfniMat128 {
    /// Build the `16 x 16` block matrix of `8x8` GFNI bit-matrices from the `128` basis images `images[0..128]`.
    fn from_images(images: &[[u64; 2]; 128]) -> Self {
        // As in RowMaps::new, one transpose forms eight binary 8-by-8
        // matrices. GFNI reads row zero from the high byte of each word.
        let panel = |c: usize, limb: usize| {
            let input = std::array::from_fn::<_, 8, _>(|i| images[8 * c + i][limb].to_le_bytes());
            let mut out = [0u8; 64];
            primitives::bits::bit_transpose_64bytes(input.as_flattened().try_into().unwrap(), &mut out);
            let bytes: &[[u8; 8]; 8] = out.as_chunks::<8>().0.try_into().unwrap();
            bytes.map(u64::from_be_bytes)
        };
        let lo = std::array::from_fn(|c| panel(c, 0));
        let hi = std::array::from_fn(|c| panel(c, 1));
        Self { lo, hi }
    }

    #[inline(always)]
    fn apply_1(&self, a: [u64; 2]) -> [u64; 2] {
        use core::arch::x86_64::*;
        let mut bytes = [0u8; 16];
        bytes[..8].copy_from_slice(&a[0].to_le_bytes());
        bytes[8..].copy_from_slice(&a[1].to_le_bytes());
        // SAFETY: AVX-512F/BW/VBMI + GFNI enabled at compile time; `lo`/`hi` are 64B-aligned.
        unsafe {
            let mut acc_lo = _mm512_setzero_si512();
            let mut acc_hi = _mm512_setzero_si512();
            for c in (0..16).step_by(2) {
                let x0 = _mm512_set1_epi8(bytes[c] as i8);
                let x1 = _mm512_set1_epi8(bytes[c + 1] as i8);
                let ml0 = _mm512_load_si512(self.lo[c].as_ptr().cast());
                let ml1 = _mm512_load_si512(self.lo[c + 1].as_ptr().cast());
                let mh0 = _mm512_load_si512(self.hi[c].as_ptr().cast());
                let mh1 = _mm512_load_si512(self.hi[c + 1].as_ptr().cast());
                let pl0 = _mm512_gf2p8affine_epi64_epi8::<0>(x0, ml0);
                let pl1 = _mm512_gf2p8affine_epi64_epi8::<0>(x1, ml1);
                let ph0 = _mm512_gf2p8affine_epi64_epi8::<0>(x0, mh0);
                let ph1 = _mm512_gf2p8affine_epi64_epi8::<0>(x1, mh1);
                acc_lo = _mm512_ternarylogic_epi64::<0x96>(acc_lo, pl0, pl1);
                acc_hi = _mm512_ternarylogic_epi64::<0x96>(acc_hi, ph0, ph1);
            }
            let r0 = _mm_cvtsi128_si64(_mm512_cvtepi64_epi8(acc_lo)) as u64;
            let r1 = _mm_cvtsi128_si64(_mm512_cvtepi64_epi8(acc_hi)) as u64;
            [r0, r1]
        }
    }

    #[inline(always)]
    fn apply_8(&self, a: &[[u64; 2]; 8]) -> [[u64; 2]; 8] {
        use core::arch::x86_64::*;
        const T8X8: [u8; 64] = {
            let mut idx = [0u8; 64];
            let mut c = 0;
            while c < 8 {
                let mut e = 0;
                while e < 8 {
                    idx[8 * c + e] = (8 * e + c) as u8;
                    e += 1;
                }
                c += 1;
            }
            idx
        };
        let lo_in: [u64; 8] = std::array::from_fn(|e| a[e][0]);
        let hi_in: [u64; 8] = std::array::from_fn(|e| a[e][1]);
        // SAFETY: AVX-512F/BW/VBMI + GFNI enabled at compile time; `lo`/`hi` are 64B-aligned.
        unsafe {
            let perm = _mm512_loadu_si512(T8X8.as_ptr().cast());
            let mut cols = [0u64; 16];
            let t_lo = _mm512_permutexvar_epi8(perm, _mm512_loadu_si512(lo_in.as_ptr().cast()));
            let t_hi = _mm512_permutexvar_epi8(perm, _mm512_loadu_si512(hi_in.as_ptr().cast()));
            _mm512_storeu_si512(cols.as_mut_ptr().cast(), t_lo);
            _mm512_storeu_si512(cols.as_mut_ptr().add(8).cast(), t_hi);

            let mut acc_lo = _mm512_setzero_si512();
            let mut acc_hi = _mm512_setzero_si512();
            for c in (0..16).step_by(2) {
                let x0 = _mm512_set1_epi64(cols[c] as i64);
                let x1 = _mm512_set1_epi64(cols[c + 1] as i64);
                let ml0 = _mm512_load_si512(self.lo[c].as_ptr().cast());
                let ml1 = _mm512_load_si512(self.lo[c + 1].as_ptr().cast());
                let mh0 = _mm512_load_si512(self.hi[c].as_ptr().cast());
                let mh1 = _mm512_load_si512(self.hi[c + 1].as_ptr().cast());
                let pl0 = _mm512_gf2p8affine_epi64_epi8::<0>(x0, ml0);
                let pl1 = _mm512_gf2p8affine_epi64_epi8::<0>(x1, ml1);
                let ph0 = _mm512_gf2p8affine_epi64_epi8::<0>(x0, mh0);
                let ph1 = _mm512_gf2p8affine_epi64_epi8::<0>(x1, mh1);
                acc_lo = _mm512_ternarylogic_epi64::<0x96>(acc_lo, pl0, pl1);
                acc_hi = _mm512_ternarylogic_epi64::<0x96>(acc_hi, ph0, ph1);
            }
            let out_lo_v = _mm512_permutexvar_epi8(perm, acc_lo);
            let out_hi_v = _mm512_permutexvar_epi8(perm, acc_hi);
            let mut out_lo = [0u64; 8];
            let mut out_hi = [0u64; 8];
            _mm512_storeu_si512(out_lo.as_mut_ptr().cast(), out_lo_v);
            _mm512_storeu_si512(out_hi.as_mut_ptr().cast(), out_hi_v);
            std::array::from_fn(|e| [out_lo[e], out_hi[e]])
        }
    }
}

fn xor2(a: &mut [u64; 2], b: &[u64; 2]) {
    for (x, y) in a.iter_mut().zip(b) {
        *x ^= y;
    }
}

/// The map from a field element to its coefficients on `1, s, ..., s^127`.
pub struct PowerBasis {
    tables: Vec<[[u64; 2]; 256]>,
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "avx512bw",
        target_feature = "avx512vbmi",
        target_feature = "gfni"
    ))]
    gfni: Option<Box<GfniMat128>>,
}

/// Both directions use this same list. Each doubling fills the next
/// contiguous group using the already available power at its start.
pub(crate) fn series(s: F128) -> [F128; 129] {
    let mut out = [F128::ZERO; 129];
    out[0] = F128::ONE;
    out[1] = s;
    for j in 0..7 {
        let n = 1usize << j;
        let t = out[n];
        for k in 1..=n {
            out[n + k] = out[k] * t;
        }
    }
    out
}

impl PowerBasis {
    /// `None` when `s` lies in a proper subfield, where its powers do not span the field.
    pub fn new(s: F128) -> Option<Self> {
        Self::from_powers(&series(s))
    }

    pub(crate) fn from_powers(powers: &[F128; 129]) -> Option<Self> {
        // Keep corresponding words consecutive across columns. Eliminate
        // the pivot with the same vector loop, then restore its saved value.
        let mut lo = [0u64; 128];
        let mut hi = [0u64; 128];
        let mut left = [0u64; 128];
        let mut right = [0u64; 128];
        for b in 0..128 {
            [lo[b], hi[b]] = powers[b].to_limbs();
            if b < 64 {
                left[b] = 1 << b;
            } else {
                right[b] = 1 << (b - 64);
            }
        }
        for r in 0..64 {
            let p = (r..128).find(|&b| lo[b] >> r & 1 == 1)?;
            lo.swap(p, r);
            hi.swap(p, r);
            left.swap(p, r);
            right.swap(p, r);
            let pivot = (lo[r], hi[r], left[r], right[r]);
            for i in 0..128 {
                let m = 0u64.wrapping_sub((lo[i] >> r) & 1);
                lo[i] ^= m & pivot.0;
                hi[i] ^= m & pivot.1;
                left[i] ^= m & pivot.2;
                right[i] ^= m & pivot.3;
            }
            (lo[r], hi[r], left[r], right[r]) = pivot;
        }
        // The low word of the remaining pivots is already zero.
        for r in 64..128 {
            let p = (r..128).find(|&b| hi[b] >> (r - 64) & 1 == 1)?;
            hi.swap(p, r);
            left.swap(p, r);
            right.swap(p, r);
            let pivot = (hi[r], left[r], right[r]);
            for i in 0..128 {
                let m = 0u64.wrapping_sub((hi[i] >> (r - 64)) & 1);
                hi[i] ^= m & pivot.0;
                left[i] ^= m & pivot.1;
                right[i] ^= m & pivot.2;
            }
            (hi[r], left[r], right[r]) = pivot;
        }
        let images: [[u64; 2]; 128] = std::array::from_fn(|i| [left[i], right[i]]);
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "avx512bw",
            target_feature = "avx512vbmi",
            target_feature = "gfni"
        ))]
        if pack28_basis_enabled() {
            return Some(Self {
                tables: Vec::new(),
                gfni: Some(Box::new(GfniMat128::from_images(&images))),
            });
        }
        let tables = (0..16)
            .map(|k| {
                let mut t = [[0u64; 2]; 256];
                for byte in 1..256usize {
                    let low = byte.trailing_zeros() as usize;
                    t[byte] = t[byte & (byte - 1)];
                    xor2(&mut t[byte], &images[8 * k + low]);
                }
                t
            })
            .collect();
        Some(Self {
            tables,
            #[cfg(all(
                target_arch = "x86_64",
                target_feature = "avx512f",
                target_feature = "avx512bw",
                target_feature = "avx512vbmi",
                target_feature = "gfni"
            ))]
            gfni: None,
        })
    }

    #[inline]
    pub fn to_poly(&self, a: F128) -> [u64; 2] {
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "avx512bw",
            target_feature = "avx512vbmi",
            target_feature = "gfni"
        ))]
        if let Some(ref m) = self.gfni {
            return m.apply_1(a.to_limbs());
        }
        let a = a.to_limbs();
        let mut p = [0u64; 2];
        for (k, table) in self.tables.iter().enumerate() {
            xor2(&mut p, &table[(a[k / 8] >> (8 * (k % 8))) as usize & 0xff]);
        }
        p
    }

    #[inline]
    pub fn to_poly_8(&self, a: &[F128; 8]) -> [[u64; 2]; 8] {
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "avx512bw",
            target_feature = "avx512vbmi",
            target_feature = "gfni"
        ))]
        if let Some(ref m) = self.gfni {
            let limbs = std::array::from_fn(|i| a[i].to_limbs());
            return m.apply_8(&limbs);
        }
        std::array::from_fn(|i| self.to_poly(a[i]))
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
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "avx512bw",
        target_feature = "avx512vbmi",
        target_feature = "gfni"
    ))]
    gfni: Option<(Box<GfniMat128>, F128, usize)>,
}

impl PolyEval {
    pub(crate) fn from_powers(pws: &[F128], n_bytes: usize) -> Self {
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "avx512bw",
            target_feature = "avx512vbmi",
            target_feature = "gfni"
        ))]
        if pack28_basis_enabled() && (n_bytes == 16 || n_bytes == 48) {
            let images: [[u64; 2]; 128] = std::array::from_fn(|i| pws[i].to_limbs());
            return Self {
                tables: Vec::new(),
                gfni: Some((Box::new(GfniMat128::from_images(&images)), pws[128], n_bytes)),
            };
        }
        Self {
            tables: pws[..8 * n_bytes].as_chunks::<8>().0.iter().map(byte_sums).collect(),
            #[cfg(all(
                target_arch = "x86_64",
                target_feature = "avx512f",
                target_feature = "avx512bw",
                target_feature = "avx512vbmi",
                target_feature = "gfni"
            ))]
            gfni: None,
        }
    }

    pub fn new(s: F128, n_bytes: usize) -> Self {
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "avx512bw",
            target_feature = "avx512vbmi",
            target_feature = "gfni"
        ))]
        if pack28_basis_enabled() && matches!(n_bytes, 16 | 48) {
            return Self::from_powers(&series(s), n_bytes);
        }
        Self::from_powers(&powers(s, 8 * n_bytes), n_bytes)
    }

    #[inline]
    pub fn eval(&self, words: &[u64]) -> F128 {
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "avx512bw",
            target_feature = "avx512vbmi",
            target_feature = "gfni"
        ))]
        if let Some((ref m, s128, n_bytes)) = self.gfni {
            if n_bytes == 16 {
                let r = m.apply_1([words[0], words[1]]);
                return F128::new(r[0], r[1]);
            }
            // 3-chunk Horner `eval48`: `e0 + s^128 * (e1 + s^128 * e2)`.
            let r2 = m.apply_1([words[4], words[5]]);
            let r1 = m.apply_1([words[2], words[3]]);
            let r0 = m.apply_1([words[0], words[1]]);
            let e2 = F128::new(r2[0], r2[1]);
            let e1 = F128::new(r1[0], r1[1]);
            let e0 = F128::new(r0[0], r0[1]);
            return e0 + s128 * (e1 + s128 * e2);
        }
        let mut acc = F128::ZERO;
        for (k, table) in self.tables.iter().enumerate() {
            acc += table[(words[k / 8] >> (8 * (k % 8))) as usize & 0xff];
        }
        acc
    }

    #[inline]
    pub fn eval_8(&self, elems: &[[u64; 2]; 8]) -> [F128; 8] {
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "avx512bw",
            target_feature = "avx512vbmi",
            target_feature = "gfni"
        ))]
        if let Some((ref m, _, 16)) = self.gfni {
            let out = m.apply_8(elems);
            return std::array::from_fn(|i| F128::new(out[i][0], out[i][1]));
        }
        std::array::from_fn(|i| self.eval(&elems[i]))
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
