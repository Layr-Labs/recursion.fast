//! Adapted from minimalsm's rf-l85 (recursion.fast PR 308).
//! Batch scaling and four-row scale reuse are local changes.
//! An affine coordinate system for folding complete five-lane chi cycles.
//! In a cycle write F(x) = sum_i w[i-1] x[i] x[i+1] + c[i] x[i].
//! Put y[i] = a[i] x[i], with a[i] a[i+1] = w[i-1]. Then with
//! (u,v,r,s,t) = (y1+y3,y2+y0,y3+y0,y4+y0,y0) the quadratic part
//! is uv + rs + t². Translating the first four coordinates absorbs the
//! corresponding linear terms. The two products, t² and one linear term
//! suffice for F. Differences need just the products and t².
//!
//! A fold's coefficients sum to one, so the translated rows can be
//! folded directly. Only the final row needs the inverse change of basis.

#[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
use crate::clmul::{V, Vector};
use crate::power::{PowerField, get};
use primitives::field::{F128, gf2_64::mul_wide};
#[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq")))]
use simulated::V;
use verifier::keccak::BITS;

const N: usize = BITS / 5;
pub(super) const BATCH: usize = 8;
const _: () = assert!(N % BATCH == 0);
const ROW: usize = BITS * 2;
const ROW_Y_POS: usize = 320;
const ROW_Y: usize = 2 * ROW_Y_POS;
const STEP: usize = 2 * V::N;
type Pair = [V; 2];

// On v4 the product loop holds 24 accumulators in registers and reads
// each group of eight positions for all three Karatsuba limbs together.
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
core::arch::global_asm!(include_str!("cycle_products_x86.s"), options(att_syntax, raw));
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
unsafe extern "C" {
    fn rf_cycle_products(out: *mut u64, a: *const u64, b: *const u64, c: *const u64, d: *const u64);
}

pub(super) struct Plan {
    split: Vec<u64>,
    bias: Vec<u64>,
    inverse: Vec<[F128; 5]>,
    correction: [u64; 2],
}

// The square root is binary linear. Build its 16 byte tables once.
pub(super) fn sqrt(x: F128) -> F128 {
    static LOOKUP: std::sync::OnceLock<Vec<[F128; 256]>> = std::sync::OnceLock::new();
    let table = LOOKUP.get_or_init(|| {
        (0..16)
            .map(|i| {
                let mut row = [F128::ZERO; 256];
                for b in 0..8 {
                    let v = 1 << ((i % 8) * 8 + b);
                    let mut a = if i < 8 { F128::new(v, 0) } else { F128::new(0, v) };
                    for _ in 0..127 {
                        a = a.square();
                    }
                    for j in 0..1 << b {
                        row[j + (1 << b)] = row[j] + a;
                    }
                }
                row
            })
            .collect()
    });
    let w = x.to_limbs();
    (0..16)
        .map(|i| table[i][(w[i / 8] >> (8 * (i % 8))) as u8 as usize])
        .sum()
}

/// Evaluate 8 `F128` square roots at once using a 2.0 KiB L1d-resident `GfniMat128` on `v4`
/// (avoiding 128 scatter lookups across the 64 KiB `LOOKUP` table), falling back to [`sqrt`] elsewhere.
#[inline]
pub(super) fn sqrt_8(xs: &[F128; BATCH]) -> [F128; BATCH] {
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "avx512bw",
        target_feature = "avx512vbmi",
        target_feature = "gfni"
    ))]
    if crate::basis::pack28_basis_enabled() {
        static SQRT_MAT: std::sync::OnceLock<crate::basis::GfniMat128> = std::sync::OnceLock::new();
        let mat = SQRT_MAT.get_or_init(|| {
            let images: [[u64; 2]; 128] = std::array::from_fn(|bit| {
                let mut a = if bit < 64 { F128::new(1u64 << bit, 0) } else { F128::new(0, 1u64 << (bit - 64)) };
                for _ in 0..127 {
                    a = a.square();
                }
                a.to_limbs()
            });
            crate::basis::GfniMat128::from_images(&images)
        });
        let limbs: [[u64; 2]; BATCH] = std::array::from_fn(|k| xs[k].to_limbs());
        let out = mat.apply_8(&limbs);
        return std::array::from_fn(|k| F128::from_limbs(out[k]));
    }
    std::array::from_fn(|k| sqrt(xs[k]))
}

fn indices(j: usize) -> [usize; 5] {
    std::array::from_fn(|i| (5 * (j / 64) + i) * 64 + j % 64)
}

// Plan::new excludes zero weights. Write P = product(w), p[i] = w[i] w[i+2].
// Since p[i] p[i+1] = P / w[i-1], setting ia[i] = p[i] sqrt(1/P)
// gives ia[i] ia[i+1] = 1/w[i-1]. Thus a[i] = w[i-1] ia[i+1] is its
// reciprocal and solves the original scaling equations on the odd cycle.
pub(super) fn batch_scales(weights: &[[F128; 5]; BATCH]) -> [([F128; 5], [F128; 5]); BATCH] {
    let pairs: [[F128; 5]; BATCH] = std::array::from_fn(|j| {
        std::array::from_fn(|i| weights[j][i] * weights[j][(i + 2) % 5])
    });
    let products: [F128; BATCH] = std::array::from_fn(|j| pairs[j][0] * pairs[j][1] * weights[j][4]);
    // Montgomery's trick inverts all eight independent P with one inversion.
    let mut prefix = products;
    for j in 1..BATCH {
        prefix[j] = prefix[j - 1] * products[j];
    }
    let mut inv = prefix[BATCH - 1].inv();
    for j in (1..BATCH).rev() {
        prefix[j] = inv * prefix[j - 1];
        inv *= products[j];
    }
    prefix[0] = inv;
    let roots = sqrt_8(&prefix);
    std::array::from_fn(|j| {
        let r = roots[j];
        let ia = pairs[j].map(|x| x * r);
        let a = std::array::from_fn(|i| ia[(i + 1) % 5] * weights[j][(i + 4) % 5]);
        (a, ia)
    })
}

impl Plan {
    pub(super) fn empty() -> Self {
        Self {
            split: Vec::new(),
            bias: Vec::new(),
            inverse: Vec::new(),
            correction: [0; 2],
        }
    }

    pub(super) fn prepare(&mut self, field: &PowerField, weights: &[F128], kappa: F128) -> bool {
        if weights[..BITS].iter().any(|w| w.is_zero()) {
            return false;
        }
        assert_eq!(field.split(&[0, 1])[1], [0x87, 0]);
        self.split.resize(4 * BITS, 0);
        self.bias.resize(ROW, 0);
        self.inverse.resize(N, [F128::ZERO; 5]);
        let sp_ptr = parallel::SendPtr(self.split.as_mut_ptr());
        let bi_ptr = parallel::SendPtr(self.bias.as_mut_ptr());
        let inv_ptr = parallel::SendPtr(self.inverse.as_mut_ptr());
        let constant = parallel::map_reduce(
            N / BATCH,
            || F128::ZERO,
            |group| {
                let j0 = group * BATCH;
                let packed: [[F128; 5]; BATCH] = std::array::from_fn(|k| indices(j0 + k).map(|i| weights[i]));
                let scales = batch_scales(&packed);
                let mut bs = [[F128::ZERO; 5]; BATCH];
                let mut corr_sum = F128::ZERO;
                for k in 0..BATCH {
                    let (_, ia) = scales[k];
                    let w = packed[k];
                    // The original constant on x[i] is attached to weight i-2.
                    let d: [F128; 5] = std::array::from_fn(|i| kappa * (w[(i + 3) % 5] + w[i]) * ia[i]);
                    // Store U,R,V,S,T. Bias[4] multiplies T, it is not added to T.
                    let b = [d[2], d[4], d[1], d[3] + d[1], d.iter().sum()];
                    corr_sum += b[0] * b[2] + b[1] * b[3];
                    bs[k] = b;
                    // SAFETY: `j0 + k` is disjoint across `group in 0..N / BATCH`.
                    unsafe { *inv_ptr.add(j0 + k) = ia };
                }
                for i in 0..5 {
                    let a_i: [F128; BATCH] = std::array::from_fn(|k| scales[k].0[i]);
                    let b_i: [F128; BATCH] = std::array::from_fn(|k| bs[k][i]);
                    let ap = field.to_poly_8(&a_i);
                    let bp = field.to_poly_8(&b_i);
                    let col_off = i * N + j0;
                    for k in 0..BATCH {
                        let [s0, s1] = field.split(&ap[k]);
                        // SAFETY: `(i, group, k)` writes a unique slot in each plane of `split` and `bias`.
                        unsafe {
                            *sp_ptr.add(col_off + k) = s0[0];
                            *sp_ptr.add(BITS + col_off + k) = s0[1];
                            *sp_ptr.add(ROW + col_off + k) = s1[0];
                            *sp_ptr.add(ROW + BITS + col_off + k) = s1[1];
                            *bi_ptr.add(col_off + k) = bp[k][0];
                            *bi_ptr.add(BITS + col_off + k) = bp[k][1];
                        }
                    }
                }
                corr_sum
            },
            |x, y| x + y,
        );
        self.correction = field.to_poly(constant);
        true
    }

    #[allow(dead_code)]
    pub(super) fn new(field: &PowerField, weights: &[F128], kappa: F128) -> Option<Self> {
        let mut p = Self::empty();
        p.prepare(field, weights, kappa).then_some(p)
    }

    // Each scale matrix serves all four rows. Retain T across phases
    // but consume Y3 immediately, while its two dependent sums are live.
    #[inline(never)]
    pub(super) fn encode(&self, src: &[u64], dst: &mut [u64]) {
        assert_eq!(src.len(), 4 * ROW);
        assert_eq!(dst.len(), 4 * ROW);
        for j in (0..N).step_by(STEP) {
            let idx = indices(j);
            // SAFETY: STEP divides 64 and N. The five input lanes and
            // five output slabs have disjoint STEP-wide slices per row.
            unsafe {
                let matrix = |i: usize| -> [V; 4] {
                    // Load each scale at the point of use. Keeping all 20
                    // scale vectors live alongside T would force spills.
                    let p = core::hint::black_box(self.split.as_ptr());
                    std::array::from_fn(|k| V::load(p.add(k * BITS + i * N + j)))
                };
                let scaled = |h: usize, i: usize, m: [V; 4]| {
                    scale(read(src.as_ptr().add(h * ROW), idx[i]), m)
                };
                let bias = |i: usize| read(self.bias.as_ptr(), i * N + j);
                let out = dst.as_mut_ptr();
                let put = |h: usize, i: usize, value: Pair| {
                    let q = out.add(h * ROW + i * N + j);
                    V::store(q, value[0]);
                    V::store(q.add(BITS), value[1]);
                };
                let m0 = matrix(0);
                let t: [Pair; 4] = std::array::from_fn(|h| {
                    let y0 = scaled(h, 0, m0);
                    put(h, 4, y0);
                    y0
                });
                let (m3, m1) = (matrix(3), matrix(1));
                let (br, bu) = (bias(1), bias(0));
                for h in 0..4 {
                    let y3 = scaled(h, 3, m3);
                    put(h, 1, plus(plus(y3, t[h]), br));
                    put(h, 0, plus(plus(scaled(h, 1, m1), y3), bu));
                }
                for (i, slab) in [(2, 2), (4, 3)] {
                    let m = matrix(i);
                    let b = bias(slab);
                    for h in 0..4 {
                        put(h, slab, plus(plus(scaled(h, i, m), t[h]), b));
                    }
                }
            }
        }
    }

    /// Encode one Keccak `y`-row (`y in 0..5`, `64` cycles) from L1d-resident `src_y` (`4 * 640` `u64`s = `20.0 KiB`)
    /// directly into `dst` (`4 * ROW` `u64`s), eliminating the `102.4 KiB` heap-allocated `raw` buffer and L1d spill.
    #[inline(never)]
    pub(super) fn encode_y(&self, y: usize, src_y: &[u64], dst: &mut [u64]) {
        assert!(y < 5 && src_y.len() == 4 * ROW_Y && dst.len() == 4 * ROW);
        let j_base = 64 * y;
        for jl in (0..64).step_by(STEP) {
            let j = j_base + jl;
            // SAFETY: STEP divides 64; `src_y` holds 4 rows of `ROW_Y = 640` `u64`s (`320` lo + `320` hi),
            // and `dst` holds 4 rows of `ROW = 3200` `u64`s with disjoint `j = 64*y + jl` slices per `y`.
            unsafe {
                let matrix = |i: usize| -> [V; 4] {
                    let p = core::hint::black_box(self.split.as_ptr());
                    std::array::from_fn(|k| V::load(p.add(k * BITS + i * N + j)))
                };
                let scaled = |h: usize, i: usize, m: [V; 4]| {
                    let p = src_y.as_ptr().add(h * ROW_Y + 64 * i + jl);
                    scale([V::load(p), V::load(p.add(ROW_Y_POS))], m)
                };
                let bias = |i: usize| read(self.bias.as_ptr(), i * N + j);
                let out = dst.as_mut_ptr();
                let put = |h: usize, i: usize, value: Pair| {
                    let q = out.add(h * ROW + i * N + j);
                    V::store(q, value[0]);
                    V::store(q.add(BITS), value[1]);
                };
                let m0 = matrix(0);
                let t: [Pair; 4] = std::array::from_fn(|h| {
                    let y0 = scaled(h, 0, m0);
                    put(h, 4, y0);
                    y0
                });
                let (m3, m1) = (matrix(3), matrix(1));
                let (br, bu) = (bias(1), bias(0));
                for h in 0..4 {
                    let y3 = scaled(h, 3, m3);
                    put(h, 1, plus(plus(y3, t[h]), br));
                    put(h, 0, plus(plus(scaled(h, 1, m1), y3), bu));
                }
                for (i, slab) in [(2, 2), (4, 3)] {
                    let m = matrix(i);
                    let b = bias(slab);
                    for h in 0..4 {
                        put(h, slab, plus(plus(scaled(h, i, m), t[h]), b));
                    }
                }
            }
        }
    }

    pub(super) fn decode_into(&self, field: &PowerField, row: &[u64], out: &mut [F128]) {
        assert!(row.len() >= ROW && out.len() >= BITS);
        for group in 0..(N / BATCH) {
            let j0 = group * BATCH;
            let [u, r, v, s, t]: [[F128; BATCH]; 5] = std::array::from_fn(|i| {
                let base = i * N + j0;
                let elems: [[u64; 2]; BATCH] = std::array::from_fn(|k| {
                    let idx = base + k;
                    let mut val = get(row, BITS, idx);
                    if i != 4 {
                        val[0] ^= self.bias[idx];
                        val[1] ^= self.bias[BITS + idx];
                    }
                    val
                });
                field.to_field_8(&elems)
            });
            for k in 0..BATCH {
                let j = j0 + k;
                let (uk, rk, vk, sk, tk) = (u[k], r[k], v[k], s[k], t[k]);
                let y = [tk, uk + rk + tk, vk + tk, rk + tk, sk + tk];
                let inv = &self.inverse[j];
                for (i, dst_idx) in indices(j).into_iter().enumerate() {
                    out[dst_idx] = y[i] * inv[i];
                }
            }
        }
    }

    #[allow(dead_code)]
    pub(super) fn decode(&self, field: &PowerField, row: &[u64]) -> Vec<F128> {
        let mut out = vec![F128::ZERO; BITS];
        self.decode_into(field, row, &mut out);
        out
    }

    #[inline(never)]
    pub(super) fn sums(&self, rows: [&[u64]; 4]) -> [[u64; 4]; 8] {
        assert!(rows.iter().all(|r| r.len() >= ROW));
        let p = rows.map(|r| r.as_ptr());
        // SAFETY: 2*N complete positions in each factor slab, N in
        // the remainder slab. Each word plane has exactly BITS entries.
        unsafe {
            #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
            let mut acc = {
                const _: () = assert!(BITS == 1600 && N == 320 && STEP == 8 && size_of::<V>() == 64);
                // The kernel writes all 24 vectors in term-major order.
                // Every bit pattern is valid for V, and the inputs need no alignment.
                let mut out = core::mem::MaybeUninit::<[[V; 3]; 8]>::uninit();
                rf_cycle_products(out.as_mut_ptr().cast(), p[0], p[1], p[2], p[3]);
                out.assume_init()
            };
            #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq")))]
            let mut acc = {
                let mut acc = [[V::zero(); 3]; 8];
                for j in (0..2 * N).step_by(STEP) {
                    let a = p.map(|q| read(q, j));
                    let b = p.map(|q| read(q, 2 * N + j));
                    let aa = terms(a);
                    let bb = terms(b);
                    for i in 0..8 {
                        product(&mut acc[i], aa[i], bb[i]);
                    }
                }
                acc
            };
            // The linear term applies only to A, B, C (slots 0, 4, 2).
            // Accumulate them separately so the 24-vector result of the
            // product kernel is updated once, after the remainder slab.
            let (mut ga, mut gb, mut gc) = (acc[0], acc[4], acc[2]);
            let mut total = [[V::zero(); 2]; 4];
            for j in (4 * N..BITS).step_by(STEP) {
                let gamma = read(self.bias.as_ptr(), j);
                let t = p.map(|q| read(q, j));
                for i in 0..4 {
                    total[i] = plus(total[i], t[i]);
                }
                product(&mut ga, t[0], gamma);
                product(&mut gb, t[1], gamma);
                product(&mut gc, t[2], gamma);
            }
            acc[0] = ga;
            acc[4] = gb;
            acc[2] = gc;
            // Square the sum instead of summing squares. Do this after
            // horizontal reduction, before applying the quad's weight.
            let t = total.map(|v| {
                v.map(|x| {
                    let a = horizontal(x);
                    a as u64 ^ (a >> 64) as u64
                })
            });
            let [a, b, c, d] = t;
            let xor = |x: [u64; 2], y: [u64; 2]| [x[0] ^ y[0], x[1] ^ y[1]];
            let ac = xor(a, c);
            let bd = xor(b, d);
            let square = [a, xor(a, b), c, xor(c, d), b, ac, bd, xor(ac, bd)];
            let mut out = acc.map(finish);
            for (v, z) in out.iter_mut().zip(square) {
                for k in 0..2 {
                    let q = mul_wide(z[k], z[k]);
                    v[2 * k] ^= q as u64;
                    v[2 * k + 1] ^= (q >> 64) as u64;
                }
            }
            for i in [0, 2, 4] {
                out[i][0] ^= self.correction[0];
                out[i][1] ^= self.correction[1];
            }
            out
        }
    }
}

#[inline(always)]
unsafe fn read(p: *const u64, j: usize) -> Pair {
    unsafe { [V::load(p.add(j)), V::load(p.add(BITS + j))] }
}

#[inline(always)]
fn plus(a: Pair, b: Pair) -> Pair {
    [a[0].xor(b[0]), a[1].xor(b[1])]
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq")))]
#[inline(always)]
fn terms([a, b, c, d]: [Pair; 4]) -> [Pair; 8] {
    let ac = plus(a, c);
    let bd = plus(b, d);
    [a, plus(a, b), c, plus(c, d), b, ac, bd, plus(ac, bd)]
}

#[inline(always)]
fn scale([lo, hi]: Pair, [a, b, c, d]: [V; 4]) -> Pair {
    // A + X^64 B. Fold high(B) using X^128 = 0x87.
    let part = |a0: V, b0: V| {
        let v = a0.xor(b0.clmul::<1>(V::splat(0x87)));
        [v, b0.xor(v.high())]
    };
    let even = part(
        lo.clmul::<0>(a).xor(hi.clmul::<0>(c)),
        lo.clmul::<0>(b).xor(hi.clmul::<0>(d)),
    );
    let odd = part(
        lo.clmul::<17>(a).xor(hi.clmul::<17>(c)),
        lo.clmul::<17>(b).xor(hi.clmul::<17>(d)),
    );
    [even[0].unpacklo(odd[0]), even[1].unpacklo(odd[1])]
}

#[inline(always)]
fn product(acc: &mut [V; 3], a: Pair, b: Pair) {
    let x = [a[0], a[0].xor(a[1]), a[1]];
    let y = [b[0], b[0].xor(b[1]), b[1]];
    for i in 0..3 {
        acc[i] = acc[i].xor3(x[i].clmul::<0>(y[i]), x[i].clmul::<17>(y[i]));
    }
}

// Keep the XOR across the four polynomial lanes in SIMD registers.
#[inline(always)]
fn horizontal(x: V) -> u128 {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
    {
        use core::arch::x86_64::*;
        // SAFETY: the selected target has AVX-512F and AVX2. All
        // bit patterns are valid for both 128-bit types.
        unsafe {
            let a = _mm256_xor_si256(_mm512_castsi512_si256(x), _mm512_extracti64x4_epi64::<1>(x));
            let b = _mm_xor_si128(_mm256_castsi256_si128(a), _mm256_extracti128_si256::<1>(a));
            core::mem::transmute::<__m128i, u128>(b)
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq")))]
    {
        x.sum()
    }
}

#[inline(always)]
fn finish([l, m, h]: [V; 3]) -> [u64; 4] {
    let [a, b, c] = [horizontal(l), horizontal(m.xor3(l, h)), horizontal(h)];
    [
        a as u64,
        (a >> 64) as u64 ^ b as u64,
        (b >> 64) as u64 ^ c as u64,
        (c >> 64) as u64,
    ]
}

// Exercise the same lane operations and memory layout on narrower test hosts.
#[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq")))]
mod simulated {
    use super::mul_wide;
    #[derive(Clone, Copy)]
    pub(super) struct V([u64; 8]);
    impl V {
        pub const N: usize = 4;
        pub unsafe fn load(p: *const u64) -> Self {
            Self(unsafe { p.cast::<[u64; 8]>().read_unaligned() })
        }
        pub unsafe fn store(p: *mut u64, x: Self) {
            unsafe { p.cast::<[u64; 8]>().write_unaligned(x.0) }
        }
        pub fn zero() -> Self {
            Self([0; 8])
        }
        pub fn splat(x: u64) -> Self {
            Self([x; 8])
        }
        pub fn xor(self, y: Self) -> Self {
            Self(std::array::from_fn(|i| self.0[i] ^ y.0[i]))
        }
        pub fn xor3(self, y: Self, z: Self) -> Self {
            self.xor(y).xor(z)
        }
        pub fn clmul<const IMM: i32>(self, y: Self) -> Self {
            let mut w = [0; 8];
            for i in (0..8).step_by(2) {
                let p = mul_wide(self.0[i + (IMM as usize & 1)], y.0[i + ((IMM as usize >> 4) & 1)]);
                w[i] = p as u64;
                w[i + 1] = (p >> 64) as u64;
            }
            Self(w)
        }
        pub fn high(self) -> Self {
            Self(std::array::from_fn(|i| if i % 2 == 0 { self.0[i + 1] } else { 0 }))
        }
        pub fn unpacklo(self, y: Self) -> Self {
            Self(std::array::from_fn(|i| if i % 2 == 0 { self.0[i] } else { y.0[i - 1] }))
        }
        pub fn sum(self) -> u128 {
            self.0
                .chunks_exact(2)
                .fold(0, |a, x| a ^ x[0] as u128 ^ ((x[1] as u128) << 64))
        }
    }
}
