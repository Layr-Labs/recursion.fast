//! Unpacked (`packBits = 0`, no RMFE) Keccak-f\[1600\] GKR prover for Shape B (`D = 3, S = 8`).
//!
//! Each layer eliminates the 47-scalar RMFE product polynomial and `s` challenge (`κ = 1`),
//! running `n_log + seg_log` normalized eq-mode rounds directly over the bit-sliced states:
//! - Pass 1 (rounds `0..4`): bit-sliced `k = 4` SVO (`3^4 = 81` ternary points) folded with [`BitFold`].
//! - Pass 2 (rounds `4..6`): streaming 16-bit byte-LUT materialization of 4-row quads into L2 cache
//!   (`one u64 word = one quad`) with `F128x8` / `Prod8` SIMD quad accumulation.
//! - Pass 3 (rounds `6..8`): 64-bit byte-LUT materialization of the `2^(y_vars - 6)`-row `F128x8`
//!   table (`52 MB` at `n_log = 14, S = 8`, reused across layers) + `Quad` accumulation.
//! - Pass 4 (rounds `8..y_vars`): repeated 4-to-1 (and final 2-to-1 if odd) `F128x8` quad folds.
//! - Local stage: 11 position sumcheck rounds with `κ = 1`, followed by `t[0..3]` and `β`.
//!
//! Input opening skips the 4 low-bit instance rounds and runs only the `slot_log` slot rounds
//! directly on all `1 << slot_log` committed slots folded at `claim.point[..n_log]`.

use primitives::bit_fold::{BLOCK as ROWS, BitFold};
use primitives::bits::bit_transpose_64bytes;
use primitives::field::{F64, F128, F128Unreduced, F128x8, Prod8, dot_base, dot_base4, dot_base8};
use primitives::hash::{RC, STATE_LANES};
use primitives::multilinear::{eq_table, interp, packed_eq, poly_eval};
use primitives::transcript::ProverState;
use verifier::keccak::{BITS, LANE_BITS, LOCAL_BITS, along, linear_transpose};

use crate::OutputClaim;
use crate::open::{Opening, Openings, WordOpening, le_bytes, prove_rounds};
use crate::protocol::{chi_weights, dot};
use crate::witness::{BLOCK_WORDS, LayerScratch, Shape, Witness, words};

const K_SVO: usize = 4;
const TERNARY_4: usize = 81;
/// Padded stride (`72` qwords = `576` B = 9 cache lines, coprime to 8 L1d sets) for `u_bits` in `svo4_sums`.
const U_STRIDE: usize = 72;
const VEC_ROW: usize = BITS / 8;
const LOCAL_CHUNK: usize = 64;
const CHUNK_VARS: usize = 8;

/// For each Keccak lane `l < 25`, the base `F128x8` vector indices of `along(64*l, 1)` and `along(64*l, 2)`.
const SHIFTED_VECS: [(usize, usize); STATE_LANES] = {
    let mut out = [(0usize, 0usize); STATE_LANES];
    let mut l = 0;
    while l < STATE_LANES {
        let base = 5 * (l / 5);
        let l1 = (l % 5 + 1) % 5 + base;
        let l2 = (l % 5 + 2) % 5 + base;
        out[l] = (8 * l1, 8 * l2);
        l += 1;
    }
    out
};

/// True iff ternary index `t ∈ 0..81` has no digit equal to `2` (`∞`).
const IS_BINARY_T: [bool; TERNARY_4] = {
    let mut out = [false; TERNARY_4];
    let mut t = 0;
    while t < TERNARY_4 {
        out[t] = (t % 3 != 2) && ((t / 3) % 3 != 2) && ((t / 9) % 3 != 2) && (t / 27 != 2);
        t += 1;
    }
    out
};

#[derive(Clone)]
struct UnpackedClaim {
    value: F128,
    /// `shape.n_log` instance coordinates followed by `shape.seg_log()` segment coordinates.
    point: Vec<F128>,
    weights: Vec<F128>,
}

struct Quad([F128; 6]);

impl Quad {
    fn at(&self, r: F128) -> (F128, F128) {
        let [f0, f1, q01, q02, q13, q0123] = self.0;
        let r2 = r.square();
        (
            f0 + r * (f0 + f1 + q01) + r2 * q01,
            q02 + r * (q02 + q13 + q0123) + r2 * q0123,
        )
    }
}

/// Reusable `F128x8` ping-pong table for `rounds 6..y_vars`.
struct UnpackedScratch {
    src: Vec<[F128x8; VEC_ROW]>,
    dst: Vec<[F128x8; VEC_ROW]>,
}

impl UnpackedScratch {
    fn new(shape: Shape) -> Self {
        let rows = 1usize << (shape.n_log + shape.seg_log() - 6);
        let dst_rows = (rows / 4).max(1);
        // SAFETY: `F128x8` is plain SIMD data; `build_table_and_quad_67` writes every row of `src`
        // before any read, and `fold4_and_sum` / the final fold write every read row of `dst`.
        let mut src = Vec::with_capacity(rows);
        let mut dst = Vec::with_capacity(dst_rows);
        unsafe {
            src.set_len(rows);
            dst.set_len(dst_rows);
        }
        Self { src, dst }
    }
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw")))]
#[inline(always)]
fn pack4(v: u64) -> u64 {
    (v | (v >> 15) | (v >> 30) | (v >> 45)) & 0xF
}

/// Expand one `u64` word (4 groups of 16 instances) into 81 4-bit ternary masks.
#[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw")))]
#[inline(always)]
fn expand_word_ternary4(w: u64) -> [u64; TERNARY_4] {
    const M0: u64 = 0x5555_5555_5555_5555;
    const M1: u64 = 0x1111_1111_1111_1111;
    const M2: u64 = 0x0101_0101_0101_0101;
    const M3: u64 = 0x0001_0001_0001_0001;

    let a0_0 = w & M0;
    let a0_1 = (w >> 1) & M0;
    let a0 = [a0_0, a0_1, a0_0 ^ a0_1];

    let mut a1 = [0u64; 9];
    for d0 in 0..3 {
        let x = a0[d0];
        let e = x & M1;
        let o = (x >> 2) & M1;
        a1[d0] = e;
        a1[d0 + 3] = o;
        a1[d0 + 6] = e ^ o;
    }

    let mut a2 = [0u64; 27];
    for idx in 0..9 {
        let x = a1[idx];
        let e = x & M2;
        let o = (x >> 4) & M2;
        a2[idx] = e;
        a2[idx + 9] = o;
        a2[idx + 18] = e ^ o;
    }

    let mut out = [0u64; TERNARY_4];
    for idx in 0..27 {
        let x = a2[idx];
        let e = x & M3;
        let o = (x >> 8) & M3;
        out[idx] = pack4(e);
        out[idx + 27] = pack4(o);
        out[idx + 54] = pack4(e ^ o);
    }
    out
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw"))]
#[inline]
unsafe fn expand_u64x16_ternary4_avx512(
    w0: &[u64; 8],
    w1: Option<&[u64; 8]>,
    dst: &mut [u64],
    z: usize,
) {
    use core::arch::x86_64::*;
    unsafe {
        let v0 = _mm512_loadu_si512(w0.as_ptr().cast());
        let v1 = match w1 {
            Some(w) => _mm512_loadu_si512(w.as_ptr().cast()),
            None => _mm512_setzero_si512(),
        };
        let m0 = _mm512_set1_epi16(0x5555u16 as i16);
        let m1 = _mm512_set1_epi16(0x1111u16 as i16);
        let m2 = _mm512_set1_epi16(0x0101u16 as i16);
        let b0 = _mm512_set1_epi16(0x0001u16 as i16);
        let b8 = _mm512_set1_epi16(0x0100u16 as i16);

        let a0_0 = (_mm512_and_si512(v0, m0), _mm512_and_si512(v1, m0));
        let a0_1 = (
            _mm512_and_si512(_mm512_srli_epi16::<1>(v0), m0),
            _mm512_and_si512(_mm512_srli_epi16::<1>(v1), m0),
        );
        let a0 = [
            a0_0,
            a0_1,
            (_mm512_xor_si512(a0_0.0, a0_1.0), _mm512_xor_si512(a0_0.1, a0_1.1)),
        ];

        let p = dst.as_mut_ptr().add(z);
        for (d0, &(x0, x1)) in a0.iter().enumerate() {
            let e1 = (_mm512_and_si512(x0, m1), _mm512_and_si512(x1, m1));
            let o1 = (
                _mm512_and_si512(_mm512_srli_epi16::<2>(x0), m1),
                _mm512_and_si512(_mm512_srli_epi16::<2>(x1), m1),
            );
            let a1 = [
                e1,
                o1,
                (_mm512_xor_si512(e1.0, o1.0), _mm512_xor_si512(e1.1, o1.1)),
            ];
            for (d1, &(y0, y1)) in a1.iter().enumerate() {
                let i1 = d0 + 3 * d1;
                let e2 = (_mm512_and_si512(y0, m2), _mm512_and_si512(y1, m2));
                let o2 = (
                    _mm512_and_si512(_mm512_srli_epi16::<4>(y0), m2),
                    _mm512_and_si512(_mm512_srli_epi16::<4>(y1), m2),
                );
                let a2 = [
                    e2,
                    o2,
                    (_mm512_xor_si512(e2.0, o2.0), _mm512_xor_si512(e2.1, o2.1)),
                ];
                for (d2, &(z0, z1)) in a2.iter().enumerate() {
                    let i2 = i1 + 9 * d2;
                    let le = _mm512_test_epi16_mask(z0, b0) as u64;
                    let he = _mm512_test_epi16_mask(z1, b0) as u64;
                    let lo = _mm512_test_epi16_mask(z0, b8) as u64;
                    let ho = _mm512_test_epi16_mask(z1, b8) as u64;
                    let me = le | (he << 32);
                    let mo = lo | (ho << 32);
                    *p.add(i2 * U_STRIDE) = me;
                    *p.add((i2 + 27) * U_STRIDE) = mo;
                    *p.add((i2 + 54) * U_STRIDE) = me ^ mo;
                }
            }
        }
    }
}

fn ternary(b: usize) -> usize {
    (0..K_SVO).fold(0, |acc, k| acc + (b >> k & 1) * 3usize.pow(k as u32))
}

fn bind(ps: &mut ProverState, coeffs: &[F128; 3], value: &mut F128, point: &mut Vec<F128>) -> F128 {
    ps.add_round_poly(coeffs, true);
    let challenge = ps.sample();
    *value = poly_eval(coeffs, challenge);
    point.push(challenge);
    challenge
}

fn round_coefficients(zero: F128, infinity: F128, value: F128, r: F128) -> [F128; 3] {
    let (c0, c2) = (zero, infinity);
    let c1 = (value + c0) * r.inv() + c2;
    [c0, c1, c2]
}

#[cfg(not(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi",
    target_feature = "gfni",
    target_feature = "vpclmulqdq"
)))]
fn build_byte_lut(weights: &[F128; 8]) -> [F128; 256] {
    let mut lut = [F128::ZERO; 256];
    for b in 1..256usize {
        let lsb = b.trailing_zeros() as usize;
        lut[b] = lut[b ^ (1 << lsb)] + weights[lsb];
    }
    lut
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi",
    target_feature = "gfni",
    target_feature = "vpclmulqdq"
))]
mod gfni_lut {
    use core::arch::x86_64::*;
    use primitives::field::{F128, F128x8};
    use super::{BLOCK_WORDS, VEC_ROW};

    #[repr(C, align(64))]
    pub struct PackedByteMats<const N: usize>(pub [[[u64; 8]; 2]; N]);

    impl<const N: usize> PackedByteMats<N> {
        pub fn new(eq: &[F128]) -> Self {
            assert!(eq.len() >= 8 * N);
            let bit = |img: usize, n: usize| ((eq[img].to_limbs()[n / 64] >> (n % 64)) & 1) as u8;
            let mats = std::array::from_fn(|t| {
                [
                    std::array::from_fn(|o| {
                        (0..8).fold(0u64, |m, k| {
                            let row = (0..8).fold(0u8, |r, c| r | (bit(8 * t + c, 8 * o + k) << c));
                            m | (u64::from(row) << (8 * (7 - k)))
                        })
                    }),
                    std::array::from_fn(|o| {
                        (0..8).fold(0u64, |m, k| {
                            let row = (0..8).fold(0u8, |r, c| r | (bit(8 * t + c, 64 + 8 * o + k) << c));
                            m | (u64::from(row) << (8 * (7 - k)))
                        })
                    }),
                ]
            });
            Self(mats)
        }
    }

    const fn make_idx_b(b: u8) -> [u8; 64] {
        let mut out = [0u8; 64];
        let mut i = 0;
        while i < 64 {
            out[i] = ((i & 7) as u8) * 8 + b;
            i += 1;
        }
        out
    }

    const fn make_idx_t() -> [u8; 64] {
        let mut out = [0u8; 64];
        let mut p = 0;
        while p < 8 {
            let mut o = 0;
            while o < 8 {
                out[p * 8 + o] = (o * 8 + p) as u8;
                o += 1;
            }
            p += 1;
        }
        out
    }

    const IDX_B: [[u8; 64]; 8] = [
        make_idx_b(0), make_idx_b(1), make_idx_b(2), make_idx_b(3),
        make_idx_b(4), make_idx_b(5), make_idx_b(6), make_idx_b(7),
    ];
    const IDX_T: [u8; 64] = make_idx_t();

    #[inline(always)]
    unsafe fn transpose8_at(p: *const u64) -> [__m512i; 8] {
        unsafe {
            let r0 = _mm512_loadu_si512(p.cast());
            let r1 = _mm512_loadu_si512(p.add(8).cast());
            let r2 = _mm512_loadu_si512(p.add(16).cast());
            let r3 = _mm512_loadu_si512(p.add(24).cast());
            let r4 = _mm512_loadu_si512(p.add(32).cast());
            let r5 = _mm512_loadu_si512(p.add(40).cast());
            let r6 = _mm512_loadu_si512(p.add(48).cast());
            let r7 = _mm512_loadu_si512(p.add(56).cast());
            let (a0, a1) = (_mm512_unpacklo_epi64(r0, r1), _mm512_unpackhi_epi64(r0, r1));
            let (a2, a3) = (_mm512_unpacklo_epi64(r2, r3), _mm512_unpackhi_epi64(r2, r3));
            let (a4, a5) = (_mm512_unpacklo_epi64(r4, r5), _mm512_unpackhi_epi64(r4, r5));
            let (a6, a7) = (_mm512_unpacklo_epi64(r6, r7), _mm512_unpackhi_epi64(r6, r7));
            let b0 = _mm512_shuffle_i64x2::<0x88>(a0, a2);
            let b1 = _mm512_shuffle_i64x2::<0x88>(a1, a3);
            let b2 = _mm512_shuffle_i64x2::<0xDD>(a0, a2);
            let b3 = _mm512_shuffle_i64x2::<0xDD>(a1, a3);
            let b4 = _mm512_shuffle_i64x2::<0x88>(a4, a6);
            let b5 = _mm512_shuffle_i64x2::<0x88>(a5, a7);
            let b6 = _mm512_shuffle_i64x2::<0xDD>(a4, a6);
            let b7 = _mm512_shuffle_i64x2::<0xDD>(a5, a7);
            [
                _mm512_shuffle_i64x2::<0x88>(b0, b4),
                _mm512_shuffle_i64x2::<0x88>(b1, b5),
                _mm512_shuffle_i64x2::<0x88>(b2, b6),
                _mm512_shuffle_i64x2::<0x88>(b3, b7),
                _mm512_shuffle_i64x2::<0xDD>(b0, b4),
                _mm512_shuffle_i64x2::<0xDD>(b1, b5),
                _mm512_shuffle_i64x2::<0xDD>(b2, b6),
                _mm512_shuffle_i64x2::<0xDD>(b3, b7),
            ]
        }
    }

    #[inline(never)]
    #[target_feature(enable = "avx512f", enable = "avx512bw")]
    pub unsafe fn transpose_block(blk: &[u64], dst: &mut [[__m512i; VEC_ROW]; BLOCK_WORDS]) {
        unsafe {
            let src = blk.as_ptr();
            for v in 0..VEC_ROW {
                let ww = transpose8_at(src.add(8 * BLOCK_WORDS * v));
                for wi in 0..BLOCK_WORDS {
                    *dst.get_unchecked_mut(wi).get_unchecked_mut(v) = ww[wi];
                }
            }
        }
    }

    #[inline(never)]
    #[target_feature(enable = "avx512f", enable = "avx512bw", enable = "avx512vbmi", enable = "gfni")]
    pub unsafe fn fill_quad45_transposed(
        mats: &PackedByteMats<2>,
        tw: &[__m512i; VEC_ROW],
        rows: &mut [[F128x8; VEC_ROW]],
    ) {
        unsafe {
            let idx_b: [__m512i; 8] = std::array::from_fn(|b| _mm512_loadu_si512(IDX_B[b].as_ptr().cast()));
            let idx_t = _mm512_loadu_si512(IDX_T.as_ptr().cast());
            let m0l = _mm512_load_si512(mats.0[0][0].as_ptr().cast());
            let m0h = _mm512_load_si512(mats.0[0][1].as_ptr().cast());
            let m1l = _mm512_load_si512(mats.0[1][0].as_ptr().cast());
            let m1h = _mm512_load_si512(mats.0[1][1].as_ptr().cast());
            let src = tw.as_ptr();
            let r0 = rows[0].as_mut_ptr();
            let r1 = rows[1].as_mut_ptr();
            let r2 = rows[2].as_mut_ptr();
            let r3 = rows[3].as_mut_ptr();
            for v in 0..VEC_ROW {
                let w = _mm512_loadu_si512(src.add(v).cast());
                let dsts = [r0.add(v), r1.add(v), r2.add(v), r3.add(v)];
                for (r, dst) in dsts.into_iter().enumerate() {
                    let xe = _mm512_permutexvar_epi8(idx_b[2 * r], w);
                    let xo = _mm512_permutexvar_epi8(idx_b[2 * r + 1], w);
                    let lo_acc = _mm512_xor_si512(
                        _mm512_gf2p8affine_epi64_epi8::<0>(xe, m0l),
                        _mm512_gf2p8affine_epi64_epi8::<0>(xo, m1l),
                    );
                    let hi_acc = _mm512_xor_si512(
                        _mm512_gf2p8affine_epi64_epi8::<0>(xe, m0h),
                        _mm512_gf2p8affine_epi64_epi8::<0>(xo, m1h),
                    );
                    let c0 = _mm512_permutexvar_epi8(idx_t, lo_acc);
                    let c1 = _mm512_permutexvar_epi8(idx_t, hi_acc);
                    *dst = F128x8::from_planes(
                        _mm512_unpacklo_epi64(c0, c1),
                        _mm512_unpackhi_epi64(c0, c1),
                    );
                }
            }
        }
    }

    #[inline(never)]
    #[target_feature(enable = "avx512f", enable = "avx512bw", enable = "avx512vbmi", enable = "gfni")]
    pub unsafe fn fill_block67(mats: &PackedByteMats<8>, blk: &[u64], out: &mut [[F128x8; VEC_ROW]]) {
        unsafe {
            let idx_t = _mm512_loadu_si512(IDX_T.as_ptr().cast());
            let src = blk.as_ptr();
            for v in 0..VEC_ROW {
                let ww = transpose8_at(src.add(8 * BLOCK_WORDS * v));
                for half in 0..2 {
                    let w0 = ww[4 * half];
                    let w1 = ww[4 * half + 1];
                    let w2 = ww[4 * half + 2];
                    let w3 = ww[4 * half + 3];
                    let (mut lo0, mut hi0, mut lo1, mut hi1, mut lo2, mut hi2, mut lo3, mut hi3);
                    {
                        let ib0 = _mm512_loadu_si512(IDX_B[0].as_ptr().cast());
                        let ib1 = _mm512_loadu_si512(IDX_B[1].as_ptr().cast());
                        let mle = _mm512_load_si512(mats.0[0][0].as_ptr().cast());
                        let mhe = _mm512_load_si512(mats.0[0][1].as_ptr().cast());
                        let mlo = _mm512_load_si512(mats.0[1][0].as_ptr().cast());
                        let mho = _mm512_load_si512(mats.0[1][1].as_ptr().cast());
                        macro_rules! first_bp {
                            ($w:expr) => {{
                                let xe = _mm512_permutexvar_epi8(ib0, $w);
                                let xo = _mm512_permutexvar_epi8(ib1, $w);
                                (
                                    _mm512_xor_si512(
                                        _mm512_gf2p8affine_epi64_epi8::<0>(xe, mle),
                                        _mm512_gf2p8affine_epi64_epi8::<0>(xo, mlo),
                                    ),
                                    _mm512_xor_si512(
                                        _mm512_gf2p8affine_epi64_epi8::<0>(xe, mhe),
                                        _mm512_gf2p8affine_epi64_epi8::<0>(xo, mho),
                                    ),
                                )
                            }};
                        }
                        (lo0, hi0) = first_bp!(w0);
                        (lo1, hi1) = first_bp!(w1);
                        (lo2, hi2) = first_bp!(w2);
                        (lo3, hi3) = first_bp!(w3);
                    }
                    for bp in 1..4 {
                        let te = 2 * bp;
                        let to = te + 1;
                        let ib0 = _mm512_loadu_si512(IDX_B[te].as_ptr().cast());
                        let ib1 = _mm512_loadu_si512(IDX_B[to].as_ptr().cast());
                        let mle = _mm512_load_si512(mats.0[te][0].as_ptr().cast());
                        let mhe = _mm512_load_si512(mats.0[te][1].as_ptr().cast());
                        let mlo = _mm512_load_si512(mats.0[to][0].as_ptr().cast());
                        let mho = _mm512_load_si512(mats.0[to][1].as_ptr().cast());
                        macro_rules! accum_bp {
                            ($w:expr, $lo:expr, $hi:expr) => {{
                                let xe = _mm512_permutexvar_epi8(ib0, $w);
                                let xo = _mm512_permutexvar_epi8(ib1, $w);
                                $lo = _mm512_ternarylogic_epi64::<0x96>(
                                    $lo,
                                    _mm512_gf2p8affine_epi64_epi8::<0>(xe, mle),
                                    _mm512_gf2p8affine_epi64_epi8::<0>(xo, mlo),
                                );
                                $hi = _mm512_ternarylogic_epi64::<0x96>(
                                    $hi,
                                    _mm512_gf2p8affine_epi64_epi8::<0>(xe, mhe),
                                    _mm512_gf2p8affine_epi64_epi8::<0>(xo, mho),
                                );
                            }};
                        }
                        accum_bp!(w0, lo0, hi0);
                        accum_bp!(w1, lo1, hi1);
                        accum_bp!(w2, lo2, hi2);
                        accum_bp!(w3, lo3, hi3);
                    }
                    macro_rules! store_w {
                        ($idx:expr, $lo:expr, $hi:expr) => {{
                            let c0 = _mm512_permutexvar_epi8(idx_t, $lo);
                            let c1 = _mm512_permutexvar_epi8(idx_t, $hi);
                            *out.get_unchecked_mut($idx).get_unchecked_mut(v) = F128x8::from_planes(
                                _mm512_unpacklo_epi64(c0, c1),
                                _mm512_unpackhi_epi64(c0, c1),
                            );
                        }};
                    }
                    store_w!(4 * half, lo0, hi0);
                    store_w!(4 * half + 1, lo1, hi1);
                    store_w!(4 * half + 2, lo2, hi2);
                    store_w!(4 * half + 3, lo3, hi3);
                }
            }
        }
    }
}

fn pack_weights_vec(weights: &[F128]) -> ([F128x8; VEC_ROW], [F128x8; VEC_ROW]) {
    let mut w_vec = [F128x8::splat(F128::ZERO); VEC_ROW];
    let mut wc_vec = [F128x8::splat(F128::ZERO); VEC_ROW];
    for v in 0..VEC_ROW {
        let base = 8 * v;
        let w8: [F128; 8] = weights[base..][..8].try_into().unwrap();
        let wc8: [F128; 8] = std::array::from_fn(|k| w8[k] + weights[along(base + k, 2)]);
        w_vec[v] = F128x8::from_array(&w8);
        wc_vec[v] = F128x8::from_array(&wc8);
    }
    (w_vec, wc_vec)
}

/// Precomputed 5-cycle affine chi parameters in standard `F128x8` basis (`κ = 1`) for unpacked layers.
struct Cycle5Vec {
    d: [[[F128x8; 5]; 8]; 5],
    ea: [[F128x8; 8]; 5],
    eb: [[F128x8; 8]; 5],
    ec: [[F128x8; 8]; 5],
    ed: [[F128x8; 8]; 5],
    s_lin: [[F128x8; 8]; 5],
    const_sum: F128,
}

impl Cycle5Vec {
    fn new(w: &[F128]) -> Option<Self> {
        if w.len() < BITS || w[..BITS].iter().any(|x| x.is_zero()) {
            return None;
        }
        static SQRT_LUT: std::sync::OnceLock<Box<[[F128; 256]; 16]>> = std::sync::OnceLock::new();
        let lut = SQRT_LUT.get_or_init(|| {
            let mut basis = [F128::ZERO; 128];
            for bit in 0..128 {
                let x = if bit < 64 { F128::new(1u64 << bit, 0) } else { F128::new(0, 1u64 << (bit - 64)) };
                let mut t = x.frobenius();
                for _ in 0..63 {
                    t = t.square();
                }
                basis[bit] = t;
            }
            let mut tbl = Box::new([[F128::ZERO; 256]; 16]);
            for byte in 0..16 {
                for v in 1..256usize {
                    let b = v.trailing_zeros() as usize;
                    tbl[byte][v] = tbl[byte][v ^ (1 << b)] + basis[8 * byte + b];
                }
            }
            tbl
        });
        #[inline(always)]
        fn sqrt_f128(x: F128, lut: &[[F128; 256]; 16]) -> F128 {
            let b0 = x.c0.to_le_bytes();
            let b1 = x.c1.to_le_bytes();
            let mut acc = F128::ZERO;
            for i in 0..8 {
                acc += lut[i][b0[i] as usize];
                acc += lut[8 + i][b1[i] as usize];
            }
            acc
        }
        let slices: Vec<([F128x8; 5], [F128x8; 5], F128)> = parallel::map_collect(40, |idx| {
            let (r, s) = (idx / 8, idx % 8);
            let mut d_arr = [[F128::ZERO; 8]; 5];
            let mut ea_arr = [F128::ZERO; 8];
            let mut eb_arr = [F128::ZERO; 8];
            let mut ec_arr = [F128::ZERO; 8];
            let mut ed_arr = [F128::ZERO; 8];
            let mut sl_arr = [F128::ZERO; 8];
            let mut csum = F128::ZERO;
            for m in 0..8 {
                let z = 8 * s + m;
                let wx: [F128; 5] = std::array::from_fn(|x| w[64 * (5 * r + x) + z]);
                let cx: [F128; 5] = std::array::from_fn(|x| wx[x] + wx[(x + 2) % 5]);
                let prod5 = wx[0] * wx[1] * wx[2] * wx[3] * wx[4];
                let p_sqrt = sqrt_f128(prod5, lut);
                let vals = [wx[0], wx[1], wx[2], wx[3], wx[4], p_sqrt];
                let mut pref = [F128::ONE; 6];
                pref[0] = vals[0];
                for i in 1..6 {
                    pref[i] = pref[i - 1] * vals[i];
                }
                let mut inv_all = pref[5].inv();
                let mut invs = [F128::ZERO; 6];
                for i in (1..6).rev() {
                    invs[i] = inv_all * pref[i - 1];
                    inv_all *= vals[i];
                }
                invs[0] = inv_all;
                let inv_p = invs[5];
                let mut g = [F128::ZERO; 5];
                for x in 0..5 {
                    let dx = p_sqrt * invs[x] * invs[(x + 2) % 5];
                    let inv_dx = wx[x] * wx[(x + 2) % 5] * inv_p;
                    g[x] = cx[(x + 3) % 5] * inv_dx;
                    d_arr[x][m] = dx;
                }
                let ea = g[2];
                let eb = g[1];
                let ec = g[4];
                let ed = g[1] + g[3];
                let s_lin = g[0] + g[1] + g[2] + g[3] + g[4];
                csum += ea * eb + ec * ed;
                ea_arr[m] = ea;
                eb_arr[m] = eb;
                ec_arr[m] = ec;
                ed_arr[m] = ed;
                sl_arr[m] = s_lin;
            }
            (
                std::array::from_fn(|x| F128x8::from_array(&d_arr[x])),
                [
                    F128x8::from_array(&ea_arr),
                    F128x8::from_array(&eb_arr),
                    F128x8::from_array(&ec_arr),
                    F128x8::from_array(&ed_arr),
                    F128x8::from_array(&sl_arr),
                ],
                csum,
            )
        });
        let z = F128x8::splat(F128::ZERO);
        let mut d = [[[z; 5]; 8]; 5];
        let mut ea = [[z; 8]; 5];
        let mut eb = [[z; 8]; 5];
        let mut ec = [[z; 8]; 5];
        let mut ed = [[z; 8]; 5];
        let mut s_lin = [[z; 8]; 5];
        let mut const_sum = F128::ZERO;
        for (idx, (dv, lv, cs)) in slices.into_iter().enumerate() {
            let (r, s) = (idx / 8, idx % 8);
            d[r][s] = dv;
            ea[r][s] = lv[0];
            eb[r][s] = lv[1];
            ec[r][s] = lv[2];
            ed[r][s] = lv[3];
            s_lin[r][s] = lv[4];
            const_sum += cs;
        }
        Some(Self { d, ea, eb, ec, ed, s_lin, const_sum })
    }
}

/// 5-cycle affine chi quad evaluation in standard `F128x8` basis (`κ = 1`):
/// cuts `Prod8` products from 40 to 19 per 5-cycle and collapses all `y0^2` terms into 4 scalar squares at the end.
#[inline(never)]
fn quad_sums_cycle5(c5: &Cycle5Vec, rows: [&[F128x8; VEC_ROW]; 4]) -> [F128; 8] {
    let [r0, r1, r2, r3] = rows;
    let mut a_f0 = Prod8::ZERO;
    let mut a_q01 = Prod8::ZERO;
    let mut a_f2 = Prod8::ZERO;
    let mut a_q23 = Prod8::ZERO;
    let mut a_f1 = Prod8::ZERO;
    let mut a_q02 = Prod8::ZERO;
    let mut a_q13 = Prod8::ZERO;
    let mut a_q0123 = Prod8::ZERO;
    let z = F128x8::splat(F128::ZERO);
    let mut sum_y0 = [z; 4];
    // Per `s in 0..8`: [u0..u3, v0..v3, rr0..rr3, ss0..ss3] = 16 F128x8 (2 KiB/s -> 16 KiB L1-resident tile).
    // Every entry is written in the first `s` loop of each `r` before the second loop reads it, so the
    // tile needs no zeroing (it was a 16 KiB memset per call).
    let mut tile = [const { core::mem::MaybeUninit::<[F128x8; 16]>::uninit() }; 8];
    for r in 0..5 {
        let base_l = 5 * r;
        let v0 = 8 * base_l;
        let v1 = v0 + 8;
        let v2 = v0 + 16;
        let v3 = v0 + 24;
        let v4 = v0 + 32;
        for s in 0..8 {
            let [d0, d1, d2, d3, d4] = c5.d[r][s];
            let y00 = d0 * r0[v0 + s];
            let y01 = d1 * r0[v1 + s];
            let y02 = d2 * r0[v2 + s];
            let y03 = d3 * r0[v3 + s];
            let y04 = d4 * r0[v4 + s];

            let y10 = d0 * r1[v0 + s];
            let y11 = d1 * r1[v1 + s];
            let y12 = d2 * r1[v2 + s];
            let y13 = d3 * r1[v3 + s];
            let y14 = d4 * r1[v4 + s];

            let y20 = d0 * r2[v0 + s];
            let y21 = d1 * r2[v1 + s];
            let y22 = d2 * r2[v2 + s];
            let y23 = d3 * r2[v3 + s];
            let y24 = d4 * r2[v4 + s];

            let y30 = d0 * r3[v0 + s];
            let y31 = d1 * r3[v1 + s];
            let y32 = d2 * r3[v2 + s];
            let y33 = d3 * r3[v3 + s];
            let y34 = d4 * r3[v4 + s];

            sum_y0[0] = sum_y0[0] + y00;
            sum_y0[1] = sum_y0[1] + y10;
            sum_y0[2] = sum_y0[2] + y20;
            sum_y0[3] = sum_y0[3] + y30;

            let sl = c5.s_lin[r][s];
            a_f0 ^= sl.mul_unreduced(y00);
            a_f1 ^= sl.mul_unreduced(y10);
            a_f2 ^= sl.mul_unreduced(y20);

            let (u0, u1, u2, u3) = (y01 + y03, y11 + y13, y21 + y23, y31 + y33);
            let (vv0, vv1, vv2, vv3) = (y02 + y00, y12 + y10, y22 + y20, y32 + y30);
            let (rr0, rr1, rr2, rr3) = (y03 + y00, y13 + y10, y23 + y20, y33 + y30);
            let (ss0, ss1, ss2, ss3) = (y04 + y00, y14 + y10, y24 + y20, y34 + y30);

            let (ea, eb, ec, ed) = (c5.ea[r][s], c5.eb[r][s], c5.ec[r][s], c5.ed[r][s]);
            a_f0 ^= (u0 + ea).mul_unreduced(vv0 + eb) ^ (rr0 + ec).mul_unreduced(ss0 + ed);
            a_q01 ^= (u0 + u1).mul_unreduced(vv0 + vv1) ^ (rr0 + rr1).mul_unreduced(ss0 + ss1);
            a_f2 ^= (u2 + ea).mul_unreduced(vv2 + eb) ^ (rr2 + ec).mul_unreduced(ss2 + ed);
            a_q23 ^= (u2 + u3).mul_unreduced(vv2 + vv3) ^ (rr2 + rr3).mul_unreduced(ss2 + ss3);

            tile[s].write([u0, u1, u2, u3, vv0, vv1, vv2, vv3, rr0, rr1, rr2, rr3, ss0, ss1, ss2, ss3]);
        }
        for s in 0..8 {
            // SAFETY: `tile[s]` was written for this `r` in the loop above.
            let [u0, u1, u2, u3, vv0, vv1, vv2, vv3, rr0, rr1, rr2, rr3, ss0, ss1, ss2, ss3] = unsafe { tile[s].assume_init() };
            let (ea, eb, ec, ed) = (c5.ea[r][s], c5.eb[r][s], c5.ec[r][s], c5.ed[r][s]);
            let (u02, u13) = (u0 + u2, u1 + u3);
            let (v02, v13) = (vv0 + vv2, vv1 + vv3);
            let (r02, r13) = (rr0 + rr2, rr1 + rr3);
            let (s02, s13) = (ss0 + ss2, ss1 + ss3);
            a_f1 ^= (u1 + ea).mul_unreduced(vv1 + eb) ^ (rr1 + ec).mul_unreduced(ss1 + ed);
            a_q02 ^= u02.mul_unreduced(v02) ^ r02.mul_unreduced(s02);
            a_q13 ^= u13.mul_unreduced(v13) ^ r13.mul_unreduced(s13);
            a_q0123 ^= (u02 + u13).mul_unreduced(v02 + v13) ^ (r02 + r13).mul_unreduced(s02 + s13);
        }
    }
    let sq: [F128; 4] = sum_y0.map(|v| v.to_array().into_iter().fold(F128::ZERO, |a, b| a + b).square());
    let cs = c5.const_sum;
    [
        a_f0.reduce() + sq[0] + cs,
        a_q01.reduce() + sq[0] + sq[1],
        a_f2.reduce() + sq[2] + cs,
        a_q23.reduce() + sq[2] + sq[3],
        a_f1.reduce() + sq[1] + cs,
        a_q02.reduce() + sq[0] + sq[2],
        a_q13.reduce() + sq[1] + sq[3],
        a_q0123.reduce() + sq[0] + sq[1] + sq[2] + sq[3],
    ]
}

#[inline(always)]
fn quad_sums_dispatch(
    c5: Option<&Cycle5Vec>,
    w_vec: &[F128x8; VEC_ROW],
    wc_vec: &[F128x8; VEC_ROW],
    rows: [&[F128x8; VEC_ROW]; 4],
) -> [F128; 8] {
    match c5 {
        Some(c) => quad_sums_cycle5(c, rows),
        None => quad_sums_vec(w_vec, wc_vec, rows),
    }
}

/// Evaluate the 8 quad sums `[f0, q01, f2, q23, f1, q02, q13, q0123]` over 4 `F128x8` rows.
/// Splits into two 4-accumulator sub-passes per 8-vector lane (caching `w * r[v1]` in a 4 KiB L1 tile)
/// so peak accumulator pressure is 16 ZMMs instead of 32 ZMMs (zero register spills on AVX-512).
#[inline(never)]
fn quad_sums_vec(
    w_vec: &[F128x8; VEC_ROW],
    wc_vec: &[F128x8; VEC_ROW],
    rows: [&[F128x8; VEC_ROW]; 4],
) -> [F128; 8] {
    let [r0, r1, r2, r3] = rows;
    let mut a_f0 = Prod8::ZERO;
    let mut a_q01 = Prod8::ZERO;
    let mut a_f2 = Prod8::ZERO;
    let mut a_q23 = Prod8::ZERO;
    let mut a_f1 = Prod8::ZERO;
    let mut a_q02 = Prod8::ZERO;
    let mut a_q13 = Prod8::ZERO;
    let mut a_q0123 = Prod8::ZERO;
    let mut wr_tile = [[F128x8::splat(F128::ZERO); 4]; 8];
    for (lane, &(v1_base, v2_base)) in SHIFTED_VECS.iter().enumerate() {
        let v0_base = 8 * lane;
        for s in 0..8 {
            let v = v0_base + s;
            let v1 = v1_base + s;
            let v2 = v2_base + s;
            let w = w_vec[v];
            let wc = wc_vec[v];
            let wr0 = w * r0[v1];
            let wr1 = w * r1[v1];
            let wr2 = w * r2[v1];
            let wr3 = w * r3[v1];
            wr_tile[s] = [wr0, wr1, wr2, wr3];
            let b0 = r0[v2];
            let b1 = r1[v2];
            let b2 = r2[v2];
            let b3 = r3[v2];
            a_f0 ^= (wc + wr0).mul_unreduced(b0);
            a_q01 ^= (wr0 + wr1).mul_unreduced(b0 + b1);
            a_f2 ^= (wc + wr2).mul_unreduced(b2);
            a_q23 ^= (wr2 + wr3).mul_unreduced(b2 + b3);
        }
        for s in 0..8 {
            let v = v0_base + s;
            let v2 = v2_base + s;
            let wc = wc_vec[v];
            let [wr0, wr1, wr2, wr3] = wr_tile[s];
            let b0 = r0[v2];
            let b1 = r1[v2];
            let b2 = r2[v2];
            let b3 = r3[v2];
            let wr02 = wr0 + wr2;
            let wr13 = wr1 + wr3;
            let b02 = b0 + b2;
            let b13 = b1 + b3;
            a_f1 ^= (wc + wr1).mul_unreduced(b1);
            a_q02 ^= wr02.mul_unreduced(b02);
            a_q13 ^= wr13.mul_unreduced(b13);
            a_q0123 ^= (wr02 + wr13).mul_unreduced(b02 + b13);
        }
    }
    [
        a_f0.reduce(),
        a_q01.reduce(),
        a_f2.reduce(),
        a_q23.reduce(),
        a_f1.reduce(),
        a_q02.reduce(),
        a_q13.reduce(),
        a_q0123.reduce(),
    ]
}

/// Evaluate `(f0, q01)` for a final pair of rows (when `y_vars - 6` is odd).
fn pair_sums_vec(
    w_vec: &[F128x8; VEC_ROW],
    wc_vec: &[F128x8; VEC_ROW],
    r0: &[F128x8; VEC_ROW],
    r1: &[F128x8; VEC_ROW],
) -> (F128, F128) {
    let mut a_f0 = Prod8::ZERO;
    let mut a_q01 = Prod8::ZERO;
    for (lane, &(v1_base, v2_base)) in SHIFTED_VECS.iter().enumerate() {
        let v0_base = 8 * lane;
        for s in 0..8 {
            let v = v0_base + s;
            let v1 = v1_base + s;
            let v2 = v2_base + s;
            let w = w_vec[v];
            let wc = wc_vec[v];
            let wr0 = w * r0[v1];
            let wr1 = w * r1[v1];
            let b0 = r0[v2];
            let b1 = r1[v2];
            a_f0 ^= (wc + wr0).mul_unreduced(b0);
            a_q01 ^= (wr0 + wr1).mul_unreduced(b0 + b1);
        }
    }
    (a_f0.reduce(), a_q01.reduce())
}

fn local_round_unpacked(tables: &[[F128; 4]]) -> [F128; 4] {
    let mut h = [F128::ZERO; 4];
    for pair in tables.as_chunks::<2>().0 {
        let [w, t0, t1, t2] = std::array::from_fn(|k| (pair[0][k], pair[0][k] + pair[1][k]));
        let u = (F128::ONE + t1.0, t1.1);
        let a = [
            t0.0 + u.0 * t2.0,
            t0.1 + u.0 * t2.1 + u.1 * t2.0,
            u.1 * t2.1,
        ];
        h[0] += w.0 * a[0];
        h[1] += w.0 * a[1] + w.1 * a[0];
        h[2] += w.0 * a[2] + w.1 * a[1];
        h[3] += w.1 * a[2];
    }
    h
}

/// Pass 1: bit-sliced `k = 4` SVO over the first 4 instance variables.
fn svo4_sums(
    witness: &Witness,
    rounds: &[usize],
    point: &[F128],
    w_vec: &[F128x8; VEC_ROW],
) -> Vec<F128> {
    let shape = witness.shape;
    let n_blocks = shape.n_blocks();
    let total_blks = shape.segments() * n_blocks;
    let n_chunks = total_blks.div_ceil(2);
    let y_vars = point.len();
    let (eq_lo, mut eq_hi) = if y_vars >= 10 {
        (eq_table(&point[4..10]), eq_table(&point[10..]))
    } else {
        let mut lo = eq_table(&point[4..9]);
        lo.resize(64, F128::ZERO);
        (lo, vec![F128::ONE])
    };
    // A chunk is two blocks. Only coalesce fully identical pairs.
    witness.merge_zero_weights(&mut eq_hi, -1);
    let fold = BitFold::new(&eq_lo);
    let sums = parallel::map_reduce_with_state(
        n_chunks,
        || (LayerScratch::default(), LayerScratch::default(), vec![0u64; 5 * TERNARY_4 * U_STRIDE]),
        || [F128Unreduced::ZERO; TERNARY_4],
        |(s0, s1, u_bits), acc, chunk| {
            let eq_chunk = eq_hi[chunk];
            if eq_chunk.is_zero() {
                return;
            }
            let g0 = 2 * chunk;
            let g1 = g0 + 1;
            let blk0 = witness.layer_in(rounds[g0 / n_blocks], g0 % n_blocks, s0);
            let blk1 = (g1 < total_blks).then(|| witness.layer_in(rounds[g1 / n_blocks], g1 % n_blocks, s1));

            let mut rows = [0u64; ROWS];
            for row_y in 0..5 {
                for x in 0..5 {
                    let lane = 5 * row_y + x;
                    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw"))]
                    {
                        let x_dst = &mut u_bits[x * TERNARY_4 * U_STRIDE..(x + 1) * TERNARY_4 * U_STRIDE];
                        for z in 0..64 {
                            let j = 64 * lane + z;
                            let w0 = words(blk0, j);
                            let w1 = blk1.map(|b1| words(b1, j));
                            unsafe { expand_u64x16_ternary4_avx512(w0, w1, x_dst, z) };
                        }
                    }
                    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw")))]
                    for z in 0..64 {
                        let j = 64 * lane + z;
                        let w0 = words(blk0, j);
                        let mut acc_t = [0u64; TERNARY_4];
                        for wi in 0..BLOCK_WORDS {
                            let nib = expand_word_ternary4(w0[wi]);
                            let sh = 4 * wi;
                            for t in 0..TERNARY_4 {
                                acc_t[t] |= nib[t] << sh;
                            }
                        }
                        if let Some(b1) = blk1 {
                            let w1 = words(b1, j);
                            for wi in 0..BLOCK_WORDS {
                                let nib = expand_word_ternary4(w1[wi]);
                                let sh = 32 + 4 * wi;
                                for t in 0..TERNARY_4 {
                                    acc_t[t] |= nib[t] << sh;
                                }
                            }
                        }
                        for t in 0..TERNARY_4 {
                            u_bits[(x * TERNARY_4 + t) * U_STRIDE + z] = acc_t[t];
                        }
                    }
                }

                for t in 0..TERNARY_4 {
                    let is_bin = IS_BINARY_T[t];
                    let mut lane_acc = Prod8::ZERO;
                    for x in 0..5 {
                        let lane = 5 * row_y + x;
                        let ba = (x * TERNARY_4 + t) * U_STRIDE;
                        let bb = (((x + 1) % 5) * TERNARY_4 + t) * U_STRIDE;
                        let bc = (((x + 2) % 5) * TERNARY_4 + t) * U_STRIDE;
                        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
                        unsafe {
                            use core::arch::x86_64::*;
                            let pa = u_bits.as_ptr().add(ba);
                            let pb = u_bits.as_ptr().add(bb);
                            let pc = u_bits.as_ptr().add(bc);
                            let dst = rows.as_mut_ptr();
                            if is_bin {
                                for s in 0..8 {
                                    let va = _mm512_loadu_si512(pa.add(8 * s).cast());
                                    let vb = _mm512_loadu_si512(pb.add(8 * s).cast());
                                    let vc = _mm512_loadu_si512(pc.add(8 * s).cast());
                                    _mm512_storeu_si512(
                                        dst.add(8 * s).cast(),
                                        _mm512_ternarylogic_epi64::<0xD2>(va, vb, vc),
                                    );
                                }
                            } else {
                                for s in 0..8 {
                                    let vb = _mm512_loadu_si512(pb.add(8 * s).cast());
                                    let vc = _mm512_loadu_si512(pc.add(8 * s).cast());
                                    _mm512_storeu_si512(dst.add(8 * s).cast(), _mm512_and_si512(vb, vc));
                                }
                            }
                        }
                        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
                        if is_bin {
                            for z in 0..64 {
                                rows[z] = u_bits[ba + z] ^ (!u_bits[bb + z] & u_bits[bc + z]);
                            }
                        } else {
                            for z in 0..64 {
                                rows[z] = u_bits[bb + z] & u_bits[bc + z];
                            }
                        }
                        let fv = fold.fold_block8_f128x8(&rows);
                        for s in 0..8 {
                            lane_acc ^= w_vec[8 * lane + s].mul_unreduced(fv[s]);
                        }
                    }
                    acc[t] ^= eq_chunk.mul_unreduced(lane_acc.reduce());
                }
            }
        },
        |mut a, b| {
            for (x, y) in a.iter_mut().zip(b) {
                *x ^= y;
            }
            a
        },
    );
    sums.into_iter().map(F128Unreduced::reduce).collect()
}

/// Pass 2: streaming `lut4` quad pass for rounds `4, 5` (no large table allocation).
fn quad_pass_45(
    witness: &Witness,
    rounds: &[usize],
    c04: &[F128],
    claim_tail: &[F128],
    c5: Option<&Cycle5Vec>,
    w_vec: &[F128x8; VEC_ROW],
    wc_vec: &[F128x8; VEC_ROW],
) -> ((F128, F128), Quad) {
    let shape = witness.shape;
    let n_blocks = shape.n_blocks();
    let total_blks = shape.segments() * n_blocks;
    let eq4 = eq_table(c04);
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "avx512bw",
        target_feature = "avx512vbmi",
        target_feature = "gfni",
        target_feature = "vpclmulqdq"
    ))]
    let mats4 = gfni_lut::PackedByteMats::<2>::new(&eq4);
    #[cfg(not(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "avx512bw",
        target_feature = "avx512vbmi",
        target_feature = "gfni",
        target_feature = "vpclmulqdq"
    )))]
    let (lut_lo, lut_hi) = (
        build_byte_lut(eq4[0..8].try_into().unwrap()),
        build_byte_lut(eq4[8..16].try_into().unwrap()),
    );
    let mut eq_q = eq_table(&claim_tail[1..]);
    // One independent four-row quad per 64 instances.
    witness.merge_zero_weights(&mut eq_q, 3);

    let acc = parallel::map_reduce_with_state(
        total_blks,
        || {
            let z = [F128x8::splat(F128::ZERO); VEC_ROW];
            #[cfg(all(
                target_arch = "x86_64",
                target_feature = "avx512f",
                target_feature = "avx512bw",
                target_feature = "avx512vbmi",
                target_feature = "gfni",
                target_feature = "vpclmulqdq"
            ))]
            let tbuf: Box<[[core::arch::x86_64::__m512i; VEC_ROW]; BLOCK_WORDS]> =
                unsafe { Box::new([[core::arch::x86_64::_mm512_setzero_si512(); VEC_ROW]; BLOCK_WORDS]) };
            #[cfg(not(all(
                target_arch = "x86_64",
                target_feature = "avx512f",
                target_feature = "avx512bw",
                target_feature = "avx512vbmi",
                target_feature = "gfni",
                target_feature = "vpclmulqdq"
            )))]
            let tbuf = ();
            (LayerScratch::default(), vec![z; 4], tbuf)
        },
        || [F128Unreduced::ZERO; 8],
        |(scratch, rows, tbuf), acc, gb| {
            let blk = witness.layer_in(rounds[gb / n_blocks], gb % n_blocks, scratch);
            #[cfg(all(
                target_arch = "x86_64",
                target_feature = "avx512f",
                target_feature = "avx512bw",
                target_feature = "avx512vbmi",
                target_feature = "gfni",
                target_feature = "vpclmulqdq"
            ))]
            let mut transposed = false;
            for wi in 0..BLOCK_WORDS {
                let eqv = eq_q[gb * BLOCK_WORDS + wi];
                if eqv.is_zero() {
                    continue;
                }
                #[cfg(all(
                    target_arch = "x86_64",
                    target_feature = "avx512f",
                    target_feature = "avx512bw",
                    target_feature = "avx512vbmi",
                    target_feature = "gfni",
                    target_feature = "vpclmulqdq"
                ))]
                unsafe {
                    if !transposed {
                        gfni_lut::transpose_block(blk, tbuf);
                        transposed = true;
                    }
                    gfni_lut::fill_quad45_transposed(&mats4, &tbuf[wi], rows);
                }
                #[cfg(not(all(
                    target_arch = "x86_64",
                    target_feature = "avx512f",
                    target_feature = "avx512bw",
                    target_feature = "avx512vbmi",
                    target_feature = "gfni",
                    target_feature = "vpclmulqdq"
                )))]
                {
                    let _ = tbuf;
                    for v in 0..VEC_ROW {
                        let base = 8 * v;
                        let mut a0 = [F128::ZERO; 8];
                        let mut a1 = [F128::ZERO; 8];
                        let mut a2 = [F128::ZERO; 8];
                        let mut a3 = [F128::ZERO; 8];
                        for k in 0..8 {
                            let bs = words(blk, base + k)[wi].to_le_bytes();
                            a0[k] = lut_lo[bs[0] as usize] + lut_hi[bs[1] as usize];
                            a1[k] = lut_lo[bs[2] as usize] + lut_hi[bs[3] as usize];
                            a2[k] = lut_lo[bs[4] as usize] + lut_hi[bs[5] as usize];
                            a3[k] = lut_lo[bs[6] as usize] + lut_hi[bs[7] as usize];
                        }
                        rows[0][v] = F128x8::from_array(&a0);
                        rows[1][v] = F128x8::from_array(&a1);
                        rows[2][v] = F128x8::from_array(&a2);
                        rows[3][v] = F128x8::from_array(&a3);
                    }
                }
                let qs = quad_sums_dispatch(c5, w_vec, wc_vec, [&rows[0], &rows[1], &rows[2], &rows[3]]);
                for k in 0..8 {
                    acc[k] ^= eqv.mul_unreduced(qs[k]);
                }
            }
        },
        |mut a, b| {
            for (x, y) in a.iter_mut().zip(b) {
                *x ^= y;
            }
            a
        },
    );
    let [f0, q01, f2, q23, f1, q02, q13, q0123] = acc.map(F128Unreduced::reduce);
    (
        (interp(f0, f2, claim_tail[0]), interp(q01, q23, claim_tail[0])),
        Quad([f0, f1, q01, q02, q13, q0123]),
    )
}

/// Pass 3: build `2^(y_vars - 6)`-row `F128x8` table via `lut6` and compute `Quad` for rounds `6, 7`.
fn build_table_and_quad_67(
    witness: &Witness,
    rounds: &[usize],
    c06: &[F128],
    claim_tail: &[F128],
    c5: Option<&Cycle5Vec>,
    w_vec: &[F128x8; VEC_ROW],
    wc_vec: &[F128x8; VEC_ROW],
    dst: &mut [[F128x8; VEC_ROW]],
) -> ((F128, F128), Quad) {
    let shape = witness.shape;
    let n_blocks = shape.n_blocks();
    let total_blks = shape.segments() * n_blocks;
    let eq6 = eq_table(c06);
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "avx512bw",
        target_feature = "avx512vbmi",
        target_feature = "gfni",
        target_feature = "vpclmulqdq"
    ))]
    let mats6 = gfni_lut::PackedByteMats::<8>::new(&eq6);
    #[cfg(not(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "avx512bw",
        target_feature = "avx512vbmi",
        target_feature = "gfni",
        target_feature = "vpclmulqdq"
    )))]
    let lut6: [[F128; 256]; 8] =
        std::array::from_fn(|b| build_byte_lut(eq6[8 * b..][..8].try_into().unwrap()));
    let mut eq_q = eq_table(&claim_tail[1..]);
    witness.merge_zero_weights(&mut eq_q, 1);
    // Within a constant block the fold over six coordinates is just
    // the input bit (the equality coefficients sum to one). Materialize
    // this row once per segment for later folds across block boundaries.
    let zero = witness.zero_blocks();
    let mut same = Vec::new();
    if zero != 0 {
        for &r in rounds {
            let block = witness.layer(r, zero.trailing_zeros() as usize);
            let row: [F128x8; VEC_ROW] = std::array::from_fn(|v| {
                F128x8::from_array(&std::array::from_fn(|k| {
                    if words(block, 8 * v + k)[0] == 0 { F128::ZERO } else { F128::ONE }
                }))
            });
            same.push(row);
        }
    }
    let ptr = parallel::SendPtr(dst.as_mut_ptr());

    let acc = parallel::map_reduce_with_state(
        total_blks,
        LayerScratch::default,
        || [F128Unreduced::ZERO; 8],
        |scratch, acc, gb| {
            // SAFETY: each block `gb` owns disjoint rows `gb * 8 .. (gb + 1) * 8`.
            let out = unsafe { ptr.slice(gb * BLOCK_WORDS, BLOCK_WORDS) };
            if zero != 0 && zero >> (gb % n_blocks) & 1 != 0 {
                out.fill(same[gb / n_blocks]);
                // Identical rows give F at the three ordinary evaluations
                // and zero in every difference term.
                let eqv = eq_q[gb * 2] + eq_q[gb * 2 + 1];
                if !eqv.is_zero() {
                    let f = quad_sums_dispatch(c5, w_vec, wc_vec, [&out[0]; 4])[0];
                    let contribution = eqv.mul_unreduced(f);
                    for i in [0, 2, 4] { acc[i] ^= contribution; }
                }
                return;
            }
            let blk = witness.layer_in(rounds[gb / n_blocks], gb % n_blocks, scratch);
            #[cfg(all(
                target_arch = "x86_64",
                target_feature = "avx512f",
                target_feature = "avx512bw",
                target_feature = "avx512vbmi",
                target_feature = "gfni",
                target_feature = "vpclmulqdq"
            ))]
            unsafe {
                gfni_lut::fill_block67(&mats6, blk, out);
            }
            #[cfg(not(all(
                target_arch = "x86_64",
                target_feature = "avx512f",
                target_feature = "avx512bw",
                target_feature = "avx512vbmi",
                target_feature = "gfni",
                target_feature = "vpclmulqdq"
            )))]
            for wi in 0..BLOCK_WORDS {
                let row = &mut out[wi];
                for v in 0..VEC_ROW {
                    let base = 8 * v;
                    let mut vals = [F128::ZERO; 8];
                    for k in 0..8 {
                        let bs = words(blk, base + k)[wi].to_le_bytes();
                        vals[k] = (lut6[0][bs[0] as usize] + lut6[1][bs[1] as usize])
                            + (lut6[2][bs[2] as usize] + lut6[3][bs[3] as usize])
                            + (lut6[4][bs[4] as usize] + lut6[5][bs[5] as usize])
                            + (lut6[6][bs[6] as usize] + lut6[7][bs[7] as usize]);
                    }
                    row[v] = F128x8::from_array(&vals);
                }
            }
            // Two quads per block (`0..4` and `4..8`) while hot in cache.
            for q_sub in 0..2 {
                let eqv = eq_q[gb * 2 + q_sub];
                if eqv.is_zero() {
                    continue;
                }
                let base = q_sub * 4;
                let qs = quad_sums_dispatch(
                    c5,
                    w_vec,
                    wc_vec,
                    [&out[base], &out[base + 1], &out[base + 2], &out[base + 3]],
                );
                for k in 0..8 {
                    acc[k] ^= eqv.mul_unreduced(qs[k]);
                }
            }
        },
        |mut a, b| {
            for (x, y) in a.iter_mut().zip(b) {
                *x ^= y;
            }
            a
        },
    );
    let [f0, q01, f2, q23, f1, q02, q13, q0123] = acc.map(F128Unreduced::reduce);
    (
        (interp(f0, f2, claim_tail[0]), interp(q01, q23, claim_tail[0])),
        Quad([f0, f1, q01, q02, q13, q0123]),
    )
}

/// Fold `src` (length `4 * m_out`) into `dst` (length `m_out`) with `[c0, c1]`, and compute next round's
/// `Quad` (if `m_out >= 4`) or pair (if `m_out == 2`) while rows are hot in cache.
fn fold4_and_sum(
    src: &[[F128x8; VEC_ROW]],
    dst: &mut [[F128x8; VEC_ROW]],
    chals: [F128; 2],
    claim_tail: &[F128],
    c5: Option<&Cycle5Vec>,
    w_vec: &[F128x8; VEC_ROW],
    wc_vec: &[F128x8; VEC_ROW],
) -> ((F128, F128), Option<Quad>) {
    let m_out = src.len() / 4;
    let eq_f = eq_table(&chals);
    let [e1, e2, e3] = [
        F128x8::splat(eq_f[1]),
        F128x8::splat(eq_f[2]),
        F128x8::splat(eq_f[3]),
    ];
    let fold_row = |out_idx: usize, dst_row: &mut [F128x8; VEC_ROW]| {
        let base = 4 * out_idx;
        let r0 = &src[base];
        let r1 = &src[base + 1];
        let r2 = &src[base + 2];
        let r3 = &src[base + 3];
        for v in 0..VEC_ROW {
            let x0 = r0[v];
            let acc = e1.mul_unreduced(x0 + r1[v])
                ^ (e2.mul_unreduced(x0 + r2[v]) ^ e3.mul_unreduced(x0 + r3[v]));
            dst_row[v] = x0 + acc.reduce_lanes();
        }
    };

    if m_out >= 4 {
        let n_quads = m_out / 4;
        let eq_q = eq_table(&claim_tail[1..]);
        let ptr = parallel::SendPtr(dst.as_mut_ptr());
        let acc = parallel::map_reduce(
            n_quads,
            || [F128Unreduced::ZERO; 8],
            |q| {
                // SAFETY: each quad `q` owns disjoint rows `4 * q .. 4 * q + 4`.
                let out = unsafe { ptr.slice(4 * q, 4) };
                for k in 0..4 {
                    fold_row(4 * q + k, &mut out[k]);
                }
                let eqv = eq_q[q];
                if eqv.is_zero() {
                    return [F128Unreduced::ZERO; 8];
                }
                let qs = quad_sums_dispatch(c5, w_vec, wc_vec, [&out[0], &out[1], &out[2], &out[3]]);
                std::array::from_fn(|k| eqv.mul_unreduced(qs[k]))
            },
            |mut a, b| {
                for (x, y) in a.iter_mut().zip(b) {
                    *x ^= y;
                }
                a
            },
        );
        let [f0, q01, f2, q23, f1, q02, q13, q0123] = acc.map(F128Unreduced::reduce);
        (
            (interp(f0, f2, claim_tail[0]), interp(q01, q23, claim_tail[0])),
            Some(Quad([f0, f1, q01, q02, q13, q0123])),
        )
    } else if m_out == 2 {
        fold_row(0, &mut dst[0]);
        fold_row(1, &mut dst[1]);
        let (f0, q01) = pair_sums_vec(w_vec, wc_vec, &dst[0], &dst[1]);
        ((f0, q01), None)
    } else {
        debug_assert_eq!(m_out, 1);
        fold_row(0, &mut dst[0]);
        ((F128::ZERO, F128::ZERO), None)
    }
}

fn prove_layer_unpacked(
    ps: &mut ProverState,
    witness: &Witness,
    scratch: &mut UnpackedScratch,
    step: usize,
    claim: &UnpackedClaim,
) -> UnpackedClaim {
    let shape = witness.shape;
    let y_vars = claim.point.len();
    debug_assert_eq!(y_vars, shape.n_log + shape.seg_log());
    let rounds: Vec<usize> = (0..shape.segments()).map(|m| shape.round(m, step)).collect();

    // Stage 0: subtract iota.
    let seg_eq = eq_table(&claim.point[shape.n_log..]);
    let mut iota = F128::ZERO;
    for (m, &sm) in seg_eq.iter().enumerate() {
        let rc = RC[rounds[m] - 1];
        let mut s = F128::ZERO;
        for z in 0..64 {
            if (rc >> z) & 1 == 1 {
                s += claim.weights[z];
            }
        }
        iota += sm * s;
    }
    let mut value = claim.value + iota;
    let (w_vec, wc_vec) = pack_weights_vec(&claim.weights);
    let c5 = Cycle5Vec::new(&claim.weights);

    // Pass 1: rounds 0..4 via k=4 bit-sliced SVO.
    let mut sums = tracing::info_span!("SVO4").in_scope(|| svo4_sums(witness, &rounds, &claim.point, &w_vec));
    let mut point = Vec::with_capacity(y_vars);
    for i in 0..K_SVO {
        let later = eq_table(&claim.point[i + 1..K_SVO]);
        let mut h = [F128::ZERO; 3];
        for (b, &eqv) in later.iter().enumerate() {
            let tb = ternary(b);
            for d in 0..3 {
                h[d] += eqv * sums[d + 3 * tb];
            }
        }
        let coeffs = [h[0], h[0] + h[1] + h[2], h[2]];
        debug_assert_eq!(coeffs[0] + claim.point[i] * (coeffs[1] + coeffs[2]), value);
        let chal = bind(ps, &coeffs, &mut value, &mut point);
        sums = sums
            .as_chunks::<3>()
            .0
            .iter()
            .map(|v| v[0] + chal * (v[0] + v[1]) + (chal.square() + chal) * v[2])
            .collect();
    }

    // Pass 2: rounds 4, 5 streaming via lut4 + Quad.
    let (vals4, quad45) = tracing::info_span!("Pass45").in_scope(|| {
        quad_pass_45(witness, &rounds, &point[..4], &claim.point[5..], c5.as_ref(), &w_vec, &wc_vec)
    });
    let coeffs4 = round_coefficients(vals4.0, vals4.1, value, claim.point[4]);
    let c4 = bind(ps, &coeffs4, &mut value, &mut point);
    let vals5 = quad45.at(c4);
    let coeffs5 = round_coefficients(vals5.0, vals5.1, value, claim.point[5]);
    let _c5 = bind(ps, &coeffs5, &mut value, &mut point);

    // Pass 3: build 2^(y_vars - 6)-row table via lut6 and compute rounds 6, 7.
    let mut cur_len = 1usize << (y_vars - 6);
    let (mut vals, mut quad) = tracing::info_span!("Pass67").in_scope(|| {
        let (v, q) = build_table_and_quad_67(
            witness,
            &rounds,
            &point[..6],
            &claim.point[7..],
            c5.as_ref(),
            &w_vec,
            &wc_vec,
            &mut scratch.src[..cur_len],
        );
        (v, Some(q))
    });

    // Pass 4: rounds 6..y_vars on ping-pong F128x8 tables.
    let mut i = 6;
    let mut src_is_a = true;
    while i < y_vars {
        if let Some(q) = quad.take() {
            let coeffs0 = round_coefficients(vals.0, vals.1, value, claim.point[i]);
            let c0 = bind(ps, &coeffs0, &mut value, &mut point);
            let vals1 = q.at(c0);
            let coeffs1 = round_coefficients(vals1.0, vals1.1, value, claim.point[i + 1]);
            let c1 = bind(ps, &coeffs1, &mut value, &mut point);
            i += 2;
            let next_len = cur_len / 4;
            let tail = claim.point.get(i + 1..).unwrap_or(&[]);
            let (nv, nq) = if src_is_a {
                fold4_and_sum(
                    &scratch.src[..cur_len],
                    &mut scratch.dst[..next_len],
                    [c0, c1],
                    tail,
                    c5.as_ref(),
                    &w_vec,
                    &wc_vec,
                )
            } else {
                fold4_and_sum(
                    &scratch.dst[..cur_len],
                    &mut scratch.src[..next_len],
                    [c0, c1],
                    tail,
                    c5.as_ref(),
                    &w_vec,
                    &wc_vec,
                )
            };
            vals = nv;
            quad = nq;
            cur_len = next_len;
            src_is_a = !src_is_a;
        } else {
            debug_assert_eq!(cur_len, 2);
            debug_assert_eq!(i + 1, y_vars);
            let coeffs = round_coefficients(vals.0, vals.1, value, claim.point[i]);
            let c0 = bind(ps, &coeffs, &mut value, &mut point);
            i += 1;
            let ch = F128x8::splat(c0);
            if src_is_a {
                for v in 0..VEC_ROW {
                    let lo = scratch.src[0][v];
                    let hi = scratch.src[1][v];
                    scratch.dst[0][v] = lo + ch * (lo + hi);
                }
            } else {
                for v in 0..VEC_ROW {
                    let lo = scratch.dst[0][v];
                    let hi = scratch.dst[1][v];
                    scratch.src[0][v] = lo + ch * (lo + hi);
                }
            }
            cur_len = 1;
            src_is_a = !src_is_a;
        }
    }
    debug_assert_eq!(cur_len, 1);
    let final_row = if src_is_a { &scratch.src[0] } else { &scratch.dst[0] };
    let mut t0 = [F128::ZERO; BITS];
    for (v, dst) in final_row.iter().zip(t0.as_chunks_mut::<8>().0) {
        *dst = v.to_array();
    }

    // Local 11 position rounds (κ = 1).
    let mut tables: Vec<[F128; 4]> = (0..BITS)
        .map(|j| [claim.weights[j], t0[j], t0[along(j, 1)], t0[along(j, 2)]])
        .collect();
    let mut local = Vec::with_capacity(LOCAL_BITS);
    for _ in 0..LOCAL_BITS {
        if tables.len() % 2 == 1 {
            tables.push([F128::ZERO; 4]);
        }
        let par = tables.len() >= 4 * LOCAL_CHUNK;
        let coeffs = if par {
            let n = tables.len().div_ceil(2 * LOCAL_CHUNK);
            parallel::map_reduce(
                n,
                || [F128::ZERO; 4],
                |c| {
                    local_round_unpacked(
                        &tables[2 * LOCAL_CHUNK * c..(2 * LOCAL_CHUNK * (c + 1)).min(tables.len())],
                    )
                },
                |a, b| std::array::from_fn(|k| a[k] + b[k]),
            )
        } else {
            local_round_unpacked(&tables)
        };
        ps.add_round_poly(&coeffs, false);
        let chal = ps.sample();
        local.push(chal);
        let fold = |[lo, hi]: &[[F128; 4]; 2]| -> [F128; 4] {
            std::array::from_fn(|k| interp(lo[k], hi[k], chal))
        };
        tables = if par {
            let pairs = tables.as_chunks::<2>().0;
            parallel::map_collect(pairs.len(), |idx| fold(&pairs[idx]))
        } else {
            tables.as_chunks::<2>().0.iter().map(fold).collect()
        };
    }

    let t = [1, 2, 3].map(|k| tables[0][k]);
    // `layer-t0`: the verifier derives `t₀ = value·at_local⁻¹ + (1 + t₁)·t₂` from the layer's final check
    if DERIVE_T0 {
        ps.add_scalars(&t[1..]);
    } else {
        ps.add_scalars(&t);
    }
    ps.grind(fiat_shamir::grinding_bits(2));
    let beta = ps.sample();
    UnpackedClaim {
        value: t[0] + beta * (t[1] + beta * t[2]),
        point,
        weights: linear_transpose(&chi_weights(&eq_table(&local), beta)),
    }
}

/// Slot weights for an unpacked claim (`point = inst ++ seg`, length `n_log + seg_log`).
fn slot_weights_unpacked(shape: Shape, claim: &UnpackedClaim, first: usize, count: usize) -> Vec<F128> {
    let segments = eq_table(&claim.point[shape.n_log..]);
    let mut out = vec![F128::ZERO; 64 << shape.slot_log()];
    for segment in 0..count {
        let base = 64 * STATE_LANES * (first + segment);
        for j in 0..BITS {
            out[base + j] = segments[segment] * claim.weights[j];
        }
    }
    out
}

fn word_weights_unpacked(shape: Shape, claim: &UnpackedClaim) -> Vec<F128> {
    slot_weights_unpacked(shape, claim, 1, shape.segments() - 1)
        .into_iter()
        .step_by(64)
        .collect()
}

/// Fold bit-slices `0..64` of ALL `1 << shape.slot_log()` committed slots at `instance` using [`BitFold`].
fn all_slices(shape: Shape, committed: &[F64], instance: &[F128]) -> Vec<F128> {
    let (n, n_slots) = (shape.n(), 1usize << shape.slot_log());
    let (low, high) = instance.split_at(CHUNK_VARS);
    let (fold, high) = (BitFold::new(&eq_table(low)), eq_table(high));
    let n_chunks = n >> CHUNK_VARS;
    let slices = parallel::fold_reduce(
        n_chunks * n_slots,
        || vec![[F128Unreduced::ZERO; 64]; n_slots],
        |acc, task| {
            let (chunk, slot) = (task / n_slots, task % n_slots);
            let steps = &committed[slot * n + (chunk << CHUNK_VARS)..][..1 << CHUNK_VARS];
            if steps.iter().all(|w| w.0 == 0) {
                return;
            }
            let mut cols = [[0u8; ROWS]; (1 << CHUNK_VARS) / 8];
            for (col, steps) in cols.iter_mut().zip(steps.as_chunks::<8>().0) {
                bit_transpose_64bytes(&le_bytes(&steps.map(|step| step.0)), col);
            }
            let mut sums = [F128::ZERO; ROWS];
            fold.fold_columns(&cols, &mut sums);
            for (a, sum) in acc[slot].iter_mut().zip(sums) {
                *a ^= high[chunk].mul_unreduced(sum);
            }
        },
        |mut a, b| {
            for (x, y) in a.iter_mut().flatten().zip(b.iter().flatten()) {
                *x ^= *y;
            }
            a
        },
    );
    let mut out = Vec::with_capacity(64 * n_slots);
    for slot in slices {
        for s in slot {
            out.push(s.reduce());
        }
    }
    out
}

/// Unpacked (`packBits = 0`) Keccak GKR reduction for Shape B (`D = 3, S = 8`).
/// `cout`: the unpacked (shape B) core leaves `c_out` to the verifier, which derives it as `value·w₀⁻¹` from the middle
/// opening's final check (`fs6::params::B_COUT`, Lean `Lvm6KMultiHead.kHead6Multi`); `false` sends it (`E(1)`).
pub const DERIVE_C_OUT: bool = true;
/// `layer-t0`: each unpacked (shape B) layer leaves `t₀` to the verifier (`fs6::params::B_T0`, Lean
/// `Lvm6KMultiLayer.layerTailB`); `false` sends `E(3)`.
pub const DERIVE_T0: bool = true;
/// Only the transcript drops slice zero. The ring claim still uses all 64 slices.
pub const DERIVE_SLICE0: bool = true;
/// `b1-mid`: no middle opening. The committed middle states' value `c_st` stays a weighted claim on the stack
/// (`fs6::params::B_NOMID`): `outputs` is then `(instance ‖ r_seg ‖ r_lane, c_st)`, not a point opening, and the
/// caller places the weight `Σ_{m, l} eq(r_seg, m)·eq(r_lane, l)·eq(instance, ·)` on slots `25(m + 1) + l`.
pub const DERIVE_MID: bool = true;

pub(crate) fn prove_unpacked(
    witness: &Witness,
    ps: &mut ProverState,
    committed: &[F64],
    output: &OutputClaim,
) -> (Openings, Vec<F128>) {
    let shape = witness.shape;
    assert_eq!(committed.len(), 1 << shape.stack_log(), "whole committed block");
    assert_eq!(output.instance.len(), shape.n_log);

    ps.grind(fiat_shamir::grinding_bits((shape.seg_log() + LANE_BITS) as u128));
    let (segment, r_lane) = (ps.sample_vec(shape.seg_log()), ps.sample_vec(LANE_BITS));

    let lanes_eq = eq_table(&r_lane);
    // Both Y and the middle states are committed before this group is drawn.
    let y = dot(&lanes_eq[..STATE_LANES], &output.lanes);
    ps.add_scalar(y);
    let last = eq_table(&segment)[shape.segments() - 1] * y;
    let mut first = UnpackedClaim {
        value: last,
        point: [&output.instance[..], &segment[..]].concat(),
        weights: (0..BITS)
            .map(|j| lanes_eq[j / 64] * F128::new(1 << (j % 64), 0))
            .collect(),
    };

    let instance = &output.instance;
    let n = shape.n();
    let (folded, committed_value) = tracing::info_span!("Outputs").in_scope(|| {
        let total_slots = 1usize << shape.slot_log();
        let eq = packed_eq(instance);
        let w_mid = word_weights_unpacked(shape, &first);
        if shape.segments() > 1 && DERIVE_MID {
            // Only middle slots `STATE_LANES..shape.slots()` have nonzero weight when `DERIVE_MID` skips `prove_rounds`.
            let start = STATE_LANES;
            let end = shape.slots();
            let count = end - start;
            let n_groups = count.div_ceil(8);
            let value = parallel::map_reduce(
                n_groups,
                || F128Unreduced::ZERO,
                |g| {
                    let s0 = start + 8 * g;
                    let rem = (end - s0).min(8);
                    let mut acc = F128Unreduced::ZERO;
                    if rem == 8 {
                        let slices: [&[F64]; 8] = std::array::from_fn(|k| &committed[(s0 + k) * n..][..n]);
                        let ds = dot_base8(&eq, slices);
                        for k in 0..8 {
                            acc ^= w_mid[s0 + k].mul_unreduced(ds[k].reduce());
                        }
                    } else {
                        for k in 0..rem {
                            let d = dot_base(&eq, &committed[(s0 + k) * n..][..n]).reduce();
                            acc ^= w_mid[s0 + k].mul_unreduced(d);
                        }
                    }
                    acc
                },
                |a, b| a ^ b,
            )
            .reduce();
            (Vec::new(), value)
        } else {
            let mut words = vec![F128::ZERO; total_slots];
            let vals: Vec<[F128; 4]> = parallel::map_collect(total_slots / 4, |g| {
                let base = 4 * g;
                let slices: [&[F64]; 4] = std::array::from_fn(|k| &committed[(base + k) * n..][..n]);
                let live: [bool; 4] = std::array::from_fn(|k| slices[k].iter().any(|w| w.0 != 0));
                if !live[0] && !live[1] && !live[2] && !live[3] {
                    return [F128::ZERO; 4];
                }
                if live[0] && live[1] && live[2] && live[3] {
                    return dot_base4(&eq, slices).map(F128Unreduced::reduce);
                }
                std::array::from_fn(|k| if live[k] { dot_base(&eq, slices[k]).reduce() } else { F128::ZERO })
            });
            for (g, v) in vals.into_iter().enumerate() {
                words[4 * g..4 * g + 4].copy_from_slice(&v);
            }
            let value = dot(&words, &w_mid);
            (words, value)
        }
    });
    if shape.segments() > 1 {
        ps.add_scalar(committed_value);
    }
    first.value += committed_value;

    let mut claim = first.clone();
    let mut scratch = UnpackedScratch::new(shape);
    for step in 0..shape.depth {
        claim = tracing::info_span!("Layer", step)
            .in_scope(|| prove_layer_unpacked(ps, witness, &mut scratch, step, &claim));
    }
    primitives::release::give(scratch.src);
    primitives::release::give(scratch.dst);

    let _span = tracing::info_span!("Openings").entered();
    let outputs = (shape.segments() > 1 && DERIVE_MID).then(|| WordOpening {
        point: [instance.as_slice(), &segment, &r_lane].concat(),
        value: committed_value,
    });
    let outputs = outputs.or_else(|| (shape.segments() > 1).then(|| {
        let mut val = committed_value;
        let (word, _, slot) =
            prove_rounds(ps, folded, word_weights_unpacked(shape, &first), 1, F128::ONE, &mut val);
        let word = word[0];
        // `cout` (shape B, the only unpacked core): the verifier derives `c_out = value/w₀` from the middle
        // opening's final check, so it is not sent
        if !DERIVE_C_OUT {
            ps.add_scalar(word);
        }
        WordOpening {
            point: [instance.as_slice(), &slot].concat(),
            value: word,
        }
    }));

    let inst_end = &claim.point[..shape.n_log];
    let at_instance = all_slices(shape, committed, inst_end);
    let weights = slot_weights_unpacked(shape, &claim, 0, shape.segments());
    let mut value = claim.value;
    debug_assert_eq!(dot(&at_instance, &weights), value);
    let (slices, _, slot) = prove_rounds(ps, at_instance, weights, 64, F128::ONE, &mut value);
    ps.add_scalars(&slices[usize::from(DERIVE_SLICE0)..]);
    let inputs = Opening {
        point: [inst_end, &slot].concat(),
        slices,
    };

    (Openings { outputs, inputs }, lanes_eq)
}
