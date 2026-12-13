//! The product polynomial's bit sums by GFNI outer products (x86-64 with AVX2 and GFNI): once
//! [`coefficients`] has turned them back, the same values as [`crate::prover`]'s digit buckets,
//! `sum over positions j of weights[j] (x) product(q, j)` for every pack `q` of a block and every
//! coefficient of its product.
//!
//! A product of two embeddings has degree below `8 * POINTS`, so it is fixed by its values at
//! [`POINTS`] points of GF(2^8), the field of GF2P8MULB, with distinct minimal polynomials. A value
//! is a byte: the embeddings' values are affine byte maps of the witness's bytes ([`EVAL`]), and
//! a product's are byte products. The sums are taken over the values' bits, which the inverse of
//! the evaluation map ([`CRT`]) sends back to coefficients once a layer ([`coefficients`]).
//!
//! Eight consecutive `z` of one lane are a *lane byte*. For a lane byte's positions `j_0 .. j_7`
//! and one byte `b` of their weights, GF2P8AFFINEQB with the matrix `M_b` maps a *column byte*
//! (bit `k` = one bit of a value of `product(q, j_k)`) to byte `b` of the sum of the weights of
//! the positions whose bit is set: the lane byte's share of that bit's sum. One instruction does
//! this for 32 (pack, bit) column bytes at once.
//!
//! Per block, two phases:
//! 1. per *row byte* with a nonzero weight (the same byte of the five lanes of a row, which `chi`
//!    mixes): the five lane bytes' values, the products of each active lane byte, and their byte
//!    and bit transposes into column bytes, staged register by register in a per-thread buffer;
//! 2. per staged register, every active lane byte's 16 matrices applied into accumulators held in
//!    registers (eight at a time on AVX2, all 16 with AVX-512), then one byte transpose back to
//!    field elements.
//!
//! The two-phase outer-product scheme follows hashmancer-keccak's GFNI kernels; the code here is
//! written for this crate's layout (16-instance packs, 128-bit weights).

use core::arch::x86_64::*;

use primitives::field::F128;
use verifier::keccak::{BITS, EMBED_BITS, PRODUCT_BITS};

use crate::kernels::PACKS;
use crate::prover::PAYLOAD_BITS;
use crate::rmfe::RMFE;
use crate::table_maps::interleave_planes;
use crate::witness::{BLOCK_WORDS, words};

/// Points a product is held at, a byte each.
const POINTS: usize = 6;
const _: () = assert!(PRODUCT_BITS <= 8 * POINTS && PAYLOAD_BITS == 8 * POINTS * PACKS);
/// Staged registers per active lane byte: 32 column bytes each, one per pack and bit of a value.
const STAGED: usize = PAYLOAD_BITS / 32;
/// Bytes of a weight.
const WEIGHT_BYTES: usize = 16;

type V = __m256i;

/// The GF2P8AFFINEQB source that turns the instruction into an 8x8 bit transpose of its matrix.
const BIT_TRANSPOSE: i64 = 0x8040_2010_0804_0201_u64 as i64;

/// The position that bit `i` of a column byte stands for, after the byte and bit transposes.
const COLUMN_BIT_POSITION: [usize; 8] = [7, 6, 5, 4, 3, 2, 1, 0];

/// The byte product: binary polynomials modulo `x^8 + x^4 + x^3 + x + 1`.
const fn gf_mul(a: u8, b: u8) -> u8 {
    let (mut a, mut product) = (a, 0);
    let mut i = 0;
    while i < 8 {
        if b >> i & 1 == 1 {
            product ^= a;
        }
        a = a << 1 ^ if a >> 7 == 1 { 0x1b } else { 0 };
        i += 1;
    }
    product
}

/// The byte inverse `a^254` in `GF(2^8)` modulo `x^8 + x^4 + x^3 + x + 1`.
const fn gf_inv(a: u8) -> u8 {
    let a2 = gf_mul(a, a);
    let a4 = gf_mul(a2, a2);
    let a6 = gf_mul(a4, a2);
    let a7 = gf_mul(a6, a);
    let a14 = gf_mul(a7, a7);
    let a15 = gf_mul(a14, a);
    let a30 = gf_mul(a15, a15);
    let a60 = gf_mul(a30, a30);
    let a62 = gf_mul(a60, a2);
    let a63 = gf_mul(a62, a);
    let a126 = gf_mul(a63, a63);
    let a127 = gf_mul(a126, a);
    gf_mul(a127, a127)
}

/// `POWERS[i][n]` is point `i` to the power `n`. A point is the least of its eight conjugates, the
/// roots of its irreducible, so no two share one; an element of a proper subfield has fewer.
const POWERS: [[u8; 8 * POINTS]; POINTS] = {
    let mut powers = [[1u8; 8 * POINTS]; POINTS];
    let (mut i, mut t) = (0, 0u8);
    while i < POINTS {
        t += 1;
        let (mut conjugate, mut least) = (t, true);
        let mut k = 1;
        while k < 8 {
            conjugate = gf_mul(conjugate, conjugate);
            least &= conjugate > t;
            k += 1;
        }
        if least {
            let mut n = 1;
            while n < 8 * POINTS {
                powers[i][n] = gf_mul(powers[i][n - 1], t);
                n += 1;
            }
            i += 1;
        }
    }
    powers
};

/// The value at point `i` of the polynomial with coefficient bits `p`.
const fn value(p: u32, i: usize) -> u8 {
    let (mut v, mut n) = (0, 0);
    while n < EMBED_BITS {
        if p >> n & 1 == 1 {
            v ^= POWERS[i][n];
        }
        n += 1;
    }
    v
}

/// The matrix of the affine byte map sending bit `i` of a byte to `images[i]`: the map reads
/// output bit `t` off matrix byte `7 - t`.
const fn byte_map(images: [u8; 8]) -> u64 {
    let mut matrix = 0u64;
    let mut t = 0;
    while t < 8 {
        let mut i = 0;
        while i < 8 {
            matrix |= ((images[i] >> t & 1) as u64) << (8 * (7 - t) + i);
            i += 1;
        }
        t += 1;
    }
    matrix
}

/// The value of `ones` at each point.
const ONES: [u8; POINTS] = {
    let mut ones = [0u8; POINTS];
    let mut i = 0;
    while i < POINTS {
        ones[i] = value(RMFE.ones, i);
        assert!(ones[i] != 0);
        i += 1;
    }
    ones
};

/// `EVAL[h][i]` sends byte `h` of a pack to its share of `emb(pack)(pt_i) / ONES[i]` (pre-scaled by
/// `ONES[i]^{-1}` so the chi product becomes `a' ^ c' ^ (b' * c')` with one `vgf2p8mulb` instead of two).
const EVAL: [[u64; POINTS]; 2] = {
    let mut maps = [[0u64; POINTS]; 2];
    let mut h = 0;
    while h < 2 {
        let mut i = 0;
        while i < POINTS {
            let inv_o = gf_inv(ONES[i]);
            let mut images = [0u8; 8];
            let mut b = 0;
            while b < 8 {
                images[b] = gf_mul(value(RMFE.emb[8 * h + b], i), inv_o);
                b += 1;
            }
            maps[h][i] = byte_map(images);
            i += 1;
        }
        h += 1;
    }
    maps
};

/// `CRT[n]` is the mask of the scaled value bits (bit `t` of `P(pt_i) / ONES[i]^2` at bit `8 i + t`)
/// whose sum is coefficient `n`: row `n` of the inverse of the scaled evaluation map on polynomials of
/// fewer than `8 * POINTS` coefficients, by Gauss-Jordan elimination.
const CRT: [u64; 8 * POINTS] = {
    const N: usize = 8 * POINTS;
    // Row `8 i + t` sends a polynomial to bit `t` of `P(pt_i) / ONES[i]^2`, beside the row of the
    // identity that the row operations turn into the inverse's.
    let mut rows = [[0u64; 2]; N];
    let mut r = 0;
    while r < N {
        let inv_o2 = gf_inv(gf_mul(ONES[r / 8], ONES[r / 8]));
        let mut n = 0;
        while n < N {
            let v = gf_mul(POWERS[r / 8][n], inv_o2);
            rows[r][0] |= ((v >> (r % 8) & 1) as u64) << n;
            n += 1;
        }
        rows[r][1] = 1 << r;
        r += 1;
    }
    let mut c = 0;
    while c < N {
        let mut p = c;
        while rows[p][0] >> c & 1 == 0 {
            p += 1;
        }
        let pivot = rows[p];
        rows.swap(p, c);
        let mut r = 0;
        while r < N {
            if r != c && rows[r][0] >> c & 1 == 1 {
                rows[r][0] ^= pivot[0];
                rows[r][1] ^= pivot[1];
            }
            r += 1;
        }
        c += 1;
    }
    let mut crt = [0u64; N];
    let mut n = 0;
    while n < N {
        crt[n] = rows[n][1];
        n += 1;
    }
    crt
};

/// `SLOT[q][8 i + t]` is the entry of [`Scratch::out`] holding bit `t` of pack `q`'s values at
/// point `i`. Value registers ([`evaluate`]) hold pack `16 s + 8 l + u` at byte `16 l + 8 s + u`,
/// and [`ProductSums::stage_lane_byte`] puts byte `16 l + 2 j + d` at qword `2 l + d` of register
/// `8 i + j`, whose byte `n` is entry `32 r + n`.
const SLOT: [[u16; 8 * POINTS]; PACKS] = {
    let mut slot = [[0u16; 8 * POINTS]; PACKS];
    let mut i = 0;
    while i < POINTS {
        let mut j = 0;
        while j < 8 {
            let mut l = 0;
            while l < 2 {
                let mut d = 0;
                while d < 2 {
                    let byte = 2 * j + d;
                    let q = 16 * (byte / 8) + 8 * l + byte % 8;
                    let mut t = 0;
                    while t < 8 {
                        slot[q][8 * i + t] = (32 * (8 * i + j) + 8 * (2 * l + d) + t) as u16;
                        t += 1;
                    }
                    d += 1;
                }
                l += 1;
            }
            j += 1;
        }
        i += 1;
    }
    slot
};

/// Per-lane byte shuffle of a pack's two bytes apart: the lane's low bytes, then its high ones.
#[allow(dead_code)]
const SPLIT: [u8; 32] = {
    let mut t = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        let j = i % 16;
        t[i] = if j < 8 { 2 * j as u8 } else { 2 * (j - 8) as u8 + 1 };
        i += 1;
    }
    t
};

/// The values of a block position's 32 packs' embeddings at each point: register `i` holds point
/// `i`, pack `16 s + 8 l + u` at byte `16 l + 8 s + u`.
#[inline(always)]
#[cfg_attr(all(target_feature = "avx512f", target_feature = "avx512bw"), allow(dead_code))]
fn evaluate(words: &[u64; BLOCK_WORDS]) -> [V; POINTS] {
    // SAFETY: AVX2 and GFNI are enabled at compile time (module cfg); the loads are of the eight
    // words and of `SPLIT`.
    unsafe {
        let split = _mm256_loadu_si256(SPLIT.as_ptr().cast());
        let w0 = _mm256_shuffle_epi8(_mm256_loadu_si256(words.as_ptr().cast()), split);
        let w1 = _mm256_shuffle_epi8(_mm256_loadu_si256(words.as_ptr().add(4).cast()), split);
        let (low, high) = (_mm256_unpacklo_epi64(w0, w1), _mm256_unpackhi_epi64(w0, w1));
        std::array::from_fn(|i| {
            _mm256_xor_si256(
                _mm256_gf2p8affine_epi64_epi8(low, _mm256_set1_epi64x(EVAL[0][i] as i64), 0),
                _mm256_gf2p8affine_epi64_epi8(high, _mm256_set1_epi64x(EVAL[1][i] as i64), 0),
            )
        })
    }
}

#[cfg(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "avx512vbmi"))]
const PERM_LOW512: [u8; 64] = {
    const HALF: [u8; 32] = [
        0, 2, 4, 6, 8, 10, 12, 14, 32, 34, 36, 38, 40, 42, 44, 46,
        16, 18, 20, 22, 24, 26, 28, 30, 48, 50, 52, 54, 56, 58, 60, 62,
    ];
    let mut out = [0u8; 64];
    let mut i = 0;
    while i < 64 {
        out[i] = HALF[i & 31];
        i += 1;
    }
    out
};

#[cfg(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "avx512vbmi"))]
const PERM_HIGH512: [u8; 64] = {
    let mut out = [0u8; 64];
    let mut i = 0;
    while i < 64 {
        out[i] = PERM_LOW512[i] + 1;
        i += 1;
    }
    out
};

/// lvm6 `wide-stage`: [`evaluate`]'s values two points to a register, point `2 h` in the low half of register `h`
/// and point `2 h + 1` in the high half (the same bytes as [`evaluate`]'s registers `2 h`, `2 h + 1`).
#[cfg(all(target_feature = "avx512f", target_feature = "avx512bw"))]
#[inline(always)]
fn evaluate512(words: &[u64; BLOCK_WORDS]) -> [__m512i; POINTS / 2] {
    // SAFETY: AVX-512F/BW and GFNI are enabled at compile time; the loads are of the eight words and constants.
    unsafe {
        #[cfg(target_feature = "avx512vbmi")]
        let (low, high) = {
            let w = _mm512_loadu_si512(words.as_ptr().cast());
            (
                _mm512_permutexvar_epi8(_mm512_loadu_si512(PERM_LOW512.as_ptr().cast()), w),
                _mm512_permutexvar_epi8(_mm512_loadu_si512(PERM_HIGH512.as_ptr().cast()), w),
            )
        };
        #[cfg(not(target_feature = "avx512vbmi"))]
        let (low, high) = {
            let split = _mm256_loadu_si256(SPLIT.as_ptr().cast());
            let w0 = _mm256_shuffle_epi8(_mm256_loadu_si256(words.as_ptr().cast()), split);
            let w1 = _mm256_shuffle_epi8(_mm256_loadu_si256(words.as_ptr().add(4).cast()), split);
            let (low, high) = (_mm256_unpacklo_epi64(w0, w1), _mm256_unpackhi_epi64(w0, w1));
            (_mm512_broadcast_i64x4(low), _mm512_broadcast_i64x4(high))
        };
        std::array::from_fn(|h| {
            _mm512_xor_si512(
                _mm512_gf2p8affine_epi64_epi8(low, _mm512_loadu_si512(EVAL2[0][h].as_ptr().cast()), 0),
                _mm512_gf2p8affine_epi64_epi8(high, _mm512_loadu_si512(EVAL2[1][h].as_ptr().cast()), 0),
            )
        })
    }
}

/// `EVAL2[s][h]`: [`EVAL`]`[s][2 h]` in the low four quadwords, `EVAL[s][2 h + 1]` in the high four.
const EVAL2: [[[u64; 8]; POINTS / 2]; 2] = {
    let mut m = [[[0u64; 8]; POINTS / 2]; 2];
    let mut s = 0;
    while s < 2 {
        let mut h = 0;
        while h < POINTS / 2 {
            let mut q = 0;
            while q < 8 {
                m[s][h][q] = EVAL[s][2 * h + q / 4];
                q += 1;
            }
            h += 1;
        }
        s += 1;
    }
    m
};

/// `ONES2[h]`: [`ONES`]`[2 h]` in the low 32 bytes, `ONES[2 h + 1]` in the high 32.
#[allow(dead_code)]
const ONES2: [[u8; 64]; POINTS / 2] = {
    let mut o = [[0u8; 64]; POINTS / 2];
    let mut h = 0;
    while h < POINTS / 2 {
        let mut b = 0;
        while b < 64 {
            o[h][b] = ONES[2 * h + b / 32];
            b += 1;
        }
        h += 1;
    }
    o
};

/// Per pack, the coefficients of the weighted sums of its products, from the weighted sums of
/// their value bits (entry [`SLOT`]`[q][8 i + t]` of `sums`).
pub fn coefficients(sums: &[F128]) -> Vec<[F128; PRODUCT_BITS]> {
    assert_eq!(sums.len(), PAYLOAD_BITS);
    // lvm6 `par-kernel`: a pack per task, on the pool (the same elements, in the same order)
    parallel::map_collect(PACKS, |q| {
            let slot = &SLOT[q];
            let bits: [F128; 8 * POINTS] = std::array::from_fn(|r| sums[slot[r] as usize]);
            std::array::from_fn(|n| {
                let mut mask = CRT[n];
                let mut c = F128::ZERO;
                while mask != 0 {
                    c += bits[mask.trailing_zeros() as usize];
                    mask &= mask - 1;
                }
                c
            })
    })
}

/// Where staged register `r` of active lane byte `a` lies in the buffer (`n_active` active lane
/// bytes). With AVX-512 the register pairs `2 R`, `2 R + 1` are adjacent, lane byte after lane byte,
/// so phase 2 reads a pair with one load; otherwise each register's lane bytes are contiguous.
#[inline(always)]
const fn staged_index(r: usize, a: usize, n_active: usize) -> usize {
    if cfg!(all(target_feature = "avx512f", target_feature = "avx512bw")) {
        // lvm6 `wide-stage`: the pair is registers `8 i + j` and `8 (i + 1) + j` (points `i`, `i + 1`, `i` even),
        // which [`ProductSums::stage_lane_byte512`] makes in one 512-bit register
        let (ip, half, j) = (r / 16, r / 8 % 2, r % 8);
        2 * ((8 * ip + j) * n_active + a) + half
    } else {
        r * n_active + a
    }
}

/// Bit `n` of a weight.
#[inline(always)]
fn bit(w: F128, n: usize) -> u8 {
    (w.to_limbs()[n / 64] >> (n % 64)) as u8 & 1
}

/// The 16 matrices of a lane byte's weights: `M_b` maps a column byte (bit `i` = position
/// `COLUMN_BIT_POSITION[i]`) to byte `b` of the sum of the weights it selects. An affine byte map
/// reads output bit `i` off matrix byte `7 - i`, whose bit `k` is then bit `8 b + i` of
/// `w[COLUMN_BIT_POSITION[k]]`.
fn lane_byte_matrices(w: &[F128]) -> [u64; WEIGHT_BYTES] {
    std::array::from_fn(|b| {
        (0..8).fold(0u64, |m, i| {
            let row = (0..8).fold(0u8, |row, k| row | bit(w[COLUMN_BIT_POSITION[k]], 8 * b + i) << k);
            m | (row as u64) << (8 * (7 - i))
        })
    })
}

/// One layer's product sums by outer products: the weights' matrices, in the order the blocks visit
/// the lane bytes.
pub struct ProductSums {
    /// Row bytes `(y, z / 8)` with a nonzero weight, and the mask of their active lanes `x`.
    row_bytes: Vec<(u8, u8, u8)>,
    /// The active lane bytes' matrices, in the order the row bytes visit them (`row_bytes`, then `x`).
    matrices: Vec<[u64; WEIGHT_BYTES]>,
    #[cfg(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
    panels: Vec<[u64; 8]>,
}

/// lvm6 `warm-scratch`: the staged buffers of finished passes, for the next pass's threads (a pass's per-thread
/// state is dropped on the dispatcher, so a pool rather than a thread-local; at most [`POOL_KEEP`] are kept).
static STAGED_POOL: std::sync::Mutex<Vec<Vec<V>>> = std::sync::Mutex::new(Vec::new());
const POOL_KEEP: usize = 16;

impl Drop for Scratch {
    fn drop(&mut self) {
        let staged = std::mem::take(&mut self.staged);
        let mut pool = STAGED_POOL.lock().unwrap();
        if pool.len() < POOL_KEEP && !staged.is_empty() {
            pool.push(staged);
        }
    }
}

/// A thread's buffers.
pub struct Scratch {
    /// The staged registers of a block, laid out by [`staged_index`].
    staged: Vec<V>,
    /// Phase-2 accumulators on AVX2 without AVX-512.
    #[cfg(not(all(target_feature = "avx512f", target_feature = "avx512bw")))]
    acc: Box<[[V; WEIGHT_BYTES]; STAGED]>,
    /// Per payload bit, its weighted sum's two words (unused on AVX-512 + VPCLMULQDQ, which fuses into [`WeightedAcc`]).
    #[cfg(not(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq")))]
    pub out: Box<[[u64; 2]; PAYLOAD_BITS]>,
}

/// Fused 4-wide AVX-512 Karatsuba accumulator for [`ProductSums::block_sums_weighted`]:
/// keeps `(p0, p1, p01)` unreduced and un-folded across all blocks (`72 KiB`, L2-hot), deferring
/// `fold`, `times_x512`, and `reduce_halves512` to once per layer in [`Self::unpack`].
#[cfg(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
pub struct WeightedAcc {
    slots: Vec<[__m512i; 3]>,
}

#[cfg(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
impl WeightedAcc {
    const SLOTS: usize = (STAGED / 2) * 16;

    pub fn zero() -> Self {
        // SAFETY: AVX-512F is enabled at compile time.
        let z = unsafe { _mm512_setzero_si512() };
        Self {
            slots: vec![[z; 3]; Self::SLOTS],
        }
    }

    pub fn merge(&mut self, other: &Self) {
        // SAFETY: AVX-512F is enabled at compile time.
        unsafe {
            for (dst, src) in self.slots.iter_mut().zip(&other.slots) {
                dst[0] = _mm512_xor_si512(dst[0], src[0]);
                dst[1] = _mm512_xor_si512(dst[1], src[1]);
                dst[2] = _mm512_xor_si512(dst[2], src[2]);
            }
        }
    }

    /// Fold `(p0, p1, p01)` by `y^2 = x*y + 1`, reduce modulo `x^64 + x^4 + x^3 + x + 1`, and unpack
    /// into flat `PAYLOAD_BITS` order (`0..PAYLOAD_BITS`).
    pub fn unpack(&self) -> Vec<F128> {
        use primitives::field::gf2_64x2::x86_64::{reduce_halves512, times_x512};

        let mut flat = vec![F128::ZERO; PAYLOAD_BITS];
        // SAFETY: AVX-512F, AVX-512BW, and VPCLMULQDQ are enabled at compile time.
        unsafe {
            for pair in 0..STAGED / 2 {
                let r = 16 * (pair / 8) + pair % 8;
                let base = pair * 16;
                for k in 0..16 {
                    let [p0, p1, p01] = self.slots[base + k];
                    let d0 = _mm512_xor_si512(p0, p1);
                    let d1 = _mm512_xor_si512(_mm512_ternarylogic_epi64::<0x96>(p01, p0, p1), times_x512(p1));
                    let v = reduce_halves512(d0, d1);
                    let mut elems = [F128::ZERO; 4];
                    _mm512_storeu_si512(elems.as_mut_ptr().cast(), v);
                    flat[32 * r + k] = elems[0];
                    flat[32 * r + 16 + k] = elems[1];
                    flat[32 * (r + 8) + k] = elems[2];
                    flat[32 * (r + 8) + 16 + k] = elems[3];
                }
            }
        }
        flat
    }
}

impl ProductSums {
    pub fn new(weights: &[F128]) -> Self {
        assert!(weights.len() >= BITS);
        // lvm6 `par-kernel`: a lane byte's matrices per task, on the pool (the same matrices, in the same order)
        let lane_bytes: Vec<Option<[u64; WEIGHT_BYTES]>> = parallel::map_collect(BITS / 8, |o| {
            let w = &weights[8 * o..8 * o + 8];
            w.iter().any(|&x| x != F128::ZERO).then(|| lane_byte_matrices(w))
        });
        let mut row_bytes = Vec::new();
        let mut matrices = Vec::new();
        for y in 0..5usize {
            for zb in 0..8usize {
                let at = |x: usize| &lane_bytes[8 * (x + 5 * y) + zb];
                let mask = (0..5).fold(0u8, |m, x| m | u8::from(at(x).is_some()) << x);
                if mask != 0 {
                    row_bytes.push((y as u8, zb as u8, mask));
                    matrices.extend((0..5).filter_map(|x| *at(x)));
                }
            }
        }
        Self {
            row_bytes,
            #[cfg(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
            panels: Self::pack_panels(&matrices),
            matrices,
        }
    }

    pub fn scratch(&self) -> Scratch {
        // SAFETY: AVX2 is enabled at compile time.
        let zero = unsafe { _mm256_setzero_si256() };
        let need = STAGED * self.matrices.len();
        // lvm6 `warm-scratch`: a staged buffer of an earlier pass if one is long enough (its words are never read
        // before `stage` writes them: it stages every register `accumulate` reads, asserted there), else a new one.
        let staged = STAGED_POOL.lock().unwrap().pop().filter(|v| v.len() >= need).unwrap_or_else(|| vec![zero; need]);
        Scratch {
            staged,
            #[cfg(not(all(target_feature = "avx512f", target_feature = "avx512bw")))]
            acc: Box::new([[zero; WEIGHT_BYTES]; STAGED]),
            #[cfg(not(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq")))]
            out: Box::new([[0; 2]; PAYLOAD_BITS]),
        }
    }

    /// The weighted bit sums of a block (`BITS` positions of eight words) into `s.out`: entry
    /// [`SLOT`]`[q][8 i + t]` is `sum over j of weights[j] * bit t of product(q, j) at point i`.
    #[cfg(not(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq")))]
    pub fn block_sums(&self, s: &mut Scratch, block: &[u64]) {
        let n_active = self.matrices.len();
        self.stage(block, &mut s.staged, n_active);
        #[cfg(all(target_feature = "avx512f", target_feature = "avx512bw"))]
        self.accumulate_and_store(&s.staged, n_active, &mut s.out);
        #[cfg(not(all(target_feature = "avx512f", target_feature = "avx512bw")))]
        {
            self.accumulate(&s.staged, n_active, &mut s.acc);
            Self::to_field_elements(&s.acc, &mut s.out);
        }
    }

    /// Fused Phase 1 + Phase 2 + deferred-fold Karatsuba block-weight multiply-accumulate directly
    /// into `acc` (no `Scratch::out` materialization, and `fold`+`times_x512`+`reduce` run once per layer).
    #[cfg(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
    pub fn block_sums_weighted(&self, s: &mut Scratch, block: &[u64], w: F128, acc: &mut WeightedAcc) {
        let n_active = self.matrices.len();
        if n_active == 0 || w.is_zero() {
            return;
        }
        self.stage(block, &mut s.staged, n_active);
        self.accumulate_and_weight(&s.staged, n_active, w, acc);
    }

    /// Phase 1: every active lane byte's column bytes into `staged[staged_index(r, a, n_active)]`.
    #[cfg(not(all(target_feature = "avx512f", target_feature = "avx512bw")))]
    fn stage(&self, block: &[u64], staged: &mut [V], n_active: usize) {
        assert!(staged.len() >= STAGED * n_active);
        // SAFETY: AVX2 is enabled at compile time.
        let mut values = [[[unsafe { _mm256_setzero_si256() }; POINTS]; 8]; 5];
        let mut a = 0;
        for &(y, zb, mask) in &self.row_bytes {
            let (y, zb) = (y as usize, zb as usize);
            for (x, lane) in values.iter_mut().enumerate() {
                for (k, v) in lane.iter_mut().enumerate() {
                    *v = evaluate(words(block, 64 * (x + 5 * y) + 8 * zb + k));
                }
            }
            for x in (0..5).filter(|x| mask >> x & 1 == 1) {
                assert!(a < n_active, "one staged column per active lane byte");
                // SAFETY: AVX2 and GFNI are enabled at compile time; `a < n_active` (asserted) and
                // `stage_lane_byte` writes registers `r < STAGED` only (`8 * 5 + 7`), so every store
                // is inside `staged` (asserted size).
                unsafe {
                    Self::stage_lane_byte(
                        [&values[x], &values[(x + 1) % 5], &values[(x + 2) % 5]],
                        staged.as_mut_ptr(),
                        a,
                        n_active,
                    )
                };
                a += 1;
            }
        }
        // Phase 2 reads every active lane byte's registers: none may be left from another block.
        assert_eq!(a, n_active, "every active lane byte staged");
    }

    /// Phase 1 with AVX-512 (lvm6 `wide-stage`): [`Self::stage_lane_byte`]'s registers two points at a time, a
    /// point to each 256-bit half (the byte unpacks act per 128-bit lane, so each half is the 256-bit form's
    /// register), and each pair of registers stored with one 512-bit store ([`staged_index`]).
    #[cfg(all(target_feature = "avx512f", target_feature = "avx512bw"))]
    fn stage(&self, block: &[u64], staged: &mut [V], n_active: usize) {
        assert!(staged.len() >= STAGED * n_active);
        let mut values = [core::mem::MaybeUninit::<[[__m512i; POINTS / 2]; 8]>::uninit(); 5];
        let mut a = 0;
        for &(y, zb, mask) in &self.row_bytes {
            let (y, zb) = (y as usize, zb as usize);
            // Each active lane `x` reads lanes `x`, `(x + 1) % 5`, and `(x + 2) % 5`.
            let need = (mask | (mask << 1) | (mask >> 4) | (mask << 2) | (mask >> 3)) & 0x1f;
            for x in 0..5 {
                if need >> x & 1 == 1 {
                    values[x].write(std::array::from_fn(|k| {
                        evaluate512(words(block, 64 * (x + 5 * y) + 8 * zb + k))
                    }));
                }
            }
            for x in (0..5).filter(|x| mask >> x & 1 == 1) {
                assert!(a < n_active, "one staged column per active lane byte");
                // SAFETY: AVX-512F/BW and GFNI; `need` covers `x`, `(x + 1) % 5`, `(x + 2) % 5`
                // whenever bit `x` of `mask` is set, so those entries were initialized just above;
                // `a < n_active` (asserted) and stores stay inside `staged` (asserted size).
                unsafe {
                    Self::stage_lane_byte512(
                        [
                            values[x].assume_init_ref(),
                            values[(x + 1) % 5].assume_init_ref(),
                            values[(x + 2) % 5].assume_init_ref(),
                        ],
                        staged.as_mut_ptr(),
                        a,
                        n_active,
                    )
                };
                a += 1;
            }
        }
        assert_eq!(a, n_active, "every active lane byte staged");
    }

    /// [`Self::stage_lane_byte`] with points `2 h`, `2 h + 1` in the halves of `e[f][k][h]`.
    ///
    /// # Safety
    /// AVX-512F/BW and GFNI; `staged + staged_index(r, a, n_active)` writable for `r < STAGED`.
    #[cfg(all(target_feature = "avx512f", target_feature = "avx512bw"))]
    #[inline(always)]
    unsafe fn stage_lane_byte512(e: [&[[__m512i; POINTS / 2]; 8]; 3], staged: *mut V, a: usize, n_active: usize) {
        unsafe {
            let bit_transpose = _mm512_set1_epi64(BIT_TRANSPOSE);
            for h in 0..POINTS / 2 {
                let p: [__m512i; 8] = std::array::from_fn(|k| {
                    let (a, b, c) = (e[0][k][h], e[1][k][h], e[2][k][h]);
                    _mm512_ternarylogic_epi64::<0x96>(a, c, _mm512_gf2p8mul_epi8(b, c))
                });
                let w = interleave_planes!(
                    p,
                    _mm512_unpacklo_epi8,
                    _mm512_unpackhi_epi8,
                    _mm512_unpacklo_epi16,
                    _mm512_unpackhi_epi16,
                    _mm512_unpacklo_epi32,
                    _mm512_unpackhi_epi32
                );
                for (j, w) in w.into_iter().enumerate() {
                    // registers `16 h + j` (low half) and `16 h + 8 + j` (high half), adjacent
                    _mm512_storeu_si512(
                        staged.add(staged_index(16 * h + j, a, n_active)).cast(),
                        _mm512_gf2p8affine_epi64_epi8(bit_transpose, w, 0),
                    );
                }
            }
        }
    }

    /// The column bytes of one lane byte's products, from the values of its three factors'
    /// embeddings (`e[f][k][i]`: factor `f`, position `k`, point `i`): register `8 i + j` holds, in
    /// qword `2 l + d`, the column byte of each bit of the products' values at point `i` for the
    /// pack at byte `16 l + 2 j + d` of a value register ([`SLOT`]).
    ///
    /// # Safety
    /// AVX2 and GFNI; `staged + staged_index(r, a, n_active)` writable for `r < STAGED`.
    #[cfg_attr(all(target_feature = "avx512f", target_feature = "avx512bw"), allow(dead_code))]
    #[inline(always)]
    unsafe fn stage_lane_byte(e: [&[[V; POINTS]; 8]; 3], staged: *mut V, a: usize, n_active: usize) {
        unsafe {
            let bit_transpose = _mm256_set1_epi64x(BIT_TRANSPOSE);
            for i in 0..POINTS {
                // `(a + c) / O + (b * c) / O^2` at point `i`, per position.
                let p: [V; 8] = std::array::from_fn(|k| {
                    let (a, b, c) = (e[0][k][i], e[1][k][i], e[2][k][i]);
                    _mm256_xor_si256(_mm256_xor_si256(a, c), _mm256_gf2p8mul_epi8(b, c))
                });
                // 8x32 byte transpose: qword `d` of lane `l` of `w[j]` holds byte `16 l + 2 j + d` of each position.
                let w = interleave_planes!(
                    p,
                    _mm256_unpacklo_epi8,
                    _mm256_unpackhi_epi8,
                    _mm256_unpacklo_epi16,
                    _mm256_unpackhi_epi16,
                    _mm256_unpacklo_epi32,
                    _mm256_unpackhi_epi32
                );
                for (j, w) in w.into_iter().enumerate() {
                    *staged.add(staged_index(8 * i + j, a, n_active)) =
                        _mm256_gf2p8affine_epi64_epi8(bit_transpose, w, 0);
                }
            }
        }
    }

    /// Phase 2: per staged register, every active lane byte through its 16 matrices, eight
    /// accumulators at a time in registers.
    #[cfg(not(all(target_feature = "avx512f", target_feature = "avx512bw")))]
    fn accumulate(&self, staged: &[V], n_active: usize, acc: &mut [[V; WEIGHT_BYTES]; STAGED]) {
        assert!(staged.len() >= STAGED * n_active);
        for (r, acc) in acc.iter_mut().enumerate() {
            for b0 in (0..WEIGHT_BYTES).step_by(8) {
                // SAFETY: AVX2 and GFNI are enabled at compile time (module cfg), and
                // `staged_index(r, a, n_active) < STAGED * n_active <= staged.len()` (asserted).
                unsafe {
                    let mut a8 = [_mm256_setzero_si256(); 8];
                    for (a, m) in self.matrices.iter().enumerate() {
                        let column = staged.get_unchecked(staged_index(r, a, n_active));
                        for (o, ao) in a8.iter_mut().enumerate() {
                            let g = _mm256_gf2p8affine_epi64_epi8(*column, _mm256_set1_epi64x(m[b0 + o] as i64), 0);
                            *ao = _mm256_xor_si256(*ao, g);
                        }
                    }
                    acc[b0..b0 + 8].copy_from_slice(&a8);
                }
            }
        }
    }

    /// Phase 2 with AVX-512: processes two staged register pairs (128 bytes) per weight matrix broadcast
    /// across 8 weight bytes at a time, halving matrix loads/broadcasts, then transposes straight into `out`.
    #[cfg(all(target_feature = "avx512f", target_feature = "avx512bw"))]
    #[allow(dead_code)]
    fn accumulate_and_store(&self, staged: &[V], n_active: usize, out: &mut [[u64; 2]; PAYLOAD_BITS]) {
        assert!(staged.len() >= STAGED * n_active);
        let matrices = &self.matrices;
        let mut pair = 0;
        while pair + 1 < STAGED / 2 {
            let r0 = 16 * (pair / 8) + pair % 8;
            let r1 = 16 * ((pair + 1) / 8) + (pair + 1) % 8;
            // SAFETY: AVX-512F/BW and GFNI are enabled at compile time; bounds asserted above.
            unsafe {
                let bc = |m: u64| _mm512_set1_epi64(m as i64);
                let mut sums0 = [_mm512_setzero_si512(); WEIGHT_BYTES];
                let mut sums1 = [_mm512_setzero_si512(); WEIGHT_BYTES];
                for b0 in (0..WEIGHT_BYTES).step_by(8) {
                    let mut s0 = [_mm512_setzero_si512(); 8];
                    let mut s1 = [_mm512_setzero_si512(); 8];
                    let mut a = 0;
                    while a + 1 < n_active {
                        let c00 = _mm512_loadu_si512(staged.as_ptr().add(staged_index(r0, a, n_active)).cast());
                        let c01 = _mm512_loadu_si512(staged.as_ptr().add(staged_index(r0, a + 1, n_active)).cast());
                        let c10 = _mm512_loadu_si512(staged.as_ptr().add(staged_index(r1, a, n_active)).cast());
                        let c11 = _mm512_loadu_si512(staged.as_ptr().add(staged_index(r1, a + 1, n_active)).cast());
                        let (m0, m1) = (&matrices[a], &matrices[a + 1]);
                        for o in 0..8 {
                            let bm0 = bc(m0[b0 + o]);
                            let bm1 = bc(m1[b0 + o]);
                            s0[o] = _mm512_ternarylogic_epi64::<0x96>(
                                s0[o],
                                _mm512_gf2p8affine_epi64_epi8::<0>(c00, bm0),
                                _mm512_gf2p8affine_epi64_epi8::<0>(c01, bm1),
                            );
                            s1[o] = _mm512_ternarylogic_epi64::<0x96>(
                                s1[o],
                                _mm512_gf2p8affine_epi64_epi8::<0>(c10, bm0),
                                _mm512_gf2p8affine_epi64_epi8::<0>(c11, bm1),
                            );
                        }
                        a += 2;
                    }
                    if a < n_active {
                        let c00 = _mm512_loadu_si512(staged.as_ptr().add(staged_index(r0, a, n_active)).cast());
                        let c10 = _mm512_loadu_si512(staged.as_ptr().add(staged_index(r1, a, n_active)).cast());
                        let m0 = &matrices[a];
                        for o in 0..8 {
                            let bm0 = bc(m0[b0 + o]);
                            s0[o] = _mm512_xor_si512(s0[o], _mm512_gf2p8affine_epi64_epi8::<0>(c00, bm0));
                            s1[o] = _mm512_xor_si512(s1[o], _mm512_gf2p8affine_epi64_epi8::<0>(c10, bm0));
                        }
                    }
                    sums0[b0..b0 + 8].copy_from_slice(&s0);
                    sums1[b0..b0 + 8].copy_from_slice(&s1);
                }
                primitives::bits::transpose_bytes16x16_per_lane512(&mut sums0);
                for (k, &sum) in sums0.iter().enumerate() {
                    _mm_storeu_si128(out[32 * r0 + k].as_mut_ptr().cast(), _mm512_castsi512_si128(sum));
                    _mm_storeu_si128(out[32 * r0 + 16 + k].as_mut_ptr().cast(), _mm512_extracti32x4_epi32::<1>(sum));
                    _mm_storeu_si128(out[32 * (r0 + 8) + k].as_mut_ptr().cast(), _mm512_extracti32x4_epi32::<2>(sum));
                    _mm_storeu_si128(out[32 * (r0 + 8) + 16 + k].as_mut_ptr().cast(), _mm512_extracti32x4_epi32::<3>(sum));
                }
                primitives::bits::transpose_bytes16x16_per_lane512(&mut sums1);
                for (k, &sum) in sums1.iter().enumerate() {
                    _mm_storeu_si128(out[32 * r1 + k].as_mut_ptr().cast(), _mm512_castsi512_si128(sum));
                    _mm_storeu_si128(out[32 * r1 + 16 + k].as_mut_ptr().cast(), _mm512_extracti32x4_epi32::<1>(sum));
                    _mm_storeu_si128(out[32 * (r1 + 8) + k].as_mut_ptr().cast(), _mm512_extracti32x4_epi32::<2>(sum));
                    _mm_storeu_si128(out[32 * (r1 + 8) + 16 + k].as_mut_ptr().cast(), _mm512_extracti32x4_epi32::<3>(sum));
                }
            }
            pair += 2;
        }
    }

    /// Inner 2-pair × 8-weight-byte GFNI outer-product loop using EVEX `{1to8}` memory-operand
    /// broadcasts (zero `vpbroadcastq` instructions, 24 ZMMs, zero spills, preserves 12× matrix reuse).
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "gfni"))]
    #[inline(always)]
    unsafe fn accum_2x8_bcst(
        p0: *const __m512i,
        p1: *const __m512i,
        m: *const u64,
        n_active: usize,
        s0: *mut __m512i,
        s1: *mut __m512i,
    ) {
        // SAFETY: AVX-512F/BW and GFNI are enabled; `p0`/`p1` cover `n_active` ZMMs and `m` covers
        // `n_active` rows strided by 128 bytes with 8 contiguous u64s at offset 0..64.
        unsafe {
            core::arch::asm!(
                "vpxord %xmm0, %xmm0, %xmm0",
                "vpxord %xmm1, %xmm1, %xmm1",
                "vpxord %xmm2, %xmm2, %xmm2",
                "vpxord %xmm3, %xmm3, %xmm3",
                "vpxord %xmm4, %xmm4, %xmm4",
                "vpxord %xmm5, %xmm5, %xmm5",
                "vpxord %xmm6, %xmm6, %xmm6",
                "vpxord %xmm7, %xmm7, %xmm7",
                "vpxord %xmm8, %xmm8, %xmm8",
                "vpxord %xmm9, %xmm9, %xmm9",
                "vpxord %xmm10, %xmm10, %xmm10",
                "vpxord %xmm11, %xmm11, %xmm11",
                "vpxord %xmm12, %xmm12, %xmm12",
                "vpxord %xmm13, %xmm13, %xmm13",
                "vpxord %xmm14, %xmm14, %xmm14",
                "vpxord %xmm15, %xmm15, %xmm15",
                "cmp $2, {n}",
                "jb 3f",
                ".p2align 4",
                "2:",
                "vmovdqu64 ({p0}), %zmm16",
                "vmovdqu64 64({p0}), %zmm17",
                "vmovdqu64 ({p1}), %zmm18",
                "vmovdqu64 64({p1}), %zmm19",
                // o = 0
                "vgf2p8affineqb $0, 0({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 128({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 0({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 128({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm0",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm8",
                // o = 1
                "vgf2p8affineqb $0, 8({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 136({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 8({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 136({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm1",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm9",
                // o = 2
                "vgf2p8affineqb $0, 16({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 144({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 16({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 144({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm2",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm10",
                // o = 3
                "vgf2p8affineqb $0, 24({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 152({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 24({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 152({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm3",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm11",
                // o = 4
                "vgf2p8affineqb $0, 32({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 160({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 32({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 160({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm4",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm12",
                // o = 5
                "vgf2p8affineqb $0, 40({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 168({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 40({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 168({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm5",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm13",
                // o = 6
                "vgf2p8affineqb $0, 48({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 176({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 48({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 176({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm6",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm14",
                // o = 7
                "vgf2p8affineqb $0, 56({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 184({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 56({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 184({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm7",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm15",
                "add $128, {p0}",
                "add $128, {p1}",
                "add $256, {m}",
                "sub $2, {n}",
                "cmp $2, {n}",
                "jae 2b",
                "3:",
                "test {n}, {n}",
                "jz 4f",
                "vmovdqu64 ({p0}), %zmm16",
                "vmovdqu64 ({p1}), %zmm18",
                "vgf2p8affineqb $0, 0({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 0({m}){{1to8}}, %zmm18, %zmm22",
                "vpxorq %zmm20, %zmm0, %zmm0",
                "vpxorq %zmm22, %zmm8, %zmm8",
                "vgf2p8affineqb $0, 8({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 8({m}){{1to8}}, %zmm18, %zmm22",
                "vpxorq %zmm20, %zmm1, %zmm1",
                "vpxorq %zmm22, %zmm9, %zmm9",
                "vgf2p8affineqb $0, 16({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 16({m}){{1to8}}, %zmm18, %zmm22",
                "vpxorq %zmm20, %zmm2, %zmm2",
                "vpxorq %zmm22, %zmm10, %zmm10",
                "vgf2p8affineqb $0, 24({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 24({m}){{1to8}}, %zmm18, %zmm22",
                "vpxorq %zmm20, %zmm3, %zmm3",
                "vpxorq %zmm22, %zmm11, %zmm11",
                "vgf2p8affineqb $0, 32({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 32({m}){{1to8}}, %zmm18, %zmm22",
                "vpxorq %zmm20, %zmm4, %zmm4",
                "vpxorq %zmm22, %zmm12, %zmm12",
                "vgf2p8affineqb $0, 40({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 40({m}){{1to8}}, %zmm18, %zmm22",
                "vpxorq %zmm20, %zmm5, %zmm5",
                "vpxorq %zmm22, %zmm13, %zmm13",
                "vgf2p8affineqb $0, 48({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 48({m}){{1to8}}, %zmm18, %zmm22",
                "vpxorq %zmm20, %zmm6, %zmm6",
                "vpxorq %zmm22, %zmm14, %zmm14",
                "vgf2p8affineqb $0, 56({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 56({m}){{1to8}}, %zmm18, %zmm22",
                "vpxorq %zmm20, %zmm7, %zmm7",
                "vpxorq %zmm22, %zmm15, %zmm15",
                "4:",
                "vmovdqu64 %zmm0, 0({s0})",
                "vmovdqu64 %zmm1, 64({s0})",
                "vmovdqu64 %zmm2, 128({s0})",
                "vmovdqu64 %zmm3, 192({s0})",
                "vmovdqu64 %zmm4, 256({s0})",
                "vmovdqu64 %zmm5, 320({s0})",
                "vmovdqu64 %zmm6, 384({s0})",
                "vmovdqu64 %zmm7, 448({s0})",
                "vmovdqu64 %zmm8, 0({s1})",
                "vmovdqu64 %zmm9, 64({s1})",
                "vmovdqu64 %zmm10, 128({s1})",
                "vmovdqu64 %zmm11, 192({s1})",
                "vmovdqu64 %zmm12, 256({s1})",
                "vmovdqu64 %zmm13, 320({s1})",
                "vmovdqu64 %zmm14, 384({s1})",
                "vmovdqu64 %zmm15, 448({s1})",
                p0 = inout(reg) p0 => _,
                p1 = inout(reg) p1 => _,
                m = inout(reg) m => _,
                n = inout(reg) n_active => _,
                s0 = in(reg) s0,
                s1 = in(reg) s1,
                out("zmm0") _, out("zmm1") _, out("zmm2") _, out("zmm3") _,
                out("zmm4") _, out("zmm5") _, out("zmm6") _, out("zmm7") _,
                out("zmm8") _, out("zmm9") _, out("zmm10") _, out("zmm11") _,
                out("zmm12") _, out("zmm13") _, out("zmm14") _, out("zmm15") _,
                out("zmm16") _, out("zmm17") _, out("zmm18") _, out("zmm19") _,
                out("zmm20") _, out("zmm21") _, out("zmm22") _, out("zmm23") _,
                options(att_syntax, nostack),
            );
        }
    }

    /// View the byte maps as 16 x 200 and the staged pairs as 200 x 24.
    /// Strassen's seven products work here because a zero-bias GFNI
    /// instruction is bilinear over F2 in the map and the staged bytes.
    /// All blocks in the layer share these left operands.
    #[cfg(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
    fn pack_panels(matrices: &[[u64; 16]]) -> Vec<[u64; 8]> {
        if matrices.len() != 200 {
            return Vec::new();
        }
        let mut panels = vec![[0; 8]; 700];
        for i in 0..100 {
            for k in 0..8 {
                let (a, b) = (matrices[i][k], matrices[i + 100][k]);
                let (c, d) = (matrices[i][k + 8], matrices[i + 100][k + 8]);
                for (t, value) in [c ^ d, d, b ^ d, a ^ b, a, c ^ a, a ^ d].into_iter().enumerate() {
                    panels[100 * t + i][k] = value;
                }
            }
        }
        panels
    }

    /// Dense specialization of accum_2x8_bcst. Two staged columns, 100
    /// terms, eight tightly packed weight maps per term. A mixed right
    /// operand adds one load-XOR per eight GFNI instructions.
    #[cfg(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
    #[inline(always)]
    unsafe fn dense_panel<const MIX: bool>(
        p0: *const __m512i,
        p1: *const __m512i,
        offset: usize,
        m: *const u64,
        s0: *mut __m512i,
        s1: *mut __m512i,
    ) {
        // SAFETY: p0 and p1 each cover 100 unaligned ZMMs, also at
        // +offset bytes when MIX. m covers 800 words. Each destination
        // receives eight ZMMs and does not overlap either input.
        unsafe {
            core::arch::asm!(
                "vpxord %xmm0, %xmm0, %xmm0",
                "vpxord %xmm1, %xmm1, %xmm1",
                "vpxord %xmm2, %xmm2, %xmm2",
                "vpxord %xmm3, %xmm3, %xmm3",
                "vpxord %xmm4, %xmm4, %xmm4",
                "vpxord %xmm5, %xmm5, %xmm5",
                "vpxord %xmm6, %xmm6, %xmm6",
                "vpxord %xmm7, %xmm7, %xmm7",
                "vpxord %xmm8, %xmm8, %xmm8",
                "vpxord %xmm9, %xmm9, %xmm9",
                "vpxord %xmm10, %xmm10, %xmm10",
                "vpxord %xmm11, %xmm11, %xmm11",
                "vpxord %xmm12, %xmm12, %xmm12",
                "vpxord %xmm13, %xmm13, %xmm13",
                "vpxord %xmm14, %xmm14, %xmm14",
                "vpxord %xmm15, %xmm15, %xmm15",
                ".p2align 4",
                "2:",
                "vmovdqu64 ({p0}), %zmm16",
                "vmovdqu64 64({p0}), %zmm17",
                "vmovdqu64 ({p1}), %zmm18",
                "vmovdqu64 64({p1}), %zmm19",
                ".if {mix}",
                "vpxorq ({p0},{offset}), %zmm16, %zmm16",
                "vpxorq 64({p0},{offset}), %zmm17, %zmm17",
                "vpxorq ({p1},{offset}), %zmm18, %zmm18",
                "vpxorq 64({p1},{offset}), %zmm19, %zmm19",
                ".endif",
                // o = 0
                "vgf2p8affineqb $0, 0({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 64({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 0({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 64({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm0",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm8",
                // o = 1
                "vgf2p8affineqb $0, 8({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 72({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 8({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 72({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm1",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm9",
                // o = 2
                "vgf2p8affineqb $0, 16({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 80({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 16({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 80({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm2",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm10",
                // o = 3
                "vgf2p8affineqb $0, 24({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 88({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 24({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 88({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm3",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm11",
                // o = 4
                "vgf2p8affineqb $0, 32({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 96({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 32({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 96({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm4",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm12",
                // o = 5
                "vgf2p8affineqb $0, 40({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 104({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 40({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 104({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm5",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm13",
                // o = 6
                "vgf2p8affineqb $0, 48({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 112({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 48({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 112({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm6",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm14",
                // o = 7
                "vgf2p8affineqb $0, 56({m}){{1to8}}, %zmm16, %zmm20",
                "vgf2p8affineqb $0, 120({m}){{1to8}}, %zmm17, %zmm21",
                "vgf2p8affineqb $0, 56({m}){{1to8}}, %zmm18, %zmm22",
                "vgf2p8affineqb $0, 120({m}){{1to8}}, %zmm19, %zmm23",
                "vpternlogq $0x96, %zmm21, %zmm20, %zmm7",
                "vpternlogq $0x96, %zmm23, %zmm22, %zmm15",
                "add $128, {p0}",
                "add $128, {p1}",
                "add $128, {m}",
                "dec {n}",
                "jnz 2b",
                "vmovdqu64 %zmm0, 0({s0})",
                "vmovdqu64 %zmm1, 64({s0})",
                "vmovdqu64 %zmm2, 128({s0})",
                "vmovdqu64 %zmm3, 192({s0})",
                "vmovdqu64 %zmm4, 256({s0})",
                "vmovdqu64 %zmm5, 320({s0})",
                "vmovdqu64 %zmm6, 384({s0})",
                "vmovdqu64 %zmm7, 448({s0})",
                "vmovdqu64 %zmm8, 0({s1})",
                "vmovdqu64 %zmm9, 64({s1})",
                "vmovdqu64 %zmm10, 128({s1})",
                "vmovdqu64 %zmm11, 192({s1})",
                "vmovdqu64 %zmm12, 256({s1})",
                "vmovdqu64 %zmm13, 320({s1})",
                "vmovdqu64 %zmm14, 384({s1})",
                "vmovdqu64 %zmm15, 448({s1})",
                p0 = inout(reg) p0 => _,
                p1 = inout(reg) p1 => _,
                m = inout(reg) m => _,
                n = inout(reg) 50usize => _,
                mix = const MIX as usize,
                offset = in(reg) offset,
                s0 = in(reg) s0,
                s1 = in(reg) s1,
                out("zmm0") _, out("zmm1") _, out("zmm2") _, out("zmm3") _,
                out("zmm4") _, out("zmm5") _, out("zmm6") _, out("zmm7") _,
                out("zmm8") _, out("zmm9") _, out("zmm10") _, out("zmm11") _,
                out("zmm12") _, out("zmm13") _, out("zmm14") _, out("zmm15") _,
                out("zmm16") _, out("zmm17") _, out("zmm18") _, out("zmm19") _,
                out("zmm20") _, out("zmm21") _, out("zmm22") _, out("zmm23") _,
                options(att_syntax, nostack),
            );
        }
    }

    #[cfg(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
    #[inline(always)]
    unsafe fn dense_sums(&self, p: *const __m512i) -> [[__m512i; 16]; 4] {
        // Four adjacent columns. The quadrants e,f,g,h start at ZMM
        // offsets 0,400,100,500. The other column is always 200 away.
        // SAFETY: caller supplies 800 consecutive staged ZMMs and the
        // seven packed panels. Each reduction writes both output rows.
        unsafe {
            let mut products = core::mem::MaybeUninit::<[[[__m512i; 8]; 2]; 7]>::uninit();
            let out = products.as_mut_ptr().cast::<__m512i>();
            let m = self.panels.as_ptr().cast::<u64>();
            // M2 M4 M7 M5 M3 M6 M1. Consecutive panels share a staged
            // quadrant, so the next scan can reuse the same 12,800 bytes.
            for (t, (start, delta)) in [(0, 0), (0, 100), (100, 400), (500, 0), (400, 100), (0, 400), (0, 500)]
                .into_iter().enumerate()
            {
                let q = p.add(start);
                let maps = m.add(t * 800);
                let dest = out.add(t * 16);
                if delta == 0 {
                    Self::dense_panel::<false>(q, q.add(200), 0, maps, dest, dest.add(8));
                } else {
                    Self::dense_panel::<true>(q, q.add(200), delta * 64, maps, dest, dest.add(8));
                }
            }
            let [m2, m4, m7, m5, m3, m6, m1] = products.assume_init_ref();
            let mut sums = [[_mm512_setzero_si512(); 16]; 4];
            for j in 0..2 {
                for k in 0..8 {
                    let x = _mm512_xor_si512(m1[j][k], m4[j][k]);
                    let y = _mm512_xor_si512(m1[j][k], m2[j][k]);
                    sums[j][k] = _mm512_ternarylogic_epi64::<0x96>(x, m5[j][k], m7[j][k]);
                    sums[j][k + 8] = _mm512_xor_si512(m2[j][k], m4[j][k]);
                    sums[j + 2][k] = _mm512_xor_si512(m3[j][k], m5[j][k]);
                    sums[j + 2][k + 8] = _mm512_ternarylogic_epi64::<0x96>(y, m3[j][k], m6[j][k]);
                }
            }
            sums
        }
    }

    /// Fused Phase 2 + `transpose_bytes16x16_per_lane512` + 4-wide Karatsuba CLMUL accumulation
    /// directly into `acc` (precomputing `w_v` and `w_s` once per block, linear `p0`/`p1` pointers +
    /// EVEX `{1to8}` broadcast GFNI loop, and transposing/accumulating `sums0` before `sums1`).
    #[cfg(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
    fn accumulate_and_weight(&self, staged: &[V], n_active: usize, w: F128, acc: &mut WeightedAcc) {
        assert!(staged.len() >= STAGED * n_active);
        assert!(acc.slots.len() >= WeightedAcc::SLOTS);
        assert!(self.matrices.len() >= n_active);
        let matrices = &self.matrices;
        // SAFETY: AVX-512F/BW/VPCLMULQDQ/GFNI enabled at compile time; bounds asserted above.
        unsafe {
            let [w0, w1] = w.to_limbs();
            let w_v = _mm512_broadcast_i32x4(_mm_set_epi64x(w1 as i64, w0 as i64));
            let w_s = _mm512_set1_epi64((w0 ^ w1) as i64);
            if n_active == 200 {
                const { assert!(STAGED == 48 && WEIGHT_BYTES == 16) };
                assert_eq!(self.panels.len(), 700);
                for base in (0..24).step_by(4) {
                    // staged_index(16*(j/8)+j%8, a, 200) = 2*(200*j+a).
                    // Each pair holds two Vs and all assembly loads are unaligned.
                    let p = staged.as_ptr().add(2 * 200 * base).cast::<__m512i>();
                    let mut sums = self.dense_sums(p);
                    for (j, row) in sums.iter_mut().enumerate() {
                        primitives::bits::transpose_bytes16x16_per_lane512(row);
                        let dst = &mut acc.slots[16 * (base + j)..][..16];
                        for k in 0..16 {
                            let v = row[k];
                            let vs = _mm512_xor_si512(v, _mm512_shuffle_epi32::<0x4E>(v));
                            dst[k][0] = _mm512_xor_si512(dst[k][0], _mm512_clmulepi64_epi128::<0x00>(v, w_v));
                            dst[k][1] = _mm512_xor_si512(dst[k][1], _mm512_clmulepi64_epi128::<0x11>(v, w_v));
                            dst[k][2] = _mm512_xor_si512(dst[k][2], _mm512_clmulepi64_epi128::<0x00>(vs, w_s));
                        }
                    }
                }
                return;
            }
            let m_base = matrices.as_ptr().cast::<u64>();
            let mut pair = 0;
            while pair + 1 < STAGED / 2 {
                let r0 = 16 * (pair / 8) + pair % 8;
                let r1 = 16 * ((pair + 1) / 8) + (pair + 1) % 8;
                let p0 = staged.as_ptr().add(staged_index(r0, 0, n_active)).cast::<__m512i>();
                let p1 = staged.as_ptr().add(staged_index(r1, 0, n_active)).cast::<__m512i>();
                let mut sums0 = [const { core::mem::MaybeUninit::<__m512i>::uninit() }; WEIGHT_BYTES];
                let mut sums1 = [const { core::mem::MaybeUninit::<__m512i>::uninit() }; WEIGHT_BYTES];
                for b0 in (0..WEIGHT_BYTES).step_by(8) {
                    Self::accum_2x8_bcst(
                        p0,
                        p1,
                        m_base.add(b0),
                        n_active,
                        sums0.as_mut_ptr().add(b0).cast::<__m512i>(),
                        sums1.as_mut_ptr().add(b0).cast::<__m512i>(),
                    );
                }
                // SAFETY: all 16 entries of `sums0` and `sums1` were written in the loop above.
                let sums0 = &mut *sums0.as_mut_ptr().cast::<[__m512i; WEIGHT_BYTES]>();
                let sums1 = &mut *sums1.as_mut_ptr().cast::<[__m512i; WEIGHT_BYTES]>();
                primitives::bits::transpose_bytes16x16_per_lane512(sums0);
                let dst0 = &mut acc.slots[pair * 16..(pair + 1) * 16];
                for k in 0..16 {
                    let v = sums0[k];
                    let v_s = _mm512_xor_si512(v, _mm512_shuffle_epi32::<0x4E>(v));
                    dst0[k][0] = _mm512_xor_si512(dst0[k][0], _mm512_clmulepi64_epi128::<0x00>(v, w_v));
                    dst0[k][1] = _mm512_xor_si512(dst0[k][1], _mm512_clmulepi64_epi128::<0x11>(v, w_v));
                    dst0[k][2] = _mm512_xor_si512(dst0[k][2], _mm512_clmulepi64_epi128::<0x00>(v_s, w_s));
                }
                primitives::bits::transpose_bytes16x16_per_lane512(sums1);
                let dst1 = &mut acc.slots[(pair + 1) * 16..(pair + 2) * 16];
                for k in 0..16 {
                    let v = sums1[k];
                    let v_s = _mm512_xor_si512(v, _mm512_shuffle_epi32::<0x4E>(v));
                    dst1[k][0] = _mm512_xor_si512(dst1[k][0], _mm512_clmulepi64_epi128::<0x00>(v, w_v));
                    dst1[k][1] = _mm512_xor_si512(dst1[k][1], _mm512_clmulepi64_epi128::<0x11>(v, w_v));
                    dst1[k][2] = _mm512_xor_si512(dst1[k][2], _mm512_clmulepi64_epi128::<0x00>(v_s, w_s));
                }
                pair += 2;
            }
        }
    }

    /// The accumulators as field elements: register `r`'s accumulator `b` byte `n` is byte `b` of
    /// payload bit `32 r + n`'s sum.
    #[cfg(not(all(target_feature = "avx512f", target_feature = "avx512bw")))]
    fn to_field_elements(acc: &[[V; WEIGHT_BYTES]; STAGED], out: &mut [[u64; 2]; PAYLOAD_BITS]) {
        for (r, acc) in acc.iter().enumerate() {
            // SAFETY: AVX2 is enabled at compile time; each store writes one 16-byte `[u64; 2]` entry.
            unsafe {
                let mut sums = *acc;
                primitives::bits::transpose_bytes16x16_per_lane256(&mut sums);
                // sums[k] lane l: the 16 bytes of payload bit 32 r + 16 l + k.
                for (k, &sum) in sums.iter().enumerate() {
                    let halves = [_mm256_castsi256_si128(sum), _mm256_extracti128_si256::<1>(sum)];
                    for (l, v) in halves.into_iter().enumerate() {
                        _mm_storeu_si128(out[32 * r + 16 * l + k].as_mut_ptr().cast(), v);
                    }
                }
            }
        }
    }
}
