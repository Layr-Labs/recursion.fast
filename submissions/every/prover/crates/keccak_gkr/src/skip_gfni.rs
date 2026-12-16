//! The four bit-level rounds' sums over a block, on residues (GFNI, with AVX-512 or AVX2): per
//! [`slot`], the polynomial [`skip_row`](crate::kernels::skip_row) sums over the block.
//!
//! A row's term `w[x] e[x + 1] e[x + 2]`, a weight of 128 coefficients times two embeddings of 24,
//! has degree at most `127 + 23 + 23 = 173`, and so has a block's sum. A binary polynomial of degree
//! below 192 is fixed by its residues modulo 24 distinct irreducibles of degree 8, whose product has
//! degree 192. Its residue modulo one is its value at a root in GF(2^8), the field of GF2P8MULB: a
//! byte, where a sum is a XOR and a product a byte product. Of the 30 irreducibles of degree 8,
//! [`POWERS`] takes a root of 24, three registers of eight with AVX-512, six of four with AVX2.
//!
//! So nothing is a carry-less product: affine byte maps send the witness's bytes and the weights' to
//! residues ([`EVAL`], [`WEIGHT`]), and a slot's products are byte products. Once a block, a slot's
//! residues are summed over its eight slices and affine byte maps send them back to coefficients
//! ([`CRT`], the inverse of the residue map).

use core::arch::x86_64::*;

use primitives::hash::positions::row_positions;
use verifier::keccak::{BITS, EMBED_BITS};

use crate::kernels::{GROUP, SLOTS, slot};
use crate::rmfe::RMFE;
use crate::witness::BLOCK_WORDS;

cfg_select! {
    target_feature = "avx512f" => { type V = __m512i; }
    _ => { type V = __m256i; }
}
/// Quadwords of a [`V`].
const LANES: usize = size_of::<V>() / 8;

/// Points a polynomial is held at.
const POINTS: usize = 24;
const _: () = assert!(
    127 + 2 * (EMBED_BITS - 1) < 8 * POINTS,
    "a slot's sum has more coefficients than the points fix"
);
/// Registers of a value: a point to a quadword, a slice to a byte.
const RESIDUES: usize = POINTS / LANES;
/// Words of a block's sum at a slot, a polynomial of fewer than `8 * POINTS` coefficients.
const WORDS: usize = POINTS / 8;

/// `$zmm` with AVX-512, else `$ymm`.
macro_rules! width {
    ($zmm:expr, $ymm:expr $(,)?) => {
        // SAFETY: the module's cfg enables AVX2 and GFNI, and the AVX-512 arm's AVX-512F.
        unsafe {
            cfg_select! {
                target_feature = "avx512f" => { $zmm }
                _ => { $ymm }
            }
        }
    };
}

/// `x` in every quadword.
#[inline(always)]
fn splat(x: u64) -> V {
    width!(_mm512_set1_epi64(x as i64), _mm256_set1_epi64x(x as i64))
}

#[inline(always)]
fn load(words: &[u64; LANES]) -> V {
    let p = words.as_ptr().cast();
    // SAFETY (with `width!`'s): `p` is to one `V`, which an unaligned load reads.
    width!(_mm512_loadu_si512(p), _mm256_loadu_si256(p))
}

#[inline(always)]
fn store(v: V) -> [u64; LANES] {
    let mut words = [0; LANES];
    let p = words.as_mut_ptr().cast();
    // SAFETY (with `width!`'s): `p` is to one `V`, which an unaligned store writes.
    width!(_mm512_storeu_si512(p, v), _mm256_storeu_si256(p, v));
    words
}

#[inline(always)]
fn xor(a: V, b: V) -> V {
    width!(_mm512_xor_si512(a, b), _mm256_xor_si256(a, b))
}

/// Each byte of `bytes` through the affine byte map of its quadword of `matrices`.
#[inline(always)]
fn map(bytes: V, matrices: V) -> V {
    width!(
        _mm512_gf2p8affine_epi64_epi8(bytes, matrices, 0),
        _mm256_gf2p8affine_epi64_epi8(bytes, matrices, 0),
    )
}

/// The byte products.
#[inline(always)]
fn mul(a: V, b: V) -> V {
    width!(_mm512_gf2p8mul_epi8(a, b), _mm256_gf2p8mul_epi8(a, b))
}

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

/// The byte power `base^exp` in `GF(2^8)` modulo `x^8 + x^4 + x^3 + x + 1`.
const fn gf_pow(mut base: u8, mut exp: usize) -> u8 {
    let mut acc = 1u8;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = gf_mul(acc, base);
        }
        base = gf_mul(base, base);
        exp >>= 1;
    }
    acc
}

/// Inverse lookup table in `GF(2^8)` (`GF_INV[0] = 0`).
const GF_INV: [u8; 256] = {
    let mut t = [0u8; 256];
    let mut i = 1usize;
    while i < 256 {
        t[i] = gf_pow(i as u8, 254);
        i += 1;
    }
    t
};

/// Affine byte map for squaring `x -> x^2` in `GF(2^8)` (`0x11b`).
const SQ_MAT: u64 = {
    let mut imgs = [0u8; 8];
    let mut b = 0;
    while b < 8 {
        let x = 1u8 << b;
        imgs[b] = gf_mul(x, x);
        b += 1;
    }
    byte_map(imgs)
};

/// Affine byte map for square root `x -> x^{128}` in `GF(2^8)` (`0x11b`).
const SQRT_MAT: u64 = {
    let mut imgs = [0u8; 8];
    let mut b = 0;
    while b < 8 {
        imgs[b] = gf_pow(1u8 << b, 128);
        b += 1;
    }
    byte_map(imgs)
};

const _: () = assert!(SQ_MAT == 0x51d0_22f0_9460_28c0 && SQRT_MAT == 0xa90e_384a_820a_2aaa);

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

/// A GF(2)-linear map from a byte to a byte per point (or per byte of a polynomial), as affine
/// byte maps: quadword `k` of register `m` is the matrix to byte `LANES * m + k`, which a register
/// applies to eight bytes at once.
type Maps = [[u64; LANES]; RESIDUES];

/// `EVAL[h]` sends byte `h` of a pack to the residues of its share of the pack's embedding.
const EVAL: [Maps; 2] = {
    let mut maps = [[[0u64; LANES]; RESIDUES]; 2];
    let mut h = 0;
    while h < 2 {
        let mut i = 0;
        while i < POINTS {
            let mut images = [0u8; 8];
            let mut c = 0;
            while c < 8 * EMBED_BITS {
                let (b, n) = (c / EMBED_BITS, c % EMBED_BITS);
                if RMFE.emb[8 * h + b] >> n & 1 == 1 {
                    images[b] ^= POWERS[i][n];
                }
                c += 1;
            }
            maps[h][i / LANES][i % LANES] = byte_map(images);
            i += 1;
        }
        h += 1;
    }
    maps
};

/// `WEIGHT[a]` sends byte `a` of a weight, a polynomial of 128 coefficients, to its residues.
const WEIGHT: [Maps; 16] = {
    let mut maps = [[[0u64; LANES]; RESIDUES]; 16];
    let mut a = 0;
    while a < 16 {
        let mut i = 0;
        while i < POINTS {
            let mut images = [0u8; 8];
            let mut b = 0;
            while b < 8 {
                images[b] = POWERS[i][8 * a + b];
                b += 1;
            }
            maps[a][i / LANES][i % LANES] = byte_map(images);
            i += 1;
        }
        a += 1;
    }
    maps
};

/// `CRT[i]` sends the residue at point `i` to the bytes of the polynomial of fewer than
/// `8 * POINTS` coefficients with that residue and zero at the other points: column `i` of the
/// inverse of the residue map on such polynomials, by Gauss-Jordan elimination.
const CRT: [Maps; POINTS] = inverse_map::<192>();

// N rows and columns, rounded up to three words for either representation.
// For N=176 the unused coefficients of the third word remain zero.
const fn inverse_map<const N: usize>() -> [Maps; POINTS] {
    // Row `8 i + t` sends a polynomial to bit `t` of its residue at point `i`, beside the row of
    // the identity that the row operations turn into the inverse's.
    let mut rows = [[0u64; 2 * WORDS]; N];
    let mut r = 0;
    while r < N {
        let mut n = 0;
        while n < N {
            rows[r][n / 64] |= ((POWERS[r / 8][n] >> (r % 8) & 1) as u64) << (n % 64);
            n += 1;
        }
        rows[r][WORDS + r / 64] |= 1 << (r % 64);
        r += 1;
    }
    let mut c = 0;
    while c < N {
        let mut p = c;
        while rows[p][c / 64] >> (c % 64) & 1 == 0 {
            p += 1;
        }
        let pivot = rows[p];
        rows.swap(p, c);
        let mut r = 0;
        while r < N {
            if r != c && rows[r][c / 64] >> (c % 64) & 1 == 1 {
                let mut k = 0;
                while k < 2 * WORDS {
                    rows[r][k] ^= pivot[k];
                    k += 1;
                }
            }
            r += 1;
        }
        c += 1;
    }
    // Row `n` sends the residues to coefficient `n`: bit `n % 8` of byte `n / 8`, which a map
    // reads off matrix byte `7 - n % 8`.
    let mut maps = [[[0u64; LANES]; RESIDUES]; POINTS];
    let mut n = 0;
    while n < N {
        let mut r = 0;
        while r < N {
            let bit = rows[n][WORDS + r / 64] >> (r % 64) & 1;
            maps[r / 8][n / 8 / LANES][n / 8 % LANES] |= bit << (8 * (7 - n % 8) + r % 8);
            r += 1;
        }
        n += 1;
    }
    maps
}

/// The bytes an affine byte map `x` sends to the transpose of `x`: byte `7 - t` of
/// `map(splat(COLUMNS), x)` holds bit `t` of each byte of `x`.
const COLUMNS: u64 = 0x0102_0408_1020_4080;

/// Eight rows of 32 bytes, transposed: byte `z` of quadword `b` is byte `b` of row `z`. Three
/// rounds of interleaving, of bytes, pairs and fours, leave each 128-bit half in its own place.
#[inline(always)]
fn transpose_bytes(rows: [[u64; 4]; 8]) -> [u64; 32] {
    // SAFETY: AVX2 is enabled at compile time (the module's cfg); each load is of a row, and each
    // store of a half register into two of the 32 words.
    unsafe {
        let rows: [__m256i; 8] = rows.map(|row| _mm256_loadu_si256(row.as_ptr().cast()));
        let a: [__m256i; 8] = std::array::from_fn(|i| {
            if i % 2 == 0 {
                _mm256_unpacklo_epi8(rows[i], rows[i + 1])
            } else {
                _mm256_unpackhi_epi8(rows[i - 1], rows[i])
            }
        });
        // `b[4 r + c]`, in lane `l`: bytes `16 l + 4 c ..` of rows `4 r ..`.
        let b: [__m256i; 8] = std::array::from_fn(|i| {
            let (r, c) = (i / 4, i % 4);
            let (x, y) = (a[4 * r + c / 2], a[4 * r + 2 + c / 2]);
            if c % 2 == 0 {
                _mm256_unpacklo_epi16(x, y)
            } else {
                _mm256_unpackhi_epi16(x, y)
            }
        });
        // Register `d` holds bytes `2 d, 2 d + 1` of the rows, then bytes `16 + 2 d, 17 + 2 d`.
        let mut out = [0u64; 32];
        for d in 0..8 {
            let (x, y) = (b[d / 2], b[4 + d / 2]);
            let v = if d % 2 == 0 {
                _mm256_unpacklo_epi32(x, y)
            } else {
                _mm256_unpackhi_epi32(x, y)
            };
            _mm256_storeu2_m128i(
                out.as_mut_ptr().add(16 + 2 * d).cast(),
                out.as_mut_ptr().add(2 * d).cast(),
                v,
            );
        }
        out
    }
}

/// Eight rows of 64 bytes (both halves of 8 consecutive positions), transposed simultaneously:
/// Keep each final unpack intact. In vector d, quarter 2*half+q/8
/// contains the two words of pack q (d = q%8) in this half.
#[inline(always)]
fn transpose_bytes_both(rows: &[[u64; 8]]) -> PackedRows {
    #[cfg(all(target_feature = "avx512f", target_feature = "avx512bw"))]
    // SAFETY: AVX-512F/BW enabled at compile time; `rows.len() >= 8`.
    unsafe {
        let r: [__m512i; 8] = std::array::from_fn(|i| _mm512_loadu_si512(rows[i].as_ptr().cast()));
        let a: [__m512i; 8] = std::array::from_fn(|i| {
            if i % 2 == 0 {
                _mm512_unpacklo_epi8(r[i], r[i + 1])
            } else {
                _mm512_unpackhi_epi8(r[i - 1], r[i])
            }
        });
        let b: [__m512i; 8] = std::array::from_fn(|i| {
            let (rr, c) = (i / 4, i % 4);
            let (x, y) = (a[4 * rr + c / 2], a[4 * rr + 2 + c / 2]);
            if c % 2 == 0 {
                _mm512_unpacklo_epi16(x, y)
            } else {
                _mm512_unpackhi_epi16(x, y)
            }
        });
        PackedRows(std::array::from_fn(|d| {
            let (x, y) = (b[d / 2], b[4 + d / 2]);
            let v = if d % 2 == 0 {
                _mm512_unpacklo_epi32(x, y)
            } else {
                _mm512_unpackhi_epi32(x, y)
            };
            core::mem::transmute::<__m512i, [u64; 8]>(v)
        }))
    }
    #[cfg(not(all(target_feature = "avx512f", target_feature = "avx512bw")))]
    {
        let halves: [[u64; 32]; 2] = std::array::from_fn(|h| {
            transpose_bytes(std::array::from_fn(|i| std::array::from_fn(|j| rows[i][4*h+j])))
        });
        PackedRows(std::array::from_fn(|d| std::array::from_fn(|j| {
            halves[j / 4][2*d + (j%4)/2*16 + j%2]
        })))
    }
}

#[repr(align(64))]
struct PackedRows([[u64; 8]; 8]);

impl PackedRows {
    #[inline(always)]
    fn read(&self, half: usize, q: usize, h: usize) -> u64 {
        self.0[q & 7][4*half + 2*(q >> 3) + h]
    }
}

/// `acc += maps(b)` for each byte `b` of `bytes`, kept in `b`'s byte of every quadword.
#[inline(always)]
fn add_mapped(acc: &mut [V; RESIDUES], bytes: u64, maps: &Maps) {
    let bytes = splat(bytes);
    for (acc, matrices) in acc.iter_mut().zip(maps) {
        *acc = xor(*acc, map(bytes, load(matrices)));
    }
}

/// The factors of a slot's three products, `e[2], e[4], e[0]`, each followed by its cofactor.
const FACTORS: usize = 6;

/// [`extend_group`](crate::kernels::extend_group) on registers, for `F` groups at once:
/// `output(i, values)` takes output `i` of every group. The nine vectors of four are made one at a
/// time and passed straight to `output`, so nothing is stored.
#[inline(always)]
fn extend8<const F: usize>(v: &[[V; GROUP]; F], mut output: impl FnMut(usize, [V; F])) {
    for k in 0..9 {
        // Vector `k` of each group: one of its four, or a sum of them.
        let w: [[V; 4]; F] = std::array::from_fn(|f| {
            std::array::from_fn(|l| {
                let q = |k: usize| v[f][4 * k + l];
                match k {
                    0..4 => q(k),
                    4 => xor(q(0), q(1)),
                    5 => xor(q(2), q(3)),
                    6 => xor(q(0), q(2)),
                    7 => xor(q(1), q(3)),
                    _ => xor(xor(q(0), q(1)), xor(q(2), q(3))),
                }
            })
        });
        if k >= 4 {
            for l in 0..4 {
                output(4 * (k - 4) + l, w.map(|w| w[l]));
            }
        }
        let low = w.map(|w| [xor(w[0], w[1]), xor(w[2], w[3]), xor(w[0], w[2]), xor(w[1], w[3])]);
        for l in 0..4 {
            output(20 + 4 * k + l, low.map(|low| low[l]));
        }
        output(56 + k, low.map(|low| xor(low[0], low[1])));
    }
}

/// Per `(r, z, m)` precomputed factorization of the 5-term cyclic `chi` sum:
/// `Two6` factors it into 2 bilinear products + 1 deferred square using 6 byte multiplies per pack
/// (when `w[p], w[p+1], w[p+2]` are all nonzero, ~96% of rows); `Two` is the 7-multiply fallback
/// when only `w[p], w[p+2]` are nonzero; `Three` is the fallback when no pivot has both nonzero.
#[derive(Clone, Copy)]
pub enum RowPlan {
    Two6 {
        p: usize,
        w0: V,
        w2p: V,
        w4: V,
        c_a: V,
        c_ab: V,
        c_s: V,
    },
    Two {
        p: usize,
        w0: V,
        w2: V,
        w4: V,
        c_a: V,
        c_b: V,
        c_c: V,
        c_s: V,
    },
    Three([V; 5]),
}

fn try_inv_v(v: V) -> Option<V> {
    let mut ws = store(v);
    for w in &mut ws {
        let mut bs = w.to_le_bytes();
        for b in &mut bs {
            if *b == 0 {
                return None;
            }
            *b = GF_INV[*b as usize];
        }
        *w = u64::from_le_bytes(bs);
    }
    Some(load(&ws))
}

/// [`skip_row`](crate::kernels::skip_row) over every row and slice of a block, eight slices at a
/// time, on residues: a register holds a value of eight slices at `LANES` points, so the extension
/// is a sum of registers and a product of two values is [`RESIDUES`] byte products of registers.
pub struct SkipBlock {
    /// Per register of residues and slot, the slot's sum, the eight slices apart.
    acc: [[V; SLOTS]; RESIDUES],
    /// Deferred linear square accumulator `(half, m, q)` for `RowPlan::Two`, squared and extended once per block.
    linear_sq: [[[V; GROUP]; RESIDUES]; 2],
    /// Per slot, the block's sum.
    sums: [[u64; WORDS]; SLOTS],
    /// The [`FACTORS`]' residues on the group's packs, a register each.
    values: [[V; GROUP]; FACTORS],
    /// Precomputed per `(r * 8 + z / 8, m)` factorization plans.
    plans: std::sync::Arc<Vec<[RowPlan; RESIDUES]>>,
}

impl SkipBlock {
    /// Precompute the position weights' residues and `TwoProducts` factorization plans once per layer.
    pub fn prep_weights(weights: &[[u64; 2]]) -> std::sync::Arc<Vec<[RowPlan; RESIDUES]>> {
        let mut residues = vec![[splat(0); RESIDUES]; BITS / 8];
        for (residues, weights) in residues.iter_mut().zip(weights[..BITS].as_chunks::<8>().0) {
            let bytes = transpose_bytes(weights.map(|w| [w[0], w[1], 0, 0]));
            for (&bytes, maps) in bytes.iter().zip(&WEIGHT) {
                add_mapped(residues, bytes, maps);
            }
        }
        let sqrt_mat = splat(SQRT_MAT);
        let mut plans = Vec::with_capacity(40);
        for r in 0..5 {
            for z in (0..64).step_by(8) {
                let js = row_positions(r, z);
                let row_plans: [RowPlan; RESIDUES] = std::array::from_fn(|m| {
                    let w = js.map(|j| residues[j / 8][m]);
                    let invs: [Option<V>; 5] = std::array::from_fn(|x| try_inv_v(w[x]));
                    for p in 0..5 {
                        if let (Some(inv0), Some(inv1), Some(inv2)) =
                            (invs[p], invs[(p + 1) % 5], invs[(p + 2) % 5])
                        {
                            let w0 = w[p];
                            let w1 = w[(p + 1) % 5];
                            let w2 = w[(p + 2) % 5];
                            let w3 = w[(p + 3) % 5];
                            let w4 = w[(p + 4) % 5];
                            let c_a = mul(w1, inv0);
                            let c_b = mul(w3, inv2);
                            let c_ab = mul(c_a, c_b);
                            let w2p = mul(mul(w2, w0), inv1);
                            let c_s = map(mul(c_ab, w4), sqrt_mat);
                            return RowPlan::Two6 { p, w0, w2p, w4, c_a, c_ab, c_s };
                        }
                    }
                    for p in 0..5 {
                        if let (Some(inv0), Some(inv2)) = (invs[p], invs[(p + 2) % 5]) {
                            let w0 = w[p];
                            let w1 = w[(p + 1) % 5];
                            let w2 = w[(p + 2) % 5];
                            let w3 = w[(p + 3) % 5];
                            let w4 = w[(p + 4) % 5];
                            let c_a = mul(w1, inv0);
                            let c_b = mul(w3, inv2);
                            let c_c = mul(c_a, w4);
                            let c_s = map(mul(c_b, c_c), sqrt_mat);
                            return RowPlan::Two { p, w0, w2, w4, c_a, c_b, c_c, c_s };
                        }
                    }
                    RowPlan::Three(w)
                });
                plans.push(row_plans);
            }
        }
        std::sync::Arc::new(plans)
    }

    /// Build a thread's `SkipBlock` reusing precomputed weight plans.
    pub fn with_weights(plans: std::sync::Arc<Vec<[RowPlan; RESIDUES]>>) -> Box<Self> {
        Box::new(Self {
            acc: [[splat(0); SLOTS]; RESIDUES],
            linear_sq: [[[splat(0); GROUP]; RESIDUES]; 2],
            sums: [[0; WORDS]; SLOTS],
            values: [[splat(0); GROUP]; FACTORS],
            plans,
        })
    }

    /// For blocks summed at the position weights `weights`, as polynomials.
    #[allow(dead_code)]
    pub fn new(weights: &[[u64; 2]]) -> Box<Self> {
        Self::with_weights(Self::prep_weights(weights))
    }

    /// Sum a block: single-pass witness read transposing both halves simultaneously, 2-product `chi`
    /// with deferred linear square extension once per block.
    #[allow(dead_code)]
    pub fn run(&mut self, block: &[u64]) {
        self.accumulate_block(block);
        self.reconstruct();
    }

    /// Run `accumulate_block` and fuse CRT reconstruction directly with 4-wide AVX-512 VPCLMULQDQ
    /// accumulation against `g0`/`g1` into `acc` (eliminating `self.sums` scatter/gather and 130 scalar
    /// `add_mul` calls per block).
    #[cfg(all(target_feature = "avx512f", target_feature = "vpclmulqdq"))]
    #[inline(always)]
    fn post_crt_words(bytes: [V; 3]) -> [V; 3] {
        #[cfg(target_feature = "avx512vbmi")]
        unsafe {
            const INDEX: [u8; 64] = {
                let mut p = [0; 64];
                let mut i = 0;
                while i < 64 {
                    p[i] = (8 * (i % 8) + i / 8) as u8;
                    i += 1;
                }
                p
            };
            let index = _mm512_loadu_si512(INDEX.as_ptr().cast());
            bytes.map(|v| _mm512_permutexvar_epi8(index, v))
        }
        #[cfg(not(target_feature = "avx512vbmi"))]
        unsafe {
            let limbs = bytes.map(store);
            let words = transpose_bytes(std::array::from_fn(|z| [limbs[0][z], limbs[1][z], limbs[2][z], 0]));
            [
                _mm512_loadu_si512(words.as_ptr().cast()),
                _mm512_loadu_si512(words.as_ptr().add(8).cast()),
                _mm512_loadu_si512(words.as_ptr().add(16).cast()),
            ]
        }
    }

    #[cfg(all(target_feature = "avx512f", target_feature = "vpclmulqdq"))]
    pub fn run_and_accum(&mut self, block: &[u64], g0: [u64; 2], g1: [u64; 2], acc: &mut MixedAcc) {
        let active = [g0 != [0; 2], g1 != [0; 2]];
        if active[0] || active[1] {
            self.accumulate_block_active(block, active);
            self.reconstruct_and_accum(g0, g1, acc);
        }
    }

    #[inline(always)]
    fn accumulate_block(&mut self, block: &[u64]) {
        self.accumulate_block_active(block, [true, true]);
    }

    #[inline(always)]
    fn accumulate_block_active(&mut self, block: &[u64], active: [bool; 2]) {
        self.acc = [[splat(0); SLOTS]; RESIDUES];
        self.linear_sq = [[[splat(0); GROUP]; RESIDUES]; 2];
        for r in 0..5 {
            for z_idx in 0..8 {
                let z = 8 * z_idx;
                let js = row_positions(r, z);
                let mut staged = [const { core::mem::MaybeUninit::<PackedRows>::uninit() }; 5];
                for (b, &j) in staged.iter_mut().zip(&js) {
                    let rows = block[BLOCK_WORDS * j..][..8 * BLOCK_WORDS].as_chunks::<8>().0;
                    b.write(transpose_bytes_both(rows));
                }
                // SAFETY: all five entries were written just above.
                let bytes = unsafe { &*staged.as_ptr().cast::<[PackedRows; 5]>() };
                let row_idx = r * 8 + z_idx;
                for half in 0..2 {
                    if !active[half] { continue; }
                    for m in 0..RESIDUES {
                        let plan = self.plans[row_idx][m];
                        self.run_group(half, m, bytes, &plan);
                    }
                }
            }
        }
        // Square and extend the accumulated linear square term once per (half, m).
        let sq_mat = splat(SQ_MAT);
        for half in 0..2 {
            if !active[half] { continue; }
            for m in 0..RESIDUES {
                let sq: [V; GROUP] = std::array::from_fn(|q| map(self.linear_sq[half][m][q], sq_mat));
                let acc_m = &mut self.acc[m];
                extend8(&[sq], |i, [v]| {
                    let s = &mut acc_m[slot(half, i)];
                    *s = xor(*s, v);
                });
            }
        }
    }

    /// Adds to register `m` of the residues group `half` of a row's positions, `bytes` as
    /// [`Self::run`] transposed them, using `plan`.
    #[inline(always)]
    fn run_group(&mut self, half: usize, m: usize, bytes: &[PackedRows; 5], plan: &RowPlan) {
        let Self { acc, linear_sq, values, .. } = self;
        let maps = [0, 1].map(|h| load(&EVAL[h][m]));
        let is_four = match plan {
            RowPlan::Two6 { p, w0, w2p, w4, c_a, c_ab, c_s } => {
                let (p0, p1, p2, p3, p4) = (*p, (*p + 1) % 5, (*p + 2) % 5, (*p + 3) % 5, (*p + 4) % 5);
                let (b0, b1, b2, b3, b4) = (
                    &bytes[p0],
                    &bytes[p1],
                    &bytes[p2],
                    &bytes[p3],
                    &bytes[p4],
                );
                let lsq = &mut linear_sq[half][m];
                let eval = |bx: &PackedRows, q: usize| -> V {
                    xor(map(splat(bx.read(half, q, 0)), maps[0]), map(splat(bx.read(half, q, 1)), maps[1]))
                };
                for q in 0..GROUP {
                    let e0 = eval(b0, q);
                    let t0 = mul(e0, *w4);
                    let e3 = eval(b3, q);
                    let t1 = mul(e3, *c_a);
                    let e1 = eval(b1, q);
                    values[0][q] = xor(e1, t1);
                    let e2 = eval(b2, q);
                    values[1][q] = xor(mul(e2, *w0), t0);
                    values[2][q] = xor(t1, mul(e0, *c_ab));
                    let e4 = eval(b4, q);
                    values[3][q] = xor(mul(e4, *w2p), t0);
                    lsq[q] = xor(lsq[q], mul(e0, *c_s));
                }
                true
            }
            RowPlan::Two { p, w0, w2, w4, c_a, c_b, c_c, c_s } => {
                let (p0, p1, p2, p3, p4) = (*p, (*p + 1) % 5, (*p + 2) % 5, (*p + 3) % 5, (*p + 4) % 5);
                let (b0, b1, b2, b3, b4) = (
                    &bytes[p0],
                    &bytes[p1],
                    &bytes[p2],
                    &bytes[p3],
                    &bytes[p4],
                );
                let lsq = &mut linear_sq[half][m];
                let eval = |bx: &PackedRows, q: usize| -> V {
                    xor(map(splat(bx.read(half, q, 0)), maps[0]), map(splat(bx.read(half, q, 1)), maps[1]))
                };
                for q in 0..GROUP {
                    let e0 = eval(b0, q);
                    let e3 = eval(b3, q);
                    let e1 = eval(b1, q);
                    values[0][q] = xor(e1, mul(e3, *c_a));
                    let e2 = eval(b2, q);
                    values[1][q] = xor(mul(e2, *w0), mul(e0, *w4));
                    values[2][q] = xor(e3, mul(e0, *c_b));
                    let e4 = eval(b4, q);
                    values[3][q] = xor(mul(e4, *w2), mul(e0, *c_c));
                    lsq[q] = xor(lsq[q], mul(e0, *c_s));
                }
                true
            }
            RowPlan::Three(w) => {
                for q in 0..GROUP {
                    let e: [V; 5] = std::array::from_fn(|x| {
                        let bx = &bytes[x];
                        let [low, high] = [0, 1].map(|h| map(splat(bx.read(half, q, h)), maps[h]));
                        xor(low, high)
                    });
                    values[0][q] = e[2];
                    values[1][q] = xor(mul(e[1], w[0]), mul(e[3], w[1]));
                    values[2][q] = e[4];
                    values[3][q] = xor(mul(e[3], w[2]), mul(e[0], w[3]));
                    values[4][q] = e[0];
                    values[5][q] = mul(e[1], w[4]);
                }
                false
            }
        };
        if is_four {
            #[cfg(target_feature = "avx512f")]
            {
                let acc = &mut acc[m];
                // SAFETY: AVX-512F and GFNI enabled; `values` is 64B-aligned with `>= 4` factor groups.
                unsafe {
                    crate::skip_gfni::r12_extend4(
                        values.as_ptr().cast(),
                        acc[slot(half, 0)..].as_mut_ptr().cast(),
                        (&raw mut acc[slot(half, 64)]).cast(),
                    );
                }
            }
            #[cfg(not(target_feature = "avx512f"))]
            {
                for pair in values[..4].as_chunks::<2>().0 {
                    extend8(pair, |i, [e, c]| {
                        let acc = &mut acc[m][slot(half, i)];
                        *acc = xor(*acc, mul(e, c));
                    });
                }
            }
        } else {
            #[cfg(target_feature = "avx512f")]
            {
                let acc = &mut acc[m];
                // SAFETY: AVX-512F and GFNI enabled; `values` is 64B-aligned (`6,144` bytes).
                unsafe {
                    crate::skip_ext::extend_asm(
                        values.as_ptr().cast(),
                        acc[slot(half, 0)..].as_mut_ptr().cast(),
                        (&raw mut acc[slot(half, 64)]).cast(),
                    );
                }
            }
            #[cfg(not(target_feature = "avx512f"))]
            {
                for pair in values.as_chunks::<2>().0 {
                    extend8(pair, |i, [e, c]| {
                        let acc = &mut acc[m][slot(half, i)];
                        *acc = xor(*acc, mul(e, c));
                    });
                }
            }
        }
    }

    /// The block's sums as polynomials, eight slots at a time: a slot's residues are summed over its
    /// slices into a byte per point, and the eight slots' bytes share a quadword for [`CRT`].
    #[allow(dead_code)]
    #[inline(always)]
    fn reconstruct(&mut self) {
        let cols = splat(COLUMNS);
        for g in 0..SLOTS / 8 {
            let mut points = [[0u64; LANES]; RESIDUES];
            let limit = if 8 * g + 8 <= 130 { 8 } else { 130 - 8 * g };
            for (points, acc) in points.iter_mut().zip(&self.acc) {
                let mut residues = splat(0);
                for (i, &x) in acc[8 * g..][..limit].iter().enumerate() {
                    // Byte `i`: per quadword, the XOR of its eight bytes, the slices.
                    let at = splat(0xff << (8 * i));
                    residues = xor(residues, map(at, map(cols, x)));
                }
                *points = store(residues);
            }
            let mut bytes = [splat(0); RESIDUES];
            for (&point, maps) in points.as_flattened().iter().zip(&CRT) {
                add_mapped(&mut bytes, point, maps);
            }
            // Byte `i` of quadword `b` is byte `b` of slot `i`'s polynomial: transposed, a
            // quadword is a word of a slot's.
            let bytes = bytes.map(store);
            let bytes = bytes.as_flattened();
            let words = transpose_bytes(std::array::from_fn(|z| [bytes[z], bytes[8 + z], bytes[16 + z], 0]));
            for i in 0..limit {
                self.sums[8 * g + i] = std::array::from_fn(|k| words[8 * k + i]);
            }
        }
    }

    /// Fused CRT reconstruction + 4-wide AVX-512 VPCLMULQDQ accumulation directly into `acc`.
    #[cfg(all(target_feature = "avx512f", target_feature = "vpclmulqdq"))]
    #[inline(always)]
    fn reconstruct_and_accum(&self, g0: [u64; 2], g1: [u64; 2], acc: &mut MixedAcc) {
        // SAFETY: AVX-512F, GFNI, and VPCLMULQDQ are enabled at compile time.
        unsafe {
            let cols = splat(COLUMNS);
            let zero = _mm512_setzero_si512();
            let vg = [
                _mm512_broadcast_i32x4(_mm_loadu_si128(g0.as_ptr().cast())),
                _mm512_broadcast_i32x4(_mm_loadu_si128(g1.as_ptr().cast())),
            ];
            let vg_xor = vg.map(|x| _mm512_xor_si512(x, _mm512_shuffle_epi32::<0x4e>(x)));
            for g in 0..16 {
                let mut points = [[0u64; LANES]; RESIDUES];
                for (points, acc_r) in points.iter_mut().zip(&self.acc) {
                    let mut residues = splat(0);
                    for (i, &x) in acc_r[8 * g..][..8].iter().enumerate() {
                        let at = splat(0xff << (8 * i));
                        residues = xor(residues, map(at, map(cols, x)));
                    }
                    *points = store(residues);
                }
                let mut bytes = [splat(0); RESIDUES];
                for (&point, maps) in points.as_flattened().iter().zip(&CRT) {
                    add_mapped(&mut bytes, point, maps);
                }
                let [va0, va1, va2] = Self::post_crt_words(bytes);
                let vgh = vg[g >> 3];
                let vgh_xor = vg_xor[g >> 3];
                let dst = &mut acc.lanes[g & 7];
                for (p, (u01, u2)) in [
                    (_mm512_unpacklo_epi64(va0, va1), _mm512_unpacklo_epi64(va2, zero)),
                    (_mm512_unpackhi_epi64(va0, va1), _mm512_unpackhi_epi64(va2, zero)),
                ]
                .into_iter()
                .enumerate()
                {
                    let a = &mut dst[p];
                    let p0 = _mm512_clmulepi64_epi128::<0x00>(u01, vgh);
                    let p1 = _mm512_clmulepi64_epi128::<0x11>(u01, vgh);
                    let u01_xor = _mm512_xor_si512(u01, _mm512_shuffle_epi32::<0x4e>(u01));
                    let p01 = _mm512_clmulepi64_epi128::<0x00>(u01_xor, vgh_xor);
                    let p2 = _mm512_clmulepi64_epi128::<0x00>(u2, vgh);
                    let p3 = _mm512_clmulepi64_epi128::<0x10>(u2, vgh);
                    a[0] = _mm512_xor_si512(a[0], p0);
                    a[1] = _mm512_xor_si512(a[1], _mm512_ternarylogic_epi64::<0x96>(p0, p1, p01));
                    a[2] = _mm512_ternarylogic_epi64::<0x96>(a[2], p1, p2);
                    a[3] = _mm512_xor_si512(a[3], p3);
                }
            }
            // Group 16 holds only the two tail slots: 128 = (half=0, i=64) and 129 = (half=1, i=64).
            let mut points = [[0u64; LANES]; RESIDUES];
            for (points, acc_r) in points.iter_mut().zip(&self.acc) {
                let r0 = map(splat(0xff), map(cols, acc_r[128]));
                let r1 = map(splat(0xff00), map(cols, acc_r[129]));
                *points = store(xor(r0, r1));
            }
            let mut bytes = [splat(0); RESIDUES];
            for (&point, maps) in points.as_flattened().iter().zip(&CRT) {
                add_mapped(&mut bytes, point, maps);
            }
            let bytes = bytes.map(store);
            let bytes = bytes.as_flattened();
            let words = transpose_bytes(std::array::from_fn(|z| [bytes[z], bytes[8 + z], bytes[16 + z], 0]));
            let s0 = [words[0], words[8], words[16]];
            let s1 = [words[1], words[9], words[17]];
            crate::basis::add_mul(&mut acc.last, &s0, &g0);
            crate::basis::add_mul(&mut acc.last, &s1, &g1);
        }
    }

    /// The sum at slot `i`.
    #[allow(dead_code)]
    pub fn get(&self, i: usize) -> [u64; 3] {
        self.sums[i]
    }
}

/// Vectorized 4-wide AVX-512 VPCLMULQDQ accumulator for `skip_sums` (`65` mixed slots, unshifted
/// partial products shifted once at [`Self::finish`]).
#[cfg(all(target_feature = "avx512f", target_feature = "vpclmulqdq"))]
pub struct MixedAcc {
    lanes: [[[__m512i; 4]; 2]; 8],
    last: [u64; 5],
}

#[cfg(all(target_feature = "avx512f", target_feature = "vpclmulqdq"))]
impl MixedAcc {
    pub fn zero() -> Self {
        // SAFETY: AVX-512F enabled at compile time.
        let z = unsafe { _mm512_setzero_si512() };
        Self { lanes: [[[z; 4]; 2]; 8], last: [0; 5] }
    }

    pub fn merge(&mut self, other: &Self) {
        // SAFETY: AVX-512F enabled at compile time.
        unsafe {
            for (dst_g, src_g) in self.lanes.iter_mut().zip(&other.lanes) {
                for (dst_p, src_p) in dst_g.iter_mut().zip(src_g) {
                    for (d, &s) in dst_p.iter_mut().zip(src_p) {
                        *d = _mm512_xor_si512(*d, s);
                    }
                }
            }
        }
        for (d, &s) in self.last.iter_mut().zip(&other.last) {
            *d ^= s;
        }
    }

    pub fn finish(&self) -> Vec<[u64; 5]> {
        let mut out = vec![[0u64; 5]; crate::kernels::MIXED];
        // SAFETY: AVX-512F enabled at compile time.
        unsafe {
            for (g_mod, grp) in self.lanes.iter().enumerate() {
                for (p, parts) in grp.iter().enumerate() {
                    let mut s = [[0u64; 8]; 4];
                    for k in 0..4 {
                        _mm512_storeu_si512(s[k].as_mut_ptr().cast(), parts[k]);
                    }
                    for l in 0..4 {
                        let idx = 8 * g_mod + 2 * l + p;
                        out[idx] = [
                            s[0][2 * l],
                            s[0][2 * l + 1] ^ s[1][2 * l],
                            s[1][2 * l + 1] ^ s[2][2 * l],
                            s[2][2 * l + 1] ^ s[3][2 * l],
                            s[3][2 * l + 1],
                        ];
                    }
                }
            }
        }
        out[64] = self.last;
        out
    }
}

/// 4-block batched, 22-point fused-EVAL `SkipBlock` for AVX-512F + BW + VBMI + GFNI + VPCLMULQDQ (`v4`):
/// - Holds 4 blocks × 2 halves (8 bytes sharing the exact same `(r, z, point)` weight) in every quadword.
/// - Fuses `w0`, `w2p`, `c_a`, and `w4` directly into the `EVAL` GFNI affine matrices (cutting `Two6` from
///   6 to 2 `vgf2p8mulb` per pack and folding 3 `vpxorq` into `vpternlogq`).
/// - Two eight-point groups per slice, then three two-point groups per four slices.
/// - Stores `FusedPlan` as exact 10-cache-line (`640 B`) structs + two-byte tags (no enum padding).
#[cfg(all(
    target_feature = "avx512f",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi",
    target_feature = "vpclmulqdq"
))]
pub mod batch4 {
    use super::*;
    use crate::kernels::MIXED;

    /// `EVAL_IMG_REV[h][m]`: for point `8*m + k` (quadword `k`), byte `7 - b` holds the `GF(2^8)` image
    /// of input bit `b` of pack byte `h`. Multiplying by a splatted scalar `c` and applying
    /// `vgf2p8affineqb(COLUMNS, scaled, 0)` yields `byte_map(c * images)` in 2 instructions.
    const EVAL_IMG_REV: [[[u64; 8]; 3]; 2] = {
        let mut out = [[[0u64; 8]; 3]; 2];
        let mut h = 0;
        while h < 2 {
            let mut i = 0;
            while i < POINTS {
                let mut images = [0u8; 8];
                let mut c = 0;
                while c < 8 * EMBED_BITS {
                    let (b, n) = (c / EMBED_BITS, c % EMBED_BITS);
                    if RMFE.emb[8 * h + b] >> n & 1 == 1 {
                        images[b] ^= POWERS[i][n];
                    }
                    c += 1;
                }
                let mut qw = 0u64;
                let mut b = 0;
                while b < 8 {
                    qw |= (images[b] as u64) << (8 * (7 - b));
                    b += 1;
                }
                out[h][i / 8][i % 8] = qw;
                i += 1;
            }
            h += 1;
        }
        out
    };

    /// Interleave `half 0` (bytes `0..32`) and `half 1` (bytes `32..64`) into 32 `u16` pairs `(h0, h1)`.
    const INTERLEAVE_H01: [u8; 64] = {
        let mut p = [0u8; 64];
        let mut w = 0;
        while w < 32 {
            p[2 * w] = w as u8;
            p[2 * w + 1] = (32 + w) as u8;
            w += 1;
        }
        p
    };

    /// 4 blocks × 2 halves packed into 32 `u64` words (`16` packs × `2` bytes) for one bit position `j`.
    #[repr(align(64))]
    struct Packed4([[u64; 8]; 4]);

    impl Packed4 {
        #[inline(always)]
        unsafe fn pack(blocks: [&[u64]; 4], j: usize, perm: __m512i) -> Self {
            unsafe {
                let off = BLOCK_WORDS * j;
                let v0 = _mm512_permutexvar_epi8(perm, _mm512_loadu_si512(blocks[0].as_ptr().add(off).cast()));
                let v1 = _mm512_permutexvar_epi8(perm, _mm512_loadu_si512(blocks[1].as_ptr().add(off).cast()));
                let v2 = _mm512_permutexvar_epi8(perm, _mm512_loadu_si512(blocks[2].as_ptr().add(off).cast()));
                let v3 = _mm512_permutexvar_epi8(perm, _mm512_loadu_si512(blocks[3].as_ptr().add(off).cast()));
                let a0 = _mm512_unpacklo_epi16(v0, v1);
                let a1 = _mm512_unpackhi_epi16(v0, v1);
                let a2 = _mm512_unpacklo_epi16(v2, v3);
                let a3 = _mm512_unpackhi_epi16(v2, v3);
                let o0 = _mm512_unpacklo_epi32(a0, a2);
                let o1 = _mm512_unpackhi_epi32(a0, a2);
                let o2 = _mm512_unpacklo_epi32(a1, a3);
                let o3 = _mm512_unpackhi_epi32(a1, a3);
                Self([
                    core::mem::transmute::<__m512i, [u64; 8]>(o0),
                    core::mem::transmute::<__m512i, [u64; 8]>(o1),
                    core::mem::transmute::<__m512i, [u64; 8]>(o2),
                    core::mem::transmute::<__m512i, [u64; 8]>(o3),
                ])
            }
        }

        #[inline(always)]
        fn read(&self, q: usize, h: usize) -> u64 {
            self.0[q & 3][2 * (q >> 2) + h]
        }
    }

    // A weighted product has degree at most 173. Use 22 degree-eight
    // residues in the large tree, keeping the old 24-point sponge code.
    const SHORT: usize = 22;
    const _: () = assert!(127 + 2 * (EMBED_BITS - 1) < 8 * SHORT);
    const INVERSE: [Maps; POINTS] = inverse_map::<{ 8 * SHORT }>();
    const PLANES: usize = 5;

    // Planes 0,1 each cover eight points for one z. Planes 2,3,4
    // each cover a pair of points, with four consecutive z per point.
    const fn point(m: usize, k: usize) -> usize {
        if m < 2 { 8 * m + k } else { 16 + 2 * (m - 2) + k / 4 }
    }

    const fn regroup(a: [Maps; 2]) -> [[[u64; 8]; PLANES]; 2] {
        let mut out = [[[0; 8]; PLANES]; 2];
        let mut m = 0;
        while m < PLANES {
            let mut k = 0;
            while k < 8 {
                let i = point(m, k);
                out[0][m][k] = a[0][i / 8][i % 8];
                out[1][m][k] = a[1][i / 8][i % 8];
                k += 1;
            }
            m += 1;
        }
        out
    }
    const IMAGES: [[[u64; 8]; PLANES]; 2] = regroup(EVAL_IMG_REV);
    const EVAL_PLANES: [[[u64; 8]; PLANES]; 2] = regroup(EVAL);

    trait Input {
        fn broadcast(&self, q: usize, h: usize) -> V;
    }

    impl Input for Packed4 {
        #[inline(always)]
        fn broadcast(&self, q: usize, h: usize) -> V {
            splat(self.read(q, h))
        }
    }

    #[repr(align(64))]
    struct FourSlices([[u64; 8]; GROUP]);

    impl FourSlices {
        // For fixed q%4, transpose four slices by four 128-bit packs.
        // Split each pack into its four low and four high quadwords.
        #[inline(always)]
        fn join(src: &[[Packed4; 5]; 4], x: usize) -> Self {
            // SAFETY: AVX-512F, four initialized aligned Packed4 values.
            unsafe {
                let mut dst = core::mem::MaybeUninit::<Self>::uninit();
                for j in 0..4 {
                    let [a, b, c, d] = std::array::from_fn(|i| load(&src[i][x].0[j]));
                    let ab0 = _mm512_shuffle_i64x2::<0x44>(a, b);
                    let ab1 = _mm512_shuffle_i64x2::<0xee>(a, b);
                    let cd0 = _mm512_shuffle_i64x2::<0x44>(c, d);
                    let cd1 = _mm512_shuffle_i64x2::<0xee>(c, d);
                    let columns = [
                        _mm512_shuffle_i64x2::<0x88>(ab0, cd0),
                        _mm512_shuffle_i64x2::<0xdd>(ab0, cd0),
                        _mm512_shuffle_i64x2::<0x88>(ab1, cd1),
                        _mm512_shuffle_i64x2::<0xdd>(ab1, cd1),
                    ];
                    let idx = _mm512_setr_epi64(0, 2, 4, 6, 1, 3, 5, 7);
                    for (k, col) in columns.into_iter().enumerate() {
                        // j+4k covers each of the 16 vectors once.
                        dst.as_mut_ptr().cast::<V>().add(j + 4 * k)
                            .write(_mm512_permutexvar_epi64(idx, col));
                    }
                }
                dst.assume_init()
            }
        }
    }

    impl Input for FourSlices {
        #[inline(always)]
        fn broadcast(&self, q: usize, h: usize) -> V {
            // SAFETY: h is 0 or 1. The four words at 4*h form one half
            // of this aligned vector. Replicate it at both points.
            unsafe {
                _mm512_broadcast_i64x4(_mm256_loadu_si256(self.0[q].as_ptr().add(4 * h).cast()))
            }
        }
    }

    /// Ten maps when the five-cycle scales exist (tag 5). For pivots
    /// 0..4 the last pair holds the two coefficients of the original
    /// pivoted formula. Either case takes exactly ten cache lines.
    #[repr(C, align(64))]
    #[derive(Clone, Copy)]
    pub struct FusedPlan([[V; 2]; 5]);

    #[derive(Clone, Copy)]
    pub enum FallbackPlan {
        Two6 {
            p: usize,
            m_w0: [V; 2],
            m_w2p: [V; 2],
            m_ca: [V; 2],
            w4: V,
            c_ab: V,
            c_s: V,
        },
        Two {
            p: usize,
            w0: V,
            w2: V,
            w4: V,
            c_a: V,
            c_b: V,
            c_c: V,
            c_s: V,
        },
        Three([V; 5]),
    }

    pub struct Plans4 {
        /// 0..4 for pivots, 5 for a scaled cycle, 6 and up for fallback indices.
        tags: Vec<u16>,
        fused: Vec<FusedPlan>,
        fallbacks: Vec<FallbackPlan>,
        /// Hoisted once per layer (`LVM6_SKIP_PAIR != "0"`): fuse adjacent `tag == 5` planes.
        pair: bool,
        rows: usize,
    }

    #[inline(always)]
    fn xor3(a: V, b: V, c: V) -> V {
        // SAFETY: `batch4` requires `avx512f`.
        unsafe { _mm512_ternarylogic_epi64::<0x96>(a, b, c) }
    }

    #[inline(always)]
    fn load_fused(fp: &FusedPlan) -> [[V; 2]; 5] {
        // Explicit register outputs let all sixteen packs share one load of each map.
        // Otherwise LLVM folds a new 64-byte memory operand into every affine instruction.
        let mut maps = [[splat(0); 2]; 5];
        // SAFETY: `FusedPlan` contains exactly ten contiguous, 64-byte-aligned
        // vectors. This module requires AVX-512F.
        unsafe {
            core::arch::asm!(
                "vmovdqa64 {m0}, [{base} + 0]",
                "vmovdqa64 {m1}, [{base} + 64]",
                "vmovdqa64 {m2}, [{base} + 128]",
                "vmovdqa64 {m3}, [{base} + 192]",
                "vmovdqa64 {m4}, [{base} + 256]",
                "vmovdqa64 {m5}, [{base} + 320]",
                "vmovdqa64 {m6}, [{base} + 384]",
                "vmovdqa64 {m7}, [{base} + 448]",
                "vmovdqa64 {m8}, [{base} + 512]",
                "vmovdqa64 {m9}, [{base} + 576]",
                base = in(reg) fp,
                m0 = out(zmm_reg) maps[0][0],
                m1 = out(zmm_reg) maps[0][1],
                m2 = out(zmm_reg) maps[1][0],
                m3 = out(zmm_reg) maps[1][1],
                m4 = out(zmm_reg) maps[2][0],
                m5 = out(zmm_reg) maps[2][1],
                m6 = out(zmm_reg) maps[3][0],
                m7 = out(zmm_reg) maps[3][1],
                m8 = out(zmm_reg) maps[4][0],
                m9 = out(zmm_reg) maps[4][1],
                options(nostack, readonly, preserves_flags),
            );
        }
        maps
    }

    #[inline(always)]
    fn add_mapped_pair_vec(acc: &mut [V; RESIDUES], b0: V, m0: &Maps, b1: V, m1: &Maps) {
        for r in 0..RESIDUES {
            acc[r] = xor3(acc[r], map(b0, load(&m0[r])), map(b1, load(&m1[r])));
        }
    }

    #[inline(always)]
    fn scale_eval(c: V, m: usize) -> [V; 2] {
        let cols = splat(COLUMNS);
        [0, 1].map(|h| map(cols, mul(load(&IMAGES[h][m]), c)))
    }

    /// The byte inverses of `v`, whose quadwords each repeat one byte, unless a byte is zero.
    #[inline(always)]
    fn try_inv_splatted(v: V) -> Option<V> {
        // SAFETY: `batch4` requires AVX-512F, AVX-512BW and GFNI.
        unsafe {
            if _mm512_testn_epi8_mask(v, v) != 0 {
                return None;
            }
            // The affine map of the identity matrix after the inverse modulo `x^8 + x^4 + x^3 + x + 1`.
            Some(_mm512_gf2p8affineinv_epi64_epi8::<0>(v, splat(IDENTITY)))
        }
    }

    /// The identity matrix of an affine byte map.
    const IDENTITY: u64 = 0x0102_0408_1020_4080;

    pub struct SkipBlock4 {
        acc: [[V; MIXED]; PLANES],
        linear_sq: [[V; GROUP]; PLANES],
        values: [[V; GROUP]; FACTORS],
        values2: [[V; GROUP]; 4],
        plans: std::sync::Arc<Plans4>,
    }

    impl SkipBlock4 {
        pub fn prep_weights(weights: &[[u64; 2]]) -> std::sync::Arc<Plans4> {
            let residues: Vec<[[u64; 8]; 3]> = weights[..BITS]
                .as_chunks::<8>()
                .0
                .iter()
                .map(|ws| {
                    let bytes = transpose_bytes(ws.map(|w| [w[0], w[1], 0, 0]));
                    let mut acc = [splat(0); 3];
                    for (&bytes, maps) in bytes.iter().zip(&WEIGHT) {
                        add_mapped(&mut acc, bytes, maps);
                    }
                    [store(acc[0]), store(acc[1]), store(acc[2])]
                })
                .collect();
            let sqrt_mat = splat(SQRT_MAT);
            let zero_fused = FusedPlan([[splat(0); 2]; 5]);
            // The 880 plans of the 40 `(r, z_grp)` chunks (22 a chunk), built on the pool and written where they
            // will live.
            // n1: lvm6 built them on the pool into per-chunk vectors of results and then moved them into `fused`
            // in a serial second pass; that traffic cost more than the plans' own arithmetic (measured on a Zen 5
            // host, a layer: about 60 us for the pooled build and 55 us for the second pass, against about 50 us
            // for the arithmetic on one thread). Here each task writes its 22 plans and tags in place, and returns
            // only its fallbacks, which the dispatcher numbers in the same order as before: the same `Plans4`.
            const PLANS: usize = 5 * 8 * 22;
            /// A tag not yet numbered: its chunk's fallback list has the plan.
            const PENDING: u16 = u16::MAX;
            let mut tags: Vec<u16> = Vec::with_capacity(PLANS);
            let mut fused: Vec<FusedPlan> = Vec::with_capacity(PLANS);
            let (tags_at, fused_at) = (parallel::SendPtr(tags.as_mut_ptr()), parallel::SendPtr(fused.as_mut_ptr()));
            let pending: Vec<Vec<(usize, FallbackPlan)>> = parallel::map_collect(5 * 8, |idx| {
                let (r, z_grp) = (idx / 8, idx % 8);
                let js = row_positions(r, z_grp * 8);
                let mut slot = 22 * idx;
                let mut pending = Vec::new();
                // SAFETY (the writes through `tags_at` and `fused_at` below): task `idx` writes slots
                // `22 idx .. 22 idx + 22` only, each exactly once (one per `(base, g)`), inside the capacity
                // reserved above; no other task touches them, and the dispatch returns after every write.
                let mut put = |tag: u16, plan: FusedPlan| -> usize {
                    unsafe {
                        tags_at.add(slot).write(tag);
                        fused_at.add(slot).write(plan);
                    }
                    slot += 1;
                    slot - 1
                };
                for base in [0, 4] {
                    for g in 0..11 {
                        let m = if g < 8 { g % 2 } else { g - 6 };
                        let w: [V; 5] = js.map(|j| {
                            let splatted = std::array::from_fn(|k| {
                                let i = point(m, k);
                                let z = base + if m < 2 { g / 2 } else { k % 4 };
                                let b = (residues[j / 8][i / 8][i % 8] >> (8 * z)) as u8;
                                u64::from_ne_bytes([b; 8])
                            });
                            load(&splatted)
                        });
                        let invs: [Option<V>; 5] = std::array::from_fn(|x| try_inv_splatted(w[x]));
                        // Scale each vertex of the chi cycle (0xplemonade, bcb9d3e9).
                        // a[i] a[i+1] = w[i-1], so a0^2 = w4 w1 w3 / (w0 w2).
                        // Require all five inverses at *every* simultaneous point.
                        if let [Some(i0), Some(i1), Some(i2), Some(i3), Some(i4)] = invs {
                            let a0 = map(mul(mul(w[4], w[1]), mul(w[3], mul(i0, i2))), sqrt_mat);
                            let a2 = mul(a0, mul(w[0], i4));
                            let a4 = mul(a2, mul(w[2], i1));
                            let a1 = mul(a4, mul(w[4], i3));
                            let a3 = mul(a1, mul(w[1], i0));
                            let scales = [a0, a1, a2, a3, a4];
                            let _ = put(5, FusedPlan(scales.map(|c| scale_eval(c, m))));
                            continue;
                        }
                        let mut item = None;
                        for p in 0..5 {
                            if let (Some(inv0), Some(inv1), Some(inv2), Some(inv4)) =
                                (invs[p], invs[(p + 1) % 5], invs[(p + 2) % 5], invs[(p + 4) % 5])
                            {
                                let w0 = w[p];
                                let w1 = w[(p + 1) % 5];
                                let w2 = w[(p + 2) % 5];
                                let w3 = w[(p + 3) % 5];
                                let w4 = w[(p + 4) % 5];
                                let c_a = mul(w1, inv0);
                                let c_b = mul(w3, inv2);
                                let c_ab = mul(c_a, c_b);
                                let w2p = mul(mul(w2, w0), inv1);
                                let c_s = map(mul(c_ab, w4), sqrt_mat);
                                item = Some(Ok((
                                    p as u8,
                                    FusedPlan([
                                        scale_eval(w4, m),
                                        scale_eval(c_a, m),
                                        scale_eval(w0, m),
                                        scale_eval(w2p, m),
                                        [mul(c_ab, inv4), mul(c_s, inv4)],
                                    ]),
                                )));
                                break;
                            }
                        }
                        if item.is_none() {
                            for p in 0..5 {
                                if let (Some(inv0), Some(inv1), Some(inv2)) =
                                    (invs[p], invs[(p + 1) % 5], invs[(p + 2) % 5])
                                {
                                    let w0 = w[p];
                                    let w1 = w[(p + 1) % 5];
                                    let w2 = w[(p + 2) % 5];
                                    let w3 = w[(p + 3) % 5];
                                    let w4 = w[(p + 4) % 5];
                                    let c_a = mul(w1, inv0);
                                    let c_b = mul(w3, inv2);
                                    let c_ab = mul(c_a, c_b);
                                    let w2p = mul(mul(w2, w0), inv1);
                                    let c_s = map(mul(c_ab, w4), sqrt_mat);
                                    item = Some(Err(FallbackPlan::Two6 {
                                        p,
                                        m_w0: scale_eval(w0, m),
                                        m_w2p: scale_eval(w2p, m),
                                        m_ca: scale_eval(c_a, m),
                                        w4,
                                        c_ab,
                                        c_s,
                                    }));
                                    break;
                                }
                            }
                        }
                        if item.is_none() {
                            for p in 0..5 {
                                if let (Some(inv0), Some(inv2)) = (invs[p], invs[(p + 2) % 5]) {
                                    let w0 = w[p];
                                    let w1 = w[(p + 1) % 5];
                                    let w2 = w[(p + 2) % 5];
                                    let w3 = w[(p + 3) % 5];
                                    let w4 = w[(p + 4) % 5];
                                    let c_a = mul(w1, inv0);
                                    let c_b = mul(w3, inv2);
                                    let c_c = mul(c_a, w4);
                                    let c_s = map(mul(c_b, c_c), sqrt_mat);
                                    item = Some(Err(FallbackPlan::Two { p, w0, w2, w4, c_a, c_b, c_c, c_s }));
                                    break;
                                }
                            }
                        }
                        let entry: Result<(u8, FusedPlan), FallbackPlan> = item.unwrap_or(Err(FallbackPlan::Three(w)));
                        match entry {
                            Ok((p, fp)) => {
                                let _ = put(u16::from(p), fp);
                            }
                            Err(fb) => {
                                let at = put(PENDING, zero_fused);
                                pending.push((at, fb));
                            }
                        }
                    }
                }
                debug_assert_eq!(slot, 22 * idx + 22);
                pending
            });
            // SAFETY: the 40 tasks wrote all `PLANS` slots of both vectors (22 each, above).
            unsafe {
                tags.set_len(PLANS);
                fused.set_len(PLANS);
            }
            // Fallbacks numbered in slot order, as the serial pass over the chunks numbered them.
            let mut fallbacks: Vec<FallbackPlan> = Vec::new();
            for (slot, fb) in pending.into_iter().flatten() {
                debug_assert_eq!(tags[slot], PENDING);
                tags[slot] = 6 + fallbacks.len() as u16;
                fallbacks.push(fb);
            }
            let pair = std::env::var_os("LVM6_SKIP_PAIR").is_none_or(|v| v != "0");
            // A complete five-lane row is independent in chi. Keep the full plan allocation
            // and original tag indexing, but skip all four trailing zero rows in each batch.
            let rows = if weights[5 * 64..BITS].iter().all(|&a| a == [0; 2]) { 1 } else { 5 };
            std::sync::Arc::new(Plans4 { tags, fused, fallbacks, pair, rows })
        }

        pub fn with_weights(plans: std::sync::Arc<Plans4>) -> Box<Self> {
            Box::new(Self {
                acc: [[splat(0); MIXED]; PLANES],
                linear_sq: [[splat(0); GROUP]; PLANES],
                values: [[splat(0); GROUP]; FACTORS],
                values2: [[splat(0); GROUP]; 4],
                plans,
            })
        }

        pub fn run_and_accum4(&mut self, blocks: [&[u64]; 4], gs: [[u64; 2]; 8], out: &mut MixedAcc4) {
            self.accumulate_blocks4(blocks);
            self.reconstruct_and_accum4(gs, out);
        }

        #[inline(always)]
        fn accumulate_blocks4(&mut self, blocks: [&[u64]; 4]) {
            self.acc = [[splat(0); MIXED]; PLANES];
            self.linear_sq = [[splat(0); GROUP]; PLANES];
            let pair = self.plans.pair;
            let perm = unsafe { _mm512_loadu_si512(INTERLEAVE_H01.as_ptr().cast()) };
            // Stage 2 tiles (8 slices = 10 KiB) at a time so the active working set stays
            // inside Zen-4's 32 KiB L1d cache (30.8 KiB vs 87.6 KiB frame with 64-slice row).
            let mut batch = [const { core::mem::MaybeUninit::<[Packed4; 5]>::uninit() }; 8];
            for r in 0..self.plans.rows {
                for tb in 0..8 {
                    for u in 0..8 {
                        let z = 8 * tb + u;
                        // Four input blocks supply five rows each. Fetch future cache lines in the same order.
                        let ahead = r * 64 + z + 8;
                        if ahead < 64 * self.plans.rows {
                            for pos in row_positions(ahead / 64, ahead % 64) {
                                for b in blocks {
                                    // SAFETY: ahead < 320 ensures pos < 1600 in each complete input block.
                                    unsafe { _mm_prefetch::<_MM_HINT_T1>(b.as_ptr().add(pos * BLOCK_WORDS).cast()) };
                                }
                            }
                        }
                        let js = row_positions(r, z);
                        // SAFETY: each j is below BITS in four complete blocks.
                        let bytes = batch[u].write(js.map(|j| unsafe { Packed4::pack(blocks, j, perm) }));
                        let offset = (16 * r + z / 4) * 11 + 2 * (z % 4);
                        if pair && self.can_pair_cycle(offset) {
                            self.group_pair::<0, _>(offset, bytes);
                        } else {
                            for m in 0..2 {
                                self.group(m, offset + m, bytes);
                            }
                        }
                    }
                    // SAFETY: the preceding loop initialized all 8 slices (2 tiles of 4 slices).
                    let tiles = unsafe { &*batch.as_ptr().cast::<[[[Packed4; 5]; 4]; 2]>() };
                    for (local_t, tile) in tiles.iter().enumerate().rev() {
                        let t = 2 * tb + local_t;
                        // Fill the scratch in place. Returning an array via
                        // from_fn introduced a 5 KiB copy on every tile.
                        let mut last = core::mem::MaybeUninit::<[FourSlices; 5]>::uninit();
                        // SAFETY: initialize all five elements exactly once
                        // before viewing the scratch as an array.
                        let last = unsafe {
                            for x in 0..5 {
                                last.as_mut_ptr().cast::<FourSlices>().add(x).write(FourSlices::join(tile, x));
                            }
                            last.assume_init_ref()
                        };
                        let base = (16 * r + t) * 11 + 8;
                        if pair && self.can_pair_cycle(base) {
                            self.group_pair::<2, _>(base, last);
                            self.group(4, base + 2, last);
                        } else {
                            for m in 2..PLANES {
                                self.group(m, (16 * r + t) * 11 + 6 + m, last);
                            }
                        }
                    }
                }
            }
            let sq_mat = splat(SQ_MAT);
            for m in 0..PLANES {
                let sq: [V; GROUP] = std::array::from_fn(|q| map(self.linear_sq[m][q], sq_mat));
                let acc_m = &mut self.acc[m];
                extend8(&[sq], |i, [v]| {
                    acc_m[i] = xor(acc_m[i], v);
                });
            }
        }

        #[inline(always)]
        fn can_pair_cycle(&self, index: usize) -> bool {
            // SAFETY: caller passes `index` with `index + 1 < 5 * 16 * 11`.
            unsafe {
                *self.plans.tags.get_unchecked(index) == 5
                    && *self.plans.tags.get_unchecked(index + 1) == 5
            }
        }

        #[inline(always)]
        fn group_pair<const M0: usize, T: Input>(&mut self, index: usize, bytes: &[T; 5]) {
            let Self { acc, linear_sq, values, values2, plans } = self;
            // SAFETY: `can_pair_cycle(index)` verified both `index` and `index + 1` are in bounds with `tag == 5`.
            let (fp0, fp1) = unsafe {
                (
                    plans.fused.get_unchecked(index),
                    plans.fused.get_unchecked(index + 1),
                )
            };
            let (lsq_lo, lsq_hi) = linear_sq.split_at_mut(M0 + 1);
            Self::prepare_cycle_pair(
                values,
                values2,
                &mut lsq_lo[M0],
                &mut lsq_hi[0],
                bytes,
                fp0,
                fp1,
            );
            // SAFETY: disjoint aligned arrays (`values[0..4]`, `values2[0..4]`, `acc[M0]`, `acc[M0 + 1]`).
            unsafe {
                let acc0 = &mut acc[M0];
                crate::skip_gfni::r12_extend4(
                    values.as_ptr().cast(),
                    acc0.as_mut_ptr().cast(),
                    (&raw mut acc0[64]).cast(),
                );
                let acc1 = &mut acc[M0 + 1];
                crate::skip_gfni::r12_extend4(
                    values2.as_ptr().cast(),
                    acc1.as_mut_ptr().cast(),
                    (&raw mut acc1[64]).cast(),
                );
            }
        }

        #[inline(never)]
        fn group<T: Input>(&mut self, m: usize, index: usize, bytes: &[T; 5]) {
            // SAFETY: 5*16 tiles, eleven plans each in the order built by
            // prep_weights. Each tag has an entry including exceptional cases.
            let tag = unsafe { *self.plans.tags.get_unchecked(index) };
            let fp = unsafe { &*self.plans.fused.as_ptr().add(index) };
            if tag == 5 {
                self.prepare_cycle(m, bytes, fp);
            } else if tag < 5 {
                self.prepare_pivot(m, bytes, tag as usize, fp);
            } else {
                self.run_group4_fallback(m, bytes, (tag - 6) as usize);
                return;
            }
            let acc_m = &mut self.acc[m];
            // SAFETY: disjoint aligned arrays. Both common paths fill
            // four factors and each accumulator holds 65 slots.
            unsafe {
                crate::skip_gfni::r12_extend4(
                    self.values.as_ptr().cast(),
                    acc_m.as_mut_ptr().cast(),
                    (&raw mut acc_m[64]).cast(),
                );
            }
        }

        #[cold]
        #[inline(never)]
        fn run_group4_fallback<T: Input>(&mut self, m: usize, bytes: &[T; 5], fb_idx: usize) {
            let plan = self.plans.fallbacks[fb_idx];
            let Self { acc, linear_sq, values, .. } = self;
            let maps = [load(&EVAL_PLANES[0][m]), load(&EVAL_PLANES[1][m])];
            let is_four = match plan {
                FallbackPlan::Two6 { p, m_w0, m_w2p, m_ca, w4, c_ab, c_s } => {
                    let (p0, p1, p2, p3, p4) = (p, (p + 1) % 5, (p + 2) % 5, (p + 3) % 5, (p + 4) % 5);
                    let (b0, b1, b2, b3, b4) = (&bytes[p0], &bytes[p1], &bytes[p2], &bytes[p3], &bytes[p4]);
                    let lsq = &mut linear_sq[m];
                    unsafe {
                        for q in 0..GROUP {
                            let e0 = xor(map(b0.broadcast(q, 0), maps[0]), map(b0.broadcast(q, 1), maps[1]));
                            let t0 = mul(e0, w4);
                            let t1 = xor(map(b3.broadcast(q, 0), m_ca[0]), map(b3.broadcast(q, 1), m_ca[1]));
                            values[0][q] = _mm512_ternarylogic_epi64::<0x96>(
                                t1,
                                map(b1.broadcast(q, 0), maps[0]),
                                map(b1.broadcast(q, 1), maps[1]),
                            );
                            values[1][q] = _mm512_ternarylogic_epi64::<0x96>(
                                t0,
                                map(b2.broadcast(q, 0), m_w0[0]),
                                map(b2.broadcast(q, 1), m_w0[1]),
                            );
                            values[2][q] = xor(t1, mul(e0, c_ab));
                            values[3][q] = _mm512_ternarylogic_epi64::<0x96>(
                                t0,
                                map(b4.broadcast(q, 0), m_w2p[0]),
                                map(b4.broadcast(q, 1), m_w2p[1]),
                            );
                            lsq[q] = xor(lsq[q], mul(e0, c_s));
                        }
                    }
                    true
                }
                FallbackPlan::Two { p, w0, w2, w4, c_a, c_b, c_c, c_s } => {
                    let (p0, p1, p2, p3, p4) = (p, (p + 1) % 5, (p + 2) % 5, (p + 3) % 5, (p + 4) % 5);
                    let (b0, b1, b2, b3, b4) = (&bytes[p0], &bytes[p1], &bytes[p2], &bytes[p3], &bytes[p4]);
                    let lsq = &mut linear_sq[m];
                    let eval = |bx: &T, q: usize| -> V {
                        xor(map(bx.broadcast(q, 0), maps[0]), map(bx.broadcast(q, 1), maps[1]))
                    };
                    for q in 0..GROUP {
                        let e0 = eval(b0, q);
                        let e3 = eval(b3, q);
                        let e1 = eval(b1, q);
                        values[0][q] = xor(e1, mul(e3, c_a));
                        let e2 = eval(b2, q);
                        values[1][q] = xor(mul(e2, w0), mul(e0, w4));
                        values[2][q] = xor(e3, mul(e0, c_b));
                        let e4 = eval(b4, q);
                        values[3][q] = xor(mul(e4, w2), mul(e0, c_c));
                        lsq[q] = xor(lsq[q], mul(e0, c_s));
                    }
                    true
                }
                FallbackPlan::Three(w) => {
                    for q in 0..GROUP {
                        let e: [V; 5] = std::array::from_fn(|x| {
                            let bx = &bytes[x];
                            xor(map(bx.broadcast(q, 0), maps[0]), map(bx.broadcast(q, 1), maps[1]))
                        });
                        values[0][q] = e[2];
                        values[1][q] = xor(mul(e[1], w[0]), mul(e[3], w[1]));
                        values[2][q] = e[4];
                        values[3][q] = xor(mul(e[3], w[2]), mul(e[0], w[3]));
                        values[4][q] = e[0];
                        values[5][q] = mul(e[1], w[4]);
                    }
                    false
                }
            };
            let acc_m = &mut acc[m];
            unsafe {
                if is_four {
                    crate::skip_gfni::r12_extend4(
                        values.as_ptr().cast(),
                        acc_m.as_mut_ptr().cast(),
                        (&raw mut acc_m[64]).cast(),
                    );
                } else {
                    crate::skip_ext::extend_asm(
                        values.as_ptr().cast(),
                        acc_m.as_mut_ptr().cast(),
                        (&raw mut acc_m[64]).cast(),
                    );
                }
            }
        }

        #[inline(always)]
        fn prepare_cycle<T: Input>(&mut self, m: usize, bytes: &[T; 5], fp: &FusedPlan) {
            let maps = load_fused(fp);
            // The cross terms y0 y3 cancel. Squaring is binary-linear,
            // so accumulate y0 here and square after summing the rows.
            // Visit four adjacent packs per iteration. Each uses a fixed
            // cache line and the same offset within that line.
            for k in 0..4 {
                let mut one = |j: usize| {
                    let q = 4 * k + j;
                    let eval = |i: usize, h: usize| map(bytes[i].broadcast(q, h), maps[i][h]);
                    let y0 = xor(eval(0, 0), eval(0, 1));
                    let y3 = xor(eval(3, 0), eval(3, 1));
                    self.values[0][q] = xor3(y3, eval(1, 0), eval(1, 1));
                    self.values[1][q] = xor3(y0, eval(2, 0), eval(2, 1));
                    self.values[2][q] = xor(y3, y0);
                    self.values[3][q] = xor3(y0, eval(4, 0), eval(4, 1));
                    self.linear_sq[m][q] = xor(self.linear_sq[m][q], y0);
                };
                one(0);
                one(1);
                one(2);
                one(3);
            }
        }

        /// Dual-plane fused 5-cycle preparation: broadcasts each `bytes[i]` once for two
        /// adjacent `tag == 5` planes (`m0`, `m0 + 1`). Peak live ZMMs: 20 maps + 4 `y0/y3` +
        /// 2 broadcasts + 2 GFNI temps = 28 <= 32 (zero register spills).
        #[inline(always)]
        fn prepare_cycle_pair<T: Input>(
            v0: &mut [[V; GROUP]; FACTORS],
            v1: &mut [[V; GROUP]; 4],
            lsq0: &mut [V; GROUP],
            lsq1: &mut [V; GROUP],
            bytes: &[T; 5],
            fp0: &FusedPlan,
            fp1: &FusedPlan,
        ) {
            let m0 = load_fused(fp0);
            let m1 = load_fused(fp1);
            for k in 0..4 {
                let mut one = |j: usize| {
                    let q = 4 * k + j;

                    let b00 = bytes[0].broadcast(q, 0);
                    let b01 = bytes[0].broadcast(q, 1);
                    let y0a = xor(map(b00, m0[0][0]), map(b01, m0[0][1]));
                    let y0b = xor(map(b00, m1[0][0]), map(b01, m1[0][1]));
                    lsq0[q] = xor(lsq0[q], y0a);
                    lsq1[q] = xor(lsq1[q], y0b);

                    let b30 = bytes[3].broadcast(q, 0);
                    let b31 = bytes[3].broadcast(q, 1);
                    let y3a = xor(map(b30, m0[3][0]), map(b31, m0[3][1]));
                    let y3b = xor(map(b30, m1[3][0]), map(b31, m1[3][1]));
                    v0[2][q] = xor(y3a, y0a);
                    v1[2][q] = xor(y3b, y0b);

                    let b10 = bytes[1].broadcast(q, 0);
                    let b11 = bytes[1].broadcast(q, 1);
                    v0[0][q] = xor3(y3a, map(b10, m0[1][0]), map(b11, m0[1][1]));
                    v1[0][q] = xor3(y3b, map(b10, m1[1][0]), map(b11, m1[1][1]));

                    let b20 = bytes[2].broadcast(q, 0);
                    let b21 = bytes[2].broadcast(q, 1);
                    v0[1][q] = xor3(y0a, map(b20, m0[2][0]), map(b21, m0[2][1]));
                    v1[1][q] = xor3(y0b, map(b20, m1[2][0]), map(b21, m1[2][1]));

                    let b40 = bytes[4].broadcast(q, 0);
                    let b41 = bytes[4].broadcast(q, 1);
                    v0[3][q] = xor3(y0a, map(b40, m0[4][0]), map(b41, m0[4][1]));
                    v1[3][q] = xor3(y0b, map(b40, m1[4][0]), map(b41, m1[4][1]));
                };
                one(0);
                one(1);
                one(2);
                one(3);
            }
        }

        #[inline(always)]
        fn prepare_pivot<T: Input>(&mut self, m: usize, bytes: &[T; 5], p: usize, fp: &FusedPlan) {
            let Self { linear_sq, values, .. } = self;
            let maps = [load(&EVAL_PLANES[0][m]), load(&EVAL_PLANES[1][m])];
            let (p0, p1, p2, p3, p4) = (p, (p + 1) % 5, (p + 2) % 5, (p + 3) % 5, (p + 4) % 5);
            let (b0, b1, b2, b3, b4) = (&bytes[p0], &bytes[p1], &bytes[p2], &bytes[p3], &bytes[p4]);
            let lsq = &mut linear_sq[m];
            let [[mw4_0, mw4_1], [mca_0, mca_1], [mw0_0, mw0_1],
                 [mw2p_0, mw2p_1], [cab, cs]] = fp.0;
            unsafe {
                for q in 0..GROUP {
                    let t0 = xor(map(b0.broadcast(q, 0), mw4_0), map(b0.broadcast(q, 1), mw4_1));
                    let t1 = xor(map(b3.broadcast(q, 0), mca_0), map(b3.broadcast(q, 1), mca_1));
                    values[0][q] = _mm512_ternarylogic_epi64::<0x96>(
                        t1,
                        map(b1.broadcast(q, 0), maps[0]),
                        map(b1.broadcast(q, 1), maps[1]),
                    );
                    values[1][q] = _mm512_ternarylogic_epi64::<0x96>(
                        t0,
                        map(b2.broadcast(q, 0), mw0_0),
                        map(b2.broadcast(q, 1), mw0_1),
                    );
                    values[2][q] = xor(t1, mul(t0, cab));
                    values[3][q] = _mm512_ternarylogic_epi64::<0x96>(
                        t0,
                        map(b4.broadcast(q, 0), mw2p_0),
                        map(b4.broadcast(q, 1), mw2p_1),
                    );
                    lsq[q] = xor(lsq[q], mul(t0, cs));
                }
            }
        }

        #[inline(always)]
        fn reconstruct_and_accum4(&self, gs: [[u64; 2]; 8], out: &mut MixedAcc4) {
            unsafe {
                let zero = _mm512_setzero_si512();
                let g_even: [[u64; 2]; 4] = [gs[0], gs[2], gs[4], gs[6]];
                let g_odd: [[u64; 2]; 4] = [gs[1], gs[3], gs[5], gs[7]];
                let vg = [
                    _mm512_loadu_si512(g_even.as_ptr().cast()),
                    _mm512_loadu_si512(g_odd.as_ptr().cast()),
                ];
                let vg_xor = vg.map(|x| _mm512_xor_si512(x, _mm512_shuffle_epi32::<0x4e>(x)));
                for i in 0..MIXED {
                    // Combine the four z partials belonging to each of
                    // points 16..21 directly in ZMM registers, and read
                    // points 0..15 straight from `self.acc[0..2][i]` without
                    // bouncing through a 22-iteration stack-store loop.
                    let mut bytes = [splat(0); 3];
                    let acc0: &[u64; 8] = &*(&raw const self.acc[0][i]).cast();
                    let acc1: &[u64; 8] = &*(&raw const self.acc[1][i]).cast();
                    for k in 0..4 {
                        add_mapped_pair_vec(
                            &mut bytes,
                            splat(acc0[2 * k]),
                            &INVERSE[2 * k],
                            splat(acc0[2 * k + 1]),
                            &INVERSE[2 * k + 1],
                        );
                    }
                    for k in 0..4 {
                        add_mapped_pair_vec(
                            &mut bytes,
                            splat(acc1[2 * k]),
                            &INVERSE[8 + 2 * k],
                            splat(acc1[2 * k + 1]),
                            &INVERSE[8 + 2 * k + 1],
                        );
                    }
                    for p in 0..3 {
                        let v = self.acc[2 + p][i];
                        let v1 = _mm512_xor_si512(v, _mm512_shuffle_epi32::<0x4e>(v));
                        let v2 = _mm512_xor_si512(v1, _mm512_shuffle_i64x2::<0xb1>(v1, v1));
                        let lo = _mm512_broadcastq_epi64(_mm512_castsi512_si128(v2));
                        let hi = _mm512_broadcastq_epi64(_mm512_extracti32x4_epi32::<2>(v2));
                        add_mapped_pair_vec(&mut bytes, lo, &INVERSE[16 + 2 * p], hi, &INVERSE[16 + 2 * p + 1]);
                    }
                    let [va0, va1, va2] = SkipBlock::post_crt_words(bytes);
                    let a = &mut out.slots[i];
                    for (p, (u01, u2)) in [
                        (_mm512_unpacklo_epi64(va0, va1), _mm512_unpacklo_epi64(va2, zero)),
                        (_mm512_unpackhi_epi64(va0, va1), _mm512_unpackhi_epi64(va2, zero)),
                    ]
                    .into_iter()
                    .enumerate()
                    {
                        let vgh = vg[p];
                        let vgh_xor = vg_xor[p];
                        let p0 = _mm512_clmulepi64_epi128::<0x00>(u01, vgh);
                        let p1 = _mm512_clmulepi64_epi128::<0x11>(u01, vgh);
                        let u01_xor = _mm512_xor_si512(u01, _mm512_shuffle_epi32::<0x4e>(u01));
                        let p01 = _mm512_clmulepi64_epi128::<0x00>(u01_xor, vgh_xor);
                        let p2 = _mm512_clmulepi64_epi128::<0x00>(u2, vgh);
                        let p3 = _mm512_clmulepi64_epi128::<0x10>(u2, vgh);
                        a[0] = _mm512_xor_si512(a[0], p0);
                        a[1] = _mm512_xor_si512(a[1], _mm512_ternarylogic_epi64::<0x96>(p0, p1, p01));
                        a[2] = _mm512_ternarylogic_epi64::<0x96>(a[2], p1, p2);
                        a[3] = _mm512_xor_si512(a[3], p3);
                    }
                }
            }
        }
    }

    pub struct MixedAcc4 {
        slots: [[__m512i; 4]; MIXED],
    }

    impl MixedAcc4 {
        pub fn zero() -> Self {
            let z = unsafe { _mm512_setzero_si512() };
            Self { slots: [[z; 4]; MIXED] }
        }

        pub fn merge(&mut self, other: &Self) {
            unsafe {
                for (dst, src) in self.slots.iter_mut().zip(&other.slots) {
                    for (d, &s) in dst.iter_mut().zip(src) {
                        *d = _mm512_xor_si512(*d, s);
                    }
                }
            }
        }

        pub fn finish(&self) -> Vec<[u64; 5]> {
            let mut out = vec![[0u64; 5]; MIXED];
            unsafe {
                for (dst, parts) in out.iter_mut().zip(&self.slots) {
                    let s: [[u64; 2]; 4] = parts.map(|v| {
                        let y = _mm256_xor_si256(_mm512_castsi512_si256(v), _mm512_extracti64x4_epi64::<1>(v));
                        let x = _mm_xor_si128(_mm256_castsi256_si128(y), _mm256_extracti128_si256::<1>(y));
                        core::mem::transmute::<__m128i, [u64; 2]>(x)
                    });
                    *dst = [
                        s[0][0],
                        s[0][1] ^ s[1][0],
                        s[1][1] ^ s[2][0],
                        s[2][1] ^ s[3][0],
                        s[3][1],
                    ];
                }
            }
            out
        }
    }
}

/// Shared out-of-line wrapper for R12 8-vector 4-factor extension (`extend4_asm`).
///
/// # Safety
/// The three buffers satisfy the alignment and extent requirements of
/// `crate::skip_ext::extend4_asm`, with no overlap between inputs and outputs.
#[cfg(target_feature = "avx512f")]
#[inline(never)]
unsafe fn r12_extend4(v: *const u8, lo: *mut u8, hi: *mut u8) {
    // SAFETY: same preconditions as the caller.
    unsafe { crate::skip_ext::extend4_asm(v, lo, hi) }
}

