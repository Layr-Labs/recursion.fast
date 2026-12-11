//! `bit-products`: the product pass's payloads bit-sliced, for x86-64 with AVX-512F/BW and no GFNI (the tier
//! `v4p`), where [`crate::products_gfni`]'s outer products are not compiled. The same sums as
//! [`crate::prover`]'s digit buckets, whose bucket pass this feeds.
//!
//! A block position holds one bit of 512 instances, 32 packs of 16. Its payload is the 32 packs' unprojected `chi`
//! products `ones * (a + c) + b * c`, binary polynomials of degree at most 46 in the embeddings `a`, `b`, `c` of
//! the packs at three positions of a row. Elsewhere each product is a pair of carry-less multiplications. Here a
//! *plane* is one coefficient of all 32 packs, a 32-bit word, and a register holds a plane of 16 positions (a
//! quarter of a lane):
//!
//! 1. the 16 planes of the packs' instances, by one mask test per instance and position;
//! 2. the embeddings' 24 planes and the 47 planes of `ones * embedding`, both linear in the instance planes: sums
//!    of four entries of nibble tables of those planes;
//! 3. the 47 planes of a product by the schoolbook convolution, one AND-XOR (`VPTERNLOGQ`) per term;
//! 4. a 16 by 16 transpose per 16 planes, which leaves each position's planes side by side: its payload.
//!
//! The payload's bit `32 c + q` is coefficient `c` of pack `q`'s product (the digit buckets' own layout is
//! `48 q + c`; the sums are per payload bit, so the caller reads them in this order).

use core::arch::x86_64::*;

use verifier::keccak::{BITS, EMBED_BITS, PACK, RMFE_EMBED};

use crate::witness::BLOCK_WORDS;

/// Positions to a register, a 32-bit plane each.
const G: usize = 16;
/// Planes of a payload: a product's coefficients, rounded up to whole transposes.
pub(crate) const PLANES: usize = 2 * EMBED_BITS;
/// Words of a position's payload.
pub(crate) const WORDS: usize = PLANES * 32 / 64;
const _: () = assert!(PLANES % 16 == 0 && PACK == 16 && BLOCK_WORDS == 8 && 64 % G == 0);

/// The carry-less product of two polynomials of degree below 32.
const fn clmul32(a: u32, b: u32) -> u64 {
    let (mut p, mut i) = (0u64, 0);
    while i < 32 {
        if b >> i & 1 == 1 {
            p ^= (a as u64) << i;
        }
        i += 1;
    }
    p
}

/// The embedding of all ones.
const ONES: u32 = {
    let (mut o, mut u) = (0u32, 0);
    while u < PACK {
        o ^= RMFE_EMBED[u];
        u += 1;
    }
    o
};

/// `EMB_SEL[i]`: the instances of a pack whose embedding has coefficient `i`.
const EMB_SEL: [u16; EMBED_BITS] = {
    let mut t = [0u16; EMBED_BITS];
    let mut i = 0;
    while i < EMBED_BITS {
        let mut u = 0;
        while u < PACK {
            if RMFE_EMBED[u] >> i & 1 == 1 {
                t[i] |= 1 << u;
            }
            u += 1;
        }
        i += 1;
    }
    t
};

/// `ONES_SEL[n]`: the instances of a pack whose embedding times [`ONES`] has coefficient `n`.
const ONES_SEL: [u16; PLANES] = {
    let mut t = [0u16; PLANES];
    let mut n = 0;
    while n < PLANES {
        let mut u = 0;
        while u < PACK {
            if clmul32(ONES, RMFE_EMBED[u]) >> n & 1 == 1 {
                t[n] |= 1 << u;
            }
            u += 1;
        }
        n += 1;
    }
    t
};
const _: () = assert!(ONES_SEL[PLANES - 1] == 0 && ONES < 1 << EMBED_BITS);

#[repr(C, align(64))]
struct Masks([[u32; G]; PACK]);

/// The sum of the instance planes `s` selects, from their nibble tables.
#[inline(always)]
unsafe fn select(t: &[[__m512i; 16]; 4], s: u16) -> __m512i {
    let s = s as usize;
    unsafe {
        _mm512_xor_si512(
            _mm512_xor_si512(t[0][s & 15], t[1][s >> 4 & 15]),
            _mm512_xor_si512(t[2][s >> 8 & 15], t[3][s >> 12]),
        )
    }
}

/// Transpose 16 registers of 16 doublewords: doubleword `i` of register `g` becomes doubleword `g` of register `i`.
#[inline(always)]
unsafe fn transpose16(r: &mut [__m512i; 16]) {
    unsafe {
        let mut t = [_mm512_setzero_si512(); 16];
        let mut s = [_mm512_setzero_si512(); 16];
        for i in 0..8 {
            t[2 * i] = _mm512_unpacklo_epi32(r[2 * i], r[2 * i + 1]);
            t[2 * i + 1] = _mm512_unpackhi_epi32(r[2 * i], r[2 * i + 1]);
        }
        // `s[4 i + c]`, 128-bit lane `l`: column `4 l + c` of rows `4 i .. 4 i + 4`.
        for i in 0..4 {
            s[4 * i] = _mm512_unpacklo_epi64(t[4 * i], t[4 * i + 2]);
            s[4 * i + 1] = _mm512_unpackhi_epi64(t[4 * i], t[4 * i + 2]);
            s[4 * i + 2] = _mm512_unpacklo_epi64(t[4 * i + 1], t[4 * i + 3]);
            s[4 * i + 3] = _mm512_unpackhi_epi64(t[4 * i + 1], t[4 * i + 3]);
        }
        for i in 0..2 {
            for c in 0..4 {
                t[8 * i + c] = _mm512_shuffle_i32x4::<0x88>(s[8 * i + c], s[8 * i + 4 + c]);
                t[8 * i + 4 + c] = _mm512_shuffle_i32x4::<0xdd>(s[8 * i + c], s[8 * i + 4 + c]);
            }
        }
        for c in 0..8 {
            r[c] = _mm512_shuffle_i32x4::<0x88>(t[c], t[8 + c]);
            r[8 + c] = _mm512_shuffle_i32x4::<0xdd>(t[c], t[8 + c]);
        }
    }
}

/// Planes `n` of `ones * (a + c) + b * c` into `p`, from the planes `oa`, `oc` of `ones * a`, `ones * c` and the
/// embeddings' `b`, `c`: one block per literal `n`, whose loop over the convolution's terms has constant bounds, so
/// that it is unrolled into the terms that exist (`acc ^ (b[i] & c[n - i])`, one `VPTERNLOGQ` each).
macro_rules! convolve {
    ($p:ident, $oa:ident, $oc:ident, $b:ident, $c:ident; $($n:literal)*) => {$(
        {
            let mut acc = _mm512_xor_si512($oa[$n], $oc[$n]);
            let mut i = 0;
            while i < EMBED_BITS {
                if i <= $n && $n - i < EMBED_BITS {
                    acc = _mm512_ternarylogic_epi64::<0x78>(acc, $b[i], $c[$n - i]);
                }
                i += 1;
            }
            $p[$n] = acc;
        }
    )*};
}
const _: () = assert!(PLANES - 1 == 47);

/// Every position's payload of a block (`BITS` positions of eight words): `out[WORDS * j ..][.. WORDS]` gets
/// position `j`'s, bit `32 c + q` the coefficient `c` of `ones * (e[x] + e[x + 2]) + e[x + 1] * e[x + 2]` for pack
/// `q`, with `e[x]` the embeddings at the row's position `x` columns along (`chi`'s row, as `row_positions`).
///
/// # Safety
/// AVX-512F and AVX-512BW are enabled at compile time (the module's cfg); `out` is writable for `WORDS * BITS`
/// words.
pub(crate) unsafe fn block_payloads(block: &[u64], out: *mut u64) {
    assert!(block.len() >= BITS * BLOCK_WORDS);
    // SAFETY: the loads are inside `block` (asserted: positions below `BITS`), the stores inside `out` (the
    // caller's contract), and the features are enabled at compile time.
    unsafe {
        let zero = _mm512_setzero_si512();
        let mut masks = Masks([[0; G]; PACK]);
        let mut tables = [[zero; 16]; 4];
        let mut e = [[zero; EMBED_BITS]; 5];
        let mut o = [[zero; PLANES]; 5];
        let mut p = [zero; PLANES];
        let bits: [__m512i; PACK] = std::array::from_fn(|u| _mm512_set1_epi16((1u16 << u) as i16));
        for y in 0..5 {
            for z in (0..64).step_by(G) {
                for x in 0..5 {
                    let src = block.as_ptr().add((64 * (x + 5 * y) + z) * BLOCK_WORDS);
                    for g in 0..G {
                        let w = _mm512_loadu_si512(src.add(g * BLOCK_WORDS).cast());
                        for (mask, bit) in masks.0.iter_mut().zip(&bits) {
                            mask[g] = _mm512_test_epi16_mask(w, *bit);
                        }
                    }
                    for (k, table) in tables.iter_mut().enumerate() {
                        for m in 1..16usize {
                            let plane = _mm512_load_si512(masks.0[4 * k + m.trailing_zeros() as usize].as_ptr().cast());
                            table[m] = _mm512_xor_si512(table[m & (m - 1)], plane);
                        }
                    }
                    for (e, &s) in e[x].iter_mut().zip(&EMB_SEL) {
                        *e = select(&tables, s);
                    }
                    for (o, &s) in o[x].iter_mut().zip(&ONES_SEL) {
                        *o = select(&tables, s);
                    }
                }
                for x in 0..5 {
                    let (b, c) = (&e[(x + 1) % 5], &e[(x + 2) % 5]);
                    let (oa, oc) = (&o[x], &o[(x + 2) % 5]);
                    convolve!(p, oa, oc, b, c;
                        0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23
                        24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46);
                    p[PLANES - 1] = zero;
                    let dst = out.add((64 * (x + 5 * y) + z) * WORDS);
                    for (k, rows) in p.as_chunks_mut::<16>().0.iter_mut().enumerate() {
                        transpose16(rows);
                        for (g, row) in rows.iter().enumerate() {
                            _mm512_storeu_si512(dst.add(g * WORDS + 8 * k).cast(), *row);
                        }
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use primitives::field::gf2_64::mul_wide;
    use primitives::test_rng::Rng;

    use super::*;
    use crate::rmfe::RMFE;

    /// The payloads against the products pack by pack, on random blocks.
    #[test]
    fn payloads_are_the_products() {
        assert_eq!(ONES, RMFE.ones);
        let mut rng = Rng::new(0xB175);
        for round in 0..3 {
            let block: Vec<u64> = (0..BITS * BLOCK_WORDS)
                .map(|i| match round {
                    0 => rng.next_u64(),
                    1 => rng.next_u64() & rng.next_u64() & rng.next_u64(),
                    _ => 1u64.rotate_left((i * 7) as u32),
                })
                .collect();
            let mut out = vec![0u64; WORDS * BITS + 8];
            // SAFETY: `out` holds `WORDS * BITS` words.
            unsafe { block_payloads(&block, out.as_mut_ptr()) };
            let pack = |j: usize, q: usize| (block[j * BLOCK_WORDS + q / 4] >> (16 * (q % 4))) as u16;
            for y in 0..5 {
                for z in 0..64 {
                    for x in 0..5 {
                        let j = |d: usize| 64 * ((x + d) % 5 + 5 * y) + z;
                        for q in 0..32 {
                            let [a, b, c] = [0, 1, 2].map(|d| RMFE.embed(pack(j(d), q)) as u64);
                            let want = (mul_wide(RMFE.ones as u64, a ^ c) ^ mul_wide(b, c)) as u64;
                            for n in 0..PLANES {
                                let bit = 32 * n + q;
                                let got = out[WORDS * j(0) + bit / 64] >> (bit % 64) & 1;
                                assert_eq!(got, want >> n & 1, "round {round} y {y} z {z} x {x} q {q} n {n}");
                            }
                        }
                    }
                }
            }
            assert!(out[WORDS * BITS..].iter().all(|&w| w == 0), "nothing past the payloads");
        }
    }
}
