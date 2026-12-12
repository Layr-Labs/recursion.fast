#![allow(non_camel_case_types, non_snake_case, unused_unsafe)]
use primitives::bit_fold::{BLOCK as ROWS, BitFold};
use primitives::field::{F64, F128, F128x8, Prod8};
use primitives::multilinear::eq_table;
const ZCHUNK_LOG: usize = 12;
type __m512i = [u8; 64];
fn _mm512_setzero_si512() -> __m512i {
    [0; 64]
}
fn _mm512_set1_epi64(w: i64) -> __m512i {
    let v = w.to_le_bytes();
    std::array::from_fn(|i| v[i % 8])
}
fn _mm512_ternarylogic_epi64<const IMM: i32>(x: __m512i, y: __m512i, z: __m512i) -> __m512i {
    assert_eq!(IMM, 0x96);
    std::array::from_fn(|i| x[i] ^ y[i] ^ z[i])
}
fn _mm512_gf2p8affine_epi64_epi8<const IMM: i32>(x: __m512i, m: __m512i) -> __m512i {
    assert_eq!(IMM, 0);
    std::array::from_fn(|i| {
        let mut v = 0;
        for t in 0..8 {
            v |= (((x[i] & m[(i & !7) + 7 - t]).count_ones() & 1) as u8) << t;
        }
        v
    })
}
fn weight_matrices(w: &[F128; 8]) -> [u64; 16] {
    std::array::from_fn(|o| {
        let mut bits = 0;
        for b in 0..8 {
            for j in 0..8 {
                bits |= ((w[j].to_limbs()[o >> 3] >> (8 * (o % 8) + b)) & 1) << (8 * (7 - b) + j);
            }
        }
        bits
    })
}
fn bit_transpose_64bytes_m512(data: __m512i) -> __m512i {
    let mut dst = [0u8; 64];
    primitives::bits::bit_transpose_64bytes(&data, &mut dst);
    dst
}
fn store_f128(acc: [__m512i; 16], out: &mut [F128; 64]) {
    for (i, d) in out.iter_mut().enumerate() {
        let w = |k: usize| u64::from_le_bytes(std::array::from_fn(|o| acc[k + o][i]));
        *d = F128::new(w(0), w(8));
    }
}
fn _mm256_setr_epi32(a: i32, b: i32, c: i32, d: i32, e: i32, f: i32, g: i32, h: i32) -> [i32; 8] {
    [a, b, c, d, e, f, g, h]
}
unsafe fn _mm512_i32gather_epi64<const SCALE: i32>(offsets: [i32; 8], p: *const i64) -> __m512i {
    assert_eq!(SCALE, 8);
    std::array::from_fn(|i| unsafe { p.add(offsets[i / 8] as usize).read().to_le_bytes()[i % 8] })
}
