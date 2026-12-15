// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// CREDIT: https://github.com/binius-zk/binius64, Apache-2.0.
// Copyright 2025 The Binius Developers
// Copyright 2025 Irreducible, Inc.
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// Port of binius64's `crates/math/src/tensor_algebra.rs` for the 64-bit
// transition: K = F_{2^64} packing, E = GF(2^128) = K[y]/(y^2 + x*y + 1) opening field.

//! The rectangular `K ⊗ E` tensor-algebra transpose used by ring switching.

use primitives::field::{F64, F128};

use crate::pack::PACKING_WIDTH;

/// The degree of E = GF(2^128) over F_2 (the opening degree e).
pub const DEGREE_E: usize = 128;

/// Rectangular tensor-algebra transpose: `s_hat_v` (64 E-elements, the row
/// view of a `K (x)_F2 E` element) to `s_hat_u` (128 K-elements, the column
/// view).
///
/// ```text
///     bit i of s_hat_u[w]  ==  bit w of s_hat_v[i],   i in 0..64, w in 0..128
/// ```
///
/// `s_hat_u[w] = t_w` in the ring-switching construction.
pub fn transpose_s_hat(s_hat_v: &[F128; PACKING_WIDTH]) -> [F64; DEGREE_E] {
    // Group eight input elements at a time. The low and high halves
    // each give eight little-endian rows. Transposing them puts bit
    // j of row x in bit x of byte j, in the byte position of the group.
    const { assert!(PACKING_WIDTH == 64 && DEGREE_E == 128) };
    let mut s_hat_u = [F64::ZERO; DEGREE_E];
    for (group, rows) in s_hat_v.as_chunks::<8>().0.iter().enumerate() {
        let words = rows.map(u128::from);
        for (half, dst) in s_hat_u.chunks_exact_mut(64).enumerate() {
            let mut block = [0u8; 64];
            for (x, input) in block.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                *input = ((words[x] >> (64 * half)) as u64).to_le_bytes();
            }
            let mut cols = [0u8; 64];
            primitives::bits::bit_transpose_64bytes(&block, &mut cols);
            for (word, byte) in dst.iter_mut().zip(cols) {
                word.0 |= u64::from(byte) << (8 * group);
            }
        }
    }
    s_hat_u
}

#[cfg(test)]
mod tests {
    use super::*;
    use primitives::test_rng::Rng;

    /// Bit w of an E element in the basis `x^i y^j`, `w = 64 j + i` (w in 0..128).
    fn ext_bit(e: F128, w: usize) -> u64 {
        (u128::from(e) >> w & 1) as u64
    }

    #[test]
    fn rect_transpose_bit_relation() {
        let mut rng = Rng::new(1);
        let s_hat_v = std::array::from_fn(|_| rng.ext());
        let s_hat_u = transpose_s_hat(&s_hat_v);
        for i in 0..PACKING_WIDTH {
            for w in 0..DEGREE_E {
                assert_eq!(
                    (s_hat_u[w].0 >> i) & 1,
                    ext_bit(s_hat_v[i], w),
                    "bit ({i}, {w}) not transposed"
                );
            }
        }
    }
}
