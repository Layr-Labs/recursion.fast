//! A table-free two-root weight: square the binary field element and apply tower conjugation.
use primitives::field::F128;

/// Conjugation is the 64th Frobenius iterate, so this is the 65th iterate.
#[inline]
pub(crate) fn twist(z: F128) -> F128 {
    z.square().frobenius()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_binary_basis_images_match_65_squarings() {
        for bit in 0..128 {
            let e = 1u128 << bit;
            let z = F128::new(e as u64, (e >> 64) as u64);
            assert_eq!(twist(z), (0..65).fold(z, |v, _| v.square()));
        }
    }
}
