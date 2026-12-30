//! Modified for TwinRows. Factor the next-round position weights by lane.
//! The claims the layers pass along, and what forming the next one takes.
//!
//! A [`Claim`] is a weighted sum of the bits of one state per segment. With `bit(y, j, i)` the
//! bit at position `j` of instance `i` of pack `y`, the claimed value is
//!
//! ```text
//!     sum over segments, packs y, positions j, instances i of
//!         eq(point, (y, segment)) * weights[j] * mu[i] * bit(y, j, i)
//! ```
//!
//! One layer turns a claim on the states after a round into a claim on the states before it.

use primitives::field::{F128, powers};
use primitives::multilinear::eq_table;
use verifier::keccak::{BITS, along};

use crate::rmfe::RMFE;
use crate::witness::Shape;
use verifier::keccak::{EMBED_BITS, PACK};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub value: F128,
    /// The weight of each instance of a pack.
    pub mu: [F128; PACK],
    /// A pack index, then a segment index.
    pub point: Vec<F128>,
    /// The weight of each bit position.
    pub weights: Vec<F128>,
}

/// The instance weights of a claim made at the polynomial point `s`: the value at `s` of each
/// unit vector's embedding.
pub fn mu_at(s: F128) -> [F128; PACK] {
    mu_from46(&powers(s, EMBED_BITS))
}

// R46. Reuse the same prefix when the caller has the full series.
pub(crate) fn mu_from46(powers: &[F128]) -> [F128; PACK] {
    std::array::from_fn(|i| {
        (0..EMBED_BITS)
            .filter(|b| RMFE.emb[i] >> b & 1 == 1)
            .map(|b| powers[b])
            .sum()
    })
}

pub fn dot(a: &[F128], b: &[F128]) -> F128 {
    a.iter().zip(b).map(|(&x, &y)| x * y).sum()
}

/// The weights of the claim a layer leaves on the state before `chi`.
///
/// The layer ends with `t[k] = sum_j eq[j] * T[j + k]` for `k` in `0..3`, which `beta` batches
/// into one weighted sum of `T`.
pub fn chi_weights(eq: &[F128], beta: F128) -> Vec<F128> {
    let mut out = vec![F128::ZERO; BITS];
    for j in 0..BITS {
        out[j] += eq[j];
        out[along(j, 1)] += beta * eq[j];
        out[along(j, 2)] += beta.square() * eq[j];
    }
    out
}

/// The claim the layers start from, once its challenges are drawn, valued at zero: a random
/// combination of the output lanes as words, bit `z` of a word weighing `x^z`.
pub fn first_claim(shape: Shape, r_low: &[F128], point: Vec<F128>, r_lane: &[F128]) -> Claim {
    let mu: [F128; PACK] = eq_table(r_low).try_into().expect("four low variables");
    assert_eq!(point.len(), shape.y_vars());
    let lanes = eq_table(r_lane);
    Claim {
        value: F128::ZERO,
        mu,
        point,
        weights: (0..BITS).map(|j| lanes[j / 64] * F128::new(1 << (j % 64), 0)).collect(),
    }
}

/// Apply the same pullback as linear_transpose(chi_weights(...)), or
/// linear_transpose(xy9_batch_weights(...)) for the nine-variable layout.
/// The six low coordinates index z, so each lane uses one scalar times
/// the same 64-entry table. Rho rotates the small table before expansion.
pub(crate) fn next_weights(local: &[F128], beta: F128) -> Vec<F128> {
    use primitives::field::F128x8;
    use primitives::hash::{RHO, PI};
    use primitives::multilinear::fill_eq_table;
    let mut z = [F128::ZERO; 128];
    fill_eq_table(&local[..6], F128::ONE, &mut z[..64]);
    z.copy_within(..64, 64);
    let mut high = [F128::ZERO; 32];
    let b2 = beta.square();
    let mut coeff = [F128::ZERO; 25];
    match local.len() {
        11 => {
            fill_eq_table(&local[6..], F128::ONE, &mut high);
            for y in 0..5 {
                for x in 0..5 {
                    let j = 5 * y;
                    coeff[j + x] = high[j + x] + beta * high[j + (x + 4) % 5] + b2 * high[j + (x + 3) % 5];
                }
            }
        }
        9 => {
            fill_eq_table(&local[6..], F128::ONE, &mut high[..8]);
            let powers = [F128::ONE, beta, b2, beta * b2, b2.square()];
            for i in 0..25 {
                coeff[i] = high[i / 5] * powers[i % 5];
            }
        }
        _ => unreachable!(),
    }
    let mut out = vec![F128::ZERO; BITS];
    let mut columns = [[F128::ZERO; 64]; 5];
    for (lane, dst) in out.chunks_exact_mut(64).enumerate() {
        let scale = F128x8::splat(coeff[PI[lane]]);
        let shift = RHO[lane] as usize;
        let src = &z[shift..shift + 64];
        for (r, block) in dst.as_chunks_mut::<8>().0.iter_mut().enumerate() {
            let vals = (F128x8::from_array(&src.as_chunks::<8>().0[r]) * scale).to_array();
            *block = vals;
            for (k, v) in vals.into_iter().enumerate() {
                columns[lane % 5][8 * r + k] += v;
            }
        }
    }
    for x in 0..5 {
        let mut correction = [F128::ZERO; 64];
        for i in 0..64 {
            correction[i] = columns[(x + 1) % 5][i] + columns[(x + 4) % 5][(i + 1) % 64];
        }
        for row in out.chunks_exact_mut(5 * 64) {
            for (dst, &delta) in row[64 * x..][..64].iter_mut().zip(&correction) {
                *dst += delta;
            }
        }
    }
    out
}
