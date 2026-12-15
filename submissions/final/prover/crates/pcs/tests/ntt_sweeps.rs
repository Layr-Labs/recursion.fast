//! Run this integration test with each assembly tier's RUSTFLAGS.
use primitives::field::F64;

// Exercise the private kernels directly without enabling the upstream test RNG.
#[allow(dead_code)]
#[path = "../src/ntt/kernels.rs"]
mod kernels;

/// Independent layer-by-layer oracle for the radix-4 and radix-8 sweeps.
/// Cover a separate source stage, in-place data, 28 words padded to 32,
/// complete chunks, short tails, and every possible single zero twiddle.
#[test]
fn fused_sweeps_match_scalar() {
    use kernels::{butterfly_interleaved_fused_2layer_masked, butterfly_interleaved_fused_3layer_masked};

    let mut seed = 0x07a0_0512u64;
    let mut word = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for levels in [2usize, 3] {
        let radix = 1usize << levels;
        let full = ((1u16 << radix) - 1) as u8;
        for (height, width) in [(1, 1), (1, 8), (1, 15), (1, 16), (1, 17), (1, 28), (1, 32), (3, 32), (2, 64), (4, 256)] {
            let stride = height * width;
            let data: Vec<_> = (0..radix * stride)
                .map(|i| if width == 32 && i % width < 4 { F64::ZERO } else { F64(word()) })
                .collect();
            // Zeros in each position, then no zeros, then all zeros.
            for zero in 0..=radix {
                let tw: [F64; 7] = std::array::from_fn(|i| {
                    if i == zero || zero == radix { F64::ZERO } else { F64(word().max(1)) }
                });
                let mut want = data.clone();
                for layer in 0..levels {
                    let half = want.len() >> (layer + 1);
                    for (b, pair) in want.chunks_exact_mut(2 * half).enumerate() {
                        let t = tw[(1 << layer) - 1 + b];
                        let (u, v) = pair.split_at_mut(half);
                        for (a, b) in u.iter_mut().zip(v) {
                            *a = *a + *b * t;
                            *b = *b + *a;
                        }
                    }
                }
                for staged in [false, true] {
                    for mask in [full, full & 0x59] {
                        let mut out = if staged { vec![F64(u64::MAX); data.len()] } else { data.clone() };
                        let src = staged.then_some(data.as_slice());
                        if levels == 2 {
                            let t: &[F64; 3] = tw[..3].try_into().unwrap();
                            butterfly_interleaved_fused_2layer_masked(&mut out, src, t, height, width, mask);
                        } else {
                            butterfly_interleaved_fused_3layer_masked(&mut out, src, &tw, height, width, mask);
                        }
                        // The masked API makes no promise about dead slabs.
                        for (i, slab) in out.chunks_exact(stride).enumerate() {
                            if mask & (1 << i) != 0 {
                                assert_eq!(
                                    slab, &want[i * stride..][..stride],
                                    "radix={radix} height={height} width={width} zero={zero} staged={staged} mask={mask} slab={i}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}
