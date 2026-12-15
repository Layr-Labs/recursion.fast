//! Compare the carried WHIR projections with a fresh projection of the same stack.
use experimental_pcs::open6::{Level0, PointTerm, RingTerm};
use primitives::field::{F64, F128};
use primitives::multilinear::{eq_table, mle_eval, mle_eval_par};

fn add_bits(dst: &mut [F128; 64], word: F64, weight: F128) {
    for (z, value) in dst.iter_mut().enumerate() {
        if word.0 >> z & 1 != 0 {
            *value += weight;
        }
    }
}

#[test]
fn reuse_points_and_slices_match_direct() {
    const LOG: usize = 13;
    const N: usize = 1 << LOG;
    let mut seed = 0x6487_a54fu64;
    let mut word = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut stack: Vec<_> = (0..5 * N).map(|_| F64(word())).collect();
    stack[N / 2..N].fill(F64::ZERO);
    stack[2 * N..3 * N].fill(F64::ZERO);
    let mut ext = || F128::new(word(), word());
    let p: Vec<_> = (0..LOG + 3).map(|_| ext()).collect();
    let mut q = p.clone();
    q[LOG] = F128::ONE;
    let mut r = p.clone();
    r[LOG - 1] = F128::ZERO;
    // p,q collapse to one row point. r shares their low table only.
    let points = [p, q, r].map(|point| PointTerm { offset: 0, point, lambda: ext() });
    let lanes: Vec<F128> = stack
        .chunks_exact(N)
        .map(|lane| mle_eval(lane, &points[0].point[..LOG]))
        .collect();
    let y: F128 = lanes
        .iter()
        .zip(eq_table(&points[0].point[LOG..]))
        .map(|(&x, w)| x * w)
        .sum();
    assert_eq!(y, mle_eval_par(&stack, &points[0].point));
    for low in [None, Some(F128::ZERO), Some(F128::ONE)] {
        let mut point: Vec<_> = (0..LOG + 3).map(|_| ext()).collect();
        if let Some(v) = low {
            point[..4].fill(v);
        }
        let ring = RingTerm { offset: 0, point: point.clone(), weights: std::array::from_fn(|_| ext()) };
        let other = RingTerm {
            offset: N,
            point: (0..LOG).map(|_| ext()).collect(),
            weights: std::array::from_fn(|_| ext()),
        };
        let rings = [other, ring];
        let eq = eq_table(&point[..LOG]);
        let direct: Vec<[F128; 64]> = stack
            .chunks_exact(N)
            .map(|lane| {
                let mut bits = [F128::ZERO; 64];
                for (j, &v) in lane.iter().enumerate() {
                    add_bits(&mut bits, v, eq[j]);
                }
                bits
            })
            .collect();
        let new = || Level0::new(stack.clone(), LOG + 3, LOG, &points, &[], &rings, false);
        let (mut a, mut b) = (new(), new());
        b.reuse_points(&points[1].point, &lanes);
        b.reuse_slices(&point, &direct, &[]);
        for i in 0..3 {
            assert_eq!(a.table(), b.table(), "round {i}");
            let alpha = if i == 0 { low.unwrap_or_else(&mut ext) } else { ext() };
            let beta = ext();
            a.fold(alpha, beta);
            b.fold(alpha, beta);
        }
        assert_eq!(a.finish(), b.finish());
    }
}

/// The child stack is 14 slots of 2^18 words viewed as 28 lanes of 2^17.
/// Model the tree's low-four-coordinate reduction, keeping the physical
/// half-slot order, then compare every table including shifted products.
#[test]
fn p17s_half_slots_match_direct_with_shifted_and_zero_lanes() {
    const LOG: usize = 17;
    const N: usize = 1 << LOG;
    const LANES: usize = 28;
    let mut seed = 0x7539_21afu64;
    let mut word = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut stack: Vec<_> = (0..LANES * N).map(|_| F64(word())).collect();
    stack[N..2 * N].fill(F64::ZERO);
    stack[9 * N..9 * N + 4096].fill(F64::ZERO);
    stack[15 * N..16 * N].fill(F64::ZERO);
    stack[23 * N..24 * N].fill(F64(0x1234));
    let mut ext = || F128::new(word(), word());
    let ood: Vec<_> = (0..24).map(|_| ext()).collect();
    let mut tree: Vec<_> = (0..24).map(|_| ext()).collect();
    tree[1] = F128::ZERO;
    tree[3] = F128::ONE;
    let points = [PointTerm { offset: 0, point: ood.clone(), lambda: ext() }];
    let rings = [
        RingTerm { offset: 0, point: tree.clone(), weights: std::array::from_fn(|_| ext()) },
        RingTerm {
            offset: 24 * N,
            point: (0..19).map(|_| ext()).collect(),
            weights: std::array::from_fn(|_| ext()),
        },
    ];
    let words: Vec<_> = stack.chunks_exact(N).map(|q| mle_eval(q, &ood[..LOG])).collect();
    let low = eq_table(&tree[..4]);
    let mid = eq_table(&tree[4..LOG]);
    let mut slices = vec![[F128::ZERO; 64]; LANES];
    for s in 0..LANES / 2 {
        for t in 0..2 {
            let lane = 2 * s + t;
            let mut rows = [[F128::ZERO; 64]; 16];
            for (pm, &mass) in mid.iter().enumerate() {
                for i in 0..16 {
                    add_bits(&mut rows[i], stack[lane * N + 16 * pm + i], mass);
                }
            }
            for z in 0..64 {
                slices[lane][z] = (0..16).map(|i| low[i] * rows[i][z]).sum();
            }
        }
    }
    let new = || Level0::new(stack.clone(), 24, LOG, &points, &[], &rings, false);
    let (mut direct, mut cached) = (new(), new());
    cached.reuse_points(&ood, &words);
    cached.reuse_slices(&tree, &slices, &[]);
    for i in 0..7 {
        assert_eq!(direct.table(), cached.table(), "P17S round {i}");
        let (alpha, beta) = (ext(), ext());
        direct.fold(alpha, beta);
        cached.fold(alpha, beta);
    }
    assert_eq!(direct.finish(), cached.finish());
}
