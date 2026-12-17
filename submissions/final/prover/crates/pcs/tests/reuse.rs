//! Compare the carried WHIR projections with a fresh projection of the same stack.
use experimental_pcs::open6::{Level0, PointTerm, RingTerm, shifted_projection, shifted_word};
use primitives::field::{F64, F128};
use primitives::multilinear::{eq_table, mle_eval_lanes, mle_eval_par};

fn add_bits(dst: &mut [F128; 64], word: F64, weight: F128) {
    for (z, value) in dst.iter_mut().enumerate() {
        if word.0 >> z & 1 != 0 {
            *value += weight;
        }
    }
}

#[test]
fn reuse_matches_direct_including_cross_group_carries() {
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
    // In particular, X times lane 0 is nonzero at the start of its zero half.
    stack[N / 2..N].fill(F64::ZERO);
    stack[2 * N..3 * N].fill(F64::ZERO);
    assert_ne!(shifted_word(&stack[..N], N / 2), F64::ZERO);
    let mut ext = || F128::new(word(), word());
    let p: Vec<_> = (0..LOG + 3).map(|_| ext()).collect();
    let mut q = p.clone();
    q[LOG] = F128::ONE;
    let mut r = p.clone();
    r[LOG - 1] = F128::ZERO;
    // p,q collapse to one row point. r shares their low table only.
    let points = [p, q, r].map(|point| PointTerm { offset: 0, point, lambda: ext() });
    let (y, lanes) = mle_eval_lanes(&stack, &points[0].point, LOG);
    assert_eq!(y, mle_eval_par(&stack, &points[0].point));
    for low in [None, Some(F128::ZERO), Some(F128::ONE)] {
        let mut point: Vec<_> = (0..LOG + 3).map(|_| ext()).collect();
        if let Some(v) = low {
            point[..4].fill(v);
        }
        let ring = RingTerm { offset: 0, point: point.clone(), weights: std::array::from_fn(|_| ext()), lane_weights: None };
        let other = RingTerm {
            offset: N,
            point: (0..LOG).map(|_| ext()).collect(),
            weights: std::array::from_fn(|_| ext()),
            lane_weights: None,
        };
        let rings = [other, ring];
        let eq = eq_table(&point[..LOG]);
        let high = eq_table(&point[4..LOG]);
        let mut direct = Vec::new();
        let mut shifted = Vec::new();
        for (l, lane) in stack.chunks_exact(N).enumerate() {
            let mut bits = [F128::ZERO; 64];
            let mut rows = [[F128::ZERO; 64]; 17];
            for (j, &v) in lane.iter().enumerate() {
                add_bits(&mut bits, v, eq[j]);
                add_bits(&mut rows[j % 16], v, high[j / 16]);
                if j % 16 == 0 {
                    add_bits(&mut rows[16], shifted_word(lane, j), high[j / 16]);
                }
            }
            direct.push(bits);
            if l % 2 == 0 {
                shifted.push(shifted_projection(&rows, &eq_table(&point[..4])));
            }
        }
        let new = || Level0::new(stack.clone(), LOG + 3, LOG, &points, &[], &rings, false);
        let (mut a, mut b) = (new(), new());
        b.reuse_point(&points[1].point, &lanes);
        b.reuse_ring(&point, &direct, &shifted);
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

#[test]
fn masked_projection_keeps_the_original_lane_order() {
    use primitives::multilinear::mle_eval_lanes_masked;

    const LOG: usize = 13;
    let zero_lanes = (1u64 << 1) | (1 << 5) | (1 << 63);
    let point: Vec<_> = (0..LOG + 7).map(|i| F128::new(i as u64 + 2, i as u64 + 19)).collect();
    let stack: Vec<_> = (0..65 << LOG)
        .map(|index: usize| {
            let lane = index >> LOG;
            if lane < 64 && zero_lanes & (1 << lane) != 0 {
                F64::ZERO
            } else {
                F64((index as u64).wrapping_mul(0x9e3779b97f4a7c15))
            }
        })
        .collect();
    let reference = mle_eval_lanes(&stack, &point, LOG);
    assert_eq!(mle_eval_lanes_masked(&stack, &point, LOG, zero_lanes), reference);
    assert_eq!(reference.1.len(), 65);
    assert_ne!(reference.1[64], F128::ZERO);
}
