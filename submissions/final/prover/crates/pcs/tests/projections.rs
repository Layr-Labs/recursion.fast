//! Exercise sparse level-zero projections through the public PCS interface.
use experimental_pcs::open6::{LaneTerm, Level0, PointTerm, RingTerm, Rounds};
use primitives::field::{F64, F128};
use primitives::multilinear::eq_table;

#[test]
fn sparse_terms_match_dense_after_zero_weights() {
    const LOG: usize = 10;
    const N: usize = 1 << LOG;
    const STRIDE: usize = 16;
    let mut seed = 0x37_5au64;
    let mut word = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let stack: Vec<_> = (0..13 * N).map(|_| F64(word())).collect();
    let mut ext = || F128::new(word(), word());
    // The weight on lane 15 is outside the committed prefix. Lanes 3
    // and 9 share a low pattern but meet only in a later round.
    let shared: Vec<_> = (0..N).map(|_| ext()).collect();
    let terms: Vec<_> = [0, 3, 9, 12, 15]
        .into_iter()
        .map(|lane| LaneTerm {
            lane,
            low: if lane == 3 || lane == 9 { shared.clone() } else { (0..N).map(|_| ext()).collect() },
            gamma: vec![ext()],
            lambda: ext(),
        })
        .collect();
    let points = [PointTerm { offset: 6 * N, point: (0..LOG + 1).map(|_| ext()).collect(), lambda: ext() }];
    let mut weight = vec![F128::ZERO; STRIDE * N];
    for t in &terms {
        for (j, &x) in t.low.iter().enumerate() {
            weight[j * STRIDE + t.lane] += x * t.gamma[0] * t.lambda;
        }
    }
    for p in &points {
        for (j, &x) in eq_table(&p.point).iter().enumerate() {
            let i = p.offset + j;
            weight[i % N * STRIDE + i / N] += x * p.lambda;
        }
    }
    for first in [F128::ZERO, F128::ONE, ext()] {
        let mut lanes = Level0::new(stack.clone(), LOG + 4, LOG, &points, &terms, &[], false);
        let data = (0..STRIDE * N)
            .map(|i| stack.get(i % STRIDE * N + i / STRIDE).copied().unwrap_or(F64::ZERO).into())
            .collect();
        let mut dense = Rounds::new(data, weight.clone(), STRIDE);
        for round in 0..4 {
            let alpha = if round == 0 { first } else { ext() };
            let beta = ext();
            assert_eq!(lanes.table(), dense.table(), "round {round}");
            lanes.fold(alpha, beta);
            dense.fold(alpha, beta);
        }
        assert_eq!(lanes.finish(), dense.into_parts());
    }
}

#[test]
fn sparse_sweeps_across_gaps_match_dense() {
    const LOG: usize = 17;
    const ROWS: usize = 1 << LOG;
    const BLOCK: usize = 1024;
    const STRIDE: usize = 8;
    let mut seed = 0x57b8_b573_66c1_12a1u64;
    let mut word = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut stack: Vec<_> = (0..7 * ROWS).map(|_| F64(word())).collect();
    for lane in stack.chunks_exact_mut(ROWS) {
        lane[30 * BLOCK..98 * BLOCK].fill(F64(17));
    }
    let mut sample = || F128::new(word(), word());
    let shared: Vec<_> = (0..BLOCK).map(|_| sample()).collect();
    let terms = [(0, 0), (1, 31), (2, 64), (5, 96), (7, 127)].map(|(lane, active)| {
        let mut gamma = vec![F128::ZERO; ROWS / BLOCK];
        gamma[active] = sample();
        LaneTerm { lane, low: shared.clone(), gamma, lambda: sample() }
    });
    let rings = [RingTerm {
        offset: 4 * ROWS + 32 * BLOCK,
        point: (0..15).map(|_| sample()).collect(),
        weights: std::array::from_fn(|_| sample()),
    }];
    let mut weight = vec![F128::ZERO; STRIDE * ROWS];
    for term in &terms {
        for (index, &high) in term.gamma.iter().enumerate() {
            for (position, &low) in term.low.iter().enumerate() {
                weight[(index * BLOCK + position) * STRIDE + term.lane] += low * high * term.lambda;
            }
        }
    }
    for ring in &rings {
        for (offset, value) in eq_table(&ring.point).into_iter().enumerate() {
            let index = ring.offset + offset;
            let mut bits = u128::from(value);
            while bits != 0 {
                weight[(index % ROWS) * STRIDE + index / ROWS] += ring.weights[bits.trailing_zeros() as usize];
                bits &= bits - 1;
            }
        }
    }
    let mut lanes = Level0::new(stack.clone(), LOG + 3, LOG, &[], &terms, &rings, false);
    let data = (0..STRIDE * ROWS)
        .map(|index| stack.get(index % STRIDE * ROWS + index / STRIDE).copied().unwrap_or(F64::ZERO).into())
        .collect();
    let mut dense = Rounds::new(data, weight, STRIDE);
    for round in 0..3 {
        let (alpha, beta) = (sample(), sample());
        assert_eq!(lanes.table(), dense.table(), "round {round}");
        lanes.fold(alpha, beta);
        dense.fold(alpha, beta);
    }
    assert_eq!(lanes.finish(), dense.into_parts());
}
