//! Exercise sparse level-zero projections through the public PCS interface.
use experimental_pcs::open6::{LaneTerm, Level0, PointTerm, Rounds};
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
