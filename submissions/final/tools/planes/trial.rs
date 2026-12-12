fn main() {
    let mut state = 0x9a5c35f0f15e3a15u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut total = 0usize;
    for (vars, slots, mode) in [
        (8, 4, 0),
        (9, 2, 1),
        (10, 3, 2),
        (11, 4, 3),
        (12, 2, 4),
        (13, 3, 0),
        (13, 2, 1),
        (13, 1, 2),
        (13, 1, 3),
        (13, 1, 4),
        (14, 2, 1),
    ] {
        let r: Vec<_> = (0..vars)
            .map(|j| match mode {
                2 => {
                    if j % 2 == 0 {
                        F128::ONE
                    } else {
                        F128::ZERO
                    }
                }
                3 if j >= 9 => F128::ZERO,
                _ => F128::new(next(), next()),
            })
            .collect();
        let n = 32usize << vars;
        let mut stack: Vec<_> = (0..n * slots)
            .map(|i| F64(if mode == 4 { 1u64 << (i % 64) } else { next() }))
            .collect();
        let zero: Vec<_> = stack
            .chunks_exact_mut(1 << ZCHUNK_LOG)
            .enumerate()
            .map(|(i, c)| {
                let skip =
                    (mode == 1 && (i % 4 == 0 || i == 1)) || (mode == 3 && i >= n >> ZCHUNK_LOG);
                if skip {
                    c.fill(F64(0));
                }
                skip
            })
            .collect();
        let old = instance_slices(&stack, &zero, n, slots, &r);
        let new = instance_slices_scaled(&stack, &zero, n, slots, &r);
        assert!(old == new);
        let eq = eq_table(&r);
        for t in 0..2 {
            for s in 0..slots {
                for (i, z) in [(0, 0), (1, 63), (15, 7), (9, 32), (7, 48)] {
                    let direct: F128 = eq
                        .iter()
                        .enumerate()
                        .filter(|(k, _)| stack[s * n + t * n / 2 + 16 * k + i].0 >> z & 1 == 1)
                        .map(|(_, q)| *q)
                        .sum();
                    assert_eq!(new[slots * t + s][i][z], direct);
                }
            }
        }
        total += 2 * slots * 16 * 64;
        println!("vars {vars}, slots {slots}, mode {mode}: equal");
    }
    println!("{total} slice outputs equal");
}
