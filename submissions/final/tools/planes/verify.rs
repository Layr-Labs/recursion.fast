// Separate reference multiplication by carryless convolution and division by X^8+X^4+X^3+X+1.
fn reference(a: u8, b: u8) -> u8 {
    let mut r = 0u16;
    for i in 0..8 {
        if b >> i & 1 == 1 {
            r ^= (a as u16) << i;
        }
    }
    for j in (8..=14).rev() {
        if r >> j & 1 == 1 {
            r ^= 0x11b << (j - 8);
        }
    }
    r as u8
}
fn main() {
    let mut seed = 0xdead5eed731588a7u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut checked = 0;
    let mut rejected = 0;
    for m in 0..3 {
        for case in 0..100 {
            let w: [V; 5] = std::array::from_fn(|_| {
                std::array::from_fn(|_| {
                    let b = match case {
                        0 => 1,
                        1 => 255,
                        _ => ((next() % 255) + 1) as u8,
                    };
                    u64::from_le_bytes([b; 8])
                })
            });
            let plan = scaled_plan(w, w.map(try_inv_splatted), m, splat(SQRT_MAT)).unwrap();
            for i in 0..5 {
                for j in 0..8 {
                    let mut z = w;
                    z[i][j] = 0;
                    assert!(scaled_plan(z, z.map(try_inv_splatted), m, splat(SQRT_MAT)).is_none());
                    rejected += 1;
                }
            }
            let bytes = std::array::from_fn(|_| {
                Packed4(std::array::from_fn(|_| std::array::from_fn(|_| next())))
            });
            let mut values = [[[0; 8]; 16]; 4];
            let mut sq = [[0; 8]; 16];
            prepare(&bytes, &plan, &mut values, &mut sq);
            let x: [[V; 16]; 5] = std::array::from_fn(|i| {
                std::array::from_fn(|q| {
                    xor(
                        map(splat(bytes[i].read(q, 0)), EVAL[0][m]),
                        map(splat(bytes[i].read(q, 1)), EVAL[1][m]),
                    )
                })
            });
            let mut inputs = [[[0; 8]; 5]; 65];
            extend8(&x, |i, v| inputs[i] = v);
            let mut lsq = [[0; 8]; 65];
            extend8(&[sq], |i, [v]| lsq[i] = v);
            extend8(&values, |i, [a, b, c, d]| {
                let got = xor(xor(mul(a, b), mul(c, d)), map(lsq[i], splat(SQ_MAT)));
                for lane in 0..8 {
                    for j in 0..8 {
                        let xs = inputs[i].map(|v| v[lane].to_le_bytes()[j]);
                        let mut want = 0;
                        for t in 0..5 {
                            want ^= reference(
                                w[t][lane] as u8,
                                reference(xs[(t + 1) % 5], xs[(t + 2) % 5]),
                            );
                        }
                        assert_eq!(got[lane].to_le_bytes()[j], want, "m={m} case={case} i={i}");
                        checked += 1;
                    }
                }
            });
        }
    }
    assert_eq!(checked, 1248000);
    println!(
        "Passed {checked} weighted chi comparisons across 24 CRT points and 65 mixed slots, plus {rejected} zero-weight dispatch tests"
    );
}
