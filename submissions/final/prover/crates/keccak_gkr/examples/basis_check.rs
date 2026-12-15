//! Cross-check field coordinate tables. Run with
//! cargo run --release --offline --locked -p experimental_keccak_gkr --example basis_check
#![allow(dead_code)]
#[path = "../src/basis.rs"]
mod basis;
use basis::{PolyEval, PowerBasis};
use primitives::field::F128;
use std::{hint::black_box, time::Instant};

fn next(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn main() {
    for s in [F128::ZERO, F128::ONE, F128::new(0xabcdef91, 0)] {
        assert!(PowerBasis::new(s).is_none());
    }
    let mut seed = 77377;
    let mut cases = vec![F128::new(0x2ecf5bb745ec6a45, 0x08e3172783a23f37)];
    for _ in 0..128 {
        cases.push(F128::new(next(&mut seed), next(&mut seed)));
    }
    for &s in &cases {
        let basis = PowerBasis::new(s).unwrap();
        let eval = PolyEval::new(s, 16);
        // Every basis vector on the field side and on the polynomial side.
        let mut v = F128::ONE;
        for j in 0..128 {
            let mut bits = [0u64; 2];
            bits[j / 64] = 1 << (j % 64);
            assert_eq!(basis.to_poly(v), bits);
            let x = F128::new(bits[0], bits[1]);
            assert_eq!(eval.eval(&basis.to_poly(x)), x);
            v *= s;
        }
        assert_eq!(basis.s128, v);
        for _ in 0..256 {
            let x = F128::new(next(&mut seed), next(&mut seed));
            assert_eq!(eval.eval(&basis.to_poly(x)), x);
        }
    }
    println!("129 full-degree elements, 3 dependent bases, both coordinate directions passed");
    if std::env::args().any(|s| s == "--bench") {
        for _ in 0..7 {
            let t = Instant::now();
            for &s in cases.iter().cycle().take(4096) {
                black_box(PowerBasis::new(black_box(s)).unwrap());
            }
            println!("{} ns/basis", t.elapsed().as_nanos() / 4096);
        }
    }
}
