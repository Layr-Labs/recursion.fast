//! Offline differential check for the affine chi kernel. The vendored
//! batch benchmark's unit tests require external, non-workspace crates.
//! cargo run --release --offline --locked -p experimental_keccak_gkr --example cycle_check
#![allow(dead_code)]
#[path = "../src/basis.rs"]
mod basis;
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "pclmulqdq"))]
#[path = "../src/clmul.rs"]
mod clmul;
#[path = "../src/cycle.rs"]
mod cycle;
#[path = "../src/power.rs"]
mod power;

use cycle::Plan;
use power::{PowerField, get, set};
use primitives::field::F128;
use verifier::keccak::{BITS, along};
const ROW: usize = BITS * 2;

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn ext(&mut self) -> F128 {
        F128::new(self.next_u64(), self.next_u64())
    }
}
fn main() {
    let field = PowerField::new(F128::new(0x2ecf5bb745ec6a45, 0x08e3172783a23f37)).unwrap();
    let mut rng = Rng(919);
    for i in 0..100 {
        let mut weights = (0..BITS).map(|_| rng.ext()).collect::<Vec<_>>();
        if i == 1 {
            weights.fill(F128::ONE);
        }
        let kappa = if i == 2 { F128::ZERO } else { rng.ext() };
        let plan = Plan::new(&field, &weights, kappa).unwrap();
        let mut raw = vec![0; 4 * ROW];
        let mut code = raw.clone();
        if i != 0 {
            for x in &mut raw {
                *x = rng.next_u64();
            }
        }
        if i == 3 {
            raw.copy_within(0..ROW, ROW);
        }
        plan.encode(&raw, &mut code);
        let rows = |v: &[u64]| -> [Vec<u64>; 4] { std::array::from_fn(|i| v[i * ROW..(i + 1) * ROW].to_vec()) };
        let r = rows(&raw);
        let a = rows(&code);
        let mut w = vec![0; ROW];
        let mut c = vec![0; ROW];
        for j in 0..BITS {
            set(&mut w, BITS, j, &field.to_poly(weights[j]));
            set(
                &mut c,
                BITS,
                j,
                &field.to_poly(kappa * (weights[j] + weights[along(j, 2)])),
            );
        }
        let sources: [(usize, usize); 25] = std::array::from_fn(|i| (along(i * 64, 1), along(i * 64, 2)));
        let expected = field.quad_sums_portable(
            &field.split_row(&w, BITS),
            &c,
            r.each_ref().map(Vec::as_slice),
            BITS,
            64,
            &sources,
        );
        let actual = plan.sums(a.each_ref().map(Vec::as_slice));
        assert_eq!(actual.map(|x| field.reduce(&x)), expected.map(|x| field.reduce(&x)));
        let eq = [rng.ext(), rng.ext(), rng.ext()].map(|v| field.to_poly(v));
        let fold = |x: &[Vec<u64>; 4]| {
            let mut out = vec![0; ROW];
            field.fold_row(
                &mut out,
                &x[0],
                [(x[1].as_slice(), &eq[0]), (&x[2], &eq[1]), (&x[3], &eq[2])],
                BITS,
            );
            out
        };
        let folded = fold(&r);
        let original = plan.decode(&field, &fold(&a));
        for j in 0..BITS {
            assert_eq!(field.to_poly(original[j]), get(&folded, BITS, j));
        }
        weights[i] = F128::ZERO;
        assert!(Plan::new(&field, &weights, kappa).is_none());
    }
    println!("100 affine quads, eight sums, folded decode and zero fallback passed");
}
