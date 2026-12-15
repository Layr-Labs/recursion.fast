//! Offline differential check for the affine chi kernel. The vendored
//! batch benchmark's unit tests require external, non-workspace crates.
//! cargo run --release --offline --locked -p experimental_keccak_gkr --example cycle_check
//! Ported from Baker272 50e04ac; the one addition checks `Plan::sums` against
//! `PowerField::chi_quad` (`rf_chi_quad` on AVX-512), fed exactly as
//! `prover::prove_layer` feeds it on the default path (`LVM6_CYCLE=0`).
//! Append `-- --bench-scales` to time only the 320 cycle scales.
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

use cycle::{BATCH, Plan};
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
// Original rf-l85 recurrence for a single cycle, before batching.
fn scalar_scales(w: [F128; 5]) -> ([F128; 5], [F128; 5]) {
    let mut prefix = [F128::ONE; 5];
    for i in 1..5 {
        prefix[i] = prefix[i - 1] * w[i - 1];
    }
    let mut inv = (prefix[4] * w[4]).inv();
    let mut iw = [F128::ZERO; 5];
    for i in (0..5).rev() {
        iw[i] = prefix[i] * inv;
        inv *= w[i];
    }
    let mut a = [F128::ZERO; 5];
    a[0] = cycle::sqrt(w[4] * w[1] * w[3] * iw[0] * iw[2]);
    for i in [0, 2, 4, 1] {
        a[(i + 2) % 5] = a[i] * w[i] * iw[(i + 4) % 5];
    }
    let ia = std::array::from_fn(|i| a[(i + 1) % 5] * iw[(i + 4) % 5]);
    (a, ia)
}

fn check_scales() {
    let mut rng = Rng(0x9720);
    let mut groups: Vec<[[F128; 5]; BATCH]> = (0..BITS / 5 / BATCH)
        .map(|_| std::array::from_fn(|_| std::array::from_fn(|_| rng.ext())))
        .collect();
    groups[0][0] = [F128::ONE; 5];
    let scalar = || parallel::map_collect(BITS / 5, |j| scalar_scales(groups[j / BATCH][j % BATCH]));
    let batch = || parallel::map_collect(groups.len(), |j| cycle::batch_scales(&groups[j])).into_flattened();
    assert_eq!(scalar(), batch());
    println!("320 batched scales and inverses match scalar recurrence");
    if std::env::args().any(|arg| arg == "--bench-scales") {
        let mut times = [[0; 21]; 2];
        for round in 0..21 {
            for k in 0..2 {
                let variant = (k + round) % 2;
                let start = std::time::Instant::now();
                for _ in 0..16 {
                    std::hint::black_box(if variant == 0 { scalar() } else { batch() });
                }
                times[variant][round] = start.elapsed().as_nanos() / 16;
            }
        }
        for t in &mut times {
            t.sort_unstable();
        }
        println!(
            "{} threads, median ns per 320 scales, scalar {} batched {}",
            parallel::num_threads(), times[0][10], times[1][10]
        );
    }
}

fn main() {
    if let Ok(k) = std::env::var("LVM_THREADS") {
        parallel::set_num_threads(k.parse().expect("LVM_THREADS must be an integer"));
    }
    check_scales();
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
        // The old default path: split weights per position as `prove_layer` writes them.
        let mut split = vec![0; 2 * ROW];
        for j in 0..BITS {
            let [s0, s1] = field.split(&field.to_poly(weights[j]));
            split[j] = s0[0];
            split[BITS + j] = s0[1];
            split[2 * BITS + j] = s1[0];
            split[3 * BITS + j] = s1[1];
        }
        assert_eq!(split, field.split_row(&w, BITS));
        let old = field.chi_quad(&split, &c, r.each_ref().map(Vec::as_slice));
        assert_eq!(actual.map(|x| field.reduce(&x)), old.map(|x| field.reduce(&x)));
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
    println!("100 affine quads, eight sums (= chi_quad), folded decode and zero fallback passed");
}
