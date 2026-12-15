//! A/B check that the cycle coordinates (`LVM6_CYCLE`) leave every proof byte unchanged.
//! Proves one batch through `Witness::prove` (the `prover::prove_layer` path) and prints a
//! digest of the openings and the proof. Run it twice and compare the two lines:
//!   LVM6_CYCLE=0 cargo run --release --offline --locked -p experimental_keccak_gkr --example cycle_ab
//!   LVM6_CYCLE=1 cargo run --release --offline --locked -p experimental_keccak_gkr --example cycle_ab
//! Optional arguments: `n_log depth` (default `18 12`: 512 blocks, every one written, two
//! segments, so the cycle guard holds on AVX-512F + VPCLMULQDQ builds).
//! `tree LOG_BLOCKS` (needs `--features cycle-portable`) instead runs the data tree's GKR layers
//! (`dev_tree_layers`: `tree::prove_tree_with`'s start group and `prover::prove_layer` loop) on the
//! tree's own witness (`tree::Tree::witness`), under a stand-in output claim on the plain
//! transcript. Off AVX-512, `cycle-portable` also exercises the cycle path itself.
use std::hash::{DefaultHasher, Hash, Hasher};

use experimental_keccak_gkr::{OutputClaim, Shape, Witness};
use primitives::field::F64;
use primitives::hash::STATE_LANES;
use primitives::transcript::ProverState;

fn main() {
    let raw: Vec<String> = std::env::args().skip(1).collect();
    if raw.first().map(String::as_str) == Some("tree") {
        #[cfg(feature = "cycle-portable")]
        return tree(raw.get(1).map_or(14, |v| v.parse().expect("LOG_BLOCKS")));
        #[cfg(not(feature = "cycle-portable"))]
        panic!("`tree` needs --features cycle-portable");
    }
    let args: Vec<usize> = raw.iter().map(|a| a.parse().expect("n_log depth")).collect();
    let (n_log, depth) = (args.first().copied().unwrap_or(18), args.get(1).copied().unwrap_or(12));
    let n = 1usize << n_log;
    let mut x = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    let inputs: Vec<[u64; STATE_LANES]> = (0..n).map(|_| std::array::from_fn(|_| next())).collect();
    let shape = Shape::new(n, depth);
    let mut committed = vec![F64(0); 1 << shape.stack_log()];
    let witness = Witness::generate(shape, &inputs, &mut committed);
    let mut ps = ProverState::from_label(b"keccak-gkr-cycle-ab");
    let instance = ps.sample_vec(shape.n_log());
    let output = OutputClaim::of_inputs(shape, &inputs, instance);
    ps.add_scalars(&output.lanes);
    let start = std::time::Instant::now();
    let openings = witness.prove(&mut ps, &committed, &output);
    let elapsed = start.elapsed();
    let proof = ps.into_proof();
    let mut h = DefaultHasher::new();
    format!("{openings:?}").hash(&mut h);
    format!("{proof:?}").hash(&mut h);
    println!(
        "n 2^{n_log} depth {depth} blocks {} LVM6_CYCLE={} digest {:016x} prove {:.1} ms",
        shape.n_blocks(),
        std::env::var("LVM6_CYCLE").unwrap_or_else(|_| "unset".into()),
        h.finish(),
        elapsed.as_secs_f64() * 1e3
    );
}

#[cfg(feature = "cycle-portable")]
fn tree(log_blocks: usize) {
    let mut x = 0x2545_F491_4F6C_DD1Du64 ^ log_blocks as u64;
    let blocks: Vec<[u64; 4]> = (0..1usize << log_blocks)
        .map(|_| {
            std::array::from_fn(|_| {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                x
            })
        })
        .collect();
    let tr = experimental_keccak_gkr::tree::Tree::new(blocks);
    let (witness, _stack) = tr.witness();
    drop(tr);
    let shape = witness.shape;
    let mut ps = ProverState::from_label(b"keccak-gkr-cycle-ab-tree");
    let instance = ps.sample_vec(shape.n_log());
    let lanes = std::array::from_fn(|_| ps.sample());
    let output = OutputClaim { instance, lanes };
    ps.add_scalars(&output.lanes);
    let start = std::time::Instant::now();
    let last = experimental_keccak_gkr::dev_tree_layers(&mut ps, &witness, &output);
    let elapsed = start.elapsed();
    let proof = ps.into_proof();
    let mut h = DefaultHasher::new();
    format!("{last:?}").hash(&mut h);
    format!("{proof:?}").hash(&mut h);
    println!(
        "tree 2^{log_blocks} data blocks: n 2^{} depth {} segments {} gkr blocks {} written {} LVM6_CYCLE={} digest {:016x} prove {:.1} ms",
        shape.n_log(),
        shape.depth(),
        shape.segments(),
        shape.n_blocks(),
        witness.written(),
        std::env::var("LVM6_CYCLE").unwrap_or_else(|_| "unset".into()),
        h.finish(),
        elapsed.as_secs_f64() * 1e3
    );
}
