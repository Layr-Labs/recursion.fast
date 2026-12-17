use experimental_keccak_gkr::{Shape, Witness, OutputClaim, unpacked::UnpackedMode};
use primitives::field::{F128, F64};
use primitives::transcript::ProverState;

#[test]
fn six_checkpoints() {
    fs6::set_v6(true);
    let oracle = Box::leak(Box::new(fs6::oracle::Local::keyed(&[93; 32])));
    let mut x = 7463u64;
    let mut next = || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    let inputs: Vec<[u64;25]> = (0..8192).map(|_| std::array::from_fn(|_|next())).collect();
    let point: Vec<F128> = (0..13).map(|_| F128::new(next(),next())).collect();
    for depth in [3,4,4,3] {
        let shape = Shape::new(inputs.len(), depth);
        let mut words = vec![F64::ZERO; 1 << shape.stack_log()];
        let witness = Witness::generate(shape, &inputs, &mut words);
        let output = OutputClaim::of_inputs(shape,&inputs,point.clone());
        let mut ps = ProverState::v6(fs6::Transcript::start(oracle,&[37;824]));
        let start = std::time::Instant::now();
        let _ = witness.prove_unpacked_with(&mut ps, &words, &output, UnpackedMode::SHAPE_B);
        let elapsed = start.elapsed();
        let (body, trace) = ps.into_v6();
        println!("depth {depth} core {:?} transcript {} queries {}",elapsed,body.len(),trace.len());
    }
}
