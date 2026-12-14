//! Differential tests and interleaved timing for two-coordinate WHIR projections.
//! cargo run --release -p experimental_primitives --example paired
use experimental_primitives::field::{F64, F128, Weights8, dot_base4, gf2_64x2::dot_paired};
use std::{hint::black_box, time::Instant};

fn draw(x: &mut u64) -> u64 {
    *x ^= *x << 13;
    *x ^= *x >> 7;
    *x ^= *x << 17;
    *x
}

#[inline(never)]
fn separate(w: &[Weights8], a: [&[F64]; 4], b: [&[F64]; 4]) -> [F128; 4] {
    let l = dot_base4(w, a);
    let h = dot_base4(w, b);
    std::array::from_fn(|j| l[j].reduce() + h[j].reduce().mul_by_y())
}

fn main() {
    let mut rng = 0x85279ac81u64;
    let mut count = 0;
    for k in [0, 1, 2, 5, 8, 16, 32, 64, 128] {
        for case in 0..24 {
            let mut limb = || match case {
                0 => 0, 1 => !0, 2 => 1 << 63, 3 => 1, _ => draw(&mut rng),
            };
            let w: Vec<_> = (0..k*8).map(|_| F128::new(limb(),limb())).collect();
            let weights: Vec<_> = w.as_chunks::<8>().0.iter().map(Weights8::new).collect();
            let a: [Vec<F64>;4] = std::array::from_fn(|_| (0..k*8+3).map(|_| F64(limb())).collect());
            let b: [Vec<F64>;4] = std::array::from_fn(|j| match case {
                4 => vec![F64(0); k*8+3],
                5 => a[j].clone(),
                _ => (0..k*8+3).map(|_| F64(limb())).collect(),
            });
            let l = std::array::from_fn(|j| &a[j][j..j+k*8]);
            let h = std::array::from_fn(|j| &b[j][j..j+k*8]);
            let oracle: [F128;4] = std::array::from_fn(|j| {
                (0..k*8).map(|i| w[i]*F128::new(l[j][i].0,h[j][i].0)).sum()
            });
            assert_eq!(separate(&weights,l,h),oracle);
            assert_eq!(dot_paired(&weights,l,h),oracle);
            for j in 0..4 {
                assert_eq!(dot_paired(&weights,[l[j]],[h[j]])[0],oracle[j]);
                count += 1;
            }
            if (k,case) == (128,23) {
                let time = |paired: bool| {
                    let begin = Instant::now();
                    for _ in 0..192 {
                        let (w,x,y) = (black_box(weights.as_slice()),black_box(l),black_box(h));
                        black_box(if paired {dot_paired(w,x,y)} else {separate(w,x,y)});
                    }
                    begin.elapsed().as_nanos()
                };
                println!("trial,split_ns,paired_ns");
                for i in 0..34 {
                    let (x,y) = if i%2 == 0 {(time(false),time(true))} else {
                        let y=time(true);
                        (time(false),y)
                    };
                    if i >= 2 { println!("{},{},{}",i-1,x,y) }
                }
            }
        }
    }
    eprintln!("checked {count} projections for N=1 and N=4 against two references");
}
