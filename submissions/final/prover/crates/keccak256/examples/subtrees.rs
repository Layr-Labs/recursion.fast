//! Paired C35 microbenchmark, one warm tile, one thread. Both sides start
//! with packed words, fixed values and split projections already computed.
//! Excludes the transform, fixed-column arithmetic and the rest of the prover.
use keccak256::{hash_many_keyed, hash_pairs_keyed_trimmed, hash_subtrees, Hash, LeafBatch};
use std::hint::black_box;
use std::time::Instant;

const N: usize = 512;
const REPS: usize = 24;
const KEY: Hash = [0x6d; 32];
type Roots = [Hash; 8];

fn time(mut work: impl FnMut() -> Roots) -> f64 {
    let start = Instant::now();
    for _ in 0..REPS {
        black_box(work());
    }
    start.elapsed().as_secs_f64() * 1e6 / REPS as f64
}

fn main() {
    let mut s = 0x3141592653589793u64;
    let mut next = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    let packed: Vec<u8> = (0..N * 32).flat_map(|_| next().to_le_bytes()).collect();
    let extra: Vec<[u64; 5]> = (0..N).map(|_| std::array::from_fn(|_| next())).collect();
    let mut data = vec![0u8; N * 384];
    let mut a = vec![[0u8; 32]; N];
    let mut b = vec![[0u8; 32]; N / 2];
    let mut levels = || {
        for ((row, src), &[x, y, z, hi, lo]) in data
            .chunks_exact_mut(384)
            .zip(black_box(&packed).chunks_exact(256))
            .zip(black_box(&extra))
        {
            row[..40].fill(0);
            row[40..128].copy_from_slice(&src[..88]);
            row[128..136].copy_from_slice(&hi.to_le_bytes());
            row[136..144].copy_from_slice(&src[88..96]);
            row[144..152].copy_from_slice(&lo.to_le_bytes());
            row[152..168].copy_from_slice(&src[104..120]);
            row[168..176].copy_from_slice(&z.to_le_bytes());
            row[176..200].copy_from_slice(&src[120..144]);
            row[224..264].copy_from_slice(&src[144..184]);
            row[288..328].copy_from_slice(&src[184..224]);
            row[352..384].copy_from_slice(&src[224..]);
            for j in 0..3 {
                for (off, v) in [(200, y), (264, x), (328, x)] {
                    row[off + 8 * j..off + 8 * j + 8].copy_from_slice(&v.to_le_bytes());
                }
            }
        }
        hash_many_keyed(&KEY, &data, 384, 16, 368, &mut a);
        for n in [512, 128, 32] {
            hash_pairs_keyed_trimmed(&KEY, &a[..n], &mut b[..n / 2]);
            hash_pairs_keyed_trimmed(&KEY, &b[..n / 2], &mut a[..n / 4]);
        }
        Roots::try_from(&a[..8]).unwrap()
    };
    let fused = || {
        let mut out = [[0u8; 32]; 8];
        let batch = LeafBatch::C35 {
            packed: black_box(&packed),
            extra: black_box(&extra),
        };
        assert!(hash_subtrees(&KEY, batch, 6, true, &mut out));
        out
    };
    assert_eq!(levels(), fused());
    let _ = (time(&mut levels), time(fused));
    let mut baseline = [0.0; 31];
    let mut proposed = [0.0; 31];
    let mut ratios = [0.0; 31];
    for i in 0..31 {
        if i % 2 == 0 {
            baseline[i] = time(&mut levels);
            proposed[i] = time(fused);
        } else {
            proposed[i] = time(fused);
            baseline[i] = time(&mut levels);
        }
        ratios[i] = proposed[i] / baseline[i];
    }
    for xs in [&mut baseline, &mut proposed, &mut ratios] {
        xs.sort_by(f64::total_cmp);
    }
    println!(
        "{} lanes, 31 pairs, {REPS} tiles per sample, 512 rows per tile",
        keccak256::LANES
    );
    println!(
        "median us/tile: levels {:.3}, fused {:.3}",
        baseline[15], proposed[15]
    );
    println!(
        "fused / levels: p25 {:.4}, median {:.4}, p75 {:.4}",
        ratios[7], ratios[15], ratios[23]
    );
}
