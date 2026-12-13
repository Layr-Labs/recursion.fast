//! Compare the level builder to the cursor on a warm tile, with all buffers reused.
//! Build with RUSTFLAGS="-C target-cpu=native" for the machine under test.
use keccak256::{hash_many_keyed, hash_pairs_keyed_trimmed, hash_windows, Hash, WindowRows};
use std::hint::black_box;
use std::time::Instant;
const N: usize = 512;
const KEY: Hash = [117; 32];
const RUNS: usize = 31;
const REPS: usize = 12;

fn expand(src: &[u8], dst: &mut [u8]) {
    for (s, d) in src.chunks_exact(288).zip(dst.chunks_exact_mut(384)) {
        d[..40].fill(0);
        d[40..200].copy_from_slice(&s[..160]);
        d[224..264].copy_from_slice(&s[168..208]);
        d[288..328].copy_from_slice(&s[216..256]);
        d[352..384].copy_from_slice(&s[256..]);
        for j in 0..3 {
            for (offset, word) in [(200, 20), (264, 26), (328, 26)] {
                d[offset + 8 * j..offset + 8 * j + 8].copy_from_slice(&s[8 * word..8 * word + 8]);
            }
        }
    }
}

fn sample(f: &mut impl FnMut(&mut [Hash]), out: &mut [Hash]) -> f64 {
    let start = Instant::now();
    for _ in 0..REPS {
        f(black_box(out));
        black_box(&*out);
    }
    start.elapsed().as_secs_f64() * 1e6 / REPS as f64
}

fn run(layout: WindowRows, trim: bool, depth: usize) {
    use WindowRows::*;
    let width = match layout {
        Aligned46 => 384,
        Distinct36 => 288,
        Full32 => 256,
    };
    let mut s = 0xa8f16138bcac402du64;
    let bytes: Vec<u8> = (0..N * width / 8)
        .flat_map(|_| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s.to_le_bytes()
        })
        .collect();
    let mut full = vec![0u8; N * 384];
    let mut a = vec![[0u8; 32]; N];
    let mut b = vec![[0u8; 32]; N / 2];
    let mut levels = |out: &mut [Hash]| {
        let data = black_box(&bytes);
        match layout {
            Distinct36 => {
                expand(data, &mut full);
                hash_many_keyed(&KEY, &full, 384, 16, 368, &mut a);
            }
            Aligned46 => hash_many_keyed(&KEY, data, 384, 16, 368, &mut a),
            Full32 => hash_many_keyed(&KEY, data, 256, 0, 256, &mut a),
        }
        for h in 0..depth {
            let n = N >> h;
            let (prev, dst) = if h % 2 == 0 {
                (&a[..n], &mut b[..n / 2])
            } else {
                (&b[..n], &mut a[..n / 2])
            };
            let to = if h + 1 == depth { &mut *out } else { dst };
            if trim {
                hash_pairs_keyed_trimmed(&KEY, prev, to);
            } else {
                hash_many_keyed(&KEY, prev.as_flattened(), 64, 0, 64, to);
            }
        }
    };
    let mut cursor = |out: &mut [Hash]| {
        assert!(hash_windows(&KEY, layout, black_box(&bytes), depth, trim, out));
    };
    let mut x = vec![[0u8; 32]; N >> depth];
    let mut y = x.clone();
    let _ = (sample(&mut levels, &mut x), sample(&mut cursor, &mut y));
    assert_eq!(x, y);
    let mut old = [0.; RUNS];
    let mut new = [0.; RUNS];
    let mut ratios = [0.; RUNS];
    for i in 0..RUNS {
        if i % 2 == 0 {
            old[i] = sample(&mut levels, &mut x);
            new[i] = sample(&mut cursor, &mut y);
        } else {
            new[i] = sample(&mut cursor, &mut y);
            old[i] = sample(&mut levels, &mut x);
        }
        assert_eq!(x, y);
        ratios[i] = new[i] / old[i];
    }
    for list in [&mut old, &mut new, &mut ratios] {
        list.sort_by(f64::total_cmp);
    }
    println!(
        "{layout:?},{trim},{depth},{:.3},{:.3},{:.4},{:.4},{:.4}",
        old[15], new[15], ratios[7], ratios[15], ratios[23]
    );
}

fn main() {
    use WindowRows::*;
    println!("layout,trim,depth,levels_us,cursor_us,p25_ratio,median_ratio,p75_ratio");
    for (layout, trim, depth) in [
        (Aligned46, false, 6),
        (Full32, false, 5),
        (Distinct36, true, 6),
        (Full32, true, 5),
    ] {
        run(layout, trim, depth);
    }
}
