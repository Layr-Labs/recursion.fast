//! Standalone tmpfs microbenchmark. Link with the prover workspace's parallel rlib.
//! Use a fresh directory as the sole argument. Timed sections exclude setup and validation.
use std::{fs::File, io::Read, os::unix::fs::FileExt, time::Instant};

fn main() -> std::io::Result<()> {
    const N: usize = 4 << 20;
    const C: usize = 256 << 10;
    parallel::set_num_threads(8);
    parallel::init();
    let path = std::path::PathBuf::from(std::env::args_os().nth(1).unwrap()).join("leaf.bin");
    let mut src = vec![0u8; N];
    File::open("/dev/urandom")?.read_exact(&mut src)?;
    std::fs::write(&path, &src)?;
    // Give the serial path reusable, resident buffers too. Both paths include open/stat.
    let mut staging = vec![1u8; N];
    let mut dst = vec![2u8; N];
    let mut samples = [Vec::new(), Vec::new()];
    for batch in 0..27 {
        for variant in [0, 1, 1, 0] {
            dst.fill(0);
            let start = Instant::now();
            {
                let mut file = File::open(&path)?;
                assert_eq!(file.metadata()?.len(), N as u64);
                if variant == 0 {
                    file.read_exact(&mut staging)?;
                    dst.copy_from_slice(std::hint::black_box(&staging));
                } else {
                    parallel::chunks_mut(&mut dst, C, |i, buf| {
                        file.read_exact_at(buf, (i * C) as u64).unwrap();
                    });
                }
            }
            let us = start.elapsed().as_secs_f64() * 1e6;
            assert_eq!(dst, src);
            if batch >= 2 { samples[variant].push(us); }
        }
    }
    for (name, mut times) in ["read+copy", "parallel direct"].into_iter().zip(samples) {
        times.sort_by(f64::total_cmp);
        println!("{name} ({} samples): median {:.1} us, quartiles {:.1} / {:.1} us",
                 times.len(), (times[24]+times[25])/2., times[12], times[37]);
    }
    std::fs::remove_file(path)
}
