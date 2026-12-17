//! No dev-dependencies. Exercise the public encode/open interface against
//! an independent unfused transform, including the retained window boundary.
use experimental_pcs::{ntt::AdditiveNttF64, open6::Deferred};
use primitives::field::F64;

fn message(n: usize) -> Vec<F64> {
    let mut x = 23u64;
    (0..n)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            F64(x)
        })
        .collect()
}

fn scalar(width: usize, rate: usize, log_d: usize, msg: &[F64]) -> Vec<F64> {
    let ntt = AdditiveNttF64::standard(log_d);
    let mut words = msg.repeat(1 << rate);
    for level in rate..log_d {
        for (i, block) in words.chunks_exact_mut(width << (log_d - level)).enumerate() {
            let t = ntt.twiddle(level, i);
            let (top, bot) = block.split_at_mut(block.len() / 2);
            for (u, v) in top.iter_mut().zip(bot) {
                *u = *u + *v * t;
                *v = *v + *u;
            }
        }
    }
    words
}

#[test]
fn compare_windows() {
    parallel::set_num_threads(4);
    let (width, rate, log_d) = (46, 2, 16);
    let n = 1 << log_d;
    let msg = message(width * (n >> rate));
    let expected = scalar(width, rate, log_d, &msg);
    for held in [1, 2, 4] {
        let check_sink = |start: usize, rows: &[F64]| {
            assert_eq!(rows, &expected[start * width..][..rows.len()]);
        };
        let cw = Deferred::encode_coset(msg.clone(), width, rate, held, &check_sink);
        let split = n - held * (n >> rate);
        for pos in [
            vec![0, 1],
            vec![n - 2, n - 1],
            vec![split.saturating_sub(1), split, split + 1],
            (0..n).step_by(257).collect(),
            (n / 2 - 128..n / 2 + 128).collect(),
        ] {
            let opened = cw.rows(&[], &pos);
            assert_eq!(opened.len(), width * pos.len());
            for (row, p) in opened.chunks_exact(width).zip(pos) {
                assert_eq!(row, &expected[p * width..][..width]);
            }
        }
    }
}

#[test]
fn compare_all_sweeps() {
    parallel::set_num_threads(4);
    for width in [1, 7, 8, 9, 16, 24, 26, 32, 36, 46, 48, 50, 64, 104, 200] {
        for log_d in 3..=10 {
            let mut data = message(width << log_d);
            let expected = scalar(width, 0, log_d, &data);
            AdditiveNttF64::standard(log_d).encode_interleaved_in_place(&mut data, width, 0);
            assert_eq!(data, expected, "width={width}, log_d={log_d}");
        }
    }
}

/// Match the final level-zero commitment geometry, including 64-leaf
/// Merkle rebuilds. Keep only the expected openings in the test sink.
#[test]
#[ignore = "full 2^23 row encode"]
fn shape_b_openings() {
    parallel::set_num_threads(4);
    for width in [36, 46] {
        check_openings(width);
    }
}

fn check_openings(width: usize) {
    use std::sync::Mutex;
    use std::time::Instant;
    let queries: Vec<_> = (0..36usize).map(|i| (i * 1821 + 107) & 131071).collect();
    let mut pos: Vec<_> = queries
        .iter()
        .flat_map(|&i| (i * 64)..(i + 1) * 64)
        .collect();
    pos.sort_unstable();
    let expected = Mutex::new((vec![F64(0); pos.len() * width], 0usize));
    let sink = |start: usize, rows: &[F64]| {
        let end = start + rows.len() / width;
        let lo = pos.partition_point(|&p| p < start);
        let hi = pos.partition_point(|&p| p < end);
        if lo < hi {
            let mut saved = expected.lock().unwrap();
            for i in lo..hi {
                let base = (pos[i] - start) * width;
                saved.0[i * width..][..width].copy_from_slice(&rows[base..][..width]);
                saved.1 += 1;
            }
        }
    };
    let data = message(width << 17);
    let start = Instant::now();
    let cw = Deferred::encode_coset(data, width, 6, 16, &sink);
    eprintln!("full encoding took {:?}", start.elapsed());
    let (expected, count) = expected.into_inner().unwrap();
    assert_eq!(count, pos.len());
    for round in 0..6 {
        let start = Instant::now();
        let actual = cw.rows(&[], &pos);
        let elapsed = start.elapsed();
        assert_eq!(actual.len(), expected.len());
        for (a, b) in actual.chunks_exact(width).zip(expected.chunks_exact(width)) {
            assert_eq!(a, b);
        }
        eprintln!("opening {round} took {elapsed:?}");
    }
}

/// Compare the first extension level against every independently computed
/// row. Exercise sparse projection and the >64-block fallback on the same
/// message, including groups crossing virtual sub-block boundaries.
#[test]
fn extension_rows() {
    parallel::set_num_threads(4);
    let width = 32;
    let data = message(width << 11);
    let expected = scalar(width, 5, 16, &data);
    let cw = Deferred::encode(&data, width, 5, &|first, rows| {
        assert_eq!(rows, &expected[first * width..][..rows.len()]);
    });
    for count in [1, 8, 16, 24, 60, 64, 65, 128] {
        let mut pos: Vec<_> = (0..count).map(|i| 256 * (8 * (i % 32) + i / 32) + (i * 197 % 256)).collect();
        pos.sort_unstable();
        let opened = cw.rows(&[], &pos);
        assert_eq!(opened.len(), width * count);
        for (row, i) in opened.chunks_exact(width).zip(pos) {
            assert_eq!(row, &expected[i * width..][..width]);
        }
    }
}
