// Run beside dist*-188.tsv. Copy the chosen policy to search.rs before compiling.
// Usage: rustc -O --edition 2024 simulate_length.rs && ./simulate_length 1000000
// This estimates length and work from counts. It does not time a prover.
#[allow(dead_code)]
mod search;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    // Open interval so the geometric waiting time is always finite.
    fn uniform(&mut self) -> f64 {
        ((self.next() >> 12) as f64 + 0.5) / 4503599627370496.0
    }
}

fn load(i: usize) -> Vec<u16> {
    let mut sizes = vec![];
    let file = std::fs::read_to_string(format!("dist{i}-188.tsv")).unwrap();
    for line in file.lines() {
        let (x, n) = line.split_once(' ').unwrap();
        sizes.extend(std::iter::repeat_n(x.parse::<u16>().unwrap(), n.parse().unwrap()));
    }
    assert!(!sizes.is_empty());
    sizes
}

fn main() {
    let n: usize = std::env::args().nth(1).expect("sample count").parse().unwrap();
    assert!(n > 0);
    let mut rng = Rng(0xE115BEFC7031A5B1);
    let sizes = [load(0), load(1), load(2)];
    let mut lengths = Vec::with_capacity(n);
    let mut work = Vec::with_capacity(n);
    let mut draws = [0usize; 3];
    // Same per-draw price estimates as dp.py, with geometric variation.
    let rates = [10.05211154, 11.77199399, 0.19032911].map(|m| (-1f64 / (m * 1e6)).ln_1p());
    for _ in 0..n {
        let mut used = 0;
        let mut jobs = 0u64;
        for i in 0..3 {
            let t = search::stop(i, used);
            let mut best = usize::MAX;
            for _ in 0..search::TRIES[i] {
                let idx = ((rng.next() as u128 * sizes[i].len() as u128) >> 64) as usize;
                best = best.min(sizes[i][idx] as usize);
                jobs += 1 + (rng.uniform().ln() / rates[i]) as u64;
                draws[i] += 1;
                if best <= t {
                    break;
                }
            }
            used += best;
        }
        lengths.push(9635 + used);
        work.push(jobs);
    }

    lengths.sort_unstable();
    work.sort_unstable();
    let mm = |x: u64| x as f64 / 1e6;
    let pct = |x| lengths.partition_point(|&v| v < x) as f64 * 100. / n as f64;
    println!("goal {} caps {:?} samples {n}", search::TARGET, search::TRIES);
    println!("bytes mean {:.2} p50/90/99 {} {} {} below57566 {:.3}% below57438 {:.3}%",
             lengths.iter().sum::<usize>() as f64 / n as f64,
             lengths[n / 2], lengths[n * 9 / 10], lengths[n * 99 / 100], pct(57566), pct(57438));
    println!("M mean {:.2} p50/90/99/999 {:.2} {:.2} {:.2} {:.2} draws {:.2?}",
             mm(work.iter().sum()) / n as f64, mm(work[n / 2]), mm(work[n * 9 / 10]),
             mm(work[n * 99 / 100]), mm(work[n * 999 / 1000]),
             draws.map(|x| x as f64 / n as f64));
}
