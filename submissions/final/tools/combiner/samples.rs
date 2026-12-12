use std::{collections::BTreeMap, env, fs::File, io::{BufWriter, Write}};
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        x ^ (x >> 31)
    }
}
// Count edges of the trie by adding each sorted distinct leaf's suffix from
// its last common ancestor with the preceding leaf. Each binary branch accounts
// for two edges and each unary node contributes one authentication label.
fn opening(xs: &mut [u32], height: u32) -> (usize, u32) {
    xs.sort_unstable();
    let mut distinct = 1;
    let mut edges = height;
    for pair in xs.windows(2) {
        let xor = pair[0] ^ pair[1];
        if xor != 0 {
            distinct += 1;
            edges += 32 - xor.leading_zeros();
        }
    }
    (distinct, edges - 2 * (distinct as u32 - 1))
}
fn main() {
    let args: Vec<_> = env::args().collect();
    let n: u32 = args[1].parse().unwrap();
    let mut rng = Rng(args[2].parse().unwrap());
    let mut output = BufWriter::new(File::create(&args[3]).unwrap());
    for (level, &(height, base)) in [(23,35), (22,24), (21,17)].iter().enumerate() {
        let queries = [base - 1, base, base + 1, base + 2];
        let mut counts = BTreeMap::new();
        for _ in 0..n {
            let mut positions = [0u32; 40];
            for x in &mut positions[..base + 2] { *x = (rng.next() >> (64 - height)) as u32; }
            for &q in &queries {
                let (distinct, siblings) = opening(&mut positions[..q], height);
                *counts.entry((q, distinct, siblings)).or_insert(0u64) += 1;
            }
        }
        for ((q,u,s), cnt) in counts { writeln!(output, "{level} {q} {u} {s} {cnt}").unwrap(); }
    }
}
