// sim.rs: shape-B compact opening sizes at d1fe85b6's levels and the PoW cost of opening-budget policies.
// Sizes as fs6::merkle::compact_batch_bytes (29-B labels) or with 228-bit labels (ceil(228 s / 8) per batch).
// Cost unit: hashes; a passing query nonce at grind g costs 2^g expected hashes.
use std::env;
struct Rng(u64, u64, u64, u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let r = (self.1.wrapping_mul(5)).rotate_left(7).wrapping_mul(9);
        let t = self.1 << 17;
        self.2 ^= self.0; self.3 ^= self.1; self.1 ^= self.2; self.0 ^= self.3; self.2 ^= t; self.3 = self.3.rotate_left(45);
        r
    }
}
fn batch(pos: &mut Vec<usize>, path: usize) -> (usize, usize) {
    pos.sort_unstable(); pos.dedup();
    let u = pos.len(); let mut sibs = 0; let mut cur = pos.clone();
    for _ in 0..path {
        let mut par: Vec<usize> = cur.iter().map(|p| p >> 1).collect(); par.dedup();
        sibs += 2 * par.len() - cur.len(); cur = par;
    }
    (u, sibs)
}
const HT: [u32; 3] = [24, 23, 22];
const T: [usize; 3] = [36, 22, 17];
const WL: [usize; 3] = [200, 512, 496];
fn bytes(u: usize, s: usize, wl: usize, l228: bool) -> usize { u * wl + if l228 { (228 * s).div_ceil(8) } else { 29 * s } }
fn main() {
    let a: Vec<String> = env::args().collect();
    let n: usize = a[1].parse().unwrap();
    let mut rng = Rng(0x9E3779B97F4A7C15, 0xBF58476D1CE4E5B9, 0x94D049BB133111EB, 0x2545F4914F6CDD1D ^ a.get(2).map_or(1, |s| s.parse().unwrap()));
    // samples[level] = (u, s)
    let mut out = String::new();
    for i in 0..3 {
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            let mut p: Vec<usize> = (0..T[i]).map(|_| (rng.next() >> (64 - HT[i])) as usize).collect();
            v.push(batch(&mut p, HT[i] as usize));
        }
        for &(u, s) in &v { out.push_str(&format!("{i} {u} {s}\n")); }
        let m29: f64 = v.iter().map(|&(u, s)| bytes(u, s, WL[i], false) as f64).sum::<f64>() / n as f64;
        let m228: f64 = v.iter().map(|&(u, s)| bytes(u, s, WL[i], true) as f64).sum::<f64>() / n as f64;
        let ms: f64 = v.iter().map(|&(_, s)| s as f64).sum::<f64>() / n as f64;
        let mu: f64 = v.iter().map(|&(u, _)| u as f64).sum::<f64>() / n as f64;
        eprintln!("L{i}: uniq {mu:.3} sibs {ms:.2} bytes29 {m29:.1} bytes228 {m228:.1} saving {:.1}", m29 - m228);
    }
    std::fs::write(&a[3], out).unwrap();
}
