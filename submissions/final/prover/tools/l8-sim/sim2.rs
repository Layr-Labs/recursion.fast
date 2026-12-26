// sim2.rs: pruned-multiproof (uniq leaves u, siblings s) samples for a level of height ht with t uniform queries.
// usage: sim2 N SEED OUT ht:t [ht:t ...]   (cap lv = 0); writes "i u s" lines.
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
fn batch(pos: &mut Vec<usize>, path: usize, lv: usize) -> (usize, usize) {
    pos.sort_unstable(); pos.dedup();
    let u = pos.len(); let mut sibs = 0; let mut cur = pos.clone();
    for _ in 0..path - lv {
        let mut par: Vec<usize> = cur.iter().map(|p| p >> 1).collect(); par.dedup();
        sibs += 2 * par.len() - cur.len(); cur = par;
    }
    (u, sibs)
}
fn main() {
    let a: Vec<String> = env::args().collect();
    let n: usize = a[1].parse().unwrap();
    let seed: u64 = a[2].parse().unwrap();
    let mut rng = Rng(0x9E3779B97F4A7C15, 0xBF58476D1CE4E5B9, 0x94D049BB133111EB, 0x2545F4914F6CDD1D ^ seed);
    for _ in 0..16 { rng.next(); }
    let mut out = String::new();
    for (i, spec) in a[4..].iter().enumerate() {
        let f: Vec<usize> = spec.split(':').map(|x| x.parse().unwrap()).collect();
        let (ht, t, lv) = (f[0], f[1], *f.get(2).unwrap_or(&0));
        for _ in 0..n {
            let mut p: Vec<usize> = (0..t).map(|_| (rng.next() >> (64 - ht)) as usize).collect();
            let (u, s) = batch(&mut p, ht, lv);
            out.push_str(&format!("{i} {u} {s}\n"));
        }
    }
    std::fs::write(&a[3], out).unwrap();
}
