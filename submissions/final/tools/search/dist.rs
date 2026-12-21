// dist ROW0 N [SEED_HEX] -> dist{0,1,2}-ROW0.tsv. Each row is a byte length and a count.
use std::collections::BTreeMap;
use std::io::Write;
struct Rng(u64);
impl Rng { fn next(&mut self)->u64{ self.0^=self.0<<13; self.0^=self.0>>7; self.0^=self.0<<17; self.0.wrapping_mul(0x2545F4914F6CDD1D) } }
// C460: `w` in bits; a batch is its rows, then its labels as one bit stream padded to a byte (`graded_batch_bytes`)
fn batch(rng:&mut Rng, h:usize, q:usize, row:usize, w:&[usize])->usize{
    let mut p:Vec<u64>=(0..q).map(|_| rng.next()>>(64-h)).collect();
    p.sort_unstable(); p.dedup();
    let size=p.len()*row; let mut bits=0;
    for d in (0..h).rev(){ let n=p.len(); for x in p.iter_mut(){*x>>=1;} p.dedup(); bits+=(2*p.len()-n)*w[d]; }
    size+bits.div_ceil(8)
}
fn main(){
 let a:Vec<String>=std::env::args().collect();
 let row0:usize=a[1].parse().unwrap(); let n:usize=a[2].parse().unwrap();
 let seed = a.get(3).map_or(0x9E3779B97F4A7C15, |s|
     u64::from_str_radix(s.trim_start_matches("0x"), 16).expect("hexadecimal seed"));
 let mut rng = Rng(seed ^ row0 as u64);
 assert_ne!(rng.0, 0, "choose a seed distinct from ROW0");
 for (i,(q,row,parts)) in [(30usize,row0,&[(6usize,248usize),(1,244),(3,240),(4,236),(4,232),(4,228),(1,224)][..]),
                           (21,256,&[(7,248),(1,244),(3,240),(4,236),(4,232),(3,228)][..]),
                           (16,240,&[(8,248),(2,244),(3,240),(4,236),(4,232),(1,228)][..])].into_iter().enumerate(){
  // `fs6::merkle::WIDTHS` below the root, in bits (C460 nibble widths; C420's were 31/30/29 B, logCap 2^120)
  let mut w=vec![];for &(len,width) in parts{w.extend(std::iter::repeat_n(width,len))}
  let mut counts=BTreeMap::new();for _ in 0..n{*counts.entry(batch(&mut rng,w.len(),q,row,&w)).or_insert(0_u32)+=1;}
  let mut f=std::fs::File::create(format!("dist{}-{}.tsv",i,row0)).unwrap();for (b,c) in counts{writeln!(f,"{} {}",b,c).unwrap();}
 }
}
