// dist ROW0 N -> dist{0,1,2}-ROW0.tsv : "bytes count" histograms of the three terminal trees' opening sizes
use std::collections::BTreeMap;
use std::io::Write;
struct Rng(u64);
impl Rng { fn next(&mut self)->u64{ self.0^=self.0<<13; self.0^=self.0>>7; self.0^=self.0<<17; self.0.wrapping_mul(0x2545F4914F6CDD1D) } }
fn batch(rng:&mut Rng, h:usize, q:usize, row:usize, w:&[usize])->usize{
    let mut p:Vec<u64>=(0..q).map(|_| rng.next()>>(64-h)).collect();
    p.sort_unstable(); p.dedup();
    let mut size=p.len()*row;
    for d in (0..h).rev(){ let n=p.len(); for x in p.iter_mut(){*x>>=1;} p.dedup(); size+=(2*p.len()-n)*w[d]; }
    size
}
fn main(){
 let a:Vec<String>=std::env::args().collect();
 let row0:usize=a[1].parse().unwrap(); let n:usize=a[2].parse().unwrap();
 let mut rng=Rng(0x9E3779B97F4A7C15 ^ row0 as u64);
 for (i,(q,row,parts)) in [(30usize,row0,[7usize,7,9]),(22,256,[8,7,7]),(17,240,[9,7,5])].into_iter().enumerate(){
  // `fs6::merkle::WIDTHS` below the root: 31/30/29 B (logCap 2^120, mean charging: `Params17BS.mchgBytesList`)
  let mut w=vec![];for (len,width) in parts.into_iter().zip([31usize,30,29]){w.extend(std::iter::repeat_n(width,len))}
  let mut counts=BTreeMap::new();for _ in 0..n{*counts.entry(batch(&mut rng,w.len(),q,row,&w)).or_insert(0_u32)+=1;}
  let mut f=std::fs::File::create(format!("dist{}-{}.tsv",i,row0)).unwrap();for (b,c) in counts{writeln!(f,"{} {}",b,c).unwrap();}
 }
}
