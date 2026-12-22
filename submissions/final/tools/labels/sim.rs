// sim N seed FRONT  W0 W1 W2  (widths comma lists, depth 1..H)  M0 M1 M2 (trials per pass, millions)  TARGET2 TRIES2 [TOTAL_TARGET]
// Graded search as d16525cd runs it: levels 0,1 first passing draw; level 2 best of TRIES2, stop at <= TARGET2
// (or, with TOTAL_TARGET, stop at <= min(TARGET2, TOTAL_TARGET - FRONT - used)).
use std::env;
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
    let a:Vec<String>=env::args().collect();
    let n:usize=a[1].parse().unwrap(); let seed:u64=a[2].parse().unwrap(); let front:usize=a[3].parse().unwrap();
    let w:Vec<Vec<usize>>=(4..7).map(|i| a[i].split(',').map(|x| x.parse().unwrap()).collect()).collect();
    let m:Vec<f64>=(7..10).map(|i| a[i].parse().unwrap()).collect();
    let target2:usize=a[10].parse().unwrap(); let tries2:usize=a[11].parse().unwrap();
    let total_target:usize= if a.len()>12 { a[12].parse().unwrap() } else { 0 };
    // level-0 wire row: 324 B (4-byte plane coordinate + 40 words; the two zero lanes are not sent); SIM_ROW0 overrides
    let row0:usize=env::var("SIM_ROW0").ok().and_then(|x| x.parse().ok()).unwrap_or(324);
    let rows=[row0,256,240]; let q=[30usize,21,17];
    let mut rng=Rng(seed|1);
    let mut tot=Vec::with_capacity(n); let mut trials=0f64; let mut sums=[0f64;3];
    for _ in 0..n{
        let b0=batch(&mut rng,w[0].len(),q[0],rows[0],&w[0]);
        let b1=batch(&mut rng,w[1].len(),q[1],rows[1],&w[1]);
        let tgt= if total_target>0 { target2.min(total_target.saturating_sub(front+b0+b1)) } else { target2 };
        let mut best=usize::MAX; let mut k=0;
        while k<tries2 { let b=batch(&mut rng,w[2].len(),q[2],rows[2],&w[2]); k+=1; if b<best{best=b;} if best<=tgt {break;} }
        trials+=m[0]+m[1]+m[2]*(k as f64);
        sums[0]+=b0 as f64; sums[1]+=b1 as f64; sums[2]+=best as f64;
        tot.push(front+b0+b1+best);
    }
    tot.sort_unstable();
    let mean=tot.iter().map(|&x| x as f64).sum::<f64>()/n as f64;
    let var=tot.iter().map(|&x| (x as f64-mean).powi(2)).sum::<f64>()/n as f64;
    let pc=|f:f64| tot[((n as f64-1.0)*f) as usize];
    println!("mean {:.1} sd {:.1} p01 {} p10 {} p50 {} p90 {} p99 {} max {} | batches {:.1} {:.1} {:.1} | trials {:.3}M", mean,var.sqrt(),pc(0.01),pc(0.10),pc(0.5),pc(0.9),pc(0.99),tot[n-1],sums[0]/n as f64,sums[1]/n as f64,sums[2]/n as f64,trials/n as f64);
    if a.len()>13 { for t in a[13].split(','){ let t:usize=t.parse().unwrap(); let c=tot.iter().filter(|&&x| x<=t).count(); println!("  P(len<={}) = {:.4}",t,c as f64/n as f64); } }
}
