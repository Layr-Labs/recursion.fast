"""Run the actual wide projector with scalar stand-ins for just the vector instructions."""
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parent.parent / "prover/crates/primitives/src/field"
src = (root / "gf2_64x2.rs").read_text()
body = src[src.index("fn join_paired("):src.index("/// An F128 value whose coefficients are not yet reduced")]
body = body.replace('#[cfg(all(target_arch="x86_64", target_feature="avx512f", target_feature="vpclmulqdq"))]', '')
body = body.replace("use core::arch::x86_64::*;", "")
header = r"""
#![allow(non_camel_case_types)]
type Z = [u64; 8];
type H = [u64; 4];
type __m128i = [u64; 2];
type F64 = u64;
type F128 = [u64; 2];
struct Weights8 {lo: Z, hi: Z}
struct F128Unreduced([u128; 2]);
impl F128Unreduced {
    fn from_wide(x: [u128; 2]) -> Self { Self(x) }
    fn reduce(self) -> F128 {
        self.0.map(|mut p| {
            while p >> 64 != 0 {
                p ^= ((1u128 << 64) | 0x1b) << (63-p.leading_zeros());
            }
            p as u64
        })
    }
}
fn _mm512_setzero_si512()->Z { [0; 8] }
unsafe fn _mm512_loadu_si512(p:*const Z)->Z { unsafe { p.read_unaligned() } }
fn _mm512_xor_si512(x:Z,y:Z)->Z { std::array::from_fn(|i|x[i]^y[i]) }
fn _mm512_shuffle_epi32<const MASK: i32>(x:Z)->Z {
    let a: [u32;16]=unsafe{std::mem::transmute(x)};
    let b: [u32;16]=std::array::from_fn(|i|a[(i & !3) + ((MASK as usize>>(2*(i%4)))&3)]);
    unsafe{std::mem::transmute(b)}
}
fn _mm512_ternarylogic_epi64<const MASK:i32>(x:Z,y:Z,z:Z)->Z {
    assert_eq!(MASK,150);
    std::array::from_fn(|i|x[i]^y[i]^z[i])
}
fn _mm512_clmulepi64_epi128<const MASK: i32>(x:Z,y:Z)->Z {
    let mut ans=[0;8];
    for k in (0..8).step_by(2) {
        let l=x[k+(MASK as usize & 1)] as u128;
        let mut h=y[k+((MASK as usize>>4)&1)];
        let mut p=0;
        while h!=0 { p ^= l<<h.trailing_zeros(); h&=h-1; }
        ans[k]=p as u64;ans[k+1]=(p>>64) as u64;
    }
    ans
}
fn _mm512_castsi512_si256(x:Z)->H {x[..4].try_into().unwrap()}
fn _mm512_extracti64x4_epi64<const I:usize>(x:Z)->H {x[4*I..4*I+4].try_into().unwrap()}
fn _mm256_xor_si256(x:H,y:H)->H { std::array::from_fn(|i|x[i]^y[i]) }
fn _mm256_castsi256_si128(x:H)->__m128i {x[..2].try_into().unwrap()}
fn _mm256_extracti128_si256<const I:usize>(x:H)->__m128i {x[2*I..2*I+2].try_into().unwrap()}
fn _mm_xor_si128(x:__m128i,y:__m128i)->__m128i {[x[0]^y[0],x[1]^y[1]]}
"""
tests = r"""
fn xtime(x:u64)->u64 {(x<<1) ^ ((x>>63)*0x1b)}
fn mul(mut a:u64,mut b:u64)->u64 {
    let mut t=0;
    while b!=0 {if b&1!=0 { t^=a; } b>>=1;a=xtime(a);}
    t
}
fn main(){
    let mut state=88172645463325252u64;
    let mut draw=|| {state^=state<<13;state^=state>>7;state^=state<<17;state};
    for case in 0..(16384+256) {
        let n=if case<16384 {1} else {case%8+1};
        let w:Vec<_>=(0..n*8).map(|i|{
            if case>=16384 {return [draw(),draw()];}
            let mut x=[0;2];
            if i==(case%8){x[case/8192]=1u64<<(case/128%64);}
            x
        }).collect();
        let weights:Vec<_>=w.chunks_exact(8).map(|row|Weights8{
            lo:std::array::from_fn(|i|row[i&!1][i&1]),
            hi:std::array::from_fn(|i|row[i|1][i&1])
        }).collect();
        let mut make=|limb:usize|-> [Vec<u64>;4] {std::array::from_fn(|j|(0..n*8).map(|i|{
            if case<16384 && j==0 {
                if limb==case%128/64 && i==case%8 {1<<(case%64)}else{0}
            }else{draw()}
        }).collect())};
        let (a,b)=(make(0),make(1));
        let l=a.each_ref().map(|v|v.as_slice());
        let h=b.each_ref().map(|v|v.as_slice());
        let expected:[F128;4]=std::array::from_fn(|j| {
            let mut z=[0;2];
            for (i,&[c,d]) in w.iter().enumerate(){
                let (x,y)=(l[j][i],h[j][i]);
                z[0]^=mul(c,x)^mul(d,y);
                z[1]^=mul(c,y)^mul(d,x)^xtime(mul(d,y));
            }
            z
        });
        assert_eq!(unsafe{paired_wide(&weights,l,h)},expected);
        assert_eq!(unsafe{paired_wide(&weights,[l[0]],[h[0]])},[expected[0]]);
    }
    println!("Wide projection model passed 16384 basis pairs and 256 mixed batches with N=1 and N=4");
}
"""
with tempfile.TemporaryDirectory() as d:
    rs = Path(d)/"model.rs"
    rs.write_text(header + body + tests)
    exe = rs.with_suffix("")
    subprocess.run(["rustc", "--edition=2021", "-O", rs, "-o", exe], check=True)
    subprocess.run([exe], check=True)
