#!/usr/bin/env python3
"""Check every CLMUL lane selector and emit a standalone Rust test of the actual helper."""
import argparse
from pathlib import Path
import re

def body(path):
    return re.search(r"#\[inline\(always\)\]\nfn weight_pairs\(.*?\n\}",path.read_text(),re.S)[0]

def prove(src):
    # All 128-bit lanes use the same schedule, so model one with independent
    # symbols tracking each of the 256 source-byte positions.
    order=list(map(int,re.search(r"let mut r = \[([^]]+)\]",src)[1].split(",")))
    assert "next[2 * i] = $lo(r[i], r[i + 4]);" in src
    assert "next[2 * i + 1] = $hi(r[i], r[i + 4]);" in src
    groups=re.findall(r"stage!\(_mm512_unpacklo_epi(\d+), _mm512_unpackhi_epi(\d+)\);",src)
    assert groups==[("8","8"),("16","16"),("32","32")]
    def half(offset):
        r=[[(offset+j,k) for k in range(16)] for j in order]
        for width,_ in groups:
            n=int(width)//8
            r=[sum((r[l][x:x+n] for x in range(h,h+8,n) for l in [i,i+4]),[])
               for i in range(4) for h in [0,8]]
        return r
    assert "let lo = half(0);" in src and "let hi = half(8);" in src
    for base in (0,8):
        for p,line in enumerate(half(base)):
            assert line==[(j,2*p+d) for d in range(2) for j in range(base,base+8)]
    assert "let a = lo[i];" in src and "let b = hi[i];" in src
    assert "let ab = _mm512_xor_si512(a, b);" in src
    assert "let even = &mut dst[2 * i];" in src and "let odd = &mut dst[2 * i + 1];" in src
    for n,name in enumerate(["even","odd"]):
        for k,op,weight,imm in [(0,"a","w_v",n),(1,"b","w_v",16+n),(2,"ab","w_s",n)]:
            expected=f"{name}[{k}] = _mm512_xor_si512({name}[{k}], _mm512_clmulepi64_epi128::<0x{imm:02x}>({op}, {weight}));"
            assert src.count(expected)==1,expected
    assert list(map(int,re.findall(r"pair\((\d)\);",src)))==list(range(8)) or "for i in 0..8 { pair(i); }" in src

PRELUDE=r"""
#![allow(non_camel_case_types,unused_unsafe)]
fn mul(x:u64,y:u64)->u128 {
    let mut out=0;
    for i in 0..64 { if x>>i&1!=0 { out ^= (y as u128)<<i; } }
    out
}
"""
SOFT=r"""
#[derive(Clone,Copy)]
#[repr(C,align(64))]
struct __m512i([u8;64]);
fn _mm512_setzero_si512()->__m512i { __m512i([0;64]) }
fn _mm512_xor_si512(x:__m512i,y:__m512i)->__m512i { __m512i(std::array::from_fn(|i| x.0[i]^y.0[i])) }
fn _mm512_clmulepi64_epi128<const I:i32>(a:__m512i,b:__m512i)->__m512i {
    let mut xy=[0;64];
    for k in 0..4 {
        let i=16*k+8*(I&1) as usize;
        let j=16*k+8*((I>>4)&1) as usize;
        let mut x=u64::from_le_bytes(a.0[i..i+8].try_into().unwrap());
        let mut y=u64::from_le_bytes(b.0[j..j+8].try_into().unwrap()) as u128;
        let mut z=0u128;
        while x!=0 { if x&1!=0 {z^=y;} y<<=1; x>>=1; }
        xy[16*k..16*k+16].copy_from_slice(&z.to_le_bytes());
    }
    __m512i(xy)
}
macro_rules! unpack {
    ($fn:ident,$n:expr,$h:expr)=>{
        fn $fn(a:__m512i,b:__m512i)->__m512i {
            __m512i(std::array::from_fn(|i| {
                let src=if (i/$n)%2==0 {a} else {b};
                src.0[i/16*16+$h+((i%16)/(2*$n))*$n+i%$n]
            }))
        }
    }
}
unpack!(_mm512_unpacklo_epi8,1,0);
unpack!(_mm512_unpackhi_epi8,1,8);
unpack!(_mm512_unpacklo_epi16,2,0);
unpack!(_mm512_unpackhi_epi16,2,8);
unpack!(_mm512_unpacklo_epi32,4,0);
unpack!(_mm512_unpackhi_epi32,4,8);
"""
TEST=r"""
fn main() {
    let mut x=0x35719bceab139463u64;
    let mut next=||{ x^=x<<13; x^=x>>7; x^=x<<17; x };
    for n in 0..1024 {
        let mut data:[[u8;64];16]=std::array::from_fn(|_|std::array::from_fn(|_|next() as u8));
        if n<256 {
            data=[[0;64];16];
            for z in 0..4 { data[n/16][16*z+n%16]=(1u8<<z)^0xf0; }
        }
        let row:[__m512i;16]=unsafe{std::mem::transmute(data)};
        let (p,q)=match n {256=>(0,0),257=>(0,u64::MAX),258=>(u64::MAX,0),259=>(1,1),_=>(next(),next())};
        let wv:__m512i=unsafe{std::mem::transmute([p,q,p,q,p,q,p,q])};
        let ws:__m512i=unsafe{std::mem::transmute([p^q;8])};
        let mut expect:[[[u128;4];3];16]=std::array::from_fn(|_|std::array::from_fn(|_|
             std::array::from_fn(|_|((next() as u128)<<64)^next() as u128)));
        let mut got:[[__m512i;3];16]=unsafe{std::mem::transmute(expect)};
        weight_pairs(&row,&mut got,wv,ws);
        for k in 0..16 {
            for z in 0..4 {
                let value=u128::from_le_bytes(std::array::from_fn(|j|data[j][16*z+k]));
                let (a,b)=(value as u64,(value>>64) as u64);
                expect[k][0][z]^=mul(a,p);
                expect[k][1][z]^=mul(b,q);
                expect[k][2][z]^=mul(a^b,p^q);
            }
        }
        let result:[[[u128;4];3];16]=unsafe{std::mem::transmute(got)};
        assert_eq!(result,expect,"trial {n}");
    }
    println!("196,608 carryless products on all lanes with nonzero accumulators passed");
}
"""
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path,nargs="?",default=Path(__file__).resolve().parents[1]/"prover/crates/keccak_gkr/src/products_gfni.rs")
    p.add_argument("--native",action="store_true")
    p.add_argument("--out",type=Path)
    a=p.parse_args()
    src=body(a.source)
    prove(src)
    print("All 256 byte positions per lane and all 6 CLMUL selector combinations verified")
    if a.out:
        a.out.write_text(PRELUDE + ("use core::arch::x86_64::*;\n" if a.native else SOFT) + src+TEST)
