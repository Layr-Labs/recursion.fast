#!/usr/bin/env python3
"""Extract the actual AT47 panel code for a standalone Rust differential test."""
import argparse
import re
from pathlib import Path

def simulate(asm):
    rows=[]
    for line in re.findall(r'^\s+"([^"]+)",',asm[0],re.M):
        if line.startswith("vgf2p8affineqb"):
            m=re.fullmatch(r"vgf2p8affineqb \$0, (\d+)\(\{m\}\)\{\{1to8\}\}, \{(v\d[eo])\}, \{(t\d)\}",line)
            assert m,line
            addr,v,t=m.groups()
            assert int(addr)%8==0
            code=f"let {t} = super::affine({v}, *mi.add({int(addr)//8}));"
        else:
            m=re.fullmatch(r"vpternlogq \$0x96, \{(t\d)\}, \{(t\d)\}, \{(a\d\d)\}",line)
            assert m,line
            a,b,v=m.groups()
            code=f"{v} = _mm512_ternarylogic_epi64::<0x96>({v}, {a}, {b});"
        rows.append(code)
    assert len(rows) in (36,48)
    return "\n                ".join(rows)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("--native",action="store_true",help="emit original assembly for a v4+GFNI+VBMI host")
    args=p.parse_args()
    code=args.source.read_text()
    body=re.search(r"\bmod at47 \{.*?\n\}\n",code,re.S)[0]
    print("#![allow(non_camel_case_types, dead_code)]")
    if args.native:
        print("use core::arch::x86_64::__m512i;")
    else:
        body=body.replace("    use core::arch::x86_64::*;",r"""
    use super::__m512i;
    fn _mm512_setzero_si512() -> __m512i { __m512i([0;8]) }
    unsafe fn _mm512_loadu_si512(p: *const __m512i) -> __m512i { unsafe { p.read_unaligned() } }
    unsafe fn _mm512_xor_si512(a: __m512i, b: __m512i) -> __m512i {
        __m512i(std::array::from_fn(|i| a.0[i] ^ b.0[i]))
    }
    unsafe fn _mm512_ternarylogic_epi64<const IMM: i32>(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
        assert_eq!(IMM,0x96);
        __m512i(std::array::from_fn(|i| a.0[i] ^ b.0[i] ^ c.0[i]))
    }""")
        body,n=re.subn(r"let \(_t0, _t1, _t2, _t3\): .*?core::arch::asm!\(.*?\n                \);",
                       simulate,body,flags=re.S)
        assert n==2
        print(r"""
#[repr(C,align(64))]
#[derive(Clone,Copy)]
struct __m512i([u64;8]);
fn affine(v: __m512i, m: u64) -> __m512i {
    __m512i(std::array::from_fn(|k| {
        let mut out=0;
        for byte in 0..8 {
            out |= u64::from(apply((v.0[k] >> (8*byte)) as u8, m)) << (8*byte);
        }
        out
    }))
}""")
    print(body)
    print(r"""
fn apply(x: u8, m: u64) -> u8 {
    (0..8).fold(0,|r,k| r | ((((m>>(8*(7-k))) as u8 & x).count_ones() & 1) as u8) << k)
}
fn main() {
    let mut state=0x1234_5678_1234_bff5u64;
    let mut next=|| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for mode in 0..5 {
        let mut matrices: Vec<[u64;16]>=(0..200).map(|_| std::array::from_fn(|_| next())).collect();
        let mut data: Vec<[u8;64]>=(0..1600).map(|_| std::array::from_fn(|_| next() as u8)).collect();
        match mode {
            1 => matrices.fill([0;16]),
            2 => data.fill([0xff;64]),
            3 => for (k,v) in data.iter_mut().enumerate() {
                if k%200!=23 && k%200!=24 && k%200!=199 { *v=[0;64]; }
            },
            4 => matrices.fill([0x0102_0408_1020_4080;16]),
            _ => (),
        }
        let vectors: Vec<__m512i>=data.iter().map(|x| unsafe { std::mem::transmute(*x) }).collect();
        let p=at47::pack_panels(&matrices);
        assert_eq!(p.len(), at47::PANEL_WORDS);
        let mut storage=core::mem::MaybeUninit::uninit();
        let out=unsafe { at47::dense_sums(&p, vectors.as_ptr(), &mut storage) };
        for c in 0..8 {
            for b in 0..16 {
                let got: [u8;64]=unsafe { std::mem::transmute(out[c][b]) };
                let mut expected=[0;64];
                for i in 0..200 {
                    for j in 0..64 { expected[j] ^= apply(data[200*c+i][j],matrices[i][b]); }
                }
                assert_eq!(expected,got,"trial {mode}, column {c}, byte {b}");
            }
        }
    }
    println!("40,960 AT47 result bytes match the direct 16 x 200 x 8 matrix product");
}""")

if __name__=="__main__":
    main()
