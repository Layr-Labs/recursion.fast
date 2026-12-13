"""Generate a standalone portable test from the wide product source.
Pipe stdout into rustc --edition=2021 -O - -o test72, then run test72.
The scalar intrinsic models use byte arrays. No native GFNI execution.
"""
from pathlib import Path
import re

crates = Path(__file__).resolve().parents[1] / 'prover/crates'
src = (crates / 'keccak_gkr/src/products_gfni.rs').read_text()
maps = (crates / 'keccak_gkr/src/table_maps.rs').read_text()
ver = (crates / 'verifier/src/keccak.rs').read_text()


def between(text, start, end):
    i = text.index(start)
    return text[i:text.index(end, i)]


print(r'''
#![allow(dead_code,non_camel_case_types,unused_unsafe)]
const PACK:usize=16;
const PACKS:usize=32;
const EMBED_BITS:usize=24;
const PRODUCT_BITS:usize=47;
const BLOCK_WORDS:usize=8;
const PAYLOAD_BITS:usize=1536;
type V=[u8;32];
type __m512i=[u8;64];
struct Emb { ones:u32, emb:[u32;16] }
const RMFE:Emb = {
    let mut x=0;
    let mut i=0;
    while i<16 {x^=RMFE_EMBED[i];i+=1;}
    Emb{ones:x,emb:RMFE_EMBED}
};
fn _mm512_loadu_si512(p:*const __m512i)->__m512i {unsafe {p.read_unaligned()}}
fn _mm512_storeu_si512(p:*mut __m512i,v:__m512i) {unsafe {p.write_unaligned(v)}}
fn _mm512_set1_epi64(m:i64)->__m512i {std::array::from_fn(|i|m.to_le_bytes()[i%8])}
fn _mm512_shuffle_epi32<const M:u8>(x:__m512i)->__m512i {
    std::array::from_fn(|i|x[i/16*16 + 4*((M as usize>>(i/4%4*2))&3) + i%4])
}
fn _mm512_gf2p8affine_epi64_epi8(x:__m512i,m:__m512i,imm:u8)->__m512i {
    std::array::from_fn(|i| {
        let mut v=0;
        for b in 0..8 {v=(v<<1)|((x[i]&m[i/8*8+b]).count_ones() as u8 & 1);}
        v^imm
    })
}
fn _mm512_gf2p8mul_epi8(x:__m512i,y:__m512i)->__m512i {
    std::array::from_fn(|i|gf_mul(x[i],y[i]))
}
fn _mm512_xor_si512(x:__m512i,y:__m512i)->__m512i {std::array::from_fn(|i|x[i]^y[i])}
fn _mm512_ternarylogic_epi64<const M:u8>(x:__m512i,y:__m512i,z:__m512i)->__m512i {
    std::array::from_fn(|i|(0..8).fold(0,|r,b| {
        let n=4*(x[i]>>b&1)+2*(y[i]>>b&1)+(z[i]>>b&1);
        r | ((M>>n&1)<<b)
    }))
}
fn unpack(x:__m512i,y:__m512i,n:usize,h:usize)->__m512i {
    std::array::from_fn(|i|[x,y][i/n%2][i/16*16+8*h+i%16/(2*n)*n+i%n])
}
''')
for h, side in enumerate(('lo','hi')):
    for n in (1,2,4):
        print(f'fn _mm512_unpack{side}_epi{8*n}(x:__m512i,y:__m512i)->__m512i {{unpack(x,y,{n},{h})}}')
print(between(ver, 'pub const RMFE_EMBED', '/// A batch:'))
print(between(maps, 'macro_rules! interleave_planes', '#[cfg'))
text = between(src, 'const PROJECTED', '/// Per-lane byte shuffle')
text += between(src, 'const EVAL2', '/// Per pack, the coefficients')
text += 'struct ProductSums { row_bytes:Vec<(u8,u8,u8)> }\nimpl ProductSums {\n'
text += between(src, '    /// Wide phase 1.', '    /// The column bytes of one lane byte')
text = text.replace('type V = __m256i;', '').replace('verifier::keccak::','')
text = text.replace('cfg!(all(target_feature = "avx512f", target_feature = "avx512bw"))','true')
print(re.sub(r'(?m)^\s*#\[cfg\(.*$', '', text))
print(r'''
}
fn embed(x:u16)->u64 {(0..16).filter(|i|x>>i&1!=0).fold(0,|z,i|z^RMFE_EMBED[i] as u64)}
fn mul(a:u64,b:u64)->u64 {(0..24).filter(|i|b>>i&1!=0).fold(0,|z,i|z^(a<<i))}
fn inverse(w:u64)->u64 {
    (0..47).fold(0,|z,i|z|((((w&CRT[i]).count_ones()&1) as u64)<<i))
}
fn main(){
    for i in 0..47 {
        let mut obs=0;
        for h in 0..4 {
            let y=gf_mul(POWERS[h][i],gf_inv(gf_mul(ONES[h],ONES[h])));
            obs|=(y as u64)<<(8*h);
        }
        for b in 0..16 {obs|=((RMFE_PROJECT[b]>>i)&1)<<(32+b);}
        assert_eq!(inverse(obs),1<<i);
        assert_eq!(inverse(obs^(1<<47)),1<<i);
    }
    let mut unique=[false;1536];
    for &idx in SLOT.iter().flatten(){assert!(!unique[idx as usize]);unique[idx as usize]=true;}
    for a in 0..16 {for b in 0..16 {
        let p=mul(embed(1<<a),embed(1<<b));
        for i in 0..16 {assert_eq!((p&RMFE_PROJECT[i]).count_ones()&1,u32::from(i==a&&a==b));}
    }}
    println!("47 basis vectors, all 1536 slots, 256 projection products passed");
    let mut state=0x98b71a9a253fd578u64;
    let mut next=||{state^=state<<13;state^=state>>7;state^=state<<17;state};
    let mut total=0;
    for case in 0..8 {
        let input:Vec<u64>=(0..1600*8).map(|i|match case {
            0=>0, 1=>u64::MAX, 2=>1<<(i%64), _=>next()
        }).collect();
        let mut row_bytes=vec![];
        for i in 0..40 {
            let mask=match case {4=>(i%32) as u8,5=>1<<(i%5),6=>next() as u8&31,7=>0,_=>31};
            if mask>0 {row_bytes.push((i/8,i%8,mask));}
        }
        let kernel=ProductSums{row_bytes};
        let n=kernel.row_bytes.iter().map(|x|x.2.count_ones() as usize).sum();
        let mut buf=vec![[0x5a;32];48*n+2];
        kernel.stage(&input,&mut buf[1..1+48*n],n);
        assert_eq!(buf[0],[0x5a;32]);assert_eq!(buf[48*n+1],[0x5a;32]);
        let mut pos=0;
        for &(y,z,mask) in &kernel.row_bytes {
            for x in 0..5 {
                if mask>>x&1==0 {continue;}
                for q in 0..32 {for k in 0..8 {
                    let val=|d:usize| {
                        let idx=320*y as usize+64*((x+d)%5)+8*z as usize+k;
                        (input[8*idx+q/4]>>(16*(q%4))) as u16
                    };
                    let reference=mul(embed(val(0)),embed(65535))^mul(embed(!val(1)),embed(val(2)));
                    let mut obs=0;
                    for b in 0..48 {
                        let loc=SLOT[q][b] as usize;
                        let reg=loc/32;
                        let plane=(reg/16)*8+reg%8;
                        let byte=buf[1+2*(plane*n+pos)+reg/8%2][loc%32];
                        obs|=(((byte>>(7-k))&1) as u64)<<b;
                    }
                    assert_eq!(inverse(obs),reference,"case {case} x{x} y{y} z{z} k{k} q{q}");
                    assert_eq!((obs>>32) as u16,val(0)^(!val(1)&val(2)));
                    total+=1;
                }}
                pos+=1;
            }
        }
        assert_eq!(pos,n);
        println!("case {case}: {n} active lane bytes");
    }
    println!("{total} staged products matched direct polynomial products");
}
''')
