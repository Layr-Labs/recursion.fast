"""Compile the actual dense staging function with byte-vector substitutes.
Run from anywhere with python3 -B tools/check81.py. No x86 CPU is needed.
"""
import argparse
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1] / 'prover/crates'
src = root / 'keccak_gkr/src'
prod = (src / 'products_gfni.rs').read_text()
maps = (src / 'table_maps.rs').read_text()
verifier = (root / 'verifier/src/keccak.rs').read_text()


def section(text, begin, end):
    i = text.index(begin)
    return text[i:text.index(end, i)]


code = """
#![allow(non_camel_case_types, dead_code)]
type __m512i = [u8; 64];
type V = [u8; 32];
const BITS: usize = 1600;
const PACK: usize = 16;
const PACKS: usize = 32;
const POINTS: usize = 6;
const EMBED_BITS: usize = 24;
const BLOCK_WORDS: usize = 8;
const STAGED: usize = 48;
""" + section(verifier, 'pub const RMFE_EMBED:', 'pub const RMFE_PROJECT:') + """
struct Emb { emb: [u32;16], ones:u32 }
const RMFE: Emb = {
    let mut x = 0;
    let mut i = 0;
    while i < 16 { x ^= RMFE_EMBED[i]; i+=1; }
    Emb { emb: RMFE_EMBED, ones:x }
};
unsafe fn _mm512_loadu_si512(p:*const __m512i) -> __m512i { p.read_unaligned() }
const _MM_HINT_T1: i32 = 2;
unsafe fn _mm_prefetch<const H:i32>(p:*const i8) {
    assert_eq!(H,_MM_HINT_T1);
    // Touch a whole line in the portable model to check the address.
    std::hint::black_box(p.cast::<[u8;64]>().read_unaligned());
}
unsafe fn _mm512_storeu_si512(p:*mut __m512i,v:__m512i) { p.write_unaligned(v); }
fn _mm512_set1_epi64(x:i64) -> __m512i { std::array::from_fn(|i|x.to_le_bytes()[i%8]) }
fn _mm512_xor_si512(a:__m512i,b:__m512i) -> __m512i { std::array::from_fn(|i|a[i]^b[i]) }
fn _mm512_ternarylogic_epi64<const K:i32>(a:__m512i,b:__m512i,c:__m512i) -> __m512i {
    assert_eq!(K,0x96);
    std::array::from_fn(|i|a[i]^b[i]^c[i])
}
fn _mm512_gf2p8mul_epi8(a:__m512i,b:__m512i) -> __m512i {
    std::array::from_fn(|i|gf_mul(a[i],b[i]))
}
fn _mm512_gf2p8affine_epi64_epi8(a:__m512i,m:__m512i,imm:u8) -> __m512i {
    std::array::from_fn(|i|(0..8).fold(imm,|s,k|s^((((a[i]&m[i/8*8+7-k]).count_ones()&1) as u8)<<k)))
}
"""
for n in (1, 2, 4, 8):
    for half, offset in [('lo', 0), ('hi', 8)]:
        code += f"""
fn _mm512_unpack{half}_epi{8*n}(a:__m512i,b:__m512i) -> __m512i {{
    std::array::from_fn(|i|[&a,&b][i/{n}%2][(i/16)*16+{offset}+(i%16)/{2*n}*{n}+i%{n}])
}}
"""
code += section(maps, 'macro_rules! interleave_planes', '#[cfg(target_feature = "gfni")]')
code += section(prod, 'const BIT_TRANSPOSE:', '/// Idea 092 Part B: Zero-runtime-cost')
code += section(prod, '    fn stage_dense(', '    /// Phase 1: every active')
code += """
fn embed(x:u16)->u64 { (0..16).filter(|&i|x>>i&1==1).fold(0u64,|s,i|s^RMFE.emb[i] as u64) }
fn mul(x:u64,y:u64)->u64 { (0..24).filter(|&i|x>>i&1==1).fold(0u64,|s,i|s^(y<<i)) }
fn check(block:&[u64]) {
    let mut out=vec![[0xa5;32]; 200*STAGED];
    stage_dense(block,&mut out);
    // Feed each individual binary weight through the submitted unpack
    // indexing, then reconstruct the product coefficients with the CRT.
    for a in 0..200 {
        for pos in 0..8 {
            let mut flat=[2u8;1536];
            for pair in 0..24 {
                for k in 0..16 {
                    let elems:[u8;4]=std::array::from_fn(|l| {
                        let j=64*(200*pair+a)+l*16+k;
                        (out[j/32][j%32]>>(7-pos))&1
                    });
""" + section(prod, '                        let (i, j) = (pair / 4', '                    } else {') + """
                }
            }
            assert!(!flat.contains(&2));
            for q in 0..32 {
                let bits=SLOT[q].iter().enumerate().fold(0u64,|s,(i,&u)|s|((flat[u as usize] as u64)<<i));
                let got=CRT.iter().enumerate().fold(0u64,|s,(i,m)|s|(((m&bits).count_ones()&1) as u64)<<i);
                let lane=|dx| {
                    let x=(a%5+dx)%5;
                    let j=64*(5*(a/40)+x)+8*((a/5)%8)+pos;
                    embed((block[8*j+q/4]>>(16*(q%4))) as u16)
                };
                let ones=embed(65535);
                let want=mul(ones,lane(0))^mul(ones^lane(1),lane(2));
                assert_eq!(got,want,"lane byte {a}, bit {pos}, pack {q}");
            }
        }
    }
}
fn main() {
    let mut b=vec![0u64;12800];
    let mut r=19834775u64;
    for test in 0..12 {
        for (j,w) in b.iter_mut().enumerate() {
            r^=r<<13; r^=r>>7; r^=r<<17;
            *w=match test {
                0=>0, 1=>!0, 2=>1<<(j%64),
                3|4=>(0..4).fold(0,|s,k|s|((((4*j+k+51200*(test-3))&65535) as u64)<<(16*k))),
                _=>r
            };
        }
        check(&b);
    }
    println!("12 blocks, 614400 products, all 48 coefficients match the polynomial oracle");
}
"""
parser = argparse.ArgumentParser(description=__doc__)
mode = parser.add_mutually_exclusive_group()
mode.add_argument('--native', action='store_true', help='use real intrinsics on a compatible x86-64 CPU')
mode.add_argument('--emit-x86', metavar='FILE', help='cross-compile the native check to Linux assembly')
args = parser.parse_args()
flags = []
if args.native or args.emit_x86:
    code = ('use core::arch::x86_64::*;\ntype V = __m256i;\n'
            + section(code, 'const BITS:', 'unsafe fn _mm512_loadu')
            + code[code.index('macro_rules! interleave_planes'):])
    code = code.replace('vec![[0xa5;32]; 200*STAGED]', 'vec![unsafe { _mm256_set1_epi8(-91) }; 200*STAGED]')
    code = code.replace('stage_dense(block,&mut out);', 'stage_dense(block,&mut out);'
                        'let out: &[[u8;32]] = unsafe { std::slice::from_raw_parts(out.as_ptr().cast(),out.len()) };')
    flags = ['-C', 'target-cpu=x86-64-v4', '-C', 'target-feature=+pclmulqdq,+vpclmulqdq,+gfni,+avx512vbmi']
if args.emit_x86:
    flags += ['--target', 'x86_64-unknown-linux-gnu', '--emit', 'asm']
with TemporaryDirectory() as tmp:
    path = Path(tmp) / 'check.rs'
    path.write_text(code)
    dst = args.emit_x86 or path.with_suffix('')
    subprocess.run(['rustc', '--edition=2021', '-O', *flags, path, '-o', dst], check=True)
    if not args.emit_x86:
        subprocess.run([dst], check=True)
