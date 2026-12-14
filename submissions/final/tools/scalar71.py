"""Generate a standalone Rust differential check. Pass the rf-l70 prover directory.
Use rustc --edition=2021 -O on stdout saved to a .rs file. The test substitutes
scalar intrinsics and extension, and stops just before unchanged carryless products.
"""
from pathlib import Path
import sys
parent=Path(sys.argv[1])
current=Path(__file__).resolve().parents[1]/'prover'
setup='''#![allow(dead_code,unused_variables,unused_unsafe,private_interfaces)]
type V=[u64;8];
const POINTS:usize=24;
const EMBED_BITS:usize=24;
const LANES:usize=8;
const RESIDUES:usize=3;
const GROUP:usize=16;
const MIXED:usize=65;
const BITS:usize=1600;
const PACK:usize=16;
struct Rmfe{emb:[u32;16]}
const RMFE:Rmfe=Rmfe{emb:RMFE_EMBED};
mod parallel {
 pub fn map_collect<T>(n:usize,f:impl Fn(usize)->T)->Vec<T>{ (0..n).map(f).collect() }
}
fn row_positions(row: usize,z:usize)->[usize;5]{std::array::from_fn(|x| 64 * (x + 5 * row) + z)}
fn transpose_bytes(rows:[[u64;4];8])->[u64;32] {
 std::array::from_fn(|i| u64::from_le_bytes(rows.map(|r| r[i/8].to_le_bytes()[i%8])))
}
fn map(b:V,m:V)->V{std::array::from_fn(|i|u64::from_le_bytes(b[i].to_le_bytes().map(|x| {
 let mut v=0;for r in m[i].to_le_bytes(){v=v*2+((r&x).count_ones()%2) as u8;}v
})))}
fn mul(a:V,b:V)->V{std::array::from_fn(|i|u64::from_le_bytes(std::array::from_fn(|j|gf_mul(a[i].to_le_bytes()[j],b[i].to_le_bytes()[j]))))}
fn load(a:&V)->V{*a}
fn store(a:V)->V{a}
fn splat(x:u64)->V{[x;8]}
fn xor(a:V,b:V)->V{std::array::from_fn(|j|a[j]^b[j])}
fn _mm512_ternarylogic_epi64<const N:u8>(a:V,b:V,c:V)->V{assert_eq!(N,150);xor(xor(a,b),c)}
'''
setup=setup.replace('private_interfaces','private_interfaces,long_running_const_eval,non_camel_case_types,unused_mut')
ke=(current/'crates/verifier/src/keccak.rs').read_text()
setup+=ke[ke.index('pub const RMFE_EMBED'):ke.index('pub const RMFE_PROJECT')]
setup+="""
type __m512i=V;
const BLOCK_WORDS:usize=8;
const WORDS:usize=3;
unsafe fn _mm512_loadu_si512(p:*const V)->V{p.read_unaligned()}
fn _mm512_permutexvar_epi8(index:V,a:V)->V{
 let ii:[u8;64]=unsafe{std::mem::transmute(index)};
 let bytes:[u8;64]=unsafe{std::mem::transmute(a)};
 unsafe{std::mem::transmute(ii.map(|i|bytes[i as usize]))}
}
fn _mm512_permutexvar_epi64(index:V,a:V)->V{index.map(|i|a[i as usize])}
fn _mm512_setr_epi64(a:u64,b:u64,c:u64,d:u64,e:u64,f:u64,g:u64,h:u64)->V{[a,b,c,d,e,f,g,h]}
fn _mm512_shuffle_i64x2<const N:usize>(a:V,b:V)->V{
 std::array::from_fn(|i| if i<4{a}else{b}[2*((N>>(2*(i/2)))&3)+i%2])
}
unsafe fn _mm256_loadu_si256(p:*const [u64;4])->[u64;4]{p.read_unaligned()}
fn _mm512_broadcast_i64x4(x:[u64;4])->V{std::array::from_fn(|i|x[i%4])}
fn unpack(a:V,b:V,width:usize,half:usize)->V{
 let x:[u8;64]=unsafe{std::mem::transmute(a)};
 let y:[u8;64]=unsafe{std::mem::transmute(b)};
 let out:[u8;64]=std::array::from_fn(|i| {
  let p=(i/16)*16+half*8+(i%16/(2*width))*width+i%width;
  if i/width%2==0{x[p]}else{y[p]}
 });
 unsafe{std::mem::transmute(out)}
}
fn _mm512_unpacklo_epi16(a:V,b:V)->V{unpack(a,b,2,0)}
fn _mm512_unpackhi_epi16(a:V,b:V)->V{unpack(a,b,2,1)}
fn _mm512_unpacklo_epi32(a:V,b:V)->V{unpack(a,b,4,0)}
fn _mm512_unpackhi_epi32(a:V,b:V)->V{unpack(a,b,4,1)}
mod skip_ext{
 use super::*;
 unsafe fn extend<const K:usize>(p:*const u8,lo:*mut u8,hi:*mut u8){
  let v=&*p.cast::<[[V;16];K]>();
  extend8(v,|i,y|{
   let t=if i<64{lo.cast::<V>().add(i)}else{hi.cast::<V>()};
   for k in (0..K).step_by(2){*t=xor(*t,mul(y[k],y[k+1]));}
  });
 }
 pub unsafe fn extend4_asm(p:*const u8,lo:*mut u8,hi:*mut u8){extend::<4>(p,lo,hi);}
 pub unsafe fn extend_asm(p:*const u8,lo:*mut u8,hi:*mut u8){extend::<6>(p,lo,hi);}
}
"""
def body(n):
 s=((parent if n==70 else current)/'crates/keccak_gkr/src/skip_gfni.rs').read_text()
 def chunk(a,b):
  i=s.index(a);return s[i:s.index(b,i)]
 common=chunk('const fn gf_mul','/// Eight rows of 32')+chunk('fn add_mapped','/// Per `(r, z, m)`')
 s=s[s.index('pub mod batch4'):]
 a=chunk('    const EVAL_IMG_REV:', '        pub fn run_and_accum4')+chunk('        #[inline(always)]\n        fn accumulate_blocks4','        fn reconstruct_and_accum4')
 a=a[:a.index('// Explicit register outputs')]+'let maps = fp.0;\n'+a[a.index('// The cross terms'):]
 crt=chunk('                for i in 0..MIXED {\n                    let pts' if n==70 else '                for i in 0..MIXED {\n                    // Combine','                    let [va0, va1, va2]')
 return (f'mod v{n} {{ use super::*;\n'+common+a+'''
 fn result(&self)->Vec<[V;3]>{
  let mut values=vec![];
'''+crt+''' values.push(bytes);
  }
  values
 }
 }
 pub fn run(w:&[V2],b:[&[u64];4])->Vec<[V;3]>{
  let p=SkipBlock4::prep_weights(w);
  let mut counts=[0;7];
  for &t in &p.tags{counts[(t as usize).min(6)]+=1}
  println!("groups {counts:?}");
  let mut x=SkipBlock4::with_weights(p);
  x.accumulate_blocks4(b);
  x.result()
 }
}
''')
basis="""
 pub fn basis(){
  for n in 0..176{
   let mut a=[splat(0);3];
   for i in 0..22{
    add_mapped(&mut a,POWERS[i][n] as u64 * 0x0101010101010101,&INVERSE[i]);
   }
   for j in 0..24{
    assert_eq!(a[j/8][j%8], if n/8==j{0x0101010101010101<<(n%8)}else{0});
   }
  }
  println!("All 176 CRT basis vectors matched");
 }
"""
out=setup+body(70)+body(71).replace(' pub fn run(',basis+' pub fn run(')+'''
type V2=[u64;2];
fn main(){
 v71::basis();
 let mut state=78399123981u64;
 let mut rnd=||{state^=state<<13;state^=state>>7;state^=state<<17;state};
 for case in 0..6{
 let w:Vec<_>=(0..BITS).map(|j| if case==3 || (case==2 && j/64%5<2) || (case==1 && j/64%5==2){[0,0]}else if case==4{[0,1<<63]}else{[rnd(),rnd()]}).collect();
 let b:[Vec<_>;4]=std::array::from_fn(|_|(0..BITS*8).map(|_|rnd()).collect());
 let a=v70::run(&w,b.each_ref().map(Vec::as_slice));
 let c=v71::run(&w,b.each_ref().map(Vec::as_slice));
 for j in 0..65{assert_eq!(a[j],c[j],"slot {j}");}
 println!("Case {case} matched all 65 slots, 8 halves and 192 bits");
 }
}
'''
out=out.replace('const fn gf_mul(', 'pub(super) const fn gf_mul(').replace('fn extend8<const F:','pub(super) fn extend8<const F:').replace('type __m512i=V;', 'use v70::{gf_mul,extend8}; type __m512i=V;')
print(out)
