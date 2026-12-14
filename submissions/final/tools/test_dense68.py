"""Portable cross-check of the rf-l68 dense reduction. Requires rustc.
Extract the actual packing, panel schedule and recombination. Interpret
only the inline asm arithmetic and replace SIMD intrinsic calls with scalar
operations on the same 64-byte vectors. No native AVX-512 execution.
"""
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
src = (root/'prover/crates/keccak_gkr/src/products_gfni.rs').read_text()
pack = src[src.index('    fn pack_panels'):src.index('    /// Dense specialization')]
dense = src[src.index('    unsafe fn dense_sums'):src.index('    /// Fused Phase 2')]
part = src[src.index('    unsafe fn dense_panel'):src.index('    unsafe fn dense_sums')]
preamble = part[:part.index('            core::arch::asm!')]
asm = re.findall(r'^\s*"([^"]+)",', part, re.M)
ops = []
for line in asm:
    if line.startswith(('vpxord ', '.p2align')):
        continue
    if line == '2:':
        assert 'n = inout(reg) 50usize' in part
        ops += ['for t in 0..50 {']
    elif line == '.if {mix}':
        ops += ['if MIX {']
    elif line in ['.endif', 'jnz 2b']:
        ops += ['}']
    elif line in ['add $128, {p0}', 'add $128, {p1}', 'add $128, {m}', 'dec {n}']:
        assert asm.count(line) == 1
    elif x := re.fullmatch(r'vmovdqu64 (64)?\(\{(p[01])\}\), %zmm(\d+)', line):
        ops += [f'z[{x[3]}]={x[2]}.add(2*t+{int(bool(x[1]))}).read_unaligned();']
    elif x := re.fullmatch(r'vpxorq (64)?\(\{(p[01])\},\{offset\}\), %zmm(\d+), %zmm(\d+)', line):
        ops += [f'z[{x[4]}]=xor(z[{x[3]}],{x[2]}.add(2*t+{int(bool(x[1]))}+offset/64).read_unaligned());']
    elif x := re.fullmatch(r'vgf2p8affineqb \$0, (\d+)\(\{m\}\)\{\{1to8\}\}, %zmm(\d+), %zmm(\d+)', line):
        assert int(x[1]) % 8 == 0
        ops += [f'z[{x[3]}]=gf(*m.add(16*t+{int(x[1])//8}),z[{x[2]}]);']
    elif x := re.fullmatch(r'vpternlogq \$0x96, %zmm(\d+), %zmm(\d+), %zmm(\d+)', line):
        ops += [f'z[{x[3]}]=xor(z[{x[3]}],xor(z[{x[1]}],z[{x[2]}]));']
    elif x := re.fullmatch(r'vmovdqu64 %zmm(\d+), (\d+)\(\{(s[01])\}\)', line):
        assert int(x[2]) % 64 == 0
        ops += [f'{x[3]}.add({int(x[2])//64}).write(z[{x[1]}]);']
    else:
        raise ValueError(line)
model = r'''
#![allow(non_camel_case_types)]
type __m512i = [u8;64];
fn xor(x:__m512i,y:__m512i)->__m512i {std::array::from_fn(|i| x[i]^y[i])}
fn _mm512_xor_si512(x:__m512i,y:__m512i)->__m512i {xor(x,y)}
fn _mm512_setzero_si512()->__m512i {[0;64]}
fn _mm512_ternarylogic_epi64<const IMM:u8>(x:__m512i,y:__m512i,z:__m512i)->__m512i {
    assert_eq!(IMM,0x96);xor(x,xor(y,z))
}
fn gf(m:u64,v:__m512i)->__m512i {
    v.map(|x| {
        let mut y = 0u8;
        for b in m.to_le_bytes() {y=(y<<1)|(((b&x).count_ones() as u8)&1);}
        y
    })
}
struct Kernel {panels:Vec<[u64;8]>}
impl Kernel {
''' + pack + dense + preamble + 'let mut z=[[0;64];24];\n' + '\n'.join(ops) + r'''
        }
    }
}
fn main() {
    let mut state = 917383897u64;
    let mut next = || {state^=state<<13;state^=state>>7;state^=state<<17;state};
    for _ in 0..4 {
        let matrices:Vec<[u64;16]>=(0..200).map(|_| std::array::from_fn(|_|next())).collect();
        let staged:Vec<__m512i>=(0..4800).map(|_| std::array::from_fn(|_|next() as u8)).collect();
        let kernel=Kernel {panels:Kernel::pack_panels(&matrices)};
        for base in (0..24).step_by(4) {
            let values=unsafe {kernel.dense_sums(staged.as_ptr().add(base*200))};
            for j in 0..4 {
                for k in 0..16 {
                    let mut reference=[0;64];
                    for i in 0..200 {
                        reference=xor(reference,gf(matrices[i][k],staged[(base+j)*200+i]));
                    }
                    assert_eq!(values[j][k],reference);
                }
            }
        }
    }
    println!("Dense reduction matches 4 x 24 x 16 x 64 output bytes");
}
'''
with tempfile.TemporaryDirectory() as tmp:
    p = Path(tmp)/'test.rs'
    p.write_text(model)
    subprocess.run(['rustc','--edition=2024','-O',p,'-o',p.with_suffix('')], check=True)
    subprocess.run([p.with_suffix('')], check=True)
