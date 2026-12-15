"""Portable differential test for the row broadcast and GFNI inverse from PR 344.

Run python3 -IB tools/check_baker.py from submissions/final, or pass the entry
as the first argument. Only rustc is required. The selected production Rust
bodies run unchanged against scalar stand-ins for their vector instructions.
"""
import argparse
import re
import subprocess
import tempfile
from pathlib import Path


def function(src, first):
    """Top-level function at the supplied indentation, including closing brace."""
    pos = src.index(first)
    indent = src[src.rfind("\n", 0, pos) + 1:pos]
    assert not indent.strip(), (first, indent)
    end = src.index("\n" + indent + "}", pos) + len(indent) + 2
    return src[pos:end] + "\n"


def extract(src):
    maps = (src / "table_maps.rs").read_text()
    skip = (src / "skip_gfni.rs").read_text()
    shared = function(maps, "unsafe fn rows_shared<const HALVES:")
    bcast = function(maps, "unsafe fn rows_bcast<const HALVES:")
    inv = function(skip, "fn try_inv_splatted(")
    gf = skip[skip.index("const fn gf_mul("):]
    gf = gf[:gf.index("\n};", gf.index("const GF_INV:")) + 3]
    identity = re.search(r"const IDENTITY:\s*u64\s*=\s*0x[\da-fA-F_]+;", skip).group()
    assert "self.rows_bcast::<1>" in maps and "self.rows_bcast::<2>" in maps
    assert "const GROUP_BYTES: usize = 32;" in maps
    assert "u64::from_ne_bytes([b; 8])" in skip and "try_inv_splatted(w[x])" in skip
    assert "affineinv" in inv and "testn_epi8_mask" in inv
    return (SIMD + "\n" + gf + "\n" + identity + "\n" + inv +
            "\nimpl RowMaps {\n" + shared + bcast + "}\n" + ORACLE)


SIMD = r"""
#![allow(non_camel_case_types, non_upper_case_globals, unused_unsafe)]
use std::array::from_fn;
const BITS: usize = 1600;
const BLOCK_WORDS: usize = 8;
const GROUP_BYTES: usize = 32;
#[repr(C,align(64))]
struct PackedMats([[[u64;8];2];GROUP_BYTES]);
struct RowMaps { packed: PackedMats }
#[repr(C,align(64))]
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
struct __m512i([u8;64]);
type V = __m512i;
const _MM_HINT_T0: i32 = 3;
fn _mm_prefetch<const I:i32>(_: *const i8) {}
unsafe fn _mm512_loadu_si512(p: *const V) -> V { p.read_unaligned() }
unsafe fn _mm512_load_si512(p: *const V) -> V {
    assert_eq!(p as usize % 64, 0);
    p.read()
}
unsafe fn _mm512_storeu_si512(p: *mut V, x: V) { p.write_unaligned(x); }
unsafe fn _mm512_store_si512(p: *mut V, x: V) {
    assert_eq!(p as usize % 64, 0);
    p.write(x);
}
fn _mm512_setzero_si512() -> V { __m512i([0;64]) }
fn splat(x: u64) -> V { __m512i(from_fn(|i| x.to_le_bytes()[i%8])) }
fn _mm512_set1_epi64(x: i64) -> V { splat(x as u64) }
fn unpack(a: V, b: V, off: usize) -> V {
    __m512i(from_fn(|i| {
        let lane = if i%16 < 8 { a } else { b };
        lane.0[(i/16)*16 + off + i%8]
    }))
}
fn _mm512_unpacklo_epi64(a: V, b: V) -> V { unpack(a,b,0) }
fn _mm512_unpackhi_epi64(a: V, b: V) -> V { unpack(a,b,8) }
fn _mm512_shuffle_i64x2<const IMM: usize>(a: V, b: V) -> V {
    __m512i(from_fn(|i| {
        let lane = if i < 32 { a } else { b };
        lane.0[16*((IMM >> (2*(i/16))) & 3) + i%16]
    }))
}
fn _mm512_permutexvar_epi8(indices: V, a: V) -> V {
    __m512i(indices.0.map(|i| a.0[(i & 63) as usize]))
}
fn _mm512_ternarylogic_epi64<const IMM: u8>(a: V, b: V, c: V) -> V {
    assert_eq!(IMM, 0x96);
    __m512i(from_fn(|i| a.0[i] ^ b.0[i] ^ c.0[i]))
}
fn _mm512_gf2p8affine_epi64_epi8<const IMM: u8>(a: V, m: V) -> V {
    __m512i(from_fn(|i| {
        let mut y = IMM;
        for bit in 0..8 {
            let row = m.0[(i/8)*8 + 7-bit];
            y ^= (((a.0[i] & row).count_ones() & 1) as u8) << bit;
        }
        y
    }))
}
fn _mm512_testn_epi8_mask(a: V, b: V) -> u64 {
    (0..64).fold(0u64, |m,i| m | (((a.0[i] & b.0[i] == 0) as u64) << i))
}
// Independent of the source's GF_INV exponentiation. Find the unique inverse
// by polynomial multiplication followed by explicit reduction modulo 0x11b.
fn mul_mod(a: u8, b: u8) -> u8 {
    let mut p = 0u16;
    for i in 0..8 {
        if a & (1 << i) != 0 { p ^= (b as u16) << i; }
    }
    for i in (8..=14).rev() {
        if p & (1 << i) != 0 { p ^= 0x11b << (i-8); }
    }
    p as u8
}
fn _mm512_gf2p8affineinv_epi64_epi8<const IMM:u8>(a: V, m: V) -> V {
    static INVERSE: std::sync::OnceLock<[u8;256]> = std::sync::OnceLock::new();
    let t = INVERSE.get_or_init(|| from_fn(|x| {
        if x == 0 { return 0; }
        (1u8..=255).find(|&b| mul_mod(x as u8,b)==1).unwrap()
    }));
    _mm512_gf2p8affine_epi64_epi8::<IMM>(__m512i(a.0.map(|v| t[v as usize])), m)
}
"""


ORACLE = r"""
fn check_inverse() {
    // Keep seven lanes nonzero while varying every possible byte in the eighth.
    for lane in 0..8 {
        for value in 0..=255u8 {
            let q: [u8;8] = from_fn(|k| {
                if k == lane { value } else { ((17*k + value as usize) % 255 + 1) as u8 }
            });
            let v = __m512i(from_fn(|i| q[i/8]));
            let reference = (value != 0).then(|| __m512i(v.0.map(|b| GF_INV[b as usize])));
            assert_eq!(try_inv_splatted(v), reference, "lane {} byte {}", lane, value);
        }
    }
    for mask in 0..=255u8 {
        let v = __m512i(from_fn(|i| if mask & (1 << (i/8)) != 0 { 0 } else { 0x57 }));
        assert_eq!(try_inv_splatted(v).is_none(), mask != 0, "zero mask {}", mask);
    }
    println!("2,048 lane/value combinations and all 256 zero masks passed");
}

// A scalar matrix per input byte and output byte. For each set bit of
// the input, XOR the corresponding column. No SIMD helpers in this oracle.
fn matrix_column(m: u64, col: usize) -> u8 {
    let mut out = 0u8;
    for row in m.to_le_bytes() {
        out = (out << 1) | ((row >> col) & 1);
    }
    out
}
fn scalar_rows(maps: &RowMaps, src: &[u64]) -> Vec<u64> {
    let mut lut = vec![[[0u64;256];2];GROUP_BYTES];
    for t in 0..GROUP_BYTES {
        for k in 0..2 {
            for bit in 0..8 {
                let column = u64::from_le_bytes(maps.packed.0[t][k].map(|m| matrix_column(m,bit)));
                for n in 0..(1 << bit) {
                    lut[t][k][(1 << bit) + n] = lut[t][k][n] ^ column;
                }
            }
        }
    }
    let mut out = vec![0u64; 4*BITS];
    for pos in 0..BITS {
        for h in 0..2 {
            for t in 0..GROUP_BYTES {
                let x = src[pos*8 + h*4 + t/8].to_le_bytes()[t%8] as usize;
                for k in 0..2 {
                    out[(2*h + k)*BITS + pos] ^= lut[t][k][x];
                }
            }
        }
    }
    out
}
fn check_rows<const H:usize>(maps: &RowMaps, src: &[u64], expected: &[u64], case: usize) {
    let start = 17 + case%8;
    let end = start + H*2*BITS;
    let mut actual = vec![0x836f_581a_cbed_78a1u64; start + 4*BITS + 17];
    let mut shared = actual.clone();
    let mut want = actual.clone();
    want[start..end].copy_from_slice(&expected[..end-start]);
    // SAFETY: the production methods require BITS * 8 readable u64s,
    // H * 2 * BITS writable u64s and H in 1..=2. Guards catch stray stores.
    assert_eq!(src.len(), BITS*8);
    assert!((1..=2).contains(&H));
    unsafe {
        maps.rows_shared::<H>(src.as_ptr(), shared[start..].as_mut_ptr());
        maps.rows_bcast::<H>(src.as_ptr(), actual[start..].as_mut_ptr());
    }
    for j in 0..want.len() {
        assert_eq!(shared[j],want[j],"shared case {} halves {} index {}",case,H,j);
        assert_eq!(actual[j],want[j],"bcast case {} halves {} index {}",case,H,j);
    }
}
fn main() {
    assert!(cfg!(target_endian="little"));
    check_inverse();
    let mut seed = 0x5c55_05a9_af37_e123u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for case in 0..8 {
        let maps = RowMaps { packed: PackedMats(from_fn(|_| from_fn(|_| from_fn(|_| next())))) };
        let mut input = vec![0u64; BITS*8 + 8];
        let src = &mut input[case..case + BITS*8];
        match case {
            0 => (),
            1 => src.fill(!0),
            2 => {
                // All 512 single input bits, at differing byte and position offsets.
                for pos in 0..BITS {
                    let bit = (pos*137)%512;
                    src[pos*8 + bit/64] = 1u64 << (bit%64);
                }
            }
            3 => {
                // Detect stale data when alternating the two plane buffers.
                for pos in 0..BITS {
                    if pos/16%2 == 0 || pos == BITS-1 {
                        for w in &mut src[pos*8..pos*8+8] { *w = next(); }
                    }
                }
            }
            _ => for w in src.iter_mut() { *w = next(); },
        }
        let expected = scalar_rows(&maps, src);
        check_rows::<1>(&maps, src, &expected, case);
        check_rows::<2>(&maps, src, &expected, case);
    }
    println!("8 blocks, 1 and 2 halves, 76,800 output words plus guards per kernel matched scalar rows");
}
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("entry", nargs="?", type=Path, default=Path(__file__).resolve().parents[1])
    ap.add_argument("--emit", type=Path, help="Only emit the stand-alone Rust test.")
    args = ap.parse_args()
    program = extract(args.entry / "prover/crates/keccak_gkr/src")
    if args.emit:
        args.emit.write_text(program)
        return
    with tempfile.TemporaryDirectory() as temp:
        src = Path(temp) / "check.rs"
        src.write_text(program)
        exe = src.with_suffix("")
        subprocess.run(["rustc", "--edition=2021", "-O", "-C", "overflow-checks=yes",
                        str(src), "-o", str(exe)], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
