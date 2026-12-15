#!/usr/bin/env python3
"""Generate a standalone scalar emulation of the patched AVX-512 sweep.

    python3 portable_ntt.py submissions/final > /tmp/portable_ntt.rs
    rustc --edition=2024 --test -O /tmp/portable_ntt.rs -o /tmp/portable_ntt
    /tmp/portable_ntt --nocapture

Imports the actual dispatch, register schedule, chunk and tail loops, products,
and field reduction. Only intrinsics and SIMD memory helpers are emulated.
The reference instead uses scalar shift-and-add field multiplication.
"""

import argparse
import hashlib
import re
from pathlib import Path


SHIM = r'''
#![allow(non_camel_case_types)]
use std::sync::atomic::{AtomicUsize, Ordering};
use primitives::simd;
static FAST_BROADCASTS: AtomicUsize = AtomicUsize::new(0);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct F64(u64);
impl F64 {
    const ZERO: Self = Self(0);
}

mod scalar_arch {
    pub type __m512i = [u64; 8];

    // Count the fast branch's broadcasts at their original call site. The
    // production kernel body, including its fallback, stays unchanged.
    #[track_caller]
    pub fn _mm512_set1_epi64(t: i64) -> __m512i {
        if std::panic::Location::caller().line() == crate::FAST_LINE {
            crate::FAST_BROADCASTS.fetch_add(1, crate::Ordering::Relaxed);
        }
        [t as u64; 8]
    }

    pub fn _mm512_setzero_si512() -> __m512i { [0; 8] }
    pub fn _mm512_xor_si512(a: __m512i, b: __m512i) -> __m512i {
        std::array::from_fn(|i| a[i] ^ b[i])
    }
    pub fn _mm512_slli_epi64<const N: u32>(a: __m512i) -> __m512i {
        a.map(|x| x << N)
    }
    pub fn _mm512_srli_epi64<const N: u32>(a: __m512i) -> __m512i {
        a.map(|x| x >> N)
    }
    pub fn _mm512_ternarylogic_epi64<const OP: u8>(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
        assert_eq!(OP, 0x96);
        std::array::from_fn(|i| a[i] ^ b[i] ^ c[i])
    }
    pub fn _mm512_unpacklo_epi64(a: __m512i, b: __m512i) -> __m512i {
        std::array::from_fn(|i| if i % 2 == 0 { a[i] } else { b[i - 1] })
    }
    pub fn _mm512_unpackhi_epi64(a: __m512i, b: __m512i) -> __m512i {
        std::array::from_fn(|i| if i % 2 == 0 { a[i + 1] } else { b[i] })
    }
    pub fn _mm512_shuffle_epi8(table: __m512i, selectors: __m512i) -> __m512i {
        std::array::from_fn(|i| {
            let mut word = 0u64;
            for k in 0..8 {
                let sel = (selectors[i] >> (8 * k)) as u8;
                if sel & 0x80 == 0 {
                    let byte = (sel & 15) as usize;
                    let src = table[2 * (i / 2) + byte / 8];
                    word |= ((src >> (8 * (byte % 8))) & 255) << (8 * k);
                }
            }
            word
        })
    }
    pub fn _mm512_clmulepi64_epi128<const OP: u8>(a: __m512i, b: __m512i) -> __m512i {
        let mut out = [0u64; 8];
        for i in (0..8).step_by(2) {
            let x = u128::from(a[i + usize::from(OP & 1)]);
            let mut y = b[i + usize::from((OP >> 4) & 1)];
            let mut p = 0u128;
            while y != 0 {
                p ^= x << y.trailing_zeros();
                y &= y - 1;
            }
            out[i] = p as u64;
            out[i + 1] = (p >> 64) as u64;
        }
        out
    }
}

mod primitives {
    pub mod simd {
        use crate::{F64, scalar_arch::__m512i};
        pub const fn from_words(x: [u64; 8]) -> __m512i { x }
        pub fn xor(a: __m512i, b: __m512i) -> __m512i {
            crate::scalar_arch::_mm512_xor_si512(a, b)
        }
        pub fn load_prefix(src: &[F64], i: usize, n: usize) -> __m512i {
            assert!(n <= 8);
            std::array::from_fn(|j| if j < n { src[8 * i + j].0 } else { 0 })
        }
        pub fn load(src: &[F64], i: usize) -> __m512i { load_prefix(src, i, 8) }
        pub fn store_prefix(dst: &mut [F64], i: usize, n: usize, v: __m512i) {
            assert!(n <= 8);
            for j in 0..n { dst[8 * i + j] = F64(v[j]); }
        }
        pub fn store(dst: &mut [F64], i: usize, v: __m512i) { store_prefix(dst, i, 8, v); }
    }
    pub mod field { pub mod gf2_64x2 { pub mod x86_64 {
        use crate::scalar_arch::*;
        // FIELD_REDUCTION
    } } }
}
'''

TEST = r'''
// Independent multiplication in GF(2^64) modulo x^64 + x^4 + x^3 + x + 1.
fn product(mut x: u64, mut y: u64) -> u64 {
    let mut z = 0;
    while y != 0 {
        if y & 1 != 0 { z ^= x; }
        x = (x << 1) ^ if x >> 63 != 0 { 0x1b } else { 0 };
        y >>= 1;
    }
    z
}

#[test]
fn portable_full_sweeps() {
    let mut seed = 0xb7e1_5162_8aed_2a6bu64;
    let mut word = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut fast = 0;
    let mut fallback = 0;
    for levels in [2usize, 3] {
        let radix = 1usize << levels;
        for (height, width) in [(1,16), (1,32), (1,64), (1,96), (1,128), (1,256),
                                (3,32), (4,28), (4,256), (1,1), (1,8), (1,15),
                                (1,17), (1,28), (2,31)] {
            let stride = height * width;
            for pattern in 0..6 {
                let data: Vec<_> = (0..stride * radix).map(|i| {
                    if pattern == 1 && width == 32 && i % width < 4 { F64::ZERO }
                    else { F64(word()) }
                }).collect();
                let t: [F64; 7] = std::array::from_fn(|i| F64(match pattern {
                    1 => 1,
                    2 => u64::MAX,
                    3 => word() | (1u64 << 63),
                    4 if i == radix - 2 => 0,
                    5 => 0,
                    _ => word().max(1),
                }));
                let mut expected = data.clone();
                for level in 0..levels {
                    let half = expected.len() >> (level + 1);
                    for (i, chunk) in expected.chunks_exact_mut(2 * half).enumerate() {
                        let tw = t[(1 << level) - 1 + i].0;
                        for j in 0..half {
                            let b = chunk[half+j].0;
                            chunk[j].0 ^= product(b, tw);
                            chunk[half+j].0 = b ^ chunk[j].0;
                        }
                    }
                }
                for staged in [false, true] {
                    let mut out = if staged { vec![F64(0xdead_beef); data.len()] } else { data.clone() };
                    let src = staged.then_some(data.as_slice());
                    FAST_BROADCASTS.store(0, Ordering::Relaxed);
                    if radix == 4 { sweep4(&mut out, src, t[..3].try_into().unwrap(), height, width); }
                    else { sweep8(&mut out, src, &t, height, width); }
                    let taken = pattern < 4 && stride % 16 == 0;
                    let hits = FAST_BROADCASTS.load(Ordering::Relaxed);
                    assert_eq!(hits, if taken { radix - 1 } else { 0 },
                        "wrong path at radix={radix} width={width} height={height} pattern={pattern} staged={staged}");
                    if let Some(i) = out.iter().zip(&expected).position(|(x,y)| x != y) {
                        panic!("radix={radix} width={width} height={height} pattern={pattern} staged={staged} word={i}: {:?} != {:?}", out[i], expected[i]);
                    }
                    if taken { fast += 1; } else { fallback += 1; }
                }
            }
        }
    }
    assert_eq!((fast, fallback), (144, 216));
    eprintln!("scalar AVX-512 emulation passed {fast} full nonzero and {fallback} mixed-zero or tail sweeps");
}
'''


def extract(source, start, end="}"):
    """Match one item through its closing brace at the same indentation."""
    pattern = rf"^([ \t]*){re.escape(start)}.*?^\1{re.escape(end)}$"
    hits = list(re.finditer(pattern, source, flags=re.MULTILINE | re.DOTALL))
    if len(hits) != 1:
        raise ValueError(f"Expected one {start!r}, got {len(hits)}")
    return hits[0].group(0)


def generate(entry):
    crates = entry / "prover/crates"
    kernels = (crates / "pcs/src/ntt/kernels.rs").read_text()
    gf = (crates / "primitives/src/field/gf2_64x2.rs").read_text()
    reduction = "\n".join([
        extract(gf, "const G_SPILL:", "};"),
        extract(gf, "pub(crate) fn reduce_lanes512("),
        extract(gf, "pub fn reduce_halves512("),
    ])
    src = SHIM.replace("// FIELD_REDUCTION", reduction)
    items = []
    for name in ["const LANE_VECTORS:", "type Twiddle =", "type RowVectors<"]:
        items.append(next(line for line in kernels.splitlines() if line.startswith(name)))
    for name in ["fused_rows<", "radix4_schedule(", "radix8_schedule(", "fused_sweep_avx512<",
                 "mul_xor_avx512(", "butterfly_regs<", "fused_lanes_avx512<"]:
        # AVX2 contains a nested butterfly_regs with different visibility.
        items.append(extract(kernels, "fn " + name))
    for radix in [4, 8]:
        span = "quarter" if radix == 4 else "eighth"
        signature = f"fn sweep(block: &mut [F64], src: Option<&[F64]>, t: &[F64; {radix-1}], {span}: usize, num_ntts: usize)"
        # The first AVX-512 full sweep is immediately before the AVX2 implementation.
        start = kernels.index("        " + signature)
        stop = kernels.index("\n        }", start) + len("\n        }")
        wrapper = kernels[start:stop]
        if f"fused_sweep_avx512::<{radix}, {radix-1}>" not in wrapper:
            raise ValueError("Missing AVX-512 radix sweep")
        items.append(wrapper.replace("fn sweep(", f"fn sweep{radix}("))
    src += "\n\n".join(items).replace("core::arch::x86_64::", "crate::scalar_arch::")
    marker = "let tw = twiddles.map(|t| (_mm512_set1_epi64(t.0 as i64), false));"
    if src.count(marker) != 1:
        raise ValueError("Expected the patched nonzero sweep")
    line = src.count("\n", 0, src.index(marker)) + 1
    src += f"\nconst FAST_LINE: u32 = {line};\n"
    src += f"// kernels.rs SHA-256 {hashlib.sha256(kernels.encode()).hexdigest()}\n"
    src += TEST
    return src


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("entry", type=Path, help="Patched submissions/final directory")
    print(generate(parser.parse_args().entry), end="")
