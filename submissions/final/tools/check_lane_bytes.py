"""Compare the transposed lane-byte matrices with their bitwise definition.

The three functions are cut from prover/crates/keccak_gkr/src/products_gfni.rs
and compiled on their own with a two-limb stand-in for the field element, so the
check runs on any x86-64 or arm64 host with rustc. The matrices feed the GFNI
product kernel, which the portable tier never executes.

    python3 -IB tools/check_lane_bytes.py [entry directory]
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
SRC = (ROOT / 'prover/crates/keccak_gkr/src/products_gfni.rs').read_text()


def item(header):
    """The source text of one function, from its header to the closing brace in column 0."""
    start = SRC.index(header)
    return SRC[start:SRC.index('\n}\n', start) + 3]


PARTS = [
    item('fn bit(w: F128, n: usize) -> u8'),
    item('fn lane_byte_matrices(w: &[F128]) -> [u64; WEIGHT_BYTES]'),
    item('fn transpose8(mut x: u64) -> u64'),
    item('fn lane_byte_matrices_bitwise(w: &[F128]) -> [u64; WEIGHT_BYTES]'),
]
CONSTS = [re.search(r'^const %s: .*;$' % name, SRC, re.M)[0] for name in ('WEIGHT_BYTES', 'COLUMN_BIT_POSITION')]

HARNESS = r'''
#[derive(Clone, Copy, PartialEq)]
struct F128(u64, u64);
impl F128 {
    const ZERO: F128 = F128(0, 0);
    fn to_limbs(self) -> [u64; 2] { [self.0, self.1] }
}
fn next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
fn main() {
    let mut state = 0x6e31u64;
    let mut cases = 0u32;
    // every single-bit weight in every one of the eight positions
    for k in 0..8 {
        for n in 0..128 {
            let mut w = [F128::ZERO; 8];
            w[k] = if n < 64 { F128(1 << n, 0) } else { F128(0, 1 << (n - 64)) };
            assert!(lane_byte_matrices(&w) == lane_byte_matrices_bitwise(&w), "unit {k} {n}");
            cases += 1;
        }
    }
    for round in 0..20_000 {
        let w: [F128; 8] = std::array::from_fn(|k| match (round + k) % 5 {
            0 => F128::ZERO,
            1 => F128(1 << (next(&mut state) % 64), 0),
            _ => F128(next(&mut state), next(&mut state)),
        });
        assert!(lane_byte_matrices(&w) == lane_byte_matrices_bitwise(&w), "random {round}");
        cases += 1;
    }
    println!("lane-byte matrices: {cases} weight octets match the bitwise definition");
}
'''

with tempfile.TemporaryDirectory() as tmp:
    src = Path(tmp) / 'lane_bytes.rs'
    body = '\n'.join(PARTS).replace('#[cfg(test)]\n', '').replace('#[inline(always)]\n', '')
    src.write_text('#![allow(dead_code)]\n' + '\n'.join(CONSTS) + '\n' + body + HARNESS)
    exe = Path(tmp) / 'lane_bytes'
    # run from the prover directory so that rustup takes the pinned toolchain
    subprocess.run(['rustc', '--edition=2024', '-O', str(src), '-o', str(exe)], check=True, cwd=ROOT / 'prover')
    subprocess.run([str(exe)], check=True)
