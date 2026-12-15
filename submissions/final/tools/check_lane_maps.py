"""Run the #343 matrix comparison without crate test dependencies or SIMD.

From submissions/final, run python3 -IB tools/check_lane_maps.py.
An optional argument selects a different submissions/final directory.
"""
import argparse
import re
import subprocess
import tempfile
from pathlib import Path


def section(body, start, stop):
    i = body.index(start)
    return body[i:body.index(stop, i)]


def extract(body):
    # The functions only use these limbs. No field operations are necessary.
    rust = """
#[derive(Clone, Copy)]
struct F128([u64;2]);
impl F128 {
    const ZERO: Self = Self([0,0]);
    fn new(lo:u64, hi:u64)->Self { Self([lo,hi]) }
    fn to_limbs(self)->[u64;2] { self.0 }
}
"""
    for name in ("WEIGHT_BYTES", "COLUMN_BIT_POSITION"):
        rust += next(line for line in body.splitlines() if line.startswith("const " + name + ":")) + "\n"
    rust += section(body, "/// Bit `n` of a weight.", "/// One layer's product sums by outer products")
    rust += section(body, "    fn next_u64(", "\n    #[test]")
    rust += "    #[test]\n" + section(body, "    fn lane_byte_matrices_match_the_bitwise_definition()", "\n    #[test]")
    rust += """
#[test]
fn all_1024_basis_vectors() {
    for col in 0..8 {
        for bit in 0..128 {
            let mut w = [F128::ZERO; 8];
            w[col].0[bit / 64] = 1u64 << (bit % 64);
            let mut expected = [0u64; WEIGHT_BYTES];
            expected[bit / 8] = 1u64 << ((7 - bit % 8) * 8 + 7 - col);
            assert_eq!(lane_byte_matrices(&w), expected);
            assert_eq!(lane_byte_matrices_bitwise(&w), expected);
        }
    }
}
"""
    return rust


def audit_delta_swaps(body):
    # Independent check for hosts without rustc. The scalar bit shuffle
    # is linear, so its image on each basis bit determines all inputs.
    shifts = re.findall(r"\(x \^ \(x >> (\d+)\)\) & (0x[\da-f_]+);", body)
    assert len(shifts) == 3
    for col in range(8):
        for row in range(8):
            x = 1 << (8 * col + row)
            for n, mask in shifts:
                t = (x ^ (x >> int(n))) & int(mask,16)
                x ^= t ^ (t << int(n))
            assert x == 1 << (row * 8 + col)
    print("All 64 transpose basis images passed for the extracted masks and shifts.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, nargs="?", default=Path(__file__).resolve().parents[1])
    parser.add_argument("--masks-only", action="store_true")
    args = parser.parse_args()
    body = (args.root / "prover/crates/keccak_gkr/src/products_gfni.rs").read_text()
    rust = extract(body)
    audit_delta_swaps(rust)
    if args.masks_only:
        return
    with tempfile.TemporaryDirectory() as temp:
        src = Path(temp) / "lane.rs"
        exe = src.with_suffix("")
        src.write_text(rust)
        subprocess.run(["rustc", "--edition=2021", "--test", "-O", str(src), "-o", str(exe)], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    main()
