"""Portable differential test of the actual scaled vertex preparation and pack loop."""

from pathlib import Path
import subprocess as sp, sys, re, tempfile

d = Path(__file__).resolve().parent
src = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else d.parents[1] / "prover"
s = (src / "crates/keccak_gkr/src/skip_gfni.rs").read_text()
k = (src / "crates/verifier/src/keccak.rs").read_text()


def section(a, b):
    start = s.index(a)
    return s[start : s.index(b, start)]


a = k.index("pub const RMFE_EMBED:")
k = k[a : k.index("];", a) + 2]
code = (
    """#![allow(dead_code, unused_mut)]
type V=[u64;8];
const GROUP:usize=16;
const POINTS:usize=24;
const LANES:usize=8;
const RESIDUES:usize=3;
const EMBED_BITS:usize=24;
const PACK:usize=16;
struct Rmfe{emb:[u32;16]}
const RMFE:Rmfe=Rmfe{emb:RMFE_EMBED};
fn splat(x:u64)->V{[x;8]}
fn load(x:&V)->V{*x}
fn store(x:V)->V{x}
fn xor(a:V,b:V)->V{std::array::from_fn(|i|a[i]^b[i])}
fn mul(a:V,b:V)->V{
    std::array::from_fn(|i|u64::from_le_bytes(std::array::from_fn(|j|
        gf_mul(a[i].to_le_bytes()[j],b[i].to_le_bytes()[j]))))
}
fn linear(x:u8,mat:u64)->u8 {
    let mut y=0;
    for (i,c) in mat.to_be_bytes().into_iter().enumerate(){y |= (((x&c).count_ones()&1) as u8)<<i;}
    y
}
fn map(a:V,b:V)->V{
    std::array::from_fn(|i|u64::from_le_bytes(a[i].to_le_bytes().map(|x|linear(x,b[i]))))
}
"""
    + k
    + "\n"
)
code += section("const fn gf_mul(", "/// `WEIGHT[a]`")
code += section("const COLUMNS:", "/// Eight rows of 32")
code += section("fn extend8<const", "/// Per `(r, z, m)`")
code += section("const EVAL_IMG_REV:", "    /// Interleave `half 0`")
code += (
    section("struct Packed4(", "    impl Packed4")
    + "impl Packed4 {\n"
    + section(
        "fn read(&self, q: usize, h: usize) -> u64 {\n            self.0[q & 3]",
        "    // Scale each vertex",
    )
)
code += section(
    "const SCALED:", "    #[derive(Clone, Copy)]\n    pub enum FallbackPlan"
)
code += section("fn scale_eval(", "    pub struct SkipBlock4")
# The register constraint has no runtime behavior. Only erase the exact empty asm,
# preserving the entirety of the arithmetic loop, for a host without AVX-512.
s, n = re.subn(
    r'                    unsafe \{\n                        core::arch::asm!\(\n                            "/\* [^"]* \*/",\n(?:                            inout\(zmm_reg\) maps[^;\n]*\n){5}                            options\(nomem, nostack, preserves_flags\),\n                        \);\n                    \}',
    "",
    s,
)
assert n == 1
code += "fn prepare(bytes:&[Packed4;5], fp:&FusedPlan, values:&mut [[V;16];4],lsq:&mut [V;16]) {\n"
code += (
    section(
        "                // In characteristic two, the five edges sum",
        "            } else {",
    )
    + "}\n"
)
code += (d / "verify.rs").read_text()
with tempfile.TemporaryDirectory() as tmp:
    out = Path(tmp)
    (out / "emulated.rs").write_text(code)
    sp.run(
        [
            "rustc",
            "+1.99.0",
            "--edition=2024",
            "-O",
            out / "emulated.rs",
            "-o",
            out / "emulated",
        ],
        check=True,
    )
    sp.run([out / "emulated"], check=True)
