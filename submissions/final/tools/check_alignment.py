"""Exercise the actual slice helpers without requiring AVX-512.

Run python3 -IB tools/check_alignment.py from the entry on Linux with rustc.
This tests alignment and the bounds of the two views. Use check81.py for the
portable arithmetic comparison and check_traffic.py for the emitted loops.
"""
import subprocess
import tempfile
from pathlib import Path

SRC = Path(__file__).resolve().parents[1] / "prover/crates/keccak_gkr/src"
TABLE = (SRC / "prover.rs").read_text()
PRODUCT = (SRC / "products_gfni.rs").read_text()


def section(body, start, stop):
    i = body.index(start)
    return body[i:body.index(stop,i)]


def emit():
    line = section(PRODUCT, "fn line_aligned(", "/// Fused 4-wide").strip()
    slack = section(TABLE, "    fn table_slack(", "    pub fn new(shape: Shape)").strip()
    split = section(TABLE, "    let words = layout.m * layout.segments * ROW;", "    let pads = &mut scratch.pads;")
    assert "STAGED * self.matrices.len()" in PRODUCT and "let need = need + 1;" in PRODUCT
    assert "let staged = line_aligned(&mut s.staged);" in PRODUCT
    assert "self.accumulate_and_weight(staged, n_active, w, acc);" in PRODUCT
    assert "rows * ROW / 2 + Self::table_slack(shape)" in TABLE
    # Force the v4 branch for this plain Rust bounds test. There are no
    # vector instructions here. Also build the fallback allocation rule.
    guard = 'cfg!(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))'
    assert slack.count(guard) == 1
    slack = slack.replace(guard, 'WIDE')
    return PROBE.replace("LINE_HELPER",line).replace("SLACK_HELPER",slack).replace("SPLIT_VIEWS",split)


PROBE = """
#[repr(C, align(32))]
#[derive(Clone, Copy)]
struct V([u8;32]);
LINE_HELPER
#[derive(Clone,Copy)]
struct Shape(usize,usize);
impl Shape {
    fn depth(self) -> usize {self.0}
    fn n_blocks(self) -> usize {self.1}
}
const ROW:usize=3200;
const WIDE:bool=cfg!(model_wide);
struct Layout {m:usize,segments:usize}
struct Scratch<'a>{table:&'a mut [u64]}
impl Scratch<'_> { SLACK_HELPER }

fn main() {
    // Both possible alignments of a vector buffer, with one spare vector.
    for n in 0..=200 {
        let need=48*n;
        let mut storage=vec![V([0x5a;32]);need+5];
        for residue in [0,32] {
            storage.fill(V([0x5a;32]));
            let base=if storage[1..].as_ptr().addr()%64==residue {1} else {2};
            let staged=line_aligned(&mut storage[base..base+need+1]);
            assert_eq!(staged.as_ptr().addr()%64,0);
            assert_eq!(staged.len(),need+usize::from(residue==0));
            staged[..need].fill(V([0xff;32]));
            let begin=base+residue/32;
            for (i,v) in storage.iter().enumerate() {
                assert_eq!(v.0,[if (begin..begin+need).contains(&i){0xff}else{0x5a};32]);
            }
        }
    }
    let shape=Shape(24,512);
    assert_eq!(Scratch::table_slack(Shape(12,512)),0);
    assert_eq!(Scratch::table_slack(Shape(24,256)),0);
    assert_eq!(Scratch::table_slack(shape),if WIDE {7} else {0});
    let layout=Layout{m:1024,segments:1};
    let size=1536*ROW+Scratch::table_slack(shape);
    let mut storage=vec![0u64;size+16];
    for shift in 1..=8 {
        storage.fill(7);
        let scratch=Scratch{table:&mut storage[shift..shift+size]};
        let offset=if WIDE {scratch.table.as_ptr().align_offset(64)} else {0};
        SPLIT_VIEWS
        assert_eq!((src.len(),dst.len()),(1024*ROW,512*ROW));
        if WIDE {
            assert!(src.chunks_exact(ROW).chain(dst.chunks_exact(ROW)).all(|row|row.as_ptr().addr()%64==0));
        }
        src.fill(11);
        dst.fill(13);
        let begin=shift+offset;
        for (i,x) in storage.iter().enumerate() {
            let want=if i<begin || i>=begin+1536*ROW {7} else if i<begin+1024*ROW {11} else {13};
            assert_eq!(*x,want);
        }
    }
    println!("wide={WIDE} 402 staging cases and 8 table residues passed");
}
"""


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "bounds.rs"
        path.write_text(emit())
        for options in ([],["--cfg","model_wide"]):
            out = path.with_suffix("")
            subprocess.run(["rustc","--edition=2024","-O","-A","unused_mut",*options,path,"-o",out],check=True)
            subprocess.run([out],check=True)
