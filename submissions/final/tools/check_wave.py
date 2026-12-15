"""Extract the #347 arithmetic into a temporary standalone offline Cargo check.

Run python3 -IB check_wave.py path/to/submissions/final --bench
with RUSTFLAGS matching the chosen CPU and LVM_THREADS selecting worker count.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile


def part(src, a, b):
    i = src.index(a)
    return src[i:src.index(b, i)]


def generate(root):
    src = root / "prover/crates/keccak_gkr/src"
    t = (src / "tree.rs").read_text()
    u = (src / "unpacked.rs").read_text()
    assert "input_lanes:" in t
    assert "if shape.segments() > 1 && DERIVE_MID {" in u
    assert "let start = STATE_LANES;" in u and "let end = shape.slots();" in u
    return (HEADER +
            part(t, "    pub fn output_claim_with_low(", "    pub fn output_claim(") +
            "}\nfn digests(tree:&Tree, rho:&[F128]) -> [F128;8] {\n    let half = tree.rows()/2;\n" +
            part(t, "    const D_LOW: usize =", "    let mut d: [[F128; 4]; 2]") + "    sums\n}\n" +
            "fn middle(committed:&[F64], instance:&[F128], w_mid:&[F128], end:usize) -> F128 {\n" +
            "    let start = STATE_LANES; let n = 1 << instance.len(); let eq = packed_eq(instance);\n" +
            part(u, "            let count = end - start;", "            (Vec::new(), value)") +
            "    value\n}\n" +
            part(u, "const VEC_ROW:", "const LOCAL_CHUNK:") +
            part(u, "const SHIFTED_VECS:", "\n};") + "\n};\n" +
            part(u, "fn pack_weights_vec(", "/// Evaluate \x60(f0, q01)") +
            TESTS)


HEADER = r"""
use primitives::field::{F128,F64,F128x8,Prod8,F128Unreduced,dot_base,dot_base4,dot_base8};
use primitives::multilinear::{packed_eq,eq_table};
use primitives::hash::STATE_LANES;
use verifier::keccak::{BITS,along};
struct Rng(u64);
impl Rng {
    fn word(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn ext(&mut self) -> F128 { F128::new(self.word(), self.word()) }
}
struct OutputClaim { instance: Vec<F128>, lanes: [F128;STATE_LANES] }
struct Tree { outputs: Vec<F64>, digests: Vec<[u64;4]> }
struct Shape(usize);
impl Shape { fn n_log(&self) -> usize { self.0 } }
impl Tree {
    fn rows(&self) -> usize { self.digests.len() }
    fn shape(&self) -> Shape { Shape(self.rows().ilog2() as usize) }
"""


TESTS = r"""
fn tree_test(rng:&mut Rng) {
    let n = 1usize << 14;
    let t = Tree {
        outputs: (0..n*STATE_LANES).map(|_|F64(rng.word())).collect(),
        digests: (0..n).map(|_|std::array::from_fn(|_|rng.word())).collect(),
    };
    let point:Vec<_>=(0..14).map(|_|rng.ext()).collect();
    let eq=eq_table(&point);
    let reference: [F128; STATE_LANES]=std::array::from_fn(|lane| {
        (0..n).map(|i| {
            let pos=((i/1024)*STATE_LANES+lane)*1024+i%1024;
            eq[i].mul_base(t.outputs[pos])
        }).sum()
    });
    let claim=t.output_claim_with_low(point.clone(),None);
    assert_eq!(claim.lanes,reference);
    assert_eq!(claim.instance,point);
    let mut overridden=reference;
    let low=[F128::ONE,rng.ext(),F128::ZERO,rng.ext()];
    overridden[..4].copy_from_slice(&low);
    assert_eq!(t.output_claim_with_low(point.clone(),Some(low)).lanes,overridden);
    let rho=&point[..13];
    let eq=eq_table(rho);
    let d=digests(&t,rho);
    for side in 0..2 {
        for k in 0..4 {
            let expected:F128=(0..n/2).map(|i|eq[i].mul_base(F64(t.digests[2*i+side][k]))).sum();
            assert_eq!(d[side*4+k],expected);
        }
    }
    println!("Tree output lanes with and without overrides, both digest halves passed");
}
fn middle_test(rng:&mut Rng) {
    let n=512;
    let v=256;
    let mut committed:Vec<_>=(0..n*v).map(|_|F64(rng.word())).collect();
    let p:Vec<_>=(0..9).map(|_|rng.ext()).collect();
    let eq=eq_table(&p);
    committed[37*n..41*n].fill(F64(0));
    // Test all residual widths and the actual Shape B upper endpoint.
    for end in (25..=41).chain([200]) {
        let mut weights=vec![F128::ZERO;v];
        for w in &mut weights[25..end] { *w=rng.ext(); }
        let reference:F128=(0..v).map(|j| {
            let d:F128=(0..n).map(|i|eq[i].mul_base(committed[n*j+i])).sum();
            d*weights[j]
        }).sum();
        assert_eq!(middle(&committed,&p,&weights,end),reference);
    }
    println!("Middle slots, all tail widths, zero columns and Shape B 25..200 passed");
}
type Row = [F128x8; VEC_ROW];
fn rows(rng:&mut Rng, n:usize) -> Vec<Row> {
    (0..n).map(|_|std::array::from_fn(|_| {
        F128x8::from_array(&std::array::from_fn(|_|rng.ext()))
    })).collect()
}
fn affine_test(rng:&mut Rng) {
    for i in 0..40 {
        let mut weights:Vec<F128>=(0..BITS).map(|_|rng.ext()).collect();
        if i==0 { weights.fill(F128::ONE); }
        let mut data=rows(rng,4);
        if i==1 { data[0]=[F128x8::splat(F128::ZERO);VEC_ROW]; }
        if i==2 { data[2]=data[1]; }
        let args=[&data[0],&data[1],&data[2],&data[3]];
        let (w,c)=pack_weights_vec(&weights);
        let cycle=Cycle5Vec::new(&weights).expect("dense");
        let baseline=quad_sums_vec(&w,&c,args);
        assert_eq!(quad_sums_dispatch(Some(&cycle),&w,&c,args),baseline);
        weights[i*(BITS-1)/39]=F128::ZERO;
        let (w,c)=pack_weights_vec(&weights);
        let fallback=Cycle5Vec::new(&weights);
        assert!(fallback.is_none());
        assert_eq!(quad_sums_dispatch(fallback.as_ref(),&w,&c,args),quad_sums_vec(&w,&c,args));
    }
    println!("40 dense and 40 zero-weight fallback cases, all eight quad sums passed");
}
fn bench(rng:&mut Rng) {
    const COUNT:usize=256;
    const N:usize=24;
    let data=rows(rng,4*COUNT);
    let weights:Vec<_>=(0..BITS).map(|_|rng.ext()).collect();
    let (w,c)=pack_weights_vec(&weights);
    let run=|use_cycle:bool|{
        let start=std::time::Instant::now();
        let cycle=use_cycle.then(||Cycle5Vec::new(&weights).unwrap());
        let a=parallel::map_collect(COUNT, |i| {
            let rows=std::array::from_fn(|k| &data[4*i+k]);
            quad_sums_dispatch(cycle.as_ref(),&w,&c,rows)
        });
        let elapsed=start.elapsed().as_nanos() as i128;
        (a,elapsed)
    };
    let baseline=run(false).0;
    assert_eq!(run(true).0,baseline);
    let mut times=[[0i128;N];2];
    let mut deltas=[0i128;N];
    for i in 0..N {
        for k in 0..2 {
            let variant=(i+k)%2;
            let (result,dt)=run(variant!=0);
            assert_eq!(result,baseline);
            times[variant][i]=dt;
        }
        deltas[i]=times[0][i]-times[1][i];
    }
    let median=|mut a:[i128;N]| {a.sort_unstable();(a[N/2-1]+a[N/2])/2};
    println!("{} workers, 24 alternating pairs of 256 quads including cycle setup, median ns baseline {} cycle {} paired savings {} wins {}",
             parallel::num_threads(),median(times[0]),median(times[1]),median(deltas),deltas.iter().filter(|&&x| x>0).count());
}
fn main() {
    let threads=std::env::var("LVM_THREADS").unwrap_or_else(|_|"8".into()).parse().unwrap();
    parallel::set_num_threads(threads);
    let mut rng=Rng(0xa870_5514_98c0_231c);
    tree_test(&mut rng);
    middle_test(&mut rng);
    affine_test(&mut rng);
    if std::env::args().any(|x|x=="--bench"){ bench(&mut rng); }
}
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("entry", type=Path)
    ap.add_argument("--bench", action="store_true")
    ap.add_argument("--emit", type=Path)
    args = ap.parse_args()
    entry = args.entry.resolve()
    program = generate(entry)
    if args.emit:
        args.emit.write_text(program)
        return
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "src").mkdir()
        (root / "src/main.rs").write_text(program)
        cargo = '[package]\nname="wave-check"\nversion="0.1.0"\nedition="2024"\n[dependencies]\n'
        for alias, package in [("parallel","experimental_parallel"), ("primitives","experimental_primitives"), ("verifier","verifier")]:
            path = entry / "prover/crates" / alias
            cargo += f'{alias}={{package="{package}",path={json.dumps(str(path))}}}\n'
        cargo += '[profile.release]\nlto="fat"\ncodegen-units=1\npanic="abort"\n'
        (root / "Cargo.toml").write_text(cargo)
        env = dict(os.environ)
        env.setdefault("RUSTFLAGS","-C target-cpu=native")
        env["CARGO_TARGET_DIR"] = str(root / "target")
        subprocess.run(["cargo","run","--release","--offline","--"] + (["--bench"] if args.bench else []),
                       cwd=root, env=env, check=True)


if __name__ == "__main__":
    main()
