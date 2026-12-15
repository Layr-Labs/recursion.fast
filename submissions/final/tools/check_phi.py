"""Offline H19 comparison of unaltered F128x8 staging and grouped_w_t middle sums.

Run python3 -IB check_phi.py /path/to/submissions/final /path/to/q.bin
on Linux. Set RUSTFLAGS to a supported CPU target. No entry files are edited.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


def variants(source):
    # Restore only the preceding eight-lane middle loop. Verify the exact
    # source blobs in both directions before compiling either implementation.
    def blob(text):
        raw = text.encode()
        return hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()

    assert blob(source) == "c9e5f58a25d1a82b2a0698c838f6ba3497f5517e"
    old = source
    def restore(begin, end, body):
        nonlocal old
        assert old.count(begin) == 1
        i = old.index(begin)
        old = old[:i] + body + old[old.index(end,i):]

    restore("    // Each middle tile has a contiguous range", "    children: Vec",
            "    mid: Vec<(u32, u32)>,\n")
    restore("                    // The interning key", "                    mids.insert",
            "                    plan.children.extend_from_slice(&key);\n"
            "                    plan.mid.push((start, plan.children.len() as u32));\n")
    restore("        // Distribute the common low", "        acc.reduce_lanes()", "")
    restore("        // Split by the number of remaining", "        let n_mid = ",
            "        // middle tiles and their top groups: split the middle ids by child count (children are stored in id order)\n")
    old = old.replace("(a, b, first, last): (u32, u32, u32, u32), w:", "(a, b): (u32, u32), w:")
    old = old.replace("self.children.len() + self.runs.len()", "self.children.len()")
    old = old.replace("(m.0 as usize + m.2 as usize) * PARTS", "(m.0 as usize) * PARTS")
    old = old.replace("const PARTS: usize = 64;", "const PARTS: usize = 8;")
    for dim in ("XM", "YM"):
        old = old.replace(f"const {dim}: usize = 6;", f"const {dim}: usize = 5;")
    restore("        // Slot counts alone underweight", "        // Use the spare capacity",
            '        let total_slots = self.slots.len();\n'
            '        let low_cut: Vec<usize> =\n'
            '            (0..=PARTS).map(|p| if p == PARTS { n_low } else { self.low.partition_point(|t| (t.start as usize) * PARTS < total_slots * p) }).collect();\n')
    restore("            // Issue longer tables first", "        };",
            '            let parts = parallel::map_collect(4 * nv, |k| Tabs::table(&pts[(k / 4) * 8..n.min((k / 4) * 8 + 8)], k % 4));\n'
            '            let mut it = parts.into_iter();\n'
            '            (0..nv).map(|_| Tabs { lo: it.next().unwrap(), mi: it.next().unwrap(), x: it.next().unwrap(), y: it.next().unwrap() }).collect()\n')
    assert blob(old) == "9417081dbd3f522ff61536ad73c0078dc2f5f745"
    return old, source


def extract_line(prove):
    # Production line setup and interpolation, parameterized over the two
    # tile evaluators. Keep the raw 40 outputs too, so every point is checked.
    start = prove.index("pub fn line_poly(")
    source = prove[start:prove.index("\n}", start)+2]
    source = source[:source.index("    if std::env::var_os")] + source[source.index("    let top = circ.phi_top();"):]
    changes = [
        ("pub fn line_poly(", "fn timed_line(eval: impl FnOnce(&[Vec<F128>]) -> Vec<F128>, "),
        ("yb: F128) -> Vec<F128> {", "yb: F128) -> (Vec<F128>, Vec<F128>) {"),
        ("    ys.extend(circ.phi_q_many(&xs[2..].iter().map(|&t| line(t)).collect::<Vec<_>>()));",
         "    let raw = eval(&xs[2..].iter().map(|&t| line(t)).collect::<Vec<_>>());\n"
         "    ys.extend_from_slice(&raw);"),
        ("\n    h\n}", "\n    (h, raw)\n}"),
    ]
    for a, b in changes:
        assert source.count(a) == 1, a
        source = source.replace(a, b)
    return source


RUST = r"""
use primitives::field::{F128,F128x8};
use r3typed::circuit::{Circuit,Ent,PHI_VARS,SEL_BITS,X_VARS,Y_VARS};
use r3typed::prove::interpolate;
use std::time::Instant;
mod control;
mod candidate;

fn median(samples: &[i128]) -> i128 {
    let mut v = samples.to_vec();
    v.sort_unstable();
    (v[(v.len()-1)/2] + v[v.len()/2])/2
}
fn compare(label:&str, pairs:usize, run:impl Fn(bool)->i128) {
    for _ in 0..2 {
        run(false);
        run(true);
    }
    let mut times = [Vec::new(),Vec::new()];
    let mut delta = Vec::new();
    for round in 0..pairs {
        for offset in 0..2 {
            let v = (round + offset) % 2;
            times[v].push(run(v == 1));
        }
        delta.push(times[0][round]-times[1][round]);
    }
    let (a,b,d)=(median(&times[0]),median(&times[1]),median(&delta));
    let wins = delta.iter().filter(|&&x|x>0).count();
    delta.sort_unstable();
    println!("{} workers {} pairs {} incl 40-point line setup and interpolation, ns median control {} candidate {} paired savings {} p10 {} p90 {} wins {}/{}",
             parallel::num_threads(),pairs,label,a,b,d,delta[pairs/10],delta[9*pairs/10],wins,pairs);
}
fn main() {
    let args:Vec<String>=std::env::args().collect();
    parallel::set_num_threads(args[1].parse().unwrap());
    let (_,loaded)=r3typed::qbin::decode(&std::fs::read(&args[2]).unwrap()).unwrap();
    let c=&loaded.c;
    assert_eq!(c.ents.len(),3_115_386,"use the full H19 public Q");
    assert_eq!(PHI_VARS,43);
    assert_eq!(std::mem::size_of::<F128x8>(),std::mem::size_of::<[F128;8]>());
    println!("{} circuit entries, F128x8 {} bytes aligned to {}, arrays aligned to {}",
             c.ents.len(),std::mem::size_of::<F128x8>(),std::mem::align_of::<F128x8>(),std::mem::align_of::<[F128;8]>());
    let mut seed = 0x4a70_78f4_e5f8_1b6au64;
    let mut word = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let [a,b]:[Vec<F128>;2]=std::array::from_fn(|_|(0..PHI_VARS).map(|_|F128::new(word(),word())).collect());
    let xs:Vec<F128>=(0..44).map(|i|F128::new(i,0)).collect();
    let pts:Vec<Vec<F128>>=xs.iter().map(|&t|a.iter().zip(&b).map(|(&x,&y)|x+t*(x+y)).collect()).collect();
    // Circuit::phi_q directly sums the sparse circuit, without using PhiPlan.
    let scalar:Vec<F128>=pts.iter().map(|p|c.phi_q(p)).collect();
    let expected=interpolate(&xs,&scalar);
    let (ya,yb)=(scalar[0],scalar[1]);
    let check=|(poly,values):(Vec<F128>,Vec<F128>)| {
        assert_eq!(values.len(),40);
        assert_eq!(values.as_slice(),&scalar[2..42]);
        assert_eq!(poly,expected);
    };
    let _ = c.phi_top();
    let left=control::PhiPlan::new(&c.ents);
    let right=candidate::PhiPlan::new(&c.ents);
    for n in [0,1,7,8,9,17,39,40] {
        let prefix=&pts[2..2+n];
        assert_eq!(left.eval(prefix),&scalar[2..2+n]);
        assert_eq!(right.eval(prefix),&scalar[2..2+n]);
    }
    println!("Full circuit scalar values matched for empty, partial and all five vectors.");
    compare("prepared plan",args[3].parse().unwrap(),|vector| {
        let start=Instant::now();
        let output=if vector {
            timed_line(|p|right.eval(p),c,&a,&b,ya,yb)
        } else {
            timed_line(|p|left.eval(p),c,&a,&b,ya,yb)
        };
        let ns=start.elapsed().as_nanos() as i128;
        check(output);
        ns
    });
    drop((left,right));
    compare("including PhiPlan::new",args[4].parse().unwrap(),|vector| {
        let start=Instant::now();
        let output=if vector {
            let plan=candidate::PhiPlan::new(&c.ents);
            timed_line(|p|plan.eval(p),c,&a,&b,ya,yb)
        } else {
            let plan=control::PhiPlan::new(&c.ents);
            timed_line(|p|plan.eval(p),c,&a,&b,ya,yb)
        };
        let ns=start.elapsed().as_nanos() as i128;
        check(output);
        ns
    });
    println!("Both variants matched all 40 raw values and all 44 coefficients in every measured and warmup run.");
}
"""


def prepare(root, entry):
    crates = entry / "prover/crates"
    typed = crates / "r3typed/src"
    control, candidate = variants((typed / "circuit/tiles.rs").read_text())
    line = extract_line((typed / "prove.rs").read_text())
    src = root / "src"
    src.mkdir(parents=True, exist_ok=True)
    (src / "main.rs").write_text(RUST + "\n" + line + "\n")
    (src / "control.rs").write_text(control)
    (src / "candidate.rs").write_text(candidate)
    manifest = '[package]\nname="philane-check"\nversion="0.1.0"\nedition="2024"\n[dependencies]\n'
    for alias, package in [("parallel","experimental_parallel"), ("primitives","experimental_primitives"), ("r3typed","r3typed"), ("fs6","fs6")]:
        extra = ',features=["p17"]' if alias == "fs6" else ""
        manifest += f'{alias}={{package="{package}",path={json.dumps(str(crates / alias))}{extra}}}\n'
    manifest += '[profile.release]\nlto="fat"\ncodegen-units=1\npanic="abort"\n'
    (root / "Cargo.toml").write_text(manifest)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("entry",type=Path)
    ap.add_argument("qbin",nargs="?",type=Path)
    ap.add_argument("--emit",type=Path,help="Generate a Cargo project without building.")
    ap.add_argument("--pairs",type=int,default=24)
    ap.add_argument("--setup-pairs",type=int,default=4)
    args=ap.parse_args()
    assert min(args.pairs,args.setup_pairs)>=2 and not (args.pairs%2 or args.setup_pairs%2)
    if args.emit:
        prepare(args.emit, args.entry.resolve())
        return
    if not args.qbin:
        ap.error("Specify the decoded H19 Q file")
    q=args.qbin.resolve()
    payload=q.read_bytes()
    assert payload[8:40].hex()=="6b97464e0e20da5a97dee424d72c22cd2c2fc08d9b9d016eced5ce12d0df8a83"
    digest=hashlib.sha256(payload).hexdigest()
    print("Q sha256",digest,flush=True)
    with tempfile.TemporaryDirectory() as t:
        root=Path(t)
        prepare(root,args.entry.resolve())
        env=dict(os.environ)
        env["CARGO_TARGET_DIR"]=str(root/"target")
        env.setdefault("RUSTFLAGS","-C target-cpu=native")
        print("RUSTFLAGS",env["RUSTFLAGS"],flush=True)
        subprocess.run(["cargo","build","--release","--offline"],cwd=root,env=env,check=True)
        for workers in [8,1]:
            subprocess.run([root/"target/release/philane-check",str(workers),q,str(args.pairs),str(args.setup_pairs)],
                           cwd=root,env=env,check=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
