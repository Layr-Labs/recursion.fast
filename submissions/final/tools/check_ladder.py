"""Compare compiled p17 constants to the Lean H19 and terminal shapes.

Run python3 -IB tools/check_ladder.py in the entry on x86-64 Linux.
The probe builds only offline crates and uses a fresh temporary target.
"""
import json
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROBE = """
use fs6::params::*;
fn main() {
    assert_eq!(SHAPE, P17S);
    for s in [SHAPE, PB] {
        println!("{} {} {} {} {} {} {} {} {} {} {} {}", s.log_blocks, s.stack_log,
            s.lanes, s.grind_batch, s.final_coeffs, s.tail_rounds, s.j0, s.qv,
            s.qs, s.pi_len, s.trace_rows, s.levels.len());
        for l in s.levels {
            println!("{} {} {} {} {} {} {} {} {} {} {}", l.ht, l.lv, l.leaf_bytes,
               l.queries, l.fold, l.log_msg_cols, l.log_inv_rate, l.agreement_end,
               l.grind_fold, l.grind_ood, l.grind_query);
        }
    }
    for v in [PB_POW.fold, PB_POW.query, PB_POW.ood] {
        println!("{} {} {}",v[0],v[1],v[2]);
    }
    println!("{}",PB_POW.batch);
}
"""


def probe():
    with tempfile.TemporaryDirectory() as temp:
        d = Path(temp)
        src = d / "probe.rs"
        src.write_text(PROBE)
        cmd = ["cargo", "build", "--release", "--offline", "--locked", "--target-dir", temp,
               "-p", "fs6", "--features", "p17"]
        subprocess.run(cmd, cwd=ROOT / "prover", check=True)
        subprocess.run(["rustc", "--edition=2024", "-C", "panic=abort", str(src),
                        "--extern", f"fs6={d}/release/libfs6.rlib", "-L", f"dependency={d}/release/deps",
                        "-o", str(d/"probe")], cwd=ROOT/"prover", check=True)
        return [list(map(int, row.split())) for row in subprocess.check_output(
            [str(d/"probe")], text=True).splitlines()]


def main():
    data = probe()
    child, terminal = data[0], data[5]
    node = (ROOT/"lean/R14Node.lean").read_text().split("def P17T24 :")[1].split("def itsT24")[0]
    ladder = (ROOT/"lean/R15Ladder.lean").read_text().split("def ladderParams :")[1].split("theorem roundsCheckH")[0]
    end = (ROOT/"lean/Lvm6Params17BS.lean").read_text()

    shape = (ROOT/"lean/Lvm6FormatP17B.lean").read_text().split("def P17B : Shape :=")[1].split("def spongeLayerB")[0]

    def ints(s):
        return [int(v) for v in re.findall(r"\d+",s)]

    def val(k, source=node):
        return int(re.search(rf"\b{k} := (\d+)",source)[1])

    def values(k):
        return ints(re.search(rf"def {k} : (?:List )?ℕ := (.+)", end)[1])

    def levels(s):
        return [list(map(int,t)) for t in re.findall(r"\((\d+), (\d+), (\d+), (\d+), ",s)]

    qv = json.loads((ROOT/"claim.json").read_text())["qV"]
    assert child == [17,24,val("lanes"),val("gRing"),val("finalLen"),val("tail"),val("J₀"),
                     qv,val("qS"),val("piLen"),4059,4]
    assert 8 * (val("J₀")+3) * val("L₀") <= 7 << val("gRing")
    assert terminal == [17,val("M",shape),val("lanes",shape),14,val("finalLen",shape),
                        val("tail",shape),val("J₀",shape),qv,val("qS",shape),
                        val("piLen",shape),4059,3]
    assert [terminal[6]] == values("stackedClaims")
    # Fractional grinding uses exact thresholds, not the zeros in the base shape.
    assert [l[:5] for l in data[6:9]] == [ints(t)[:5] for t in re.findall(r"⟨(.+?)⟩",shape)]
    dims = [ints(t) for t in re.findall(r"⟨(.+?)⟩",node)]
    assert len(dims)==4
    for i,l in enumerate(data[1:5]):
        assert l[:5]+l[8:] == dims[i]
    assert levels(ladder) == [[l[5],l[6],l[4],l[7]] for l in data[1:5]]
    assert levels(end.split("def levels :")[1].split("def queries :")[0]) == [
        [l[5],l[6],l[4],l[7]] for l in data[6:9]]
    assert [l[3] for l in data[6:9]] == values("queries")
    for s, rows in [(child,data[1:5]),(terminal,data[6:9])]:
        remaining = s[1]
        for l in rows:
            remaining -= l[4]
            assert remaining == l[5] and l[5]+l[6]==l[0]
        assert s[5] == remaining
    fold,query,ood,batch = data[9:]
    assert fold == values("foldT") and query == values("queryT") and batch == values("batchT")
    assert ood == [0]*3 and "def oodT : List ℕ := [2 ^ 64, 2 ^ 64, 2 ^ 64]" in end
    for i,l in enumerate(data[6:9]):
        assert l[8:] == [65-fold[i].bit_length(),0,65-query[i].bit_length()]
    for c,t in zip(values("foldNeed"),fold,strict=True):
        assert t == (2047<<64)//(2048*c)  # shape B group cap 2047/2048 (r4 cap raise)
    h,_,_,_,k,cols,_,a,*_ = data[6]
    n,deg,a0 = 1<<h,(1<<cols)-1+k,a-k
    bound = n*(a0-deg)//(a0*a0-n*deg)
    assert batch[0] == (2047<<64)//(2048*(terminal[6]+3)*bound)
    print("The compiled four child and three terminal levels match the Lean shapes and grind thresholds.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    main()
