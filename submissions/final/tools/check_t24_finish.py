#!/usr/bin/env python3
"""Check the deferred final trace's complete bit-position permutation and emitted ELF."""
from collections import Counter
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
sys.path.insert(0,str(Path(__file__).resolve().parent))
import check_t24 as ref
import check_t24_bytes as obj


def check(prog):
    labels,ops=prog
    regs={}
    dst=[None]*ref.N
    reads=Counter()
    count=0
    for op,args,line,a,t in ref.expand(prog,0):
        count+=1
        if op=="vmovdqa64":
            base,at=ref.address(args[0],a,t)
            assert base=="rdi"
            assert args[1].startswith("%zmm")
            regs[args[1]]=at
            reads[at]+=1
        elif op=="vmovntdq":
            base,at=ref.address(args[1],a,t)
            assert base=="rsi" and dst[at] is None
            dst[at]=regs[args[0]]
        else:
            assert op in ("xorl","addl","cmpl","jb","retq","vzeroupper"),line
    assert reads==Counter(range(ref.N))
    assert dst==ref.rho_pi([25*(i%64)+i//64 for i in range(ref.N)])
    print("R24 trace covers all 1,600 positions, reading and writing each exactly once.",count,"dynamic instructions.")


def main():
    witness=(ref.KERNEL/"witness.rs").read_text()
    body=witness.split("unsafe fn block_rounds_1_to_24_theta(",1)[1].split("\n}\n",1)[0]
    parts=[
        "for (round, &rc) in RC[..ROUNDS - 1].iter().enumerate() {",
        "if let Some(idx) = slot.layout.slot_index(round + 1)",
        "std::mem::swap(&mut cur, &mut next);",
        "let idx = slot.layout.slot_index(ROUNDS).expect(",
        "rf_t24_finish(cur.cast(), slot.base.add(idx * slot.stride))",
    ]
    assert all(body.count(x)==1 for x in parts)
    assert [body.index(x) for x in parts]==sorted(body.index(x) for x in parts)
    assert witness.count("rf_t24_finish(")==2
    source=ref.load((ref.KERNEL/"t24_finish.s").read_text())
    if not ref.opts.source_only:
        asm=(ref.opts.root/"prover/prover-v4.s").read_text()
        ref.verify_emitted(asm,"rf_t24_finish",source)
    check(obj.assemble(ref,"t24_finish"))


if __name__=="__main__":
    main()
