#!/usr/bin/env python3
"""Extract the fused transpose+CLMUL vector loop for Zen4 LLVM MCA."""
from pathlib import Path
from collections import Counter
import argparse
import re

def find(asm):
    ends=[m.end() for m in re.finditer(r"\bvgf2p8affineqb\s+\$0, 248\(%\w+\)\{1to8\}",asm)]
    found=[]
    for end in ends:
        body=asm[end:end+26000]
        if "vpunpcklbw" not in body: continue
        start=body.index("vpunpcklbw")
        if "vgf2p8affineqb" in body[800:start]:continue
        labels=list(re.finditer(r"^(\.LBB\w+):",body[:start],re.M))
        for label in reversed(labels[-4:]):
            until=re.search(r"^\s+jne\s+"+re.escape(label[1])+r"\s*$",body[label.end():],re.M)
            if not until:continue
            loop=body[label.end():label.end()+until.start()]
            if "vpclmulqdq" in loop and loop.count("vpunpck") in (48,64):
                found.append((label[1],loop))
                break
    assert len(found)==1, [l for l,_ in found]
    label,loop=found[0]
    n=loop.count("vpclmulqdq")
    if n<48:
        assert 48%n==0,n
        inner,repeats=re.subn(r"^(\.LBB\d+_\d+):\n(.*?)\n\s+jne\s+\1\b",lambda m:(m[2]+"\n")*(48//n),loop,flags=re.S|re.M)
        assert repeats==1
        loop=inner
    lines=[line.strip() for line in loop.splitlines() if line.strip().startswith("v")]
    count=Counter(s.split()[0] for s in lines)
    assert count["vpclmulqdq"]==48,count
    stores=sum(bool(re.search(r"%zmm\d+, -?\d*\(",s)) for s in lines)
    loads=sum("(" in s for s in lines)-stores
    print(f"{label}: {len(lines)} SIMD ops, {loads} vector reads, {stores} writes, 48 CLMUL")
    print(dict(count))
    return lines

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("--out",type=Path)
    args=p.parse_args()
    lines=find(args.source.read_text())
    if args.out: args.out.write_text(".text\n\t"+"\n\t".join(lines)+"\n")
