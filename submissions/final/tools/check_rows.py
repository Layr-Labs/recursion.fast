"""Audit H19 result page placement and narrow wire rows in signed proof files.

This checks the first compact opening in the public transcript. The Lean
verifier independently checks all openings, signatures and statements.
Use --old to test subfield conversion on original 244-byte traces.
"""
import argparse,re,struct
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parents[1]
CRATES=ROOT/'prover/crates'
FIXED={4,5,6,12,13,14,20,21,22,26}
NARROW=(29,31,33,34)
def pages():
    text=(CRATES/'r3core/src/layout.rs').read_text().split("pub const RESULT_RUNS:")[1].split("];")[0]
    cursor=0
    assigned={}
    for k,u,v in re.findall(r'\((\d+), (\d+), (\d+)\)',text):
        n=1<<(int(k)-4)
        for copy,base in enumerate((int(u),int(v))):
            for d in range(n):
                page=base+d
                lane=page//8192
                if lane in NARROW:
                    assert page not in assigned
                    assigned[page]=(copy,(cursor+d)//4096)
        cursor+=n
    assert cursor==65536
    for piece,lane in enumerate(NARROW,8):
        c=Counter(assigned[lane*8192+i] for i in range(8192))
        assert c=={(0,piece):4096,(1,piece):4096}
    print("Both copies of pieces 8 to 11 cover",len(assigned),"pages.")
text=(CRATES/'verifier/src/subdomain.rs').read_text().split('pub const BASIS')[1].split('];')[0]
basis=[int(x,16) for x in re.findall('0x[a-f0-9]+',text)][:32]
def expand(c):
    v=0
    for j,a in enumerate(basis):
        if c>>j&1:v^=a
    return v
pivot={}
for i,v in enumerate(basis):
    c=1<<i
    while v.bit_length() in pivot:
        a,b=pivot[v.bit_length()]
        v^=a
        c^=b
    assert v
    pivot[v.bit_length()]=(v,c)
def contract(x):
    v=x
    c=0
    while v:
        assert v.bit_length() in pivot,'outside GF(2^32)'
        a,b=pivot[v.bit_length()]
        v^=a
        c^=b
    assert expand(c)==x
    return c
def wire(row,old):
    assert not any(row[42:])
    out=bytearray()
    for i in reversed(range(42)):
        if i in FIXED:continue
        if i in NARROW:
            c=contract(row[i])
            if not (old and i==34):
                out.extend(c.to_bytes(4,'little'))
                continue
        out.extend(row[i].to_bytes(8,'little'))
    assert len(out)==(244 if old else 240)
    return out
def check(path,old):
    with path.open('rb') as f:
        def read(n):
            d=f.read(n)
            assert len(d)==n
            return d
        def nat():return int.from_bytes(read(8),'little')
        pi=read(nat())
        assert nat()==2201
        qs=[]
        for _ in range(2201):
            q=read(nat())
            if len(q)==368:qs.append(q)
            read(32)
    assert len(qs)==35
    # Equal rows can occur at distinct indices. Consume either identical
    # wire value if repeated, or skip the duplicate when omitted.
    possible={14767 if old else 14764}
    seen=set()
    for q in qs:
        out=wire(struct.unpack('<46Q',q)[::-1],old)
        offsets={pos+len(out) for pos in possible if pi.startswith(out,pos)}
        if q in seen:offsets.update(possible)
        assert offsets
        possible=offsets
        seen.add(q)
    print(path.name,len(pi),'bytes',len(qs),'positions',len(seen),'distinct row values')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Use Python without -O')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--old',action='store_true')
    p.add_argument('files',type=Path,nargs='*')
    args=p.parse_args()
    pages()
    for path in args.files:check(path,args.old)
