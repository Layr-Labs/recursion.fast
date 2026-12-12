"""Freeze every remaining-capacity threshold using only the training support."""
import sys
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from wire_price import *
def freeze(cap,ncut=11):
    output=Path(os.environ.get("COMBINER_FIT_DIR", "."))
    data=json.loads((output/f'row332-cap{cap}-cuts{ncut}.json').read_text())
    train=hist('train',332,[35,24,17]);held=hist('holdout',332,[35,24,17])
    prices=[data['bytePrice']*2**64/t for t in TS]
    c=Cascade(train,cap,prices,data['cuts'])
    lookup={}
    for i in (2,1):
        rows=[]
        for rem in range(cap+1):
            value=c.solve(i,rem)[1]
            target=value if 0<value<rem else 0
            if not rows or rows[-1][1]!=target:rows.append([rem,target])
        lookup[str(i)]=rows
    first=c.solve(0,cap)[1]
    class Fixed(Cascade):
        def solve(self,i,rem):
            if i==0:return 0,first
            rows=lookup[str(i)]
            n=bisect.bisect_right(rows,[rem,float('inf')])-1
            t=rows[max(0,n)][1]
            return 0,min(rem,t) if t else rem
    fx=Fixed(train,cap,prices,data['cuts'])
    enc,work,p,slack=fx.measure(held)
    out=dict(cap=cap,cuts=data['cuts'],first=first,rows=lookup,
             encoded=enc,heldMi=sum(n*2**64/t for n,t in zip(work,TS))/2**20,overflow=p)
    import re
    entry=root.parents[1]
    rust=(entry/'prover/crates/r3core/src/quadratic_policy.rs').read_text()
    for i in (1,2):
        section=rust.split(f'const LEVEL_{i}:',1)[1].split('= &[',1)[1].split('];',1)[0]
        actual=[[int(k),int(v)] for k,v in re.findall(r'\((\d+), (\d+)\)', section)]
        assert actual==lookup[str(i)], 'fitted stopping table differs from deployment'
    assert f'remaining.min({first:_})' in rust
    rs=(entry/'prover/crates/fs6/src/params.rs').read_text()
    assert '&'+str(data['cuts']) in rs
    lean=(entry/'lean/CompactBVerify.lean').read_text()
    assert 'def cutsBC : List Nat := '+str(data['cuts']) in lean
    assert f'payloadBytes : Nat := {cap}' in lean
    assert p < 1e-10
    print('All deployed thresholds and length cuts match the training fit.')
    (output/f'frozen-{cap}-cuts{ncut}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('capacity',cap,'first',first,'cuts',data['cuts'],'row counts',*[len(x) for x in lookup.values()])
    print('on held-out support',enc,out['heldMi'],p)
if __name__=='__main__':freeze(*map(int,sys.argv[1:]))
