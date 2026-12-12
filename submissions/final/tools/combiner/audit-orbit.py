"""Check the deployed tower and the sharp two-root example by binary field arithmetic."""
from functools import reduce
from operator import xor
from pathlib import Path
MASK=(1<<64)-1
def mul(a,b):
    out=0
    while b:
        if b&1:out^=a
        b>>=1
        a=(a<<1)&MASK ^ (27 if a>>63 else 0)
    return out
def pw(a,p):
    out=1
    while p:
        if p&1:out=mul(out,a)
        a=mul(a,a)
        p>>=1
    return out
g=pw(2,2**32+1)
basis=[pw(g,i) for i in range(32)]
assert all(pw(k,1<<32)==k for k in basis)
basis+= [mul(2,k) for k in basis]
pivots={}
def eliminate(a):
    tag=0
    while a:
        j=a.bit_length()-1
        if j not in pivots:break
        b,t=pivots[j]
        a^=b; tag^=t
    return a,tag
for i,a in enumerate(basis):
    x,t=eliminate(a); assert x
    pivots[x.bit_length()-1]=x,t^(1<<i)
inv=[eliminate(1<<i)[1] for i in range(64)]
def comb(k,bt):
    out=0
    while k:
        l=k&-k
        out^=bt[l.bit_length()-1]; k^=l
    return out
for i,k in enumerate(basis): assert comb(k,inv)==1<<i

W=(1<<64)-1
def extmul(x,y):
    a,b=x&W,x>>64;c,d=y&W,y>>64
    m=mul(b,d)
    return (mul(a,c)^m)|((mul(a,d)^mul(b,c)^mul(2,m))<<64)
def repeated_square(x,n):
    for _ in range(n):x=extmul(x,x)
    return x
ENTRY=Path(__file__).resolve().parents[2]
def rust(name, text):
    import re
    result=re.search(r'const '+name+r': [^\n]*?= \[(.*?)\];',text,re.S)
    assert result is not None,name
    return [int(x,16) for x in re.findall(r'0x[0-9a-fA-F]+',result[1])]
def audit():
    domain=(ENTRY/'prover/crates/verifier/src/subdomain.rs').read_text()
    weights=(ENTRY/'prover/crates/r3core/src/semilinear33.rs').read_text()
    assert basis==rust('BASIS',domain) and inv==rust('INVERSE',domain)
    h=pw(g,2**16+1)
    t=pw(h,257)
    base=[pw(t,i) for i in range(8)]
    assert all(pw(x,256)==x for x in base)
    lower=[mul(u,v) for u in (1,g,2,mul(2,g)) for v in (1,h)]
    cols=[mul(b,u) for u in lower for b in base]
    piv={}
    def coordinates(x):
        y=0
        while x:
            i=x.bit_length()-1
            if i not in piv:break
            c,v=piv[i]
            x^=c; y^=v
        return x,y
    for i,b in enumerate(cols):
        x,y=coordinates(b)
        assert x
        piv[x.bit_length()-1]=(x,y^(1<<i))
    inverse=[coordinates(1<<i)[1] for i in range(64)]
    assert all(comb(c,inverse)==1<<i for i,c in enumerate(cols))
    assert inverse==rust('COORD_COLUMNS',weights)
    square=[comb(mul(b,b),inverse) for b in base]
    assert max(square)<256 and square==rust('SQUARE_COLUMNS',weights)
    assert comb(pw(t,8),inverse)==0xc3
    units=lower+[x<<64 for x in lower]
    scale=[extmul(b,repeated_square(u,33)) for u in units for b in base]
    assert scale==rust('SCALE_COLUMNS',weights)
    def twist(z):
        components=(comb(z&W,inverse)|(comb(z>>64,inverse)<<64)).to_bytes(16,'little')
        return reduce(xor,(comb(comb(k,square),scale[8*i:8*i+8]) for i,k in enumerate(components)),0)
    order=(1<<128)-1
    assert ((1<<33)-1)*317596875835130919245009745406435646941 % order==1
    rows={};null=[]
    for i in range(128):
        z=1<<i;v=twist(z);tag=z
        assert v==repeated_square(z,33)
        v ^= z
        while v:
            j=v.bit_length()-1
            if j not in rows:
                rows[j]=v,tag
                break
            x,c=rows[j];v^=x;tag^=c
        else:
            null.append(tag)
    assert null==[1] and len(rows)==127 and twist(0)==0 and twist(1)==1
    print('GF(256) square, basis and scale tables check; all 128 basis vectors equal z^(2^33).')
    print('The opening domain uses the specified GF(2^32) basis. The example T(z)=z has exactly two roots.')
if __name__=='__main__':audit()
