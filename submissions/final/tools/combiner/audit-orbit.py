"""Check the deployed tower and an explicit 16-root example by binary field arithmetic."""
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

M=(1<<32)-1;W=(1<<64)-1
# u is the same 32-bit generator used by the independently checked RS change of basis.
mod=comb(pw(g,32),inv)
assert mod <= M and mod&1
def kmul(x,y):
    v=0
    while y:
        if y&1: v^=x
        x=(x<<1)&M ^ (mod if x>>31 else 0);y>>=1
    return v
def extmul(x,y):
    a,b=x&W,x>>64;c,d=y&W,y>>64
    m=mul(b,d)
    return (mul(a,c)^m)|((mul(a,d)^mul(b,c)^mul(2,m))<<64)
def repeated_square(x,n):
    for _ in range(n):x=extmul(x,x)
    return x
def split(x):
    u=comb(x&W,inv);v=comb(x>>64,inv)
    return (u&M,u>>32,v&M,v>>32)
def pack(v):
    return comb(v[0]|v[1]<<32,basis)|(comb(v[2]|v[3]<<32,basis)<<64)
def action_columns():
    return [split(pack(tuple(int(k==j) for k in range(4)))) for j in range(4)]
units=[pack(tuple(int(k==j) for k in range(4))) for j in range(4)]
sq=[split(repeated_square(x,1)) for x in units]
sig=[split(repeated_square(x,32)) for x in units]
def apply(matrix,v):
    return tuple(reduce(xor,(kmul(matrix[j][i],v[j]) for j in range(4)),0) for i in range(4))
def small(x):
    u=split(x)
    v=apply(sq,[kmul(i,i) for i in u]);w=apply(sig,u)
    return pack(tuple(a^b for a,b in zip(v,w)))
def ref(x):return repeated_square(x,32)^extmul(x,x)

ENTRY=Path(__file__).resolve().parents[2]
def rust(name, text):
    import re
    result=re.search(r'const '+name+r': [^\n]*?= \[(.*?)\];',text,re.S)
    assert result is not None,name
    return [int(x,16) for x in re.findall(r'0x[0-9a-fA-F]+',result[1])]
def audit():
    domain=(ENTRY/'prover/crates/verifier/src/subdomain.rs').read_text()
    orbit=(ENTRY/'prover/crates/r3core/src/orbit32.rs').read_text()
    assert basis==rust('BASIS',domain) and inv==rust('INVERSE',domain)==rust('TO_TOWER',orbit)
    assert [kmul(1<<i,1<<i) for i in range(32)]==rust('SQUARE32',orbit)
    for name,n in [('SQUARED_BASIS',1),('CONJUGATE_BASIS',32)]:
        assert [extmul(k,repeated_square(u,n)) for u in units for k in basis[:32]]==rust(name,orbit)
    b=0xf05d7ee9a780d161016dd0525d1e2993
    def defect(z):
        return ref(z)^extmul(b,z)
    piv={}; kernel=[]
    for i in range(128):
        bit=1<<i; value=defect(bit); tag=bit
        assert small(bit)==ref(bit)
        while value:
            j=value.bit_length()-1
            if j not in piv:
                piv[j]=value,tag
                break
            w,t=piv[j]; value^=w; tag^=t
        else:
            kernel.append(tag)
    roots={comb(mask,kernel) for mask in range(1<<len(kernel))}
    assert len(piv)==124 and len(roots)==16 and all(defect(z)==0 for z in roots)
    print('Checked both coordinate maps, all orbit tables and all 128 basis bits.')
    print('Coefficient',hex(b),'has kernel basis',*[hex(z) for z in kernel])
    print('Verified all 16 distinct roots.')
if __name__=='__main__':audit()
