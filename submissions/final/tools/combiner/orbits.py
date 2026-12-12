"""Emit the fixed K-coordinate basis orbits, using reduction modulo x^64+x^4+x^3+x+1."""
from pathlib import Path
import sys
mask=2**64-1
def times_x(x):
    return ((x<<1)&mask) ^ (27 if x>>63 else 0)
def Kmul(a,b):
    t=0
    while b:
        if b&1: t^=a
        a=times_x(a)
        b>>=1
    return t
def square(x):
    a,b=x
    sa,sb=Kmul(a,a),Kmul(b,b)
    return (sa^sb,times_x(sb))
def orbit(x):
    out=[]
    for _ in range(64):
        out.append(x);x=square(x)
    return out
if __name__=='__main__':
    out=Path(sys.argv[1])
    cap=lambda n:f'0x{n:016x}ULL'
    rows=[','.join(cap(a) for a,_ in orbit((1<<i,0))) for i in range(64)]
    ys=','.join('{'+cap(a)+','+cap(b)+'}' for a,b in orbit((0,1)))
    out.write_text('static const U basis[64][64] = {\n' + ',\n'.join('{'+r+'}' for r in rows) + '\n};\nstatic const E y_orbit[64] = {'+ys+'};\n')
