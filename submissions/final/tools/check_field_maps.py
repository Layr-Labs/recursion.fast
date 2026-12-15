#!/usr/bin/env python3
"""Independent integer checks for the new powering and reciprocal constructions."""
from random import Random

rand = Random(0x5f49c1e9)
MASK = (1 << 64) - 1
MASK128 = (1 << 128) - 1

def clmul(a,b):
    v=0
    while b:
        v ^= a << ((b & -b).bit_length()-1)
        b &= b-1
    return v

def division(a,b):
    q=0
    while a.bit_length()>=b.bit_length():
        i=a.bit_length()-b.bit_length()
        q ^= 1 << i
        a ^= b << i
    return q,a

def reciprocal(modulus):
    a,b=modulus & MASK, modulus >> 64
    q=modulus
    for _ in range(7):
        sq=clmul(q>>64,q>>64)
        lo,hi=sq&MASK,sq>>64
        hh=clmul(b,hi)
        cross=clmul(a,hi)^clmul(b,lo)
        q=modulus^sq^hh^(cross>>64)
    return q

def mul(x,y):
    a,b=x&MASK, x>>64
    c,d=y&MASK, y>>64
    def red(v):
        return division(v,(1 << 64) | 0x1b)[1]
    t=clmul(b,d)
    return red(clmul(a,c)^t) | (red(clmul(a,d)^clmul(b,c)^(t<<1))<<64)

def nibble(a,b,c,d):
    ab=a^b
    cd=c^d
    return [0,a,b,ab,c,c^a,c^b,c^ab,d,d^a,d^b,d^ab,cd,cd^a,cd^b,cd^ab]

def check_table(w):
    row=[x^y for y in nibble(*w[4:]) for x in nibble(*w[:4])]
    for i,value in enumerate(row):
        if i:
            j=i.bit_length()-1
            assert value==(row[i^(1<<j)]^w[j])
        else:
            assert value==0

def test():
    mods=[0,MASK128,0x87,1<<127]+[1<<i for i in range(128)]
    mods += [rand.getrandbits(128) for _ in range(2048)]
    for modulus in mods:
        expected=division(1<<256,(1<<128)|modulus)[0]
        assert reciprocal(modulus)==expected & MASK128
    print("Barrett quotient matched binary long division for",len(mods),"monic degree-128 polynomials")
    cases=[0,1,1<<64,0x08e3172783a23f372ecf5bb745ec6a45]+[rand.getrandbits(128) for _ in range(20)]
    for s in cases:
        p=[1]*128
        stride=s
        for width in [1,2,4,8,16,32,64]:
            for i in range(width):
                p[width+i]=mul(p[i],stride)
            stride=mul(stride,stride)
        z=1
        for t in p:
            assert t==z
            z=mul(z,s)
        assert stride==z
        for i in range(0,128,8):
            check_table(p[i:i+8])
    print(len(cases),"tower-field challenges, 129 powers each and",len(cases)*16*256,"table entries matched")

if __name__=="__main__": test()
