"""qc.py: the compact circuit form (r3typed::qbin, LVM6QC2S): decode, encode, checksum."""
import struct
HDR=88
END=0x51454E44
SRCS=['com','ks','sflat','sigma','pub','qlt','one']
M64=(1<<64)-1
def checksum(b):
    h=(0x243F6A8885A308D3 ^ len(b))&M64
    n=len(b)//8*8
    for (w,) in struct.iter_unpack('<Q', b[:n]):
        h=((h^w)*0x9E3779B97F4A7C15)&M64
        h=((h<<29)|(h>>35))&M64
    t=b[n:]+b'\0'*(8-(len(b)-n)) if len(b)-n else b'\0'*8
    return ((h^int.from_bytes(t[:8],'little'))*0x9E3779B97F4A7C15)&M64
class Rd:
    def __init__(s,b,at=0): s.b=b; s.at=at
    def u(s):
        b=s.b; at=s.at; c=b[at]; at+=1
        if c<128: s.at=at; return c
        v=c&127; sh=7
        while True:
            c=b[at]; at+=1; v|=(c&127)<<sh; sh+=7
            if c<128: break
        s.at=at; return v
    def z(s):
        v=s.u(); return (v>>1)^-(v&1)
def decode(data):
    assert data[:7]==b'LVM6QC2', data[:8]
    ident=data[8:40]; src=data[40:72]
    ssum=int.from_bytes(data[72:80],'little'); ln=int.from_bytes(data[80:88],'little')
    p=data[HDR:]
    assert ln==len(p)
    r=Rd(p)
    regs=[(r.u(),r.u(),r.u(),r.u()) for _ in range(r.u())]
    tab=[(r.u(),r.u()) for _ in range(r.u())]
    n=r.u(); ents=[None]*n; x=0; y=0
    u=r.u; z=r.z
    for i in range(n):
        a=u(); x+=a>>2; y+=z(); ents[i]=(x,a&3,y,u())
    n=r.u(); outs=[None]*n; x=0; y=0
    for i in range(n):
        x+=z(); y+=z(); outs[i]=(x,y)
    rest_at=r.at
    q={'magic':data[:8],'id':ident,'src':src,'sum':ssum,'regs':regs,'tab':tab,'ents':ents,'outs':outs,'rest':p[rest_at:]}
    return q
class Wr:
    def __init__(s): s.b=bytearray()
    def u(s,v):
        b=s.b
        while v>=0x80:
            b.append((v&0x7f)|0x80); v>>=7
        b.append(v)
    def z(s,d): s.u((d<<1) if d>=0 else ((-d)<<1)-1)
def encode(q, ents=None, outs=None, ident=None):
    """ents: list of (x,o,y,(c0,c1)) sorted by (x,o,y) [coefficient values]; defaults to q's own."""
    w=Wr()
    regs=q['regs']; w.u(len(regs))
    for r in regs:
        for v in r: w.u(v)
    if ents is None:
        tab=q['tab']; ents_i=q['ents']
    else:
        ix={}; tab=[]; ents_i=[]
        for (x,o,y,c) in ents:
            k=ix.get(c)
            if k is None: k=len(tab); ix[c]=k; tab.append(c)
            ents_i.append((x,o,y,k))
    w.u(len(tab))
    for a,b in tab: w.u(a); w.u(b)
    w.u(len(ents_i)); px=0; py=0
    for (x,o,y,k) in ents_i:
        assert x>=px and o<4
        w.u(((x-px)<<2)|o); w.z(y-py); w.u(k); px=x; py=y
    outs=q['outs'] if outs is None else outs
    w.u(len(outs)); px=0; py=0
    for (x,y) in outs:
        w.z(x-px); w.z(y-py); px=x; py=y
    p=bytes(w.b)+q['rest']
    out=bytearray(q['magic']); out+=(q['id'] if ident is None else ident); out+=bytes(32)
    out+=checksum(p).to_bytes(8,'little'); out+=len(p).to_bytes(8,'little'); out+=p
    return bytes(out)
def ents_val(q):
    tab=q['tab']
    return [(x,o,y,tab[k]) for (x,o,y,k) in q['ents']]
if __name__=='__main__':
    import sys,time
    for f in sys.argv[1:]:
        t=time.time(); d=open(f,'rb').read(); q=decode(d)
        print(f,'id',q['id'].hex()[:16],'regs',len(q['regs']),'tab',len(q['tab']),'ents',len(q['ents']),'outs',len(q['outs']),'rest',len(q['rest']),'sum ok',checksum(d[HDR:])==q['sum'],'%.1fs'%(time.time()-t))
        print('  regs',[(SRCS[a],b,c,dd) for a,b,c,dd in q['regs']])
        e=encode(q); print('  roundtrip',e==d)
