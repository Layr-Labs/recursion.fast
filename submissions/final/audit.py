"""Check all development oracle answers and the compact wire structure. Run the generated badge for the algebra."""
from pathlib import Path
import hashlib,json,sys,re,ast
if not __debug__: raise ValueError("Enable Python assertions")
root=Path(__file__).resolve().parent
def le(b):return int.from_bytes(b,'little')
def hash256(data):
    """Original Keccak pad10*1 and the 1088-bit rate."""
    mask=(1<<64)-1
    data=bytearray(data)+b'\x01'
    data.extend(bytes((-len(data))%136));data[-1]|=128
    rot=[0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14]
    rc=[0x1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a,0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008]
    s=[0]*25
    def rol(v,r):return ((v<<r)&mask)|(v>>(64-r))
    for pos in range(0,len(data),136):
        for j in range(17):s[j]^=le(data[pos+8*j:pos+8*j+8])
        for rnd in rc:
            c=[s[i]^s[i+5]^s[i+10]^s[i+15]^s[i+20]for i in range(5)]
            b=[0]*25
            for i in range(5):
                d=c[i-1]^rol(c[(i+1)%5],1)
                for j in range(5):
                    m=i+5*j
                    b[j+5*((2*i+3*j)%5)]=rol(s[m]^d,rot[m])
            for j in range(0,25,5):
                for i in range(5):
                    s[j+i]=b[j+i]^((~b[j+(i+1)%5])&b[j+(i+2)%5])
            s[0]^=rnd
    return b''.join(x.to_bytes(8,'little') for x in s[:4])
assert hash256(b'').hex()=='c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470'
def read(d):
    f=(d/'full6.signed').read_bytes()
    key=bytes.fromhex(dict(x.split(' ',1) for x in (d/'meta.txt').read_text().splitlines())['key'])
    n=le(f[:8]);pi=f[8:8+n];j=8+n
    assert le(f[j:j+8])==1599
    j+=8;tr=[]
    for i in range(1599):
        m=le(f[j:j+8]);j+=8
        q,a=f[j:j+m],f[j+m:j+m+32]
        assert hash256(key+q)==a,('oracle',i)
        tr.append((q,a));j+=m+32
    assert len(f)-j==4776
    return pi,tr
def inspect(pi,tr,lean):
    def value(mod,name):
        s=(lean/(mod+'.lean')).read_text().split('def '+name+' ')[1].split(':=',1)[1].strip().lstrip('#')
        n=0
        for i,x in enumerate(s):
            n+=(x=='[')-(x==']')
            if n==0:return ast.literal_eval(s[:i+1])
    widths=value('Lvm6Params17BS','mchgBytesList')
    qs=value('Lvm6Params17BS','queries')
    ts=value('Lvm6Params17BS','queryT')
    basis=value('Subfield32Domain','coordinates')[:32]
    spec=value('ShortFrontBDef','frontSpec')
    assert 14368<=len(pi)<51200 and pi[0]==83 and pi[7]==3
    bits=le(pi[12728:12857])|(le(pi[1:7])<<1032)
    front=bytearray(); data=8; nonces=[]
    for op,w in spec:
        if op==0:front+=pi[data:data+w*8];data+=w*8
        elif op==1:front+=bytes(w*8)
        elif op==2:front+=pi[8+w*8:16+w*8]
        elif op==3:
            x=bits%2**w;bits>>=w
            if w in (36,39,42):nonces.append(x)
            front+=x.to_bytes(8,'little')
        else:assert op==4;front+=w.to_bytes(8,'little')
    assert len(nonces)==3 and bits==0 and len(front)==14368 and data==12728
    off=12857;stats=[]
    for i,(width,t,thr,n,wire,co) in enumerate(zip(widths,qs,ts,[344,256,256],[340,256,240],[1512,9368,9816])):
        h=len(width);width=[32]+width
        def hdr(d,k):return bytes([(224 if d==h else 240)+[32,28,26,25,24].index(width[d])])+((i<<29)+(1<<d)+k).to_bytes(4,'little')
        start=next(k for k,(q,a) in enumerate(tr) if len(q)==n+5 and (le(q[-4:])>>29)==i and q[-5]==228)
        per=128//h;k=start-((t+per-1)//per)-(i<2)
        assert le(tr[k][0][-8:])==nonces[i] and le(tr[k][1][16:24])<thr,('threshold',k,i)
        pos=[(le(a[:16])>>(j*h))%(1<<h) for _,a in tr[k:start]for j in range(per)][:t]
        rows={};cur={};base=off
        for p,(q,a) in zip(pos,tr[start:start+t]):
            assert len(q)==n+5 and q[-5:]==hdr(h,p)
            if p not in rows:
                chunk=pi[off:off+wire];off+=wire
                if i==0:
                    x=le(chunk[:4]);v=0
                    for l,y in enumerate(basis):
                        if x>>l&1:v^=y
                    chunk=v.to_bytes(8,'little')+chunk[4:]
                assert q.startswith(chunk)
            assert rows.setdefault(p,q)==q and cur.setdefault(p,a)==a
        cnt=0;begin=off
        for lev in range(h):
            d=h-lev;b=width[d];z=32-b
            known={kk:a[:24]+bytes(z)+a[24+z:] for kk,a in cur.items()}
            cur={}
            for j,p in enumerate(pos):
                k=p>>lev
                if k^1 not in known:
                    known[k^1]=pi[off:off+24]+bytes(z)+pi[off+24:off+b];off+=b;cnt+=1
                q,a=tr[start+(lev+1)*t+j]
                assert q==known[k&~1]+known[k|1]+hdr(d-1,k//2)
                assert cur.setdefault(k//2,a)==a
        assert cur[0]==front[co:co+32],('root',i,co)
        stats.append(dict(tree=i,nonce=nonces[i],rows=begin-base,siblings=cnt,siblingBytes=off-begin,bytes=off-base))
    assert off==len(pi)
    return dict(bytes=off,sha256=hashlib.sha256(pi).hexdigest(),queries=len(tr),levels=stats)
if __name__=='__main__':
    for path in sys.argv[1:]:
        pi,tr=read(Path(path))
        print(json.dumps(inspect(pi,tr,root/'lean' if (root/'lean').exists() else root/'entry'/'lean'),indent=1))
