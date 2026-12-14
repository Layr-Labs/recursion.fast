from pathlib import Path
from collections import Counter,defaultdict
import array
r=Path(__file__).resolve().parent
b=(r/'l72.bin').read_bytes()
assert b[:8]==b'LVM6QC2S'
k=88
def u():
 global k
 c=b[k];k+=1
 if c<128:return c
 ret=c&127;sh=7
 while c>=128:
  c=b[k];k+=1
  ret|=(c&127)<<sh
  sh+=7
 return ret
def z():
 v=u()
 return (v>>1)^-(v&1)
regs=[(u(),u(),u(),u()) for _ in range(u())]
print('com',[v for v in regs if v[0]==0], 'qlt',[v for v in regs if v[0]==5][:2])
tab=[(u(),u()) for _ in range(u())]
ents=u();start=k
def iterate():
 global k
 k=start
 x=y=0
 for _ in range(ents):
  a=u();x+=a>>2;y+=z();c=u()
  yield x,a&3,y,c
for item in iterate(): pass
outs={};x=y=0
for _ in range(u()):
 x+=z();y+=z();outs[y]=x
qlt={}
for _ in range(u()):
 lo=u();n=u()
 for j in range(n):qlt[lo+j]=u()
print('qlt',len(qlt))
print('regs',regs[:5],regs[-4:])
bit=set()
for _ in range(u()):
 w=u();bw=u();nb=u();bit.update(range(bw,bw+nb))
for _ in range(u()):
 y=u()
 for j in range(u()):
  d=u()
  if d:bit.add(d-1)
print('bits',sum(i in bit for i in range(655360,720896)),sum(i in bit for i in range(720896,770048)))
base=next(v[1] for v in regs if v[0]==0)
lo=base+720896; hi=lo+65536
rows={x:y for y,x in outs.items() if lo<=y<hi}
g=defaultdict(list)
for x,o,y,c in iterate():
 if x in rows:g[rows[x]-lo].append((o,y,tab[c]))

assert all(i in bit for i in range(lo,lo+49152))
assert set(g)==set(range(49152,65536))
fixed=array.array("Q",[0]*65536)
for j in range(49152,63488):
 row=g[j]
 assert len(row)==2 and row[0][:2]==(2,1337348) and row[0][2][1]==0 and row[1]==(3,lo+j,(1,0))
 fixed[j]=row[0][2][0]
assert (6,1337348,0,0) in regs
assert len(g)==16384
print('fixed',len(set(fixed[49152:63488])), 'distinct of 14336')
for i in range(49152,63488,2048):
 print(i,len(set(fixed[i:i+2048])),[hex(v) for v in fixed[i:i+4]])
print('last 2048 rows require the zero residual check')
(r/'public-offset.bin').write_bytes(fixed.tobytes()*2)
def double(x):return (x*2 & ((1<<64)-1))^(27 if x>>63 else 0)
delta=array.array('Q')
for first,n,pad in [(49152,4,2),(57344,3,4)]:
 block=fixed[first:first+2048]
 assert all(x==pad for x in block[1073:])
 delta.extend(x^pad for x in block[:1073])
 for j in range(n):
  assert list(fixed[first+2048*j:first+2048*(j+1)])==list(block)
  block=list(map(double,block))
assert len(delta)==2146
(r/'two-blocks.bin').write_bytes(delta.tobytes())
print('Verified 7 blocks from 2146 words and two default values')

from collections import Counter
res=Counter()
pairs=[]
for i in range(63488,65536):
 row=g[i]
 assert len(row) in (2,3) and row[0][0]==2 and row[0][2]==(1,0) and 1048576<=row[0][1]<1310720 and row[-1]==(3,lo+i,(1,0))
 if len(row)==3:assert row[1][:2]==(2,1337348) and row[1][2][1]==0
 pairs.append((row[0][1]-1048576,row[1][2][0] if len(row)==3 else 0))
assert len(pairs)==2048
print(len(pairs),'residual words using',len(set(pairs)),'different source checks')
import json
(r/'stream-tests.json').write_text(json.dumps(pairs))
