"""A second implementation. Expand the tables and audit both children at word granularity."""
from pathlib import Path
import json,hashlib
P=Path(__file__).resolve().parent
N=131072
def verify(path):
 d=json.loads(path.read_text());t=d['circuit'];page=d['pageWords']
 assert hashlib.sha256((P/f'{t}.bin').read_bytes()).hexdigest()==d['qSHA256']
 a,b,s=[(P/f'{t}-{key}.bin').read_bytes() for key in ('com','bit','stream')]
 # C44: rf-l72 reads trace words 69,632..70,305 (zero padding of the last query group); they have no place
 assert not any(a[983040:]) and not any(s[70400:131072]) and not any(s[132266:])
 m=bytearray([1])*(41*N)
 for lo,hi in [(28*N+20480,28*N+65536),(28*N+100352,29*N)]+[(l*N,(l+1)*N) for l in [29,31,33,34,35,36,37,38,39,40]]+[(l*N+69632,(l+1)*N) for l in [30,32]]:
  m[lo:hi]=bytes(hi-lo)
 for k in d['signatureOffsets']:
  count=d['allocatedSignatureWords'];assert count>=1194 and k%page==0
  assert len(m[k:k+count])==count and not any(m[k:k+count])
  m[k:k+count]=b'\x02'*count
 maps=[[],[]]
 i=0
 for exp,x,y in d['runs']:
  w=1<<exp
  assert page<=w<=65536 and i%w==0
  for cp,dest in enumerate([x*page,y*page]):
   assert dest%w==0
   if dest>=41*N:
    assert not any(a[i:i+w])
    maps[cp].extend([-1]*(w//page));continue
   assert dest+w<=41*N and not any(m[dest:dest+w])
   m[dest:dest+w]=b'\x03'*w
   lane=dest//N
   if lane in [29,31,33,34]:
    assert i==([29,31,33,34].index(lane)+8)*65536 and w==65536 and dest%N==cp*65536
   if lane in d['narrowLanes'] and lane!=34:
    assert all(not x or bit for x,bit in zip(a[i:i+w],b[i:i+w]))
   if lane==34:assert all(b[i:i+49152])
   maps[cp].extend(range(dest,dest+w,page))
  i+=w
 assert i==983040
 assert m.count(0)==sum(d['spareWords'].values())
 checks=0
 for cp,T in enumerate(maps):
  def at(y):return T[y//page]+y%page if T[y//page]>=0 else -1
  assert all(not live or at(y)>=0 for y,live in enumerate(a))
  for line in (P/f'{t}-reads.txt').read_text().splitlines():
   x,w=map(int,line.split())
   assert at(x)>=0 and at(x)%w==0 and all(at(x+j)==at(x)+j for j in range(w))
   checks+=1
 assert d['wireBytes']==(46-5-10)*8-4*len(d['narrowLanes'])
 print(path.name,'ok',2*(sum(a)+sum(s)),'live cells,',checks,'aligned lookup ranges,',m.count(0),'unused words')
 return maps
if __name__=='__main__':
 verify(P/"l72-228.json")
