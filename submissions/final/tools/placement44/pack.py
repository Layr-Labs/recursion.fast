"""Pack only whole aligned pages, with an unchanged image for the four special result blocks.
All bases in this script are measured in words. The final triples use page indices.
"""
from pathlib import Path
from collections import Counter
import json,hashlib
P=Path(__file__).resolve().parent
N,H,WORDS=1<<17,1<<16,15<<16
def inputs(tag):
 a,b,t=[(P/f'{tag}-{key}.bin').read_bytes() for key in ('com','bit','stream')]
 reads=sorted(set(tuple(map(int,x.split())) for x in (P/f'{tag}-reads.txt').read_text().splitlines()))
 # C44 (rf-l72): the circuit reads trace words 69,632..70,305 (padded query block); they are zero in an honest
 # child (prove_b asserts it) and have no place, so the view reads zero there.
 assert not any(a[WORDS:]) and not any(t[70400:N]) and not any(t[N+1194:])
 assert all(x%y==0 and y<=64 and all(a[x:x+y]) for x,y in reads)
 assert all(not x or y for x,y in zip(a[8*H:11*H+49152],b[8*H:11*H+49152]))
 return a,b,t,reads
def source_runs(a,b,reads,sz,fifth):
 # Pair up adjacent identical page classes. Merge at powers of two only.
 labels={}
 for i in range(0,WORDS,sz):
  if 8*H<=i<12*H:continue
  if not any(a[i:i+sz]):label='dead'
  elif fifth and all(not x or y for x,y in zip(a[i:i+sz],b[i:i+sz])):label='binary'
  else:label='other'
  labels[i]=label
 for base,w in reads:
  if w>sz:
   assert all(labels[z]!='dead' for z in range(base,base+w,sz))
   if any(labels[z]=='other' for z in range(base,base+w,sz)):
    for z in range(base,base+w,sz):labels[z]='other'
 out=[]
 for base,kind in labels.items():
  w=sz
  while w<H and base%(w*2)==w and out and out[-1]==(base-w,w,kind):
   out.pop();base-=w;w*=2
  out.append((base,w,kind))
 return out
def intervals(lo,hi):
 while lo<hi:
  w=min(lo&-lo,H,1<<((hi-lo).bit_length()-1))
  yield (w,lo)
  lo+=w
def pack(tag,sz,fifth):
 a,b,t,reads=inputs(tag)
 runs=source_runs(a,b,reads,sz,fifth)
 counts=Counter()
 for _,w,k in runs: counts[k]+=w
 assert sum(counts.values())==11*H
 special=[29,31,33,34]
 sig=[39*N+cp*H+32768 for cp in range(2)]
 span=((1194+sz-1)//sz)*sz
 pool=[(28*N+20480,28*N+65536),(28*N+100352,29*N),(30*N+69632,31*N),(32*N+69632,33*N)]
 for l in range(36 if fifth else 35,41):
  if l==39:
   for cp in range(2):pool.extend([(39*N+cp*H,sig[cp]),(sig[cp]+span,39*N+(cp+1)*H)])
  else:pool.append((l*N,(l+1)*N))
 pools={'other':{},'binary':{}}
 for kind,boxes in [('other',pool),('binary',[(35*N,36*N)] if fifth else [])]:
  for lo,hi in boxes:
   for w,d in intervals(lo,hi):
    assert w>=sz
    pools[kind].setdefault(w,[]).append(d)
 def assign(kind,w):
  d=pools[kind];s=w
  while s<=H and not d.get(s):s*=2
  if s>H:return None
  x=d[s].pop()
  while s>w:s//=2;d.setdefault(s,[]).append(x+s)
  return x
 triples=[((i+8)*H,H,l*N,l*N+H) for i,l in enumerate(special)]
 # Larger aligned blocks first. The only forced splits happen at destination holes.
 def place(i,w,k):
  if k=='dead':
   triples.append((i,w,42*N,42*N));return
  l=assign(k,w)
  r=assign(k,w) if l is not None else None
  if r is not None:
   triples.append((i,w,l,r));return
  if l is not None:pools[k].setdefault(w,[]).append(l)
  assert w>sz,(tag,sz,fifth,i,k,counts)
  place(i,w//2,k);place(i+w//2,w//2,k)
 for i,w,k in sorted(runs,key=lambda x:(-x[1],x[0])):place(i,w,k)
 triples.sort()
 assert len(set(i for i,w,l,r in triples))==len(triples)
 curr=0
 for i,w,l,r in triples:
  assert i==curr and i%w==l%w==r%w==0
  curr+=w
 assert curr==WORDS
 spare={k:sum(s*len(v) for s,v in pool.items()) for k,pool in pools.items()}
 record=dict(circuit=tag,qSHA256=hashlib.sha256((P/f'{tag}.bin').read_bytes()).hexdigest(),pageWords=sz,narrowLanes=[29,31,33,34]+([35] if fifth else []),wireBytes=232-4*fifth,streamRows=4096,signatureOffsets=sig,allocatedSignatureWords=span,spareWords=spare,comWords=sum(a),streamWords=sum(t),blocks=len(triples),conditionalLane=34,binaryPageWordsPerChild=counts['binary'],runs=[(w.bit_length()-1,l//sz,r//sz) for i,w,l,r in triples])
 dest=P/f"{tag}-{record['wireBytes']}.json"
 dest.write_text(json.dumps(record,separators=(',',':'))+'\n')
 print(dest.name,len(triples),'runs',dict(counts),'spare',spare)
 return record
if __name__=='__main__':
 import sys
 pack('l72',16,sys.argv[1:2]!=['4'])  # C44 deploys five narrow lanes; pass 4 for the C43 layout
