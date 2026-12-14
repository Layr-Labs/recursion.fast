"""Sequential Gaussian linear regression in stream milliseconds, stdlib only."""
import json,math,re
from pathlib import Path
from statistics import NormalDist
obs={'cbaa880e': 6739.229868282564, '1452cec0': 6749.185136402957, 'db53fd35': 6717.45652530808, 'bb1d9a44': 6770.856800139882, 'b57303b5': 6728.892217972316, 'ef1dfce2': 7134.977410954889, 'aa2b8764': 6659.155225963332, 'd0a4e6c0': 6635.04721596837, 'cb0fc389': 7059.780676616356, '23b777e2': 6868.567959987558, 'b2c60820': 6646.01694024168, 'a3f470e3': 6453.565398813225, '7d9ecb06': 6703.95105262287, '9a33f0c0': 6518.834909889847}
obs['093abd86']=6386.358867050149
obs['cc342524']=6417.188906460069
ours=dict(zip([58,59,60,61,62,63,65,66],'1452cec0 db53fd35 b57303b5 aa2b8764 d0a4e6c0 b2c60820 a3f470e3 9a33f0c0'.split()))
# units per proof except the last five (stream). Prices per million or indicated unit.
params='hash grind ntt moves32MiB level row100 call100 Qpercent projection final61 final62 final63 Bruns200 base'.split()
mean=[4.5,5.084,.056,0,.40,.05,.025,.20,10,-7,37.85,39.85,1.3,6632.22]
sd=[1.5,1,.025,.45,1.5,.15,.12,.25,25,40,20,25,1.5,300]
def x(i):
 h,g,b,t,l,r,c,q={58:(.524288,.238592,20.97152,1,0,0,0,-210),59:(0,)*8,65:(-.769952,-.1669,-23.068672,-31/32,-1,-140,-271,11236),66:(-1.163168,-.183284,-50.331648,-63/32,-1,51,-108,40080)}.get(i,(0,)*8)
 v0=[v*16 for v in (h,g,b,t,l,r/100,c/100,q/28780.12)]+[float(i<j) for j in [60,61,62,63]]+[({58:250,65:639,66:391}.get(i,340)-340)/200,1]
 if i<61:v0[1]-=.059123
 return v0
def dot(a,b):return sum(i*j for i,j in zip(a,b))
def diff(a,b):return [i-j for i,j in zip(a,b)]
def fit(noise=85,competitors=True,hold=0,verbose=False,m=mean,s=sd,add38=True):
 mu=m[:];V=[[v*v*(i==j) for j in range(len(mu))] for i,v in enumerate(s)]
 data=[(k,x(i),0,0) for i,k in ours.items() if i!=hold]
 data.append(("cc342524",x(66),1,0))
 data.append(("093abd86",x68(),offset68,30))
 if competitors:
  for k in sorted(set(obs)-set(ours.values())):
   if k in ('cc342524','093abd86'):continue
   if k=='7d9ecb06':
    if not add38:continue
    # C38 is rf-l63 with 18.835001 M additional final trials and a new page layout.
    # Allow extra variance for its much larger final search SD and placement.
    a=x(63);a[1]+=35.003425-16.168424
    extra,sd0=0,110
   elif k=='cbaa880e':a=x(58);a[1]+=18.750844;extra,sd0=0,80
   elif k in ['bb1d9a44','23b777e2']:
    a=x(61);a[8]=1
    for j in range(8):a[j]+=x(58)[j]
    a[1]+=(.804 if k=='bb1d9a44' else .372)+.059123; a[12]=-.45
    extra,sd0=0,100 if k=='bb1d9a44' else 150
   elif k in ["ef1dfce2","cb0fc389"]:
    a=x(61);extra,sd0=(345.81,120) if k=='ef1dfce2' else (761.81,440)
   else:raise AssertionError(k)
   data.append((k,a,extra,sd0))
 def predict(a):return dot(a,mu),math.sqrt(dot(a,[dot(a,r) for r in V]))
 for k,a,extra,sd0 in data:
  cross=[dot(a,r) for r in V];den=noise**2+sd0**2+dot(a,cross)
  e=obs[k]-dot(a,mu)-extra
  mu=[v+u*e/den for v,u in zip(mu,cross)]
  V=[[y-u*w/den for y,w in zip(r,cross)] for r,u in zip(V,cross)]
 if verbose:
  for k,a,extra,_ in data:
   p=predict(a)[0]+extra
   print(k,*(round(v,2) for v in (obs[k],p,obs[k]-p)))
  for i,n in enumerate(params): print(n,*(round(v,5) for v in (m[i],s[i],mu[i],math.sqrt(V[i][i]),mu[i]*(x(65)[i]-x(66)[i]))))
  for j in [58,59,63,65,66]:
   p,d=predict(x(j))
   print(j,round(p,3),round(d,2),round(p*74.3709561+.497,2))
  print('63-65',predict(diff(x(63),x(65))))
 p,sigma=predict(x(66));price=mu[1];cov=97.80681*price/1000
 base=p*74.3709561+cov
 if verbose: print('noise',noise,'competitors',competitors,'hold',hold,'C38',add38,'P66 ± SD (ms), search price, scores, gain',*[round(v,6) for v in (p,sigma,price,base,(p+1)*74.0909561+cov,p*.28-74.0909561)])
 return mu,V

# Keep the rf-l68 planning convention. Registration of an official run above
# includes a separate 30 ms allowance for portability of the GFNI estimate.
offset68 = 1 + 4 - (16*12*2*512*60215/(8*3.2e6))/16
def x68():
 a=x(66)
 a[2]-=285.212672
 return a

def forecast(noise=85,charge=8,extra_sd=22,page_credit=0):
 mu,V=fit(noise)
 # Per-P17S commitment permutations and nominal word butterflies.
 old=[(4194176,452984832),(393152,27262976),(131008,4718592),(32736,655360)]
 new=[(4194048,452984832),(294784,25165824),(49088,1835008)]
 h,b=[(sum(u)-sum(v))/1e6 for u,v in zip(zip(*old),zip(*new))]
 # Ring grind stays at 12. Two fewer folds and two more two-bit tail rounds.
 g=(sum(2**i for i in [15,14,14,14,16,15,14,13])
    -sum(2**i for i in [13,13,12,13,13,10])+2*1024-2*4)/1e6
 d=[16*i for i in (h,g,b,6/32,1,-12/100,526/100,(2918092-2904334)/28780.12)]
 # Page counts changed granularity in rf-l67. The Mac batch became
 # slower despite fewer runs, so give the old run coefficient zero
 # transfer by default. Use --page-credit 1 for the historical fit.
 d.extend([0,0,0,0,page_credit*(3126-1987)/200,0])
 assert len(d)==len(mu)
 p=dot(x68(),mu)+offset68
 length=74090.9561
 cov=97.80681*mu[1]/1000
 score=lambda ms:ms*length/1000+cov
 gain=dot(d,mu)-charge
 sigma=math.sqrt(dot(d,[dot(d,r) for r in V])+extra_sd**2)
 print('Per-stream contributions in ms',[(k,round(u*v,3)) for k,u,v in zip(params,mu,d) if v])
 print('Commitment and search gross %.3f ms, other charge %.1f ms' % (dot(d[:3],mu),charge))
 for k,t in [('rf-l68',p),('rf-l69',p-gain)]:
  print('%s  E[P] %.6f s   E[final bytes] %.4f   E[score] %.2f'%(k,t/1000,length,score(t)))
 print('Paired gain %.3f ms, %.2f points, conditional SD %.3f ms'% (gain,score(p)-score(p-gain),sigma))
 print('Model probabilities of gain above zero and 2,000 points',*[round(NormalDist(gain,sigma).cdf(2*gain-y*1000/length),3) for y in [0,2000]])
if __name__=='__main__':
 import argparse
 ap=argparse.ArgumentParser()
 ap.add_argument('--noise',type=float,default=85)
 ap.add_argument('--charge',type=float,default=8)
 ap.add_argument('--page-credit',type=float,default=0)
 ap.add_argument('--extra-sd',type=float,default=22)
 forecast(**vars(ap.parse_args()))
