"""Sequential Gaussian linear regression in stream milliseconds, stdlib only."""
import json,math,re
from pathlib import Path
from statistics import NormalDist
obs={'cbaa880e': 6739.229868282564, '1452cec0': 6749.185136402957, 'db53fd35': 6717.45652530808, 'bb1d9a44': 6770.856800139882, 'b57303b5': 6728.892217972316, 'ef1dfce2': 7134.977410954889, 'aa2b8764': 6659.155225963332, 'd0a4e6c0': 6635.04721596837, 'cb0fc389': 7059.780676616356, '23b777e2': 6868.567959987558, 'b2c60820': 6646.01694024168, 'a3f470e3': 6453.565398813225, '7d9ecb06': 6703.95105262287, '9a33f0c0': 6518.834909889847}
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
 if competitors:
  for k in sorted(set(obs)-set(ours.values())):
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
 print('noise',noise,'competitors',competitors,'hold',hold,'C38',add38,'P66 ± SD (ms), search price, scores, gain',*[round(v,6) for v in (p,sigma,price,base,(p+1)*74.0909561+cov,p*.28-74.0909561)])
 return mu
def forecast(noise=85,pass_through=0.5,restore_ms=4.0,frequency=3.2):
 """Paired stream estimate in milliseconds. Frequency in GHz. The fraction
 of ideal GFNI savings passed through and the sponge replay charge are
 sensitivity inputs, not fitted coefficients."""
 mu=fit(noise)
 p=dot(x(66),mu)+1.0
 length=74090.9561
 covariance=97.80681*mu[1]/1000
 # 2^18 tree instances, two segments, 512 instances per block.
 blocks=16*12*2*(2**18//512)
 dense=blocks*60215/(8*frequency*1e6)
 g=dense*(1-7/8)*pass_through
 b=(36-32)*17*(1<<22)*mu[2]/1e6-restore_ms
 def score(t):return t*length/1000+covariance
 print('Fitted NTT ms/M %.6f, modeled dense phase %.3f ms' % (mu[2],dense))
 print('Expected savings %.3f ms dense, %.3f ms B, %.3f ms total' % (g,b,g+b))
 for name,t in [('rf-l67',p),('rf-l68',p-g-b)]:
  print('%s  E[P] %.6f s  E[length] %.4f  E[score] %.2f' % (name,t/1000,length,score(t)))
 print('Expected gain %.2f points. Pass-through needed for 2000 points %.3f' %
       (score(p)-score(p-g-b),(2e6/length-b)/(dense/8)))
 return score(p-g-b)
if __name__=='__main__':
 import argparse
 parser=argparse.ArgumentParser(description=forecast.__doc__)
 parser.add_argument('--noise',type=float,default=85)
 parser.add_argument('--pass-through',type=float,default=.5)
 parser.add_argument('--restore-ms',type=float,default=4.)
 parser.add_argument('--frequency',type=float,default=3.2)
 args=parser.parse_args()
 forecast(**vars(args))
