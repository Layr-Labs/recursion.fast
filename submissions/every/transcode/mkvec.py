import sys,glob,struct,hashlib,os; from fmt import *
K=load_k(); fm=Fmt(K,368,109648)
P={}
for f in glob.glob(sys.argv[1]+'/**/proof.bin',recursive=True):
    try: b=open(f,'rb').read()
    except: continue
    if len(b)<8 or struct.unpack('<Q',b[:8])[0]!=158784: continue
    P[hashlib.sha256(b[8:8+158784]).hexdigest()]=b[8:8+158784]
os.makedirs('vec',exist_ok=True); args=[]
for h,pi in P.items():
    if any(pi[48768+109648:]): continue
    old=pi[:48768+109648]
    new,_=fm.old_to_new(old)
    open('vec/%s.old'%h[:12],'wb').write(old); open('vec/%s.new'%h[:12],'wb').write(new)
    args+=['vec/%s.old'%h[:12],'vec/%s.new'%h[:12]]
open('args.txt','w').write(' '.join(args)); print(len(args)//2)
