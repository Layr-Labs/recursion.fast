import subprocess
def laws(w,s,rows):
    for t,seq,r in zip(w,s,rows):
        output=subprocess.check_output(['./price',str(t),str(r),*map(str,seq)])
        a=[(int(x),float(y)) for x,y in (z.split() for z in output.splitlines())]
        assert abs(sum(p for x,p in a)-1)<1e-10
        yield a
