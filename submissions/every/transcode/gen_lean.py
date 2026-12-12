import sys; from fmt import *
K=load_k(); slots,specs,U=layout(K)
# segments
segs=[]
for j,(kind,x) in enumerate(slots):
    if kind=='w' and j in DUP:
        segs.append((2,8*x))
    elif kind=='w':
        if segs and segs[-1][0]==0 and True: segs[-1]=(0,segs[-1][1]+1)
        else: segs.append((0,1))
    else:
        if segs and segs[-1][0]==1: segs[-1]=(1,segs[-1][1]+1)
        else: segs.append((1,1))
runs=[]
for sp in specs:
    if runs and runs[-1][1:]==sp: runs[-1]=(runs[-1][0]+1,)+sp
    else: runs.append((1,)+sp)
# check static offsets consecutive
print('segs',len(segs),'runs',len(runs), 'U',U)
def fmtlist(items,per=8):
    lines=[]
    for i in range(0,len(items),per):
        lines.append('    '+', '.join(items[i:i+per])+',')
    return '\n'.join(lines).rstrip(',')
open('segs.lean.txt','w').write(fmtlist(['(%d, %d)'%s for s in segs]))
open('runs.lean.txt','w').write(fmtlist(['(%d, %d, %d, %d)'%r for r in runs],6))
