from model import *
import subprocess
for i, spec in enumerate(((26,21,368),(25,16,256),(24,13,240))):
 data=subprocess.check_output([str(root/"laws50"),*map(str,spec),"180"])
 (root/("costs%d.txt"%i)).write_bytes(data)
p=Policy(37842,[0],1)
first=p.solve(0,p.cap)[1]
rows=[]
for rem in range(11000,26001):
 t=p.solve(1,rem)[1]
 key=t if 0<t<rem else 0
 if not rows or key!=rows[-1][1]:rows.append((rem,key))
print(first,rows[:3],rows[-4:],len(rows))
print(p.measure()[0])
(root/'policy.json').write_text(json.dumps(dict(first=first,rows=rows))+'\n')
