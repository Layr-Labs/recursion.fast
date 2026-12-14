from model import *
import subprocess
for i, spec in enumerate(((26,20,424),(25,16,256),(24,13,240))):
 data=subprocess.check_output([str(root/"trie-law"),*map(str,spec)])
 (root/("costs%d.txt"%i)).write_bytes(data)
p=Policy(43998,[0],1)
first=p.solve(0,p.cap)[1]
rows=[]
for rem in range(16000,27001):
 t=p.solve(1,rem)[1]
 key=t if 0<t<rem else 0
 if not rows or key!=rows[-1][1]:rows.append((rem,key))
print(first,rows[:3],rows[-4:],len(rows))
print(p.measure()[0])
(root/'regenerated.json').write_text(json.dumps(dict(first=first,rows=rows))+'\n')
