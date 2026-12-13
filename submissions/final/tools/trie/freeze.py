from model import *
r=root
d=json.loads((root/'fits/53116-4.5e-06.json').read_text());p=Policy(d['cap'],d['cuts'],d['price'])
rows={}
for i in (1,2):
  table=[]
  for rem in range(d['cap']+1):
    t=p.solve(i,rem)[1]
    key=t if 0<t<rem else 0
    if not table or key!=table[-1][1]:table.append([rem,key])
  rows[str(i)]=table
d['rows']=rows
(r/'policy.json').write_text(json.dumps(d,indent=2)+'\n')
print('first',d['first'],'cuts',d['cuts'],'table runs',list(map(len,rows.values())))
