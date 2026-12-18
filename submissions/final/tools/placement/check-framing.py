from pathlib import Path
import json
p=Path(__file__).resolve().parent
a=json.loads((p/'stream-tests.json').read_text())
assert len(a)==2048 and len(set(map(tuple,a[:1073])))==1073 and a[1073:]==[[0,1876]]*975
def chunks(b):return [b[i:i+45] for i in range(0,len(b),45)]
parts=chunks(a[:1073])
defs=[f"def testBlock{i} : List Check := ["+",".join(f"({x},{v})" for x,v in l)+"]" for i,l in enumerate(parts)]
defs.append("def distinctTests : List Check := "+" ++ ".join(f"testBlock{i}" for i in range(len(parts))))
out=(p/'fixed.template').read_text().replace('@@CHECKS@@','\n'.join(defs))
(p/'Framing.lean').write_text(out)
