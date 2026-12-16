import sys,re
src,dst=sys.argv[1],sys.argv[2]
words=[];n=None;inblob=False
for line in open(src):
    if line.startswith('lvm6_qblob:'): inblob=True; continue
    if line.startswith('lvm6_qblob_len:'): inblob=False; continue
    s=line.strip()
    if s.startswith('.quad'):
        vals=[int(x,0) for x in s[5:].split(',')]
        if inblob: words+=vals
        else: n=vals[0]
data=b''.join(w.to_bytes(8,'little') for w in words)[:n]
open(dst,'wb').write(data)
print(len(data))
