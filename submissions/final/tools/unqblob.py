"""unqblob.py QBLOB_S OUT: the compact circuit bytes (the qbin) back out of prover/qblob.s (the base circuit
`lvm6_qblob`; the relation circuit's delta `lvm6_qblob_reld` and its length words are skipped).

Reads both forms tools/qblob-asm.py has written: `.quad` lines of little-endian words (earlier releases) and
`.ascii` strings with octal escapes (this one). The escape rule is the assembler's: after a backslash, up to three
digit characters form the octal number.
"""
import sys
src,dst=sys.argv[1],sys.argv[2]
data=bytearray();n=None;inblob=False
def unescape(s):
    out=bytearray();i=0
    while i<len(s):
        c=s[i]
        if c!='\\':
            out.append(ord(c));i+=1;continue
        i+=1;c=s[i]
        if c.isdigit():
            v=0;k=0
            while i<len(s) and s[i].isdigit() and k<3:
                v=v*8+ord(s[i])-48;i+=1;k+=1
            out.append(v&255)
        else:
            out.append({'b':8,'f':12,'n':10,'r':13,'t':9,'v':11}.get(c,ord(c)));i+=1
    return out
label=None
for line in open(src):
    if line.startswith('lvm6_qblob:'): inblob=True; label='lvm6_qblob'; continue
    if line.startswith('lvm6_qblob_len:'): inblob=False; label='lvm6_qblob_len'; continue
    if line[:1].isalpha() and line.rstrip().endswith(':'): inblob=False; label=line.rstrip()[:-1]; continue
    s=line.strip()
    if s.startswith('.quad'):
        vals=[int(x,0) for x in s[5:].split(',')]
        if inblob: data+=b''.join(w.to_bytes(8,'little') for w in vals)
        elif label=='lvm6_qblob_len': n=vals[0]
    elif s.startswith('.ascii') and inblob:
        body=s[6:].strip()
        assert body[0]=='"' and body[-1]=='"'
        data+=unescape(body[1:-1])
open(dst,'wb').write(bytes(data[:n]))
print(len(data[:n]))
