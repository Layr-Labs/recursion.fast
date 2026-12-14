"""Recover the exact public Q from either field width used by qblob.s."""
import sys
src,dst=sys.argv[1:]
data=bytearray()
n=None
inblob=False
with open(src) as lines:
    for line in lines:
        if line.startswith('lvm6_qblob:'):
            inblob=True
        elif line.startswith('lvm6_qblob_len:'):
            inblob=False
        elif line.lstrip().startswith(('.quad', '.short')):
            kind, args=line.split(None,1)
            if inblob:
                stride={'.quad':8,'.short':2}[kind]
                for token in args.split(','):
                    data.extend(int(token,0).to_bytes(stride,'little'))
            else:
                n=int(args,0)
assert n is not None and n<=len(data)<n+8
with open(dst,'wb') as target:
    target.write(data[:n])
print(n)
