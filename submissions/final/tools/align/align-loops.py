#!/usr/bin/env python3
"""Put the loop headers listed in SITES on a 32-byte boundary in a tier written by build-asm.sh.

  python3 -I tools/align-loops.py TIER.s SITES.txt OUT.s

SITES holds one local label a line (`.LBB<function>_<block>`, as in the tier) and `# input sha256 <hex>` lines.
Label numbers belong to one compiler output, so TIER.s must have one of the listed digests (the shortened text or
the unshortened text of that build); any other input stops the script, as do a duplicate or missing label.

Before each listed label the `.p2align 4` line the compiler wrote becomes `.p2align 5`, or a `.p2align 5` line is
inserted if there was none. Nothing else changes: every instruction line and every other directive is kept in its
place. The assembled code differs only by the padding before these loops and the branch encodings and offsets that
follow from it. The lists in this directory were found by matching the loops that carni-ships aligned in 9260aea2 on
52a65c4b's tiers (see the README).
"""
import hashlib
import re
import sys

LBL = re.compile(r'^(\.LBB\d+_\d+):\s*$')
SITE = re.compile(r'^\.LBB\d+_\d+$')


def main():
    tier, sites_path, out_path = sys.argv[1:4]
    sites, digests = [], set()
    with open(sites_path) as f:
        for raw in f:
            l = raw.strip()
            if not l:
                continue
            if l.startswith('# input sha256 '):
                digests.add(l.split()[-1])
            elif l.startswith('#'):
                continue
            elif SITE.match(l):
                sites.append(l)
            else:
                sys.exit(f'align-loops: bad line in {sites_path}: {l!r}')
    if not sites or len(set(sites)) != len(sites):
        sys.exit(f'align-loops: {sites_path} is empty or lists a label twice')
    with open(tier, 'rb') as f:
        data = f.read()
    if hashlib.sha256(data).hexdigest() not in digests:
        sys.exit(f'align-loops: {tier} is not the compiler output {sites_path} was made for (sha256 differs)')
    lines = data.decode().split('\n')
    want = set(sites)
    out, seen = [], set()
    for line in lines:
        m = LBL.match(line)
        if m and m.group(1) in want:
            if m.group(1) in seen:
                sys.exit(f'align-loops: label {m.group(1)} defined twice')
            seen.add(m.group(1))
            prev = out[-1].strip().replace('\t', ' ') if out else ''
            if prev in ('.p2align 4', '.p2align 5'):
                out[-1] = '\t.p2align 5'
            elif prev.startswith('.p2align'):
                sys.exit(f'align-loops: unexpected {prev!r} before {m.group(1)}')
            else:
                out.append('\t.p2align 5')
        out.append(line)
    missing = sorted(want - seen)
    if missing:
        sys.exit(f'align-loops: {len(missing)} listed labels not in {tier}: {missing[:5]}')
    with open(out_path, 'w') as f:
        f.write('\n'.join(out))
    print(f'align-loops: {len(seen)} loop headers aligned to 32 bytes in {out_path}')


if __name__ == '__main__':
    main()
