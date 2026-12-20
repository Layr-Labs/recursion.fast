#!/usr/bin/env python3
"""Labels and jump tables of two tiers assembled with local symbols kept (gcc -c -Wa,-L).

usage: samelabels.py A.o A.dis B.o B.dis
1. Every symbol whose name starts with `.L` and that is defined in an executable section (.LBB*, .Ltmp*, ...) is mapped to the index, in that section's
   NOP-free instruction list (sameinsn.py), of the instruction at its address (or END at the section end). The two
   maps must be equal: each label points at the same instruction in both builds.
2. Every relocation of a relocation section not named .rela.text* or .rela.eh_frame* is compared by (section, offset,
   type, symbol, target); when it targets an executable section its target is mapped to a code offset:
   addend - (r_offset - T), where T is the address of the nearest preceding .LJTI symbol in that section (jump-table
   entries are `.long .LBB - .LJTI`), else addend itself; then to an instruction index. The two lists must be equal.
Exit 0 iff both hold.
"""
import os, re, subprocess, sys
from collections import defaultdict
sys.path.insert(0, os.path.dirname(__file__))
from sameinsn import parse, is_nop


def code_maps(dis):
    out = {}
    for s, ins in parse(dis).items():
        idx, k = {}, 0
        for x in ins:
            idx[x[0]] = k
            if not is_nop(x[1]):
                k += 1
        out[s] = (idx, k)
    return out


def sections(obj):
    txt = subprocess.run(['readelf', '-SW', obj], capture_output=True, text=True, check=True).stdout
    secs = {}
    for line in txt.split('\n'):
        m = re.match(r'^\s*\[\s*(\d+)\]\s+(\S+)\s+\S+\s+[0-9a-f]+\s+[0-9a-f]+\s+([0-9a-f]+)\s+[0-9a-f]+\s+(\S*)', line)
        if m:
            secs[int(m.group(1))] = (m.group(2), int(m.group(3), 16), 'X' in m.group(4))
    return secs


def symbols(obj):
    txt = subprocess.run(['readelf', '-sW', obj], capture_output=True, text=True, check=True).stdout
    out = []
    for line in txt.split('\n'):
        p = line.split()
        if len(p) >= 8 and p[0].endswith(':') and p[6].isdigit():
            out.append((p[7], int(p[1], 16), int(p[6])))
    return out


RELSEC = re.compile(r"^Relocation section '\.rela(\S+)' at offset")
ROW = re.compile(r'^\s*([0-9a-f]+)\s+[0-9a-f]+\s+(R_X86_64_\S+)\s+[0-9a-f]+\s+(.*?)\s*([+-])\s*([0-9a-f]+)\s*$')


def analyse(obj, dis):
    cm = code_maps(dis)
    secs = sections(obj)
    syms = symbols(obj)
    labmap = {}
    ljti = defaultdict(list)
    bad = 0
    for name, val, shn in syms:
        if shn not in secs:
            continue
        sname, size, ex = secs[shn]
        if name.startswith('.LJTI'):
            ljti[sname].append(val)
        if not name.startswith('.L') or not ex:
            continue
        idx, k = cm.get(sname, ({}, 0))
        if val in idx:
            labmap[name] = (sname, idx[val])
        elif val == size:
            labmap[name] = (sname, 'END')
        else:
            labmap[name] = (sname, f'MID{val}')
            bad += 1
    for s in ljti:
        ljti[s].sort()
    txt = subprocess.run(['readelf', '-rW', obj], capture_output=True, text=True, check=True).stdout
    cur = None
    rels = []
    for line in txt.split('\n'):
        m = RELSEC.match(line)
        if m:
            cur = m.group(1)
            continue
        if cur is None or cur.startswith('.text') or cur.startswith('.eh_frame'):
            continue
        r = ROW.match(line)
        if not r:
            continue
        off, typ, sym, sign, add = r.groups()
        off = int(off, 16)
        addend = int(add, 16) * (1 if sign == '+' else -1)
        if sym in cm:
            starts = [t for t in ljti.get(cur, []) if t <= off]
            code_off = addend - (off - starts[-1]) if starts else addend
            idx, k = cm[sym]
            tgt = idx.get(code_off, f'UNMAPPED{code_off}')
            rels.append((cur, off, typ, sym, tgt))
        else:
            rels.append((cur, off, typ, sym, addend))
    return labmap, rels, bad


def main():
    la, ra, ba = analyse(sys.argv[1], sys.argv[2])
    lb, rb, bb = analyse(sys.argv[3], sys.argv[4])
    dl = [k for k in set(la) | set(lb) if la.get(k) != lb.get(k)]
    dr = [i for i, (x, y) in enumerate(zip(ra, rb)) if x != y] + list(range(min(len(ra), len(rb)), max(len(ra), len(rb))))
    codesecs = set(code_maps(sys.argv[2]))
    unm = sum(1 for x in ra if isinstance(x[4], str) and x[4].startswith('UNMAPPED'))
    mapped = sum(1 for x in ra if x[3] in codesecs and isinstance(x[4], int))
    named = sum(1 for x in ra if x[3].startswith('.L') and x[3] not in codesecs)
    for k in dl[:5]:
        print('LABEL', k, la.get(k), lb.get(k))
    for i in dr[:5]:
        print('REL', ra[i] if i < len(ra) else None, rb[i] if i < len(rb) else None)
    print(f'.L code labels A {len(la)} B {len(lb)} (mid-instruction A {ba} B {bb}); differing labels {len(dl)}; '
          f'relocations of non-code sections except .eh_frame A {len(ra)} B {len(rb)} (to .L symbols {named}, to code '
          f'sections mapped {mapped}, unmapped {unm}); differing {len(dr)}')
    sys.exit(0 if not dl and not dr and len(ra) == len(rb) else 1)


if __name__ == '__main__':
    main()
