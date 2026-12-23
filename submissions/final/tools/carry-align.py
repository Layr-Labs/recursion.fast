#!/usr/bin/env python3
"""Transfer f458c70f v4 loop hints across the direct-input rebuild; no instruction edits.
Usage: python3 tools/carry-align.py OLD_V4.s NEW_V4.s > prover/prover-v4.s
"""
from collections import defaultdict
from pathlib import Path
import re
import sys


label = re.compile(r'\.LBB(\d+)_(\d+):$')


def site(lines, i):
    # Match the local block number and first four lines, ignoring LTO numbering.
    return tuple(re.sub(r'\.LBB\d+_|[A-Za-z0-9._]+_lvm_v4', '@', s) for s in lines[i:i+5])


def main(old, new):
    sites = defaultdict(list)
    for i, line in enumerate(new):
        if label.fullmatch(line):
            sites[site(new, i)].append(i)
    mapped = set()
    for i, line in enumerate(old):
        if line != '\t.p2align 5':
            continue
        fn = int(label.fullmatch(old[i+1])[1])
        candidates = [j for j in sites[site(old, i+1)]
                      if 2 <= int(label.fullmatch(new[j])[1]) - fn <= 4]
        if not candidates:
            continue
        # Two pairs of similar adjacent functions have the same prologue.
        j = min(candidates, key=lambda x: abs(int(label.fullmatch(new[x])[1]) - fn - 3))
        assert j not in mapped
        mapped.add(j)
    if len(mapped) != 98:
        raise SystemExit(f'Expected 98 matching sites in direct-input v4, found {len(mapped)}; review the rebuild.')
    for j in mapped:
        if new[j-1] == '.p2align\t4':
            new[j-1] = '\t.p2align 5'
        else:
            new[j] = '\t.p2align 5\n' + new[j]
    sys.stdout.write('\n'.join(new) + '\n')


if __name__ == '__main__':
    main(*(Path(p).read_text().splitlines() for p in sys.argv[1:]))
