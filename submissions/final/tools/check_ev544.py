#!/usr/bin/env python3
"""Check the EV544 source pins and recompute the final proof size envelope."""
import hashlib
import re
from pathlib import Path

entry = Path(__file__).resolve().parents[1]


def need(condition, detail):
    if not condition:
        raise ValueError(detail)


def value(pattern, source):
    hits = re.findall(pattern, source, re.MULTILINE)
    need(len(hits) == 1, pattern)
    return hits[0]


def digest(path):
    return hashlib.sha256((entry / path).read_bytes()).digest()


def parse_numbers(s):
    return tuple(map(int, s.split(",")))


def main():
    lean = sorted((f.relative_to(entry) for f in (entry / 'lean').rglob('*.lean')),
                  key=lambda p: p.as_posix().encode())
    buf = b''.join(p.as_posix().encode() + b'\0' + digest(p) for p in lean)
    need(len(lean) == 952 and hashlib.sha256(buf).hexdigest() ==
         '905f5992dedc980f841651d92056ba970cb545d1e411c8530545e420ac67b4d5', 'Lean source changed')
    need(digest('claim.json').hex() == '8c5ff6789525b0c447e09ba7b3fb927321dd7badca43e5481cfd10196fbdcb21',
         'Claim changed')
    need(digest('prover/qblob.s').hex() == '5c951470b8c118c4a84f63d770a62e4e936e69d7343734cf2bdd6e3aa2bc39ee',
         'Embedded circuit changed')
    print('Matched the public claim, 952 Lean files and embedded circuit from PR 385.')
    codec = (entry / 'lean/CompactBVerify.lean').read_text()
    header = (entry / 'lean/ShortFrontBDef.lean').read_text()
    params = (entry / 'prover/crates/fs6/src/params.rs').read_text()
    payload = int(value(r'^def payloadBytes : Nat := (\d+)$', codec))
    front = int(value(r'^abbrev shortFrontBytes : Nat := (\d+)$', header))
    cuts = parse_numbers(value(r'^def cutsBC : List Nat := \[([\d, ]+)\]$', codec))
    for name, n in [('PB_COMPACT_PAYLOAD', payload), ('PB_COMPACT_SHORT_FRONT', front)]:
        need(int(value(r'^pub const ' + name + r': usize = ([\d_]+);$', params)) == n, name)
    need(parse_numbers(value(r'^pub const PB_COMPACT_CUTS: &\[usize\] = &\[([\d_, ]+)\];$',
                             params)) == cuts, 'Cut mismatch')
    levels = value(r'^const PB_LEVELS: \[Level; 3\] = \[([^\]]+)\];', params)
    rows = [parse_numbers(x) for x in re.findall(r'level_f\(([^)]+)\)', levels)]
    need([(r[0], r[1], r[2], r[3]) for r in rows] ==
         [(23, 0, 480, 31), (22, 0, 256, 22), (21, 0, 256, 17)], 'Wrong opening levels')
    # Each covered parent needs two children. Already covered children cost no sibling hash.
    # Summing telescopes to 2 + sum(interior occupied counts) - occupied leaves.
    # The maxima of the interior counts are attained by evenly spread distinct queries.
    # A duplicate saves one leaf (>=240 B) and can add at most one 28 B sibling.
    batches = []
    for row, recovered in zip(rows, [48, 0, 16], strict=True):
        height, _, width, queries = row[:4]
        siblings = 2 + sum(min(2**i, queries) for i in range(1, height)) - queries
        batches.append((width - recovered) * queries + siblings * 28)
    need(sum(batches) == payload and batches == [29044, 16384, 12116], 'Payload bound')
    sizes = tuple(front + payload - c for c in cuts)
    need(sizes == (70884, 68756, 68616, 68476, 68336, 68196) and max(sizes) < 73224,
         'Output size bound')
    caps = sorted(s - front for s in sizes)
    for used in range(payload + 2):
        selected = next((payload - c for c in reversed(cuts) if payload - c >= used), None)
        need(selected == next((cap for cap in caps if cap >= used), None), used)
    print(f'Opening batches {batches}, front {front}, final byte counts {sizes}.')


if __name__ == '__main__':
    main()
