"""Compare P17 wire_diet_table with ShortFrontBDef and expand a public front.

The optional Rust log is the output of the ignored wire_diet_table printer.
The old short_front_dump printer uses a different historical reference.
No Rust or Lean code runs here. This checks layout, not proof semantics.
"""
from pathlib import Path
from hashlib import sha256
import argparse
import re

from inspect_openings import check, le, parse
from opening_law import FRONT

MAIN = 1226
DATA_END = 11544


def pairs(s):
    return [(int(a), int(b)) for a, b in re.findall(r'\((\d+),\s*(\d+)\)', s)]


def specification(lean: Path, rust=()):
    text = lean.read_text()
    spec = pairs(text.split('def frontSpec : Array (Nat × Nat) := #[',1)[1].split(']',1)[0])
    check(len(spec) == 374, 'frontSpec count')
    for name, value in [('logicalFrontB',13272), ('shortFrontBytes',FRONT),
                        ('denseWordsB',1659), ('wireDataEndB',DATA_END),
                        ('wireMainNonceBitsB',MAIN), ('wirePadBitsB',6)]:
        check(f'abbrev {name} : Nat := {value}\n' in text, name)
    for log in rust:
        marker = 'runs_len 374 n_data 1442 bits 1274 wire_len 11698\n'
        dumped = log.read_text().split(marker,1)[1]
        table = '\n'.join(x for x in dumped.splitlines() if x.lstrip().startswith('('))
        check(pairs(table) == spec, f'Rust table disagrees in {log}')
    return spec


def expand(raw, spec):
    check(len(raw) == FRONT and raw[0] == 0x53 and raw[7] == 3, 'wire header')
    data = [raw[i:i+8] for i in range(8, DATA_END, 8)]
    main = le(raw[DATA_END:])
    check(main >> MAIN == 0, 'nonzero padding')
    bits = main | (le(raw[1:7]) << MAIN)
    n = k = 0
    words = []
    for tag, v in spec:
        if tag == 0:
            words.extend(data[n:n+v])
            n += v
        elif tag == 1:
            words.extend([bytes(8)]*v)
        elif tag == 2:
            check(v < n, 'forward data reference')
            words.append(data[v])
        elif tag == 3:
            check(0 < v < 64 and not k < MAIN < k+v, 'nonce split')
            words.append(((bits >> k) % (1 << v)).to_bytes(8,'little'))
            k += v
        else:
            check(tag == 4, 'unknown field')
            words.append(v.to_bytes(8,'little'))
    check(n == 1442 and k == 1274 and len(words) == 1659, 'expanded shape')
    return words


def pack(words, spec):
    out = bytearray([0x53,0,0,0,0,0,0,3])
    used = n = bits = 0
    for tag, arg in spec:
        count = arg if tag in (0,1) else 1
        span = b''.join(words[used:used+count])
        if tag == 0:
            out.extend(span)
        elif tag == 1:
            check(span == bytes(8*arg), 'zero words')
        elif tag == 2:
            check(span == out[8+arg*8:16+arg*8], 'copy word')
        elif tag == 3:
            check(le(span).bit_length() <= arg, 'nonce too long')
            bits += le(span) << n
            n += arg
        else:
            check(tag == 4 and le(span) == arg, 'constant word')
        used += count
    check(used == len(words) and n == MAIN+48, 'word or bit count')
    out.extend((bits % (1 << MAIN)).to_bytes(FRONT-DATA_END,'little'))
    out[1:7] = (bits >> MAIN).to_bytes(6,'little')
    return bytes(out)


def check_draws(trace, words, spec):
    """Read each 30-bit search nonce and recover the 69 ordered leaf positions.

    The stored transcript contains the selected draw for each tree. It does
    not contain a log of the rejected candidates. This check assumes the
    supplied answers and does not need the private oracle.
    """
    from opening_law import TREES
    nonces = []
    cursor = 0
    for tag, v in spec:
        if tag == 3 and v == 30:
            nonces.append(words[cursor])
        cursor += v if tag in (0,1) else 1
    check(len(nonces) == len(TREES), 'nonce count')
    for tree, (count, _, widths, limit) in enumerate(TREES):
        h = len(widths)
        mask = (1 << h)-1
        per = 128//h
        leaf = next(i for i, (q, _) in enumerate(trace)
                    if len(q) == (365 if tree else 349)
                    and q[-5] == 0xe4 and le(q[-4:]) >> 29 == tree)
        # Trees 0 and 1 have one additional state-only transcript step.
        start = leaf - (count+per-1)//per - int(tree != 2)
        q, a = trace[start]
        check(len(q) == (40 if tree == 2 else 72) and q[-8:] == nonces[tree],
              'search record')
        check(le(a[16:24]) < limit, 'proof-of-work threshold')
        positions = []
        for j in range(start,leaf):
            q, a = trace[j]
            if j != start:
                check(q == trace[j-1][1], 'draw chain')
            v = le(a[:16])
            positions.extend((v >> (i*h)) & mask for i in range(per))
        expected = [(tree << 29)+(1 << h)+p for p in positions[:count]]
        check([le(q[-4:]) for q, a in trace[leaf:leaf+count]] == expected,
              'leaf positions')
    return list(map(le,nonces))


def verify(blob, spec):
    proof, trace = parse(blob)
    front = proof[:FRONT]
    words = expand(front,spec)
    check(pack(words,spec) == front, 'round trip')
    check_draws(trace,words,spec)
    return sha256(b''.join(words)).hexdigest()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', type=Path,
                        default=Path(__file__).resolve().parents[2]/'lean/ShortFrontBDef.lean')
    parser.add_argument('--rust', action='append', type=Path, default=[])
    parser.add_argument('signed', nargs='*', type=Path)
    args = parser.parse_args()
    layout = specification(args.lean, args.rust)
    print(f'{len(layout)} entries, {len(args.rust)} matching Rust tables')
    for path in args.signed:
        print(path, '13272 logical bytes, SHA-256', verify(path.read_bytes(), layout))
