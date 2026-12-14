"""Choose and audit the three compact-opening budgets.

Run with python3 -B tools/opening_policy.py after building the three assemblies.
Use --print to inspect the decision tables without checking the installed files.
"""
import argparse
import ast
import re
import struct
from bisect import bisect_right
from functools import lru_cache
from itertools import accumulate
from math import inf
from pathlib import Path

import occupancy as occ

ROOT = Path(__file__).resolve().parents[1]
RUST = ROOT / 'prover/crates/r3core/src/open6.rs'
PRICE = 66.5  # approximate local slope B/(P * 196.7) bytes per million trials


def fit(lengths, price=PRICE):
    """Minimize mean padded bytes plus price times mean query work in millions.

    Use the full occupancy support returned by geometry. At the last level
    every outcome in a wire bin has equal value, so visit whole bins using
    their cumulative probabilities. Earlier levels price each continuation
    by its optimized expected loss. No additional penalty for long wires.
    """
    cap = lengths[-1]
    sizes, probs = zip(*occ.LEVELS[2])
    cumulative = [0., *accumulate(probs)]

    @lru_cache(None)
    def solve(i, rem):
        work = price * occ.PAIRED[i] / 1e6
        if i == 2:
            total = work
            best, threshold = inf, 0
            prev = 0
            for wire in lengths:
                end = bisect_right(sizes, rem - (cap - wire))
                if end == prev:
                    continue
                total += (wire - cap) * (cumulative[end] - cumulative[prev])
                cost = total / cumulative[end]
                if cost < best:
                    best, threshold = cost, sizes[end-1]
                prev = end
            return best, threshold

        # Prefix cost = (cost of one PoW hit + accepted future costs)
        # divided by the hit's probability of fitting the prefix.
        total, mass = work, 0.
        best, threshold = inf, 0
        for n, p in occ.LEVELS[i]:
            if n > rem:
                break
            future = solve(i+1, rem-n)[0]
            if future >= best:
                break
            total += p * future
            mass += p
            best, threshold = total / mass, n
        return best, threshold

    tables = []
    states = {cap}
    for i, level in enumerate(occ.LEVELS):
        table = []
        after = set()
        for rem in sorted(states):
            target = solve(i, rem)[1]
            assert 0 < target <= rem
            if not table or target != table[-1][1]:
                table.append((rem, target))
            if i < 2:
                after.update(rem - n for n, _ in level if n <= target)
        tables.append(table)
        states = after
    return tables


def check(runs):
    rust = RUST.read_text()
    first = runs[0][0][1]
    assert f'return ({first:_}, 256)' in rust
    for i in (1, 2):
        body = rust.split(f'const L{i}:')[1].split('= &[')[1].split('];')[0]
        assert ast.literal_eval('[' + body + ']') == runs[i]
    for tier in ('v2', 'v4p', 'v4'):
        asm = (ROOT / f'prover/prover-{tier}.s').read_text()
        assert f'movl\t${first},' in asm
        for table in runs[1:]:
            expected = b''.join(struct.pack('<QQ', *row) for row in table)
            literals = re.finditer(r'^\s*\.(ascii|asciz)\s+(".*")$', asm, re.M)
            assert any(ast.literal_eval('b' + m[2]) + (b'\0' if m[1] == 'asciz' else b'') == expected
                       for m in literals if len(expected) <= len(m[2]) <= 4*len(expected)), tier
    print('Rust and the three assembly tiers match the fitted tables.')


def write_rust(tables):
    """Replace only H19's active residual tables, before regenerating assembly."""
    assert tables[0] == [(58859, 25643)]
    s = RUST.read_text()
    assert f'return ({tables[0][0][1]:_}, 256)' in s
    for i in (1, 2):
        field = s.index(f'const L{i}:', s.index('fn compact_level_budget'))
        a = s.index('\n', field) + 1
        b = s.index('        ];', a)
        rows = tables[i]
        block = ''.join('            ' + ', '.join(map(str, rows[j:j+6])) + ',\n'
                        for j in range(0, len(rows), 6))
        s = s[:a] + block + s[b:]
    RUST.write_text(s)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--print', action='store_true', dest='show')
    ap.add_argument('--write-rust', action='store_true')
    args = ap.parse_args()
    runs = fit(occ.SEARCH)
    if args.write_rust:
        write_rust(runs)
    elif args.show:
        print(runs)
    else:
        check(runs)
        # Include the full distribution tails in the forward pass.
        occ.evaluate('Four compact words and mean-cost fit', occ.policy(ROOT))
