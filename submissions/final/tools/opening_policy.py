"""Choose and audit the three compact-opening budgets.

Run with python3 -B tools/opening_policy.py after building the three assemblies.
Use --print to inspect the decision tables without checking the installed files.
"""
import argparse
import ast
import re
import struct
from bisect import bisect_left, bisect_right
from collections import defaultdict
from functools import lru_cache
from math import exp, expm1, fsum, inf
from pathlib import Path

import occupancy as occ

ROOT = Path(__file__).resolve().parents[1]
RUST = ROOT / 'prover/crates/r3core/src/open6.rs'
PRICE = 64.0  # bytes per million nonce trials
RATE = 0.0100  # per million trials, applied to work plus equivalent bytes


def fit(lengths, price=PRICE, rate=RATE):
    """Exponential loss on total trials and final padded length.

    At rate zero use its linear limit. Subtracting the cap from the length
    in both versions keeps the intermediate numbers small.
    """
    cap = lengths[-1]
    levels = [[(n, p) for n, p in level if p > 1e-8] for level in occ.LEVELS]
    # Fit inside the allowed length set. More expensive encodings do not
    # enter the recursion, even as an alternative on a difficult draw.
    loss = [n - cap for n in lengths]
    wire = [exp(rate * x / price) if rate else x for x in loss]

    @lru_cache(None)
    def solve(i, rem):
        # A draw gives a passing nonce with probability 1 / d. Summing
        # the geometric series for a prefix with total conditional mass m
        # gives sum(p * next) / (m + d * (exp(-rate / 1e6) - 1)).
        # Infinite continuation costs are never selected.
        d = occ.PAIRED[i]
        numerator = 0.0 if rate else price * d / 1e6
        denom = d * expm1(-rate / 1e6)
        bound = 0
        for n, p in levels[i]:
            if n > rem:
                break
            if i == 2:
                nxt = wire[bisect_left(lengths, cap - rem + n)]
            else:
                nxt = solve(i + 1, rem - n)[0]
            if nxt == inf or (denom > 0 and nxt > numerator / denom):
                break
            numerator += p * nxt
            denom += p
            bound = n
        return (numerator / denom, bound) if denom > 0 else (inf, 0)

    runs = []
    states = {cap}
    for i, level in enumerate(levels):
        table = []
        after = set()
        for rem in sorted(states):
            target = solve(i, rem)[1]
            assert target
            if not table or target != table[-1][1]:
                table.append((rem, target))
            if i < 2:
                after.update(rem - n for n, _ in level if n <= target)
        runs.append(table)
        states = after
    return runs


def wire_lengths(tables, count=9):
    """Best padded sizes for a fixed search, under the same risk-sensitive loss.

    Weight each path by the exponential moment of its search time. For
    each level the denominator below is the same geometric sum as in fit.
    A padding interval has only one useful length, its largest occupied
    size. Minimize over consecutive intervals with dynamic programming.
    The uncut decoder length is separate from these nine search lengths.
    """
    cap = occ.CAPACITY - occ.RESERVE
    states = {cap: 1.0}
    for table, level, price in zip(tables, occ.LEVELS, occ.PAIRED):
        after = defaultdict(float)
        for r, weight in states.items():
            j = bisect_right(table, (r, inf))
            target = min(r, table[j-1][1]) if j else r
            accepted = level[:bisect_right(level, (target, inf))]
            denom = fsum(p for n, p in accepted) + expm1(-RATE / 1e6)*price
            assert denom > 0
            for n, p in accepted:
                after[r-n] += weight*p/denom
        states = after

    # Discard only negligible tails during quantization, as in table fitting.
    assert fsum(w for w in states.values() if w <= 1e-12) < 1e-8
    occupied = sorted((cap-r, w) for r, w in states.items() if w > 1e-12)
    assert occupied[-1][0] == cap
    prefix = [0.]
    for n, w in occupied:
        prefix.append(prefix[-1] + w)
    dp = [(0., [])] + [(inf, [])]*len(occupied)
    for k in range(1, count+1):
        updated = [(inf, [])]*k
        for j in range(k, len(occupied)+1):
            size = occupied[j-1][0]
            loss = exp((size-cap)*RATE/PRICE)
            value, i = min((dp[i][0] + (prefix[j]-prefix[i])*loss, i)
                           for i in range(k-1, j))
            updated.append((value, dp[i][1]+[size]))
        dp = updated
    return dp[-1][1]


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
    assert tables[0] == [(58460, 25386)]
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
    assert wire_lengths(runs) == occ.SEARCH
    if args.write_rust:
        write_rust(runs)
    elif args.show:
        print(runs)
    else:
        check(runs)
        # Include the full distribution tails in the forward pass.
        occ.evaluate('Four compact words and 73,224-byte ceiling', occ.policy(ROOT))
