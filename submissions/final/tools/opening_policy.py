"""Choose and audit the three compact-opening budgets.

Run with python3 -B tools/opening_policy.py after building the three assemblies.
Use --print to inspect the decision tables without checking the installed files.
"""
import argparse
import ast
import re
import struct
from bisect import bisect_left
from functools import lru_cache
from math import exp, expm1, inf
from pathlib import Path

import occupancy as occ

ROOT = Path(__file__).resolve().parents[1]
RUST = ROOT / 'prover/crates/r3core/src/open6.rs'
# At 4.918 ms per million trials, 73.1 kB and 5.46 s, a million trials
# have a marginal cost of about 66 bytes. Penalize long tails mildly.
PRICE = 66.0
RATE = 0.005
# A price in the stopping objective. No premium bytes are stored on wire.
# The 570-byte reserve enforces the hard cap. Price every legal byte equally.
# Keep the parameter so the historical PR 359 objective can be recomputed.
TOP_PRICE = 0


def fit(lengths, price=PRICE, rate=RATE):
    """Exponential loss on total trials and final padded length.

    At rate zero use its linear limit. Subtracting the cap from the length
    in both versions keeps the intermediate numbers small.
    """
    cap = lengths[-1]
    levels = [[(n, p) for n, p in level if p > 1e-8] for level in occ.LEVELS]
    premium = TOP_PRICE if cap + occ.FRONT == occ.TARGET else 0
    losses = [l - cap + (premium if l == cap else 0) for l in lengths]
    wire = [exp(rate * v / price) if rate else v for v in losses]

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


def write_rust(runs):
    """Install the three fitted tables, leaving all protocol constants untouched."""
    assert runs[0] == [(occ.TARGET - occ.FRONT, 25360)]
    rust = RUST.read_text()
    start = rust.index('fn compact_level_budget')
    for i in (1, 2):
        a = rust.index('\n', rust.index(f'const L{i}:', start)) + 1
        b = rust.index('        ];', a)
        rows = runs[i]
        block = ''.join('            ' + ', '.join(map(str, rows[j:j+6])) + ',\n'
                        for j in range(0, len(rows), 6))
        rust = rust[:a] + block + rust[b:]
    updated, count = re.subn(r'return \(\d+_\d+, 256\)', f'return ({runs[0][0][1]:_}, 256)', rust)
    assert count == 1
    RUST.write_text(updated)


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


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--print', action='store_true', dest='show')
    ap.add_argument('--write-rust', action='store_true', help='regenerate the thresholds before rebuilding')
    args = ap.parse_args()
    policy = occ.policy(ROOT)
    runs = fit(policy[0])
    if args.write_rust:
        write_rust(runs)
    elif args.show:
        print(runs)
    else:
        check(runs)
        # Include the full distribution tails in the forward pass.
        occ.evaluate('H19 projected rows, 73,223-byte ceiling', policy)
