"""Choose and audit the three compact-opening budgets.

Run with python3 -B tools/opening_policy.py after building the three assemblies.
Use --print to inspect the decision tables without checking the installed files.
Use --fit-cuts to reproduce the ten decoder lengths before fitting the tables.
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
# 0: the search may use every decoder length, the full form included, at its plain byte cost.
TOP_PRICE = 0


def solver(lengths, price, rate):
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

    return solve, levels


def fit(lengths, price=PRICE, rate=RATE):
    cap = lengths[-1]
    solve, levels = solver(lengths, price, rate)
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


def fit_cuts():
    """Exchange one cut at a time, refitting the sequential search at every move."""
    cap = occ.TARGET - occ.FRONT

    @lru_cache(None)
    def loss(cuts):
        lengths = [cap - d for d in reversed(cuts)]
        solve, _ = solver(lengths, PRICE, RATE)
        return solve(0, cap)[0]

    # Each sibling takes 228 bits. Rounding at the three level boundaries
    # gives two adjacent byte counts for each total without duplicate rows.
    grid = [(57*k+1)//2 for k in range(1, 47)]
    cuts = (0, *grid[2:27:3])
    for choices in (grid, grid + [d+1 for d in grid]):
        while True:
            moves = (tuple(sorted((set(cuts) - {old}) | {d}))
                     for old in cuts[1:] for d in choices if d not in cuts)
            best = min(moves, key=loss)
            if loss(best) >= loss(cuts):
                break
            cuts = best
    return list(cuts)


def write_rust(runs):
    """Install the three fitted tables, leaving all protocol constants untouched."""
    assert runs[0] == [(occ.TARGET - occ.FRONT, 25731)]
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
    ap.add_argument('--fit-cuts', action='store_true', help='reproduce and check the decoder cuts')
    ap.add_argument('--print', action='store_true', dest='show')
    ap.add_argument('--write-rust', action='store_true', help='regenerate the thresholds before rebuilding')
    args = ap.parse_args()
    policy = occ.policy(ROOT)
    runs = fit(policy[0])
    if args.fit_cuts:
        cuts = fit_cuts()
        print(cuts)
        assert cuts == occ.CUTS
    elif args.write_rust:
        write_rust(runs)
    elif args.show:
        print(runs)
    else:
        check(runs)
        # Include the full distribution tails in the forward pass.
        occ.evaluate('H19 projected rows, all ten lengths (73,793-byte ceiling)', policy)
