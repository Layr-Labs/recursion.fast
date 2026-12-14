"""Fit the three CompactB opening thresholds at the ten certified lengths.

Run with python3 -B tools/opening_policy.py to check the deployed Rust and
assembly tables. Pass --print to inspect the fit without checking binaries.
"""
from bisect import bisect_left
from functools import lru_cache
from pathlib import Path
import argparse
import ast
import re

import expect61 as occ

ROOT = Path(__file__).resolve().parents[1]
RUST = ROOT / 'prover/crates/r3core/src/open6.rs'


def fit(lengths, price):
    """Minimize bytes + price * millions of trials, counting rejected draws."""
    cap = lengths[-1]
    levels = [[(n, p) for n, p in level if p > 1e-7] for level in occ.LEVELS]

    @lru_cache(None)
    def solve(i, rem):
        # For acceptance mass m the expected cost is
        # (one draw + sum of probability * continuation cost) / m.
        # Sizes are sorted, so stop when extending the prefix cannot help.
        cost = price * occ.PAIRED[i] / 1e6
        mass = bound = 0
        for n, p in levels[i]:
            if n > rem:
                break
            if i == 2:
                value = lengths[bisect_left(lengths, cap - rem + n)]
            else:
                value = solve(i + 1, rem - n)[0]
            if value == float('inf') or (mass and value > cost / mass):
                break
            cost += p * value
            mass += p
            bound = n
        return (cost / mass, bound) if mass else (float('inf'), 0)

    states = {cap}
    runs = []
    for i, level in enumerate(levels):
        after = set()
        table = []
        for rem in sorted(states):
            target = solve(i, rem)[1]
            assert target
            if not table or target != table[-1][1]:
                table.append((rem, target))
            after.update(rem - n for n, _ in level if n <= target)
        runs.append(table)
        states = after
    # Preserve the binary search table sizes of the three hand-tuned tiers.
    # Extra records above the payload cap can never be selected.
    for table, count in zip(runs, (1, 25, 49)):
        assert len(table) <= count
        for k in range(count - len(table)):
            table.append((cap + 1 + k, table[-1][1]))
    return runs


def check(runs):
    rust = RUST.read_text()
    t0 = runs[0][0][1]
    assert f'return ({t0:_}, 256)' in rust
    for i in (1, 2):
        body = rust.split(f'const L{i}:')[1].split('= &[')[1].split('];')[0]
        assert ast.literal_eval('[' + body + ']') == runs[i]
    for tier in ('v2', 'v4p', 'v4'):
        asm = (ROOT / f'prover/prover-{tier}.s').read_text()
        assert asm.count(f'movl\t${t0},') == 2
        for table in runs[1:]:
            mid = table[len(table)//2][0]
            assert asm.count(f'cmpq\t${mid},') == 2
            rows = ', '.join(str(x) for row in table for x in row)
            assert asm.count('\t.quad\t' + rows + '\n') == 1
    print('Rust and all three assembly tiers agree.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--print', action='store_true', dest='show')
    args = ap.parse_args()
    occ.LEVELS[0] = occ.geometry(23, 35, 228)
    policy = occ.policy(ROOT)
    runs = fit(policy[0], 22)
    if args.show:
        print(runs)
    else:
        check(runs)
        # Evaluate with the full distributions, including the tails omitted during fitting.
        occ.evaluate('CompactB', policy)
