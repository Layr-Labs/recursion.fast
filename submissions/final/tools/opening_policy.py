"""Fit and audit a risk-sensitive opening policy for the shortest C44 wire.

Run python3 -B tools/opening_policy.py from submissions/final.
Pass --print to inspect the fit before rebuilding the three assemblies.
"""
import argparse
import ast
from bisect import bisect_left, bisect_right
from collections import defaultdict
from functools import lru_cache
from math import expm1, fsum, isclose, log1p
from pathlib import Path
import re
import struct

import expect61 as occ

ROOT = Path(__file__).resolve().parents[1]
RUST = ROOT / 'prover/crates/r3core/src/open6.rs'
FRONT = 14767
LEVELS = [occ.geometry(23, 35, 228), *occ.LEVELS[1:]]
LIMITS = (12, 84, 250)
RATE = 0.01  # per million nonce trials


def lengths():
    lean = (ROOT / 'lean/CompactBVerify.lean').read_text()
    cap = int(re.search(r'def payloadBytes : Nat := (\d+)', lean)[1])
    cuts = ast.literal_eval(re.search(r'def cutsBC : List Nat := (\[[^\]]+\])', lean)[1])
    return sorted(cap - cut for cut in cuts)


def fit(cap, rate):
    """Optimize E[exp(rate * trials / 1e6)]. At rate zero minimize E[trials]."""
    # Use the same support cutoff in all three backward passes. The forward
    # pass below includes the small probabilities dropped from the fit.
    levels = [[(n, p) for n, p in level if p > 1e-8] for level in LEVELS]

    @lru_cache(None)
    def cost(i, rem):
        # A nonce passes PoW with probability 1/d. If the acceptance set
        # has conditional mass m, its waiting time is geometric(m/d).
        # Summing the series gives sum(p * next) / (m - d*(1-exp(-t))).
        # A nonpositive denominator means an infinite moment.
        d = occ.PAIRED[i]
        total = d / 1e6 if rate == 0 else 0.0
        denom = d * expm1(-rate / 1e6)
        threshold = 0
        for n, p in levels[i]:
            if n > rem:
                break
            nxt = int(rate > 0) if i == 2 else cost(i + 1, rem - n)[0]
            if nxt == float('inf') or (denom > 0 and nxt > total / denom):
                break
            total += p * nxt
            denom += p
            threshold = n
        return (total / denom, threshold) if denom > 0 else (float('inf'), 0)

    first = cost(0, cap)[1]
    runs = []
    for n, _ in reversed(levels[0]):
        if n <= first:
            remaining = cap - n
            target = cost(1, remaining)[1]
            assert target
            if not runs or target != runs[-1][1]:
                runs.append((remaining, target))
    assert runs and runs[0][0] == cap - first
    return first, runs


def budget(fit_result, sizes, i, rem):
    first, runs = fit_result
    left = max(0, rem - (sizes[-1] - sizes[0]))
    floor = min(key - target for key, target in runs)
    if i == 0:
        return first, LIMITS[0]
    if i == 1:
        k = bisect_right(runs, (left, float('inf')))
        if not k:
            return max(0, rem - floor), 4096
        return runs[k - 1][1], LIMITS[1]
    if left < floor:
        return rem, 1000000
    return left, LIMITS[2]


def evaluate(result, sizes):
    """Finite hit budgets. On exhaustion take the smallest of all seen hits."""
    states = {sizes[-1]: 1.0}
    work = []
    for i, dist in enumerate(LEVELS):
        nxt = defaultdict(float)
        expected = 0.0
        for rem, mass in states.items():
            target, tries = budget(result, sizes, i, rem)
            ok = fsum(p for n, p in dist if n <= target)
            assert 0 <= ok <= 1 + 1e-12
            ok = min(ok, 1.0)
            # Stable even for a nearly impossible threshold.
            win = 1.0 if ok == 1 else -expm1(tries * log1p(-ok))
            count = win / ok if ok else tries
            expected += mass * count * occ.PAIRED[i] / 1e6
            # The least of K rejected draws is n with probability
            # Pr[X >= n]^K - Pr[X > n]^K for n above the threshold.
            tail = 0.0
            for n, p in reversed(dist):
                if n <= target:
                    prob = p * count
                else:
                    prob = (tail + p)**tries - tail**tries
                    tail += p
                if prob:
                    nxt[rem - n] += mass * prob
        states = nxt
        work.append(expected)
        assert isclose(fsum(states.values()), 1.0, abs_tol=1e-10)
    hist = defaultdict(float)
    for rem, mass in states.items():
        if rem >= 0:
            size = FRONT + sizes[bisect_left(sizes, sizes[-1] - rem)]
            hist[size] += mass
    fail = fsum(m for r, m in states.items() if r < 0)
    print('Query trials in millions', *(round(x, 4) for x in work))
    print('Mean query trials %.4f M, mean proof %.3f B, shortest %.5f%%' %
          (sum(work), fsum(n*p for n,p in hist.items()) / fsum(hist.values()),
           hist[FRONT + sizes[0]] * 100))
    print('Overflow mass in floating-point model', fail, '(tails truncated)')


def check(result, sizes):
    first, runs = result
    floor = min(key - target for key, target in runs)
    rust = RUST.read_text().split('fn compact_level_budget(')[1].split('if fs6::params::B_DRAWS')[0]
    assert f'const SLACK: usize = {sizes[-1] - sizes[0]};' in rust
    assert f'const LAST_MIN: usize = {floor:_};' in rust
    assert f'0 => return ({first:_}, {LIMITS[0]})' in rust
    assert f'return (L1[k - 1].1, {LIMITS[1]})' in rust
    assert f'return (left, {LIMITS[2]})' in rust
    table = rust.split('const L1:')[1].split('= &[')[1].split('];')[0]
    assert ast.literal_eval('[' + table + ']') == runs
    for left in range(runs[0][0], sizes[0] + 1):
        target, tries = budget(result, sizes, 1, left + sizes[-1] - sizes[0])
        assert left - target >= floor and tries == LIMITS[1]
    expected = b''.join(struct.pack('<QQ', *row) for row in runs)
    for tier in ('v2', 'v4p', 'v4'):
        asm = (ROOT / f'prover/prover-{tier}.s').read_text()
        assert f'${first},' in asm
        # GNU-as serialization emitted by the pinned Rust build.
        literals = re.finditer(r'^\s*\.asciz\s+("[^"]*")$', asm, re.M)
        assert any(ast.literal_eval('b' + m[1]) + b'\0' == expected
                   for m in literals if len(expected) <= len(m[1]) <= 4*len(expected)), tier
    print('Rust parameters, reserve invariant, assembly L0 and L1 tables checked.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--print', action='store_true', dest='show')
    args = parser.parse_args()
    sizes = lengths()
    policy = fit(sizes[0], RATE)
    if args.show:
        print(policy)
    else:
        check(policy, sizes)
    evaluate(policy, sizes)
