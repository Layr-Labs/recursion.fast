"""Stopping policy for 236-byte first-level rows on l48 (tightA) with a hard length limit (G2).

G2 sends lanes 29, 31 and 33 of each distinct first-level row as 4-byte GF(2^32) coordinates (soispoke's 842ef3f1
on C41's 248-byte row), so a row costs 236 bytes. Uses the l58 occupancy and stopping model of expect61.py with the
l48 (91867a02) WHIR grind thresholds (`fs6::params::PB_POW_FOLDG`). The payload ceiling is chosen so that every
admissible final length is at most LIMIT bytes (front 14,767 + ceiling <= LIMIT); among those ceilings the refit
keeps the one with the smallest expected time-weighted product, as expect61.refit does. Ten admissible lengths
(not thirteen): with the subfield descent the extractor's selector over thirteen sizes exceeds the 2^20 program cap.

  python3 -B tools/expect236.py            # evaluate the deployed tables
  python3 -B tools/expect236.py --fit      # regenerate the tables (prints them) for --limit
  python3 -B tools/expect236.py --check    # assert the deployed tables equal the refit
All draws are independent. Work counts through the winning nonce, neglecting parallel overshoot and rare
search exhaustion.
"""
import argparse
import re
from pathlib import Path

import expect61 as occ
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from expect61 import PAIRED  # noqa: F401  (rebound in setup)

ROOT = Path(__file__).resolve().parents[1]
FRONT = 14767
# l48 tightA thresholds (`PB_POW_FOLDG`): query, fold (6, 4, 5 rounds) and batch.
QUERY = (1_674_810_268_376, 11_782_800_016_605, 31_908_386_740_755)
FOLD = (4_503_599_627_370_496, 4_504_856_562_795_383, 4_961_850_926_681_788)
BATCH = 1_356_948_387_095_070
SEARCH_MS = 4.902117   # per million trials (rf-l66 calibration)
T_MS = 6318.170923     # 91867a02 official P_total
B_MEAN = 74047.18      # 91867a02's published policy mean


# expect61.refit with a parameter for the number of admissible lengths (G2: 10, the extractor program cap).
def refit(root, *, caps=range(59670, 60580, 28), trial_price=None, n_lengths=13):
    """Refit l58's local product objective at C34 row costs. Only the fitting pass prunes small cells."""
    price = 74375 / (6.71 * 196.7 * 1e6)
    if trial_price is not None:
        price = trial_price
    data = [[(s, p) for s, p in d if p > 1e-7] for d in occ.LEVELS]

    def stopping(lengths):
        cap = lengths[-1]

        @lru_cache(None)
        def solve(i, used):
            cost = price * occ.PAIRED[i]
            mass = 0.
            bound = 0
            for n, p in data[i]:
                if used + n > cap:
                    break
                if i == 2:
                    value = lengths[bisect_left(lengths, used + n)]
                else:
                    value = solve(i + 1, used + n)[0]
                if value == float('inf') or (mass and value > cost / mass):
                    break
                cost += p * value
                mass += p
                bound = n
            return (cost / mass, bound) if mass else (float('inf'), 0)

        states = {0: 1.}
        runs = []
        for i in range(3):
            updated = Counter()
            targets = {}
            for used, weight in states.items():
                target = solve(i, used)[1]
                targets[cap - used] = target
                accepted = [(n, p) for n, p in data[i] if n <= target]
                mass = sum(p for n, p in accepted)
                assert mass > 0
                for n, p in accepted:
                    updated[used + n] += weight * p / mass
            states = updated
            runs.append([])
            for r, t in sorted(targets.items()):
                if not runs[i] or runs[i][-1][1] != t:
                    runs[i].append((r, t))
        return solve(0, 0)[0], states, runs

    def endpoints(states):
        last = max(states)
        sizes = sorted(x for x in states if states[x] > 1e-8 or x == last)
        tail = {}
        mass = 0
        for x in reversed(sizes):
            mass += states[x]
            tail[x] = mass
        cdf = [1 - tail[x] for x in sizes[1:]] + [1]
        best = {x: (x * cdf[i], [x]) for i, x in enumerate(sizes)}
        for j in range(n_lengths - 1):
            best = {
                y: min((best[x][0] + y * (cdf[k] - cdf[i]), best[x][1] + [y])
                       for i, x in enumerate(sizes[:k]) if x in best)
                for k, y in enumerate(sizes) if k > j
            }
        return best[last][1]

    winner = None
    for cap in caps:
        start = (770, 656, 570, 513, 456, 342, 228, 171, 114, 85, 57, 28, 0) if n_lengths == 13 else \
            (648, 534, 449, 363, 306, 249, 192, 107, 50, 0)
        assert len(start) == n_lengths
        lengths = [cap - x for x in start]
        for _ in range(5):
            other = endpoints(stopping(lengths)[1])
            if other == lengths:
                break
            lengths = other
        cost, _, runs = stopping(lengths)
        if winner is None or winner[0] > cost:
            winner = cost, lengths, runs
    _, lengths, runs = winner
    if root is None:
        return lengths, runs
    rust = (root / 'prover/crates/r3core/src/open6.rs').read_text()
    assert lengths == occ.policy(root)[0]
    assert f'return ({runs[0][0][1]:_}, 256)' in rust
    for i in (1, 2):
        body = rust.split(f'const L{i}:')[1].split('= &[')[1].split('];')[0]
        assert runs[i] == [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', body)]
    print('Verified payload endpoints', lengths, 'runs', *map(len, runs))



def setup():
    occ.LEVELS = [occ.geometry(23, 35, 236), occ.geometry(22, 24, 256), occ.geometry(21, 17, 496)]
    occ.PAIRED = [2**64 / t for t in QUERY]
    occ.EXTRA = [2**64 / t for t, n in zip((*FOLD, BATCH), (6, 4, 5, 1)) for _ in range(n)] + [1] * 3


def tables_text(lengths, runs):
    cap = lengths[-1]
    cuts = [cap - x for x in reversed(lengths)]
    def fmt(rs):
        items = ['(%d, %d)' % r for r in rs]
        return '\n'.join('            ' + ', '.join(items[k:k + 6]) + ',' for k in range(0, len(items), 6))
    return cap, cuts, runs[0][0][1], fmt(runs[1]), fmt(runs[2])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--fit', action='store_true')
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--limit', type=int, default=73361)
    ap.add_argument('--span', type=int, default=420)
    ap.add_argument('--lengths', type=int, default=10)
    a = ap.parse_args()
    setup()
    price = B_MEAN * SEARCH_MS / (T_MS * 1e6)
    top = a.limit - FRONT
    if a.fit or a.check:
        lengths, runs = refit(None, caps=range(top - a.span, top + 1, 28), trial_price=price, n_lengths=a.lengths)
        if lengths[-1] > top:
            raise SystemExit('ceiling above the limit')
        cap, cuts, first, l1, l2 = tables_text(lengths, runs)
        if a.check:
            assert lengths == occ.policy(ROOT)[0], (lengths, occ.policy(ROOT)[0])
            rust = (ROOT / 'prover/crates/r3core/src/open6.rs').read_text()
            assert f'return ({first:_}, 256)' in rust
            for i in (1, 2):
                body = rust.split(f'const L{i}:')[1].split('= &[')[1].split('];')[0]
                assert runs[i] == [(int(x), int(y)) for x, y in re.findall(r'\((\d+), (\d+)\)', body)]
            print('Verified payload endpoints', lengths, 'runs', *map(len, runs))
        else:
            print('payloadBytes', cap, 'max length', FRONT + cap)
            print('cutsBC', cuts)
            print('first', first)
            print('L1:\n' + l1)
            print('L2:\n' + l2)
            return
    size, trials, variance, cov = occ.evaluate('236-B rows', occ.policy(ROOT))
    lengths = occ.policy(ROOT)[0]
    print('lengths', FRONT + lengths[0], '..', FRONT + lengths[-1], 'E trials M %.4f' % trials,
          'extra vs l48 (16.945 M) %.3f M = %.1f ms EPYC' % (trials - 16.945, (trials - 16.945) * SEARCH_MS))


if __name__ == '__main__':
    main()
