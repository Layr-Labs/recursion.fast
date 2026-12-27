"""Reproduce the l22 cap and policy from two sim2 samples (see NOTES.md)."""
import bisect
import itertools
import random
import sys
from collections import Counter

from tables import build, policy_eval
from whir import whirOK

MI = 1 << 20
TRIES = (256, 4096, 1_000_000)
COST = (2 * MI, 4 * MI, MI)
CAP = 65112
LEVELS = [
    (17, 6, 6, 1064880, [(33, 24332, 1064859 + j) for j in range(6)]),
    (13, 9, 4, 195268, [(11, 5500, 195260 + j) for j in range(4)]),
    (8, 13, 5, 25457, [(14, 7443, 25452 + j) for j in range(5)]),
]


def load(path):
    levels = [Counter() for _ in LEVELS]
    with open(path) as stream:
        for line in stream:
            i, u, s = map(int, line.split())
            if i >= len(levels):
                break
            levels[i][u, s] += 1
    return levels


def sizes(levels, first=392):
    result = []
    for counts, width in zip(levels, [first, 256, 496]):
        hist = Counter()
        for (u, s), count in counts.items():
            hist[u * width + (228 * s + 7) // 8] += count
        n = sum(hist.values())
        xs = sorted(hist)
        ps = [hist[x] / n for x in xs]
        result.append((xs, ps, list(itertools.accumulate(ps))))
    return result


def simulate(dists, t0, t1, n=100000):
    rng = random.Random(22)
    fails = total = 0
    for _ in range(n):
        rem = CAP
        for i, (xs, _, cum) in enumerate(dists):
            target = t0 if i == 0 else min(rem, t1(rem)) if i == 1 else rem
            best = CAP + 1
            for _ in range(TRIES[i]):
                total += COST[i]
                x = xs[min(len(xs) - 1, bisect.bisect_left(cum, rng.random()))]
                best = min(best, x)
                if best <= target:
                    break
            rem -= best
        fails += rem < 0
    print(f'{fails}/{n} over cap, average query cost {total / n / MI:.4f} Mi')


def main(fit, val):
    assert whirOK(LEVELS, [36, 24, 17], [10, 10, 11], [20, 19, 21], [21, 22, 20], 227, 19)
    train, test = load(fit), load(val)
    _, old0, _, old1 = build(sizes(train, 400), 65288, (4 * MI, 4 * MI, MI))
    old, _ = policy_eval(sizes(test, 400), 65288, old0, old1, TRIES, (4 * MI, 4 * MI, MI))
    print(f'Base refit on same samples {old / MI:.4f} Mi')
    train, test = sizes(train), sizes(test)
    ranks = []
    for cap in range(64704, 65409, 8):
        _, t0, _, t1 = build(train, cap, COST)
        hashes, pf = policy_eval(train, cap, t0, t1, TRIES, COST)
        if pf == 0:
            delta = (hashes - old) / MI + 1.125
            ranks.append(((7.349 + 0.0066 * delta) * (15974 + cap), cap))
    print('Best fit caps', sorted(ranks)[:5])
    _, t0, runs, t1 = build(train, CAP, COST)
    for tag, d in [('fit', train), ('validation', test)]:
        e, pf = policy_eval(d, CAP, t0, t1, TRIES, COST)
        print(f'{tag} query cost {e / MI:.4f} Mi, estimated failure {pf:.3g}')
    simulate(test, t0, t1)
    print('T0', t0, 'L1', runs)


if __name__ == '__main__':
    main(*sys.argv[1:])
