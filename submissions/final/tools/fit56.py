"""Reproduce l56's fit with two sim2 samples. See NOTES.md for the commands.

All lengths in this program exclude the 14,752-byte front. The model charges
the expected number of nonce trials for each fresh set of positions. It
assumes independent draws and ignores the finite retry limits.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import lru_cache
from pathlib import Path
import re
import sys

TRIALS = [2**64 / t for t in (1660198132846, 11607141741667, 30634053343870)]
PRICE = 77 / (6.77 * 244000)
SEED_CUTS = [0, 16, 44, 73, 101, 130, 158, 187, 244, 301, 386, 472, 614]


def distribution(path):
    counts = [Counter() for _ in range(3)]
    with open(path) as stream:
        for line in stream:
            level, rows, labels = map(int, line.split())
            size = rows * (344, 256, 496)[level] + (228 * labels + 7) // 8
            counts[level][size] += 1
    assert all(c for c in counts)
    return [sorted((y, n / sum(c.values())) for y, n in c.items()) for c in counts]


def evaluate(data, lengths, fixed=None):
    """Price continuing vs taking the next batch. Return the induced distribution too."""
    cap = lengths[-1]

    @lru_cache(None)
    def solve(i, used):
        limit = cap - used
        if fixed:
            runs = fixed[i]
            k = bisect_right(runs, (limit, 10**9))
            if k:
                limit = min(limit, runs[k - 1][1])
        trials = TRIALS[i]
        cost, mass, threshold = PRICE * trials, 0, 0
        for y, probability in data[i]:
            if y > limit:
                break
            if i == 2:
                value, later = lengths[bisect_left(lengths, used + y)], 0
            else:
                value, later, _ = solve(i + 1, used + y)
            if value == float('inf') or (not fixed and mass and value > cost / mass):
                break
            cost += probability * value
            trials += probability * later
            mass += probability
            threshold = y
        if not mass:
            return float('inf'), 0, 0
        return cost / mass, trials / mass, threshold

    cost, trials, _ = solve(0, 0)
    states = {0: 1.0}
    policy = []
    for i in range(3):
        updated = Counter()
        runs = {}
        for used, mass in states.items():
            threshold = solve(i, used)[2]
            runs[cap - used] = threshold
            accepted = [(y, p) for y, p in data[i] if y <= threshold]
            denom = sum(p for _, p in accepted)
            assert denom > 0
            for y, p in accepted:
                updated[used + y] += mass * p / denom
        policy.append([])
        for remaining, threshold in sorted(runs.items()):
            if not policy[i] or policy[i][-1][1] != threshold:
                policy[i].append((remaining, threshold))
        states = updated
    mean = sum(lengths[bisect_left(lengths, x)] * p for x, p in states.items())
    assert abs(mean + PRICE * trials - cost) < 1e-5
    return cost, states, policy, trials, mean


def endpoints(states):
    """Minimum expected rounded payload for thirteen endpoints at fixed probabilities."""
    sizes = sorted(states)
    tail = {}
    mass = 0
    for x in reversed(sizes):
        mass += states[x]
        tail[x] = mass
    cdf = [1 - tail[x] for x in sizes[1:]] + [1]
    best = {x: (x * cdf[i], [x]) for i, x in enumerate(sizes)}
    for j in range(12):
        best = {
            y: min((best[x][0] + y * (cdf[k] - cdf[i]), best[x][1] + [y])
                   for i, x in enumerate(sizes[:k]) if x in best)
            for k, y in enumerate(sizes) if k > j
        }
    return best[sizes[-1]][1]


def main(train, test):
    data = distribution(train)
    best = None
    for cap in range(62200, 62940, 28):
        lengths = [cap - cut for cut in reversed(SEED_CUTS)]
        for _ in range(4):
            updated = endpoints(evaluate(data, lengths)[1])
            if updated == lengths:
                break
            lengths = updated
        score, _, policy, _, _ = evaluate(data, lengths)
        if best is None or score < best[0]:
            best = score, lengths, policy
    _, lengths, policy = best
    print("payload endpoints", lengths)
    print("first budget", policy[0][0][1])
    root = Path(__file__).resolve().parents[1]
    source = (root / "prover/crates/r3core/src/open6.rs").read_text()
    for i in (1, 2):
        table = source.split(f"const L{i}: &[(usize, usize)] = &[")[1].split("];")[0]
        assert policy[i] == [(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", table)]
    assert f"return ({policy[0][0][1]:_}, 256)" in source
    lean = (root / "lean/CompactBVerify.lean").read_text()
    assert f"def payloadBytes : Nat := {lengths[-1]}" in lean
    assert f"def cutsBC : List Nat := {[lengths[-1] - x for x in reversed(lengths)]}" in lean
    for name, sample in [('train', data), ('validation', distribution(test))]:
        _, _, _, trials, mean = evaluate(sample, lengths, policy)
        print(name, "mean bytes", round(14752 + mean, 2), "expected query trials", round(trials))


if __name__ == '__main__':
    main(*sys.argv[1:])
