"""Price the w42 q35 search. Adapted from l56's exact model.

Use --fit to refit. Run without arguments for this entry. Optionally supply the submissions/final
directory of C31 and a sim2 sample file for an independent replay. This counts
nonce indices through the winning hit under independent oracle draws. Parallel
overshoot and finite retry limits are outside the model.
"""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, fsum, sqrt
from pathlib import Path
import re
import sys


@lru_cache(None)
def siblings(height, rows):
    """Distribution of sibling counts for a uniform subset of distinct leaves."""
    if height == 0:
        return {0: 1.0}
    pairs = 1 << (height - 1)
    result = defaultdict(float)
    for full in range(max(0, rows - pairs), rows // 2 + 1):
        single = rows - 2 * full
        # Choose full pairs, then singletons and their left or right orientation.
        ways = comb(pairs, full) * comb(pairs - full, single) * 2**single
        probability = ways / comb(2 * pairs, rows)
        for count, mass in siblings(height - 1, rows - full).items():
            result[count + single] += probability * mass
    return result


def geometry(height, queries, row_bytes):
    distinct = {0: 1.0}
    for _ in range(queries):
        updated = defaultdict(float)
        for rows, mass in distinct.items():
            repeat = rows / 2**height
            if rows:
                updated[rows] += mass * repeat
            updated[rows + 1] += mass * (1 - repeat)
        distinct = updated
    sizes = Counter()
    for rows, probability in distinct.items():
        for count, mass in siblings(height, rows).items():
            sizes[row_bytes * rows + (228 * count + 7) // 8] += probability * mass
    assert abs(fsum(sizes.values()) - 1) < 1e-13
    assert fsum(p for p in sizes.values() if p <= 1e-22) < 1e-18
    return sorted((x, p) for x, p in sizes.items() if p > 1e-22)


LEVELS = [geometry(*g) for g in [(23, 35, 336), (22, 24, 256), (21, 17, 496)]]
PAIRED = [2**64 / t for t in (1660198132846, 11607141741667, 30634053343870)]
EXTRA = [2**64 / t for t, n in [(4700320636137407, 6), (5042455815212701, 4),
             (4555715795793355, 5), (1448783867201854, 1)] for _ in range(n)] + [1]*3


def policy(root):
    rust = (root / 'prover/crates/r3core/src/open6.rs').read_text()
    lean = (root / 'lean/CompactBVerify.lean').read_text()
    cap = int(re.search(r'def payloadBytes : Nat := (\d+)', lean)[1])
    cuts = re.search(r'def cutsBC : List Nat := \[([^\]]+)\]', lean)[1]
    lengths = sorted(cap - int(cut) for cut in cuts.split(','))

    def table(name):
        body = rust.split('const ' + name + ':')[1].split('= &[')[1].split('];')[0]
        runs = [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', body)]
        assert runs and runs == sorted(runs)

        def bound(remaining):
            key = remaining
            k = bisect_right(runs, (key, 10**9))
            return min(remaining, runs[k-1][1] or remaining) if k else remaining
        return bound

    first = int(re.search(r'return \((\d+_\d+), 256\)', rust)[1])
    return lengths, [lambda _: first, table('L1'), table('L2')]


def evaluate(name, rules, prices=PAIRED, front=14751, extras=EXTRA):
    lengths, limits = rules
    # For each occupied size, keep probability and the two probability-weighted
    # raw moments of cumulative search work, in millions of nonce trials.
    states = {0: (1.0, 0.0, 0.0)}
    work, minimum = [], []
    for i, distribution in enumerate(LEVELS):
        updated = defaultdict(lambda: [0.0, 0.0, 0.0])
        expected, smallest = 0.0, 1.0
        for used, (mass, first, second) in states.items():
            target = limits[i](lengths[-1] - used)
            accepted = [(n, p) for n, p in distribution if n <= target]
            rate = fsum(p for _, p in accepted)
            assert rate > 0
            smallest = min(smallest, rate)
            # The geometric wait and the winning batch are conditionally independent.
            cost = prices[i] / rate / 1e6
            expected += mass * cost
            for n, p in accepted:
                row = updated[used + n]
                row[0] += mass * p / rate
                row[1] += (first + mass * cost) * p / rate
                row[2] += (second + 2 * cost * first + mass * cost * (2 * cost - 1e-6)) * p / rate
        states = updated
        work.append(expected)
        minimum.append(smallest)

    assert abs(fsum(s[0] for s in states.values()) - 1) < 1e-10
    size = content = size2 = joint = 0.0
    for used, (mass, first, _) in states.items():
        total = front + lengths[bisect_left(lengths, used)]
        size += mass * total
        size2 += mass * total**2
        content += mass * used
        joint += total * first
    variance = fsum(s[2] for s in states.values()) - sum(work)**2
    variance += sum(x * (x - 1) for x in extras) / 1e12
    print(name, 'bytes %.4f sd %.2f content %.4f padding %.4f' %
          (size, sqrt(size2 - size**2), content, size - front - content))
    print('  query trials M', *[round(x, 5) for x in work],
          'with batch, OOD and folds %.6f sd %.5f' % (sum(work) + sum(extras)/1e6, sqrt(variance)))
    print('  min acceptance', *[round(p, 7) for p in minimum],
          'covariance in bytes times M trials %.5f' % (joint - size * sum(work)))


def replay(rules, path, count=100_000):
    """Use consecutive disjoint sim2 batches at each level until a batch fits."""
    from array import array
    from statistics import mean, stdev
    batches = [array('I') for _ in range(3)]
    with open(path) as stream:
        for line in stream:
            level, rows, labels = map(int, line.split())
            batches[level].append(rows * (336, 256, 496)[level] + (228 * labels + 7) // 8)
    for name, (lengths, limits) in rules:
        source = list(map(iter, batches))
        sizes, work = [], []
        for _ in range(count):
            used = 0
            cost = 0.
            for level, limit in enumerate(limits):
                bound = limit(lengths[-1] - used)
                while True:
                    x = next(source[level])
                    cost += PAIRED[level]
                    if x <= bound:
                        used += x
                        break
            sizes.append(14751 + lengths[bisect_left(lengths, used)])
            work.append(cost / 1e6)
        print(name, count, 'simulated searches, mean bytes %.3f (SE %.3f), '
              'mean query trials M %.5f (SE %.5f)' %
              (mean(sizes), stdev(sizes) / sqrt(count), mean(work), stdev(work) / sqrt(count)))


def refit(root):
    """Reproduce l57's selected size weight. Only the fitting pass prunes small cells."""
    price = 76508 / (6.74 * 820 * 1e6)
    data = [[(s, p) for s, p in d if p > 1e-7] for d in LEVELS]

    def stopping(lengths):
        cap = lengths[-1]

        @lru_cache(None)
        def solve(i, used):
            cost = price * PAIRED[i]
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
        for j in range(12):
            best = {
                y: min((best[x][0] + y * (cdf[k] - cdf[i]), best[x][1] + [y])
                       for i, x in enumerate(sizes[:k]) if x in best)
                for k, y in enumerate(sizes) if k > j
            }
        return best[last][1]

    winner = None
    for cap in range(61905, 62110, 28):
        lengths = [cap - x for x in (770, 656, 570, 513, 456, 342, 228, 171, 114, 85, 57, 28, 0)]
        for _ in range(3):
            other = endpoints(stopping(lengths)[1])
            if other == lengths:
                break
            lengths = other
        cost, _, runs = stopping(lengths)
        if winner is None or winner[0] > cost:
            winner = cost, lengths, runs
    _, lengths, runs = winner
    rust = (root / 'prover/crates/r3core/src/open6.rs').read_text()
    assert lengths == policy(root)[0]
    assert f'return ({runs[0][0][1]:_}, 256)' in rust
    for i in (1, 2):
        body = rust.split(f'const L{i}:')[1].split('= &[')[1].split('];')[0]
        assert runs[i] == [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', body)]
    print('Verified payload endpoints', lengths, 'runs', *map(len, runs))


if __name__ == '__main__':
    if sys.argv[1:] == ['--fit']:
        refit(Path(__file__).resolve().parents[1])
        sys.exit()
    if len(sys.argv) > 3:
        raise SystemExit(__doc__)
    rows = [('l57', policy(Path(__file__).resolve().parents[1]))]
    if len(sys.argv) >= 2:
        rows.insert(0, ('C31', policy(Path(sys.argv[1]))))
    for label, rules in rows:
        evaluate(label, rules)
    if len(sys.argv) == 3:
        replay(rows, sys.argv[2])
