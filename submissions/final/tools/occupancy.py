"""Forward calculation for the H19 opening policy.

Occupancy and moment recurrences adapted from carni-ships' C44
tools/expect61.py. The first batch here carries 240 bytes per distinct
row. Work excludes parallel overshoot and search exhaustion.
"""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, fsum, sqrt
import re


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


@lru_cache(None)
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


LEVELS = [geometry(*g) for g in [(23, 35, 240), (22, 24, 256), (21, 17, 496)]]
PAIRED = [2**64 / t for t in (1660198132846, 11607141741667, 30634053343870)]
EXTRA = [2**64 / t for t, n in [(4700320636137407, 6), (5042455815212701, 4),
             (4555715795793355, 5), (1448783867201854, 1)] for _ in range(n)] + [1]*3


FRONT = 14_764
CAPACITY = 58_859
RESERVE = 399
NONCE_BITS = [30, 30, 30]
CUTS = [0, 399, 428, 456, 485, 513, 542, 599, 656, 770]
SEARCH = [CAPACITY - d for d in reversed(CUTS[1:])]


def schema(root):
    """The decoder still accepts an uncut payload in addition to the nine targets."""
    lean = (root / 'lean/R15Terminal.lean').read_text()
    assert int(re.search(r'def shortFrontBytes : Nat := (\d+)', lean)[1]) == FRONT
    cap = int(re.search(r'def payloadBytes : Nat := (\d+)', lean)[1])
    cuts = re.search(r'def cutsBC : List Nat := \[([^\]]+)\]', lean)[1]
    lengths = sorted(cap - int(cut) for cut in cuts.split(','))
    assert cap == CAPACITY and lengths == SEARCH + [CAPACITY]
    assert lengths[-2] == cap - RESERVE
    return lengths


def policy(root):
    rust = (root / 'prover/crates/r3core/src/open6.rs').read_text()
    lengths = schema(root)[:-1]
    assert rust.count(f'let rem = rem.saturating_sub({RESERVE});') == 1

    def table(name):
        body = rust.split('const ' + name + ':')[1].split('= &[')[1].split('];')[0]
        runs = [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', body)]
        assert runs and all(a < b for (a,_),(b,_) in zip(runs,runs[1:]))

        def bound(remaining):
            key = remaining
            k = bisect_right(runs, (key, 10**9))
            return min(remaining, runs[k-1][1] or remaining) if k else remaining
        return bound

    first = int(re.search(r'return \((\d+_\d+), 256\)', rust)[1])
    return lengths, [lambda _: first, table('L1'), table('L2')]


def evaluate(name, rules, prices=PAIRED, front=FRONT, extras=EXTRA):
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

    # A budget counts PoW hits, whereas fields count individual nonce values.
    # On the no-previous-exhaustion path the smallest fit probability is worst.
    # These are log10 bounds per level. At exhaustion retain the smallest batch.
    from math import log1p, log
    # Include remaining capacities from arbitrarily small positive masses, too.
    rem = lengths[-1]
    for i, (tries, bits) in enumerate(zip([256, 4096, 10**6], NONCE_BITS)):
        possible = range(rem, lengths[-1]+1)
        bound = min(map(limits[i], possible))
        rem = min(r-limits[i](r) for r in possible)
        p = fsum(x for n,x in LEVELS[i] if n <= bound)
        assert 0 < p <= minimum[i]+1e-12
        print('  L%d log10 upper bounds, attempts %.2f field %.2f' %
              (i, tries*log1p(-p)/log(10), (1 << bits)*log1p(-p/prices[i])/log(10)))
    return size, (sum(work) + sum(extras)/1e6), variance, joint - size * sum(work)
