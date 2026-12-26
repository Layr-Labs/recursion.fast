"""Price the w42 q35 search. Adapted from l57's exact model.

Use --fit to refit or --screen to compare nearby query counts. Run without
arguments for this entry. Optionally supply the submissions/final
directory of C31 and a sim2 sample file for an independent replay. This counts
nonce indices through the winning hit under independent oracle draws. Parallel
overshoot is absorbed into common overhead. Exhaustion bounds are reported separately.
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


LEVELS = [geometry(*g) for g in [(23, 35, 336), (22, 24, 256), (21, 17, 496)]]
PAIRED = [2**64 / t for t in (1660198132846, 11607141741667, 30634053343870)]
EXTRA = [2**64 / t for t, n in [(4700320636137407, 6), (5042455815212701, 4),
             (4555715795793355, 5), (1448783867201854, 1)] for _ in range(n)] + [1]*3


def policy(root):
    rust = (root / 'prover-src/crates/r3core/src/open6.rs').read_text()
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

    # A budget counts PoW hits, whereas fields count individual nonce values.
    # On the no-previous-exhaustion path the smallest fit probability is worst.
    # These are log10 bounds per level. At exhaustion retain the smallest batch.
    from math import log1p, log
    # Include remaining capacities from arbitrarily small positive masses, too.
    rem = lengths[-1]
    for i, (tries, bits) in enumerate(zip([256, 4096, 10**6], [34, 36, 44])):
        possible = range(rem, lengths[-1]+1)
        bound = min(map(limits[i], possible))
        rem = min(r-limits[i](r) for r in possible)
        p = fsum(x for n,x in LEVELS[i] if n <= bound)
        assert 0 < p <= minimum[i]+1e-12
        print('  L%d log10 upper bounds, attempts %.2f field %.2f' %
              (i, tries*log1p(-p)/log(10), (1 << bits)*log1p(-p/prices[i])/log(10)))
    return size, (sum(work) + sum(extras)/1e6), variance, joint - size * sum(work)


def project(values):
    """Ideal serial nonce indices. Common overhead goes in the calibrated intercept."""
    from math import log1p, expm1
    # P17S, all 854 G groups from fs6::schedule::fixed_parts. Includes mini-bus.
    leaf = {1:54, 2:707, 3:33, 5:1, 6:25, 10:23, 12:1, 13:2, 14:1, 16:6, 18:1}
    assert sum(leaf.values()) == 854
    # ShortFrontBDef.frontSpec excluding the three adaptive fields, the fifteen
    # folds, batch and the three zero-width paired OOD groups already in EXTRA.
    small = {1:57, 2:147, 3:12, 4:2}
    common = [2**g for g,n in leaf.items() for _ in range(15*n)]
    common += [2**g for g,n in small.items() for _ in range(n)]
    common_m = sum(common)/1e6
    common_var = sum(t*(t-1) for t in common)/1e12
    single = [(g+4, 2**g) for g,n in small.items() for _ in range(n)]
    single += [(16,x) for x in EXTRA[:15]] + [(18,EXTRA[15])]
    assert len(single) == 234
    log_ok = sum(log1p(-(1-1/x)**(1<<b)) for b,x in single)
    print('Common M trials %.6f, SD %.6f. One-shot wire overflow %.8g.' %
          (common_m, sqrt(common_var), -expm1(log_ok)))
    # Under the independent-draw model, conditional on fitting all one-shot
    # fields, subtract the exponential tail correction for each geometric wait.
    correction = sum((1<<b)/((1-1/x)**(-(1<<b))-1) for b,x in single)
    print('Conditional mean correction %.6f individual trials, same for both.' % correction)
    baseline = 6.86
    for rate in (177.1,196.7,244.,300.,400.):
        # Reference is the C31 mean, even when only this tree is available.
        fixed = baseline - (common_m+34.860144)/rate
        for name,(size,m,var,cov) in values.items():
            time = fixed+(common_m+m)/rate
            sd = sqrt(common_var+var)/rate
            product = size*time
            print(f'{name:4} rate {rate:.1f} fixed {fixed:.6f} time {time:.6f} '
                  f'SD {sd:.6f} product {product:.2f} expected score {product+cov/rate:.2f} '
                  f'gain {76508.2936*baseline-product:.2f}')


def screen():
    """Unpadded lower-cost benchmark for each nearby count at the same ends.

    Use exact integer threshold arithmetic. With unrestricted lengths, the
    additive work-plus-bytes objective separates into three stopping problems.
    """
    price = 76750 / (6.77 * 196.7 * 1e6)
    for i,(height,q,row,end,later) in enumerate([
            (23,35,336,1052893,991), (22,24,256,187436,829), (21,17,496,24640,0)]):
        # Optimistic fold relaxation. At the first round A-1=end-fold.
        # B <= A-1. Drop all but one escape of the positive D^2 term.
        # This excludes impossible ends but does not construct witnesses.
        from math import isqrt
        k,fold,length = [(17,6,857), (13,4,991), (8,5,829)][i]
        n = 1 << height
        d = (1 << k)-1+fold
        a = isqrt(n*(d+1))+1

        def jl(r):
            return n*(a-r)//(a*a-n*r)

        while jl(d+1)+2*jl(d)+1 > 3584:
            a += 1
        floor = a+fold
        single = 8/7 * comb(length,2)*(k+fold)
        print(f'L{i} optimistic end floor for 12 bits {floor}, '
              f'one-point OOD at current list needs >= {single:.2f} trials on average')
        for w in range(q-1,q+3):
            den = (1 << height)**w
            threshold = (7 * (1 << 64) * den //
                         (8*((end-1)**w * (1 << 128) + (w+2)*later*den)))
            if w == q:
                assert (1 << 64)/threshold == PAIRED[i]
            cost = price * (1 << 64)/threshold
            relaxed = price * 8/7*(floor-1)**w*(1 << 128)/den
            mass = 0.
            for n,p in geometry(height,w,row):
                if mass and n > relaxed/mass:
                    break
                relaxed += p*n
                mass += p
            relaxed /= mass
            mass = 0.
            for n,p in geometry(height,w,row):
                if mass and n > cost/mass:
                    break
                cost += p*n
                mass += p
            print(f'L{i} q{w} T {threshold} unpadded equivalent bytes {cost/mass:.3f} '
                  f'acceptance {mass:.6g}, relaxed with free lists {relaxed:.3f}')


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
    """Reproduce l58's local product objective. Only the fitting pass prunes small cells."""
    price = 76750 / (6.77 * 196.7 * 1e6)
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
    for cap in range(62190, 63100, 28):
        lengths = [cap - x for x in (770, 656, 570, 513, 456, 342, 228, 171, 114, 85, 57, 28, 0)]
        for _ in range(5):
            other = endpoints(stopping(lengths)[1])
            if other == lengths:
                break
            lengths = other
        cost, _, runs = stopping(lengths)
        if winner is None or winner[0] > cost:
            winner = cost, lengths, runs
    _, lengths, runs = winner
    rust = (root / 'prover-src/crates/r3core/src/open6.rs').read_text()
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
    rows = [('l58', policy(Path(__file__).resolve().parents[1]))]
    if sys.argv[1:] == ['--screen']:
        screen()
        sys.exit()
    if len(sys.argv) >= 2:
        rows.insert(0, ('C31', policy(Path(sys.argv[1]))))
    project({label:evaluate(label, rules) for label, rules in rows})
    if len(sys.argv) == 3:
        replay(rows, sys.argv[2])
