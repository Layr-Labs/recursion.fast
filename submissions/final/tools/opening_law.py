#!/usr/bin/env python3
"""Exact R13 graded opening law, including collisions, with Python 3.11+.

The cost model assumes independent uniform draws, constant time per raw
nonce and an additive base time. It does not assert hardware throughput.
This diagnostic contains no private data. It does not run during proving.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb
from itertools import product

# (queries, distinct row bytes, sibling widths from the root down, PoW cutoff)
# WIDTHS[tree][0] is the known root. The first and last rows omit padding.
TREES = (
    (30, 300, (28,)*11 + (26,)*3 + (25,)*3 + (24,)*6, 1482313335263),
    (22, 256, (28,)*10 + (26,)   + (25,)*10 + (24,), 13044341678026),
    (17, 240, (28,)*11 + (26,)*3 + (25,)*6 + (24,), 15811251098380),
)
FRONT = 11698
CAPS = (2, 8, 8)


def graded_size(draws, row, widths):
    active = set(draws)
    size = row * len(active)
    for width in reversed(widths):
        children = len(active)
        active = {x >> 1 for x in active}
        size += (2 * len(active) - children) * width
    return size


def histogram(queries, row, widths):
    """Count ordered query tuples by wire length, with replacement.

    A prefix has a active parents and b active children. Exactly b-a parents
    use both children. Each other parent selects one side and emits a label.
    Sets of active nodes have unique ancestors. The number of onto maps at
    the leaves restores the order and multiplicity of the original draws.
    """
    assert queries > 0
    level = {1: {0: 1}}
    for width in widths:
        new = defaultdict(lambda: defaultdict(int))
        for a, poly in level.items():
            for b in range(a, min(queries, 2*a) + 1):
                single = 2*a - b
                ways = comb(a, b-a) << single
                dst, shift = new[b], width * single
                for length, n in poly.items():
                    dst[length + shift] += n * ways
        level = new
    freq = defaultdict(int)
    leaves = 1 << len(widths)
    for m, poly in level.items():
        assert sum(poly.values()) == comb(leaves, m)
        onto = sum((-1)**(m-j) * comb(m, j) * j**queries for j in range(m+1))
        for size, n in poly.items():
            freq[size + row*m] += n * onto
    assert sum(freq.values()) == leaves**queries
    # Independent first moment from occupied-prefix indicator variables.
    def expected(k):
        return k * (1 - Q(k-1, k)**queries)
    mean = row*expected(leaves)
    for d, width in enumerate(widths):
        mean += width * (2*expected(1 << d) - expected(2 << d))
    assert mean == Q(sum(b*n for b,n in freq.items()), leaves**queries)
    return dict(sorted(freq.items()))


def threshold(freq, cutoff, price):
    """Stop at the last attainable size whose next expected gain fits the price."""
    cost = price * (1 << 64) * sum(freq.values())
    count = total = 0
    for b, n in freq.items():
        if (b*count - total) * cutoff * 1_000_000 > cost:
            break
        best = b
        count += n
        total += b*n
    return best


def moments(freq, cutoff, limit, cap):
    """Exact E[length], E[trials], E[length*trials] in bytes and million nonces.

    For an accepted draw at or below the limit after k draws, the previous
    k-1 sizes all exceeded it. Above the limit the minimum of all cap draws
    wins. Counts are padded to cap independent draws even after early stops.
    """
    assert cap >= 1 and cutoff > 0
    n = sum(freq.values())
    bad = sum(v for x,v in freq.items() if x > limit)
    w = [bad**(k-1)*n**(cap-k) for k in range(1,cap+1)]
    sw, sk = sum(w), sum((k+1)*v for k,v in enumerate(w))
    m0 = m1 = m2 = m3 = 0
    left = n
    for b, hits in freq.items():
        if b <= limit:
            count, load = hits*sw, hits*sk
        else:
            count = left**cap - (left-hits)**cap
            load = cap*count
        left -= hits
        m0 += count
        m1 += count*b
        m2 += load
        m3 += load*b
    assert left == 0 and m0 == n**cap and m2 == n*sw
    time = Q(1 << 64, cutoff*1_000_000)
    return Q(m1,m0), time*Q(m2,m0), time*Q(m3,m0)


def evaluate(hists, price=52, caps=CAPS):
    ts = [t[3] for t in TREES]
    limits = [threshold(h,t,price) for h,t in zip(hists,ts,strict=True)]
    entries = [moments(*v) for v in zip(hists,ts,limits,caps,strict=True)]
    size = FRONT + sum(b for b,_,_ in entries)
    trials = sum(n for _,n,_ in entries)
    joint = size*trials + sum(bn-b*n for b,n,bn in entries)
    return limits, size, trials, joint


def check():
    for h in range(5):
        widths = tuple(range(18, 18+h))
        for q in range(1, 5):
            expected = Counter(graded_size(v, 23, widths)
                               for v in product(range(1<<h), repeat=q))
            assert histogram(q, 23, widths) == expected
    small = [2, 2, 3, 5, 7]
    for cap in range(1,6):
        for limit in range(1,8):
            samples = []
            for xs in product(small, repeat=cap):
                k = next((j+1 for j,v in enumerate(xs) if v<=limit),cap)
                b = min(xs[:k])
                samples.append((b,k,b*k))
            scale = (1, Q(2,10**6), Q(2,10**6))
            assert moments(Counter(small),1<<63,limit,cap) == tuple(
                Q(sum(column),len(samples))*u for column,u in zip(zip(*samples),scale))


if __name__ == '__main__':
    check()
    hists = [histogram(*x[:3]) for x in TREES]
    assert FRONT + sum(max(h) for h in hists) == 61936
    for i, h in enumerate(hists):
        print('tree', i, 'support', len(h), 'min', min(h), 'max', max(h))
    limits, size, trials, joint = evaluate(hists)
    print('limits',limits,'caps',CAPS)
    print('mean bytes %.6f, million nonces %.6f' % (size,trials))
    for ms in [2,3,4,5,6,8]:
        s = size*Q(544,100) + joint*Q(ms,1000)
        print('5.44 s base, %d ms/M, mean product %.6f s B' % (ms,s))
