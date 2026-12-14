"""Forward calculation for the H19 opening policy.

Occupancy recurrence adapted from carni-ships' C44
tools/expect61.py. The first batch here carries 240 bytes per distinct
row. Work excludes parallel overshoot and search exhaustion.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, fsum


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


SHAPE = [(21,57,240), (19,38,256), (17,26,496)]

def worst(height, count, row_bytes):
    """Maximum over all possible counts of distinct positions, including repeats."""
    def price(u):
        # At distance d from the root there are at most min(2^d, u) live nodes.
        # Sum 2*parents - children over the whole frontier.
        siblings = 2 - u + sum(min(2**d, u) for d in range(1, height))
        return row_bytes * u + (228*siblings+7)//8
    return max(price(n) for n in range(1, count+1))


def distribution():
    joint = Counter({0: 1.0})
    for args in SHAPE:
        nxt = Counter()
        for x,p in joint.items():
            for y,q in geometry(*args):
                if p*q > 1e-14:
                    nxt[x+y] += p*q
        joint = nxt
    return joint
