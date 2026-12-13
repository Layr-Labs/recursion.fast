"""Regenerate rf-l67's terminal page table and check both shipped copies.

Run pages_audit with LVM6_AUDIT_QBIN pointing at the deployed Q and
LVM6_AUDIT_DUMP pointing at a fresh file. Pass that file as argv[1].
All addresses below are words except the two final destination page numbers.
"""
from collections import Counter, defaultdict
from pathlib import Path
import heapq
import re
import sys

LANE = 1 << 17
HALF = 1 << 16
PAGE = 16
TOP = 15 * HALF
SIGN = 7 * HALF + HALF // 2
PREFIX = 1216
ROOT = Path(__file__).resolve().parents[1]


def partition(live):
    """Minimize run count under the shared low-lane capacity constraint."""
    budget = (11 * LANE + 75776) // 2
    needed = sum(any(live[i:i+PAGE]) for i in range(0, TOP, PAGE))
    spare = budget // PAGE - needed
    assert spare >= 0

    def join(a, b):
        # Retain the cheapest tree at each number of wasted live pages.
        out = {}
        for w, (x, left) in a.items():
            for v, (y, right) in b.items():
                if w + v > spare:
                    break
                if w + v not in out or out[w+v][0] > x + y:
                    out[w+v] = (x + y, (left, right))
        return prune(out)

    def prune(items):
        result, best = {}, TOP
        for w in sorted(items):
            if items[w][0] < best:
                result[w] = items[w]
                best = items[w][0]
        return result

    def solve(i, n):
        if not any(live[i:i+n]):
            return 0, {0: (1, (i, n, False))}
        if n == PAGE or all(live[i:i+n]):
            return n, {0: (1, (i, n, True))}
        left, a = solve(i, n//2)
        right, b = solve(i+n//2, n//2)
        choices = join(a, b)
        waste = (n - left - right) // PAGE
        if waste <= spare and not (i < SIGN < i+n or i < SIGN+PREFIX < i+n):
            choices[waste] = (1, (i, n, True))
        return left + right, prune(choices)

    def leaves(tree):
        if len(tree) == 3:
            yield tree
        else:
            for child in tree:
                yield from leaves(child)

    best = {0: (0, ())}
    for i in range(0, TOP, HALF):
        best = join(best, solve(i, HALF)[1])
    return list(leaves(best[max(best)][1]))


def space(lanes):
    available = defaultdict(list)
    for lane, start, end in lanes:
        a, b = lane * LANE + start, lane * LANE + end
        while a < b:
            n = min(a & -a, 1 << ((b-a).bit_length()-1), HALF)
            heapq.heappush(available[n], a)
            a += n
    return available


def pattern(group):
    # Unchanging source bits contribute common scalar factors. Grouping
    # translations with the same varying bits permits exact table reuse.
    mask = 0
    for i, _, _ in group:
        mask |= group[0][0] ^ i
    return tuple((i & mask, n, copy) for i, n, copy in group)


def combine(groups):
    bins = defaultdict(list)
    for g in groups:
        bins[pattern(g)].append(g)
    rest, result = [], []
    for similar in bins.values():
        similar.sort(key=lambda g: g[0][0])
        mask = 0
        for i, _, _ in similar[0]:
            mask |= i ^ similar[0][0][0]
        while len(similar) >= 4:
            # Prefer repeated translations along bits constant within a group.
            counts = Counter()
            for j in range(1, min(len(similar), 10)):
                for a, b in zip(similar, similar[j:]):
                    diff = a[0][0] ^ b[0][0]
                    if not diff & mask:
                        counts[diff] += 1
            if not counts:
                break
            diff = max(counts, key=lambda x: (counts[x], -x))
            if counts[diff] < 2:
                break
            pool = {g[0][0]: g for g in similar}
            for i in sorted(pool):
                if i in pool and (i ^ diff) in pool:
                    result.append(pool.pop(i) + pool.pop(i ^ diff))
            similar = list(pool.values())
        result.extend(a+b for a, b in zip(similar[::2], similar[1::2]))
        if len(similar) % 2:
            rest.append(similar[-1])
    rest.sort(key=lambda g: g[0][0])
    result.extend(a+b for a, b in zip(rest[::2], rest[1::2]))
    return result, rest[-1:] if len(rest) % 2 else []


def place(parts, live, available, slots):
    groups, blocks = defaultdict(list), defaultdict(list)
    for i, n, used in parts:
        if used != live or SIGN <= i < SIGN + PREFIX:
            continue
        pair = [(i, n, 0), (i, n, 1)]
        if n >= 1024:
            groups[n].extend([[p] for p in pair])
        else:
            groups[2*n].append(pair)
    for log in range(4, 10):
        n = 1 << log
        groups[n].sort(key=lambda g: g[0][0])
        count = len(available[n])
        assert len(groups[n]) >= count
        larger, rest = combine(groups[n][count:])
        blocks[n] = groups[n][:count] + rest
        groups[2*n].extend(larger)
    blocks.update((n, g) for n, g in groups.items() if n >= 1024)
    blocks[1024].sort(key=pattern)
    for n, batch in sorted(blocks.items(), reverse=True):
        for g in batch:
            size = n
            while not available[size]:
                size *= 2
                assert size <= HALF
            a = heapq.heappop(available[size])
            while size > n:
                size //= 2
                heapq.heappush(available[size], a + size)
            for i, width, copy in g:
                assert a % width == 0
                slots[i, copy] = a
                a += width


def generate(raw):
    assert len(raw) == (1 << 20) + 2 * LANE and not any(raw[TOP:1 << 20])
    trace = raw[1 << 20:]
    assert not any(trace[69632:LANE]) and not any(trace[LANE+1194:])
    live = bytearray(raw[:TOP])
    assert not any(live[SIGN:SIGN+PREFIX])
    live[SIGN:SIGN+PREFIX] = bytes([1]) * PREFIX
    parts = partition(live)
    low = [(28, 20480, 65536), (28, 100352, LANE)]
    low += [(i, 0, LANE) for i in (29, 31, *range(33, 39), 40, 41)]
    for k in (0, HALF):
        low += [(39, k, k+HALF//2), (39, k+HALF//2+PREFIX, k+HALF)]
    slots = {}
    place(parts, True, space(low), slots)
    place(parts, False, space([(i, 0, LANE) for i in range(42, 46)]), slots)
    tail = 11 * HALF + 49152
    head = 12 * HALF
    index = parts.index((11 * HALF, HALF, True))
    assert parts[index + 1] == (head, 16384, True)
    parts[index:index+1] = [(11 * HALF, 32768, True), (11 * HALF + 32768, 16384, True), (tail, 16384, True)]
    for copy in (0, 1):
        start = slots[11 * HALF, copy]
        slots[11 * HALF + 32768, copy] = start + 32768
        slots[tail, copy], slots[head, copy] = slots[head, copy], start + 49152
    for i, n, _ in parts:
        if SIGN <= i < SIGN + PREFIX:
            for copy in (0, 1):
                slots[i, copy] = 39*LANE + HALF//2 + copy*HALF + i-SIGN
        yield n.bit_length()-1, slots[i, 0]//PAGE, slots[i, 1]//PAGE


if __name__ == '__main__':
    runs = list(generate(Path(sys.argv[1]).read_bytes()))
    lean = (ROOT/'lean/Lvm6NodeBView.lean').read_text().split('let runs := "')[1].split('"')[0]
    rust = (ROOT/'prover/crates/r3core/src/layout.rs').read_text().split('pub const RESULT_RUNS:')[1].split('];')[0]
    assert runs == [tuple(map(int, r.split())) for r in lean.split(',')]
    assert runs == [tuple(map(int, r)) for r in re.findall(r'\((\d+), (\d+), (\d+)\)', rust)]
    print('Rust and Lean agree on', len(runs), 'runs')
