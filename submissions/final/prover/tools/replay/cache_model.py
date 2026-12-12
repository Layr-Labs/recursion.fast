"""Sensitivity model for one GFNI SkipBlock. Counts estimated cache line fills, not cycles."""

import re
from collections import Counter
import statistics
from pathlib import Path
import sys

origin = Path(sys.argv[1])

s = origin.read_text()
(num,) = re.findall(r"^\.LBB(\d+)_56_octet:", s, re.M)
s = s[s.index(f".LBB{num}_21:"):s.index(f".LBB{num}_32:")].replace(f".LBB{num}_", ".LBB565_")
# Extract the assembly memory reference order of the four-factor extension.
ext = s.split(".LBB565_61:\n")[1].split("#APP\n")[1].split("#NO_APP")[0]
refs = [
    (reg, int(d or 0) // 64) for d, reg in re.findall(r"(\d*)\(%(rsi|rax|rcx)\)", ext)
]
assert Counter(r for r, _ in refs) == {"rsi": 160, "rax": 128, "rcx": 2}
assert {i for r, i in refs if r == "rax"} == set(range(64))


# The preparation loop is two octets. PackedRows is the transposed block.
def prep(label):
    src = s.split(f".LBB565_{label}_octet:\n")[1].split(f"jne\t.LBB565_{label}_octet")[
        0
    ]
    p = []
    bases = (
        ["rax", "r9", "rbx", "rsi", "r15"]
        if label == 56
        else ["r15", "rbx", "rax", "rsi", "r13"]
    )
    for rep in [0, 1]:
        for off, reg, idx in re.findall(r"(\d*)\(%(\w+)(,%\w+)?\)", src):
            offset = int(off or 0) // 64
            if reg in bases:
                p.append(("staged", bases.index(reg) * 8 + offset))
            elif reg == "r12" and idx == ",%rdx":
                p.append(("linear", rep * 8 + offset))
            elif reg == "r12" and not idx:
                p.append(("values", rep * 8 + offset - 147))
            else:
                raise ValueError((off, reg, idx))
    assert {i for r, i in p if r == "values"} == set(range(64))
    assert {i for r, i in p if r == "linear"} == set(range(16))
    return p


def sequence(label, rotate, active=(0, 1)):
    actions = prep(label)
    # Pointers are represented in 64-byte cache lines in separate regions.
    for i in range(504):
        yield "scratch", i
    for row in range(40):
        for lane in range(5):
            for word in range(8):
                yield "input", (row // 8 * 5 + lane) * 64 + row % 8 * 8 + word
            for word in range(8):
                yield "stack", 9 + lane * 8 + word
        for half in active[::-1] if rotate and row % 2 else active:
            for m in range(3):
                for i in range(7 if label == 56 else 8):
                    yield "plan", row * 24 + 8 * m + i
                yield "maps", m
                yield "maps", 3 + m
                base = {
                    "staged": ("stack", 9),
                    "values": ("scratch", 555),
                    "linear": ("scratch", 408 + 48 * half + 16 * m),
                }
                for r, off in actions:
                    group, addr = base[r]
                    yield group, addr + off
                base2 = {
                    "rax": 136 * m + 64 * half,
                    "rcx": 136 * m + 128 + half,
                    "rsi": 555,
                }
                for reg, off in refs:
                    yield "scratch", base2[reg] + off


def simulate(seq, ways, offset):
    base = {
        "input": 65536 + offset * 7,
        "scratch": 0,
        "stack": 8192 + offset,
        "plan": 16384 + offset * 11,
        "maps": 32768 + 3 * offset,
    }
    sets = [[] for _ in range(64)]
    misses = 0
    for kind, idx in seq:
        tag = base[kind] + idx
        lru = sets[tag % 64]
        if tag in lru:
            lru.remove(tag)
        else:
            misses += 1
            if len(lru) == ways:
                lru.pop(0)
        lru.append(tag)
    return misses


for label in [56, 60]:
    for half in [(0,), (1,)]:
        assert list(sequence(label, False, half)) == list(sequence(label, True, half))
    a, b = [list(sequence(label, flag)) for flag in (False, True)]
    assert Counter(a) == Counter(b)
    for ways in [6, 8, 10]:
        pairs = [(simulate(a, ways, k), simulate(b, ways, k)) for k in range(0, 64, 4)]
        changes = [100 * (1 - y / x) for x, y in pairs]
        print(
            "plan",
            label,
            "ways",
            ways,
            "events",
            len(a),
            "median fills",
            statistics.median(v[0] for v in pairs),
            statistics.median(v[1] for v in pairs),
            "reduction % min median max",
            *[
                round(t, 2)
                for t in (min(changes), statistics.median(changes), max(changes))
            ],
            flush=True,
        )
