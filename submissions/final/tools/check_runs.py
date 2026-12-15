"""Check wire fields against the actual oracle chain in a signed terminal file.

Run python3 -IB tools/check_runs.py FILE.signed from the final entry. This
checks the front layout, group conditions, padding and chaining. The official
verifier also checks the signature, oracle and mathematical claims.
"""
import argparse
import math
import re
from pathlib import Path

ENTRY = Path(__file__).resolve().parents[1]
GROUPS = [(0, 14), (110, 19), (129, 21)]
# Physical bounds of the non-empty pending inputs at the beginning of each short run.
PENDING = {49: (1528, 1560), 166: (5160, 6168)}
ALLOWED = {73810, 73211, 73183, 73154, 73126, 73097, 73040, 72983, 72898, 72784}


def coverage(fields):
    """Check specific slot offsets and rule out all overlapping active bits."""
    slots = []
    data = bit = 0
    used = set(range(8)) | set(range(56,64))
    def mark(start,n):
        z = set(range(start,start+n))
        assert not (z & used)
        used.update(z)
        slots.append((start,n))
    for t,a in fields:
        if t==0:
            for j in range(a):
                mark(64*(1+data),64)
                data+=1
        elif t==1:
            slots.extend([(0,0)]*a)
        elif t==2:
            assert a<data
            slots.append((64*(1+a),64))
        elif t==3:
            assert not (bit < 1447 < bit + a)
            mark(14568*8+bit if bit<1447 else 8+bit-1447,a)
            bit+=a
        else:
            assert t==4 and a<2**64
            slots.append((a,65))
    assert len(slots)==2065 and bit==1495 and data==1820
    assert used == set(range(14749*8-1))
    query = [(i,off,w) for i,(off,w) in enumerate(slots) if 30<=w<64]
    assert query==[(1402,117733,34),(1456,117831,36),(2024,117947,44)]
    kat = (ENTRY/"prover/crates/fs6/src/kat.rs").read_text()
    assert all(f"assert_eq!(slots[{i}], ({off:_}, {w}));" in kat for i,off,w in query)


def chain(widths, budget=4096, t=.04):
    """Per run: failure, E[queries], Chernoff upper bound on P[queries > budget].

    A level tries up to 2**w distinct nonces until a G1 hit AND the rest
    of the run both succeed. Each hit is the 32-byte prefix of the next
    challenge. We count scalar trials, not implementation batch overshoot.
    a,b carry E[z**queries 1_{success}], E[z**queries 1_{failure}].
    Assumes distinct prefixes, trials independent, no reuse of failed branches.
    """
    q, work, a, b, z = 0., 0., 1., 0., math.exp(t)
    for w in reversed(widths):
        k = 1 << w
        r = (1+q)/2
        q = r**k
        work = (1+work/2)*(1-q)/(1-r)
        h = z*(1+b)/2
        assert 0 < h < 1
        a, b = z*a/2*(1-h**k)/(1-h), h**k
    return q, work, (a+b)*math.exp(-t*budget)


def draw_estimates(widths):
    estimates = [chain(widths[i:i+n]) for i, n in GROUPS]
    miss, work, tail = map(sum, zip(*estimates))
    assert work < 118 and miss + tail < 6e-68
    print(f"Independent-draw model for the three runs, {work:.3f} trials and <{miss+tail:.4g} exhaustion probability by union bound")


def spec():
    text = (ENTRY / "lean/ShortFrontBDef.lean").read_text()
    table = text.split("def frontSpec : Array (Nat × Nat) := #[", 1)[1].split("]", 1)[0]
    fields = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", table)]
    coverage(fields)
    assert sum(b if a in (0, 1) else 1 for a, b in fields) == 2065
    assert sum(b for a, b in fields if a == 0) == 1820
    widths = [b for a, b in fields if a == 3]
    for start, n in GROUPS:
        assert widths[start:start+n] == [8] + [2] * (n - 1)
    assert widths[14:110] == [8] + [6] * 95
    assert [w for w in widths if w > 20] == [34, 36, 44]
    assert len(widths) == 237 and widths[-8:] == [6] * 8
    assert sum(widths[:-8]) == 1447 and sum(widths) == 1495
    return widths


def extract(pi, widths):
    assert len(pi) in ALLOWED and pi[0] == 0x53 and pi[7] == 3
    bits = int.from_bytes(pi[14568:14749], "little")
    assert bits >> 1447 == 0, "nonce padding"
    bits |= int.from_bytes(pi[1:7], "little") << 1447
    nums = []
    for width in widths:
        nums.append(bits & ((1 << width) - 1))
        bits >>= width
    assert bits == 0
    return nums


def compare(pi, trace, widths):
    nums = extract(pi, widths)
    assert len(trace) == 2201
    # Immediately after 6.1 come 14 G(1) draws, G(4), seven D draws,
    # the 95 G(2) draws of the unpacked core, and both remaining G(1) runs.
    cursor = 1528
    for idx in range(49, 206):
        q, a = trace[idx]
        assert q[:32] == trace[idx - 1][1], f"broken chain at query {idx}"
        if 64 <= idx <= 70:
            assert len(q) == 32
            continue
        n = idx - 49 if idx < 64 else idx - 56
        g = 1 if n < 14 or n >= 110 else (4 if n == 14 else 2)
        body = q[32:-8]
        assert len(q) >= 40 and len(body) % 8 == 0
        if g == 1:
            assert (cursor, cursor + len(body)) == PENDING.get(idx, (cursor,cursor))
        assert body == pi[cursor:cursor+len(body)], f"pending words at query {idx}"
        cursor += len(body)
        assert int.from_bytes(q[-8:], "little") == nums[n], f"nonce {n}"
        assert int.from_bytes(a[16:24], "little") < 1 << (64 - g), f"grind {n}"
    assert cursor == 6168


def check(path, widths):
    with path.open("rb") as f:
        def read(n):
            assert 0 <= n <= 1048576
            b = f.read(n)
            assert len(b) == n
            return b

        def size():
            return int.from_bytes(read(8), "little")

        pi = read(size())
        assert size() == 2201
        trace = [(read(size()), read(32)) for _ in range(2201)]
        read(8 + 32 * (133 + 16))
        assert not f.read(1)
    compare(pi, trace, widths)
    for bit in [sum(widths[:i]) for start, n in GROUPS for i in range(start, start+n)] + [1447]:
        mutated = bytearray(pi)
        mutated[14568 + bit // 8] ^= 1 << (bit % 8)
        try:
            compare(mutated, trace, widths)
        except AssertionError:
            continue
        raise AssertionError(f"undetected nonce or padding change at bit {bit}")
    for start,end in PENDING.values():
        for pos in (start,end-1):
            mutated = bytearray(pi)
            mutated[pos] ^= 1
            try:
                compare(mutated, trace, widths)
            except AssertionError:
                continue
            raise AssertionError(f"undetected input change at byte {pos}")
    print(path.name, "matched 150 nonce fields, 4,640 pending bytes and 157 chain links, rejected 59 alterations")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files", type=Path, nargs="*")
    widths = spec()
    draw_estimates(widths)
    print("Checked 237 fields in 1,495 bits, including 54 short-run nonces")
    for path in p.parse_args().files:
        check(path, widths)
