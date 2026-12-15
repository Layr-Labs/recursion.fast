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
ALLOWED = {73757, 73643, 73557, 73443, 73358, 73302, 73215, 73102, 73017, 72902}


def coverage(fields):
    """Check specific slot offsets and rule out all overlapping active bits."""
    slots = []
    targets = {}
    nonces = 0
    data = bit = 0
    used = set(range(8)) | set(range(56,64))
    def mark(start,n):
        z = set(range(start,start+n))
        assert not (z & used)
        used.update(z)
        slots.append((start,n))
    used.update(range(14552*8,14552*8+60))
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
            assert not (bit < 1092 < bit + a)
            if a == 4 and 221 <= len(slots) <= 1146:
                targets[len(slots)] = nonces
            nonces += 1
            mark(14552*8+60+bit if bit<1092 else 8+bit-1092,a)
            bit+=a
        else:
            assert t==4 and a<2**64
            slots.append((a,65))
    assert len(slots)==2065 and bit==1140 and data==1818
    assert used == set(range(14696*8))
    query = [(i,off,w) for i,(off,w) in enumerate(slots) if 20<=w<64]
    assert query==[(1402,117339,29),(1456,117432,28),(2024,117540,28)]
    kat = (ENTRY/"prover/crates/fs6/src/kat.rs").read_text()
    # kat.rs states the offsets before the hot-zero shift (16 B = 128 bits) and narrow's 154 bits before L0
    assert 'let (q0, q1, q2, nq): (usize, usize, usize, u64) = if p::B_NARROW { (29, 28, 28, 154) }' in kat
    assert [w for _,_,w in query] == [29, 28, 28]
    assert set(targets.values()) == set(range(15,110)) | set(range(150,171)) | set(range(172,195))
    assert (min(targets),max(targets)) == (221,1146) and len(targets)==139
    return targets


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
    estimates = [chain(widths[i:i+n], t=.0185) for i, n in GROUPS]
    miss, work, tail = map(sum, zip(*estimates))
    assert work < 242 and miss + tail < 4e-31
    # For each early G(2) draw the number of 16s is geometric with
    # continuation probability p. Seven increments exhaust six selectors.
    # At least seven continuations before the 139th stop is a binomial tail.
    # `narrow`: the prover then rewinds the section (6.3 or 6.4a) and proves
    # it again with a re-rolled first group, so this is a re-run rate, not a
    # failure probability.
    p = .75**16
    overflow = math.fsum(math.comb(145,r) * p**r * (1-p)**(145-r) for r in range(7,146))
    assert overflow < 1e-3
    print(f"Early G(2) selector overflow (section re-run) under independent draws {overflow:.6g}")
    print(f"Independent-draw model for the three runs, {work:.3f} trials and <{miss+tail:.4g} exhaustion probability by union bound")


def spec():
    text = (ENTRY / "lean/ShortFrontBDef.lean").read_text()
    table = text.split("def frontSpec : Array (Nat × Nat) := #[", 1)[1].split("]", 1)[0]
    fields = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", table)]
    targets = coverage(fields)
    assert sum(b if a in (0, 1) else 1 for a, b in fields) == 2065
    assert sum(b for a, b in fields if a == 0) == 1818
    widths = [b for a, b in fields if a == 3]
    for start, n in GROUPS:
        assert widths[start:start+n] == [8] + [2] * (n - 12) + [1] * 11
    assert widths[14:110] == [8] + [4] * 95
    assert [w for w in widths if w > 20] == [29, 28, 28]
    assert len(widths) == 237 and widths[-8:] == [6] * 8
    assert sum(widths[:-8]) == 1092 and sum(widths) == 1140
    return widths, targets


def extract(pi, widths, targets):
    assert len(pi) in ALLOWED and pi[0] == 0x53 and pi[7] == 3
    bits = int.from_bytes(pi[14552:14696], "little")
    # Check the encoder's canonical ordering, which is stricter than the
    # general decoder. Nonce increments are repeated in increasing slot order.
    updates = []
    for _ in range(6):
        code = bits & 1023
        bits >>= 10
        if code:
            assert 193+code in targets and len(updates) == _
            updates.append(targets[193+code])
    assert updates == sorted(updates)
    assert bits >> 1092 == 0, "nonce padding"
    bits |= int.from_bytes(pi[1:7], "little") << 1092
    nums = []
    for width in widths:
        nums.append(bits & ((1 << width) - 1))
        bits >>= width
    assert bits == 0
    for i in updates:
        nums[i] += 16
    return nums


def compare(pi, trace, widths, targets):
    nums = extract(pi, widths, targets)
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


def check(path, widths, targets):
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
    compare(pi, trace, widths, targets)
    for j in range(6):
        mutated = bytearray(pi)
        prefix = int.from_bytes(pi[14552:14560], "little")
        old = (prefix >> (10*j)) & 1023
        code = 29 if old == 28 else 28
        mutated[14552:14560] = (prefix ^ ((old ^ code) << (10*j))).to_bytes(8, "little")
        try:
            compare(mutated, trace, widths, targets)
        except AssertionError:
            continue
        raise AssertionError(f"undetected selector change at index {j}")
    for bit in [60+sum(widths[:i]) for start, n in GROUPS for i in range(start, start+n)] + []:
        mutated = bytearray(pi)
        mutated[14552 + bit // 8] ^= 1 << (bit % 8)
        try:
            compare(mutated, trace, widths, targets)
        except AssertionError:
            continue
        raise AssertionError(f"undetected nonce or padding change at bit {bit}")
    for start,end in PENDING.values():
        for pos in (start,end-1):
            mutated = bytearray(pi)
            mutated[pos] ^= 1
            try:
                compare(mutated, trace, widths, targets)
            except AssertionError:
                continue
            raise AssertionError(f"undetected input change at byte {pos}")
    print(path.name, "matched 150 nonce fields, 4,640 pending bytes and 157 chain links, rejected 65 alterations")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files", type=Path, nargs="*")
    widths, targets = spec()
    # Every correctable position, repeated between zero and six times.
    raw = bytearray(min(ALLOWED))
    raw[0], raw[7] = 0x53, 3
    for slot,index in targets.items():
        for count in range(7):
            bits = sum((slot-193) << (10*i) for i in range(count))
            raw[14552:14560] = bits.to_bytes(8, "little")
            got = extract(raw, widths, targets)
            assert got[index] == sum(got) == 16*count
    draw_estimates(widths)
    print("Checked 237 fields in 1,140 bits and six 10-bit selectors, including 54 short-run nonces")
    for path in p.parse_args().files:
        check(path, widths, targets)
