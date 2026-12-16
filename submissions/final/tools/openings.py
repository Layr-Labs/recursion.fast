"""Reconstruct opening payloads from public signed step outputs, Python 3.11.

Run python3 -B tools/openings.py path/to/out*.signed from this entry. This
audits the wire positions, Merkle paths, packed payload and answer order.
It does not know an oracle key and does not check signatures or replace V.
"""
import re
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SHORT = 13_346
SIZES = (58_432, 58_632, 58_746)
THRESHOLDS = (519_176_436_804, 669_649_301_456, 401_012_266_273)
# Leaf index in the trace, height, query count, raw row length, climb.
ORDINARY = ((989, 21, 56, 256, 19), (2140, 19, 38, 256, 17), (2839, 17, 26, 512, 15))
TERMINAL = ((314, 25, 23, 464, 25), (950, 25, 16, 256, 25), (1378, 24, 13, 256, 24))


def natural(b):
    return int.from_bytes(b, "little")


def read(path):
    buf = path.read_bytes()
    cur = 0

    def take(n):
        nonlocal cur
        assert cur + n <= len(buf)
        cur += n
        return buf[cur - n:cur]

    pi = take(natural(take(8)))
    count = natural(take(8))
    assert count in (1711, 3263)
    trace = [(take(natural(take(8))), take(32)) for _ in range(count)]
    take(8 + 32 * (133 + 16))
    assert cur == len(buf)
    return pi, trace


def nonces(pi):
    text = (ROOT / "lean/ShortFrontBDef.lean").read_text()
    spec = text.split("def frontSpec")[1].split("]")[0]
    widths = [int(w) for w in re.findall(r"\(3, (\d+)\)", spec)]
    assert sum(widths) == 1530 and pi[0] == 0x53 and pi[7] == 3
    main = 1_482
    stream = natural(pi[13_160:SHORT])
    assert stream >> main == 0, "nonzero nonce padding"
    packed = stream | (natural(pi[1:7]) << main)
    selected = []
    for w in widths:
        if w in (37, 35, 36):
            selected.append(packed % (1 << w))
        packed >>= w
    assert packed == 0 and len(selected) == 3
    return selected


def basis():
    text = (ROOT / "lean/Subfield32Domain.lean").read_text()
    coords = text.split("def coordinates")[1].split("]")[0]
    values = [int(w, 16) for w in re.findall(r"0x[0-9a-fA-F]+", coords)]
    assert len(values) == 64
    return values[:32]


def check_row(raw, wire, level, coords):
    if level != 0:
        # At level two the last 16 bytes are recovered in V.
        assert raw[:len(wire)] == wire
        return
    # Expand the four zero lanes and thirteen subfield lanes directly in the Lean basis.
    i = 0
    for k in range(58):
        w = natural(raw[8*k:8*k + 8])
        if k < 4:
            assert w == 0
        elif k < 17:
            c = natural(wire[i:i + 4])
            x = 0
            for j, v in enumerate(coords):
                if c & (1 << j):
                    x ^= v
            assert w == x
            i += 4
        else:
            assert w == natural(wire[i:i + 8])
            i += 8
    assert i == len(wire) == 380


def trim(a):
    return a[:24] + bytes(3) + bytes([a[27] & 240]) + a[28:]


def label(a):
    assert trim(a) == a
    return natural(a[:24]) | ((natural(a[27:]) >> 4) << 192)


def inspect(path):
    pi, tr = read(path)
    terminal = len(tr) == 1711
    if terminal:
        assert len(pi) in SIZES
        selected = nonces(pi)
        coords = basis()
    else:
        assert len(pi) == 275_032
        canonical = [a for _, a in tr]
    cursor = SHORT
    sizes = []
    for level, (start, height, count, width, depth) in enumerate(TERMINAL if terminal else ORDINARY):
        # Follow the draw chain back to the nonce-bearing query.
        j = start - 1
        while tr[j][0] == tr[j-1][1]:
            j -= 1
        if terminal:
            assert natural(tr[j][0][-8:]) == selected[level]
            assert natural(tr[j][1][16:24]) < THRESHOLDS[level]
        mask = (1 << height) - 1
        pos = [(natural(a[:16]) >> (k * height)) & mask
               for _, a in tr[j:start] for k in range(128 // height)][:count]
        assert len(pos) == count
        leaves = tr[start:start + count]
        assert all(len(q) == width for q, _ in leaves)
        rows = {}
        begin = cursor
        if terminal:
            wired = (380, 256, 240)[level]
            for p, (q, _) in zip(pos, leaves):
                if p not in rows:
                    check_row(q, pi[cursor:cursor + wired], level, coords)
                    cursor += wired
                assert rows.setdefault(p, q) == q
        else:
            # Child openings are unpruned and carry full rows with all siblings.
            begin = (60_664, 61_176, 65_720)[level] + sum(sizes)
            raw = [bytearray(q) for q, _ in leaves]
            answers = [[a] for _, a in leaves]
        heads = [trim(a) for _, a in leaves]
        bits = 0
        for step in range(depth):
            offset = start + (step + 1)*count
            parents = tr[offset:offset + count]
            known = {}
            for p, a in zip(pos, heads):
                assert known.setdefault(p, a) == a
            for i, (p, (q, a)) in enumerate(zip(pos, parents)):
                assert len(q) == 64
                children = q[:32], q[32:]
                assert children[p & 1] == heads[i]
                sib = children[1 - (p & 1)]
                assert trim(sib) == sib
                if terminal:
                    if p ^ 1 not in known:
                        k, shift = divmod(bits, 8)
                        number = natural(pi[cursor+k:cursor+k+29]) >> shift
                        assert label(sib) == number % (1 << 228)
                        bits += 228
                    assert known.setdefault(p ^ 1, sib) == sib
                else:
                    raw[i].extend(sib)
                    answers[i].append(a)
            heads = [trim(a) for _, a in parents]
            pos = [p // 2 for p in pos]
        if terminal:
            assert len(set(heads)) == 1
            cursor += (bits + 7) // 8
            if bits % 8:
                assert pi[cursor - 1] >> (bits % 8) == 0
            sizes.append(cursor - begin)
        else:
            group = b"".join(raw)
            assert pi[begin:begin + len(group)] == group
            sizes.append(len(group))
            canonical[start:start + (depth+1)*count] = [a for row in answers for a in row]
    if terminal:
        assert len(pi) == min(n for n in SIZES if n >= cursor)
        assert not any(pi[cursor:])
        print(path.name, len(pi), sizes, "padding", len(pi)-cursor, "nonces", selected)
    else:
        assert pi[170_616:] == b"".join(canonical)
        print(path.name, len(pi), sizes, "canonical answers", len(canonical))


if __name__ == "__main__":
    if not __debug__ or not sys.argv[1:]:
        sys.exit("Use python3 -B tools/openings.py out*.signed with assertions enabled.")
    for arg in sys.argv[1:]:
        inspect(Path(arg))
