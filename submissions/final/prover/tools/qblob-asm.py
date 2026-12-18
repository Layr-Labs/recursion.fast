#!/usr/bin/env python3
"""R8 (PATCHES.md): the circuit `Q`'s compact form as GNU assembly, linked beside the tiers.

  python3 -I tools/qblob-asm.py QBIN OUT.s [--rel RELQBIN]

QBIN is `lvm6-prover qpack BLOB QBIN`'s output (`r3typed::qbin`, magic `LVM6QC2`). OUT.s defines, in `.rodata`,
`lvm6_qblob` (the bytes, zero-padded to whole 8-byte words) and `lvm6_qblob_len` (the byte count), which every tier
of an `embedded-q` build references (`r3typed::qbin::embedded`). No `.incbin`: the runner's build sees only the
`.s` files. Deterministic: the same QBIN gives the same bytes.

The bytes are written as `.ascii` strings in file order, 1,024 bytes a line: a printable ASCII byte other than `"` and
`\\` as itself, any other byte as an octal escape (`\\ooo`, shortened when the next character is not a digit, which the
assembler would read as part of the escape). Earlier releases wrote `.quad` lines of eight little-endian words; the
object file is the same, and this text deflates about a quarter smaller (the package's upload size). `tools/unqblob.py`
at the entry root reads both forms.

`--rel RELQBIN` (scaraven's certified inlining, `2f1c07d8`): the relation circuit's compact form (the base `Q` with the
inline set's entries substituted and its rows deleted, `OUT` less the inlined words) is added as a delta against QBIN:
`lvm6_qblob_reld` / `lvm6_qblob_reld_len` (the delta, format below), `lvm6_qblob_rel_len` (RELQBIN's length) and
`lvm6_qblob_rel_keccak` (RELQBIN's Keccak-256). `prover setup` rebuilds RELQBIN from the two, checks the hash and
writes it to the setup directory (`r3typed::qbin::setup_rel`). Without `--rel` the delta is empty and the lengths are
zero (no inline set). The script decodes its own delta and checks that it gives RELQBIN before writing OUT.s.

Delta (`r3typed::qbin::undelta`): records `lit ‖ lit bytes ‖ len ‖ zz(src − prev)`, LEB128 naturals (`zz d = 2d`
for `d >= 0`, `−2d − 1` else), each appending `lit` literal bytes and then `len` bytes copied from QBIN at `src`;
`prev` is the end of the previous copy (0 at first). The data ends after a record with `len = 0`. The encoder is
greedy and deterministic: 16-byte windows of QBIN indexed at every 4th offset (first offset kept), each match
extended both ways.
"""
import sys

PER_LINE = 1024
PLAIN = frozenset(range(0x20, 0x7f)) - {0x22, 0x5c}

# ---------------------------------------------------------------------------------------------- Keccak-256

_RC = [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B,
       0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088,
       0x0000000080008009, 0x000000008000000A, 0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
       0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
       0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
_ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]
_M = (1 << 64) - 1


def _f(a):
    for rc in _RC:
        c = [a[x][0] ^ a[x][1] ^ a[x][2] ^ a[x][3] ^ a[x][4] for x in range(5)]
        d = [c[(x - 1) % 5] ^ (((c[(x + 1) % 5] << 1) | (c[(x + 1) % 5] >> 63)) & _M) for x in range(5)]
        a = [[a[x][y] ^ d[x] for y in range(5)] for x in range(5)]
        b = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                r = _ROT[x][y]
                b[y][(2 * x + 3 * y) % 5] = ((a[x][y] << r) | (a[x][y] >> (64 - r))) & _M if r else a[x][y]
        a = [[b[x][y] ^ ((~b[(x + 1) % 5][y]) & b[(x + 2) % 5][y]) for y in range(5)] for x in range(5)]
        a[0][0] ^= rc
    return a


def keccak256(data):
    rate = 136
    data = bytes(data) + b'\x01' + b'\0' * (-(len(data) + 1) % rate)
    data = data[:-1] + bytes([data[-1] | 0x80])
    a = [[0] * 5 for _ in range(5)]
    for o in range(0, len(data), rate):
        for i in range(rate // 8):
            a[i % 5][i // 5] ^= int.from_bytes(data[o + 8 * i:o + 8 * i + 8], 'little')
        a = _f(a)
    return b''.join(a[i % 5][i // 5].to_bytes(8, 'little') for i in range(4))

# ---------------------------------------------------------------------------------------------- the delta

K = 16


def _leb(v, out):
    while True:
        b, v = v & 127, v >> 7
        out.append(b | 128 if v else b)
        if not v:
            return


def delta(base, tgt):
    idx = {}
    for j in range(0, len(base) - K + 1, 4):
        idx.setdefault(base[j:j + K], j)
    out, i, lit, prev, n = bytearray(), 0, 0, 0, len(tgt)
    while i < n:
        j = idx.get(tgt[i:i + K]) if i + K <= n else None
        if j is None:
            i += 1
            continue
        b = 0
        while b < i - lit and j - b > 0 and tgt[i - b - 1] == base[j - b - 1]:
            b += 1
        s, js, e, je = i - b, j - b, i + K, j + K
        while e < n and je < len(base) and tgt[e] == base[je]:
            e, je = e + 1, je + 1
        d = js - prev
        _leb(s - lit, out)
        out += tgt[lit:s]
        _leb(e - s, out)
        _leb(2 * d if d >= 0 else -2 * d - 1, out)
        prev, i, lit = je, e, e
    _leb(n - lit, out)
    out += tgt[lit:n]
    _leb(0, out)
    _leb(0, out)
    return bytes(out)


def undelta(base, d):
    out, p, prev = bytearray(), 0, 0

    def rd():
        nonlocal p
        v = sh = 0
        while True:
            c = d[p]
            p += 1
            v |= (c & 127) << sh
            sh += 7
            if c < 128:
                return v
    while True:
        lit = rd()
        out += d[p:p + lit]
        p += lit
        ln, u = rd(), rd()
        if ln == 0:
            if p != len(d):
                raise SystemExit("qblob-asm: delta has trailing bytes")
            return bytes(out)
        src = prev + (u // 2 if u % 2 == 0 else -(u + 1) // 2)
        if src < 0 or src + ln > len(base):
            raise SystemExit("qblob-asm: delta copies outside the base")
        out += base[src:src + ln]
        prev = src + ln

# ---------------------------------------------------------------------------------------------- the assembly


def ascii_line(chunk):
    out = []
    for i, x in enumerate(chunk):
        if x in PLAIN:
            out.append(chr(x))
            continue
        nxt = chunk[i + 1] if i + 1 < len(chunk) else None
        # gas reads up to three DECIMAL-digit characters after the backslash as the octal number
        out.append('\\%03o' % x if nxt is not None and 0x30 <= nxt <= 0x39 else '\\%o' % x)
    return '.ascii "' + ''.join(out) + '"'


def blob(name, data, comment):
    n = len(data)
    data = data + b'\0' * (-n % 8)
    out = [comment, f'.section .rodata.{name},"a",@progbits', f".globl {name}", f".type {name},@object", ".p2align 6",
           f"{name}:"]
    for i in range(0, len(data), PER_LINE):
        out.append(ascii_line(data[i:i + PER_LINE]))
    out.append(f".size {name}, {len(data)}")
    return out


def word(name, v):
    return [f".globl {name}", f".type {name},@object", ".p2align 3", f"{name}:", f".quad {v}", f".size {name}, 8"]


def compact(path):
    data = open(path, 'rb').read()
    if len(data) < 8 or data[:7] != b'LVM6QC2' or data[7] not in (0, 17, 0x53):  # R9: byte 7 is the shape tag (0 = P18, 17 = P17; H7: 0x53 = P17S)
        raise SystemExit(f"qblob-asm: {path} is not a compact Q (magic {data[:8]!r})")
    return data


def main():
    args = sys.argv[1:]
    rel = None
    if "--rel" in args:
        k = args.index("--rel")
        rel = args[k + 1]
        del args[k:k + 2]
    src, dst = args
    data = compact(src)
    out = blob("lvm6_qblob", data,
               f"# lvm6 R8: the circuit Q, compact form ({len(data)} bytes, Keccak-256 of the text blob {data[8:40].hex()})\n"
               "# generated by tools/qblob-asm.py from `lvm6-prover qpack`; read by r3typed::qbin::embedded")
    out += word("lvm6_qblob_len", len(data))
    if rel is None:
        d, rn, rh = b'', 0, bytes(32)
    else:
        r = compact(rel)
        if r[7] != data[7]:
            raise SystemExit("qblob-asm: the relation Q's shape differs")
        d, rn, rh = delta(data, r), len(r), keccak256(r)
        if undelta(data, d) != r:
            raise SystemExit("qblob-asm: the delta does not round-trip")
    out += blob("lvm6_qblob_reld", d,
                f"# the relation circuit's compact form ({rn} bytes, Keccak-256 {rh.hex()}) as a delta ({len(d)} bytes)\n"
                "# against lvm6_qblob; rebuilt by `prover setup` (r3typed::qbin::setup_rel)")
    out += word("lvm6_qblob_reld_len", len(d))
    out += word("lvm6_qblob_rel_len", rn)
    out += ['.section .rodata.lvm6_qblob_rel_keccak,"a",@progbits', ".globl lvm6_qblob_rel_keccak",
            ".type lvm6_qblob_rel_keccak,@object", ".p2align 3", "lvm6_qblob_rel_keccak:",
            ".byte " + ",".join(f"0x{b:02x}" for b in rh), ".size lvm6_qblob_rel_keccak, 32"]
    out += ['.section .note.GNU-stack,"",@progbits', ""]
    with open(dst, 'w', newline='\n') as f:
        f.write("\n".join(out))


if __name__ == '__main__':
    main()
