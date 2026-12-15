#!/usr/bin/env python3
"""Independent check of the shape-B 224-bit bipartite Merkle layout (build H) on a real signed final proof.

Written from results/r3-bip-terminal-lean/WIRE.md alone (no Rust builder is imported or called):

  - oracle O(q) = Keccak-256(k || q) (original Keccak padding 0x01 .. 0x80, rate 136);
  - trim(d): digest bytes 24..27 set to zero;
  - leaves: L0 the 237-byte projected leaf (ends in 0x01), L1/L2 row || 0x00 (257 / 513 bytes);
  - node at level l (l = 0 is the parent of two leaves): trim(cur) || trim(sib) if the position bit is 0,
    trim(sib) || trim(cur) if 1, then 0x01 (65 B) on even l, 0x02 0x02 (66 B) on odd l;
  - the payload sends, per level and opening in order, each sibling not already known as one 28-byte label
    d[0..24] || d[28..32]; the cap (one full 32-byte root per level) sits in the front.

The signed-proof file (harness/FORMAT.md) carries pi and V's trace tr (query, answer pairs). This script reads the
Merkle queries from tr and checks, with its own Keccak: every recorded Merkle answer, the exact byte layout of every
leaf and node query, that each node query hashes the previous answer's trimmed digest on the side its position bit
says, that shared nodes agree, that the siblings V needs are exactly the 28-byte labels found contiguously in pi in
WIRE.md order, and that each level's climbed root (untrimmed) equals a 32-byte cap in pi's front. It also checks that
no other query has a tagged length (65, 66, 237, 257, 513).

Usage: check_bip.py FULL6_SIGNED_FILE (--key HEX | --meta META_TXT)
"""
import argparse
import sys

RATE = 136
MASK = (1 << 64) - 1
RC = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B,
    0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088,
    0x0000000080008009, 0x000000008000000A, 0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
    0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
]
ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]


def rol(v, n):
    return ((v << n) | (v >> (64 - n))) & MASK if n else v


def keccak_f(a):
    for rc in RC:
        c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        d = [c[(x - 1) % 5] ^ rol(c[(x + 1) % 5], 1) for x in range(5)]
        a = [a[i] ^ d[i % 5] for i in range(25)]
        b = [0] * 25
        for x in range(5):
            for y in range(5):
                b[y + 5 * ((2 * x + 3 * y) % 5)] = rol(a[x + 5 * y], ROT[x][y])
        a = [b[i] ^ (~b[(i % 5 + 1) % 5 + 5 * (i // 5)] & b[(i % 5 + 2) % 5 + 5 * (i // 5)]) for i in range(25)]
        a[0] ^= rc
    return a


def keccak256(msg):
    m = bytearray(msg)
    m.append(0x01)
    while len(m) % RATE:
        m.append(0)
    m[-1] |= 0x80
    st = [0] * 25
    for off in range(0, len(m), RATE):
        for i in range(RATE // 8):
            st[i] ^= int.from_bytes(m[off + 8 * i:off + 8 * i + 8], "little")
        st = keccak_f(st)
    return b"".join(st[i].to_bytes(8, "little") for i in range(4))


def trim(d):
    return d[:24] + b"\0\0\0\0" + d[28:]


def parse_file(b):
    o = 0

    def take(n):
        nonlocal o
        if n > len(b) - o:
            raise SystemExit("check_bip: truncated file")
        r = b[o:o + n]
        o += n
        return r

    u64 = lambda x: int.from_bytes(x, "little")
    pi = take(u64(take(8)))
    tr = []
    for _ in range(u64(take(8))):
        q = take(u64(take(8)))
        tr.append((q, take(32)))
    take(8 + 32 * (133 + 16))
    if o != len(b):
        raise SystemExit("check_bip: trailing bytes after the signature")
    return pi, tr


LEAF_LENS = {237: b"\x01", 257: b"\x00", 513: b"\x00"}
NODE_LENS = {65: b"\x01", 66: b"\x02\x02"}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("file")
    ap.add_argument("--key")
    ap.add_argument("--meta")
    a = ap.parse_args()
    if a.meta:
        a.key = next(l.split()[1] for l in open(a.meta) if l.startswith("key "))
    if not a.key:
        raise SystemExit("check_bip: --key or --meta")
    key = bytes.fromhex(a.key)
    assert len(key) == 32
    pi, tr = parse_file(open(a.file, "rb").read())
    fails = []

    def need(cond, what):
        if not cond:
            fails.append(what)

    # the Merkle batches: a run of equal-length tagged leaf queries, then path rounds of node queries
    i, batches, others = 0, [], 0
    while i < len(tr):
        q, _ = tr[i]
        if len(q) in LEAF_LENS:
            j = i
            while j < len(tr) and len(tr[j][0]) == len(q):
                j += 1
            k = j
            while k < len(tr) and len(tr[k][0]) in NODE_LENS:
                k += 1
            n, nodes = j - i, k - j
            need(nodes % n == 0, f"batch at {i}: {nodes} node queries for {n} leaves")
            batches.append((i, n, nodes // n))
            i = k
        else:
            need(len(q) not in NODE_LENS, f"query {i}: a stray node-length query ({len(q)} B)")
            others += 1
            i += 1
    need(len(batches) == 3, f"{len(batches)} Merkle batches, want 3 (L0, L1, L2)")

    search_from, label_offsets, total_labels = 0, [], 0
    for bi, (start, n, path) in enumerate(batches):
        leaves = tr[start:start + n]
        llen = len(leaves[0][0])
        for t, (q, ans) in enumerate(leaves):
            need(q.endswith(LEAF_LENS[llen]), f"L{bi} leaf {t}: tag {q[-1]:#04x}")
            need(keccak256(key + q) == ans, f"L{bi} leaf {t}: answer is not O(q)")
        cur = [ans for _, ans in leaves]
        pos = [0] * n
        sibs = []  # sibs[r][t] = the sibling half (trimmed) of opening t at level r
        for r in range(path):
            rows = tr[start + n + r * n:start + n + (r + 1) * n]
            tag = NODE_LENS[65] if r % 2 == 0 else NODE_LENS[66]
            nxt, srow = [], []
            for t, (q, ans) in enumerate(rows):
                need(len(q) == 64 + len(tag) and q[64:] == tag, f"L{bi} level {r} node {t}: {len(q)} B, tag {q[64:].hex()}")
                need(q[24:28] == b"\0" * 4 and q[56:60] == b"\0" * 4, f"L{bi} level {r} node {t}: untrimmed child")
                need(keccak256(key + q) == ans, f"L{bi} level {r} node {t}: answer is not O(q)")
                left, right, me = q[:32], q[32:64], trim(cur[t])
                if left == me:
                    bit, sib = 0, right
                elif right == me:
                    bit, sib = 1, left
                else:
                    fails.append(f"L{bi} level {r} node {t}: the current digest is on neither side")
                    bit, sib = 0, right
                pos[t] |= bit << r
                srow.append(sib)
                nxt.append(ans)
            sibs.append(srow)
            cur = nxt
        need(len(set(cur)) == 1, f"L{bi}: openings climb to {len(set(cur))} different roots")
        # node keys now known: shared nodes agree, and the labels follow WIRE.md's order
        labels = b""
        cur_at = [dict() for _ in range(path + 1)]
        digest = [ans for _, ans in leaves]
        for r in range(path + 1):
            for t in range(n):
                k = pos[t] >> r
                d = cur_at[r].setdefault(k, digest[t])
                need(d == digest[t], f"L{bi} level {r}: openings disagree on node {k}")
            if r == path:
                break
            known = set(cur_at[r])
            for t in range(n):
                s = (pos[t] >> r) ^ 1
                if s in cur_at[r]:
                    need(sibs[r][t] == trim(cur_at[r][s]), f"L{bi} level {r} node {t}: sibling {s} is not the batch's own node")
                if s not in known:
                    known.add(s)
                    labels += sibs[r][t][:24] + sibs[r][t][28:]
            digest = [tr[start + n + r * n + t][1] for t in range(n)]
        total_labels += len(labels) // 28
        at = pi.find(labels, search_from)
        need(at >= 0, f"L{bi}: its {len(labels) // 28} labels are not contiguous in pi in WIRE.md order")
        need(pi.count(labels) == 1, f"L{bi}: label block found {pi.count(labels)} times")
        label_offsets.append(at)
        if at >= 0:
            search_from = at + len(labels)
        root = cur[0]
        rat = pi.find(root)
        front_end = label_offsets[0] if label_offsets[0] >= 0 else len(pi)
        need(0 <= rat < front_end, f"L{bi}: climbed root {root.hex()[:16]} is not a cap in the front")
        print(f"L{bi}: {n} leaf queries of {llen} B, {path} levels, {len(labels) // 28} labels at pi[{at}..], "
              f"root {root.hex()[:16]} at pi[{rat}]")
    print(f"{sum(n * (1 + p) for _, n, p in batches)} Merkle queries, {others} other queries (no tagged length), "
          f"{total_labels} labels, |pi| {len(pi)}")
    if fails:
        for f in fails[:20]:
            print("FAIL", f)
        print(f"check_bip: FAIL ({len(fails)} problems)")
        return 1
    print("check_bip: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
