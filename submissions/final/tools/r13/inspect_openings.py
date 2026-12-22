#!/usr/bin/env python3
"""Recover the R13 graded opening bytes from a public step-16 trace.

This is a wire-format diagnostic. It checks lengths, node addresses, the
projection of answers into each parent query, row coding and payload order.
It trusts the trace answers. Use audit/ for signatures and the challenge
verifier for the actual proof.
"""
from functools import reduce
from operator import xor
from pathlib import Path
import json
import sys

from opening_law import FRONT, TREES, graded_size

# First 32 columns of Lvm6.Subfield32.encode, in little-endian bit order.
BASIS = (
    0x0000000000000001, 0xb8c446ceee050a0a, 0xe59371a0b19f7702, 0x5c79d7311f0ac950,
    0x58ac9a23d208ac45, 0x507db9592f84844d, 0xad24c1983a866600, 0x5e15840fbae936c3,
    0xfcc2ab3699fc7c7d, 0x199a05ca03006052, 0xaf54807df1cabd91, 0x5eb72afd85025c89,
    0xae2f2da36409dd9a, 0xfb20ee9b22f7def3, 0xe9584eecc4a45719, 0x1e04433d5888d53b,
    0x4136253abfe763cc, 0xa00c96c8f614b0f7, 0x1dd8ddac15ac67a8, 0x405b386955231e9e,
    0xfe07faf285508130, 0x0bf4d53553e22d10, 0xec0bb6c37bfb4031, 0xb398486973503bc7,
    0xbf0c6b463a3ced69, 0x1f51dad88c98fb65, 0x05b339124a4e88f3, 0x42ecedebb5f2ae41,
    0x4acae9d1a60e1a70, 0xa125d8e2afb19a15, 0x0d5c41f1e166752e, 0x0b297761883bf096,
)
WIDTH = (32, 28, 26, 25, 24)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def le(b):
    return int.from_bytes(b, 'little')


def parse(data):
    n = le(data[:8])
    check(FRONT < n <= 61936 and len(data) <= 1 << 20, 'proof size')
    check(le(data[8+n:16+n]) == 1948, 'trace count')
    i, records = n+16, []
    for _ in range(1948):
        m = le(data[i:i+8])
        i += 8
        check(i+m+32 <= len(data), 'incomplete record')
        records.append((data[i:i+m], data[i+m:i+m+32]))
        i += m+32
    check(len(data)-i == 8+32*(133+16) and le(data[i:i+8]) == 31, 'signature framing')
    return data[8:n+8], records


def trimmed(d, width):
    return d[:24] + bytes(32-width) + d[56-width:]


def inspect(data):
    proof, trace = parse(data)
    at = FRONT
    rows = []
    for tree, (count, wire, widths, _) in enumerate(TREES):
        height = len(widths)
        lens = (32,) + widths
        raw, pad = (344, 0) if tree == 0 else (256, 104)
        start = next(i for i, (q, _) in enumerate(trace)
                     if len(q) == raw+pad+5 and q[-5] == 0xe4 and le(q[-4:]) >> 29 == tree)
        begin = at
        draws, nodes = [], {}

        def record(level, j):
            q, a = trace[start+level*count+j]
            depth = height-level
            pos = le(q[-4:]) - (tree << 29) - (1 << depth)
            tag = (0xf0 if level else 0xe0) + WIDTH.index(lens[depth])
            check(0 <= pos < (1 << depth) and q[-5] == tag, 'node header')
            return pos, q[:-5], a

        for j in range(count):
            pos, q, ans = record(0, j)
            draws.append(pos)
            check(len(q) == raw+pad and q[:pad] == bytes(pad), 'leaf size or pad')
            row = q[pad:]
            if pos in nodes:
                check(nodes[pos] == ans and trace[start+draws.index(pos)][0][:-5] == q,
                      'repeated leaf')
                continue
            nodes[pos] = ans
            b = proof[at:at+wire]
            check(len(b) == wire, 'missing leaf')
            if tree == 0:
                # One subfield word, five zero words, then 37 ordinary words.
                val = le(b[:4])
                w = reduce(xor, (v for k, v in enumerate(BASIS) if val >> k & 1), 0)
                check(row == w.to_bytes(8, 'little') + bytes(40) + b[4:], 'compact row')
            else:
                # The last tree recovers its last 16 bytes in the verifier.
                check(row[:wire] == b, 'wire row')
            at += wire
        row_bytes = at-begin
        labels = 0
        for level, width in enumerate(reversed(widths), 1):
            known = {p: trimmed(ans, width) for p, ans in nodes.items()}
            parents = {}
            for j, draw in enumerate(draws):
                parent, q, ans = record(level, j)
                child = draw >> (level-1)
                check(parent == child >> 1 and len(q) == 64, 'wrong path')
                check(parents.setdefault(parent, ans) == ans, 'parent answer')
                for p in (child, child ^ 1):
                    off = (p & 1)*32
                    d = q[off:off+32]
                    check(d == trimmed(d, width), 'padding')
                    if p not in known:
                        check(p != child and proof[at:at+width] == d[:24]+d[56-width:],
                              'sibling label')
                        known[p] = d
                        labels += 1
                        at += width
                    check(known[p] == d, 'inconsistent child')
            nodes = parents
        check(set(nodes) == {0} and at-begin == graded_size(draws, wire, widths),
              'root or graded length')
        rows.append(dict(tree=tree, draws=count, unique=len(set(draws)), offset=begin,
                         rows=row_bytes, labels=labels, siblings=at-begin-row_bytes,
                         total=at-begin))
    check(at == len(proof), 'unexpected proof length')
    return dict(proof=at, signed=len(data), fixed=FRONT, openings=rows)


if __name__ == '__main__':
    if len(sys.argv) == 1:
        sys.exit('usage: python3 inspect_openings.py out16.signed [...]')
    for path in sys.argv[1:]:
        print(json.dumps(inspect(Path(path).read_bytes())))
