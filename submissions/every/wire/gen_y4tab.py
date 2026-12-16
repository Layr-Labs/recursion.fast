#!/usr/bin/env python3
"""gen_y4tab.py SPEC.json LAYOUT.inc OUT.h [W_FILE ...]

Emit `y4tab.h`, the tables of the Y4 transport (`iowrap.c`, `y4conv.h`), from `wire-spec.json`:

  "derived": [[logical_word, W_stored_index, trace_src], ...]   the stored words Y4 leaves out
                                                                 and the verifier's queries repeat
  "zero":    [[first_W_stored_index, count], ...]                 the stored words Y4 leaves out
                                                                 because they are zero (the stored
                                                                 word of the lane values outside
                                                                 the digest)
  "ck_src":  the offset of the checkpoint (the answer of trace entry 948) from the first trace entry
  "stored_W", "stored_Y": the stored-word counts of both layouts

and from `layout.inc` (W's sizes). Nothing else is assumed about the derived words but what is
asserted below: they come in adjacent pairs (one 16-byte field element each), adjacent in the trace
too, and none of them overlaps the checkpoint's source; their sources may lie before it or after
it. RF_SRC_END is where the last of all these sources ends (from the first trace entry): Y4 -> W
reads the trace up to there and no further, and the in-place moves are proved on exactly that much
of a file. Each W_FILE given (a signed proof in the W layout) is checked against the tables: the
checkpoint's offset, every derived word inside one query and equal to its trace bytes, the zero runs zero; the trace entries that hold the derived words are printed.
The header does not depend on the W_FILEs.
"""
import bisect
import hashlib
import json
import re
import struct
import sys

CK_BYTES = 32
CK_ENTRY = 948
SIG_TAIL = 8 + 4768     # u64 j, 133 chain values, 16 siblings (harness/FORMAT.md)


def main():
    spec_path, layout_path, out_path, samples = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]
    raw = open(spec_path, "rb").read()
    spec = json.loads(raw)
    layout = dict((k, int(v)) for k, v in re.findall(r"^#define\s+(\w+)\s+(\d+)\s*$", open(layout_path).read(), re.M))
    der = sorted((tuple(x) for x in spec["derived"]), key=lambda d: d[2])      # by trace_src
    w_stored, y_stored, ck_src = spec["stored_W"], spec["stored_Y"], spec["ck_src"]
    stream_off, w_stream, w_f = layout["STREAM_OFFSET"], layout["STREAM_BYTES"], layout["PROOF_BYTES"]
    y_stream = w_stream
    payload = w_f - layout["SHORT_BYTES"]
    assert 8 * w_stored == stream_off and stream_off + w_stream == layout["SHORT_BYTES"]
    zruns = [tuple(z) for z in spec.get("zero", [])]
    zero = [i for a, n in zruns for i in range(a, a + n)]
    assert len(der) + len(zero) == w_stored - y_stored and len(der) % 2 == 0
    assert all(0 < n < 65536 for _, n in zruns) and zruns == sorted(zruns)
    idx = [d[1] for d in der]
    assert len(set(zero)) == len(zero) and not set(zero) & set(idx)
    assert all(0 <= i < w_stored and i < 65536 for i in zero)
    src = [d[2] for d in der]
    assert len(set(idx)) == len(idx) and 0 <= min(idx) and max(idx) < w_stored and max(idx) < 65536
    for k in range(0, len(der), 2):     # field elements: two adjacent words, adjacent in the trace too
        assert der[k + 1][0] == der[k][0] + 1 and idx[k + 1] == idx[k] + 1 and src[k + 1] == src[k] + 8
    for k in range(len(der) - 1):       # the walk of rf_trace_ok takes them in this order
        assert src[k] + 8 <= src[k + 1]
    # a source is part of a query and the checkpoint is an answer: they cannot overlap. Sources after
    # the checkpoint are allowed; what Y4 -> W reads of the trace then ends with the last of them.
    assert all(s + 8 <= ck_src or ck_src + CK_BYTES <= s for s in src) and 0 <= src[0]
    src_end = max(ck_src + CK_BYTES, src[-1] + 8)
    assert src_end < 1 << 32
    runs, w = [], 0                     # the kept runs of W's stored words
    for i in sorted(idx + zero) + [w_stored]:
        if i > w:
            runs.append((w, i - w))
        w = i + 1
    assert sum(n for _, n in runs) == y_stored and all(n < 65536 for _, n in runs)
    y_f = 8 * y_stored + CK_BYTES + y_stream + payload
    delta = w_f - y_f
    assert delta == 8 * (len(der) + len(zero)) - CK_BYTES + (w_stream - y_stream) and delta >= 8

    # Y4 -> W in place (rf_y_expand): the beginning of the Y4 file sits `delta` bytes into a buffer, so
    # that the payload, the trace and all that follows are already where the W file has them. Only the
    # stored words and the stream move; the moves overlap, so their order matters: those towards higher
    # addresses first, from the top down, then those towards lower addresses, from the bottom up.
    head = 8 + w_f
    y_prefix = 8 + y_f + 8 + src_end      # RF_Y_PREFIX: all that Y4 -> W reads of a file
    mv, yk = [], 0
    for first, cnt in runs:
        if 8 + 8 * first != delta + 8 + 8 * yk:
            mv.append((8 + 8 * first, delta + 8 + 8 * yk, 8 * cnt))
        yk += cnt
    mv.append((8 * w_stored + 8, delta + 8 + 8 * y_stored + CK_BYTES, y_stream))
    assert delta + 8 + 8 * y_stored + CK_BYTES + y_stream == 8 + 8 * w_stored + w_stream    # the payload stays
    mv = [m for m in mv if m[0] != m[1]]
    mv = sorted((m for m in mv if m[0] > m[1]), reverse=True) + sorted(m for m in mv if m[0] < m[1])
    # the proof of the order: run the moves on a buffer that holds, at each byte, where the byte came
    # from (the first y_prefix bytes of a Y4 file, `delta` bytes in), and compare with the definition
    # of the W layout. The moves stay in front of the payload, so they never touch the trace, where the
    # derived words are read afterwards; the buffer ends with the prefix, so a source beyond it (or a
    # move that reads beyond it) would fail here.
    assert all(8 <= to and to + cnt <= 8 + 8 * w_stored + w_stream and frm + cnt <= delta + 8 + y_f - payload
               for to, frm, cnt in mv)
    buf = ["H"] * 8 + [None] * (delta - 8) + list(range(y_prefix))
    for to, frm, cnt in mv:
        buf[to:to + cnt] = buf[frm:frm + cnt]              # memmove
    zs = 8 + 8 * w_stored + y_stream
    buf[zs:zs + w_stream - y_stream] = ["Z"] * (w_stream - y_stream)
    for a, n in zruns:
        buf[8 + 8 * a:8 + 8 * (a + n)] = ["Z"] * (8 * n)   # memset
    for _, i, s_ in der:
        buf[8 + 8 * i:16 + 8 * i] = buf[head + 8 + s_:head + 16 + s_]
    removed = dict((i, s_) for _, i, s_ in der)
    zset = set(zero)
    want, yk = ["H"] * 8, 0
    for wi in range(w_stored):
        if wi in zset:
            want += ["Z"] * 8
        elif wi in removed:
            want += [8 + y_f + 8 + removed[wi] + j for j in range(8)]
        else:
            want += [8 + 8 * yk + j for j in range(8)]
            yk += 1
    want += [8 + 8 * y_stored + CK_BYTES + i for i in range(y_stream)] + ["Z"] * (w_stream - y_stream)
    want += [p - delta for p in range(len(want), delta + y_prefix)]
    assert yk == y_stored and len(buf) == len(want) and buf == want

    ents = None
    for path in samples:                # optional: the tables against real W files
        d = open(path, "rb").read()
        assert struct.unpack_from("<Q", d, 0)[0] == w_f, path
        m = struct.unpack_from("<Q", d, 8 + w_f)[0]
        t0 = 8 + w_f + 8
        o, q = t0, []
        for _ in range(m):
            ql = struct.unpack_from("<Q", d, o)[0]
            q.append((o + 8 - t0, ql))
            o += 8 + ql + 32
        assert o + SIG_TAIL == len(d), path
        assert q[CK_ENTRY][0] + q[CK_ENTRY][1] == ck_src, path
        starts, e = [a for a, _ in q], []
        for _, i, s in der:
            k = bisect.bisect_right(starts, s) - 1
            assert k >= 0 and q[k][0] <= s and s + 8 <= q[k][0] + q[k][1], (path, k, s)
            assert d[8 + 8 * i:16 + 8 * i] == d[t0 + s:t0 + s + 8], (path, i)
            e.append(k)
        assert ents in (None, e), path
        ents = e
        assert d[8 + stream_off + y_stream:8 + stream_off + w_stream] == bytes(w_stream - y_stream), path
        for a, n in zruns:
            assert d[8 + 8 * a:8 + 8 * (a + n)] == bytes(8 * n), (path, a)

    o = []
    o.append("/* y4tab.h: tables of the Y4 transport. Generated by gen_y4tab.py from wire-spec.json")
    o.append(f"   (sha256 {hashlib.sha256(raw).hexdigest()}) and layout.inc; do not edit. */")
    for k, v in (("RF_W_F", w_f), ("RF_Y_F", y_f), ("RF_W_STORED", w_stored), ("RF_Y_STORED", y_stored),
                 ("RF_W_STREAM", w_stream), ("RF_Y_STREAM", y_stream), ("RF_CK_BYTES", CK_BYTES),
                 ("RF_PAYLOAD", payload), ("RF_CK_ENTRY", CK_ENTRY), ("RF_CK_SRC", ck_src), ("RF_SRC_END", src_end),
                 ("RF_SIG_TAIL", SIG_TAIL), ("RF_NDER", len(der)), ("RF_NZERO", len(zruns)), ("RF_NRUN", len(runs)),
                 ("RF_NMV", len(mv))):
        o.append(f"#define {k} {v}")
    o.append("/* RF_CK_SRC: the checkpoint's source, the answer of trace entry RF_CK_ENTRY, as an offset from the first")
    o.append("   trace entry. RF_SRC_END: where the last of the sources ends (the checkpoint's or a derived word's): what")
    o.append("   Y4 -> W reads of the trace. */")
    o.append("/* a stored word of W that Y4 leaves out: its index among W's stored words, and the offset from the")
    o.append("   first trace entry of the 8 trace bytes that repeat it (inside a query); in the order of the trace */")
    o.append("struct rf_der { unsigned short w; unsigned src; };")
    o.append("static const struct rf_der rf_der[RF_NDER] = {")
    for k in range(0, len(der), 6):
        o.append("    " + " ".join(f"{{{idx[j]}, {src[j]}}}," for j in range(k, min(k + 6, len(der)))))
    o.append("};")
    o.append("/* the runs of W's stored words that Y4 leaves out because they are zero: first word, count */")
    o.append("struct rf_zero { unsigned short w, n; };")
    o.append("static const struct rf_zero rf_zero[RF_NZERO] = {")
    o.append("    " + " ".join(f"{{{a}, {n}}}," for a, n in zruns))
    o.append("};")
    o.append("/* the runs of W's stored words that Y4 keeps: first word, count */")
    o.append("struct rf_run { unsigned short w, n; };")
    o.append("static const struct rf_run rf_run[RF_NRUN] = {")
    for k in range(0, len(runs), 6):
        o.append("    " + " ".join(f"{{{a}, {n}}}," for a, n in runs[k:k + 6]))
    o.append("};")
    o.append("/* Y4 -> W in place (rf_y_expand in y4conv.h): with the Y4 file RF_W_F - RF_Y_F bytes into a buffer,")
    o.append("   the memmoves (to, from, bytes; offsets in the buffer) that put W's stored words and stream in")
    o.append("   place, in an order in which no move overwrites bytes a later one reads (checked by the generator")
    o.append("   on the first 8 + RF_Y_F + 8 + RF_SRC_END bytes of a file; no move reaches the payload or the trace) */")
    o.append("struct rf_mv { unsigned dst, src, len; };")
    o.append("static const struct rf_mv rf_mv[RF_NMV] = {")
    for k in range(0, len(mv), 3):
        o.append("    " + " ".join(f"{{{to}, {frm}, {cnt}}}," for to, frm, cnt in mv[k:k + 3]))
    o.append("};")
    open(out_path, "w").write("\n".join(o) + "\n")
    print(f"gen_y4tab: {len(der)} derived words ({sum(s > ck_src for s in src)} with the source after the checkpoint), "
          f"{len(zero)} zero words, {len(runs)} kept runs, W {w_f} B, Y4 {y_f} B (delta {delta}), prefix {y_prefix} B, "
          f"{len(mv)} in-place moves (order checked), {len(samples)} sample files checked", file=sys.stderr)
    if ents:
        print(f"gen_y4tab: in the samples the derived words lie in the queries of trace entries {sorted(set(ents))}", file=sys.stderr)


if __name__ == "__main__":
    main()
