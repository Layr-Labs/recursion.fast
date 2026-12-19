#!/usr/bin/env python3
"""classify2.py: HQ1's page classifier for the pinned re-solve (T-a). rf-exporter tools/classify.py (class
inheritance through QxWmap word maps) extended to a CHANGED program and to the v4c inline set.

  classify2.py CARRY_IN.json WMAP_OLD.bin WMAP_NEW.bin OUT_IN.json [options]

CARRY_IN: a placer-in.json whose page classes hold for (old layout, old program) BEFORE inlining
          (campaign/coproc/exporter/placer/i2p6_in.json for the shipped i2p6 layout).
Options:
  --align ALIGN.json     tools/progalign.py output: old -> new K cells of the glue blocks 96.. (cells below its S are
                         identical in both programs). Without it the K cells are matched by index (same program).
  --aux OLD.txt NEW.txt  QxWmap2's aux side files. Aux blocks are matched by index (new blocks are appended), operands
                         by position; the operands of a block whose (l, operand count) changed get no positional identity.
  --inl SET.json         the inline set of the NEW (layout, program): {"items": [[y, x, k], ...]}. An inlined word is
                         zero in both copies (the prover zeroes inlined words in z), key 'Z'.
  --refs OLD.bin NEW.bin qxinlsrc dumps (section 1 = rowsKG entries): the com words some entry names. A new word that
                         is referenced while its old identity was NOT referenced by the old program (or has none) is
                         "newly live": its inherited 'Z'/'B' key is not trusted, it becomes new ('U' or 'NB').
  --bits NEW.blob        ExportBlob of the new (layout, program): words defined by POWBITS / BITS / BOUT(k = 2) are
                         bit-valued; a new or newly live word among them gets key ('B', c, y) instead of ('U', c, y).
  --taint TAINT.json     tools/taint.py output: words of old cells whose value now depends on a new or re-pointed
                         row. Their inherited key is dropped unless it is 'W' (they become 'U': unique, wide).
  --mzw N                geometry.max_zero_words of the output (default: CARRY_IN's).
  --free FREE.json       free_fixed runs of the output (default: CARRY_IN's).
  --dump PREFIX          write PREFIX.census.json (per half-slot counts, new/newly-live words, pages gained/lost).

Keys, page classes and share entries are classify.py's (see its docstring); 'U' = unique wide word of this copy.
"""
import json
import struct
import sys
from array import array
from collections import defaultdict, Counter

NONE = 0xFFFFFFFF
PAGE = 64


def read_wmap(path):
    b = open(path, 'rb').read()
    nk, ne, na = struct.unpack_from('<3I', b, 0)
    a = array('I')
    a.frombytes(b[12:12 + 4 * (nk + 2 * ne + na)])
    return (nk, ne, na), a


def read_aux(path):
    out = []
    for l in open(path):
        w = l.split()
        out.append((int(w[2]), int(w[3])))        # (l, word operands a row set)
    return out


def refs_of(path):
    b = open(path, 'rb').read()
    tag, n = struct.unpack_from('<QQ', b, 0)
    assert tag == 1
    a = array('Q')
    a.frombytes(b[16:16 + 24 * n])
    s = set()
    for j in range(0, 3 * n, 3):
        s.add(a[j] // 4 // (1 << 20))
    return s


def bits_of(path):
    bits, sec = set(), None
    for l in open(path):
        w = l.split()
        if not w:
            continue
        if w[0].isalpha():
            sec = w[0]
            continue
        if sec == 'POWBITS':
            bits.update(range(int(w[1]), int(w[1]) + int(w[2])))
        elif sec == 'BITS':
            bits.update(map(int, w[2:]))
        elif sec == 'BOUT' and int(w[1]) == 2:
            bits.add(int(w[3]))
    return bits


def main():
    carry_in, wo_path, wn_path, out_path = sys.argv[1:5]
    av = sys.argv[5:]
    opt, i = {}, 0
    while i < len(av):
        n = 2 if av[i] in ('--aux', '--refs') else 1
        opt[av[i]] = av[i + 1:i + 1 + n]
        i += 1 + n
    L = json.load(open(carry_in))
    geo = dict(L['geometry'])
    if '--mzw' in opt:
        geo['max_zero_words'] = int(opt['--mzw'][0])
    free_fixed = json.load(open(opt['--free'][0])) if '--free' in opt else L['free_fixed']
    src_pages, rows, halves = geo['src_pages'], geo['rows'], set(geo['plane_halves'])
    com_words = src_pages * PAGE

    moved = [set(), set()]
    for p in L['pages']:
        if p['class'] != 'wide':
            raise SystemExit(f'unexpected carried class {p}')
        moved[p['copy']].add(p['page'])
    pair, cpage = set(), {}
    for e, s in enumerate(L['share']):
        if s['kind'] == 'pair':
            pair.add(s['page'])
        else:
            for c, p in s['members']:
                cpage[(c, p)] = e

    def plane(page):
        return (page * PAGE) // rows in halves

    def lkey(c, y):
        p = y // PAGE
        if p not in moved[c]:
            return ('B', c, y) if plane(p) else 'Z'
        if (c, p) in cpage:
            return ('C', cpage[(c, p)], y % PAGE)
        if p in pair:
            return ('P', y)
        return ('W', c, y)

    (nko, neo, nao), vo = read_wmap(wo_path)
    (nkn, nen, nan), vn = read_wmap(wn_path)
    if neo or nen:
        raise SystemExit('E cells present: not handled')
    # ---- identities: (old word | None, new word)
    ids = []
    if '--align' in opt:
        A = json.load(open(opt['--align'][0]))
        S, ca, cn, o2n = A['S'], A['ca'], A['cn'], A['o2n']
        cmap = {}
        for i, j in enumerate(o2n):
            if ca[i] >= 0:
                assert j >= 0 and cn[j] >= 0
                cmap[ca[i]] = cn[j]
        assert sorted(cmap) == list(range(S, nko)), 'old glue cells not covered by the alignment'
        assert all(S <= v < nkn for v in cmap.values()) and len(set(cmap.values())) == len(cmap)
        img = set(cmap.values())
        for n in range(S):
            ids.append((vo[n], vn[n]))
        for n in range(S, nko):
            ids.append((vo[n], vn[cmap[n]]))
        newcells = [n for n in range(S, nkn) if n not in img]
        for n in newcells:
            ids.append((NONE, vn[n]))
        print(f'K cells old {nko} new {nkn}; identical below {S}; glue cells mapped {len(cmap)}, new cells {len(newcells)}')
    else:
        if nko != nkn:
            raise SystemExit(f'K cell counts differ ({nko}, {nkn}): give --align')
        for n in range(nko):
            ids.append((vo[n], vn[n]))
    ao, an = vo[nko:], vn[nkn:]
    if '--aux' in opt:
        xo, xn = read_aux(opt['--aux'][0]), read_aux(opt['--aux'][1])
        assert sum(k << l for l, k in xo) == nao and sum(k << l for l, k in xn) == nan
        io = jn = 0
        changed = added = 0
        for b in range(len(xn)):
            ln, kn = xn[b]
            szn = kn << ln
            if b < len(xo):
                lo, ko = xo[b]
                szo = ko << lo
                if (lo, ko) == (ln, kn):
                    for t in range(szn):
                        ids.append((ao[io + t], an[jn + t]))
                else:
                    changed += 1
                    # a resized block: no positional identity (its operands' K-cell identities, if any, are kept;
                    # the rest are new words, classified by --bits)
                    for t in range(szn):
                        ids.append((NONE, an[jn + t]))
                io += szo
            else:
                added += 1
                for t in range(szn):
                    ids.append((NONE, an[jn + t]))
            jn += szn
        assert len(xo) <= len(xn) and io == nao and jn == nan
        print(f'aux blocks old {len(xo)} new {len(xn)}: resized {changed}, appended {added}')
    else:
        if nao != nan:
            raise SystemExit(f'aux operand counts differ ({nao}, {nan}): give --aux')
        ids.extend(zip(ao, an))

    noid_kept, confl = 0, []
    inv, conflicts = {}, 0          # new com word -> old com word (None: no old com identity)
    for a, b in ids:
        if b == NONE or b >= com_words:
            continue
        la = a if (a != NONE and a < com_words) else None
        if b in inv and inv[b] != la:
            if la is None:
                noid_kept += 1                 # a word with an old identity is also named by a new cell/operand
                continue
            if inv[b] is None and '--align' in opt:
                noid_kept += 1
            else:
                conflicts += 1
                if len(confl) < 20:
                    confl.append((b, inv[b], la))
        inv[b] = la
    print(f'identities {len(ids)}; new com words with an identity {len(inv)}; conflicts {conflicts}; '
          f'without an old com word {sum(1 for v in inv.values() if v is None)}; identity kept over a no-identity '
          f'naming {noid_kept}; first conflicts (new, old1, old2) {confl}')

    inl = set()
    if '--inl' in opt:
        inl = {t[0] for t in json.load(open(opt['--inl'][0]))['items']}
        print(f'inline set {len(inl)} words; of them com words with an identity {sum(1 for y in inl if y in inv)}')
    live = None
    if '--refs' in opt:
        ro, rn = refs_of(opt['--refs'][0]), refs_of(opt['--refs'][1])
        live = {y for y, o in inv.items() if y in rn and (o is None or o not in ro)}
        print(f'referenced com words old {sum(1 for y in ro if y < com_words)} new {sum(1 for y in rn if y < com_words)}; '
              f'newly live {len(live)} (with an old identity {sum(1 for y in live if inv[y] is not None)})')
    bits = bits_of(opt['--bits'][0]) if '--bits' in opt else set()
    taint = set()
    if '--taint' in opt:
        T = json.load(open(opt['--taint'][0]))
        taint = set(T['rewired']) | set(T['downstream'])
        print(f'tainted words (re-pointed rows and their dependants) {len(taint)}; inlined among them {len(taint & inl)}')

    stat = Counter()

    def nkey(c, y2):
        if y2 not in inv:
            return 'Z'
        if y2 in inl:
            return 'Z'
        o = inv[y2]
        if o is None or (live is not None and y2 in live):
            k0 = None if o is None else lkey(c, o)
            if k0 is not None and k0[0] == 'W':
                return k0                      # newly referenced, but carried as a unique wide word already
            if c == 0:
                stat[('new' if o is None else 'newly live ' + (k0 if k0 == 'Z' else k0[0])) +
                     (' bit' if y2 in bits else ' wide')] += 1
            return ('B', c, ('n', y2)) if y2 in bits else ('U', c, y2)
        k0 = lkey(c, o)
        if y2 in taint and (k0 == 'Z' or k0[0] != 'W'):
            if c == 0:
                stat['tainted ' + (k0 if k0 == 'Z' else k0[0])] += 1
            return ('U', c, y2)                # value depends on a new or re-pointed row: inherit nothing
        return k0

    pages_out, sig_groups = [], defaultdict(list)
    census = defaultdict(int)
    perhalf = defaultdict(Counter)
    newpages = defaultdict(list)
    for c in (0, 1):
        for p in range(src_pages):
            keys = [nkey(c, p * PAGE + k) for k in range(PAGE)]
            if all(k == 'Z' for k in keys):
                census[(c, 'zero')] += 1
                continue
            if plane(p) and all(k == 'Z' or k[0] == 'B' for k in keys):
                census[(c, 'bit')] += 1
                perhalf[c][(p * PAGE // rows, 'bit')] += 1
                continue
            census[(c, 'wide')] += 1
            perhalf[c][(p * PAGE // rows, 'wide')] += 1
            pages_out.append({'copy': c, 'page': p, 'class': 'wide'})
            if any(k != 'Z' and k[0] == 'U' for k in keys):
                newpages[c].append(p)
            if not any(k != 'Z' and k[0] in 'WUB' for k in keys):
                sig_groups[tuple(keys)].append((c, p))
    share, g = [], 1
    for members in sig_groups.values():
        if len(members) < 2:
            continue
        ms = sorted(members)
        if len(ms) == 2 and ms[0][0] == 0 and ms[1][0] == 1 and ms[0][1] == ms[1][1]:
            share.append({'kind': 'pair', 'page': ms[0][1]})
        else:
            share.append({'kind': 'const', 'group': g, 'members': [list(m) for m in ms]})
            g += 1
    out = {'version': 1, 'geometry': geo, 'free_fixed': free_fixed, 'pages': pages_out, 'share': share}
    json.dump(out, open(out_path, 'w'))
    npair = sum(1 for s in share if s['kind'] == 'pair')
    print('census', dict(census), f'pair {npair} const {len(share) - npair}',
          f'const pages {sum(len(s["members"]) for s in share if s["kind"] == "const")}', dict(stat))
    for c in (0, 1):
        print(f'copy {c} wide pages per half-slot', sorted((h, n) for (h, k), n in perhalf[c].items() if k == 'wide'),
              '; pages holding a U word', len(newpages[c]))
    if '--dump' in opt:
        json.dump({'census': {f'{c}:{k}': v for (c, k), v in census.items()},
                   'perhalf': {str(c): {f'{h}:{k}': v for (h, k), v in perhalf[c].items()} for c in (0, 1)},
                   'pages_with_U': {str(c): newpages[c] for c in (0, 1)},
                   'newly_live': sorted(live) if live is not None else None,
                   'no_old_identity': sorted(y for y, o in inv.items() if o is None)},
                  open(opt['--dump'][0] + '.census.json', 'w'))


if __name__ == '__main__':
    main()
