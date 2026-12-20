#!/usr/bin/env python3
"""Structural equality of two assembled tiers modulo alignment padding (v2 of the check).

usage: sameinsn.py A.dis B.dis      (objdump -dr --no-show-raw-insn -w output of each object)
exit 0 iff the section lists are equal and every section's normalized instruction list is equal.

Per section: the instruction list with padding NOPs removed (mnemonic nop/nopw/nopl, or `xchg %ax,%ax`, after any
data16/cs prefixes); every inline relocation (`<off>: R_X86_64_<type> <sym+addend>`, read from the whole line before
the `#` comment is split off) is kept as (type, symbol+addend) and the operand it patches is replaced by RELTGT; any
other branch, call or RIP-relative target inside the section is replaced by the index (in the NOP-free list) of the
instruction at that address (a removed NOP maps to the next kept instruction). Also counts relocations per side.
"""
import re, sys
from collections import OrderedDict

SEC = re.compile(r'^Disassembly of section (\S+):')
INS = re.compile(r'^\s*([0-9a-f]+):\s+(.*)$')
RELI = re.compile(r'\s*\b[0-9a-f]+: (R_X86_64_\S+)\s+(\S+)')
TGT = re.compile(r'\b([0-9a-f]+) <([^>]+)>')
NOPM = {'nop', 'nopw', 'nopl'}
PCREL = {'R_X86_64_PC32', 'R_X86_64_PLT32', 'R_X86_64_GOTPCREL', 'R_X86_64_GOTPCRELX', 'R_X86_64_REX_GOTPCRELX', 'R_X86_64_PC64', 'R_X86_64_GOTPC32', 'R_X86_64_TLSGD', 'R_X86_64_TLSLD', 'R_X86_64_GOTTPOFF', 'R_X86_64_PC8', 'R_X86_64_PC16'}
MIXED = [0]


def parse(path):
    secs = OrderedDict()
    cur = None
    with open(path) as f:
        for line in f:
            line = line.rstrip('\n')
            m = SEC.match(line)
            if m:
                cur = secs.setdefault(m.group(1), [])
                continue
            if cur is None:
                continue
            m = INS.match(line)
            if not m:
                continue
            body = m.group(2)
            rels = RELI.findall(body)
            body = RELI.sub('', body)
            text, _, cmt = body.partition('#')
            cur.append([int(m.group(1), 16), text.strip(), rels, cmt.strip()])
    return secs


def is_nop(text):
    toks = text.split()
    while toks and toks[0] in ('data16', 'cs', 'ds', 'es', 'ss', 'rex.W', 'rex'):
        toks = toks[1:]
    if not toks:
        return False
    if toks[0] in NOPM:
        return True
    return toks[0] == 'xchg' and len(toks) == 2 and toks[1] == '%ax,%ax'


def normalize(ins):
    idx = {}
    k = 0
    for x in ins:
        idx[x[0]] = k
        if not is_nop(x[1]):
            k += 1
    out = []
    nrel = 0
    for addr, text, rels, cmt in ins:
        if is_nop(text):
            continue
        nrel += len(rels)
        pcrel = any(a in PCREL for a, b in rels)
        if rels and ('(%rip)' not in text or pcrel):
            # the relocation patches the branch/RIP-relative field (or there is no RIP operand)
            t = TGT.sub('RELTGT', text)
            t = re.sub(r'-?0x[0-9a-f]+\(%rip\)', 'RELTGT(%rip)', t)
            t += ' ' + ' '.join(f'REL({a},{b})' for a, b in rels)
        elif rels:
            # a relocation on another field (immediate) and an assembler-resolved RIP operand: map the RIP target
            MIXED[0] += 1
            t = re.sub(r'-?0x[0-9a-f]+\(%rip\)', 'D(%rip)', text)
            mm = TGT.search(cmt)
            if mm:
                a = int(mm.group(1), 16)
                t += f' ->@{idx[a]}' if a in idx else f' -><{mm.group(2)}>'
            t += ' ' + ' '.join(f'REL({a},{b})' for a, b in rels)
        else:
            def sub(m):
                a = int(m.group(1), 16)
                return f'@{idx[a]}' if a in idx else f'<{m.group(2)}>'
            t = TGT.sub(sub, text)
            if '(%rip)' in t:
                t = re.sub(r'-?0x[0-9a-f]+\(%rip\)', 'D(%rip)', t)
                mm = TGT.search(cmt)
                if mm:
                    a = int(mm.group(1), 16)
                    t += f' ->@{idx[a]}' if a in idx else f' -><{mm.group(2)}>'
        out.append(t)
    nops = len(ins) - len(out)
    return out, nops, nrel


def main():
    a, b = parse(sys.argv[1]), parse(sys.argv[2])
    bad = 0
    if list(a) != list(b):
        sa, sb = set(a), set(b)
        print('section lists differ: only A', sorted(sa - sb)[:5], 'only B', sorted(sb - sa)[:5])
        bad += len(sa ^ sb) + (0 if sa ^ sb else 1)
    diff = nins = nopa = nopb = rela = relb = 0
    for s in a:
        if s not in b:
            continue
        na, xa, ra = normalize(a[s])
        nb, xb, rb = normalize(b[s])
        nopa += xa; nopb += xb; rela += ra; relb += rb
        nins += len(na)
        if na != nb:
            diff += 1
            if diff <= 5:
                for i, (p, q) in enumerate(zip(na, nb)):
                    if p != q:
                        print('DIFF', s, i, p, '|', q)
                        break
                else:
                    print('DIFF', s, 'length', len(na), len(nb))
    print(f'sections {len(a)} / {len(b)} (section lists equal: {list(a) == list(b)}); instructions compared {nins}; '
          f'relocations A {rela} B {relb}; instructions with a relocation on a non-RIP field and a resolved RIP operand '
          f'{MIXED[0]}; NOPs A {nopa} B {nopb}; differing sections {diff}')
    sys.exit(1 if (diff or bad) else 0)


if __name__ == '__main__':
    main()
