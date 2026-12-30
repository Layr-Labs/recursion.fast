#!/usr/bin/env python3
"""Shorten one CPU variant's assembly text without changing what it assembles to (packaging only).

  python3 -I tools/shrink-asm.py VARIANT IN.s OUT.s

IN.s is `tools/suffix-asm.py`'s output. Three rewrites, none of which touches an instruction, a data byte, an
alignment or the order of anything:

* every symbol the file DEFINES whose name is a Rust v0 mangling (`_R…_lvm_VARIANT`, about 150 characters each) is
  renamed `R<n>_lvm_VARIANT` (n in base 36, in order of definition) at every occurrence, as suffix-asm renames;
* the same mangled name inside a section name (`.text._R…`, `.text.unlikely._R…`, `.rodata._R…`, …) becomes
  `R<n>`, and an anonymous constant's label `.Lanon.<32 hex>.<k>` becomes `.La<m>`, in its section name too. The
  part of a section name before the symbol is kept, so the linker's placement rules (`.text.unlikely.*`, …) see the
  same classes, and distinct names stay distinct, so the object has the same sections in the same order;
* leading blanks of every line are dropped.

A section whose name ends in `_unlikely` keeps its name (the linker script places `.text.*_unlikely` by that ending),
`.pushsection` is read like `.section`, and a quoted section name holding a renamed symbol stops the build.

What changes in the object is its symbol and section-name string tables; the linked program is the same after
`strip`. The build checks what it can here (no clash of a new name with any token of the file, a one-to-one map);
`build-asm.sh --verify-shrink` links the unshortened files as well and compares the two programs after `strip`.

Why: the package's upload size. The three tiers are 100 MB of text; this pass takes about 10 % off their deflated size.
"""
import re
import sys

TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|[A-Za-z_.][\w.$]*')  # suffix-asm's: `$sym` (an immediate) is `$` and the token `sym`
LABEL = re.compile(r'^\s*("(?:[^"\\]|\\.)*"|[A-Za-z_.$][\w.$]*):')
SECTION = re.compile(r'^(\s*\.(?:section|pushsection)\s+)([A-Za-z_.$][\w.$]*)(.*)$', re.S)
QUOTED_SECTION = re.compile(r'^\s*\.(?:section|pushsection)\s+"((?:[^"\\]|\\.)*)"')
ANON = re.compile(r'\.Lanon\.[0-9a-f]{32}\.\d+')
DIGITS = '0123456789abcdefghijklmnopqrstuvwxyz'


def b36(n):
    s = ''
    while True:
        s = DIGITS[n % 36] + s
        n //= 36
        if n == 0:
            return s


def main():
    variant, src, dst = sys.argv[1:4]
    assert re.fullmatch(r'[a-z0-9]+', variant), "a variant name is [a-z0-9]+"
    suffix = f"_lvm_{variant}"
    lines = open(src, encoding='utf-8').readlines()

    def code_of(line):
        # as suffix-asm: a comment never holds a symbol the assembler reads; a line with a string is kept whole
        return line.partition('#') if '"' not in line else (line, '', '')

    tokens = set()
    for line in lines:
        tokens.update(TOKEN.findall(code_of(line)[0]))

    table = {}
    for line in lines:
        m = LABEL.match(line)
        if not m:
            continue
        name = m.group(1)
        if name.startswith('_R') and name.endswith(suffix) and name not in table:
            table[name] = f"R{b36(len(table))}{suffix}"
    anon = {}
    for line in lines:
        m = LABEL.match(line)
        if m and ANON.fullmatch(m.group(1)) and m.group(1) not in anon:
            anon[m.group(1)] = f".La{b36(len(anon))}"
    table.update(anon)

    new = set(table.values())
    if len(new) != len(table):
        raise SystemExit("shrink-asm: the new names are not distinct")
    clash = new & tokens
    if clash:
        raise SystemExit(f"shrink-asm: a new name is already a token of the file: {sorted(clash)[:3]}")
    # a section name is one token (`.text._R…`): map the symbol part of it, keep the class prefix
    sect = {}

    def section_name(name):
        if name in sect:
            return sect[name]
        out = name
        if name.endswith('_unlikely'):      # the linker script's `.text.*_unlikely`: the name is the class, keep it
            sect[name] = out
            return out
        i = name.find('._R')
        if i >= 0 and name[i + 1:] + suffix in table:
            out = name[:i + 1] + table[name[i + 1:] + suffix][:-len(suffix)]
        else:
            m = ANON.search(name)
            if m and m.end() == len(name) and m.group(0) in table:
                out = name[:m.start()] + table[m.group(0)]
        sect[name] = out
        return out

    def sub(m):
        t = m.group(0)
        return table.get(t, t)

    out = []
    for line in lines:
        code, sep, comment = code_of(line)
        q = QUOTED_SECTION.match(code)
        if q and ('_R' in q.group(1) or ANON.search(q.group(1))):
            raise SystemExit(f"shrink-asm: a quoted section name holds a symbol this pass renames: {q.group(1)[:80]}")
        m = SECTION.match(code)
        if m:
            code = m.group(1) + section_name(m.group(2)) + TOKEN.sub(sub, m.group(3))
        else:
            code = TOKEN.sub(sub, code)
        out.append((code + sep + comment).lstrip(' \t'))
    renamed = {k: v for k, v in sect.items() if k != v}
    if len(set(sect.values())) != len(sect):
        raise SystemExit("shrink-asm: two section names became one")
    if set(renamed.values()) & tokens:
        raise SystemExit("shrink-asm: a new section name is already a token of the file")
    open(dst, 'w', encoding='utf-8').write(''.join(out))
    print(f"shrink-asm: {variant}: {len(table) - len(anon)} mangled symbols, {len(anon)} anonymous labels and "
          f"{len(renamed)} section names shortened", file=sys.stderr)


if __name__ == '__main__':
    main()
