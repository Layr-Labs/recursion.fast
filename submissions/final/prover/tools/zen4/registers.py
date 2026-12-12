#!/usr/bin/env python3
"""Specialize the six straight-line eight-way keyed Keccak callers in the pinned v4 assembly."""

import re

VEC = re.compile(r"%([xyz])mm(\d+)")
STORE = re.compile(r"\tvmov(?:aps|dqa64)\t%zmm(\d+), (\d+)\(%rsp\)")
KEY = re.compile(r"\tvmovaps\t(\d+)\(%rsp\), %zmm(\d+)")
CAP = "rf_keccak_permute8_zero_cap_lvm_v4"
ENTRY = ".Lrf_register_input"
RETURN = ".Lrf_register_return"


def require(cond, detail):
    if not cond:
        raise ValueError(f"Unexpected code in the keyed Keccak loop: {detail}")


def scratch(m):
    # Keep ZMM4..16 free for the thirteen message lanes. Registers 0..3
    # remain available for VEX operations until the key reload at the end.
    i = int(m[2])
    require(i < 18, m[0])
    return f"%{m[1]}mm{i + 14 if 4 <= i < 17 else i}"


def specialize(lines, call):
    begin = call - 1
    while not lines[begin].endswith(":"):
        begin -= 1
    body = lines[begin + 1 : call]
    arg = next(i for i in range(len(body) - 7, len(body)) if body[i].endswith("(%rsp), %rdi"))
    start = int(re.fullmatch(r"\tleaq\t(\d+)\(%rsp\), %rdi", body[arg])[1])
    stores = {}
    for i, line in enumerate(body):
        if m := STORE.fullmatch(line):
            offset = int(m[2]) - start
            if 0 <= offset < 1088:
                require(offset % 64 == 0 and offset // 64 not in stores, line)
                stores[offset // 64] = i
    if not stores:
        return None  # generic and nested loops have a separate producer
    n = len(stores)
    require(n in (12, 17) and set(stores) == set(range(n)), stores)
    require(body[-1] == "\tvzeroupper" and "\tmovl\t$1, %esi" in body, "mode")
    require(not any(x.startswith(("\tcall", "\tj")) for x in body), "unexpected control flow")
    require(not any(x.startswith("\tvzeroupper") for x in body[:-1]), "upper lanes")
    new = [VEC.sub(scratch, x) for x in body]
    keys = []
    for lane, i in sorted(stores.items()):
        store = STORE.fullmatch(body[i])
        reg = store[1]
        new[i] = ""
        if lane < 4:
            m = KEY.fullmatch(body[i - 1])
            require(m and m[2] == reg and int(m[1]) < start, body[i - 1])
            keys.append(f"\tvmovaps\t{m[1]}(%rsp), %zmm{lane}")
            new[i - 1] = ""
            continue
        # Coalesce the store with its sole producer. The shuffle and mask
        # instructions have no implicit dependence on the old destination.
        producer = i - 1
        while not body[producer].endswith(", %zmm" + reg):
            producer -= 1
            require(producer >= 0, "producer")
        instr = body[producer]
        require(instr.startswith(("\tvshufi64x2\t", "\tvpandq\t")), instr)
        for j in range(producer + 1, len(body)):
            if j == i:
                continue
            if any(m[2] == reg for m in VEC.finditer(body[j])):
                # The only subsequent use allowed is a complete overwrite.
                require(
                    j > i
                    and re.search(r", %[xyz]mm" + reg + r"(?: \{%k\d\} \{z\})?$", body[j])
                    and not any(m[2] == reg for m in VEC.finditer(body[j].rsplit(", ", 1)[0]))
                    and body[j].split()[0]
                    in (
                        "vshufi64x2",
                        "vpunpcklqdq",
                        "vpunpckhqdq",
                        "vmovdqu64",
                        "vmovq",
                        "vmovdqa64",
                        "vmovaps",
                        "vpandq",
                        "vextracti32x4",
                    ),
                    body[j],
                )
                break
        new[producer] = new[producer].rsplit(", ", 1)[0] + f", %zmm{lane}"
    # A 64-byte pair uses the padding and end-bit words prepared by
    # the caller before entering its loop. These slots are immutable.
    padding = [f"\tvmovdqa64\t{start + 64 * k}(%rsp), %zmm{k}" for k in range(n, 17)]
    new[arg] = "\txorl\t%edi, %edi"
    new[-1:] = keys + padding + ["\tcallq\t" + ENTRY]
    finish = call + 1
    retained = []
    for lane in range(4):
        while lines[finish].startswith("\tmovq\t"):
            retained.append(lines[finish])
            finish += 1
        require(lines[finish] == f"\tvmovdqa64\t{start + 64 * lane}(%rsp), %zmm{lane}", lines[finish])
        finish += 1
    require(lines[finish].startswith("\tvpunpcklqdq\t"), "digest consumer")
    return begin + 1, finish, [x for x in new if x] + retained, n


def rewrite(text):
    lines = text.splitlines()
    require(ENTRY not in text, "already processed")
    sites = []
    for i, x in enumerate(lines):
        if x == f"\tcallq\t*{CAP}@GOTPCREL(%rip)":
            if site := specialize(lines, i):
                sites.append(site)
    require(sorted(site[3] for site in sites) == [12, 12, 17, 17, 17, 17], "site count")
    for lo, hi, new, n in reversed(sites):
        lines[lo:hi] = new
    # Shared permutation. Keep the public memory ABI for all other
    # callers. A null state pointer is private to the register entry.
    k = lines.index(CAP + ":") + 1
    for lane in range(17):
        off = str(64 * lane) if lane else ""
        require(lines[k + lane] == f"\tvmovdqu64\t{off}(%rdi), %zmm{lane}", lines[k + lane])
    lines.insert(k + 17, ENTRY + ":")
    d = lines.index(".Lrf_keccak_digest_row:")
    ret = lines.index("\tretq", d)
    require(
        lines[ret - 1] == "\tvzeroupper"
        and all(lines[ret - 6 + j] == f"\tvmovdqu64\t%zmm{j}, {64 * j if j else ''}(%rdi)" for j in range(5)),
        "digest stores",
    )
    lines.insert(ret, RETURN + ":")
    lines[ret - 6 : ret - 6] = ["\ttestq\t%rdi, %rdi", "\tjz\t" + RETURN]
    return "\n".join(lines) + "\n"
