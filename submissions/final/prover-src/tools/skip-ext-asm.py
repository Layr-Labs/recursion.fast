#!/usr/bin/env python3
"""`col-skip` (dev tool): writes crates/keccak_gkr/src/skip_ext.rs, the AVX-512 slot updates of `SkipBlock::run_group`:
- `extend_asm`: 6 factors (`acc[slot] ^= f0 f1 + f2 f3 + f4 f5`), zmm0-23 + temporaries zmm24-31.
- `extend4_asm`: 4 factors (`acc[slot] ^= f0 f1 + f2 f3`), alternating register banks with 8 cached vectors.

  python3 -I tools/skip-ext-asm.py > crates/keccak_gkr/src/skip_ext.rs
"""

def gen(n_factors):
    V = lambda f, q: 64 * (16 * f + q)          # byte offset of values[f][q]
    C = lambda f, k: f"%zmm{4 * f + k}"
    T = lambda i: f"%zmm{4 * n_factors + i}"
    out = []
    def op(s): out.append(s)

    def load_col(l):
        for f in range(n_factors):
            for k in range(4):
                op(f"vmovdqa64 {V(f, 4 * k + l)}({{v}}), {C(f, k)}")

    def add_col(l):
        for f in range(n_factors):
            for k in range(4):
                op(f"vpxorq {V(f, 4 * k + l)}({{v}}), {C(f, k)}, {C(f, k)}")

    def emit(ks, idx):
        for K in ks:
            i = idx(K)
            dst = f"{64 * i}({{lo}})" if i < 64 else "({hi})"
            if K < 4:
                g = [C(f, K) for f in range(n_factors)]
            else:
                g = [T(f) for f in range(n_factors)]
                for f in range(n_factors):
                    a, b = {4: (0, 1), 5: (2, 3), 6: (0, 2), 7: (1, 3), 8: (0, 1)}[K]
                    op(f"vpxorq {C(f, b)}, {C(f, a)}, {T(f)}")
                    if K == 8:
                        op(f"vpternlogq $0x96, {C(f, 3)}, {C(f, 2)}, {T(f)}")
            op(f"vgf2p8mulb {g[1]}, {g[0]}, {T(0)}")
            op(f"vgf2p8mulb {g[3]}, {g[2]}, {T(2)}")
            op(f"vgf2p8mulb {g[5]}, {g[4]}, {T(4)}")
            op(f"vpternlogq $0x96, {T(4)}, {T(2)}, {T(0)}")
            op(f"vpxorq {dst}, {T(0)}, {T(0)}")
            op(f"vmovdqa64 {T(0)}, {dst}")

    single = lambda l: (lambda K: 4 * (K - 4) + l)
    pair = lambda j: (lambda K: 20 + 4 * K + j)
    load_col(0); emit(range(4, 9), single(0))
    add_col(1); emit(range(9), pair(0))          # {0,1}
    # After emitting a pair, the next single is already in the input.
    # Reload it directly, eliminating the dependence on the previous
    # column and 3 * 4 * n_factors vector XORs per call.
    load_col(1); emit(range(4, 9), single(1))     # {1}
    add_col(3); emit(range(9), pair(3))          # {1,3}
    load_col(3); emit(range(4, 9), single(3))     # {3}
    add_col(2); emit(range(9), pair(1))          # {2,3}
    load_col(2); emit(range(4, 9), single(2))     # {2}
    add_col(0); emit(range(9), pair(2))          # {0,2}
    add_col(1); add_col(3); emit(range(9), lambda K: 56 + K)  # {0,1,2,3}
    return out

def gen_four(keep):
    """Return the opcodes for the 65 output slots. Preserve up to 14 live vectors."""
    assert 0 <= keep <= 14
    code, slots = [], []
    emit = code.append

    def z(i):
        assert 0 <= i < 32
        return f"%zmm{i}"

    def cell(c, j):
        f, k = divmod(j, 4)
        return f"{64 * (16 * f + 4 * k + c)}({{v}})"

    def xor(a, b, d):
        emit(f"vpxorq {z(a)}, {z(b)}, {z(d)}")

    def mul(a, b, d):
        emit(f"vgf2p8mulb {z(a)}, {z(b)}, {z(d)}")

    def store(a, b, slot):
        dst = f"{64 * slot}({{lo}})" if slot < 64 else "({hi})"
        emit(f"vpternlogq $0x96, {dst}, {z(b)}, {z(a)}")
        emit(f"vmovdqa64 {z(a)}, {dst}")
        slots.append(slot)

    def product(row, a, b, slot):
        mul(row[1], row[0], a)
        mul(row[3], row[2], b)
        store(a, b, slot)

    def wide(reg, tmp, column):
        # Preserve the input so the next column can be added to it.
        def index(k):
            if column < 4:
                return 4 * (k - 4) + column
            if column == 8:
                return 56 + k
            return 20 + 4 * k + column - 4

        def two(i):
            for g in range(2):
                a, b = [(0, 1), (2, 3), (0, 2), (1, 3)][i + g - 4]
                for f in range(4):
                    xor(reg[4*f + a], reg[4*f + b], tmp[4*g + f])
            for k in range(4):
                mul(tmp[2*k + 1], tmp[2*k], tmp[8 + k])
            store(tmp[8], tmp[9], index(i))
            store(tmp[10], tmp[11], index(i + 1))

        if column >= 4:
            for k in range(4):
                product(reg[k::4], tmp[2*k], tmp[2*k + 1], index(k))
        two(4)
        for f in range(4):
            xor(tmp[f], tmp[f + 4], tmp[12 + f])
        two(6)
        product(tmp[12:16], tmp[0], tmp[1], index(8))

    def consume(reg, tmp, pair):
        # This pair dies here. Transform in place to leave the next
        # column undisturbed in the other bank. The four initial lanes
        # are A,B,C,D. Obtain A+C as (A+B+C+D) xor (B+D).
        def combine(a, b, d):
            for f in range(4):
                xor(reg[4*f + a], reg[4*f + b], reg[4*f + d])

        def output(src, k, last=False):
            row = reg[src::4]
            i = 2 * (k % (len(tmp) // 2))
            a, b = (row[0], row[2]) if last else tmp[i:i+2]
            product(row, a, b, 20 + 4*k + pair)

        for k in range(4):
            output(k, k)
        combine(0, 1, 0)
        combine(2, 3, 2)
        output(0, 4)
        output(2, 5)
        combine(1, 3, 1)
        combine(0, 2, 0)
        combine(0, 1, 2)
        output(1, 7, True)
        output(0, 8, True)
        output(2, 6, True)

    def load(c, start=0):
        for j in range(start, 16):
            emit(f"vmovdqa64 {cell(c,j)}, {z(reg[j])}")

    def add(c, start=0):
        for j in range(start, 16):
            emit(f"vpxorq {cell(c,j)}, {z(reg[j])}, {z(reg[j])}")

    reg, tmp = list(range(16)), list(range(16, 32))
    load(0)
    for left, right, pair in [(0, 1, 0), (1, 3, 3), (3, 2, 1)]:
        wide(reg, tmp, left)
        for j in range(keep):
            emit(f"vmovdqa64 {cell(right,j)}, {z(tmp[j])}")
            xor(reg[j], tmp[j], reg[j])
        add(right, keep)
        consume(reg, tmp[keep:], pair)
        reg, tmp = tmp, reg
        load(right, keep)
    wide(reg, tmp, 2)
    add(0)
    wide(reg, tmp, 6)
    add(1)
    add(3)
    wide(reg, tmp, 8)
    assert sorted(slots) == list(range(65))
    assert len(code) == 600
    assert sum("{v}" in x for x in code) == 160 - 3 * keep
    return code

out6 = gen(6)
out4 = gen_four(8)

print("//! `col-skip`: generated by `tools/skip-ext-asm.py`; do not edit.")
print("//! The AVX-512 slot updates of `SkipBlock::run_group` (see that script and `skip_gfni`).")
print()
print("/// `acc[slot] ^= v0 v1 + v2 v3 + v4 v5` at extend8's 65 outputs of the six factor groups `v` (`[[V; 16]; 6]`):")
print("/// outputs 0..64 at `lo + 64 i`, output 64 at `hi`.")
print("///")
print("/// # Safety")
print("/// AVX-512F and GFNI; `v` 64-byte aligned and readable for 6,144 bytes; `lo` aligned and writable for 4,096")
print("/// bytes, `hi` for 64.")
print("#[inline(always)]")
print("pub(crate) unsafe fn extend_asm(v: *const u8, lo: *mut u8, hi: *mut u8) {")
print("    unsafe {")
print("        core::arch::asm!(")
for s in out6:
    print(f'            "{s}",')
print("            v = in(reg) v, lo = in(reg) lo, hi = in(reg) hi,")
print("            " + ", ".join(f'out("zmm{i}") _' for i in range(32)) + ",")
print("            options(att_syntax, nostack, preserves_flags),")
print("        );")
print("    }")
print("}")
print(f"// extend_asm: {len(out6)} instructions")
print()
print("/// `acc[slot] ^= v0 v1 + v2 v3` at extend8's 65 outputs of four factor groups `v` (`[[V; 16]; 4]`):")
print("/// outputs 0..64 at `lo + 64 i`, output 64 at `hi`.")
print("///")
print("/// # Safety")
print("/// AVX-512F and GFNI; `v` 64-byte aligned and readable for 4,096 bytes; `lo` aligned and writable for 4,096")
print("/// bytes, `hi` for 64.")
print("#[inline(always)]")
print("pub(crate) unsafe fn extend4_asm(v: *const u8, lo: *mut u8, hi: *mut u8) {")
print("    unsafe {")
print("        core::arch::asm!(")
for s in out4:
    print(f'            "{s}",')
print("            v = in(reg) v, lo = in(reg) lo, hi = in(reg) hi,")
print("            " + ", ".join(f'out("zmm{i}") _' for i in range(32)) + ",")
print("            options(att_syntax, nostack, preserves_flags),")
print("        );")
print("    }")
print("}")
print(f"// extend4_asm: {len(out4)} instructions")
