#!/usr/bin/env python3
"""`col-skip` (dev tool): writes crates/keccak_gkr/src/skip_ext.rs, the AVX-512 slot updates of `SkipBlock::run_group`:
- `extend_asm`: 6 factors (`acc[slot] ^= f0 f1 + f2 f3 + f4 f5`), zmm0-23 + temporaries zmm24-31.
- `extend4_asm`: 4 factors (`acc[slot] ^= f0 f1 + f2 f3`), zmm0-15 + temporaries zmm16-19, fused `vpternlogq` with `dst`.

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
        if n_factors == 4:
            # Use zmm20..23 for K=4 (C0^C1) and zmm24..27 for K=5 (C2^C3) so K=8 is just zmm20^zmm24
            # (eliminating 36 vpternlogq per call), and alternate temp banks (zmm16..19 / zmm28..31) for ILP.
            ks_list = list(ks)
            if 0 in ks_list:
                # K = 0, 1, 2, 3 use independent temp pairs
                for K in (0, 1, 2, 3):
                    i = idx(K)
                    dst = f"{64 * i}({{lo}})" if i < 64 else "({hi})"
                    t0 = f"%zmm{16 + 2 * K}"
                    t1 = f"%zmm{17 + 2 * K}"
                    op(f"vgf2p8mulb {C(1, K)}, {C(0, K)}, {t0}")
                    op(f"vgf2p8mulb {C(3, K)}, {C(2, K)}, {t1}")
                    op(f"vpternlogq $0x96, {dst}, {t1}, {t0}")
                    op(f"vmovdqa64 {t0}, {dst}")
            # K = 4 -> zmm20..23, K = 5 -> zmm24..27
            for f in range(4):
                op(f"vpxorq {C(f, 1)}, {C(f, 0)}, %zmm{20 + f}")
                op(f"vpxorq {C(f, 3)}, {C(f, 2)}, %zmm{24 + f}")
            i4 = idx(4)
            dst4 = f"{64 * i4}({{lo}})" if i4 < 64 else "({hi})"
            i5 = idx(5)
            dst5 = f"{64 * i5}({{lo}})" if i5 < 64 else "({hi})"
            op("vgf2p8mulb %zmm21, %zmm20, %zmm16")
            op("vgf2p8mulb %zmm23, %zmm22, %zmm17")
            op("vgf2p8mulb %zmm25, %zmm24, %zmm18")
            op("vgf2p8mulb %zmm27, %zmm26, %zmm19")
            op(f"vpternlogq $0x96, {dst4}, %zmm17, %zmm16")
            op(f"vmovdqa64 %zmm16, {dst4}")
            op(f"vpternlogq $0x96, {dst5}, %zmm19, %zmm18")
            op(f"vmovdqa64 %zmm18, {dst5}")
            # K = 6 -> zmm16..19, K = 7 -> zmm28..31
            for f in range(4):
                op(f"vpxorq {C(f, 2)}, {C(f, 0)}, %zmm{16 + f}")
                op(f"vpxorq {C(f, 3)}, {C(f, 1)}, %zmm{28 + f}")
            i6 = idx(6)
            dst6 = f"{64 * i6}({{lo}})" if i6 < 64 else "({hi})"
            i7 = idx(7)
            dst7 = f"{64 * i7}({{lo}})" if i7 < 64 else "({hi})"
            op("vgf2p8mulb %zmm17, %zmm16, %zmm16")
            op("vgf2p8mulb %zmm19, %zmm18, %zmm18")
            op("vgf2p8mulb %zmm29, %zmm28, %zmm28")
            op("vgf2p8mulb %zmm31, %zmm30, %zmm30")
            op(f"vpternlogq $0x96, {dst6}, %zmm18, %zmm16")
            op(f"vmovdqa64 %zmm16, {dst6}")
            op(f"vpternlogq $0x96, {dst7}, %zmm30, %zmm28")
            op(f"vmovdqa64 %zmm28, {dst7}")
            # K = 8: reuse K=4 (zmm20..23) ^ K=5 (zmm24..27)!
            for f in range(4):
                op(f"vpxorq %zmm{24 + f}, %zmm{20 + f}, %zmm{20 + f}")
            i8 = idx(8)
            dst8 = f"{64 * i8}({{lo}})" if i8 < 64 else "({hi})"
            op("vgf2p8mulb %zmm21, %zmm20, %zmm20")
            op("vgf2p8mulb %zmm23, %zmm22, %zmm22")
            op(f"vpternlogq $0x96, {dst8}, %zmm22, %zmm20")
            op(f"vmovdqa64 %zmm20, {dst8}")
            return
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

out6 = gen(6)
out4 = gen(4)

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
