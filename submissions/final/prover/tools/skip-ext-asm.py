#!/usr/bin/env python3
"""`col-skip` (dev tool): writes crates/keccak_gkr/src/skip_ext.rs, the AVX-512 slot updates of `SkipBlock::run_group`:
- `extend_asm`: 6 factors (`acc[slot] ^= f0 f1 + f2 f3 + f4 f5`), zmm0-23 + temporaries zmm24-31.
- `extend4_asm`: 4 factors (`acc[slot] ^= f0 f1 + f2 f3`), two rotating banks of 16 registers and a ternary last column.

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

def sliding():
    """Walk the four columns in Gray order. Keep the next column's
    first twelve coordinates above the active 16 until it becomes
    the current single. A pair's last three sums consume its inputs."""
    out = []
    def op(code,*args):
        out.append(code+' '+', '.join('%zmm'+str(x) if type(x)==int else x for x in args))
    def src(q,i):
        return f'{64*(16*(i//4)+4*(i%4)+q)}({{v}})'
    def emit(slot,v,t):
        dst = f'{64*slot}({{lo}})' if slot<64 else '({hi})'
        op('vgf2p8mulb',v[1],v[0],t[0])
        op('vgf2p8mulb',v[3],v[2],t[1])
        op('vpternlogq','$0x96',dst,t[1],t[0])
        op('vmovdqa64',t[0],dst)
    def add(a,b,d):
        for i,j,k in zip(a,b,d):
            op('vpxorq',i,j,k)
        return d
    def col(reg,k):
        return reg[k::4]
    def extend(reg,free,single,q):
        a,b,c,d=[col(reg,k) for k in range(4)]
        t,u=free[:4],free[4:8]
        def idx(k):
            return 4*(k-4)+q if single else (20+4*k+q if q<4 else 56+k)
        if not single:
            for k,x in enumerate([a,b,c,d]):
                emit(idx(k),x,t[2*(k%2):])
        emit(idx(6),add(a,c,t),t)
        emit(idx(7),add(b,d,t),t)
        # A single must survive its use. For an intermediate pair we
        # have just four free registers. Once AC and BD are consumed,
        # overwrite A and C with AB and CD. Their sum gives ABCD.
        if len(free)>=12:
            x,y,z=t,u,free[8:12]
        else:
            x,y,z=a,c,t
        add(a,b,x)
        add(c,d,y)
        emit(idx(4),x,z)
        emit(idx(5),y,z[2:])
        emit(idx(8),add(x,y,z),z)
    regs=list(range(32))
    cur,free=regs[:16],regs[16:]
    for i in range(16):
        op('vmovdqa64',src(0,i),cur[i])
    for q,r,p in [(0,1,0),(1,3,3),(3,2,1),(2,0,2)]:
        extend(cur,free,True,q)
        # At the first three edges, keep twelve new values for the
        # following single. The fourth edge closes the cycle.
        n=12 if r else 0
        for i in range(n):
            op('vmovdqa64',src(r,i),free[i])
        for i in range(16):
            op('vpxorq',free[i] if i<n else src(r,i),cur[i],cur[i])
        if r:
            extend(cur,free[n:],False,p)
            cur,free=free,cur
            for i in range(n,16):
                op('vmovdqa64',src(r,i),cur[i])
        else:
            extend(cur,free,False,p)
            # Current column is 2+0. Add 1 and 3 in one ternary XOR.
            for i in range(16):
                op('vmovdqa64',src(1,i),free[i])
                op('vpternlogq','$0x96',src(3,i),free[i],cur[i])
            extend(cur,free,False,4)
    return out

out6 = gen(6)
out4 = sliding()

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
