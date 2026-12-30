//! FORMAT6 v2.4 §6.4a, prover side: rows 1–12 on the v6 transcript, exactly (Lean `Lvm6.Ty.typedProgE` up to the
//! mini-bus: `zeroProgE`, `wireProgE`, `relayProgE`, `accProgE`), and §6.4's claims 1–4 (stack claims 46–49).
//!
//! | # | Items | here |
//! |---|---|---|
//! | 1 | 20 × `G(1)` | `τ` |
//! | 2 | 20 × `R(2, 2)` eq mode (`c₁, c₂`) | [`zerocheck`] on `eq(τ, x)·(A·B + C)(x)`, normalized (the next claim is `q(c)`) |
//! | 3 | `E(3)` | `A, B, C` at `r_x` |
//! | 4 | `G(2)` | `γ` |
//! | 5 | 21 × `R(2, 2)` plain (`c₀, c₂`) | [`product_sumcheck`] on `u(y)·z(y)`, `u = Σ_o g_o·M̃_o(r_x, ·)`, `g = (1, γ, γ², γ²)` |
//! | 6 | `E(4)` | `v_A, v_B, v_D, v_W = M̃_o(r_x, r_y)` |
//! | 7 | `E(4)` | `v_com, v_S, v_σ, v_KS`: `Σ_{y ∈ s} eq(r_y, y)·z(y)` |
//! | 8 | 19 × `R(2, 2)` plain | [`product_sumcheck`] on `K(w)·S(w)`, `K(sflatW(y)) = eq(r_y, y)`, `S` = `C_rec`'s window |
//! | 9 | `E(1)` | `v_R = S̃(r)` |
//! | 10 | 2 × `G(1)` | `κ` |
//! | 11 | `E(44)` | `h = Φ_Q ∘ line`, `line(t) = a + t·(a + b)`, `a = accIn.pt`, `b = κ ‖ r_x ‖ r_y` |
//! | 12 | `G(6)` | `t`; `accOut = (line(t), h(t))` |

use fiat_shamir::{ProverState, Search};
use primitives::field::{F64, F128, F128x8, Prod8};
use primitives::multilinear::{eq_table, poly_eval};
use r3core::claim::PClaim;

use crate::circuit::{Circuit, PHI_VARS, REC_BASE, REC_OFF, REC_VARS, Src, X_VARS, Y_VARS, mat_weights};
use crate::witness::TypedWitness;

// ------------------------------------------------------------------------- `mem-reuse`: the passes over `Q` on the pool
//
// Rows 1–7 make four passes over `Q`'s 2.83 M entries (`M_o z`, the wiring weight `u`, `M̃_o(r_x, r_y)`, `z` over
// `E`). Each output is a sum of the same field terms as before, each term the same expression on the same operands;
// `F128` arithmetic is exact and its addition is XOR, so neither the split nor the summation order changes a bit.

/// Pre-zeroed relayout weight vectors (`1 << REC_VARS` elements, 4 MiB at P17), prepared untimed in `preload`.
static ZEROED_K: std::sync::Mutex<Vec<Vec<F128>>> = std::sync::Mutex::new(Vec::new());

/// Allocate and zero a relayout `k` buffer (`1 << REC_VARS` elements) for [`give_zeroed_k`].
pub fn zeroed_k() -> Vec<F128> {
    vec![F128::ZERO; 1 << REC_VARS]
}

/// Deposit a zeroed relayout `k` buffer (from [`zeroed_k`]) for the next [`prove_typed`] / [`prove_typed_b`].
pub fn give_zeroed_k(k: Vec<F128>) {
    assert_eq!(k.len(), 1 << REC_VARS);
    ZEROED_K.lock().unwrap().push(k);
}

fn take_zeroed_k() -> Vec<F128> {
    ZEROED_K
        .lock()
        .ok()
        .and_then(|mut p| p.pop())
        .filter(|k| k.len() == 1 << REC_VARS)
        .unwrap_or_else(zeroed_k)
}

/// A raw pointer that pool tasks writing disjoint index ranges share.
#[derive(Clone, Copy)]
struct Shared(*mut F128);
// SAFETY: every task writes only the indices of its own range ([`mat_abc_copies`]), and the vectors outlive the dispatch.
unsafe impl Send for Shared {}
unsafe impl Sync for Shared {}

impl Shared {
    /// Element `i`'s address (a method, so closures capture the whole `Shared`).
    #[inline(always)]
    fn at(&self, i: usize) -> *mut F128 {
        // SAFETY: callers stay inside the vector (each its own range)
        unsafe { self.0.add(i) }
    }
}

/// Generic raw pointer wrapper for pool tasks writing disjoint typed index ranges.
struct SharedPtr<T>(*mut T);
impl<T> Clone for SharedPtr<T> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for SharedPtr<T> {}
// SAFETY: every task writes only its own disjoint index range, and the backing vectors outlive the dispatch.
unsafe impl<T> Send for SharedPtr<T> {}
unsafe impl<T> Sync for SharedPtr<T> {}

impl<T> SharedPtr<T> {
    #[inline(always)]
    fn at(&self, i: usize) -> *mut T {
        // SAFETY: callers stay within the owned disjoint range.
        unsafe { self.0.add(i) }
    }
}

/// Inline 4x-unrolled 64-byte ZMM zeroing for `F128` slices with a single-instruction AVX-512F masked
/// tail (`_mm512_mask_storeu_epi64`) and empty asm barriers defeating LLVM LoopIdiomRecognize
/// (`vzeroupper; callq memset`).
#[inline(always)]
fn zero_f128_inline(dst: &mut [F128]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        use core::arch::x86_64::{
            __m512i, __mmask8, _mm512_mask_storeu_epi64, _mm512_setzero_si512, _mm512_storeu_si512,
        };
        const {
            assert!(core::mem::size_of::<F128>() == 16);
        }
        // SAFETY: `F128` is `#[repr(C)] (u64, u64)` where all-bits-zero is `F128::ZERO`,
        // `dst` is valid for `dst.len()` elements, and `avx512f` is enabled at compile time.
        unsafe {
            let z = _mm512_setzero_si512();
            let mut p = dst.as_mut_ptr();
            let mut n = dst.len();
            while n >= 16 {
                let zp = p.cast::<__m512i>();
                _mm512_storeu_si512(zp, z);
                _mm512_storeu_si512(zp.add(1), z);
                _mm512_storeu_si512(zp.add(2), z);
                _mm512_storeu_si512(zp.add(3), z);
                core::arch::asm!("", options(nostack, preserves_flags));
                p = p.add(16);
                n -= 16;
            }
            while n >= 4 {
                _mm512_storeu_si512(p.cast::<__m512i>(), z);
                core::arch::asm!("", options(nostack, preserves_flags));
                p = p.add(4);
                n -= 4;
            }
            if n > 0 {
                // `n in 1..=3` `F128`s = `2*n` (`2, 4, 6`) `u64` lanes -> single masked ZMM store.
                let mask = ((1u32 << (2 * n)) - 1) as __mmask8;
                _mm512_mask_storeu_epi64(p.cast(), mask, z);
                core::arch::asm!("", options(nostack, preserves_flags));
            }
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        dst.fill(F128::ZERO);
    }
}

/// Inline 4x-unrolled 64-byte ZMM zeroing for `F64` slices with a single-instruction AVX-512F masked
/// tail (`_mm512_mask_storeu_epi64`) and empty asm barriers defeating LLVM LoopIdiomRecognize
/// (`vzeroupper; callq memset`).
#[inline(always)]
fn zero_f64_inline(dst: &mut [F64]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        use core::arch::x86_64::{
            __m512i, __mmask8, _mm512_mask_storeu_epi64, _mm512_setzero_si512, _mm512_storeu_si512,
        };
        const {
            assert!(core::mem::size_of::<F64>() == 8);
        }
        // SAFETY: `F64` is `#[repr(transparent)]` over `u64` where all-bits-zero is `F64::ZERO`,
        // `dst` is valid for `dst.len()` elements, and `avx512f` is enabled at compile time.
        unsafe {
            let z = _mm512_setzero_si512();
            let mut p = dst.as_mut_ptr();
            let mut n = dst.len();
            while n >= 32 {
                let zp = p.cast::<__m512i>();
                _mm512_storeu_si512(zp, z);
                _mm512_storeu_si512(zp.add(1), z);
                _mm512_storeu_si512(zp.add(2), z);
                _mm512_storeu_si512(zp.add(3), z);
                core::arch::asm!("", options(nostack, preserves_flags));
                p = p.add(32);
                n -= 32;
            }
            while n >= 8 {
                _mm512_storeu_si512(p.cast::<__m512i>(), z);
                core::arch::asm!("", options(nostack, preserves_flags));
                p = p.add(8);
                n -= 8;
            }
            if n > 0 {
                // `n in 1..=7` `F64`s -> single masked ZMM store (`vmovdqu64` with `k1`).
                let mask = ((1u32 << n) - 1) as __mmask8;
                _mm512_mask_storeu_epi64(p.cast(), mask, z);
                core::arch::asm!("", options(nostack, preserves_flags));
            }
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        dst.fill(F64::ZERO);
    }
}

/// Hoisted toggle (`LVM6_PACK13_TYPED=1|0`, default `1`) for Idea 078 C1:
/// unchecked inner page loops inside [`mat_abc_copies_paged`] (invariants verified once at plan setup).
#[inline]
fn use_pack13_typed() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("LVM6_PACK13_TYPED").is_none_or(|v| v != "0"))
}

/// Eight-lane base-field multiply `a * b` in `GF(2^64)` (uses `x8::F64x8` VPCLMULQDQ on `v4`,
/// scalar fallback on `v2`/`v4p`).
#[inline(always)]
fn mul_f64x8(a: primitives::field::F64x8, b: primitives::field::F64x8) -> primitives::field::F64x8 {
    const {
        assert!(core::mem::size_of::<primitives::field::F64x8>() == 64);
    }
    // SAFETY: `F64x8` is 64-byte `#[repr(transparent)]`/`#[repr(C)]` over eight `F64` lanes in every cfg arm.
    let aa: [F64; 8] = unsafe { core::mem::transmute(a) };
    let bb: [F64; 8] = unsafe { core::mem::transmute(b) };
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
    {
        use primitives::field::x8::F64x8 as X8K;
        let p = (X8K::load(&aa) * X8K::load(&bb)).to_array();
        primitives::field::F64x8::from_array(&p)
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq")))]
    {
        let p: [F64; 8] = std::array::from_fn(|i| aa[i] * bb[i]);
        primitives::field::F64x8::from_array(&p)
    }
}

/// True iff any of the 8 `F64` lanes is nonzero.
#[inline(always)]
fn f64x8_any_nonzero(v: primitives::field::F64x8) -> bool {
    const {
        assert!(core::mem::size_of::<primitives::field::F64x8>() == 64);
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        use core::arch::x86_64::{__m512i, _mm512_test_epi64_mask};
        // SAFETY: `F64x8` is 64 bytes of 8 `u64` lanes; `avx512f` is enabled at compile time.
        unsafe {
            let raw: __m512i = core::mem::transmute(v);
            _mm512_test_epi64_mask(raw, raw) != 0
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        let arr: [F64; 8] = unsafe { core::mem::transmute(v) };
        arr.iter().any(|x| x.0 != 0)
    }
}


/// `fused-sumcheck`: `(M_A z, M_B z, M_D z + M_W z)` of each of `zs` (copy `i`'s products at `i·2^X_VARS + x`), into
/// three vectors of `zs.len()·2^X_VARS` (shape B's two copies without concatenating), each task zeroing its own range
/// first (was a separate zeroing pass over the vectors). `ents` is sorted by `x`, so a task over an `x` range adds into
/// its own slots only.
///
/// `relation-late`: panics unless `a[x]·b[x] + c[x] = 0` at every slot `x` (`A·B + C` of the circuit at the witness:
/// the check [`crate::witness::first_violation_par`] makes, on the products §6.4a has computed anyway), so that no
/// proof is made from a witness that is not one.
///
/// `zero-first`: each task then, while its range is in cache, checks the relation there if `check` (what
/// `assert_relation` did in a pass of its own; the least failing slot panics, as there) and sums the zerocheck's
/// first round over its pairs at `eqt = eq(τ_{>0}, ·)` ([`zc_sums`], a pass of its own before). Those are the same
/// sums of the same elements, so the same `c₁`, `c₂`.
/// Partition all unique circuit coefficients into 4 single-stream `ci` buckets:
/// - `0`: `F128::ONE`
/// - `1`: `F128::Y`
/// - `2..base_k.len()`: base-field `c ∈ K` (`c.c1 == 0`), value `base_k[ci]`
/// - `base_k.len()..`: full extension-field `c ∈ E \ K` (`c.c1 != 0`), value `full_e[ci - base_k.len()]`
fn build_coef_tables(circ: &Circuit) -> (Vec<u64>, Vec<F128>, std::collections::HashMap<(u64, u64), u64>) {
    build_coef_tables_ents(&circ.ents)
}

fn build_coef_tables_ents(ents: &[crate::circuit::Ent]) -> (Vec<u64>, Vec<F128>, std::collections::HashMap<(u64, u64), u64>) {
    let mut base_k = vec![1u64, 0u64];
    let mut full_e: Vec<F128> = Vec::new();
    let mut kmap: std::collections::HashMap<u64, u64> = std::collections::HashMap::new();
    let mut emap: std::collections::HashMap<(u64, u64), u64> = std::collections::HashMap::new();
    for e in ents {
        if e.c == F128::ONE || e.c == F128::Y {
            continue;
        }
        if e.c.c1 == 0 {
            kmap.entry(e.c.c0).or_insert_with(|| {
                let id = base_k.len() as u64;
                base_k.push(e.c.c0);
                id
            });
        } else {
            emap.entry((e.c.c0, e.c.c1)).or_insert_with(|| {
                let id = full_e.len() as u64;
                full_e.push(e.c);
                id
            });
        }
    }
    let base_end = base_k.len() as u64;
    let mut cmap: std::collections::HashMap<(u64, u64), u64> =
        std::collections::HashMap::with_capacity(2 + kmap.len() + emap.len());
    cmap.insert((1, 0), 0);
    cmap.insert((0, 1), 1);
    for (c0, id) in kmap {
        cmap.insert((c0, 0), id);
    }
    for (k, id) in emap {
        cmap.insert(k, base_end + id);
    }
    (base_k, full_e, cmap)
}

/// Number of rows per typed page (`256` rows = `64` quads; `16` pages = one `ZC_EQ_LOW = 10` block).
const PAGE_LOG: usize = 8;
const PAGE_ROWS: usize = 1 << PAGE_LOG;
const NUM_PAGES: usize = (1usize << X_VARS) / PAGE_ROWS;
const _: () = assert!((1usize << X_VARS) % PAGE_ROWS == 0 && NUM_PAGES % 256 == 0);

/// Static classification of a 256-row page of `Q`, computed once untimed in [`matrix_plan_of`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PageKind {
    /// Zero circuit entries across all 256 rows (`0 B`, `0` work).
    Empty,
    /// All 256 rows have `tag == 1` (`o = 0, 1, 2`, `ci = 0`) with contiguous `y = y0 + i`
    /// (`a = b = c = z[y0 + i]`), stored as 32 packed bit-nibble bytes (`96x` smaller).
    PureBit { y0: u32 },
    /// `A = B = 0`, all `C` coefficients lie in base field `K` (`ci == 0 || 2 <= ci < base_end`).
    LinearK,
    /// `A = B = 0`, at least one `C` coefficient lies in `E \ K`.
    LinearE,
    /// Nonzero `A` or `B`, all coefficients across all 256 rows lie in `K`.
    BaseK,
    /// General `F128` page.
    FullE,
}

struct MatrixPlan {
    circ: usize,
    rows: Vec<(u32, u32)>,
    ents: Vec<u64>,
    base_k: Vec<u64>,
    full_e: Vec<F128>,
    pages: Vec<PageKind>,
    page_row_bounds: Vec<(u32, u32)>,
    page_slot: Vec<u32>,
    n_bit_pages: usize,
    n_link_pages: usize,
    n_line_pages: usize,
    n_basek_pages: usize,
    n_fulle_pages: usize,
}

static MATRIX_PLAN: std::sync::OnceLock<MatrixPlan> = std::sync::OnceLock::new();

fn matrix_plan_of(circ: &Circuit) -> MatrixPlan {
    let mut rows: Vec<(u32, u32)> = Vec::new();
    let mut ents: Vec<u64> = Vec::with_capacity(circ.ents.len());
    let (base_k, full_e, cmap) = build_coef_tables(circ);
    let mut idx: Vec<u32> = (0..circ.ents.len() as u32).collect();
    idx.sort_unstable_by_key(|&i| circ.ents[i as usize].x);
    let mut cur_x: u32 = u32::MAX;
    for i in idx {
        let e = &circ.ents[i as usize];
        if e.x != cur_x {
            cur_x = e.x;
            rows.push((cur_x, ents.len() as u32));
        }
        let ci = cmap[&(e.c.c0, e.c.c1)];
        let packed = (e.y as u64) | ((e.o.min(2) as u64) << 21) | (ci << 23);
        ents.push(packed);
    }
    rows.push((1u32 << X_VARS, ents.len() as u32));
    // Classify public matrix rows once. The low 28 bits of each start remain
    // the index into ents, including for the sentinel. Tag zero uses the generic path.
    assert!(ents.len() < (1 << 28));
    for i in 0..rows.len()-1 {
        let a = rows[i].1 as usize;
        let b = rows[i+1].1 as usize;
        let e = &ents[a..b];
        let matches = |ops: &[u64]| e.len() == ops.len() &&
            e.iter().zip(ops).all(|(&v,&op)| v >> 21 == op);
        let tag = if matches(&[0,1,2]) { 1 }
            else if matches(&[0,4,1,5,2,6,2,6]) { 2 }
            else if matches(&[2,2,2]) { 3 }
            else if matches(&[0,1]) { 4 }
            else if matches(&[2,6,2,6,2,6]) { 5 }
            else if matches(&[0,1,2,2]) { 6 }
            else if matches(&[2,2]) { 7 }
            else { 0 };
        rows[i].1 |= tag << 28;
    }

    // Idea 068: static 256-row page classification (`Empty`, `PureBit`, `LinearK`, `LinearE`, `BaseK`, `FullE`).
    let base_end = base_k.len();
    let ny_limit = 1usize << Y_VARS;
    let mut pages = Vec::with_capacity(NUM_PAGES);
    let mut page_row_bounds = Vec::with_capacity(NUM_PAGES);
    let mut page_slot = Vec::with_capacity(NUM_PAGES);
    let (mut n_bit_pages, mut n_link_pages, mut n_line_pages, mut n_basek_pages, mut n_fulle_pages) =
        (0usize, 0usize, 0usize, 0usize, 0usize);
    let n_rows_real = rows.len() - 1;
    let mut r_lo = 0usize;
    for p in 0..NUM_PAGES {
        let x_lo = (p * PAGE_ROWS) as u32;
        let x_hi = ((p + 1) * PAGE_ROWS) as u32;
        let mut r_hi = r_lo;
        while r_hi < n_rows_real && rows[r_hi].0 < x_hi {
            r_hi += 1;
        }
        page_row_bounds.push((r_lo as u32, r_hi as u32));
        if r_lo == r_hi {
            pages.push(PageKind::Empty);
            page_slot.push(0);
            r_lo = r_hi;
            continue;
        }
        // Check contiguous `PureBit { y0 }`: all 256 rows have tag == 1 (`o = 0, 1, 2`, `ci = 0`)
        // with identical contiguous `y = y0 + i`.
        let mut pure_bit_y0: Option<u32> = None;
        if r_hi - r_lo == PAGE_ROWS && rows[r_lo].0 == x_lo && rows[r_hi - 1].0 == x_hi - 1 {
            if (rows[r_lo].1 >> 28) == 1 {
                let s0 = (rows[r_lo].1 & 0x0fff_ffff) as usize;
                let y0 = (ents[s0] & ((1 << 21) - 1)) as u32;
                if (y0 as usize) + PAGE_ROWS <= ny_limit {
                    let mut ok = true;
                    for i in 0..PAGE_ROWS {
                        let (rx, rmeta) = rows[r_lo + i];
                        if rx != x_lo + i as u32 || (rmeta >> 28) != 1 {
                            ok = false;
                            break;
                        }
                        let si = (rmeta & 0x0fff_ffff) as usize;
                        let want_y = y0 + i as u32;
                        if ((ents[si] & ((1 << 21) - 1)) as u32) != want_y
                            || ((ents[si + 1] & ((1 << 21) - 1)) as u32) != want_y
                            || ((ents[si + 2] & ((1 << 21) - 1)) as u32) != want_y
                        {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        pure_bit_y0 = Some(y0);
                    }
                }
            }
        }
        if let Some(y0) = pure_bit_y0 {
            pages.push(PageKind::PureBit { y0 });
            page_slot.push(n_bit_pages as u32);
            n_bit_pages += 1;
            r_lo = r_hi;
            continue;
        }
        let e_start = (rows[r_lo].1 & 0x0fff_ffff) as usize;
        let e_end = (rows[r_hi].1 & 0x0fff_ffff) as usize;
        let mut has_ab = false;
        let mut all_base_k = true;
        for &pe in &ents[e_start..e_end] {
            let o = ((pe >> 21) & 3) as usize;
            let ci = (pe >> 23) as usize;
            if o != 2 {
                has_ab = true;
            }
            // Note: `ci == 0` is `1 ∈ K`, `ci == 1` is `Y ∈ E \ K`, `2..base_end` is `K`, `>= base_end` is `E \ K`.
            if ci == 1 || ci >= base_end {
                all_base_k = false;
            }
        }
        match (has_ab, all_base_k) {
            (false, true) => {
                pages.push(PageKind::LinearK);
                page_slot.push(n_link_pages as u32);
                n_link_pages += 1;
            }
            (false, false) => {
                pages.push(PageKind::LinearE);
                page_slot.push(n_line_pages as u32);
                n_line_pages += 1;
            }
            (true, true) => {
                pages.push(PageKind::BaseK);
                page_slot.push(n_basek_pages as u32);
                n_basek_pages += 1;
            }
            (true, false) => {
                pages.push(PageKind::FullE);
                page_slot.push(n_fulle_pages as u32);
                n_fulle_pages += 1;
            }
        }
        r_lo = r_hi;
    }

    MatrixPlan {
        circ: circ as *const Circuit as usize,
        rows,
        ents,
        base_k,
        full_e,
        pages,
        page_row_bounds,
        page_slot,
        n_bit_pages,
        n_link_pages,
        n_line_pages,
        n_basek_pages,
        n_fulle_pages,
    }
}

/// Hoisted toggle (`LVM6_R3TYPED_PAGED=1|0`, default `1`) for Idea 068 Page-Typed `r3typed` zerocheck
/// (`Empty`/`PureBit`/`LinearK`/`LinearE`/`BaseK`/`FullE` compact L3-resident layout + 16-bin zero-mul
/// Rounds 0–2 + char-2 vanishing Round-2 cross term).
#[inline]
fn use_r3typed_paged() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("LVM6_R3TYPED_PAGED").is_none_or(|v| v != "0"))
}

/// Hoisted toggle (`LVM6_VD_RECOVER=1|0`, default `1`) for Idea 068 algebraic `v_D` recovery
/// (`v_D = (gamma^2)^-1 * (u(r_y) + v_A + gamma * v_B) + v_W`, skipping `o == 2` in `col_vals` on Steps 1–15).
#[inline]
fn use_vd_recover() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("LVM6_VD_RECOVER").is_none_or(|v| v != "0"))
}

/// Hoisted toggle (`LVM6_ZERO_COLVALS=1|0`, default `1`) for Idea 071 Part A: Zero-`col_vals`
/// `MergedByY` + contiguous 8-wide AVX-512 `PureBit` wiring + `NO-o2` / `ALL-o` 2L `Phi_Q` mats.
#[inline]
pub(crate) fn use_zero_colvals() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("LVM6_ZERO_COLVALS").is_none_or(|v| v != "0"))
}

/// Hoisted toggle (`LVM6_R3_ZC_V2=1|0`, default `1`) for Idea 050 5-scalar char-2 `v = 2` zerocheck
/// prefix + direct 4:1 fused fold (`fold4_zc_into`).
#[inline]
fn use_zc_v2() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("LVM6_R3_ZC_V2").is_none_or(|v| v != "0"))
}

/// Whether `MATRIX_PLAN` paged zerocheck is active (skipping the unused `28 MiB` `PackedEnts` table in `phi_prepare`).
#[inline]
pub fn use_paged_zc() -> bool {
    use_r3typed_paged() && use_zc_v2()
}

/// Hoisted toggle (`LVM6_R3_WIRING_V2=1|0`, default `1`) for Idea 050 8-scalar base-field `v = 2`
/// wiring product sumcheck + direct 4:1 base-field fold (`fold4_sum_into`).
#[inline]
fn use_wiring_v2() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("LVM6_R3_WIRING_V2").is_none_or(|v| v != "0"))
}

/// Initial zerocheck summary passed from [`mat_abc_copies`] into [`zerocheck`].
enum ZcFirst {
    /// Standard Round 0 `[c1, c2]`.
    V1([F128; 2]),
    /// Idea 050 5-scalar char-2 vanishing-square summary `[u0, u1, v0, v1, w]` covering Rounds 0 and 1.
    V2([F128; 5]),
}

/// Initial wiring product-sumcheck summary passed from [`wiring_u_par`] into [`product_sumcheck_base`].
enum WireFirst {
    /// Standard Round 0 `[c0, c2]`.
    V1([F128; 2]),
    /// Idea 050 8-scalar base-field summary `[p00, p10, p01, d0, d1, v0, v1, w]` covering Rounds 0 and 1.
    V2([F128; 8]),
}

fn mat_abc_copies(circ: &Circuit, zs: &[&[F64]], tau_hi: &[F128], check: bool) -> ([Vec<F128>; 3], ZcFirst) {
    const ZC_EQ_LOW: usize = 10;
    let n = 1usize << X_VARS;
    assert_eq!(1usize << tau_hi.len(), zs.len() * (n / 2));
    let v2 = use_zc_v2() && tau_hi.len() >= 1 + ZC_EQ_LOW;
    let (eq_low, eq_high) = if v2 {
        (eq_table(&tau_hi[1..1 + ZC_EQ_LOW]), eq_table(&tau_hi[1 + ZC_EQ_LOW..]))
    } else {
        (eq_table(&tau_hi[..ZC_EQ_LOW]), eq_table(&tau_hi[ZC_EQ_LOW..]))
    };
    let local;
    let plan = match MATRIX_PLAN.get().filter(|m| m.circ == circ as *const Circuit as usize) {
        Some(m) => m,
        None => {
            local = matrix_plan_of(circ);
            &local
        }
    };
    // SAFETY: every task writes or zeroes every element of its own range `at + x_lo .. at + x_hi`.
    let mut m: [Vec<F128>; 3] = std::array::from_fn(|_| unsafe { primitives::uninit_vec(zs.len() * n) });
    let p = [Shared(m[0].as_mut_ptr()), Shared(m[1].as_mut_ptr()), Shared(m[2].as_mut_ptr())];
    let (rows, ents, base_k, full_e) = (&plan.rows, &plan.ents, &plan.base_k, &plan.full_e);
    let base_end = base_k.len();
    let tasks = 256;
    const { assert!((1usize << X_VARS) % (256 * (4 << ZC_EQ_LOW)) == 0) };
    let (bad, sums5) = parallel::map_reduce(
        tasks * zs.len(),
        || (None, [F128::ZERO; 5]),
        |t| {
            let p = &p;
            let (copy, k) = (t / tasks, t % tasks);
            let (z, at) = (zs[copy], copy * n);
            let (x_lo, x_hi) = ((n * k / tasks) as u32, (n * (k + 1) / tasks) as u32);
            let len = (x_hi - x_lo) as usize;
            let r_lo = rows.partition_point(|&(x, _)| x < x_lo);
            let r_hi = rows.partition_point(|&(x, _)| x < x_hi);
            let mut cur = x_lo as usize;
            for ri in r_lo..r_hi {
                let (x, s) = (rows[ri].0 as usize, (rows[ri].1 & 0x0fff_ffff) as usize);
                let e_end = (rows[ri + 1].1 & 0x0fff_ffff) as usize;
                if x > cur {
                    let gap = x - cur;
                    for q in p {
                        zero_f128_inline(unsafe { std::slice::from_raw_parts_mut(q.at(at + cur), gap) });
                    }
                }
                let tag = rows[ri].1 >> 28;
                if tag != 0 {
                    let v = |j: usize| z[(ents[s+j] & ((1 << 21)-1)) as usize].0;
                    let e = |j| F128::new(v(j), 0);
                    let pair = |j: usize| F128::new(v(j), v(j+1));
                    let zero = F128::ZERO;
                    let [a,b,c] = match tag {
                        1 => [e(0), e(1), e(2)],
                        2 => [pair(0), pair(2), pair(4)+pair(6)],
                        3 => [zero, zero, e(0)+e(1)+e(2)],
                        4 => [e(0), e(1), zero],
                        5 => [zero, zero, pair(0)+pair(2)+pair(4)],
                        6 => [e(0), e(1), e(2)+e(3)],
                        7 => [zero, zero, e(0)+e(1)],
                        _ => unreachable!(),
                    };
                    // Each task owns this row, exactly as in the generic path.
                    unsafe {
                        *p[0].at(at + x) = a;
                        *p[1].at(at + x) = b;
                        *p[2].at(at + x) = c;
                    }
                    cur = x + 1;
                    continue;
                }
                let mut c0 = [0u64; 4];
                let mut c1 = [0u64; 4];
                let mut uk = [std::mem::MaybeUninit::<u128>::uninit(); 4];
                let mut unred = [std::mem::MaybeUninit::<primitives::field::F128Unreduced>::uninit(); 4];
                let mut has_k = 0u8;
                let mut has_u = 0u8;
                let pf = typed_prefetch();
                let slice = &ents[s..e_end];
                for (idx, &pe) in slice.iter().enumerate() {
                    #[cfg(target_arch = "x86_64")]
                    if pf && idx + 4 < slice.len() {
                        let ny = (slice[idx + 4] & ((1 << 21) - 1)) as usize;
                        unsafe {
                            core::arch::x86_64::_mm_prefetch(z.as_ptr().add(ny).cast(), core::arch::x86_64::_MM_HINT_T0);
                        }
                    }
                    let y = (pe & ((1 << 21) - 1)) as usize;
                    let o = ((pe >> 21) & 3) as usize;
                    let ci = (pe >> 23) as usize;
                    let kv = unsafe { *z.get_unchecked(y) };
                    if ci == 0 {
                        c0[o] ^= kv.0;
                    } else if ci == 1 {
                        c1[o] ^= kv.0;
                    } else if ci < base_end {
                        let kc = unsafe { *base_k.get_unchecked(ci) };
                        let p = primitives::field::gf2_64::mul_wide(kc, kv.0);
                        if (has_k >> o) & 1 == 0 {
                            uk[o].write(p);
                            has_k |= 1 << o;
                        } else {
                            // SAFETY: `has_k` bit `o` was set on a prior iteration.
                            unsafe { *uk[o].assume_init_mut() ^= p };
                        }
                    } else {
                        let p = unsafe { full_e.get_unchecked(ci - base_end) }.mul_base_unreduced(kv);
                        if (has_u >> o) & 1 == 0 {
                            unred[o].write(p);
                            has_u |= 1 << o;
                        } else {
                            // SAFETY: `has_u` bit `o` was set on a prior iteration.
                            unsafe { *unred[o].assume_init_mut() ^= p };
                        }
                    }
                }
                if has_k != 0 {
                    for o in 0..3 {
                        if (has_k >> o) & 1 != 0 {
                            // SAFETY: `has_k` bit `o` guarantees `uk[o]` was initialized.
                            c0[o] ^= primitives::field::gf2_64::reduce(unsafe { uk[o].assume_init() });
                        }
                    }
                }
                let mut acc = [F128::new(c0[0], c1[0]), F128::new(c0[1], c1[1]), F128::new(c0[2], c1[2])];
                if has_u != 0 {
                    for o in 0..3 {
                        if (has_u >> o) & 1 != 0 {
                            // SAFETY: `has_u` bit `o` guarantees `unred[o]` was initialized.
                            acc[o] += unsafe { unred[o].assume_init() }.reduce();
                        }
                    }
                }
                unsafe {
                    *p[0].at(at + x) = acc[0];
                    *p[1].at(at + x) = acc[1];
                    *p[2].at(at + x) = acc[2];
                }
                cur = x + 1;
            }
            if cur < x_hi as usize {
                let gap = x_hi as usize - cur;
                for q in p {
                    zero_f128_inline(unsafe { std::slice::from_raw_parts_mut(q.at(at + cur), gap) });
                }
            }
            // SAFETY: this task's own range, written/zeroed above; no other task touches it during the dispatch.
            let [a, b, c] = p.each_ref().map(|q| unsafe { std::slice::from_raw_parts(q.at(at + x_lo as usize), len) });
            let bad = if check {
                let mut nz = false;
                let mut i = 0usize;
                if PACKED {
                    while i + 8 <= len {
                        let a8 = load8(a, i);
                        let b8 = load8(b, i);
                        let c8 = load8(c, i);
                        if !(a8 * b8 + c8).is_all_zero() {
                            nz = true;
                            break;
                        }
                        i += 8;
                    }
                }
                if nz || (i..len).any(|x| !(a[x] * b[x] + c[x]).is_zero()) {
                    (0..len).find(|&x| !(a[x] * b[x] + c[x]).is_zero()).map(|x| at + x_lo as usize + x)
                } else {
                    None
                }
            } else {
                None
            };
            let mut s = [F128::ZERO; 5];
            if v2 {
                let q_base = (at + x_lo as usize) / 4;
                let block_quads = 1usize << ZC_EQ_LOW;
                for sub in 0..(len / 4) >> ZC_EQ_LOW {
                    let off = sub * (4 * block_quads);
                    let ps = zc_quads(&a[off..][..4 * block_quads], &b[off..][..4 * block_quads], &eq_low, 0, block_quads);
                    let h = eq_high[(q_base >> ZC_EQ_LOW) + sub];
                    for idx in 0..5 {
                        s[idx] += h * ps[idx];
                    }
                }
            } else {
                let j_base = (at + x_lo as usize) / 2;
                let block_pairs = 1usize << ZC_EQ_LOW;
                for sub in 0..(len / 2) >> ZC_EQ_LOW {
                    let off = sub * (2 * block_pairs);
                    let ps = zc_pairs(&a[off..][..2 * block_pairs], &b[off..][..2 * block_pairs], &c[off..][..2 * block_pairs], &eq_low, 0, block_pairs);
                    let h = eq_high[(j_base >> ZC_EQ_LOW) + sub];
                    s[0] += h * ps[0];
                    s[1] += h * ps[1];
                }
            }
            (bad, s)
        },
        |(p, s), (q, t)| {
            let bad = match (p, q) {
                (Some(p), Some(q)) => Some(p.min(q)),
                (p, q) => p.or(q),
            };
            (bad, std::array::from_fn(|i| s[i] + t[i]))
        },
    );
    if let Some(x) = bad {
        panic!("typed witness: the relation fails at slot {x}");
    }
    let first = if v2 { ZcFirst::V2(sums5) } else { ZcFirst::V1([sums5[0], sums5[1]]) };
    (m, first)
}

/// Compact L3-resident page-typed storage for `(M_A z, M_B z, M_D z + M_W z)` (`~8.1 MiB`/copy vs `48 MiB`).
struct PagedAbc {
    n_copies: usize,
    /// Packed `PureBit` pages: 32 bytes (64 4-bit nibbles, row-major) per page.
    bit_bytes: Vec<[u8; 32]>,
    /// `LinearK` pages: 256 base-field `C` words per page (`A = B = 0`).
    lin_k: Vec<F64>,
    /// `LinearE` pages: 256 extension `C` elements per page (`A = B = 0`).
    lin_e: Vec<F128>,
    /// `BaseK` pages: `3 * 256` base-field words per page (`[a[256], b[256], c[256]]`).
    base_k: Vec<F64>,
    /// `FullE` pages: `3 * 256` extension elements per page (`[a[256], b[256], c[256]]`).
    full_e: Vec<F128>,
}

/// Idea 068: base-field `zc_quads_k` over 64 quads (256 rows) of a `BaseK` page (`-50%` CLMULs vs `zc_quads`).
#[inline(always)]
fn zc_quads_k(a: &[F64], b: &[F64], eq_page: &[F128]) -> [F128; 5] {
    debug_assert_eq!(a.len(), PAGE_ROWS);
    debug_assert_eq!(b.len(), PAGE_ROWS);
    debug_assert_eq!(eq_page.len(), PAGE_ROWS / 4);
    let mut s = [F128::ZERO; 5];
    if PACKED {
        let mut acc = [zero8(); 5];
        for q in (0..PAGE_ROWS / 4).step_by(8) {
            let [a00, a10, a01, a11] = quad8_k(a[4 * q..4 * q + 32].try_into().unwrap());
            let [b00, b10, b01, b11] = quad8_k(b[4 * q..4 * q + 32].try_into().unwrap());
            let (da0, db0) = (a00 + a10, b00 + b10);
            let (da1, db1) = (a01 + a11, b01 + b11);
            let (dla0, dlb0) = (a00 + a01, b00 + b01);
            let (dla1, dlb1) = (a10 + a11, b10 + b11);
            let (da11, db11) = (da0 + da1, db0 + db1);
            let e = load8(eq_page, q);
            acc[0] ^= e.mul_base_unreduced(mul_f64x8(da0, db0));
            acc[1] ^= e.mul_base_unreduced(mul_f64x8(da1, db1));
            acc[2] ^= e.mul_base_unreduced(mul_f64x8(dla0, dlb0));
            acc[3] ^= e.mul_base_unreduced(mul_f64x8(dla1, dlb1));
            acc[4] ^= e.mul_base_unreduced(mul_f64x8(da11, db11));
        }
        for (dst, acc) in s.iter_mut().zip(acc) {
            *dst = acc.reduce();
        }
    } else {
        for q in 0..PAGE_ROWS / 4 {
            let (a00, a10, a01, a11) = (a[4 * q], a[4 * q + 1], a[4 * q + 2], a[4 * q + 3]);
            let (b00, b10, b01, b11) = (b[4 * q], b[4 * q + 1], b[4 * q + 2], b[4 * q + 3]);
            let (da0, db0) = (a00 + a10, b00 + b10);
            let (da1, db1) = (a01 + a11, b01 + b11);
            let (dla0, dlb0) = (a00 + a01, b00 + b01);
            let (dla1, dlb1) = (a10 + a11, b10 + b11);
            let (da11, db11) = (da0 + da1, db0 + db1);
            let e = eq_page[q];
            s[0] += e.mul_base(da0 * db0);
            s[1] += e.mul_base(da1 * db1);
            s[2] += e.mul_base(dla0 * dlb0);
            s[3] += e.mul_base(dla1 * dlb1);
            s[4] += e.mul_base(da11 * db11);
        }
    }
    s
}

/// Idea 068: populate compact page-typed [`PagedAbc`], check the witness relation (`relation-late`), and
/// accumulate the exact 5-scalar `v = 2` zerocheck summary `[u0, u1, v0, v1, w]` in one L3-resident pass.
#[inline(never)]
fn mat_abc_copies_paged(
    plan: &MatrixPlan,
    zs: &[&[F64]],
    tau_hi: &[F128],
    check: bool,
) -> (PagedAbc, [F128; 5]) {
    if use_pack13_typed() {
        mat_abc_copies_paged_impl::<true>(plan, zs, tau_hi, check)
    } else {
        mat_abc_copies_paged_baseline(plan, zs, tau_hi, check)
    }
}

#[cold]
#[inline(never)]
fn mat_abc_copies_paged_baseline(
    plan: &MatrixPlan,
    zs: &[&[F64]],
    tau_hi: &[F128],
    check: bool,
) -> (PagedAbc, [F128; 5]) {
    mat_abc_copies_paged_impl::<false>(plan, zs, tau_hi, check)
}

fn mat_abc_copies_paged_impl<const FAST: bool>(
    plan: &MatrixPlan,
    zs: &[&[F64]],
    tau_hi: &[F128],
    check: bool,
) -> (PagedAbc, [F128; 5]) {
    const ZC_EQ_LOW: usize = 10;
    const TASKS: usize = 256;
    const PAGES_PER_TASK: usize = NUM_PAGES / TASKS; // 16 pages = 4,096 rows = 1,024 quads = 1 `eq_low` block
    const _: () = assert!(PAGES_PER_TASK * (PAGE_ROWS / 4) == (1usize << ZC_EQ_LOW));

    let n = 1usize << X_VARS;
    let n_copies = zs.len();
    assert_eq!(1usize << tau_hi.len(), n_copies * (n / 2));
    assert!(tau_hi.len() >= 1 + ZC_EQ_LOW);
    let eq_low = eq_table(&tau_hi[1..1 + ZC_EQ_LOW]);
    let eq_high = eq_table(&tau_hi[1 + ZC_EQ_LOW..]);
    assert!(eq_low.len() >= (1usize << ZC_EQ_LOW) && eq_high.len() >= TASKS * n_copies);
    assert!(
        plan.pages.len() == NUM_PAGES
            && plan.page_slot.len() == NUM_PAGES
            && plan.page_row_bounds.len() == NUM_PAGES
    );
    assert!(zs.iter().all(|z| z.len() >= (1usize << Y_VARS)));

    // SAFETY: each pool task owns disjoint pages and writes every element of its allocated page slots before return.
    let mut bit_bytes: Vec<[u8; 32]> = unsafe { primitives::uninit_vec(n_copies * plan.n_bit_pages) };
    let mut lin_k: Vec<F64> = unsafe { primitives::uninit_vec(n_copies * plan.n_link_pages * PAGE_ROWS) };
    let mut lin_e: Vec<F128> = unsafe { primitives::uninit_vec(n_copies * plan.n_line_pages * PAGE_ROWS) };
    let mut base_k_buf: Vec<F64> = unsafe { primitives::uninit_vec(n_copies * plan.n_basek_pages * 3 * PAGE_ROWS) };
    let mut full_e_buf: Vec<F128> = unsafe { primitives::uninit_vec(n_copies * plan.n_fulle_pages * 3 * PAGE_ROWS) };

    let p_bit = SharedPtr(bit_bytes.as_mut_ptr());
    let p_link = SharedPtr(lin_k.as_mut_ptr());
    let p_line = SharedPtr(lin_e.as_mut_ptr());
    let p_basek = SharedPtr(base_k_buf.as_mut_ptr());
    let p_fulle = SharedPtr(full_e_buf.as_mut_ptr());

    let (rows, ents, base_k, full_e) = (&plan.rows, &plan.ents, &plan.base_k, &plan.full_e);
    let base_end = base_k.len();
    #[cfg(target_arch = "x86_64")]
    let pf = typed_prefetch();

    let (bad, sums5) = parallel::map_reduce(
        TASKS * n_copies,
        || (None, [F128::ZERO; 5]),
        |t| {
            let (copy, k) = (t / TASKS, t % TASKS);
            let z = zs[copy];
            let page_lo = k * PAGES_PER_TASK;
            let mut bad: Option<usize> = None;
            let mut bit_bin = [F128::ZERO; 16];
            let mut blk_s = [F128::ZERO; 5];

            for p_off in 0..PAGES_PER_TASK {
                let p = page_lo + p_off;
                let x_lo = p * PAGE_ROWS;
                let eq_off = p_off * (PAGE_ROWS / 4);
                let (slot, r_lo, r_hi, kind) = if FAST {
                    // SAFETY: `p < NUM_PAGES == plan.pages.len() == plan.page_slot.len() == plan.page_row_bounds.len()`.
                    unsafe {
                        let rb = *plan.page_row_bounds.get_unchecked(p);
                        (*plan.page_slot.get_unchecked(p) as usize, rb.0 as usize, rb.1 as usize, *plan.pages.get_unchecked(p))
                    }
                } else {
                    (
                        plan.page_slot[p] as usize,
                        plan.page_row_bounds[p].0 as usize,
                        plan.page_row_bounds[p].1 as usize,
                        plan.pages[p],
                    )
                };

                match kind {
                    PageKind::Empty => continue,
                    PageKind::PureBit { y0 } => {
                        let src = if FAST {
                            // SAFETY: `MatrixPlan` verified `y0 + PAGE_ROWS <= (1 << Y_VARS) <= z.len()`.
                            unsafe { z.get_unchecked(y0 as usize..y0 as usize + PAGE_ROWS) }
                        } else {
                            &z[y0 as usize..y0 as usize + PAGE_ROWS]
                        };
                        // SAFETY: disjoint `(copy, slot)` owned exclusively by this task.
                        let dst: &mut [u8; 32] =
                            unsafe { &mut *p_bit.at(copy * plan.n_bit_pages + slot) };
                        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
                        let non_bool: bool = unsafe {
                            use core::arch::x86_64::{
                                _mm512_loadu_si512, _mm512_set1_epi64, _mm512_test_epi64_mask,
                            };
                            let not_one = _mm512_set1_epi64(!1u64 as i64);
                            let one = _mm512_set1_epi64(1i64);
                            let mut nb = 0u8;
                            for bi in 0..32 {
                                let v = _mm512_loadu_si512(src.as_ptr().add(8 * bi).cast());
                                nb |= _mm512_test_epi64_mask(v, not_one);
                                *dst.get_unchecked_mut(bi) = _mm512_test_epi64_mask(v, one);
                            }
                            nb != 0
                        };
                        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
                        let non_bool: bool = {
                            let mut nb = 0u64;
                            for bi in 0..32 {
                                let mut byte = 0u8;
                                for bit in 0..8 {
                                    let w = src[8 * bi + bit].0;
                                    nb |= w & !1u64;
                                    byte |= ((w & 1) as u8) << bit;
                                }
                                dst[bi] = byte;
                            }
                            nb != 0
                        };
                        if check && non_bool && bad.is_none() {
                            if let Some(idx) = src.iter().position(|w| w.0 > 1) {
                                bad = Some(copy * n + x_lo + idx);
                            }
                        }
                        for bi in 0..32 {
                            let b = if FAST { unsafe { *dst.get_unchecked(bi) } } else { dst[bi] };
                            let lo_nib = (b & 0xF) as usize;
                            let hi_nib = (b >> 4) as usize;
                            if FAST {
                                // SAFETY: `lo_nib, hi_nib < 16 == bit_bin.len()`; `eq_off + 2*bi + 1 < 1024 <= eq_low.len()`.
                                unsafe {
                                    if lo_nib != 0 && lo_nib != 0xF {
                                        *bit_bin.get_unchecked_mut(lo_nib) += *eq_low.get_unchecked(eq_off + 2 * bi);
                                    }
                                    if hi_nib != 0 && hi_nib != 0xF {
                                        *bit_bin.get_unchecked_mut(hi_nib) += *eq_low.get_unchecked(eq_off + 2 * bi + 1);
                                    }
                                }
                            } else {
                                if lo_nib != 0 && lo_nib != 0xF {
                                    bit_bin[lo_nib] += eq_low[eq_off + 2 * bi];
                                }
                                if hi_nib != 0 && hi_nib != 0xF {
                                    bit_bin[hi_nib] += eq_low[eq_off + 2 * bi + 1];
                                }
                            }
                        }
                    }
                    PageKind::LinearK => {
                        let base = (copy * plan.n_link_pages + slot) * PAGE_ROWS;
                        // SAFETY: disjoint `(copy, slot)` owned exclusively by this task.
                        let c_k = unsafe { std::slice::from_raw_parts_mut(p_link.at(base), PAGE_ROWS) };
                        let mut cur = 0usize;
                        for ri in r_lo..r_hi {
                            let (rx, rmeta, rnext) = if FAST {
                                // SAFETY: `MatrixPlan` guarantees `r_hi < rows.len()` with sentinel at `rows.len() - 1`.
                                unsafe {
                                    let r = *rows.get_unchecked(ri);
                                    (r.0, r.1, rows.get_unchecked(ri + 1).1)
                                }
                            } else {
                                (rows[ri].0, rows[ri].1, rows[ri + 1].1)
                            };
                            let xl = rx as usize - x_lo;
                            if xl > cur {
                                let dst_gap = if FAST {
                                    // SAFETY: `cur < xl < PAGE_ROWS == c_k.len()`.
                                    unsafe { c_k.get_unchecked_mut(cur..xl) }
                                } else {
                                    &mut c_k[cur..xl]
                                };
                                zero_f64_inline(dst_gap);
                            }
                            let s = (rmeta & 0x0fff_ffff) as usize;
                            let e_end = (rnext & 0x0fff_ffff) as usize;
                            let tag = rmeta >> 28;
                            let val = if tag == 3 {
                                if FAST {
                                    unsafe {
                                        let v0 = z.get_unchecked((*ents.get_unchecked(s) & ((1 << 21) - 1)) as usize).0;
                                        let v1 = z.get_unchecked((*ents.get_unchecked(s + 1) & ((1 << 21) - 1)) as usize).0;
                                        let v2 = z.get_unchecked((*ents.get_unchecked(s + 2) & ((1 << 21) - 1)) as usize).0;
                                        v0 ^ v1 ^ v2
                                    }
                                } else {
                                    let v0 = unsafe { z.get_unchecked((ents[s] & ((1 << 21) - 1)) as usize).0 };
                                    let v1 = unsafe { z.get_unchecked((ents[s + 1] & ((1 << 21) - 1)) as usize).0 };
                                    let v2 = unsafe { z.get_unchecked((ents[s + 2] & ((1 << 21) - 1)) as usize).0 };
                                    v0 ^ v1 ^ v2
                                }
                            } else if tag == 7 {
                                if FAST {
                                    unsafe {
                                        let v0 = z.get_unchecked((*ents.get_unchecked(s) & ((1 << 21) - 1)) as usize).0;
                                        let v1 = z.get_unchecked((*ents.get_unchecked(s + 1) & ((1 << 21) - 1)) as usize).0;
                                        v0 ^ v1
                                    }
                                } else {
                                    let v0 = unsafe { z.get_unchecked((ents[s] & ((1 << 21) - 1)) as usize).0 };
                                    let v1 = unsafe { z.get_unchecked((ents[s + 1] & ((1 << 21) - 1)) as usize).0 };
                                    v0 ^ v1
                                }
                            } else {
                                let mut c0 = 0u64;
                                let mut uk = 0u128;
                                let mut has_k = false;
                                let row_ents = if FAST {
                                    // SAFETY: `s <= e_end <= ents.len()` guaranteed by `MatrixPlan`.
                                    unsafe { ents.get_unchecked(s..e_end) }
                                } else {
                                    &ents[s..e_end]
                                };
                                for &pe in row_ents {
                                    let y = (pe & ((1 << 21) - 1)) as usize;
                                    let ci = (pe >> 23) as usize;
                                    let kv = unsafe { z.get_unchecked(y).0 };
                                    if ci == 0 {
                                        c0 ^= kv;
                                    } else {
                                        let kc = unsafe { *base_k.get_unchecked(ci) };
                                        uk ^= primitives::field::gf2_64::mul_wide(kc, kv);
                                        has_k = true;
                                    }
                                }
                                if has_k {
                                    c0 ^= primitives::field::gf2_64::reduce(uk);
                                }
                                c0
                            };
                            if FAST {
                                // SAFETY: `xl < PAGE_ROWS == c_k.len()`.
                                unsafe { *c_k.get_unchecked_mut(xl) = F64(val) };
                            } else {
                                c_k[xl] = F64(val);
                            }
                            cur = xl + 1;
                        }
                        if cur < PAGE_ROWS {
                            let tail = if FAST {
                                unsafe { c_k.get_unchecked_mut(cur..PAGE_ROWS) }
                            } else {
                                &mut c_k[cur..PAGE_ROWS]
                            };
                            zero_f64_inline(tail);
                        }
                        if check && bad.is_none() {
                            if let Some(idx) = c_k.iter().position(|w| w.0 != 0) {
                                bad = Some(copy * n + x_lo + idx);
                            }
                        }
                    }
                    PageKind::LinearE => {
                        let base = (copy * plan.n_line_pages + slot) * PAGE_ROWS;
                        // SAFETY: disjoint `(copy, slot)` owned exclusively by this task.
                        let c_e = unsafe { std::slice::from_raw_parts_mut(p_line.at(base), PAGE_ROWS) };
                        let mut cur = 0usize;
                        for ri in r_lo..r_hi {
                            let (rx, rmeta, rnext) = if FAST {
                                unsafe {
                                    let r = *rows.get_unchecked(ri);
                                    (r.0, r.1, rows.get_unchecked(ri + 1).1)
                                }
                            } else {
                                (rows[ri].0, rows[ri].1, rows[ri + 1].1)
                            };
                            let xl = rx as usize - x_lo;
                            if xl > cur {
                                let dst_gap = if FAST {
                                    unsafe { c_e.get_unchecked_mut(cur..xl) }
                                } else {
                                    &mut c_e[cur..xl]
                                };
                                zero_f128_inline(dst_gap);
                            }
                            let s = (rmeta & 0x0fff_ffff) as usize;
                            let e_end = (rnext & 0x0fff_ffff) as usize;
                            let tag = rmeta >> 28;
                            let val = if tag == 3 {
                                let v = |j: usize| unsafe {
                                    let pe = if FAST { *ents.get_unchecked(s + j) } else { ents[s + j] };
                                    z.get_unchecked((pe & ((1 << 21) - 1)) as usize).0
                                };
                                F128::new(v(0) ^ v(1) ^ v(2), 0)
                            } else if tag == 5 {
                                let v = |j: usize| unsafe {
                                    let pe = if FAST { *ents.get_unchecked(s + j) } else { ents[s + j] };
                                    z.get_unchecked((pe & ((1 << 21) - 1)) as usize).0
                                };
                                F128::new(v(0) ^ v(2) ^ v(4), v(1) ^ v(3) ^ v(5))
                            } else if tag == 7 {
                                let v = |j: usize| unsafe {
                                    let pe = if FAST { *ents.get_unchecked(s + j) } else { ents[s + j] };
                                    z.get_unchecked((pe & ((1 << 21) - 1)) as usize).0
                                };
                                F128::new(v(0) ^ v(1), 0)
                            } else {
                                let mut c0 = 0u64;
                                let mut c1 = 0u64;
                                let mut uk = 0u128;
                                let mut has_k = false;
                                let mut unred = primitives::field::F128Unreduced::ZERO;
                                let mut has_u = false;
                                let row_ents = if FAST {
                                    unsafe { ents.get_unchecked(s..e_end) }
                                } else {
                                    &ents[s..e_end]
                                };
                                for &pe in row_ents {
                                    let y = (pe & ((1 << 21) - 1)) as usize;
                                    let ci = (pe >> 23) as usize;
                                    let kv = unsafe { *z.get_unchecked(y) };
                                    if ci == 0 {
                                        c0 ^= kv.0;
                                    } else if ci == 1 {
                                        c1 ^= kv.0;
                                    } else if ci < base_end {
                                        let kc = unsafe { *base_k.get_unchecked(ci) };
                                        uk ^= primitives::field::gf2_64::mul_wide(kc, kv.0);
                                        has_k = true;
                                    } else {
                                        unred ^= unsafe { full_e.get_unchecked(ci - base_end) }.mul_base_unreduced(kv);
                                        has_u = true;
                                    }
                                }
                                if has_k {
                                    c0 ^= primitives::field::gf2_64::reduce(uk);
                                }
                                let mut acc = F128::new(c0, c1);
                                if has_u {
                                    acc += unred.reduce();
                                }
                                acc
                            };
                            if FAST {
                                unsafe { *c_e.get_unchecked_mut(xl) = val };
                            } else {
                                c_e[xl] = val;
                            }
                            cur = xl + 1;
                        }
                        if cur < PAGE_ROWS {
                            let tail = if FAST {
                                unsafe { c_e.get_unchecked_mut(cur..PAGE_ROWS) }
                            } else {
                                &mut c_e[cur..PAGE_ROWS]
                            };
                            zero_f128_inline(tail);
                        }
                        if check && bad.is_none() {
                            if let Some(idx) = c_e.iter().position(|v| !v.is_zero()) {
                                bad = Some(copy * n + x_lo + idx);
                            }
                        }
                    }
                    PageKind::BaseK => {
                        let base = (copy * plan.n_basek_pages + slot) * (3 * PAGE_ROWS);
                        // SAFETY: disjoint `(copy, slot)` owned exclusively by this task.
                        let page = unsafe { std::slice::from_raw_parts_mut(p_basek.at(base), 3 * PAGE_ROWS) };
                        let (a_k, rest) = page.split_at_mut(PAGE_ROWS);
                        let (b_k, c_k) = rest.split_at_mut(PAGE_ROWS);
                        let mut cur = 0usize;
                        for ri in r_lo..r_hi {
                            let (rx, rmeta, rnext) = if FAST {
                                unsafe {
                                    let r = *rows.get_unchecked(ri);
                                    (r.0, r.1, rows.get_unchecked(ri + 1).1)
                                }
                            } else {
                                (rows[ri].0, rows[ri].1, rows[ri + 1].1)
                            };
                            let xl = rx as usize - x_lo;
                            if xl > cur {
                                if FAST {
                                    unsafe {
                                        zero_f64_inline(a_k.get_unchecked_mut(cur..xl));
                                        zero_f64_inline(b_k.get_unchecked_mut(cur..xl));
                                        zero_f64_inline(c_k.get_unchecked_mut(cur..xl));
                                    }
                                } else {
                                    zero_f64_inline(&mut a_k[cur..xl]);
                                    zero_f64_inline(&mut b_k[cur..xl]);
                                    zero_f64_inline(&mut c_k[cur..xl]);
                                }
                            }
                            let s = (rmeta & 0x0fff_ffff) as usize;
                            let e_end = (rnext & 0x0fff_ffff) as usize;
                            let tag = rmeta >> 28;
                            let [av, bv, cv] = if tag != 0 {
                                let v = |j: usize| unsafe {
                                    let pe = if FAST { *ents.get_unchecked(s + j) } else { ents[s + j] };
                                    z.get_unchecked((pe & ((1 << 21) - 1)) as usize).0
                                };
                                match tag {
                                    1 => [v(0), v(1), v(2)],
                                    3 => [0, 0, v(0) ^ v(1) ^ v(2)],
                                    4 => [v(0), v(1), 0],
                                    6 => [v(0), v(1), v(2) ^ v(3)],
                                    7 => [0, 0, v(0) ^ v(1)],
                                    _ => unreachable!(),
                                }
                            } else {
                                let mut c0 = [0u64; 4];
                                let mut uk = [0u128; 4];
                                let mut has_k = 0u8;
                                let row_ents = if FAST {
                                    unsafe { ents.get_unchecked(s..e_end) }
                                } else {
                                    &ents[s..e_end]
                                };
                                for &pe in row_ents {
                                    let y = (pe & ((1 << 21) - 1)) as usize;
                                    let o = ((pe >> 21) & 3) as usize;
                                    let ci = (pe >> 23) as usize;
                                    let kv = unsafe { z.get_unchecked(y).0 };
                                    if ci == 0 {
                                        c0[o] ^= kv;
                                    } else {
                                        let kc = unsafe { *base_k.get_unchecked(ci) };
                                        uk[o] ^= primitives::field::gf2_64::mul_wide(kc, kv);
                                        has_k |= 1 << o;
                                    }
                                }
                                if has_k != 0 {
                                    for o in 0..3 {
                                        if (has_k >> o) & 1 != 0 {
                                            c0[o] ^= primitives::field::gf2_64::reduce(uk[o]);
                                        }
                                    }
                                }
                                [c0[0], c0[1], c0[2]]
                            };
                            if FAST {
                                unsafe {
                                    *a_k.get_unchecked_mut(xl) = F64(av);
                                    *b_k.get_unchecked_mut(xl) = F64(bv);
                                    *c_k.get_unchecked_mut(xl) = F64(cv);
                                }
                            } else {
                                a_k[xl] = F64(av);
                                b_k[xl] = F64(bv);
                                c_k[xl] = F64(cv);
                            }
                            cur = xl + 1;
                        }
                        if cur < PAGE_ROWS {
                            if FAST {
                                unsafe {
                                    zero_f64_inline(a_k.get_unchecked_mut(cur..PAGE_ROWS));
                                    zero_f64_inline(b_k.get_unchecked_mut(cur..PAGE_ROWS));
                                    zero_f64_inline(c_k.get_unchecked_mut(cur..PAGE_ROWS));
                                }
                            } else {
                                zero_f64_inline(&mut a_k[cur..PAGE_ROWS]);
                                zero_f64_inline(&mut b_k[cur..PAGE_ROWS]);
                                zero_f64_inline(&mut c_k[cur..PAGE_ROWS]);
                            }
                        }
                        if check && bad.is_none() {
                            let mut nz = false;
                            if PACKED {
                                for i in (0..PAGE_ROWS).step_by(8) {
                                    let a8 = primitives::field::F64x8::from_array(a_k[i..i + 8].try_into().unwrap());
                                    let b8 = primitives::field::F64x8::from_array(b_k[i..i + 8].try_into().unwrap());
                                    let c8 = primitives::field::F64x8::from_array(c_k[i..i + 8].try_into().unwrap());
                                    if f64x8_any_nonzero(mul_f64x8(a8, b8) + c8) {
                                        nz = true;
                                        break;
                                    }
                                }
                            } else {
                                nz = (0..PAGE_ROWS).any(|i| (a_k[i] * b_k[i] + c_k[i]).0 != 0);
                            }
                            if nz {
                                if let Some(idx) = (0..PAGE_ROWS).find(|&i| (a_k[i] * b_k[i] + c_k[i]).0 != 0) {
                                    bad = Some(copy * n + x_lo + idx);
                                }
                            }
                        }
                        let ps = zc_quads_k(
                            a_k,
                            b_k,
                            if FAST {
                                unsafe { eq_low.get_unchecked(eq_off..eq_off + PAGE_ROWS / 4) }
                            } else {
                                &eq_low[eq_off..eq_off + PAGE_ROWS / 4]
                            },
                        );
                        for idx in 0..5 {
                            blk_s[idx] += ps[idx];
                        }
                    }
                    PageKind::FullE => {
                        let base = (copy * plan.n_fulle_pages + slot) * (3 * PAGE_ROWS);
                        // SAFETY: disjoint `(copy, slot)` owned exclusively by this task.
                        let page = unsafe { std::slice::from_raw_parts_mut(p_fulle.at(base), 3 * PAGE_ROWS) };
                        let (a_e, rest) = page.split_at_mut(PAGE_ROWS);
                        let (b_e, c_e) = rest.split_at_mut(PAGE_ROWS);
                        let mut cur = 0usize;
                        for ri in r_lo..r_hi {
                            let (rx, rmeta, rnext) = if FAST {
                                unsafe {
                                    let r = *rows.get_unchecked(ri);
                                    (r.0, r.1, rows.get_unchecked(ri + 1).1)
                                }
                            } else {
                                (rows[ri].0, rows[ri].1, rows[ri + 1].1)
                            };
                            let xl = rx as usize - x_lo;
                            if xl > cur {
                                if FAST {
                                    unsafe {
                                        zero_f128_inline(a_e.get_unchecked_mut(cur..xl));
                                        zero_f128_inline(b_e.get_unchecked_mut(cur..xl));
                                        zero_f128_inline(c_e.get_unchecked_mut(cur..xl));
                                    }
                                } else {
                                    zero_f128_inline(&mut a_e[cur..xl]);
                                    zero_f128_inline(&mut b_e[cur..xl]);
                                    zero_f128_inline(&mut c_e[cur..xl]);
                                }
                            }
                            let s = (rmeta & 0x0fff_ffff) as usize;
                            let e_end = (rnext & 0x0fff_ffff) as usize;
                            let tag = rmeta >> 28;
                            if tag != 0 {
                                let v = |j: usize| unsafe {
                                    let pe = if FAST { *ents.get_unchecked(s + j) } else { ents[s + j] };
                                    z.get_unchecked((pe & ((1 << 21) - 1)) as usize).0
                                };
                                let e = |j| F128::new(v(j), 0);
                                let pair = |j: usize| F128::new(v(j), v(j + 1));
                                let zero = F128::ZERO;
                                let [a, b, c] = match tag {
                                    1 => [e(0), e(1), e(2)],
                                    2 => [pair(0), pair(2), pair(4) + pair(6)],
                                    3 => [zero, zero, e(0) + e(1) + e(2)],
                                    4 => [e(0), e(1), zero],
                                    5 => [zero, zero, pair(0) + pair(2) + pair(4)],
                                    6 => [e(0), e(1), e(2) + e(3)],
                                    7 => [zero, zero, e(0) + e(1)],
                                    _ => unreachable!(),
                                };
                                if FAST {
                                    unsafe {
                                        *a_e.get_unchecked_mut(xl) = a;
                                        *b_e.get_unchecked_mut(xl) = b;
                                        *c_e.get_unchecked_mut(xl) = c;
                                    }
                                } else {
                                    a_e[xl] = a;
                                    b_e[xl] = b;
                                    c_e[xl] = c;
                                }
                                cur = xl + 1;
                                continue;
                            }
                            let mut c0 = [0u64; 4];
                            let mut c1 = [0u64; 4];
                            let mut uk = [std::mem::MaybeUninit::<u128>::uninit(); 4];
                            let mut unred = [std::mem::MaybeUninit::<primitives::field::F128Unreduced>::uninit(); 4];
                            let mut has_k = 0u8;
                            let mut has_u = 0u8;
                            let slice = if FAST {
                                unsafe { ents.get_unchecked(s..e_end) }
                            } else {
                                &ents[s..e_end]
                            };
                            for (idx, &pe) in slice.iter().enumerate() {
                                #[cfg(target_arch = "x86_64")]
                                if pf && idx + 4 < slice.len() {
                                    let ny = (unsafe { *slice.get_unchecked(idx + 4) } & ((1 << 21) - 1)) as usize;
                                    unsafe {
                                        core::arch::x86_64::_mm_prefetch(z.as_ptr().add(ny).cast(), core::arch::x86_64::_MM_HINT_T0);
                                    }
                                }
                                let y = (pe & ((1 << 21) - 1)) as usize;
                                let o = ((pe >> 21) & 3) as usize;
                                let ci = (pe >> 23) as usize;
                                let kv = unsafe { *z.get_unchecked(y) };
                                if ci == 0 {
                                    c0[o] ^= kv.0;
                                } else if ci == 1 {
                                    c1[o] ^= kv.0;
                                } else if ci < base_end {
                                    let kc = unsafe { *base_k.get_unchecked(ci) };
                                    let p = primitives::field::gf2_64::mul_wide(kc, kv.0);
                                    if (has_k >> o) & 1 == 0 {
                                        uk[o].write(p);
                                        has_k |= 1 << o;
                                    } else {
                                        unsafe { *uk[o].assume_init_mut() ^= p };
                                    }
                                } else {
                                    let p = unsafe { full_e.get_unchecked(ci - base_end) }.mul_base_unreduced(kv);
                                    if (has_u >> o) & 1 == 0 {
                                        unred[o].write(p);
                                        has_u |= 1 << o;
                                    } else {
                                        unsafe { *unred[o].assume_init_mut() ^= p };
                                    }
                                }
                            }
                            if has_k != 0 {
                                for o in 0..3 {
                                    if (has_k >> o) & 1 != 0 {
                                        c0[o] ^= primitives::field::gf2_64::reduce(unsafe { uk[o].assume_init() });
                                    }
                                }
                            }
                            let mut acc = [F128::new(c0[0], c1[0]), F128::new(c0[1], c1[1]), F128::new(c0[2], c1[2])];
                            if has_u != 0 {
                                for o in 0..3 {
                                    if (has_u >> o) & 1 != 0 {
                                        acc[o] += unsafe { unred[o].assume_init() }.reduce();
                                    }
                                }
                            }
                            if FAST {
                                unsafe {
                                    *a_e.get_unchecked_mut(xl) = acc[0];
                                    *b_e.get_unchecked_mut(xl) = acc[1];
                                    *c_e.get_unchecked_mut(xl) = acc[2];
                                }
                            } else {
                                a_e[xl] = acc[0];
                                b_e[xl] = acc[1];
                                c_e[xl] = acc[2];
                            }
                            cur = xl + 1;
                        }
                        if cur < PAGE_ROWS {
                            if FAST {
                                unsafe {
                                    zero_f128_inline(a_e.get_unchecked_mut(cur..PAGE_ROWS));
                                    zero_f128_inline(b_e.get_unchecked_mut(cur..PAGE_ROWS));
                                    zero_f128_inline(c_e.get_unchecked_mut(cur..PAGE_ROWS));
                                }
                            } else {
                                zero_f128_inline(&mut a_e[cur..PAGE_ROWS]);
                                zero_f128_inline(&mut b_e[cur..PAGE_ROWS]);
                                zero_f128_inline(&mut c_e[cur..PAGE_ROWS]);
                            }
                        }
                        if check && bad.is_none() {
                            let mut nz = false;
                            if PACKED {
                                for i in (0..PAGE_ROWS).step_by(8) {
                                    if !(load8(a_e, i) * load8(b_e, i) + load8(c_e, i)).is_all_zero() {
                                        nz = true;
                                        break;
                                    }
                                }
                            } else {
                                nz = (0..PAGE_ROWS).any(|i| !(a_e[i] * b_e[i] + c_e[i]).is_zero());
                            }
                            if nz {
                                if let Some(idx) = (0..PAGE_ROWS).find(|&i| !(a_e[i] * b_e[i] + c_e[i]).is_zero()) {
                                    bad = Some(copy * n + x_lo + idx);
                                }
                            }
                        }
                        let ps = zc_quads(
                            a_e,
                            b_e,
                            if FAST {
                                unsafe { eq_low.get_unchecked(eq_off..eq_off + PAGE_ROWS / 4) }
                            } else {
                                &eq_low[eq_off..eq_off + PAGE_ROWS / 4]
                            },
                            0,
                            PAGE_ROWS / 4,
                        );
                        for idx in 0..5 {
                            blk_s[idx] += ps[idx];
                        }
                    }
                }
            }
            // Reduce the 14 active `PureBit` bins (`idx = 1..15`, zero CLMULs!).
            for idx in 1..15usize {
                let b = bit_bin[idx];
                if !b.is_zero() {
                    let (a00, a10, a01, a11) = (idx & 1, (idx >> 1) & 1, (idx >> 2) & 1, (idx >> 3) & 1);
                    if (a00 ^ a10) != 0 { blk_s[0] += b; }
                    if (a01 ^ a11) != 0 { blk_s[1] += b; }
                    if (a00 ^ a01) != 0 { blk_s[2] += b; }
                    if (a10 ^ a11) != 0 { blk_s[3] += b; }
                    if (a00 ^ a10 ^ a01 ^ a11) != 0 { blk_s[4] += b; }
                }
            }
            let h = if FAST {
                unsafe { *eq_high.get_unchecked(copy * TASKS + k) }
            } else {
                eq_high[copy * TASKS + k]
            };
            let s = std::array::from_fn(|idx| h * blk_s[idx]);
            (bad, s)
        },
        |(p, s), (q, t)| {
            let bad = match (p, q) {
                (Some(p), Some(q)) => Some(p.min(q)),
                (p, q) => p.or(q),
            };
            (bad, std::array::from_fn(|i| s[i] + t[i]))
        },
    );
    if let Some(x) = bad {
        panic!("typed witness: the relation fails at slot {x}");
    }
    (
        PagedAbc {
            n_copies,
            bit_bytes,
            lin_k,
            lin_e,
            base_k: base_k_buf,
            full_e: full_e_buf,
        },
        sums5,
    )
}

/// `Q`'s entries ordered by `y`, packed into 8 bytes each (`x`: bits 0..20, `o`: bits 20..22, `ci`: bits 22..64;
/// `ci == 0` means `c = 1`, `ci == 1` means `c = Y`, `2..base_k.len()` means `c ∈ K`, and `>= base_k.len()` means
/// `c ∈ E \ K`), plus compact nonzero `(y, o)` column index so `M̃_o(r_x, r_y)` avoids rescanning `Q`.
struct ByY {
    circ: usize,
    starts: Vec<u32>,
    ents: Vec<u64>,
    base_k: Vec<u64>,
    full_e: Vec<F128>,
    cols: Vec<u32>,
    col_starts: Vec<u32>,
    /// Compact nonzero `(y, o)` index excluding `o == 2` (`D`) for Idea 068 algebraic `v_D` recovery (`-32.7%`).
    cols_no_d: Vec<u32>,
    col_starts_no_d: Vec<u32>,
}

static BY_Y: std::sync::OnceLock<ByY> = std::sync::OnceLock::new();

/// Chunk width in `y` for [`MergedByY`] (`4,096` words = `64 KiB` of `u`, L2-resident and matching
/// the fused wiring sumcheck chunk size).
const MERGED_CH: usize = 1 << 12;

/// Contiguous `PureBit` (`mask = 0b0111, c = 1`) run lying strictly inside one `MERGED_CH` chunk:
/// `y = y0 + k, x = x0 + k` for `k in 0..len`.
#[derive(Clone, Copy, Debug)]
struct PureBitRun {
    y0: u32,
    x0: u32,
    len: u32,
}

/// Sparse `(yl, mask4)` group inside a `MERGED_CH` chunk (`ym = (yl << 4) | mask4`, `len >= 1`).
#[derive(Clone, Copy, Debug)]
struct MaskGroup {
    ym: u16,
    len: u16,
}

/// Sparse `o == 2` non-`{1, Y}` group for one local `yl` inside a `MERGED_CH` chunk (`len >= 1`).
#[derive(Clone, Copy, Debug)]
struct O2Group {
    yl: u16,
    len: u16,
}

/// Defensive fallback record for any non-`{1, Y}` entry with `o != 2` (empty on all real `Q` circuits).
#[derive(Clone, Copy, Debug)]
struct OtherAnyEnt {
    yl: u16,
    o: u8,
    x: u32,
    c: F128,
}

/// Dossier 107 Part 29D: per-(chunk, mask) flat `len == 1` buckets + residual multi-element groups.
struct MaskBuckets {
    len1_yl: Vec<u16>,
    len1_x: Vec<u32>,
    /// Length `n_chunks * 16 + 1`; range for chunk `k`, mask `m in 0..16` is `[k*16 + m .. k*16 + m + 1]`.
    len1_starts: Vec<u32>,
    multi_groups: Vec<MaskGroup>,
    multi_xs: Vec<u32>,
    multi_g_starts: Vec<u32>,
    multi_x_off: Vec<u32>,
}

/// Dossier 107 Part 29D: `o == 2` split into flat `len == 1` / `len == 2` `base_k` streams for 8-wide `F128x8` + generic fallback.
struct O2Buckets {
    len1_yl: Vec<u16>,
    len1_x: Vec<u32>,
    len1_k: Vec<u64>,
    len1_starts: Vec<u32>,
    len2_yl: Vec<u16>,
    len2_x0: Vec<u32>,
    len2_k0: Vec<u64>,
    len2_x1: Vec<u32>,
    len2_k1: Vec<u64>,
    len2_starts: Vec<u32>,
    gen_groups: Vec<O2Group>,
    gen_ents: Vec<u64>,
    gen_g_starts: Vec<u32>,
    gen_e_off: Vec<u32>,
}

/// Idea 071 Part A: merged `(y, x, ci)` representation across `o in {0..3}` with contiguous `PureBit`
/// runs stripped out for 8-wide sequential AVX-512 `F128x8` execution, sparse chunk-local `c = 1`,
/// `c = Y`, and half-cost 2-CLMUL `o = 2` streams, and ZERO `cols` / `col_vals` overhead.
struct MergedByY {
    circ: usize,
    base_k: Vec<u64>,
    full_e: Vec<F128>,
    pb_runs: Vec<PureBitRun>,
    pb_starts: Vec<u32>,
    c1_groups: Vec<MaskGroup>,
    c1_xs: Vec<u32>,
    c1_g_starts: Vec<u32>,
    c1_x_off: Vec<u32>,
    cy_groups: Vec<MaskGroup>,
    cy_xs: Vec<u32>,
    cy_g_starts: Vec<u32>,
    cy_x_off: Vec<u32>,
    o2_groups: Vec<O2Group>,
    o2_ents: Vec<u64>,
    o2_g_starts: Vec<u32>,
    o2_e_off: Vec<u32>,
    c1_b: MaskBuckets,
    cy_b: MaskBuckets,
    o2_b: O2Buckets,
    other_any_ents: Vec<OtherAnyEnt>,
    other_any_starts: Vec<u32>,
}

static MERGED_BY_Y: std::sync::OnceLock<MergedByY> = std::sync::OnceLock::new();

/// lvm6 `drop-q` ([`crate::circuit::release_tables`]): [`BY_Y`], [`MERGED_BY_Y`], and [`MATRIX_PLAN`]'s buffers.
pub(crate) fn release_by_y(give: &dyn Fn(*mut u8, usize)) {
    fn g<T>(v: &[T], give: &dyn Fn(*mut u8, usize)) {
        if !v.is_empty() {
            give(v.as_ptr().cast_mut().cast(), std::mem::size_of_val(v));
        }
    }
    if let Some(b) = BY_Y.get() {
        g(&b.starts, give);
        g(&b.ents, give);
        g(&b.base_k, give);
        g(&b.full_e, give);
        g(&b.cols, give);
        g(&b.col_starts, give);
        g(&b.cols_no_d, give);
        g(&b.col_starts_no_d, give);
    }
    if let Some(mb) = MERGED_BY_Y.get() {
        g(&mb.base_k, give);
        g(&mb.full_e, give);
        g(&mb.pb_runs, give);
        g(&mb.pb_starts, give);
        g(&mb.c1_groups, give);
        g(&mb.c1_xs, give);
        g(&mb.c1_g_starts, give);
        g(&mb.c1_x_off, give);
        g(&mb.cy_groups, give);
        g(&mb.cy_xs, give);
        g(&mb.cy_g_starts, give);
        g(&mb.cy_x_off, give);
        g(&mb.o2_groups, give);
        g(&mb.o2_ents, give);
        g(&mb.o2_g_starts, give);
        g(&mb.o2_e_off, give);
        for b in [&mb.c1_b, &mb.cy_b] {
            g(&b.len1_yl, give);
            g(&b.len1_x, give);
            g(&b.len1_starts, give);
            g(&b.multi_groups, give);
            g(&b.multi_xs, give);
            g(&b.multi_g_starts, give);
            g(&b.multi_x_off, give);
        }
        g(&mb.o2_b.len1_yl, give);
        g(&mb.o2_b.len1_x, give);
        g(&mb.o2_b.len1_k, give);
        g(&mb.o2_b.len1_starts, give);
        g(&mb.o2_b.len2_yl, give);
        g(&mb.o2_b.len2_x0, give);
        g(&mb.o2_b.len2_k0, give);
        g(&mb.o2_b.len2_x1, give);
        g(&mb.o2_b.len2_k1, give);
        g(&mb.o2_b.len2_starts, give);
        g(&mb.o2_b.gen_groups, give);
        g(&mb.o2_b.gen_ents, give);
        g(&mb.o2_b.gen_g_starts, give);
        g(&mb.o2_b.gen_e_off, give);
        g(&mb.other_any_ents, give);
        g(&mb.other_any_starts, give);
    }
    if let Some(m) = MATRIX_PLAN.get() {
        g(&m.rows, give);
        g(&m.ents, give);
        g(&m.base_k, give);
        g(&m.full_e, give);
        g(&m.pages, give);
        g(&m.page_row_bounds, give);
        g(&m.page_slot, give);
    }
}

fn merged_by_y_of(circ: &Circuit) -> MergedByY {
    let ny = 1usize << Y_VARS;
    let nx = 1usize << X_VARS;
    let n_chunks = ny / MERGED_CH;
    const { assert!(MERGED_CH <= 4096) };

    // 1. Defensively deduplicate `(y, x, o)` via XOR and drop zeros.
    let mut dedup = circ.ents.clone();
    dedup.sort_unstable_by_key(|e| (e.y, e.x, e.o));
    let mut clean: Vec<crate::circuit::Ent> = Vec::with_capacity(dedup.len());
    for e in dedup {
        assert!((e.x as usize) < nx && (e.y as usize) < ny && e.o < 4);
        match clean.last_mut() {
            Some(l) if (l.y, l.x, l.o) == (e.y, e.x, e.o) => l.c += e.c,
            _ => clean.push(e),
        }
    }
    clean.retain(|e| !e.c.is_zero());

    let (base_k, full_e, cmap) = build_coef_tables_ents(&clean);

    // 2. Merge `(y, x)` across `o in 0..4` into `c = 1` mask, `c = Y` mask, `o = 2` other, and `o != 2` other.
    let mut pb_raw: Vec<(u32, u32)> = Vec::new();
    let mut c1_raw: Vec<(u32, u8, u32)> = Vec::new();
    let mut cy_raw: Vec<(u32, u8, u32)> = Vec::new();
    let mut o2_raw: Vec<(u32, u64)> = Vec::new();
    let mut other_any_raw: Vec<(u32, OtherAnyEnt)> = Vec::new();

    let mut i = 0usize;
    while i < clean.len() {
        let y = clean[i].y;
        let x = clean[i].x;
        let mut mask_c1 = 0u8;
        let mut mask_cy = 0u8;
        while i < clean.len() && clean[i].y == y && clean[i].x == x {
            let e = clean[i];
            if e.c == F128::ONE {
                mask_c1 |= 1u8 << e.o;
            } else if e.c == F128::Y {
                mask_cy |= 1u8 << e.o;
            } else if e.o == 2 {
                let ci = cmap[&(e.c.c0, e.c.c1)];
                o2_raw.push((y, (x as u64) | (ci << 20)));
            } else {
                other_any_raw.push((
                    y,
                    OtherAnyEnt {
                        yl: (y as usize % MERGED_CH) as u16,
                        o: e.o,
                        x,
                        c: e.c,
                    },
                ));
            }
            i += 1;
        }
        if mask_c1 == 0b0111 {
            pb_raw.push((y, x));
        } else if mask_c1 != 0 {
            c1_raw.push((y, mask_c1, x));
        }
        if mask_cy != 0 {
            cy_raw.push((y, mask_cy, x));
        }
    }

    // 3. Enforce unique `y` in `pb_runs` (moving any extra PureBit on the same `y` to `c1_raw` with mask 7)
    //    and pack contiguous `(y = y0 + k, x = x0 + k)` runs split at `MERGED_CH` chunk boundaries.
    let mut pb_unique: Vec<(u32, u32)> = Vec::with_capacity(pb_raw.len());
    let mut pi = 0usize;
    while pi < pb_raw.len() {
        let y = pb_raw[pi].0;
        let mut pj = pi + 1;
        while pj < pb_raw.len() && pb_raw[pj].0 == y {
            pj += 1;
        }
        if pj - pi == 1 {
            pb_unique.push(pb_raw[pi]);
        } else {
            // Pick an entry extending the previous run if any; spill all others to `c1_raw` (mask = 7).
            let mut pick = pi;
            if let Some(&(py, px)) = pb_unique.last() {
                if py + 1 == y {
                    for idx in pi..pj {
                        if pb_raw[idx].1 == px + 1 {
                            pick = idx;
                            break;
                        }
                    }
                }
            }
            pb_unique.push(pb_raw[pick]);
            for idx in pi..pj {
                if idx != pick {
                    c1_raw.push((y, 0b0111, pb_raw[idx].1));
                }
            }
        }
        pi = pj;
    }

    let mut pb_runs: Vec<PureBitRun> = Vec::new();
    let mut pb_starts: Vec<u32> = vec![0u32; n_chunks + 1];
    for (y, x) in pb_unique {
        let ch = y as usize / MERGED_CH;
        match pb_runs.last_mut() {
            Some(r) if r.y0 + r.len == y && r.x0 + r.len == x && (r.y0 as usize / MERGED_CH) == ch => {
                r.len += 1;
            }
            _ => {
                pb_runs.push(PureBitRun { y0: y, x0: x, len: 1 });
                pb_starts[ch + 1] += 1;
            }
        }
    }
    for ch in 0..n_chunks {
        pb_starts[ch + 1] += pb_starts[ch];
    }

    // 4. Pack `c1_raw` and `cy_raw` into chunk-local `(MaskGroup, xs)` streams.
    let pack_mask_stream = |mut raw: Vec<(u32, u8, u32)>| -> (Vec<MaskGroup>, Vec<u32>, Vec<u32>, Vec<u32>) {
        raw.sort_unstable();
        let mut groups: Vec<MaskGroup> = Vec::new();
        let mut xs: Vec<u32> = Vec::with_capacity(raw.len());
        let mut g_starts: Vec<u32> = vec![0u32; n_chunks + 1];
        let mut x_off: Vec<u32> = vec![0u32; n_chunks + 1];
        let mut r = 0usize;
        let mut cur_ch = 0usize;
        while r < raw.len() {
            let (y, mask, _) = raw[r];
            let ch = y as usize / MERGED_CH;
            while cur_ch < ch {
                cur_ch += 1;
                g_starts[cur_ch] = groups.len() as u32;
                x_off[cur_ch] = xs.len() as u32;
            }
            let yl = (y as usize % MERGED_CH) as u16;
            let ym = (yl << 4) | u16::from(mask);
            let mut end = r;
            while end < raw.len() && raw[end].0 == y && raw[end].1 == mask {
                xs.push(raw[end].2);
                end += 1;
            }
            let mut rem = end - r;
            while rem > 0 {
                let take = rem.min(u16::MAX as usize);
                groups.push(MaskGroup { ym, len: take as u16 });
                rem -= take;
            }
            r = end;
        }
        while cur_ch < n_chunks {
            cur_ch += 1;
            g_starts[cur_ch] = groups.len() as u32;
            x_off[cur_ch] = xs.len() as u32;
        }
        (groups, xs, g_starts, x_off)
    };
    let (c1_groups, c1_xs, c1_g_starts, c1_x_off) = pack_mask_stream(c1_raw);
    let (cy_groups, cy_xs, cy_g_starts, cy_x_off) = pack_mask_stream(cy_raw);

    // 4b. Dossier 107 Part 29D: build per-(chunk, mask) `len == 1` buckets + multi-element groups.
    let build_mask_buckets = |groups: &[MaskGroup], xs: &[u32], g_starts: &[u32], x_off: &[u32]| -> MaskBuckets {
        let mut len1_yl: Vec<u16> = Vec::new();
        let mut len1_x: Vec<u32> = Vec::new();
        let mut len1_starts: Vec<u32> = vec![0u32; n_chunks * 16 + 1];
        let mut multi_groups: Vec<MaskGroup> = Vec::new();
        let mut multi_xs: Vec<u32> = Vec::new();
        let mut multi_g_starts: Vec<u32> = vec![0u32; n_chunks + 1];
        let mut multi_x_off: Vec<u32> = vec![0u32; n_chunks + 1];
        let mut per_m: [Vec<(u16, u32)>; 16] = std::array::from_fn(|_| Vec::new());
        for k in 0..n_chunks {
            for v in &mut per_m {
                v.clear();
            }
            multi_g_starts[k] = multi_groups.len() as u32;
            multi_x_off[k] = multi_xs.len() as u32;
            let mut xp = x_off[k] as usize;
            for grp in &groups[g_starts[k] as usize..g_starts[k + 1] as usize] {
                let len = grp.len as usize;
                if len == 1 {
                    let mask = (grp.ym & 0xF) as usize;
                    let yl = grp.ym >> 4;
                    per_m[mask].push((yl, xs[xp]));
                } else {
                    multi_groups.push(*grp);
                    multi_xs.extend_from_slice(&xs[xp..xp + len]);
                }
                xp += len;
            }
            for m in 0..16 {
                len1_starts[k * 16 + m] = len1_yl.len() as u32;
                for &(yl, x) in &per_m[m] {
                    len1_yl.push(yl);
                    len1_x.push(x);
                }
            }
        }
        len1_starts[n_chunks * 16] = len1_yl.len() as u32;
        multi_g_starts[n_chunks] = multi_groups.len() as u32;
        multi_x_off[n_chunks] = multi_xs.len() as u32;
        MaskBuckets { len1_yl, len1_x, len1_starts, multi_groups, multi_xs, multi_g_starts, multi_x_off }
    };
    let c1_b = build_mask_buckets(&c1_groups, &c1_xs, &c1_g_starts, &c1_x_off);
    let cy_b = build_mask_buckets(&cy_groups, &cy_xs, &cy_g_starts, &cy_x_off);

    // 5. Pack `o2_raw` (already sorted by `y`) into chunk-local `(O2Group, ents)` stream.
    let mut o2_groups: Vec<O2Group> = Vec::new();
    let mut o2_ents: Vec<u64> = Vec::with_capacity(o2_raw.len());
    let mut o2_g_starts: Vec<u32> = vec![0u32; n_chunks + 1];
    let mut o2_e_off: Vec<u32> = vec![0u32; n_chunks + 1];
    let mut r = 0usize;
    let mut cur_ch = 0usize;
    while r < o2_raw.len() {
        let y = o2_raw[r].0;
        let ch = y as usize / MERGED_CH;
        while cur_ch < ch {
            cur_ch += 1;
            o2_g_starts[cur_ch] = o2_groups.len() as u32;
            o2_e_off[cur_ch] = o2_ents.len() as u32;
        }
        let yl = (y as usize % MERGED_CH) as u16;
        let mut end = r;
        while end < o2_raw.len() && o2_raw[end].0 == y {
            o2_ents.push(o2_raw[end].1);
            end += 1;
        }
        let mut rem = end - r;
        while rem > 0 {
            let take = rem.min(u16::MAX as usize);
            o2_groups.push(O2Group { yl, len: take as u16 });
            rem -= take;
        }
        r = end;
    }
    while cur_ch < n_chunks {
        cur_ch += 1;
        o2_g_starts[cur_ch] = o2_groups.len() as u32;
        o2_e_off[cur_ch] = o2_ents.len() as u32;
    }

    // 5b. Dossier 107 Part 29D: split Pass 4 into `O2Len1` / `O2Len2` (`base_k` fast path) + generic fallback.
    let o2_b = {
        let base_end = base_k.len();
        let mut len1_yl: Vec<u16> = Vec::new();
        let mut len1_x: Vec<u32> = Vec::new();
        let mut len1_k: Vec<u64> = Vec::new();
        let mut len1_starts: Vec<u32> = vec![0u32; n_chunks + 1];
        let mut len2_yl: Vec<u16> = Vec::new();
        let mut len2_x0: Vec<u32> = Vec::new();
        let mut len2_k0: Vec<u64> = Vec::new();
        let mut len2_x1: Vec<u32> = Vec::new();
        let mut len2_k1: Vec<u64> = Vec::new();
        let mut len2_starts: Vec<u32> = vec![0u32; n_chunks + 1];
        let mut gen_groups: Vec<O2Group> = Vec::new();
        let mut gen_ents: Vec<u64> = Vec::new();
        let mut gen_g_starts: Vec<u32> = vec![0u32; n_chunks + 1];
        let mut gen_e_off: Vec<u32> = vec![0u32; n_chunks + 1];
        for k in 0..n_chunks {
            len1_starts[k] = len1_yl.len() as u32;
            len2_starts[k] = len2_yl.len() as u32;
            gen_g_starts[k] = gen_groups.len() as u32;
            gen_e_off[k] = gen_ents.len() as u32;
            let mut pos = o2_e_off[k] as usize;
            for grp in &o2_groups[o2_g_starts[k] as usize..o2_g_starts[k + 1] as usize] {
                let len = grp.len as usize;
                let ents = &o2_ents[pos..pos + len];
                pos += len;
                if len == 1 {
                    let pe = ents[0];
                    let ci = (pe >> 20) as usize;
                    if ci < base_end {
                        len1_yl.push(grp.yl);
                        len1_x.push((pe & ((1 << 20) - 1)) as u32);
                        len1_k.push(base_k[ci]);
                        continue;
                    }
                } else if len == 2 {
                    let (pe0, pe1) = (ents[0], ents[1]);
                    let (ci0, ci1) = ((pe0 >> 20) as usize, (pe1 >> 20) as usize);
                    if ci0 < base_end && ci1 < base_end {
                        len2_yl.push(grp.yl);
                        len2_x0.push((pe0 & ((1 << 20) - 1)) as u32);
                        len2_k0.push(base_k[ci0]);
                        len2_x1.push((pe1 & ((1 << 20) - 1)) as u32);
                        len2_k1.push(base_k[ci1]);
                        continue;
                    }
                }
                gen_groups.push(*grp);
                gen_ents.extend_from_slice(ents);
            }
        }
        len1_starts[n_chunks] = len1_yl.len() as u32;
        len2_starts[n_chunks] = len2_yl.len() as u32;
        gen_g_starts[n_chunks] = gen_groups.len() as u32;
        gen_e_off[n_chunks] = gen_ents.len() as u32;
        O2Buckets {
            len1_yl, len1_x, len1_k, len1_starts,
            len2_yl, len2_x0, len2_k0, len2_x1, len2_k1, len2_starts,
            gen_groups, gen_ents, gen_g_starts, gen_e_off,
        }
    };

    // 6. Pack defensive `other_any_raw` (empty on all real `Q` circuits).
    let (other_any_ents, other_any_starts) = if other_any_raw.is_empty() {
        (Vec::new(), Vec::new())
    } else {
        let mut ents: Vec<OtherAnyEnt> = Vec::with_capacity(other_any_raw.len());
        let mut starts: Vec<u32> = vec![0u32; n_chunks + 1];
        let mut cur_ch = 0usize;
        for (y, ent) in other_any_raw {
            let ch = y as usize / MERGED_CH;
            while cur_ch < ch {
                cur_ch += 1;
                starts[cur_ch] = ents.len() as u32;
            }
            ents.push(ent);
        }
        while cur_ch < n_chunks {
            cur_ch += 1;
            starts[cur_ch] = ents.len() as u32;
        }
        (ents, starts)
    };

    MergedByY {
        circ: circ as *const Circuit as usize,
        base_k,
        full_e,
        pb_runs,
        pb_starts,
        c1_groups,
        c1_xs,
        c1_g_starts,
        c1_x_off,
        cy_groups,
        cy_xs,
        cy_g_starts,
        cy_x_off,
        o2_groups,
        o2_ents,
        o2_g_starts,
        o2_e_off,
        c1_b,
        cy_b,
        o2_b,
        other_any_ents,
        other_any_starts,
    }
}

/// Hoisted toggle (`LVM6_PACK29_WIRING8=1|0`, default `1`) for Dossier 107 Part 29D:
/// 8-wide `F128x8` mask-bucketed Pass 2/3 + `O2Len1`/`O2Len2` Pass 4 in `wiring_u_merged`.
#[inline]
fn pack29_wiring8_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("LVM6_PACK29_WIRING8").is_none_or(|v| v != "0"))
}

/// Idea 071 Part A: compute `u(y) = Σ_{(o, x, y, c)} g_o · c · eqx(x)` with ZERO `col_vals` allocation,
/// executing contiguous `PureBit` runs via sequential 8-wide AVX-512 `F128x8`, sparse `c = 1` / `c = Y`
/// mask groups, and half-cost 2-CLMUL `o = 2` accumulation, fused with Round 0/1 wiring sumcheck sums.
#[inline(never)]
fn wiring_u_merged(circ: &Circuit, g: &[F128; 4], eqx: &[F128], z: Option<&[F64]>) -> (Vec<F128>, Option<WireFirst>) {
    let local;
    let mb = match MERGED_BY_Y.get().filter(|b| b.circ == circ as *const Circuit as usize) {
        Some(b) => b,
        None => {
            local = merged_by_y_of(circ);
            &local
        }
    };
    let ny = 1usize << Y_VARS;
    let n_chunks = ny / MERGED_CH;
    // SAFETY: each task initializes every element of its own `MERGED_CH` slice of `u` exactly once.
    let mut u: Vec<F128> = unsafe { primitives::uninit_vec(ny) };
    let pu = Shared(u.as_mut_ptr());

    // Precompute 16-entry L1-hot `g_tbl[m] = XOR_{o in m} g[o]` and `gy_tbl[m] = mul_by_y(g_tbl[m])`.
    let mut g_tbl = [F128::ZERO; 16];
    let mut gy_tbl = [F128::ZERO; 16];
    let mut g_kind = [0u8; 16]; // 0 = zero (skip), 1 = ONE (0-CLMUL), 2 = general
    for m in 1..16usize {
        let mut acc = F128::ZERO;
        for o in 0..4 {
            if (m >> o) & 1 != 0 {
                acc += g[o];
            }
        }
        g_tbl[m] = acc;
        gy_tbl[m] = acc.mul_by_y();
        g_kind[m] = if acc.is_zero() {
            0
        } else if acc == F128::ONE {
            1
        } else {
            2
        };
    }
    let g012 = g_tbl[0b0111];
    let g012_v = F128x8::splat(g012);
    let g012_zero = g012.is_zero();
    let g2 = g[2];
    let g2_v = F128x8::splat(g2);
    let g2_nz = !g2.is_zero();
    let g2_one = g2 == F128::ONE;
    let has_other_any = !mb.other_any_ents.is_empty();
    let v2 = z.is_some() && use_wiring_v2();
    let use_w8 = pack29_wiring8_enabled();

    let sums8 = parallel::map_reduce(
        n_chunks,
        || [F128::ZERO; 8],
        |k| {
            let pu = &pu;
            let y_base = k * MERGED_CH;
            // SAFETY: elements `y_base .. y_base + MERGED_CH` are owned exclusively by task `k`.
            let chunk = unsafe { std::slice::from_raw_parts_mut(pu.at(y_base), MERGED_CH) };

            // Pass 1: initialize entire `chunk` once — direct 8-wide AVX-512 `F128x8` stores on
            // contiguous `PureBit` runs and inline ZMM zeroing on gaps.
            let pb_lo = mb.pb_starts[k] as usize;
            let pb_hi = mb.pb_starts[k + 1] as usize;
            if g012_zero || pb_lo == pb_hi {
                zero_f128_inline(chunk);
            } else {
                let mut cur = 0usize;
                for run in &mb.pb_runs[pb_lo..pb_hi] {
                    let yl = run.y0 as usize - y_base;
                    if yl > cur {
                        zero_f128_inline(&mut chunk[cur..yl]);
                    }
                    let len = run.len as usize;
                    let u_dst = &mut chunk[yl..yl + len];
                    let x_src = &eqx[run.x0 as usize..run.x0 as usize + len];
                    let (u8s, u_rem) = u_dst.as_chunks_mut::<8>();
                    let (x8s, x_rem) = x_src.as_chunks::<8>();
                    for (dst8, src8) in u8s.iter_mut().zip(x8s) {
                        (g012_v * F128x8::from_array(src8)).store_into(dst8);
                    }
                    for (dst, &src) in u_rem.iter_mut().zip(x_rem) {
                        *dst = g012 * src;
                    }
                    cur = yl + len;
                }
                if cur < MERGED_CH {
                    zero_f128_inline(&mut chunk[cur..MERGED_CH]);
                }
            }

            if use_w8 {
                // Dossier 107 Part 29D — Pass 2 (`c == 1`): per-mask 8-wide `F128x8` `len == 1` + residual multi.
                for m in 1..16usize {
                    let kind = g_kind[m];
                    if kind == 0 {
                        continue;
                    }
                    let lo = mb.c1_b.len1_starts[k * 16 + m] as usize;
                    let hi = mb.c1_b.len1_starts[k * 16 + m + 1] as usize;
                    if lo == hi {
                        continue;
                    }
                    let yls = &mb.c1_b.len1_yl[lo..hi];
                    let xs = &mb.c1_b.len1_x[lo..hi];
                    if kind == 1 {
                        for (&yl, &x) in yls.iter().zip(xs) {
                            unsafe { *chunk.get_unchecked_mut(yl as usize) += *eqx.get_unchecked(x as usize) };
                        }
                    } else {
                        let gm = g_tbl[m];
                        let gv8 = F128x8::splat(gm);
                        let (yl8s, yl_rem) = yls.as_chunks::<8>();
                        let (x8s, x_rem) = xs.as_chunks::<8>();
                        for (yl8, x8) in yl8s.iter().zip(x8s) {
                            let ev: [F128; 8] = std::array::from_fn(|j| unsafe { *eqx.get_unchecked(x8[j] as usize) });
                            let prod = (F128x8::from_array(&ev) * gv8).to_array();
                            for j in 0..8 {
                                unsafe { *chunk.get_unchecked_mut(yl8[j] as usize) += prod[j] };
                            }
                        }
                        for (&yl, &x) in yl_rem.iter().zip(x_rem) {
                            unsafe { *chunk.get_unchecked_mut(yl as usize) += gm * *eqx.get_unchecked(x as usize) };
                        }
                    }
                }
                let m1_lo = mb.c1_b.multi_g_starts[k] as usize;
                let m1_hi = mb.c1_b.multi_g_starts[k + 1] as usize;
                if m1_lo < m1_hi {
                    let mut x_pos = mb.c1_b.multi_x_off[k] as usize;
                    for grp in &mb.c1_b.multi_groups[m1_lo..m1_hi] {
                        let len = grp.len as usize;
                        let xs = &mb.c1_b.multi_xs[x_pos..x_pos + len];
                        x_pos += len;
                        let mask = (grp.ym & 0xF) as usize;
                        let kind = g_kind[mask];
                        if kind == 0 {
                            continue;
                        }
                        let yl = (grp.ym >> 4) as usize;
                        let mut sx = unsafe { *eqx.get_unchecked(*xs.get_unchecked(0) as usize) };
                        for &x in &xs[1..] {
                            sx += unsafe { *eqx.get_unchecked(x as usize) };
                        }
                        if kind == 1 {
                            unsafe { *chunk.get_unchecked_mut(yl) += sx };
                        } else {
                            unsafe { *chunk.get_unchecked_mut(yl) += *g_tbl.get_unchecked(mask) * sx };
                        }
                    }
                }

                // Pass 3 (`c == Y`): per-mask 8-wide `F128x8` `len == 1` + residual multi.
                for m in 1..16usize {
                    let kind = g_kind[m];
                    if kind == 0 {
                        continue;
                    }
                    let lo = mb.cy_b.len1_starts[k * 16 + m] as usize;
                    let hi = mb.cy_b.len1_starts[k * 16 + m + 1] as usize;
                    if lo == hi {
                        continue;
                    }
                    let yls = &mb.cy_b.len1_yl[lo..hi];
                    let xs = &mb.cy_b.len1_x[lo..hi];
                    if kind == 1 {
                        for (&yl, &x) in yls.iter().zip(xs) {
                            unsafe { *chunk.get_unchecked_mut(yl as usize) += eqx.get_unchecked(x as usize).mul_by_y() };
                        }
                    } else {
                        let gym = gy_tbl[m];
                        let gyv8 = F128x8::splat(gym);
                        let (yl8s, yl_rem) = yls.as_chunks::<8>();
                        let (x8s, x_rem) = xs.as_chunks::<8>();
                        for (yl8, x8) in yl8s.iter().zip(x8s) {
                            let ev: [F128; 8] = std::array::from_fn(|j| unsafe { *eqx.get_unchecked(x8[j] as usize) });
                            let prod = (F128x8::from_array(&ev) * gyv8).to_array();
                            for j in 0..8 {
                                unsafe { *chunk.get_unchecked_mut(yl8[j] as usize) += prod[j] };
                            }
                        }
                        for (&yl, &x) in yl_rem.iter().zip(x_rem) {
                            unsafe { *chunk.get_unchecked_mut(yl as usize) += gym * *eqx.get_unchecked(x as usize) };
                        }
                    }
                }
                let my_lo = mb.cy_b.multi_g_starts[k] as usize;
                let my_hi = mb.cy_b.multi_g_starts[k + 1] as usize;
                if my_lo < my_hi {
                    let mut x_pos = mb.cy_b.multi_x_off[k] as usize;
                    for grp in &mb.cy_b.multi_groups[my_lo..my_hi] {
                        let len = grp.len as usize;
                        let xs = &mb.cy_b.multi_xs[x_pos..x_pos + len];
                        x_pos += len;
                        let mask = (grp.ym & 0xF) as usize;
                        let kind = g_kind[mask];
                        if kind == 0 {
                            continue;
                        }
                        let yl = (grp.ym >> 4) as usize;
                        let mut sx = unsafe { *eqx.get_unchecked(*xs.get_unchecked(0) as usize) };
                        for &x in &xs[1..] {
                            sx += unsafe { *eqx.get_unchecked(x as usize) };
                        }
                        if kind == 1 {
                            unsafe { *chunk.get_unchecked_mut(yl) += sx.mul_by_y() };
                        } else {
                            unsafe { *chunk.get_unchecked_mut(yl) += *gy_tbl.get_unchecked(mask) * sx };
                        }
                    }
                }

                // Pass 4 (`o == 2`): 8-wide `F128x8` `O2Len2` & `O2Len1` + residual generic.
                if g2_nz {
                    use primitives::field::F64x8;
                    let l2_lo = mb.o2_b.len2_starts[k] as usize;
                    let l2_hi = mb.o2_b.len2_starts[k + 1] as usize;
                    if l2_lo < l2_hi {
                        let (yl8s, yl_rem) = mb.o2_b.len2_yl[l2_lo..l2_hi].as_chunks::<8>();
                        let (x0_8s, x0_rem) = mb.o2_b.len2_x0[l2_lo..l2_hi].as_chunks::<8>();
                        let (k0_8s, k0_rem) = mb.o2_b.len2_k0[l2_lo..l2_hi].as_chunks::<8>();
                        let (x1_8s, x1_rem) = mb.o2_b.len2_x1[l2_lo..l2_hi].as_chunks::<8>();
                        let (k1_8s, k1_rem) = mb.o2_b.len2_k1[l2_lo..l2_hi].as_chunks::<8>();
                        for idx in 0..yl8s.len() {
                            let yl8 = &yl8s[idx];
                            let x0 = &x0_8s[idx];
                            let k0 = &k0_8s[idx];
                            let x1 = &x1_8s[idx];
                            let k1 = &k1_8s[idx];
                            let e0: [F128; 8] = std::array::from_fn(|j| unsafe { *eqx.get_unchecked(x0[j] as usize) });
                            let e1: [F128; 8] = std::array::from_fn(|j| unsafe { *eqx.get_unchecked(x1[j] as usize) });
                            let kv0 = F64x8::from_array(&std::array::from_fn(|j| F64(k0[j])));
                            let kv1 = F64x8::from_array(&std::array::from_fn(|j| F64(k1[j])));
                            let sum_red = (F128x8::from_array(&e0).mul_base_unreduced(kv0)
                                ^ F128x8::from_array(&e1).mul_base_unreduced(kv1))
                                .reduce_lanes();
                            let out = if g2_one { sum_red } else { sum_red * g2_v }.to_array();
                            for j in 0..8 {
                                unsafe { *chunk.get_unchecked_mut(yl8[j] as usize) += out[j] };
                            }
                        }
                        for j in 0..yl_rem.len() {
                            let e0 = unsafe { *eqx.get_unchecked(x0_rem[j] as usize) };
                            let e1 = unsafe { *eqx.get_unchecked(x1_rem[j] as usize) };
                            let red = (e0.mul_base_unreduced(F64(k0_rem[j])) ^ e1.mul_base_unreduced(F64(k1_rem[j]))).reduce();
                            let contrib = if g2_one { red } else { g2 * red };
                            unsafe { *chunk.get_unchecked_mut(yl_rem[j] as usize) += contrib };
                        }
                    }

                    let l1_lo = mb.o2_b.len1_starts[k] as usize;
                    let l1_hi = mb.o2_b.len1_starts[k + 1] as usize;
                    if l1_lo < l1_hi {
                        let (yl8s, yl_rem) = mb.o2_b.len1_yl[l1_lo..l1_hi].as_chunks::<8>();
                        let (x8s, x_rem) = mb.o2_b.len1_x[l1_lo..l1_hi].as_chunks::<8>();
                        let (k8s, k_rem) = mb.o2_b.len1_k[l1_lo..l1_hi].as_chunks::<8>();
                        for idx in 0..yl8s.len() {
                            let yl8 = &yl8s[idx];
                            let x0 = &x8s[idx];
                            let k0 = &k8s[idx];
                            let e0: [F128; 8] = std::array::from_fn(|j| unsafe { *eqx.get_unchecked(x0[j] as usize) });
                            let kv0 = F64x8::from_array(&std::array::from_fn(|j| F64(k0[j])));
                            let red = F128x8::from_array(&e0).mul_base_unreduced(kv0).reduce_lanes();
                            let out = if g2_one { red } else { red * g2_v }.to_array();
                            for j in 0..8 {
                                unsafe { *chunk.get_unchecked_mut(yl8[j] as usize) += out[j] };
                            }
                        }
                        for j in 0..yl_rem.len() {
                            let e0 = unsafe { *eqx.get_unchecked(x_rem[j] as usize) };
                            let red = e0.mul_base(F64(k_rem[j]));
                            let contrib = if g2_one { red } else { g2 * red };
                            unsafe { *chunk.get_unchecked_mut(yl_rem[j] as usize) += contrib };
                        }
                    }

                    let g_lo = mb.o2_b.gen_g_starts[k] as usize;
                    let g_hi = mb.o2_b.gen_g_starts[k + 1] as usize;
                    if g_lo < g_hi {
                        let base_end = mb.base_k.len();
                        let mut pos = mb.o2_b.gen_e_off[k] as usize;
                        for grp in &mb.o2_b.gen_groups[g_lo..g_hi] {
                            let yl = grp.yl as usize;
                            let len = grp.len as usize;
                            let ents = &mb.o2_b.gen_ents[pos..pos + len];
                            pos += len;
                            let mut acc = primitives::field::F128Unreduced::ZERO;
                            for &pe in ents {
                                let x = (pe & ((1 << 20) - 1)) as usize;
                                let ci = (pe >> 20) as usize;
                                let ex = unsafe { *eqx.get_unchecked(x) };
                                if ci < base_end {
                                    let kc = F64(unsafe { *mb.base_k.get_unchecked(ci) });
                                    acc ^= ex.mul_base_unreduced(kc);
                                } else {
                                    let c = unsafe { *mb.full_e.get_unchecked(ci - base_end) };
                                    if c.c0 == 0 {
                                        acc ^= ex.mul_by_y().mul_base_unreduced(F64(c.c1));
                                    } else {
                                        acc ^= c.mul_unreduced(ex);
                                    }
                                }
                            }
                            let red = acc.reduce();
                            let contrib = if g2_one { red } else { g2 * red };
                            unsafe { *chunk.get_unchecked_mut(yl) += contrib };
                        }
                    }
                }
            } else {
                // Pass 2: sparse non-`PureBit` `c == 1` mask groups.
                let c1_lo = mb.c1_g_starts[k] as usize;
                let c1_hi = mb.c1_g_starts[k + 1] as usize;
                if c1_lo < c1_hi {
                    let mut x_pos = mb.c1_x_off[k] as usize;
                    for grp in &mb.c1_groups[c1_lo..c1_hi] {
                        let len = grp.len as usize;
                        let xs = &mb.c1_xs[x_pos..x_pos + len];
                        x_pos += len;
                        let mask = (grp.ym & 0xF) as usize;
                        let kind = g_kind[mask];
                        if kind == 0 {
                            continue;
                        }
                        let yl = (grp.ym >> 4) as usize;
                        let mut sx = unsafe { *eqx.get_unchecked(*xs.get_unchecked(0) as usize) };
                        for &x in &xs[1..] {
                            sx += unsafe { *eqx.get_unchecked(x as usize) };
                        }
                        if kind == 1 {
                            unsafe { *chunk.get_unchecked_mut(yl) += sx };
                        } else {
                            unsafe { *chunk.get_unchecked_mut(yl) += *g_tbl.get_unchecked(mask) * sx };
                        }
                    }
                }

                // Pass 3: sparse `c == Y` mask groups (0-CLMUL `mul_by_y` when `g[mask] == 1`, pre-scaled `gy_tbl` otherwise).
                let cy_lo = mb.cy_g_starts[k] as usize;
                let cy_hi = mb.cy_g_starts[k + 1] as usize;
                if cy_lo < cy_hi {
                    let mut x_pos = mb.cy_x_off[k] as usize;
                    for grp in &mb.cy_groups[cy_lo..cy_hi] {
                        let len = grp.len as usize;
                        let xs = &mb.cy_xs[x_pos..x_pos + len];
                        x_pos += len;
                        let mask = (grp.ym & 0xF) as usize;
                        let kind = g_kind[mask];
                        if kind == 0 {
                            continue;
                        }
                        let yl = (grp.ym >> 4) as usize;
                        let mut sx = unsafe { *eqx.get_unchecked(*xs.get_unchecked(0) as usize) };
                        for &x in &xs[1..] {
                            sx += unsafe { *eqx.get_unchecked(x as usize) };
                        }
                        if kind == 1 {
                            unsafe { *chunk.get_unchecked_mut(yl) += sx.mul_by_y() };
                        } else {
                            unsafe { *chunk.get_unchecked_mut(yl) += *gy_tbl.get_unchecked(mask) * sx };
                        }
                    }
                }

                // Pass 4: half-cost 2-CLMUL `o == 2` non-`{1, Y}` coefficients (reduce once per `y`, multiply once by `g[2]`).
                let o2_lo = mb.o2_g_starts[k] as usize;
                let o2_hi = mb.o2_g_starts[k + 1] as usize;
                if g2_nz && o2_lo < o2_hi {
                    let base_end = mb.base_k.len();
                    let mut pos = mb.o2_e_off[k] as usize;
                    for grp in &mb.o2_groups[o2_lo..o2_hi] {
                        let yl = grp.yl as usize;
                        let len = grp.len as usize;
                        let ents = &mb.o2_ents[pos..pos + len];
                        pos += len;
                        let mut acc = primitives::field::F128Unreduced::ZERO;
                        for &pe in ents {
                            let x = (pe & ((1 << 20) - 1)) as usize;
                            let ci = (pe >> 20) as usize;
                            let ex = unsafe { *eqx.get_unchecked(x) };
                            if ci < base_end {
                                let kc = F64(unsafe { *mb.base_k.get_unchecked(ci) });
                                acc ^= ex.mul_base_unreduced(kc);
                            } else {
                                let c = unsafe { *mb.full_e.get_unchecked(ci - base_end) };
                                if c.c0 == 0 {
                                    acc ^= ex.mul_by_y().mul_base_unreduced(F64(c.c1));
                                } else {
                                    acc ^= c.mul_unreduced(ex);
                                }
                            }
                        }
                        let red = acc.reduce();
                        let contrib = if g2_one { red } else { g2 * red };
                        unsafe { *chunk.get_unchecked_mut(yl) += contrib };
                    }
                }
            }

            // Pass 5: defensive fallback for any synthetic non-`{1, Y}` entry with `o != 2` (skipped on all real `Q`).
            if has_other_any {
                let oa_lo = mb.other_any_starts[k] as usize;
                let oa_hi = mb.other_any_starts[k + 1] as usize;
                for ent in &mb.other_any_ents[oa_lo..oa_hi] {
                    let go = g[ent.o as usize];
                    if !go.is_zero() {
                        let ex = unsafe { *eqx.get_unchecked(ent.x as usize) };
                        unsafe { *chunk.get_unchecked_mut(ent.yl as usize) += go * (ent.c * ex) };
                    }
                }
            }

            // Fused Round 0/1 wiring sumcheck sums while `chunk` (`64 KiB`) is hot in L2.
            match z {
                Some(z) if v2 => sums_base_v2_quads(chunk, &z[y_base..][..MERGED_CH], 0, MERGED_CH / 4),
                Some(z) => {
                    let p = sums_base_pairs(chunk, &z[y_base..][..MERGED_CH], 0, MERGED_CH / 2);
                    [p[0], p[1], F128::ZERO, F128::ZERO, F128::ZERO, F128::ZERO, F128::ZERO, F128::ZERO]
                }
                None => [F128::ZERO; 8],
            }
        },
        |a, b| std::array::from_fn(|i| a[i] + b[i]),
    );
    let first = z.map(|_| if v2 { WireFirst::V2(sums8) } else { WireFirst::V1([sums8[0], sums8[1]]) });
    (u, first)
}

fn by_y_of(circ: &Circuit) -> ByY {
    let ny = 1usize << Y_VARS;
    let mut starts = vec![0u32; ny + 1];
    let mut mask_y = vec![0u8; ny];
    for e in &circ.ents {
        starts[e.y as usize + 1] += 1;
        mask_y[e.y as usize] |= 1u8 << e.o;
    }
    for y in 0..ny {
        starts[y + 1] += starts[y];
    }
    let mut at = starts.clone();
    let mut ents = vec![0u64; circ.ents.len()];
    let (base_k, full_e, cmap) = build_coef_tables(circ);
    for e in &circ.ents {
        let ci = cmap[&(e.c.c0, e.c.c1)];
        let packed = (e.x as u64) | ((e.o as u64) << 20) | (ci << 22);
        let i = &mut at[e.y as usize];
        ents[*i as usize] = packed;
        *i += 1;
    }
    let mut col_starts = Vec::with_capacity(ny + 1);
    let mut cols = Vec::with_capacity(circ.ents.len().min(ny * 4));
    let mut col_starts_no_d = Vec::with_capacity(ny + 1);
    let mut cols_no_d = Vec::with_capacity(circ.ents.len().min(ny * 3));
    for (y, &m) in mask_y.iter().enumerate() {
        col_starts.push(cols.len() as u32);
        col_starts_no_d.push(cols_no_d.len() as u32);
        if m != 0 {
            for o in 0..4u32 {
                if (m >> o) & 1 != 0 {
                    let entry = ((y as u32) << 2) | o;
                    cols.push(entry);
                    if o != 2 {
                        cols_no_d.push(entry);
                    }
                }
            }
        }
    }
    col_starts.push(cols.len() as u32);
    col_starts_no_d.push(cols_no_d.len() as u32);
    // Match only the exact public coefficient and output order. Coefficient
    // IDs 0 and 1 denote 1 and Y. Higher base IDs multiply both limbs by K.
    assert!(ents.len() < (1 << 28));
    for y in 0..ny {
        let a = starts[y] as usize;
        let b = starts[y+1] as usize;
        let e = &ents[a..b];
        let op = |j:usize| e[j] >> 20;
        let k = |j:usize| op(j) & 3 == 2 && (2..base_k.len()).contains(&((op(j) >> 2) as usize));
        let tag = match e.len() {
            5 if op(0)==0 && op(1)==1 && op(2)==2 && k(3) && k(4) => 1,
            4 if op(0)==0 && op(1)==1 && op(2)==2 && k(3) => 2,
            2 => match (op(0),op(1)) {
                (3,2)=>3, (3,1)=>4, (7,6)=>5, (7,5)=>6,
                (3,0)=>7, (7,4)=>8, (2,2)=>9, _=>0
            },
            1 if op(0)==2 => 10,
            1 if op(0)==3 => 11,
            _ => 0,
        };
        starts[y] |= tag << 28;
    }
    ByY {
        circ: circ as *const Circuit as usize,
        starts,
        ents,
        base_k,
        full_e,
        cols,
        col_starts,
        cols_no_d,
        col_starts_no_d,
    }
}

static REGION_JOBS_CACHE: std::sync::OnceLock<(usize, Vec<(usize, usize, usize)>)> = std::sync::OnceLock::new();

fn build_region_jobs_for(circ: &Circuit) -> Vec<(usize, usize, usize)> {
    const CH: usize = TILE_Y;
    let mut v: Vec<(usize, usize, usize)> = Vec::new();
    for (kind, s) in [Src::Com, Src::Sflat, Src::Sigma, Src::Ks].into_iter().enumerate() {
        for r in circ.regs_of(s) {
            let mut off = 0;
            while off < r.len() {
                let end = (off + CH - (r.base + off) % CH).min(r.len());
                v.push((kind, r.base + off, r.base + end));
                off = end;
            }
        }
    }
    v
}

fn compute_regions_cached(circ: &Circuit, eqy: &ColumnEq, z_words: &[F64]) -> [F128; 4] {
    use primitives::field::{F64x8, F128x8, Prod8};
    let circ_key = circ as *const Circuit as usize;
    let local_jobs;
    let jobs: &[(usize, usize, usize)] = match REGION_JOBS_CACHE.get() {
        Some((k, v)) if *k == circ_key => v,
        None => &REGION_JOBS_CACHE.get_or_init(|| (circ_key, build_region_jobs_for(circ))).1,
        Some(_) => {
            local_jobs = build_region_jobs_for(circ);
            &local_jobs
        }
    };
    parallel::fold_reduce(
        jobs.len(),
        || [F128::ZERO; 4],
        |acc, idx| {
            let (kind, lo, hi) = jobs[idx];
            let (eqs, scale) = eqy.part(lo, hi);
            let zs = &z_words[lo..hi];
            let (ec, er) = eqs.as_chunks::<8>();
            let (zc, zr) = zs.as_chunks::<8>();
            let mut p = Prod8::ZERO;
            for (e, z) in ec.iter().zip(zc) {
                p ^= F128x8::from_array(e).mul_base_unreduced(F64x8::from_array(z));
            }
            let mut sum = p.reduce();
            for (&e, &z) in er.iter().zip(zr) {
                sum += e.mul_base(z);
            }
            acc[kind] += scale * sum;
        },
        |mut a, b| {
            for i in 0..4 {
                a[i] += b[i];
            }
            a
        },
    )
}

/// Order the circuit in use's entries by `y` and `x` (untimed start-up: `prove6::preload` through `witness::prewarm`).
pub(crate) fn prewarm_by_y() {
    let c = crate::circuit::circuit();
    if use_zero_colvals() {
        MERGED_BY_Y.get_or_init(|| merged_by_y_of(c));
        c.prewarm_no_o2();
    } else {
        BY_Y.get_or_init(|| by_y_of(c));
    }
    MATRIX_PLAN.get_or_init(|| matrix_plan_of(c));
    let circ_key = c as *const Circuit as usize;
    REGION_JOBS_CACHE.get_or_init(|| (circ_key, build_region_jobs_for(c)));
}

/// `u(y) = Σ_{(o,x,y,c)} g_o·c·eqx(x)` on the pool, also saving nonzero per-`(y, o)` sums into `col_vals` so
/// `mats_from_columns` computes `M̃_o(r_x, r_y)` without rescanning `Q`.
fn wiring_u_par(circ: &Circuit, g: &[F128; 4], eqx: &[F128], z: Option<&[F64]>) -> (Vec<F128>, Option<WireFirst>, Vec<F128>) {
    wiring_u_par_with(circ, g, eqx, z, false)
}

/// [`wiring_u_par`] with optional `skip_d` (Idea 068): when `skip_d` is true, omits `o == 2` (`D`) entries from
/// `col_vals` (`-32.7%` DRAM writes) while keeping `u(y)` bit-identical so `v_D` can be recovered algebraically.
fn wiring_u_par_with(
    circ: &Circuit,
    g: &[F128; 4],
    eqx: &[F128],
    z: Option<&[F64]>,
    skip_d: bool,
) -> (Vec<F128>, Option<WireFirst>, Vec<F128>) {
    let local;
    let by = match BY_Y.get().filter(|b| b.circ == circ as *const Circuit as usize) {
        Some(b) => b,
        None => {
            local = by_y_of(circ);
            &local
        }
    };
    let ny = 1usize << Y_VARS;
    let col_len = if skip_d { by.cols_no_d.len() } else { by.cols.len() };
    // SAFETY: each task writes every element of its own chunk of `u` and its own slice of `col_vals` once.
    let mut u: Vec<F128> = unsafe { primitives::uninit_vec(ny) };
    let mut col_vals: Vec<F128> = unsafe { primitives::uninit_vec(col_len) };
    let pu = Shared(u.as_mut_ptr());
    let pc = Shared(col_vals.as_mut_ptr());
    const CH: usize = 1 << 12;
    let g_std = g[0] == F128::ONE && g[2] == g[3];
    let v2 = z.is_some() && use_wiring_v2();
    let sums8 = parallel::map_reduce(
        ny / CH,
        || [F128::ZERO; 8],
        |k| {
            let (pu, pc) = (&pu, &pc);
            // SAFETY: elements `k·CH .. (k+1)·CH` of `u` and their `col_starts` slice in `col_vals` are this task's alone.
            let chunk = unsafe { std::slice::from_raw_parts_mut(pu.at(k * CH), CH) };
            for (j, uy) in chunk.iter_mut().enumerate() {
                let y = k * CH + j;
                let clo_all = by.col_starts[y] as usize;
                let chi_all = by.col_starts[y + 1] as usize;
                if clo_all == chi_all {
                    *uy = F128::ZERO;
                    continue;
                }
                let so = by_y_sums(by, y, eqx);
                if skip_d {
                    let clo = by.col_starts_no_d[y] as usize;
                    let chi = by.col_starts_no_d[y + 1] as usize;
                    for ci in clo..chi {
                        let o = (by.cols_no_d[ci] & 3) as usize;
                        unsafe { *pc.at(ci) = so[o] };
                    }
                } else {
                    for ci in clo_all..chi_all {
                        let o = (by.cols[ci] & 3) as usize;
                        unsafe { *pc.at(ci) = so[o] };
                    }
                }
                *uy = if g_std {
                    let s23 = so[2] + so[3];
                    let extra = match (!so[1].is_zero(), !s23.is_zero()) {
                        (false, false) => F128::ZERO,
                        (true, false) => g[1] * so[1],
                        (false, true) => g[2] * s23,
                        (true, true) => (g[1].mul_unreduced(so[1]) ^ g[2].mul_unreduced(s23)).reduce(),
                    };
                    so[0] + extra
                } else {
                    let mut acc = F128::ZERO;
                    for ci in clo_all..chi_all {
                        let o = (by.cols[ci] & 3) as usize;
                        let v = so[o];
                        if !v.is_zero() {
                            acc += g[o] * v;
                        }
                    }
                    acc
                };
            }
            match z {
                Some(z) if v2 => sums_base_v2_quads(chunk, &z[k * CH..][..CH], 0, CH / 4),
                Some(z) => {
                    let p = sums_base_pairs(chunk, &z[k * CH..][..CH], 0, CH / 2);
                    [p[0], p[1], F128::ZERO, F128::ZERO, F128::ZERO, F128::ZERO, F128::ZERO, F128::ZERO]
                }
                None => [F128::ZERO; 8],
            }
        },
        |a, b| std::array::from_fn(|i| a[i] + b[i]),
    );
    let first = z.map(|_| if v2 { WireFirst::V2(sums8) } else { WireFirst::V1([sums8[0], sums8[1]]) });
    (u, first, col_vals)
}

/// Word `y`'s `Σ c·eqx(x)` per `o` (no product for `c = 1` or `c = Y`, 2-CLMUL mixed product for `c ∈ K`,
/// 3-CLMUL full product for `c ∈ E \ K`).
#[inline(always)]
fn by_y_sums(by: &ByY, y: usize, eqx: &[F128]) -> [F128; 4] {
    let mut s1 = [F128::ZERO; 4];
    let mut sy = [std::mem::MaybeUninit::<F128>::uninit(); 4];
    let mut su = [std::mem::MaybeUninit::<primitives::field::F128Unreduced>::uninit(); 4];
    let mut has_y = 0u8;
    let mut has_u = 0u8;
    let base_end = by.base_k.len();
    let lo = (by.starts[y] & 0x0fff_ffff) as usize;
    let hi = (by.starts[y + 1] & 0x0fff_ffff) as usize;
    let tag = by.starts[y] >> 28;
    if tag != 0 {
        let word = |i: usize| by.ents[lo+i];
        let v = |i| eqx[(word(i) & ((1<<20)-1)) as usize];
        let k = |i| v(i).mul_base_unreduced(F64(by.base_k[(word(i) >> 22) as usize]));
        let z = F128::ZERO;
        return match tag {
            1 => [v(0),v(1),v(2)+(k(3)^k(4)).reduce(),z],
            2 => [v(0),v(1),v(2)+k(3).reduce(),z],
            3 => [z,z,v(1),v(0)],
            4 => [z,v(1),z,v(0)],
            5 => [z,z,v(1).mul_by_y(),v(0).mul_by_y()],
            6 => [z,v(1).mul_by_y(),z,v(0).mul_by_y()],
            7 => [v(1),z,z,v(0)],
            8 => [v(1).mul_by_y(),z,z,v(0).mul_by_y()],
            9 => [z,z,v(0)+v(1),z],
            10 => [z,z,v(0),z],
            11 => [z,z,z,v(0)],
            _ => unreachable!(),
        };
    }
    let pf = typed_prefetch();
    let ents = &by.ents[lo..hi];
    for (idx, &p) in ents.iter().enumerate() {
        #[cfg(target_arch = "x86_64")]
        if pf && idx + 4 < ents.len() {
            let nx = (ents[idx + 4] & ((1 << 20) - 1)) as usize;
            unsafe {
                core::arch::x86_64::_mm_prefetch(eqx.as_ptr().add(nx).cast(), core::arch::x86_64::_MM_HINT_T0);
            }
        }
        let x = (p & ((1 << 20) - 1)) as usize;
        let o = ((p >> 20) & 3) as usize;
        let ci = (p >> 22) as usize;
        let e = unsafe { *eqx.get_unchecked(x) };
        if ci == 0 {
            s1[o] += e;
        } else if ci == 1 {
            if (has_y >> o) & 1 == 0 {
                sy[o].write(e);
                has_y |= 1 << o;
            } else {
                unsafe { *sy[o].assume_init_mut() += e };
            }
        } else {
            let prod = if ci < base_end {
                let k = F64(unsafe { *by.base_k.get_unchecked(ci) });
                e.mul_base_unreduced(k)
            } else {
                let c = unsafe { *by.full_e.get_unchecked(ci - base_end) };
                c.mul_unreduced(e)
            };
            if (has_u >> o) & 1 == 0 {
                su[o].write(prod);
                has_u |= 1 << o;
            } else {
                unsafe { *su[o].assume_init_mut() ^= prod };
            }
        }
    }
    if has_y != 0 {
        for o in 0..4 {
            if (has_y >> o) & 1 != 0 {
                s1[o] += unsafe { sy[o].assume_init() }.mul_by_y();
            }
        }
    }
    if has_u != 0 {
        for o in 0..4 {
            if (has_u >> o) & 1 != 0 {
                s1[o] += unsafe { su[o].assume_init() }.reduce();
            }
        }
    }
    s1
}

// A column equality weight separates at the lower eleven bits. Hold
// 32 KiB of low weights and 16 KiB of high weights for the P17 circuit.
const TILE_LOG: usize = 11;
const TILE_Y: usize = 1 << TILE_LOG;
struct ColumnEq { low: Vec<F128>, high: Vec<F128> }
impl ColumnEq {
    fn new(point: &[F128]) -> Self {
        assert_eq!(point.len(), Y_VARS);
        Self { low: eq_table(&point[..TILE_LOG]), high: eq_table(&point[TILE_LOG..]) }
    }

    fn part(&self, start: usize, end: usize) -> (&[F128], F128) {
        let off = start % TILE_Y;
        (&self.low[off..off+(end-start)], self.high[start >> TILE_LOG])
    }

    fn add_region(&self, out: &mut [F128], start: usize) {
        // Never assume the region starts on a tile boundary. Separate
        // regions may alias the relayout destination and are processed in order.
        let mut done = 0;
        while done < out.len() {
            let pos = start + done;
            let n = (TILE_Y-pos%TILE_Y).min(out.len()-done);
            let (src, hi) = self.part(pos, pos+n);
            let hv = F128x8::splat(hi);
            let (dst8, tail) = out[done..done+n].as_chunks_mut::<8>();
            let (src8, rem) = src.as_chunks::<8>();
            for (to, from) in dst8.iter_mut().zip(src8) {
                *to = (F128x8::from_array(to) + hv * F128x8::from_array(from)).to_array();
            }
            for (to, from) in tail.iter_mut().zip(rem) { *to += hi * *from; }
            done += n;
        }
    }
}

/// `M̃_o(r_x, r_y) = Σ_k col_vals[k] · eqy[cols[k].y]` without rescanning `Q`.
fn mats_from_columns(circ: &Circuit, col_vals: &[F128], eqy: &ColumnEq) -> [F128; 4] {
    let local;
    let by = match BY_Y.get().filter(|b| b.circ == circ as *const Circuit as usize) {
        Some(b) => b,
        None => {
            local = by_y_of(circ);
            &local
        }
    };
    let tasks = eqy.high.len();
    parallel::fold_reduce(
        tasks,
        || [F128::ZERO; 4],
        |acc, k| {
            let (lo, hi) = (by.col_starts[k*TILE_Y] as usize, by.col_starts[(k+1)*TILE_Y] as usize);
            if lo == hi { return; }
            let mut u = [primitives::field::F128Unreduced::ZERO; 4];
            for i in lo..hi {
                let c = unsafe { *by.cols.get_unchecked(i) };
                let y = (c >> 2) as usize;
                let o = (c & 3) as usize;
                let v = unsafe { *col_vals.get_unchecked(i) };
                if !v.is_zero() {
                    u[o] ^= v.mul_unreduced(eqy.low[y % TILE_Y]);
                }
            }
            for o in 0..4 {
                acc[o] += eqy.high[k] * u[o].reduce();
            }
        },
        |mut a, b| {
            for (a, b) in a.iter_mut().zip(b) {
                *a += b;
            }
            a
        },
    )
}

/// Idea 068: compute `[v_A, v_B, v_D, v_W]` from `cols_no_d` (`o != 2`, `-32.7%` reads & CLMULs) and recover
/// `v_D = (gamma^2)^-1 * (u_final + v_A + gamma * v_B) + v_W` in characteristic 2 (`gamma != 0`).
fn mats_from_columns_no_d(
    circ: &Circuit,
    col_vals: &[F128],
    eqy: &ColumnEq,
    gamma: F128,
    u_final: F128,
) -> [F128; 4] {
    debug_assert!(!gamma.is_zero());
    let local;
    let by = match BY_Y.get().filter(|b| b.circ == circ as *const Circuit as usize) {
        Some(b) => b,
        None => {
            local = by_y_of(circ);
            &local
        }
    };
    let tasks = eqy.high.len();
    let mut mats = parallel::fold_reduce(
        tasks,
        || [F128::ZERO; 4],
        |acc, k| {
            let (lo, hi) = (by.col_starts_no_d[k * TILE_Y] as usize, by.col_starts_no_d[(k + 1) * TILE_Y] as usize);
            if lo == hi {
                return;
            }
            let mut u = [primitives::field::F128Unreduced::ZERO; 4];
            for i in lo..hi {
                let c = unsafe { *by.cols_no_d.get_unchecked(i) };
                let y = (c >> 2) as usize;
                let o = (c & 3) as usize;
                let v = unsafe { *col_vals.get_unchecked(i) };
                if !v.is_zero() {
                    u[o] ^= v.mul_unreduced(eqy.low[y % TILE_Y]);
                }
            }
            for o in [0usize, 1, 3] {
                acc[o] += eqy.high[k] * u[o].reduce();
            }
        },
        |mut a, b| {
            for o in [0usize, 1, 3] {
                a[o] += b[o];
            }
            a
        },
    );
    let inv_g2 = (gamma * gamma).inv();
    mats[2] = inv_g2 * (u_final + mats[0] + gamma * mats[1]) + mats[3];
    mats
}

/// FORMAT6 §6.4a's grinds (PARAM `g(c) = ⌈log₂(8c/7)⌉`; Lean `gTau … gT`).
pub const G_TAU: u32 = 1;
pub const G_ZERO: u32 = 2;
pub const G_GAMMA: u32 = 2;
pub const G_WIRE: u32 = 2;
pub const G_KAPPA: u32 = 1;
pub const G_T: u32 = 6;

/// An accumulator `(pt, y)`: the claim `Φ_Q(pt) = y` (A23; `HDR.accIn`, `accOut`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Acc {
    pub pt: Vec<F128>,
    pub y: F128,
}

impl Acc {
    /// The honest `accIn` at `b = 0` (FORMAT6 §2.1): `(0^43, Φ_Q(0^43))`.
    /// `leaf-acc`: `Φ_Q(0^43)` is a constant of `Q`, computed once per circuit (the prover's `preload` asks for it
    /// before `ready`, so step 1 does not evaluate it on the clock).
    pub fn leaf(circ: &Circuit) -> Acc {
        static LEAF: std::sync::Mutex<Option<(usize, F128)>> = std::sync::Mutex::new(None);
        let pt = vec![F128::ZERO; PHI_VARS];
        let key = circ as *const Circuit as usize;
        let mut memo = LEAF.lock().unwrap();
        let y = match *memo {
            Some((k, y)) if k == key => y,
            _ => {
                let y = circ.phi_q(&pt);
                *memo = Some((key, y));
                y
            }
        };
        Acc { y, pt }
    }

    /// `pt` then `y` as `HDR`'s `accIn` scalars (`fs6::schedule::header`'s `acc_in`).
    pub fn to_hdr(&self) -> Vec<fs6::E> {
        self.pt.iter().chain([&self.y]).map(|e| e.to_limbs()).collect()
    }

    pub fn from_hdr(v: &[fs6::E]) -> Acc {
        assert_eq!(v.len(), PHI_VARS + 1);
        Acc { pt: v[..PHI_VARS].iter().map(|&e| F128::from_limbs(e)).collect(), y: F128::from_limbs(v[PHI_VARS]) }
    }
}

/// What §6.4a leaves.
pub struct TypedOut {
    /// Stack claims 46–49 in §6.4's order: the relayout's point claim on `C_rec`'s window, `σ′`'s region claim,
    /// the committed block's (`T`), the `KS` aliases'.
    pub claims: Vec<PClaim>,
    pub acc_out: Acc,
    pub tau: Vec<F128>,
    pub r_x: Vec<F128>,
    /// `A, B, C` at `r_x`.
    pub abc: [F128; 3],
    pub gamma: F128,
    pub r_y: Vec<F128>,
    /// `v_A, v_B, v_D, v_W`.
    pub mats: [F128; 4],
    /// `v_com, v_S, v_σ, v_KS`.
    pub regions: [F128; 4],
    /// The relayout's point `r ∈ E^REC_VARS` and `v_R`.
    pub r: Vec<F128>,
    pub v_r: F128,
    pub kappa: [F128; 2],
    /// `h₀ … h₄₃`.
    pub h: Vec<F128>,
    pub t: F128,
    /// Seconds per phase: zerocheck (rows 1–3), wiring (4–7), relayout (8–9), A23 (10–12), claims.
    pub times: Vec<(&'static str, f64)>,
}

/// Whether §6.4a runs the `S_flat` relayout sumcheck (0 rounds in Strike 2A `every`, where `S_flat` is a direct region claim).
pub const HAS_RELAYOUT: bool = fs6::params::TY_RELAYOUT > 0;

/// §6.4a's scalars (`2·20 + 3 + 2·21 + 8 + (2·relayout + 1 if relayout > 0) + 44`: 176 at `P18`, 174 at `P17`, 137 at Strike 2A)
/// and draws (`20 + 20 + 1 + 21 + relayout + 3`: 84, 83, 65), FORMAT6 v2.6 §6.4a.
pub const TY_SENT: usize = 2 * X_VARS
    + 3
    + 2 * Y_VARS
    + 8
    + if HAS_RELAYOUT { 2 * fs6::params::TY_RELAYOUT + 1 } else { 0 }
    + PHI_VARS
    + 1;
pub const TY_DRAWS: usize = 2 * X_VARS + 1 + Y_VARS + fs6::params::TY_RELAYOUT + 3;
const _: () = assert!(fs6::params::SHAPE.log_blocks != 18 || (TY_SENT == 176 && TY_DRAWS == 84));
const _: () = assert!(
    fs6::params::SHAPE.log_blocks != 17
        || if HAS_RELAYOUT { TY_SENT == 174 && TY_DRAWS == 83 } else { TY_SENT == 137 && TY_DRAWS == 65 }
);

/// A test hook: add `delta` to the `index`-th scalar §6.4a sends (of `TY_SENT`, in `BODY` order), grinding on the
/// altered bytes, so that a verifier must reject by a check rather than by a nonce.
#[derive(Clone, Copy, Debug)]
pub struct Tamper {
    pub index: usize,
    pub delta: F128,
}

struct Tx<'a, S> {
    /// The transcript; `None` on a ride (RF7), where the host of the rounds owns it.
    ps: Option<&'a mut ProverState<F128, S>>,
    sent: usize,
    tamper: &'a [Tamper],
    /// RF7: the link to the host whose rounds this prover's rounds ride ([`ride_typed_b`]).
    ride: Option<&'a RideLink>,
    /// RF7: the scalars of the round message being built (a round is two sends and a ground draw).
    pend: [F128; 2],
    n_pend: usize,
}

impl<'a, S: Search> Tx<'a, S> {
    /// A prover that owns its part of the transcript.
    fn on(ps: &'a mut ProverState<F128, S>, tamper: &'a [Tamper]) -> Self {
        Tx { ps: Some(ps), sent: 0, tamper, ride: None, pend: [F128::ZERO; 2], n_pend: 0 }
    }

    fn send(&mut self, x: F128) {
        let x = self.tamper.iter().filter(|t| t.index == self.sent).fold(x, |x, t| x + t.delta);
        self.sent += 1;
        match &mut self.ps {
            Some(ps) => ps.add_scalar(x),
            None => {
                // RF7: a round's two coefficients go to the host with the round's draw
                assert!(self.n_pend < 2, "RF7: a riding round sends two scalars");
                self.pend[self.n_pend] = x;
                self.n_pend += 1;
            }
        }
    }

    /// `G(g)`: the nonce, the ground draw. RF7 (on a ride): the round's message goes to the host, which adds it to
    /// its own round's and returns that round's challenge.
    fn ground(&mut self, g: u32) -> F128 {
        match &mut self.ps {
            Some(ps) => {
                ps.grind(g);
                ps.sample()
            }
            None => {
                assert_eq!(self.n_pend, 2, "RF7: a riding round is two scalars and a draw");
                self.n_pend = 0;
                self.ride.expect("a prover without a transcript rides").round(self.pend)
            }
        }
    }
}

// ------------------------------------------------------------------ RF8: the accumulator rider (shape B)

/// RF8: the stack cell of limb `w < 86` of copy `c`'s committed accumulator point (Lean `accCell c (15 + w)`): stream
/// word `51,840 + 15 + w` of that copy's stream lane (`PUB` lane `15 + w` of the copy's header words).
pub fn acc_cell(c: usize, w: usize) -> usize {
    assert!(c < 2 && w < fs6::params::ACC_LANES);
    r3core::layout::b::stream_base(c) + fs6::params::ACC_STREAM0 + fs6::params::ACC_LANE0 + w
}

/// RF8 dev reference (DESIGN-RF8 §2.1, §2.2, §6.2's API): the accumulator sumcheck by direct `Φ_Q` evaluations (a
/// round's rider polynomial is `Σ_c λ^c·C^c_k·h^c_k(t)·Φ'(r_{<k}, t, p'_{c,>k})`: `Φ'` is multilinear, so the sum over
/// the unbound coordinates against `eq(p', ·)` is its value at `p'`; four `Φ_Q` evaluations a round), and the product
/// tree by dense tables. The shipped prover is `crate::accsum` (agent `rustacc`); this one checks it under
/// `LVM6_B_CHECK` and stands in for it until it lands.
pub mod accref {
    use super::*;

    /// `σ`: rider coordinate `k` ↦ `Φ_Q` coordinate (DESIGN-RF8 §2.4; `Φ_Q`'s point is `o` (2) ‖ `x` (20) ‖ `y` (21)).
    pub const ACC_PERM: [u8; 43] = [
        2, 3, 4, 5, 6, 7, 8, 22, 23, 24, 25, 26, 27, 28, 9, 10, 11, 12, 13, 29, 30, 31, 32, 33, 34, 0, 1, 14, 15, 16, 17, 18, 19, 20, 21,
        35, 36, 37, 38, 39, 40, 41, 42,
    ];

    /// The rider's factor of a round: `h(0)`, `h(1)` for the committed coordinate `x` (`e(t) = 1 + x + t`, rescaled on
    /// an equality-mode host of weight `τ`: `h(0) = e(0)·(1 + τ)⁻¹`, `h(1) = e(1)·τ⁻¹`).
    fn factor(mode: Option<F128>, x: F128) -> (F128, F128) {
        match mode {
            Some(t) => {
                assert!(t != F128::ZERO && t != F128::ONE, "RF8: a host weight is 0 or 1");
                ((F128::ONE + x) * (F128::ONE + t).inv(), x * t.inv())
            }
            None => (F128::ONE + x, x),
        }
    }

    pub struct AccSum<'c> {
        circ: &'c Circuit,
        /// The two points in `Φ_Q` order, and the same with the bound coordinates replaced by their challenges.
        orig: [Vec<F128>; 2],
        pts: [Vec<F128>; 2],
        /// `C^A_k` and `λ·C^B_k`.
        mul: [F128; 2],
        k: usize,
        /// The current round's `(h(0), h(0) + h(1))` per copy.
        cur: [(F128, F128); 2],
        leaves: Vec<F128>,
    }

    impl<'c> AccSum<'c> {
        pub fn new(circ: &'c Circuit, a: &[F128], b: &[F128], lam: F128) -> Self {
            assert_eq!((a.len(), b.len()), (PHI_VARS, PHI_VARS));
            let orig = [a.to_vec(), b.to_vec()];
            Self { circ, pts: orig.clone(), orig, mul: [F128::ONE, lam], k: 0, cur: [(F128::ZERO, F128::ZERO); 2], leaves: Vec::new() }
        }

        /// `P_k`.
        pub fn claim(&self) -> F128 {
            let v = self.circ.phi_q_many(&self.pts);
            self.mul[0] * v[0] + self.mul[1] * v[1]
        }

        pub fn round(&mut self, mode: Option<F128>) -> [F128; 3] {
            let s = ACC_PERM[self.k] as usize;
            let mut q = Vec::with_capacity(4);
            for c in 0..2 {
                for t in [F128::ZERO, F128::ONE] {
                    let mut p = self.pts[c].clone();
                    p[s] = t;
                    q.push(p);
                }
            }
            let f = self.circ.phi_q_many(&q);
            let mut out = [F128::ZERO; 3];
            for c in 0..2 {
                let (h0, h1) = factor(mode, self.orig[c][s]);
                let (dh, f0, df) = (h0 + h1, f[2 * c], f[2 * c] + f[2 * c + 1]);
                out[0] += self.mul[c] * h0 * f0;
                out[1] += self.mul[c] * (h0 * df + dh * f0);
                out[2] += self.mul[c] * dh * df;
                self.cur[c] = (h0, dh);
            }
            out
        }

        pub fn bind(&mut self, r: F128) {
            let s = ACC_PERM[self.k] as usize;
            for c in 0..2 {
                let leaf = self.cur[c].0 + r * self.cur[c].1;
                self.mul[c] *= leaf;
                self.leaves.push(leaf);
                self.pts[c][s] = r;
            }
            self.k += 1;
        }

        /// After 43 binds: the 128 leaves, index `2k + c`.
        pub fn leaves(&self) -> Vec<F128> {
            assert_eq!(self.k, PHI_VARS);
            let mut l = self.leaves.clone();
            l.resize(128, F128::ONE);
            l
        }
    }

    /// `(u_k, v_k)`, `k < pt.len()`: equality-hosted for `k < hosts.len()`, plain above (DESIGN-RF8 §2.1 "Leaves").
    pub fn leaf_coeffs(hosts: &[F128], pt: &[F128]) -> Vec<(F128, F128)> {
        pt.iter()
            .enumerate()
            .map(|(k, &c)| match hosts.get(k) {
                Some(&t) => {
                    assert!(t != F128::ZERO && t != F128::ONE, "RF8: a host weight is 0 or 1");
                    let u = (F128::ONE + c) * (F128::ONE + t).inv();
                    (u, u + c * t.inv())
                }
                None => (F128::ONE + c, F128::ONE),
            })
            .collect()
    }

    /// `π`: the `Φ_Q`-order point of a rider-order point (`π(r)[σ(k)] = r[k]`).
    pub fn unperm(r: &[F128]) -> Vec<F128> {
        assert_eq!(r.len(), PHI_VARS);
        let mut p = vec![F128::ZERO; PHI_VARS];
        for (k, &v) in r.iter().enumerate() {
            p[ACC_PERM[k] as usize] = v;
        }
        p
    }

    /// `Φ_Q(π(r))`.
    pub fn phi_perm(circ: &Circuit, r: &[F128]) -> F128 {
        circ.phi_q(&unperm(r))
    }

    /// The leaf claim as a linear claim on the committed limbs (DESIGN-RF8 §2.1 "Leaf claim"): terms `(c, w, coef)`
    /// meaning `coef·q[acc_cell(c, w)]` (for each `c, k` the limbs `w = 2σ(k)` (`e`) and `2σ(k) + 1` (`e·Y`),
    /// `e = eqAt(z*, 2k + c)·v_k`), and the claim's value `ℓ + Σ_{L<128} eqAt(z*, L)·u'_L`.
    pub fn leaf_claim(zs: &[F128], ell: F128, hosts: &[F128], pt: &[F128]) -> (Vec<(usize, usize, F128)>, F128) {
        assert_eq!((zs.len(), pt.len()), (7, PHI_VARS));
        let eq = eq_table(zs);
        let uv = leaf_coeffs(hosts, pt);
        let y = F128::new(0, 1);
        let (mut terms, mut value) = (Vec::with_capacity(4 * PHI_VARS), ell);
        for l in 0..128 {
            let (k, c) = (l / 2, l % 2);
            match uv.get(k) {
                Some(&(u, v)) => {
                    let (e, w) = (eq[l] * v, 2 * ACC_PERM[k] as usize);
                    terms.push((c, w, e));
                    terms.push((c, w + 1, e * y));
                    value += eq[l] * u;
                }
                None => value += eq[l],
            }
        }
        (terms, value)
    }

    /// The product tree over 128 leaves (DESIGN-RF8 §2.1 "Tree"): `node_7 = leaf`, `node_d(j) = node_{d+1}(j)·
    /// node_{d+1}(j + 2^d)`; the layer from depth `d` to `d + 1` at `z ∈ E^d` is the plain cubic sumcheck of
    /// `Σ_j eq(z, j)·T_{d+1}(j, 0)·T_{d+1}(j, 1)`.
    pub struct ProdTree {
        /// `node_d`, `d = 3 … 7` (index `d − 3`).
        nodes: Vec<Vec<F128>>,
        d: usize,
        z: Vec<F128>,
        s: Vec<F128>,
        claim: F128,
        /// The layer's tables, folded: `eq(z, ·)`, `T_{d+1}(·, 0)`, `T_{d+1}(·, 1)`.
        tab: [Vec<F128>; 3],
    }

    impl ProdTree {
        pub fn new(leaves: Vec<F128>) -> Self {
            assert_eq!(leaves.len(), 128);
            let mut nodes = vec![leaves];
            for d in (3..7).rev() {
                let up = &nodes[0];
                let n: Vec<F128> = (0..1usize << d).map(|j| up[j] * up[j + (1 << d)]).collect();
                nodes.insert(0, n);
            }
            Self { nodes, d: 0, z: Vec::new(), s: Vec::new(), claim: F128::ZERO, tab: [Vec::new(), Vec::new(), Vec::new()] }
        }

        pub fn nodes8(&self) -> [F128; 8] {
            self.nodes[0][..].try_into().unwrap()
        }

        fn load(&mut self) {
            let (d, up) = (self.d, &self.nodes[self.d - 2]);
            self.tab = [eq_table(&self.z), up[..1 << d].to_vec(), up[1 << d..].to_vec()];
            self.s.clear();
        }

        /// Depth 3, claim `T_3(z)`.
        pub fn start(&mut self, z: &[F128]) {
            assert_eq!(z.len(), 3);
            self.d = 3;
            self.z = z.to_vec();
            self.claim = eq_table(z).iter().zip(&self.nodes[0]).fold(F128::ZERO, |a, (&e, &n)| a + e * n);
            self.load();
        }

        /// The cubic coefficients of the current round.
        pub fn round(&mut self) -> [F128; 4] {
            let mut c = [F128::ZERO; 4];
            let [e, l, h] = &self.tab;
            for i in 0..e.len() / 2 {
                let (e0, de) = (e[2 * i], e[2 * i] + e[2 * i + 1]);
                let (l0, dl) = (l[2 * i], l[2 * i] + l[2 * i + 1]);
                let (h0, dh) = (h[2 * i], h[2 * i] + h[2 * i + 1]);
                let (q0, q1, q2) = (l0 * h0, l0 * dh + dl * h0, dl * dh);
                c[0] += e0 * q0;
                c[1] += e0 * q1 + de * q0;
                c[2] += e0 * q2 + de * q1;
                c[3] += de * q2;
            }
            c
        }

        pub fn bind(&mut self, c: F128) {
            for t in &mut self.tab {
                *t = t.chunks_exact(2).map(|p| p[0] + c * (p[0] + p[1])).collect();
            }
            self.s.push(c);
            self.claim = self.tab[0][0] * self.tab[1][0] * self.tab[2][0];
        }

        /// `(t₀, t₁)` at a layer's end.
        pub fn ends(&self) -> [F128; 2] {
            assert_eq!(self.s.len(), self.d, "a layer ends after its rounds");
            [self.tab[1][0], self.tab[2][0]]
        }

        /// To the next layer at `s ‖ ρ`.
        pub fn next(&mut self, rho: F128) {
            let [t0, t1] = self.ends();
            self.claim = (F128::ONE + rho) * t0 + rho * t1;
            self.z = std::mem::take(&mut self.s);
            self.z.push(rho);
            self.d += 1;
            if self.d < 7 {
                self.load();
            }
        }

        pub fn point(&self) -> &[F128] {
            &self.z
        }

        pub fn claim(&self) -> F128 {
            self.claim
        }
    }
}

/// RF8: the accumulator rider's prover and its product tree, as the host of a ride calls them
/// (`fiat_shamir::Rider`'s `acc_*` and `tree_*`): on the host's thread, at its rounds.
struct AccRide<'e> {
    circ: &'e Circuit,
    a: &'e Acc,
    b: &'e Acc,
    sum: Option<crate::accsum::AccSum>,
    tree: Option<crate::accsum::ProdTree>,
    lam: F128,
    hosts: Vec<F128>,
    pt: Vec<F128>,
    /// Dev (`LVM6_B_CHECK`): the end claim and the leaves are compared with their definitions.
    check: bool,
}

impl<'e> AccRide<'e> {
    fn new(circ: &'e Circuit, a: &'e Acc, b: &'e Acc) -> Self {
        let check = std::env::var_os("LVM6_B_CHECK").is_some();
        Self { circ, a, b, sum: None, tree: None, lam: F128::ZERO, hosts: Vec::new(), pt: Vec::new(), check }
    }

    fn start(&mut self, lam: F128) -> F128 {
        let sum = crate::accsum::AccSum::new(self.circ, &self.a.pt, &self.b.pt, lam);
        // `P₀ = Φ_Q(a) + λ·Φ_Q(b)`: the children's accumulators hold
        let p0 = self.a.y + lam * self.b.y;
        if self.check {
            assert_eq!(self.circ.phi_q(&self.a.pt) + lam * self.circ.phi_q(&self.b.pt), p0, "RF8: the accumulator sumcheck starts on y_A + λ·y_B");
        }
        self.lam = lam;
        self.sum = Some(sum);
        p0
    }

    fn round(&mut self, mode: Option<F128>) -> [F128; 3] {
        self.hosts.extend(mode);
        self.sum.as_mut().expect("RF8: the accumulator sumcheck has started").round(mode)
    }

    fn bind(&mut self, c: F128) {
        self.pt.push(c);
        self.sum.as_mut().expect("RF8: the accumulator sumcheck has started").bind(c);
    }

    fn nodes(&mut self) -> [F128; 8] {
        let sum = self.sum.take().expect("RF8: the accumulator sumcheck has started");
        let leaves = sum.leaves();
        if self.check {
            // the leaves by their definition `u_k + v_k·X_{c,k}`, and the end claim `Φ_Q(π(r))·(N_A + λ·N_B)`
            let uv = accref::leaf_coeffs(&self.hosts, &self.pt);
            let (mut na, mut nb) = (F128::ONE, F128::ONE);
            for (k, &(u, v)) in uv.iter().enumerate() {
                let s = accref::ACC_PERM[k] as usize;
                assert_eq!([leaves[2 * k], leaves[2 * k + 1]], [u + v * self.a.pt[s], u + v * self.b.pt[s]], "RF8: leaf {k}");
                na *= leaves[2 * k];
                nb *= leaves[2 * k + 1];
            }
            assert!(leaves[2 * uv.len()..].iter().all(|&l| l == F128::ONE), "RF8: the padding leaves are 1");
            assert_eq!(sum.claim(), accref::phi_perm(self.circ, &self.pt) * (na + self.lam * nb), "RF8: the accumulator sumcheck's end claim");
        }
        let tree = crate::accsum::ProdTree::new(leaves);
        let n = tree.nodes8();
        self.tree = Some(tree);
        n
    }

    fn tree(&mut self) -> &mut crate::accsum::ProdTree {
        self.tree.as_mut().expect("RF8: the product tree exists after the accumulator sumcheck")
    }
}

// ------------------------------------------------------------------ RF7: the typed phase as a rider (shape B)

/// RF7: what the host of a ride tells the rider.
enum ToRider {
    /// The zerocheck's equality point `τ`.
    Start(Vec<F128>),
    /// The challenge of the round last sent.
    Challenge(F128),
    /// `γ`, after the zerocheck's end values.
    Gamma(F128),
}

/// RF7: what the rider tells the host.
enum FromRider {
    /// A round's two coefficients (zerocheck: `c₁, c₂`; wiring: `c₀, c₂`).
    Round([F128; 2]),
    /// The zerocheck's end values `A, B, C`.
    Abc([F128; 3]),
    /// The wiring's end value.
    End(F128),
}

/// RF7: the rider's end of the link (the typed prover's thread).
struct RideLink {
    to_host: std::sync::mpsc::Sender<FromRider>,
    from_host: std::sync::mpsc::Receiver<ToRider>,
}

impl RideLink {
    fn tell(&self, m: FromRider) {
        self.to_host.send(m).expect("RF7: the host of the ride is gone");
    }

    fn hear(&self) -> ToRider {
        self.from_host.recv().expect("RF7: the host of the ride is gone")
    }

    fn round(&self, coeffs: [F128; 2]) -> F128 {
        self.tell(FromRider::Round(coeffs));
        match self.hear() {
            ToRider::Challenge(c) => c,
            _ => panic!("RF7: a round's message is answered by its challenge"),
        }
    }
}

/// RF7: the host's end of the link: shape B's typed phase as a [`fiat_shamir::Rider`] of the sponge core's rounds
/// (`keccak_gkr::unpacked::Ride`). Each call is a rendezvous with the typed prover's thread ([`ride_typed_b`]); the
/// messages are functions of the inputs and the challenges alone, so the transcript does not depend on the schedule
/// of the two threads.
pub struct TypedRider<'e> {
    to_rider: std::sync::mpsc::Sender<ToRider>,
    from_rider: std::sync::mpsc::Receiver<FromRider>,
    /// RF8: the accumulator rider and its tree (on the host's thread).
    acc: AccRide<'e>,
}

impl TypedRider<'_> {
    fn tell(&self, m: ToRider) {
        self.to_rider.send(m).expect("RF7: the typed rider is gone");
    }

    fn hear(&self) -> FromRider {
        self.from_rider.recv().expect("RF7: the typed rider is gone")
    }

    fn round(&self) -> [F128; 2] {
        match self.hear() {
            FromRider::Round(c) => c,
            _ => panic!("RF7: the typed rider's next message is a round"),
        }
    }
}

impl fiat_shamir::Rider<F128> for TypedRider<'_> {
    fn start(&mut self, tau: &[F128]) {
        self.tell(ToRider::Start(tau.to_vec()));
    }

    fn zc_round(&mut self) -> [F128; 2] {
        self.round()
    }

    fn challenge(&mut self, c: F128) {
        self.tell(ToRider::Challenge(c));
    }

    fn abc(&mut self) -> [F128; 3] {
        match self.hear() {
            FromRider::Abc(v) => v,
            _ => panic!("RF7: the zerocheck ends on its three values"),
        }
    }

    fn gamma(&mut self, gamma: F128) {
        self.tell(ToRider::Gamma(gamma));
    }

    fn wire_round(&mut self) -> [F128; 2] {
        self.round()
    }

    fn wire_end(&mut self) -> F128 {
        match self.hear() {
            FromRider::End(v) => v,
            _ => panic!("RF7: the wiring ends on its value"),
        }
    }

    fn acc_start(&mut self, lam: F128) -> F128 {
        self.acc.start(lam)
    }

    fn acc_round(&mut self, mode: Option<F128>) -> [F128; 3] {
        self.acc.round(mode)
    }

    fn acc_bind(&mut self, c: F128) {
        self.acc.bind(c);
    }

    fn acc_nodes(&mut self) -> [F128; 8] {
        self.acc.nodes()
    }

    fn acc_phi(&mut self) -> F128 {
        accref::phi_perm(self.acc.circ, &self.acc.pt)
    }

    fn tree_start(&mut self, z: &[F128]) {
        self.acc.tree().start(z);
    }

    fn tree_round(&mut self) -> [F128; 4] {
        self.acc.tree().round()
    }

    fn tree_bind(&mut self, c: F128) {
        self.acc.tree().bind(c);
    }

    fn tree_ends(&mut self) -> [F128; 2] {
        self.acc.tree().ends()
    }

    fn tree_next(&mut self, rho: F128) {
        self.acc.tree().next(rho);
    }
}

/// RF7 (`fs6::params::B_RIDE7`; Lean `Lvm6.KBB.layer1R`, `layer2R`, `spongeEndR`, `typedEndB`): shape B's typed phase
/// as a rider. The typed prover ([`prove_typed_b`]'s kernels, unchanged) runs on a thread of `sc` and meets the host
/// at every round: it waits for `τ` ([`TypedRider::start`]: the host's layer-0 challenges and five fresh draws), gives
/// each zerocheck round's `(c₁, c₂)` and takes the host round's challenge, gives `A, B, C` and takes `γ`, gives each
/// wiring round's `(c₀, c₂)`, then the wiring's end value. Nothing is written to the transcript here: the host sends
/// the combined round messages, `A, B, C` and `w_fin`, and the caller sends `v_W` ([`TypedOutB::v_w`]) after the
/// sponge link. The thread's result is what [`prove_typed_b`] returns, with `r_x`, `r_y ‖ t_x` the host's challenges.
pub fn ride_typed_b<'s, 'e: 's>(
    sc: &'s std::thread::Scope<'s, 'e>,
    circ: &'e Circuit,
    z_a: &'e [F64],
    z_b: &'e [F64],
    acc_a: &'e Acc,
    acc_b: &'e Acc,
    plane_values: &'e (dyn Fn(&[F128]) -> ([F128; 16], F128) + Sync),
) -> (TypedRider<'e>, std::thread::ScopedJoinHandle<'s, TypedOutB>) {
    assert!(fs6::params::B_RIDE7 && fs6::params::B_ACC8, "the typed phase rides under RF7, with RF8's accumulator rider");
    let (to_rider, from_host) = std::sync::mpsc::channel();
    let (to_host, from_rider) = std::sync::mpsc::channel();
    // the evaluation domain is the root's choice (a thread-local the pool propagates per dispatch)
    let domain = verifier::subdomain::active();
    let handle = std::thread::Builder::new()
        .name("typed-rider".into())
        .stack_size(8 << 20)
        .spawn_scoped(sc, move || {
            let _domain = verifier::subdomain::enter(domain);
            let link = RideLink { to_host, from_host };
            let mut tx: Tx<'_, primitives::transcript::Pool> =
                Tx { ps: None, sent: 0, tamper: &[], ride: Some(&link), pend: [F128::ZERO; 2], n_pend: 0 };
            typed_b_run(&mut tx, circ, z_a, z_b, acc_a, acc_b, plane_values)
        })
        .expect("RF7: the typed rider's thread");
    (TypedRider { to_rider, from_rider, acc: AccRide::new(circ, acc_a, acc_b) }, handle)
}

/// §6.4a, rows 1–12. `stack` is the committed stack (`T` written by [`crate::witness::witness`]); `acc_in` is
/// `HDR.accIn`.
pub fn prove_typed<S: Search>(ps: &mut ProverState<F128, S>, w: &TypedWitness, stack: &[F64], acc_in: &Acc) -> TypedOut {
    prove_typed_with(ps, w, stack, acc_in, &[])
}

#[doc(hidden)]
pub fn prove_typed_with<S: Search>(
    ps: &mut ProverState<F128, S>,
    w: &TypedWitness,
    stack: &[F64],
    acc_in: &Acc,
    tamper: &[Tamper],
) -> TypedOut {
    let circ = w.circ;
    assert_eq!(acc_in.pt.len(), PHI_VARS);
    let mut tx = Tx::on(ps, tamper);
    let mut times = Vec::new();
    let mut clock = std::time::Instant::now();
    let mut lap = |name: &'static str| {
        times.push((name, clock.elapsed().as_secs_f64()));
        clock = std::time::Instant::now();
    };

    // rows 1–3: the zerocheck
    let tau: Vec<F128> = (0..X_VARS).map(|_| tx.ground(G_TAU)).collect();
    let paged = use_r3typed_paged() && use_zc_v2() && tau.len() >= 13;
    let (r_x, abc) = if paged {
        let local_plan;
        let plan = match MATRIX_PLAN.get().filter(|m| m.circ == circ as *const Circuit as usize) {
            Some(m) => m,
            None => {
                local_plan = matrix_plan_of(circ);
                &local_plan
            }
        };
        let (p_abc, sums5) = mat_abc_copies_paged(plan, &[&w.z], &tau[1..], !w.checked);
        zerocheck_paged(&mut tx, plan, p_abc, &tau, sums5)
    } else {
        let ([ma, mb, mc], first) = mat_abc_copies(circ, &[&w.z], &tau[1..], !w.checked);
        zerocheck(&mut tx, ma, mb, mc, &tau, first)
    };
    tx.send(abc[0]);
    tx.send(abc[1]);
    tx.send(abc[2]);

    lap("zerocheck");

    // rows 4–7: the wiring
    let gamma = tx.ground(G_GAMMA);
    let g = mat_weights(gamma);
    let eqx = eq_table(&r_x);
    let skip_d = use_vd_recover()
        && g[0] == F128::ONE
        && g[2] == g[3]
        && g[2] == gamma * gamma
        && !gamma.is_zero();
    let claim = abc[0] + gamma * abc[1] + g[2] * abc[2];
    let (r_y, eqy, mats) = if use_zero_colvals() {
        let (u, first) = wiring_u_merged(circ, &g, &eqx, Some(&w.z));
        drop(eqx);
        // `fused-sumcheck`: `z`'s words read as they are (was an `F128` copy of them)
        let (r_y, u_final, _) = product_sumcheck_base_uv(&mut tx, u, &w.z, claim, G_WIRE, first);
        let eqy = ColumnEq::new(&r_y);
        let mats = if skip_d {
            let [m0, m1, m3] = circ.phi_eval_no_o2(&r_x, &r_y);
            let inv_g2 = (gamma * gamma).inv();
            let m2 = inv_g2 * (u_final + m0 + gamma * m1) + m3;
            [m0, m1, m2, m3]
        } else {
            circ.phi_eval_all_o(&r_x, &r_y)
        };
        (r_y, eqy, mats)
    } else {
        let (u, first, col_vals) = wiring_u_par_with(circ, &g, &eqx, Some(&w.z), skip_d);
        drop(eqx);
        // `fused-sumcheck`: `z`'s words read as they are (was an `F128` copy of them)
        let (r_y, u_final, _) = product_sumcheck_base_uv(&mut tx, u, &w.z, claim, G_WIRE, first);
        let eqy = ColumnEq::new(&r_y);
        let mats = if skip_d {
            mats_from_columns_no_d(circ, &col_vals, &eqy, gamma, u_final)
        } else {
            mats_from_columns(circ, &col_vals, &eqy)
        };
        drop(col_vals);
        (r_y, eqy, mats)
    };
    // Single-dispatch vectorized region sums across all 4 Src kinds (`pack-v15` P15-1: cached `REGION_JOBS_CACHE`).
    let regions = compute_regions_cached(circ, &eqy, &w.z);
    mats.iter().chain(&regions).for_each(|&v| tx.send(v));

    lap("wiring");

    // rows 8–9: the relayout (omitted in Strike 2A where `HAS_RELAYOUT == false`, `S_flat` becomes a direct region claim)
    let (r, v_r) = if HAS_RELAYOUT {
        let mut k = take_zeroed_k();
        for r in circ.regs_of(Src::Sflat) {
            eqy.add_region(&mut k[r.off..r.off + r.len()], r.base);
        }
        drop(eqy);
        let (r, v_r) = product_sumcheck_base(&mut tx, k, &stack[REC_BASE..REC_BASE + (1 << REC_VARS)], regions[1], G_WIRE, None);
        tx.send(v_r);
        (r, v_r)
    } else {
        drop(eqy);
        (Vec::new(), F128::ZERO)
    };

    lap("relayout");

    // rows 10–12: A23
    let kappa = [tx.ground(G_KAPPA), tx.ground(G_KAPPA)];
    let b: Vec<F128> = kappa.iter().chain(&r_x).chain(&r_y).copied().collect();
    let line = |t: F128| -> Vec<F128> { acc_in.pt.iter().zip(&b).map(|(&a, &b)| a + t * (a + b)).collect() };
    // `line-top`: `h(1) = Φ_Q(κ, r_x, r_y) = Σ_o eq(κ, o)·M̃_o(r_x, r_y)`, the wiring's sums
    let at_b = eq_table(&kappa).iter().zip(&mats).fold(F128::ZERO, |a, (&e, &m)| a + e * m);
    let h = line_poly(circ, &acc_in.pt, &b, acc_in.y, at_b);
    debug_assert_eq!(h[0], acc_in.y, "accIn is not on Φ_Q");
    h.iter().for_each(|&c| tx.send(c));
    let t = tx.ground(G_T);
    let acc_out = Acc { pt: line(t), y: poly_eval(&h, t) };
    assert_eq!(tx.sent, TY_SENT, "§6.4a sends 176 scalars (P18), 174 (P17), 137 (Strike 2A)");

    lap("a23");
    let claims = claims(circ, &r_y, &regions, &r, v_r);
    lap("claims");
    static R5_LAPS: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if *R5_LAPS.get_or_init(|| std::env::var_os("LVM6_R5_LAPS").is_some()) {
        eprintln!("r5 typed laps {times:?}"); // dev (R5): §6.4a's sub-phases
    }
    TypedOut { claims, acc_out, tau, r_x, abc, gamma, r_y, mats, regions, r, v_r, kappa, h, t, times }
}

/// §6.4's claims 1–4 (stack claims 46–49; `Lvm6TyProg.typedClaimsE` + `claimsOnStack`).
pub fn claims(circ: &Circuit, r_y: &[F128], regions: &[F128; 4], r: &[F128], v_r: F128) -> Vec<PClaim> {
    let mut v = Vec::with_capacity(4);
    if HAS_RELAYOUT {
        v.push(PClaim::point("46 typed relayout (C_rec)", REC_OFF, r.to_vec(), v_r));
    } else {
        v.push(region_claim(circ, "46 typed sflat region (C_rec)", Src::Sflat, r_y, regions[1]));
    }
    for (label, s, val) in [
        ("47 typed sigma' region (C_rec)", Src::Sigma, regions[2]),
        ("48 typed committed region (T)", Src::Com, regions[0]),
        ("49 typed KS aliases region", Src::Ks, regions[3]),
    ] {
        v.push(region_claim(circ, label, s, r_y, val));
    }
    v
}

/// A region claim (Lean `regClaimE`) as a dense weight on the smallest aligned block holding its targets: the
/// weight on the stack is the same as on the window.
fn region_claim(circ: &Circuit, label: &str, s: Src, r_y: &[F128], value: F128) -> PClaim {
    if circ.regs_of(s).next().is_none() {
        // no region of `s` (CD's typed blob has no `sigma`, no `ks` yet): the zero weight, value `0` when honest
        return PClaim::dense(label, REC_BASE, 0, value, |_, _: &mut [F128]| {});
    }
    let (off, mu) = circ.region_block(s);
    let terms = circ
        .regs_of(s)
        .map(|g| {
            let hi = crate::circuit::eq_bits(&r_y[g.log..], g.base >> g.log);
            (g.stack_idx(0), r_y[..g.log].to_vec(), hi)
        })
        .collect();
    PClaim::points(label, off, mu, value, terms)
}

/// `region-par`: `w[i] += hi·lo[i]` on the pool, vectorized 8-wide in `F128x8`.
#[allow(dead_code)]
fn add_scaled_par(w: &mut [F128], hi: F128, lo: &[F128]) {
    assert_eq!(w.len(), lo.len());
    let hiv = F128x8::splat(hi);
    parallel::chunks_mut(w, 1 << 13, |c, out| {
        let src = &lo[c << 13..][..out.len()];
        let (oc, or) = out.as_chunks_mut::<8>();
        let (sc, sr) = src.as_chunks::<8>();
        for (o, s) in oc.iter_mut().zip(sc) {
            *o = (F128x8::from_array(o) + hiv * F128x8::from_array(s)).to_array();
        }
        for (o, &e) in or.iter_mut().zip(sr) {
            *o += hi * e;
        }
    });
}

/// `Σ` over chunks of `n` items of `f(lo, hi)`, on the pool.
fn psum<const N: usize>(n: usize, f: impl Fn(usize, usize) -> [F128; N] + Sync) -> [F128; N] {
    const CH: usize = 1 << 12;
    parallel::map_reduce(
        n.div_ceil(CH),
        || [F128::ZERO; N],
        |c| f(c * CH, ((c + 1) * CH).min(n)),
        |a, b| std::array::from_fn(|i| a[i] + b[i]),
    )
}

/// `v[j] = v[2j] + r·(v[2j] + v[2j+1])`. R6: eight outputs at a time in leanVM's `F128x8` (the even and odd
/// entries of sixteen), a pool task per 4,096 outputs; the same field elements.
fn fold(v: &mut Vec<F128>, r: F128) {
    let half = v.len() / 2;
    if !PACKED || half % 8 != 0 {
        let out = parallel::map_collect(half, |j| v[2 * j] + r * (v[2 * j] + v[2 * j + 1]));
        *v = out;
        return;
    }
    // H4: every output is written by the pass below (`half % 8 == 0`), so nothing is zeroed first
    // SAFETY: `chunks_mut` hands out every element once and each chunk's eight-wide stores cover it.
    let mut out: Vec<F128> = unsafe { primitives::uninit_vec(half) };
    let rr = F128x8::splat(r);
    let src: &[F128] = v;
    parallel::chunks_mut(&mut out, FOLD_CHUNK, |c, out| {
        let src = &src[2 * c * FOLD_CHUNK..][..2 * out.len()];
        for (o, s) in out.as_chunks_mut::<8>().0.iter_mut().zip(src.as_chunks::<16>().0) {
            let (e, d) = pair8(s);
            *o = (e + rr * (e + d)).to_array();
        }
    });
    *v = out;
}

/// R6: the `F128x8` paths where leanVM's eight-lane kernel is the wide multiplier (AVX-512 with VPCLMULQDQ, the
/// evaluation tier); elsewhere the scalar loops as before (the portable `F128x8` is slower there).
const PACKED: bool = cfg!(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"));

/// Outputs a task of [`fold`] writes.
const FOLD_CHUNK: usize = 1 << 12;

/// The even and odd entries of sixteen: `(v[2j], v[2j+1])` for `j < 8`, as `F128x8`.
#[inline(always)]
fn pair8(s: &[F128; 16]) -> (F128x8, F128x8) {
    let (lo, hi) = s.split_at(8);
    F128x8::even_odd(F128x8::from_array(lo.try_into().unwrap()), F128x8::from_array(hi.try_into().unwrap()))
}

/// Eight consecutive entries from `at`.
#[inline(always)]
fn load8(v: &[F128], at: usize) -> F128x8 {
    F128x8::from_array(v[at..at + 8].try_into().unwrap())
}

/// A zero sum of unreduced products.
#[inline(always)]
fn zero8() -> Prod8 {
    F128x8::splat(F128::ZERO).mul_unreduced(F128x8::splat(F128::ZERO))
}

/// Unpack 32 consecutive `F128` elements into 8 4-row quads `[x00, x10, x01, x11]`
/// (`x[4m + 0], x[4m + 1], x[4m + 2], x[4m + 3]` for `m < 8`) via two levels of `even_odd`.
#[inline(always)]
fn quad8(s: &[F128; 32]) -> [F128x8; 4] {
    let (e_lo, o_lo) = pair8(s[0..16].try_into().unwrap());
    let (e_hi, o_hi) = pair8(s[16..32].try_into().unwrap());
    let (x00, x01) = F128x8::even_odd(e_lo, e_hi);
    let (x10, x11) = F128x8::even_odd(o_lo, o_hi);
    [x00, x10, x01, x11]
}

/// Unpack 32 consecutive base-field words into 8 4-row quads `[z00, z10, z01, z11]` via two levels of `even_odd`.
#[inline(always)]
fn quad8_k(s: &[F64; 32]) -> [primitives::field::F64x8; 4] {
    let (e_lo, o_lo) = pair8_k(s[0..16].try_into().unwrap());
    let (e_hi, o_hi) = pair8_k(s[16..32].try_into().unwrap());
    let (z00, z01) = primitives::field::F64x8::even_odd(e_lo, e_hi);
    let (z10, z11) = primitives::field::F64x8::even_odd(o_lo, o_hi);
    [z00, z10, z01, z11]
}

/// Outputs `at .. at + 8` of the direct 4:1 fold of `v: &[F128]` by `(r0, r1)` using `e10, e01, e11`
/// (`e00 = 1 + e10 + e01 + e11` in char 2, so 3 muls + 1 `.reduce_lanes()`).
#[inline(always)]
fn quad_fold8_e(v: &[F128], at: usize, e10: F128x8, e01: F128x8, e11: F128x8) -> F128x8 {
    let [x00, x10, x01, x11] = quad8(v[4 * at..4 * at + 32].try_into().unwrap());
    x00 + (e10.mul_unreduced(x00 + x10) ^ e01.mul_unreduced(x00 + x01) ^ e11.mul_unreduced(x00 + x11)).reduce_lanes()
}

/// Outputs `at .. at + 8` of the direct 4:1 fold of base-field `v: &[F64]` by `(r0, r1)`
/// (3 half-cost `mul_base_unreduced` + 1 `.reduce_lanes()`).
#[inline(always)]
fn quad_fold8_k(v: &[F64], at: usize, e10: F128x8, e01: F128x8, e11: F128x8) -> F128x8 {
    let [z00, z10, z01, z11] = quad8_k(v[4 * at..4 * at + 32].try_into().unwrap());
    F128x8::from(z00)
        + (e10.mul_base_unreduced(z00 + z10)
            ^ e01.mul_base_unreduced(z00 + z01)
            ^ e11.mul_base_unreduced(z00 + z11))
            .reduce_lanes()
}

/// Rows 1–2: the zerocheck of `Σ_x eq(τ, x)·(A(x)·B(x) + C(x)) = 0`, eq-mode rounds over `x`'s variables (low
/// first), message `c₁, c₂` of `q(X) = Σ_{x'} eq(τ_{>i}, x')·(A·B + C)(r_{<i}, X, x')`; returns `r_x` and
/// `Ã(r_x), B̃(r_x), C̃(r_x)`.
fn zerocheck<S: Search>(
    tx: &mut Tx<S>,
    mut a: Vec<F128>,
    mut b: Vec<F128>,
    mut c: Vec<F128>,
    tau: &[F128],
    first: ZcFirst,
) -> (Vec<F128>, [F128; 3]) {
    let n = tau.len();
    let mut len = a.len();
    let mut claim = F128::ZERO;
    let mut rs = Vec::with_capacity(n);
    let (mut a_buf, mut b_buf, mut c_buf): (Vec<F128>, Vec<F128>, Vec<F128>) = (Vec::new(), Vec::new(), Vec::new());
    let (start_round, mut sums) = match first {
        ZcFirst::V2([u0, u1, v0, v1, w]) if n >= 2 => {
            // Idea 050 Round 0 (0 DRAM reads): c1 = c2 = (1 + τ₁)·u₀ + τ₁·u₁
            let c_r0 = (F128::ONE + tau[1]) * u0 + tau[1] * u1;
            let c0_0 = claim + tau[0] * (c_r0 + c_r0);
            tx.send(c_r0);
            tx.send(c_r0);
            let r0 = tx.ground(G_ZERO);
            claim = poly_eval(&[c0_0, c_r0, c_r0], r0);
            rs.push(r0);

            // Idea 050 Round 1 (0 DRAM reads): s₀ = r₀² + r₀, t_v = (1 + r₀)·v₀ + r₀·v₁
            let s0 = r0 * r0 + r0;
            let tv = (F128::ONE + r0) * v0 + r0 * v1;
            let c2_1 = s0 * w + tv;
            let c1_1 = s0 * (u0 + u1 + w) + tv;
            let c0_1 = claim + tau[1] * (c1_1 + c2_1);
            tx.send(c1_1);
            tx.send(c2_1);
            let r1 = tx.ground(G_ZERO);
            claim = poly_eval(&[c0_1, c1_1, c2_1], r1);
            rs.push(r1);

            let quarter = len / 4;
            let next_sums = if PACKED && 2 < n && quarter % FUSE_MIN == 0 {
                // SAFETY: `fold4_zc_into` writes `..quarter` before any read.
                a_buf = unsafe { primitives::uninit_vec(quarter) };
                b_buf = unsafe { primitives::uninit_vec(quarter) };
                c_buf = unsafe { primitives::uninit_vec(quarter) };
                let s = fold4_zc_into(
                    &a[..len],
                    &b[..len],
                    &c[..len],
                    &mut a_buf[..quarter],
                    &mut b_buf[..quarter],
                    &mut c_buf[..quarter],
                    r0,
                    r1,
                    &tau[3..],
                );
                std::mem::swap(&mut a, &mut a_buf);
                std::mem::swap(&mut b, &mut b_buf);
                std::mem::swap(&mut c, &mut c_buf);
                len = quarter;
                s
            } else {
                let e10 = r0 * (F128::ONE + r1);
                let e01 = (F128::ONE + r0) * r1;
                let e11 = r0 * r1;
                let fold4_scalar = |v: &[F128]| -> Vec<F128> {
                    parallel::map_collect(quarter, |k| {
                        let (x00, x10, x01, x11) = (v[4 * k], v[4 * k + 1], v[4 * k + 2], v[4 * k + 3]);
                        x00 + e10 * (x00 + x10) + e01 * (x00 + x01) + e11 * (x00 + x11)
                    })
                };
                a = fold4_scalar(&a[..len]);
                b = fold4_scalar(&b[..len]);
                c = fold4_scalar(&c[..len]);
                len = quarter;
                if 2 < n {
                    zc_sums(&a, &b, &c, &eq_table(&tau[3..]))
                } else {
                    [F128::ZERO; 2]
                }
            };
            (2usize, next_sums)
        }
        ZcFirst::V2([u0, u1, ..]) => {
            let c_r0 = if n >= 2 { (F128::ONE + tau[1]) * u0 + tau[1] * u1 } else { u0 };
            (0usize, [c_r0, c_r0])
        }
        ZcFirst::V1(s) => (0usize, s),
    };
    for i in start_round..n {
        // `zero-c0`: only `c₁`, `c₂` are summed; `c₀ = claim + τ_i·(c₁ + c₂)` (the round's identity
        // `claim = (1 + τ_i)·g(0) + τ_i·g(1)`, exact in `E`), the same element the sum gave.
        let [c1, c2] = sums;
        let c0 = claim + tau[i] * (c1 + c2);
        tx.send(c1);
        tx.send(c2);
        let r = tx.ground(G_ZERO);
        claim = poly_eval(&[c0, c1, c2], r);
        rs.push(r);
        let half = len / 2;
        if PACKED && i + 1 < n && half % FUSE_MIN == 0 {
            if a_buf.len() < half {
                // SAFETY: `fold3_zc_into` writes `..half` before any read.
                a_buf = unsafe { primitives::uninit_vec(half) };
                b_buf = unsafe { primitives::uninit_vec(half) };
                c_buf = unsafe { primitives::uninit_vec(half) };
            }
            // `zero-fused`: one pass folds `A`, `B`, `C` into ping-pong buffers and sums the next round's `c₁`, `c₂`.
            sums = fold3_zc_into(
                &a[..len],
                &b[..len],
                &c[..len],
                &mut a_buf[..half],
                &mut b_buf[..half],
                &mut c_buf[..half],
                r,
                &tau[i + 2..],
            );
            std::mem::swap(&mut a, &mut a_buf);
            std::mem::swap(&mut b, &mut b_buf);
            std::mem::swap(&mut c, &mut c_buf);
            len = half;
        } else {
            a.truncate(len);
            b.truncate(len);
            c.truncate(len);
            fold(&mut a, r);
            fold(&mut b, r);
            fold(&mut c, r);
            len = half;
            if i + 1 < n {
                sums = zc_sums(&a, &b, &c, &eq_table(&tau[i + 2..]));
            }
        }
    }
    debug_assert_eq!(claim, a[0] * b[0] + c[0]);
    (rs, [a[0], b[0], c[0]])
}

/// Idea 068: zerocheck over compact [`PagedAbc`]: zero-read Rounds 0–1 from `sums5`, direct 4:1 page-typed
/// [`fold4_zc_paged`] into `quarter`-long L3-resident `(a, b, c)` buffers fused with Round 2's `zc_sums`
/// (16-bin zero-mul `PureBit` with char-2 vanishing cross term + `Empty`/`LinearK`/`LinearE`/`BaseK` fast paths),
/// then the standard ping-pong loop for Rounds `2..n`.
#[inline(never)]
fn zerocheck_paged<S: Search>(
    tx: &mut Tx<S>,
    plan: &MatrixPlan,
    paged: PagedAbc,
    tau: &[F128],
    sums5: [F128; 5],
) -> (Vec<F128>, [F128; 3]) {
    let n = tau.len();
    let total_len = paged.n_copies * (1usize << X_VARS);
    assert_eq!(1usize << n, total_len);
    let mut claim = F128::ZERO;
    let mut rs = Vec::with_capacity(n);

    // Idea 050 Round 0 (0 DRAM reads): c1 = c2 = (1 + τ₁)·u₀ + τ₁·u₁
    let [u0, u1, v0, v1, w] = sums5;
    let c_r0 = (F128::ONE + tau[1]) * u0 + tau[1] * u1;
    let c0_0 = claim + tau[0] * (c_r0 + c_r0);
    tx.send(c_r0);
    tx.send(c_r0);
    let r0 = tx.ground(G_ZERO);
    claim = poly_eval(&[c0_0, c_r0, c_r0], r0);
    rs.push(r0);

    // Idea 050 Round 1 (0 DRAM reads): s₀ = r₀² + r₀, t_v = (1 + r₀)·v₀ + r₀·v₁
    let s0 = r0 * r0 + r0;
    let tv = (F128::ONE + r0) * v0 + r0 * v1;
    let c2_1 = s0 * w + tv;
    let c1_1 = s0 * (u0 + u1 + w) + tv;
    let c0_1 = claim + tau[1] * (c1_1 + c2_1);
    tx.send(c1_1);
    tx.send(c2_1);
    let r1 = tx.ground(G_ZERO);
    claim = poly_eval(&[c0_1, c1_1, c2_1], r1);
    rs.push(r1);

    let quarter = total_len / 4;
    // SAFETY: `fold4_zc_paged` initializes every output element `0..quarter` before any read.
    let mut a: Vec<F128> = unsafe { primitives::uninit_vec(quarter) };
    let mut b: Vec<F128> = unsafe { primitives::uninit_vec(quarter) };
    let mut c: Vec<F128> = unsafe { primitives::uninit_vec(quarter) };
    let mut sums = fold4_zc_paged(plan, &paged, &mut a, &mut b, &mut c, r0, r1, &tau[3..]);
    drop(paged);

    let mut len = quarter;
    let (mut a_buf, mut b_buf, mut c_buf): (Vec<F128>, Vec<F128>, Vec<F128>) = (Vec::new(), Vec::new(), Vec::new());
    for i in 2..n {
        let [c1, c2] = sums;
        let c0 = claim + tau[i] * (c1 + c2);
        tx.send(c1);
        tx.send(c2);
        let r = tx.ground(G_ZERO);
        claim = poly_eval(&[c0, c1, c2], r);
        rs.push(r);
        let half = len / 2;
        if PACKED && i + 1 < n && half % FUSE_MIN == 0 {
            if a_buf.len() < half {
                // SAFETY: `fold3_zc_into` writes `..half` before any read.
                a_buf = unsafe { primitives::uninit_vec(half) };
                b_buf = unsafe { primitives::uninit_vec(half) };
                c_buf = unsafe { primitives::uninit_vec(half) };
            }
            sums = fold3_zc_into(
                &a[..len],
                &b[..len],
                &c[..len],
                &mut a_buf[..half],
                &mut b_buf[..half],
                &mut c_buf[..half],
                r,
                &tau[i + 2..],
            );
            std::mem::swap(&mut a, &mut a_buf);
            std::mem::swap(&mut b, &mut b_buf);
            std::mem::swap(&mut c, &mut c_buf);
            len = half;
        } else {
            a.truncate(len);
            b.truncate(len);
            c.truncate(len);
            fold(&mut a, r);
            fold(&mut b, r);
            fold(&mut c, r);
            len = half;
            if i + 1 < n {
                sums = zc_sums(&a, &b, &c, &eq_table(&tau[i + 2..]));
            }
        }
    }
    debug_assert_eq!(claim, a[0] * b[0] + c[0]);
    (rs, [a[0], b[0], c[0]])
}

/// Idea 068: direct 4:1 fused fold of compact [`PagedAbc`] by `(r0, r1)` into `quarter`-long `(ao, bo, co)`
/// buffers fused with Round 2's `zc_sums` over `eq(tau_hi3, ·)`:
/// - `Empty`: inline ZMM zeroing, 0 Round-2 work.
/// - `PureBit`: 16-entry LUT zero-mul fold + char-2 vanishing cross term + 16-bin zero-mul Round-2
///   (`a0 + a1 = bit_lut[lo ^ hi]`, `(a0 + a1)^2 = bit_lut_sq[lo ^ hi]`, only 15 muls per 32-page block!).
/// - `LinearK` / `LinearE`: zero `a, b`, fold `c` only, Round-2 `acc[0]` only (`acc[1] = 0`).
/// - `BaseK`: `quad_fold8_k` (`-33%` CLMULs) + full Round 2.
/// - `FullE`: `quad_fold8_e` + full Round 2.
#[allow(clippy::too_many_arguments)]
fn fold4_zc_paged(
    plan: &MatrixPlan,
    paged: &PagedAbc,
    ao: &mut [F128],
    bo: &mut [F128],
    co: &mut [F128],
    r0: F128,
    r1: F128,
    tau_hi3: &[F128],
) -> [F128; 2] {
    const ZC_EQ_LOW: usize = 10;
    const OUT_PER_PAGE: usize = PAGE_ROWS / 4; // 64 folded elements per 256-row page
    const PAIRS_PER_PAGE: usize = OUT_PER_PAGE / 2; // 32 Round-2 pairs per page
    const BLOCK_OUT: usize = 2usize << ZC_EQ_LOW; // 2,048 folded outputs = 32 pages
    const PAGES_PER_BLOCK: usize = BLOCK_OUT / OUT_PER_PAGE; // 32 pages
    const _: () = assert!(BLOCK_OUT == PAGES_PER_BLOCK * OUT_PER_PAGE && FOLD_CHUNK % BLOCK_OUT == 0);

    let quarter = paged.n_copies * (1usize << X_VARS) / 4;
    assert!(ao.len() == quarter && bo.len() == quarter && co.len() == quarter);
    assert_eq!(1usize << tau_hi3.len(), quarter / 2);
    assert!(tau_hi3.len() >= ZC_EQ_LOW);

    let p = [Shared(ao.as_mut_ptr()), Shared(bo.as_mut_ptr()), Shared(co.as_mut_ptr())];
    let s_e10 = r0 * (F128::ONE + r1);
    let s_e01 = (F128::ONE + r0) * r1;
    let s_e11 = r0 * r1;
    let s_e00 = F128::ONE + s_e10 + s_e01 + s_e11;
    let bit_lut: [F128; 16] = std::array::from_fn(|idx| {
        let mut v = F128::ZERO;
        if idx & 1 != 0 { v += s_e00; }
        if idx & 2 != 0 { v += s_e10; }
        if idx & 4 != 0 { v += s_e01; }
        if idx & 8 != 0 { v += s_e11; }
        v
    });
    let bit_lut_sq: [F128; 16] = std::array::from_fn(|idx| bit_lut[idx].square());

    let e10 = F128x8::splat(s_e10);
    let e01 = F128x8::splat(s_e01);
    let e11 = F128x8::splat(s_e11);
    let eq_low = eq_table(&tau_hi3[..ZC_EQ_LOW]);
    let eq_high = eq_table(&tau_hi3[ZC_EQ_LOW..]);
    let ch = FOLD_CHUNK.min(quarter);

    let run_chunk = |k: usize| -> [F128; 2] {
        let p = &p;
        let mut task_sum = [F128::ZERO; 2];
        for sub_base in (k * ch..(k + 1) * ch).step_by(BLOCK_OUT) {
            let mut acc_vec = [zero8(), zero8()];
            let mut acc_sc = [F128::ZERO; 2];
            let mut r2_bit_bin = [F128::ZERO; 16];
            let first_page_abs = sub_base / OUT_PER_PAGE;

            for p_local in 0..PAGES_PER_BLOCK {
                let p_abs = first_page_abs + p_local;
                let copy = p_abs / NUM_PAGES;
                let page_idx = p_abs % NUM_PAGES;
                let o = sub_base + p_local * OUT_PER_PAGE;
                let eq_pair_off = p_local * PAIRS_PER_PAGE;
                let slot = plan.page_slot[page_idx] as usize;

                // SAFETY: `o .. o + 64` lies strictly inside this task's owned range of `ao`, `bo`, `co`.
                let dst_a = unsafe { std::slice::from_raw_parts_mut(p[0].at(o), OUT_PER_PAGE) };
                let dst_b = unsafe { std::slice::from_raw_parts_mut(p[1].at(o), OUT_PER_PAGE) };
                let dst_c = unsafe { std::slice::from_raw_parts_mut(p[2].at(o), OUT_PER_PAGE) };

                match plan.pages[page_idx] {
                    PageKind::Empty => {
                        zero_f128_inline(dst_a);
                        zero_f128_inline(dst_b);
                        zero_f128_inline(dst_c);
                    }
                    PageKind::PureBit { .. } => {
                        let bits = &paged.bit_bytes[copy * plan.n_bit_pages + slot];
                        for (j, &byte) in bits.iter().enumerate() {
                            let lo = (byte & 0xF) as usize;
                            let hi = (byte >> 4) as usize;
                            let v0 = bit_lut[lo];
                            let v1 = bit_lut[hi];
                            let idx = 2 * j;
                            dst_a[idx] = v0;
                            dst_a[idx + 1] = v1;
                            dst_b[idx] = v0;
                            dst_b[idx + 1] = v1;
                            dst_c[idx] = v0;
                            dst_c[idx + 1] = v1;
                            // Char-2 vanishing cross term:
                            // `a0 == b0 == c0`, `a1 == b1 == c1` =>
                            // `(a0+a1)*b0 + a0*(b0+b1) + c0 + c1 = a0 + a1 = bit_lut[lo ^ hi]`,
                            // `(a0+a1)*(b0+b1) = (a0 + a1)^2 = bit_lut_sq[lo ^ hi]`.
                            let d = lo ^ hi;
                            if d != 0 {
                                r2_bit_bin[d] += eq_low[eq_pair_off + j];
                            }
                        }
                    }
                    PageKind::LinearK => {
                        zero_f128_inline(dst_a);
                        zero_f128_inline(dst_b);
                        let src_c = &paged.lin_k[(copy * plan.n_link_pages + slot) * PAGE_ROWS..][..PAGE_ROWS];
                        if PACKED {
                            for m in (0..OUT_PER_PAGE).step_by(16) {
                                let f0 = quad_fold8_k(src_c, m, e10, e01, e11);
                                let f1 = quad_fold8_k(src_c, m + 8, e10, e01, e11);
                                unsafe {
                                    dst_c.as_mut_ptr().add(m).cast::<[F128; 8]>().write(f0.to_array());
                                    dst_c.as_mut_ptr().add(m + 8).cast::<[F128; 8]>().write(f1.to_array());
                                }
                                let (x0, x1) = F128x8::even_odd(f0, f1);
                                let e = load8(&eq_low, eq_pair_off + m / 2);
                                acc_vec[0] ^= e.mul_unreduced(x0 + x1);
                            }
                        } else {
                            for j in 0..PAIRS_PER_PAGE {
                                let fold1 = |q: usize| {
                                    let (z00, z10, z01, z11) =
                                        (src_c[4 * q], src_c[4 * q + 1], src_c[4 * q + 2], src_c[4 * q + 3]);
                                    F128::from(z00)
                                        + s_e10.mul_base(z00 + z10)
                                        + s_e01.mul_base(z00 + z01)
                                        + s_e11.mul_base(z00 + z11)
                                };
                                let x0 = fold1(2 * j);
                                let x1 = fold1(2 * j + 1);
                                dst_c[2 * j] = x0;
                                dst_c[2 * j + 1] = x1;
                                acc_sc[0] += eq_low[eq_pair_off + j] * (x0 + x1);
                            }
                        }
                    }
                    PageKind::LinearE => {
                        zero_f128_inline(dst_a);
                        zero_f128_inline(dst_b);
                        let src_c = &paged.lin_e[(copy * plan.n_line_pages + slot) * PAGE_ROWS..][..PAGE_ROWS];
                        if PACKED {
                            for m in (0..OUT_PER_PAGE).step_by(16) {
                                let f0 = quad_fold8_e(src_c, m, e10, e01, e11);
                                let f1 = quad_fold8_e(src_c, m + 8, e10, e01, e11);
                                unsafe {
                                    dst_c.as_mut_ptr().add(m).cast::<[F128; 8]>().write(f0.to_array());
                                    dst_c.as_mut_ptr().add(m + 8).cast::<[F128; 8]>().write(f1.to_array());
                                }
                                let (x0, x1) = F128x8::even_odd(f0, f1);
                                let e = load8(&eq_low, eq_pair_off + m / 2);
                                acc_vec[0] ^= e.mul_unreduced(x0 + x1);
                            }
                        } else {
                            for j in 0..PAIRS_PER_PAGE {
                                let fold1 = |q: usize| {
                                    let (x00, x10, x01, x11) =
                                        (src_c[4 * q], src_c[4 * q + 1], src_c[4 * q + 2], src_c[4 * q + 3]);
                                    x00 + s_e10 * (x00 + x10) + s_e01 * (x00 + x01) + s_e11 * (x00 + x11)
                                };
                                let x0 = fold1(2 * j);
                                let x1 = fold1(2 * j + 1);
                                dst_c[2 * j] = x0;
                                dst_c[2 * j + 1] = x1;
                                acc_sc[0] += eq_low[eq_pair_off + j] * (x0 + x1);
                            }
                        }
                    }
                    PageKind::BaseK => {
                        let page = &paged.base_k[(copy * plan.n_basek_pages + slot) * (3 * PAGE_ROWS)..][..3 * PAGE_ROWS];
                        let (sa, rest) = page.split_at(PAGE_ROWS);
                        let (sb, sc) = rest.split_at(PAGE_ROWS);
                        if PACKED {
                            for m in (0..OUT_PER_PAGE).step_by(16) {
                                let fa0 = quad_fold8_k(sa, m, e10, e01, e11);
                                let fa1 = quad_fold8_k(sa, m + 8, e10, e01, e11);
                                let fb0 = quad_fold8_k(sb, m, e10, e01, e11);
                                let fb1 = quad_fold8_k(sb, m + 8, e10, e01, e11);
                                let fc0 = quad_fold8_k(sc, m, e10, e01, e11);
                                let fc1 = quad_fold8_k(sc, m + 8, e10, e01, e11);
                                unsafe {
                                    dst_a.as_mut_ptr().add(m).cast::<[F128; 8]>().write(fa0.to_array());
                                    dst_a.as_mut_ptr().add(m + 8).cast::<[F128; 8]>().write(fa1.to_array());
                                    dst_b.as_mut_ptr().add(m).cast::<[F128; 8]>().write(fb0.to_array());
                                    dst_b.as_mut_ptr().add(m + 8).cast::<[F128; 8]>().write(fb1.to_array());
                                    dst_c.as_mut_ptr().add(m).cast::<[F128; 8]>().write(fc0.to_array());
                                    dst_c.as_mut_ptr().add(m + 8).cast::<[F128; 8]>().write(fc1.to_array());
                                }
                                let (a0, a1) = F128x8::even_odd(fa0, fa1);
                                let (b0, b1) = F128x8::even_odd(fb0, fb1);
                                let (x0, x1) = F128x8::even_odd(fc0, fc1);
                                let (da, db) = (a0 + a1, b0 + b1);
                                let e = load8(&eq_low, eq_pair_off + m / 2);
                                let cross = (da.mul_unreduced(b0) ^ a0.mul_unreduced(db)).reduce_lanes();
                                acc_vec[0] ^= e.mul_unreduced(cross + x0 + x1);
                                acc_vec[1] ^= e.mul_unreduced(da * db);
                            }
                        } else {
                            let fold1 = |src: &[F64], q: usize| {
                                let (z00, z10, z01, z11) =
                                    (src[4 * q], src[4 * q + 1], src[4 * q + 2], src[4 * q + 3]);
                                F128::from(z00)
                                    + s_e10.mul_base(z00 + z10)
                                    + s_e01.mul_base(z00 + z01)
                                    + s_e11.mul_base(z00 + z11)
                            };
                            for j in 0..PAIRS_PER_PAGE {
                                let (a0, a1) = (fold1(sa, 2 * j), fold1(sa, 2 * j + 1));
                                let (b0, b1) = (fold1(sb, 2 * j), fold1(sb, 2 * j + 1));
                                let (x0, x1) = (fold1(sc, 2 * j), fold1(sc, 2 * j + 1));
                                dst_a[2 * j] = a0; dst_a[2 * j + 1] = a1;
                                dst_b[2 * j] = b0; dst_b[2 * j + 1] = b1;
                                dst_c[2 * j] = x0; dst_c[2 * j + 1] = x1;
                                let (da, db) = (a0 + a1, b0 + b1);
                                let e = eq_low[eq_pair_off + j];
                                acc_sc[0] += e * (da * b0 + a0 * db + x0 + x1);
                                acc_sc[1] += e * (da * db);
                            }
                        }
                    }
                    PageKind::FullE => {
                        let page = &paged.full_e[(copy * plan.n_fulle_pages + slot) * (3 * PAGE_ROWS)..][..3 * PAGE_ROWS];
                        let (sa, rest) = page.split_at(PAGE_ROWS);
                        let (sb, sc) = rest.split_at(PAGE_ROWS);
                        if PACKED {
                            for m in (0..OUT_PER_PAGE).step_by(16) {
                                let fa0 = quad_fold8_e(sa, m, e10, e01, e11);
                                let fa1 = quad_fold8_e(sa, m + 8, e10, e01, e11);
                                let fb0 = quad_fold8_e(sb, m, e10, e01, e11);
                                let fb1 = quad_fold8_e(sb, m + 8, e10, e01, e11);
                                let fc0 = quad_fold8_e(sc, m, e10, e01, e11);
                                let fc1 = quad_fold8_e(sc, m + 8, e10, e01, e11);
                                unsafe {
                                    dst_a.as_mut_ptr().add(m).cast::<[F128; 8]>().write(fa0.to_array());
                                    dst_a.as_mut_ptr().add(m + 8).cast::<[F128; 8]>().write(fa1.to_array());
                                    dst_b.as_mut_ptr().add(m).cast::<[F128; 8]>().write(fb0.to_array());
                                    dst_b.as_mut_ptr().add(m + 8).cast::<[F128; 8]>().write(fb1.to_array());
                                    dst_c.as_mut_ptr().add(m).cast::<[F128; 8]>().write(fc0.to_array());
                                    dst_c.as_mut_ptr().add(m + 8).cast::<[F128; 8]>().write(fc1.to_array());
                                }
                                let (a0, a1) = F128x8::even_odd(fa0, fa1);
                                let (b0, b1) = F128x8::even_odd(fb0, fb1);
                                let (x0, x1) = F128x8::even_odd(fc0, fc1);
                                let (da, db) = (a0 + a1, b0 + b1);
                                let e = load8(&eq_low, eq_pair_off + m / 2);
                                let cross = (da.mul_unreduced(b0) ^ a0.mul_unreduced(db)).reduce_lanes();
                                acc_vec[0] ^= e.mul_unreduced(cross + x0 + x1);
                                acc_vec[1] ^= e.mul_unreduced(da * db);
                            }
                        } else {
                            let fold1 = |src: &[F128], q: usize| {
                                let (x00, x10, x01, x11) =
                                    (src[4 * q], src[4 * q + 1], src[4 * q + 2], src[4 * q + 3]);
                                x00 + s_e10 * (x00 + x10) + s_e01 * (x00 + x01) + s_e11 * (x00 + x11)
                            };
                            for j in 0..PAIRS_PER_PAGE {
                                let (a0, a1) = (fold1(sa, 2 * j), fold1(sa, 2 * j + 1));
                                let (b0, b1) = (fold1(sb, 2 * j), fold1(sb, 2 * j + 1));
                                let (x0, x1) = (fold1(sc, 2 * j), fold1(sc, 2 * j + 1));
                                dst_a[2 * j] = a0; dst_a[2 * j + 1] = a1;
                                dst_b[2 * j] = b0; dst_b[2 * j + 1] = b1;
                                dst_c[2 * j] = x0; dst_c[2 * j + 1] = x1;
                                let (da, db) = (a0 + a1, b0 + b1);
                                let e = eq_low[eq_pair_off + j];
                                acc_sc[0] += e * (da * b0 + a0 * db + x0 + x1);
                                acc_sc[1] += e * (da * db);
                            }
                        }
                    }
                }
            }

            let mut bit_c1 = F128::ZERO;
            let mut bit_c2 = F128::ZERO;
            for d in 1..16usize {
                let e = r2_bit_bin[d];
                if !e.is_zero() {
                    bit_c1 += e * bit_lut[d];
                    bit_c2 += e * bit_lut_sq[d];
                }
            }
            let h = eq_high[sub_base >> (ZC_EQ_LOW + 1)];
            let (b0, b1) = if PACKED {
                (acc_vec[0].reduce() + bit_c1, acc_vec[1].reduce() + bit_c2)
            } else {
                (acc_sc[0] + bit_c1, acc_sc[1] + bit_c2)
            };
            task_sum[0] += h * b0;
            task_sum[1] += h * b1;
        }
        task_sum
    };

    let n_chunks = quarter / ch;
    if n_chunks == 1 {
        run_chunk(0)
    } else {
        parallel::map_reduce(n_chunks, || [F128::ZERO; 2], run_chunk, |x, y| [x[0] + y[0], x[1] + y[1]])
    }
}

/// Idea 050 5-scalar vanishing-square zerocheck prefix over 4-row quads `lo .. hi` (reads ONLY `a` and `b`).
#[inline(always)]
fn zc_quads(a: &[F128], b: &[F128], eq2: &[F128], lo: usize, hi: usize) -> [F128; 5] {
    let mut s = [F128::ZERO; 5];
    let mid = if PACKED { lo + (hi - lo) / 8 * 8 } else { lo };
    let mut acc = [zero8(); 5];
    for k in (lo..mid).step_by(8) {
        let [a00, a10, a01, a11] = quad8(a[4 * k..4 * k + 32].try_into().unwrap());
        let [b00, b10, b01, b11] = quad8(b[4 * k..4 * k + 32].try_into().unwrap());
        let (da0, db0) = (a00 + a10, b00 + b10);
        let (da1, db1) = (a01 + a11, b01 + b11);
        let (dla0, dlb0) = (a00 + a01, b00 + b01);
        let (dla1, dlb1) = (a10 + a11, b10 + b11);
        let (da11, db11) = (da0 + da1, db0 + db1);
        let e = load8(eq2, k);
        acc[0] ^= e.mul_unreduced(da0 * db0);
        acc[1] ^= e.mul_unreduced(da1 * db1);
        acc[2] ^= e.mul_unreduced(dla0 * dlb0);
        acc[3] ^= e.mul_unreduced(dla1 * dlb1);
        acc[4] ^= e.mul_unreduced(da11 * db11);
    }
    for (dst, a) in s.iter_mut().zip(acc) {
        *dst += a.reduce();
    }
    for k in mid..hi {
        let (a00, a10, a01, a11) = (a[4 * k], a[4 * k + 1], a[4 * k + 2], a[4 * k + 3]);
        let (b00, b10, b01, b11) = (b[4 * k], b[4 * k + 1], b[4 * k + 2], b[4 * k + 3]);
        let (da0, db0) = (a00 + a10, b00 + b10);
        let (da1, db1) = (a01 + a11, b01 + b11);
        let (dla0, dlb0) = (a00 + a01, b00 + b01);
        let (dla1, dlb1) = (a10 + a11, b10 + b11);
        let (da11, db11) = (da0 + da1, db0 + db1);
        let e = eq2[k];
        s[0] += e * (da0 * db0);
        s[1] += e * (da1 * db1);
        s[2] += e * (dla0 * dlb0);
        s[3] += e * (dla1 * dlb1);
        s[4] += e * (da11 * db11);
    }
    s
}

/// Idea 050: direct 4:1 fused fold of `a`, `b`, `c` by `(r0, r1)` into `quarter`-long buffers (`12 MiB` L3-resident)
/// fused with Round 2's `zc_sums` over `eq(tau_hi3, ·)`.
#[allow(clippy::too_many_arguments)]
fn fold4_zc_into(
    a: &[F128],
    b: &[F128],
    c: &[F128],
    ao: &mut [F128],
    bo: &mut [F128],
    co: &mut [F128],
    r0: F128,
    r1: F128,
    tau_hi3: &[F128],
) -> [F128; 2] {
    const ZC_EQ_LOW: usize = 10;
    let quarter = a.len() / 4;
    assert!(quarter % FUSE_MIN == 0 && ao.len() == quarter && bo.len() == quarter && co.len() == quarter);
    assert_eq!(1usize << tau_hi3.len(), quarter / 2);
    let p = [Shared(ao.as_mut_ptr()), Shared(bo.as_mut_ptr()), Shared(co.as_mut_ptr())];
    let e10 = F128x8::splat(r0 * (F128::ONE + r1));
    let e01 = F128x8::splat((F128::ONE + r0) * r1);
    let e11 = F128x8::splat(r0 * r1);
    if tau_hi3.len() < ZC_EQ_LOW {
        let eqt = eq_table(tau_hi3);
        let mut acc = [zero8(), zero8()];
        for o in (0..quarter).step_by(16) {
            let mut f = [[F128x8::splat(F128::ZERO); 2]; 3];
            for (v, (src, dst)) in [a, b, c].into_iter().zip(&p).enumerate() {
                f[v] = [quad_fold8_e(src, o, e10, e01, e11), quad_fold8_e(src, o + 8, e10, e01, e11)];
                unsafe {
                    dst.at(o).cast::<[F128; 8]>().write(f[v][0].to_array());
                    dst.at(o + 8).cast::<[F128; 8]>().write(f[v][1].to_array());
                }
            }
            let (a0, a1) = F128x8::even_odd(f[0][0], f[0][1]);
            let (b0, b1) = F128x8::even_odd(f[1][0], f[1][1]);
            let (x0, x1) = F128x8::even_odd(f[2][0], f[2][1]);
            let (da, db) = (a0 + a1, b0 + b1);
            let e = load8(&eqt, o / 2);
            let cross = (da.mul_unreduced(b0) ^ a0.mul_unreduced(db)).reduce_lanes();
            acc[0] ^= e.mul_unreduced(cross + x0 + x1);
            acc[1] ^= e.mul_unreduced(da * db);
        }
        return [acc[0].reduce(), acc[1].reduce()];
    }
    let eq_low = eq_table(&tau_hi3[..ZC_EQ_LOW]);
    let eq_high = eq_table(&tau_hi3[ZC_EQ_LOW..]);
    let block_out = 2usize << ZC_EQ_LOW;
    let ch = FOLD_CHUNK.min(quarter);
    let run_chunk = |k: usize| -> [F128; 2] {
        let p = &p;
        let mut task_sum = [F128::ZERO; 2];
        for sub_base in (k * ch..(k + 1) * ch).step_by(block_out) {
            let mut acc = [zero8(), zero8()];
            for o_local in (0..block_out).step_by(16) {
                let o = sub_base + o_local;
                let mut f = [[F128x8::splat(F128::ZERO); 2]; 3];
                for (v, (src, dst)) in [a, b, c].into_iter().zip(p).enumerate() {
                    f[v] = [quad_fold8_e(src, o, e10, e01, e11), quad_fold8_e(src, o + 8, e10, e01, e11)];
                    // SAFETY: outputs `o .. o + 16` lie in this task's range of the live `quarter`-long buffers.
                    unsafe {
                        dst.at(o).cast::<[F128; 8]>().write(f[v][0].to_array());
                        dst.at(o + 8).cast::<[F128; 8]>().write(f[v][1].to_array());
                    }
                }
                let (a0, a1) = F128x8::even_odd(f[0][0], f[0][1]);
                let (b0, b1) = F128x8::even_odd(f[1][0], f[1][1]);
                let (x0, x1) = F128x8::even_odd(f[2][0], f[2][1]);
                let (da, db) = (a0 + a1, b0 + b1);
                let e = load8(&eq_low, o_local / 2);
                let cross = (da.mul_unreduced(b0) ^ a0.mul_unreduced(db)).reduce_lanes();
                acc[0] ^= e.mul_unreduced(cross + x0 + x1);
                acc[1] ^= e.mul_unreduced(da * db);
            }
            let h = eq_high[sub_base >> (ZC_EQ_LOW + 1)];
            task_sum[0] += h * acc[0].reduce();
            task_sum[1] += h * acc[1].reduce();
        }
        task_sum
    };
    let n_chunks = quarter / ch;
    if n_chunks == 1 {
        run_chunk(0)
    } else {
        parallel::map_reduce(n_chunks, || [F128::ZERO; 2], run_chunk, |x, y| [x[0] + y[0], x[1] + y[1]])
    }
}

/// A zerocheck round's `[c₁, c₂]`: `Σ_j eqt_j·((a₀+a₁)b₀ + a₀(b₀+b₁) + c₀ + c₁)`, `Σ_j eqt_j·(a₀+a₁)(b₀+b₁)` over
/// the pairs `j`.
fn zc_sums(a: &[F128], b: &[F128], c: &[F128], eqt: &[F128]) -> [F128; 2] {
    psum(a.len() / 2, |lo, hi| zc_pairs(a, b, c, eqt, lo, hi))
}

/// [`zc_sums`] over the pairs `lo .. hi`, on the calling thread.
#[inline(always)]
fn zc_pairs(a: &[F128], b: &[F128], c: &[F128], eqt: &[F128], lo: usize, hi: usize) -> [F128; 2] {
    let mut s = [F128::ZERO; 2];
    // R6: eight pairs at a time in `F128x8`, the `eq` products summed unreduced (the same sums).
    let mid = if PACKED { lo + (hi - lo) / 8 * 8 } else { lo };
    let mut acc = [zero8(), zero8()];
    for j in (lo..mid).step_by(8) {
        let (a0, a1) = pair8(a[2 * j..2 * j + 16].try_into().unwrap());
        let (b0, b1) = pair8(b[2 * j..2 * j + 16].try_into().unwrap());
        let (x0, x1) = pair8(c[2 * j..2 * j + 16].try_into().unwrap());
        let (da, db) = (a0 + a1, b0 + b1);
        let e = load8(eqt, j);
        acc[0] ^= e.mul_unreduced(da * b0 + a0 * db + x0 + x1);
        acc[1] ^= e.mul_unreduced(da * db);
    }
    for (s, acc) in s.iter_mut().zip(acc) {
        *s += acc.reduce();
    }
    for j in mid..hi {
        let (a0, a1, b0, b1, x0, x1) = (a[2 * j], a[2 * j + 1], b[2 * j], b[2 * j + 1], c[2 * j], c[2 * j + 1]);
        let (da, db) = (a0 + a1, b0 + b1);
        let e = eqt[j];
        s[0] += e * (da * b0 + a0 * db + x0 + x1);
        s[1] += e * (da * db);
    }
    s
}

/// `zero-fused`: [`fold`] of `a`, `b`, `c` by `r` into caller-provided buffers, and [`zc_sums`] of the folded
/// vectors at `eq(tau_hi, ·)` using factored `(low, high)` L1 tables, in one pass.
#[allow(clippy::too_many_arguments)]
fn fold3_zc_into(
    a: &[F128],
    b: &[F128],
    c: &[F128],
    ao: &mut [F128],
    bo: &mut [F128],
    co: &mut [F128],
    r: F128,
    tau_hi: &[F128],
) -> [F128; 2] {
    const ZC_EQ_LOW: usize = 10;
    let half = a.len() / 2;
    assert!(half % FUSE_MIN == 0 && ao.len() == half && bo.len() == half && co.len() == half);
    assert_eq!(1usize << tau_hi.len(), half / 2);
    let p = [Shared(ao.as_mut_ptr()), Shared(bo.as_mut_ptr()), Shared(co.as_mut_ptr())];
    let rr = F128x8::splat(r);
    if tau_hi.len() < ZC_EQ_LOW {
        let eqt = eq_table(tau_hi);
        let mut acc = [zero8(), zero8()];
        for o in (0..half).step_by(16) {
            let mut f = [[F128x8::splat(F128::ZERO); 2]; 3];
            for (v, (src, dst)) in [a, b, c].into_iter().zip(&p).enumerate() {
                f[v] = [fold8_e(src, o, rr), fold8_e(src, o + 8, rr)];
                unsafe {
                    dst.at(o).cast::<[F128; 8]>().write(f[v][0].to_array());
                    dst.at(o + 8).cast::<[F128; 8]>().write(f[v][1].to_array());
                }
            }
            let (a0, a1) = F128x8::even_odd(f[0][0], f[0][1]);
            let (b0, b1) = F128x8::even_odd(f[1][0], f[1][1]);
            let (x0, x1) = F128x8::even_odd(f[2][0], f[2][1]);
            let (da, db) = (a0 + a1, b0 + b1);
            let e = load8(&eqt, o / 2);
            let cross = (da.mul_unreduced(b0) ^ a0.mul_unreduced(db)).reduce_lanes();
            acc[0] ^= e.mul_unreduced(cross + x0 + x1);
            acc[1] ^= e.mul_unreduced(da * db);
        }
        return [acc[0].reduce(), acc[1].reduce()];
    }
    let eq_low = eq_table(&tau_hi[..ZC_EQ_LOW]);
    let eq_high = eq_table(&tau_hi[ZC_EQ_LOW..]);
    let block_out = 2usize << ZC_EQ_LOW;
    let ch = FOLD_CHUNK.min(half);
    let run_chunk = |k: usize| -> [F128; 2] {
        let p = &p;
        let mut task_sum = [F128::ZERO; 2];
        for sub_base in (k * ch..(k + 1) * ch).step_by(block_out) {
            let mut acc = [zero8(), zero8()];
            for o_local in (0..block_out).step_by(16) {
                let o = sub_base + o_local;
                let mut f = [[F128x8::splat(F128::ZERO); 2]; 3];
                for (v, (src, dst)) in [a, b, c].into_iter().zip(p).enumerate() {
                    f[v] = [fold8_e(src, o, rr), fold8_e(src, o + 8, rr)];
                    // SAFETY: outputs `o .. o + 16` lie in this task's range of the live `half`-long buffers.
                    unsafe {
                        dst.at(o).cast::<[F128; 8]>().write(f[v][0].to_array());
                        dst.at(o + 8).cast::<[F128; 8]>().write(f[v][1].to_array());
                    }
                }
                let (a0, a1) = F128x8::even_odd(f[0][0], f[0][1]);
                let (b0, b1) = F128x8::even_odd(f[1][0], f[1][1]);
                let (x0, x1) = F128x8::even_odd(f[2][0], f[2][1]);
                let (da, db) = (a0 + a1, b0 + b1);
                let e = load8(&eq_low, o_local / 2);
                let cross = (da.mul_unreduced(b0) ^ a0.mul_unreduced(db)).reduce_lanes();
                acc[0] ^= e.mul_unreduced(cross + x0 + x1);
                acc[1] ^= e.mul_unreduced(da * db);
            }
            let h = eq_high[sub_base >> (ZC_EQ_LOW + 1)];
            task_sum[0] += h * acc[0].reduce();
            task_sum[1] += h * acc[1].reduce();
        }
        task_sum
    };
    let n_chunks = half / ch;
    if n_chunks == 1 {
        run_chunk(0)
    } else {
        parallel::map_reduce(n_chunks, || [F128::ZERO; 2], run_chunk, |x, y| [x[0] + y[0], x[1] + y[1]])
    }
}

/// Plain rounds of `Σ u(w)·s(w) = claim`, variables low first, message `c₀, c₂` (`c₁ = claim + c₂`), each with
/// `G(g)`; returns the point and `s̃(point)`.
#[allow(dead_code)]
fn product_sumcheck<S: Search>(tx: &mut Tx<S>, u: Vec<F128>, s: Vec<F128>, claim: F128, g: u32) -> (Vec<F128>, F128) {
    let (rs, _, s0) = product_sumcheck_in(tx, u, SVec::E(s), claim, g, None);
    (rs, s0)
}

/// `fused-sumcheck`: [`product_sumcheck`] with `s` a vector of base-field words (`F128::from` of each), read as they
/// are: no `F128` copy of it is written.
/// `first`: the first round's sums, if the caller has them (`wire-first` or Idea 050 `v = 2`).
fn product_sumcheck_base<S: Search>(
    tx: &mut Tx<S>,
    u: Vec<F128>,
    s: &[F64],
    claim: F128,
    g: u32,
    first: Option<WireFirst>,
) -> (Vec<F128>, F128) {
    let (rs, _, s0) = product_sumcheck_base_x(tx, u, s, claim, g, first, None);
    (rs, s0)
}

/// Like [`product_sumcheck_base`], also returning `ũ(r_y)` (used by Idea 068 algebraic `v_D` recovery).
#[inline(never)]
fn product_sumcheck_base_uv<S: Search>(
    tx: &mut Tx<S>,
    u: Vec<F128>,
    s: &[F64],
    claim: F128,
    g: u32,
    first: Option<WireFirst>,
) -> (Vec<F128>, F128, F128) {
    product_sumcheck_base_x(tx, u, s, claim, g, first, None)
}

/// L6/C12: [`product_sumcheck_base`] with an index side batched in ([`IndexTerm`]; `claim` includes its `ρ·S`).
fn product_sumcheck_base_x<S: Search>(
    tx: &mut Tx<S>,
    u: Vec<F128>,
    s: &[F64],
    claim: F128,
    g: u32,
    first: Option<WireFirst>,
    extra: Option<&mut IndexTerm>,
) -> (Vec<F128>, F128, F128) {
    let (rs, u0, s0, _) = product_sumcheck_base_stop(tx, u, s, claim, g, first, extra, 0);
    (rs, u0, s0)
}

/// [`product_sumcheck_base_x`] without its last `stop` rounds (the highest variables stay free); also returns the
/// claim after the last round run.
#[allow(clippy::too_many_arguments)]
fn product_sumcheck_base_stop<S: Search>(
    tx: &mut Tx<S>,
    u: Vec<F128>,
    s: &[F64],
    claim: F128,
    g: u32,
    first: Option<WireFirst>,
    extra: Option<&mut IndexTerm>,
    stop: usize,
) -> (Vec<F128>, F128, F128, F128) {
    let want_v2 = matches!(first, Some(WireFirst::V2(_))) || (first.is_none() && use_wiring_v2() && s.len() >= 4);
    if !PACKED && !want_v2 {
        // SAFETY: `fill` writes each element before any read.
        let mut z: Vec<F128> = unsafe { primitives::uninit_vec(s.len()) };
        parallel::fill(&mut z, |i| F128::from(s[i]));
        return product_sumcheck_in_stop(tx, u, SVec::E(z), claim, g, first, extra, stop);
    }
    product_sumcheck_in_stop(tx, u, SVec::B(s), claim, g, first, extra, stop)
}

/// L6/C12 (`fs6::params::B_HOTWIRE`): the Hotwire lookup's index side `ρ·Σ_j access(j)·M_γ(j)` (over `2^HOT_W`
/// entries) batched into a product sumcheck of more variables, low variables first: entry `j` is the word whose low
/// `HOT_W` bits are `j` and whose high bits are 0, so its term is `ρ·access·M_γ` in the first `HOT_W` rounds
/// (degree 2, as the wiring's) and `ρ·access(r_j)·M_γ(r_j)·Π(1 + y_h)` after (degree 1).
pub struct IndexTerm {
    pub rho: F128,
    /// `access`, `M_γ = M + pub` and `M` (the committed part, sent at `r_j`), folded as the rounds go.
    pub access: Vec<F128>,
    pub mgam: Vec<F128>,
    pub m: Vec<F128>,
    /// `Π_{h ≥ HOT_W, bound} (1 + r_h)`.
    pub sel: F128,
}

impl IndexTerm {
    /// The round's `[c₀, c₂]` of the index term (already scaled by `ρ`).
    fn sums(&self) -> [F128; 2] {
        if self.access.len() > 1 {
            let mut t = [F128::ZERO; 2];
            for j in 0..self.access.len() / 2 {
                let (a0, a1, m0, m1) = (self.access[2 * j], self.access[2 * j + 1], self.mgam[2 * j], self.mgam[2 * j + 1]);
                t[0] += a0 * m0;
                t[1] += (a0 + a1) * (m0 + m1);
            }
            [self.rho * t[0], self.rho * t[1]]
        } else {
            [self.rho * self.sel * self.access[0] * self.mgam[0], F128::ZERO]
        }
    }

    fn fold(&mut self, r: F128) {
        if self.access.len() > 1 {
            fold(&mut self.access, r);
            fold(&mut self.mgam, r);
            fold(&mut self.m, r);
        } else {
            self.sel *= F128::ONE + r;
        }
    }

    /// The term's value at the end (`ρ·sel·access(r_j)·M_γ(r_j)`).
    fn last(&self) -> F128 {
        self.rho * self.sel * self.access[0] * self.mgam[0]
    }
}

/// The second factor of a product sumcheck: extension elements, or base-field words before the first fold.
enum SVec<'a> {
    E(Vec<F128>),
    B(&'a [F64]),
}

/// `copies-sumcheck` (shape B's wiring): the rounds over `y` of [`product_sumcheck_base`] of `u = [wa·u₀ ‖ wb·u₀]`
/// and `s = [z_a ‖ z_b]` (`w = [wa, wb]`) without writing either: the rounds bind `y`'s low variables first, so each
/// half folds on its own (`u`'s halves stay `wa·u₀'`, `wb·u₀'`), and a round's sums are
/// `wa·Σ(u₀', z_a') + wb·Σ(u₀', z_b')` (exact in `E`: the same elements as the sums over the halves).
///
/// `t_y := t_x` (Lean `wireSumQ2`, `zComb`): the copy bit has no round. With `w = [1 + t_x, t_x]` these are the
/// rounds of `Σ_y u₀(y)·((1 + t_x)·z_a(y) + t_x·z_b(y))`: the sumcheck of the copies' words combined at `t_x`, the
/// same field elements as the first `log₂ |u₀|` rounds of the sumcheck with a copy round. Returns the challenges and
/// the end claim `ū·(wa·A + wb·B)`.
fn product_sumcheck_copies<S: Search>(
    tx: &mut Tx<S>,
    u0: Vec<F128>,
    za: &[F64],
    zb: &[F64],
    w: [F128; 2],
    claim: F128,
    g: u32,
    extra: Option<&mut IndexTerm>,
) -> (Vec<F128>, F128) {
    product_sumcheck_copies_with(tx, u0, za, zb, w, claim, g, extra, use_wiring_v2())
}

fn product_sumcheck_copies_with<S: Search>(
    tx: &mut Tx<S>,
    u0: Vec<F128>,
    za: &[F64],
    zb: &[F64],
    w: [F128; 2],
    mut claim: F128,
    g: u32,
    mut extra: Option<&mut IndexTerm>,
    use_v2: bool,
) -> (Vec<F128>, F128) {
    assert!(za.len() == u0.len() && zb.len() == u0.len() && u0.len().is_power_of_two());
    assert!(extra.is_none(), "the index side's last factor needs the copy round");
    if !PACKED {
        let n = u0.len();
        let u: Vec<F128> = parallel::map_collect(2 * n, |i| if i < n { w[0] * u0[i] } else { w[1] * u0[i - n] });
        drop(u0);
        let z: Vec<F64> = parallel::map_collect(2 * n, |i| if i < n { za[i] } else { zb[i - n] });
        let first = if use_v2 && 2 * n >= 4 {
            Some(WireFirst::V2(sums_base_v2(&u, &z)))
        } else {
            Some(WireFirst::V1(sums_base(&u, &z)))
        };
        // all but the copy round of the doubled vectors
        let (rs, _, _, fin) = product_sumcheck_base_stop(tx, u, &z, claim, g, first, extra, 1);
        return (rs, fin);
    }
    let n = u0.len().trailing_zeros() as usize;
    let mut len = u0.len();
    let mut u = u0;
    let mut u_buf: Vec<F128> = Vec::new();
    let (mut sa, mut sb): (Vec<F128>, Vec<F128>) = (Vec::new(), Vec::new());
    let (mut sa_buf, mut sb_buf): (Vec<F128>, Vec<F128>) = (Vec::new(), Vec::new());
    let mut base = Some((za, zb));
    let mut rs = Vec::with_capacity(n + 1);
    let mut round = |tx: &mut Tx<S>, c0: F128, c2: F128, claim: &mut F128, extra: &mut Option<&mut IndexTerm>| {
        // L6/C12: the index side's part of the round
        let (c0, c2) = match extra.as_deref() {
            Some(x) => {
                let [x0, x2] = x.sums();
                (c0 + x0, c2 + x2)
            }
            None => (c0, c2),
        };
        let c1 = *claim + c2;
        debug_assert_eq!(c0 + (c0 + c1 + c2), *claim, "copies sumcheck round");
        tx.send(c0);
        tx.send(c2);
        let r = tx.ground(g);
        *claim = poly_eval(&[c0, c1, c2], r);
        rs.push(r);
        if let Some(x) = extra.as_deref_mut() {
            x.fold(r);
        }
        r
    };
    let (start_round, mut sums) = if use_v2 && n >= 2 {
        let sa8 = sums_base_v2(&u, za);
        let sb8 = sums_base_v2(&u, zb);
        let s8: [F128; 8] = std::array::from_fn(|j| w[0] * sa8[j] + w[1] * sb8[j]);
        let [p00, p10, p01, d0, d1, v0, v1, ww] = s8;
        let r0 = round(tx, p00 + p01, d0 + d1, &mut claim, &mut extra);
        let s0 = r0 * r0 + r0;
        let onemr0 = F128::ONE + r0;
        let r1 = round(
            tx,
            onemr0 * p00 + r0 * p10 + s0 * d0,
            onemr0 * v0 + r0 * v1 + s0 * ww,
            &mut claim,
            &mut extra,
        );
        let quarter = len / 4;
        let (za_s, zb_s) = base.take().unwrap();
        let next_sums = if 2 < n && quarter % FUSE_MIN == 0 {
            // SAFETY: `fold4_sum3_into` writes `..quarter` before any read.
            u_buf = unsafe { primitives::uninit_vec(quarter) };
            sa_buf = unsafe { primitives::uninit_vec(quarter) };
            sb_buf = unsafe { primitives::uninit_vec(quarter) };
            let next = fold4_sum3_into(
                &u[..len],
                za_s,
                zb_s,
                &mut u_buf[..quarter],
                &mut sa_buf[..quarter],
                &mut sb_buf[..quarter],
                r0,
                r1,
            );
            std::mem::swap(&mut u, &mut u_buf);
            std::mem::swap(&mut sa, &mut sa_buf);
            std::mem::swap(&mut sb, &mut sb_buf);
            len = quarter;
            next
        } else {
            let e10 = r0 * (F128::ONE + r1);
            let e01 = (F128::ONE + r0) * r1;
            let e11 = r0 * r1;
            u = parallel::map_collect(quarter, |k| {
                let (u00, u10, u01, u11) = (u[4 * k], u[4 * k + 1], u[4 * k + 2], u[4 * k + 3]);
                u00 + e10 * (u00 + u10) + e01 * (u00 + u01) + e11 * (u00 + u11)
            });
            let fold4_k = |zs: &[F64]| -> Vec<F128> {
                parallel::map_collect(quarter, |k| {
                    let (z00, z10, z01, z11) = (zs[4 * k], zs[4 * k + 1], zs[4 * k + 2], zs[4 * k + 3]);
                    F128::from(z00)
                        + e10.mul_base(z00 + z10)
                        + e01.mul_base(z00 + z01)
                        + e11.mul_base(z00 + z11)
                })
            };
            sa = fold4_k(za_s);
            sb = fold4_k(zb_s);
            len = quarter;
            if 2 < n {
                [sums_ext(&u, &sa), sums_ext(&u, &sb)]
            } else {
                [[F128::ZERO; 2]; 2]
            }
        };
        (2usize, next_sums)
    } else {
        (0usize, [sums_base(&u, za), sums_base(&u, zb)])
    };
    for i in start_round..n {
        let c0 = w[0] * sums[0][0] + w[1] * sums[1][0];
        let c2 = w[0] * sums[0][1] + w[1] * sums[1][1];
        let r = round(tx, c0, c2, &mut claim, &mut extra);
        let half = len / 2;
        if half % FUSE_MIN == 0 {
            if u_buf.len() < half {
                // SAFETY: `fold3_sum_into` writes `..half` before any read.
                u_buf = unsafe { primitives::uninit_vec(half) };
            }
            if sa_buf.len() < half {
                sa_buf = unsafe { primitives::uninit_vec(half) };
                sb_buf = unsafe { primitives::uninit_vec(half) };
            }
            let (ab, bb) = match base.take() {
                Some((a, b)) => (Words::B(a), Words::B(b)),
                None => (Words::E(&sa[..len]), Words::E(&sb[..len])),
            };
            sums = fold3_sum_into(&u[..len], &ab, &bb, &mut u_buf[..half], &mut sa_buf[..half], &mut sb_buf[..half], r);
            std::mem::swap(&mut u, &mut u_buf);
            std::mem::swap(&mut sa, &mut sa_buf);
            std::mem::swap(&mut sb, &mut sb_buf);
            len = half;
        } else {
            u.truncate(len);
            if base.is_none() {
                sa.truncate(len);
                sb.truncate(len);
            }
            for (sv, z) in [(&mut sa, base.map(|b| b.0)), (&mut sb, base.map(|b| b.1))] {
                match z {
                    Some(z) => *sv = (0..half).map(|j| F128::from(z[2 * j]) + r.mul_base(z[2 * j] + z[2 * j + 1])).collect(),
                    None => fold(sv, r),
                }
            }
            base = None;
            fold(&mut u, r);
            len = half;
            if i + 1 < n {
                sums = [sums_ext(&u, &sa), sums_ext(&u, &sb)];
            }
        }
    }
    // no copy round: what is left is `[wa·ū, wb·ū]` against `[A, B]`
    debug_assert_eq!(claim, u[0] * (w[0] * sa[0] + w[1] * sb[0]), "copies sumcheck end");
    (rs, claim)
}

/// `copies-sumcheck`: [`fold2_sum_into`] of `u` against two vectors at once (`u` folded once), into caller buffers.
fn fold3_sum_into(
    u: &[F128],
    a: &Words<'_>,
    b: &Words<'_>,
    uo: &mut [F128],
    ao: &mut [F128],
    bo: &mut [F128],
    r: F128,
) -> [[F128; 2]; 2] {
    let half = u.len() / 2;
    assert!(half % FUSE_MIN == 0 && uo.len() == half && ao.len() == half && bo.len() == half);
    let (pu, pa, pb) = (Shared(uo.as_mut_ptr()), Shared(ao.as_mut_ptr()), Shared(bo.as_mut_ptr()));
    let rr = F128x8::splat(r);
    let ch = FOLD_CHUNK.min(half);
    let run_chunk = |c: usize| -> [[F128; 2]; 2] {
        let mut acc = [[zero8(), zero8()], [zero8(), zero8()]];
        for k in (c * ch..(c + 1) * ch).step_by(16) {
            let (u1, u2) = (fold8_e(u, k, rr), fold8_e(u, k + 8, rr));
            let (ue, uod) = F128x8::even_odd(u1, u2);
            // SAFETY: outputs `k .. k + 16` lie in this task's range of the live `half`-long buffers.
            unsafe {
                pu.at(k).cast::<[F128; 8]>().write(u1.to_array());
                pu.at(k + 8).cast::<[F128; 8]>().write(u2.to_array());
            }
            for (s, (p, acc)) in [a, b].into_iter().zip([&pa, &pb].into_iter().zip(acc.iter_mut())) {
                let (s1, s2) = (s.fold8(k, rr), s.fold8(k + 8, rr));
                unsafe {
                    p.at(k).cast::<[F128; 8]>().write(s1.to_array());
                    p.at(k + 8).cast::<[F128; 8]>().write(s2.to_array());
                }
                let (se, so) = F128x8::even_odd(s1, s2);
                acc[0] ^= ue.mul_unreduced(se);
                acc[1] ^= (ue + uod).mul_unreduced(se + so);
            }
        }
        acc.map(|a| [a[0].reduce(), a[1].reduce()])
    };
    let n_chunks = half / ch;
    if n_chunks == 1 {
        run_chunk(0)
    } else {
        parallel::map_reduce(
            n_chunks,
            || [[F128::ZERO; 2]; 2],
            run_chunk,
            |x, y| [[x[0][0] + y[0][0], x[0][1] + y[0][1]], [x[1][0] + y[1][0], x[1][1] + y[1][1]]],
        )
    }
}

/// `fused-sumcheck`: after a round's challenge, one pass folds `u` and `s` ([`fold`]'s `v[2j] + r·(v[2j] + v[2j+1])`)
/// and sums the next round's `c₀ = Σ u₀s₀`, `c₂ = Σ (u₀+u₁)(s₀+s₁)` over the folded values (exact in `E`: the same
/// elements as folding, then summing). Rounds whose folded vectors are short use the separate passes.
fn product_sumcheck_in<S: Search>(
    tx: &mut Tx<S>,
    u: Vec<F128>,
    s: SVec<'_>,
    claim: F128,
    g: u32,
    first: Option<WireFirst>,
) -> (Vec<F128>, F128, F128) {
    product_sumcheck_in_x(tx, u, s, claim, g, first, None)
}

/// L6/C12: [`product_sumcheck_in`] with an index side batched in ([`IndexTerm`]).
fn product_sumcheck_in_x<S: Search>(
    tx: &mut Tx<S>,
    u: Vec<F128>,
    s: SVec<'_>,
    claim: F128,
    g: u32,
    first: Option<WireFirst>,
    extra: Option<&mut IndexTerm>,
) -> (Vec<F128>, F128, F128) {
    let (rs, u0, s0, _) = product_sumcheck_in_stop(tx, u, s, claim, g, first, extra, 0);
    (rs, u0, s0)
}

/// [`product_sumcheck_in_x`] without its last `stop` rounds: the rounds bind the low variables first, so the
/// messages of the rounds run are the full sumcheck's, and `2^stop` entries of `u` and `s` are left. Returns the
/// point, the first entries left and the claim after the last round run (`Σ` of the products left).
#[allow(clippy::too_many_arguments)]
fn product_sumcheck_in_stop<S: Search>(
    tx: &mut Tx<S>,
    mut u: Vec<F128>,
    s: SVec<'_>,
    mut claim: F128,
    g: u32,
    first: Option<WireFirst>,
    mut extra: Option<&mut IndexTerm>,
    stop: usize,
) -> (Vec<F128>, F128, F128, F128) {
    let n = u.len().trailing_zeros() as usize;
    assert!(stop <= n && (stop == 0 || extra.is_none()), "an index side needs every round");
    let last = n - stop;
    let mut len = u.len();
    let (mut s, mut base) = match s {
        SVec::E(v) => (v, None),
        SVec::B(z) => (Vec::new(), Some(z)),
    };
    let (mut u_buf, mut s_buf): (Vec<F128>, Vec<F128>) = (Vec::new(), Vec::new());
    assert_eq!(len, base.map_or(s.len(), |z| z.len()));
    let mut rs = Vec::with_capacity(n);
    let run_v2 = last >= 2
        && base.is_some()
        && (matches!(first, Some(WireFirst::V2(_))) || (first.is_none() && use_wiring_v2()));
    let (start_round, mut sums) = if run_v2 {
        let z = base.take().unwrap();
        let [p00, p10, p01, d0, d1, v0, v1, w] = match first {
            Some(WireFirst::V2(s8)) => s8,
            _ => sums_base_v2(&u, z),
        };
        // Idea 050 Round 0 (0 DRAM reads)
        let (mut c0_0, mut c2_0) = (p00 + p01, d0 + d1);
        if let Some(x) = extra.as_deref() {
            let [x0, x2] = x.sums();
            c0_0 += x0;
            c2_0 += x2;
        }
        let c1_0 = claim + c2_0;
        debug_assert_eq!(c0_0 + (c0_0 + c1_0 + c2_0), claim, "product sumcheck v2 round 0");
        tx.send(c0_0);
        tx.send(c2_0);
        let r0 = tx.ground(g);
        claim = poly_eval(&[c0_0, c1_0, c2_0], r0);
        rs.push(r0);
        if let Some(x) = extra.as_deref_mut() {
            x.fold(r0);
        }

        // Idea 050 Round 1 (0 DRAM reads, base-field lifted algebraically)
        let s0 = r0 * r0 + r0;
        let onemr0 = F128::ONE + r0;
        let (mut c0_1, mut c2_1) = (
            onemr0 * p00 + r0 * p10 + s0 * d0,
            onemr0 * v0 + r0 * v1 + s0 * w,
        );
        if let Some(x) = extra.as_deref() {
            let [x0, x2] = x.sums();
            c0_1 += x0;
            c2_1 += x2;
        }
        let c1_1 = claim + c2_1;
        debug_assert_eq!(c0_1 + (c0_1 + c1_1 + c2_1), claim, "product sumcheck v2 round 1");
        tx.send(c0_1);
        tx.send(c2_1);
        let r1 = tx.ground(g);
        claim = poly_eval(&[c0_1, c1_1, c2_1], r1);
        rs.push(r1);
        if let Some(x) = extra.as_deref_mut() {
            x.fold(r1);
        }

        // Direct 4:1 base-field fold into `quarter`-long L3-resident buffers
        let quarter = len / 4;
        let next_sums = if PACKED && 2 < n && quarter % FUSE_MIN == 0 {
            // SAFETY: `fold4_sum_into` writes `..quarter` before any read.
            u_buf = unsafe { primitives::uninit_vec(quarter) };
            s_buf = unsafe { primitives::uninit_vec(quarter) };
            let next = fold4_sum_into(&u[..len], z, &mut u_buf[..quarter], &mut s_buf[..quarter], r0, r1);
            std::mem::swap(&mut u, &mut u_buf);
            std::mem::swap(&mut s, &mut s_buf);
            len = quarter;
            next
        } else {
            let e10 = r0 * (F128::ONE + r1);
            let e01 = (F128::ONE + r0) * r1;
            let e11 = r0 * r1;
            u = parallel::map_collect(quarter, |k| {
                let (u00, u10, u01, u11) = (u[4 * k], u[4 * k + 1], u[4 * k + 2], u[4 * k + 3]);
                u00 + e10 * (u00 + u10) + e01 * (u00 + u01) + e11 * (u00 + u11)
            });
            s = parallel::map_collect(quarter, |k| {
                let (z00, z10, z01, z11) = (z[4 * k], z[4 * k + 1], z[4 * k + 2], z[4 * k + 3]);
                F128::from(z00)
                    + e10.mul_base(z00 + z10)
                    + e01.mul_base(z00 + z01)
                    + e11.mul_base(z00 + z11)
            });
            len = quarter;
            if 2 < n {
                sums_ext(&u, &s)
            } else {
                [F128::ZERO; 2]
            }
        };
        (2usize, next_sums)
    } else {
        let initial = match (first, base) {
            (Some(WireFirst::V1(f)), _) => f,
            (Some(WireFirst::V2([p00, _, p01, d0, d1, ..])), _) => [p00 + p01, d0 + d1],
            (None, Some(z)) => sums_base(&u, z),
            (None, None) => sums_ext(&u, &s),
        };
        (0usize, initial)
    };
    for i in start_round..last {
        let [mut c0, mut c2] = sums;
        // L6/C12: the index side's part of the round
        if let Some(x) = extra.as_deref() {
            let [x0, x2] = x.sums();
            c0 += x0;
            c2 += x2;
        }
        let c1 = claim + c2;
        debug_assert_eq!(c0 + (c0 + c1 + c2), claim, "product sumcheck round {i}");
        tx.send(c0);
        tx.send(c2);
        let r = tx.ground(g);
        claim = poly_eval(&[c0, c1, c2], r);
        rs.push(r);
        if let Some(x) = extra.as_deref_mut() {
            x.fold(r);
        }
        let half = len / 2;
        if PACKED && i + 1 < n && half % FUSE_MIN == 0 {
            if u_buf.len() < half {
                // SAFETY: `fold2_sum_into` writes `..half` before any read.
                u_buf = unsafe { primitives::uninit_vec(half) };
            }
            if s_buf.len() < half {
                s_buf = unsafe { primitives::uninit_vec(half) };
            }
            sums = match base.take() {
                Some(z) => fold2_sum_into(&u[..len], &Words::B(z), &mut u_buf[..half], &mut s_buf[..half], r),
                None => fold2_sum_into(&u[..len], &Words::E(&s[..len]), &mut u_buf[..half], &mut s_buf[..half], r),
            };
            std::mem::swap(&mut u, &mut u_buf);
            std::mem::swap(&mut s, &mut s_buf);
            len = half;
        } else {
            u.truncate(len);
            if base.is_none() {
                s.truncate(len);
            }
            if let Some(z) = base.take() {
                s = parallel::map_collect(half, |j| F128::from(z[2 * j]) + r.mul_base(z[2 * j] + z[2 * j + 1]));
            } else {
                fold(&mut s, r);
            }
            fold(&mut u, r);
            len = half;
            if i + 1 < last {
                sums = sums_ext(&u, &s);
            }
        }
    }
    debug_assert_eq!(
        claim,
        (0..1 << stop).fold(F128::ZERO, |a, k| a + u[k] * s[k]) + extra.as_deref().map_or(F128::ZERO, IndexTerm::last)
    );
    (rs, u[0], s[0], claim)
}

/// Outputs a fused pass needs a multiple of (sixteen per step, a whole number of steps per task).
const FUSE_MIN: usize = 16;

/// Round sums `[Σ u₀s₀, Σ (u₀+u₁)(s₀+s₁)]` over the pairs of `u`, `s`.
fn sums_ext(u: &[F128], s: &[F128]) -> [F128; 2] {
    psum(u.len() / 2, |lo, hi| {
        let mut t = [F128::ZERO; 2];
        // R6: eight pairs at a time in `F128x8`, summed unreduced (the same sums).
        let mid = if PACKED { lo + (hi - lo) / 8 * 8 } else { lo };
        let mut acc = [zero8(), zero8()];
        for j in (lo..mid).step_by(8) {
            let (u0, u1) = pair8(u[2 * j..2 * j + 16].try_into().unwrap());
            let (s0, s1) = pair8(s[2 * j..2 * j + 16].try_into().unwrap());
            acc[0] ^= u0.mul_unreduced(s0);
            acc[1] ^= (u0 + u1).mul_unreduced(s0 + s1);
        }
        for (t, acc) in t.iter_mut().zip(acc) {
            *t += acc.reduce();
        }
        for j in mid..hi {
            let (u0, u1, s0, s1) = (u[2 * j], u[2 * j + 1], s[2 * j], s[2 * j + 1]);
            t[0] += u0 * s0;
            t[1] += (u0 + u1) * (s0 + s1);
        }
        t
    })
}

/// [`sums_ext`] with `s` base-field words (`PACKED` only).
fn sums_base(u: &[F128], s: &[F64]) -> [F128; 2] {
    psum(u.len() / 2, |lo, hi| sums_base_pairs(u, s, lo, hi))
}

/// [`sums_base`] over the pairs `lo .. hi`, on the calling thread (4-CLMUL mixed products).
#[inline(always)]
fn sums_base_pairs(u: &[F128], s: &[F64], lo: usize, hi: usize) -> [F128; 2] {
    let mut t = [F128::ZERO; 2];
    let mid = if PACKED { lo + (hi - lo) / 8 * 8 } else { lo };
    let mut acc = [zero8(), zero8()];
    for j in (lo..mid).step_by(8) {
        let (u0, u1) = pair8(u[2 * j..2 * j + 16].try_into().unwrap());
        let (s0, s1) = pair8_k(s[2 * j..2 * j + 16].try_into().unwrap());
        acc[0] ^= u0.mul_base_unreduced(s0);
        acc[1] ^= (u0 + u1).mul_base_unreduced(s0 + s1);
    }
    for (t, acc) in t.iter_mut().zip(acc) {
        *t += acc.reduce();
    }
    for j in mid..hi {
        let (u0, u1, s0, s1) = (u[2 * j], u[2 * j + 1], s[2 * j], s[2 * j + 1]);
        t[0] += u0.mul_base(s0);
        t[1] += (u0 + u1).mul_base(s0 + s1);
    }
    t
}

/// A vector a fused pass folds: extension elements or base-field words.
enum Words<'a> {
    E(&'a [F128]),
    B(&'a [F64]),
}

impl Words<'_> {
    /// Outputs `at .. at + 8` of the fold by `r`.
    #[inline(always)]
    fn fold8(&self, at: usize, rr: F128x8) -> F128x8 {
        match self {
            Words::E(v) => {
                let (e, d) = pair8(v[2 * at..2 * at + 16].try_into().unwrap());
                e + rr * (e + d)
            }
            Words::B(v) => {
                let (e, d) = pair8_k(v[2 * at..2 * at + 16].try_into().unwrap());
                F128x8::from(e) + rr.mul_base_unreduced(e + d).reduce_lanes()
            }
        }
    }
}

/// The even and odd entries of sixteen base-field words, as `F64x8`.
#[inline(always)]
fn pair8_k(s: &[F64; 16]) -> (primitives::field::F64x8, primitives::field::F64x8) {
    let (lo, hi) = s.split_at(8);
    primitives::field::F64x8::even_odd(
        primitives::field::F64x8::from_array(lo.try_into().unwrap()),
        primitives::field::F64x8::from_array(hi.try_into().unwrap()),
    )
}

/// `fused-sumcheck`: `u`, `s` folded by `r` into caller-provided buffers, and the next round's [`sums_ext`] over
/// them, in one pass on the pool (`PACKED`, the folded length a multiple of [`FUSE_MIN`]).
fn fold2_sum_into(u: &[F128], s: &Words<'_>, uo: &mut [F128], so: &mut [F128], r: F128) -> [F128; 2] {
    let half = u.len() / 2;
    assert!(half % FUSE_MIN == 0 && uo.len() == half && so.len() == half);
    let (pu, ps) = (Shared(uo.as_mut_ptr()), Shared(so.as_mut_ptr()));
    let rr = F128x8::splat(r);
    let ch = FOLD_CHUNK.min(half);
    let run_chunk = |c: usize| -> [F128; 2] {
        let mut acc = [zero8(), zero8()];
        for b in (c * ch..(c + 1) * ch).step_by(16) {
            let (ua, ub) = (fold8_e(u, b, rr), fold8_e(u, b + 8, rr));
            let (sa, sb) = (s.fold8(b, rr), s.fold8(b + 8, rr));
            // SAFETY: outputs `b .. b + 16` lie in this task's range of the live `half`-long buffers.
            unsafe {
                pu.at(b).cast::<[F128; 8]>().write(ua.to_array());
                pu.at(b + 8).cast::<[F128; 8]>().write(ub.to_array());
                ps.at(b).cast::<[F128; 8]>().write(sa.to_array());
                ps.at(b + 8).cast::<[F128; 8]>().write(sb.to_array());
            }
            let (u0, u1) = F128x8::even_odd(ua, ub);
            let (s0, s1) = F128x8::even_odd(sa, sb);
            acc[0] ^= u0.mul_unreduced(s0);
            acc[1] ^= (u0 + u1).mul_unreduced(s0 + s1);
        }
        [acc[0].reduce(), acc[1].reduce()]
    };
    let n_chunks = half / ch;
    if n_chunks == 1 {
        run_chunk(0)
    } else {
        parallel::map_reduce(n_chunks, || [F128::ZERO; 2], run_chunk, |a, b| [a[0] + b[0], a[1] + b[1]])
    }
}

/// Idea 050: 8-scalar base-field `v = 2` summary `[p00, p10, p01, d0, d1, v0, v1, w]` on the pool.
fn sums_base_v2(u: &[F128], s: &[F64]) -> [F128; 8] {
    psum(u.len() / 4, |lo, hi| sums_base_v2_quads(u, s, lo, hi))
}

/// Idea 050: 8-scalar base-field `v = 2` summary over 4-element quads `lo .. hi` (4-CLMUL mixed products).
#[inline(always)]
fn sums_base_v2_quads(u: &[F128], s: &[F64], lo: usize, hi: usize) -> [F128; 8] {
    let mut t = [F128::ZERO; 8];
    let mid = if PACKED { lo + (hi - lo) / 8 * 8 } else { lo };
    let mut acc = [zero8(); 8];
    for k in (lo..mid).step_by(8) {
        let [u00, u10, u01, u11] = quad8(u[4 * k..4 * k + 32].try_into().unwrap());
        let [z00, z10, z01, z11] = quad8_k(s[4 * k..4 * k + 32].try_into().unwrap());
        let (du0, du1) = (u00 + u10, u01 + u11);
        let (dz0, dz1) = (z00 + z10, z01 + z11);
        let (vu0, vu1) = (u00 + u01, u10 + u11);
        let (vz0, vz1) = (z00 + z01, z10 + z11);
        let (wu, wz) = (du0 + du1, dz0 + dz1);
        acc[0] ^= u00.mul_base_unreduced(z00);
        acc[1] ^= u10.mul_base_unreduced(z10);
        acc[2] ^= u01.mul_base_unreduced(z01);
        acc[3] ^= du0.mul_base_unreduced(dz0);
        acc[4] ^= du1.mul_base_unreduced(dz1);
        acc[5] ^= vu0.mul_base_unreduced(vz0);
        acc[6] ^= vu1.mul_base_unreduced(vz1);
        acc[7] ^= wu.mul_base_unreduced(wz);
    }
    for (dst, a) in t.iter_mut().zip(acc) {
        *dst += a.reduce();
    }
    for k in mid..hi {
        let (u00, u10, u01, u11) = (u[4 * k], u[4 * k + 1], u[4 * k + 2], u[4 * k + 3]);
        let (z00, z10, z01, z11) = (s[4 * k], s[4 * k + 1], s[4 * k + 2], s[4 * k + 3]);
        let (du0, du1) = (u00 + u10, u01 + u11);
        let (dz0, dz1) = (z00 + z10, z01 + z11);
        let (vu0, vu1) = (u00 + u01, u10 + u11);
        let (vz0, vz1) = (z00 + z01, z10 + z11);
        let (wu, wz) = (du0 + du1, dz0 + dz1);
        t[0] += u00.mul_base(z00);
        t[1] += u10.mul_base(z10);
        t[2] += u01.mul_base(z01);
        t[3] += du0.mul_base(dz0);
        t[4] += du1.mul_base(dz1);
        t[5] += vu0.mul_base(vz0);
        t[6] += vu1.mul_base(vz1);
        t[7] += wu.mul_base(wz);
    }
    t
}

/// Idea 050: direct 4:1 fused base-field fold of `u: &[F128]` and `s: &[F64]` by `(r0, r1)` into `quarter`-long
/// buffers (`8 + 8 = 16 MiB` L3-resident) fused with Round 2's `sums_ext`.
fn fold4_sum_into(u: &[F128], s: &[F64], uo: &mut [F128], so: &mut [F128], r0: F128, r1: F128) -> [F128; 2] {
    let quarter = u.len() / 4;
    assert!(quarter % FUSE_MIN == 0 && uo.len() == quarter && so.len() == quarter);
    let (pu, ps) = (Shared(uo.as_mut_ptr()), Shared(so.as_mut_ptr()));
    let e10 = F128x8::splat(r0 * (F128::ONE + r1));
    let e01 = F128x8::splat((F128::ONE + r0) * r1);
    let e11 = F128x8::splat(r0 * r1);
    let ch = FOLD_CHUNK.min(quarter);
    let run_chunk = |c: usize| -> [F128; 2] {
        let mut acc = [zero8(), zero8()];
        for b in (c * ch..(c + 1) * ch).step_by(16) {
            let (ua, ub) = (quad_fold8_e(u, b, e10, e01, e11), quad_fold8_e(u, b + 8, e10, e01, e11));
            let (sa, sb) = (quad_fold8_k(s, b, e10, e01, e11), quad_fold8_k(s, b + 8, e10, e01, e11));
            // SAFETY: outputs `b .. b + 16` lie in this task's range of the live `quarter`-long buffers.
            unsafe {
                pu.at(b).cast::<[F128; 8]>().write(ua.to_array());
                pu.at(b + 8).cast::<[F128; 8]>().write(ub.to_array());
                ps.at(b).cast::<[F128; 8]>().write(sa.to_array());
                ps.at(b + 8).cast::<[F128; 8]>().write(sb.to_array());
            }
            let (u0, u1) = F128x8::even_odd(ua, ub);
            let (s0, s1) = F128x8::even_odd(sa, sb);
            acc[0] ^= u0.mul_unreduced(s0);
            acc[1] ^= (u0 + u1).mul_unreduced(s0 + s1);
        }
        [acc[0].reduce(), acc[1].reduce()]
    };
    let n_chunks = quarter / ch;
    if n_chunks == 1 {
        run_chunk(0)
    } else {
        parallel::map_reduce(n_chunks, || [F128::ZERO; 2], run_chunk, |a, b| [a[0] + b[0], a[1] + b[1]])
    }
}

/// Idea 050 (`copies-sumcheck`): direct 4:1 base-field fold of `u` against two base-field vectors `a`, `b` at once.
#[allow(clippy::too_many_arguments)]
fn fold4_sum3_into(
    u: &[F128],
    a: &[F64],
    b: &[F64],
    uo: &mut [F128],
    ao: &mut [F128],
    bo: &mut [F128],
    r0: F128,
    r1: F128,
) -> [[F128; 2]; 2] {
    let quarter = u.len() / 4;
    assert!(quarter % FUSE_MIN == 0 && uo.len() == quarter && ao.len() == quarter && bo.len() == quarter);
    let (pu, pa, pb) = (Shared(uo.as_mut_ptr()), Shared(ao.as_mut_ptr()), Shared(bo.as_mut_ptr()));
    let e10 = F128x8::splat(r0 * (F128::ONE + r1));
    let e01 = F128x8::splat((F128::ONE + r0) * r1);
    let e11 = F128x8::splat(r0 * r1);
    let ch = FOLD_CHUNK.min(quarter);
    let run_chunk = |c: usize| -> [[F128; 2]; 2] {
        let mut acc = [[zero8(), zero8()], [zero8(), zero8()]];
        for k in (c * ch..(c + 1) * ch).step_by(16) {
            let (u1, u2) = (quad_fold8_e(u, k, e10, e01, e11), quad_fold8_e(u, k + 8, e10, e01, e11));
            let (ue, uod) = F128x8::even_odd(u1, u2);
            // SAFETY: outputs `k .. k + 16` lie in this task's range of the live `quarter`-long buffers.
            unsafe {
                pu.at(k).cast::<[F128; 8]>().write(u1.to_array());
                pu.at(k + 8).cast::<[F128; 8]>().write(u2.to_array());
            }
            for (s, (p, acc)) in [a, b].into_iter().zip([&pa, &pb].into_iter().zip(acc.iter_mut())) {
                let (s1, s2) = (quad_fold8_k(s, k, e10, e01, e11), quad_fold8_k(s, k + 8, e10, e01, e11));
                unsafe {
                    p.at(k).cast::<[F128; 8]>().write(s1.to_array());
                    p.at(k + 8).cast::<[F128; 8]>().write(s2.to_array());
                }
                let (se, so) = F128x8::even_odd(s1, s2);
                acc[0] ^= ue.mul_unreduced(se);
                acc[1] ^= (ue + uod).mul_unreduced(se + so);
            }
        }
        acc.map(|a| [a[0].reduce(), a[1].reduce()])
    };
    let n_chunks = quarter / ch;
    if n_chunks == 1 {
        run_chunk(0)
    } else {
        parallel::map_reduce(
            n_chunks,
            || [[F128::ZERO; 2]; 2],
            run_chunk,
            |x, y| [[x[0][0] + y[0][0], x[0][1] + y[0][1]], [x[1][0] + y[1][0], x[1][1] + y[1][1]]],
        )
    }
}

/// Outputs `at .. at + 8` of [`fold`] of `v` by `r`.
#[inline(always)]
fn fold8_e(v: &[F128], at: usize, rr: F128x8) -> F128x8 {
    let (e, d) = pair8(v[2 * at..2 * at + 16].try_into().unwrap());
    e + rr * (e + d)
}

/// The coefficients (constant first) of the polynomial of degree `< n` through `(xs_i, ys_i)` (Newton's divided
/// differences; the `xs` distinct).
pub fn interpolate(xs: &[F128], ys: &[F128]) -> Vec<F128> {
    let n = xs.len();
    let mut d = ys.to_vec();
    for k in 1..n {
        for i in (k..n).rev() {
            d[i] = (d[i] + d[i - 1]) * (xs[i] + xs[i - k]).inv();
        }
    }
    // Horner on the Newton form: p = d_{n-1}; p = p·(X − x_k) + d_k
    let mut p = vec![F128::ZERO; n];
    for k in (0..n).rev() {
        // p ← p·(X + x_k) + d_k
        let mut q = vec![F128::ZERO; n];
        for (j, &c) in p.iter().enumerate() {
            if c.is_zero() {
                continue;
            }
            if j + 1 < n {
                q[j + 1] += c;
            }
            q[j] += c * xs[k];
        }
        q[0] += d[k];
        p = q;
    }
    p
}

// ------------------------------------------------------------------------------------- accOut from a signed proof

/// Where §6.4a sits in a proof of the build's shape (FORMAT6 §6's fixed schedule, from `fs6::schedule::fixed_parts`): its first
/// `BODY` byte (offset in `π`, `HDR` included) and the trace index of its first query (`q₀` and the seed are
/// entries 0 and 1).
pub fn typed_position() -> (usize, usize) {
    let sh = &fs6::params::SHAPE;
    let (mut body, mut queries, mut pending, mut in_group) = (sh.hdr_len(), 2, 0, false);
    for (name, items) in fs6::schedule::fixed_parts(sh, true) {
        if name == "6.4ty" {
            return (body, queries);
        }
        let (t, p) = fs6::schedule::tally_from(sh, &items, pending, in_group).expect("the fixed schedule");
        body += t.body;
        queries += t.queries;
        pending = p;
        for it in &items {
            match it {
                fs6::schedule::Item::G(_) => in_group = true,
                fs6::schedule::Item::B => in_group = false,
                _ => {}
            }
        }
    }
    panic!("no §6.4a in the schedule")
}

/// `accOut = (line(accIn.pt → κ ‖ r_x ‖ r_y, t), h(t))` of a child proof, from its signed proof alone: `accIn` from
/// `HDR` (offset 120), `h₀ … h₄₃` from `BODY`, `κ`, `r_x`, `r_y`, `t` the `χ`s of its trace's answers (no check:
/// the parent's circuit and the child's `V_S` check them).
pub fn acc_out_from_proof(pi: &[u8], tr: &fs6::Trace) -> Acc {
    let (body, q) = typed_position();
    let acc_in = Acc::from_hdr(&(0..=PHI_VARS).map(|k| fs6::codec::get_e(&pi[120 + 16 * k..])).collect::<Vec<_>>());
    let answers: Vec<fs6::Digest> = tr[q..q + TY_DRAWS].iter().map(|(_, a)| *a).collect();
    acc_out_from_typed(&acc_in, &pi[body..], &answers)
}

/// [`acc_out_from_proof`] on §6.4a's own bytes: `body` from §6.4a's first byte on, `answers` its `TY_DRAWS` draws' answers.
pub fn acc_out_from_typed(acc_in: &Acc, body: &[u8], answers: &[fs6::Digest]) -> Acc {
    use fs6::schedule::Item;
    let items = fs6::schedule::typed_phases(&fs6::params::SHAPE);
    // the offset of the `E(44)` item (`h`) and the draws' order: τ (20), zerocheck (20), γ, wiring (21),
    // relayout (19 at P18, 18 at P17), κ (2), t
    let (mut off, mut h_off, mut draws) = (0, None, 0);
    for it in &items {
        match *it {
            Item::E(n) => {
                if n == PHI_VARS + 1 {
                    h_off = Some(off);
                }
                off += 16 * n;
            }
            Item::G(_) => {
                off += 8;
                draws += 1;
            }
            _ => panic!("§6.4a has only E and G items"),
        }
    }
    assert_eq!((draws, answers.len()), (TY_DRAWS, TY_DRAWS));
    let h_off = h_off.expect("h");
    let chi = |i: usize| F128::from_limbs(fs6::codec::chi(&answers[i]));
    let h: Vec<F128> = (0..=PHI_VARS).map(|k| F128::from_limbs(fs6::codec::get_e(&body[h_off + 16 * k..]))).collect();
    let (x0, y0) = (2 * X_VARS, 2 * X_VARS + 1);
    let r0 = y0 + Y_VARS + fs6::params::TY_RELAYOUT;
    let b: Vec<F128> = [chi(r0), chi(r0 + 1)].into_iter().chain((x0 - X_VARS..x0).map(chi)).chain((y0..y0 + Y_VARS).map(chi)).collect();
    let t = chi(r0 + 2);
    assert_eq!(r0 + 3, TY_DRAWS);
    Acc { pt: acc_in.pt.iter().zip(&b).map(|(&a, &b)| a + t * (a + b)).collect(), y: poly_eval(&h, t) }
}

// ------------------------------------------------------------------ stage2A: typed zerocheck + wiring rider

enum ZcPlanRef {
    Static(&'static MatrixPlan),
    Owned(Box<MatrixPlan>),
}

impl ZcPlanRef {
    #[inline]
    fn get(&self) -> &MatrixPlan {
        match self {
            ZcPlanRef::Static(p) => p,
            ZcPlanRef::Owned(b) => b,
        }
    }
}

enum Stage2ZcState {
    PagedRound0 {
        plan: ZcPlanRef,
        paged: PagedAbc,
        sums5: [F128; 5],
        next_ab: [F128; 2],
        r_x: Vec<F128>,
    },
    PagedRound1 {
        plan: ZcPlanRef,
        paged: PagedAbc,
        r0: F128,
        next_ab: [F128; 2],
        r_x: Vec<F128>,
    },
    DenseRound0V2 {
        a: Vec<F128>,
        b: Vec<F128>,
        c: Vec<F128>,
        sums5: [F128; 5],
        next_ab: [F128; 2],
        r_x: Vec<F128>,
    },
    DenseRound1V2 {
        a: Vec<F128>,
        b: Vec<F128>,
        c: Vec<F128>,
        r0: F128,
        next_ab: [F128; 2],
        r_x: Vec<F128>,
    },
    Rounds {
        i: usize,
        len: usize,
        a: Vec<F128>,
        b: Vec<F128>,
        c: Vec<F128>,
        a_buf: Vec<F128>,
        b_buf: Vec<F128>,
        c_buf: Vec<F128>,
        sums: [F128; 2],
        r_x: Vec<F128>,
    },
}

enum Stage2WireState<'e> {
    Round0V2 {
        u: Vec<F128>,
        s8: [F128; 8],
        next_sums: [F128; 2],
        r_y: Vec<F128>,
        r_x: Vec<F128>,
        gamma: F128,
        skip_d: bool,
        col_vals: Option<Vec<F128>>,
    },
    Round1V2 {
        u: Vec<F128>,
        r0: F128,
        next_sums: [F128; 2],
        r_y: Vec<F128>,
        r_x: Vec<F128>,
        gamma: F128,
        skip_d: bool,
        col_vals: Option<Vec<F128>>,
    },
    Rounds {
        i: usize,
        len: usize,
        u: Vec<F128>,
        s: Vec<F128>,
        u_buf: Vec<F128>,
        s_buf: Vec<F128>,
        base: Option<&'e [F64]>,
        sums: [F128; 2],
        r_y: Vec<F128>,
        r_x: Vec<F128>,
        gamma: F128,
        skip_d: bool,
        col_vals: Option<Vec<F128>>,
    },
}

enum TypedStage2Phase<'e> {
    Idle,
    Zc(Stage2ZcState),
    Wire(Stage2WireState<'e>),
}

/// Synchronous zero-thread `stage2A` typed riders driver (`Zc` 20 eq-lifted cubic rounds + `Wire` 21 plain quad rounds + A23 fold).
/// Executes directly on the caller thread without spawning OS threads or `mpsc` channels.
pub struct TypedStage2Driver<'e> {
    w: &'e TypedWitness<'e>,
    acc_in: &'e Acc,
    tau: Vec<F128>,
    phase: TypedStage2Phase<'e>,
    zc_k: usize,
    zc_inner: F128,
    zc_eq_pre: F128,
    last_zc_q: [F128; 3],
    wire_claim: F128,
    last_wire_q: [F128; 3],
    out: Option<(Vec<PClaim>, Acc)>,
}

/// Draw `stage2A`'s `20 × G(1)` `tau` preamble challenges and prepare [`TypedStage2Driver`].
/// State buffers are allocated lazily when `Zc` joins at `(L = 19, h = 0)` so zero extra buffers live
/// during tree layers `0..18`, and zero background OS threads are spawned.
pub fn start_typed_stage2<'e>(
    ps: &mut ProverState<F128, primitives::transcript::Pool>,
    w: &'e TypedWitness<'e>,
    acc_in: &'e Acc,
) -> TypedStage2Driver<'e> {
    assert_eq!(acc_in.pt.len(), PHI_VARS);
    let tau: Vec<F128> = (0..X_VARS)
        .map(|_| {
            ps.grind(G_TAU);
            ps.sample()
        })
        .collect();
    TypedStage2Driver {
        w,
        acc_in,
        tau,
        phase: TypedStage2Phase::Idle,
        zc_k: 0,
        zc_inner: F128::ZERO,
        zc_eq_pre: F128::ONE,
        last_zc_q: [F128::ZERO; 3],
        wire_claim: F128::ZERO,
        last_wire_q: [F128::ZERO; 3],
        out: None,
    }
}

impl<'e> TypedStage2Driver<'e> {
    fn init_zc_state(&self) -> Stage2ZcState {
        let circ = self.w.circ;
        let tau = &self.tau;
        let n = tau.len();
        let paged = use_r3typed_paged() && use_zc_v2() && n >= 13;
        if paged {
            let circ_ptr = circ as *const Circuit as usize;
            let cached = MATRIX_PLAN.get_or_init(|| matrix_plan_of(circ));
            let plan = if cached.circ == circ_ptr {
                ZcPlanRef::Static(cached)
            } else {
                ZcPlanRef::Owned(Box::new(matrix_plan_of(circ)))
            };
            let (p_abc, sums5) = mat_abc_copies_paged(plan.get(), &[&self.w.z], &tau[1..], !self.w.checked);
            let total_len = p_abc.n_copies * (1usize << X_VARS);
            assert_eq!(1usize << n, total_len);
            let [u0, u1, ..] = sums5;
            let c_r0 = (F128::ONE + tau[1]) * u0 + tau[1] * u1;
            Stage2ZcState::PagedRound0 {
                plan,
                paged: p_abc,
                sums5,
                next_ab: [c_r0, c_r0],
                r_x: Vec::with_capacity(n),
            }
        } else {
            let ([a, b, c], first) = mat_abc_copies(circ, &[&self.w.z], &tau[1..], !self.w.checked);
            let len = a.len();
            assert_eq!(1usize << n, len);
            match first {
                ZcFirst::V2(sums5) if n >= 2 => {
                    let [u0, u1, ..] = sums5;
                    let c_r0 = (F128::ONE + tau[1]) * u0 + tau[1] * u1;
                    Stage2ZcState::DenseRound0V2 {
                        a,
                        b,
                        c,
                        sums5,
                        next_ab: [c_r0, c_r0],
                        r_x: Vec::with_capacity(n),
                    }
                }
                ZcFirst::V2([u0, u1, ..]) => {
                    let c_r0 = if n >= 2 { (F128::ONE + tau[1]) * u0 + tau[1] * u1 } else { u0 };
                    Stage2ZcState::Rounds {
                        i: 0,
                        len,
                        a,
                        b,
                        c,
                        a_buf: Vec::new(),
                        b_buf: Vec::new(),
                        c_buf: Vec::new(),
                        sums: [c_r0, c_r0],
                        r_x: Vec::with_capacity(n),
                    }
                }
                ZcFirst::V1(sums) => Stage2ZcState::Rounds {
                    i: 0,
                    len,
                    a,
                    b,
                    c,
                    a_buf: Vec::new(),
                    b_buf: Vec::new(),
                    c_buf: Vec::new(),
                    sums,
                    r_x: Vec::with_capacity(n),
                },
            }
        }
    }

    fn init_wire_state(&self, r_x: Vec<F128>, gamma: F128) -> Stage2WireState<'e> {
        let circ = self.w.circ;
        let g = mat_weights(gamma);
        let eqx = eq_table(&r_x);
        let skip_d = use_vd_recover()
            && g[0] == F128::ONE
            && g[2] == g[3]
            && g[2] == gamma * gamma
            && !gamma.is_zero();
        let (u, first, col_vals) = if use_zero_colvals() {
            let (u, first) = wiring_u_merged(circ, &g, &eqx, Some(&self.w.z));
            (u, first, None)
        } else {
            let (u, first, cv) = wiring_u_par_with(circ, &g, &eqx, Some(&self.w.z), skip_d);
            (u, first, Some(cv))
        };
        drop(eqx);
        let len = u.len();
        let n = len.trailing_zeros() as usize;
        assert_eq!(len, self.w.z.len());
        let run_v2 = n >= 2 && (matches!(first, Some(WireFirst::V2(_))) || (first.is_none() && use_wiring_v2()));
        if run_v2 {
            let s8 = match first {
                Some(WireFirst::V2(s8)) => s8,
                _ => sums_base_v2(&u, &self.w.z),
            };
            let [p00, _, p01, d0, d1, ..] = s8;
            Stage2WireState::Round0V2 {
                u,
                s8,
                next_sums: [p00 + p01, d0 + d1],
                r_y: Vec::with_capacity(n),
                r_x,
                gamma,
                skip_d,
                col_vals,
            }
        } else {
            let initial = match first {
                Some(WireFirst::V1(f)) => f,
                Some(WireFirst::V2([p00, _, p01, d0, d1, ..])) => [p00 + p01, d0 + d1],
                None => sums_base(&u, &self.w.z),
            };
            Stage2WireState::Rounds {
                i: 0,
                len,
                u,
                s: Vec::new(),
                u_buf: Vec::new(),
                s_buf: Vec::new(),
                base: Some(&self.w.z),
                sums: initial,
                r_y: Vec::with_capacity(n),
                r_x,
                gamma,
                skip_d,
                col_vals,
            }
        }
    }

    pub fn start_rider(&mut self, r: fs6::schedule::Stage2Rider) -> F128 {
        use fs6::schedule::Stage2Rider::*;
        match r {
            Zc => {
                assert!(matches!(self.phase, TypedStage2Phase::Idle));
                self.phase = TypedStage2Phase::Zc(self.init_zc_state());
                self.zc_k = 0;
                self.zc_inner = F128::ZERO;
                self.zc_eq_pre = F128::ONE;
                F128::ZERO
            }
            Wire => {
                assert!(matches!(self.phase, TypedStage2Phase::Wire(_)));
                self.wire_claim
            }
            _ => unreachable!("sponge rider"),
        }
    }

    pub fn held_claim(&self, r: fs6::schedule::Stage2Rider) -> F128 {
        use fs6::schedule::Stage2Rider::*;
        match r {
            Zc => self.zc_eq_pre * self.zc_inner,
            Wire => self.wire_claim,
            _ => unreachable!("sponge rider"),
        }
    }

    pub fn round_poly(&mut self, r: fs6::schedule::Stage2Rider) -> [F128; 4] {
        use fs6::schedule::Stage2Rider::*;
        match r {
            Zc => {
                let [c1, c2] = match &self.phase {
                    TypedStage2Phase::Zc(Stage2ZcState::PagedRound0 { next_ab, .. })
                    | TypedStage2Phase::Zc(Stage2ZcState::PagedRound1 { next_ab, .. })
                    | TypedStage2Phase::Zc(Stage2ZcState::DenseRound0V2 { next_ab, .. })
                    | TypedStage2Phase::Zc(Stage2ZcState::DenseRound1V2 { next_ab, .. }) => *next_ab,
                    TypedStage2Phase::Zc(Stage2ZcState::Rounds { sums, .. }) => *sums,
                    _ => panic!("Zc round_poly called outside Zc phase"),
                };
                let r_k = self.tau[self.zc_k];
                let c0 = self.zc_inner + r_k * (c1 + c2);
                self.last_zc_q = [c0, c1, c2];
                let alpha = F128::ONE + r_k;
                let ep = self.zc_eq_pre;
                [ep * alpha * c0, ep * (c0 + alpha * c1), ep * (c1 + alpha * c2), ep * c2]
            }
            Wire => {
                let [c0, c2] = match &self.phase {
                    TypedStage2Phase::Wire(Stage2WireState::Round0V2 { next_sums, .. })
                    | TypedStage2Phase::Wire(Stage2WireState::Round1V2 { next_sums, .. }) => *next_sums,
                    TypedStage2Phase::Wire(Stage2WireState::Rounds { sums, .. }) => *sums,
                    _ => panic!("Wire round_poly called outside Wire phase"),
                };
                let c1 = self.wire_claim + c2;
                debug_assert_eq!(c0 + (c0 + c1 + c2), self.wire_claim, "stage2A wire sumcheck round");
                self.last_wire_q = [c0, c1, c2];
                [c0, c1, c2, F128::ZERO]
            }
            _ => unreachable!("sponge rider"),
        }
    }

    pub fn bind_and_maybe_end(
        &mut self,
        ps: &mut ProverState<F128, primitives::transcript::Pool>,
        r: fs6::schedule::Stage2Rider,
        c: F128,
        is_end: bool,
    ) {
        use fs6::schedule::Stage2Rider::*;
        match r {
            Zc => {
                let r_k = self.tau[self.zc_k];
                self.zc_inner = poly_eval(&self.last_zc_q, c);
                self.zc_eq_pre *= F128::ONE + r_k + c;
                self.zc_k += 1;
                let n = self.tau.len();

                let TypedStage2Phase::Zc(zc_st) = std::mem::replace(&mut self.phase, TypedStage2Phase::Idle) else {
                    panic!("Zc bind called outside Zc phase");
                };
                match zc_st {
                    Stage2ZcState::PagedRound0 { plan, paged, sums5, mut r_x, .. } => {
                        assert!(!is_end);
                        let r0 = c;
                        r_x.push(r0);
                        let [u0, u1, v0, v1, w] = sums5;
                        let s0 = r0 * r0 + r0;
                        let tv = (F128::ONE + r0) * v0 + r0 * v1;
                        let c2_1 = s0 * w + tv;
                        let c1_1 = s0 * (u0 + u1 + w) + tv;
                        self.phase = TypedStage2Phase::Zc(Stage2ZcState::PagedRound1 {
                            plan,
                            paged,
                            r0,
                            next_ab: [c1_1, c2_1],
                            r_x,
                        });
                    }
                    Stage2ZcState::PagedRound1 { plan, paged, r0, mut r_x, .. } => {
                        assert!(!is_end);
                        let r1 = c;
                        r_x.push(r1);
                        let total_len = paged.n_copies * (1usize << X_VARS);
                        let quarter = total_len / 4;
                        // SAFETY: `fold4_zc_paged` initializes every output element `0..quarter` before any read.
                        let mut a: Vec<F128> = unsafe { primitives::uninit_vec(quarter) };
                        let mut b: Vec<F128> = unsafe { primitives::uninit_vec(quarter) };
                        let mut c_vec: Vec<F128> = unsafe { primitives::uninit_vec(quarter) };
                        let sums = fold4_zc_paged(plan.get(), &paged, &mut a, &mut b, &mut c_vec, r0, r1, &self.tau[3..]);
                        drop(paged);
                        self.phase = TypedStage2Phase::Zc(Stage2ZcState::Rounds {
                            i: 2,
                            len: quarter,
                            a,
                            b,
                            c: c_vec,
                            a_buf: Vec::new(),
                            b_buf: Vec::new(),
                            c_buf: Vec::new(),
                            sums,
                            r_x,
                        });
                    }
                    Stage2ZcState::DenseRound0V2 { a, b, c: c_vec, sums5, mut r_x, .. } => {
                        assert!(!is_end);
                        let r0 = c;
                        r_x.push(r0);
                        let [u0, u1, v0, v1, w] = sums5;
                        let s0 = r0 * r0 + r0;
                        let tv = (F128::ONE + r0) * v0 + r0 * v1;
                        let c2_1 = s0 * w + tv;
                        let c1_1 = s0 * (u0 + u1 + w) + tv;
                        self.phase = TypedStage2Phase::Zc(Stage2ZcState::DenseRound1V2 {
                            a,
                            b,
                            c: c_vec,
                            r0,
                            next_ab: [c1_1, c2_1],
                            r_x,
                        });
                    }
                    Stage2ZcState::DenseRound1V2 { mut a, mut b, c: mut c_vec, r0, mut r_x, .. } => {
                        let r1 = c;
                        r_x.push(r1);
                        let len = a.len();
                        let quarter = len / 4;
                        let (mut a_buf, mut b_buf, mut c_buf) = (Vec::new(), Vec::new(), Vec::new());
                        let sums = if PACKED && 2 < n && quarter % FUSE_MIN == 0 {
                            a_buf = unsafe { primitives::uninit_vec(quarter) };
                            b_buf = unsafe { primitives::uninit_vec(quarter) };
                            c_buf = unsafe { primitives::uninit_vec(quarter) };
                            let s = fold4_zc_into(
                                &a[..len],
                                &b[..len],
                                &c_vec[..len],
                                &mut a_buf[..quarter],
                                &mut b_buf[..quarter],
                                &mut c_buf[..quarter],
                                r0,
                                r1,
                                &self.tau[3..],
                            );
                            std::mem::swap(&mut a, &mut a_buf);
                            std::mem::swap(&mut b, &mut b_buf);
                            std::mem::swap(&mut c_vec, &mut c_buf);
                            s
                        } else {
                            let e10 = r0 * (F128::ONE + r1);
                            let e01 = (F128::ONE + r0) * r1;
                            let e11 = r0 * r1;
                            let fold4_scalar = |v: &[F128]| -> Vec<F128> {
                                parallel::map_collect(quarter, |k| {
                                    let (x00, x10, x01, x11) = (v[4 * k], v[4 * k + 1], v[4 * k + 2], v[4 * k + 3]);
                                    x00 + e10 * (x00 + x10) + e01 * (x00 + x01) + e11 * (x00 + x11)
                                })
                            };
                            a = fold4_scalar(&a[..len]);
                            b = fold4_scalar(&b[..len]);
                            c_vec = fold4_scalar(&c_vec[..len]);
                            if 2 < n {
                                zc_sums(&a, &b, &c_vec, &eq_table(&self.tau[3..]))
                            } else {
                                [F128::ZERO; 2]
                            }
                        };
                        if is_end {
                            assert_eq!(self.zc_k, X_VARS);
                            debug_assert_eq!(self.zc_inner, a[0] * b[0] + c_vec[0]);
                            let abc = [a[0], b[0], c_vec[0]];
                            drop((a, b, c_vec, a_buf, b_buf, c_buf));
                            ps.add_scalars(&abc);
                            ps.grind(G_GAMMA);
                            let gamma = ps.sample();
                            self.wire_claim = abc[0] + gamma * abc[1] + gamma * gamma * abc[2];
                            self.phase = TypedStage2Phase::Wire(self.init_wire_state(r_x, gamma));
                        } else {
                            self.phase = TypedStage2Phase::Zc(Stage2ZcState::Rounds {
                                i: 2,
                                len: quarter,
                                a,
                                b,
                                c: c_vec,
                                a_buf,
                                b_buf,
                                c_buf,
                                sums,
                                r_x,
                            });
                        }
                    }
                    Stage2ZcState::Rounds {
                        i,
                        len,
                        mut a,
                        mut b,
                        c: mut c_vec,
                        mut a_buf,
                        mut b_buf,
                        mut c_buf,
                        mut sums,
                        mut r_x,
                    } => {
                        r_x.push(c);
                        let half = len / 2;
                        if PACKED && i + 1 < n && half % FUSE_MIN == 0 {
                            if a_buf.len() < half {
                                // SAFETY: `fold3_zc_into` writes `..half` before any read.
                                a_buf = unsafe { primitives::uninit_vec(half) };
                                b_buf = unsafe { primitives::uninit_vec(half) };
                                c_buf = unsafe { primitives::uninit_vec(half) };
                            }
                            sums = fold3_zc_into(
                                &a[..len],
                                &b[..len],
                                &c_vec[..len],
                                &mut a_buf[..half],
                                &mut b_buf[..half],
                                &mut c_buf[..half],
                                c,
                                &self.tau[i + 2..],
                            );
                            std::mem::swap(&mut a, &mut a_buf);
                            std::mem::swap(&mut b, &mut b_buf);
                            std::mem::swap(&mut c_vec, &mut c_buf);
                        } else {
                            a.truncate(len);
                            b.truncate(len);
                            c_vec.truncate(len);
                            fold(&mut a, c);
                            fold(&mut b, c);
                            fold(&mut c_vec, c);
                            if i + 1 < n {
                                sums = zc_sums(&a, &b, &c_vec, &eq_table(&self.tau[i + 2..]));
                            }
                        }
                        if is_end {
                            assert_eq!(self.zc_k, X_VARS);
                            debug_assert_eq!(self.zc_inner, a[0] * b[0] + c_vec[0]);
                            let abc = [a[0], b[0], c_vec[0]];
                            drop((a, b, c_vec, a_buf, b_buf, c_buf));
                            ps.add_scalars(&abc);
                            ps.grind(G_GAMMA);
                            let gamma = ps.sample();
                            self.wire_claim = abc[0] + gamma * abc[1] + gamma * gamma * abc[2];
                            self.phase = TypedStage2Phase::Wire(self.init_wire_state(r_x, gamma));
                        } else {
                            self.phase = TypedStage2Phase::Zc(Stage2ZcState::Rounds {
                                i: i + 1,
                                len: half,
                                a,
                                b,
                                c: c_vec,
                                a_buf,
                                b_buf,
                                c_buf,
                                sums,
                                r_x,
                            });
                        }
                    }
                }
            }
            Wire => {
                self.wire_claim = poly_eval(&self.last_wire_q, c);
                let TypedStage2Phase::Wire(w_st) = std::mem::replace(&mut self.phase, TypedStage2Phase::Idle) else {
                    panic!("Wire bind called outside Wire phase");
                };
                match w_st {
                    Stage2WireState::Round0V2 { u, s8, mut r_y, r_x, gamma, skip_d, col_vals, .. } => {
                        assert!(!is_end);
                        let r0 = c;
                        r_y.push(r0);
                        let [p00, p10, _, d0, _, v0, v1, w] = s8;
                        let s0 = r0 * r0 + r0;
                        let onemr0 = F128::ONE + r0;
                        let next_sums = [
                            onemr0 * p00 + r0 * p10 + s0 * d0,
                            onemr0 * v0 + r0 * v1 + s0 * w,
                        ];
                        self.phase = TypedStage2Phase::Wire(Stage2WireState::Round1V2 {
                            u,
                            r0,
                            next_sums,
                            r_y,
                            r_x,
                            gamma,
                            skip_d,
                            col_vals,
                        });
                    }
                    Stage2WireState::Round1V2 { mut u, r0, mut r_y, r_x, gamma, skip_d, col_vals, .. } => {
                        assert!(!is_end);
                        let r1 = c;
                        r_y.push(r1);
                        let len = u.len();
                        let n = len.trailing_zeros() as usize;
                        let quarter = len / 4;
                        let z = &self.w.z;
                        let (mut u_buf, mut s_buf) = (Vec::new(), Vec::new());
                        let s;
                        let sums = if PACKED && 2 < n && quarter % FUSE_MIN == 0 {
                            // SAFETY: `fold4_sum_into` writes `..quarter` before any read.
                            u_buf = unsafe { primitives::uninit_vec(quarter) };
                            s_buf = unsafe { primitives::uninit_vec(quarter) };
                            let next = fold4_sum_into(&u[..len], z, &mut u_buf[..quarter], &mut s_buf[..quarter], r0, r1);
                            std::mem::swap(&mut u, &mut u_buf);
                            s = s_buf;
                            s_buf = Vec::new();
                            next
                        } else {
                            let e10 = r0 * (F128::ONE + r1);
                            let e01 = (F128::ONE + r0) * r1;
                            let e11 = r0 * r1;
                            u = parallel::map_collect(quarter, |k| {
                                let (u00, u10, u01, u11) = (u[4 * k], u[4 * k + 1], u[4 * k + 2], u[4 * k + 3]);
                                u00 + e10 * (u00 + u10) + e01 * (u00 + u01) + e11 * (u00 + u11)
                            });
                            s = parallel::map_collect(quarter, |k| {
                                let (z00, z10, z01, z11) = (z[4 * k], z[4 * k + 1], z[4 * k + 2], z[4 * k + 3]);
                                F128::from(z00)
                                    + e10.mul_base(z00 + z10)
                                    + e01.mul_base(z00 + z01)
                                    + e11.mul_base(z00 + z11)
                            });
                            if 2 < n {
                                sums_ext(&u, &s)
                            } else {
                                [F128::ZERO; 2]
                            }
                        };
                        self.phase = TypedStage2Phase::Wire(Stage2WireState::Rounds {
                            i: 2,
                            len: quarter,
                            u,
                            s,
                            u_buf,
                            s_buf,
                            base: None,
                            sums,
                            r_y,
                            r_x,
                            gamma,
                            skip_d,
                            col_vals,
                        });
                    }
                    Stage2WireState::Rounds {
                        i,
                        len,
                        mut u,
                        mut s,
                        mut u_buf,
                        mut s_buf,
                        mut base,
                        mut sums,
                        mut r_y,
                        r_x,
                        gamma,
                        skip_d,
                        col_vals,
                    } => {
                        r_y.push(c);
                        let n = Y_VARS;
                        let half = len / 2;
                        if PACKED && i + 1 < n && half % FUSE_MIN == 0 {
                            if u_buf.len() < half {
                                // SAFETY: `fold2_sum_into` writes `..half` before any read.
                                u_buf = unsafe { primitives::uninit_vec(half) };
                            }
                            if s_buf.len() < half {
                                s_buf = unsafe { primitives::uninit_vec(half) };
                            }
                            sums = match base.take() {
                                Some(z) => fold2_sum_into(&u[..len], &Words::B(z), &mut u_buf[..half], &mut s_buf[..half], c),
                                None => fold2_sum_into(&u[..len], &Words::E(&s[..len]), &mut u_buf[..half], &mut s_buf[..half], c),
                            };
                            std::mem::swap(&mut u, &mut u_buf);
                            std::mem::swap(&mut s, &mut s_buf);
                        } else {
                            u.truncate(len);
                            if base.is_none() {
                                s.truncate(len);
                            }
                            if let Some(z) = base.take() {
                                s = parallel::map_collect(half, |j| F128::from(z[2 * j]) + c.mul_base(z[2 * j] + z[2 * j + 1]));
                            } else {
                                fold(&mut s, c);
                            }
                            fold(&mut u, c);
                            if i + 1 < n {
                                sums = sums_ext(&u, &s);
                            }
                        }

                        if !is_end {
                            self.phase = TypedStage2Phase::Wire(Stage2WireState::Rounds {
                                i: i + 1,
                                len: half,
                                u,
                                s,
                                u_buf,
                                s_buf,
                                base,
                                sums,
                                r_y,
                                r_x,
                                gamma,
                                skip_d,
                                col_vals,
                            });
                        } else {
                            assert_eq!(i + 1, Y_VARS);
                            debug_assert_eq!(self.wire_claim, u[0] * s[0]);
                            let u_final = u[0];
                            drop((u, s, u_buf, s_buf));

                            let circ = self.w.circ;
                            let eqy = ColumnEq::new(&r_y);
                            let mats = if let Some(cv) = col_vals {
                                if skip_d {
                                    mats_from_columns_no_d(circ, &cv, &eqy, gamma, u_final)
                                } else {
                                    mats_from_columns(circ, &cv, &eqy)
                                }
                            } else if skip_d {
                                let [m0, m1, m3] = circ.phi_eval_no_o2(&r_x, &r_y);
                                let inv_g2 = (gamma * gamma).inv();
                                let m2 = inv_g2 * (u_final + m0 + gamma * m1) + m3;
                                [m0, m1, m2, m3]
                            } else {
                                circ.phi_eval_all_o(&r_x, &r_y)
                            };
                            let regions = compute_regions_cached(circ, &eqy, &self.w.z);

                            ps.add_scalars(&mats);
                            ps.add_scalars(&regions);
                            assert!(!HAS_RELAYOUT, "stage2A has zero relayout rounds");
                            ps.grind(G_KAPPA);
                            let k0 = ps.sample();
                            ps.grind(G_KAPPA);
                            let k1 = ps.sample();
                            let kappa = [k0, k1];
                            let b: Vec<F128> = kappa.iter().chain(&r_x).chain(&r_y).copied().collect();
                            let at_b = eq_table(&kappa).iter().zip(&mats).fold(F128::ZERO, |acc, (&e, &m)| acc + e * m);
                            let h = line_poly(circ, &self.acc_in.pt, &b, self.acc_in.y, at_b);
                            debug_assert_eq!(h[0], self.acc_in.y, "stage2A accIn not on Φ_Q");
                            ps.add_scalars(&h);
                            ps.grind(G_T);
                            let t = ps.sample();
                            let acc_out = Acc {
                                pt: self.acc_in.pt.iter().zip(&b).map(|(&a, &bv)| a + t * (a + bv)).collect(),
                                y: poly_eval(&h, t),
                            };
                            let cl = claims(circ, &r_y, &regions, &[], F128::ZERO);
                            self.out = Some((cl, acc_out));
                        }
                    }
                }
            }
            _ => unreachable!("sponge rider"),
        }
    }

    pub fn into_output(self) -> (Vec<PClaim>, Acc) {
        self.out.expect("TypedStage2Driver completed")
    }
}

/// Reconstruct `accOut` of a child `stage2A` proof from its expanded `62,208 B` `front` (where `h[0]` was restored by
/// `kind == 2` repeats and `h[1]` is `kind == 3` zero-initialized) and its `3,217`-query `tr` (`Lvm6RideAdv2.deriveLine`).
pub fn acc_out_from_stage2a(front: &[u8], tr: &fs6::Trace) -> Acc {
    use fs6::schedule::{STAGE2A_PH, Stage2Rider};
    let sh = &fs6::params::P17_EVERY;
    assert_eq!(front.len(), fs6::params::EVERY_FRONT_RAW);
    assert_eq!(tr.len(), sh.qs);

    let acc_in = Acc::from_hdr(&(0..=PHI_VARS).map(|k| fs6::codec::get_e(&front[120 + 16 * k..])).collect::<Vec<_>>());
    let chi_at = |idx: usize| -> F128 { F128::from_limbs(fs6::codec::chi(&tr[idx].1)) };

    // Walk `6.1` + `stage2a_tree`:
    // After `HDR` (824 B, `q0` + `seed` = queries 0, 1) and `6.1` (`Cap(0)` `sh.levels[0].cap_bytes()`, `B` query 2,
    // `G(17)` 8 B + query 3, `D(21)` queries 4..25, plus 16 B), `stage2a_tree` begins at `q = 25`.
    let mut off = sh.hdr_len() + sh.levels[0].cap_bytes() + 8 + 16;
    let mut q = 25usize;

    // Tree head: K(4), G(5), D(16), E(8), G(1), E(21), G(3), D(4).
    off += 4 * 8;
    off += 8;
    q += 1 + (sh.log_blocks as usize - 1);
    off += 8 * 16 + 8;
    q += 1;
    off += 21 * 16 + 8;
    q += 1 + 4;

    // Preamble: 20 x G(1), 12 x G(1), E(25), G(4), D(6), E(1), 17 x G(1).
    let sp_log = sh.kappa_s as usize;
    off += X_VARS * 8;
    q += X_VARS;
    off += sp_log * 8;
    q += sp_log;
    off += 25 * 16 + 8;
    q += 1 + 6;
    off += 16 + (sp_log + 5) * 8;
    q += sp_log + 5;

    let mut r_x = Vec::with_capacity(X_VARS);
    let mut r_y = Vec::with_capacity(Y_VARS);
    let mut vs_off = None;
    let mut h_off = None;
    let mut kappa_q = None;
    let mut t_q = None;

    for l in 0..24usize {
        // Layer head: E(47), G(6), 14 x R(2, 2).
        off += 47 * 16 + 8;
        q += 1;
        for _ in 0..(sh.kappa - 4) as usize {
            off += 2 * 16 + 8;
            q += 1;
        }
        let n_host = if l == 0 { 11 } else { 9 };
        for h in 0..n_host {
            for s in &STAGE2A_PH {
                if s.layer == l && s.h0 == h {
                    off += 8;
                    q += 1;
                }
            }
            let deg = if l == 0 {
                3
            } else {
                let mut d = if h < 6 { 3 } else { 2 };
                for s in &STAGE2A_PH {
                    if s.layer == l && s.h0 <= h && h < s.h0 + s.n {
                        d = d.max(s.r.deg());
                    }
                }
                d
            };
            off += deg * 16 + 8;
            let chal = chi_at(q);
            q += 1;
            for s in &STAGE2A_PH {
                if s.layer == l && s.h0 <= h && h < s.h0 + s.n {
                    match s.r {
                        Stage2Rider::Zc => r_x.push(chal),
                        Stage2Rider::Wire => r_y.push(chal),
                        _ => {}
                    }
                }
            }
            for s in &STAGE2A_PH {
                if s.layer == l && s.h0 + s.n == h + 1 && s.k0 + s.n == s.r.len() {
                    match s.r {
                        Stage2Rider::Zc | Stage2Rider::SpL0 | Stage2Rider::SpL1 | Stage2Rider::SpL2
                        | Stage2Rider::SpL3 | Stage2Rider::SpL4 | Stage2Rider::SpL5 => {
                            off += 3 * 16 + 8;
                            q += 1;
                        }
                        Stage2Rider::Wire => {
                            vs_off = Some(off);
                            off += 4 * 16 + 4 * 16;
                            kappa_q = Some(q);
                            off += 2 * 8;
                            q += 2;
                            h_off = Some(off);
                            off += (PHI_VARS + 1) * 16;
                            t_q = Some(q);
                            off += 8;
                            q += 1;
                        }
                        Stage2Rider::SpEnd => off += 64 * 16,
                        Stage2Rider::SpOut => off += 16,
                        Stage2Rider::Link => off += 4 * 16,
                    }
                }
            }
        }
        let inflight = STAGE2A_PH
            .iter()
            .filter(|s| s.layer == l && s.k0 + s.n < s.r.len())
            .count();
        let close_vals = if l == 0 { 3 + inflight } else { 2 + inflight };
        off += close_vals * 16 + 8;
        q += 1;
    }

    assert_eq!((r_x.len(), r_y.len()), (X_VARS, Y_VARS));
    let vs_off = vs_off.expect("Wire vs_off");
    let h_off = h_off.expect("Wire h_off");
    assert_eq!(h_off - vs_off, 144, "Lvm6RideAdv2.deriveLine: vs is 144 B before h");
    let kq = kappa_q.expect("Wire kappa_q");
    let tq = t_q.expect("Wire t_q");

    let kappa = [chi_at(kq), chi_at(kq + 1)];
    let t = chi_at(tq);
    let vs: [F128; 4] = std::array::from_fn(|i| F128::from_limbs(fs6::codec::get_e(&front[vs_off + 16 * i..])));
    let mut h: Vec<F128> = (0..=PHI_VARS)
        .map(|k| F128::from_limbs(fs6::codec::get_e(&front[h_off + 16 * k..])))
        .collect();
    // Both `h[0]` and `h[1]` are `kind == 3` derived words (`Lvm6RideAdv2.deriveLine` sets `h[0] = accIn.y`).
    h[0] = acc_in.y;
    let at_b = eq_table(&kappa).iter().zip(&vs).fold(F128::ZERO, |a, (&e, &m)| a + e * m);
    let rest: F128 = h[2..].iter().copied().sum();
    h[1] = at_b + h[0] + rest;

    let b: Vec<F128> = kappa.iter().chain(&r_x).chain(&r_y).copied().collect();
    Acc {
        pt: acc_in.pt.iter().zip(&b).map(|(&a, &bv)| a + t * (a + bv)).collect(),
        y: poly_eval(&h, t),
    }
}

// ------------------------------------------------------------------------------------- H6: shape B's §6.4a over Q2

/// H6 (`h6-work/SPEC-B.md` §3.3): a region of `Q2 = Q ⊕ Q` on shape B's stack: copy `c`'s word `base + i` (`base`
/// carries the copy bit `2^21·c`) is stack word `stack0 + i`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegB {
    pub src: Src,
    pub base: usize,
    pub log: usize,
    pub stack0: usize,
}

/// Hoisted toggle (`LVM6_TYPED_PF=1`, default `0`) for software prefetches in sparse matrix scans
/// (EPYC 9R14 ABBA confirmed prefetching regresses, so default is off).
#[inline]
fn typed_prefetch() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("LVM6_TYPED_PF").is_some_and(|v| v == "1"))
}

/// `Q2`'s committed regions (`com`, `ks`, `sflat`, `sigma`) on shape B's stack: each of `Q`'s, per copy, at its
/// relocated target (`r3core::layout::b::reloc`).
///
/// l33 (`fs6::params::B_SWAP`): `com` and `STREAM` are no longer one run per copy, so a region of more than `2^16`
/// words is cut into aligned pieces (l35 uses 2^15 for the flat stream and 2^16 otherwise); a piece with no place is unreferenced and zero in the
/// assignment, and has no term. The weight is the same sum of `eq` products over more terms.
pub fn regions_b(circ: &Circuit) -> Vec<RegB> {
    const PIECE: usize = 16;
    /// Words `k .. k + 2^log` of copy `c`'s region `r`: one aligned run of the stack, nothing (unplaced), or, D2, two
    /// halves: copy 1's `Y` words on the sponge rows `3584 … 4095` are copy 0's cells (`layout::b::dup_addr`, Lean
    /// `Lvm6NodeBReloc.vB`), so a region across row 3584 of half 1 is cut there (pieces of `2^9` words at least).
    fn piece(c: usize, r: &crate::circuit::TReg, k: usize, log: usize, v: &mut Vec<RegB>) {
        let n = 1usize << log;
        match (r3core::layout::b::reloc_opt(c, r.stack_idx(k)), r3core::layout::b::reloc_opt(c, r.stack_idx(k + n - 1))) {
            (None, None) => {}
            (Some(s0), Some(s1)) if s1 == s0 + n - 1 => {
                assert_eq!(s0 % n, 0, "region {r:?} words {k}..{} stay aligned", k + n);
                v.push(RegB { src: r.src, base: r.base + k + (c << Y_VARS), log, stack0: s0 });
            }
            (Some(_), Some(_)) if log > 8 && r.src == Src::Ks => {
                piece(c, r, k, log - 1, v);
                piece(c, r, k + n / 2, log - 1, v);
            }
            (a, b) => panic!("region {r:?} words {k}..{}: {a:?} … {b:?} is neither one run nor unplaced", k + n),
        }
    }
    let mut v = Vec::new();
    for c in 0..2 {
        for r in circ.regs.iter().filter(|r| r.src.committed()) {
            if r.log > PIECE {
                for k in 0..1usize << (r.log - PIECE) {
                    piece(c, r, k << PIECE, PIECE, &mut v);
                }
            } else {
                piece(c, r, 0, r.log, &mut v);
            }
        }
        // RF8 (Lean `accCell`, `virtE_acc_split`): the copy's committed accumulator point, `PUB` lanes 15 … 100, at
        // stream words `51,840 + lane` of the copy's stream lane: six aligned pieces
        if fs6::params::B_ACC8 {
            let p = acc_pub_region(circ);
            for (k, log) in ACC_PIECES {
                let stack0 = r3core::layout::b::stream_base(c) + fs6::params::ACC_STREAM0 + k;
                assert!((p.base + k) % (1 << log) == 0 && stack0 % (1 << log) == 0, "an accumulator piece is aligned");
                v.push(RegB { src: Src::Pub, base: p.base + k + (c << Y_VARS), log, stack0 });
            }
        }
    }
    v
}

/// RF8: the `PUB` lanes `[15, 101)` of a copy's accumulator point as aligned pieces `(first lane, log)`:
/// `[15]`, `[16, 32)`, `[32, 64)`, `[64, 96)`, `[96, 100)`, `[100]`.
pub const ACC_PIECES: [(usize, usize); 6] = [(15, 0), (16, 4), (32, 5), (64, 5), (96, 2), (100, 0)];
const _: () = assert!(fs6::params::ACC_LANE0 == 15 && fs6::params::ACC_LANES == 86 && fs6::params::ACC_STREAM0 % 128 == 0);

/// The deployed typed layout has one public region. Its first 103 words hold the header.
fn acc_pub_region(circ: &Circuit) -> &crate::circuit::TReg {
    let mut regs = circ.regs_of(Src::Pub);
    let region = regs.next().expect("the typed layout has a public region");
    assert!(
        regs.next().is_none() && region.log == 10 && region.base.is_multiple_of(region.len()),
        "public region disagrees with TyLayOk"
    );
    region
}

/// `Q2`'s region weight of source `s` at a shape-B stack point `pt ∈ E^23` (Lean `regClaimE` over `Q2`).
pub fn region_weight_at_b(regs: &[RegB], s: Src, ry: &[F128], pt: &[F128]) -> F128 {
    use crate::circuit::{eq2, eq_bits};
    assert_eq!((ry.len(), pt.len()), (Y_VARS + 1, r3core::layout::b::STACK_LOG));
    regs.iter().filter(|g| g.src == s).fold(F128::ZERO, |a, g| {
        a + eq2(&ry[..g.log], &pt[..g.log]) * eq_bits(&ry[g.log..], g.base >> g.log) * eq_bits(&pt[g.log..], g.stack0 >> g.log)
    })
}

/// The smallest aligned block `(off, μ)` of shape B's stack holding `s`'s targets.
pub fn region_block_b(regs: &[RegB], s: Src) -> (usize, usize) {
    let rs: Vec<&RegB> = regs.iter().filter(|g| g.src == s).collect();
    assert!(!rs.is_empty(), "no {s:?} region");
    let lo = rs.iter().map(|g| g.stack0).min().unwrap();
    let hi = rs.iter().map(|g| g.stack0 + (1 << g.log)).max().unwrap() - 1;
    let mut mu = rs.iter().map(|g| g.log).max().unwrap();
    while lo >> mu != hi >> mu {
        mu += 1;
    }
    (lo >> mu, mu)
}

/// `F(t_x, t_y) = (1 − t_x)(1 − t_y) + t_x·t_y`: `M̃2_o(r_x, r_y) = F·M̃_o(r_x[..20], r_y[..21])`.
pub fn copy_factor(tx: F128, ty: F128) -> F128 {
    (F128::ONE + tx) * (F128::ONE + ty) + tx * ty
}

/// What shape B's §6.4a leaves (direct `S_flat` region claim; `t_y := t_x`, no matrix values, no `κ`, no line fold).
pub struct TypedOutB {
    pub w_slices: [F128;16],
    /// RF6: the planes' part of the region total at `r_y ‖ t_x` (Lean `wBitEval`), the one scalar sent for them.
    pub v_w: F128,
    /// One stack claim for the sum of `S_flat`, `σ′`, `com` and `KS`.
    pub claims: Vec<PClaim>,
    /// Child B's `(p_B, y_B)` (`no-fold`: V₁₆ checks `Φ_Q(accIn.pt) = accIn.y` and computes `y_B = Φ_Q(p_B)`).
    pub acc_out: Acc,
    pub r_x: Vec<F128>,
    /// The wiring's point `r_y ∈ E^21` and then `t_x` (the copy coordinate, `r_x`'s last).
    pub r_y: Vec<F128>,
    pub gamma: F128,
    /// The wiring sumcheck's end claim `Φ_γ(r_x, r_y)·z̃_{t_x}(r_y)` (never sent).
    pub wire_fin: F128,
    pub regions: [F128; 4],
    pub times: Vec<(&'static str, f64)>,
    /// L6/C12: the Hotwire lookup's part of §6.4a, if any.
    pub hot: Option<HotOut>,
}

/// C12, dev (soundness tests, never in a shipped proof): `1` if `LVM6_HOT_TAMPER` names this message (`scom`, `m`;
/// r3mb's `row`, `slice`), else 0: the prover sends the message plus 1 and goes on honestly (grinding on the altered
/// bytes), so that the verifier must reject by a check.
pub fn hot_tamper(what: &str) -> F128 {
    match std::env::var("LVM6_HOT_TAMPER") {
        Ok(v) if v == what => {
            eprintln!("hot: TAMPERED message ({what})");
            F128::ONE
        }
        _ => F128::ZERO,
    }
}

/// C12 (`fs6::params::B_HOTWIRE`): the Hotwire lookup's index side as a caller ([`prove_typed_b`]'s `hot`) gives it
/// from the link group's draws.
pub struct HotIndex {
    /// The read sum's committed part `Σ_u eq(τ, u)·(v(u) + γ_h·a(u))` (sent; a stack claim) and the public
    /// `Σ_u eq(τ, u)·s(u)` (the separators).
    pub s_com: F128,
    pub s_pub: F128,
    /// Over the `2^HOT_W` entries: `access(j) = Σ_u eq(τ, u)·[σ(u) = j]`, the seeds' values `M(j)`, and the public
    /// part `γ_h·idx(j) + γ₂·sep(j)` of `M_γ`.
    pub access: Vec<F128>,
    pub m: Vec<F128>,
    pub pubv: Vec<F128>,
}

/// C12: what §6.4a leaves of the lookup: the link draws (`τ_hot ∈ E^HOT_M`, `γ_h`, `γ₂`), `ρ`, the index point
/// `r_j = r_y[..HOT_W]`, `access(r_j)`, `M(r_j)` (sent) and `M_γ(r_j)`.
#[derive(Clone, Debug)]
pub struct HotOut {
    pub link: Vec<F128>,
    pub rho: F128,
    pub r_j: Vec<F128>,
    pub access: F128,
    pub m: F128,
    pub mgam: F128,
    pub s_com: F128,
}

/// §6.4a's scalars at shape B (`2·21 + 2 + 2·21 + 16 = 102`: zerocheck rounds, `abc₀`, `abc₁`, wiring rounds, plane
/// slices; RF6: `v_W` in the slices' place, 87) and draws (`21 + 21 + 1 + 21 = 64`: `τ`, zerocheck, `γ`, wiring).
pub const TYB_PLANES: usize = if fs6::params::B_FROB6 { 1 } else { 16 };
/// RF7: the rounds ride the sponge core's; §6.4a is `v_W` alone, with no draw.
pub const TYB_SENT: usize = if fs6::params::B_RIDE7 { 1 } else { 2 * (X_VARS + 1) + 2 + 2 * Y_VARS + TYB_PLANES };
pub const TYB_DRAWS: usize = if fs6::params::B_RIDE7 { 0 } else { 2 * (X_VARS + 1) + 1 + Y_VARS };

/// `h = Φ_Q ∘ ℓ`, `ℓ(t) = a + t·(a + b)`, of degree `PHI_VARS`, by its coefficients. `ya = Φ_Q(a) = h(0)` and
/// `yb = Φ_Q(b) = h(1)` are known to the caller.
///
/// `line-top` (PATCHES.md): `h` was interpolated from its values at `t = 0 … 43`, all by [`Circuit::phi_q_many`]
/// (six vectors of eight points). Now `h(0)`, `h(1)` are given and the two leading coefficients come from
/// [`Circuit::phi_top`]'s constants (`h_43 = Π d·Σ c`, `h_42 = Σ_i Π_{j≠i} d_j·(Σ c·(1 + a_i) + Σ c·bit_i)`,
/// `d = a + b`), so only `t = 2 … 41` are evaluated (five vectors). `g = h + h_43·t^43 + h_42·t^42` has degree 41
/// and is interpolated from `t = 0 … 41`. Every value is the same field element, so `h` is the same polynomial.
/// Dev: `LVM6_PHI=line44` evaluates all 44 points as before.
#[inline(never)]
pub fn line_poly(circ: &Circuit, a: &[F128], b: &[F128], ya: F128, yb: F128) -> Vec<F128> {
    let n = PHI_VARS;
    assert_eq!((a.len(), b.len()), (n, n));
    let line = |t: F128| -> Vec<F128> { a.iter().zip(b).map(|(&a, &b)| a + t * (a + b)).collect() };
    if std::env::var_os("LVM6_PHI").is_some_and(|v| v == "line44") {
        let xs: Vec<F128> = (0..=n as u64).map(|i| F128::new(i, 0)).collect();
        let ys = circ.phi_q_many(&xs.iter().map(|&t| line(t)).collect::<Vec<_>>());
        return interpolate(&xs, &ys);
    }
    let top = circ.phi_top();
    let d: Vec<F128> = a.iter().zip(b).map(|(&a, &b)| a + b).collect();
    // Π_{j≠i} d_j by prefix and suffix products (no inverse: a `d_i` may be zero)
    let mut pre = vec![F128::ONE; n + 1];
    for i in 0..n {
        pre[i + 1] = pre[i] * d[i];
    }
    let (mut suf, mut h_low) = (F128::ONE, F128::ZERO);
    for i in (0..n).rev() {
        h_low += pre[i] * suf * (top.c * (F128::ONE + a[i]) + top.bits[i]);
        suf *= d[i];
    }
    let h_top = top.c * pre[n];
    let xs: Vec<F128> = (0..n as u64 - 1).map(|i| F128::new(i, 0)).collect();
    let mut ys = vec![ya, yb];
    ys.extend(circ.phi_q_many(&xs[2..].iter().map(|&t| line(t)).collect::<Vec<_>>()));
    for (y, &t) in ys.iter_mut().zip(&xs) {
        let t42 = (0..n - 1).fold(F128::ONE, |p, _| p * t);
        *y += t42 * (h_low + t * h_top);
    }
    let mut h = interpolate(&xs, &ys);
    h.extend([h_low, h_top]);
    h
}

/// H6 shape B's §6.4a over `Q2 = Q ⊕ Q`, without materializing `Q2`: `z_a`, `z_b` the copies' words (each copy's
/// P17 witness), `acc_a` = `HDR.accIn`, `acc_b` child B's `accOut` (its `pt` sent right after `HDR`).
///
/// `t_y := t_x` (Lean `Lvm6PhBTySpec.typedProgB`): the wiring runs its 21 rounds over `y` on the copies' words
/// combined at the zerocheck's copy coordinate `t_x`, and there is no round for the copy bit of `y`. Nothing is sent
/// about the matrices: the verifier evaluates `d = Σ_o g_o·Φ_Q(o ‖ r_x ‖ r_y)` (`g = 1, γ, γ², γ²`) itself and takes
/// the region total as `fin·d⁻¹` less the public and plane parts, so there are no `κ` groups either.
pub fn prove_typed_b<S: Search>(
    ps: &mut ProverState<F128, S>,
    circ: &Circuit,
    z_a: &[F64],
    z_b: &[F64],
    acc_a: &Acc,
    acc_b: &Acc,
    hot: Option<&dyn Fn(&[F128]) -> HotIndex>,
    plane_values: &dyn Fn(&[F128]) -> ([F128; 16], F128),
) -> TypedOutB {
    assert!(hot.is_none() && !fs6::params::B_HOTWIRE, "shape B's 21-round wiring has no Hotwire index side");
    assert!(!fs6::params::B_RIDE7, "RF7: shape B's typed phase rides the sponge core's rounds (ride_typed_b)");
    let mut tx = Tx::on(ps, &[]);
    typed_b_run(&mut tx, circ, z_a, z_b, acc_a, acc_b, plane_values)
}

/// [`prove_typed_b`] on `tx`: on the transcript, or (RF7) on a ride ([`ride_typed_b`]), where `τ` and `γ` come from
/// the host, the rounds' messages and `A, B, C` and the wiring's end value go to it, and `v_W` is the caller's to send.
fn typed_b_run<S: Search>(
    tx: &mut Tx<S>,
    circ: &Circuit,
    z_a: &[F64],
    z_b: &[F64],
    acc_a: &Acc,
    acc_b: &Acc,
    plane_values: &dyn Fn(&[F128]) -> ([F128; 16], F128),
) -> TypedOutB {
    assert_eq!((acc_a.pt.len(), acc_b.pt.len()), (PHI_VARS, PHI_VARS));
    assert_eq!((z_a.len(), z_b.len()), (1 << Y_VARS, 1 << Y_VARS));
    let ride = tx.ride;
    let mut times = Vec::new();
    let mut clock = std::time::Instant::now();
    let mut lap = |name: &'static str| {
        times.push((name, clock.elapsed().as_secs_f64()));
        clock = std::time::Instant::now();
    };

    // rows 1–3: the zerocheck over 2^21 slots (copy B's slots `x + 2^20`)
    let tau: Vec<F128> = match ride {
        // RF7: `τ = p₁ ‖ τ'`, the host's layer-0 challenges and five fresh draws
        Some(link) => match link.hear() {
            ToRider::Start(tau) => tau,
            _ => panic!("RF7: a ride starts with τ"),
        },
        None => (0..X_VARS + 1).map(|_| tx.ground(G_TAU)).collect(),
    };
    assert_eq!(tau.len(), X_VARS + 1);
    // `relation-late`: both copies' witnesses (`witness_linked`) are checked here
    let paged = use_r3typed_paged() && use_zc_v2() && tau.len() >= 13;
    let (r_x, abc) = if paged {
        let local_plan;
        let plan = match MATRIX_PLAN.get().filter(|m| m.circ == circ as *const Circuit as usize) {
            Some(m) => m,
            None => {
                local_plan = matrix_plan_of(circ);
                &local_plan
            }
        };
        let (p_abc, sums5) = mat_abc_copies_paged(plan, &[z_a, z_b], &tau[1..], true);
        zerocheck_paged(tx, plan, p_abc, &tau, sums5)
    } else {
        let ([ma, mb, mc], first) = mat_abc_copies(circ, &[z_a, z_b], &tau[1..], true);
        zerocheck(tx, ma, mb, mc, &tau, first)
    };
    let t_x = r_x[X_VARS];
    // rows 4–7: the wiring over 2^21 words of `(1 + t_x)·z_a + t_x·z_b`, against `u₀` (`Q`'s batched matrices at `r_x`)
    let gamma = match ride {
        // RF7: the host sends `A, B, C` (the zerocheck's claim is one of two in its round's) and draws `γ`
        Some(link) => {
            link.tell(FromRider::Abc(abc));
            lap("zerocheck");
            match link.hear() {
                ToRider::Gamma(g) => g,
                _ => panic!("RF7: A, B, C are answered by γ"),
            }
        }
        None => {
            // `abc2`: the verifier derives `abc₂ = fin + abc₀·abc₁`
            abc[..2].iter().for_each(|&v| tx.send(v));
            lap("zerocheck");
            tx.ground(G_GAMMA)
        }
    };
    let g = mat_weights(gamma);
    let eqx = eq_table(&r_x[..X_VARS]);
    let (wa, wb) = (F128::ONE + t_x, t_x);
    let claim = abc[0] + gamma * abc[1] + g[2] * abc[2];
    let u0 = if use_zero_colvals() { wiring_u_merged(circ, &g, &eqx, None).0 } else { wiring_u_par(circ, &g, &eqx, None).0 };
    drop(eqx);
    let (mut r_y, wire_fin) = product_sumcheck_copies(tx, u0, z_a, z_b, [wa, wb], claim, G_WIRE, None);
    assert_eq!(r_y.len(), Y_VARS);
    if let Some(link) = ride {
        // RF7: the wiring's end value is sent by the host (`w_fin`, after the slot rounds)
        link.tell(FromRider::End(wire_fin));
    }
    let eqy = ColumnEq::new(&r_y);
    // the copies' region values combine at `t_x`, as the words do
    let (ya, yb) = (wa, wb);
    let regions = {
        use primitives::field::{F64x8, F128x8, Prod8};
        const CH: usize = TILE_Y;
        let mut jobs: Vec<(usize, usize, usize)> = Vec::new();
        for (kind, s) in [Src::Com, Src::Sflat, Src::Sigma, Src::Ks].into_iter().enumerate() {
            for r in circ.regs_of(s) {
                let mut off = 0;
                while off < r.len() {
                    let end = (off + CH - (r.base + off)%CH).min(r.len());
                    jobs.push((kind, r.base + off, r.base + end));
                    off = end;
                }
            }
        }
        parallel::fold_reduce(
            jobs.len(),
            || [F128::ZERO; 4],
            |acc, idx| {
                let (kind, lo, hi) = jobs[idx];
                let (eqs, scale) = eqy.part(lo, hi);
                let za = &z_a[lo..hi];
                let zb = &z_b[lo..hi];
                let (ec, er) = eqs.as_chunks::<8>();
                let (ac, ar) = za.as_chunks::<8>();
                let (bc, br) = zb.as_chunks::<8>();
                let (mut sa, mut sb) = (Prod8::ZERO, Prod8::ZERO);
                for ((e, a), b) in ec.iter().zip(ac).zip(bc) {
                    let ev = F128x8::from_array(e);
                    sa ^= ev.mul_base_unreduced(F64x8::from_array(a));
                    sb ^= ev.mul_base_unreduced(F64x8::from_array(b));
                }
                let mut sum_a = sa.reduce();
                let mut sum_b = sb.reduce();
                for ((&e, &a), &b) in er.iter().zip(ar).zip(br) {
                    sum_a += e.mul_base(a);
                    sum_b += e.mul_base(b);
                }
                acc[kind] += scale * (ya * sum_a + yb * sum_b);
            },
            |mut a, b| {
                for i in 0..4 {
                    a[i] += b[i];
                }
                a
            },
        )
    };
    // RF8: the copies' committed accumulator points (`PUB` lanes 15 … 100: stream cells of the stack, `regions_b`)
    let acc_region = if fs6::params::B_ACC8 {
        let p = acc_pub_region(circ);
        let (lo, hi) = (eq_table(&r_y[..p.log]), crate::circuit::eq_bits(&r_y[p.log..], p.base >> p.log));
        let lanes = fs6::params::ACC_LANE0..fs6::params::ACC_LANE0 + fs6::params::ACC_LANES;
        hi * lanes.fold(F128::ZERO, |s, l| s + lo[l] * (ya.mul_base(z_a[p.base + l]) + yb.mul_base(z_b[p.base + l])))
    } else {
        F128::ZERO
    };
    let region_sum = regions.iter().fold(acc_region, |a, &x| a + x);
    drop(eqy);
    // downstream (the region claim's weights, the plane claim) the point is `r_y ‖ t_x`
    r_y.push(t_x);
    // the plane slices at `r_y[..16]` and their part `v_W` of the region total at `r_y ‖ t_x`
    let (w_slices, v_w) = plane_values(&r_y);
    if ride.is_some() {
        // RF7: `v_W` is §6.4a's one scalar, after the sponge link: the caller sends it
    } else if fs6::params::B_FROB6 {
        // RF6: one scalar; the slices stay with the prover (the Frobenius bundle's plane part)
        tx.send(v_w);
    } else {
        for &v in &w_slices {
            tx.send(v);
        }
    }
    lap("wiring");

    // `no-fold`: V₁₆ checks `Φ_Q(a) = y_A` directly and computes `y_B = Φ_Q(p_B)` itself, so `acc_out` is child B's
    // `(p_B, y_B)`; nothing is drawn or sent
    assert!(ride.is_some() || tx.sent == TYB_SENT, "shape B's §6.4a sends {} scalars", TYB_SENT);
    let acc_out = acc_b.clone();

    let claims = vec![region_claim_b(&regions_b(circ), &r_y, region_sum)];
    lap("claims");
    TypedOutB { w_slices, v_w, claims, acc_out, r_x, r_y, gamma, wire_fin, regions, times, hot: None }
}

/// Where §6.4a sits in a shape-B proof (`fs6::schedule::fixed_parts_b`): its first byte in `BODY` (after `HDR`), its
/// length, and the trace index of its first query (`q₀` and the seed are entries 0 and 1).
pub fn typed_position_b() -> (usize, usize, usize) {
    let sh = &fs6::params::PB;
    let (mut body, mut queries, mut pending, mut in_group) = (0, 2, 0, false);
    for (name, items) in fs6::schedule::fixed_parts_b(sh) {
        let (t, p) = fs6::schedule::tally_from(sh, &items, pending, in_group).expect("shape B's schedule");
        if name == "6.4ty" {
            assert_eq!((t.queries, t.draws), (TYB_DRAWS, TYB_DRAWS), "§6.4a's draws are its ground groups");
            return (body, t.body, queries);
        }
        body += t.body;
        queries += t.queries;
        pending = p;
        for it in &items {
            match it {
                fs6::schedule::Item::G(_) => in_group = true,
                fs6::schedule::Item::B => in_group = false,
                _ => {}
            }
        }
    }
    panic!("no §6.4a in shape B's schedule")
}

/// What [`check_typed_b`] derives.
#[derive(Clone, Debug)]
pub struct TypedCheckB {
    pub r_x: Vec<F128>,
    /// `r_y ‖ t_x`.
    pub r_y: Vec<F128>,
    pub gamma: F128,
    /// The wiring's end claim, as the rounds leave it.
    pub wire_fin: F128,
    /// `d = Φ_Q(0,0 ‖ r_xy) + γ·Φ_Q(1,0 ‖ r_xy) + γ²·(Φ_Q(0,1 ‖ r_xy) + Φ_Q(1,1 ‖ r_xy))` (Lean `phiG4E`).
    pub d: F128,
    /// `y_B = Φ_Q(p_B)`.
    pub y_b: F128,
    /// The plane scalars as sent: the sixteen slices, or (RF6) `v_W` alone.
    pub w_sent: Vec<F128>,
    /// `fin·d⁻¹ + virt`: the committed regions' total at `r_y ‖ t_x` (the stack claim's value before the plane
    /// correction).
    pub region_total: F128,
}

/// Dev (`LVM6_B_CHECK`; never on a timed path): shape B's §6.4a as its verifier runs it (Lean `typedProgB`), from
/// §6.4a's own `BODY` bytes and its draws' answers alone: `body` from §6.4a's first byte, `answers` its `TYB_DRAWS`
/// answers. `pub_a`, `pub_b` are the copies' `PUB` lanes (`pub_b`'s `accIn.y` is replaced by `Φ_Q(p_B)` here),
/// `acc_a` is `HDR.accIn`, `p_b` child B's `accOut.pt`. Every `Φ_Q` value is [`Circuit::phi_q_direct`]'s (entry by
/// entry, none of the prover's tables). Checks `Φ_Q(accIn.pt) = accIn.y` and `d ≠ 0`; the caller compares
/// `region_total` with the stack claim.
pub fn check_typed_b(
    circ: &Circuit,
    body: &[u8],
    answers: &[fs6::Digest],
    pub_a: &[u64],
    pub_b: &[u64],
    acc_a: &Acc,
    p_b: &[F128],
) -> Result<TypedCheckB, String> {
    if answers.len() != TYB_DRAWS || body.len() != 16 * TYB_SENT + 8 * TYB_DRAWS {
        return Err(format!("§6.4a: {} bytes, {} answers", body.len(), answers.len()));
    }
    let (mut off, mut q) = (0usize, 0usize);
    macro_rules! read {
        () => {{
            let v = F128::from_limbs(fs6::codec::get_e(&body[off..]));
            off += 16;
            v
        }};
    }
    macro_rules! draw {
        () => {{
            // the group's nonce (8 bytes), its draw
            off += 8;
            q += 1;
            F128::from_limbs(fs6::codec::chi(&answers[q - 1]))
        }};
    }
    // rows 1–3: τ, the eq rounds (`c₀ = claim + τ_i·(c₁ + c₂)` derived), `abc₂ = fin + abc₀·abc₁`
    let tau: Vec<F128> = (0..X_VARS + 1).map(|_| draw!()).collect();
    let (mut claim, mut r_x) = (F128::ZERO, Vec::with_capacity(X_VARS + 1));
    for &t in &tau {
        let (c1, c2) = (read!(), read!());
        let c = draw!();
        claim = poly_eval(&[claim + t * (c1 + c2), c1, c2], c);
        r_x.push(c);
    }
    let (abc0, abc1) = (read!(), read!());
    let abc2 = claim + abc0 * abc1;
    // rows 4–7: γ, 21 plain rounds (`c₁ = claim + c₂` derived), the plane slices
    let gamma = draw!();
    let g = mat_weights(gamma);
    let mut claim = abc0 + g[1] * abc1 + g[2] * abc2;
    let mut r_y = Vec::with_capacity(Y_VARS + 1);
    for _ in 0..Y_VARS {
        let (c0, c2) = (read!(), read!());
        let c = draw!();
        claim = poly_eval(&[c0, claim + c2, c2], c);
        r_y.push(c);
    }
    let w_sent: Vec<F128> = (0..TYB_PLANES).map(|_| read!()).collect();
    assert_eq!((off, q), (body.len(), TYB_DRAWS));
    typed_end_check(circ, r_x, r_y, gamma, claim, w_sent, pub_a, pub_b, Ok((acc_a, p_b)))
}

/// RF7 dev (`LVM6_B_CHECK`; never on a timed path): shape B's typed end as its verifier runs it (Lean `typedEndB`)
/// from what the walk of §6.3's core derives from the proof's bytes (`keccak_gkr::unpacked::walk_core_ride`): the
/// zerocheck's point `x* = r_x ‖ t_x`, `γ`, the wiring's point `r_y` and its end value `w_fin`; `v_w` is §6.4a's
/// scalar. The rest is [`check_typed_b`]'s.
///
/// RF8 (Lean `typedEndB`): no accumulator check here and no `Φ_Q(p_B)`: `y_b` is the scalar sent after `HDR`, and
/// `virt` is of the headers with zero points (`pub_a`, `pub_b` with lanes 15 … 100 zeroed here; `pub_b`'s `accIn.y`
/// is `y_b`): the points are committed cells and their lanes are part of the regions' total.
pub fn check_typed_end_b(
    circ: &Circuit,
    x_star: &[F128],
    gamma: F128,
    r_y: &[F128],
    w_fin: F128,
    v_w: F128,
    pub_a: &[u64],
    pub_b: &[u64],
    y_b: F128,
) -> Result<TypedCheckB, String> {
    if x_star.len() != X_VARS + 1 || r_y.len() != Y_VARS {
        return Err(format!("the typed end: {} and {} coordinates", x_star.len(), r_y.len()));
    }
    typed_end_check(circ, x_star.to_vec(), r_y.to_vec(), gamma, w_fin, vec![v_w], pub_a, pub_b, Err(y_b))
}

/// The end of [`check_typed_b`]: the six `Φ_Q` values, `Φ_Q(accIn.pt) = accIn.y`, `d ≠ 0`, and the regions' total
/// `fin·d⁻¹ + virt` at `r_y ‖ t_x`. `acc`: `Ok((accIn, p_B))` before RF8; RF8: `Err(y_B)` (four `Φ_Q` values, no
/// accumulator check, `virt` with the two points' lanes zero).
#[allow(clippy::too_many_arguments)]
fn typed_end_check(
    circ: &Circuit,
    r_x: Vec<F128>,
    mut r_y: Vec<F128>,
    gamma: F128,
    claim: F128,
    w_sent: Vec<F128>,
    pub_a: &[u64],
    pub_b: &[u64],
    acc: Result<(&Acc, &[F128]), F128>,
) -> Result<TypedCheckB, String> {
    let g = mat_weights(gamma);
    let t_x = r_x[X_VARS];
    // the six Φ_Q values (RF8: four), each entry by entry
    let sel = |o: usize| -> Vec<F128> {
        [F128::new((o & 1) as u64, 0), F128::new((o >> 1) as u64, 0)].into_iter().chain(r_x[..X_VARS].iter().copied()).chain(r_y.iter().copied()).collect()
    };
    let mut pts: Vec<Vec<F128>> = (0..4).map(sel).collect();
    if let Ok((acc_a, p_b)) = acc {
        pts.extend([acc_a.pt.clone(), p_b.to_vec()]);
    }
    let phi: Vec<F128> = std::thread::scope(|sc| {
        let hs: Vec<_> = pts.iter().map(|p| sc.spawn(move || circ.phi_q_direct(p))).collect();
        hs.into_iter().map(|h| h.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).collect()
    });
    let d = phi[0] + g[1] * phi[1] + g[2] * phi[2] + g[3] * phi[3];
    let (mut pub_a, mut pub_b) = (pub_a.to_vec(), pub_b.to_vec());
    let y_b = match acc {
        Ok((acc_a, _)) => {
            if phi[4] != acc_a.y {
                return Err("§6.4a: Φ_Q(accIn.pt) ≠ accIn.y".into());
            }
            phi[5]
        }
        Err(y_b) => {
            // RF8: the points' lanes are not public words
            for l in fs6::params::ACC_LANE0..fs6::params::ACC_LANE0 + fs6::params::ACC_LANES {
                (pub_a[l], pub_b[l]) = (0, 0);
            }
            y_b
        }
    };
    if d == F128::ZERO {
        return Err("§6.4a: the batched matrices vanish at (r_x, r_y)".into());
    }
    // copy B's `PUB` with `accIn.y := y_B` (lanes `15 + 2·43`, `16 + 2·43`)
    let k = (120 + 16 * PHI_VARS) / 8;
    (pub_b[k], pub_b[k + 1]) = (y_b.c0, y_b.c1);
    let virt = (F128::ONE + t_x) * circ.virt(&r_y, &pub_a) + t_x * circ.virt(&r_y, &pub_b);
    let region_total = claim * d.inv() + virt;
    r_y.push(t_x);
    Ok(TypedCheckB { r_x, r_y, gamma, wire_fin: claim, d, y_b, w_sent, region_total })
}

/// All committed Q2 sources have coefficient one in the deferred wiring equation.
fn region_claim_b(regs: &[RegB], r_y: &[F128], value: F128) -> PClaim {
    let terms = regs
        .iter()
        .map(|g| {
            let hi = crate::circuit::eq_bits(&r_y[g.log..], g.base >> g.log);
            (g.stack0, r_y[..g.log].to_vec(), hi)
        })
        .collect();
    PClaim::points("typed region sum", 0, r3core::layout::b::STACK_LOG, value, terms)
}

#[cfg(test)]
mod idea050_tests {
    use super::*;
    use fs6::oracle::Local;
    use primitives::transcript::Pool;

    fn test_oracle() -> &'static Local {
        static O: std::sync::OnceLock<Local> = std::sync::OnceLock::new();
        O.get_or_init(|| Local::keyed(&[0x5A; 32]))
    }

    struct SplitMix(u64);
    impl SplitMix {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }
        fn f128(&mut self) -> F128 {
            F128::new(self.next(), self.next())
        }
        fn f64(&mut self) -> F64 {
            F64(self.next())
        }
    }

    #[test]
    fn zerocheck_v2_matches_v1_bit_exact() {
        let o = test_oracle();
        for &n_vars in &[6usize, 14usize] {
            let len = 1usize << n_vars;
            let mut rng = SplitMix(0x1050_0001 ^ n_vars as u64);
            let a: Vec<F128> = (0..len).map(|_| rng.f128()).collect();
            let b: Vec<F128> = (0..len).map(|_| rng.f128()).collect();
            let c: Vec<F128> = a.iter().zip(&b).map(|(&x, &y)| x * y).collect();
            let tau: Vec<F128> = (0..n_vars).map(|_| rng.f128()).collect();

            let first_v1 = zc_sums(&a, &b, &c, &eq_table(&tau[1..]));
            let eq2 = eq_table(&tau[2..]);
            let first_v2 = zc_quads(&a, &b, &eq2, 0, len / 4);

            let mut ps1 = ProverState::<F128, Pool>::v6(fs6::Transcript::start(o, &[0x11; 64]));
            let (rx1, abc1) = {
                let mut tx = Tx::on(&mut ps1, &[]);
                zerocheck(&mut tx, a.clone(), b.clone(), c.clone(), &tau, ZcFirst::V1(first_v1))
            };
            let (bytes1, _) = ps1.into_v6();

            let mut ps2 = ProverState::<F128, Pool>::v6(fs6::Transcript::start(o, &[0x11; 64]));
            let (rx2, abc2) = {
                let mut tx = Tx::on(&mut ps2, &[]);
                zerocheck(&mut tx, a, b, c, &tau, ZcFirst::V2(first_v2))
            };
            let (bytes2, _) = ps2.into_v6();

            assert_eq!(rx1, rx2, "zerocheck rx mismatch at n_vars={n_vars}");
            assert_eq!(abc1, abc2, "zerocheck abc mismatch at n_vars={n_vars}");
            assert_eq!(bytes1, bytes2, "zerocheck transcript bytes mismatch at n_vars={n_vars}");
        }
    }

    #[test]
    fn wiring_sumcheck_v2_matches_v1_bit_exact() {
        let o = test_oracle();
        for &n_vars in &[6usize, 14usize] {
            let len = 1usize << n_vars;
            let mut rng = SplitMix(0x1050_0002 ^ n_vars as u64);
            let u: Vec<F128> = (0..len).map(|_| rng.f128()).collect();
            let z: Vec<F64> = (0..len).map(|_| rng.f64()).collect();
            let claim: F128 = u.iter().zip(&z).fold(F128::ZERO, |acc, (&ui, &zi)| acc + ui.mul_base(zi));

            let first_v1 = sums_base(&u, &z);
            let first_v2 = sums_base_v2(&u, &z);

            let mut ps1 = ProverState::<F128, Pool>::v6(fs6::Transcript::start(o, &[0x22; 64]));
            let (ry1, s1) = {
                let mut tx = Tx::on(&mut ps1, &[]);
                product_sumcheck_base(&mut tx, u.clone(), &z, claim, G_WIRE, Some(WireFirst::V1(first_v1)))
            };
            let (bytes1, _) = ps1.into_v6();

            let mut ps2 = ProverState::<F128, Pool>::v6(fs6::Transcript::start(o, &[0x22; 64]));
            let (ry2, s2) = {
                let mut tx = Tx::on(&mut ps2, &[]);
                product_sumcheck_base(&mut tx, u, &z, claim, G_WIRE, Some(WireFirst::V2(first_v2)))
            };
            let (bytes2, _) = ps2.into_v6();

            assert_eq!(ry1, ry2, "wiring ry mismatch at n_vars={n_vars}");
            assert_eq!(s1, s2, "wiring s(ry) mismatch at n_vars={n_vars}");
            assert_eq!(bytes1, bytes2, "wiring transcript bytes mismatch at n_vars={n_vars}");
        }
    }

    #[test]
    fn copies_sumcheck_v2_matches_v1_bit_exact() {
        let o = test_oracle();
        for &n_vars in &[6usize, 12usize] {
            let len = 1usize << n_vars;
            let mut rng = SplitMix(0x1050_0003 ^ n_vars as u64);
            let u0: Vec<F128> = (0..len).map(|_| rng.f128()).collect();
            let za: Vec<F64> = (0..len).map(|_| rng.f64()).collect();
            let zb: Vec<F64> = (0..len).map(|_| rng.f64()).collect();
            let w = [rng.f128(), rng.f128()];
            let ca: F128 = u0.iter().zip(&za).fold(F128::ZERO, |acc, (&u, &z)| acc + u.mul_base(z));
            let cb: F128 = u0.iter().zip(&zb).fold(F128::ZERO, |acc, (&u, &z)| acc + u.mul_base(z));
            let claim = w[0] * ca + w[1] * cb;

            let mut ps1 = ProverState::<F128, Pool>::v6(fs6::Transcript::start(o, &[0x33; 64]));
            let r1 = {
                let mut tx = Tx::on(&mut ps1, &[]);
                product_sumcheck_copies_with(&mut tx, u0.clone(), &za, &zb, w, claim, G_WIRE, None, false)
            };
            let (bytes1, _) = ps1.into_v6();

            let mut ps2 = ProverState::<F128, Pool>::v6(fs6::Transcript::start(o, &[0x33; 64]));
            let r2 = {
                let mut tx = Tx::on(&mut ps2, &[]);
                product_sumcheck_copies_with(&mut tx, u0, &za, &zb, w, claim, G_WIRE, None, true)
            };
            let (bytes2, _) = ps2.into_v6();

            assert_eq!(r1, r2, "copies ry mismatch at n_vars={n_vars}");
            assert_eq!(bytes1, bytes2, "copies transcript bytes mismatch at n_vars={n_vars}");
        }
    }

    /// Build a synthetic `X_VARS`-row circuit & valid witness exercising ALL 6 `PageKind`s
    /// (`Empty`, `PureBit`, `LinearK`, `LinearE`, `BaseK`, `FullE`) plus `o == 2`-only columns.
    fn synthetic_all_page_kinds() -> (Circuit, Vec<F64>) {
        use crate::circuit::Ent;
        let mut rng = SplitMix(0x0680_2026);
        let ny = 1usize << Y_VARS;
        let mut z = vec![F64::ZERO; ny];
        let mut ents: Vec<Ent> = Vec::new();
        let mut y_cur = 0u32;

        // Page 0: `Empty` (no entries).

        // Page 1 (`x = 256..512`): `PureBit { y0 = 0 }`, contiguous `y = 0..256`, `z[y] in {0, 1}`.
        let bit_y0 = y_cur;
        for i in 0..PAGE_ROWS {
            let x = (PAGE_ROWS + i) as u32;
            let y = bit_y0 + i as u32;
            z[y as usize] = F64(rng.next() & 1);
            ents.push(Ent { o: 0, x, y, c: F128::ONE });
            ents.push(Ent { o: 1, x, y, c: F128::ONE });
            ents.push(Ent { o: 2, x, y, c: F128::ONE });
        }
        y_cur += PAGE_ROWS as u32;

        // Page 2 (`x = 512..768`): `LinearK` (tag 3, tag 7, generic `K` coefficient, plus zero gap rows).
        let kc = F64(0x1357_9BDF_2468_ACE1);
        for i in (0..PAGE_ROWS).step_by(2) {
            let x = (2 * PAGE_ROWS + i) as u32;
            let (y0, y1, y2) = (y_cur, y_cur + 1, y_cur + 2);
            y_cur += 3;
            let v0 = rng.f64();
            let v1 = rng.f64();
            z[y0 as usize] = v0;
            z[y1 as usize] = v1;
            if i % 6 == 0 {
                // tag 3 (`[2, 2, 2]`): v0 + v1 + v2 = 0
                z[y2 as usize] = v0 + v1;
                ents.push(Ent { o: 2, x, y: y0, c: F128::ONE });
                ents.push(Ent { o: 2, x, y: y1, c: F128::ONE });
                ents.push(Ent { o: 2, x, y: y2, c: F128::ONE });
            } else if i % 6 == 2 {
                // tag 7 (`[2, 2]`): v0 + v0 = 0
                z[y1 as usize] = v0;
                ents.push(Ent { o: 2, x, y: y0, c: F128::ONE });
                ents.push(Ent { o: 3, x, y: y1, c: F128::ONE });
            } else {
                // generic `K` coeff (`ci >= 2`)
                z[y2 as usize] = kc * v0 + v1;
                ents.push(Ent { o: 2, x, y: y0, c: F128::from(kc) });
                ents.push(Ent { o: 2, x, y: y1, c: F128::ONE });
                ents.push(Ent { o: 3, x, y: y2, c: F128::ONE });
            }
        }

        // Page 3 (`x = 768..1024`): `LinearE` (`F128::Y` + full `E \ K` coefficient, plus gaps).
        let ec = F128::new(0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3210);
        for i in (0..PAGE_ROWS).step_by(4) {
            let x = (3 * PAGE_ROWS + i) as u32;
            let (y0, y1) = (y_cur, y_cur + 1);
            y_cur += 2;
            let v0 = rng.f64();
            z[y0 as usize] = v0;
            z[y1 as usize] = v0;
            ents.push(Ent { o: 2, x, y: y0, c: ec });
            ents.push(Ent { o: 3, x, y: y1, c: ec });
        }

        // Page 4 (`x = 1024..1280`): `BaseK` (A * B + C = 0 in `K`, testing tags 1, 4, 6 and generic `K`).
        for i in 0..PAGE_ROWS {
            let x = (4 * PAGE_ROWS + i) as u32;
            let (ya, yb, yc) = (y_cur, y_cur + 1, y_cur + 2);
            y_cur += 3;
            let a = rng.f64();
            let b = rng.f64();
            z[ya as usize] = a;
            z[yb as usize] = b;
            if i % 3 == 0 {
                // tag 1 (`o = 0, 1, 2`, `c = 1`)
                z[yc as usize] = a * b;
                ents.push(Ent { o: 0, x, y: ya, c: F128::ONE });
                ents.push(Ent { o: 1, x, y: yb, c: F128::ONE });
                ents.push(Ent { o: 2, x, y: yc, c: F128::ONE });
            } else if i % 3 == 1 {
                // generic `K` coeff in A
                z[yc as usize] = (kc * a) * b;
                ents.push(Ent { o: 0, x, y: ya, c: F128::from(kc) });
                ents.push(Ent { o: 1, x, y: yb, c: F128::ONE });
                ents.push(Ent { o: 2, x, y: yc, c: F128::ONE });
            } else {
                // tag 4 (`a * 0 = 0`, `c = 0`)
                z[yb as usize] = F64::ZERO;
                ents.push(Ent { o: 0, x, y: ya, c: F128::ONE });
                ents.push(Ent { o: 1, x, y: yb, c: F128::ONE });
            }
        }

        // Page 5 (`x = 1280..1536`): `FullE` (`F128::Y` and `ec` in A, B, C).
        for i in (0..PAGE_ROWS).step_by(2) {
            let x = (5 * PAGE_ROWS + i) as u32;
            let (ya0, ya1, yb, yc0, yc1) = (y_cur, y_cur + 1, y_cur + 2, y_cur + 3, y_cur + 4);
            y_cur += 5;
            let a0 = rng.f64();
            let a1 = rng.f64();
            let b0 = rng.f64();
            let prod = F128::new(a0.0, a1.0).mul_base(b0);
            z[ya0 as usize] = a0;
            z[ya1 as usize] = a1;
            z[yb as usize] = b0;
            z[yc0 as usize] = F64(prod.c0);
            z[yc1 as usize] = F64(prod.c1);
            ents.push(Ent { o: 0, x, y: ya0, c: F128::ONE });
            ents.push(Ent { o: 0, x, y: ya1, c: F128::Y });
            ents.push(Ent { o: 1, x, y: yb, c: F128::ONE });
            ents.push(Ent { o: 2, x, y: yc0, c: F128::ONE });
            ents.push(Ent { o: 3, x, y: yc1, c: F128::Y });
        }

        // Page 17 (`x = 4352..4608`, second `eq_high` block): second `PureBit` page so multi-block reduction is tested.
        let bit_y1 = y_cur;
        for i in 0..PAGE_ROWS {
            let x = (17 * PAGE_ROWS + i) as u32;
            let y = bit_y1 + i as u32;
            z[y as usize] = F64(rng.next() & 1);
            ents.push(Ent { o: 0, x, y, c: F128::ONE });
            ents.push(Ent { o: 1, x, y, c: F128::ONE });
            ents.push(Ent { o: 2, x, y, c: F128::ONE });
        }

        let mut circ = Circuit { regs: Vec::new(), ents, outs: Vec::new(), qlt: Vec::new() };
        circ.normalize();
        (circ, z)
    }

    #[test]
    fn page_typed_zerocheck_matches_baseline_1copy_and_2copy() {
        let o = test_oracle();
        let (circ, z) = synthetic_all_page_kinds();
        let plan = matrix_plan_of(&circ);
        assert_eq!(plan.pages[0], PageKind::Empty);
        assert_eq!(plan.pages[1], PageKind::PureBit { y0: 0 });
        assert_eq!(plan.pages[2], PageKind::LinearK);
        assert_eq!(plan.pages[3], PageKind::LinearE);
        assert_eq!(plan.pages[4], PageKind::BaseK);
        assert_eq!(plan.pages[5], PageKind::FullE);
        assert!(matches!(plan.pages[17], PageKind::PureBit { .. }));

        // 1-copy (Steps 1-15) and 2-copy (Step 16)
        let mut rng = SplitMix(0x0680_ABCD);
        for n_copies in [1usize, 2usize] {
            let zs: Vec<&[F64]> = vec![z.as_slice(); n_copies];
            let n_vars = X_VARS + usize::from(n_copies == 2);
            let tau: Vec<F128> = (0..n_vars).map(|_| rng.f128()).collect();

            let ([ma, mb, mc], first_ref) = mat_abc_copies(&circ, &zs, &tau[1..], true);
            let (paged, sums5) = mat_abc_copies_paged(&plan, &zs, &tau[1..], true);
            if let ZcFirst::V2(ref_s5) = first_ref {
                assert_eq!(sums5, ref_s5, "sums5 mismatch (n_copies={n_copies})");
            }

            let mut ps1 = ProverState::<F128, Pool>::v6(fs6::Transcript::start(o, &[0x68; 64]));
            let (rx1, abc1) = {
                let mut tx = Tx::on(&mut ps1, &[]);
                zerocheck(&mut tx, ma, mb, mc, &tau, first_ref)
            };
            let (bytes1, _) = ps1.into_v6();

            let mut ps2 = ProverState::<F128, Pool>::v6(fs6::Transcript::start(o, &[0x68; 64]));
            let (rx2, abc2) = {
                let mut tx = Tx::on(&mut ps2, &[]);
                zerocheck_paged(&mut tx, &plan, paged, &tau, sums5)
            };
            let (bytes2, _) = ps2.into_v6();

            assert_eq!(rx1, rx2, "paged rx mismatch (n_copies={n_copies})");
            assert_eq!(abc1, abc2, "paged abc mismatch (n_copies={n_copies})");
            assert_eq!(bytes1, bytes2, "paged transcript bytes mismatch (n_copies={n_copies})");
        }
    }

    #[test]
    fn page_typed_detects_non_boolean_purebit_witness() {
        let (circ, mut z) = synthetic_all_page_kinds();
        let plan = matrix_plan_of(&circ);
        // Corrupt row 256 + 13 (word y = 13) on PureBit page 1 to value 2 (non-boolean).
        z[13] = F64(2);
        let mut rng = SplitMix(0x0680_BAD1);
        let tau: Vec<F128> = (0..X_VARS).map(|_| rng.f128()).collect();
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            mat_abc_copies_paged(&plan, &[&z], &tau[1..], true)
        }));
        assert!(res.is_err(), "PureBit non-boolean witness must panic under relation-late");
    }

    #[test]
    fn vd_algebraic_recovery_matches_full_columns_bit_exact() {
        let o = test_oracle();
        let (circ, z) = synthetic_all_page_kinds();
        let mut rng = SplitMix(0x0680_7D7D);
        let r_x: Vec<F128> = (0..X_VARS).map(|_| rng.f128()).collect();
        let gamma = rng.f128();
        assert!(!gamma.is_zero());
        let g = mat_weights(gamma);
        let eqx = eq_table(&r_x);

        let (u_full, first_full, cols_full) = wiring_u_par_with(&circ, &g, &eqx, Some(&z), false);
        let (u_nod, first_nod, cols_nod) = wiring_u_par_with(&circ, &g, &eqx, Some(&z), true);
        assert_eq!(u_full, u_nod, "u(y) must be bit-identical with skip_d=true");
        assert!(cols_nod.len() < cols_full.len(), "cols_no_d must drop o == 2 entries");

        let claim: F128 = u_full.iter().zip(&z).fold(F128::ZERO, |acc, (&ui, &zi)| acc + ui.mul_base(zi));

        let mut ps1 = ProverState::<F128, Pool>::v6(fs6::Transcript::start(o, &[0x7D; 64]));
        let (ry1, s1) = {
            let mut tx = Tx::on(&mut ps1, &[]);
            product_sumcheck_base(&mut tx, u_full, &z, claim, G_WIRE, first_full)
        };
        let (bytes1, _) = ps1.into_v6();

        let mut ps2 = ProverState::<F128, Pool>::v6(fs6::Transcript::start(o, &[0x7D; 64]));
        let (ry2, u_final, s2) = {
            let mut tx = Tx::on(&mut ps2, &[]);
            product_sumcheck_base_uv(&mut tx, u_nod, &z, claim, G_WIRE, first_nod)
        };
        let (bytes2, _) = ps2.into_v6();

        assert_eq!(ry1, ry2);
        assert_eq!(s1, s2);
        assert_eq!(bytes1, bytes2);

        let eqy = ColumnEq::new(&ry1);
        let mats_full = mats_from_columns(&circ, &cols_full, &eqy);
        let mats_rec = mats_from_columns_no_d(&circ, &cols_nod, &eqy, gamma, u_final);
        assert_eq!(mats_full, mats_rec, "recovered [v_A, v_B, v_D, v_W] must be bit-identical");
    }

    #[test]
    fn merged_by_y_and_zero_colvals_match_baseline_bit_exact() {
        use crate::circuit::Ent;
        let o = test_oracle();
        let mut rng = SplitMix(0x071A_BEEF);
        let ny = 1usize << Y_VARS;
        let mut ents: Vec<Ent> = Vec::new();

        // 1. Contiguous PureBit runs of varied lengths (1, 7, 8, 9, 15, 16, 17, 128),
        //    including one run crossing the `MERGED_CH = 4096` chunk boundary!
        let run_specs: &[(u32, u32, u32)] = &[
            (10, 100, 1),
            (50, 200, 7),
            (100, 300, 8),
            (200, 400, 9),
            (300, 500, 15),
            (400, 600, 16),
            (500, 700, 17),
            (1024, 2048, 128),
            (4090, 8192, 20), // crosses y = 4096 chunk boundary!
            ((1 << 20) + 12, 16384, 33), // upper half of Y_VARS
        ];
        for &(y0, x0, len) in run_specs {
            for k in 0..len {
                for oo in 0..3u8 {
                    ents.push(Ent { o: oo, x: x0 + k, y: y0 + k, c: F128::ONE });
                }
            }
        }
        // Duplicate PureBit on the same `y = 1024` (tests duplicate-y spill to c1_raw mask 7).
        for oo in 0..3u8 {
            ents.push(Ent { o: oo, x: 9999, y: 1024, c: F128::ONE });
        }

        // 2. Non-PureBit overlays on the EXACT same `y`s (all 15 masks for c = 1 & c = Y,
        //    plus `o = 2` K / pure-Y / full-E coeffs, plus defensive `o != 2` non-{1, Y} coeff!).
        let k1 = F128::new(0x1122_3344_5566_7788, 0);
        let k2 = F128::new(0x8877_6655_4433_2211, 0);
        let ky = F128::new(0, 0xaabb_ccdd_eeff_0011);
        let fe = rng.f128();
        // Overlay directly on PureBit y = 1025 and y = 4096!
        ents.push(Ent { o: 3, x: 555, y: 1025, c: F128::ONE });
        ents.push(Ent { o: 2, x: 556, y: 1025, c: k1 });
        ents.push(Ent { o: 2, x: 557, y: 1025, c: k2 });
        ents.push(Ent { o: 2, x: 558, y: 1025, c: ky });
        ents.push(Ent { o: 2, x: 559, y: 1025, c: fe });
        ents.push(Ent { o: 1, x: 560, y: 4096, c: F128::Y });
        ents.push(Ent { o: 3, x: 560, y: 4096, c: F128::Y });
        // Test all 15 non-empty 4-bit masks for both c = 1 and c = Y.
        for mask in 1..16u8 {
            let y_c1 = 2000 + u32::from(mask);
            let y_cy = 2100 + u32::from(mask);
            let x_base = 30000 + u32::from(mask) * 3;
            for oo in 0..4u8 {
                if (mask >> oo) & 1 != 0 {
                    ents.push(Ent { o: oo, x: x_base, y: y_c1, c: F128::ONE });
                    ents.push(Ent { o: oo, x: x_base + 1, y: y_cy, c: F128::Y });
                }
            }
        }
        // Multiple xs sharing the exact same `(y, mask)` group.
        for j in 0..5u32 {
            ents.push(Ent { o: 0, x: 40000 + j, y: 2500, c: F128::ONE });
            ents.push(Ent { o: 3, x: 40000 + j, y: 2500, c: F128::ONE });
            ents.push(Ent { o: 0, x: 40100 + j, y: 2501, c: F128::Y });
            ents.push(Ent { o: 2, x: 40100 + j, y: 2501, c: F128::Y });
        }
        // Defensive non-`o2` other-coeff entries (exercises `other_any_ents` fallback!).
        ents.push(Ent { o: 0, x: 50001, y: 2600, c: k1 });
        ents.push(Ent { o: 1, x: 50002, y: 2600, c: fe });
        ents.push(Ent { o: 3, x: 50003, y: 2600, c: ky });

        // Also test unnormalized duplicate `(y, x, 2)` entries XOR-merging to a brand-new coeff!
        let mut unnorm_ents = ents.clone();
        unnorm_ents.push(Ent { o: 2, x: 50010, y: 2601, c: k1 });
        unnorm_ents.push(Ent { o: 2, x: 50010, y: 2601, c: k2 });
        let circ_unnorm = Circuit { regs: Vec::new(), ents: unnorm_ents.clone(), outs: Vec::new(), qlt: Vec::new() };
        let mut circ = Circuit { regs: Vec::new(), ents: unnorm_ents, outs: Vec::new(), qlt: Vec::new() };
        circ.normalize();

        let z: Vec<F64> = (0..ny).map(|i| F64(if i & 7 == 0 { rng.next() } else { 0 })).collect();
        let r_x: Vec<F128> = (0..X_VARS).map(|_| rng.f128()).collect();
        let eqx = eq_table(&r_x);

        // Case A: standard Steps 1-15 `g_std = [1, gamma, gamma^2, gamma^2]` + NO-o2 + algebraic v_D!
        let gamma = rng.f128();
        assert!(!gamma.is_zero());
        let g_std = mat_weights(gamma);
        let (u_ref, first_ref, cols_ref) = wiring_u_par_with(&circ, &g_std, &eqx, Some(&z), false);
        let (u_mer, first_mer) = wiring_u_merged(&circ, &g_std, &eqx, Some(&z));
        let (u_unnorm, _) = wiring_u_merged(&circ_unnorm, &g_std, &eqx, None);
        assert_eq!(u_ref, u_mer, "MergedByY u(y) mismatch on g_std");
        assert_eq!(u_ref, u_unnorm, "MergedByY u(y) mismatch on unnormalized circuit");

        let claim: F128 = u_ref.iter().zip(&z).fold(F128::ZERO, |acc, (&ui, &zi)| acc + ui.mul_base(zi));
        let mut ps1 = ProverState::<F128, Pool>::v6(fs6::Transcript::start(o, &[0x71; 64]));
        let (ry1, u_fin1, s1) = {
            let mut tx = Tx::on(&mut ps1, &[]);
            product_sumcheck_base_uv(&mut tx, u_ref, &z, claim, G_WIRE, first_ref)
        };
        let (bytes1, _) = ps1.into_v6();

        let mut ps2 = ProverState::<F128, Pool>::v6(fs6::Transcript::start(o, &[0x71; 64]));
        let (ry2, u_fin2, s2) = {
            let mut tx = Tx::on(&mut ps2, &[]);
            product_sumcheck_base_uv(&mut tx, u_mer, &z, claim, G_WIRE, first_mer)
        };
        let (bytes2, _) = ps2.into_v6();
        assert_eq!((ry1.clone(), u_fin1, s1, bytes1), (ry2, u_fin2, s2, bytes2), "g_std sumcheck mismatch");

        let eqy = ColumnEq::new(&ry1);
        let mats_ref = mats_from_columns(&circ, &cols_ref, &eqy);
        let [m0, m1, m3] = circ.phi_eval_no_o2(&r_x, &ry1);
        let m2 = (gamma * gamma).inv() * (u_fin2 + m0 + gamma * m1) + m3;
        assert_eq!(mats_ref, [m0, m1, m2, m3], "NO-o2 + algebraic v_D mismatch");

        // Case B: arbitrary Step-16 `[g0, g1, g2, g3]` + `ALL-o` `phi_eval_all_o`!
        let g_arb = [rng.f128(), rng.f128(), rng.f128(), rng.f128()];
        let (u_arb_ref, _, cols_arb_ref) = wiring_u_par(&circ, &g_arb, &eqx, None);
        let (u_arb_mer, _) = wiring_u_merged(&circ, &g_arb, &eqx, None);
        assert_eq!(u_arb_ref, u_arb_mer, "MergedByY u(y) mismatch on arbitrary g");
        assert_eq!(mats_from_columns(&circ, &cols_arb_ref, &eqy), circ.phi_eval_all_o(&r_x, &ry1), "ALL-o mismatch");

        // Case C: degenerate `g` with `g012 == 0` (`g = [a, b, a ^ b, c]`) and `g[2] == 0`!
        let a = rng.f128();
        let b = rng.f128();
        let g_deg1 = [a, b, a + b, rng.f128()];
        assert_eq!(wiring_u_par(&circ, &g_deg1, &eqx, None).0, wiring_u_merged(&circ, &g_deg1, &eqx, None).0);
        let g_deg2 = [F128::ONE, rng.f128(), F128::ZERO, F128::ONE];
        assert_eq!(wiring_u_par(&circ, &g_deg2, &eqx, None).0, wiring_u_merged(&circ, &g_deg2, &eqx, None).0);
    }

    #[test]
    fn zero_f64_inline_clears_all_lengths_and_leaves_sentinels() {
        for &len in &[0usize, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 31, 32, 33, 63, 64, 65, 256] {
            let mut buf = vec![F64(0xdead_beef_cafe_babe); len + 2];
            zero_f64_inline(&mut buf[1..1 + len]);
            assert_eq!(buf[0], F64(0xdead_beef_cafe_babe));
            assert_eq!(buf[1 + len], F64(0xdead_beef_cafe_babe));
            assert!(buf[1..1 + len].iter().all(|w| w.0 == 0), "len={len}");
        }
    }

    #[test]
    fn pack13_zero_f128_and_paged_fast_match_baseline() {
        // 1. `zero_f128_inline` across all tail sizes 0..=65 and sentinels.
        let sent = F128::new(0xdead_beef_cafe_babe, 0x0123_4567_89ab_cdef);
        for &len in &[0usize, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 17, 31, 32, 65, 256] {
            let mut buf = vec![sent; len + 2];
            zero_f128_inline(&mut buf[1..1 + len]);
            assert_eq!(buf[0], sent, "left sentinel len={len}");
            assert_eq!(buf[1 + len], sent, "right sentinel len={len}");
            assert!(buf[1..1 + len].iter().all(|v| v.is_zero()), "body len={len}");
        }

        // 2. `mat_abc_copies_paged_impl::<true>` vs `mat_abc_copies_paged_impl::<false>` on all 6 PageKind variants
        //    for both 1-copy (Steps 1-15) and 2-copy (Step 16).
        let (circ, z) = synthetic_all_page_kinds();
        let plan = matrix_plan_of(&circ);
        let mut rng = SplitMix(0x078C_1111_2222_3333);
        for n_copies in [1usize, 2usize] {
            let zs: Vec<&[F64]> = vec![z.as_slice(); n_copies];
            let n_vars = X_VARS + usize::from(n_copies == 2);
            let tau: Vec<F128> = (0..n_vars).map(|_| rng.f128()).collect();
            let (p_base, s_base) = mat_abc_copies_paged_impl::<false>(&plan, &zs, &tau[1..], true);
            let (p_fast, s_fast) = mat_abc_copies_paged_impl::<true>(&plan, &zs, &tau[1..], true);
            assert_eq!(s_fast, s_base, "sums5 mismatch n_copies={n_copies}");
            assert_eq!(p_fast.bit_bytes, p_base.bit_bytes, "bit_bytes mismatch n_copies={n_copies}");
            assert_eq!(p_fast.lin_k, p_base.lin_k, "lin_k mismatch n_copies={n_copies}");
            assert_eq!(p_fast.lin_e, p_base.lin_e, "lin_e mismatch n_copies={n_copies}");
            assert_eq!(p_fast.base_k, p_base.base_k, "base_k mismatch n_copies={n_copies}");
            assert_eq!(p_fast.full_e, p_base.full_e, "full_e mismatch n_copies={n_copies}");
        }
    }
}
