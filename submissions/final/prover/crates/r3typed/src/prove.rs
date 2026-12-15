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
    let mut base_k = vec![1u64, 0u64];
    let mut full_e: Vec<F128> = Vec::new();
    let mut kmap: std::collections::HashMap<u64, u64> = std::collections::HashMap::new();
    let mut emap: std::collections::HashMap<(u64, u64), u64> = std::collections::HashMap::new();
    for e in &circ.ents {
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

struct MatrixPlan {
    circ: usize,
    rows: Vec<(u32, u32)>,
    ents: Vec<u64>,
    base_k: Vec<u64>,
    full_e: Vec<F128>,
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
    MatrixPlan { circ: circ as *const Circuit as usize, rows, ents, base_k, full_e }
}

/// Hoisted toggle (`LVM6_R3_ZC_V2=1|0`, default `1`) for Idea 050 5-scalar char-2 `v = 2` zerocheck
/// prefix + direct 4:1 fused fold (`fold4_zc_into`).
#[inline]
fn use_zc_v2() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("LVM6_R3_ZC_V2").is_none_or(|v| v != "0"))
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
                        unsafe { std::slice::from_raw_parts_mut(q.at(at + cur), gap).fill(F128::ZERO) };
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
                    unsafe { std::slice::from_raw_parts_mut(q.at(at + cur), gap).fill(F128::ZERO) };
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
}

static BY_Y: std::sync::OnceLock<ByY> = std::sync::OnceLock::new();

/// lvm6 `drop-q` ([`crate::circuit::release_tables`]): [`BY_Y`] and [`MATRIX_PLAN`]'s buffers.
pub(crate) fn release_by_y(give: &dyn Fn(*mut u8, usize)) {
    if let Some(b) = BY_Y.get() {
        give(b.starts.as_ptr().cast_mut().cast(), std::mem::size_of_val(b.starts.as_slice()));
        give(b.ents.as_ptr().cast_mut().cast(), std::mem::size_of_val(b.ents.as_slice()));
        give(b.base_k.as_ptr().cast_mut().cast(), std::mem::size_of_val(b.base_k.as_slice()));
        give(b.full_e.as_ptr().cast_mut().cast(), std::mem::size_of_val(b.full_e.as_slice()));
        give(b.cols.as_ptr().cast_mut().cast(), std::mem::size_of_val(b.cols.as_slice()));
        give(b.col_starts.as_ptr().cast_mut().cast(), std::mem::size_of_val(b.col_starts.as_slice()));
    }
    if let Some(m) = MATRIX_PLAN.get() {
        give(m.rows.as_ptr().cast_mut().cast(), std::mem::size_of_val(m.rows.as_slice()));
        give(m.ents.as_ptr().cast_mut().cast(), std::mem::size_of_val(m.ents.as_slice()));
        give(m.base_k.as_ptr().cast_mut().cast(), std::mem::size_of_val(m.base_k.as_slice()));
        give(m.full_e.as_ptr().cast_mut().cast(), std::mem::size_of_val(m.full_e.as_slice()));
    }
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
    for (y, &m) in mask_y.iter().enumerate() {
        col_starts.push(cols.len() as u32);
        if m != 0 {
            for o in 0..4u32 {
                if (m >> o) & 1 != 0 {
                    cols.push(((y as u32) << 2) | o);
                }
            }
        }
    }
    col_starts.push(cols.len() as u32);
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
    ByY { circ: circ as *const Circuit as usize, starts, ents, base_k, full_e, cols, col_starts }
}

/// Order the circuit in use's entries by `y` and `x` (untimed start-up: `prove6::preload` through `witness::prewarm`).
pub(crate) fn prewarm_by_y() {
    let c = crate::circuit::circuit();
    BY_Y.get_or_init(|| by_y_of(c));
    MATRIX_PLAN.get_or_init(|| matrix_plan_of(c));
}

/// `u(y) = Σ_{(o,x,y,c)} g_o·c·eqx(x)` on the pool, also saving nonzero per-`(y, o)` sums into `col_vals` so
/// `mats_from_columns` computes `M̃_o(r_x, r_y)` without rescanning `Q`.
fn wiring_u_par(circ: &Circuit, g: &[F128; 4], eqx: &[F128], z: Option<&[F64]>) -> (Vec<F128>, Option<WireFirst>, Vec<F128>) {
    let local;
    let by = match BY_Y.get().filter(|b| b.circ == circ as *const Circuit as usize) {
        Some(b) => b,
        None => {
            local = by_y_of(circ);
            &local
        }
    };
    let ny = 1usize << Y_VARS;
    // SAFETY: each task writes every element of its own chunk of `u` and its own slice of `col_vals` once.
    let mut u: Vec<F128> = unsafe { primitives::uninit_vec(ny) };
    let mut col_vals: Vec<F128> = unsafe { primitives::uninit_vec(by.cols.len()) };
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
                let clo = by.col_starts[y] as usize;
                let chi = by.col_starts[y + 1] as usize;
                if clo == chi {
                    *uy = F128::ZERO;
                    continue;
                }
                let so = by_y_sums(by, y, eqx);
                for ci in clo..chi {
                    let o = (by.cols[ci] & 3) as usize;
                    unsafe { *pc.at(ci) = so[o] };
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
                    for ci in clo..chi {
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
    ps: &'a mut ProverState<F128, S>,
    sent: usize,
    tamper: &'a [Tamper],
}

impl<S: Search> Tx<'_, S> {
    fn send(&mut self, x: F128) {
        let x = self.tamper.iter().filter(|t| t.index == self.sent).fold(x, |x, t| x + t.delta);
        self.sent += 1;
        self.ps.add_scalar(x);
    }

    /// `G(g)`: the nonce, the ground draw.
    fn ground(&mut self, g: u32) -> F128 {
        self.ps.grind(g);
        self.ps.sample()
    }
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
    let mut tx = Tx { ps, sent: 0, tamper };
    let mut times = Vec::new();
    let mut clock = std::time::Instant::now();
    let mut lap = |name: &'static str| {
        times.push((name, clock.elapsed().as_secs_f64()));
        clock = std::time::Instant::now();
    };

    // rows 1–3: the zerocheck
    let tau: Vec<F128> = (0..X_VARS).map(|_| tx.ground(G_TAU)).collect();
    let ([ma, mb, mc], first) = mat_abc_copies(circ, &[&w.z], &tau[1..], !w.checked);
    let (r_x, abc) = zerocheck(&mut tx, ma, mb, mc, &tau, first);
    tx.send(abc[0]);
    tx.send(abc[1]);
    tx.send(abc[2]);

    lap("zerocheck");

    // rows 4–7: the wiring
    let gamma = tx.ground(G_GAMMA);
    let g = mat_weights(gamma);
    let eqx = eq_table(&r_x);
    let (u, first, col_vals) = wiring_u_par(circ, &g, &eqx, Some(&w.z));
    drop(eqx);
    let claim = abc[0] + gamma * abc[1] + g[2] * abc[2];
    // `fused-sumcheck`: `z`'s words read as they are (was an `F128` copy of them)
    let (r_y, _) = product_sumcheck_base(&mut tx, u, &w.z, claim, G_WIRE, first);
    let eqy = ColumnEq::new(&r_y);
    let mats = mats_from_columns(circ, &col_vals, &eqy);
    drop(col_vals);
    // Single-dispatch vectorized region sums across all 4 Src kinds.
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
                let zs = &w.z[lo..hi];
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
    };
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
    if std::env::var_os("LVM6_R5_LAPS").is_some() {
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
    product_sumcheck_in(tx, u, SVec::E(s), claim, g, None)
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
) -> (Vec<F128>, F128) {
    let want_v2 = matches!(first, Some(WireFirst::V2(_))) || (first.is_none() && use_wiring_v2() && s.len() >= 4);
    if !PACKED && !want_v2 {
        // SAFETY: `fill` writes each element before any read.
        let mut z: Vec<F128> = unsafe { primitives::uninit_vec(s.len()) };
        parallel::fill(&mut z, |i| F128::from(s[i]));
        return product_sumcheck_in_x(tx, u, SVec::E(z), claim, g, first, extra);
    }
    product_sumcheck_in_x(tx, u, SVec::B(s), claim, g, first, extra)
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

/// `copies-sumcheck` (shape B's wiring): [`product_sumcheck_base`] of `u = [wa·u₀ ‖ wb·u₀]` and `s = [z_a ‖ z_b]`
/// (`w = [wa, wb]`) without writing either: its rounds bind `y`'s low variables first and the copy bit last, so
/// until the last round each half folds on its own (`u`'s halves stay `wa·u₀'`, `wb·u₀'`), and a round's sums are
/// `wa·Σ(u₀', z_a') + wb·Σ(u₀', z_b')` (exact in `E`: the same elements as the sums over the halves). The last
/// round's vectors are `[wa·ū, wb·ū]` and `[A, B]`. The same messages and challenges; the challenges returned.
fn product_sumcheck_copies<S: Search>(
    tx: &mut Tx<S>,
    u0: Vec<F128>,
    za: &[F64],
    zb: &[F64],
    w: [F128; 2],
    claim: F128,
    g: u32,
    extra: Option<&mut IndexTerm>,
) -> Vec<F128> {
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
) -> Vec<F128> {
    assert!(za.len() == u0.len() && zb.len() == u0.len() && u0.len().is_power_of_two());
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
        return product_sumcheck_base_x(tx, u, &z, claim, g, first, extra).0;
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
    // the copy bit: `[wa·ū, wb·ū]` against `[A, B]`
    let (ua, ub, a, b) = (w[0] * u[0], w[1] * u[0], sa[0], sb[0]);
    round(tx, ua * a, (ua + ub) * (a + b), &mut claim, &mut extra);
    debug_assert_eq!(claim, (ua + rs[n] * (ua + ub)) * (a + rs[n] * (a + b)) + extra.as_deref().map_or(F128::ZERO, IndexTerm::last));
    rs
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
) -> (Vec<F128>, F128) {
    product_sumcheck_in_x(tx, u, s, claim, g, first, None)
}

/// L6/C12: [`product_sumcheck_in`] with an index side batched in ([`IndexTerm`]).
fn product_sumcheck_in_x<S: Search>(
    tx: &mut Tx<S>,
    mut u: Vec<F128>,
    s: SVec<'_>,
    mut claim: F128,
    g: u32,
    first: Option<WireFirst>,
    mut extra: Option<&mut IndexTerm>,
) -> (Vec<F128>, F128) {
    let n = u.len().trailing_zeros() as usize;
    let mut len = u.len();
    let (mut s, mut base) = match s {
        SVec::E(v) => (v, None),
        SVec::B(z) => (Vec::new(), Some(z)),
    };
    let (mut u_buf, mut s_buf): (Vec<F128>, Vec<F128>) = (Vec::new(), Vec::new());
    assert_eq!(len, base.map_or(s.len(), |z| z.len()));
    let mut rs = Vec::with_capacity(n);
    let run_v2 = n >= 2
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
    for i in start_round..n {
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
            if i + 1 < n {
                sums = sums_ext(&u, &s);
            }
        }
    }
    debug_assert_eq!(claim, u[0] * s[0] + extra.as_deref().map_or(F128::ZERO, IndexTerm::last));
    (rs, s[0])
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

/// `Q2`'s committed regions (`com`, `ks`, `sflat`, `sigma`) on shape B's `M = 22` stack (`Lvm6VTwBReg.piecesW 16`):
/// committed regions use 512-word pieces for Com and at most 65536 words otherwise, relocated via
/// `r3core::layout::b::reloc_opt`, omitting `None` pieces (`com` half-slots `13..15`).
pub fn regions_b(circ: &Circuit) -> Vec<RegB> {
    let mut v = Vec::new();
    for c in 0..2 {
        for r in circ.regs.iter().filter(|r| r.src.committed()) {
            let piece = if r.src == Src::Com { 9 } else { 16 };
            if r.log > piece {
                for k in 0..1usize << (r.log - piece) {
                    let (first, last) = (r.stack_idx(k << piece), r.stack_idx((k << piece) + (1 << piece) - 1));
                    match r3core::layout::b::reloc_opt(c, first) {
                        None => assert_eq!(r3core::layout::b::reloc_opt(c, last), None, "region {r:?} piece {k} is all or nothing"),
                        Some(s0) => {
                            assert_eq!(r3core::layout::b::reloc_opt(c, last), Some(s0 + (1 << piece) - 1), "region {r:?} piece {k} is contiguous");
                            assert_eq!(s0 % (1 << piece), 0, "region {r:?} piece {k} stays aligned");
                            v.push(RegB { src: r.src, base: r.base + (k << piece) + (c << Y_VARS), log: piece, stack0: s0 });
                        }
                    }
                }
                continue;
            }
            match r3core::layout::b::reloc_opt(c, r.stack_idx(0)) {
                None => assert_eq!(r3core::layout::b::reloc_opt(c, r.stack_idx(r.len() - 1)), None, "region {r:?} is all or nothing"),
                Some(s0) => {
                    assert_eq!(r3core::layout::b::reloc_opt(c, r.stack_idx(r.len() - 1)), Some(s0 + r.len() - 1), "region {r:?} is contiguous");
                    assert_eq!(s0 % r.len(), 0, "region {r:?} stays aligned");
                    v.push(RegB { src: r.src, base: r.base + (c << Y_VARS), log: r.log, stack0: s0 });
                }
            }
        }
    }
    v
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

/// What shape B's §6.4a leaves (Idea 024A: direct `S_flat` region claim, `h₁`/`h₂` line folds).
pub struct TypedOutB {
    /// One stack claim for the sum of `S_flat`, `σ′`, `com` and `KS`.
    pub claims: Vec<PClaim>,
    pub acc_out: Acc,
    pub r_x: Vec<F128>,
    pub r_y: Vec<F128>,
    pub mats: [F128; 4],
    pub regions: [F128; 4],
    pub kappa: [F128; 2],
    pub h1: Vec<F128>,
    pub t1: F128,
    pub h2: Vec<F128>,
    pub t2: F128,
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

/// §6.4a's scalars at shape B (`2·21 + 3 + 2·22 + 5 + 2·44 = 182`) and draws (`21 + 21 + 1 + 22 + 4 = 69`).
pub const TYB_SENT: usize = 2 * (X_VARS + 1) + 3 + 2 * (Y_VARS + 1) + 5 + if fs6::params::B_ONEFOLD { 1 } else { 2 } * (PHI_VARS + 1) - if fs6::params::B_TOP3 { 3 } else { 0 } - if fs6::params::B_ABC2 { 1 } else { 0 } - if fs6::params::B_NOFOLD { PHI_VARS - 2 } else { 0 };
pub const TYB_DRAWS: usize = 2 * (X_VARS + 1) + 1 + (Y_VARS + 1) + 4;

/// `h = Φ_Q ∘ ℓ`, `ℓ(t) = a + t·(a + b)`, of degree `PHI_VARS`, by its coefficients. `ya = Φ_Q(a) = h(0)` and
/// `yb = Φ_Q(b) = h(1)` are known to the caller.
///
/// `line-top` (PATCHES.md): `h` was interpolated from its values at `t = 0 … 43`, all by [`Circuit::phi_q_many`]
/// (six vectors of eight points). Now `h(0)`, `h(1)` are given and the two leading coefficients come from
/// [`Circuit::phi_top`]'s constants (`h_43 = Π d·Σ c`, `h_42 = Σ_i Π_{j≠i} d_j·(Σ c·(1 + a_i) + Σ c·bit_i)`,
/// `d = a + b`), so only `t = 2 … 41` are evaluated (five vectors). `g = h + h_43·t^43 + h_42·t^42` has degree 41
/// and is interpolated from `t = 0 … 41`. Every value is the same field element, so `h` is the same polynomial.
/// Dev: `LVM6_PHI=line44` evaluates all 44 points as before.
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

/// One accumulator line fold: `h = Φ_Q ∘ ℓ`, `ℓ(t) = a + t·(a + b)` sent (`E(44)`), `t` (`G(6)`); returns
/// `(h, t, (ℓ(t), h(t)))`. `ya`, `yb`: `Φ_Q(a)`, `Φ_Q(b)` (`line-top`).
fn line_fold<S: Search>(tx: &mut Tx<S>, circ: &Circuit, a: &[F128], b: &[F128], ya: F128, yb: F128, sent: usize) -> (Vec<F128>, F128, Acc) {
    let line = |t: F128| -> Vec<F128> { a.iter().zip(b).map(|(&a, &b)| a + t * (a + b)).collect() };
    let h = line_poly(circ, a, b, ya, yb);
    // `top3`: the verifier derives the coefficients from `sent` on (fold 1 sends 41)
    h[..sent].iter().for_each(|&c| tx.send(c));
    let t = tx.ground(G_T);
    let acc = Acc { pt: line(t), y: poly_eval(&h, t) };
    (h, t, acc)
}

/// H6 shape B's §6.4a (Idea 024A) over `Q2 = Q ⊕ Q`, without materializing `Q2`: `z_a`, `z_b` the
/// copies' words (each copy's P17 witness), `acc_a` = `HDR.accIn`, `acc_b` child B's `accOut` (its `pt` sent right after `HDR`).
pub fn prove_typed_b<S: Search>(
    ps: &mut ProverState<F128, S>,
    circ: &Circuit,
    z_a: &[F64],
    z_b: &[F64],
    acc_a: &Acc,
    acc_b: &Acc,
    hot: Option<&dyn Fn(&[F128]) -> HotIndex>,
) -> TypedOutB {
    use fs6::params::{G_HOT_LINK, HOT_M, HOT_W};
    assert_eq!(hot.is_some(), fs6::params::B_HOTWIRE, "the Hotwire lookup is the build's (LVM6_B_HOTWIRE)");
    assert_eq!((acc_a.pt.len(), acc_b.pt.len()), (PHI_VARS, PHI_VARS));
    assert_eq!((z_a.len(), z_b.len()), (1 << Y_VARS, 1 << Y_VARS));
    let mut tx = Tx { ps, sent: 0, tamper: &[] };
    let mut times = Vec::new();
    let mut clock = std::time::Instant::now();
    let mut lap = |name: &'static str| {
        times.push((name, clock.elapsed().as_secs_f64()));
        clock = std::time::Instant::now();
    };

    // rows 1–3: the zerocheck over 2^21 slots (copy B's slots `x + 2^20`)
    let tau: Vec<F128> = (0..X_VARS + 1).map(|_| tx.ground(G_TAU)).collect();
    let ([ma, mb, mc], first) = mat_abc_copies(circ, &[z_a, z_b], &tau[1..], true);
    // `relation-late`: both copies' witnesses (`witness_linked`) are checked here
    let (r_x, abc) = zerocheck(&mut tx, ma, mb, mc, &tau, first);
    // `abc2`: the verifier derives `abc₂ = fin + abc₀·abc₁`
    abc[..if fs6::params::B_ABC2 { 2 } else { 3 }].iter().for_each(|&v| tx.send(v));
    let t_x = r_x[X_VARS];
    lap("zerocheck");

    // L6/C12: the lookup's link group `G(4), D(13)` and its read sum `E(1)`
    let index = hot.map(|f| {
        let link: Vec<F128> = std::iter::once(tx.ground(G_HOT_LINK)).chain((0..HOT_M + 1).map(|_| tx.ps.sample())).collect();
        let ix = f(&link);
        assert_eq!(ix.access.len(), 1 << HOT_W);
        tx.send(ix.s_com + hot_tamper("scom"));
        (link, ix)
    });

    // rows 4–7: the wiring over 2^22 words; u = [(1 − t_x)·u₀ ‖ t_x·u₀]
    let gamma = tx.ground(G_GAMMA);
    // L6/C12: `ρ` beside `γ` (`G(2), D(1)`), the claim `wiring + ρ·S`
    let mut term = index.as_ref().map(|(link, ix)| {
        let rho = tx.ps.sample();
        let s_full = ix.s_com + link[HOT_M + 1] * ix.s_pub;
        let mgam: Vec<F128> = ix.m.iter().zip(&ix.pubv).map(|(&m, &p)| m + p).collect();
        debug_assert_eq!(ix.access.iter().zip(&mgam).fold(F128::ZERO, |a, (&x, &y)| a + x * y), s_full, "the lookup's sums");
        (s_full, IndexTerm { rho, access: ix.access.clone(), mgam, m: ix.m.clone(), sel: F128::ONE })
    });
    let g = mat_weights(gamma);
    let eqx = eq_table(&r_x[..X_VARS]);
    let (u0, _, col_vals) = wiring_u_par(circ, &g, &eqx, None);
    drop(eqx);
    let (wa, wb) = (F128::ONE + t_x, t_x);
    let claim = abc[0] + gamma * abc[1] + g[2] * abc[2] + term.as_ref().map_or(F128::ZERO, |(s, t)| t.rho * *s);
    let r_y = product_sumcheck_copies(&mut tx, u0, z_a, z_b, [wa, wb], claim, G_WIRE, term.as_mut().map(|t| &mut t.1));
    let t_y = r_y[Y_VARS];
    let eqy = ColumnEq::new(&r_y[..Y_VARS]);
    let f = copy_factor(t_x, t_y);
    let mats_q = mats_from_columns(circ, &col_vals, &eqy);
    drop(col_vals);
    let mats = mats_q.map(|m| f * m);
    let (ya, yb) = (F128::ONE + t_y, t_y);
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
    mats.iter().for_each(|&v| tx.send(v));
    let region_sum = regions.iter().fold(F128::ZERO, |a, &x| a + x);
    tx.send(region_sum);
    // L7/C12: the seeds' value `M(r_j)` (`E(1)`)
    let hot_out = term.map(|(_, t)| {
        let (link, ix) = index.unwrap();
        tx.send(t.m[0] + hot_tamper("m"));
        HotOut { link, rho: t.rho, r_j: r_y[..HOT_W].to_vec(), access: t.access[0], m: t.m[0], mgam: t.mgam[0], s_com: ix.s_com }
    });
    drop(eqy);
    lap("wiring");

    // rows 10–12: κ, the line folds (`one-fold`: one; `no-fold`: none, 3 × Φ_Q evals in V₁₆)
    let kappa = [tx.ground(G_KAPPA), tx.ground(G_KAPPA)];
    let own: Vec<F128> = kappa.iter().chain(&r_x[..X_VARS]).chain(&r_y[..Y_VARS]).copied().collect();
    let at_own = eq_table(&kappa).iter().zip(&mats_q).fold(F128::ZERO, |a, (&e, &m)| a + e * m);
    // `no-fold` (`fs6::params::B_NOFOLD`): no line fold at all; V₁₆ checks `Φ_Q(a) = y_A` and the own claim directly
    // and computes `y_B = Φ_Q(p_B)` itself, so `acc_out` is child B's `(p_B, y_B)`
    let (h1, t1, acc_ab) = if fs6::params::B_NOFOLD {
        (Vec::new(), F128::ZERO, acc_b.clone())
    } else {
        let h1_sent = if fs6::params::B_TOP3 { PHI_VARS - 2 } else { PHI_VARS + 1 };
        let (h1, t1, acc_ab) = line_fold(&mut tx, circ, &acc_a.pt, &acc_b.pt, acc_a.y, acc_b.y, h1_sent);
        debug_assert_eq!(h1[0], acc_a.y, "accIn is not on Φ_Q");
        (h1, t1, acc_ab)
    };
    // `one-fold` (`fs6::params::B_ONEFOLD`): no fold 2; V₁₆ checks `F·Φ_Q(κ ‖ r_xy) = y_own(κ)` directly, and
    // `acc_out` is fold 1's `(ℓ₁(t₁), h₁(t₁))`
    let (h2, t2, acc_out) = if fs6::params::B_ONEFOLD {
        (Vec::new(), F128::ZERO, acc_ab)
    } else {
        let (h2, t2, acc_out) = line_fold(&mut tx, circ, &acc_ab.pt, &own, acc_ab.y, at_own, PHI_VARS + 1);
        debug_assert_eq!(h2[0], acc_ab.y);
        (h2, t2, acc_out)
    };
    assert_eq!(tx.sent, TYB_SENT + if hot_out.is_some() { 2 } else { 0 }, "shape B's §6.4a sends {} scalars (C12: +2)", TYB_SENT);
    lap("a23");

    let claims = vec![region_claim_b(&regions_b(circ), &r_y, region_sum)];
    lap("claims");
    TypedOutB { claims, acc_out, r_x, r_y, mats, regions, kappa, h1, t1, h2, t2, times, hot: hot_out }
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
                let mut tx = Tx { ps: &mut ps1, sent: 0, tamper: &[] };
                zerocheck(&mut tx, a.clone(), b.clone(), c.clone(), &tau, ZcFirst::V1(first_v1))
            };
            let (bytes1, _) = ps1.into_v6();

            let mut ps2 = ProverState::<F128, Pool>::v6(fs6::Transcript::start(o, &[0x11; 64]));
            let (rx2, abc2) = {
                let mut tx = Tx { ps: &mut ps2, sent: 0, tamper: &[] };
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
                let mut tx = Tx { ps: &mut ps1, sent: 0, tamper: &[] };
                product_sumcheck_base(&mut tx, u.clone(), &z, claim, G_WIRE, Some(WireFirst::V1(first_v1)))
            };
            let (bytes1, _) = ps1.into_v6();

            let mut ps2 = ProverState::<F128, Pool>::v6(fs6::Transcript::start(o, &[0x22; 64]));
            let (ry2, s2) = {
                let mut tx = Tx { ps: &mut ps2, sent: 0, tamper: &[] };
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
                let mut tx = Tx { ps: &mut ps1, sent: 0, tamper: &[] };
                product_sumcheck_copies_with(&mut tx, u0.clone(), &za, &zb, w, claim, G_WIRE, None, false)
            };
            let (bytes1, _) = ps1.into_v6();

            let mut ps2 = ProverState::<F128, Pool>::v6(fs6::Transcript::start(o, &[0x33; 64]));
            let r2 = {
                let mut tx = Tx { ps: &mut ps2, sent: 0, tamper: &[] };
                product_sumcheck_copies_with(&mut tx, u0, &za, &zb, w, claim, G_WIRE, None, true)
            };
            let (bytes2, _) = ps2.into_v6();

            assert_eq!(r1, r2, "copies ry mismatch at n_vars={n_vars}");
            assert_eq!(bytes1, bytes2, "copies transcript bytes mismatch at n_vars={n_vars}");
        }
    }
}
