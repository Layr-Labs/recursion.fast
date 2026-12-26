// Modified for the R15/R16 final-size entry. See R15.md at the submission root.
// Based on sean-regents 4643203695ce, GumbiiDigital 60f85f2ee59b.
//! H-PQ2 (`fs6::params::B_PQ2`): shape B's last WHIR level as a projected-quotient test (CN-B `R1-v2-box`,
//! `campaign/cn-ship/FORMAT-HPQ2.md`), prover side, and a dev reference verifier of the new messages.
//!
//! Level 2's message `f` (`2^12` `E` coefficients, `f[c·16 + ℓ]`: lane `ℓ < 16`, novel-basis coefficient `c < 256`) is
//! committed as 16 lanes `L_ℓ(x) = Σ_c f[c·16 + ℓ] X_c(x)` at the points `x_p = point(p) ∈ B = GF(2^32)`. Each `E`
//! value is four `B` coordinates (`e = a₀ + x·b₀ + y·(a₁ + x·b₁)`), so the lanes are 64 `B`-rows `U_{4ℓ+j}`.
//!
//! - level 1, after the level-2 commitment: `G(0), D(2ℓ - 1)` draws `ξ_t` (`ξ_t ∉ K`) and `α_t`, `t < ℓ = 116`; `E(ℓ)`
//!   sends `v_t = Σ_ℓ α_t^ℓ L_ℓ(ξ_t)` (packed: `ψ_{(ℓ,j)} = b_j α_t^ℓ`, `b = (1, x, y, xy)`, so `Σ ψ_i U_i = Σ α^ℓ L_ℓ`). Level 1's query claims are glued without an OOD claim: `w += λ·basis`.
//! - level 2: a 12-round sumcheck of `Σ f·w` (index bit 0 first) to `f̃(r)·w̃(r)`; `h` (`f` after 8 rounds, 16 values,
//!   all sent, `σ₁₂ = w̃(r)·Σ eq(r₉..₁₂; c) h_c` checked); `ζ` (`ζ ∉ K`); `v'` (`V_u = Σ_{c'} X'_{c'}(ζ) f₄[u + 16c']`, `V₁₅` implied), where `f₄` is `f` after
//!   4 rounds and `X'_{c'}(Ŵ₄(x)) = X_{16c'}(x)`; `γ_t`, `γ₀` (16 novel coefficients); the response
//!   `g = τ(G_E)` with `G_E(x) = Σ_t γ_t (S_t(x) + v_t)/(x + ξ_t) + (γ₀(x)·Lr(x) + W(x))/N(x)`, `S_t = Σ_ℓ α_t^ℓ L_ℓ`,
//!   `Lr = Σ_ℓ eq(r₁..₄; ℓ) L_ℓ`, `N = Ŵ₄ + ζ`, `W = γ₀·V mod N`, `τ(e) = a₀`; then 9 queries, each checking
//!   `g(x_p) = τ(G_E(x_p))` from the opened row.

use super::*;
use fs6::params::{PQ2_G_GAMMA, PQ2_G_SC, PQ2_G_WORDS, PQ2_G_ZETA, PQ2_GAMMA_DRAWS, PQ2_QUERIES, PQ2_SAMPLES, PQ2_SC_ROUNDS};
use primitives::field::{Acc8Raw, Dot8, F128Unreduced, F128x8, F64x8};
use std::sync::OnceLock;
use verifier::subdomain::{contract, expand};

/// The B-rows of level 2: 16 lanes × 4 coordinates.
const ROWS_B: usize = 64;
/// Level 2's coefficients per lane.
const COEFS: usize = 256;

// ------------------------------------------------------------------------------------------- field helpers

#[inline]
fn ek(k: F64) -> F128 {
    F128::new(k.0, 0)
}

/// The `B` code of `k = a + x·b` (`a, b ∈ B`): `(code a, code b)` (`BASIS[32 + i] = x·BASIS[i]`).
#[inline]
fn coords(k: u64) -> (u32, u32) {
    let c = contract(k);
    (c as u32, (c >> 32) as u32)
}

/// The `B` element of a 32-bit code.
#[inline]
fn bk(code: u32) -> F64 {
    F64(expand(code as u64))
}

/// The four `B` coordinates of `e = a₀ + x·b₀ + y·(a₁ + x·b₁)`, in row order `a₀, b₀, a₁, b₁`.
#[inline]
fn coords4(e: F128) -> [F64; 4] {
    let (a0, b0) = coords(e.c0);
    let (a1, b1) = coords(e.c1);
    [bk(a0), bk(b0), bk(a1), bk(b1)]
}

/// `τ(e) = a₀`, the `B`-linear projection `E → B`.
#[inline]
fn tau(e: F128) -> F64 {
    bk(coords(e.c0).0)
}

/// The normalizers `Q_k(b_k)` of the subspace polynomials of `basis` (`Q₀ = Y`, `Q_{k+1} = Q_k² + Q_k(b_k)·Q_k`).
fn normalizers(basis: &[F64]) -> Vec<F64> {
    let mut roots = vec![basis[0]];
    let mut layer = basis[1..].to_vec();
    while !layer.is_empty() {
        let root = *roots.last().unwrap();
        for v in &mut layer {
            *v = v.square() + root * *v;
        }
        roots.push(layer.remove(0));
    }
    roots
}

/// `Q̂_k(x) = Q_k(x)/Q_k(b_k)` for `k < n` at `x ∈ E`.
fn what_e(roots: &[F64], x: F128, n: usize) -> Vec<F128> {
    let (mut w, mut out) = (x, Vec::with_capacity(n));
    for &root in &roots[..n] {
        out.push(w.mul_base(root.inv()));
        w = w.square() + w.mul_base(root);
    }
    out
}

/// `Q̂_k(x)` for `k < n` at `x ∈ K`.
fn what_k(roots: &[F64], x: F64, n: usize) -> Vec<F64> {
    let (mut w, mut out) = (x, Vec::with_capacity(n));
    for &root in &roots[..n] {
        out.push(w * root.inv());
        w = w.square() + root * w;
    }
    out
}

/// `X_c = Π_{i ∈ bits c} what_i` for `c < count`.
fn novel_e(what: &[F128], count: usize) -> Vec<F128> {
    let mut b = vec![F128::ONE];
    for &v in what {
        if b.len() >= count {
            break;
        }
        let d: Vec<F128> = b.iter().map(|&x| x * v).collect();
        b.extend(d);
    }
    assert!(b.len() >= count);
    b.truncate(count);
    b
}

fn novel_k(what: &[F64], count: usize) -> Vec<F64> {
    let mut b = vec![F64(1)];
    for &v in what {
        if b.len() >= count {
            break;
        }
        let d: Vec<F64> = b.iter().map(|&x| x * v).collect();
        b.extend(d);
    }
    assert!(b.len() >= count);
    b.truncate(count);
    b
}

/// The domain's normalizers `W_i(β_i)`, `i ≤ 8` (`β_i = vector(i)`).
fn domain_roots() -> Vec<F64> {
    domain_roots_cached().0.to_vec()
}

/// Cached `(roots, roots_inv)` for `i ≤ 8` (constant of the subdomain).
fn domain_roots_cached() -> &'static ([F64; 9], [F64; 9]) {
    static C: OnceLock<([F64; 9], [F64; 9])> = OnceLock::new();
    C.get_or_init(|| {
        let basis: Vec<F64> = (0..=8).map(|i| F64(verifier::subdomain::vector(i))).collect();
        let rs = normalizers(&basis);
        let mut r = [F64::ZERO; 9];
        let mut ri = [F64::ZERO; 9];
        for i in 0..9 {
            r[i] = rs[i];
            ri[i] = rs[i].inv();
        }
        (r, ri)
    })
}

/// Cached `V₈` domain evaluation points `(x_j, Ŵ₄(x_j))` for `j < 256`.
fn domain_pts_v8() -> &'static [(F64, F64); COEFS] {
    static PTS: OnceLock<[(F64, F64); COEFS]> = OnceLock::new();
    PTS.get_or_init(|| {
        let (roots, roots_inv) = domain_roots_cached();
        core::array::from_fn(|j| {
            let x = F64(expand(j as u64));
            let mut w = x;
            for k in 0..4 {
                w = w.square() + roots[k] * w;
            }
            (x, w * roots_inv[4])
        })
    })
}

/// Prewarm `H-PQ2` subdomain normalizer/inverse tables, `V₈` evaluation points, and small NTT twiddles untimed.
pub fn prewarm() {
    let _ = domain_pts_v8();
    let _ = AdditiveNttF64::standard(5);
    let _ = AdditiveNttF64::standard(8);
}

/// Stack-allocated `X_c(x)` for `c < 256` using precomputed `roots_inv`.
#[inline]
fn novel_e_256(roots: &[F64; 9], roots_inv: &[F64; 9], x: F128) -> [F128; COEFS] {
    let mut what = [F128::ZERO; 8];
    let mut w = x;
    for k in 0..8 {
        what[k] = w.mul_base(roots_inv[k]);
        w = w.square() + w.mul_base(roots[k]);
    }
    let mut b = [F128::ZERO; COEFS];
    b[0] = F128::ONE;
    for (k, &v) in what.iter().enumerate() {
        let half = 1usize << k;
        if half >= 8 {
            let vv = F128x8::splat(v);
            for i in (0..half).step_by(8) {
                let src = F128x8::from_array(b[i..i + 8].try_into().unwrap());
                (src * vv).store_into((&mut b[half + i..half + i + 8]).try_into().unwrap());
            }
        } else {
            for i in 0..half {
                b[half + i] = b[i] * v;
            }
        }
    }
    b
}

/// Forward 8-layer additive NTT on 16 packed `F128` lanes simultaneously (`lanes[j][0..16]`).
fn forward_lanes16(ntt: &AdditiveNttF64, f: &[F128]) -> Box<[[F128; 16]; COEFS]> {
    debug_assert_eq!(f.len(), 16 * COEFS);
    let mut lanes = Box::new([[F128::ZERO; 16]; COEFS]);
    for c in 0..COEFS {
        lanes[c].copy_from_slice(&f[16 * c..16 * c + 16]);
    }
    for layer in 0..8 {
        let half = 1usize << (7 - layer);
        for block in 0..(1usize << layer) {
            let t = F64x8::splat(ntt.twiddle(layer, block));
            let start = block << (8 - layer);
            for i0 in start..start + half {
                let i1 = i0 | half;
                let a0 = F128x8::from_array(lanes[i0][..8].try_into().unwrap());
                let a1 = F128x8::from_array(lanes[i0][8..].try_into().unwrap());
                let b0 = F128x8::from_array(lanes[i1][..8].try_into().unwrap());
                let b1 = F128x8::from_array(lanes[i1][8..].try_into().unwrap());
                let u0 = b0.mul_base_unreduced(t).reduce_lanes_xor(a0);
                let u1 = b1.mul_base_unreduced(t).reduce_lanes_xor(a1);
                u0.store_into((&mut lanes[i0][..8]).try_into().unwrap());
                u1.store_into((&mut lanes[i0][8..]).try_into().unwrap());
                (b0 + u0).store_into((&mut lanes[i1][..8]).try_into().unwrap());
                (b1 + u1).store_into((&mut lanes[i1][8..]).try_into().unwrap());
            }
        }
    }
    lanes
}

/// Fast `G_E(x_j)` using Montgomery batch inversion (`1` inversion instead of `117`) and `F128x8` `Dot8`.
#[allow(clippy::too_many_arguments)]
fn g_e_at_fast(
    row: &[F128; 16],
    x: F64,
    w4: F64,
    s: &Samples,
    apow_x8: &[[F128x8; 2]; PQ2_SAMPLES],
    gamma_t: &[F128],
    eq4_x8: &[F128x8; 2],
    gamma0_x: F128,
    w_x: F128,
    zeta: F128,
) -> F128 {
    // Montgomery batch inversion of `dens[0..116] = x + xi[t]` and `dens[116] = w4 + zeta`.
    const N: usize = PQ2_SAMPLES + 1;
    let ex = ek(x);
    let mut dens = [F128::ZERO; N];
    let mut pref = [F128::ZERO; N];
    for t in 0..PQ2_SAMPLES {
        dens[t] = ex + s.xi[t];
    }
    dens[PQ2_SAMPLES] = ek(w4) + zeta;
    pref[0] = dens[0];
    for k in 1..N {
        pref[k] = pref[k - 1] * dens[k];
    }
    let mut inv_acc = pref[N - 1].inv();
    let mut inv_d = [F128::ZERO; N];
    for k in (1..N).rev() {
        inv_d[k] = inv_acc * pref[k - 1];
        inv_acc = inv_acc * dens[k];
    }
    inv_d[0] = inv_acc;

    let r0 = F128x8::from_array(row[..8].try_into().unwrap());
    let r1 = F128x8::from_array(row[8..].try_into().unwrap());
    let mut acc = F128Unreduced::ZERO;
    for t in 0..PQ2_SAMPLES {
        let mut d = Dot8::ZERO;
        d.add_mul(apow_x8[t][0], r0);
        d.add_mul(apow_x8[t][1], r1);
        let st = s.v[t] + d.reduce();
        let coeff = gamma_t[t] * inv_d[t];
        acc ^= coeff.mul_unreduced(st);
    }
    let mut lr_d = Dot8::ZERO;
    lr_d.add_mul(eq4_x8[0], r0);
    lr_d.add_mul(eq4_x8[1], r1);
    let lr = lr_d.reduce();
    acc.reduce() + (gamma0_x * lr + w_x) * inv_d[PQ2_SAMPLES]
}

/// `X'_{c'}(Y)`, `c' < 16`, at `ζ`: `X'_{c'} = Π_{k ∈ bits c'} P_k` with `P_k(Ŵ₄(x)) = Ŵ_{4+k}(x)`, `P_k` the normalized
/// subspace polynomial of `Ŵ₄(β₄), …, Ŵ₄(β_{3+k})` at `Ŵ₄(β_{4+k})`.
fn x_prime(roots: &[F64], zeta: F128) -> Vec<F128> {
    let gam: Vec<F64> = (0..4).map(|j| what_k(roots, F64(verifier::subdomain::vector(4 + j)), 5)[4]).collect();
    novel_e(&what_e(&normalizers(&gam), zeta, 4), 16)
}

/// The inverse of `AdditiveNttF64::inverse_transform`: novel coefficients to the values at `point(0 .. 2^k)`.
fn forward(ntt: &AdditiveNttF64, data: &mut [F64]) {
    let log_d = data.len().trailing_zeros() as usize;
    for layer in 0..log_d {
        let half = 1usize << (log_d - layer - 1);
        for block in 0..1usize << layer {
            let t = ntt.twiddle(layer, block);
            let start = block << (log_d - layer);
            for i0 in start..start + half {
                let i1 = i0 | half;
                let u = data[i0] + data[i1] * t;
                data[i0] = u;
                data[i1] += u;
            }
        }
    }
}

/// [`forward`] of `E` coefficients (zero-padded to `2^k`).
fn forward_e(ntt: &AdditiveNttF64, coeffs: &[F128], k: usize) -> Vec<F128> {
    let (mut a, mut b) = (vec![F64::ZERO; 1 << k], vec![F64::ZERO; 1 << k]);
    for (i, c) in coeffs.iter().enumerate() {
        (a[i], b[i]) = (F64(c.c0), F64(c.c1));
    }
    forward(ntt, &mut a);
    forward(ntt, &mut b);
    a.iter().zip(&b).map(|(x, y)| F128::new(x.0, y.0)).collect()
}

/// `E` values at `point(0 .. 2^k)` to novel coefficients.
fn inverse_e(ntt: &AdditiveNttF64, vals: &[F128]) -> Vec<F128> {
    let mut a: Vec<F64> = vals.iter().map(|v| F64(v.c0)).collect();
    let mut b: Vec<F64> = vals.iter().map(|v| F64(v.c1)).collect();
    ntt.inverse_transform(&mut a);
    ntt.inverse_transform(&mut b);
    a.iter().zip(&b).map(|(x, y)| F128::new(x.0, y.0)).collect()
}

/// `W = γ₀·V mod N` (`N = X₁₆ + ζ`): the product's 32 novel coefficients `d` from 32 points, `W_u = d_u + ζ·d_{16+u}`.
fn w_mod_n(gamma0: &[F128], v: &[F128], zeta: F128) -> Vec<F128> {
    let ntt = AdditiveNttF64::standard(5);
    let (a, b) = (forward_e(&ntt, gamma0, 5), forward_e(&ntt, v, 5));
    let d = inverse_e(&ntt, &a.iter().zip(&b).map(|(&x, &y)| x * y).collect::<Vec<_>>());
    assert_eq!(d[31], F128::ZERO, "deg γ₀·V ≤ 30");
    (0..16).map(|u| d[u] + zeta * d[16 + u]).collect()
}

/// The multilinear fold `v'_k = v_{2k} + r·(v_{2k} + v_{2k+1})`.
fn fold(v: &[F128], r: F128) -> Vec<F128> {
    v.chunks_exact(2).map(|p| p[0] + r * (p[0] + p[1])).collect()
}

/// `α^ℓ`, `ℓ < 16` (the packed sample's lane weights).
fn alpha_powers(alpha: F128) -> Vec<F128> {
    primitives::field::powers(alpha, 16)
}

/// The packed sample's row weights `ψ_{4ℓ+j} = b_j α^ℓ`, `b = (1, x, y, xy)` (the basis of `coords4`).
fn psi_rows(alpha: F128) -> Vec<F128> {
    let b = [F128::new(1, 0), F128::new(2, 0), F128::new(0, 1), F128::new(0, 2)];
    alpha_powers(alpha).iter().flat_map(|&a| b.map(|bj| bj * a)).collect()
}

/// `G_E(x)` at a domain point from the 16 lane values there.
#[allow(clippy::too_many_arguments)]
fn g_e_at(
    lanes: &[F128],
    x: F64,
    w4: F64,
    s: &Samples,
    apow: &[Vec<F128>],
    gamma_t: &[F128],
    eq4: &[F128],
    gamma0_x: F128,
    w_x: F128,
    zeta: F128,
) -> F128 {
    let mut acc = F128::ZERO;
    for t in 0..PQ2_SAMPLES {
        let mut st = s.v[t];
        for (l, &e) in lanes.iter().enumerate() {
            st += apow[t][l] * e;
        }
        acc += gamma_t[t] * st * (ek(x) + s.xi[t]).inv();
    }
    let lr: F128 = lanes.iter().zip(eq4).map(|(&l, &e)| l * e).sum();
    acc + (gamma0_x * lr + w_x) * (ek(w4) + zeta).inv()
}

// ------------------------------------------------------------------------------------------- prover

/// The short samples level 1 sends (kept for level 2's response).
struct Samples {
    xi: Vec<F128>,
    alpha: Vec<F128>,
    v: Vec<F128>,
}

static SAMPLES: std::sync::Mutex<Option<Samples>> = std::sync::Mutex::new(None);

/// The dev reference verifier's statement: level 2's claim and weight, and where level 2's openings start in the payload.
struct DevStatement {
    claim: F128,
    w: Vec<F128>,
    pay_off: usize,
    /// the prover's `h`, `V`, `W` (dev diagnostics of a reject)
    hvw: (Vec<F128>, Vec<F128>, Vec<F128>),
}

static DEV: std::sync::Mutex<Option<DevStatement>> = std::sync::Mutex::new(None);

/// Dev negative controls (`LVM6_PQ2_TAMPER=v|sc|h|vp|g`): one byte of the named message flipped before it is absorbed;
/// the prover continues on the transcript with the flipped bytes and its own honest values, so every PoW passes and
/// the verifier must reject on the algebra.
fn tamper(what: &str) -> bool {
    std::env::var("LVM6_PQ2_TAMPER").is_ok_and(|v| v == what)
}

fn flip(e: F128, byte: usize) -> F128 {
    let mut b = [e.c0.to_le_bytes(), e.c1.to_le_bytes()].concat();
    b[byte] ^= 1;
    F128::new(u64::from_le_bytes(b[..8].try_into().unwrap()), u64::from_le_bytes(b[8..].try_into().unwrap()))
}

/// Whether level `i` runs H-PQ2 (shape B's level 2).
pub(super) fn on(sh: &fs6::params::Shape, i: usize) -> bool {
    fs6::params::B_PQ2 && *sh == fs6::params::PB && i == 2
}

/// `v_t = Σ_ℓ α_t^ℓ L_ℓ(ξ_t)` for every sample, from level 2's message (`F128x8` unreduced accumulation).
fn sample_answers(f: &[F128], xi: &[F128], alpha: &[F128]) -> Vec<F128> {
    let (roots, roots_inv) = domain_roots_cached();
    parallel::map_collect(xi.len(), |t| {
        let x = novel_e_256(roots, roots_inv, xi[t]);
        let mut acc0 = Acc8Raw::ZERO;
        let mut acc1 = Acc8Raw::ZERO;
        for c in 0..COEFS {
            let xc = F128x8::splat(x[c]);
            let f0 = F128x8::from_array(f[16 * c..16 * c + 8].try_into().unwrap());
            let f1 = F128x8::from_array(f[16 * c + 8..16 * c + 16].try_into().unwrap());
            acc0.add_mul(xc, f0);
            acc1.add_mul(xc, f1);
        }
        let mut ap = [F128::ZERO; 16];
        let mut p = F128::ONE;
        let a = alpha[t];
        for slot in &mut ap {
            *slot = p;
            p = p * a;
        }
        let mut dot = Dot8::ZERO;
        dot.add_mul(F128x8::from_array(ap[..8].try_into().unwrap()), acc0.reduce_lanes());
        dot.add_mul(F128x8::from_array(ap[8..].try_into().unwrap()), acc1.reduce_lanes());
        dot.reduce()
    })
}

/// Level 1 after the level-2 commitment (in place of its OOD claim): `E(fold)` (high part), `CAP(2)`, `B`, the samples
/// `G(0), D(2ℓ - 1), E(ℓ)`, `B`, the query group and the list-free glue `w += λ·basis`, `E(1)`. Returns level 2's `(f, w)`.
#[allow(clippy::too_many_arguments)]
pub(super) fn level1_tail(
    tr: &mut Transcript,
    sh: &fs6::params::Shape,
    i: usize,
    f: Vec<F128>,
    mut w: Vec<F128>,
    high: &[F128],
    next: &Committed,
    cur: &Committed,
    mode: &mut OpenMode<'_>,
    check: bool,
    claim: &mut F128,
) -> (Vec<F128>, Vec<F128>) {
    let l = &sh.levels[i];
    let mu = l.log_msg_cols as usize;
    assert!(verifier::subdomain::active() && f.len() == 16 * COEFS && w.len() == f.len());
    tr.absorb_e(&high.iter().copied().map(fs_f).collect::<Vec<_>>());
    tr.absorb_cap(next.tree.cap());
    tr.bind();
    let mut d = vec![f_of(tr.ground(sh.levels[i + 1].grind_ood))];
    d.extend(tr.draws(2 * PQ2_SAMPLES - 1).into_iter().map(f_of));
    let xi: Vec<F128> = d.iter().step_by(2).copied().collect();
    let alpha: Vec<F128> = d.iter().skip(1).step_by(2).copied().collect();
    // smpOK (one set: every `ξ_t ∉ K`); a refused sample is redrawn with the next nonce, which DIET-Wire's zero word
    // for this group cannot carry: the prover aborts (probability ≤ ℓ·2^-64)
    assert!(xi.iter().all(|x| x.c1 != 0), "H-PQ2: a sample point in K (redraw unsupported by the wire)");
    let ts = std::time::Instant::now();
    let v = sample_answers(&f, &xi, &alpha);
    if std::env::var_os("LVM6_R5_LAPS").is_some() {
        eprintln!("pq2 L1 sample answers {:.6} s", ts.elapsed().as_secs_f64()); // dev (H-PQ2)
    }
    let mut sent = v.clone();
    if tamper("v") {
        sent[7] = flip(sent[7], 3);
    }
    tr.absorb_e(&sent.iter().copied().map(fs_f).collect::<Vec<_>>());
    tr.bind();
    if check {
        check_conventions(&f, &xi[0], &alpha[0], v[0]);
    }
    *SAMPLES.lock().unwrap() = Some(Samples { xi, alpha, v });
    let OpenMode::Compact(ctx) = mode else { panic!("H-PQ2: shape B opens compact") };
    assert_eq!(c5_policy(), C5Policy::Graded, "H-PQ2: graded query draws");
    let used = ctx.payload.len();
    let lim = ctx.h_rem.saturating_sub(fs6::search::RESERVE_L2);
    let (pos, _sz, spent) = tr.draw_graded_positions(l, query_t(sh, i).expect("graded PoW threshold"), i, l.leaf_bytes, used, lim);
    ctx.h_rem = ctx.h_rem.saturating_sub(spent);
    let lambda = f_of(tr.draw());
    open_level_compact(tr, cur, &[], &pos, 0, 0, ctx.payload);
    if let Some(ref mut ps_out) = ctx.positions {
        ps_out.push(pos.clone());
    }
    let basis = pcs::open6::induce(mu, l.ht as usize - mu, &pos, &primitives::field::powers(lambda, pos.len()));
    let query_sum = lambda * dot_e(&f, &basis);
    tr.absorb_e(&[fs_f(query_sum)]);
    parallel::chunks_mut(&mut w, 1 << 10, |c, out| {
        for (k, o) in out.iter_mut().enumerate() {
            *o += lambda * basis[(c << 10) + k];
        }
    });
    if check {
        *claim += query_sum;
        assert_eq!(*claim, dot_e(&f, &w), "level {i}: the list-free glue keeps the claim");
    }
    (f, w)
}

/// Check mode: the conventions the protocol rests on, numerically (`B` coordinates, the novel basis at `point(p)` and at
/// `ξ`, the 256-point transforms, `X'`).
fn check_conventions(f: &[F128], xi: &F128, alpha: &F128, v0: F128) {
    let roots = domain_roots();
    let vr: Vec<F64> = verifier::subspace_roots(8).iter().map(|k| F64(k.0)).collect();
    assert_eq!(roots, vr, "H-PQ2: the domain normalizers");
    for i in 0..32 {
        let b = verifier::subdomain::BASIS[i];
        assert_eq!(F64(verifier::subdomain::BASIS[32 + i]), F64(2) * F64(b), "BASIS[32 + i] = x·BASIS[i]");
        assert_eq!(F64(b).pow(1u128 << 32), F64(b), "BASIS[i] ∈ GF(2^32)");
    }
    for &k in &[f[0].c0, f[1].c1, 0x0123_4567_89ab_cdef] {
        let (a, b) = coords(k);
        assert_eq!(bk(a) + F64(2) * bk(b), F64(k), "k = a + x·b");
    }
    // v₀ directly: U_i(ξ) row by row
    let x = novel_e(&what_e(&roots, *xi, 8), COEFS);
    let ap = psi_rows(*alpha);
    let mut v = F128::ZERO;
    for i in 0..ROWS_B {
        let (l, j) = (i / 4, i % 4);
        let ui: F128 = (0..COEFS).map(|c| x[c].mul_base(coords4(f[16 * c + l])[j])).sum();
        v += ap[i] * ui;
    }
    assert_eq!(v, v0, "H-PQ2: v₀ row by row");
    // the 256-point transform evaluates the novel basis at point(j)
    let ntt = AdditiveNttF64::standard(8);
    let lane0: Vec<F128> = (0..COEFS).map(|c| f[16 * c]).collect();
    let ev = forward_e(&ntt, &lane0, 8);
    for j in [0usize, 1, 77, 255] {
        let xb = novel_k(&what_k(&roots, F64(expand(j as u64)), 8), COEFS);
        let direct: F128 = lane0.iter().zip(&xb).map(|(&c, &b)| c.mul_base(b)).sum();
        assert_eq!(ev[j], direct, "H-PQ2: forward transform at point({j})");
    }
    assert_eq!(inverse_e(&ntt, &ev), lane0, "H-PQ2: inverse transform");
    // X'_{c'}(Ŵ₄(x)) = X_{16c'}(x)
    let xp = F64(expand(123_457));
    let wk = what_k(&roots, xp, 8);
    let xb = novel_k(&wk, COEFS);
    let xq = x_prime(&roots, ek(wk[4]));
    for c in 0..16 {
        assert_eq!(xq[c], ek(xb[16 * c]), "H-PQ2: X' at Ŵ₄(x)");
    }
}

/// Level 2 under H-PQ2: the sumcheck, `h`, `ζ`, `v'`, `γ`, the response `g`, the bind, the query group and the openings.
/// Returns nothing; the caller pushes the level's time.
pub(super) fn level2(
    tr: &mut Transcript,
    sh: &fs6::params::Shape,
    fw: (Vec<F128>, Vec<F128>),
    cur: &Committed,
    mode: &mut OpenMode<'_>,
    check: bool,
    claim_in: F128,
) {
    let i = 2;
    let l = &sh.levels[i];
    let (f, w) = fw;
    assert!(f.len() == 16 * COEFS && w.len() == f.len());
    let s = SAMPLES.lock().unwrap().take().expect("H-PQ2: level 1's samples");
    let dev = std::env::var_os("LVM6_PQ2_VERIFY").is_some();
    let roots = domain_roots();
    let laps = std::env::var_os("LVM6_R5_LAPS").is_some();
    let t0 = std::time::Instant::now();
    // the sumcheck (in-place folding + F128x8 unreduced accumulation)
    let (mut fv, mut wv, mut claim) = (f.clone(), w.clone(), claim_in);
    let (mut rs, mut f4, mut h) = (Vec::with_capacity(PQ2_SC_ROUNDS), Vec::new(), Vec::new());
    for k in 0..PQ2_SC_ROUNDS {
        let len = fv.len();
        let (c0, c2) = if len >= 16 {
            let (mut d0, mut d2) = (Dot8::ZERO, Dot8::ZERO);
            for j in (0..len).step_by(16) {
                let fa = F128x8::from_array(fv[j..j + 8].try_into().unwrap());
                let fb = F128x8::from_array(fv[j + 8..j + 16].try_into().unwrap());
                let wa = F128x8::from_array(wv[j..j + 8].try_into().unwrap());
                let wb = F128x8::from_array(wv[j + 8..j + 16].try_into().unwrap());
                let (fe, fo) = F128x8::even_odd(fa, fb);
                let (we, wo) = F128x8::even_odd(wa, wb);
                d0.add_mul(fe, we);
                d2.add_mul(fe + fo, we + wo);
            }
            (d0.reduce(), d2.reduce())
        } else {
            let (mut c0, mut c2) = (F128::ZERO, F128::ZERO);
            for j in 0..len / 2 {
                c0 += fv[2 * j] * wv[2 * j];
                c2 += (fv[2 * j] + fv[2 * j + 1]) * (wv[2 * j] + wv[2 * j + 1]);
            }
            (c0, c2)
        };
        let c0s = if tamper("sc") && k == 5 { flip(c0, 1) } else { c0 };
        tr.absorb_e(&[c0s, c2].map(fs_f));
        let r = f_of(tr.ground(PQ2_G_SC));
        claim = c0 + r * (claim + c2) + r * r * c2;
        let half = len / 2;
        if len >= 16 {
            let rv = F128x8::splat(r);
            for j in (0..half).step_by(8) {
                let fa = F128x8::from_array(fv[2 * j..2 * j + 8].try_into().unwrap());
                let fb = F128x8::from_array(fv[2 * j + 8..2 * j + 16].try_into().unwrap());
                let wa = F128x8::from_array(wv[2 * j..2 * j + 8].try_into().unwrap());
                let wb = F128x8::from_array(wv[2 * j + 8..2 * j + 16].try_into().unwrap());
                let (fe, fo) = F128x8::even_odd(fa, fb);
                let (we, wo) = F128x8::even_odd(wa, wb);
                (fe + rv * (fe + fo)).store_into((&mut fv[j..j + 8]).try_into().unwrap());
                (we + rv * (we + wo)).store_into((&mut wv[j..j + 8]).try_into().unwrap());
            }
        } else {
            for j in 0..half {
                fv[j] = fv[2 * j] + r * (fv[2 * j] + fv[2 * j + 1]);
                wv[j] = wv[2 * j] + r * (wv[2 * j] + wv[2 * j + 1]);
            }
        }
        fv.truncate(half);
        wv.truncate(half);
        rs.push(r);
        if k == 3 {
            f4 = fv.clone();
        }
        if k == 7 {
            h = fv.clone();
        }
    }
    if check {
        assert_eq!(claim, fv[0] * wv[0], "H-PQ2: the sumcheck ends at f̃(r)·w̃(r)");
    }
    // h, ζ
    let mut hs = h.clone();
    if tamper("h") {
        hs[3] = flip(hs[3], 2);
    }
    tr.absorb_e(&hs.iter().copied().map(fs_f).collect::<Vec<_>>());
    let zeta = f_of(tr.ground_with(PQ2_G_ZETA, |e| e[1] != 0));
    let xq = x_prime(&roots, zeta);
    let v: Vec<F128> = (0..16).map(|u| (0..16).map(|c| xq[c] * f4[u + 16 * c]).sum()).collect();
    if check {
        let eq = primitives::multilinear::eq_table(&rs[4..8]);
        let hz: F128 = h.iter().zip(&xq).map(|(&a, &b)| a * b).sum();
        assert_eq!(hz, v.iter().zip(&eq).map(|(&a, &b)| a * b).sum::<F128>(), "H-PQ2: Σ eq·V = h(ζ)");
    }
    let mut vs = v[..15].to_vec();
    if tamper("vp") {
        vs[9] = flip(vs[9], 5);
    }
    tr.absorb_e(&vs.iter().copied().map(fs_f).collect::<Vec<_>>());
    // γ
    let mut d = vec![f_of(tr.ground(PQ2_G_GAMMA))];
    d.extend(tr.draws(PQ2_GAMMA_DRAWS - 1).into_iter().map(f_of));
    let (gamma_t, gamma0) = (d[..PQ2_SAMPLES].to_vec(), d[PQ2_SAMPLES..].to_vec());
    let t_msgs = t0.elapsed().as_secs_f64();
    // the response on V₈ (packed 16-lane NTT + Montgomery batch inversion + F128x8)
    let w_n = w_mod_n(&gamma0, &v, zeta);
    let ntt = AdditiveNttF64::standard(8);
    let lanes = forward_lanes16(&ntt, &f);
    let (g0x, wx) = (forward_e(&ntt, &gamma0, 8), forward_e(&ntt, &w_n, 8));
    let eq4 = primitives::multilinear::eq_table(&rs[..4]);
    let eq4_x8 = [
        F128x8::from_array(eq4[..8].try_into().unwrap()),
        F128x8::from_array(eq4[8..].try_into().unwrap()),
    ];
    let apow_x8: [[F128x8; 2]; PQ2_SAMPLES] = core::array::from_fn(|t| {
        let mut ap = [F128::ZERO; 16];
        let mut p = F128::ONE;
        let a = s.alpha[t];
        for slot in &mut ap {
            *slot = p;
            p = p * a;
        }
        [
            F128x8::from_array(ap[..8].try_into().unwrap()),
            F128x8::from_array(ap[8..].try_into().unwrap()),
        ]
    });
    let pts = domain_pts_v8();
    let ge: Vec<F128> = parallel::map_collect(COEFS, |j| {
        g_e_at_fast(&lanes[j], pts[j].0, pts[j].1, &s, &apow_x8, &gamma_t, &eq4_x8, g0x[j], wx[j], zeta)
    });
    let mut g: Vec<F64> = ge.iter().map(|&e| tau(e)).collect();
    ntt.inverse_transform(&mut g);
    assert_eq!(g[255], F64::ZERO, "H-PQ2: deg g < 255 (G_E is a polynomial of degree < 255)");
    let codes: Vec<u32> = g
        .iter()
        .map(|&c| {
            let (a, b) = coords(c.0);
            assert_eq!(b, 0, "H-PQ2: g has coefficients in B");
            a
        })
        .collect();
    let mut words: Vec<u64> = (0..PQ2_G_WORDS).map(|k| u64::from(codes[2 * k]) | u64::from(codes[2 * k + 1]) << 32).collect();
    if tamper("g") {
        words[40] ^= 1 << 8;
    }
    tr.absorb_k(&words);
    tr.bind();
    let t_resp = t0.elapsed().as_secs_f64();
    // the queries (H-PQ2 optimal stopping with shared candidate budget `ctx.h_rem`)
    let OpenMode::Compact(ctx) = mode else { panic!("H-PQ2: shape B opens compact") };
    let stop = std::env::var("LVM6_PQ2_STOP").ok().and_then(|v| v.parse().ok()).unwrap_or(fs6::search::L2_STOP);
    let tries = std::env::var("LVM6_PQ2_TRIES").ok().and_then(|v| v.parse().ok()).unwrap_or(fs6::search::TRIES[i]);
    let used = ctx.payload.len();
    let (pos, _, spent) = tr.draw_graded_positions_hpq2(l, query_t(sh, i).expect("H-PQ2 threshold"), i, l.leaf_bytes, stop, tries, ctx.h_rem);
    ctx.h_rem = ctx.h_rem.saturating_sub(spent);
    assert_eq!(pos.len(), PQ2_QUERIES);
    open_level_compact(tr, cur, &[], &pos, 0, 0, ctx.payload);
    if let Some(ref mut ps_out) = ctx.positions {
        ps_out.push(pos.clone());
    }
    if check {
        let rows = cur.opened_rows(&[], &pos.iter().copied().collect::<std::collections::BTreeSet<_>>().into_iter().collect::<Vec<_>>());
        let mut sorted = pos.clone();
        sorted.sort_unstable();
        sorted.dedup();
        for &p in &pos {
            let mut b = Vec::new();
            cur.leaf(p, &mut b, rows.as_deref().map(|r| (&sorted[..], r)));
            let x = F64(expand(p as u64));
            let wk = what_k(&roots, x, 8);
            let xb = novel_k(&wk, COEFS);
            let row: Vec<F128> = (0..16).map(|ln| (0..COEFS).map(|c| f[16 * c + ln].mul_base(xb[c])).sum()).collect();
            for (ln, e) in row.iter().enumerate() {
                assert_eq!(fs6::codec::get_e(&b[16 * ln..]), fs_f(*e), "H-PQ2: lane {ln} at {p} is the committed row");
            }
            let g0p: F128 = gamma0.iter().zip(&xb).map(|(&c, &b)| c.mul_base(b)).sum();
            let wp: F128 = w_n.iter().zip(&xb).map(|(&c, &b)| c.mul_base(b)).sum();
            let apow: Vec<Vec<F128>> = s.alpha.iter().map(|&a| alpha_powers(a)).collect();
            let ge = g_e_at(&row, x, wk[4], &s, &apow, &gamma_t, &eq4, g0p, wp, zeta);
            let gp: F64 = g.iter().zip(&xb).map(|(&c, &b)| c * b).sum();
            assert_eq!(tau(ge), gp, "H-PQ2: g(x_p) = τ(G_E(x_p)) at {p}");
        }
    }
    if dev {
        let claim = dot_e(&f, &w);
        *DEV.lock().unwrap() = Some(DevStatement { claim, w, pay_off: used, hvw: (h.clone(), v.clone(), w_n.clone()) });
    }
    if laps {
        eprintln!(
            "pq2 L2 laps: messages {t_msgs:.6} s, response {:.6} s, queries+open {:.6} s, candidates {}",
            t_resp - t_msgs,
            t0.elapsed().as_secs_f64() - t_resp,
            tr.candidates
        ); // dev (H-PQ2)
    }
}

// ------------------------------------------------------------------------------------------- dev reference verifier

/// A replay of the hash chain over the proof's front and the trace's answers (the oracle's signed answers): each chain
/// query is rebuilt from `st ‖ buf (‖ nonce)` and must be the trace's next query.
struct Chain<'a> {
    front: &'a [u8],
    at: usize,
    trace: &'a fs6::Trace,
    ti: usize,
    st: Digest,
    buf: Vec<u8>,
}

impl<'a> Chain<'a> {
    fn read(&mut self, n: usize) -> Result<&'a [u8], String> {
        let b = self.front.get(self.at..self.at + n).ok_or("front too short")?;
        self.at += n;
        Ok(b)
    }
    fn absorb(&mut self, n: usize) -> Result<&'a [u8], String> {
        let b = self.read(n)?;
        self.buf.extend_from_slice(b);
        Ok(b)
    }
    fn e(&mut self, n: usize) -> Result<Vec<F128>, String> {
        let b = self.absorb(16 * n)?;
        Ok((0..n).map(|k| f_of(fs6::codec::get_e(&b[16 * k..]))).collect())
    }
    fn ask(&mut self, q: Vec<u8>) -> Result<Digest, String> {
        let (tq, a) = self.trace.get(self.ti).ok_or("trace too short")?;
        if *tq != q {
            return Err(format!("trace query {} is not the replayed chain query", self.ti));
        }
        self.ti += 1;
        self.st = *a;
        self.buf.clear();
        Ok(*a)
    }
    /// `G` at threshold `t` (`None`: no PoW, grind 0): the draw.
    fn ground(&mut self, t: Option<u64>) -> Result<F128, String> {
        let nonce = self.read(8)?;
        let q = [&self.st[..], &self.buf, nonce].concat();
        let a = self.ask(q)?;
        if t.is_some_and(|t| !fs6::codec::pow_ok_t(&a, t)) {
            return Err(format!("PoW fails at trace query {}", self.ti - 1));
        }
        Ok(f_of(fs6::codec::chi(&a)))
    }
    fn draw(&mut self) -> Result<F128, String> {
        let q = self.st.to_vec();
        Ok(f_of(fs6::codec::chi(&self.ask(q)?)))
    }
    fn bind(&mut self) -> Result<(), String> {
        let q = [&self.st[..], &self.buf].concat();
        self.ask(q).map(|_| ())
    }
}

/// Where part `name` (`6.6L1` or `6.6L2`) starts in the compact logical front (`HDR ‖ BODY`, the openings in the payload).
fn front_off(name: &str) -> usize {
    let sh = &fs6::params::PB;
    let (raw, _, _, _) = fs6::schedule::part_position_b(sh, name);
    let before = if name == "6.6L2" { 2 } else { 1 };
    sh.hdr_len() + raw - sh.levels[..before].iter().map(|l| l.queries * l.opening_bytes()).sum::<usize>()
}

fn require(ok: bool, why: &str) -> Result<(), String> {
    if ok { Ok(()) } else { Err(why.to_string()) }
}

/// The reference verifier of H-PQ2's messages on a shape-B proof: from the logical front (`HDR ‖ BODY`), the payload and
/// the trace, given level 2's statement (claim, weight) and the payload offset of level 2's openings. Replays the chain
/// from part `6.6L1`'s start (level 1's fold rounds and query group are replayed for the chain only), then checks:
/// the samples' points `ξ_t ∉ K`; the sumcheck and `σ₁₂ = w̃(r)·h̃(r₉..₁₂)`; `ζ ∉ K`; `V₁₅`; `W`; `g`'s 255 coefficients; the PoW of every
/// new group; the 9 rows against the trace's leaf queries and their paths up to the level-2 cap; and
/// `g(x_p) = τ(G_E(x_p))` at every query.
fn verify(front: &[u8], payload: &[u8], trace: &fs6::Trace, st: &DevStatement) -> Result<(), String> {
    use fs6::schedule::Item;
    let sh = &fs6::params::PB;
    let roots = domain_roots();
    let (_, _, q_idx, _) = fs6::schedule::part_position_b(sh, "6.6L1");
    let mut ch = Chain { front, at: front_off("6.6L1"), trace, ti: q_idx, st: [0; 32], buf: Vec::new() };
    // the chain state and pending bytes at the part's start: the answer of level 0's last chain query (its `λ` draw,
    // before its openings) and level 0's query sum `E(1)`
    let l0 = &sh.levels[0];
    ch.st = trace[q_idx - 1 - l0.queries * (1 + l0.path())].1;
    let pending = {
        let (mut p, mut ig) = (0usize, false);
        let mut pend = 0;
        for (n, items) in fs6::schedule::fixed_parts_b(sh) {
            if n == "6.6L1" {
                pend = p;
                break;
            }
            let (_, q) = fs6::schedule::tally_from(sh, &items, p, ig).unwrap();
            p = q;
            ig = items.iter().rev().find_map(|x| match x {
                Item::G(_) => Some(true),
                Item::B => Some(false),
                _ => None,
            }).unwrap_or(ig);
        }
        pend
    };
    ch.buf = front[ch.at - pending..ch.at].to_vec();
    // 6.6L1
    let l1 = &sh.levels[1];
    let t_fold1 = fs6::params::pb_t(fs6::params::PbGroup::Fold(1));
    for _ in 0..l1.fold {
        ch.e(4)?;
        ch.ground(t_fold1)?;
        ch.draw()?;
    }
    ch.e(l1.fold)?;
    let cap = ch.absorb(32)?.to_vec();
    ch.bind()?;
    let mut d = vec![ch.ground(None)?];
    for _ in 0..2 * PQ2_SAMPLES - 1 {
        d.push(ch.draw()?);
    }
    let s = Samples {
        xi: d.iter().step_by(2).copied().collect(),
        alpha: d.iter().skip(1).step_by(2).copied().collect(),
        v: ch.e(PQ2_SAMPLES)?,
    };
    ch.bind()?;
    require(s.xi.iter().all(|x| x.c1 != 0), "a sample point in K")?;
    ch.ground(fs6::params::pb_t(fs6::params::PbGroup::Query(1)))?;
    for _ in 0..l1.position_draws() {
        ch.draw()?;
    }
    ch.ti += l1.queries * (1 + l1.path());
    ch.e(1)?;
    // 6.6L2
    let l2 = &sh.levels[2];
    let mut claim = st.claim;
    let mut rs = Vec::new();
    for _ in 0..PQ2_SC_ROUNDS {
        let c = ch.e(2)?;
        let r = ch.ground(Some(1u64 << (64 - PQ2_G_SC)))?;
        claim = c[0] + r * (claim + c[1]) + r * r * c[1];
        rs.push(r);
    }
    let mut wr = st.w.clone();
    for &r in &rs {
        wr = fold(&wr, r);
    }
    let h = ch.e(16)?;
    let zeta = ch.ground(Some(1u64 << (64 - PQ2_G_ZETA)))?;
    require(zeta.c1 != 0, "ζ in K")?;
    let eq_hi = primitives::multilinear::eq_table(&rs[8..12]);
    let hr: F128 = h.iter().zip(&eq_hi).map(|(&a, &b)| a * b).sum();
    require(claim == wr[0] * hr, "σ₁₂ ≠ w̃(r)·Σ eq(r₉..₁₂; c) h_c")?;
    let xq = x_prime(&roots, zeta);
    let hz: F128 = h.iter().zip(&xq).map(|(&a, &b)| a * b).sum();
    let mut v = ch.e(15)?;
    let eq_mid = primitives::multilinear::eq_table(&rs[4..8]);
    require(eq_mid[15] != F128::ZERO, "eq₁₅ = 0")?;
    let part: F128 = v.iter().zip(&eq_mid).map(|(&a, &b)| a * b).sum();
    v.push((hz + part) * eq_mid[15].inv());
    let mut d = vec![ch.ground(Some(1u64 << (64 - PQ2_G_GAMMA)))?];
    for _ in 0..PQ2_GAMMA_DRAWS - 1 {
        d.push(ch.draw()?);
    }
    let (gamma_t, gamma0) = (&d[..PQ2_SAMPLES], &d[PQ2_SAMPLES..]);
    // W = γ₀·V mod N: the product at the 32 points of V₅ by direct novel-basis evaluation, then its coefficients
    let ntt5 = AdditiveNttF64::standard(5);
    let prod: Vec<F128> = (0..32u64)
        .map(|j| {
            let xb = novel_k(&what_k(&roots, F64(expand(j)), 4), 16);
            let a: F128 = gamma0.iter().zip(&xb).map(|(&c, &b)| c.mul_base(b)).sum();
            let b: F128 = v.iter().zip(&xb).map(|(&c, &b)| c.mul_base(b)).sum();
            a * b
        })
        .collect();
    let dd = inverse_e(&ntt5, &prod);
    let w_n: Vec<F128> = (0..16).map(|u| dd[u] + zeta * dd[16 + u]).collect();
    if std::env::var_os("LVM6_PQ2_DIAG").is_some() {
        eprintln!("pq2 diag: h {} V {} W {}", h == st.hvw.0, v == st.hvw.1, w_n == st.hvw.2);
    }
    let gw = ch.absorb(8 * PQ2_G_WORDS)?;
    let words: Vec<u64> = gw.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())).collect();
    require(words[PQ2_G_WORDS - 1] >> 32 == 0, "g's coefficient 255 is not zero")?;
    let g: Vec<F64> = (0..COEFS).map(|c| bk((words[c / 2] >> (32 * (c % 2))) as u32)).collect();
    ch.bind()?;
    let mut dq = vec![ch.ground(Some(1u64 << (64 - l2.grind_query)))?];
    for _ in 1..l2.position_draws() {
        dq.push(ch.draw()?);
    }
    require(ch.at == front.len(), "front not consumed")?;
    let pos = fs6::merkle::positions(&dq.iter().map(|&e| fs_f(e)).collect::<Vec<_>>(), l2.ht, l2.queries);
    // rows: one per distinct position in first-occurrence order
    let mut rows = std::collections::HashMap::new();
    let mut off = st.pay_off;
    for &p in &pos {
        if let std::collections::hash_map::Entry::Vacant(e) = rows.entry(p) {
            e.insert(payload.get(off..off + l2.leaf_bytes).ok_or("payload too short")?.to_vec());
            off += l2.leaf_bytes;
        }
    }
    // the leaf queries and the paths (the trace's node queries hold the siblings)
    let widths = fs6::merkle::WIDTHS[2];
    let code = |t: u16| ((256 - t) / 4) as u8;
    let ht = l2.ht as usize;
    let mut dg = Vec::new();
    for &p in &pos {
        let (q, a) = trace.get(ch.ti).ok_or("trace too short")?;
        let mut want = vec![0u8; fs6::merkle::leaf_pad(2)];
        want.extend_from_slice(&rows[&p]);
        want.push(0xe0 + code(widths[ht]));
        want.extend_from_slice(&(((2usize << 29) + (1 << ht) + p) as u32).to_le_bytes());
        require(*q == want, "a leaf query is not the opened row")?;
        dg.push(*a);
        ch.ti += 1;
    }
    for lvl in 0..ht - l2.lv as usize {
        for (k, &p) in pos.iter().enumerate() {
            let (q, a) = trace.get(ch.ti).ok_or("trace too short")?;
            let child_depth = ht - lvl;
            let mut c = dg[k];
            fs6::merkle::trim_graded(&mut c, widths[child_depth]);
            let side = if (p >> lvl) & 1 == 1 { 32 } else { 0 };
            require(q.len() == 69 && q[side..side + 32] == c, "a node query does not hold its child")?;
            require(q[64] == 0xf0 + code(widths[child_depth - 1]), "a node query's tag")?;
            let id = ((2usize << 29) + (1 << (child_depth - 1)) + (p >> (lvl + 1))) as u32;
            require(q[65..69] == id.to_le_bytes(), "a node query's id")?;
            dg[k] = *a;
            ch.ti += 1;
        }
    }
    require(dg.iter().all(|d| d[..] == cap[..]), "a path does not reach the level-2 cap")?;
    // g(x_p) = τ(G_E(x_p))
    let eq4 = primitives::multilinear::eq_table(&rs[..4]);
    let apow: Vec<Vec<F128>> = s.alpha.iter().map(|&a| alpha_powers(a)).collect();
    for &p in &pos {
        let row: Vec<F128> = (0..16).map(|ln| f_of(fs6::codec::get_e(&rows[&p][16 * ln..]))).collect();
        let x = F64(expand(p as u64));
        let wk = what_k(&roots, x, 8);
        let xb = novel_k(&wk, COEFS);
        let g0p: F128 = gamma0.iter().zip(&xb).map(|(&c, &b)| c.mul_base(b)).sum();
        let wp: F128 = w_n.iter().zip(&xb).map(|(&c, &b)| c.mul_base(b)).sum();
        let ge = g_e_at(&row, x, wk[4], &s, &apow, gamma_t, &eq4, g0p, wp, zeta);
        let gp: F64 = g.iter().zip(&xb).map(|(&c, &b)| c * b).sum();
        require(tau(ge) == gp, &format!("g(x_p) ≠ τ(G_E(x_p)) at position {p}"))?;
    }
    Ok(())
}

/// Dev (`LVM6_PQ2_VERIFY`): run the reference verifier on the proof just made, then flip one byte of each new message in
/// a copy of the front and require a reject. Under `LVM6_PQ2_TAMPER` the honest-looking proof must be rejected.
pub(super) fn dev_controls(front: &[u8], payload: &[u8], trace: &fs6::Trace) {
    // shape B's RS domain lies in GF(2^32) (`subdomain::enter(true)`; the prover's scope has ended here)
    let _domain = verifier::subdomain::enter(true);
    let st = DEV.lock().unwrap().take().expect("H-PQ2 dev statement (LVM6_PQ2_VERIFY at prove time)");
    let res = verify(front, payload, trace, &st);
    match std::env::var("LVM6_PQ2_TAMPER") {
        Ok(t) => {
            eprintln!("pq2 verify (prover tamper {t}): {res:?}");
            assert!(res.is_err(), "H-PQ2 control: a tampered proof ({t}) was accepted");
            return;
        }
        Err(_) => {
            eprintln!("pq2 verify (honest): {res:?}");
            assert!(res.is_ok(), "H-PQ2: the reference verifier rejects the honest proof");
        }
    }
    // byte offsets of the new messages in the front
    let sh = &fs6::params::PB;
    let base1 = front_off("6.6L1") + sh.levels[1].fold * 72 + 16 * sh.levels[1].fold + 32 + 8;
    let base2 = front_off("6.6L2");
    eprintln!("pq2 front offsets: 6.6L1 {} (E(ℓ) at {base1}), 6.6L2 {base2}, front {}", front_off("6.6L1"), front.len());
    let msgs = [
        ("v (E(ℓ))", base1 + 16 * 7 + 3),
        ("sumcheck round 6 c0", base2 + 5 * 40 + 1),
        ("h_3", base2 + 12 * 40 + 16 * 3 + 2),
        ("v'_9", base2 + 12 * 40 + 264 + 16 * 9 + 5),
        ("g word 40", base2 + 12 * 40 + 264 + 248 + 8 * 40 + 1),
        ("query nonce", base2 + 12 * 40 + 264 + 248 + 8 * 128),
    ];
    for (name, at) in msgs {
        let mut f = front.to_vec();
        f[at] ^= 1;
        let r = verify(&f, payload, trace, &st);
        eprintln!("pq2 control flip {name} (front byte {at}): {r:?}");
        assert!(r.is_err(), "H-PQ2 control: flip of {name} accepted");
    }
    let mut p = payload.to_vec();
    p[st.pay_off + 100] ^= 1;
    let r = verify(front, &p, trace, &st);
    eprintln!("pq2 control flip L2 row byte: {r:?}");
    assert!(r.is_err(), "H-PQ2 control: flip of an L2 row accepted");
}
