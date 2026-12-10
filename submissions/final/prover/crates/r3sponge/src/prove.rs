//! FORMAT6 v2.4 §6.3 on the v6 transcript: caller (C1, C2), the core (leanVM's `Witness::prove` at `κ_s = 13`), the
//! link (L1–L3), and the stack claims 15, 16, 17–45 of §6.5 in that order.
//!
//! The link (Lean `ksLinkProgE2 13 xl rows`; season 1's `lvm::link::prove_ks`, ported to `F128`): with `ω_l =
//! eq(λ, l)`, the summand `Sc(ρ, k)·Y^ω(k) + eq(ρ, k)·(in^ω(k) + Msg^ω(k))`, `Sc(ρ, k) = [k+1 ∈ rows]·eq(ρ, k+1)`, sums
//! to 0 over `k < 2^13` exactly when every row's input is `cont·Y(x−1) + Msg` (characteristic 2; `LvmE2VKS.contShiftF_eq`).
//! Thirteen plain degree-2 rounds (`c₀, c₂` sent, `c₁ = claim + c₂`) bind `k` to `ρ'`; then `Y^ω, in^ω, M^ω, X^ω` at
//! `ρ'`, with `Msg^ω(ρ') = M + sel·X`, `sel = Π_{j ≥ xl} ρ'_j` (the rows from `split` are the top `2^xl` rows).

use keccak_gkr::{Opening, OutputClaim, WordOpening};
use primitives::field::{F64, F64x8, F128, F128Unreduced, F128x8, Prod8};
use primitives::multilinear::{eq_table, poly_eval};
use primitives::transcript::ProverState;
use r3core::claim::PClaim;
use r3core::layout::{HALF_LOG, MSG_LANES, SP17, SPLIT, SpLay, XL};

use crate::witness::SpongeWitness;

const PACKED: bool = cfg!(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"));

const LANES: usize = 25;
/// FORMAT6 §6.3: every caller and link group has numerator 1 (`G(1)`); the shift rounds are `R(2, 2)`.
pub const G_POINT: u32 = 1;
/// The link's lane point `λ ∈ E^5`.
pub const LANE_BITS: usize = 5;

/// A dev tamper (tests): one prover message of §6.3 off by one, the prover going on with it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tamper {
    None,
    /// `v₇` (C2), also handed to the core as the output claim.
    V7,
    /// `c₀` of shift round `k` (L2).
    LinkRound(usize),
    /// `vals[j]` (L3: 0 `Y`, 1 `in`, 2 `M`, 3 `X`).
    Vals(usize),
}

fn flip(x: F128, on: bool) -> F128 {
    if on { x + F128::ONE } else { x }
}

/// What §6.3 leaves.
pub struct SpongeOut {
    /// C1: the instance point `r ∈ E^13`.
    pub r: Vec<F128>,
    /// C2: `v_l = Ỹ_l(r)` (as sent).
    pub v: [F128; LANES],
    /// The core's middle opening on `SP` (claim 16): point `(r, slot)` (19 coordinates), value `c_out`.
    pub outputs: WordOpening,
    /// The core's input opening on `SP` (claim 15): the 64 slices at `(low, pack, slot)` (19 coordinates).
    pub inputs: Opening,
    /// L1: `ρ ∈ E^13`, `λ ∈ E^5`.
    pub rho: Vec<F128>,
    pub lambda: Vec<F128>,
    /// L2: `ρ'`.
    pub rho_p: Vec<F128>,
    /// L3: `Y, in, M, X` (as sent).
    pub vals: [F128; 4],
    /// Stack claims 15, 16, 17–41, 42–45 (§6.5's order; 31 claims).
    pub claims: Vec<PClaim>,
}

/// §6.3 on `ps` (a v6 state), after the tree batch's `E(64)`. `stack` is the whole `2^25`-word stack, with `SP`
/// and `Y` written by `w`'s [`SpongeWitness::generate`].
pub fn prove_sponge(ps: &mut ProverState, w: &SpongeWitness, stack: &[F64]) -> SpongeOut {
    prove_sponge_with(ps, w, stack, Tamper::None)
}

/// H6: [`prove_sponge`] at the placement `lay` (shape B: `κ_s = 14`, two halves).
pub fn prove_sponge_on(lay: &SpLay, ps: &mut ProverState, w: &SpongeWitness, stack: &[F64]) -> SpongeOut {
    prove_sponge_lay(lay, ps, w, stack, Tamper::None)
}

/// `ρ`-style point of `n` coordinates, one `G(1)` group each.
fn point_groups(ps: &mut ProverState, n: usize) -> Vec<F128> {
    (0..n)
        .map(|_| {
            ps.grind(G_POINT);
            ps.sample()
        })
        .collect()
}

/// [`prove_sponge`] with a [`Tamper`].
pub fn prove_sponge_with(ps: &mut ProverState, w: &SpongeWitness, stack: &[F64], tamper: Tamper) -> SpongeOut {
    prove_sponge_lay(&SP17, ps, w, stack, tamper)
}

/// [`prove_sponge_with`] at the placement `lay`.
pub fn prove_sponge_lay(lay: &SpLay, ps: &mut ProverState, w: &SpongeWitness, stack: &[F64], tamper: Tamper) -> SpongeOut {
    let (sp_log, n) = (lay.sp_log, lay.rows());
    assert!(ps.chain().is_some(), "§6.3 runs on the v6 transcript");
    // C1: r₀ … r₁₂, one G(1) each.
    let r = point_groups(ps, sp_log);
    // C2: v_l = Ỹ_l(r), sharing one `eq_table(&r)` across all 25 parallel base dot products.
    let eq_r = eq_table(&r);
    let v_vec: Vec<F128> = parallel::map_collect(LANES, |l| {
        let col = &stack[lay.y_idx(0, l)..][..n];
        if PACKED && n % 8 == 0 {
            let mut acc = Prod8::ZERO;
            for (e, k) in eq_r.as_chunks::<8>().0.iter().zip(col.as_chunks::<8>().0) {
                acc ^= F128x8::from_array(e).mul_base_unreduced(F64x8::from_array(k));
            }
            acc.reduce()
        } else {
            eq_r.iter()
                .zip(col)
                .fold(F128Unreduced::ZERO, |a, (&e, &k)| a ^ e.mul_base_unreduced(k))
                .reduce()
        }
    });
    let mut v: [F128; LANES] = v_vec.try_into().unwrap();
    v[7] = flip(v[7], tamper == Tamper::V7);
    ps.add_scalars(&v);
    // The core: leanVM's reduction on the SP block (rows 6–10 of §6.2 at κ_s = 13).
    let openings = tracing::info_span!("sponge core")
        .in_scope(|| w.keccak.prove(ps, &stack[lay.sp_base..][..1 << lay.sp_mu()], &OutputClaim { instance: r.clone(), lanes: v }));
    let outputs = openings.outputs.expect("two segments: the middle state is committed");
    let inputs = openings.inputs;
    // L1: ρ ∈ E^13, λ ∈ E^5, one G(1) each.
    let chal = point_groups(ps, sp_log + LANE_BITS);
    let (rho, lambda) = (chal[..sp_log].to_vec(), chal[sp_log..].to_vec());
    let om = eq_table(&lambda);
    let eqr = eq_table(&rho);
    // L2's tables, all off the stack: lane-outer over 512-element chunks avoids 25-way 64 KiB L1D set aliasing
    // and accumulates unreduced with `F128x8::mul_base_unreduced` when `PACKED`.
    let combine_lanes = |base_idx: &(dyn Fn(usize) -> usize + Sync)| -> Vec<F128> {
        let mut out = vec![F128::ZERO; n];
        const CH: usize = 512;
        parallel::chunks_mut(&mut out, CH, |c, chunk| {
            let k0 = c * CH;
            let len = chunk.len();
            if PACKED && len % 8 == 0 {
                let mut acc = vec![Prod8::ZERO; len / 8];
                for l in 0..LANES {
                    let w = F128x8::splat(om[l]);
                    let col = &stack[base_idx(l) + k0..][..len];
                    for (a, k) in acc.iter_mut().zip(col.as_chunks::<8>().0) {
                        *a ^= w.mul_base_unreduced(F64x8::from_array(k));
                    }
                }
                for (dst, a) in chunk.as_chunks_mut::<8>().0.iter_mut().zip(acc) {
                    *dst = a.reduce_lanes().to_array();
                }
            } else {
                let mut acc = vec![F128Unreduced::ZERO; len];
                for l in 0..LANES {
                    let w = om[l];
                    let col = &stack[base_idx(l) + k0..][..len];
                    for (a, &k) in acc.iter_mut().zip(col) {
                        *a ^= w.mul_base_unreduced(k);
                    }
                }
                for (dst, a) in chunk.iter_mut().zip(acc) {
                    *dst = a.reduce();
                }
            }
        });
        out
    };
    let yw = combine_lanes(&|l| lay.y_idx(0, l));
    let inw = combine_lanes(&|l| lay.sp_idx(0, l));
    let msgw: Vec<F128> = parallel::map_collect(n, |k| {
        (0..MSG_LANES)
            .fold(F128Unreduced::ZERO, |a, l| a ^ om[l].mul_base_unreduced(stack[lay.msg_idx(k, l)]))
            .reduce()
    });
    let sc: Vec<F128> = (0..n).map(|k| if k + 1 < n && w.cont[k + 1] { eqr[k + 1] } else { F128::ZERO }).collect();
    let rest: Vec<F128> = inw.iter().zip(&msgw).map(|(&a, &b)| a + b).collect();
    let (rho_p, fin) = shift_sumcheck(ps, sp_log, [sc, yw, eqr, rest], tamper);
    // L3: Y, in, M, X at ρ'.
    let eq1 = eq_table(&rho_p);
    // H6: `X`'s point is `ρ'[..xl] ‖ ρ'[13..κ_s]` (the half bits; none at P17), `sel = Π_{xl ≤ j < 13} ρ'_j`
    let eqx = eq_table(&x_point(lay, &rho_p));
    let y = fin[1];
    let in_v = inw.iter().zip(&eq1).fold(F128Unreduced::ZERO, |a, (&t, &e)| a ^ t.mul_unreduced(e)).reduce();
    let m_v = (0..n)
        .filter(|&x| x & ((1 << HALF_LOG) - 1) < SPLIT)
        .fold(F128Unreduced::ZERO, |a, x| a ^ eq1[x].mul_unreduced(msgw[x]))
        .reduce();
    let x_v = (0..1 << lay.x_log)
        .fold(F128Unreduced::ZERO, |a, k| a ^ eqx[k].mul_unreduced(msgw[x_row(k)]))
        .reduce();
    let sel: F128 = rho_p[XL..HALF_LOG].iter().copied().product();
    assert_eq!(fin[3], in_v + m_v + sel * x_v, "in + Msg at ρ' splits into the M and X values");
    let mut vals = [y, in_v, m_v, x_v];
    for (j, val) in vals.iter_mut().enumerate() {
        *val = flip(*val, tamper == Tamper::Vals(j));
    }
    ps.add_scalars(&vals);
    let claims = claims(lay, &r, &v, &outputs, &inputs, &rho_p, &om, &eq1, &eqx, &vals);
    SpongeOut { r, v, outputs, inputs, rho, lambda, rho_p, vals, claims }
}

/// L2: 13 plain rounds of `Σ_k a·b + c·d` from claim 0, variable 0 first (season 1's `sumcheck2`): `(ρ', final
/// table values)`. Vectorized with `F128x8` when `PACKED` and folding in-place to avoid per-round allocations.
fn shift_sumcheck(ps: &mut ProverState, sp_log: usize, mut t: [Vec<F128>; 4], tamper: Tamper) -> (Vec<F128>, [F128; 4]) {
    let mut claim = F128::ZERO;
    let mut point = Vec::with_capacity(sp_log);
    let pair8 = |s: &[F128; 16]| -> (F128x8, F128x8) {
        let (lo, hi) = s.split_at(8);
        F128x8::even_odd(F128x8::from_array(lo.try_into().unwrap()), F128x8::from_array(hi.try_into().unwrap()))
    };
    for round in 0..sp_log {
        let half = t[0].len() / 2;
        let (c0, c2) = if PACKED && half >= 8 {
            let mut a0 = Prod8::ZERO;
            let mut a2 = Prod8::ZERO;
            for (a, b) in [(&t[0], &t[1]), (&t[2], &t[3])] {
                for (ac, bc) in a.as_chunks::<16>().0.iter().zip(b.as_chunks::<16>().0) {
                    let (ae, ao) = pair8(ac);
                    let (be, bo) = pair8(bc);
                    a0 ^= ae.mul_unreduced(be);
                    a2 ^= (ae + ao).mul_unreduced(be + bo);
                }
            }
            (a0.reduce(), a2.reduce())
        } else {
            let (mut u0, mut u2) = (F128Unreduced::ZERO, F128Unreduced::ZERO);
            for j in 0..half {
                for (a, b) in [(&t[0], &t[1]), (&t[2], &t[3])] {
                    u0 ^= a[2 * j].mul_unreduced(b[2 * j]);
                    u2 ^= (a[2 * j] + a[2 * j + 1]).mul_unreduced(b[2 * j] + b[2 * j + 1]);
                }
            }
            (u0.reduce(), u2.reduce())
        };
        let c0 = flip(c0, tamper == Tamper::LinkRound(round));
        let coeffs = [c0, claim + c2, c2];
        ps.add_round_poly(&coeffs, false);
        let ch = ps.sample();
        claim = poly_eval(&coeffs, ch);
        let chv = F128x8::splat(ch);
        for v in t.iter_mut() {
            if PACKED && half >= 8 {
                for j in (0..half).step_by(8) {
                    let (e, o) = pair8(v[2 * j..2 * j + 16].try_into().unwrap());
                    let f = (e + chv * (e + o)).to_array();
                    v[j..j + 8].copy_from_slice(&f);
                }
            } else {
                for j in 0..half {
                    v[j] = v[2 * j] + ch * (v[2 * j] + v[2 * j + 1]);
                }
            }
            v.truncate(half);
        }
        point.push(ch);
    }
    (point, [t[0][0], t[1][0], t[2][0], t[3][0]])
}

/// H6: `X`'s point at `ρ'`: `ρ'[..xl] ‖ ρ'[13..κ_s]` (P17: `ρ'[..xl]`).
pub fn x_point<T: Copy>(lay: &SpLay, rho_p: &[T]) -> Vec<T> {
    rho_p[..XL].iter().chain(&rho_p[HALF_LOG..lay.sp_log]).copied().collect()
}

/// The batch row of `X` word `k` (`k = i + 2^xl·t`): row `split + i` of half `t`.
pub fn x_row(k: usize) -> usize {
    ((k >> XL) << HALF_LOG) + SPLIT + (k & ((1 << XL) - 1))
}

/// The block `(off, μ)` holding stack indices `lo ..= last`, and the base index of the block.
fn block_of(lo: usize, last: usize) -> (usize, usize, usize) {
    let mu = (0..=60).find(|&mu| lo >> mu == last >> mu).expect("a block");
    (lo >> mu, mu, (lo >> mu) << mu)
}

/// Claim 42's block: slot `SLOT_Y`'s words `x + 2^13·l`, `l < 25` (`(72, 18)` at P18, `(40, 18)` at P17).
pub fn block_y() -> (usize, usize, usize) {
    block_y_on(&SP17)
}

/// Claim 44's block: `STREAM` words `17x + l`, `x < split`, `l < 17` (`(132, 17)`).
pub fn block_m() -> (usize, usize, usize) {
    block_m_on(&SP17)
}

/// Claim 45's block: `X`'s words (`layout::x_idx`, STUB placement; `(592, 15)`).
pub fn block_x() -> (usize, usize, usize) {
    block_x_on(&SP17)
}

/// H6: claim 42's block at `lay`.
pub fn block_y_on(lay: &SpLay) -> (usize, usize, usize) {
    block_of(lay.y_idx(0, 0), lay.y_idx(lay.rows() - 1, LANES - 1))
}

/// H6: claim 44's block at `lay` (both halves' `STREAM`s).
pub fn block_m_on(lay: &SpLay) -> (usize, usize, usize) {
    block_of(lay.m_idx(0, 0, 0), lay.m_idx(lay.halves - 1, SPLIT - 1, MSG_LANES - 1))
}

/// H6: claim 45's block at `lay`.
pub fn block_x_on(lay: &SpLay) -> (usize, usize, usize) {
    block_of(lay.x_idx(0, 0), lay.x_idx((1 << lay.x_log) - 1, MSG_LANES - 1))
}

#[allow(clippy::too_many_arguments)]
fn claims(
    lay: &SpLay,
    r: &[F128],
    v: &[F128; LANES],
    outputs: &WordOpening,
    inputs: &Opening,
    rho_p: &[F128],
    om: &[F128],
    eq1: &[F128],
    eqx: &[F128],
    vals: &[F128; 4],
) -> Vec<PClaim> {
    let (sp_off, sp_mu, n) = (lay.sp_off(), lay.sp_mu(), lay.rows());
    assert_eq!((inputs.point.len(), outputs.point.len()), (sp_mu, sp_mu));
    assert_eq!((rho_p.len(), r.len()), (lay.sp_log, lay.sp_log));
    let mut c = vec![
        PClaim::ring("15 sponge ring", sp_off, inputs.point.clone(), inputs.slices.clone(), 1),
        PClaim::point("16 sponge c_out", sp_off, outputs.point.clone(), outputs.value),
    ];
    for (l, &vl) in v.iter().enumerate() {
        c.push(PClaim::point(format!("{} sponge Y{l}(r)", 17 + l), lay.y_off(l), r.to_vec(), vl));
    }
    let (om, eq1, eqx) = (om.to_vec(), eq1.to_vec(), eqx.to_vec());
    let lay = *lay;
    // 42: Σ_{l<25} eq(λ, l)·Ỹ_l(ρ') = Y.
    let (off, mu, base) = block_y_on(&lay);
    {
        let (om, eq1) = (om.clone(), eq1.clone());
        c.push(PClaim::dense("42 link Y", off, mu, vals[0], move |s, w| {
            for l in 0..LANES {
                let sl = s * om[l];
                for (x, &e) in eq1.iter().enumerate() {
                    w[lay.y_idx(x, l) - base] += sl * e;
                }
            }
        }));
    }
    // 43: Σ_{l<25} eq(λ, l)·sp̃(ρ', slot l) = in (block SP).
    {
        let (om, eq1) = (om.clone(), eq1.clone());
        let base = lay.sp_base;
        c.push(PClaim::dense("43 link in", sp_off, sp_mu, vals[1], move |s, w| {
            for l in 0..LANES {
                let sl = s * om[l];
                for (x, &e) in eq1.iter().enumerate() {
                    w[lay.sp_idx(x, l) - base] += sl * e;
                }
            }
        }));
    }
    // 44: Σ_{l<17} eq(λ, l)·Σ_{x' < split} eq(ρ', x)·M_t(x', l) = M (x = x' + 2^13·t).
    let (off, mu, base) = block_m_on(&lay);
    {
        let (om, eq1) = (om.clone(), eq1.clone());
        c.push(PClaim::dense("44 link M", off, mu, vals[2], move |s, w| {
            for l in 0..MSG_LANES {
                let sl = s * om[l];
                for (x, &e) in eq1.iter().enumerate().take(n) {
                    let (t, xp) = (x >> HALF_LOG, x & ((1 << HALF_LOG) - 1));
                    if xp < SPLIT {
                        w[lay.m_idx(t, xp, l) - base] += sl * e;
                    }
                }
            }
        }));
    }
    // 45: Σ_{l<17} eq(λ, l)·X̃_l(x_point(ρ')) = X.
    let (off, mu, base) = block_x_on(&lay);
    c.push(PClaim::dense("45 link X", off, mu, vals[3], move |s, w| {
        for l in 0..MSG_LANES {
            let sl = s * om[l];
            for (i, &e) in eqx.iter().enumerate() {
                w[lay.x_idx(i, l) - base] += sl * e;
            }
        }
    }));
    assert_eq!(c.len(), 31);
    c
}
