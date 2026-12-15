//! FORMAT6 v2.4 §6.3 on the v6 transcript: caller (C1, C2), the core (leanVM's `Witness::prove` at `κ_s = 13`), the
//! link (L1–L3), and the stack claims in §6.5 order (1–4 on shape B, 15–45 on P17).
//!
//! The link (Lean `ksLinkProgE2 13 xl rows`; season 1's `lvm::link::prove_ks`, ported to `F128`): with `ω_l =
//! eq(λ, l)`, the summand `Sc(ρ, k)·Y^ω(k) + eq(ρ, k)·(in^ω(k) + Msg^ω(k))`, `Sc(ρ, k) = [k+1 ∈ rows]·eq(ρ, k+1)`, sums
//! to 0 over `k < 2^13` exactly when every row's input is `cont·Y(x−1) + Msg` (characteristic 2; `LvmE2VKS.contShiftF_eq`).
//! Thirteen plain degree-2 rounds (`c₀, c₂` sent, `c₁ = claim + c₂`) bind `k` to `ρ'`; then `Y^ω, in^ω, M^ω, X^ω` at
//! `ρ'`, with `Msg^ω(ρ') = M + sel·X`, `sel = Π_{j ≥ xl} ρ'_j` (the rows from `split` are the top `2^xl` rows).

use keccak_gkr::{Opening, OutputClaim, WordOpening};
use primitives::field::{F64, F128};
use primitives::multilinear::{eq_table, poly_eval};
use primitives::transcript::ProverState;
use r3core::claim::PClaim;
use r3core::layout::{HALF_LOG, MSG_LANES, SP17, SPLIT, SpLay, XL};

use crate::witness::SpongeWitness;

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

// Runtime `UnpackedMode` selects `P17_STEP` (Steps 1..15) or `SHAPE_B` (Step 16) inside one binary.

fn flip(x: F128, on: bool) -> F128 {
    if on { x + F128::ONE } else { x }
}

/// What §6.3 leaves.
pub struct SpongeOut {
    /// C1: the instance point `r ∈ E^13`.
    pub r: Vec<F128>,
    /// C2: `v_l = Ỹ_l(r)` (as sent).
    pub v: [F128; LANES],
    /// The core's middle opening on `SP` (claim 16): point `(r, slot)` (19 coordinates), value `c_out`; `b1-mid`
    /// (shape B): `(r ‖ r_seg ‖ r_lane, c_st)`, the claim's weight is built by `claims`.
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
    /// Stack claims 15, 16, 17–41, 42–45 (§6.5's order; 4 claims on shape B with b1-link, 31 on P17).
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
    // C2: v_l = Ỹ_l(r) — compute `packed_eq(&r)` once and evaluate 4 lanes at a time with `dot_base4`.
    let eq_r = primitives::multilinear::packed_eq(&r);
    let mut v = [F128::ZERO; LANES];
    let mut l = 0usize;
    while l + 8 <= LANES {
        let ds = primitives::field::dot_base8(&eq_r, std::array::from_fn(|j| &stack[lay.y_idx(0, l + j)..][..n]));
        for j in 0..8 {
            v[l + j] = ds[j].reduce();
        }
        l += 8;
    }
    while l + 4 <= LANES {
        let [v0, v1, v2, v3] = primitives::field::dot_base4(
            &eq_r,
            [
                &stack[lay.y_idx(0, l)..][..n],
                &stack[lay.y_idx(0, l + 1)..][..n],
                &stack[lay.y_idx(0, l + 2)..][..n],
                &stack[lay.y_idx(0, l + 3)..][..n],
            ],
        );
        v[l] = v0.reduce();
        v[l + 1] = v1.reduce();
        v[l + 2] = v2.reduce();
        v[l + 3] = v3.reduce();
        l += 4;
    }
    while l < LANES {
        v[l] = primitives::field::dot_base(&eq_r, &stack[lay.y_idx(0, l)..][..n]).reduce();
        l += 1;
    }
    v[7] = flip(v[7], tamper == Tamper::V7);
    // The unpacked core sends just the lane-weighted Y sum after its draw.
    if lay.halves != 2 {
        ps.add_scalars(&v);
    }
    // The core: unpacked (`packBits = 0`, `D = 3, S = 8`) for both `P17` Steps 1..15 (`P17_STEP`)
    // and Shape B Step 16 (`SHAPE_B`); packed RMFE only for legacy P18 (`sp_depth == 12`).
    let (openings, caller_weights) = tracing::info_span!("sponge core").in_scope(|| {
        let block = &stack[lay.sp_base..][..1 << lay.sp_mu()];
        let out_claim = OutputClaim { instance: r.clone(), lanes: v };
        if lay.halves == 2 || cfg!(any(feature = "every", feature = "p17")) {
            let mode = if lay.halves == 2 {
                keccak_gkr::unpacked::UnpackedMode::SHAPE_B
            } else {
                keccak_gkr::unpacked::UnpackedMode::P17_STEP
            };
            w.keccak.prove_unpacked_with(ps, block, &out_claim, mode)
        } else {
            (w.keccak.prove(ps, block, &out_claim), Vec::new())
        }
    });
    let outputs = openings.outputs.expect("two segments: the middle state is committed");
    let inputs = openings.inputs;
    // L1: ρ ∈ E^13, λ ∈ E^5, one G(1) each.
    let chal = point_groups(ps, sp_log + LANE_BITS);
    let (rho, lambda) = (chal[..sp_log].to_vec(), chal[sp_log..].to_vec());
    let om = eq_table(&lambda);
    let eqr = eq_table(&rho);
    if fs6::params::B_NOLINK && lay.halves == 2 {
        // `b1-link` (shape B): no shift rounds, no values; the zero test at `(ρ, λ)` is one stack claim of value 0
        let sc: Vec<F128> = (0..n).map(|k| if k + 1 < n && w.cont[k + 1] { eqr[k + 1] } else { F128::ZERO }).collect();
        let link = link_claim(lay, &rho, &om, &eqr, sc);
        let claims = claims(lay, &r, &v, &caller_weights, &outputs, &inputs, &rho, &om, &eqr, &eqr, &[F128::ZERO; 4], Some(link));
        return SpongeOut { r, v, outputs, inputs, rho: rho.clone(), lambda, rho_p: rho, vals: [F128::ZERO; 4], claims };
    }
    // L2's tables, vectorized in one parallel dispatch over chunks of 512 rows (register-resident accumulators).
    let fused = use_sponge_fused();
    let (yw, inw, msgw, sc_opt, rest_opt, first_opt) = {
        use primitives::field::{F64x8, F128x8, Prod8};
        const CH: usize = 512;
        const _: () = assert!(SPLIT % CH == 0 && (1usize << HALF_LOG) % CH == 0);
        assert!(n % CH == 0);
        let mut yw: Vec<F128> = unsafe { primitives::uninit_vec(n) };
        let mut inw: Vec<F128> = unsafe { primitives::uninit_vec(n) };
        let mut msgw: Vec<F128> = unsafe { primitives::uninit_vec(n) };
        let mut sc: Vec<F128> = if fused { unsafe { primitives::uninit_vec(n) } } else { Vec::new() };
        let mut rest: Vec<F128> = if fused { unsafe { primitives::uninit_vec(n) } } else { Vec::new() };
        let yp = parallel::SendPtr(yw.as_mut_ptr());
        let ip = parallel::SendPtr(inw.as_mut_ptr());
        let mp = parallel::SendPtr(msgw.as_mut_ptr());
        let scp = parallel::SendPtr(sc.as_mut_ptr());
        let rp = parallel::SendPtr(rest.as_mut_ptr());
        let om_splat: [F128x8; LANES] = std::array::from_fn(|l| F128x8::splat(om[l]));
        let om_v0 = F128x8::from_array(om[0..8].try_into().unwrap());
        let om_v1 = F128x8::from_array(om[8..16].try_into().unwrap());
        let om16 = om[16];
        let r0_sum = parallel::map_reduce(
            n / CH,
            || [F128::ZERO; 2],
            |c| {
                let k0 = c * CH;
                let (yd, id, md) = unsafe { (yp.slice(k0, CH), ip.slice(k0, CH), mp.slice(k0, CH)) };
                let (t, xp) = (k0 >> HALF_LOG, k0 & ((1 << HALF_LOG) - 1));
                for off in (0..CH).step_by(8) {
                    let k = k0 + off;
                    let mut ya = Prod8::ZERO;
                    let mut ia = Prod8::ZERO;
                    for l in 0..LANES {
                        let y8: &[F64; 8] = stack[lay.y_idx(k, l)..][..8].try_into().unwrap();
                        let i8: &[F64; 8] = stack[lay.sp_idx(k, l)..][..8].try_into().unwrap();
                        ya ^= om_splat[l].mul_base_unreduced(F64x8::from_array(y8));
                        ia ^= om_splat[l].mul_base_unreduced(F64x8::from_array(i8));
                    }
                    let yv = ya.reduce_lanes();
                    let iv = ia.reduce_lanes();
                    yd[off..off + 8].copy_from_slice(&yv.to_array());
                    id[off..off + 8].copy_from_slice(&iv.to_array());
                    let mv = if xp < SPLIT {
                        let base = lay.m_idx(t, xp + off, 0);
                        let mut m_arr = [F128::ZERO; 8];
                        for j in 0..8 {
                            let row = &stack[base + MSG_LANES * j..][..MSG_LANES];
                            let p0 = om_v0.mul_base_unreduced(F64x8::from_array(row[0..8].try_into().unwrap()));
                            let p1 = om_v1.mul_base_unreduced(F64x8::from_array(row[8..16].try_into().unwrap()));
                            m_arr[j] = (p0 ^ p1).reduce() + om16.mul_base(row[16]);
                        }
                        md[off..off + 8].copy_from_slice(&m_arr);
                        F128x8::from_array(&m_arr)
                    } else {
                        let x_off = xp + off - SPLIT + (t << XL);
                        let mut ma = Prod8::ZERO;
                        for l in 0..MSG_LANES {
                            let x8: &[F64; 8] = stack[lay.x_idx(x_off, l)..][..8].try_into().unwrap();
                            ma ^= om_splat[l].mul_base_unreduced(F64x8::from_array(x8));
                        }
                        let mv = ma.reduce_lanes();
                        md[off..off + 8].copy_from_slice(&mv.to_array());
                        mv
                    };
                    if fused {
                        // SAFETY: chunk `c` owns `k0 .. k0 + CH` of `sc` and `rest`.
                        let scd = unsafe { scp.slice(k0 + off, 8) };
                        let rd = unsafe { rp.slice(k0 + off, 8) };
                        rd.copy_from_slice(&(iv + mv).to_array());
                        for j in 0..8 {
                            let idx = k + j;
                            scd[j] = if idx + 1 < n && w.cont[idx + 1] { eqr[idx + 1] } else { F128::ZERO };
                        }
                    }
                }
                if fused {
                    let scd = unsafe { scp.slice(k0, CH) };
                    let rd = unsafe { rp.slice(k0, CH) };
                    shift_pair_sums(scd, yd, &eqr[k0..k0 + CH], rd)
                } else {
                    [F128::ZERO; 2]
                }
            },
            |a, b| [a[0] + b[0], a[1] + b[1]],
        );
        if fused {
            (yw, inw, msgw, Some(sc), Some(rest), Some(r0_sum))
        } else {
            (yw, inw, msgw, None, None, None)
        }
    };
    let (rho_p, fin) = if fused {
        shift_sumcheck_fused(ps, sp_log, [sc_opt.unwrap(), yw, eqr, rest_opt.unwrap()], first_opt, tamper)
    } else {
        let sc: Vec<F128> = (0..n).map(|k| if k + 1 < n && w.cont[k + 1] { eqr[k + 1] } else { F128::ZERO }).collect();
        let rest: Vec<F128> = inw.iter().zip(&msgw).map(|(&a, &b)| a + b).collect();
        shift_sumcheck(ps, sp_log, [sc, yw, eqr, rest], tamper)
    };
    // L3: Y, in, M, X at ρ'.
    let eq1 = eq_table(&rho_p);
    // H6: `X`'s point is `ρ'[..xl] ‖ ρ'[13..κ_s]` (the half bits; none at P17), `sel = Π_{xl ≤ j < 13} ρ'_j`
    let eqx = eq_table(&x_point(lay, &rho_p));
    let y = fin[1];
    let in_v = dot_ext(&inw, &eq1);
    let mut m_v = F128::ZERO;
    let mut x_v = F128::ZERO;
    for t in 0..lay.halves {
        let base = t << HALF_LOG;
        m_v += dot_ext(&eq1[base..base + SPLIT], &msgw[base..base + SPLIT]);
        x_v += dot_ext(&eqx[t << XL..][..1 << XL], &msgw[base + SPLIT..][..1 << XL]);
    }
    let sel: F128 = rho_p[XL..HALF_LOG].iter().copied().product();
    assert_eq!(fin[3], in_v + m_v + sel * x_v, "in + Msg at ρ' splits into the M and X values");
    let mut vals = [y, in_v, m_v, x_v];
    for (j, val) in vals.iter_mut().enumerate() {
        *val = flip(*val, tamper == Tamper::Vals(j));
    }
    if fs6::params::B_LINKIN && lay.halves == 2 {
        // `link-in` (shape B): the verifier derives `in` from the link's check
        ps.add_scalars(&[vals[0], vals[2], vals[3]]);
    } else {
        ps.add_scalars(&vals);
    }
    let claims = claims(lay, &r, &v, &caller_weights, &outputs, &inputs, &rho_p, &om, &eq1, &eqx, &vals, None);
    SpongeOut { r, v, outputs, inputs, rho, lambda, rho_p, vals, claims }
}

/// `b1-link` (shape B): the link's zero test at `(ρ, λ)` as one stack claim of value 0 on the whole stack (Lean
/// `Lvm6PhBSp.cLinkB`): `Σ_{k,l} Sc(ρ, k)·ω_l·Y_l(k) + Σ_l ω_l·sp̃(ρ, l) + Σ_l ω_l Σ_t Σ_{x' < split} eq(ρ, x)·M_t(x', l)
/// + sel·Σ_l ω_l·X̃_l(x_point(ρ))`, `sc[k] = Sc(ρ, k) = [k+1 ∈ rows]·eq(ρ, k+1)`, `sel = Π_{xl ≤ j < 13} ρ_j`.
fn link_claim(lay: &SpLay, rho: &[F128], om: &[F128], eqr: &[F128], sc: Vec<F128>) -> PClaim {
    let lay = *lay;
    let n = lay.rows();
    let mu = lay.stack_log;
    let eqx = eq_table(&x_point(&lay, rho));
    let sel: F128 = rho[XL..HALF_LOG].iter().copied().product();
    let xn = 1usize << lay.x_log;
    assert_eq!(eqx.len(), xn);
    let mut support: Vec<(usize, usize)> = Vec::new();
    for l in 0..LANES {
        support.push((lay.sp_idx(0, l), n));
        support.push((lay.y_idx(0, l), n));
    }
    for t in 0..lay.halves {
        support.push((lay.m_idx(t, 0, 0), SPLIT * MSG_LANES));
    }
    for l in 0..MSG_LANES {
        support.push((lay.x_idx(0, l), xn));
    }
    let (om, eqr) = (om.to_vec(), eqr.to_vec());
    PClaim::dense_on("4 link zero", 0, mu, F128::ZERO, support, move |s, w| {
        use primitives::field::F128x8;
        let wp = parallel::SendPtr(w.as_mut_ptr());
        // Y (shifted) and `in`: lane by lane, rows in chunks of 1024 (disjoint word ranges)
        const CH: usize = 1024;
        assert!(n % CH == 0);
        parallel::for_each(2 * LANES * (n / CH), |j| {
            let (part, rest) = (j / (LANES * (n / CH)), j % (LANES * (n / CH)));
            let (l, c) = (rest / (n / CH), rest % (n / CH));
            let (tab, at) = if part == 0 { (&sc, lay.y_idx(c * CH, l)) } else { (&eqr, lay.sp_idx(c * CH, l)) };
            // SAFETY: each `(part, l, c)` writes its own `CH` words.
            let dst = unsafe { wp.slice(at, CH) };
            let f = F128x8::splat(s * om[l]);
            for (d, t) in dst.as_chunks_mut::<8>().0.iter_mut().zip(tab[c * CH..][..CH].as_chunks::<8>().0) {
                *d = (F128x8::from_array(d) + f * F128x8::from_array(t)).to_array();
            }
        });
        // M: stream words `17x' + l`, `x' < split` of half `t`, weight `ω_l·eq(ρ, x' + 2^13·t)`
        let som: [F128; MSG_LANES] = std::array::from_fn(|l| s * om[l]);
        let som0 = F128x8::from_array(som[0..8].try_into().unwrap());
        let som1 = F128x8::from_array(som[8..16].try_into().unwrap());
        let som16 = som[16];
        const MC: usize = 512;
        const _: () = assert!(SPLIT % MC == 0);
        parallel::for_each(lay.halves * (SPLIT / MC), |j| {
            let (t, c) = (j / (SPLIT / MC), j % (SPLIT / MC));
            let x_base = (t << HALF_LOG) + c * MC;
            // SAFETY: each `(t, c)` writes its own `MC` stream rows.
            let dst = unsafe { wp.slice(lay.m_idx(t, c * MC, 0), MSG_LANES * MC) };
            for (xp, &e) in eqr[x_base..x_base + MC].iter().enumerate() {
                let ev = F128x8::splat(e);
                let row = &mut dst[MSG_LANES * xp..][..MSG_LANES];
                let d0: &mut [F128; 8] = (&mut row[0..8]).try_into().unwrap();
                *d0 = (F128x8::from_array(d0) + som0 * ev).to_array();
                let d1: &mut [F128; 8] = (&mut row[8..16]).try_into().unwrap();
                *d1 = (F128x8::from_array(d1) + som1 * ev).to_array();
                row[16] += som16 * e;
            }
        });
        // X: `sel·ω_l·eq(x_point(ρ), i)` at `x_idx(i, l)`
        for l in 0..MSG_LANES {
            let f = s * sel * om[l];
            let at = lay.x_idx(0, l);
            for (i, &e) in eqx.iter().enumerate() {
                w[at + i] += f * e;
            }
        }
    })
}

/// Hoisted toggle (`LVM6_SPONGE_FUSED=1|0`, default `1`) for Idea 050 Component 3: parallel fused
/// `rest`/`sc`/Round-0 construction and fused in-place fold-and-sum inside [`shift_sumcheck_fused`].
#[inline]
fn use_sponge_fused() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("LVM6_SPONGE_FUSED").is_none_or(|v| v != "0"))
}

/// Pairwise sum `[Σ (a₀b₀ + c₀d₀), Σ ((a₀+a₁)(b₀+b₁) + (c₀+c₁)(d₀+d₁))]` over equal-length slices.
#[inline]
fn shift_pair_sums(t0: &[F128], t1: &[F128], t2: &[F128], t3: &[F128]) -> [F128; 2] {
    use primitives::field::{F128x8, Prod8};
    let half = t0.len() / 2;
    let (mut c0, mut c2) = (F128::ZERO, F128::ZERO);
    let mut j = 0usize;
    if half >= 8 {
        let mut a0 = Prod8::ZERO;
        let mut a2 = Prod8::ZERO;
        while j + 8 <= half {
            for (a, b) in [(t0, t1), (t2, t3)] {
                let (x0, x1) = F128x8::even_odd(
                    F128x8::from_array(a[2 * j..2 * j + 8].try_into().unwrap()),
                    F128x8::from_array(a[2 * j + 8..2 * j + 16].try_into().unwrap()),
                );
                let (y0, y1) = F128x8::even_odd(
                    F128x8::from_array(b[2 * j..2 * j + 8].try_into().unwrap()),
                    F128x8::from_array(b[2 * j + 8..2 * j + 16].try_into().unwrap()),
                );
                a0 ^= x0.mul_unreduced(y0);
                a2 ^= (x0 + x1).mul_unreduced(y0 + y1);
            }
            j += 8;
        }
        c0 += a0.reduce();
        c2 += a2.reduce();
    }
    while j < half {
        for (a, b) in [(t0, t1), (t2, t3)] {
            c0 += a[2 * j] * b[2 * j];
            c2 += (a[2 * j] + a[2 * j + 1]) * (b[2 * j] + b[2 * j + 1]);
        }
        j += 1;
    }
    [c0, c2]
}

/// Idea 050 Component 3: [`shift_sumcheck`] with optional precomputed Round 0 sums and fused in-place
/// fold + next-round sum (one L1-resident pass per round instead of separate sum + fold passes).
fn shift_sumcheck_fused(
    ps: &mut ProverState,
    sp_log: usize,
    mut t: [Vec<F128>; 4],
    first: Option<[F128; 2]>,
    tamper: Tamper,
) -> (Vec<F128>, [F128; 4]) {
    use primitives::field::{F128x8, Prod8};
    let mut claim = F128::ZERO;
    let mut point = Vec::with_capacity(sp_log);
    let mut sums = first.unwrap_or_else(|| shift_pair_sums(&t[0], &t[1], &t[2], &t[3]));
    for round in 0..sp_log {
        let half = t[0].len() / 2;
        let [c0, c2] = sums;
        let c0 = flip(c0, tamper == Tamper::LinkRound(round));
        let coeffs = [c0, claim + c2, c2];
        ps.add_round_poly(&coeffs, false);
        let ch = ps.sample();
        claim = poly_eval(&coeffs, ch);
        let ch8 = F128x8::splat(ch);
        if round + 1 < sp_log && half >= 16 {
            let mut a0 = Prod8::ZERO;
            let mut a2 = Prod8::ZERO;
            for k in (0..half).step_by(16) {
                let mut f = [[F128x8::splat(F128::ZERO); 2]; 4];
                for (idx, v) in t.iter_mut().enumerate() {
                    let (e0, o0) = F128x8::even_odd(
                        F128x8::from_array(v[2 * k..2 * k + 8].try_into().unwrap()),
                        F128x8::from_array(v[2 * k + 8..2 * k + 16].try_into().unwrap()),
                    );
                    let (e1, o1) = F128x8::even_odd(
                        F128x8::from_array(v[2 * k + 16..2 * k + 24].try_into().unwrap()),
                        F128x8::from_array(v[2 * k + 24..2 * k + 32].try_into().unwrap()),
                    );
                    let f0 = e0 + ch8 * (e0 + o0);
                    let f1 = e1 + ch8 * (e1 + o1);
                    // Alias-safe: both `[2k..2k+16]` and `[2k+16..2k+32]` are loaded before writing `[k..k+16]`.
                    v[k..k + 8].copy_from_slice(&f0.to_array());
                    v[k + 8..k + 16].copy_from_slice(&f1.to_array());
                    f[idx] = [f0, f1];
                }
                for (ai, bi) in [(0usize, 1usize), (2, 3)] {
                    let (x0, x1) = F128x8::even_odd(f[ai][0], f[ai][1]);
                    let (y0, y1) = F128x8::even_odd(f[bi][0], f[bi][1]);
                    a0 ^= x0.mul_unreduced(y0);
                    a2 ^= (x0 + x1).mul_unreduced(y0 + y1);
                }
            }
            for v in t.iter_mut() {
                v.truncate(half);
            }
            sums = [a0.reduce(), a2.reduce()];
        } else {
            for v in t.iter_mut() {
                if half >= 8 {
                    for k in (0..half).step_by(8) {
                        let (e, o) = F128x8::even_odd(
                            F128x8::from_array(v[2 * k..2 * k + 8].try_into().unwrap()),
                            F128x8::from_array(v[2 * k + 8..2 * k + 16].try_into().unwrap()),
                        );
                        v[k..k + 8].copy_from_slice(&(e + ch8 * (e + o)).to_array());
                    }
                } else {
                    for j in 0..half {
                        v[j] = v[2 * j] + ch * (v[2 * j] + v[2 * j + 1]);
                    }
                }
                v.truncate(half);
            }
            if round + 1 < sp_log {
                sums = shift_pair_sums(&t[0], &t[1], &t[2], &t[3]);
            }
        }
        point.push(ch);
    }
    (point, [t[0][0], t[1][0], t[2][0], t[3][0]])
}

/// L2: 13 plain rounds of `Σ_k a·b + c·d` from claim 0, variable 0 first (season 1's `sumcheck2`): `(ρ', final
/// table values)`.
fn shift_sumcheck(ps: &mut ProverState, sp_log: usize, mut t: [Vec<F128>; 4], tamper: Tamper) -> (Vec<F128>, [F128; 4]) {
    use primitives::field::{F128x8, Prod8};
    let mut claim = F128::ZERO;
    let mut point = Vec::with_capacity(sp_log);
    for round in 0..sp_log {
        let half = t[0].len() / 2;
        let (mut c0, mut c2) = (F128::ZERO, F128::ZERO);
        let mut j = 0usize;
        if half >= 8 {
            let mut a0 = Prod8::ZERO;
            let mut a2 = Prod8::ZERO;
            while j + 8 <= half {
                for (a, b) in [(&t[0], &t[1]), (&t[2], &t[3])] {
                    let (x0, x1) = F128x8::even_odd(
                        F128x8::from_array(a[2 * j..2 * j + 8].try_into().unwrap()),
                        F128x8::from_array(a[2 * j + 8..2 * j + 16].try_into().unwrap()),
                    );
                    let (y0, y1) = F128x8::even_odd(
                        F128x8::from_array(b[2 * j..2 * j + 8].try_into().unwrap()),
                        F128x8::from_array(b[2 * j + 8..2 * j + 16].try_into().unwrap()),
                    );
                    a0 ^= x0.mul_unreduced(y0);
                    a2 ^= (x0 + x1).mul_unreduced(y0 + y1);
                }
                j += 8;
            }
            c0 += a0.reduce();
            c2 += a2.reduce();
        }
        while j < half {
            for (a, b) in [(&t[0], &t[1]), (&t[2], &t[3])] {
                c0 += a[2 * j] * b[2 * j];
                c2 += (a[2 * j] + a[2 * j + 1]) * (b[2 * j] + b[2 * j + 1]);
            }
            j += 1;
        }
        let c0 = flip(c0, tamper == Tamper::LinkRound(round));
        let coeffs = [c0, claim + c2, c2];
        ps.add_round_poly(&coeffs, false);
        let ch = ps.sample();
        claim = poly_eval(&coeffs, ch);
        let ch8 = F128x8::splat(ch);
        for v in t.iter_mut() {
            if half >= 8 {
                for k in (0..half).step_by(8) {
                    let (e, o) = F128x8::even_odd(
                        F128x8::from_array(v[2 * k..2 * k + 8].try_into().unwrap()),
                        F128x8::from_array(v[2 * k + 8..2 * k + 16].try_into().unwrap()),
                    );
                    v[k..k + 8].copy_from_slice(&(e + ch8 * (e + o)).to_array());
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

/// Vectorized inner product `Σ a[i] · b[i]` in `F128`.
#[inline]
fn dot_ext(a: &[F128], b: &[F128]) -> F128 {
    use primitives::field::{F128x8, Prod8};
    assert_eq!(a.len(), b.len());
    let (ac, ar) = a.as_chunks::<8>();
    let (bc, br) = b.as_chunks::<8>();
    let mut acc = Prod8::ZERO;
    for (x, y) in ac.iter().zip(bc) {
        acc ^= F128x8::from_array(x).mul_unreduced(F128x8::from_array(y));
    }
    let mut sum = acc.reduce();
    for (&x, &y) in ar.iter().zip(br) {
        sum += x * y;
    }
    sum
}

/// Vectorized `dst[i] += scale · src[i]` in `F128`.
#[allow(dead_code)]
#[inline]
fn add_scaled(dst: &mut [F128], scale: F128, src: &[F128]) {
    use primitives::field::F128x8;
    assert_eq!(dst.len(), src.len());
    let sv = F128x8::splat(scale);
    let (dc, dr) = dst.as_chunks_mut::<8>();
    let (sc, sr) = src.as_chunks::<8>();
    for (d, s) in dc.iter_mut().zip(sc) {
        *d = (F128x8::from_array(d) + sv * F128x8::from_array(s)).to_array();
    }
    for (d, &s) in dr.iter_mut().zip(sr) {
        *d += scale * s;
    }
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
    caller_weights: &[F128],
    outputs: &WordOpening,
    inputs: &Opening,
    rho_p: &[F128],
    om: &[F128],
    eq1: &[F128],
    eqx: &[F128],
    vals: &[F128; 4],
    link: Option<PClaim>,
) -> Vec<PClaim> {
    let (sp_off, sp_mu) = (lay.sp_off(), lay.sp_mu());
    let _n = lay.rows();
    assert_eq!((inputs.point.len(), outputs.point.len()), (sp_mu, sp_mu));
    assert_eq!((rho_p.len(), r.len()), (lay.sp_log, lay.sp_log));
    let mid = if fs6::params::B_NOMID && lay.halves == 2 {
        // `b1-mid`: Σ_{m<7, l<25} eq(r_seg, m)·eq(r_lane, l)·sp̃(r, slot 25(m+1)+l) = c_st (Lean `Lvm6PhBSp.cOutB`)
        let (inst, rest) = outputs.point.split_at(lay.sp_log);
        let (seg, lane) = rest.split_at(3);
        assert_eq!((inst, lane.len()), (r, 5));
        let (seg_eq, lane_eq) = (eq_table(seg), eq_table(lane));
        let terms = (0..7)
            .flat_map(|m| (0..LANES).map(move |l| (m, l)))
            .map(|(m, l)| (lay.sp_idx(0, LANES * (m + 1) + l), r.to_vec(), seg_eq[m] * lane_eq[l]))
            .collect();
        PClaim::points("2 sponge c_st", sp_off, sp_mu, outputs.value, terms)
    } else {
        PClaim::point("16 sponge c_out", sp_off, outputs.point.clone(), outputs.value)
    };
    let mut c = vec![PClaim::ring(if lay.halves == 2 { "1 sponge ring" } else { "15 sponge ring" }, sp_off, inputs.point.clone(), inputs.slices.clone(), 1), mid];
    if lay.halves == 2 {
        let (off, mu, _) = block_y_on(lay);
        let terms = (0..LANES).map(|l| (lay.y_idx(0, l), r.to_vec(), caller_weights[l])).collect();
        let value = (0..LANES).fold(F128::ZERO, |a, l| a + caller_weights[l] * v[l]);
        c.push(PClaim::points("3 sponge Y sum", off, mu, value, terms));
    } else {
        for (l, &vl) in v.iter().enumerate() {
            c.push(PClaim::point(format!("{} sponge Y{l}(r)", 17 + l), lay.y_off(l), r.to_vec(), vl));
        }
    }
    if let Some(link) = link {
        c.push(link);
        assert_eq!(c.len(), 4);
        return c;
    }
    let (om, eq1, eqx) = (om.to_vec(), eq1.to_vec(), eqx.to_vec());
    let lay = *lay;
    // 42: Σ_{l<25} eq(λ, l)·Ỹ_l(ρ') = Y.
    let (off, mu, _base) = block_y_on(&lay);
    let terms = (0..LANES).map(|l| (lay.y_idx(0, l), rho_p.to_vec(), om[l])).collect();
    c.push(PClaim::points("42 link Y", off, mu, vals[0], terms));
    // 43: Σ_{l<25} eq(λ, l)·sp̃(ρ', slot l) = in (block SP).
    let terms = (0..LANES).map(|l| (lay.sp_idx(0, l), rho_p.to_vec(), om[l])).collect();
    c.push(PClaim::points("43 link in", sp_off, sp_mu, vals[1], terms));
    // 44: Σ_{l<17} eq(λ, l)·Σ_{x' < split} eq(ρ', x)·M_t(x', l) = M (x = x' + 2^13·t).
    let (off, mu, base) = block_m_on(&lay);
    {
        let (om, eq1) = (om.clone(), eq1.clone());
        let support = (0..lay.halves).map(|t| (lay.streams[t] - base, SPLIT * MSG_LANES)).collect();
        c.push(PClaim::dense_on("44 link M", off, mu, vals[2], support, move |s, w| {
            use primitives::field::F128x8;
            let som: [F128; MSG_LANES] = std::array::from_fn(|l| s * om[l]);
            let som0 = F128x8::from_array(som[0..8].try_into().unwrap());
            let som1 = F128x8::from_array(som[8..16].try_into().unwrap());
            let som16 = som[16];
            for t in 0..lay.halves {
                let x_base = t << HALF_LOG;
                let w_base = lay.m_idx(t, 0, 0) - base;
                for (xp, &e) in eq1[x_base..x_base + SPLIT].iter().enumerate() {
                    let ev = F128x8::splat(e);
                    let dst = &mut w[w_base + MSG_LANES * xp..][..MSG_LANES];
                    let d0: &mut [F128; 8] = (&mut dst[0..8]).try_into().unwrap();
                    *d0 = (F128x8::from_array(d0) + som0 * ev).to_array();
                    let d1: &mut [F128; 8] = (&mut dst[8..16]).try_into().unwrap();
                    *d1 = (F128x8::from_array(d1) + som1 * ev).to_array();
                    dst[16] += som16 * e;
                }
            }
        }));
    }
    // 45: Σ_{l<17} eq(λ, l)·X̃_l(x_point(ρ')) = X.
    let (off, mu, _base) = block_x_on(&lay);
    let xp = x_point(&lay, rho_p);
    let _ = eqx;
    let terms = (0..MSG_LANES).map(|l| (lay.x_idx(0, l), xp.clone(), om[l])).collect();
    c.push(PClaim::points("45 link X", off, mu, vals[3], terms));
    assert_eq!(c.len(), if lay.halves == 2 { 7 } else { 31 });
    c
}

#[cfg(test)]
mod idea050_sponge_tests {
    use super::*;
    use fs6::oracle::Local;

    fn test_oracle() -> &'static Local {
        static O: std::sync::OnceLock<Local> = std::sync::OnceLock::new();
        O.get_or_init(|| Local::keyed(&[0x3C; 32]))
    }

    #[test]
    fn shift_sumcheck_fused_matches_orig_bit_exact() {
        let o = test_oracle();
        for &sp_log in &[6usize, 12usize] {
            let n = 1usize << sp_log;
            let mut seed = 0x5010_0001u64 ^ sp_log as u64;
            let mut next = || {
                seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
                let mut z = seed;
                z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                z ^ (z >> 31)
            };
            let mut mk = || -> Vec<F128> { (0..n).map(|_| F128::new(next(), next())).collect() };
            let t0 = mk();
            let t1 = mk();
            let mut t2 = mk();
            let mut t3 = mk();
            if t2[0].is_zero() {
                t2[0] = F128::ONE;
            }
            // Adjust t3[0] so Σ (t0*t1 + t2*t3) == 0.
            let total: F128 = (0..n).fold(F128::ZERO, |acc, i| acc + t0[i] * t1[i] + t2[i] * t3[i]);
            t3[0] += total * t2[0].inv();

            let mut ps1 = ProverState::v6(fs6::Transcript::start(o, &[0x44; 64]));
            let (pt1, fin1) = shift_sumcheck(&mut ps1, sp_log, [t0.clone(), t1.clone(), t2.clone(), t3.clone()], Tamper::None);
            let (bytes1, _) = ps1.into_v6();

            let first = shift_pair_sums(&t0, &t1, &t2, &t3);
            let mut ps2 = ProverState::v6(fs6::Transcript::start(o, &[0x44; 64]));
            let (pt2, fin2) = shift_sumcheck_fused(&mut ps2, sp_log, [t0, t1, t2, t3], Some(first), Tamper::None);
            let (bytes2, _) = ps2.into_v6();

            assert_eq!(pt1, pt2, "shift_sumcheck point mismatch at sp_log={sp_log}");
            assert_eq!(fin1, fin2, "shift_sumcheck final values mismatch at sp_log={sp_log}");
            assert_eq!(bytes1, bytes2, "shift_sumcheck transcript mismatch at sp_log={sp_log}");
        }
    }
}
