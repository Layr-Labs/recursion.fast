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
    /// (shape B): `(r ‖ r_seg ‖ r_lane, c_st)`, the claim's weight is built by `claims`; `xy9` (`fs6::params::B_XY9`):
    /// `(r ‖ r_seg ‖ r_x ‖ r_y, c_tot)`, the middle states and the output `Y` in one claim.
    pub outputs: WordOpening,
    /// The core's input opening on `SP` (claim 15): the 64 slices at `(low, pack, slot)` (19 coordinates).
    pub inputs: Opening,
    /// RF6 (shape B): the input end as a bit claim on `SP` (the logical stack): `Σ_z ω_z·slice_z = v_sp` at
    /// `inputs.point`, for the Frobenius bundle (`r3core::frob::bus`); no slice claim is among `claims` then.
    pub input_bits: Option<r3core::frob::SlotClaim>,
    /// RF7 (shape B with a rider): what the typed phase's ride on the core's rounds leaves.
    pub ride: Option<keccak_gkr::unpacked::RideOut>,
    /// L1: `ρ ∈ E^13`, `λ ∈ E^5`.
    pub rho: Vec<F128>,
    pub lambda: Vec<F128>,
    /// L2: `ρ'`.
    pub rho_p: Vec<F128>,
    /// L3: `Y, in, M, X` (as sent).
    pub vals: [F128; 4],
    /// Stack claims 15, 16, 17–41, 42–45 (§6.5's order; 3 claims on shape B with b1-link and `c_tot`, 31 on P17).
    pub claims: Vec<PClaim>,
}

/// §6.3 on `ps` (a v6 state), after the tree batch's `E(64)`. `stack` is the whole `2^25`-word stack, with `SP`
/// and `Y` written by `w`'s [`SpongeWitness::generate`].
pub fn prove_sponge(ps: &mut ProverState, w: &SpongeWitness, stack: &[F64]) -> SpongeOut {
    prove_sponge_with(ps, w, stack, Tamper::None)
}

/// H6: [`prove_sponge`] at the placement `lay` (shape B: `κ_s = 14`, two halves).
pub fn prove_sponge_on(lay: &SpLay, ps: &mut ProverState, w: &SpongeWitness, stack: &[F64]) -> SpongeOut {
    prove_sponge_lay(lay, ps, w, stack, Tamper::None, None)
}

/// RF7 (`fs6::params::B_RIDE7`): [`prove_sponge_on`] at shape B with `rider`'s sumchecks (the typed phase's
/// zerocheck and wiring) riding the core's rounds (`keccak_gkr::unpacked::Ride`); [`SpongeOut::ride`] is set.
pub fn prove_sponge_ride(
    lay: &SpLay,
    ps: &mut ProverState,
    w: &SpongeWitness,
    stack: &[F64],
    rider: &mut dyn fiat_shamir::Rider<F128>,
) -> SpongeOut {
    const _: () = assert!(
        keccak_gkr::unpacked::RIDE_TAU == fs6::params::RIDE_TAU
            && keccak_gkr::unpacked::RIDE_ZC == fs6::params::TY_X + 1
            && keccak_gkr::unpacked::RIDE_W == fs6::params::TY_Y
    );
    const _: () = assert!(
        keccak_gkr::unpacked::UnpackedMode::SHAPE_B.acc8 == fs6::params::B_ACC8
            && keccak_gkr::unpacked::RIDE_ACC == fs6::params::PB.phi_vars
            && fs6::params::B_ACC8 == fs6::params::B_RIDE7
    );
    assert!(fs6::params::B_RIDE7 && lay.halves == 2, "RF7: a ride is on shape B's sponge core");
    prove_sponge_lay(lay, ps, w, stack, Tamper::None, Some(rider))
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
    prove_sponge_lay(&SP17, ps, w, stack, tamper, None)
}

/// Y1: the rows of each half whose `Y` is virtual at `lay` (shape B: `x mod 2^12 < Y_VIRT`; none at P17).
pub fn y_virt(lay: &SpLay) -> usize {
    if lay.halves == 2 { r3core::layout::b::Y_VIRT } else { 0 }
}

/// Y1 (Lean `Lvm6PhBSp.yOfB`): `Y`'s 25 lanes (`2^sp_log` rows each, lane after lane) as the claims read them off
/// the committed stack: the stored cell on the rows `[Y_VIRT, 2^12)` of each half, and on the virtual rows
/// `S0(x + 1, l) + [l < 17]·M(x + 1, l)` (the next row continues the trace hash, so that is `Y(x, l)`).
pub fn virtual_y(lay: &SpLay, stack: &[F64]) -> Vec<F64> {
    let (n, half, yv) = (lay.rows(), 1usize << HALF_LOG, y_virt(lay));
    assert!(yv < SPLIT && lay.halves << HALF_LOG == n);
    let mut t = vec![F64::ZERO; LANES * n];
    for (l, dst) in t.chunks_mut(n).enumerate() {
        for h in 0..lay.halves {
            let x0 = h << HALF_LOG;
            dst[x0 + yv..x0 + half].copy_from_slice(&stack[lay.y_idx(x0 + yv, l)..][..half - yv]);
            let s0 = &stack[lay.sp_idx(x0 + 1, l)..][..yv];
            if l < MSG_LANES {
                for (k, (d, &a)) in dst[x0..x0 + yv].iter_mut().zip(s0).enumerate() {
                    *d = a + stack[lay.m_idx(h, k + 1, l)];
                }
            } else {
                dst[x0..x0 + yv].copy_from_slice(s0);
            }
        }
    }
    t
}

/// [`prove_sponge_with`] at the placement `lay`; RF7: with `rider`'s rounds on the core's (shape B).
pub fn prove_sponge_lay(
    lay: &SpLay,
    ps: &mut ProverState,
    w: &SpongeWitness,
    stack: &[F64],
    tamper: Tamper,
    rider: Option<&mut dyn fiat_shamir::Rider<F128>>,
) -> SpongeOut {
    let (sp_log, n) = (lay.sp_log, lay.rows());
    assert!(ps.chain().is_some(), "§6.3 runs on the v6 transcript");
    // C1: r₀ … r₁₂, one G(1) each.
    let r = point_groups(ps, sp_log);
    // C2: v_l = Ỹ_l(r) — compute `packed_eq(&r)` once and evaluate 4 lanes at a time with `dot_base4`.
    // Y1 (shape B): `Y` is not committed on the virtual rows; its lanes are read through [`virtual_y`].
    let y_tab: Option<Vec<F64>> = (y_virt(lay) > 0).then(|| virtual_y(lay, stack));
    let y_lane = |l: usize| -> &[F64] {
        match &y_tab {
            Some(t) => &t[l * n..][..n],
            None => &stack[lay.y_idx(0, l)..][..n],
        }
    };
    let eq_r = primitives::multilinear::packed_eq(&r);
    let mut v = [F128::ZERO; LANES];
    let mut l = 0usize;
    while l + 8 <= LANES {
        let ds = primitives::field::dot_base8(&eq_r, std::array::from_fn(|j| y_lane(l + j)));
        for j in 0..8 {
            v[l + j] = ds[j].reduce();
        }
        l += 8;
    }
    while l + 4 <= LANES {
        let [v0, v1, v2, v3] =
            primitives::field::dot_base4(&eq_r, [y_lane(l), y_lane(l + 1), y_lane(l + 2), y_lane(l + 3)]);
        v[l] = v0.reduce();
        v[l + 1] = v1.reduce();
        v[l + 2] = v2.reduce();
        v[l + 3] = v3.reduce();
        l += 4;
    }
    while l < LANES {
        v[l] = primitives::field::dot_base(&eq_r, y_lane(l)).reduce();
        l += 1;
    }
    drop(y_tab);
    v[7] = flip(v[7], tamper == Tamper::V7);
    // The unpacked core sends just the lane-weighted Y sum after its draw.
    if lay.halves != 2 {
        ps.add_scalars(&v);
    }
    // The core: unpacked (`packBits = 0`, `D = 3, S = 8`) for both `P17` Steps 1..15 (`P17_STEP`)
    // and Shape B Step 16 (`SHAPE_B`); packed RMFE only for legacy P18 (`sp_depth == 12`).
    let (openings, caller_weights, ride) = tracing::info_span!("sponge core").in_scope(|| {
        let block = &stack[lay.sp_base..][..1 << lay.sp_mu()];
        let out_claim = OutputClaim { instance: r.clone(), lanes: v };
        if lay.halves == 2 || cfg!(any(feature = "every", feature = "p17")) {
            let mode = if lay.halves == 2 {
                keccak_gkr::unpacked::UnpackedMode::SHAPE_B
            } else {
                keccak_gkr::unpacked::UnpackedMode::P17_STEP
            };
            match rider {
                Some(rd) => {
                    let (o, cw, ride) = w.keccak.prove_unpacked_ride(ps, block, &out_claim, mode, rd);
                    (o, cw, Some(ride))
                }
                None => {
                    let (o, cw) = w.keccak.prove_unpacked_with(ps, block, &out_claim, mode);
                    (o, cw, None)
                }
            }
        } else {
            assert!(rider.is_none(), "RF7: a ride is on the unpacked core");
            (w.keccak.prove(ps, block, &out_claim), Vec::new(), None)
        }
    });
    let outputs = openings.outputs.expect("two segments: the middle state is committed");
    let inputs = openings.inputs;
    // RF6: shape B's input end goes into the Frobenius bundle
    let frob6 = fs6::params::B_FROB6 && lay.halves == 2;
    const _: () = assert!(keccak_gkr::unpacked::UnpackedMode::SHAPE_B.frob6 == fs6::params::B_FROB6);
    
    let input_bits = frob6.then(|| {
        // `noslot`: the head's claim (instance point, segment point, 1,600 weights, value) and every slot's slices
        let (w, value) = openings.input_end.clone().expect("the unpacked core's input end");
        assert!(lay.sp_off() == 0 && inputs.point.len() == 16, "noslot: the sponge block at the stack's base, 13 + 3 coordinates");
        r3core::frob::SlotClaim {
            a: inputs.point[..13].to_vec(),
            rs: inputs.point[13..].to_vec(),
            w,
            value,
            table: inputs.slices.clone(),
            dup: false,
        }
    });
    // L1: ρ ∈ E^13, λ ∈ E^5, one G(1) each.
    let chal = point_groups(ps, sp_log + LANE_BITS);
    let (rho, lambda) = (chal[..sp_log].to_vec(), chal[sp_log..].to_vec());
    let om = eq_table(&lambda);
    let eqr = eq_table(&rho);
    let sponge_mask = use_pack21_sponge_mask();
    if fs6::params::B_NOLINK && lay.halves == 2 {
        // `b1-link` (shape B): no shift rounds, no values; the zero test at `(ρ, λ)` is one stack claim of value 0
        let sc: Vec<F128> = if sponge_mask && n.is_multiple_of(8) && w.cont.len() >= n && eqr.len() >= n {
            // SAFETY: every 8-element chunk of `sc` is written by `fill_sc8` before read.
            unsafe {
                primitives::filled_vec(n, |dst| {
                    for (idx, chunk) in dst.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                        fill_sc8::<true>(chunk, &eqr, &w.cont, 8 * idx, n);
                    }
                })
            }
        } else {
            (0..n).map(|k| if k + 1 < n && w.cont[k + 1] { eqr[k + 1] } else { F128::ZERO }).collect()
        };
        let link = link_claim(lay, &rho, &om, &eqr, sc);
        let claims = claims(lay, &r, &v, &caller_weights, &outputs, &inputs, &rho, &om, &eqr, &eqr, &[F128::ZERO; 4], Some(link));
        return SpongeOut { r, v, outputs, inputs, input_bits, ride, rho: rho.clone(), lambda, rho_p: rho, vals: [F128::ZERO; 4], claims };
    }
    // L2's tables, vectorized in one parallel dispatch over chunks of 512 rows (register-resident accumulators).
    let fused = use_sponge_fused();
    let pack12 = use_pack12_sponge();
    let (yw, inw, msgw, sc_opt, rest_opt, first_opt) =
        build_link_tables(lay, stack, &om, &eqr, &w.cont, fused, pack12, sponge_mask);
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
    SpongeOut { r, v, outputs, inputs, input_bits, ride, rho, lambda, rho_p, vals, claims }
}

/// Sample the terminal link point and build its zero claim on physical X cells.
pub fn four_link(ps: &mut ProverState, w: &SpongeWitness) -> PClaim {
    let lay = &r3core::layout::b::SP;
    let rho = point_groups(ps, lay.sp_log);
    let omega = eq_table(&point_groups(ps, LANE_BITS));
    let eqr = eq_table(&rho);
    let sc = (0..lay.rows()).map(|i| {
        if i+1 < lay.rows() && w.cont[i+1] { eqr[i+1] } else { F128::ZERO }
    }).collect();
    link_claim(lay, &rho, &omega, &eqr, sc).on_dup()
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
    // Y1 (Lean `Lvm6PhBSp.cLinkB` with the virtual `yOfB`): on a virtual row `k` the term `Sc(ρ, k)·ω_l·Y_l(k)` is
    // `eq(ρ, k + 1)·ω_l·(S0(k + 1, l) + M(k + 1, l))` and cancels `in` and `M` of row `k + 1` (characteristic 2).
    // What is left: `Y` on its stored rows `[yv, 2^12)` of each half, `in` on the rows `{0} ∪ [yv + 1, 2^12)`,
    // `M` on the rows `{0} ∪ [yv + 1, split)`, and `X`.
    let (half, yv) = (1usize << HALF_LOG, y_virt(&lay));
    let stored = half - yv;
    assert!(yv < SPLIT && stored % 8 == 0 && n == lay.halves << HALF_LOG);
    // `in`'s row weights: `eq(ρ, i)` on the tested rows, 0 on the rows `[1, yv]` of each half
    let mut inw = eqr.to_vec();
    for h in 0..lay.halves {
        inw[(h << HALF_LOG) + 1..(h << HALF_LOG) + yv + 1].fill(F128::ZERO);
    }
    let mut support: Vec<(usize, usize)> = Vec::new();
    for l in 0..LANES {
        for h in 0..lay.halves {
            let x0 = h << HALF_LOG;
            support.push((lay.y_idx(x0 + yv, l), stored));
            if yv == 0 {
                support.push((lay.sp_idx(x0, l), half));
            } else {
                support.push((lay.sp_idx(x0, l), 1));
                support.push((lay.sp_idx(x0 + yv, l), stored));
            }
        }
    }
    // `M`'s rows of a half: `0`, then `[yv + 1, split)` (all of `[0, split)` without virtual rows)
    let m_rows: Vec<usize> = if yv == 0 { (0..SPLIT).collect() } else { std::iter::once(0).chain(yv + 1..SPLIT).collect() };
    for t in 0..lay.halves {
        if yv == 0 {
            support.push((lay.m_idx(t, 0, 0), SPLIT * MSG_LANES));
        } else {
            support.push((lay.m_idx(t, 0, 0), MSG_LANES));
            support.push((lay.m_idx(t, yv + 1, 0), (SPLIT - yv - 1) * MSG_LANES));
        }
    }
    for l in 0..MSG_LANES {
        for half in 0..lay.halves {
            let at = half << XL;
            let fresh = r3core::layout::b::X_FRESH;
            support.push((r3core::layout::b::x_source(at, l), fresh));
            support.push((lay.x_idx(at+fresh, l), (1 << XL)-fresh));
        }
    }
    let (om, eqr) = (om.to_vec(), eqr.to_vec());
    PClaim::dense_on("4 link zero", 0, mu, F128::ZERO, support, move |s, w| {
        use primitives::field::F128x8;
        let wp = parallel::SendPtr(w.as_mut_ptr());
        // Y (shifted, stored rows) and `in` (tested rows): lane by lane, half by half (disjoint word ranges)
        parallel::for_each(2 * LANES * lay.halves, |j| {
            let (part, rest) = (j / (LANES * lay.halves), j % (LANES * lay.halves));
            let (l, h) = (rest / lay.halves, rest % lay.halves);
            let x0 = (h << HALF_LOG) + yv;
            let (tab, at) = if part == 0 { (&sc, lay.y_idx(x0, l)) } else { (&inw, lay.sp_idx(x0, l)) };
            // SAFETY: each `(part, l, h)` writes its own `stored` words (and, for `in`, its half's row 0).
            let dst = unsafe { wp.slice(at, stored) };
            let f = F128x8::splat(s * om[l]);
            for (d, t) in dst.as_chunks_mut::<8>().0.iter_mut().zip(tab[x0..x0 + stored].as_chunks::<8>().0) {
                (F128x8::from_array(d) + f * F128x8::from_array(t)).store_into(d);
            }
            if part == 1 && yv > 0 {
                // SAFETY: row 0 of the half, lane `l`: this task's word alone.
                let d0 = unsafe { wp.slice(lay.sp_idx(h << HALF_LOG, l), 1) };
                d0[0] += s * om[l] * inw[h << HALF_LOG];
            }
        });
        // M: stream words `17x' + l` of half `t` on the rows `m_rows`, weight `ω_l·eq(ρ, x' + 2^12·t)`
        let som: [F128; MSG_LANES] = std::array::from_fn(|l| s * om[l]);
        for t in 0..lay.halves {
            for &xp in &m_rows {
                let e = eqr[(t << HALF_LOG) + xp];
                let at = lay.m_idx(t, xp, 0);
                for (d, &f) in w[at..at + MSG_LANES].iter_mut().zip(&som) {
                    *d += f * e;
                }
            }
        }
        // X: `sel·ω_l·eq(x_point(ρ), i)` at `x_idx(i, l)`
        for l in 0..MSG_LANES {
            let f = s * sel * om[l];
            for (i, &e) in eqx.iter().enumerate() {
                w[r3core::layout::b::x_source(i, l)] += f * e;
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

/// Hoisted toggle (`LVM6_PACK12_SPONGE=1|0`, default `1`) for Idea 076 Part B:
/// 8x8 transposed `M`-row reduction (`16x` fewer `GF(2^128)` reductions), hoisted per-chunk lane base pointers,
/// and branchless 8-byte `w.cont` fast path in [`build_link_tables`].
#[inline]
fn use_pack12_sponge() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("LVM6_PACK12_SPONGE").is_none_or(|v| v != "0"))
}

/// Hoisted toggle (`LVM6_PACK21_SPONGE_MASK=1|0`, default `0`) for Idea 098 Component 21B:
/// branchless AVX-512BW `DUP4` masked `fill_sc8`, zero-stack `F64x8::from_m512i` in
/// `compute_m8_transposed`, and 4-pipe Zen-4 `primitives::simd::transpose8_zen4`.
#[inline]
fn use_pack21_sponge_mask() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| {
        std::env::var("LVM6_PACK21_SPONGE_MASK")
            .ok()
            .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
    })
}

/// Evaluate 8 consecutive `M`-rows (`8 * 17` words starting at `m_row0`) weighted by `om[0..17]`
/// using two 8x8 transposes + one shared `Prod8::reduce_lanes()` (`16x` fewer `GF(2^128)` reductions).
///
/// # Safety
/// Caller guarantees `m_row0` points to at least `8 * MSG_LANES` readable `F64` elements.
#[inline(always)]
unsafe fn compute_m8_transposed<const SPONGE_MASK: bool>(
    m_row0: *const F64,
    om_splat: &[primitives::field::F128x8; LANES],
) -> primitives::field::F128x8 {
    use primitives::field::{F64x8, Prod8};
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        use core::arch::x86_64::*;
        // SAFETY: caller guarantees `8 * MSG_LANES` readable `F64` words at `m_row0`; avx512f is enabled.
        unsafe {
            let rows0: [__m512i; 8] =
                std::array::from_fn(|j| _mm512_loadu_si512(m_row0.add(MSG_LANES * j).cast()));
            let cols0 = if SPONGE_MASK {
                primitives::simd::transpose8_zen4(rows0)
            } else {
                primitives::simd::transpose8(rows0)
            };
            let rows1: [__m512i; 8] =
                std::array::from_fn(|j| _mm512_loadu_si512(m_row0.add(MSG_LANES * j + 8).cast()));
            let cols1 = if SPONGE_MASK {
                primitives::simd::transpose8_zen4(rows1)
            } else {
                primitives::simd::transpose8(rows1)
            };
            let col16: [F64; 8] = std::array::from_fn(|j| *m_row0.add(MSG_LANES * j + 16));
            let mut ma = Prod8::ZERO;
            if SPONGE_MASK {
                for l in 0..8 {
                    ma ^= om_splat[l].mul_base_unreduced(F64x8::from_m512i(cols0[l]));
                }
                for l in 0..8 {
                    ma ^= om_splat[8 + l].mul_base_unreduced(F64x8::from_m512i(cols1[l]));
                }
            } else {
                let mut tmp = [F64::ZERO; 8];
                for l in 0..8 {
                    _mm512_storeu_si512(tmp.as_mut_ptr().cast(), cols0[l]);
                    ma ^= om_splat[l].mul_base_unreduced(F64x8::from_array(&tmp));
                }
                for l in 0..8 {
                    _mm512_storeu_si512(tmp.as_mut_ptr().cast(), cols1[l]);
                    ma ^= om_splat[8 + l].mul_base_unreduced(F64x8::from_array(&tmp));
                }
            }
            ma ^= om_splat[16].mul_base_unreduced(F64x8::from_array(&col16));
            ma.reduce_lanes()
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        // SAFETY: caller guarantees `8 * MSG_LANES` readable `F64` words at `m_row0`.
        unsafe {
            let mut ma = Prod8::ZERO;
            for l in 0..MSG_LANES {
                let col: [F64; 8] = std::array::from_fn(|j| *m_row0.add(MSG_LANES * j + l));
                ma ^= om_splat[l].mul_base_unreduced(F64x8::from_array(&col));
            }
            ma.reduce_lanes()
        }
    }
}

/// Fill 8 entries of `sc[k..k+8]` using either branchless AVX-512BW `DUP4` masked loads (`SPONGE_MASK=true`)
/// or the Pack v12 3-way 8-byte `cont[k+1..k+9]` check (`SPONGE_MASK=false`).
///
/// # Safety
/// Caller guarantees `k + 8 <= n`, `cont.len() >= n`, and `eqr.len() >= n`.
#[inline(always)]
unsafe fn fill_sc8<const SPONGE_MASK: bool>(
    scd: &mut [F128; 8],
    eqr: &[F128],
    cont: &[bool],
    k: usize,
    n: usize,
) {
    use primitives::field::F128x8;
    const {
        assert!(std::mem::size_of::<bool>() == 1);
        assert!(std::mem::size_of::<F128>() == 16);
    }
    if k + 8 < n {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        if SPONGE_MASK {
            use core::arch::x86_64::*;
            // Maps each 4-bit nibble (4 booleans) to an 8-bit qword mask (each F128 = 2 qwords).
            const DUP4: [u8; 16] = [
                0x00, 0x03, 0x0C, 0x0F, 0x30, 0x33, 0x3C, 0x3F,
                0xC0, 0xC3, 0xCC, 0xCF, 0xF0, 0xF3, 0xFC, 0xFF,
            ];
            // SAFETY: `k + 9 <= n <= cont.len()` and `k + 9 <= n <= eqr.len()`;
            // every Rust `bool` byte is `0` or `1`, so `bits * 0x0102_0408_1020_4080 >> 56` packs
            // all 8 booleans into bits `0..8` with zero collisions and zero FP-pipe usage.
            unsafe {
                let bits = cont.as_ptr().add(k + 1).cast::<u64>().read_unaligned();
                let m8 = (bits.wrapping_mul(0x0102_0408_1020_4080) >> 56) as usize;
                let k0 = *DUP4.get_unchecked(m8 & 0xF);
                let k1 = *DUP4.get_unchecked((m8 >> 4) & 0xF);
                let src = eqr.as_ptr().add(k + 1);
                let dst = scd.as_mut_ptr().cast::<__m512i>();
                _mm512_storeu_si512(dst, _mm512_maskz_loadu_epi64(k0, src.cast()));
                _mm512_storeu_si512(dst.add(1), _mm512_maskz_loadu_epi64(k1, src.add(4).cast()));
            }
            return;
        }
        // SAFETY: `k + 9 <= n <= cont.len()` and `k + 9 <= n <= eqr.len()`.
        unsafe {
            let bits = cont.as_ptr().add(k + 1).cast::<u64>().read_unaligned();
            if bits == 0x0101_0101_0101_0101 {
                F128x8::from_array(&*eqr.as_ptr().add(k + 1).cast::<[F128; 8]>()).store_into(scd);
            } else if bits == 0 {
                F128x8::splat(F128::ZERO).store_into(scd);
            } else {
                for j in 0..8 {
                    scd[j] = if *cont.get_unchecked(k + j + 1) {
                        *eqr.get_unchecked(k + j + 1)
                    } else {
                        F128::ZERO
                    };
                }
            }
        }
    } else {
        for j in 0..8 {
            let idx = k + j;
            // SAFETY: when `idx + 1 < n`, `idx + 1 < cont.len()` and `idx + 1 < eqr.len()`.
            scd[j] = if idx + 1 < n && unsafe { *cont.get_unchecked(idx + 1) } {
                unsafe { *eqr.get_unchecked(idx + 1) }
            } else {
                F128::ZERO
            };
        }
    }
}

#[allow(clippy::type_complexity, clippy::too_many_arguments)]
fn build_link_tables(
    lay: &SpLay,
    stack: &[F64],
    om: &[F128],
    eqr: &[F128],
    cont: &[bool],
    fused: bool,
    pack12: bool,
    sponge_mask: bool,
) -> (
    Vec<F128>,
    Vec<F128>,
    Vec<F128>,
    Option<Vec<F128>>,
    Option<Vec<F128>>,
    Option<[F128; 2]>,
) {
    use primitives::field::{F64x8, F128x8, Prod8};
    const CH: usize = 512;
    const _: () = assert!(SPLIT % CH == 0 && (1usize << HALF_LOG) % CH == 0);
    let n = lay.rows();
    assert!(n % CH == 0);
    if fused {
        assert!(cont.len() >= n && eqr.len() >= n);
    }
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
            if pack12 {
                let stack_ptr = stack.as_ptr();
                let y_ptrs: [*const F64; LANES] = std::array::from_fn(|l| {
                    let idx = lay.y_idx(k0, l);
                    assert!(idx + CH <= stack.len());
                    // SAFETY: checked `idx + CH <= stack.len()`.
                    unsafe { stack_ptr.add(idx) }
                });
                let sp_ptrs: [*const F64; LANES] = std::array::from_fn(|l| {
                    let idx = lay.sp_idx(k0, l);
                    assert!(idx + CH <= stack.len());
                    // SAFETY: checked `idx + CH <= stack.len()`.
                    unsafe { stack_ptr.add(idx) }
                });
                if xp < SPLIT {
                    let m_base0 = lay.m_idx(t, xp, 0);
                    assert!(m_base0 + CH * MSG_LANES <= stack.len());
                    // SAFETY: checked `m_base0 + CH * MSG_LANES <= stack.len()`.
                    let m_ptr = unsafe { stack_ptr.add(m_base0) };
                    for off in (0..CH).step_by(8) {
                        let k = k0 + off;
                        let mut ya = Prod8::ZERO;
                        let mut ia = Prod8::ZERO;
                        // SAFETY: every lane pointer has `CH` readable `F64` elements and `off + 8 <= CH`.
                        unsafe {
                            for l in 0..LANES {
                                let y8 = &*y_ptrs[l].add(off).cast::<[F64; 8]>();
                                let i8 = &*sp_ptrs[l].add(off).cast::<[F64; 8]>();
                                ya ^= om_splat[l].mul_base_unreduced(F64x8::from_array(y8));
                                ia ^= om_splat[l].mul_base_unreduced(F64x8::from_array(i8));
                            }
                        }
                        let yv = ya.reduce_lanes();
                        let iv = ia.reduce_lanes();
                        yv.store_into((&mut yd[off..off + 8]).try_into().unwrap());
                        iv.store_into((&mut id[off..off + 8]).try_into().unwrap());
                        // SAFETY: `m_base0 + (off + 8) * MSG_LANES <= m_base0 + CH * MSG_LANES <= stack.len()`.
                        let mv = unsafe {
                            if sponge_mask {
                                compute_m8_transposed::<true>(m_ptr.add(MSG_LANES * off), &om_splat)
                            } else {
                                compute_m8_transposed::<false>(m_ptr.add(MSG_LANES * off), &om_splat)
                            }
                        };
                        mv.store_into((&mut md[off..off + 8]).try_into().unwrap());
                        if fused {
                            // SAFETY: chunk `c` owns `k0 .. k0 + CH` of `sc` and `rest`; `cont`/`eqr` checked >= `n`.
                            unsafe {
                                let scd: &mut [F128; 8] = scp.slice(k0 + off, 8).try_into().unwrap();
                                let rd: &mut [F128; 8] = rp.slice(k0 + off, 8).try_into().unwrap();
                                (iv + mv).store_into(rd);
                                if sponge_mask {
                                    fill_sc8::<true>(scd, eqr, cont, k, n);
                                } else {
                                    fill_sc8::<false>(scd, eqr, cont, k, n);
                                }
                            }
                        }
                    }
                } else {
                    let x_off0 = xp - SPLIT + (t << XL);
                    let x_ptrs: [*const F64; MSG_LANES] = std::array::from_fn(|l| {
                        let idx = lay.x_idx(x_off0, l);
                        assert!(idx + CH <= stack.len());
                        // SAFETY: checked `idx + CH <= stack.len()`.
                        unsafe { stack_ptr.add(idx) }
                    });
                    for off in (0..CH).step_by(8) {
                        let k = k0 + off;
                        let mut ya = Prod8::ZERO;
                        let mut ia = Prod8::ZERO;
                        let mut ma = Prod8::ZERO;
                        // SAFETY: every lane pointer has `CH` readable `F64` elements and `off + 8 <= CH`.
                        unsafe {
                            for l in 0..LANES {
                                let y8 = &*y_ptrs[l].add(off).cast::<[F64; 8]>();
                                let i8 = &*sp_ptrs[l].add(off).cast::<[F64; 8]>();
                                ya ^= om_splat[l].mul_base_unreduced(F64x8::from_array(y8));
                                ia ^= om_splat[l].mul_base_unreduced(F64x8::from_array(i8));
                            }
                            for l in 0..MSG_LANES {
                                let x8 = &*x_ptrs[l].add(off).cast::<[F64; 8]>();
                                ma ^= om_splat[l].mul_base_unreduced(F64x8::from_array(x8));
                            }
                        }
                        let yv = ya.reduce_lanes();
                        let iv = ia.reduce_lanes();
                        let mv = ma.reduce_lanes();
                        yv.store_into((&mut yd[off..off + 8]).try_into().unwrap());
                        iv.store_into((&mut id[off..off + 8]).try_into().unwrap());
                        mv.store_into((&mut md[off..off + 8]).try_into().unwrap());
                        if fused {
                            // SAFETY: chunk `c` owns `k0 .. k0 + CH` of `sc` and `rest`; `cont`/`eqr` checked >= `n`.
                            unsafe {
                                let scd: &mut [F128; 8] = scp.slice(k0 + off, 8).try_into().unwrap();
                                let rd: &mut [F128; 8] = rp.slice(k0 + off, 8).try_into().unwrap();
                                (iv + mv).store_into(rd);
                                if sponge_mask {
                                    fill_sc8::<true>(scd, eqr, cont, k, n);
                                } else {
                                    fill_sc8::<false>(scd, eqr, cont, k, n);
                                }
                            }
                        }
                    }
                }
            } else {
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
                    yv.store_into((&mut yd[off..off + 8]).try_into().unwrap());
                    iv.store_into((&mut id[off..off + 8]).try_into().unwrap());
                    let mv = if xp < SPLIT {
                        let base = lay.m_idx(t, xp + off, 0);
                        let mut m_arr = [F128::ZERO; 8];
                        for j in 0..8 {
                            let row = &stack[base + MSG_LANES * j..][..MSG_LANES];
                            let p0 = om_v0.mul_base_unreduced(F64x8::from_array(row[0..8].try_into().unwrap()));
                            let p1 = om_v1.mul_base_unreduced(F64x8::from_array(row[8..16].try_into().unwrap()));
                            let m_val = (p0 ^ p1).reduce() + om16.mul_base(row[16]);
                            m_arr[j] = m_val;
                            md[off + j] = m_val;
                        }
                        F128x8::from_array(&m_arr)
                    } else {
                        let x_off = xp + off - SPLIT + (t << XL);
                        let mut ma = Prod8::ZERO;
                        for l in 0..MSG_LANES {
                            let x8: &[F64; 8] = stack[lay.x_idx(x_off, l)..][..8].try_into().unwrap();
                            ma ^= om_splat[l].mul_base_unreduced(F64x8::from_array(x8));
                        }
                        let mv = ma.reduce_lanes();
                        mv.store_into((&mut md[off..off + 8]).try_into().unwrap());
                        mv
                    };
                    if fused {
                        // SAFETY: chunk `c` owns `k0 .. k0 + CH` of `sc` and `rest`.
                        let scd = unsafe { scp.slice(k0 + off, 8) };
                        let rd = unsafe { rp.slice(k0 + off, 8) };
                        (iv + mv).store_into(rd.try_into().unwrap());
                        for j in 0..8 {
                            let idx = k + j;
                            scd[j] = if idx + 1 < n && cont[idx + 1] { eqr[idx + 1] } else { F128::ZERO };
                        }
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
                    f0.store_into((&mut v[k..k + 8]).try_into().unwrap());
                    f1.store_into((&mut v[k + 8..k + 16]).try_into().unwrap());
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
                        (e + ch8 * (e + o)).store_into((&mut v[k..k + 8]).try_into().unwrap());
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
                    (e + ch8 * (e + o)).store_into((&mut v[k..k + 8]).try_into().unwrap());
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
        (F128x8::from_array(d) + sv * F128x8::from_array(s)).store_into(d);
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
    let ctot = fs6::params::B_XY9 && fs6::params::B_NOMID && lay.halves == 2;
    // `noslot`: shape B's input end is the head's claim (13 + 3 coordinates), carried by `SpongeOut::input_bits`
    let in_mu = if fs6::params::B_NOSLOT && lay.halves == 2 { lay.sp_log + 3 } else { sp_mu };
    assert_eq!((inputs.point.len(), outputs.point.len()), (in_mu, if ctot { lay.sp_log + 9 } else { sp_mu }));
    assert_eq!((rho_p.len(), r.len()), (lay.sp_log, lay.sp_log));
    let mid = if ctot {
        // unified `c_tot` (Lean `Lvm6PhBSp.cOutB`): Σ_{m<8, l<25} eq(r_seg, m)·eq(r_x, l mod 5)·eq(r_y, l div 5)·
        // q̃(r, sub-slot 25(m+1)+l) = c_tot; sub-slots 25..199 are `SP`'s middle states, 200..224 the output `Y`
        let (inst, rest) = outputs.point.split_at(lay.sp_log);
        let (seg, lane) = rest.split_at(3);
        assert_eq!((inst, lane.len()), (r, 6));
        let mut seg_eq = eq_table(seg);
        let (extra4, extra5) = (seg_eq[6], seg_eq[7]);
        seg_eq[4] += extra4; seg_eq[5] += extra5;
        let lane_w = keccak_gkr::unpacked::xy9_lane_weights(&lane[..3], &lane[3..]);
        assert_eq!(&lane_w[..], &caller_weights[..LANES], "the core's lane weights are eq(r_x, ·)·eq(r_y, ·)");
        let at = |m: usize, l: usize| if m < 5 { lay.sp_idx(0, LANES * (m + 1) + l) } else { lay.y_idx(0, l) };
        // Lean's sub-slot `25(m+1) + l` of `2^sp_log` words, `m = 7` included: `Y` follows `SP`'s 200 slots
        assert!((0..LANES).all(|l| lay.y_idx(0, l) == lay.sp_idx(0, 0) + ((8 * LANES + l) << lay.sp_log)));
        assert!((0..7).all(|m| lay.sp_idx(0, LANES * (m + 1)) == lay.sp_idx(0, 0) + ((LANES * (m + 1)) << lay.sp_log)));
        assert_eq!(lay.sp_idx(0, 0), 0, "c_tot is placed on the whole stack");
        let yv = y_virt(lay);
        if yv == 0 {
            let terms = (0..6)
                .flat_map(|m| (0..LANES).map(move |l| (m, l)))
                .map(|(m, l)| (at(m, l), r.to_vec(), seg_eq[m] * lane_w[l]))
                .collect();
            PClaim::points("2 sponge c_tot", 0, lay.stack_log, outputs.value, terms)
        } else {
            // Y1 (Lean `Lvm6PhBSp.cOutB` with the virtual `yOfB`): the middle states as before; `Y` on its stored
            // rows (two aligned blocks a half: `[Y_VIRT, split)` and `[split, 2^12)`); on a virtual row `k` the
            // weight `eq(r_seg, 7)·w_l·eq(r, k)` sits on `S0(k + 1, l)` and, for `l < 17`, on `M(k + 1, l)`
            let (half, lay) = (1usize << HALF_LOG, *lay);
            let (la, lb) = ((SPLIT - yv).trailing_zeros() as usize, (half - SPLIT).trailing_zeros() as usize);
            assert!(SPLIT - yv == 1 << la && yv % (1 << la) == 0 && half - SPLIT == 1 << lb && SPLIT % (1 << lb) == 0);
            let (hi_a, hi_b) = (eq_table(&r[la..]), eq_table(&r[lb..]));
            let c7: [F128; LANES] = std::array::from_fn(|l| seg_eq[5] * lane_w[l]);
            let mut terms: Vec<(usize, Vec<F128>, F128)> = (0..5)
                .flat_map(|m| (0..LANES).map(move |l| (m, l)))
                .map(|(m, l)| (at(m, l), r.to_vec(), seg_eq[m] * lane_w[l]))
                .collect();
            let mut support: Vec<(usize, usize)> = Vec::new();
            for h in 0..lay.halves {
                let (a0, b0) = ((h << HALF_LOG) + yv, (h << HALF_LOG) + SPLIT);
                for l in 0..LANES {
                    terms.push((lay.y_idx(a0, l), r[..la].to_vec(), c7[l] * hi_a[a0 >> la]));
                    terms.push((lay.y_idx(b0, l), r[..lb].to_vec(), c7[l] * hi_b[b0 >> lb]));
                    support.push((lay.sp_idx((h << HALF_LOG) + 1, l), yv));
                }
                support.push((lay.m_idx(h, 1, 0), yv * MSG_LANES));
            }
            let eqr = eq_table(r);
            PClaim::points_dense("2 sponge c_tot", 0, lay.stack_log, outputs.value, terms, support, move |s, w| {
                let wp = parallel::SendPtr(w.as_mut_ptr());
                // `S0` of the next row, lane by lane and half by half (disjoint word ranges)
                parallel::for_each(lay.halves * LANES, |j| {
                    let (h, l) = (j / LANES, j % LANES);
                    let x0 = h << HALF_LOG;
                    // SAFETY: each `(h, l)` writes its own `yv` words.
                    let dst = unsafe { wp.slice(lay.sp_idx(x0 + 1, l), yv) };
                    let f = s * c7[l];
                    for (d, &e) in dst.iter_mut().zip(&eqr[x0..x0 + yv]) {
                        *d += f * e;
                    }
                });
                // the next row's message: stream words `17(k + 1) + l`, rows in chunks (disjoint word ranges)
                const MC: usize = 376;
                assert!(yv % MC == 0);
                let sc7: [F128; MSG_LANES] = std::array::from_fn(|l| s * c7[l]);
                parallel::for_each(lay.halves * (yv / MC), |j| {
                    let (h, c) = (j / (yv / MC), j % (yv / MC));
                    let x0 = (h << HALF_LOG) + c * MC;
                    // SAFETY: each `(h, c)` writes its own `MC` stream rows.
                    let dst = unsafe { wp.slice(lay.m_idx(h, c * MC + 1, 0), MSG_LANES * MC) };
                    for (row, &e) in dst.chunks_exact_mut(MSG_LANES).zip(&eqr[x0..x0 + MC]) {
                        for (d, &f) in row.iter_mut().zip(&sc7) {
                            *d += f * e;
                        }
                    }
                });
            })
        }
    } else if fs6::params::B_NOMID && lay.halves == 2 {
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
    let mut c = if fs6::params::B_FROB6 && lay.halves == 2 {
        // RF6: no slice claim; the input end is a bit claim of the Frobenius bundle (`SpongeOut::input_bits`)
        vec![mid]
    } else {
        vec![PClaim::ring(if lay.halves == 2 { "1 sponge ring" } else { "15 sponge ring" }, sp_off, inputs.point.clone(), inputs.slices.clone(), 1), mid]
    };
    if ctot {
        // the output `Y` is inside `c_tot`
    } else if lay.halves == 2 {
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
        // RF6: no slice claim among them
        assert_eq!(c.len(), (if ctot { 3 } else { 4 }) - usize::from(fs6::params::B_FROB6 && lay.halves == 2));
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
                    (F128x8::from_array(d0) + som0 * ev).store_into(d0);
                    let d1: &mut [F128; 8] = (&mut dst[8..16]).try_into().unwrap();
                    (F128x8::from_array(d1) + som1 * ev).store_into(d1);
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

/// Round-by-round stepper for `stage2A`'s 12-round sponge link shift sumcheck (`Link`).
struct LinkStage2Stepper {
    t: [Vec<F128>; 4],
    inw: Vec<F128>,
    msgw: Vec<F128>,
    claim: F128,
    point: Vec<F128>,
    sums: [F128; 2],
    last_coeffs: [F128; 3],
    round: usize,
    sp_log: usize,
}

impl LinkStage2Stepper {
    fn new(sp_log: usize, t: [Vec<F128>; 4], inw: Vec<F128>, msgw: Vec<F128>, first: Option<[F128; 2]>) -> Self {
        let sums = first.unwrap_or_else(|| shift_pair_sums(&t[0], &t[1], &t[2], &t[3]));
        Self {
            t,
            inw,
            msgw,
            claim: F128::ZERO,
            point: Vec::with_capacity(sp_log),
            sums,
            last_coeffs: [F128::ZERO; 3],
            round: 0,
            sp_log,
        }
    }

    fn cur_claim(&self) -> F128 {
        self.claim
    }

    fn round_poly(&mut self) -> [F128; 4] {
        assert!(self.round < self.sp_log);
        let [c0, c2] = self.sums;
        let coeffs = [c0, self.claim + c2, c2];
        self.last_coeffs = coeffs;
        [coeffs[0], coeffs[1], coeffs[2], F128::ZERO]
    }

    fn bind(&mut self, ch: F128) {
        use primitives::field::F128x8;
        self.claim = poly_eval(&self.last_coeffs, ch);
        let half = self.t[0].len() / 2;
        let ch8 = F128x8::splat(ch);
        for v in self.t.iter_mut() {
            if half >= 8 {
                for k in (0..half).step_by(8) {
                    let (e, o) = F128x8::even_odd(
                        F128x8::from_array(v[2 * k..2 * k + 8].try_into().unwrap()),
                        F128x8::from_array(v[2 * k + 8..2 * k + 16].try_into().unwrap()),
                    );
                    (e + ch8 * (e + o)).store_into((&mut v[k..k + 8]).try_into().unwrap());
                }
            } else {
                for j in 0..half {
                    v[j] = v[2 * j] + ch * (v[2 * j] + v[2 * j + 1]);
                }
            }
            v.truncate(half);
        }
        self.point.push(ch);
        self.round += 1;
        if self.round < self.sp_log {
            self.sums = shift_pair_sums(&self.t[0], &self.t[1], &self.t[2], &self.t[3]);
        }
    }
}

/// `stage2A` sponge riders driver (`SpOut`, `SpL0..SpL5`, `SpEnd`, `Link`).
pub struct SpongeStage2Driver<'e> {
    lay: &'e SpLay,
    w: &'e SpongeWitness,
    committed: &'e [F64],
    r: Vec<F128>,
    v: [F128; LANES],
    om: Vec<F128>,
    sp_out: Option<keccak_gkr::open::PlainRoundsStepper>,
    outputs: Option<WordOpening>,
    layers: Option<keccak_gkr::unpacked::SpongeLayersStage2<'e>>,
    final_claim: Option<keccak_gkr::unpacked::UnpackedClaim>,
    sp_end: Option<keccak_gkr::open::PlainRoundsStepper>,
    inputs: Option<Opening>,
    link: Option<LinkStage2Stepper>,
    rho_p: Option<Vec<F128>>,
    vals: Option<[F128; 4]>,
}

/// Emit the sponge portion of `stage2A`'s preamble (`12 × G(1)` `r`, `E(25)` `v`, `G(4) D(6)` `sl`,
/// `E(1)` `cst`, `17 × G(1)` `kchal`) and initialize all sponge riders synchronously (zero background threads).
pub fn start_sponge_stage2<'e>(
    lay: &'e SpLay,
    ps: &mut ProverState,
    w: &'e SpongeWitness,
    stack: &'e [F64],
) -> SpongeStage2Driver<'e> {
    let (sp_log, n) = (lay.sp_log, lay.rows());
    let shape = w.keccak.shape;
    assert_eq!((shape.n_log(), lay.halves), (sp_log, 1));
    let total_slots = 1usize << lay.sp_slot_log;
    let committed = &stack[lay.sp_base..][..1 << lay.sp_mu()];

    // 1. Caller C1 (`r ∈ E^12`) + C2 (`v ∈ E^25`).
    let r = point_groups(ps, sp_log);
    let eq_r = primitives::multilinear::packed_eq(&r);
    let mut v = [F128::ZERO; LANES];
    let y_lane = |l: usize| -> &[F64] { &stack[lay.y_idx(0, l)..][..n] };
    let mut l = 0usize;
    while l + 8 <= LANES {
        let ds = primitives::field::dot_base8(&eq_r, std::array::from_fn(|j| y_lane(l + j)));
        for j in 0..8 {
            v[l + j] = ds[j].reduce();
        }
        l += 8;
    }
    while l < LANES {
        v[l] = primitives::field::dot_base(&eq_r, y_lane(l)).reduce();
        l += 1;
    }
    ps.add_scalars(&v);

    // 2. Core head (`sl`: `G(4), D(6)` -> 2 segment + 5 lane coords; `cst`: `E(1)`).
    ps.grind(4);
    let segment = ps.sample_vec(shape.seg_log());
    let r_lane = ps.sample_vec(LANE_BITS);
    let lanes_eq = eq_table(&r_lane);
    let y = (0..LANES).fold(F128::ZERO, |a, k| a + lanes_eq[k] * v[k]);
    let seg_w = keccak_gkr::unpacked::sponge_segment_weights_pub(shape, &segment);
    let last = seg_w[shape.segments() - 1] * y;
    let mut first = keccak_gkr::unpacked::UnpackedClaim {
        value: last,
        point: [&r[..], &segment[..]].concat(),
        weights: (0..verifier::keccak::BITS)
            .map(|j| lanes_eq[j / 64] * F128::new(1 << (j % 64), 0))
            .collect(),
    };

    let mut folded: Vec<F128> = unsafe { primitives::uninit_vec(total_slots) };
    let dense_groups = shape.slots() / 4;
    parallel::chunks_mut(&mut folded, 4, |g, dst| {
        let base = 4 * g;
        let slices: [&[F64]; 4] = std::array::from_fn(|k| &committed[(base + k) * n..][..n]);
        if g < dense_groups {
            let r4 = primitives::field::dot_base4(&eq_r, slices).map(primitives::field::F128Unreduced::reduce);
            dst.copy_from_slice(&r4);
            return;
        }
        let live: [bool; 4] = std::array::from_fn(|k| slices[k].iter().any(|word| word.0 != 0));
        if !live[0] && !live[1] && !live[2] && !live[3] {
            dst.fill(F128::ZERO);
            return;
        }
        if live[0] && live[1] && live[2] && live[3] {
            let r4 = primitives::field::dot_base4(&eq_r, slices).map(primitives::field::F128Unreduced::reduce);
            dst.copy_from_slice(&r4);
            return;
        }
        for k in 0..4 {
            dst[k] = if live[k] { primitives::field::dot_base(&eq_r, slices[k]).reduce() } else { F128::ZERO };
        }
    });
    let out_weights = keccak_gkr::unpacked::word_weights_unpacked_slots(shape, &first, total_slots);
    let cst = dot_ext(&folded, &out_weights);
    ps.add_scalar(cst);
    first.value += cst;

    let sp_out = keccak_gkr::open::PlainRoundsStepper::new(folded, out_weights, 1, cst);
    let layers = keccak_gkr::unpacked::new_sponge_layers_stage2(&w.keccak, first);

    // 3. Link draws (`17 × G(1)` -> `rho` 12 coords, `lambda` 5 coords).
    let kchal = point_groups(ps, sp_log + LANE_BITS);
    let (rho, lambda) = (&kchal[..sp_log], &kchal[sp_log..]);
    let om = eq_table(lambda);
    let eqr = eq_table(rho);
    let (yw, inw, msgw, sc_opt, rest_opt, first_opt) = build_link_tables(
        lay,
        stack,
        &om,
        &eqr,
        &w.cont,
        true,
        use_pack12_sponge(),
        use_pack21_sponge_mask(),
    );
    let link = LinkStage2Stepper::new(
        sp_log,
        [sc_opt.unwrap(), yw, eqr, rest_opt.unwrap()],
        inw,
        msgw,
        first_opt,
    );

    SpongeStage2Driver {
        lay,
        w,
        committed,
        r,
        v,
        om,
        sp_out: Some(sp_out),
        outputs: None,
        layers: Some(layers),
        final_claim: None,
        sp_end: None,
        inputs: None,
        link: Some(link),
        rho_p: None,
        vals: None,
    }
}

impl<'e> SpongeStage2Driver<'e> {
    pub fn start_rider(&mut self, r: fs6::schedule::Stage2Rider) -> F128 {
        use fs6::schedule::Stage2Rider::*;
        match r {
            SpOut => self.sp_out.as_ref().expect("SpOut ready").cur_claim(),
            Link => self.link.as_ref().expect("Link ready").cur_claim(),
            SpL0 | SpL1 | SpL2 | SpL3 | SpL4 | SpL5 => self.layers.as_mut().expect("SpL ready").start_layer(),
            SpEnd => {
                let cl = self.layers.take().expect("SpL5 finished before SpEnd").into_claim();
                let shape = self.w.keccak.shape;
                let total_slots = 1usize << self.lay.sp_slot_log;
                let inst_end = &cl.point[..shape.n_log()];
                let at_instance = keccak_gkr::unpacked::all_slices_slots(shape.n(), total_slots, self.committed, inst_end);
                let weights = keccak_gkr::unpacked::slot_weights_unpacked_slots(shape, &cl, total_slots);
                let val = cl.value;
                assert_eq!(dot_ext(&at_instance, &weights), val, "stage2A SpEnd input claim");
                self.sp_end = Some(keccak_gkr::open::PlainRoundsStepper::new(at_instance, weights, 64, val));
                self.final_claim = Some(cl);
                val
            }
            Zc | Wire => unreachable!("typed rider handled by TypedStage2Driver"),
        }
    }

    pub fn held_claim(&self, r: fs6::schedule::Stage2Rider) -> F128 {
        use fs6::schedule::Stage2Rider::*;
        match r {
            SpOut => self.sp_out.as_ref().expect("SpOut").cur_claim(),
            Link => self.link.as_ref().expect("Link").cur_claim(),
            SpL0 | SpL1 | SpL2 | SpL3 | SpL4 | SpL5 => self.layers.as_ref().expect("SpL").cur_claim(),
            SpEnd => self.sp_end.as_ref().expect("SpEnd").cur_claim(),
            Zc | Wire => unreachable!("typed rider"),
        }
    }

    pub fn round_poly(&mut self, r: fs6::schedule::Stage2Rider) -> [F128; 4] {
        use fs6::schedule::Stage2Rider::*;
        match r {
            SpOut => self.sp_out.as_mut().expect("SpOut").round_poly(),
            Link => self.link.as_mut().expect("Link").round_poly(),
            SpL0 | SpL1 | SpL2 | SpL3 | SpL4 | SpL5 => self.layers.as_ref().expect("SpL").round_poly(),
            SpEnd => self.sp_end.as_mut().expect("SpEnd").round_poly(),
            Zc | Wire => unreachable!("typed rider"),
        }
    }

    pub fn bind_and_maybe_end(
        &mut self,
        ps: &mut ProverState,
        r: fs6::schedule::Stage2Rider,
        c: F128,
        is_end: bool,
    ) {
        use fs6::schedule::Stage2Rider::*;
        match r {
            SpOut => {
                let st = self.sp_out.as_mut().expect("SpOut");
                st.bind(c);
                if is_end {
                    let (word, _, slot, _) = self.sp_out.take().unwrap().into_parts();
                    let c_out = word[0];
                    ps.add_scalar(c_out);
                    self.outputs = Some(WordOpening {
                        point: [&self.r[..], &slot].concat(),
                        value: c_out,
                    });
                }
            }
            Link => {
                let st = self.link.as_mut().expect("Link");
                st.bind(c);
                if is_end {
                    let st = self.link.take().unwrap();
                    let fin = [st.t[0][0], st.t[1][0], st.t[2][0], st.t[3][0]];
                    let rho_p = st.point;
                    let eq1 = eq_table(&rho_p);
                    let eqx = eq_table(&x_point(self.lay, &rho_p));
                    let y = fin[1];
                    let in_v = dot_ext(&st.inw, &eq1);
                    let mut m_v = F128::ZERO;
                    let mut x_v = F128::ZERO;
                    for t in 0..self.lay.halves {
                        let base = t << HALF_LOG;
                        m_v += dot_ext(&eq1[base..base + SPLIT], &st.msgw[base..base + SPLIT]);
                        x_v += dot_ext(&eqx[t << XL..][..1 << XL], &st.msgw[base + SPLIT..][..1 << XL]);
                    }
                    let sel: F128 = rho_p[XL..HALF_LOG].iter().copied().product();
                    assert_eq!(fin[3], in_v + m_v + sel * x_v, "stage2A Link split");
                    let vals = [y, in_v, m_v, x_v];
                    ps.add_scalars(&vals);
                    self.rho_p = Some(rho_p);
                    self.vals = Some(vals);
                }
            }
            SpL0 | SpL1 | SpL2 | SpL3 | SpL4 | SpL5 => {
                let layers = self.layers.as_mut().expect("SpL");
                let end = layers.bind(c);
                if is_end {
                    let t = end.expect("SpL finished at end");
                    ps.add_scalars(&t);
                    ps.grind(fiat_shamir::grinding_bits(2));
                    let beta = ps.sample();
                    layers.finish_layer(beta);
                } else {
                    assert!(end.is_none(), "SpL ended prematurely");
                }
            }
            SpEnd => {
                let st = self.sp_end.as_mut().expect("SpEnd");
                st.bind(c);
                if is_end {
                    let (slices, omega, slot, val) = self.sp_end.take().unwrap().into_parts();
                    ps.add_scalars(&slices);
                    debug_assert_eq!(dot_ext(&slices, &omega), val);
                    let cl = self.final_claim.as_ref().expect("final_claim");
                    let n_log = self.w.keccak.shape.n_log();
                    self.inputs = Some(Opening {
                        point: [&cl.point[..n_log], &slot].concat(),
                        slices,
                    });
                }
            }
            Zc | Wire => unreachable!("typed rider"),
        }
    }

    pub fn into_claims(self) -> Vec<PClaim> {
        let outputs = self.outputs.expect("SpOut completed");
        let inputs = self.inputs.expect("SpEnd completed");
        let rho_p = self.rho_p.expect("Link completed");
        let vals = self.vals.expect("Link vals completed");
        let eq1 = eq_table(&rho_p);
        let eqx = eq_table(&x_point(self.lay, &rho_p));
        claims(
            self.lay,
            &self.r,
            &self.v,
            &[],
            &outputs,
            &inputs,
            &rho_p,
            &self.om,
            &eq1,
            &eqx,
            &vals,
            None,
        )
    }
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

    #[test]
    fn pack12_transpose8_m_rows_matches_scalar() {
        let mut seed = 0x076B_5096_1234_5678u64;
        let mut next = || {
            seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        };
        let lay = SP17;
        let n = lay.rows();
        let stack_len = 1usize << lay.stack_log;
        let mut stack = vec![F64::ZERO; stack_len];
        // Populate Y, SP, M (stream), and X regions with pseudo-random words.
        for l in 0..LANES {
            for r in 0..n {
                stack[lay.y_idx(r, l)] = F64(next());
                stack[lay.sp_idx(r, l)] = F64(next());
            }
        }
        for t in 0..lay.halves {
            for xp in 0..SPLIT {
                for l in 0..MSG_LANES {
                    stack[lay.m_idx(t, xp, l)] = F64(next());
                }
            }
        }
        for l in 0..MSG_LANES {
            for i in 0..(1usize << lay.x_log) {
                stack[lay.x_idx(i, l)] = F64(next());
            }
        }
        let om: Vec<F128> = (0..32).map(|_| F128::new(next(), next())).collect();
        let eqr: Vec<F128> = (0..n).map(|_| F128::new(next(), next())).collect();

        // Test 4 cont patterns: all-true, all-false, 8-row blocks + single-bit transitions, and random.
        let patterns: [Vec<bool>; 4] = [
            vec![true; n],
            vec![false; n],
            (0..n)
                .map(|i| match (i / 16) % 4 {
                    0 => true,
                    1 => false,
                    2 => i % 3 == 0,
                    _ => i % 8 == 7 || i == n - 1,
                })
                .collect(),
            (0..n).map(|_| (next() & 1) != 0).collect(),
        ];

        for (pi, cont) in patterns.iter().enumerate() {
            for &fused in &[false, true] {
                let base = build_link_tables(&lay, &stack, &om, &eqr, cont, fused, false, false);
                let fast12 = build_link_tables(&lay, &stack, &om, &eqr, cont, fused, true, false);
                let fast21 = build_link_tables(&lay, &stack, &om, &eqr, cont, fused, true, true);
                for (tag, fast) in [("pack12", &fast12), ("pack21", &fast21)] {
                    assert_eq!(fast.0, base.0, "{tag} yw mismatch pat={pi} fused={fused}");
                    assert_eq!(fast.1, base.1, "{tag} inw mismatch pat={pi} fused={fused}");
                    assert_eq!(fast.2, base.2, "{tag} msgw mismatch pat={pi} fused={fused}");
                    assert_eq!(fast.3, base.3, "{tag} sc mismatch pat={pi} fused={fused}");
                    assert_eq!(fast.4, base.4, "{tag} rest mismatch pat={pi} fused={fused}");
                    assert_eq!(fast.5, base.5, "{tag} r0_sum mismatch pat={pi} fused={fused}");
                }
            }
        }

        // Exhaustively verify all 256 8-bit `cont` masks in `fill_sc8::<true>` vs `fill_sc8::<false>`
        // (including the boundary chunk `k + 8 == n`).
        let mut cont_all = vec![false; n];
        for m in 0..256usize {
            for b in 0..8 {
                cont_all[1 + 8 * m + b] = ((m >> b) & 1) != 0;
            }
        }
        for k in (0..n).step_by(8) {
            let mut a = [F128::new(0xDEAD, 0xBEEF); 8];
            let mut b = [F128::new(0xCAFE, 0xBABE); 8];
            unsafe {
                fill_sc8::<false>(&mut a, &eqr, &cont_all, k, n);
                fill_sc8::<true>(&mut b, &eqr, &cont_all, k, n);
            }
            assert_eq!(a, b, "fill_sc8 mismatch at k={k}");
        }
    }
}
