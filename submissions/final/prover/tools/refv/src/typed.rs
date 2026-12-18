//! FORMAT6 v2.4 §6.4a, the verifier's side on refv's types (dev only, feature `verify`): rows 1–12 read from the
//! chain with every check of the table and of Lean `typedProgE` up to the mini-bus, in its order:
//! - row 3: `final = A·B + C` (`zeroProgE`);
//! - row 7: `final = (v_A + γv_B + γ²(v_D + v_W))·(Σ region values + virt(r_y))` (`wireProgE`);
//! - row 9: `final = kern(r_y, r)·v_R` (`relayProgE`);
//! - row 12: `h(0) = accIn.y`, `h(1) = Σ_o eq(κ, o)·v_o`, `Φ_Q(line(t)) = h(t)` (`accProgE`), so that
//!   `accOut = (line(t), h(t))` holds at `Φ_Q`: §T's native accumulator check `Φ_Q(accOut.pt) = accOut.y`.
//!
//! Returns stack claims 46–49 (§6.4's claims 1–4) as [`crate::vs::Deferred`]s. The arithmetic is independent of the
//! prover's: `Φ_Q` entry by entry (43 factors), the region weights as products of `eq`s per region.

use primitives::field::F128;
use crate::arith::{eq_eval, poly_eval};
use crate::chain::VChain;
use crate::stack::{Maps, StackClaim, placed};
use crate::vs::Deferred;
use crate::{E, Reject};

use r3typed::circuit::{Circuit, PHI_VARS, REC_OFF, REC_VARS, Src, TReg, X_VARS, Y_VARS};
use r3typed::prove::{G_GAMMA, G_KAPPA, G_T, G_TAU, G_WIRE, G_ZERO};

/// Which check of §6.4a rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TyCheck {
    /// Row 3: the zerocheck's final claim is not `A·B + C`.
    Zerocheck,
    /// Row 7: the wiring's final claim.
    Wiring,
    /// Row 9: the relayout's final claim.
    Relayout,
    /// Row 12: `h(0) ≠ accIn.y`.
    AccIn,
    /// Row 12: `h(1) ≠ Σ_o eq(κ, o)·v_o`.
    AccOwn,
    /// Row 12: `Φ_Q(line(t)) ≠ h(t)`.
    AccPhi,
}

/// A rejection: by the chain (`BODY`, a nonce, the trace) or by a check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TyReject {
    Chain(Reject),
    Check(TyCheck),
}

/// Into refv's rejection: the chain's as itself, a check as `Reject::Typed`.
impl From<TyReject> for Reject {
    fn from(r: TyReject) -> Self {
        match r {
            TyReject::Chain(r) => r,
            TyReject::Check(c) => Reject::Typed(c),
        }
    }
}

impl From<Reject> for TyReject {
    fn from(r: Reject) -> Self {
        TyReject::Chain(r)
    }
}

pub type TyRes<T> = Result<T, TyReject>;

fn req(ok: bool, c: TyCheck) -> TyRes<()> {
    if ok { Ok(()) } else { Err(TyReject::Check(c)) }
}

pub fn to_f(e: E) -> F128 {
    F128::new(e.c0, e.c1)
}

pub fn to_e(f: F128) -> E {
    E::new(f.c0, f.c1)
}

fn to_fs(v: &[E]) -> Vec<F128> {
    v.iter().map(|&e| to_f(e)).collect()
}

/// What §6.4a leaves on the verifier's side.
#[derive(Clone, Debug)]
pub struct TyVOut {
    pub tau: Vec<E>,
    pub r_x: Vec<E>,
    pub abc: Vec<E>,
    pub gamma: E,
    pub r_y: Vec<E>,
    pub mats: Vec<E>,
    pub regions: Vec<E>,
    pub r: Vec<E>,
    pub v_r: E,
    pub kappa: Vec<E>,
    pub h: Vec<E>,
    pub t: E,
    /// `accOut = (line(t), h(t))`.
    pub acc_pt: Vec<E>,
    pub acc_y: E,
    /// The circuit's regions (the claims' weights).
    regs: Vec<TReg>,
}

/// `n` rounds of `count = 3` coefficients from `claim` (Lean `sumcheckE2`): eq mode reads `c₁, c₂` and derives
/// `c₀ = claim + r·(c₁ + c₂)`, plain mode reads `c₀, c₂` and derives `c₁ = claim + c₂`; each round `G(g)`; the next
/// claim is the round polynomial at the challenge.
fn rounds(ch: &mut VChain, mut claim: E, eq: &[Option<E>], g: u32) -> TyRes<(Vec<E>, E)> {
    let mut pt = Vec::with_capacity(eq.len());
    for &mode in eq {
        let m = ch.read_e(2)?;
        let poly = match mode {
            Some(r) => vec![claim + r * (m[0] + m[1]), m[0], m[1]],
            None => vec![m[0], claim + m[1], m[1]],
        };
        let c = ch.ground(g)?;
        pt.push(c);
        claim = poly_eval(&poly, c);
    }
    Ok((pt, claim))
}

/// §6.4a on the chain. `pub_words` are `PUB`'s lanes ([`r3typed::witness::pub_lanes`] of `HDR`), `acc_pt`, `acc_y`
/// are `HDR.accIn`.
pub fn verify_typed(ch: &mut VChain, circ: &Circuit, pub_words: &[u64], acc_pt: &[E], acc_y: E) -> TyRes<TyVOut> {
    assert_eq!(acc_pt.len(), PHI_VARS);
    // rows 1–3
    let tau = (0..X_VARS).map(|_| ch.ground(G_TAU)).collect::<Result<Vec<E>, _>>()?;
    let modes: Vec<Option<E>> = tau.iter().map(|&t| Some(t)).collect();
    let (r_x, fin) = rounds(ch, E::new(0, 0), &modes, G_ZERO)?;
    let abc = ch.read_e(3)?;
    req(fin == abc[0] * abc[1] + abc[2], TyCheck::Zerocheck)?;

    // rows 4–7
    let gamma = ch.ground(G_GAMMA)?;
    let g2 = gamma * gamma;
    let start = abc[0] + gamma * abc[1] + g2 * abc[2];
    let (r_y, fin) = rounds(ch, start, &vec![None; Y_VARS], G_WIRE)?;
    let mats = ch.read_e(4)?;
    let regions = ch.read_e(4)?;
    let ry_f = to_fs(&r_y);
    let virt = to_e(circ.virt(&ry_f, pub_words));
    let wg = mats[0] + gamma * mats[1] + g2 * (mats[2] + mats[3]);
    let zr = E::sum(regions.iter().copied()) + virt;
    req(fin == wg * zr, TyCheck::Wiring)?;

    // rows 8–9
    let (r, fin) = rounds(ch, regions[1], &vec![None; REC_VARS], G_WIRE)?;
    let v_r = ch.read_e(1)?[0];
    let kern = to_e(circ.relay_kern(&ry_f, &to_fs(&r)));
    req(fin == kern * v_r, TyCheck::Relayout)?;

    // rows 10–12
    let kappa = vec![ch.ground(G_KAPPA)?, ch.ground(G_KAPPA)?];
    let h = ch.read_e(PHI_VARS + 1)?;
    let t = ch.ground(G_T)?;
    let one = E::new(1, 0);
    let eqk = [(one + kappa[0]) * (one + kappa[1]), kappa[0] * (one + kappa[1]), (one + kappa[0]) * kappa[1], kappa[0] * kappa[1]];
    let own = (0..4).fold(E::new(0, 0), |a, o| a + eqk[o] * mats[o]);
    let b: Vec<E> = kappa.iter().chain(&r_x).chain(&r_y).copied().collect();
    let line: Vec<E> = acc_pt.iter().zip(&b).map(|(&a, &b)| a + t * (a + b)).collect();
    let ht = poly_eval(&h, t);
    req(h[0] == acc_y, TyCheck::AccIn)?;
    req(E::sum(h.iter().copied()) == own, TyCheck::AccOwn)?;
    req(to_e(circ.phi_q_direct(&to_fs(&line))) == ht, TyCheck::AccPhi)?;

    Ok(TyVOut { tau, r_x, abc, gamma, r_y, mats, regions, r, v_r, kappa, h, t, acc_pt: line, acc_y: ht, regs: circ.regs.clone() })
}

impl TyVOut {
    /// Stack claims 46–49 (weight at a 25-variable stack point, value), §6.4's order.
    pub fn stack_claims(&self) -> Vec<StackClaim<'static>> {
        let r = self.r.clone();
        let mut v: Vec<StackClaim<'static>> = vec![(Box::new(placed(REC_OFF as u64, REC_VARS, move |x: &[E]| eq_eval(&r, x))), self.v_r)];
        for (s, val) in [(Src::Sigma, self.regions[2]), (Src::Com, self.regions[0]), (Src::Ks, self.regions[3])] {
            let c = Circuit { regs: self.regs.clone(), ents: Vec::new(), outs: Vec::new(), qlt: Vec::new() };
            let ry = to_fs(&self.r_y);
            v.push((Box::new(move |x: &[E]| to_e(c.region_weight_at(s, &ry, &to_fs(x)))), val));
        }
        v
    }

    /// [`Self::stack_claims`] as `crate::vs::Stubs::rest`'s deferred claims (no ring map needed).
    pub fn deferred(&self) -> Vec<Deferred> {
        self.stack_claims()
            .into_iter()
            .map(|c| Box::new(move |_: &Maps| c) as Deferred)
            .collect()
    }

    /// §T's native accumulator check `Φ_Q(accOut.pt) = accOut.y` (`V_S`'s last check).
    pub fn acc_ok(&self, circ: &Circuit) -> bool {
        to_e(circ.phi_q_direct(&to_fs(&self.acc_pt))) == self.acc_y
    }
}

// ------------------------------------------------------------------------------------------- H6: shape B's §6.4a

use r3typed::prove::{RegB, copy_factor, region_weight_at_b, regions_b};

/// What shape B's §6.4a leaves on the verifier's side (Idea 024A).
#[derive(Clone, Debug)]
pub struct TyVOutB {
    /// C12: the Hotwire lookup's part of §6.4a (`fs6::params::B_HOTWIRE`).
    pub hot: Option<HotV>,
    pub r_y: Vec<E>,
    pub region_sum: E,
    /// `y_B = h₁(1)` (copy B's `accIn.y`).
    pub y_b: E,
    /// `accOut = (ℓ₂(t₂), h₂(t₂))`.
    pub acc_pt: Vec<E>,
    pub acc_y: E,
    regs: Vec<RegB>,
}

/// C12: what §6.4a leaves of the Hotwire lookup on the verifier's side: `τ_hot`, `γ_h`, the index point `r_j`,
/// the derived `access(r_j)`, the read sum's committed part and `M(r_j)` (each a stack claim's value).
#[derive(Clone, Debug)]
pub struct HotV {
    pub lay: r3mb::hot::HotLayout,
    pub tau: Vec<E>,
    pub gamma_h: E,
    pub r_j: Vec<E>,
    pub access: E,
    pub s_com: E,
    pub m: E,
}

/// `HDR` lanes with `accIn.y` replaced (lanes `15 + 2·43`, `16 + 2·43`).
pub fn with_acc_y(lanes: &[u64], y: E) -> Vec<u64> {
    let mut v = lanes.to_vec();
    let k = (120 + 16 * PHI_VARS) / 8;
    v[k] = y.c0;
    v[k + 1] = y.c1;
    v
}

/// Shape B's §6.4a on the chain (Idea 024: direct `S_flat` region claim, direct `Φ_Q` check). `pub_a` = copy A's `PUB`
/// (`HDR`'s lanes, version 1's magic), `pub_b` = copy B's with `c′ = c_B`, `accIn.pt = p_B` (its `accIn.y` lanes are set
/// to `Φ_Q(p_B)` here); `acc_pt`, `acc_y` = `HDR.accIn` (child A's `accOut`); `p_b` child B's `accOut.pt` (read after `HDR`).
#[allow(clippy::too_many_arguments)]
pub fn verify_typed_b(
    ch: &mut VChain,
    circ: &Circuit,
    pub_a: &[u64],
    pub_b: &[u64],
    acc_pt: &[E],
    acc_y: E,
    p_b: &[E],
    hot: Option<&r3mb::hot::HotLayout>,
) -> TyRes<TyVOutB> {
    use fs6::params::{G_HOT_LINK, HOT_M, HOT_W};
    assert_eq!((acc_pt.len(), p_b.len()), (PHI_VARS, PHI_VARS));
    assert_eq!(hot.is_some(), fs6::params::B_HOTWIRE, "the Hotwire lookup is the build's");
    let one = E::new(1, 0);
    // rows 1–3 over 2^21 slots
    let tau = (0..X_VARS + 1).map(|_| ch.ground(G_TAU)).collect::<Result<Vec<E>, _>>()?;
    let modes: Vec<Option<E>> = tau.iter().map(|&t| Some(t)).collect();
    let (r_x, fin) = rounds(ch, E::new(0, 0), &modes, G_ZERO)?;
    let mut abc = ch.read_e(if fs6::params::B_ABC2 { 2 } else { 3 })?;
    if fs6::params::B_ABC2 {
        // `abc2`: `abc₂ = fin + abc₀·abc₁`, derived
        abc.push(fin + abc[0] * abc[1]);
    }
    // L9 DIET (D): `abc₂ = fin + abc₀·abc₁`
    let (a0, a1) = (abc[0], abc[1]);
    abc[2] = ch.settle(abc[2], || Some(fin + a0 * a1))?;
    req(fin == abc[0] * abc[1] + abc[2], TyCheck::Zerocheck)?;
    // C12: the lookup's link group (`τ_hot`, `γ_h`, `γ₂`) and the read sum's committed part
    let link = match hot {
        Some(lay) => {
            let l = ch.group(G_HOT_LINK, HOT_M + 2)?;
            let s_com = ch.read_e(1)?[0];
            let s_pub = to_e(lay.read_pub(&to_fs(&l[..HOT_M])));
            let s_full = s_com + l[HOT_M + 1] * s_pub;
            Some((l, s_com, s_full))
        }
        None => None,
    };
    // rows 4–7 over 2^22 words (deferred wiring check after direct Φ_Q(p_B))
    let gamma = ch.ground(G_GAMMA)?;
    let g2 = gamma * gamma;
    // C12: `ρ` beside `γ`; the wiring's claim plus `ρ·S` (the index side in the first 12 variables)
    let rho = match link {
        Some(_) => Some(ch.draw()?),
        None => None,
    };
    let start = abc[0] + gamma * abc[1] + g2 * abc[2] + rho.zip(link.as_ref()).map_or(E::new(0, 0), |(r, l)| r * l.2);
    let (r_y, fin_w) = rounds(ch, start, &vec![None; Y_VARS + 1], G_WIRE)?;
    let mats = ch.read_e(4)?;
    let region_sum = ch.read_e(1)?[0];
    let m_rj = match link {
        Some(_) => Some(ch.read_e(1)?[0]),
        None => None,
    };
    let (t_x, t_y) = (r_x[X_VARS], r_y[Y_VARS]);
    let ry_f = to_fs(&r_y[..Y_VARS]);
    // rows 10–12: κ; `no-fold`: the three Φ_Q claims directly; else fold 1 (acc_A, acc_B), fold 2 (acc_AB, own)
    let kappa = vec![ch.ground(G_KAPPA)?, ch.ground(G_KAPPA)?];
    let eqk = [(one + kappa[0]) * (one + kappa[1]), kappa[0] * (one + kappa[1]), (one + kappa[0]) * kappa[1], kappa[0] * kappa[1]];
    let own = (0..4).fold(E::new(0, 0), |a, o| a + eqk[o] * mats[o]);
    let f = to_e(copy_factor(to_f(t_x), to_f(t_y)));
    let b: Vec<E> = kappa.iter().chain(&r_x[..X_VARS]).chain(&r_y[..Y_VARS]).copied().collect();
    let (y_b, acc_out, acc_out_y) = if fs6::params::B_NOFOLD {
        // `no-fold`: the three Φ_Q claims directly; `y_B := Φ_Q(p_B)`, child B's claim as `acc_out`
        req(to_e(circ.phi_q_direct(&to_fs(acc_pt))) == acc_y, TyCheck::AccIn)?;
        req(f * to_e(circ.phi_q_direct(&to_fs(&b))) == own, TyCheck::AccOwn)?;
        let y_b = to_e(circ.phi_q_direct(&to_fs(p_b)));
        (y_b, p_b.to_vec(), y_b)
    } else {
        let mut h1 = ch.read_e(if fs6::params::B_TOP3 { PHI_VARS - 2 } else { PHI_VARS + 1 })?;
        if fs6::params::B_TOP3 {
            // `top3`: h₁'s coefficients 41–43 from Q's constants
            let top = r3typed::circuit::PhiTop3::new(&circ.ents).top3(&to_fs(acc_pt), &to_fs(p_b));
            h1.extend(top.iter().map(|&x| to_e(x)));
        }
        // L9 DIET (D): `h₁(0) = accIn.y`
        h1[0] = ch.settle(h1[0], || Some(acc_y))?;
        let t1 = ch.ground(G_T)?;
        req(h1[0] == acc_y, TyCheck::AccIn)?;
        let y_b = E::sum(h1.iter().copied());
        let pt_ab: Vec<E> = acc_pt.iter().zip(p_b).map(|(&a, &b)| a + t1 * (a + b)).collect();
        let y_ab = poly_eval(&h1, t1);
        let (acc_out, acc_out_y) = if fs6::params::B_ONEFOLD {
            // `one-fold`: the own claim directly, fold 1's point and value as `acc_out`
            req(f * to_e(circ.phi_q_direct(&to_fs(&b))) == own, TyCheck::AccOwn)?;
            req(to_e(circ.phi_q_direct(&to_fs(&pt_ab))) == y_ab, TyCheck::AccPhi)?;
            (pt_ab, y_ab)
        } else {
            let mut h2 = ch.read_e(PHI_VARS + 1)?;
            // L9 DIET (D): `h₂(0) = y_AB`, then `h₂`'s top coefficient from `f·Σ h₂ = own` (both before `t₂`'s query)
            h2[0] = ch.settle(h2[0], || Some(y_ab))?;
            let rest = E::sum(h2[..PHI_VARS].iter().copied());
            let zero = E::new(0, 0);
            h2[PHI_VARS] = ch.settle(h2[PHI_VARS], || (f != zero).then(|| own * f.inv() + rest))?;
            let t2 = ch.ground(G_T)?;
            req(h2[0] == y_ab, TyCheck::AccIn)?;
            req(f * E::sum(h2.iter().copied()) == own, TyCheck::AccOwn)?;
            let acc_out: Vec<E> = pt_ab.iter().zip(&b).map(|(&a, &b)| a + t2 * (a + b)).collect();
            let acc_out_y = poly_eval(&h2, t2);
            req(to_e(circ.phi_q_direct(&to_fs(&acc_out))) == acc_out_y, TyCheck::AccPhi)?;
            (acc_out, acc_out_y)
        };
        (y_b, acc_out, acc_out_y)
    };
    // the wiring check (row 7), now that copy B's PUB is known
    let virt = (one + t_y) * to_e(circ.virt(&ry_f, pub_a)) + t_y * to_e(circ.virt(&ry_f, &with_acc_y(pub_b, y_b)));
    let wg = mats[0] + gamma * mats[1] + g2 * (mats[2] + mats[3]);
    let wire = wg * (region_sum + virt);
    let hot_v = match (hot, link, rho, m_rj) {
        // C12: the wiring's final claim is `wire + ρ·Π_{h≥12}(1 + r_h)·access(r_j)·M_γ(r_j)`: `access(r_j)` is derived
        // (its correctness is the row side's claim); a zero factor rejects
        (Some(lay), Some((l, s_com, _)), Some(rho), Some(m)) => {
            let r_j = r_y[..HOT_W].to_vec();
            let (idx, sep) = lay.idx_sep_at(&to_fs(&r_j));
            let mgam = m + l[HOT_M] * to_e(idx) + l[HOT_M + 1] * to_e(sep);
            let sel = r_y[HOT_W..].iter().fold(one, |a, &x| a * (one + x));
            let den = rho * sel * mgam;
            req(den != E::new(0, 0), TyCheck::Wiring)?;
            let access = (fin_w + wire) * den.inv();
            Some(HotV { lay: lay.clone(), tau: l[..HOT_M].to_vec(), gamma_h: l[HOT_M], r_j, access, s_com, m })
        }
        _ => {
            req(fin_w == wire, TyCheck::Wiring)?;
            None
        }
    };
    Ok(TyVOutB { hot: hot_v, r_y, region_sum, y_b, acc_pt: acc_out, acc_y: acc_out_y, regs: regions_b(circ) })
}

/// What shape B's §6.4a leaves in its 21-round form (`t_y := t_x`, Lean `typedProgB`; RF6: one plane scalar).
#[derive(Clone, Debug)]
pub struct TyVOutB21 {
    pub r_x: Vec<E>,
    /// `r_y ‖ t_x` (22 coordinates).
    pub r_y: Vec<E>,
    pub gamma: E,
    /// `d = Φ_Q(0,0 ‖ r_xy) + γ·Φ_Q(1,0 ‖ r_xy) + γ²·(Φ_Q(0,1 ‖ r_xy) + Φ_Q(1,1 ‖ r_xy))`.
    pub d: E,
    /// `y_B = Φ_Q(p_B)`.
    pub y_b: E,
    /// `fin·d⁻¹ + virt`: the committed regions' total at `r_y ‖ t_x`.
    pub region_total: E,
    /// The plane scalars as read: `v_W` alone (RF6), else the sixteen plane slices.
    pub planes: Vec<E>,
}

/// Shape B's §6.4a on the chain in its current form (`fs6::schedule::typed_phases_b`; Lean `Lvm6PhBTySpec.typedProgB`),
/// from the definition: `21 × G(1)` (`τ`); 21 eq rounds (`c₀ = claim + τ_i·(c₁ + c₂)` derived); `E(2)` (`abc₀`,
/// `abc₁`; `abc₂ = fin + abc₀·abc₁` derived); `G(2)` (`γ`); 21 plain rounds over the copies' words combined at `t_x`;
/// the plane scalars (`E(1)` = `v_W` under RF6). No matrix values and no `κ`: the verifier evaluates `Φ_Q` at the four
/// selectors itself (entry by entry), checks `Φ_Q(accIn.pt) = accIn.y`, computes `y_B = Φ_Q(p_B)` and takes the
/// regions' total as `fin·d⁻¹ + virt`. `pub_a`, `pub_b`, `acc_pt`, `acc_y`, `p_b` as [`verify_typed_b`].
pub fn verify_typed_b21(
    ch: &mut VChain,
    circ: &Circuit,
    pub_a: &[u64],
    pub_b: &[u64],
    acc_pt: &[E],
    acc_y: E,
    p_b: &[E],
) -> TyRes<TyVOutB21> {
    assert_eq!((acc_pt.len(), p_b.len()), (PHI_VARS, PHI_VARS));
    let (zero, one) = (E::new(0, 0), E::new(1, 0));
    let tau = (0..X_VARS + 1).map(|_| ch.ground(G_TAU)).collect::<Result<Vec<E>, _>>()?;
    let modes: Vec<Option<E>> = tau.iter().map(|&t| Some(t)).collect();
    let (r_x, fin) = rounds(ch, zero, &modes, G_ZERO)?;
    let abc = ch.read_e(2)?;
    let abc2 = fin + abc[0] * abc[1];
    let gamma = ch.ground(G_GAMMA)?;
    let g2 = gamma * gamma;
    let (mut r_y, fin_w) = rounds(ch, abc[0] + gamma * abc[1] + g2 * abc2, &vec![None; Y_VARS], G_WIRE)?;
    let planes = ch.read_e(r3typed::prove::TYB_PLANES)?;
    let t_x = r_x[X_VARS];
    let sel = |o: usize| -> Vec<E> {
        [E::new((o & 1) as u64, 0), E::new((o >> 1) as u64, 0)].into_iter().chain(r_x[..X_VARS].iter().copied()).chain(r_y.iter().copied()).collect()
    };
    let pts: Vec<Vec<E>> = (0..4).map(sel).chain([acc_pt.to_vec(), p_b.to_vec()]).collect();
    let phi: Vec<E> = std::thread::scope(|sc| {
        let hs: Vec<_> = pts.iter().map(|p| sc.spawn(move || to_e(circ.phi_q_direct(&to_fs(p))))).collect();
        hs.into_iter().map(|h| h.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).collect()
    });
    let d = phi[0] + gamma * phi[1] + g2 * (phi[2] + phi[3]);
    req(phi[4] == acc_y, TyCheck::AccIn)?;
    let y_b = phi[5];
    req(d != zero, TyCheck::Wiring)?;
    let ry_f = to_fs(&r_y);
    let virt = (one + t_x) * to_e(circ.virt(&ry_f, pub_a)) + t_x * to_e(circ.virt(&ry_f, &with_acc_y(pub_b, y_b)));
    let region_total = fin_w * d.inv() + virt;
    r_y.push(t_x);
    Ok(TyVOutB21 { r_x, r_y, gamma, d, y_b, region_total, planes })
}

/// RF7 (hunt 29; Lean `Lvm6.PhB.typedEndB`): shape B's §6.4a when the zerocheck and the wiring rode the sponge
/// core's rounds (`crate::sponge::RideV`). The whole typed part of the transcript is `E(1)` (`v_W`); the rest is
/// deterministic: `Φ_Q(accIn.pt) = accIn.y`, `y_B = Φ_Q(p_B)`, `r_x = x*[..20]`, `t_x = x*[20]`,
/// `d = Φ_Q(0,0 ‖ r_x ‖ r_y) + γ·Φ_Q(1,0 ‖ ·) + γ²·(Φ_Q(0,1 ‖ ·) + Φ_Q(1,1 ‖ ·))` (`phiG4E`),
/// `virt = (1 + t_x)·virt_A(r_y) + t_x·virt_B(r_y; y_B)`, `rv0 = w_fin·d⁻¹ + virt + v_W` (`0⁻¹ = 0`, as Lean's
/// inverse), and the guard `w_fin = d·(rv0 + v_W + virt)`. `Φ_Q` is evaluated entry by entry, as
/// [`verify_typed_b21`] does. Returns [`TyVOutB21`] with `r_y ‖ t_x` and `region_total = w_fin·d⁻¹ + virt`
/// (`= rv0 + v_W`: the region claim's value is `region_total + v_W = rv0`).
#[allow(clippy::too_many_arguments)]
pub fn verify_typed_end_b(
    ch: &mut VChain,
    circ: &Circuit,
    pub_a: &[u64],
    pub_b: &[u64],
    acc_pt: &[E],
    acc_y: E,
    p_b: &[E],
    xpt: &[E],
    gamma: E,
    r_y: &[E],
    w_fin: E,
) -> TyRes<TyVOutB21> {
    assert_eq!((acc_pt.len(), p_b.len()), (PHI_VARS, PHI_VARS));
    assert_eq!((xpt.len(), r_y.len()), (X_VARS + 1, Y_VARS), "RF7: x* has 21 coordinates, r_y has 21");
    let (zero, one) = (E::new(0, 0), E::new(1, 0));
    let v_w = ch.read_e(1)?[0];
    let (r_x, t_x) = (&xpt[..X_VARS], xpt[X_VARS]);
    let g2 = gamma * gamma;
    let sel = |o: usize| -> Vec<E> {
        [E::new((o & 1) as u64, 0), E::new((o >> 1) as u64, 0)].into_iter().chain(r_x.iter().copied()).chain(r_y.iter().copied()).collect()
    };
    let pts: Vec<Vec<E>> = (0..4).map(sel).chain([acc_pt.to_vec(), p_b.to_vec()]).collect();
    let phi: Vec<E> = std::thread::scope(|sc| {
        let hs: Vec<_> = pts.iter().map(|p| sc.spawn(move || to_e(circ.phi_q_direct(&to_fs(p))))).collect();
        hs.into_iter().map(|h| h.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).collect()
    });
    // `accProgB`: `require (Φ_Q(a) = y_A)`, then `y_B = Φ_Q(p_B)`
    req(phi[4] == acc_y, TyCheck::AccIn)?;
    let y_b = phi[5];
    let d = phi[0] + gamma * phi[1] + g2 * (phi[2] + phi[3]);
    let ry_f = to_fs(r_y);
    let virt = (one + t_x) * to_e(circ.virt(&ry_f, pub_a)) + t_x * to_e(circ.virt(&ry_f, &with_acc_y(pub_b, y_b)));
    let d_inv = if d == zero { zero } else { d.inv() };
    let rv0 = w_fin * d_inv + virt + v_w;
    req(w_fin == d * (rv0 + v_w + virt), TyCheck::Wiring)?;
    let mut ry2 = r_y.to_vec();
    ry2.push(t_x);
    // `region_total` is the regions' total without the planes (`rv0 = region_total + v_W` is the region claim's value)
    Ok(TyVOutB21 { r_x: xpt.to_vec(), r_y: ry2, gamma, d, y_b, region_total: w_fin * d_inv + virt, planes: vec![v_w] })
}

// ------------------------------------------------------------------------------- RF8 (hunt 30): the typed side
//
// Written from `.cache/h33/DESIGN-RF8.md` (§1, §2.1, §2.4, §5), not from the prover.

/// RF8 (DESIGN §2.4; Lean `accPerm`; the prover's `ACC_PERM`, frozen in `H/STATUS-rustacc.md`): `σ`, rider coordinate
/// `k ↦ Φ_Q` coordinate (`Φ_Q`'s coordinates are `o` (2), `x` (20), `y` (21), each low bit first). The plan's block
/// order `x[0..7), y[0..7), x[7..12), y[7..13), o[0..2), x[12..20), y[13..21)`. A literal here, not an import.
pub const ACC_PERM: [usize; 43] = [
    2, 3, 4, 5, 6, 7, 8, // x[0..7)
    22, 23, 24, 25, 26, 27, 28, // y[0..7)
    9, 10, 11, 12, 13, // x[7..12)
    29, 30, 31, 32, 33, 34, // y[7..13)
    0, 1, // o
    14, 15, 16, 17, 18, 19, 20, 21, // x[12..20)
    35, 36, 37, 38, 39, 40, 41, 42, // y[13..21)
];

/// `σ` under the dev negative control `REFV_ACC_NEG=perm` (the identity: the claims must then differ from the prover's).
fn acc_perm() -> [usize; 43] {
    if crate::sponge::acc_neg("perm") { std::array::from_fn(|k| k) } else { ACC_PERM }
}

/// `π(r)` (Lean `unpermAcc`): the point `p` with `p[σ(k)] = r[k]`.
pub fn unperm_acc(r: &[E]) -> Vec<E> {
    assert_eq!(r.len(), PHI_VARS);
    let perm = acc_perm();
    let mut seen = [false; PHI_VARS];
    let mut p = vec![E::new(0, 0); PHI_VARS];
    for (k, &s) in perm.iter().enumerate() {
        assert!(!std::mem::replace(&mut seen[s], true), "accPerm is a permutation of 0 … 42");
        p[s] = r[k];
    }
    p
}

/// `phi(r) = Φ_Q(π(r))` (DESIGN §2.1), refv's own evaluation: `Φ_Q` at the unpermuted point entry by entry from the
/// circuit's entry list, `Σ_e c_e·eq(p, idx_e)` with `idx_e = o + 4·(x + 2^20·y)` written out as its 43 factors (two
/// of `o`, twenty of `x`, twenty-one of `y`). No table, no plan, no code of the prover's accumulator sumcheck.
pub fn phi_perm(circ: &Circuit, r: &[E]) -> E {
    let p = unperm_acc(r);
    let (zero, one) = (E::new(0, 0), E::new(1, 0));
    // both values of each coordinate's factor: `1 + p_i` (bit 0), `p_i` (bit 1)
    let f: Vec<[E; 2]> = p.iter().map(|&x| [one + x, x]).collect();
    let (fo, fx, fy) = (&f[..2], &f[2..22], &f[22..43]);
    assert_eq!((X_VARS, Y_VARS), (20, 21));
    let n = circ.ents.len();
    let threads = 4;
    let chunk = n.div_ceil(threads).max(1);
    std::thread::scope(|sc| {
        let hs: Vec<_> = circ
            .ents
            .chunks(chunk)
            .map(|es| {
                sc.spawn(move || {
                    let mut acc = zero;
                    for e in es {
                        let (o, x, y) = (e.o as usize, e.x as usize, e.y as usize);
                        assert!(o < 4 && x < 1 << 20 && y < 1 << 21);
                        let mut t = to_e(e.c);
                        for (i, w) in fo.iter().enumerate() {
                            t *= w[o >> i & 1];
                        }
                        for (i, w) in fx.iter().enumerate() {
                            t *= w[x >> i & 1];
                        }
                        for (i, w) in fy.iter().enumerate() {
                            t *= w[y >> i & 1];
                        }
                        acc += t;
                    }
                    acc
                })
            })
            .collect();
        hs.into_iter().fold(zero, |a, h| a + h.join().unwrap_or_else(|e| std::panic::resume_unwind(e)))
    })
}

/// RF8 (DESIGN §1; Lean `accCell t l = NodeB.stB t (51840 + l)`): the stack cell of `PUB` lane `l ∈ [15, 101)` of copy
/// `c`: stream word `51,840 + l` of child `c`'s stream lane, half-slot `30 + c` of the shape-B stack.
pub fn acc_cell(c: usize, l: usize) -> usize {
    assert!(c < 2 && (15..101).contains(&l));
    ((30 + c) << 16) + 51_840 + l
}

/// `eq(p, bits(v))`, low bit first.
fn eq_at(p: &[E], v: usize) -> E {
    p.iter().enumerate().fold(E::new(1, 0), |a, (k, &x)| a * if v >> k & 1 == 1 { x } else { E::new(1, 0) + x })
}

/// RF8 (DESIGN §2.1 "Leaf claim", §5 `leafClaimB`): the leaf claim's weight at a stack point `x` (22 coordinates):
/// `Σ_{c<2, k<43} eqAt z* (2k+c)·v_k·(eqAt x (accCell c (15 + 2σk)) + Y·eqAt x (accCell c (16 + 2σk)))`, `Y` the `E`
/// element with limbs `(0, 1)`: coordinate `σ(k)` of copy `c`'s committed point is `q[15 + 2σk] + Y·q[16 + 2σk]`.
pub fn leaf_claim_weight(av: &crate::sponge::AccV, x: &[E]) -> E {
    assert_eq!(x.len(), 22);
    let uv = av.leaf_coeffs();
    let perm = acc_perm();
    let y = E::new(0, 1);
    E::sum((0..2).flat_map(|c| (0..PHI_VARS).map(move |k| (c, k))).map(|(c, k)| {
        av.leaf_eq(k, c) * uv[k].1 * (eq_at(x, acc_cell(c, 15 + 2 * perm[k])) + y * eq_at(x, acc_cell(c, 16 + 2 * perm[k])))
    }))
}

/// RF8 (DESIGN §5 `virtE_acc_split`): the part of the region claim's weight on the accumulator lanes, at a typed point
/// `ry` (22 coordinates, the copy bit last) and a stack point `z`: `Σ_{c<2, l ∈ [15, 101)} eq(ry, pubBase + l + 2^21·c)·
/// eq(z, accCell c l)`, word by word (the prover's six aligned pieces a copy are a closed form of this sum).
pub fn acc_lane_weight(circ: &Circuit, ry: &[E], z: &[E]) -> E {
    assert_eq!((ry.len(), z.len()), (22, 22));
    let pubs: Vec<&TReg> = circ.regs.iter().filter(|r| r.src == Src::Pub).collect();
    assert_eq!(pubs.len(), 1, "one PUB region");
    assert!(pubs[0].len() >= 103, "PUB holds the header's 103 lanes");
    let base = pubs[0].base;
    E::sum((0..2).flat_map(|c| (15..101).map(move |l| (c, l))).map(|(c, l)| eq_at(ry, base + l + (c << 21)) * eq_at(z, acc_cell(c, l))))
}

/// `PUB` lanes with the accumulator point zeroed (lanes `15 … 100`; DESIGN §5 `hdrAOf x zeros`): the header words
/// the typed end uses under RF8. Lanes `101, 102` (`accIn.y`) stay.
pub fn zero_point(lanes: &[u64]) -> Vec<u64> {
    let mut v = lanes.to_vec();
    assert!(v.len() >= 103);
    v[15..101].iter_mut().for_each(|w| *w = 0);
    v
}

/// RF8 (DESIGN §5; Lean `typedEndB` without `accProgB`): shape B's §6.4a when the three riders rode the sponge core.
/// `E(1)` (`v_W`); `r_x = x*[..20]`, `t_x = x*[20]`; `d = Φ_Q(0,0 ‖ r_x ‖ r_y) + γ·Φ_Q(1,0 ‖ ·) + γ²·(Φ_Q(0,1 ‖ ·) +
/// Φ_Q(1,1 ‖ ·))`; `virt = (1 + t_x)·virt_A(r_y) + t_x·virt_B(r_y)` at the ZERO-POINT headers (`pub_a0`: `HDR`'s lanes
/// with lanes `15 … 100` zero and `y_A` at `101, 102`; `pub_b0`: copy B's with `c′ = c_B`, the point zero, `y_B`);
/// `rv0 = w_fin·d⁻¹ + virt + v_W` (`0⁻¹ = 0`) and the guard `w_fin = d·(rv0 + v_W + virt)`. No `Φ_Q(a) = y_A` check and
/// no `Φ_Q(p_B)`: the accumulator rider proved both on the committed points. `Φ_Q` at the four selectors entry by entry.
#[allow(clippy::too_many_arguments)]
pub fn verify_typed_end_b8(
    ch: &mut VChain,
    circ: &Circuit,
    pub_a0: &[u64],
    pub_b0: &[u64],
    xpt: &[E],
    gamma: E,
    r_y: &[E],
    w_fin: E,
) -> TyRes<TyVOutB21> {
    assert_eq!((xpt.len(), r_y.len()), (X_VARS + 1, Y_VARS), "x* has 21 coordinates, r_y has 21");
    assert!(pub_a0[15..101].iter().chain(&pub_b0[15..101]).all(|&w| w == 0), "RF8: virt at the zero-point headers");
    let (zero, one) = (E::new(0, 0), E::new(1, 0));
    let v_w = ch.read_e(1)?[0];
    let (r_x, t_x) = (&xpt[..X_VARS], xpt[X_VARS]);
    let g2 = gamma * gamma;
    let sel = |o: usize| -> Vec<E> {
        [E::new((o & 1) as u64, 0), E::new((o >> 1) as u64, 0)].into_iter().chain(r_x.iter().copied()).chain(r_y.iter().copied()).collect()
    };
    let pts: Vec<Vec<E>> = (0..4).map(sel).collect();
    let phi: Vec<E> = std::thread::scope(|sc| {
        let hs: Vec<_> = pts.iter().map(|p| sc.spawn(move || to_e(circ.phi_q_direct(&to_fs(p))))).collect();
        hs.into_iter().map(|h| h.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).collect()
    });
    let d = phi[0] + gamma * phi[1] + g2 * (phi[2] + phi[3]);
    let ry_f = to_fs(r_y);
    let virt = (one + t_x) * to_e(circ.virt(&ry_f, pub_a0)) + t_x * to_e(circ.virt(&ry_f, pub_b0));
    let d_inv = if d == zero { zero } else { d.inv() };
    let rv0 = w_fin * d_inv + virt + v_w;
    req(w_fin == d * (rv0 + v_w + virt), TyCheck::Wiring)?;
    let mut ry2 = r_y.to_vec();
    ry2.push(t_x);
    Ok(TyVOutB21 { r_x: xpt.to_vec(), r_y: ry2, gamma, d, y_b: zero, region_total: w_fin * d_inv + virt, planes: vec![v_w] })
}

/// D2 (dev; Lean `Lvm6NodeBReloc.vB` with its literal P17 offsets, `.cache/h28/DESIGN.md` "View and relocation"):
/// the shape-B stack word that copy `t`'s view reads at P17 word `w`, for the sponge blocks and the stream (`None`:
/// a virtual `Y` cell, a `com` word, or nothing). Copy 1's `SP` and stored `Y` words on the sponge rows
/// `3584 … 4095` are copy 0's cells (`dupAddr`); with `REFV_D2_OLD` they are not redirected (negative control).
pub fn d2_vb(t: usize, w: usize, d2: bool) -> Option<usize> {
    let dup = |a: usize| if d2 && a < 225 << 13 && a % 8192 >= 7680 { a - 4096 } else { a };
    let (sp0, x0, y0) = (1usize << 21, (1usize << 21) + (200 << 12), (1usize << 21) + (224 << 12));
    if (sp0..sp0 + (200 << 12)).contains(&w) {
        let u = w - sp0;
        Some(dup(u % 4096 + 4096 * t + 8192 * (u / 4096)))
    } else if (x0..x0 + (17 << 10)).contains(&w) {
        let u = w - x0;
        Some(u % 1024 + 1024 * t + 2048 * (928 + u / 1024))
    } else if (45 << 16..46 << 16).contains(&w) {
        Some(w - (45 << 16) + ((30 + t) << 16))
    } else if (y0..y0 + (25 << 12)).contains(&w) {
        let u = w - y0;
        if u % 4096 < 3008 { None } else { Some(dup(u % 4096 + 4096 * t + 8192 * (200 + u / 4096))) }
    } else {
        None
    }
}

/// The Lean move tables `comMoves0`, `comMoves1` (`Lvm6NodeBView.lean`'s text: `(srcPage, dstPage, lenPages)` in
/// pages of 64 words), as page maps `source page → destination page` of the two copies.
pub fn lean_moves(text: &str) -> [std::collections::HashMap<usize, usize>; 2] {
    std::array::from_fn(|c| {
        let head = format!("def comMoves{c} : List (ℕ × ℕ × ℕ) := [");
        let at = text.find(&head).unwrap_or_else(|| panic!("no `{head}`"));
        let body = &text[at + head.len()..];
        let body = &body[..body.find("\n]").expect("the table's end")];
        let nums: Vec<usize> = body.split(|ch: char| !ch.is_ascii_digit()).filter(|w| !w.is_empty()).map(|w| w.parse().unwrap()).collect();
        assert!(nums.len() % 3 == 0 && !nums.is_empty());
        let mut m = std::collections::HashMap::new();
        for t in nums.chunks_exact(3) {
            for k in 0..t[2] {
                assert!(m.insert(t[0] + k, t[1] + k).is_none(), "copy {c}: source page {} moved twice", t[0] + k);
            }
        }
        m
    })
}

/// D2 (dev): `Q2`'s region weight at a typed point `ry` (22 coordinates, the copy bit last) and a stack point `z`,
/// word by word: `Σ_{t, region, i} eq(ry, base + i + 2^21·t)·eq(z, cell)`, the cell of the sources `ks`, `sflat` and
/// `sigma` through [`d2_vb`], and of `com` (second value, with `moves`) through Lean's `comBOpt` (word `u` of the
/// `com` block from `3·2^20`: page `u / 64` moved by the table, below page 43,008). Third: the number of non-`com`
/// region words on a virtual `Y` cell (Lean's `ComRegOk.ksW_nv` says none).
pub fn d2_region_weight(
    circ: &Circuit,
    ry: &[E],
    z: &[E],
    moves: Option<&[std::collections::HashMap<usize, usize>; 2]>,
) -> (E, Option<E>, usize) {
    assert_eq!((ry.len(), z.len()), (22, 22));
    let d2 = std::env::var_os("REFV_D2_OLD").is_none();
    let eq_at = |p: &[E], v: usize| p.iter().enumerate().fold(E::new(1, 0), |a, (k, &x)| a * if v >> k & 1 == 1 { x } else { E::new(1, 0) + x });
    let y0 = (1usize << 21) + (224 << 12);
    let (mut total, mut com, mut virt) = (E::new(0, 0), E::new(0, 0), 0usize);
    for t in 0..2 {
        for r in circ.regs.iter().filter(|r| r.src.committed()) {
            for i in 0..r.len() {
                let (w, y) = (r.stack_idx(i), r.base + i + (t << 21));
                if r.src == Src::Com {
                    let Some(mv) = moves else { continue };
                    // the `com` block's 16 half-slots (Lean's page table has 16,384 pages; 14 and 15 are unmapped)
                    assert!((3 << 20..4 << 20).contains(&w), "a com word outside the com block");
                    let u = w - (3 << 20);
                    if let Some(&d) = mv[t].get(&(u / 64)).filter(|&&d| d < 43008) {
                        com += eq_at(ry, y) * eq_at(z, 64 * d + u % 64);
                    }
                } else {
                    match d2_vb(t, w, d2) {
                        Some(a) => total += eq_at(ry, y) * eq_at(z, a),
                        None => virt += usize::from((y0..y0 + (25 << 12)).contains(&w)),
                    }
                }
            }
        }
    }
    (total, moves.map(|_| com), virt)
}

impl TyVOutB {
    /// The sum of the four committed region weights, then the lookup claims.
    pub fn deferred(&self) -> Vec<Deferred> {
        let mut v: Vec<StackClaim<'static>> = Vec::new();
        let (regs, ry) = (self.regs.clone(), to_fs(&self.r_y));
        v.push((Box::new(move |x: &[E]| {
            let pt = to_fs(x);
            E::sum([Src::Sflat, Src::Sigma, Src::Com, Src::Ks].into_iter()
                .map(|s| to_e(region_weight_at_b(&regs, s, &ry, &pt))))
        }), self.region_sum));
        // C12: the lookup's read-sum and seed-value claims
        if let Some(h) = &self.hot {
            let (lay, tau, gh) = (h.lay.clone(), to_fs(&h.tau), to_f(h.gamma_h));
            v.push((Box::new(move |x: &[E]| to_e(lay.read_weight_at(&tau, gh, &to_fs(x)))), h.s_com));
            let (lay, rj) = (h.lay.clone(), to_fs(&h.r_j));
            v.push((Box::new(move |x: &[E]| to_e(lay.seed_weight_at(&rj, &to_fs(x)))), h.m));
        }
        v.into_iter().map(|c| Box::new(move |_: &Maps| c) as Deferred).collect()
    }
}
