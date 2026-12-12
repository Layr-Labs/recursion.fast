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
    pub regions: Vec<E>,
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
    let regions = ch.read_e(4)?;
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
    let wire = wg * (E::sum(regions.iter().copied()) + virt);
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
    Ok(TyVOutB { hot: hot_v, r_y, regions, y_b, acc_pt: acc_out, acc_y: acc_out_y, regs: regions_b(circ) })
}

impl TyVOutB {
    /// Stack claims 46–49 (`S_flat`, `σ′`, `com`, `KS`).
    pub fn deferred(&self) -> Vec<Deferred> {
        let mut v: Vec<StackClaim<'static>> = Vec::new();
        for (s, val) in [
            (Src::Sflat, self.regions[1]),
            (Src::Sigma, self.regions[2]),
            (Src::Com, self.regions[0]),
            (Src::Ks, self.regions[3]),
        ] {
            let (regs, ry) = (self.regs.clone(), to_fs(&self.r_y));
            v.push((Box::new(move |x: &[E]| to_e(region_weight_at_b(&regs, s, &ry, &to_fs(x)))), val));
        }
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
