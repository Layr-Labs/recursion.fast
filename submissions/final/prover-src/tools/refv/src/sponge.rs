//! FORMAT6 v2.4 §6.3, `V_S`'s side, on refv's chain.
//!
//! - C1, C2: 13 × `G(1)` → `r`; `E(25)` → `v`.
//! - The core: leanVM's `verify_keccak` (`L:keccak.rs:239`) at `log_steps = 13`, depth 12, on the chain: `G(3)`,
//!   `D(5)` → `r_seg`, `r_lane`; `E(1)` → `c_st`; 12 × `verify_layer`; the middle opening (6 plain rounds, `E(1)`,
//!   check `weights[0]·c_out = value`, middle lane `l` at slot `25 + l`); the input opening (4 + 6 plain rounds,
//!   `E(64)`, check `μ̃(low)·Σ_z row_z·s_z = value`). `verify_layer`, `sumcheck`, `instance_weights` and the round
//!   constants are copied from R2's `tools/refv/src/tree.rs` (private there; R2 transcribed them from
//!   `L:keccak.rs:104-197` with FORMAT6's grinds).
//! - The link (`ksLinkProgE2 13 xl rows`): 18 × `G(1)` → `ρ`, `λ`; 13 plain `R(2, 2)` from 0 → `ρ'`, final; `E(4)`
//!   → `Y, in, M, X`; check `final = Sc(ρ, ρ')·Y + eq(ρ, ρ')·(in + M + sel·X)`, `Sc = contShiftF rows` (`Σ_{i ∈ rows}
//!   eq(ρ, i)·eq(ρ', i − 1)`), `sel = Π_{j ≥ xl} ρ'_j` (`selXF`).
//!
//! A §6.3 check rejects as `Reject::Sponge(SpongeCheck)` (moved into refv from `r3sponge::verify` by R1; the code
//! encoding inside `TreeCheck::Layer` is gone).

use r3core::layout::{HALF_LOG, MSG_LANES, SP17, SPLIT, SpLay};
use crate::arith::{ONE, ZERO, dot, eq_eval, eq_table, multilinear_eval, poly_eval, ring_coefficients, ring_target, ring_weight};
use crate::chain::{Stats, VChain};
use crate::stack::{Maps, StackClaim, placed};
use crate::vs::Deferred;
use crate::{E, K, Reject, Res};
use verifier::keccak::{BITS, EMBED_BITS, LANE_BITS, PACK, PRODUCT_BITS, RMFE_EMBED, RMFE_PROJECT, along, linear_transpose};

use r3sponge::prove::{block_m_on, block_x_on, block_y_on, x_point};

const PACK_BITS: usize = 4;
const STATE_LANES: usize = 25;
/// FORMAT6 §6.2/§6.3 grinds.
const G_POINT: u32 = 1;
const G_S: u32 = 6;
const G_ROUND: u32 = 2;
const G_BETA: u32 = 2;

/// Keccak-f's round constants (FIPS 202; copied from R2's `crate::tree`).
const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B,
    0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088,
    0x0000000080008009, 0x000000008000000A, 0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
    0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

/// Which check of §6.3 rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpongeCheck {
    /// The core's product polynomial (layer `step`).
    Product(usize),
    /// The core's position sumcheck terminal (layer `step`).
    Layer(usize),
    /// The core's middle opening.
    Middle,
    /// The core's input opening.
    Input,
    /// L3.
    Link,
    /// RF8: a host weight of the accumulator rider is `0` or `1` (the `require ne01` of layer `step`: layer 0 the
    /// caller's point and `r_y`, layer 1 layer 0's sixteen challenges).
    Host(usize),
}

/// The §6.3 check a rejection is, if it is one.
pub fn sponge_check(r: &Reject) -> Option<SpongeCheck> {
    if let Reject::Sponge(c) = r { Some(*c) } else { None }
}

fn req(ok: bool, c: SpongeCheck) -> Res<()> {
    if ok { Ok(()) } else { Err(Reject::Sponge(c)) }
}

struct Claim {
    value: E,
    mu: Vec<E>,
    point: Vec<E>,
    weights: Vec<E>,
}

/// `n` sumcheck rounds of `count` coefficients, eq mode per entry, each round's grind `G(2)` (R2's `crate::tree::sumcheck`).
fn sumcheck(ch: &mut VChain, mut claim: E, count: usize, eq: &[Option<E>]) -> Res<(Vec<E>, E)> {
    let mut point = Vec::with_capacity(eq.len());
    for &r in eq {
        let poly = match r {
            None => {
                let c0 = ch.read_e(1)?[0];
                let tail = ch.read_e(count - 2)?;
                [vec![c0, claim + E::sum(tail.iter().copied())], tail].concat()
            }
            Some(r) => {
                let tail = ch.read_e(count - 1)?;
                [vec![claim + r * E::sum(tail.iter().copied())], tail].concat()
            }
        };
        let c = ch.ground(G_ROUND)?;
        point.push(c);
        claim = poly_eval(&poly, c);
    }
    Ok((point, claim))
}

/// `L:keccak.rs:104` `instance_weights` (R2's copy).
fn instance_weights(s: E) -> Vec<E> {
    let mut powers = [ONE; EMBED_BITS];
    for b in 1..EMBED_BITS {
        powers[b] = powers[b - 1] * s;
    }
    RMFE_EMBED.iter().map(|&e| E::sum((0..EMBED_BITS).filter(|b| e >> b & 1 == 1).map(|b| powers[b]))).collect()
}

/// `L:keccak.rs:117` `verify_layer`, on the chain (R2's `crate::tree::verify_layer`, its rejections §6.3's).
fn verify_layer(ch: &mut VChain, depth: usize, segments_n: usize, pack_bits: usize, step: usize, claim: &Claim) -> Res<Claim> {
    let product = ch.read_e(PRODUCT_BITS)?;
    let projected = E::sum((0..PRODUCT_BITS).map(|c| {
        E::sum((0..PACK).filter(|&i| RMFE_PROJECT[i] >> c & 1 == 1).map(|i| claim.mu[i])) * product[c]
    }));
    let segments = eq_table(&claim.point[pack_bits..]);
    let mut iota = ZERO;
    for (segment, &weight) in segments.iter().enumerate().take(segments_n) {
        let constant = RC[depth * (segment + 1) - step - 1];
        iota += weight * E::sum((0..64).filter(|z| constant >> z & 1 == 1).map(|z| claim.weights[z]));
    }
    req(projected + iota * E::sum(claim.mu.iter().copied()) == claim.value, SpongeCheck::Product(step))?;

    let s = ch.ground(G_S)?;
    let mu = instance_weights(s);
    let kappa = E::sum(mu.iter().copied());
    let value = poly_eval(&product, s);
    let equalities: Vec<_> = claim.point.iter().copied().map(Some).collect();
    let (point, value) = sumcheck(ch, value, 3, &equalities)?;
    let (local, value) = sumcheck(ch, value, 4, &[None; 11])?;
    let t = ch.read_e(3)?;
    let (eq_z, eq_lane) = (eq_table(&local[..6]), eq_table(&local[6..]));
    let at_local = E::sum(claim.weights.chunks(64).zip(&eq_lane).map(|(lane, &e)| e * dot(&eq_z, lane)));
    req(at_local * (kappa * t[0] + (kappa + t[1]) * t[2]) == value, SpongeCheck::Layer(step))?;

    let beta = ch.ground(G_BETA)?;
    let lane_weights: [E; STATE_LANES] = std::array::from_fn(|lane| {
        let shifted = |k| eq_lane[along(64 * lane, k) / 64];
        eq_lane[lane] + beta * (shifted(4) + beta * shifted(3))
    });
    let weights: Vec<E> = (0..BITS).map(|j| lane_weights[j / 64] * eq_z[j % 64]).collect();
    Ok(Claim { value: t[0] + beta * (t[1] + beta * t[2]), mu, point, weights: linear_transpose(&weights) })
}

/// Unpacked (`packBits = 0`, `κ = 1`) layer verifier for Shape B (`D = 3, S = 8`).
fn verify_layer_unpacked(ch: &mut VChain, depth: usize, segments_n: usize, n_log: usize, step: usize, claim: &Claim) -> Res<Claim> {
    let segments = eq_table(&claim.point[n_log..]);
    let mut iota = ZERO;
    for (segment, &weight) in segments.iter().enumerate().take(segments_n) {
        let constant = RC[depth * (segment + 1) - step - 1];
        iota += weight * E::sum((0..64).filter(|z| constant >> z & 1 == 1).map(|z| claim.weights[z]));
    }
    let equalities: Vec<_> = claim.point.iter().copied().map(Some).collect();
    let (point, value) = sumcheck(ch, claim.value + iota, 3, &equalities)?;
    let (local, value) = sumcheck(ch, value, 4, &[None; 11])?;
    let mut t = ch.read_e(if fs6::params::B_T0 { 2 } else { 3 })?;
    let (eq_z, eq_lane) = (eq_table(&local[..6]), eq_table(&local[6..]));
    let at_local = E::sum(claim.weights.chunks(64).zip(&eq_lane).map(|(lane, &e)| e * dot(&eq_z, lane)));
    if fs6::params::B_T0 {
        // `layer-t0`: `t₀ = value·at_local⁻¹ + (1 + t₁)·t₂`, derived; the check below stays
        let t0 = value * at_local.inv() + (ONE + t[0]) * t[1];
        t.insert(0, t0);
    }
    // L9 DIET (D): `t₀ = value/at_local + (1 + t₁)·t₂`
    let (t1, t2) = (t[1], t[2]);
    t[0] = ch.settle(t[0], || (at_local != ZERO).then(|| value * at_local.inv() + (ONE + t1) * t2))?;
    req(at_local * (t[0] + (ONE + t[1]) * t[2]) == value, SpongeCheck::Layer(step))?;

    let beta = ch.ground(G_BETA)?;
    let lane_weights: [E; STATE_LANES] = std::array::from_fn(|lane| {
        let shifted = |k| eq_lane[along(64 * lane, k) / 64];
        eq_lane[lane] + beta * (shifted(4) + beta * shifted(3))
    });
    let weights: Vec<E> = (0..BITS).map(|j| lane_weights[j / 64] * eq_z[j % 64]).collect();
    Ok(Claim { value: t[0] + beta * (t[1] + beta * t[2]), mu: Vec::new(), point, weights: linear_transpose(&weights) })
}

/// `xy9` (Lean `Lvm6.KBB.cPowInvFK`, `rhoPowFK`): `C_pow⁻¹` and `ρ_m = x^(2^m)/(1 + x^(2^m))` in `K`, with
/// `C_pow·eq(ρ, z) = x^z` for `z < 64` (`C_pow = 0xffff_ffff_ffff_ffff`; checked by [`xy9_consts_ok`]).
const XY9_C_POW: u64 = 0xffff_ffff_ffff_ffff;
const XY9_C_POW_INV: u64 = 0x1d3a_74e9_d3a7_4e9c;
const XY9_RHO_POW: [u64; 6] = [
    0xffff_ffff_ffff_fff7,
    0x5555_5555_5555_5553,
    0xbbbb_bbbb_bbbb_bbb5,
    0xf4f4_f4f4_f4f4_f4fc,
    0x53a7_53a7_53a7_53a1,
    0xba74_e9d3_ba74_e9dd,
];
/// The tail's grind: a degree-4 batch (`fs6::params::grind_for(4) = 3`, Lean `gC4`).
const G_BETA5: u32 = 3;

/// `C_pow·C_pow⁻¹ = 1` and `C_pow·eq(ρ, z) = x^z` for every `z < 64` (Lean `cPowFK_mul_inv`, `cPowFK_mul_eqAtFK`).
pub fn xy9_consts_ok() -> bool {
    let k = |v: u64| E::from(K(v));
    let rho: Vec<E> = XY9_RHO_POW.iter().map(|&v| k(v)).collect();
    let eq = eq_table(&rho);
    k(XY9_C_POW) * k(XY9_C_POW_INV) == ONE && (0..64).all(|z| k(XY9_C_POW) * eq[z] == k(1 << z))
}

/// `xy9`: `r_x ‖ r_y` split (Lean `kHead6Multi`: `rx = (sl.drop 3).take 3`, `ry = sl.drop 6`). Dev negative
/// controls: with `REFV_XY9_SWAP` the two are exchanged, with `REFV_XY9_BETA` the tail batches with `β + 1`; either
/// must reject an honest proof (`Sponge(Layer(0))`, `Sponge(Layer(1))`).
fn xy9_split(r_xy: &[E]) -> (&[E], &[E]) {
    if std::env::var_os("REFV_XY9_SWAP").is_some() { (&r_xy[3..], &r_xy[..3]) } else { (&r_xy[..3], &r_xy[3..]) }
}

/// `xy9`: lane `l = x + 5y` weighs `eq(r_x, x)·eq(r_y, y)` (Lean `firstWeightsXYF`).
fn xy9_lanes(r_xy: &[E]) -> Vec<E> {
    let (rx, ry) = xy9_split(r_xy);
    let (ex, ey) = (eq_table(rx), eq_table(ry));
    (0..STATE_LANES).map(|l| ex[l % 5] * ey[l / 5]).collect()
}

/// `xy9` (Lean `Lvm6.KBB.layer0Multi`, `layer6Multi`, `layerTailB5`): a layer of shape B's row-local core. The pack
/// rounds as before; nine `(z, y)` rounds, at layer 0 in equality mode at `ρ ‖ r_y` on `value·C_pow⁻¹` with column
/// weights `eq(r_x, x)`, later plain with the weights' columns at the bound point; `b₁ … b₄` read, `b₀` solved from
/// `Σ_x wx_x·chi5(b)(x) = fin` (linear in `b₀`), the check, `β` (`G(3)`), the next claim `Σ_x β^x·b_x` on the weights
/// `eq(p, 64y + z)·β^x` at bit `64(x + 5y) + z`, transposed through the linear layer.
fn verify_layer_xy9(
    ch: &mut VChain,
    depth: usize,
    segments_n: usize,
    n_log: usize,
    step: usize,
    claim: &Claim,
    r_xy: &[E],
) -> Res<Claim> {
    let segments = eq_table(&claim.point[n_log..]);
    let mut iota = ZERO;
    for (segment, &weight) in segments.iter().enumerate().take(segments_n) {
        let constant = RC[depth * (segment + 1) - step - 1];
        iota += weight * E::sum((0..64).filter(|z| constant >> z & 1 == 1).map(|z| claim.weights[z]));
    }
    let equalities: Vec<_> = claim.point.iter().copied().map(Some).collect();
    let (point, value) = sumcheck(ch, claim.value + iota, 3, &equalities)?;
    let (p, fin, wx): (Vec<E>, E, Vec<E>) = if step == 0 {
        let (rx, ry) = xy9_split(r_xy);
        let r: Vec<Option<E>> =
            XY9_RHO_POW.iter().map(|&v| Some(E::from(K(v)))).chain(ry.iter().map(|&e| Some(e))).collect();
        let (p, fin) = sumcheck(ch, value * E::from(K(XY9_C_POW_INV)), 3, &r)?;
        (p, fin, eq_table(rx)[..5].to_vec())
    } else {
        let (p, fin) = sumcheck(ch, value, 4, &[None; 9])?;
        let eq = eq_table(&p);
        // `WtF5 w x p = Σ_{y<5, z<64} eq(p, 64y + z)·w[64(x + 5y) + z]`
        let wx = (0..5)
            .map(|x| E::sum((0..5).flat_map(|y| (0..64).map(move |z| (y, z))).map(|(y, z)| eq[64 * y + z] * claim.weights[64 * (x + 5 * y) + z])))
            .collect();
        (p, fin, wx)
    };
    let b4 = ch.read_e(4)?;
    // `b5Of`: `b₀ = (fin + chi5Const0)·chi5Coeff0⁻¹` (`0⁻¹ = 0`)
    let coeff0 = wx[0] + wx[3] * (ONE + b4[3]) + wx[4] * b4[0];
    let const0 = wx[0] * ((ONE + b4[0]) * b4[1])
        + wx[1] * (b4[0] + (ONE + b4[1]) * b4[2])
        + wx[2] * (b4[1] + (ONE + b4[2]) * b4[3])
        + wx[3] * b4[2]
        + wx[4] * (b4[3] + b4[0]);
    let b0 = if coeff0 == ZERO { ZERO } else { (fin + const0) * coeff0.inv() };
    let b = [b0, b4[0], b4[1], b4[2], b4[3]];
    let chi_sum = E::sum((0..5).map(|x| wx[x] * (b[x] + (ONE + b[(x + 1) % 5]) * b[(x + 2) % 5])));
    req(chi_sum == fin, SpongeCheck::Layer(step))?;
    let mut beta = ch.ground(G_BETA5)?;
    if std::env::var_os("REFV_XY9_BETA").is_some() {
        beta += ONE;
    }
    let eq = eq_table(&p);
    let mut pw = [ONE; 5];
    for x in 1..5 {
        pw[x] = pw[x - 1] * beta;
    }
    let weights: Vec<E> = (0..BITS).map(|j| eq[64 * ((j / 64) / 5) + j % 64] * pw[(j / 64) % 5]).collect();
    let value = b[0] + beta * (b[1] + beta * (b[2] + beta * (b[3] + beta * b[4])));
    Ok(Claim { value, mu: Vec::new(), point, weights: linear_transpose(&weights) })
}

/// RF7 (hunt 29, `.cache/h31/DESIGN-RF7.md`; Lean `Lvm6.KBB.layer1R`, `layer2R`, `spongeEndR`, `layerTailR`): whether
/// shape B's sponge core carries the typed sumchecks as riders. The switch is the build's (`fs6::params`).
pub fn ride_on() -> bool {
    RIDE
}

/// RF7: the build's switch, `fs6::params::B_RIDE7` (the schedule's, so the walk and the item map agree).
const RIDE: bool = fs6::params::B_RIDE7;

/// RF7: what the riders leave for the typed end (Lean `Lvm6.Ride.RideOut`: `xpt`, `γ`, `ry`, `wfin`), and what this
/// walk drew and derived on the way (for the dev dump).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RideV {
    /// `x* = x16 ‖ x5`: layer 1's sixteen instance challenges, then its first five `(z, y)` challenges (21).
    pub xpt: Vec<E>,
    pub gamma: E,
    /// `r_y = y4 ‖ y9 ‖ y8`: layer 1's last four `(z, y)` challenges, layer 2's nine, the eight slot challenges (21).
    pub r_y: Vec<E>,
    /// The wiring's end value, as sent.
    pub w_fin: E,
    /// `τ'` (five draws), `μ`, the three column values `A, B, C`, `ρ_w`, `ρ_2`, `ρ_3`.
    pub tau_p: Vec<E>,
    pub mu: E,
    pub abc: Vec<E>,
    pub rho_w: E,
    pub rho_2: E,
    pub rho_3: E,
    /// The carries after layers 1 and 2, and the slot rounds' end value (the host's value plus the rider's part).
    pub k1: E,
    pub k2: E,
    pub v_end: E,
}

/// `iotaSB h step claim` (Lean `Lvm6KMultiShapeB`): the round constants of layer `step` on the claim's weights,
/// by segment.
fn iota_sb(depth: usize, segments_n: usize, n_log: usize, step: usize, claim: &Claim) -> E {
    let segments = eq_table(&claim.point[n_log..]);
    let mut iota = ZERO;
    for (segment, &weight) in segments.iter().enumerate().take(segments_n) {
        let constant = RC[depth * (segment + 1) - step - 1];
        iota += weight * E::sum((0..64).filter(|z| constant >> z & 1 == 1).map(|z| claim.weights[z]));
    }
    iota
}

/// `WtF5 w x p = Σ_{y<5, z<64} eq(p, 64y + z)·w[64(x + 5y) + z]` for `x < 5` (Lean `Lvm6KMultiShapeB.WtF5`).
fn wt_f5(w: &[E], p: &[E]) -> Vec<E> {
    assert_eq!((w.len(), p.len()), (BITS, 9));
    let eq = eq_table(p);
    (0..5)
        .map(|x| E::sum((0..5).flat_map(|y| (0..64).map(move |z| (y, z))).map(|(y, z)| eq[64 * y + z] * w[64 * (x + 5 * y) + z])))
        .collect()
}

/// RF7 (Lean `Lvm6.KBB.layerTailR`): the tail of a layer crossed by a rider. All five column values are read
/// (`E(5)`), nothing is checked here, `β` (`G(3)`); the next claim is `Σ_x β^x·b_x` at `point` on the weights
/// `batchWF5 p β` transposed through the linear layer; the carry is `fin + chiSum5 wx b`, what is left of the
/// combined end value once the host's own end value `Σ_x wx_x·chi5(b)(x)` is taken out.
fn tail_ride(ch: &mut VChain, wx: &[E], p: &[E], point: Vec<E>, fin: E) -> Res<(Claim, E)> {
    assert_eq!((wx.len(), p.len()), (5, 9));
    let b = ch.read_e(5)?;
    let beta = ch.ground(G_BETA5)?;
    let (next, chi_sum) = tail_claim(wx, p, point, &b, beta);
    Ok((next, fin + chi_sum))
}

/// The arithmetic of [`tail_ride`]: the next claim and the host's end value `chiSum5 wx b`.
fn tail_claim(wx: &[E], p: &[E], point: Vec<E>, b: &[E], beta: E) -> (Claim, E) {
    assert_eq!((wx.len(), p.len(), b.len()), (5, 9, 5));
    let chi_sum = E::sum((0..5).map(|x| wx[x] * (b[x] + (ONE + b[(x + 1) % 5]) * b[(x + 2) % 5])));
    let eq = eq_table(p);
    let mut pw = [ONE; 5];
    for x in 1..5 {
        pw[x] = pw[x - 1] * beta;
    }
    let weights: Vec<E> = (0..BITS).map(|j| eq[64 * ((j / 64) / 5) + j % 64] * pw[(j / 64) % 5]).collect();
    let value = b[0] + beta * (b[1] + beta * (b[2] + beta * (b[3] + beta * b[4])));
    (Claim { value, mu: Vec::new(), point, weights: linear_transpose(&weights) }, chi_sum)
}

/// RF7 (Lean `Lvm6.KBB.layer1R`): layer 1 with the zerocheck (21 rounds) and the first four wiring rounds riding.
/// In order: `5 × G(1)` (`τ'`); `G(1)` (`μ`); sixteen equality-mode rounds at the claim's point on
/// `value + iota` (`R(2, 2)` each: `c₁, c₂` read, `c₀ = claim + p_i·(c₁ + c₂)`); five plain cubic rounds (`R(3, 2)`:
/// `c₀, c₂, c₃` read, `c₁ = claim + c₂ + c₃`); `E(3)` (`A, B, C`); `G(2)` (`γ`); `G(1)` (`ρ_w`); four plain cubic
/// rounds on `V21 + μ·eq(τ', x5)·(A·B + C) + ρ_w·(A + γB + γ²C)`; the tail with `wx = WtF5 weights · (x5 ‖ y4)`.
/// Returns the next claim, `(x16 ‖ x5, γ, y4)`, the carry `K1`, and the draws.
#[allow(clippy::type_complexity)]
fn layer1_ride(ch: &mut VChain, depth: usize, segments_n: usize, n_log: usize, claim: &Claim) -> Res<(Claim, RideV)> {
    let tau_p = point_groups(ch, 5)?;
    let mu = ch.ground(G_POINT)?;
    let equalities: Vec<_> = claim.point.iter().copied().map(Some).collect();
    let (x16, v16) = sumcheck(ch, claim.value + iota_sb(depth, segments_n, n_log, 1, claim), 3, &equalities)?;
    let (x5, v21) = sumcheck(ch, v16, 4, &[None; 5])?;
    let abc = ch.read_e(3)?;
    let gamma = ch.ground(G_GAMMA_RIDE)?;
    let rho_w = ch.ground(G_POINT)?;
    let start = v21 + mu * (eq_eval(&tau_p, &x5) * (abc[0] * abc[1] + abc[2])) + rho_w * (abc[0] + gamma * abc[1] + gamma * gamma * abc[2]);
    let (y4, v25) = sumcheck(ch, start, 4, &[None; 4])?;
    let p = [&x5[..], &y4[..]].concat();
    let (next, k1) = tail_ride(ch, &wt_f5(&claim.weights, &p), &p, x16.clone(), v25)?;
    let ride = RideV {
        xpt: [&x16[..], &x5[..]].concat(),
        gamma,
        r_y: y4,
        w_fin: ZERO,
        tau_p,
        mu,
        abc,
        rho_w,
        rho_2: ZERO,
        rho_3: ZERO,
        k1,
        k2: ZERO,
        v_end: ZERO,
    };
    Ok((next, ride))
}

/// RF7 (Lean `Lvm6.KBB.layer2R`): layer 2 with the wiring waiting (sixteen instance rounds) and riding (nine rounds):
/// `G(1)` (`ρ_2`); sixteen equality-mode rounds on `value + iota + ρ_2·K1`; nine plain cubic rounds; the tail with
/// `wx = WtF5 weights · y9`. Returns the next claim, `y9`, the carry `K2` and `ρ_2`.
fn layer2_ride(ch: &mut VChain, depth: usize, segments_n: usize, n_log: usize, claim: &Claim, k1: E) -> Res<(Claim, Vec<E>, E, E)> {
    let rho_2 = ch.ground(G_POINT)?;
    let equalities: Vec<_> = claim.point.iter().copied().map(Some).collect();
    let (point, v16) = sumcheck(ch, claim.value + iota_sb(depth, segments_n, n_log, 2, claim) + rho_2 * k1, 3, &equalities)?;
    let (y9, v25) = sumcheck(ch, v16, 4, &[None; 9])?;
    let (next, k2) = tail_ride(ch, &wt_f5(&claim.weights, &y9), &y9, point, v25)?;
    Ok((next, y9, k2, rho_2))
}

/// `γ`'s grind (Lean `gC2`; the typed phase's `gGamma`): a degree-2 batch.
const G_GAMMA_RIDE: u32 = 2;

// ------------------------------------------------------------------------------- RF8 (hunt 30): the accumulator rider
//
// Written from `.cache/h33/DESIGN-RF8.md` §2, §2.1, §2.2 (the transcript table and the definitions), not from the
// prover: this walk is the independent check that the prover's bytes and the design agree. Names follow the design.

/// RF8: whether shape B's sponge core also hosts the accumulator rider and its product tree (the build's switch).
pub fn acc_on() -> bool {
    ACC8
}

/// RF8: the build's switch, `fs6::params::B_ACC8` (the schedule's, so the walk and the item map agree).
const ACC8: bool = fs6::params::B_ACC8;

/// RF8 dev: where the walk is (the schedule item being read), for a rejection's report (`refv verify-front`).
pub static WHERE: std::sync::Mutex<String> = std::sync::Mutex::new(String::new());

fn at(s: &str) {
    *WHERE.lock().unwrap() = s.to_string();
}

/// RF8 dev (`REFV_DUMP=2`): the combined claim after each step of the walk, one line each (`B-ACC v | <step> <V>`),
/// to find the first step at which a prover's native walk and this one part.
fn trace_v(step: &str, v: E) {
    if std::env::var("REFV_DUMP").is_ok_and(|x| x == "2") {
        eprintln!("B-ACC v | {step} {:016x}:{:016x}", v.c0, v.c1);
    }
}

/// RF8 dev negative controls (`REFV_ACC_NEG=<name>`; each makes this walk's ARITHMETIC differ from the design at one
/// place, the reads and draws unchanged, so an honest proof still walks (`FRONT-OK`) but its claims must then differ
/// from the prover's: `CLAIMS-DIFFER`). Names: `cpow` (the nine layer-0 rounds start from `V`, not `V·C_pow⁻¹`),
/// `m0` (`m0 = ρ_Φ`), `lam` (`n_A` and `n_B` exchanged at `accEnd`), `mle` (the node point reversed), `eqz`
/// (`eq(z, s)` left out at `treeEnd A`), `line` (`ρ'·t_0 + (1 + ρ')·t_1`), `uv` (`u_k`, `v_k` without the rescaling),
/// `leafbit` (leaf index `c + 2k` read as `k + 64c`).
pub fn acc_neg(name: &str) -> bool {
    std::env::var("REFV_ACC_NEG").is_ok_and(|x| x == name)
}

/// `ne01 l` (DESIGN §2.1): no element of `l` is `0` or `1`.
pub fn ne01(l: &[E]) -> bool {
    l.iter().all(|&x| x != ZERO && x != ONE)
}

/// `mle8(n, z) = Σ_{j<8} eqAt z j · n_j` (bit `i` of `j` against `z_i`, low first).
fn mle8(n: &[E], z: &[E]) -> E {
    assert_eq!((n.len(), z.len()), (8, 3));
    E::sum((0..8).map(|j| eq_bits(z, j) * n[j]))
}

/// RF8: what the accumulator rider starts from: `y_A` (`HDR.accIn.y`), `y_B` (the `E(1)` after `HDR`), and the
/// verifier's own `phi` (`r ↦ Φ_Q(π(r))`, DESIGN §2.1; a parameter of the sponge walk, as of Lean's `layer1A`).
pub struct AccIn<'a> {
    pub y_a: E,
    pub y_b: E,
    pub phi: &'a dyn Fn(&[E]) -> E,
}

/// RF8 (Lean `Lvm6.Ride.AccOut`: `lam`, `hosts`, `pt`, `zs`, `leafV`): what the accumulator rider hands to the typed
/// end, and what this walk read, drew and derived on the way (for the dev dump and the dependence controls).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AccV {
    pub lam: E,
    /// The 41 host weights of rider rounds `0 … 40`: `claim0.point ‖ rhoPow ‖ r_y ‖ c1.point`.
    pub hosts: Vec<E>,
    /// The 43 round challenges in rider order, `r = x16⁰ ‖ g9 ‖ x16 ‖ s2`.
    pub pt: Vec<E>,
    /// The leaf point `z* = s4' ‖ t2 ‖ [ρ'_D]` (7).
    pub zs: Vec<E>,
    /// `ℓ = (1 + ρ'_D)·t_0 + ρ'_D·t_1`.
    pub leaf_v: E,
    pub y_a: E,
    pub y_b: E,
    pub rho_phi: E,
    pub rho_1: E,
    /// `K0 = V + chiSum5(eqAt r_x, b)` after layer 0's tail, `m0 = ρ_Φ·C_pow⁻¹`.
    pub k0: E,
    pub m0: E,
    /// `phi(r)`, the eight node values, the node point `z` (3), `σ_A`.
    pub phi_r: E,
    pub nodes: Vec<E>,
    pub z3: Vec<E>,
    /// The four tree layers' end values `(t_0, t_1)` (A, B, C, D), their line points `ρ'` and the joins
    /// `σ_A, σ_B, σ_C, σ_D`.
    pub ends: Vec<[E; 2]>,
    pub rho_ps: Vec<E>,
    pub sigmas: Vec<E>,
}

impl AccV {
    /// `(u_k, v_k)`, `k < 43` (DESIGN §2.1 "Leaves"): with `c = r_k`, an equality-hosted round (`k < 41`, weight
    /// `τ = hosts_k`) has `u_k = (1 + c)·(1 + τ)⁻¹`, `v_k = u_k + c·τ⁻¹`; a plain round (`k = 41, 42`) `u_k = 1 + c`,
    /// `v_k = 1`. The walk required `τ ∉ {0, 1}`.
    pub fn leaf_coeffs(&self) -> Vec<(E, E)> {
        assert_eq!((self.hosts.len(), self.pt.len()), (41, 43));
        (0..43)
            .map(|k| {
                let c = self.pt[k];
                if k < 41 && !acc_neg("uv") {
                    let tau = self.hosts[k];
                    assert!(tau != ZERO && tau != ONE, "the walk required ne01 hosts");
                    let u = (ONE + c) * (ONE + tau).inv();
                    (u, u + c * tau.inv())
                } else {
                    (ONE + c, ONE)
                }
            })
            .collect()
    }

    /// `eqAt z* L` for the leaf `L = 2k + c` (`c` the copy, the low bit).
    pub fn leaf_eq(&self, k: usize, c: usize) -> E {
        assert_eq!(self.zs.len(), 7);
        eq_bits(&self.zs, if acc_neg("leafbit") { k + 64 * c } else { 2 * k + c })
    }

    /// The leaf claim's value (DESIGN §2.1 "Leaf claim"): `ℓ + Σ_{L<128} eqAt z* L · u'_L`, `u'_{2k+c} = u_k` for
    /// `k < 43` and `1` for `43 ≤ k < 64`.
    pub fn leaf_claim_value(&self) -> E {
        let uv = self.leaf_coeffs();
        self.leaf_v + E::sum((0..64).flat_map(|k| (0..2).map(move |c| (k, c))).map(|(k, c)| self.leaf_eq(k, c) * if k < 43 { uv[k].0 } else { ONE }))
    }
}

/// RF8 (Lean `Lvm6.Ride.accEnd`): `E(8)` (`n_0 … n_7`), `G(2) D(2)` (the node point `z`), `G(1)` (`σ_A`);
/// `V' = V + m·phi(r)·(n_0 n_2 n_4 n_6 + λ·n_1 n_3 n_5 n_7) + σ_A·mle8(n, z)`. Returns `(V', z, σ_A, n)`.
fn acc_end(ch: &mut VChain, phi_r: E, lam: E, m: E, v: E) -> Res<(E, Vec<E>, E, Vec<E>)> {
    at("accEnd E(8) n");
    let n = ch.read_e(8)?;
    at("accEnd G(2) D(2) z");
    let z = ch.group(G_NODE, 3)?;
    at("accEnd G(1) sigma_A");
    let sigma = ch.ground(G_POINT)?;
    let (mut na, mut nb) = (n[0] * n[2] * n[4] * n[6], n[1] * n[3] * n[5] * n[7]);
    if acc_neg("lam") {
        std::mem::swap(&mut na, &mut nb);
    }
    let zz: Vec<E> = if acc_neg("mle") { z.iter().rev().copied().collect() } else { z.clone() };
    Ok((v + m * (phi_r * (na + lam * nb)) + sigma * mle8(&n, &zz), z, sigma, n))
}

/// The node point's grind: `G(2) D(2)` (three draws at two bits; DESIGN §2.3).
const G_NODE: u32 = 2;

/// RF8 (Lean `Lvm6.Ride.treeEnd`): `E(2)` (`t_0, t_1`), `G(1)` (`ρ'`), `G(1)` (`σ`);
/// `V' = V + m·eq(z, s)·t_0 t_1 + σ·((1 + ρ')·t_0 + ρ'·t_1)`, the next point `s ‖ [ρ']`. Returns `(V', s ‖ [ρ'], σ, t, ρ')`.
fn tree_end(ch: &mut VChain, name: &str, m: E, z: &[E], s: &[E], v: E) -> Res<(E, Vec<E>, E, [E; 2], E)> {
    at(&format!("treeEnd {name} E(2) t"));
    let t = ch.read_e(2)?;
    at(&format!("treeEnd {name} G(1) rho'"));
    let rho = ch.ground(G_POINT)?;
    at(&format!("treeEnd {name} G(1) sigma"));
    let sigma = ch.ground(G_POINT)?;
    let e = if acc_neg("eqz") && name == "A" { ONE } else { eq_eval(z, s) };
    Ok((v + m * (e * (t[0] * t[1])) + sigma * line(rho, t[0], t[1]), [s, &[rho][..]].concat(), sigma, [t[0], t[1]], rho))
}

/// `T(s ‖ [ρ']) = (1 + ρ')·t_0 + ρ'·t_1`.
fn line(rho: E, t0: E, t1: E) -> E {
    if acc_neg("line") { rho * t0 + (ONE + rho) * t1 } else { (ONE + rho) * t0 + rho * t1 }
}

/// RF8 (Lean `Lvm6.Ride.treeLast`): `E(2)` (`t_0, t_1`), `G(1)` (`ρ'`); `V' = V + m·eq(z, s)·t_0 t_1`, the leaf point
/// `s ‖ [ρ']`, the leaf claim `ℓ = (1 + ρ')·t_0 + ρ'·t_1`. Returns `(V', z*, ℓ, t, ρ')`.
fn tree_last(ch: &mut VChain, m: E, z: &[E], s: &[E], v: E) -> Res<(E, Vec<E>, E, [E; 2], E)> {
    at("treeLast E(2) t");
    let t = ch.read_e(2)?;
    at("treeLast G(1) rho'_D");
    let rho = ch.ground(G_POINT)?;
    Ok((v + m * (eq_eval(z, s) * (t[0] * t[1])), [s, &[rho][..]].concat(), line(rho, t[0], t[1]), [t[0], t[1]], rho))
}

/// RF8 (DESIGN §2 "layer 0"; Lean `layer0A`): `require ne01(claim0.point) ∧ ne01(r_y)`; `G(1)` (`λ`); `G(1)` (`ρ_Φ`);
/// sixteen equality-mode rounds at `claim0.point` on `claim0.value + iota_0 + ρ_Φ·(y_A + λ·y_B)`; nine equality-mode
/// rounds at `rhoPow ‖ r_y` on `V·C_pow⁻¹`; the tail with all five column values (`E(5)`, `G(3)`):
/// `K0 = V + chiSum5(eqAt r_x, b)`, `m0 = ρ_Φ·C_pow⁻¹`, `c1` at layer 0's sixteen challenges.
/// Returns `(c1, K0, m0, λ, ρ_Φ, x16⁰, g9)`.
#[allow(clippy::type_complexity)]
fn layer0_acc(
    ch: &mut VChain,
    depth: usize,
    segments_n: usize,
    n_log: usize,
    claim: &Claim,
    r_x: &[E],
    r_y: &[E],
    y_a: E,
    y_b: E,
) -> Res<(Claim, E, E, E, E, Vec<E>, Vec<E>)> {
    assert_eq!((claim.point.len(), r_x.len(), r_y.len()), (16, 3, 3));
    req(ne01(&claim.point) && ne01(r_y), SpongeCheck::Host(0))?;
    at("layer0 G(1) lambda");
    let lam = ch.ground(G_POINT)?;
    at("layer0 G(1) rho_Phi");
    let rho_phi = ch.ground(G_POINT)?;
    let equalities: Vec<_> = claim.point.iter().copied().map(Some).collect();
    let start = claim.value + iota_sb(depth, segments_n, n_log, 0, claim) + rho_phi * (y_a + lam * y_b);
    trace_v("layer0 start", start);
    at("layer0 16 x R(2,2) instance rounds");
    let (x16, v) = sumcheck(ch, start, 3, &equalities)?;
    trace_v("layer0 after 16", v);
    let c_pow_inv = E::from(K(XY9_C_POW_INV));
    let hosts9: Vec<Option<E>> = XY9_RHO_POW.iter().map(|&w| Some(E::from(K(w)))).chain(r_y.iter().map(|&e| Some(e))).collect();
    at("layer0 9 x R(2,2) (z, y) rounds");
    let (g9, v) = sumcheck(ch, if acc_neg("cpow") { v } else { v * c_pow_inv }, 3, &hosts9)?;
    trace_v("layer0 after 25", v);
    at("layer0 tail E(5), G(3)");
    let (c1, k0) = tail_ride(ch, &eq_table(r_x)[..5], &g9, x16.clone(), v)?;
    trace_v("K0", k0);
    Ok((c1, k0, if acc_neg("m0") { rho_phi } else { rho_phi * c_pow_inv }, lam, rho_phi, x16, g9))
}

/// RF8: what layer 1 leaves for layer 2 and the slot rounds.
struct Layer1Acc {
    c2: Claim,
    /// The carry after `treeEnd B`.
    k1: E,
    sigma_c: E,
    z5: Vec<E>,
}

/// RF8 (DESIGN §2 "layer 1"; Lean `layer1A`): `require ne01(c1.point)`; `5 × G(1)` (`τ'`); `G(1)` (`μ`); `G(1)`
/// (`ρ_1`); sixteen equality-mode rounds at `c1.point` on `c1.value + iota_1 + ρ_1·K0`; two plain cubic rounds;
/// `accEnd` with `r = pt25 ‖ x16 ‖ s2` and `m_Φ = ρ_1·m0`; three plain cubic rounds; the zerocheck end (`E(3)`, `G(2)`
/// `γ`, `G(1)` `ρ_w`); `treeEnd A` (`m = σ_A`, at `z`, `s3`); four plain cubic rounds; the tail; `treeEnd B` on the
/// carry (`m = σ_B`, at `s3 ‖ [ρ'_A]`, `s4`).
#[allow(clippy::too_many_arguments)]
fn layer1_acc(
    ch: &mut VChain,
    depth: usize,
    segments_n: usize,
    n_log: usize,
    claim: &Claim,
    k0: E,
    m0: E,
    pt25: &[E],
    acc: &AccIn,
    av: &mut AccV,
) -> Res<(Layer1Acc, RideV)> {
    assert_eq!((claim.point.len(), pt25.len()), (16, 25));
    req(ne01(&claim.point), SpongeCheck::Host(1))?;
    at("layer1 5 x G(1) tau'");
    let tau_p = point_groups(ch, 5)?;
    at("layer1 G(1) mu");
    let mu = ch.ground(G_POINT)?;
    at("layer1 G(1) rho_1");
    let rho_1 = ch.ground(G_POINT)?;
    let equalities: Vec<_> = claim.point.iter().copied().map(Some).collect();
    let start = claim.value + iota_sb(depth, segments_n, n_log, 1, claim) + rho_1 * k0;
    trace_v("layer1 start", start);
    at("layer1 16 x R(2,2) instance rounds");
    let (x16, v) = sumcheck(ch, start, 3, &equalities)?;
    trace_v("layer1 after 16", v);
    at("layer1 2 x R(3,2) cubic rounds 1-2");
    let (s2, v) = sumcheck(ch, v, 4, &[None; 2])?;
    trace_v("layer1 after 18", v);
    // accEnd
    let r = [pt25, &x16[..], &s2[..]].concat();
    let phi_r = (acc.phi)(&r);
    let (v, z3, sigma_a, nodes) = acc_end(ch, phi_r, av.lam, rho_1 * m0, v)?;
    trace_v("accEnd", v);
    at("layer1 3 x R(3,2) cubic rounds 3-5");
    let (s3, v) = sumcheck(ch, v, 4, &[None; 3])?;
    trace_v("layer1 after 21", v);
    // the zerocheck end (RF7)
    let x5 = [&s2[..], &s3[..]].concat();
    at("layer1 E(3) A, B, C");
    let abc = ch.read_e(3)?;
    at("layer1 G(2) gamma");
    let gamma = ch.ground(G_GAMMA_RIDE)?;
    at("layer1 G(1) rho_w");
    let rho_w = ch.ground(G_POINT)?;
    let v = v + mu * (eq_eval(&tau_p, &x5) * (abc[0] * abc[1] + abc[2])) + rho_w * (abc[0] + gamma * abc[1] + gamma * gamma * abc[2]);
    trace_v("zerocheck end", v);
    // treeEnd A
    let (v, z4, sigma_b, t_a, rho_a) = tree_end(ch, "A", sigma_a, &z3, &s3, v)?;
    trace_v("treeEnd A", v);
    at("layer1 4 x R(3,2) cubic rounds 6-9");
    let (s4, v) = sumcheck(ch, v, 4, &[None; 4])?;
    trace_v("layer1 after 25", v);
    let p = [&x5[..], &s4[..]].concat();
    at("layer1 tail E(5), G(3)");
    let (c2, k) = tail_ride(ch, &wt_f5(&claim.weights, &p), &p, x16.clone(), v)?;
    trace_v("layer1 K", k);
    // treeEnd B, on the carry
    let (k1, z5, sigma_c, t_b, rho_b) = tree_end(ch, "B", sigma_b, &z4, &s4, k)?;
    trace_v("K1", k1);
    av.rho_1 = rho_1;
    av.pt = r;
    av.phi_r = phi_r;
    av.nodes = nodes;
    av.z3 = z3;
    av.ends = vec![t_a, t_b];
    av.rho_ps = vec![rho_a, rho_b];
    av.sigmas = vec![sigma_a, sigma_b, sigma_c];
    let ride = RideV {
        xpt: [&x16[..], &x5[..]].concat(),
        gamma,
        r_y: s4,
        w_fin: ZERO,
        tau_p,
        mu,
        abc,
        rho_w,
        rho_2: ZERO,
        rho_3: ZERO,
        k1,
        k2: ZERO,
        v_end: ZERO,
    };
    Ok((Layer1Acc { c2, k1, sigma_c, z5 }, ride))
}

/// RF8: what layer 2 leaves for the slot rounds.
struct Layer2Acc {
    c3: Claim,
    k2: E,
    sigma_d: E,
    z6: Vec<E>,
    s4p: Vec<E>,
}

/// RF8 (DESIGN §2 "layer 2"; Lean `layer2A`): `G(1)` (`ρ_2`); sixteen equality-mode rounds at `c2.point` on
/// `c2.value + iota_2 + ρ_2·K1`; five plain cubic rounds; `treeEnd C` (`m = ρ_2·σ_C`, at `z5`, `s5`); four plain cubic
/// rounds; the tail (`K2`).
fn layer2_acc(ch: &mut VChain, depth: usize, segments_n: usize, n_log: usize, l1: &Layer1Acc, rv: &mut RideV, av: &mut AccV) -> Res<Layer2Acc> {
    let claim = &l1.c2;
    at("layer2 G(1) rho_2");
    let rho_2 = ch.ground(G_POINT)?;
    let equalities: Vec<_> = claim.point.iter().copied().map(Some).collect();
    let start = claim.value + iota_sb(depth, segments_n, n_log, 2, claim) + rho_2 * l1.k1;
    trace_v("layer2 start", start);
    at("layer2 16 x R(2,2) instance rounds");
    let (point, v) = sumcheck(ch, start, 3, &equalities)?;
    trace_v("layer2 after 16", v);
    at("layer2 5 x R(3,2) cubic rounds 1-5");
    let (s5, v) = sumcheck(ch, v, 4, &[None; 5])?;
    trace_v("layer2 after 21", v);
    let (v, z6, sigma_d, t_c, rho_c) = tree_end(ch, "C", rho_2 * l1.sigma_c, &l1.z5, &s5, v)?;
    trace_v("treeEnd C", v);
    at("layer2 4 x R(3,2) cubic rounds 6-9");
    let (s4p, v) = sumcheck(ch, v, 4, &[None; 4])?;
    trace_v("layer2 after 25", v);
    let p = [&s5[..], &s4p[..]].concat();
    at("layer2 tail E(5), G(3)");
    let (c3, k2) = tail_ride(ch, &wt_f5(&claim.weights, &p), &p, point, v)?;
    trace_v("K2", k2);
    rv.r_y.extend(p);
    (rv.k2, rv.rho_2) = (k2, rho_2);
    av.ends.push(t_c);
    av.rho_ps.push(rho_c);
    av.sigmas.push(sigma_d);
    Ok(Layer2Acc { c3, k2, sigma_d, z6, s4p })
}

/// RF8 (DESIGN §2 "slot"; Lean `spongeEndA`): `G(1)` (`ρ_3`); two plain cubic rounds on `c3.value + ρ_3·K2`;
/// `treeLast` (`m = ρ_3·σ_D`, at `z6`, `s4' ‖ t2`); six plain quadratic rounds; `E(1)` (`w_fin`);
/// `v_sp = Vend + ρ_3·ρ_2·ρ_w·w_fin`. Returns the eight slot challenges `t2 ‖ t6` and `v_sp`.
fn slot_acc(ch: &mut VChain, l2: &Layer2Acc, rv: &mut RideV, av: &mut AccV) -> Res<(Vec<E>, E)> {
    at("slot G(1) rho_3");
    rv.rho_3 = ch.ground(G_POINT)?;
    let start = l2.c3.value + rv.rho_3 * l2.k2;
    trace_v("slot start", start);
    at("slot 2 x R(3,2) cubic rounds");
    let (t2, v) = sumcheck(ch, start, 4, &[None; 2])?;
    trace_v("slot after 2", v);
    let s = [&l2.s4p[..], &t2[..]].concat();
    let (v, zs, leaf, t_d, rho_d) = tree_last(ch, rv.rho_3 * l2.sigma_d, &l2.z6, &s, v)?;
    trace_v("treeLast", v);
    at("slot 6 x R(2,2) quadratic rounds");
    let (t6, v_end) = sumcheck(ch, v, 3, &[None; 6])?;
    trace_v("Vend", v_end);
    at("slot E(1) w_fin");
    rv.w_fin = ch.read_e(1)?[0];
    rv.v_end = v_end;
    let y8 = [&t2[..], &t6[..]].concat();
    rv.r_y.extend(y8.iter().copied());
    av.zs = zs;
    av.leaf_v = leaf;
    av.ends.push(t_d);
    av.rho_ps.push(rho_d);
    at("after the sponge core");
    Ok((y8, v_end + rv.rho_3 * (rv.rho_2 * rv.rho_w) * rv.w_fin))
}

/// Counters of one sub-phase (C, the core, L), from refv's per-part `Stats`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PartCount {
    pub body: usize,
    pub queries: usize,
    pub nonces: usize,
    pub draws: usize,
    /// Every chain query's length, in order.
    pub lengths: Vec<usize>,
}

fn snap(ch: &VChain) -> Stats {
    ch.stats.get(&ch.part()).cloned().unwrap_or_default()
}

fn delta(a: &Stats, b: &Stats) -> PartCount {
    PartCount {
        body: b.body - a.body,
        queries: b.queries - a.queries,
        nonces: b.nonces - a.nonces,
        draws: b.draws - a.draws,
        lengths: b.chain_lengths[a.chain_lengths.len()..].to_vec(),
    }
}

/// What §6.3 leaves, `V_S`'s side.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpongeV {
    pub r: Vec<E>,
    pub v: Vec<E>,
    pub caller_weights: Vec<E>,
    /// Claim 16: `sp̃((r, slot)) = c_out`.
    pub c_out_point: Vec<E>,
    pub c_out: E,
    /// `b1-mid`: claim 2 is the middle states' weighted claim, `c_out_point = r ‖ r_seg ‖ r_lane`.
    pub mid_claim: bool,
    /// Claim 15: the 64 slices of `SP` at `slice_point`.
    pub slice_point: Vec<E>,
    pub slices: Vec<E>,
    /// RF6 (shape B, `fs6::params::B_FROB6`): no slices are read. The input end is the bit claim
    /// `Σ_z omega_z·Σ_n eq(slice_point, n)·bit_z(sp(n)) = v_sp`: `omega` the 64 bit weights at the slot point (the
    /// layer's weights by segment and lane, from the definition), `v_sp` the value the slot rounds end on. It goes
    /// into the Frobenius bundle (`crate::frob`); `slices` is empty and no ring claim is deferred.
    pub omega: Vec<E>,
    pub v_sp: E,
    pub rho: Vec<E>,
    pub lambda: Vec<E>,
    pub rho_p: Vec<E>,
    /// `Y, in, M, X`.
    pub vals: Vec<E>,
    /// `b1-link`: no shift rounds; the link is one zero-test claim (4) at `(ρ, λ)` (`rows`: `contRows`).
    pub no_link: bool,
    pub rows: Vec<usize>,
    /// Caller, core, link.
    pub counts: [PartCount; 3],
    /// H6: the placement (P17, or shape B's two halves at `κ_s = 14`).
    pub lay: SpLay,
    /// RF7: the typed sumchecks rode this core's rounds: their challenges and the wiring's end value, for the typed
    /// end. `v_sp` above is then the slot rounds' end value less the rider's part.
    pub ride: Option<RideV>,
    /// RF8: the accumulator rider and its product tree rode this core too: its outputs for the leaf claim.
    pub acc: Option<AccV>,
}

/// `G(1)` per coordinate.
fn point_groups(ch: &mut VChain, n: usize) -> Res<Vec<E>> {
    (0..n).map(|_| ch.ground(G_POINT)).collect()
}

/// `contShiftF rows ρ ρ' = Σ_{i ∈ rows} eq(ρ, i)·eq(ρ', i − 1)` (`LvmE2VProgKS.contShiftF`; `0 ∉ rows`).
pub fn cont_shift(rows: &[usize], rho: &[E], rho_p: &[E]) -> E {
    let (a, b) = (eq_table(rho), eq_table(rho_p));
    E::sum(rows.iter().map(|&i| {
        assert!(i >= 1, "0 ∉ contRows");
        a[i] * b[i - 1]
    }))
}

/// §6.3 on the chain, right after the tree batch's `E(64)`. `rows` is `contRows` (a `Shape` constant,
/// [`r3sponge::cont_rows`]).
pub fn verify(ch: &mut VChain, rows: &[usize]) -> Res<SpongeV> {
    verify_on(ch, &SP17, rows, None)
}

/// H6: [`verify`] at the placement `lay` (shape B: `κ_s = 14`, `sel = Π_{xl ≤ j < 13} ρ'_j`). RF8: `acc_in` is what
/// the accumulator rider starts from (shape B's core under [`acc_on`]; `None` otherwise).
pub fn verify_on(ch: &mut VChain, lay: &SpLay, rows: &[usize], acc_in: Option<&AccIn>) -> Res<SpongeV> {
    #[allow(non_snake_case)]
    let SP_LOG = lay.sp_log;
    let s0 = snap(ch);
    // C1, C2.
    let r = point_groups(ch, SP_LOG)?;
    let mut v = if lay.sp_depth == 3 { Vec::new() } else { ch.read_e(STATE_LANES)? };
    let mut s1 = snap(ch);
    // The core (`L:keccak.rs:239` `verify_keccak`, generic over `lay.sp_depth` / `lay.sp_slot_log`).
    let depth = lay.sp_depth;
    let unpacked = depth == 3;
    let segments_n = 24 / depth;
    let seg_log = segments_n.ilog2() as usize;
    let slot_bits = lay.sp_slot_log;
    // `xy9` (shape B, Lean `kHead6Multi`): the group draws `r_seg ‖ r_x ‖ r_y`; one scalar `c_tot` is the first claim
    let xy9 = unpacked && lay.halves == 2 && fs6::params::B_XY9;
    let lane_vars = if xy9 { 6 } else { LANE_BITS };
    let g_lane = fs6::params::grind_for((seg_log + lane_vars) as u128);
    let pack_bits = if unpacked { SP_LOG } else { SP_LOG - PACK_BITS };
    let seg = ch.group(g_lane, seg_log + lane_vars)?;
    let (r_seg, r_lane) = (&seg[..seg_log], &seg[seg_log..]);
    let point = if unpacked { [&r[..], r_seg].concat() } else { [&r[PACK_BITS..], r_seg].concat() };
    let lanes = if xy9 { xy9_lanes(r_lane) } else { eq_table(r_lane) };
    let weights: Vec<E> = (0..BITS).map(|j| lanes[j / 64] * E::from(K(1 << (j % 64)))).collect();
    let seg_eq = eq_table(r_seg);
    let (committed, first_value) = if xy9 {
        assert!(xy9_consts_ok(), "xy9: C_pow, C_pow⁻¹ and ρ");
        s1 = snap(ch);
        let c_tot = ch.read_e(1)?[0];
        (c_tot, c_tot)
    } else {
        let y = if unpacked {
            v = ch.read_e(1)?;
            s1 = snap(ch);
            v[0]
        } else {
            dot(&lanes[..STATE_LANES], &v)
        };
        let last = seg_eq[segments_n - 1] * y;
        let committed = ch.read_e(1)?[0];
        (committed, committed + last)
    };
    let first = Claim {
        value: first_value,
        mu: if unpacked { Vec::new() } else { eq_table(&r[..PACK_BITS]) },
        point,
        weights,
    };
    let layer = |ch: &mut VChain, step: usize, claim: &Claim| -> Res<Claim> {
        if xy9 {
            verify_layer_xy9(ch, depth, segments_n, SP_LOG, step, claim, r_lane)
        } else if unpacked {
            verify_layer_unpacked(ch, depth, segments_n, SP_LOG, step, claim)
        } else {
            verify_layer(ch, depth, segments_n, pack_bits, step, claim)
        }
    };
    // RF7 (Lean `layers6MultiR`): layer 0 as it is, then layers 1 and 2 with the typed sumchecks riding
    let ride_core = xy9 && lay.halves == 2 && fs6::params::B_FROB6 && ride_on();
    // RF8 (DESIGN-RF8 §2; Lean `layers6MultiA`): all three layers and the slot rounds host the accumulator rider too
    let acc_core = ride_core && acc_on();
    let mut ride: Option<RideV> = None;
    let mut acc: Option<AccV> = None;
    let mut slot_state: Option<Layer2Acc> = None;
    let mut claim = if acc_core { Claim { value: ZERO, mu: Vec::new(), point: Vec::new(), weights: Vec::new() } } else { layer(ch, 0, &first)? };
    if acc_core {
        let ai = acc_in.expect("RF8: the sponge core needs y_A, y_B and phi");
        assert_eq!((depth, slot_bits, first.point.len(), r_lane.len()), (3, 8, SP_LOG + 3, 6), "RF8: shape B's D = 3, S = 8 core");
        // `claim0.point = inst ‖ sl.take 3`, `r_x = (sl.drop 3).take 3`, `r_y = sl.drop 6`
        let (r_x, r_y) = (&r_lane[..3], &r_lane[3..]);
        let (c1, k0, m0, lam, rho_phi, x16_0, g9) = layer0_acc(ch, depth, segments_n, SP_LOG, &first, r_x, r_y, ai.y_a, ai.y_b)?;
        // `hosts = claim0.point ‖ rhoPow ‖ r_y ‖ c1.point` (41), the six constants outside `{0, 1}` too
        let rho_pow: Vec<E> = XY9_RHO_POW.iter().map(|&w| E::from(K(w))).collect();
        assert!(ne01(&rho_pow), "RF8: the six constant host weights are outside {{0, 1}}");
        let hosts = [&first.point[..], &rho_pow[..], r_y, &c1.point[..]].concat();
        let mut av = AccV {
            lam,
            hosts,
            pt: Vec::new(),
            zs: Vec::new(),
            leaf_v: ZERO,
            y_a: ai.y_a,
            y_b: ai.y_b,
            rho_phi,
            rho_1: ZERO,
            k0,
            m0,
            phi_r: ZERO,
            nodes: Vec::new(),
            z3: Vec::new(),
            ends: Vec::new(),
            rho_ps: Vec::new(),
            sigmas: Vec::new(),
        };
        let pt25 = [&x16_0[..], &g9[..]].concat();
        let (l1, mut rv) = layer1_acc(ch, depth, segments_n, SP_LOG, &c1, k0, m0, &pt25, ai, &mut av)?;
        let l2 = layer2_acc(ch, depth, segments_n, SP_LOG, &l1, &mut rv, &mut av)?;
        // the next claim (its point and weights) is what the input end reads below
        claim = Claim { value: l2.c3.value, mu: Vec::new(), point: l2.c3.point.clone(), weights: l2.c3.weights.clone() };
        // the 35 drawn host weights were required outside `{0, 1}` (layer 0: 16 + 3, layer 1: 16)
        assert!(ne01(&av.hosts) && av.hosts.len() == 41 && av.pt.len() == 43);
        ride = Some(rv);
        acc = Some(av);
        slot_state = Some(l2);
    } else if ride_core {
        assert_eq!((depth, slot_bits, claim.point.len()), (3, 8, SP_LOG + 3), "RF7: shape B's D = 3, S = 8 core");
        let (c2, mut rv) = layer1_ride(ch, depth, segments_n, SP_LOG, &claim)?;
        let (c3, y9, k2, rho_2) = layer2_ride(ch, depth, segments_n, SP_LOG, &c2, rv.k1)?;
        rv.r_y.extend(y9);
        (rv.k2, rv.rho_2) = (k2, rho_2);
        claim = c3;
        ride = Some(rv);
    } else {
        for step in 1..depth {
            claim = layer(ch, step, &claim)?;
        }
    }
    let mid_claim = fs6::params::B_NOMID && unpacked;
    let (c_out_point, c_out) = if mid_claim {
        // `b1-mid`: no middle opening; claim 2 is `Σ_{m, l} eq(r_seg, m)·eq(r_lane, l)·sp̃(r, 25(m+1)+l) = c_st`
        ([&r[..], r_seg, r_lane].concat(), committed)
    } else {
        // The middle opening (`open(first, 1, segments_n - 1, committed)`).
        let (slot, value) = sumcheck(ch, committed, 3, &vec![None; slot_bits])?;
        let eq_slot = eq_table(&slot);
        let mut w0 = ZERO;
        for m in 0..segments_n - 1 {
            let base = STATE_LANES * (m + 1);
            for l in 0..STATE_LANES {
                w0 += seg_eq[m] * eq_slot[base + l] * first.weights[64 * l];
            }
        }
        // `cout`: `c_out = value/w₀`, derived (`w₀ = 0` rejects)
        let c_out = if fs6::params::B_COUT && unpacked {
            req(w0 != ZERO, SpongeCheck::Middle)?;
            value * w0.inv()
        } else {
            ch.read_e(1)?[0]
        };
        // L9 DIET (D): `c_out = value/w₀`
        let c_out = ch.settle(c_out, || (w0 != ZERO).then(|| value * w0.inv()))?;
        req(w0 * c_out == value, SpongeCheck::Middle)?;
        ([&r[..], &slot].concat(), c_out)
    };
    // The input opening: unpacked skips the 4 low-bit rounds (`open(claim, 0, segments_n, ·)`).
    let (low, value) = if unpacked {
        (Vec::new(), claim.value)
    } else {
        sumcheck(ch, claim.value, 3, &[None; PACK_BITS])?
    };
    // RF7 (Lean `spongeEndR`): `G(1)` (`ρ_3`), the eight slot rounds on `value + ρ_3·K2` with the wiring's last eight
    // rounds riding, `E(1)` (`w_fin`); the sponge's bit-claim value is the end value less the rider's part,
    // `Vend + ρ_3·(ρ_w·ρ_2)·w_fin`
    let (slot2, value) = match ride.as_mut() {
        // RF8: two cubic slot rounds, `treeLast`, six quadratic slot rounds, `w_fin`
        Some(rv) if acc_core => slot_acc(ch, slot_state.as_ref().expect("RF8"), rv, acc.as_mut().expect("RF8"))?,
        Some(rv) => {
            rv.rho_3 = ch.ground(G_POINT)?;
            let (y8, v_end) = sumcheck(ch, value + rv.rho_3 * rv.k2, 3, &vec![None; slot_bits])?;
            rv.w_fin = ch.read_e(1)?[0];
            rv.v_end = v_end;
            rv.r_y.extend(y8.iter().copied());
            (y8, v_end + rv.rho_3 * (rv.rho_w * rv.rho_2) * rv.w_fin)
        }
        None => sumcheck(ch, value, 3, &vec![None; slot_bits])?,
    };
    let segs = eq_table(&claim.point[pack_bits..]);
    let eq_slot2 = eq_table(&slot2);
    let mut row = [ZERO; 64];
    for (m, &sm) in segs.iter().enumerate().take(segments_n) {
        for (lane, w) in claim.weights.chunks(64).enumerate() {
            let scale = sm * eq_slot2[STATE_LANES * m + lane];
            for (o, &wz) in row.iter_mut().zip(w) {
                *o += scale * wz;
            }
        }
    }
    let derive = unpacked && fs6::params::B_SLICE0;
    // RF6: shape B's input end sends nothing after the slot rounds (no check here: the bundle carries the claim)
    let frob6 = unpacked && lay.halves == 2 && fs6::params::B_FROB6;
    let mut slices = if frob6 { Vec::new() } else { ch.read_e(if derive { 63 } else { 64 })? };
    if frob6 {
    } else if derive {
        let rest = dot(&row[1..], &slices);
        let s0 = if row[0] == ZERO { ZERO } else { (value + rest) * row[0].inv() };
        slices.insert(0, s0);
    } else if unpacked {
        // L9 DIET (D): slice `j` from `Σ_z row_z·slice_z = value` (shape B is unpacked)
        let j = fs6::diet::SLICE_DERIVED;
        let rest = E::sum((0..64).filter(|&z| z != j).map(|z| row[z] * slices[z]));
        slices[j] = ch.settle(slices[j], || (row[j] != ZERO).then(|| (value + rest) * row[j].inv()))?;
    }
    if !frob6 {
        let lhs = if unpacked { dot(&row, &slices) } else { multilinear_eval(&claim.mu, &low) * dot(&row, &slices) };
        req(lhs == value, SpongeCheck::Input)?;
    }
    let slice_point = if unpacked {
        [&claim.point[..SP_LOG], &slot2[..]].concat()
    } else {
        [&low[..], &claim.point[..pack_bits], &slot2[..]].concat()
    };
    let s2 = snap(ch);
    if std::env::var_os("REFV_DUMP").is_some() {
        // dev: the claims as derived here, in the form of the prover's `B-CLAIM` lines (`LVM6_B_CHECK`)
        let h = |e: E| format!("{:016x}:{:016x}", e.c0, e.c1);
        if !frob6 {
            let sum = E::sum(slices.iter().copied());
            eprintln!("B-CLAIM 1 sponge ring | s0 {} ssum {} p0 {} pl {}", h(slices[0]), h(sum), h(slice_point[0]), h(*slice_point.last().unwrap()));
        }
        eprintln!("B-CLAIM 2 sponge {} | v {}", if xy9 { "c_tot" } else { "c_st" }, h(c_out));
        if let Some(rv) = &ride {
            // RF7: what the riders hand on, and the carries (the prover's `B-RIDE` lines under `LVM6_B_CHECK`)
            eprintln!("B-RIDE out | x0 {} x20 {} gamma {} y0 {} y20 {} wfin {}", h(rv.xpt[0]), h(rv.xpt[20]), h(rv.gamma), h(rv.r_y[0]), h(rv.r_y[20]), h(rv.w_fin));
            eprintln!("B-RIDE carry | k1 {} k2 {} vend {} vsp {}", h(rv.k1), h(rv.k2), h(rv.v_end), h(value));
        }
        if let Some(av) = &acc {
            // RF8: what the accumulator rider started from, ended on and hands on (the prover's `B-ACC` lines)
            let (na, nb) = (av.nodes[0] * av.nodes[2] * av.nodes[4] * av.nodes[6], av.nodes[1] * av.nodes[3] * av.nodes[5] * av.nodes[7]);
            eprintln!("B-ACC in | ya {} yb {} lam {} k0 {} m0 {}", h(av.y_a), h(av.y_b), h(av.lam), h(av.k0), h(av.m0));
            eprintln!("B-ACC end | r0 {} r42 {} phi {} na {} nb {} z0 {} z2 {}", h(av.pt[0]), h(av.pt[42]), h(av.phi_r), h(na), h(nb), h(av.z3[0]), h(av.z3[2]));
            eprintln!("B-ACC tree | zs0 {} zs6 {} leaf {}", h(av.zs[0]), h(av.zs[6]), h(av.leaf_v));
        }
    }
    // The link.
    let chal = point_groups(ch, SP_LOG + 5)?;
    let (rho, lambda) = (chal[..SP_LOG].to_vec(), chal[SP_LOG..].to_vec());
    let no_link = fs6::params::B_NOLINK && unpacked;
    let (rho_p, vals) = if no_link {
        // `b1-link`: no shift rounds and no values; the zero test at `(ρ, λ)` is one deferred claim of value 0
        (rho.clone(), Vec::new())
    } else {
    let (rho_p, fin) = sumcheck(ch, ZERO, 3, &vec![None; SP_LOG])?;
    let link_in = fs6::params::B_LINKIN && unpacked;
    let mut vals = ch.read_e(if link_in { 3 } else { 4 })?;
    let sel = rho_p[r3core::layout::XL..HALF_LOG].iter().fold(ONE, |a, &x| a * x);
    if link_in {
        // `link-in`: `in = (fin + shift·Y)·eq⁻¹ + M + sel·X`, derived (`Y, M, X` sent); the check below stays
        let (shift, eqv) = (cont_shift(rows, &rho, &rho_p), eq_eval(&rho, &rho_p));
        let in_v = (fin + shift * vals[0]) * eqv.inv() + vals[1] + sel * vals[2];
        vals.insert(1, in_v);
    }
    // L9 DIET (D): `in = (fin + shift·Y)/eq + M + sel·X`
    let (shift, eqv) = (cont_shift(rows, &rho, &rho_p), eq_eval(&rho, &rho_p));
    let (v0, v2, v3) = (vals[0], vals[2], vals[3]);
    vals[1] = ch.settle(vals[1], || (eqv != ZERO).then(|| (fin + shift * v0) * eqv.inv() + v2 + sel * v3))?;
    let rhs = cont_shift(rows, &rho, &rho_p) * vals[0] + eq_eval(&rho, &rho_p) * (vals[1] + vals[2] + sel * vals[3]);
    req(fin == rhs, SpongeCheck::Link)?;
    (rho_p, vals)
    };
    let s3 = snap(ch);
    Ok(SpongeV {
        r,
        v,
        caller_weights: lanes,
        c_out_point,
        c_out,
        mid_claim,
        slice_point,
        slices,
        omega: row.to_vec(),
        v_sp: value,
        rho,
        lambda,
        rho_p,
        vals,
        no_link,
        rows: rows.to_vec(),
        counts: [delta(&s0, &s1), delta(&s1, &s2), delta(&s2, &s3)],
        lay: *lay,
        ride,
        acc,
    })
}

/// `eq(z, bits(v))`, the bits of `v` low first.
fn eq_bits(z: &[E], v: usize) -> E {
    z.iter().enumerate().fold(ONE, |acc, (k, &x)| acc * if v >> k & 1 == 1 { x } else { ONE + x })
}

fn boxed(f: impl Fn(&[E]) -> E + 'static) -> Box<dyn Fn(&[E]) -> E> {
    Box::new(f)
}

/// Y1: the rows of each half whose `Y` is virtual (`r3core::layout::b::Y_VIRT`); the dev negative control
/// `REFV_Y1_OLD` makes this walk use the parent's weights (every `Y` row stored), which must then differ from the
/// prover's (`tools/vfront.sh`: `CLAIMS-DIFFER`).
fn y1_virt() -> usize {
    if std::env::var_os("REFV_Y1_OLD").is_some() { 0 } else { r3core::layout::b::Y_VIRT }
}

/// D2: whether this walk uses the pushed weights (the dev negative control `REFV_D2_OLD` keeps the weights of the
/// logical stack, which must then differ from the prover's: `tools/vfront.sh` gives `CLAIMS-DIFFER`).
pub fn d2_on() -> bool {
    std::env::var_os("REFV_D2_OLD").is_none()
}

/// D2 (`.cache/h28/DESIGN.md`, Lean `Lvm6.Dup.set1`): coordinates 9 … 12 set to 1 (the rows `7680 … 8191` of a
/// sub-slot of `2^13` words).
fn d2_set(pt: &[E], at: &[(usize, E)]) -> Vec<E> {
    let mut v = pt.to_vec();
    at.iter().for_each(|&(i, x)| v[i] = x);
    v
}

/// D2 (Lean `Dup.pushW`): a weight `W` on the logical stack (supported below sub-slot 225 on the duplicated rows) as
/// a weight on the committed stack: `W(z) + z₉·z₁₀·z₁₁·W(z[9 … 12 := 1])`.
pub fn d2_push_w(w: &dyn Fn(&[E]) -> E, pt: &[E]) -> E {
    assert_eq!(pt.len(), 22);
    w(pt) + pt[9] * pt[10] * pt[11] * w(&d2_set(pt, &[(9, ONE), (10, ONE), (11, ONE), (12, ONE)]))
}

/// D2 (Lean `Dup.cutW`): `W` cut to the sub-slots below 225 (slot bits `13 … 21`): `W(z) + z₂₁·W(z[21 := 1]) +
/// (1 + z₂₁)·(z₁₈·z₁₉·z₂₀·W(z[18, 19, 20 := 1; 21 := 0]) + eq(bits(224, 8), z[13 … 20])·W(z[0 … 12] ‖ bits(224, 8) ‖ 0))`.
pub fn d2_cut_w(w: &dyn Fn(&[E]) -> E, pt: &[E]) -> E {
    assert_eq!(pt.len(), 22);
    let bits224: Vec<E> = (0..8).map(|k| if 224usize >> k & 1 == 1 { ONE } else { ZERO }).collect();
    let slot224 = [&pt[..13], &bits224[..], &[ZERO][..]].concat();
    w(pt) + pt[21] * w(&d2_set(pt, &[(21, ONE)]))
        + (ONE + pt[21])
            * (pt[18] * pt[19] * pt[20] * w(&d2_set(pt, &[(18, ONE), (19, ONE), (20, ONE), (21, ZERO)]))
                + eq_eval(&bits224, &pt[13..21]) * w(&slot224))
}

/// D2 (Lean `Dup.pushR`): any weight on the logical stack as a weight on the committed stack:
/// `W(z) + z₉·z₁₀·z₁₁·cutW W (z[9 … 12 := 1])`.
pub fn d2_push_r(w: &dyn Fn(&[E]) -> E, pt: &[E]) -> E {
    assert_eq!(pt.len(), 22);
    w(pt) + pt[9] * pt[10] * pt[11] * d2_cut_w(w, &d2_set(pt, &[(9, ONE), (10, ONE), (11, ONE), (12, ONE)]))
}

/// Y1 (dev): the closed forms of the Lean fast twins (`Lvm6VTwBSp.cOutBF`, `cLinkBF`: the old weight of `Y` on all
/// rows, minus `Y`, plus its stored blocks `[3008, 3072)` and `[3072, 4096)` of each half, plus `S0` and the message
/// of the next row; the link on the stored shifted rows, the tested rows' aligned blocks and three strided sums),
/// term by term from their text, at a 22-coordinate point `x`. `sl = r_seg ‖ r_x ‖ r_y`, `kc = ρ ‖ λ`. Returns
/// `(cOutBF.f x, cLinkBF.f x)`; [`SpongeV::dump_weights`] compares them with the deferred claims' weights.
pub fn y1_closed_forms(r: &[E], sl: &[E], kc: &[E], x: &[E]) -> (E, E) {
    assert_eq!((r.len(), sl.len(), kc.len(), x.len()), (13, 9, 18, 22));
    let eq_pt = |a: &[E], b: &[E]| a.iter().zip(b).fold(ONE, |acc, (&p, &q)| acc * (ONE + p + q));
    let bits = |v: usize, w: usize| -> Vec<E> { (0..w).map(|k| if v >> k & 1 == 1 { ONE } else { ZERO }).collect() };
    let lw = |rxy: &[E], l: usize| eq_bits(&rxy[..3], l % 5) * eq_bits(&rxy[3..], l / 5);
    let lane_xy = |rxy: &[E], p: &[E], base: usize, n: usize, w: usize, x: &[E]| {
        E::sum((0..n).map(|l| lw(rxy, l) * eq_pt(&[p, &bits(base + l, w)[..]].concat(), x)))
    };
    let lane_s = |lam: &[E], p: &[E], base: usize, n: usize, w: usize, x: &[E]| {
        E::sum((0..n).map(|l| eq_bits(lam, l) * eq_pt(&[p, &bits(base + l, w)[..]].concat(), x)))
    };
    let blk_pt = |a: &[E], pfx: usize, low: usize| [&a[..low], &bits(pfx, 13 - low)[..]].concat();
    let half_sel = |a: &[E], x: &[E]| E::sum((0..2).map(|t| eq_bits(&a[12..13], t) * eq_bits(&x[16..22], 30 + t)));
    // `contShiftF rows a b = Σ_{i ∈ rows} eq(a, i)·eq(b, i − 1)`
    let shift = |rows: &[usize], a: &[E], b: &[E]| {
        let (ta, tb) = (eq_table(a), eq_table(b));
        E::sum(rows.iter().map(|&i| ta[i] * tb[i - 1]))
    };
    // `(cmTabF ρ lam Y X L).getD 0 0 = Σ_{x<X, l<L} eq(ρ, x)·eq(lam, l)·eq(Y, 17x + l)`
    let cm0 = |rho: &[E], lam: &[E], y: &[E], xn: usize, ln: usize| {
        let (tr, tl, ty) = (eq_table(rho), eq_table(lam), eq_table(y));
        E::sum((0..xn).flat_map(|a| (0..ln).map(move |l| (a, l))).map(|(a, l)| tr[a] * tl[l] * ty[17 * a + l]))
    };
    let y_virt_rows: Vec<usize> = (1..1 + 3008).chain(4097..4097 + 3008).collect();
    let y_store_rows: Vec<usize> =
        [(3009, 34), (3472, 31), (3937, 31), (7105, 34), (7568, 31), (8033, 31)].iter().flat_map(|&(s, n)| s..s + n).collect();
    let (rseg, rxy, x16) = (&sl[..3], &sl[3..], &x[..16]);
    // cOutBF
    let mid = E::sum((0..8).map(|m| {
        eq_bits(rseg, m) * E::sum((0..STATE_LANES).map(|l| eq_bits(&x[13..22], STATE_LANES * (m + 1) + l) * lw(rxy, l)))
    }));
    let t1 = eq_pt(r, &x[..13]) * mid;
    let e7 = eq_bits(rseg, 7);
    let t2 = e7
        * (lane_xy(rxy, r, 200, 25, 9, x)
            + E::sum((0..2).map(|t| {
                eq_bits(&r[6..], 47 + 64 * t) * lane_xy(rxy, &blk_pt(r, 47 + 64 * t, 6), 200, 25, 9, x)
                    + eq_bits(&r[10..], 3 + 4 * t) * lane_xy(rxy, &blk_pt(r, 3 + 4 * t, 10), 200, 25, 9, x)
            })));
    let t3 = e7 * (shift(&y_virt_rows, &x[..13], r) * lane_xy(rxy, &[], 0, 25, 9, &x[13..]));
    let t4 = e7
        * (half_sel(r, x) * E::sum((0..MSG_LANES).map(|l| lw(rxy, l) * cm0(&r[..12], &bits(17 + l, 6), x16, 3008, 64))));
    let c_out = t1 + t2 + t3 + t4;
    // cLinkBF
    let (rho, lam) = (&kc[..13], &kc[13..]);
    let link_blocks = [(0, 0), (47, 6), (3008, 0), (3, 10), (4096, 0), (111, 6), (7104, 0), (7, 10)];
    let a = shift(&y_store_rows, rho, &x[..13]) * lane_s(lam, &[], 200, 25, 9, &x[13..]);
    let b = E::sum(link_blocks.iter().map(|&(pfx, low)| eq_bits(&rho[low..], pfx) * lane_s(lam, &blk_pt(rho, pfx, low), 0, 25, 9, x)));
    let c = half_sel(rho, x)
        * (cm0(&rho[..12], lam, x16, 3072, 17) + cm0(&rho[..12], lam, x16, 3009, 17) + cm0(&rho[..12], lam, x16, 1, 17));
    let sel = rho[10] * rho[11];
    let d = sel * lane_s(lam, &[&rho[..10], &rho[12..13]].concat(), 928, 17, 11, x);
    (c_out, a + b + c + d)
}

/// Y1 (dev): a stack point both the prover (`LVM6_B_CHECK`, `prove_b`) and this walk derive from the sponge's
/// challenges, to compare the two sides' claim weights as multilinear polynomials at one common point:
/// `z_i = r_(i mod 13)·ρ_((7i + 3) mod 13) + λ_(i mod 5)`.
pub fn weight_test_point(m: usize, r: &[E], rho: &[E], lambda: &[E]) -> Vec<E> {
    (0..m).map(|i| r[i % 13] * rho[(7 * i + 3) % 13] + lambda[i % 5]).collect()
}

/// D2 (dev): a typed point (`r_y ‖ copy`, 22 coordinates) made of the sponge's challenges, for the region weights'
/// cross-check: `y_i = ρ_(i mod 13)·λ_(i mod 5) + r_((5i + 1) mod 13)`.
pub fn region_test_point(r: &[E], rho: &[E], lambda: &[E]) -> Vec<E> {
    (0..22).map(|i| rho[i % 13] * lambda[i % 5] + r[(5 * i + 1) % 13]).collect()
}

impl SpongeV {
    /// RF6: whether the input end went into the Frobenius bundle (no slices read).
    pub fn frob6(&self) -> bool {
        self.lay.halves == 2 && self.lay.sp_depth == 3 && fs6::params::B_FROB6
    }

    /// Y1, D2 (dev, `REFV_DUMP`): the weights of the three deferred sponge claims of shape B (ring, `c_tot`, link) at
    /// [`weight_test_point`], in the form of the prover's `B-WEIGHT` lines. The ring map is not drawn yet at this
    /// point of the walk: both sides use the stand-in `f = r[..8]`, `g = ρ[..8]`.
    pub fn dump_weights(&self) {
        if !(self.no_link && self.mid_claim && self.lay.halves == 2 && fs6::params::B_XY9) {
            return;
        }
        let z = weight_test_point(self.lay.stack_log, &self.r, &self.rho, &self.lambda);
        let maps = Maps { tree_f: Vec::new(), tree_g: Vec::new(), sponge_f: self.r[..8].to_vec(), sponge_g: self.rho[..8].to_vec(), lambda0: ZERO };
        let h = |e: E| format!("{:016x}:{:016x}", e.c0, e.c1);
        let mut got = Vec::new();
        // RF6: no ring claim among the deferred ones
        let labels: &[&str] = if self.frob6() { &["2 sponge c_tot", "4 link zero"] } else { &["1 sponge ring", "2 sponge c_tot", "4 link zero"] };
        for (d, &label) in self.deferred().into_iter().zip(labels) {
            let (w, _) = d(&maps);
            got.push(w(&z));
            eprintln!("B-WEIGHT {label} | w {}", h(got[got.len() - 1]));
        }
        // the Lean twins' closed forms of the logical-stack weights (`cOutBF`, `cLinkBF`) at the same point, pushed
        // whole (`pushR`; this walk pushes the `SP`/`Y` parts with `pushW` and leaves the stream and `X` parts)
        let kc = [&self.rho[..], &self.lambda[..]].concat();
        let sl = self.c_out_point[self.lay.sp_log..].to_vec();
        let closed = |x: &[E]| y1_closed_forms(&self.r, &sl, &kc, x);
        let (c_out, c_link) = if d2_on() {
            (d2_push_r(&|x| closed(x).0, &z), d2_push_r(&|x| closed(x).1, &z))
        } else {
            closed(&z)
        };
        eprintln!("{}", if got[got.len() - 2..] == [c_out, c_link] { "FDEFS-MATCH (cOutBF, cLinkBF closed forms at the test point, pushed)" } else { "FDEFS-DIFFER" });
    }

    /// Shape B defers the ring, middle, Y and link claims (1–4). P17 uses §6.5 claims 15–45.
    pub fn deferred(&self) -> Vec<Deferred> {
        let mut d: Vec<Deferred> = Vec::new();
        let lay = self.lay;
        #[allow(non_snake_case)]
        let (SP_LOG, SP_MU, Y_MU) = (lay.sp_log, lay.sp_mu(), lay.sp_log);
        let sp_off = lay.sp_off() as u64;
        // 15: the ring-switched input opening on SP.
        let (pt, s) = (self.slice_point.clone(), self.slices.clone());
        // D2 (shape B; Lean `ProgB.ringOfD`): the ring claim is of the logical stack; on the committed stack its
        // weight is pushed whole (`pushR`: it covers all 256 sub-slots of its block)
        let d2 = lay.halves == 2 && d2_on();
        if !self.frob6() {
            d.push(Box::new(move |m: &Maps| {
                let c = ring_coefficients(&m.sponge_f, &m.sponge_g);
                let target = ring_target(&s, &m.sponge_f, &m.sponge_g);
                let w = placed(sp_off, SP_MU, move |x: &[E]| ring_weight(&pt, x, &c));
                if d2 { (boxed(move |x: &[E]| d2_push_r(&w, x)), target) } else { (boxed(w), target) }
            }));
        }
        // 16: c_out.
        let (pt, val) = (self.c_out_point.clone(), self.c_out);
        let ctot = self.mid_claim && lay.halves == 2 && fs6::params::B_XY9;
        if ctot {
            // unified `c_tot` (Lean `Lvm6PhBSp.cOutB`), on the whole stack: eq(r, x_{<SP_LOG})·Σ_{m<8, l<25}
            // eq(r_seg, m)·eq(r_x, l mod 5)·eq(r_y, l div 5)·eq(x_{SP_LOG..SP_LOG+9}, 25(m+1)+l)
            let m_log = lay.stack_log;
            assert_eq!((lay.sp_base, m_log), (0, SP_LOG + 9), "xy9: SP at the stack's base, Y at sub-slots 200..225");
            assert!((0..STATE_LANES).all(|l| lay.y_idx(0, l) == (200 + l) << SP_LOG));
            d.push(Box::new(move |_: &Maps| {
                let (r, rest) = pt.split_at(SP_LOG);
                let (r, seg_eq, lane_w) = (r.to_vec(), eq_table(&rest[..3]), xy9_lanes(&rest[3..]));
                // Y1 (Lean `Lvm6PhBSp.cOutB` with the virtual `yOfB`), written from the definition: the middle
                // states on every row; `Y` on sub-slot `200 + l` only for the rows `k` with `k mod 2^12 ≥ Y_VIRT`;
                // for the other rows the weight `eq(r_seg, 7)·w_l·eq(r, k)` sits on `S0` of row `k + 1` (sub-slot `l`)
                // and, for `l < 17`, on the stream word `17(k' + 1) + l` of the row's half
                let (yv, half) = (y1_virt(), 1usize << HALF_LOG);
                let eqr = eq_table(&r);
                let (m_off, m_mu, m_base) = block_m_on(&lay);
                let mut tm = vec![ZERO; 1 << m_mu];
                for k in 0..lay.rows() {
                    let (h, kp) = (k >> HALF_LOG, k & (half - 1));
                    if kp < yv {
                        for (l, &wl) in lane_w.iter().enumerate().take(MSG_LANES) {
                            tm[lay.m_idx(h, kp + 1, l) - m_base] += seg_eq[7] * wl * eqr[k];
                        }
                    }
                }
                let fm = placed(m_off as u64, m_mu, move |x: &[E]| multilinear_eval(&tm, x));
                let w = move |x: &[E]| {
                    let ex = eq_table(&x[..SP_LOG]);
                    let slot = &x[SP_LOG..m_log];
                    let mid = eq_eval(&r, &x[..SP_LOG])
                        * E::sum((0..7).flat_map(|m| (0..STATE_LANES).map(move |l| (m, l))).map(|(m, l)| {
                            seg_eq[m] * lane_w[l] * eq_bits(slot, STATE_LANES * (m + 1) + l)
                        }));
                    let (mut stored, mut shifted) = (ZERO, ZERO);
                    for k in 0..1usize << SP_LOG {
                        if k & (half - 1) < yv {
                            shifted += eqr[k] * ex[k + 1];
                        } else {
                            stored += eqr[k] * ex[k];
                        }
                    }
                    let y_lanes = E::sum((0..STATE_LANES).map(|l| lane_w[l] * eq_bits(slot, 200 + l)));
                    let s0_lanes = E::sum((0..STATE_LANES).map(|l| lane_w[l] * eq_bits(slot, l)));
                    mid + seg_eq[7] * (stored * y_lanes + shifted * s0_lanes)
                };
                let f = placed(0, m_log, w);
                // D2 (Lean `Lvm6PhBSp.cOutD`): the `SP`/`Y` part pushed (`pushW`), the message part as it is
                if d2 {
                    (boxed(move |x: &[E]| d2_push_w(&f, x) + fm(x)), val)
                } else {
                    (boxed(move |x: &[E]| f(x) + fm(x)), val)
                }
            }));
        } else if self.mid_claim {
            // `b1-mid`: eq(r, x_{<SP_LOG})·Σ_{m<7, l<25} eq(r_seg, m)·eq(r_lane, l)·eq(x_{SP_LOG..}, 25(m+1)+l)
            d.push(Box::new(move |_: &Maps| {
                let (r, rest) = pt.split_at(SP_LOG);
                let (r, seg_eq, lane_eq) = (r.to_vec(), eq_table(&rest[..3]), eq_table(&rest[3..]));
                let w = move |x: &[E]| {
                    eq_eval(&r, &x[..SP_LOG])
                        * E::sum((0..7).flat_map(|m| (0..STATE_LANES).map(move |l| (m, l))).map(|(m, l)| {
                            seg_eq[m] * lane_eq[l] * eq_bits(&x[SP_LOG..SP_MU], STATE_LANES * (m + 1) + l)
                        }))
                };
                (boxed(placed(sp_off, SP_MU, w)), val)
            }));
        } else {
            d.push(Box::new(move |_: &Maps| (boxed(placed(sp_off, SP_MU, move |x: &[E]| eq_eval(&pt, x))), val)));
        }
        if ctot {
            // the output `Y` is inside `c_tot`
        } else if lay.sp_depth == 3 {
            let (r, val, weights) = (self.r.clone(), self.v[0], self.caller_weights.clone());
            let (off, mu, base) = block_y_on(&lay);
            d.push(Box::new(move |_: &Maps| {
                let w = move |x: &[E]| eq_eval(&r, &x[..SP_LOG]) *
                    E::sum((0..STATE_LANES).map(|l| {
                        weights[l] * eq_bits(&x[SP_LOG..mu], (lay.y_idx(0, l) - base) >> SP_LOG)
                    }));
                (boxed(placed(off as u64, mu, w)), val)
            }));
        } else {
            for l in 0..STATE_LANES {
                let (r, vl) = (self.r.clone(), self.v[l]);
                d.push(Box::new(move |_: &Maps| {
                    (boxed(placed(lay.y_off(l) as u64, Y_MU, move |x: &[E]| eq_eval(&r, x))), vl)
                }));
            }
        }
        let om = eq_table(&self.lambda);
        if self.no_link {
            // `b1-link` (Lean `Lvm6PhBSp.cLinkB`): shifted `Y` (`contShift(ρ, z)`), `in`, `M`, `sel·X` at `ρ`, value 0
            let (rho, rows) = (self.rho.clone(), self.rows.clone());
            d.push(Box::new(move |_: &Maps| {
                let sel = rho[r3core::layout::XL..HALF_LOG].iter().fold(ONE, |a, &x| a * x);
                let (y_off, y_mu, y_base) = block_y_on(&lay);
                let y0 = (lay.y_idx(0, 0) - y_base) >> SP_LOG;
                // Y1 (Lean `Lvm6PhBSp.cLinkB` with the virtual `yOfB`), written from the definition: a row `i` whose
                // predecessor has a virtual `Y` (`0 < i mod 2^12 ≤ Y_VIRT`) holds by definition and is left out of
                // `Y` (shifted), `in` and `M`; every other row is tested as before
                let (yv, half) = (y1_virt(), 1usize << HALF_LOG);
                let by_def = move |i: usize| (1..=yv).contains(&(i & (half - 1)));
                let rows_s: Vec<usize> = rows.iter().copied().filter(|&i| !by_def(i)).collect();
                let (omy, rhy) = (om.clone(), rho.clone());
                let fy = placed(y_off as u64, y_mu, move |x: &[E]| {
                    cont_shift(&rows_s, &rhy, &x[..SP_LOG])
                        * E::sum((0..STATE_LANES).map(|l| omy[l] * eq_bits(&x[SP_LOG..y_mu], y0 + l)))
                });
                let (omi, eqi) = (om.clone(), eq_table(&rho));
                let fi = placed(sp_off, SP_MU, move |x: &[E]| {
                    let ex = eq_table(&x[..SP_LOG]);
                    E::sum((0..1usize << SP_LOG).filter(|&i| !by_def(i)).map(|i| eqi[i] * ex[i]))
                        * E::sum((0..STATE_LANES).map(|l| omi[l] * eq_bits(&x[SP_LOG..SP_MU], l)))
                });
                let (m_off, m_mu, m_base) = block_m_on(&lay);
                let eq1 = eq_table(&rho);
                let mut t = vec![ZERO; 1 << m_mu];
                for x in 0..lay.rows() {
                    let (h, xp) = (x >> HALF_LOG, x & ((1 << HALF_LOG) - 1));
                    if xp >= SPLIT || by_def(x) {
                        continue;
                    }
                    for (l, &o) in om.iter().enumerate().take(MSG_LANES) {
                        t[lay.m_idx(h, xp, l) - m_base] += o * eq1[x];
                    }
                }
                let fm = placed(m_off as u64, m_mu, move |x: &[E]| multilinear_eval(&t, x));
                let (x_off, x_mu, x_base) = block_x_on(&lay);
                let xl = lay.x_log;
                let x0 = (lay.x_idx(0, 0) - x_base) >> xl;
                let (omx, xp) = (om.clone(), x_point(&lay, &rho));
                let fx = placed(x_off as u64, x_mu, move |x: &[E]| {
                    eq_eval(&xp, &x[..xl]) * E::sum((0..MSG_LANES).map(|l| omx[l] * eq_bits(&x[xl..x_mu], x0 + l)))
                });
                // D2 (Lean `Lvm6PhBSp.cLinkD`): the stored `Y` shifted and `in` pushed (`pushW`), `M` and `X` as they are
                if d2 {
                    (boxed(move |x: &[E]| d2_push_w(&|x| fy(x) + fi(x), x) + fm(x) + sel * fx(x)), ZERO)
                } else {
                    (boxed(move |x: &[E]| fy(x) + fi(x) + fm(x) + sel * fx(x)), ZERO)
                }
            }));
            // RF6: no ring claim among them
            assert_eq!(d.len(), (if ctot { 3 } else { 4 }) - usize::from(self.frob6()));
            return d;
        }
        let rho_p = self.rho_p.clone();
        // 42: eq(ρ', x)·eq(λ, l), l < 25, on Y's words x + 2^13·l.
        {
            let (off, mu, base) = block_y_on(&lay);
            // L6: `Y` need not start its block (the leader's B: `Y` at sub-slot 200 of `SP`'s spare slots): lane `l`
            // is the block's sub-block `y0 + l`
            let y0 = (lay.y_idx(0, 0) - base) >> SP_LOG;
            assert!((0..STATE_LANES).all(|l| lay.y_idx(0, l) - base == (y0 + l) << SP_LOG && lay.y_idx(5, l) - base == 5 + ((y0 + l) << SP_LOG)));
            let (om, rp, val) = (om.clone(), rho_p.clone(), self.vals[0]);
            d.push(Box::new(move |_: &Maps| {
                let w = move |x: &[E]| {
                    eq_eval(&rp, &x[..SP_LOG])
                        * E::sum((0..STATE_LANES).map(|l| om[l] * eq_bits(&x[SP_LOG..mu], y0 + l)))
                };
                (boxed(placed(off as u64, mu, w)), val)
            }));
        }
        // 43: the same form on SP's input slots.
        {
            let base = lay.sp_base;
            assert!((0..STATE_LANES).all(|l| lay.sp_idx(3, l) - base == 3 + (l << SP_LOG)));
            let (om, rp, val) = (om.clone(), rho_p.clone(), self.vals[1]);
            d.push(Box::new(move |_: &Maps| {
                let w = move |x: &[E]| {
                    eq_eval(&rp, &x[..SP_LOG])
                        * E::sum((0..STATE_LANES).map(|l| om[l] * eq_bits(&x[SP_LOG..SP_MU], l)))
                };
                (boxed(placed(sp_off, SP_MU, w)), val)
            }));
        }
        // 44: STREAM words 17x + l, x < split, l < 17 (dense table: not a tensor).
        {
            let (off, mu, base) = block_m_on(&lay);
            let (om, rp, val) = (om.clone(), rho_p.clone(), self.vals[2]);
            d.push(Box::new(move |_: &Maps| {
                let eq1 = eq_table(&rp);
                let mut t = vec![ZERO; 1 << mu];
                for x in 0..lay.rows() {
                    let (h, xp) = (x >> HALF_LOG, x & ((1 << HALF_LOG) - 1));
                    if xp >= SPLIT {
                        continue;
                    }
                    for (l, &o) in om.iter().enumerate().take(MSG_LANES) {
                        t[lay.m_idx(h, xp, l) - base] += o * eq1[x];
                    }
                }
                (boxed(placed(off as u64, mu, move |x: &[E]| multilinear_eval(&t, x))), val)
            }));
        }
        // 45: X(i, l) at x_idx(i, l) (STUB placement: word l·2^xl + i of its block).
        {
            let (off, mu, base) = block_x_on(&lay);
            let xl = lay.x_log;
            let x0 = (lay.x_idx(0, 0) - base) >> xl;
            assert!((0..MSG_LANES).all(|l| lay.x_idx(7, l) - base == 7 + ((x0 + l) << xl)));
            let (xp, val) = (x_point(&lay, &rho_p), self.vals[3]);
            d.push(Box::new(move |_: &Maps| {
                let w = move |x: &[E]| {
                    eq_eval(&xp, &x[..xl]) * E::sum((0..MSG_LANES).map(|l| om[l] * eq_bits(&x[xl..mu], x0 + l)))
                };
                (boxed(placed(off as u64, mu, w)), val)
            }));
        }
        assert_eq!(d.len(), if lay.sp_depth == 3 { 7 } else { 31 });
        d
    }
}

/// A `StackClaim` of a deferred claim (re-export for callers that batch them).
pub type Claim6 = StackClaim<'static>;
