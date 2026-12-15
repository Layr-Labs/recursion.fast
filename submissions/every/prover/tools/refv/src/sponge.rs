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
    verify_on(ch, &SP17, rows)
}

/// H6: [`verify`] at the placement `lay` (shape B: `κ_s = 14`, `sel = Π_{xl ≤ j < 13} ρ'_j`).
pub fn verify_on(ch: &mut VChain, lay: &SpLay, rows: &[usize]) -> Res<SpongeV> {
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
    let g_lane = fs6::params::grind_for((seg_log + LANE_BITS) as u128);
    let pack_bits = if unpacked { SP_LOG } else { SP_LOG - PACK_BITS };
    let seg = ch.group(g_lane, seg_log + LANE_BITS)?;
    let (r_seg, r_lane) = (&seg[..seg_log], &seg[seg_log..]);
    let point = if unpacked { [&r[..], r_seg].concat() } else { [&r[PACK_BITS..], r_seg].concat() };
    let lanes = eq_table(r_lane);
    let weights: Vec<E> = (0..BITS).map(|j| lanes[j / 64] * E::from(K(1 << (j % 64)))).collect();
    let seg_eq = eq_table(r_seg);
    let y = if unpacked {
        v = ch.read_e(1)?;
        s1 = snap(ch);
        v[0]
    } else {
        dot(&lanes[..STATE_LANES], &v)
    };
    let last = seg_eq[segments_n - 1] * y;
    let committed = ch.read_e(1)?[0];
    let first = Claim {
        value: committed + last,
        mu: if unpacked { Vec::new() } else { eq_table(&r[..PACK_BITS]) },
        point,
        weights,
    };
    let mut claim = if unpacked {
        verify_layer_unpacked(ch, depth, segments_n, SP_LOG, 0, &first)?
    } else {
        verify_layer(ch, depth, segments_n, pack_bits, 0, &first)?
    };
    for step in 1..depth {
        claim = if unpacked {
            verify_layer_unpacked(ch, depth, segments_n, SP_LOG, step, &claim)?
        } else {
            verify_layer(ch, depth, segments_n, pack_bits, step, &claim)?
        };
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
    let (slot2, value) = sumcheck(ch, value, 3, &vec![None; slot_bits])?;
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
    let mut slices = ch.read_e(if derive { 63 } else { 64 })?;
    if derive {
        let rest = dot(&row[1..], &slices);
        let s0 = if row[0] == ZERO { ZERO } else { (value + rest) * row[0].inv() };
        slices.insert(0, s0);
    } else if unpacked {
        // L9 DIET (D): slice `j` from `Σ_z row_z·slice_z = value` (shape B is unpacked)
        let j = fs6::diet::SLICE_DERIVED;
        let rest = E::sum((0..64).filter(|&z| z != j).map(|z| row[z] * slices[z]));
        slices[j] = ch.settle(slices[j], || (row[j] != ZERO).then(|| (value + rest) * row[j].inv()))?;
    }
    let lhs = if unpacked { dot(&row, &slices) } else { multilinear_eval(&claim.mu, &low) * dot(&row, &slices) };
    req(lhs == value, SpongeCheck::Input)?;
    let slice_point = if unpacked {
        [&claim.point[..SP_LOG], &slot2[..]].concat()
    } else {
        [&low[..], &claim.point[..pack_bits], &slot2[..]].concat()
    };
    let s2 = snap(ch);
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
        rho,
        lambda,
        rho_p,
        vals,
        no_link,
        rows: rows.to_vec(),
        counts: [delta(&s0, &s1), delta(&s1, &s2), delta(&s2, &s3)],
        lay: *lay,
    })
}

/// `eq(z, bits(v))`, the bits of `v` low first.
fn eq_bits(z: &[E], v: usize) -> E {
    z.iter().enumerate().fold(ONE, |acc, (k, &x)| acc * if v >> k & 1 == 1 { x } else { ONE + x })
}

fn boxed(f: impl Fn(&[E]) -> E + 'static) -> Box<dyn Fn(&[E]) -> E> {
    Box::new(f)
}

impl SpongeV {
    /// Shape B defers the ring, middle, Y and link claims (1–4). P17 uses §6.5 claims 15–45.
    pub fn deferred(&self) -> Vec<Deferred> {
        let mut d: Vec<Deferred> = Vec::new();
        let lay = self.lay;
        #[allow(non_snake_case)]
        let (SP_LOG, SP_MU, Y_MU) = (lay.sp_log, lay.sp_mu(), lay.sp_log);
        let sp_off = lay.sp_off() as u64;
        // 15: the ring-switched input opening on SP.
        let (pt, s) = (self.slice_point.clone(), self.slices.clone());
        d.push(Box::new(move |m: &Maps| {
            let c = ring_coefficients(&m.sponge_f, &m.sponge_g);
            let target = ring_target(&s, &m.sponge_f, &m.sponge_g);
            (boxed(placed(sp_off, SP_MU, move |x: &[E]| ring_weight(&pt, x, &c))), target)
        }));
        // 16: c_out.
        let (pt, val) = (self.c_out_point.clone(), self.c_out);
        if self.mid_claim {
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
        if lay.sp_depth == 3 {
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
                let (omy, rhy) = (om.clone(), rho.clone());
                let fy = placed(y_off as u64, y_mu, move |x: &[E]| {
                    cont_shift(&rows, &rhy, &x[..SP_LOG])
                        * E::sum((0..STATE_LANES).map(|l| omy[l] * eq_bits(&x[SP_LOG..y_mu], y0 + l)))
                });
                let (omi, rhi) = (om.clone(), rho.clone());
                let fi = placed(sp_off, SP_MU, move |x: &[E]| {
                    eq_eval(&rhi, &x[..SP_LOG]) * E::sum((0..STATE_LANES).map(|l| omi[l] * eq_bits(&x[SP_LOG..SP_MU], l)))
                });
                let (m_off, m_mu, m_base) = block_m_on(&lay);
                let eq1 = eq_table(&rho);
                let mut t = vec![ZERO; 1 << m_mu];
                for x in 0..lay.rows() {
                    let (h, xp) = (x >> HALF_LOG, x & ((1 << HALF_LOG) - 1));
                    // C36: the rows from `msg_rows` on carry no stream weight (Lean `Lvm6PhBSp.cMB`)
                    if xp >= lay.msg_rows {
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
                (boxed(move |x: &[E]| fy(x) + fi(x) + fm(x) + sel * fx(x)), ZERO)
            }));
            assert_eq!(d.len(), 4);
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
