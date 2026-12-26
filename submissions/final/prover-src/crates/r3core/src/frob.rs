//! RF6 (Lean `Lvm6FrobK`): shape B's logarithmic Frobenius switch, on the prover side.
//!
//! A *bit claim* on a block of the stack is `Σ_z ω_z·Σ_n eq(point, n)·bit_z(q(n)) = value`, with `ω ∈ E^64` and
//! `bit_z` the polynomial-basis coordinate of a `K` word. With the trace-dual basis `τ` of `K`'s polynomial basis
//! (`bit_z(a) = Tr_{K/F₂}(τ_z·a) = Σ_{k<64} φ^k(τ_z·a)`, `φ(v) = v²`) it is a bundle of 64 conjugate stack
//! functionals (`ψ = φ⁻¹`):
//!
//! ```text
//! Σ_{k<64} ψ^k(⟨C_k, q⟩) = value,    C_k = υ_k·eq(φ^k(point), ·),    υ_k = Σ_z τ_z·φ^k(ω_z)
//! ```
//!
//! Two bundles merge under a challenge `μ` (`C_k := C¹_k + φ^k(μ)·C²_k`, `c := c¹ + μ·c²`), and a bundle of size
//! `2h` halves under `(R, λ)`: the prover sends `R = Σ_{k<h} ψ^k(⟨C_{k+h}, q⟩)`, then
//! `C'_k := C_k + φ^k(λ)·C_{k+h}` and `c' := (c + ψ^h(R)) + λ·R`. Six halvings leave one stack claim
//! `(Σ_k cf_k·C_k, c_fin)`: a ring-type weight with explicit coefficients ([`crate::claim::Weight::RingCoef`]).
//!
//! Shape B merges the sponge core's input claim (after its eight slot rounds) with the typed phase's plane claim,
//! so neither sends bit slices and no ring map is drawn ([`bus`], `fs6::schedule::frob_bus_b`).

use std::sync::OnceLock;

use primitives::field::{F64, F128};
use primitives::transcript::ProverState;

use crate::claim::PClaim;

/// The halvings of a 64-conjugate bundle.
pub const ROUNDS: usize = fs6::params::FROB_ROUNDS;
const _: () = assert!(1 << ROUNDS == 64);

/// `φ^n(v) = v^(2^n)` (`φ^128 = id` on `E`; `φ^64` is the conjugation over `K`).
pub fn phi_pow(v: F128, n: usize) -> F128 {
    let n = n % 128;
    let (v, n) = if n >= 64 { (v.frobenius(), n - 64) } else { (v, n) };
    (0..n).fold(v, |v, _| v.square())
}

/// `ψ^n(v)`, `ψ = φ⁻¹ = φ^127`.
pub fn psi_pow(v: F128, n: usize) -> F128 {
    phi_pow(v, (128 - n % 128) % 128)
}

/// `Tr_{K/F₂}(a) = Σ_{k<64} a^(2^k)`, by definition.
pub fn trace64(a: F64) -> bool {
    let (mut acc, mut p) = (F64::ZERO, a);
    for _ in 0..64 {
        acc += p;
        p = p.square();
    }
    assert!(acc.0 <= 1, "a trace is in F₂");
    acc.0 == 1
}

/// The trace-dual basis of `K`'s polynomial basis: `Tr(τ_z·x^z') = [z = z']` (Lean `Lvm6FrobK.tau64`). Found by
/// inverting the Gram matrix `G[i][j] = Tr(x^(i+j))` over `F₂`; the unit test checks all `64 × 64` traces by
/// definition.
pub fn tau64() -> &'static [F64; 64] {
    static TAU: OnceLock<[F64; 64]> = OnceLock::new();
    TAU.get_or_init(|| {
        // `Tr` is `F₂`-linear: `Tr(a) = parity(a & mask)`, `mask` bit `i` = `Tr(x^i)`
        let mask = (0..64).fold(0u64, |m, i| m | (u64::from(trace64(F64(1 << i))) << i));
        let tr = |a: F64| (a.0 & mask).count_ones() & 1 == 1;
        // row `i` of `[G | I]`: bit `j` of `g[i]` is `Tr(x^i·x^j)`
        let mut g = [0u64; 64];
        let mut inv = [0u64; 64];
        for i in 0..64 {
            for j in 0..64 {
                g[i] |= u64::from(tr(F64(1 << i) * F64(1 << j))) << j;
            }
            inv[i] = 1 << i;
        }
        for c in 0..64 {
            let p = (c..64).find(|&r| g[r] >> c & 1 == 1).expect("the trace form is nondegenerate");
            g.swap(c, p);
            inv.swap(c, p);
            for r in 0..64 {
                if r != c && g[r] >> c & 1 == 1 {
                    g[r] ^= g[c];
                    inv[r] ^= inv[c];
                }
            }
        }
        // `inv = G⁻¹` (symmetric): `τ_z = Σ_j inv[z][j]·x^j`
        std::array::from_fn(|z| F64(inv[z]))
    })
}

/// `υ_k = Σ_z τ_z·φ^k(ω_z)`, `k < 64`: the conjugate coefficients of bit weights `ω` (`ω.len() == 64`).
pub fn upsilon(omega: &[F128]) -> [F128; 64] {
    assert_eq!(omega.len(), 64);
    let tau = tau64();
    let mut cur = omega.to_vec();
    std::array::from_fn(|_| {
        let u = cur.iter().zip(tau).fold(F128::ZERO, |a, (&w, &t)| a + w.mul_base(t));
        cur.iter_mut().for_each(|w| *w = w.square());
        u
    })
}

/// `Σ_z x^z·φ^k(s_z)`, `k < 64`: for the 64 bit slices `s_z = Σ_n eq(point, n)·bit_z(q(n))` of a block these are
/// `Σ_n eq(φ^k(point), n)·q(n)`, the block's words against the conjugate points.
pub fn conj_words(slices: &[F128]) -> [F128; 64] {
    assert_eq!(slices.len(), 64);
    let mut cur = slices.to_vec();
    std::array::from_fn(|_| {
        let u = cur.iter().enumerate().fold(F128::ZERO, |a, (z, &s)| a + s.mul_base(F64(1 << z)));
        cur.iter_mut().for_each(|s| *s = s.square());
        u
    })
}

/// `Σ_{k<h} ψ^k(a_k)` (Horner in `ψ`).
pub fn psi_sum(a: &[F128]) -> F128 {
    a.iter().rev().fold(F128::ZERO, |acc, &x| psi_pow(acc, 1) + x)
}

/// `cf_k`, `k < 64`: the coefficient of `C_k` in the claim six halvings with `λ_1 … λ_6` leave:
/// `Π_i (if bit (6 − i) of k then φ^(k mod 2^(6−i))(λ_i) else 1)`.
pub fn fold_coefficients(lams: &[F128; ROUNDS]) -> [F128; 64] {
    let mut cf = [F128::ONE; 64];
    for (i, &lam) in lams.iter().enumerate() {
        let h = 32usize >> i;
        let mut p = lam;
        for r in 0..h {
            // every index with bit `h` set and residue `r` mod `h`
            for j in (0..64).filter(|j| j & h != 0 && j % h == r) {
                cf[j] *= p;
            }
            p = p.square();
        }
    }
    cf
}

/// The value six halvings leave, as the verifier computes it: `c ← (c + ψ^h(R_i)) + λ_i·R_i`, `h = 32, 16, …, 1`.
pub fn fold_value(c0: F128, rs: &[F128; ROUNDS], lams: &[F128; ROUNDS]) -> F128 {
    (0..ROUNDS).fold(c0, |c, i| (c + psi_pow(rs[i], 32 >> i)) + lams[i] * rs[i])
}

/// A bit claim with the prover's slices: `Σ_z omega_z·slices_z = value`, `slices_z = Σ_n eq(point, n)·bit_z(q(n))`
/// on the block `[off·2^μ, (off + 1)·2^μ)`, `μ = |point|`; `dup`: stated on the logical stack (D2).
pub struct BitClaim {
    pub off: usize,
    pub point: Vec<F128>,
    /// `ω_z`, 64 weights.
    pub omega: Vec<F128>,
    pub value: F128,
    /// The prover's 64 bit slices of the block at `point`.
    pub slices: Vec<F128>,
    pub dup: bool,
}

impl BitClaim {
    /// The prover's `⟨C_k, q⟩ = υ_k·Σ_z x^z·φ^k(s_z)`, `k < 64`, and `υ`.
    pub fn conj_values(&self) -> ([F128; 64], [F128; 64]) {
        let ups = upsilon(&self.omega);
        let words = conj_words(&self.slices);
        (std::array::from_fn(|k| ups[k] * words[k]), ups)
    }
}

/// `noslot` (Lean `Lvm6.SlotClaim`, `Lvm6FrobSlot.slotB`): the sponge core's input end as the GKR head leaves it,
/// with no slot rounds. Bit `z` of sub-slot `o = 25m + l < 200` of the block (rows `x < 2^13`, address
/// `x + 2^13·o`) is weighted by `ω(o, z) = eq(rs, m)·w[64l + z]`, the rows by `eq(a, x)`:
/// `Σ_{o, z} ω(o, z)·S(o, z) = value`, `S(o, z) = Σ_x eq(a, x)·bit_z(q(x + 2^13·o))`. Its bundle is
/// `C_k = Σ_{o<200} υ_k(o)·eq(φ^k(a) ‖ bits(o), ·)`, `υ_k(o) = Σ_z τ_z·φ^k(ω(o, z)) = φ^k(eq(rs, m))·υ_k(w_l)`.
pub struct SlotClaim {
    /// The instance point (13 coordinates).
    pub a: Vec<F128>,
    /// The segment point (3 coordinates).
    pub rs: Vec<F128>,
    /// The 1,600 position weights (lane `l`, bit `z` at `64·l + z`).
    pub w: Vec<F128>,
    pub value: F128,
    /// The prover's `S(o, z)` at `64·o + z` (`o < 256`).
    pub table: Vec<F128>,
    /// Stated on the logical stack (D2).
    pub dup: bool,
}

/// The sub-slots of a slot claim.
pub const SLOTS: usize = 150;

impl SlotClaim {
    /// `υ_k(o)`, `o < 200`: `φ^k(eq(rs, m))·υ_k(w_l)` (`o = 25m + l`).
    pub fn slot_ups(&self) -> Vec<[F128; 64]> {
        assert_eq!((self.a.len(), self.rs.len(), self.w.len()), (13, 3, 1600));
        let lanes: Vec<[F128; 64]> = parallel::map_collect(25, |l| upsilon(&self.w[64 * l..64 * l + 64]));
        let mut seg = primitives::multilinear::eq_table(&self.rs);
        let (extra4, extra5) = (seg[6], seg[7]);
        seg[4] += extra4; seg[5] += extra5;
        let seg_pows: Vec<[F128; 64]> = seg
            .iter()
            .map(|&e| {
                let mut p = e;
                std::array::from_fn(|_| {
                    let v = p;
                    p = p.square();
                    v
                })
            })
            .collect();
        (0..SLOTS).map(|o| std::array::from_fn(|k| seg_pows[o / 25][k] * lanes[o % 25][k])).collect()
    }

    /// The prover's `⟨C_k, q⟩ = Σ_l υ_k(w_l)·Σ_z x^z·φ^k(S'(l, z))`, `S'(l, z) = Σ_m eq(rs, m)·S(25m + l, z)`, and
    /// `υ_k(o)`.
    pub fn conj_values(&self) -> ([F128; 64], Vec<[F128; 64]>) {
        let ups = self.slot_ups();
        let mut seg = primitives::multilinear::eq_table(&self.rs);
        let (extra4, extra5) = (seg[6], seg[7]);
        seg[4] += extra4; seg[5] += extra5;
        let parts: Vec<[F128; 64]> = parallel::map_collect(25, |l| {
            let s: Vec<F128> = (0..64)
                .map(|z| (0..6).fold(F128::ZERO, |acc, m| acc + seg[m] * self.table[64 * (25 * m + l) + z]))
                .collect();
            let words = conj_words(&s);
            let u = upsilon(&self.w[64 * l..64 * l + 64]);
            std::array::from_fn(|k| u[k] * words[k])
        });
        let t = std::array::from_fn(|k| parts.iter().fold(F128::ZERO, |acc, p| acc + p[k]));
        (t, ups)
    }
}

/// What [`bus`] leaves.
pub struct BusOut {
    pub mu: F128,
    /// `R_1 … R_6` (as sent) and `λ_1 … λ_6`.
    pub rs: [F128; ROUNDS],
    pub lams: [F128; ROUNDS],
    /// The merged bundle's value `v_sp + μ·v_W` and its 64 conjugate values `⟨C_k, q⟩` before the halvings.
    pub c0: F128,
    pub t0: [F128; 64],
    /// `υ_k(o)` of the slot claim (`noslot`), `φ^k(μ)·ϑ_k` of the plane claim.
    pub ups: Vec<[F128; 64]>,
    pub the: [F128; 64],
    pub cf: [F128; 64],
    /// The final claim's value.
    pub c_fin: F128,
    /// The final stack claim in two parts (the second joined to the first): the first bit claim's block with
    /// coefficients `cf_k·υ_k` and the value, the second's with `cf_k·φ^k(μ)·ϑ_k`.
    pub claims: [PClaim; 2],
}

/// Shape B's Frobenius bus (`fs6::schedule::frob_bus_b`): `G(1)` (`μ`), then six `E(1), G(1)` (`R_i`, `λ_i`). `a` is the
/// sponge core's input claim, `b` the plane claim. Dev: `LVM6_B_TAMPER=frobR<i>` adds 1 to the sent `R_i` (the claim
/// must then fail natively).
pub fn bus(ps: &mut ProverState, a: &SlotClaim, b: &BitClaim) -> BusOut {
    let (ta, ups) = a.conj_values();
    reduce_bus(ps, &a.a, a.value, ta, ups, a.dup, b)
}

fn reduce_bus(
    ps: &mut ProverState, rows: &[F128], value: F128, ta: [F128; 64],
    ups: Vec<[F128; 64]>, dup: bool, b: &BitClaim,
) -> BusOut {
    assert!(fs6::params::B_FROB6);
    ps.grind(1);
    let mu = ps.sample();
    let (tb, the) = b.conj_values();
    let mut mk = mu;
    let mut t = [F128::ZERO; 64];
    let mut the_mu = [F128::ZERO; 64];
    for k in 0..64 {
        t[k] = ta[k] + mk * tb[k];
        the_mu[k] = mk * the[k];
        mk = mk.square();
    }
    let t0 = t;
    let c0 = value + mu * b.value;
    let tamper: Option<usize> = std::env::var("LVM6_B_TAMPER").ok().and_then(|v| v.strip_prefix("frobR").and_then(|i| i.parse().ok()));
    let (mut rs, mut lams) = ([F128::ZERO; ROUNDS], [F128::ZERO; ROUNDS]);
    let mut h = 32;
    for i in 0..ROUNDS {
        let mut r = psi_sum(&t[h..2 * h]);
        if tamper == Some(i + 1) {
            r += F128::ONE;
        }
        ps.add_scalar(r);
        ps.grind(1);
        let lam = ps.sample();
        let mut lk = lam;
        for k in 0..h {
            t[k] = t[k] + lk * t[k + h];
            lk = lk.square();
        }
        (rs[i], lams[i]) = (r, lam);
        h /= 2;
    }
    let cf = fold_coefficients(&lams);
    let c_fin = fold_value(c0, &rs, &lams);
    let coefs: Vec<[F128; 64]> = ups.iter().map(|u| std::array::from_fn(|k| cf[k] * u[k])).collect();
    let coef_b: [F128; 64] = std::array::from_fn(|k| cf[k] * the_mu[k]);
    let mut first = PClaim::slot_ring("2 frob bundle", 0, rows.to_vec(), coefs, c_fin);
    if dup {
        first = first.on_dup();
    }
    assert!(!b.dup, "the second part of the bundle is on the committed stack");
    let second = PClaim::ring_coef("2 frob bundle (planes)", b.off, b.point.clone(), coef_b, F128::ZERO).join();
    BusOut { mu, rs, lams, c0, t0, ups, the: the_mu, cf, c_fin, claims: [first, second] }
}

/// The comparison ends on 100 checkpoint lanes and 25 virtual output lanes.
/// Each middle checkpoint receives weights from its two adjacent segments.
pub struct FourEndpoints<'a> {
    pub point: &'a [F128],
    pub forward: &'a [F128],
    pub backward: &'a [F128],
    pub slices: &'a [F128],
    pub value: F128,
}

pub fn four_bus(ps: &mut ProverState, ends: &FourEndpoints<'_>, plane: &BitClaim) -> (BusOut, PClaim) {
    assert_eq!((ends.point.len(), ends.forward.len(), ends.backward.len()), (16, 1600, 1600));
    assert!(ends.slices.len() >= 125 * 64);
    let rows = &ends.point[..13];
    let segments = primitives::multilinear::eq_table(&ends.point[13..15]);
    let slots = parallel::map_collect(125, |slot| {
        let start = 64 * (slot % 25);
        let segment = slot / 25;
        let weights: [F128; 64] = std::array::from_fn(|z| {
            let from_start = if segment < 4 { segments[segment] * ends.forward[start+z] } else { F128::ZERO };
            let from_end = if segment > 0 { segments[segment-1] * ends.backward[start+z] } else { F128::ZERO };
            from_start + from_end
        });
        let ups = upsilon(&weights);
        let words = conj_words(&ends.slices[64*slot..64*(slot+1)]);
        (ups, words)
    });
    let ta = std::array::from_fn(|k| slots.iter().map(|(u, w)| u[k] * w[k]).sum());
    let ups = slots[..100].iter().map(|(u, _)| *u).collect();
    let bus = reduce_bus(ps, rows, ends.value, ta, ups, true, plane);
    let coefs = slots[100..].iter().map(|(u, _)| std::array::from_fn(|k| u[k] * bus.cf[k])).collect();
    let output = output_claim(rows, coefs);
    (bus, output)
}

/// Scatter the virtual Y contribution to the cells read by yOfB. Compute the
/// row coefficients once. All subsequent batch scales act on the same weights.
fn output_claim(rows: &[F128], coefs: Vec<[F128; 64]>) -> PClaim {
    use crate::layout::{HALF_LOG, MSG_LANES, b};
    use crate::claim::{phi_by_tables, phi_tables};
    let eq = primitives::multilinear::eq_table(rows);
    let weights = parallel::map_collect(coefs.len(), |lane| {
        let table = phi_tables(&coefs[lane]);
        eq.iter().map(|&e| phi_by_tables(&table, e)).collect::<Vec<_>>()
    });
    let mut support = Vec::new();
    let half = 1 << HALF_LOG;
    for child in 0..2 {
        let base = child * half;
        support.push((b::SP.m_idx(child, 1, 0), b::Y_VIRT * MSG_LANES));
        for lane in 0..25 {
            support.push((b::SP.sp_idx(base+1, lane), b::Y_VIRT));
            support.push((b::SP.y_idx(base+b::Y_VIRT, lane), half-b::Y_VIRT));
        }
    }
    PClaim::dense_on("four-checkpoint output", 0, 21, F128::ZERO, support, move |scale, dest| {
        for (lane, w) in weights.iter().enumerate() {
            for child in 0..2 {
                let base = child * half;
                for x in 0..b::Y_VIRT {
                    let v = scale * w[base+x];
                    dest[b::SP.sp_idx(base+x+1, lane)] += v;
                    if lane < MSG_LANES {
                        dest[b::SP.m_idx(child, x+1, lane)] += v;
                    }
                }
                for x in b::Y_VIRT..half {
                    dest[b::SP.y_idx(base+x, lane)] += scale * w[base+x];
                }
            }
        }
    }).on_dup().join()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rnd(s: &mut u64) -> u64 {
        *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *s ^ (*s >> 29)
    }

    /// `Tr(τ_z·x^z') = δ` for all 64 × 64 pairs, the trace by definition (64 squarings).
    #[test]
    fn tau64_is_the_trace_dual_basis() {
        let tau = tau64();
        for z in 0..64 {
            for y in 0..64 {
                assert_eq!(trace64(tau[z] * F64(1 << y)), z == y, "Tr(τ_{z}·x^{y})");
            }
        }
        // `bit_z(a) = Tr(τ_z·a)` on random words
        let mut s = 7;
        for _ in 0..200 {
            let a = F64(rnd(&mut s));
            for z in 0..64 {
                assert_eq!(trace64(tau[z] * a), a.0 >> z & 1 == 1);
            }
        }
        if std::env::var_os("LVM6_PRINT_TAU").is_some() {
            for (z, t) in tau.iter().enumerate() {
                println!("tau64[{z}] = 0x{:016x}", t.0);
            }
        }
    }

    #[test]
    fn frobenius_powers() {
        let mut s = 11;
        let v = F128::new(rnd(&mut s), rnd(&mut s));
        assert_eq!(phi_pow(v, 128), v);
        assert_eq!(phi_pow(v, 64), v.frobenius());
        assert_eq!((0..64).fold(v, |v, _| v.square()), v.frobenius());
        for n in [0, 1, 5, 32, 63, 64, 77, 127] {
            assert_eq!(psi_pow(phi_pow(v, n), n), v);
            assert_eq!(phi_pow(psi_pow(v, n), n), v);
        }
    }

    /// The bundle identity and the halvings on a small random block (by definition, no transcript): 64 conjugate
    /// functionals of two bit claims merged by `μ`, six halvings with random `λ`, the final claim against the block.
    #[test]
    fn bundle_identity_and_halvings() {
        let mut s = 99;
        let (mu_a, mu_b) = (5usize, 3usize);
        let qa: Vec<F64> = (0..1 << mu_a).map(|_| F64(rnd(&mut s))).collect();
        let qb: Vec<F64> = (0..1 << mu_b).map(|_| F64(rnd(&mut s))).collect();
        let e = |s: &mut u64| F128::new(rnd(s), rnd(s));
        let mk = |q: &[F64], mu: usize, s: &mut u64| -> BitClaim {
            let point: Vec<F128> = (0..mu).map(|_| e(s)).collect();
            let omega: Vec<F128> = (0..64).map(|_| e(s)).collect();
            let eq = primitives::multilinear::eq_table(&point);
            let slices: Vec<F128> = (0..64)
                .map(|z| eq.iter().zip(q).fold(F128::ZERO, |a, (&w, x)| if x.0 >> z & 1 == 1 { a + w } else { a }))
                .collect();
            let value = omega.iter().zip(&slices).fold(F128::ZERO, |a, (&w, &x)| a + w * x);
            BitClaim { off: 0, point, omega, value, slices, dup: false }
        };
        let (a, b) = (mk(&qa, mu_a, &mut s), mk(&qb, mu_b, &mut s));
        // `⟨C_k, q⟩` by definition: `υ_k·Σ_n eq(φ^k(point), n)·q(n)`
        let by_def = |c: &BitClaim, q: &[F64]| -> [F128; 64] {
            let ups = upsilon(&c.omega);
            std::array::from_fn(|k| {
                let pk: Vec<F128> = c.point.iter().map(|&x| phi_pow(x, k)).collect();
                let eq = primitives::multilinear::eq_table(&pk);
                ups[k] * eq.iter().zip(q).fold(F128::ZERO, |a, (&w, &x)| a + w.mul_base(x))
            })
        };
        let (ta, tb) = (by_def(&a, &qa), by_def(&b, &qb));
        assert_eq!(ta, a.conj_values().0);
        assert_eq!(tb, b.conj_values().0);
        // the identity `Σ_k ψ^k(⟨C_k, q⟩) = value`
        assert_eq!(psi_sum(&ta), a.value);
        assert_eq!(psi_sum(&tb), b.value);
        // merge and halve
        let mu = e(&mut s);
        let mut t: [F128; 64] = std::array::from_fn(|k| ta[k] + phi_pow(mu, k) * tb[k]);
        let t0 = t;
        let c0 = a.value + mu * b.value;
        assert_eq!(psi_sum(&t), c0);
        let (mut rs, mut lams) = ([F128::ZERO; ROUNDS], [F128::ZERO; ROUNDS]);
        let (mut h, mut c) = (32, c0);
        for i in 0..ROUNDS {
            let r = psi_sum(&t[h..2 * h]);
            let lam = e(&mut s);
            for k in 0..h {
                t[k] = t[k] + phi_pow(lam, k) * t[k + h];
            }
            c = (c + psi_pow(r, h)) + lam * r;
            assert_eq!(psi_sum(&t[..h]), c, "round {i}: the halved bundle holds");
            (rs[i], lams[i]) = (r, lam);
            h /= 2;
        }
        assert_eq!(c, fold_value(c0, &rs, &lams));
        let cf = fold_coefficients(&lams);
        let fin = (0..64).fold(F128::ZERO, |acc, k| acc + cf[k] * t0[k]);
        assert_eq!(fin, c, "Σ_k cf_k·⟨C_k, q⟩ is the final value");
        // a wrong `R` moves the value and not the weight
        let mut bad = rs;
        bad[2] += F128::ONE;
        assert_ne!(fold_value(c0, &bad, &lams), fin);
    }
}
