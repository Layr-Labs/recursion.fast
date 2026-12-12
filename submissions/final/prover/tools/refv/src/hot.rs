//! C12 (`fs6::params::B_HOTWIRE`): the Hotwire lookup's row side on the verifier's side (dev, `r3mb::hot`'s
//! protocol): after §6.4a, in the mini-bus's place.
//! - `α₀ … α₃` (`G(1), D(3)`), fresh after the index side (in char 2 a one-hot error and a lookup error drawn
//!   under the same coefficients could cancel);
//! - 12 eq-factored rounds (`R(4, 3)`): read `h₁ … h₄`, derive `h₀ = claim + τ_k·(h₁ + … + h₄)`
//!   (`(1 + τ_k)·h(0) + τ_k·h(1) = claim`), the next claim `h(r_k)`;
//! - the 32 chunk bit-slices `s_b = Σ_u eq(r_u, u)·bit_b(σ(u))`; the check
//!   `claim = Π_i ẽ_i(r_i) + Σ_i α_i·ẽ_i(r_i)·ẽ_i(1 + r_i)`, `ẽ_i(X) = Σ_v eq(X, v)·s_{8i+v}` (the mirror identity
//!   `ẽ(X)·ẽ(1 + X) = π_w(X)` holds as polynomials iff the chunk is one-hot, in characteristic 2);
//! - the slices (and 32 zero ones) ring-switched with §6.5's tree map: one stack claim on the pointer column.

use crate::arith::{eq_eval, poly_eval, ring_coefficients, ring_target, ring_weight};
use crate::chain::VChain;
use crate::stack::{Maps, placed};
use crate::typed::HotV;
use crate::vs::Deferred;
use crate::{E, Reject};
use fs6::params::{G_HOT_ALPHA, G_HOT_ROW, HOT_BITS, HOT_CHUNK, HOT_D, HOT_M};

/// Which check of the row side rejected (refv's `Reject::Hot`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HotCheck {
    /// The row side's final claim is not the slices' chunk product plus the mirror terms.
    Rows,
}

const ZERO: E = E::new(0, 0);
const ONE: E = E::new(1, 0);

/// `eq(X, v)` over the chunk's `HOT_CHUNK` bits.
fn eq_v(x: &[E], v: usize) -> E {
    x.iter().enumerate().fold(ONE, |a, (h, &xh)| a * if v >> h & 1 == 1 { xh } else { ONE + xh })
}

/// The row side on the chain; returns the pointer column's ring claim.
pub fn verify_rows(ch: &mut VChain, h: &HotV) -> Result<Deferred, Reject> {
    let alpha = ch.group(G_HOT_ALPHA, HOT_D)?;
    let ri: Vec<&[E]> = (0..HOT_D).map(|i| &h.r_j[HOT_CHUNK * i..HOT_CHUNK * (i + 1)]).collect();
    let mirror = |r: &[E]| r.iter().fold(ONE, |a, &x| a * x * (ONE + x));
    let mut claim = h.access + E::sum((0..HOT_D).map(|i| alpha[i] * mirror(ri[i])));
    let mut r_u = Vec::with_capacity(HOT_M);
    for k in 0..HOT_M {
        let m = ch.read_e(HOT_D)?;
        let h0 = claim + h.tau[k] * E::sum(m.iter().copied());
        let r = ch.ground(G_HOT_ROW)?;
        let coeffs: Vec<E> = std::iter::once(h0).chain(m).collect();
        claim = poly_eval(&coeffs, r);
        r_u.push(r);
    }
    let sent = ch.read_e(HOT_BITS - HOT_D)?;
    let mut s = Vec::with_capacity(64);
    for chunk in sent.chunks_exact((1 << HOT_CHUNK) - 1) {
        s.extend_from_slice(chunk);
        s.push(ONE + E::sum(chunk.iter().copied()));
    }
    let chunk_at = |i: usize, x: &[E]| E::sum((0..1 << HOT_CHUNK).map(|v| eq_v(x, v) * s[(i << HOT_CHUNK) + v]));
    let mut fin = ONE;
    let mut mir = ZERO;
    for i in 0..HOT_D {
        let flip: Vec<E> = ri[i].iter().map(|&x| ONE + x).collect();
        let (e, f) = (chunk_at(i, ri[i]), chunk_at(i, &flip));
        fin *= e;
        mir += alpha[i] * e * f;
    }
    if claim != fin + mir {
        return Err(Reject::Hot(HotCheck::Rows));
    }
    let mut slices = s;
    slices.resize(64, ZERO);
    let off = (r3core::layout::b::PTR_BASE >> HOT_M) as u64;
    debug_assert_eq!(eq_eval(&[ZERO], &[ZERO]), ONE);
    Ok(Box::new(move |m: &Maps| {
        let c = ring_coefficients(&m.tree_f, &m.tree_g);
        let target = ring_target(&slices, &m.tree_f, &m.tree_g);
        let w: Box<dyn Fn(&[E]) -> E> = Box::new(placed(off, HOT_M, move |x: &[E]| ring_weight(&r_u, x, &c)));
        (w, target)
    }))
}
