//! FORMAT6 §6.1 (the commitment and its OOD claim) and §6.5 (the ring-switch group and the `λ₀` batch of the
//! stack claims, `L:lib.rs:117` `verify_stacked_opening`).

use crate::arith::{eq_eval, powers};
use crate::chain::VChain;
use crate::shape::Shape;
use crate::{Digest, E, Part, Reject, Res, require};

/// A claim on the stack: its weight at a stack point (row variables low, slot variables high) and its value.
pub type StackClaim<'a> = (Box<dyn Fn(&[E]) -> E + 'a>, E);

pub struct Commit {
    pub cap0: Vec<Digest>,
    pub z0: Vec<E>,
    pub y0: E,
}

/// §6.1: `CAP(0)` · `B` · `G(g_ood[0])`, `D(M−1)` → `z₀ ∈ E^M` · `E(1)` → `y₀`. Claim 0: `q̃(z₀) = y₀`.
pub fn commit(ch: &mut VChain, sh: &Shape) -> Res<Commit> {
    ch.phase(Part::Commit);
    let l0 = &sh.levels[0];
    let cap0 = ch.read_cap(l0.lv)?;
    ch.bind()?;
    let z0 = ch.group(l0.grind_ood, sh.stack_log)?;
    let y0 = ch.read_e(1)?[0];
    Ok(Commit { cap0, z0, y0 })
}

impl Commit {
    /// Claim 0, the OOD claim: weight `eq(z₀, ·)`.
    pub fn claim(&self) -> StackClaim<'static> {
        let z = self.z0.clone();
        (Box::new(move |x| eq_eval(&z, x)), self.y0)
    }
}

/// The two ring-switch maps (`f₀ … f₇`, `g₀ … g₇` each) and `λ₀`.
pub struct Maps {
    pub tree_f: Vec<E>,
    pub tree_g: Vec<E>,
    pub sponge_f: Vec<E>,
    pub sponge_g: Vec<E>,
    pub lambda0: E,
}

/// §6.5: `B`, then the group `G(g_batch)`, `D(32)`: tree map (the ground draw is `f₀`), sponge map, then `λ₀`.
pub fn maps(ch: &mut VChain, sh: &Shape) -> Res<Maps> {
    ch.phase(Part::Batch);
    ch.bind()?;
    let v = ch.group(sh.grind_batch, 33)?;
    Ok(Maps {
        tree_f: v[0..8].to_vec(),
        tree_g: v[8..16].to_vec(),
        sponge_f: v[16..24].to_vec(),
        sponge_g: v[24..32].to_vec(),
        lambda0: v[32],
    })
}

/// FORMAT6 v2.2 §6.5 placement: a claim on a block of `2^μ` words at stack offset `off·2^μ` has weight
/// `eq(bits(off), x[μ..M])·W(x[..μ])`, the bits of `off` low first (`L:lib.rs` walk step 7, `Placement::eq_above`).
/// The tree block is the whole stack (`μ = M`, no selector); `SP` is `μ = 19`, `off = 35` (claims 15, 16).
pub fn placed<'a>(off: u64, mu: usize, w: impl Fn(&[E]) -> E + 'a) -> impl Fn(&[E]) -> E + 'a {
    move |x: &[E]| {
        let sel = x[mu..].iter().enumerate().fold(E::new(1, 0), |acc, (k, &xi)| {
            acc * if off >> k & 1 == 1 { xi } else { E::new(1, 0) + xi }
        });
        sel * w(&x[..mu])
    }
}

/// The batch: claim `k` has coefficient `λ₀^k`; the target and the basis WHIR evaluates at its terminal point.
/// Rejects more than `J₀` claims.
pub fn batch<'a>(sh: &Shape, lambda0: E, claims: Vec<StackClaim<'a>>) -> Res<(E, Box<dyn Fn(&[E]) -> E + 'a>)> {
    let scales = powers(lambda0, claims.len());
    batch_with_scales(sh, scales, claims)
}

/// Select the transcript coefficients from the verified shape, before building
/// either the target or its evaluation function. Keep the public power-batch
/// helper for callers constructing the original protocol.
pub fn batch_mapped<'a>(sh: &Shape, maps: &Maps, claims: Vec<StackClaim<'a>>) -> Res<(E, Box<dyn Fn(&[E]) -> E + 'a>)> {
    if fs6::params::B_COMPACT_NONCES && sh.magic == fs6::schedule::MAGIC_B && *sh == crate::shape::pb() {
        require(claims.len() == 9, Reject::StackedClaims)?;
        let z = maps.lambda0;
        let q = E::new(verifier::K(z.c0).square().0, verifier::K(z.c1).square().0);
        let mut scales = vec![E::new(1, 0); 9];
        for (triple, &outer) in scales[2..8].chunks_exact_mut(3).zip(&maps.tree_f) {
            triple.copy_from_slice(&[outer, outer*z, outer*q]);
        }
        batch_with_scales(sh, scales, claims)
    } else {
        batch(sh, maps.lambda0, claims)
    }
}

fn batch_with_scales<'a>(sh: &Shape, scales: Vec<E>, claims: Vec<StackClaim<'a>>) -> Res<(E, Box<dyn Fn(&[E]) -> E + 'a>)> {
    // m2a (dev, the claim-count negative control): `REFV_J0` lowers the bound this run checks
    let j0 = std::env::var("REFV_J0").ok().map_or(sh.j0, |v| v.parse().expect("REFV_J0"));
    require(claims.len() <= j0, Reject::StackedClaims)?;
    let target = claims.iter().zip(&scales).fold(E::new(0, 0), |acc, ((_, v), &s)| acc + s * *v);
    let basis = move |x: &[E]| claims.iter().zip(&scales).fold(E::new(0, 0), |acc, ((w, _), &s)| acc + s * w(x));
    Ok((target, Box::new(basis)))
}

#[cfg(test)]
mod terminal_combiner_tests {
    use super::*;

    fn test_claims(n: usize) -> Vec<StackClaim<'static>> {
        (0..n).map(|i| {
            let value = E::new(1 << i, 0);
            let weight: Box<dyn Fn(&[E]) -> E> = Box::new(move |_| E::new(0, 1 << i));
            (weight,value)
        }).collect()
    }

    #[test]
    fn terminal_target_basis_and_count() {
        if !fs6::params::B_COMPACT_NONCES { return; }
        let f: Vec<_> = (0..8).map(|i| E::new(i+2,i+10)).collect();
        let maps = Maps {tree_f:f.clone(),tree_g:vec![],sponge_f:vec![],sponge_g:vec![],lambda0:E::new(12,3)};
        let sh=crate::shape::pb();
        let (target,basis)=batch_mapped(&sh,&maps,test_claims(9)).unwrap();
        let mut expected=E::new(259,0);
        let [a,b]=[verifier::K(12),verifier::K(3)];
        let q=E::new((a*a).0,(b*b).0);
        for (i,g) in [f[0],f[0]*maps.lambda0,f[0]*q,f[1],f[1]*maps.lambda0,f[1]*q].iter().enumerate() {
            expected += *g * E::new(1 << (i+2),0);
        }
        assert_eq!(target,expected);
        assert_eq!(basis(&[]),expected * E::new(0,1));
        assert!(batch_mapped(&sh,&maps,test_claims(8)).is_err());
        assert!(batch_mapped(&sh,&maps,test_claims(10)).is_err());
        let interior=crate::shape::p17();
        let (actual, _)=batch_mapped(&interior,&maps,test_claims(9)).unwrap();
        let (ordinary, _)=batch(&interior,maps.lambda0,test_claims(9)).unwrap();
        assert_eq!(actual,ordinary);
    }
}
