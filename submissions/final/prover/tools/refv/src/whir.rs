//! FORMAT6 §6.6: the opening, `L:whir.rs:229` `verify_whir` with the v6 items. Changes from leanVM, all FORMAT6's:
//! caps instead of roots (`CAP(i+1)` absorbed after the high part, then a bind `B`), a nonce on every group (leanVM
//! grinds only where its numerator needs it), the PoW on the top bits of lane 2, frozen per-level grinds and query
//! counts (`Shape`), and the level-0 leaf as the 46 occupied lanes. The checks themselves are leanVM's.

use crate::arith::{FoldRound, eq_eval, fold_row, induced_weight, multilinear_eval, novel_eval, poly_eval, powers};
use crate::chain::VChain;
use crate::merkle::{lanes_e, lanes0_of, open, open_compact, positions};
use crate::shape::Shape;
use crate::{Digest, E, K, Part, Reject, Res, require};
use verifier::Subspace;

/// A claim glued into the running claim at level `fold_start` (`L:whir.rs:207`).
struct Glued {
    scalar: E,
    fold_start: usize,
    weight_at: Box<dyn Fn(&[E]) -> E>,
}

/// What the walk leaves for the KAT checkpoints.
#[derive(Clone, Debug, Default)]
pub struct Trail {
    pub alphas: Vec<E>,
    pub positions: Vec<Vec<usize>>,
    pub claim_end: E,
}

/// Verify `Σ_b basis(b)·q(b) = target` against `cap0`, the committed stack `q` (`M` variables, slot bits high).
pub fn verify(ch: &mut VChain, sh: &Shape, target: E, cap0: Vec<Digest>, basis: &dyn Fn(&[E]) -> E) -> Res<Trail> {
    let n_levels = sh.levels.len();
    let mut claim = target;
    let mut alphas: Vec<E> = Vec::new();
    let mut glued: Vec<Glued> = Vec::new();
    let mut cap = cap0;
    let mut trail = Trail::default();

    for (i, l) in sh.levels.iter().enumerate() {
        ch.phase(Part::Level(i));
        // `ℓ` fold rounds: `E(4)` (`v_G, v_F, t₀, t₁`) · `G(g_fold)` → `α` · `D(1)` → `β`.
        let mut rounds = Vec::with_capacity(l.fold);
        for _ in 0..l.fold {
            let t = ch.read_e(4)?;
            let alpha = ch.ground_t(l.grind_fold, crate::chain::pb_t(sh, fs6::params::PbGroup::Fold(i)))?;
            let beta = ch.draw()?;
            let r = FoldRound { alpha, beta };
            claim = r.next_claim(claim, &t);
            alphas.push(alpha);
            rounds.push(r);
        }
        let mu = sh.stack_log - alphas.len();
        assert_eq!(mu, l.log_msg_cols as usize);
        let sub = Subspace::new(mu);
        let lanes_of = |leaf: &[u8]| if i == 0 { lanes0_of(leaf, sh.lanes, 1 << l.fold) } else { lanes_e(leaf) };

        if i + 1 == n_levels {
            // `E(final)` · [`B` for Shape B] · `G(g_q)`, `D(d−1)` → positions · `OPEN` · `tail` plain rounds `R(2, g_tail)`.
            let folded = ch.read_e(sh.final_coeffs)?;
            if sh.magic == fs6::schedule::MAGIC_B {
                ch.bind()?;
            }
            let pos = positions(ch, l, crate::chain::pb_t(sh, fs6::params::PbGroup::Query(i)))?;
            // L6 (6fb4cd8e's L3 last-lane recovery): the last lane of a compact final-level leaf is not sent; its
            // fold coefficient is 1 (`fold_row` keeps odd lanes with coefficient 1), so it is the one value that
            // makes the final check hold: `P(x) + fold(leaf with lane 15 = 0)`, then hashed with the leaf
            let recover = |p: usize, leaf: &mut Vec<u8>| -> Res<()> {
                let x = K(p as u64);
                leaf.extend_from_slice(&[0u8; 16]);
                let v0 = fold_row(lanes_e(leaf), x, &rounds);
                let last = novel_eval(&folded, &sub.at(x)) + v0;
                let n = leaf.len();
                let mut b = Vec::with_capacity(16);
                fs6::codec::put_e(&mut b, crate::fs_e(last));
                leaf[n - 16..].copy_from_slice(&b);
                Ok(())
            };
            let leaves = opened(ch, i, l, &cap, &pos, Some(&recover))?;
            for (&p, leaf) in pos.iter().zip(leaves) {
                let x = K(p as u64);
                let v = fold_row(lanes_of(&leaf), x, &rounds);
                require(v == novel_eval(&folded, &sub.at(x)), Reject::FinalQuery)?;
            }
            trail.positions.push(pos);
            ch.phase(Part::Tail);
            let mut tail = Vec::with_capacity(sh.tail_rounds);
            for _ in 0..sh.tail_rounds {
                // plain mode: `c₀, c₂` sent, `c₁ = claim + c₂` (`L:transcript.rs:221`).
                let m = ch.read_e(2)?;
                let r = ch.ground(sh.grind_tail)?;
                claim = poly_eval(&[m[0], claim + m[1], m[1]], r);
                tail.push(r);
            }
            // Each glued claim at the terminal point: the alphas drawn after it, then the tail (`L:whir.rs:281`).
            let point = [&alphas[..], &tail].concat();
            let f0 = sh.levels[0].fold;
            let coords = [&point[f0..], &point[..f0]].concat();
            let mut weight = if sh.magic == fs6::schedule::MAGIC_B && sh.lanes == 46 {
                // C34 (`Lvm6SpongeTranspose.transposeAt`): the weight on the transposed stack, region by region:
                // the top coordinates fixed to the region's bits, the exchanged coordinates swapped
                let (zero, one) = (E::new(0, 0), E::new(1, 0));
                let region = |bits: &[(usize, bool)], exchange: Option<(usize, usize)>| {
                    let mut at = coords.clone();
                    let mut factor = one;
                    for &(index, bit) in bits {
                        factor = factor * if bit { coords[index] } else { one + coords[index] };
                        at[index] = if bit { one } else { zero };
                    }
                    if let Some((low, width)) = exchange {
                        for index in low..low + width {
                            at.swap(index, index + 17 - low);
                        }
                    }
                    factor * basis(&at)
                };
                region(&[(22, false), (21, false)], Some((10, 4)))
                    + region(&[(22, false), (21, true), (20, false)], Some((10, 3)))
                    + region(&[(22, false), (21, true), (20, true), (19, false)], Some((11, 2)))
                    + region(&[(22, false), (21, true), (20, true), (19, true)], None)
                    + region(&[(22, true)], None)
            } else {
                basis(&coords)
            };
            for g in &glued {
                weight += g.scalar * (g.weight_at)(&point[g.fold_start..]);
            }
            let terminal = weight * multilinear_eval(&folded[..1 << mu], &tail);
            require(terminal == claim, Reject::Terminal)?;
            trail.alphas = alphas;
            trail.claim_end = claim;
            return Ok(trail);
        }

        // `E(ℓ)` the high part · `CAP(i+1)` · `B` · `G(g_ood[i+1])`, `D(ν−1)` → `z` · `E(1)` → `y` ·
        // `G(g_q[i])`, `D(d−1)` → positions · `D(1)` → `λ` · `OPEN(i)` (v2.2: the OOD grind is level i+1's).
        let next = &sh.levels[i + 1];
        let high = ch.read_e(l.fold)?;
        let next_cap = ch.read_cap(next.lv)?;
        ch.bind()?;
        // L11a B_OOD2 (shape B): `G(g), D(2ν − 1)` → `z`, `z'` · `E(2)` → `y, y'`
        let two = sh.magic == fs6::schedule::MAGIC_B && fs6::params::pb_ood_samples(i + 1) == 2;
        let t_ood = if two { None } else { crate::chain::pb_t(sh, fs6::params::PbGroup::Ood(i + 1)) };
        let zz = ch.group_t(next.grind_ood, t_ood, if two { 2 * mu } else { mu })?;
        let (z, z2) = (zz[..mu].to_vec(), zz[mu..].to_vec());
        let ys = ch.read_e(if two { 2 } else { 1 })?;
        let y = ys[0];
        let pos = positions(ch, l, crate::chain::pb_t(sh, fs6::params::PbGroup::Query(i)))?;
        let lambda = ch.draw()?;
        let qw = powers(lambda, pos.len());
        let mut batched = E::new(0, 0);
        let leaves = opened(ch, i, l, &cap, &pos, None)?;
        for ((&p, &w), leaf) in pos.iter().zip(&qw).zip(leaves) {
            let x = K(p as u64);
            let what = sub.at(x);
            let correction = novel_eval(&high, &what) * what[mu];
            batched += w * (fold_row(lanes_of(&leaf), x, &rounds) + correction);
        }
        // The OOD claim takes `λ`, the query batch `λ²` times its own powers of `λ` (`L:whir.rs:330`).
        claim += lambda * y;
        glued.push(Glued { scalar: lambda, fold_start: alphas.len(), weight_at: Box::new(move |x| eq_eval(&z, x)) });
        // L11a B_OOD2: the second OOD claim takes `λ²`, the query batch `λ³`
        let mut qscale = lambda * lambda;
        if two {
            claim += qscale * ys[1];
            glued.push(Glued { scalar: qscale, fold_start: alphas.len(), weight_at: Box::new(move |x| eq_eval(&z2, x)) });
            qscale = qscale * lambda;
        }
        claim += qscale * batched;
        let queries: Vec<u64> = pos.iter().map(|&p| p as u64).collect();
        glued.push(Glued {
            scalar: qscale,
            fold_start: alphas.len(),
            weight_at: Box::new(move |x| induced_weight(mu, &queries, &qw, x)),
        });
        trail.positions.push(pos);
        cap = next_cap;
    }
    unreachable!("the final level returns")
}

/// A level's openings at `pos`, raw (one opening a position) or CompactB's truncated multiproof (L6: 6fb4cd8e's
/// form: level 0's leaves without their recoverable words, the final level's without the recovered last lane).
fn opened(
    ch: &mut VChain<'_>,
    i: usize,
    l: &crate::shape::Level,
    cap: &[Digest],
    pos: &[usize],
    recover: Option<&dyn Fn(usize, &mut Vec<u8>) -> Res<()>>,
) -> Res<Vec<Vec<u8>>> {
    if ch.compact() {
        let zeros = match (i, l.leaf_bytes) { (0, 368 | 400) => fs6::params::PB_L0_OMIT, (0, 208) => 8, _ => 0 };
        let tail = if i == 0 && l.leaf_bytes == fs6::sub32_l0::L0_RAW_BYTES && !fs6::params::B_SWAP {
            fs6::params::PB_L0_OMIT
        } else if recover.is_some() {
            16
        } else {
            0
        };
        open_compact(ch, i, l, cap, pos, zeros, tail, recover)
    } else {
        pos.iter().map(|&p| open(ch, i, l, cap, p).map(|b| b.to_vec())).collect()
    }
}
