//! lvm6 (WP R5, PATCHES.md): [`super::initial_basis`] for FORMAT6 §6.5's claim list. leanVM's opening batches point
//! claims and ring claims on ONE `q_keccak` slice under one map; lvm6's list has ring claims on several slices
//! under their own maps (tree, sponge) and weights that are not one `eq` tensor (FORMAT6 §6.3's link claims, the
//! typed region claims, the mini-bus claims). Both fit [`super::Terms`] unchanged:
//!
//! - a ring claim keeps leanVM's `Ring` term, at its own offset, with its own 128 coordinate weights;
//! - a weight on one lane that is `low(x_lo)·gamma(h)` (any `low` over a block's `2^low_vars` words, any `gamma`
//!   over the lane's blocks) is a claim of its own pattern: `L(l)` = the lane's indicator, `pi` = `low`.
//!
//! Nothing else differs from [`super::initial_basis`]; the terms then run leanVM's `LaneRounds` as they are.

use primitives::field::{F64, F128};

use super::{DEGREE_E, LOW_VARS, Low, Pattern, Ring, Terms, equal_blocks, extend_table, point_factors, table};
use crate::ring_switch::{RingWeight, coordinate_basis};
use crate::whir::InitialBasis;
use primitives::bit_fold::BitFold;

/// A point claim: `lambda·eq(point, ·)` on `[offset, offset + 2^|point|)` (aligned).
pub struct PointTerm {
    pub offset: usize,
    pub point: Vec<F128>,
    pub lambda: F128,
}

/// `lambda·low(x mod 2^low_vars)·gamma(x >> low_vars)` on lane `lane` (`x` inside the lane block).
pub struct LaneTerm {
    pub lane: usize,
    pub low: Vec<F128>,
    pub gamma: Vec<F128>,
    pub lambda: F128,
}

/// A ring claim `Phi(eq(point, ·))` on `[offset, offset + 2^|point|)`, `Phi` by its value on every coordinate basis
/// element of `E` (the batching scalar included).
pub struct RingTerm {
    pub offset: usize,
    pub point: Vec<F128>,
    pub weights: [F128; DEGREE_E],
    /// `noslot`: the ring's 128 coordinate weights lane by lane (lane `l`: `lane_weights[l]`, `0` past its end), in
    /// place of `weights` scaled by the point's lane factor: `Phi_l(eq(point, ·))` at `offset mod 2^lane_vars` of
    /// every lane `l`.
    pub lane_weights: Option<Vec<[F128; DEGREE_E]>>,
}

/// Bits of a block's low part for a lane of `lane_vars` bits (what [`LaneTerm::low`] spans).
pub fn low_vars(lane_vars: usize) -> usize {
    lane_vars.min(LOW_VARS)
}

/// The opening's weight `sum points + sum lanes + sum rings` as terms (see [`super::initial_basis`]).
pub(crate) fn initial_basis6(
    stack: &[F64],
    log_n: usize,
    lane_vars: usize,
    points: &[PointTerm],
    lane_terms: &[LaneTerm],
    rings: &[RingTerm],
) -> InitialBasis {
    assert!(lane_vars >= super::ROWS.ilog2() as usize, "a lane block holds at least one row of bits");
    let block = 1usize << lane_vars;
    assert!(stack.len().is_multiple_of(block), "the stack is whole lane blocks");
    let (low_vars, lane_bits, bits) = (low_vars(lane_vars), log_n - lane_vars, log_n);
    let (n_lanes, n_blocks) = (1usize << lane_bits, 1usize << (lane_vars - low_vars));
    let mut terms = Terms {
        lane_vars,
        low_vars,
        bm_words: 0,
        gamma: Vec::new(),
        claim_active: Vec::new(),
        ranges: Vec::new(),
        patterns: Vec::new(),
        rings: Vec::new(),
        repeats: if low_vars == LOW_VARS { equal_blocks(stack) } else { Vec::new() },
    };
    let mut lanes: Vec<F128> = Vec::new();
    // Deduplicate point claims sharing identical `factors[..lane_vars]` (same `low` and `mid`, hence same `gamma`
    // and `pi`), accumulating their lane weights into one claim.
    let mut point_keys: Vec<Vec<super::Factor>> = Vec::new();
    let mut lane_tmp: Vec<F128> = Vec::with_capacity(n_lanes);
    for claim in points {
        assert!(claim.offset.is_multiple_of(1 << claim.point.len()) && claim.offset + (1 << claim.point.len()) <= 1 << log_n);
        let factors = point_factors(&claim.point, claim.offset, bits);
        let (low, rest) = factors.split_at(low_vars);
        let (mid, lane) = rest.split_at(lane_vars - low_vars);
        let key = &factors[..lane_vars];
        if let Some(c) = point_keys.iter().position(|k| k.as_slice() == key) {
            lane_tmp.clear();
            extend_table(&mut lane_tmp, lane);
            let dst = &mut lanes[c * n_lanes..(c + 1) * n_lanes];
            for (d, &v) in dst.iter_mut().zip(&lane_tmp) {
                *d += v * claim.lambda;
            }
        } else {
            let c = point_keys.len();
            point_keys.push(key.to_vec());
            extend_table(&mut terms.gamma, mid);
            let at = lanes.len();
            extend_table(&mut lanes, lane);
            lanes[at..].iter_mut().for_each(|l| *l *= claim.lambda);
            match terms.patterns.iter_mut().find(|p| !p.factors.is_empty() && p.factors == low) {
                Some(pattern) => pattern.claims.push(c),
                None => terms.patterns.push(Pattern { low: Low::new(low), factors: low.to_vec(), claims: vec![c], active_bm: Vec::new(), active_range: 0..0 }),
            }
        }
    }
    let n_point_claims = point_keys.len();
    // Lane terms: a pattern per distinct `low` (no factors: never shared with a point claim's).
    // The tables seen, by a cheap hash of their words (a bucket only: a table is found by comparing it exactly, so
    // the patterns and their order are those of a linear search; D2 has some hundreds of distinct tables, which a
    // linear search compared word by word, 16 KiB each).
    let table_hash = |t: &[F128]| {
        t.iter().fold(0x9E37_79B9_7F4A_7C15u64, |h, x| {
            let h = (h ^ x.c0).wrapping_mul(0xBF58_476D_1CE4_E5B9).rotate_left(27);
            (h ^ x.c1).wrapping_mul(0x94D0_49BB_1331_11EB).rotate_left(31)
        })
    };
    let hashes = parallel::map_collect(lane_terms.len(), |k| table_hash(&lane_terms[k].low));
    let mut tables: std::collections::HashMap<u64, Vec<(usize, usize)>> = std::collections::HashMap::new();
    for (k, claim) in lane_terms.iter().enumerate() {
        let c = n_point_claims + k;
        assert_eq!((claim.low.len(), claim.gamma.len()), (1 << low_vars, n_blocks));
        assert!(claim.lane < n_lanes);
        terms.gamma.extend_from_slice(&claim.gamma);
        lanes.extend((0..n_lanes).map(|l| if l == claim.lane { claim.lambda } else { F128::ZERO }));
        let bucket = tables.entry(hashes[k]).or_default();
        match bucket.iter().find(|&&(k0, _)| lane_terms[k0].low == claim.low) {
            Some(&(_, p)) => terms.patterns[p].claims.push(c),
            None => {
                bucket.push((k, terms.patterns.len()));
                terms.patterns.push(Pattern {
                    low: Low::from_table(&claim.low),
                    factors: Vec::new(),
                    claims: vec![c],
                    active_bm: Vec::new(),
                    active_range: 0..0,
                });
            }
        }
    }
    let n_claims = n_point_claims + lane_terms.len();
    terms.finalize_claims();
    for (i, ring) in rings.iter().enumerate() {
        assert!(ring.offset.is_multiple_of(1 << ring.point.len()) && ring.offset + (1 << ring.point.len()) <= 1 << log_n);
        let factors = point_factors(&ring.point, ring.offset, bits);
        let (low, rest) = factors.split_at(low_vars);
        let (mid, lane) = rest.split_at(lane_vars - low_vars);
        terms.rings.push(Ring::new(
            BitFold::new(&table(low)),
            table(mid),
            ring.point.clone(),
            ring.offset & (block - 1),
            n_claims + DEGREE_E * i,
        ));
        extend_table(&mut lanes, lane);
    }

    let n_terms = terms.n_terms();
    let mut a = vec![F128::ZERO; n_lanes * n_terms];
    for (l, row) in a.chunks_exact_mut(n_terms).enumerate() {
        let weight_of = |t: usize| lanes[(t << lane_bits) + l];
        for (c, slot) in row[..n_claims].iter_mut().enumerate() {
            *slot = weight_of(c);
        }
        for (i, (ring, term)) in rings.iter().zip(&terms.rings).enumerate() {
            if let Some(lw) = &ring.lane_weights {
                if let Some(w) = lw.get(l) {
                    row[term.first..term.first + DEGREE_E].copy_from_slice(w);
                }
                continue;
            }
            let s = weight_of(n_claims + i);
            if s != F128::ZERO {
                let weight = RingWeight::new(ring.weights, ring.point.clone());
                for (w, slot) in row[term.first..term.first + DEGREE_E].iter_mut().enumerate() {
                    *slot = weight.apply(coordinate_basis(w) * s);
                }
            }
        }
    }
    InitialBasis { a, n_terms, terms }
}

impl Low {
    /// A pattern's table given outright (a lane term's `low`).
    fn from_table(t: &[F128]) -> Self {
        use primitives::field::{F128x8, Weights8};
        let packed = t.as_chunks::<8>().0.iter().map(Weights8::new).collect();
        let table = t.as_chunks::<8>().0.iter().map(F128x8::from_array).collect();
        Low { table, packed }
    }
}
