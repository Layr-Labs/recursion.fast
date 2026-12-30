// Modified by the submitting authors to implement the two-tree opening transcript.
// Modified for v1.1 to evaluate the Step H carry from authenticated level-zero rows.
//! Final-only Step H. This child of open6 can reuse the existing commitment
//! and pruned-opening code without editing the shared affine-fold source.
use super::super::*;
use crate::step_h::{self as h, step_pq as pq};
use fs6::params::{PB, PB_L0_OMIT, PB_L0_WIRE, PbGroup};
use std::time::Instant;

fn es(t: &mut Transcript, xs: &[F128]) {
    t.absorb_e(&xs.iter().copied().map(fs_f).collect::<Vec<_>>());
}
fn challenge(t: &mut Transcript, bits: u32, n: usize) -> Vec<F128> {
    let mut a = vec![f_of(t.ground(bits))];
    a.extend(t.draws(n - 1).into_iter().map(f_of));
    a
}
fn round(t: &mut Transcript, c: [F128; 2]) -> F128 {
    t.absorb_e(&c.map(fs_f));
    f_of(t.ground(2))
}

// The raw 43-word leaf is the right-aligned part of the verifier's 64-word
// row. Reverse it before folding. Remove the high terms sent before Step H.
fn opened_value(
    raw: &[u8], pos: usize, rounds: &[FoldRound], high: &[F128], domain: &Subspace,
) -> F128 {
    assert_eq!((raw.len(), rounds.len(), high.len()), (43 * 8, 6, 6));
    let x = F64(verifier::subdomain::point(pos as u64));
    let mut lanes = [F128::ZERO; 64];
    for (v, word) in lanes.iter_mut().zip(raw.as_chunks::<8>().0.iter().rev()) {
        *v = F128::new(u64::from_le_bytes(*word), 0);
    }
    for (i, round) in rounds.iter().enumerate() {
        let affine = round.alpha + round.beta.mul_base(x);
        for j in 0..(32 >> i) {
            lanes[j] = lanes[2 * j + 1] + affine * lanes[2 * j];
        }
    }
    let what = domain.at(K(x.0));
    let correction: F128 = high.iter().zip(novel_basis(&what, high.len()))
        .map(|(&v, t)| v.mul_base(F64(t.0))).sum();
    // In characteristic two subtraction is addition.
    lanes[0] + correction.mul_base(F64(what[16].0))
}

impl Committed {
    fn open_step_rows(
        &self, tr: &mut Transcript, stack: &[F64], pos: &[usize],
        rounds: &[FoldRound], high: &[F128], payload: &mut Vec<u8>,
    ) -> Vec<(usize, F128)> {
        let (sorted, rows, cache) = prepare_open(tr.oracle(), self, stack, pos);
        let read = rows.as_deref().map(|r| (&sorted[..], r));
        let domain = Subspace::new(16);
        let values = std::cell::RefCell::new(Vec::with_capacity(pos.len()));
        tr.open_compact_cached(&self.tree, pos, 0, PB_L0_OMIT, &|p, b| {
            self.leaf(p, b, read);
            // The writer calls us once per distinct position, before packing.
            values.borrow_mut().push((p, opened_value(b, p, rounds, high, &domain)));
        }, payload, cache.as_ref());
        let values = values.into_inner();
        // Every draw consumes a gamma power, even if its leaf was already sent.
        pos.iter().map(|&p| *values.iter().find(|v| v.0 == p).expect("opened position")).collect()
    }

    pub fn open_step_h(
        self,
        tr: &mut Transcript,
        mut q: Vec<F64>,
        claims: &[PClaim],
        check: bool,
    ) -> (OpenTimes, Vec<u8>) {
        let start = Instant::now();
        let sh = &PB;
        let config = h::P1;
        let o = tr.oracle();
        let prefix = tr.trace_len();
        assert!(fs6::params::B_FROB6 && !fs6::params::B_SWAP);
        assert!(tr.pending() == 0 && tr.in_group());
        let lambda = f_of(ground_pb(tr, sh, PbGroup::Batch, sh.grind_batch));
        let none = RingMap {
            f: [F128::ZERO; 8],
            g: [F128::ZERO; 8],
        };
        let maps = [none, none];
        let t = terms6_for(16, sh.lanes, claims, lambda, &maps);
        if check {
            dev_check_terms_b(&t, claims, lambda, &maps);
        }
        let keep = live_lanes(sh);
        q.truncate(keep << 16);
        let mut l0 = pcs::open6::Level0::new(
            q,
            sh.stack_log as usize,
            16,
            &t.points,
            &t.lanes,
            &t.rings,
            self.needs_msg(),
        );
        for c in claims {
            use crate::claim::LaneValues;
            match (&c.weight, &c.lanes) {
                (_, None) => (),
                (Weight::Point { point, off: 0 }, Some(LaneValues::Point(v)))
                    if v.len() == keep =>
                {
                    l0.reuse_point(point, v)
                }
                (Weight::Ring { point, off: 0, .. }, Some(LaneValues::Ring(v, x)))
                    if v.len() == keep =>
                {
                    l0.reuse_ring(point, v, x)
                }
                _ => panic!("incomplete affine projections"),
            }
        }
        let mut times = OpenTimes {
            batch: start.elapsed().as_secs_f64(),
            levels: vec![],
        };
        let t0 = Instant::now();
        let mut claim = t.target;
        let level0 = sh.levels[0];
        let mut rounds = Vec::with_capacity(level0.fold);
        for _ in 0..level0.fold {
            let tb = l0.table();
            tr.absorb_e(&tb.map(fs_f));
            let alpha = f_of(ground_pb(tr, sh, PbGroup::Fold(0), level0.grind_fold));
            let beta = f_of(tr.draw());
            let round = FoldRound { alpha, beta };
            claim = round.next_claim(claim, &tb);
            rounds.push(round);
            l0.fold(alpha, beta);
        }
        let (mut f, w, stack) = l0.finish_with_stack();
        let high = f.split_off(h::K0);
        assert_eq!(high.len(), 6);
        assert_eq!(high[5], F128::ZERO);
        es(tr, &high);
        let chi = challenge(tr, 0, h::TAU).try_into().unwrap();
        let pi = h::pins(&f, chi);
        es(tr, pi.as_flattened());
        let (h0, _, rs, _) = h::sumcheck(f.clone(), w, config.nu, claim, |c| round(tr, c));
        es(tr, &h0);
        let z = f_of(tr.ground_with(config.zeta_bits, |a| a[1] != 0));
        let zs = tr
            .draws(h::ERR)
            .into_iter()
            .map(f_of)
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();
        let proj = h::Projection::new(z, zs);
        let g = h::message(config, &f, &proj);
        let mut packed = pq::pack(&g);
        let level1 = sh.levels[1];
        packed.resize((level1.leaf_bytes / 16) << level1.log_msg_cols, F128::ZERO);
        let tree1 = encode_commit_deferred(
            o,
            &level1,
            primitives::cast_slice(&packed),
            level1.leaf_bytes / 8,
            level1.ht as usize,
            level1.log_inv_rate as usize,
            fs6::merkle::MerkleMode::Graded(1),
        );
        packed.truncate(config.cols * 32);
        // K(1), cap1, B, D(303): the cap must be adjacent to its bind.
        let mut draws = vec![f_of(tr.bind_sample_cap(tree1.cap()))];
        draws.extend(tr.draws(2 * config.ell - 1).into_iter().map(f_of));
        let samples = pq::Samples::new(config, &packed, &draws);
        es(tr, &samples.v);
        tr.bind();
        let mut payload = Vec::with_capacity(35000);
        let (pos, sz, spent) = tr.draw_graded_positions_hpq2(
            &level0,
            h::QUERY_T[0],
            0,
            PB_L0_WIRE,
            21474,
            4,
            fs6::search::BUDGET - fs6::search::RESERVE_L12,
        );
        let gamma = f_of(tr.draw());
        let openings = self.open_step_rows(tr, &stack, &pos, &rounds, &high, &mut payload);
        assert_eq!(payload.len(), sz);
        primitives::release::give(self.cw.into_words());
        for v in self.tree.into_levels() {
            if v.capacity() * 32 >= 1 << 20 {
                primitives::release::give(v);
            }
        }
        let next = h::Next {
            sh: config,
            chi,
            pi: &pi,
            h: &h0,
            rs: &rs,
            z,
            proj: &proj,
        };
        if check {
            assert_eq!(openings, h::evaluate_at_positions(&f, &pos));
        }
        let (weights, target) = next.claim(gamma, &openings);
        // hAfterQ: bind the row-dependent claim before SC1. Its first
        // challenge absorbs sigmaNext together with the first (c0,c2).
        es(tr, &[target]);
        times.levels.push(t0.elapsed().as_secs_f64());
        let t1 = Instant::now();
        let lifted = g.into_iter().map(|a| F128::new(a.0, 0)).collect();
        let cell = std::cell::RefCell::new(&mut *tr);
        let fold = pq::fold(
            config,
            lifted,
            weights,
            target,
            |c| round(&mut cell.borrow_mut(), c),
            |h1| {
                let mut t = cell.borrow_mut();
                es(&mut t, h1);
                f_of(t.ground_with(6, |a| a[1] != 0))
            },
        );
        es(tr, &fold.v[..15]);
        let mix = challenge(tr, 4, config.ell + 16);
        let ans = pq::response(config, &packed, &samples, &fold, &mix);
        let words: Vec<_> = ans
            .chunks_exact(2)
            .map(|a| {
                let l = verifier::subdomain::contract(a[0].0);
                let u = verifier::subdomain::contract(a[1].0);
                assert_eq!((l | u) >> 32, 0);
                l | (u << 32)
            })
            .collect();
        // Keep the logical zero word, including it in the Fiat-Shamir input.
        assert_eq!(words.len(), 273);
        assert_eq!(words.last(), Some(&0));
        tr.absorb_k(&words);
        tr.bind();
        let (pos1, sz1, _) = tr.draw_graded_positions_hpq2(
            &level1,
            h::QUERY_T[1],
            1,
            level1.leaf_bytes,
            0,
            1,
            fs6::search::BUDGET.saturating_sub(spent),
        );
        open_level_compact(tr, &tree1, &[], &pos1, 0, 0, &mut payload);
        assert_eq!(payload.len(), sz + sz1);
        let expected = 1
            + 12
            + 8
            + config.nu
            + 16
            + 2 * config.ell
            + 1
            + level0.position_draws()
            + 1
            + (1 + level0.path()) * level0.queries
            + 11
            + 1
            + config.ell
            + 16
            + 1
            + level1.position_draws()
            + (1 + level1.path()) * level1.queries;
        assert_eq!(tr.trace_len(), prefix + expected);
        times.levels.push(t1.elapsed().as_secs_f64());
        (times, payload)
    }
}
