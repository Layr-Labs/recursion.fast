//! Codeword rows read back from an encode that did not write its whole codeword.

use primitives::field::F64;

use super::encode::Codeword;
use super::plan::Plan;
use super::scratch::with_scratch;
use super::source::Lanes;
use super::stage::{BATCH, Stage};
use super::twiddles::AdditiveNttF64;

/// The rows at the sorted `positions` of a codeword kept whole, `row_words` words each, back to back.
fn gather_rows(words: &[F64], row_words: usize, positions: &[usize]) -> Vec<F64> {
    let mut out = Vec::with_capacity(positions.len() * row_words);
    for &q in positions {
        out.extend_from_slice(&words[q * row_words..][..row_words]);
    }
    out
}

/// The rows at the sorted `positions`, `n` words each, back to back.
///
/// - The rows group by the block of `2^log_block` rows that holds them, one pool task per block.
/// - `build(i, block, live, scratch)` writes block number `block`, the `i`-th one touched, into the thread's scratch.
/// - Only the rows `live` (sorted, within the block) must come out right, and only they are copied out of it.
pub(super) fn built_rows(
    n: usize,
    log_block: usize,
    positions: &[usize],
    build: impl Fn(usize, usize, &[usize], &mut [F64]) + Sync,
) -> Vec<F64> {
    debug_assert!(positions.is_sorted());
    let places: Vec<usize> = positions.iter().map(|q| q & ((1 << log_block) - 1)).collect();
    // SAFETY: the fill writes every element before it reads any.
    unsafe {
        primitives::filled_vec(positions.len() * n, |out| {
            let mut rest = out;
            let mut at = 0;
            let mut parts = positions
                .chunk_by(|a, b| a >> log_block == b >> log_block)
                .map(|run| {
                    let (head, tail) = std::mem::take(&mut rest).split_at_mut(run.len() * n);
                    rest = tail;
                    at += run.len();
                    (head, run, &places[at - run.len()..at])
                })
                .collect::<Vec<_>>();
            parallel::chunks_mut(&mut parts, 1, |i, part| {
                let (dst, run, live) = &mut part[0];
                let block = run[0] >> log_block;
                with_scratch(n << log_block, |scratch| {
                    build(i, block, live, scratch);
                    for (dst, &p) in dst.chunks_exact_mut(n).zip(live.iter()) {
                        dst.copy_from_slice(&scratch[p * n..][..n]);
                    }
                });
            });
        })
    }
}

/// The reads of codeword rows, from what an encode kept of its codeword.
impl AdditiveNttF64 {
    /// The rows at the sorted `positions` of `codeword`, back to back. A [`Codeword::Nothing`] is recomputed from
    /// its lane-major message `msg`, which no other codeword reads.
    pub(crate) fn rows(&self, codeword: &Codeword, msg: &[F64], positions: &[usize]) -> Vec<F64> {
        match *codeword {
            Codeword::Whole(ref words, plan) => gather_rows(words, plan.num_ntts, positions),
            Codeword::WholeAligned(ref words, off, plan) => {
                gather_rows(&words[off..off + plan.words()], plan.num_ntts, positions)
            }
            Codeword::BeforeDeep(ref words, plan) => {
                let sub_len = plan.sub_len();
                // Large deep-only message replicas (`log_sub >= 11`, e.g. P17S L1 4 MiB / Shape B L1 2 MiB):
                // split virtually into a gathered pass + 256-row deep sub-blocks via `rebuild_rows` so `words`
                // is read once across all touched cosets (L2-resident) instead of running full-coset NTTs.
                if words.len() == sub_len && plan.deep_start == plan.start && plan.log_sub() >= 11 {
                    let mut vplan = plan;
                    vplan.deep_start = plan.log_d - 8;
                    let log_sub = vplan.log_sub();
                    let mut subs: Vec<usize> = positions.iter().map(|q| q >> log_sub).collect();
                    subs.dedup();
                    let built = rebuild_rows(self, &vplan, words, &subs);
                    let vsub_len = vplan.sub_len();
                    return self.finished_rows(&vplan, positions, |i, _| &built[i * vsub_len..][..vsub_len]);
                }
                // A kept message is every sub-block: each is a replica of it.
                self.finished_rows(&plan, positions, |_, sub| {
                    &words[(sub * sub_len) % words.len()..][..sub_len]
                })
            }
            Codeword::BeforeDeepAligned(ref words, off, plan) => {
                let slice = &words[off..off + plan.words()];
                let sub_len = plan.sub_len();
                self.finished_rows(&plan, positions, |_, sub| {
                    &slice[(sub * sub_len) % slice.len()..][..sub_len]
                })
            }
            Codeword::Nothing(plan, n_lanes) => {
                let log_sub = plan.log_sub();
                let mut subs: Vec<usize> = positions.iter().map(|q| q >> log_sub).collect();
                subs.dedup();
                let built = Rebuild::new(&plan, Lanes { words: msg, n_lanes }, &subs).run(self);
                let sub_len = plan.sub_len();
                self.finished_rows(&plan, positions, |i, _| &built[i * sub_len..][..sub_len])
            }
            Codeword::RowsWindow { ref msg, ref tail, pad, len, plan } => {
                // The window starts on a coset boundary, hence on a deep sub-block
                // boundary. Sorted positions put every missing block first.
                let tail_slice = &tail[pad..pad + len];
                let sub_len = plan.sub_len();
                let first = (plan.words() - len) / sub_len;
                let mut missing: Vec<_> = positions
                    .iter()
                    .map(|q| q >> plan.log_sub())
                    .take_while(|&sub| sub < first)
                    .collect();
                missing.dedup();
                let built = if missing.is_empty() {
                    Vec::new()
                } else {
                    rebuild_rows(self, &plan, msg, &missing)
                };
                self.finished_rows(&plan, positions, |i, sub| {
                    if sub < first {
                        &built[i * sub_len..][..sub_len]
                    } else {
                        &tail_slice[(sub - first) * sub_len..][..sub_len]
                    }
                })
            }
        }
    }

    /// The rows at `positions` (sorted), back to back, from the sub-blocks before their deep layers.
    ///
    /// `src(i, sub)` is the `i`-th sub-block, number `sub` in the codeword. Each finishes into the thread's
    /// scratch, so only the queried rows are written.
    fn finished_rows<'a>(
        &self,
        plan: &Plan,
        positions: &[usize],
        src: impl Fn(usize, usize) -> &'a [F64] + Sync,
    ) -> Vec<F64> {
        let Plan {
            log_d,
            num_ntts,
            deep_start,
            ..
        } = *plan;
        built_rows(num_ntts, plan.log_sub(), positions, |i, sub_idx, live, sub| {
            let src = Some(src(i, sub_idx));
            self.run_layers(sub, src, log_d, num_ntts, deep_start, deep_start, sub_idx, Some(live));
        })
    }
}

/// The re-run of the gathered pass of an encode that kept no buffer, for the sub-blocks a query reads.
///
/// - The encode ran one gathered pass over its lane-major message: a group is one residue of one coset,
///   and its transform leaves row `i` of the group as row `r` of sub-block `coset << g | i`, `g` layers deep.
/// - So each group transforms again here, skipping the blocks that feed no row of the sub-blocks,
///   and keeps only the rows that fall in one of them.
/// - It owns the [`Stage`] of that pass and, per coset with queried sub-blocks, the rows it keeps.
struct Rebuild<'a> {
    plan: Plan,
    stage: Stage<'a>,
    /// Each coset with queried sub-blocks: its index, those sub-blocks' places in `subs`, and their group rows.
    cosets: Vec<(usize, std::ops::Range<usize>, Vec<usize>)>,
    n_subs: usize,
}

impl<'a> Rebuild<'a> {
    /// The rebuild of the deep sub-blocks `subs` (sorted, distinct).
    ///
    /// # Panics
    ///
    /// Panics unless the encode had the plan this reads back: one lane-major gathered pass.
    fn new(plan: &Plan, lanes: Lanes<'a>, subs: &[usize]) -> Self {
        let Plan {
            log_d,
            num_ntts,
            start,
            deep_start,
            ..
        } = *plan;
        let g = deep_start - start;
        let (rows, log_step) = (1usize << g, plan.log_sub());
        let msg_rows = 1usize << (log_d - start);
        assert!(plan.rebuilds_from_lanes(), "one gathered pass reads the lanes");
        assert_eq!(lanes.words.len(), lanes.n_lanes * msg_rows);
        let mut next = 0;
        let cosets = subs
            .chunk_by(|a, b| a >> g == b >> g)
            .map(|run| {
                next += run.len();
                (
                    run[0] >> g,
                    next - run.len()..next,
                    run.iter().map(|sub| sub & (rows - 1)).collect(),
                )
            })
            .collect();
        let stage = Stage::new(lanes, log_step, msg_rows, num_ntts);
        Self {
            plan: *plan,
            stage,
            cosets,
            n_subs: subs.len(),
        }
    }

    /// The sub-blocks back to back, before their deep layers.
    fn run(&self, ntt: &AdditiveNttF64) -> Vec<F64> {
        let Plan {
            num_ntts,
            start,
            deep_start,
            ..
        } = self.plan;
        let (rows, log_step) = (1usize << (deep_start - start), self.plan.log_sub());
        let sub_len = self.plan.sub_len();
        // SAFETY: the groups below write every element, and `built` is read only once they are done.
        let mut built = unsafe { primitives::uninit_vec(self.n_subs * sub_len) };
        // A group writes row `r` of every queried sub-block, and the groups cover every residue `r`.
        let out = parallel::SendPtr(built.as_mut_ptr());
        parallel::for_each_chunk((1usize << log_step) / BATCH, |lo, hi| {
            // One octet of lanes of a batch of residues is 64 lanes of one transform.
            let stage_len = rows * BATCH * 8;
            // `built` is far larger than a node's L3 share and is read only after every task: its lines stream.
            let stream = primitives::stream::Stream::new();
            with_scratch(2 * stage_len, |all| {
                let (stage, scratch) = all.split_at_mut(stage_len);
                for t in lo..hi {
                    for octet in 0..num_ntts / 8 {
                        self.stage.fill(stage, t * BATCH, octet);
                        for (coset, run, live) in &self.cosets {
                            let live_rows = Some(&live[..]);
                            ntt.run_layers(
                                scratch,
                                Some(stage),
                                deep_start,
                                BATCH * 8,
                                start,
                                start,
                                *coset,
                                live_rows,
                            );
                            for (pos, &i) in run.clone().zip(live) {
                                for (s, line) in scratch[i * BATCH * 8..][..BATCH * 8]
                                    .as_chunks::<8>()
                                    .0
                                    .iter()
                                    .enumerate()
                                {
                                    // SAFETY: this task alone owns row `t * BATCH + s` of every sub-block,
                                    // and `built` outlives the tasks.
                                    let dst =
                                        unsafe { out.slice(pos * sub_len + (t * BATCH + s) * num_ntts + 8 * octet, 8) };
                                    stream.copy(dst, line);
                                }
                            }
                        }
                    }
                }
            });
        });
        built
    }
}

/// A single output of the gathered transform is a linear form on its
/// input rows. At layer l, following output bit b of the butterfly gives
/// u + (twiddle(l, block) + b) * v. Walking the requested path backwards
/// extends the form by its scaled copy for each successively higher bit.
/// All residues and lanes of this sub-block use the same coefficients.
fn projection(ntt: &AdditiveNttF64, plan: &Plan, sub: usize) -> Vec<F64> {
    let g = plan.deep_start - plan.start;
    let mut weights = Vec::with_capacity(1 << g);
    weights.push(F64(1));
    for j in 0..g {
        let prefix = sub >> j;
        let t = ntt.twiddle(plan.deep_start - 1 - j, prefix >> 1) + F64((prefix & 1) as u64);
        for i in 0..(1 << j) {
            weights.push(weights[i] * t);
        }
    }
    weights
}

/// Four residues, each with 32, 36, 44, 46 or 50 columns. In the polynomial basis,
/// reducing modulo the field polynomial is linear over XOR. Keep the
/// complete carry-less products until the dot product is finished.
#[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f"))]
fn project_tile<const W: usize>(stage: &[F64], weights: &[F64], dst: &mut [F64]) {
    use core::arch::x86_64::*;
    use primitives::field::gf2_64x2::x86_64::reduce_halves512;

    assert_eq!(stage.len(), W * weights.len());
    assert_eq!(dst.len(), W);
    // Split the vectors into two groups to leave registers for
    // both sets of unreduced products. All rows have W words.
    #[inline(always)]
    fn part<const W: usize, const N: usize>(stage: &[F64], weights: &[F64], dst: &mut [F64], offset: usize) {
        assert!(offset + 8 * N <= W && dst.len() == W);
        // SAFETY: each selected range lies inside a complete tile.
        unsafe {
            let mut even = [_mm512_setzero_si512(); N];
            let mut odd = even;
            for (row, w) in stage.chunks_exact(W).zip(weights) {
                let tw = _mm512_set1_epi64(w.0 as i64);
                for k in 0..N {
                    let x = _mm512_loadu_si512(row.as_ptr().add(offset + 8 * k).cast());
                    even[k] = _mm512_xor_si512(even[k], _mm512_clmulepi64_epi128::<0x00>(x, tw));
                    odd[k] = _mm512_xor_si512(odd[k], _mm512_clmulepi64_epi128::<0x11>(x, tw));
                }
            }
            for k in 0..N {
                let r = reduce_halves512(even[k], odd[k]);
                _mm512_storeu_si512(dst.as_mut_ptr().add(offset + 8 * k).cast(), r);
            }
        }
    }
    if W == 128 {
        part::<W, 8>(stage, weights, dst, 0);
        part::<W, 8>(stage, weights, dst, 64);
        return;
    }
    if W == 144 {
        part::<W, 9>(stage, weights, dst, 0);
        part::<W, 9>(stage, weights, dst, 72);
        return;
    }
    if W == 176 {
        part::<W, 11>(stage, weights, dst, 0);
        part::<W, 11>(stage, weights, dst, 88);
        return;
    }
    part::<W, 12>(stage, weights, dst, 0);
    if W == 184 {
        part::<W, 11>(stage, weights, dst, 96);
    } else {
        part::<W, 13>(stage, weights, dst, 96);
    }
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512f")))]
fn project_tile<const W: usize>(stage: &[F64], weights: &[F64], dst: &mut [F64]) {
    use primitives::field::gf2_64::{mul_wide, reduce};
    let mut acc = [0u128; W];
    for (row, w) in stage.chunks_exact(W).zip(weights) {
        for (a, x) in acc.iter_mut().zip(row) {
            *a ^= mul_wide(x.0, w.0);
        }
    }
    for (x, a) in dst.iter_mut().zip(acc) {
        *x = F64(reduce(a));
    }
}

/// Rebuild only the queried deep sub-blocks `subs` (sorted, distinct) from a row-major message `msg`.
fn rebuild_rows(ntt: &AdditiveNttF64, plan: &Plan, msg: &[F64], subs: &[usize]) -> Vec<F64> {
    let Plan {
        num_ntts,
        start,
        deep_start,
        ..
    } = *plan;
    let g = deep_start - start;
    let (rows, log_step) = (1usize << g, plan.log_sub());
    let step = 1usize << log_step;
    let sub_len = plan.sub_len();
    let mut next = 0;
    let cosets: Vec<(usize, std::ops::Range<usize>, Vec<usize>)> = subs
        .chunk_by(|a, b| a >> g == b >> g)
        .map(|run| {
            next += run.len();
            (
                run[0] >> g,
                next - run.len()..next,
                run.iter().map(|sub| sub & (rows - 1)).collect(),
            )
        })
        .collect();
    // SAFETY: every element of `built` is written before it is read.
    let mut built = unsafe { primitives::uninit_vec(subs.len() * sub_len) };
    let out = parallel::SendPtr(built.as_mut_ptr());
    let wide = 4usize.min(step);
    let width = wide * num_ntts;
    // Use direct evaluation for sparse openings only. A dense query
    // benefits from the ordinary transform's shared intermediates.
    // For 32-column extension rows, use direct forms on sparse cosets
    // only. P17S normally has several requested blocks per coset and
    // benefits from keeping the shared butterfly prefixes.
    let sparse = matches!(width, 144 | 176 | 184 | 200) || (width == 128 && subs.len() <= 2 * cosets.len());
    let forms = (sparse && rows <= 1024 && subs.len() <= 64).then(|| {
        subs.iter().map(|&s| projection(ntt, plan, s)).collect::<Vec<_>>()
    });
    parallel::for_each_chunk(step / wide, |lo, hi| {
        let group_len = rows * width;
        with_scratch(2 * group_len, |all| {
            let (stage, scratch) = all.split_at_mut(group_len);
            for t in lo..hi {
                let r0 = t * wide;
                for i in 0..rows {
                    let src = (r0 + i * step) * num_ntts;
                    stage[i * width..][..width].copy_from_slice(&msg[src..][..width]);
                }
                if let Some(forms) = &forms {
                    for (pos, weights) in forms.iter().enumerate() {
                        // SAFETY: as below, the task owns this tile's residues.
                        let dst = unsafe { out.slice(pos * sub_len + r0 * num_ntts, width) };
                        match width {
                            128 => project_tile::<128>(stage, weights, dst),
                            144 => project_tile::<144>(stage, weights, dst),
                            176 => project_tile::<176>(stage, weights, dst),
                            184 => project_tile::<184>(stage, weights, dst),
                            200 => project_tile::<200>(stage, weights, dst),
                            _ => unreachable!(),
                        }
                    }
                    continue;
                }
                for (coset, run, live) in &cosets {
                    ntt.run_layers(
                        scratch,
                        Some(&*stage),
                        deep_start,
                        width,
                        start,
                        start,
                        *coset,
                        Some(&live[..]),
                    );
                    for (pos, &i) in run.clone().zip(live) {
                        // SAFETY: this task alone owns rows `r0..r0 + wide` of every sub-block.
                        let dst = unsafe { out.slice(pos * sub_len + r0 * num_ntts, width) };
                        dst.copy_from_slice(&scratch[i * width..][..width]);
                    }
                }
            }
        });
    });
    built
}
