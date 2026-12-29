// Modified for TwinRows. Share two or three terminal NTT layers across all cosets.
//! The deep pass: the near layers, which hand their finished rows to the hasher while they are in L2.

use primitives::field::F64;
use primitives::stream::Stream;

use super::encode::RowSink;
use super::plan::Plan;
use super::scratch::with_scratch;
use super::source::Source;
use super::twiddles::AdditiveNttF64;
use super::window::Window;

/// The deep pass: layers `deep_start..log_d`, one task of `2^log_task` rows at a time, a run of sub-blocks.
///
/// - It owns the sub-block geometry, and the sink that takes each finished sub-block.
/// - With a separate message, each sub-block is built in scratch and written out once, if there is a buffer.
/// - Otherwise the buffer holds the replicas, and the layers run in place.
/// - With `defer`, an in-place sub-block is finished in scratch and the buffer keeps its pre-deep state.
/// - Each finished sub-block goes to the sink while it is in L2.
pub(super) struct DeepPass<'s> {
    plan: Plan,
    /// Log of the rows of a task, its words, and the log of the tasks the domain holds.
    log_task: usize,
    task_len: usize,
    outer: usize,
    defer: bool,
    sink: Option<&'s RowSink<'s>>,
}

impl<'s> DeepPass<'s> {
    pub(super) fn new(plan: &Plan, sink: Option<&'s RowSink<'s>>, defer: bool) -> Self {
        let log_task = plan.log_task();
        let outer = plan.log_d - log_task;
        Self {
            plan: *plan,
            log_task,
            task_len: plan.num_ntts << log_task,
            outer,
            defer,
            sink,
        }
    }

    pub(super) fn run(&self, ntt: &AdditiveNttF64, win: &mut Window, src: Source<'_>) {
        match src {
            Source::Rows(msg) => self.with_message(ntt, Some(win), msg),
            _ => self.in_place(ntt, win),
        }
    }

    /// A separate message: build each task in scratch, hash it, then write it out once into `out`, if given.
    ///
    /// Streamed out whole, the codeword is written without ever being read.
    pub(super) fn with_message(&self, ntt: &AdditiveNttF64, out: Option<&mut Window>, msg: &[F64]) {
        let Plan {
            log_d,
            num_ntts,
            deep_start,
            ..
        } = self.plan;
        let (task_len, outer, log_task, sink) = (self.task_len, self.outer, self.log_task, self.sink);
        // The caller keeps the original message for deferred openings.
        // Check the complete quarter before using its zero value.
        if (log_d, num_ntts, deep_start, outer) == (22, 64, 12, 12)
            && out.is_none() && msg.len() == 1024 * 64
            && let Some(f) = sink
            && msg[768 * 64..].iter().all(|&x| x == F64::ZERO)
        {
            if msg[640 * 64..768 * 64].iter().all(|&x| x == F64::ZERO) {
                self.terminal_eighths(ntt, msg, f);
            } else {
                self.terminal_quarters(ntt, msg, f);
            }
            return;
        }
        let out = out.map(|win| (win.base(), win.stream()));
        let block_len = msg.len();
        parallel::for_each_chunk(1 << outer, |lo, hi| {
            with_scratch(task_len, |scratch| {
                // One fence at the end of the task covers all its streaming stores.
                let stream = out.is_some_and(|(_, stream)| stream).then(Stream::new);
                for task in lo..hi {
                    // A task sits at the same offset in every replica, or covers whole replicas.
                    //
                    //     task at offset off of its replica  <-  message words [off, off + task_len)
                    let off = (task * task_len) % block_len;
                    // Inside one replica the first sweep reads the message; across several it is copied in.
                    let from = (task_len <= block_len).then(|| &msg[off..][..task_len]);
                    if from.is_none() {
                        let copy = |part: &mut [F64]| part.copy_from_slice(&msg[..part.len()]);
                        scratch.chunks_mut(block_len).for_each(copy);
                    }
                    if out.is_none()
                        && let Some(f) = sink
                    {
                        ntt.run_layers_with_sink(scratch, from, log_d, num_ntts, deep_start, outer, task, deep_block_words(), f);
                        continue;
                    }
                    ntt.run_layers(scratch, from, log_d, num_ntts, deep_start, outer, task, None);
                    if let Some(f) = sink {
                        f(task << log_task, scratch);
                    }
                    let Some((base, _)) = out else { continue };
                    // SAFETY: the task's rows lie inside the codeword, and this task alone owns them.
                    let dst = unsafe { std::slice::from_raw_parts_mut(base.add(task * task_len), task_len) };
                    match &stream {
                        Some(s) => s.copy(dst, scratch),
                        None => dst.copy_from_slice(scratch),
                    }
                }
            });
        });
    }

    /// In the 512-byte terminal tree the last quarter of the message is zero.
    /// Write the four 256-row quarters as (a,b,c,0). For the first two
    /// layers together, output quarter i has the following coefficients.
    ///
    ///     a + (tw(13, i >> 1) + (i & 1)) b
    ///       + (tw(12, i >> 2) + ((i >> 1) & 1)) c
    ///
    /// Each multiplier is binary-linear in i. Incrementing i-1 to i
    /// flips its low 1+ctz(i) bits. Precompute the 14 corresponding
    /// changes once for the entire tree. Nothing is shared across calls.
    fn terminal_quarters(&self, ntt: &AdditiveNttF64, msg: &[F64], sink: &RowSink<'_>) {
        const Q: usize = 256 * 64;
        const BITS: usize = 14;
        let a = &msg[..Q];
        let b = &msg[Q..2 * Q];
        let c = &msg[2 * Q..3 * Q];
        let mut changes = vec![F64::ZERO; BITS * Q];
        parallel::chunks_mut(&mut changes, Q, |k, out| {
            let i = (2usize << k) - 1;
            let v = ntt.twiddle(13, i >> 1) + F64((i & 1) as u64);
            let w = ntt.twiddle(12, i >> 2) + F64(((i >> 1) & 1) as u64);
            for j in 0..Q {
                out[j] = v * b[j] + w * c[j];
            }
        });
        let change = |k: usize| &changes[k * Q..][..Q];
        const RUN: usize = 128;
        parallel::for_each_chunk((1 << BITS) / RUN, |lo, hi| {
            with_scratch(2 * Q, |buf| {
                let (cur, next) = buf.split_at_mut(Q);
                cur.copy_from_slice(a);
                let first = lo * RUN;
                // Low-bit masks form a triangular basis. Its coordinates
                // are the adjacent bit differences of the starting index.
                let mut basis = first ^ (first >> 1);
                while basis != 0 {
                    let delta = change(basis.trailing_zeros() as usize);
                    for j in 0..Q {
                        cur[j] += delta[j];
                    }
                    basis &= basis - 1;
                }
                for i in first..hi * RUN {
                    if i != first {
                        let delta = change(i.trailing_zeros() as usize);
                        for j in 0..Q {
                            cur[j] += delta[j];
                        }
                    }
                    ntt.run_layers(next, Some(cur), 22, 64, 14, 14, i, None);
                    sink(i << 8, next);
                }
            });
        });
    }

    /// The first three layers map eight successive 128-row blocks
    /// (a,b,c,d,e,0,0,0) to a + u*b + v*c + u*v*d + w*e.
    /// Here u, v and w are binary-linear functions of the output block.
    /// Consecutive natural indices flip a low mask m_j = 2^(j+1) - 1.
    /// Between consecutive flips of m_j all lower flips cancel, m_j
    /// contributes no second difference, and only one higher mask remains.
    fn terminal_eighths(&self, ntt: &AdditiveNttF64, msg: &[F64], sink: &RowSink<'_>) {
        const Q: usize = 128 * 64;
        const BITS: usize = 15;
        const K: usize = 9;
        const RUN: usize = 1 << K;
        const PAIRS: usize = BITS * (BITS - 1) / 2;
        let a = &msg[..Q];
        let b = &msg[Q..2 * Q];
        let c = &msg[2 * Q..3 * Q];
        let d = &msg[3 * Q..4 * Q];
        let e = &msg[4 * Q..5 * Q];
        let at = |i: usize| {
            (
                ntt.twiddle(14, i >> 1) + F64((i & 1) as u64),
                ntt.twiddle(13, i >> 2) + F64(((i >> 1) & 1) as u64),
                ntt.twiddle(12, i >> 3) + F64(((i >> 2) & 1) as u64),
            )
        };
        let mask = |j| at((2usize << j) - 1);
        let idx = |j, k| k * (k - 1) / 2 + j;
        let mut coef = [F64::ZERO; PAIRS];
        for k in 1..BITS {
            let (r, s, _) = mask(k);
            for j in 0..k {
                let (p, q, _) = mask(j);
                coef[idx(j, k)] = r * q + s * p;
            }
        }
        let mut second = vec![F64::ZERO; PAIRS * Q];
        parallel::chunks_mut(&mut second, Q, |jk, out| {
            let f = coef[jk];
            for x in 0..Q {
                out[x] = f * d[x];
            }
        });
        // Precompute P(m_j) + P(0) for all masks m_j and use the
        // constant second differences above to translate to each run.
        let mut linear = vec![F64::ZERO; BITS * Q];
        parallel::chunks_mut(&mut linear, Q, |j, out| {
            let (u, v, w) = mask(j);
            let uv = u * v;
            for x in 0..Q {
                out[x] = u * b[x] + v * c[x] + uv * d[x] + w * e[x];
            }
        });
        let mix = |out: &mut [F64], j: usize, mut bits: usize| {
            bits &= !(1 << j);
            while bits != 0 {
                let k = bits.trailing_zeros() as usize;
                let pos = idx(j.min(k), j.max(k)) * Q;
                let cross = &second[pos..][..Q];
                for x in 0..Q {
                    out[x] += cross[x];
                }
                bits &= bits - 1;
            }
        };
        parallel::for_each_chunk((1 << 15) / RUN, |lo, hi| {
            with_scratch((K + 3) * Q, |buf| {
                let (cur, rest) = buf.split_at_mut(Q);
                let (rows, changes) = rest.split_at_mut(2 * Q);
                for group in lo..hi {
                    let base = group * RUN;
                    // Gray coordinates of the absolute start in the mask basis.
                    cur.copy_from_slice(a);
                    let basis = base ^ (base >> 1);
                    let mut bits = basis;
                    while bits != 0 {
                        let j = bits.trailing_zeros() as usize;
                        let delta = &linear[j * Q..][..Q];
                        for x in 0..Q {
                            cur[x] += delta[x];
                        }
                        bits &= bits - 1;
                        mix(cur, j, bits);
                    }
                    changes.copy_from_slice(&linear[..K * Q]);
                    for (j, out) in changes.chunks_exact_mut(Q).enumerate() {
                        // First flip of m_j occurs at base + 2^j, just
                        // after base XOR m_(j-1), with m_(-1) = 0.
                        mix(out, j, basis ^ ((1 << j) >> 1));
                    }
                    for i in 0..RUN {
                        if i != 0 {
                            let j = i.trailing_zeros() as usize;
                            let step = &mut changes[j * Q..][..Q];
                            let across = i & (i - 1);
                            if across != 0 {
                                let k = across.trailing_zeros() as usize;
                                let cross = &second[idx(j, k) * Q..][..Q];
                                for x in 0..Q {
                                    step[x] += cross[x];
                                    cur[x] += step[x];
                                }
                            } else {
                                for x in 0..Q {
                                    cur[x] += step[x];
                                }
                            }
                        }
                        ntt.run_layers(&mut rows[(i & 1) * Q..][..Q], Some(cur), 22, 64, 15, 15, base + i, None);
                        if i & 1 != 0 {
                            sink((base + i - 1) << 7, rows);
                        }
                    }
                }
            });
        });
    }

    /// The buffer holds the replicas: run the layers where they are, or in scratch when deferred.
    fn in_place(&self, ntt: &AdditiveNttF64, win: &mut Window) {
        let Plan {
            log_d,
            num_ntts,
            deep_start,
            ..
        } = self.plan;
        let (task_len, outer, log_task, sink) = (self.task_len, self.outer, self.log_task, self.sink);
        let first_task = win.first_row() >> log_task;
        parallel::chunks_mut(win.words_mut(), task_len, |local, words| {
            let task = first_task + local;
            if self.defer {
                // The rows are hashed from scratch and the buffer keeps its pre-deep state.
                with_scratch(task_len, |scratch| {
                    if let Some(f) = sink {
                        ntt.run_layers_with_sink(scratch, Some(&*words), log_d, num_ntts, deep_start, outer, task, deep_block_words(), f);
                    } else {
                        ntt.run_layers(scratch, Some(&*words), log_d, num_ntts, deep_start, outer, task, None);
                    }
                });
            } else {
                // The replicas are already in place: run the layers where they are.
                ntt.run_layers(words, None, log_d, num_ntts, deep_start, outer, task, None);
                if let Some(f) = sink {
                    f(task << log_task, words);
                }
            }
        });
    }
}

/// Cache-block threshold (in `F64` words) for `run_layers_with_sink` (default `2^15` words = 256 KiB).
#[inline]
fn deep_block_words() -> usize {
    1 << 15
}
