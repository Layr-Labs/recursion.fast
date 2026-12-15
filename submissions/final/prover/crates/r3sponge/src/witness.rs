//! The sponge batch's witness (FORMAT6 v2.4 §6.3, §6.5; Lean `LvmSpongeTableLink`: `in_i[l] = cont_i·Y_{i−1}[l] +
//! [l < 17]·Msg_l[i]`).
//!
//! [`SpongeWitness::generate`] reads the messages off the stack (`M(x, l)` = `STREAM` word `17x + l` for
//! `x < split`, `X(i, l)` at `layout::x_idx` for the rows from `split`), runs the `2^13` rows in order (row `x`
//! continues row `x − 1` iff `x ∈ rows`) and writes the committed `SP` block (leanVM's `Witness::generate` at
//! `κ = 13`, depth 12: slot `s` of row `r` at word `r + 2^13·s` of the block, which is exactly `layout::sp_idx`) and
//! the 25 output lanes `Y` (`layout::y_idx`). Every other committed cell is left as it is.

use keccak_gkr::{Shape, Witness};
use primitives::field::F64;
use primitives::hash::STATE_LANES;
use r3core::layout::{
    MSG_LANES, SLOT_SP, SP_MU, SP_ROWS, SPLIT, STACK_LOG, SP17, SpLay, XL, idx, m_idx, x_idx,
};

/// Rounds between two committed states (leanVM's depth at the VM: two segments, the middle state committed).
pub const DEPTH: usize = 12;

/// FORMAT6 v2.5.1 §6.3 "Sponge row map" (normative `Shape` constants): the trace digest takes rows `0 … B−1`,
/// `B = ⌊L/136⌋ + 1 = 4,002` at `P18` (`L = hashedLen6 = 544,152`), 3,816 at `P17` (`L = 518,928`; R9: the shape's
/// `trace_rows`, checked against the child's trace stream in node mode, `lvm6-prover`'s `write_stream`); the two key
/// leaves start at `K₁ = split + 399` (`σ′`'s walk) and `K₂ = split + 864` (`σ_leaf`'s walk).
pub const TRACE_ROWS: usize = fs6::params::SHAPE.trace_rows;
const _: () = assert!(TRACE_ROWS < SPLIT, "the trace digest's rows lie below split");
pub const KEY_LEAVES: [usize; 2] = [SPLIT + 399, SPLIT + 864];
/// Rows a key leaf continues over: `[K + 1, K + 32)`.
pub const KEY_LEAF_ROWS: usize = 31;

/// `contRows` (FORMAT6 v2.5.1 §6.3): `[1, B) ∪ [K₁+1, K₁+32) ∪ [K₂+1, K₂+32)` = `[1, 4002) ∪ [7568, 7599) ∪
/// [8033, 8064)`, sorted, `0 ∉ rows`.
pub fn cont_rows() -> Vec<usize> {
    let mut rows: Vec<usize> = (1..TRACE_ROWS).collect();
    for k in KEY_LEAVES {
        rows.extend(k + 1..k + 1 + KEY_LEAF_ROWS);
    }
    rows
}

/// The name of [`cont_rows`] before FORMAT6 v2.5.1 froze it (it was a STUB then); the same set.
pub fn cont_rows_stub() -> Vec<usize> {
    cont_rows()
}

/// The smallest aligned block `[off·2^μ, (off+1)·2^μ)` holding the stack indices `lo .. hi`: `(off, μ)`.
pub fn region_block(lo: usize, hi: usize) -> (usize, usize) {
    assert!(lo < hi && hi <= 1 << STACK_LOG);
    let mu = (0..=STACK_LOG).find(|&mu| lo >> mu == (hi - 1) >> mu).expect("inside the stack");
    (lo >> mu, mu)
}

/// The `SP` block of the stack (`2^19` words at block offset `SP_OFF`).
pub fn sp_block(stack: &[F64]) -> &[F64] {
    &stack[idx(SLOT_SP, 0)..][..1 << SP_MU]
}

/// `Msg(x, l)` off the stack: `M(x, l)` below `split`, `X(x − split, l)` from it (`l < 17`).
#[inline]
pub fn msg_word(stack: &[F64], x: usize, l: usize) -> u64 {
    if x < SPLIT { stack[m_idx(x, l)].0 } else { stack[x_idx(x - SPLIT, l)].0 }
}

/// Dev: write `M` (`STREAM` words `17x + l`, `x < split`) and `X` (`x_idx(i, l)`, `i < 2^xl`) into the stack.
pub fn write_messages(stack: &mut [F64], m: impl Fn(usize, usize) -> u64, x: impl Fn(usize, usize) -> u64) {
    for row in 0..SPLIT {
        for l in 0..MSG_LANES {
            stack[m_idx(row, l)] = F64(m(row, l));
        }
    }
    for i in 0..1 << XL {
        for l in 0..MSG_LANES {
            stack[x_idx(i, l)] = F64(x(i, l));
        }
    }
}

/// The sponge rows' witness: the continuation rows and leanVM's Keccak witness of the `SP` block.
pub struct SpongeWitness {
    /// `contRows`, sorted.
    pub rows: Vec<usize>,
    /// `cont[x] = [x ∈ rows]`, `x < 2^13`.
    pub cont: Vec<bool>,
    /// leanVM's witness of the `2^13` permutations (depth 12).
    pub keccak: Witness,
}

impl SpongeWitness {
    /// The batch's [`Shape`]: `2^13` permutations, depth 12 (`slots = 50`, a block of `2^19` words).
    pub fn shape() -> Shape {
        Shape::new(SP_ROWS, DEPTH)
    }

    /// Run the rows on the messages the stack holds and write `SP` and `Y` into it (the whole `2^M`-word stack).
    pub fn generate(stack: &mut [F64], rows: &[usize]) -> Self {
        Self::generate_on(&SP17, stack, rows)
    }

    /// H6: [`Self::generate`] at the placement `lay` (`SP17`: the same rows, words and witness as before; shape B:
    /// `2^14` rows, two halves).
    pub fn generate_on(lay: &SpLay, stack: &mut [F64], rows: &[usize]) -> Self {
        SpongeChain::run(lay, stack, rows).finish(stack)
    }
}

/// `sponge-once`: the rows' chain (inputs and outputs) with `Y` written, but not yet leanVM's witness of the `SP`
/// block. [`SpongeChain::rerun`] after message words changed (`X` written by the typed witness) permutes only the
/// rows whose input changed; [`SpongeChain::finish`] then writes `SP`. `run` then `finish` is
/// [`SpongeWitness::generate_on`]; `run`, `rerun`, `finish` writes the same words as two `generate_on` calls.
pub struct SpongeChain {
    lay: SpLay,
    rows: Vec<usize>,
    cont: Vec<bool>,
    inputs: Vec<[u64; STATE_LANES]>,
    outputs: Vec<[u64; STATE_LANES]>,
}

impl SpongeChain {
    /// P17's trace occupies one serial chain. If the unused STREAM suffix
    /// and all initial X words are zero, every other chain absorbs zero.
    /// The two long zero chains then have identical states at equal depth.
    /// Check actual input words before using this property.
    fn zero_suffix(stack: &[F64], base: usize, rows: &[usize]) -> Option<(Vec<[u64; STATE_LANES]>, Vec<[u64; STATE_LANES]>)> {
        if rows != cont_rows() {
            return None;
        }
        let stream = SP17.streams[0].checked_sub(base)?;
        let trace = MSG_LANES * TRACE_ROWS;
        let stream = stack.get(stream..stream + MSG_LANES * SPLIT)?;
        let x = SP17.x_base.checked_sub(base)?;
        let x = stack.get(x..x + (MSG_LANES << XL))?;
        let nonzero = |s: &[F64]| s.iter().fold(0u64, |a, b| a | b.0) != 0;
        if nonzero(&stream[trace..]) || nonzero(x) {
            return None;
        }
        let mut inputs = Vec::with_capacity(SP_ROWS);
        let mut outputs = Vec::with_capacity(SP_ROWS);
        let mut state = [0u64; STATE_LANES];
        for msg in stream[..trace].chunks_exact(MSG_LANES) {
            for (a, b) in state.iter_mut().zip(msg) {
                *a ^= b.0;
            }
            inputs.push(state);
            primitives::hash::keccak_f(&mut state);
            outputs.push(state);
        }
        state = [0; STATE_LANES];
        inputs.resize(SP_ROWS, state);
        primitives::hash::keccak_f(&mut state);
        outputs.resize(SP_ROWS, state);
        // Each chain starts with Keccak-f(0). At a continuation the input
        // is the previous output, since all 17 absorbed lanes are zero.
        for depth in 1..=KEY_LEAF_ROWS {
            let input = state;
            primitives::hash::keccak_f(&mut state);
            for start in KEY_LEAVES {
                inputs[start + depth] = input;
                outputs[start + depth] = state;
            }
        }
        Some((inputs, outputs))
    }

    /// Run the rows on the messages the stack holds and write `Y` (not `SP`).
    pub fn run(lay: &SpLay, stack: &mut [F64], rows: &[usize]) -> Self {
        Self::run_at(lay, stack, 0, rows)
    }

    /// Like [`Self::run`], operating on the upper stack slice `stack = &mut full_stack[base..]`.
    pub fn run_at(lay: &SpLay, stack: &mut [F64], base: usize, rows: &[usize]) -> Self {
        let n = lay.rows();
        assert!(base + stack.len() <= 1 << lay.stack_log, "stack slice within stack");
        assert!(rows.windows(2).all(|w| w[0] < w[1]), "contRows sorted, no repeats");
        assert!(rows.iter().all(|&x| (1..n).contains(&x)), "contRows in [1, 2^κ_s)");
        let mut cont = vec![false; n];
        rows.iter().for_each(|&x| cont[x] = true);
        if *lay == SP17 && let Some((inputs, outputs)) = Self::zero_suffix(stack, base, rows) {
            let c = Self { lay: *lay, rows: rows.to_vec(), cont, inputs, outputs };
            c.write_y_at(stack, base, 0);
            return c;
        }
        // lvm6 `sponge-wave`: the rows split into chains (a row that does not continue starts one), which are
        // independent; step `t` of every chain at least `t + 1` rows long is permuted together, `LANES` states at a
        // time (`keccak_f_many`, byte-identical to `keccak_f`). The long trace chain stays serial; the key-leaf
        // chains and the single rows go eight to a permutation.
        let mut inputs = vec![[0u64; STATE_LANES]; n];
        let mut outputs = vec![[0u64; STATE_LANES]; n];
        let mut chains: Vec<(usize, usize)> = Vec::new();
        for x in 0..n {
            if !cont[x] {
                chains.push((x, 1));
            } else {
                chains.last_mut().expect("row 0 starts a chain").1 += 1;
            }
        }
        // longest first: the chains still running at step `t` are a prefix
        chains.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
        let mut live = chains.len();
        let mut batch: Vec<[u64; STATE_LANES]> = Vec::with_capacity(chains.len());
        for t in 0..chains.first().map_or(0, |c| c.1) {
            while chains[live - 1].1 <= t {
                live -= 1;
            }
            batch.clear();
            for &(x0, _) in &chains[..live] {
                let x = x0 + t;
                let mut s = if t > 0 { outputs[x - 1] } else { [0; STATE_LANES] };
                for (l, w) in s.iter_mut().enumerate().take(MSG_LANES) {
                    *w ^= lay.msg_idx(x, l).map_or(0, |i| stack[i - base].0);
                }
                inputs[x] = s;
                batch.push(s);
            }
            if batch.len() == 1 {
                primitives::hash::keccak_f(&mut batch[0]);
            } else {
                primitives::hash::keccak_f_many(&mut batch);
            }
            for (&(x0, _), s) in chains[..live].iter().zip(&batch) {
                outputs[x0 + t] = *s;
            }
        }
        let c = Self { lay: *lay, rows: rows.to_vec(), cont, inputs, outputs };
        c.write_y_at(stack, base, 0);
        c
    }

    /// The chains of `parts` side by side, as rows `0, 1, …` of `lay` with `contRows` `rows`: a starting point for
    /// [`Self::rerun`] (which checks every row against the stack and permutes the ones that differ), e.g. shape B's
    /// two halves from the copies' P17 chains.
    pub fn joined(lay: &SpLay, parts: Vec<SpongeChain>, rows: &[usize]) -> Self {
        let n = lay.rows();
        assert!(rows.windows(2).all(|w| w[0] < w[1]), "contRows sorted, no repeats");
        assert!(rows.iter().all(|&x| (1..n).contains(&x)), "contRows in [1, 2^κ_s)");
        let mut cont = vec![false; n];
        rows.iter().for_each(|&x| cont[x] = true);
        let (mut inputs, mut outputs) = (Vec::with_capacity(n), Vec::with_capacity(n));
        for p in parts {
            inputs.extend(p.inputs);
            outputs.extend(p.outputs);
        }
        assert_eq!(inputs.len(), n, "the parts' rows fill the batch");
        Self { lay: *lay, rows: rows.to_vec(), cont, inputs, outputs }
    }

    /// The rows again on the messages the stack holds now: a row whose input is unchanged keeps its output (the
    /// permutation is a function), the others are wave-batched single-threaded via `keccak_f_many`; `Y` is written
    /// from the first changed row on.
    pub fn rerun(&mut self, stack: &mut [F64]) {
        self.rerun_at(stack, 0);
    }

    /// Like [`Self::rerun`], operating on the upper stack slice `stack = &mut full_stack[base..]`.
    pub fn rerun_at(&mut self, stack: &mut [F64], base: usize) {
        let lay = self.lay;
        assert!(base + stack.len() <= 1 << lay.stack_log, "stack slice within stack");
        let n = lay.rows();
        let mut dirty: Vec<(usize, usize)> = Vec::new();
        let mut first: Option<usize> = None;
        let mut x = 0usize;
        while x < n {
            let x0 = x;
            x += 1;
            while x < n && self.cont[x] {
                x += 1;
            }
            let end = x;
            for r in x0..end {
                let mut s = if self.cont[r] { self.outputs[r - 1] } else { [0; STATE_LANES] };
                for (l, w) in s.iter_mut().enumerate().take(MSG_LANES) {
                    *w ^= lay.msg_idx(r, l).map_or(0, |i| stack[i - base].0);
                }
                if s != self.inputs[r] {
                    first = Some(first.map_or(r, |f| f.min(r)));
                    dirty.push((r, end - r));
                    break;
                }
            }
        }
        if dirty.is_empty() {
            return;
        }
        // Longest dirty chain suffix first so chains still active at wave `t` form a prefix.
        dirty.sort_unstable_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
        let mut live = dirty.len();
        let mut batch: Vec<[u64; STATE_LANES]> = Vec::with_capacity(live);
        for t in 0..dirty[0].1 {
            while dirty[live - 1].1 <= t {
                live -= 1;
            }
            batch.clear();
            for &(r0, _) in &dirty[..live] {
                let r = r0 + t;
                let mut s = if self.cont[r] { self.outputs[r - 1] } else { [0; STATE_LANES] };
                for (l, w) in s.iter_mut().enumerate().take(MSG_LANES) {
                    *w ^= lay.msg_idx(r, l).map_or(0, |i| stack[i - base].0);
                }
                self.inputs[r] = s;
                batch.push(s);
            }
            if batch.len() == 1 {
                primitives::hash::keccak_f(&mut batch[0]);
            } else {
                primitives::hash::keccak_f_many(&mut batch);
            }
            for (&(r0, _), s) in dirty[..live].iter().zip(&batch) {
                self.outputs[r0 + t] = *s;
            }
        }
        if let Some(x) = first {
            self.write_y_at(stack, base, x);
        }
    }

    /// Reuse permutations the typed solve computed on X. A mismatch in any
    /// lane, including a changed preceding STREAM message, takes the normal
    /// rerun before any part of the chain or stack has been updated.
    pub fn rerun_linked_at(
        &mut self,
        stack: &mut [F64],
        base: usize,
        linked: &[r3core::LinkedSpongeRow],
    ) -> bool {
        if !self.matches_linked(stack, base, linked) {
            self.rerun_at(stack, base);
            return false;
        }
        if let Some(i) = linked.iter().enumerate().position(|(i, row)| row.input() != &self.inputs[SPLIT + i]) {
            for (j, row) in linked.iter().enumerate().skip(i) {
                self.inputs[SPLIT + j] = *row.input();
                self.outputs[SPLIT + j] = *row.output();
            }
            self.write_y_at(stack, base, SPLIT + i);
        }
        true
    }

    fn matches_linked(&self, stack: &[F64], base: usize, linked: &[r3core::LinkedSpongeRow]) -> bool {
        if self.lay != SP17 || linked.len() != SP_ROWS - SPLIT || base > SP17.streams[0]
            || stack.len() > (1 << SP17.stack_log) - base
        {
            return false;
        }
        let start = SP17.streams[0] - base;
        let Some(stream) = stack.get(start..start + MSG_LANES * SPLIT) else { return false };
        // Induct on the rows. The previous output is valid once that input
        // matched. STREAM is contiguous here, unlike the transposed X cells.
        let zero = [0u64; STATE_LANES];
        for (r, msg) in stream.chunks_exact(MSG_LANES).enumerate() {
            let prev = if self.cont[r] { &self.outputs[r - 1] } else { &zero };
            let old = &self.inputs[r];
            let mut diff = 0u64;
            for lane in 0..MSG_LANES {
                diff |= old[lane] ^ prev[lane] ^ msg[lane].0;
            }
            for lane in MSG_LANES..STATE_LANES {
                diff |= old[lane] ^ prev[lane];
            }
            if diff != 0 { return false; }
        }
        let Some(x) = stack.get(SP17.x_base - base..SP17.x_base - base + (MSG_LANES << XL)) else { return false };
        let mut last = &self.outputs[SPLIT - 1];
        for (i, row) in linked.iter().enumerate() {
            let prev = if self.cont[SPLIT + i] { last } else { &zero };
            let input = row.input();
            let mut diff = 0u64;
            for lane in 0..MSG_LANES {
                diff |= input[lane] ^ prev[lane] ^ x[(lane << XL) + i].0;
            }
            for lane in MSG_LANES..STATE_LANES {
                diff |= input[lane] ^ prev[lane];
            }
            if diff != 0 { return false; }
            last = row.output();
        }
        true
    }

    fn write_y_at(&self, stack: &mut [F64], base: usize, from: usize) {
        // lvm6 `y-blocks`: `Y` is lane-major (lane `l`'s rows contiguous), so 64 rows at a time, a lane's 64 words
        // after another's (the same words, written in another order)
        let n = self.outputs.len();
        for x0 in (from..n).step_by(64) {
            let rows = &self.outputs[x0..(x0 + 64).min(n)];
            for l in 0..STATE_LANES {
                let at = self.lay.y_idx(x0, l) - base;
                for (d, out) in stack[at..at + rows.len()].iter_mut().zip(rows) {
                    *d = F64(out[l]);
                }
            }
        }
    }

    /// The full-stack word range written by [`Self::finish`] (`SP`: only the `shape.slots()` active sub-slots,
    /// leaving spare sub-slots untouched for callers that pack other columns there).
    pub fn sp_range(&self) -> std::ops::Range<usize> {
        let n = self.lay.rows();
        let shape = Shape::new(n, self.lay.sp_depth);
        self.lay.sp_base..self.lay.sp_base + shape.slots() * n
    }

    /// Write leanVM's Keccak witness of the rows directly into the active `SP` subslice `block`
    /// (`&mut stack[self.sp_range()]`), without borrowing the rest of the stack or touching spare sub-slots.
    pub fn finish_into(self, block: &mut [F64]) -> SpongeWitness {
        let lay = self.lay;
        let n = lay.rows();
        let shape = Shape::new(n, lay.sp_depth);
        assert_eq!((shape.n_log(), shape.stack_log()), (lay.sp_log, lay.sp_mu()));
        assert_eq!(block.len(), shape.slots() * n, "SP active block length");
        let keccak = Witness::generate(shape, &self.inputs, block);
        SpongeWitness { rows: self.rows, cont: self.cont, keccak }
    }

    /// Write leanVM's Keccak witness of the rows into `SP`.
    pub fn finish(self, stack: &mut [F64]) -> SpongeWitness {
        let range = self.sp_range();
        self.finish_into(&mut stack[range])
    }
}

/// H6 shape B's `contRows` (SPEC-B §3.2): P17's rows in both halves, `rows ∪ (rows + 2^13)`.
pub fn cont_rows_b() -> Vec<usize> {
    let r = cont_rows();
    let mut v = r.clone();
    v.extend(r.iter().map(|&x| x + (1 << r3core::layout::HALF_LOG)));
    v
}
