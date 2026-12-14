//! The gathered pass: a few layers in one sweep of the buffer, one row group at a time.

use primitives::field::F64;
use primitives::stream::Stream;

use super::plan::Plan;
use super::scratch::{Line, with_scratch};
use super::source::Source;
use super::stage::{BATCH, Stage};
use super::twiddles::AdditiveNttF64;
use super::window::Window;

/// One gathered pass: layers `layer..layer + g` in one sweep of the buffer, one row group at a time.
///
/// - It owns the geometry of the pass: the group, block and task sizes, and how a finished group drains.
/// - It owns its [`Source`] and, for a lane-major message, its [`Stage`].
/// - [`GatheredPass::new`] computes the geometry, and [`GatheredPass::run`] sweeps the buffer once.
///
/// # Row groups
///
/// - A group takes rows `r + i * step`, for `i < 2^g`, of one layer-`layer` block.
/// - Here `step = 2^(log_d - layer - g)` and the residue `r < step`.
/// - Those are exactly the rows the next `g` layers pair with each other.
///
/// ```text
///     g = 2, a 16-row block, step = 4, residue r = 1:
///
///     rows:     0  1  2  3 |  4  5  6  7 |  8  9 10 11 | 12 13 14 15
///                  ^              ^              ^              ^
///     scratch:  [ row 1, row 5, row 9, row 13 ]   ->  a 4-row transform of its own
/// ```
///
/// # Why the twiddles still match
///
/// - At layer `layer`, a row's block index is `row >> (log_d - layer)`.
/// - The residue is below `step`, so that shift drops it.
/// - The scratch transform therefore takes the same twiddles as the full one.
///
/// # Tasks
///
/// - A task takes a range of residues, each over every block the buffer holds.
/// - With a message, it gathers the message's rows once, and every block transforms a copy of them.
/// - The message may be the buffer's block 0, so block 0 goes last.
/// - Tasks own disjoint residues, so no task reads rows another task writes.
///
/// # With a lane-major message
///
/// - Word `w` of message row `j` is word `j` of lane block `num_ntts - 1 - w`, and zero below the padding.
/// - A lane block's cache line holds [`BATCH`] consecutive rows, so a task takes that many residues.
/// - It goes one octet of lanes at a time, and the octet of the residues is 64 lanes of one transform.
/// - It transposes those lanes into a stage of `2^g` rows of 64 words, one line per residue.
/// - Each block transforms a copy of the stage and scatters it line by line.
pub(super) struct GatheredPass<'a> {
    src: Source<'a>,
    /// The transpose of a lane-major message, if the source is one.
    staging: Option<Stage<'a>>,
    layer: usize,
    g: usize,
    num_ntts: usize,
    /// The first block the buffer holds, and the blocks it holds from there.
    first_block: usize,
    blocks: std::ops::Range<usize>,
    /// Rows of a layer-`layer` block, and the rows between the rows of a group.
    block_rows: usize,
    step: usize,
    /// Words of a group's row, and of the group.
    width: usize,
    group_len: usize,
    /// Residues one task step takes, and the words of its stage.
    batch: usize,
    stage_len: usize,
    /// How a finished group drains: in pieces of `piece` words, `piece_stride` apart.
    piece: usize,
    piece_stride: usize,
    stream: bool,
    /// `wide-rows`: adjacent residues one group takes (1, or a power of two whose rows fill whole cache lines).
    wide: usize,
    phase: usize,
    /// Stage all octets of a `BATCH` into contiguous row-major tiles for contiguous 64B NT streaming writes.
    staged_rows: bool,
}

/// Move one dense row of n F64s. Source and destination must be
/// disjoint and valid for n words. Keep the variable-width row loop
/// inside the transform, including any partial line at its end.
#[inline(always)]
unsafe fn copy_row(dst: *mut F64, src: *const F64, n: usize) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    unsafe {
        use core::arch::x86_64::*;
        let mut j = 0;
        while n - j >= 32 {
            for k in [0, 8, 16, 24] {
                _mm512_storeu_si512(dst.add(j+k).cast(), _mm512_loadu_si512(src.add(j+k).cast()));
            }
            j += 32;
        }
        while n - j >= 8 {
            _mm512_storeu_si512(dst.add(j).cast(), _mm512_loadu_si512(src.add(j).cast()));
            j += 8;
        }
        if j < n {
            let mask = (1u8 << (n - j)) - 1;
            let x = _mm512_maskz_loadu_epi64(mask, src.add(j).cast());
            _mm512_mask_storeu_epi64(dst.add(j).cast(), mask, x);
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    unsafe {
        match n {
            8 => dst.copy_from_nonoverlapping(src, 8),
            16 => dst.copy_from_nonoverlapping(src, 16),
            24 => dst.copy_from_nonoverlapping(src, 24),
            32 => dst.copy_from_nonoverlapping(src, 32),
            48 => dst.copy_from_nonoverlapping(src, 48),
            64 => dst.copy_from_nonoverlapping(src, 64),
            _ => dst.copy_from_nonoverlapping(src, n),
        }
    }
}

impl<'a> GatheredPass<'a> {
    /// The geometry of the pass over layers `layer..layer + g` of `plan`, reading `src` and writing `win`.
    pub(super) fn new(plan: &Plan, win: &Window, layer: usize, g: usize, src: Source<'a>) -> Self {
        let (log_d, num_ntts) = (plan.log_d, win.num_ntts());
        // A group is 2^g rows, `step` rows apart, of a block of `block_rows` rows.
        let log_step = log_d - layer - g;
        let (rows, step, block_rows) = (1usize << g, 1usize << log_step, 1usize << (log_d - layer));
        // The blocks the buffer holds.
        let first_block = win.first_row() / block_rows;
        let blocks = first_block..first_block + (win.len() / num_ntts) / block_rows;
        // A lane-major group is either all octets packed row-contiguously (when `rows * BATCH * num_ntts <= L2_WORDS`)
        // for full contiguous cache-line streaming, or 64 lanes (one octet) at a time when wider.
        let staged = matches!(src, Source::Lanes(_));
        let l2_words = super::plan::l2_words();
        let staged_rows = staged && num_ntts.is_multiple_of(8) && rows * BATCH * num_ntts <= l2_words;
        let batch = if staged { BATCH } else { 1 };
        let width = if staged_rows {
            BATCH * num_ntts
        } else if staged {
            BATCH * 8
        } else {
            num_ntts
        };
        // A message that is not lane-major gathers into a stage of one group; replicas gather per block.
        let gathers = matches!(src, Source::Rows(_) | Source::InPlace);
        // `wide-rows`: rows `r .. r + wide` of a group index are adjacent in the buffer and pair with no row of each
        // other in these layers (they pair `step` rows apart), and a row's twiddles depend only on its block. So
        // `wide` adjacent residues are one group of `wide · num_ntts`-word rows: the same butterflies on the same
        // words. With `wide · num_ntts` a multiple of 8 and `r` a multiple of `wide`, every write-back is whole
        // aligned cache lines, which stream (no read for ownership of the 2^20 · 368-byte P17S codeword).
        // The first group starts at residue `phase`, the residue whose rows start on a cache line (the buffer need
        // not); the `wide` residues left over at the ends, `0 .. phase` and `step − wide + phase .. step`, are
        // transformed one by one by the last task step.
        let (wide, phase) = if gathers && (!num_ntts.is_multiple_of(8) || num_ntts == 32) && win.stream() {
            // Two 36-word rows suffice for alignment. Four cover an
            // even number of vectors and still fit in 288 KiB per tile.
            let w = if matches!(num_ntts, 32 | 36) && rows == 256 { 4 } else {
                8 / (num_ntts & num_ntts.wrapping_neg()).min(8)
            };
            let off = win.line_offset();
            let phase = (0..w).find(|&c| (off + (win.first_row() + c) * num_ntts).is_multiple_of(8));
            let wide_cap = l2_words.max(1 << 16);
            match phase {
                Some(c) if w <= step && rows * w * num_ntts <= wide_cap => (w, c),
                _ => (1, 0),
            }
        } else {
            (1, 0)
        };
        let width = width * wide;
        let group_len = rows * width;
        let stage_len = if staged || gathers { group_len } else { 0 };
        let staging = match src {
            Source::Lanes(lanes) => Some(Stage::new(lanes, log_step, block_rows, num_ntts)),
            _ => None,
        };
        // Whole aligned cache lines in every row stream out a line at a time; other rows are stored whole.
        let stream = win.streams_lines() || (wide > 1 && win.stream());
        let piece = if staged_rows {
            if stream { 8 } else { width }
        } else if staged || stream {
            8
        } else {
            width
        };
        let piece_stride = if staged && !staged_rows { num_ntts } else { piece };
        Self {
            src,
            staging,
            layer,
            g,
            num_ntts,
            first_block,
            blocks,
            block_rows,
            step,
            width,
            group_len,
            batch,
            stage_len,
            piece,
            piece_stride,
            stream,
            wide,
            phase,
            staged_rows,
        }
    }

    /// Sweep the buffer once, one task per range of residues.
    pub(super) fn run(&self, ntt: &AdditiveNttF64, win: &mut Window) {
        let base = win.base();
        let win = &*win;
        parallel::for_each_chunk(self.step / (self.batch * self.wide), |lo, hi| {
            with_scratch(self.stage_len + self.group_len, |all| {
                let (stage, scratch) = all.split_at_mut(self.stage_len);
                // One fence at the end of the task covers all its streaming stores.
                let stream = self.stream.then(Stream::new);
                let stream = stream.as_ref();
                for t in lo..hi {
                    match &self.staging {
                        Some(staging) if self.staged_rows => {
                            let r = t * self.batch;
                            staging.fill_rows(stage, r);
                            for block in self.blocks.clone().rev() {
                                let dst = win.row(self.block_rows, block, r);
                                self.group(ntt, scratch, stream, win, base, block, r, Some(&*stage), dst, self.width);
                            }
                        }
                        Some(staging) => {
                            let r = t * self.batch;
                            let mut first = 0;
                            if let Source::Lanes(lanes) = self.src
                                && self.num_ntts == 48 && lanes.n_lanes == 43
                            {
                                self.leading_three(ntt, stage, scratch, stream, win, base, r, lanes.words);
                                first = 1;
                            }
                            for octet in first..self.num_ntts / 8 {
                                staging.fill(stage, r, octet);
                                for block in self.blocks.clone().rev() {
                                    let dst = win.row(self.block_rows, block, r) + 8 * octet;
                                    self.group(ntt, scratch, stream, win, base, block, r, Some(&*stage), dst, self.width);
                                }
                            }
                        }
                        _ if self.phase > 0 && t + 1 == self.step / self.wide => {
                            // The leftover residues, one row width each, stored plainly.
                            let w = self.num_ntts;
                            for r in (0..self.phase).chain(self.step - self.wide + self.phase..self.step) {
                                self.one(ntt, &mut stage[..self.group_len / self.wide], &mut scratch[..self.group_len / self.wide], None, win, base, r, w);
                            }
                        }
                        _ => {
                            let r = t * self.wide + self.phase;
                            self.one(ntt, stage, scratch, stream, win, base, r, self.width);
                        }
                    }
                }
            });
        });
    }

    /// The first P17S octet is [0, 0, 0, 0, 0, lane42, lane41, lane40].
    /// Each column transforms independently and zero stays zero. Run just
    /// three vectors of eight residues, transposing at the drain so that
    /// both the deferred store and the deep pass see ordinary padded rows.
    #[allow(clippy::too_many_arguments)]
    fn leading_three(
        &self,
        ntt: &AdditiveNttF64,
        stage: &mut [F64],
        scratch: &mut [F64],
        stream: Option<&Stream>,
        win: &Window,
        base: parallel::SendPtr<F64>,
        r: usize,
        msg: &[F64],
    ) {
        const WIDTH: usize = 3 * BATCH;
        const { assert!(BATCH == 8) };
        let (stage, spare) = stage.split_at_mut(WIDTH << self.g);
        // g >= 1, so the unused five columns leave at least 80 words.
        let tile = &mut spare[..64];
        let scratch = &mut scratch[..stage.len()];
        for (i, row) in stage.chunks_exact_mut(WIDTH).enumerate() {
            for (j, col) in row.chunks_exact_mut(BATCH).enumerate() {
                let start = (42 - j) * self.block_rows + r + i * self.step;
                col.copy_from_slice(&msg[start..][..BATCH]);
            }
        }
        for block in self.blocks.clone().rev() {
            let dst = win.row(self.block_rows, block, r);
            ntt.run_layers(scratch, Some(stage), self.layer + self.g, WIDTH, self.layer, self.layer, block, None);
            for (i, row) in scratch.chunks_exact(WIDTH).enumerate() {
                #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
                {
                    use primitives::simd::{from_words, load, store, transpose8};
                    let z = from_words([0; 8]);
                    let cols = transpose8([z, z, z, z, z, load(row, 0), load(row, 1), load(row, 2)]);
                    for (s, v) in cols.into_iter().enumerate() {
                        store(tile, s, v);
                    }
                }
                #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
                for (s, line) in tile.chunks_exact_mut(8).enumerate() {
                    line[..5].fill(F64::ZERO);
                    line[5..].copy_from_slice(&[row[s], row[8 + s], row[16 + s]]);
                }
                for (s, line) in tile.chunks_exact(8).enumerate() {
                    // SAFETY: r..r+8 are this task's residues below step.
                    // This writes only their first octet, inside the block.
                    // Streaming requires an aligned window. Each row and
                    // the spare tile start on whole cache lines in that case.
                    unsafe {
                        let at = base.add(dst + (i * self.step + s) * self.num_ntts);
                        match stream {
                            Some(t) => t.copy_lines(at.cast::<Line>(), &primitives::cast_slice::<F64, Line>(line)[0]),
                            None => at.copy_from_nonoverlapping(line.as_ptr(), 8),
                        }
                    }
                }
            }
        }
    }

    /// Gather (if the rows come from a message) and transform the group of `width`-word rows from residue `r` on,
    /// in every block.
    #[inline(always)]
    fn one(
        &self,
        ntt: &AdditiveNttF64,
        stage: &mut [F64],
        scratch: &mut [F64],
        stream: Option<&Stream>,
        win: &Window,
        base: parallel::SendPtr<F64>,
        r: usize,
        width: usize,
    ) {
        let msg = self.message_rows(base, win, r);
        if let Some(msg) = msg {
            self.gather(stage, msg, width);
        }
        for block in self.blocks.clone().rev() {
            let dst = win.row(self.block_rows, block, r);
            let from = msg.map(|_| &*stage);
            self.group(ntt, scratch, stream, win, base, block, r, from, dst, width);
        }
    }

    /// The first word of residue `r`'s rows in the message, or `None` if the blocks hold their own rows.
    fn message_rows(&self, base: parallel::SendPtr<F64>, win: &Window, r: usize) -> Option<*const F64> {
        let first = win.row(self.block_rows, self.first_block, r);
        match self.src {
            Source::Rows(msg) => Some(msg.as_ptr().wrapping_add(first)),
            Source::InPlace => Some(base.0.cast_const().wrapping_add(first)),
            Source::Replicas | Source::Lanes(_) => None,
        }
    }

    /// Copy the group's rows, `step` rows apart from `src` on, into `dst`.
    #[inline(always)]
    fn gather(&self, dst: &mut [F64], src: *const F64, width: usize) {
        let (num_ntts, step) = (self.num_ntts, self.step);
        for (i, dst) in dst.chunks_exact_mut(width).enumerate() {
            // SAFETY:
            // - The message and the buffer both cover every row addressed here.
            // - Tasks own disjoint residues, so no other task writes these rows.
            // - Block 0 is written last, after every read of the message in it.
            unsafe { copy_row(dst.as_mut_ptr(), src.add(i * step * num_ntts), width) };
        }
    }

    /// Transform residue `r`'s group as layer-`layer` block `block`, and send it back to word `dst` on.
    ///
    /// The rows are `from` the stage, or gathered from the block's own rows of the buffer.
    #[inline(always)]
    fn group(
        &self,
        ntt: &AdditiveNttF64,
        scratch: &mut [F64],
        stream: Option<&Stream>,
        win: &Window,
        base: parallel::SendPtr<F64>,
        block: usize,
        r: usize,
        from: Option<&[F64]>,
        dst: usize,
        width: usize,
    ) {
        let (layer, g, num_ntts, step) = (self.layer, self.g, self.num_ntts, self.step);
        if from.is_none() {
            // Replicas: each block transforms its own rows of the buffer.
            self.gather(
                scratch,
                base.0.cast_const().wrapping_add(win.row(self.block_rows, block, r)),
                width,
            );
        }
        ntt.run_layers(scratch, from, layer + g, width, layer, layer, block, None);
        // The leftover residues of a `wide` pass are narrower than the pass's rows and stored whole.
        let (piece, piece_stride) = if width == self.width { (self.piece, self.piece_stride) } else { (width, width) };
        // Write the group back: scratch row `i` lands `i * step` rows after word `dst`, in pieces of `piece` words
        // `piece_stride` apart. A streaming write moves whole aligned cache lines: `piece` is then 8.
        // Adjacent pieces cover the row. Drain the entire row in one
        // operation instead of rediscovering alignment for each line.
        if piece == piece_stride && width.is_multiple_of(piece) {
            for (i, row) in scratch.chunks_exact(width).enumerate() {
                // SAFETY: this is the union of the same consecutive pieces
                // as below, disjoint from scratch and from all other tasks.
                unsafe {
                    let at = base.add(dst + i * step * num_ntts);
                    match stream {
                        Some(s) => s.copy_uninit(at, row),
                        None => copy_row(at, row.as_ptr(), width),
                    }
                }
            }
            return;
        }
        // A staged octet has exactly eight full cache lines, one per
        // residue. Keep their strided addresses but expose the trip count.
        if width == 64 && piece == 8 {
            for (i, row) in scratch.chunks_exact(64).enumerate() {
                for k in 0..8 {
                    let line = &row[k * 8..k * 8 + 8];
                    // SAFETY: same pieces, stride and alignment as below.
                    unsafe {
                        let at = base.add(dst + i * step * num_ntts + k * piece_stride);
                        match stream {
                            Some(s) => s.copy_lines(at.cast::<Line>(), &primitives::cast_slice::<F64, Line>(line)[0]),
                            None => at.copy_from_nonoverlapping(line.as_ptr(), 8),
                        }
                    }
                }
            }
            return;
        }
        for (i, row) in scratch.chunks_exact(width).enumerate() {
            for (k, piece) in row.chunks_exact(piece).enumerate() {
                // SAFETY:
                // - The group lies inside the buffer, so every piece is in bounds, and line-aligned when streamed.
                // - Only this group's task writes these rows of the buffer.
                unsafe {
                    let at = base.add(dst + i * step * num_ntts + k * piece_stride);
                    match stream {
                        Some(s) => s.copy_lines(at.cast::<Line>(), &primitives::cast_slice::<F64, Line>(piece)[0]),
                        None => at.copy_from_nonoverlapping(piece.as_ptr(), piece.len()),
                    }
                }
            }
        }
    }
}
