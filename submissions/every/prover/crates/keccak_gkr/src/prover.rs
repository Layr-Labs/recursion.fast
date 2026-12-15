//! The layer prover.
//!
//! One layer makes three passes over the bits of the states it reduces to:
//!
//! 1. the product polynomial, before its evaluation point `s` is known;
//! 2. the first sumcheck rounds, over the packs of half a block, as sums of bit-level products;
//! 3. one field element per half block and position, for the rounds that remain.
//!
//! From `s` on, everything stays in the power basis of `s` ([`crate::power`]) until the tables
//! are down to one row, which takes a pass over them per two rounds ([`Round::pass`]).

use primitives::field::{F128, F128Unreduced};
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni",
    not(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))
))]
use primitives::field::{F128x8, Prod8};
use primitives::hash::positions::row_positions;
use primitives::multilinear::{eq_table, interp, poly_eval};
use primitives::transcript::ProverState;
use verifier::keccak::{BITS, LOCAL_BITS, along, linear_transpose};

use crate::basis::{PolyEval, add_mul};
#[allow(unused_imports)]
use crate::kernels::{GROUP, MIXED, PACKS, SKIP, SkipBlock, TERNARY, embed, mixed_points, products, slot};
use crate::power::{Element, PowerField, get, set};
use crate::protocol::{Claim, chi_weights, mu_at};
use crate::witness::{LayerScratch, Shape, Witness, transpose64, words};
use verifier::keccak::PRODUCT_BITS;

/// The pattern index of a binary assignment.
fn ternary(b: usize) -> usize {
    (0..SKIP).fold(0, |acc, k| acc + (b >> k & 1) * 3usize.pow(k as u32))
}

/// Digits a weight splits into, and the values of one.
const DIGIT_BITS: usize = 8;
const DIGITS: usize = 128 / DIGIT_BITS;
// `add_rows` sums a digit's buckets into its two nibbles.
const _: () = assert!(DIGIT_BITS == 8);
/// The bits of a block position's products, 48 to each pack.
pub(crate) const PAYLOAD_BITS: usize = 48 * PACKS;
/// The packs of a part of a block position, and the words of their products: with AVX2 the whole
/// position, three registers with AVX-512 and six without; elsewhere a quarter, a block's worth of
/// which stays in cache.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
const PART: usize = PACKS;
#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
const PART: usize = 8;
const PART_WORDS: usize = 48 * PART / 64;
// `pack` reads four products to three words and `add` XORs whole vectors, so `PART` divides by four
// and `PART_WORDS` by each arm's lane count. A `PART` that broke either would drop products or store
// past the array rather than fail to build.
const _: () = assert!(PART.is_multiple_of(4));
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
const _: () = assert!(PART_WORDS.is_multiple_of(8));
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", not(target_feature = "avx512f")))]
const _: () = assert!(PART_WORDS.is_multiple_of(4));
#[cfg(target_arch = "aarch64")]
const _: () = assert!(PART_WORDS.is_multiple_of(2));

/// The products of a part of a block position's packs, 48 bits each, grouped while every digit
/// of the weights groups the block's positions.
#[derive(Clone, Copy)]
#[cfg_attr(all(target_arch = "x86_64", target_feature = "avx512f"), repr(C, align(64)))]
#[cfg_attr(not(all(target_arch = "x86_64", target_feature = "avx512f")), repr(C, align(16)))]
struct Part([u64; PART_WORDS]);

impl Part {
    const ZERO: Self = Self([0; PART_WORDS]);

    /// Product `q` at bits `48 * q ..`: four products to three words.
    #[inline(always)]
    fn pack(products: &[u64; PART]) -> Self {
        let mut out = [0u64; PART_WORDS];
        for (out, p) in out.as_chunks_mut::<3>().0.iter_mut().zip(products.as_chunks::<4>().0) {
            *out = [p[0] | p[1] << 48, p[1] >> 16 | p[2] << 32, p[2] >> 32 | p[3] << 16];
        }
        Self(out)
    }

    #[inline(always)]
    fn add(&mut self, other: &Self) {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        // SAFETY: both parts are three registers, aligned to 64, and AVX-512 is enabled at compile time.
        unsafe {
            use core::arch::x86_64::*;
            let (dst, src) = (
                self.0.as_mut_ptr().cast::<__m512i>(),
                other.0.as_ptr().cast::<__m512i>(),
            );
            for i in 0..PART_WORDS / 8 {
                let x = _mm512_xor_si512(
                    _mm512_load_si512(dst.add(i).cast()),
                    _mm512_load_si512(src.add(i).cast()),
                );
                _mm512_store_si512(dst.add(i).cast(), x);
            }
        }
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", not(target_feature = "avx512f")))]
        // SAFETY: both parts are six registers, and AVX2 is enabled at compile time.
        unsafe {
            use core::arch::x86_64::*;
            let (dst, src) = (self.0.as_mut_ptr(), other.0.as_ptr());
            for i in (0..PART_WORDS).step_by(4) {
                let (d, s) = (dst.add(i).cast::<__m256i>(), src.add(i).cast::<__m256i>());
                _mm256_storeu_si256(d, _mm256_xor_si256(_mm256_loadu_si256(d), _mm256_loadu_si256(s)));
            }
        }
        // Left to itself, the compiler XORs the words in general registers.
        #[cfg(target_arch = "aarch64")]
        // SAFETY: both parts are six words, and aarch64 always has NEON.
        unsafe {
            use core::arch::aarch64::*;
            let (dst, src) = (self.0.as_mut_ptr(), other.0.as_ptr());
            for i in (0..PART_WORDS).step_by(2) {
                vst1q_u64(dst.add(i), veorq_u64(vld1q_u64(dst.add(i)), vld1q_u64(src.add(i))));
            }
        }
        #[cfg(not(any(all(target_arch = "x86_64", target_feature = "avx2"), target_arch = "aarch64")))]
        for (x, y) in self.0.iter_mut().zip(&other.0) {
            *x ^= y;
        }
    }
}

/// Digit `d` of a weight.
#[inline(always)]
fn digit(weight: F128, d: usize) -> usize {
    let w = weight.to_limbs();
    (w[d / 8] >> (DIGIT_BITS * (d % 8))) as usize & ((1 << DIGIT_BITS) - 1)
}

/// The positions grouped by each digit of their weight: those whose digit `d` is `v` are
/// `order[d][starts[d][v]..starts[d][v + 1]]`.
struct Groups {
    order: Vec<[u16; BITS]>,
    starts: Vec<[u16; (1 << DIGIT_BITS) + 1]>,
}

impl Groups {
    fn new(weights: &[F128]) -> Self {
        let mut order = vec![[0u16; BITS]; DIGITS];
        let mut starts = vec![[0u16; (1 << DIGIT_BITS) + 1]; DIGITS];
        for (d, (order, starts)) in order.iter_mut().zip(&mut starts).enumerate() {
            let digits: Vec<usize> = weights[..BITS].iter().map(|&w| digit(w, d)).collect();
            for &v in &digits {
                starts[v + 1] += 1;
            }
            for v in 0..1 << DIGIT_BITS {
                starts[v + 1] += starts[v];
            }
            let mut next = *starts;
            for (p, &v) in digits.iter().enumerate() {
                order[next[v] as usize] = p as u16;
                next[v] += 1;
            }
        }
        Self { order, starts }
    }

    /// `sum over positions of weight[j] (x) payloads[j]` into `rows`: row `DIGIT_BITS * d + i`
    /// sums the payloads whose weight has that bit set. Each group is summed in registers, so
    /// the payloads are only read, then added into the sums of its value's low nibble and of its
    /// high one, the latter kept in registers; those make the rows of the digit's low bits and of
    /// its high bits.
    fn add_rows(&self, payloads: &[Part; BITS], rows: &mut [Part; 128]) {
        for (rows, (order, starts)) in rows
            .as_chunks_mut::<DIGIT_BITS>()
            .0
            .iter_mut()
            .zip(self.order.iter().zip(&self.starts))
        {
            let mut low = [Part::ZERO; 16];
            let mut high: [Part; 16] = std::array::from_fn(|h| {
                let mut nibble = Part::ZERO;
                for (l, low) in low.iter_mut().enumerate() {
                    let v = 16 * h + l;
                    let mut acc = Part::ZERO;
                    for &p in &order[starts[v] as usize..starts[v + 1] as usize] {
                        // SAFETY: `order` holds positions.
                        acc.add(unsafe { payloads.get_unchecked(p as usize) });
                    }
                    nibble.add(&acc);
                    low.add(&acc);
                }
                nibble
            });
            for (sums, rows) in [&mut low, &mut high].into_iter().zip(rows.as_chunks_mut::<4>().0) {
                // Bit `i` of the nibble: the sums whose value has it, then fold it away.
                for (i, row) in rows.iter_mut().enumerate().rev() {
                    let (low, high) = sums[..2 << i].split_at_mut(1 << i);
                    let mut acc = Part::ZERO;
                    for (low, high) in low.iter_mut().zip(&*high) {
                        acc.add(high);
                        low.add(high);
                    }
                    *row = acc;
                }
            }
        }
    }
}

struct Layer<'a> {
    witness: &'a Witness,
    /// The round whose `chi` each segment's claim is on.
    rounds: Vec<usize>,
}

/// A row of a table in the power basis: two words per position, laid out by word.
const ROW: usize = 2 * BITS;

impl<'a> Layer<'a> {
    /// The blocks a segment's tasks walk: those written, then the padding block once, standing
    /// for every block after them.
    fn held(&self) -> usize {
        let written = self.witness.written();
        written + usize::from(written < self.witness.shape.n_blocks())
    }

    /// Task `held * segment + g`, as `(segment, g, block)`.
    fn block<'b>(&'b self, task: usize, layers: &'b mut LayerScratch) -> (usize, usize, &'b [u64]) {
        let (segment, g) = (task / self.held(), task % self.held());
        (segment, g, self.witness.layer_in(self.rounds[segment], g, layers))
    }

    fn n_tasks(&self) -> usize {
        self.rounds.len() * self.held()
    }

    /// Each task's weight in `eq`, a table over the blocks then the segment: the padding block's
    /// is the sum over the blocks it stands for.
    fn task_weights(&self, eq: &[F128]) -> Vec<F128> {
        let nb = self.witness.shape.n_blocks();
        let mut weights: Vec<_> = (0..self.n_tasks())
            .map(|task| {
                let (segment, g) = (task / self.held(), task % self.held());
                let eq = &eq[nb * segment..][..nb];
                if g < self.witness.written() {
                    eq[g]
                } else {
                    eq[g..].iter().sum()
                }
            })
            .collect();
        self.witness.merge_zero_weights(&mut weights, 0);
        weights
    }

    /// Per pack `q` of a block, the coefficients of
    /// `sum over blocks and positions of eq(point[5..], block) * weights[j] * product(q, j)`,
    /// where the product is `ones * u[j] + (ones + u[j + 1]) * u[j + 2]` on embeddings, the
    /// unprojected `chi`.
    ///
    /// Nothing here knows where the polynomials will be evaluated, so each product meets its
    /// weight bit by bit. The position weights are the same in every block, so a block's sum
    /// over positions is taken bit by bit, by GFNI outer products where they are compiled
    /// (`products_gfni`) and by digit buckets elsewhere ([`Groups`]); only that sum meets
    /// the block's weight, as field elements.
    fn pack_products(&self, claim: &Claim) -> Vec<[F128; PRODUCT_BITS]> {
        cfg_select! {
            all(target_arch = "x86_64", target_feature = "avx2", target_feature = "gfni") => {
                self.pack_products_gfni(claim)
            }
            _ => self.pack_products_buckets(claim),
        }
    }

    /// [`Self::pack_products`] by GFNI outer products (`products_gfni`): the same sums.
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "gfni"))]
    fn pack_products_gfni(&self, claim: &Claim) -> Vec<[F128; PRODUCT_BITS]> {
        use crate::products_gfni::ProductSums;
        let weights = self.task_weights(&eq_table(&claim.point[SKIP + 1..]));
        let kernel = ProductSums::new(&claim.weights);
        #[cfg(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
        let flat = {
            use crate::products_gfni::WeightedAcc;
            let sums = parallel::map_reduce_with_state(
                self.n_tasks(),
                || (kernel.scratch(), LayerScratch::default()),
                WeightedAcc::zero,
                |(scratch, layers), sums, task| {
                    let w = weights[task];
                    if w.is_zero() {
                        return;
                    }
                    // lvm6 `gated-fill`: on the first layer, the tree fill may still be finishing this block.
                    crate::witness::gate_wait(task % self.held());
                    let (_, _, block) = self.block(task, layers);
                    kernel.block_sums_weighted(scratch, block, w, sums);
                },
                |mut a, b| {
                    a.merge(&b);
                    a
                },
            );
            sums.unpack(&kernel)
        };
        #[cfg(not(all(target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq")))]
        let flat = {
            const VEC_LEN: usize = PAYLOAD_BITS / 8;
            let sums = parallel::map_reduce_with_state(
                self.n_tasks(),
                || (kernel.scratch(), LayerScratch::default()),
                || vec![Prod8::ZERO; VEC_LEN],
                |(scratch, layers), sums, task| {
                    let wt = weights[task];
                    if wt.is_zero() {
                        return;
                    }
                    let (_, _, block) = self.block(task, layers);
                    let w = F128x8::splat(wt);
                    kernel.block_sums(scratch, block);
                    for (sum, chunk) in sums.iter_mut().zip(scratch.out.as_chunks::<8>().0) {
                        let vals = std::array::from_fn(|k| F128::from_limbs(chunk[k]));
                        *sum ^= w.mul_unreduced(F128x8::from_array(&vals));
                    }
                },
                |mut a, b| {
                    for (x, y) in a.iter_mut().zip(b) {
                        *x ^= y;
                    }
                    a
                },
            );
            let mut flat = Vec::with_capacity(PAYLOAD_BITS);
            for s in sums {
                flat.extend_from_slice(&s.reduce_lanes().to_array());
            }
            flat
        };
        crate::products_gfni::coefficients(&flat)
    }

    /// [`Self::pack_products`] by digit buckets: the block's positions grouped by each digit of
    /// their weight ([`Groups`]), a part of the packs at a time. The GFNI form's test oracle.
    #[cfg_attr(
        all(target_arch = "x86_64", target_feature = "avx2", target_feature = "gfni"),
        allow(dead_code)
    )]
    fn pack_products_buckets(&self, claim: &Claim) -> Vec<[F128; PRODUCT_BITS]> {
        let weights = self.task_weights(&eq_table(&claim.point[SKIP + 1..]));
        let groups = Groups::new(&claim.weights);
        let sums = parallel::map_reduce_with_state(
            self.n_tasks(),
            || {
                (
                    vec![[Part::ZERO; BITS]; PACKS / PART],
                    vec![[Part::ZERO; 128]; PACKS / PART],
                    LayerScratch::default(),
                )
            },
            || vec![F128Unreduced::ZERO; PAYLOAD_BITS],
            |(payloads, rows, layers), sums, task| {
                if weights[task].is_zero() { return; }
                let (_, _, block) = self.block(task, layers);
                for r in 0..5 {
                    for z in 0..64 {
                        let js = row_positions(r, z);
                        let e: [[u32; PACKS]; 5] = std::array::from_fn(|x| embed(words(block, js[x])));
                        for x in 0..5 {
                            let p = products(&e[x], &e[(x + 1) % 5], &e[(x + 2) % 5]);
                            for (q, part) in payloads.iter_mut().enumerate() {
                                part[js[x]] = Part::pack(p[PART * q..][..PART].try_into().unwrap());
                            }
                        }
                    }
                }
                for (payloads, rows) in payloads.iter().zip(rows.iter_mut()) {
                    groups.add_rows(payloads, rows);
                }
                // Row `r` holds bit `r` of each payload bit's weighted sum: transposed, they are
                // field elements, which the block's weight multiplies.
                let mut columns = [[0u64; 64]; 2];
                for m in 0..PAYLOAD_BITS / 64 {
                    let (q, w) = (m / PART_WORDS, m % PART_WORDS);
                    for (k, column) in columns.iter_mut().enumerate() {
                        for (b, word) in column.iter_mut().enumerate() {
                            *word = rows[q][64 * k + b].0[w];
                        }
                        transpose64(column);
                    }
                    for (t, sum) in sums[64 * m..][..64].iter_mut().enumerate() {
                        *sum ^= weights[task].mul_unreduced(F128::new(columns[0][t], columns[1][t]));
                    }
                }
            },
            |mut a, b| {
                for (x, y) in a.iter_mut().zip(b) {
                    *x ^= y;
                }
                a
            },
        );
        (0..PACKS)
            .map(|q| std::array::from_fn(|c| sums[48 * q + c].reduce()))
            .collect()
    }

    /// The layer's summand at `s`, extended over the packs of a group and summed over the groups:
    /// for every point `p` of `{0, 1, infinity}^SKIP`,
    /// `sum over groups of eq(point[SKIP..], group) * Q(p, group)`.
    ///
    /// A point at infinity in some variable keeps only the product `u[j + 1] * u[j + 2]`, summed
    /// here. A binary one is a pack, whose sum `binary` already holds. The packs of the padding
    /// block are all equal, so their extension vanishes there.
    fn skip_sums(
        &self,
        claim: &Claim,
        weights: &[Element],
        field: &PowerField,
        _s: F128,
        binary: &[F128; GROUP],
    ) -> Vec<F128> {
        let zero = self.witness.zero_blocks();
        let nb = self.witness.shape.n_blocks();
        // Within an all-zero input block, every pack is the same in
        // every round. Its extension at any mixed point has a zero
        // difference factor. Binary points were handled by pack_products.
        let groups: Vec<Element> = eq_table(&claim.point[SKIP..])
            .iter().enumerate()
            .map(|(i, &e)| if zero != 0 && zero >> ((i / 2) & (nb - 1)) & 1 != 0 {
                [0; 2]
            } else {
                field.to_poly(e)
            })
            .collect();
        let written = self.witness.written();
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "avx512bw",
            target_feature = "avx512vbmi",
            target_feature = "gfni",
            target_feature = "vpclmulqdq"
        ))]
        let mixed = {
            let total_tasks = self.rounds.len() * written;
            if total_tasks >= 128 {
                let skip_weights = crate::skip_gfni::batch4::SkipBlock4::prep_weights(weights);
                let n_batches = total_tasks.div_ceil(4);
                parallel::map_reduce_with_state(
                    n_batches,
                    || {
                        let sb = crate::skip_gfni::batch4::SkipBlock4::with_weights(std::sync::Arc::clone(&skip_weights));
                        (sb, [LayerScratch::default(), LayerScratch::default(), LayerScratch::default(), LayerScratch::default()])
                    },
                    crate::skip_gfni::batch4::MixedAcc4::zero,
                    |(skip, [s0, s1, s2, s3]), total, batch| {
                        // Reverse the middle of three scans: start with the end of the
                        // preceding product pass, then leave its beginning hot for RowMaps.
                        let base = (n_batches - 1 - batch) * 4;
                        let mut gs = [[0u64; 2]; 8];
                        let mut any = false;
                        let mut valid_task = 0usize;
                        let mut idxs = [0usize; 4];
                        for b in 0..4 {
                            let task = base + b;
                            if task < total_tasks {
                                let (segment, g) = (task / written, task % written);
                                let row = g + nb * segment;
                                let g0 = groups[2 * row];
                                let g1 = groups[2 * row + 1];
                                if g0 != [0; 2] || g1 != [0; 2] {
                                    gs[2 * b] = g0;
                                    gs[2 * b + 1] = g1;
                                    any = true;
                                }
                                idxs[b] = task;
                                valid_task = task;
                            }
                        }
                        if !any {
                            return;
                        }
                        for b in 0..4 {
                            if base + b >= total_tasks {
                                idxs[b] = valid_task;
                            }
                        }
                        let b0 = self.witness.layer_in(self.rounds[idxs[0] / written], idxs[0] % written, s0);
                        let b1 = self.witness.layer_in(self.rounds[idxs[1] / written], idxs[1] % written, s1);
                        let b2 = self.witness.layer_in(self.rounds[idxs[2] / written], idxs[2] % written, s2);
                        let b3 = self.witness.layer_in(self.rounds[idxs[3] / written], idxs[3] % written, s3);
                        skip.run_and_accum4([b0, b1, b2, b3], gs, total);
                    },
                    |mut a, b| {
                        a.merge(&b);
                        a
                    },
                )
                .finish()
            } else {
                let skip_weights = SkipBlock::prep_weights(weights);
                parallel::map_reduce_with_state(
                    total_tasks,
                    || {
                        let sb = SkipBlock::with_weights(std::sync::Arc::clone(&skip_weights));
                        (sb, LayerScratch::default())
                    },
                    crate::skip_gfni::MixedAcc::zero,
                    |(skip, layers), total, task| {
                        let task = total_tasks - 1 - task;
                        let (segment, g) = (task / written, task % written);
                        let row = g + nb * segment;
                        if groups[2 * row] == [0; 2] && groups[2 * row + 1] == [0; 2] { return; }
                        let block = self.witness.layer_in(self.rounds[segment], g, layers);
                        skip.run_and_accum(block, groups[2 * row], groups[2 * row + 1], total);
                    },
                    |mut a, b| {
                        a.merge(&b);
                        a
                    },
                )
                .finish()
            }
        };
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "gfni",
            target_feature = "vpclmulqdq",
            not(all(target_feature = "avx512bw", target_feature = "avx512vbmi"))
        ))]
        let mixed = {
            let skip_weights = SkipBlock::prep_weights(weights);
            parallel::map_reduce_with_state(
                self.rounds.len() * written,
                || {
                    let sb = SkipBlock::with_weights(std::sync::Arc::clone(&skip_weights));
                    (sb, LayerScratch::default())
                },
                crate::skip_gfni::MixedAcc::zero,
                |(skip, layers), total, task| {
                    let task = self.rounds.len() * written - 1 - task;
                    let (segment, g) = (task / written, task % written);
                    let row = g + nb * segment;
                    if groups[2 * row] == [0; 2] && groups[2 * row + 1] == [0; 2] { return; }
                    let block = self.witness.layer_in(self.rounds[segment], g, layers);
                    skip.run_and_accum(block, groups[2 * row], groups[2 * row + 1], total);
                },
                |mut a, b| {
                    a.merge(&b);
                    a
                },
            )
            .finish()
        };
        #[cfg(not(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "gfni",
            target_feature = "vpclmulqdq"
        )))]
        let mixed = {
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "gfni"))]
            let skip_weights = SkipBlock::prep_weights(weights);
            parallel::map_reduce_with_state(
                self.rounds.len() * written,
                || {
                    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "gfni"))]
                    let sb = SkipBlock::with_weights(std::sync::Arc::clone(&skip_weights));
                    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "gfni")))]
                    let sb = SkipBlock::new(weights);
                    (sb, LayerScratch::default())
                },
                || vec![[0u64; 5]; MIXED],
                |(skip, layers), total, task| {
                    let (segment, g) = (task / written, task % written);
                    let row = g + nb * segment;
                    if groups[2 * row] == [0; 2] && groups[2 * row + 1] == [0; 2] { return; }
                    let block = self.witness.layer_in(self.rounds[segment], g, layers);
                    skip.run(block);
                    for half in 0..2 {
                        if groups[2 * row + half] == [0; 2] { continue; }
                        for (i, total) in total.iter_mut().enumerate() {
                            add_mul(total, &skip.get(slot(half, i)), &groups[2 * row + half]);
                        }
                    }
                },
                |mut a, b| {
                    for (x, y) in a.iter_mut().zip(b) {
                        for (x, y) in x.iter_mut().zip(y) {
                            *x ^= y;
                        }
                    }
                    a
                },
            )
        };
        let mut sums = vec![F128::ZERO; TERNARY];
        for (slot, p) in mixed_points().into_iter().enumerate() {
            sums[p] = field.eval5(&mixed[slot]);
        }
        for (q, &value) in binary.iter().enumerate() {
            sums[ternary(q)] = value;
        }
        sums
    }

    /// The table the remaining rounds fold, a row per group: `T[j]`, the value at `s` of position
    /// `j`'s embeddings, folded over the group's packs at `challenges`. A block's two groups are
    /// the first of those rounds' pairs, so the pass that builds the rows sums over them ([`Round::pass`], which
    /// `point` is for). The padding block's groups are one row, its segment's entry of `pads`.
    fn table(
        &self,
        round: &Round,
        field: &PowerField,
        kappa: F128,
        challenges: &[F128],
        point: &[F128],
        layout: Rows,
        table: &mut [u64],
        pads: &mut [u64],
    ) -> ((F128, F128), Option<Quad>) {
        let fold: Vec<Element> = eq_table(challenges).iter().map(|&e| field.to_poly(e)).collect();
        let fold: [[u64; GROUP]; 2] = std::array::from_fn(|k| std::array::from_fn(|q| fold[q][k]));
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        let row_maps = crate::table_maps::RowMaps::new(field, &fold, round.field);
        // Rows of segments that do not exist are zero, and so is their product.
        table[self.rounds.len() * layout.live * ROW..layout.len() * ROW].fill(0);
        pads[self.rounds.len() * ROW..].fill(0);
        // The byte-map rows need no wide scratch.
        let maps = cfg!(all(target_arch = "x86_64", target_feature = "avx2"));
        let scratch = || (vec![0u64; if maps { 0 } else { 6 * BITS }], LayerScratch::default());
        // A block's rows: both groups', or the padding block's one.
        let build = |wide: &mut Vec<u64>, block: &[u64], rows: &mut [u64]| {
            let halves = rows.len() / ROW;
            cfg_select! {
                all(target_arch = "x86_64", target_feature = "avx2") => {
                    // Each group's value by byte maps (`table_maps`).
                    let _ = wide;
                    row_maps.rows(block, rows, halves);
                }
                _ => {
                    // Both groups' unreduced sums, three words each and laid out by word, then reduced.
                    for j in 0..BITS {
                        let sums = crate::kernels::fold_groups(&embed(words(block, j)), &fold);
                        for (wide, sum) in wide.as_chunks_mut::<{ 3 * BITS }>().0[..halves].iter_mut().zip(&sums) {
                            let sum: [u64; 3] = crate::basis::carry(sum);
                            for (k, &word) in sum.iter().enumerate() {
                                wide[k * BITS + j] = word;
                            }
                        }
                    }
                    for (t, wide) in rows.as_chunks_mut::<ROW>().0.iter_mut().zip(wide.as_chunks::<{ 3 * BITS }>().0) {
                        field.reduce_row(t, wide, BITS);
                    }
                }
            }
        };
        let written = self.witness.written();
        if written < self.witness.shape.n_blocks() {
            let (mut wide, _) = scratch();
            for (pad, &r) in pads.as_chunks_mut::<ROW>().0.iter_mut().zip(&self.rounds) {
                build(&mut wide, self.witness.layer(r, written), pad);
            }
        }
        // The pass writes the segments that exist, two rows a block.
        let layout = Rows {
            segments: self.rounds.len(),
            ..layout
        };
        // In a uniform block, each bit plane is all zeroes or all ones.
        // RMFE maps those packs to zero or kappa at s. Folding identical
        // packs leaves the same value, in the basis of the table field.
        let zero = self.witness.zero_blocks();
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
        if let Some(plan) = &round.cycle {
            // Complete segments only, with two consecutive blocks per quad.
            return round.pass(layout, table, pads, point, None, PassOrder::table(), || (vec![0; 4 * ROW], LayerScratch::default()),
                |(raw, layers), rows, segment, r| {
                    for (g, pair) in raw.chunks_exact_mut(2 * ROW).enumerate() {
                        row_maps.rows(self.witness.layer_in(self.rounds[segment], r / 2 + g, layers), pair, 2);
                    }
                    plan.encode(raw, rows);
                });
        }
        if zero == 0 {
            return round.pass(layout, table, pads, point, None, PassOrder::table(), scratch, |(wide, layers), rows, segment, r| {
                for (g, rows) in rows.as_chunks_mut::<{ 2 * ROW }>().0.iter_mut().enumerate() {
                    build(wide, self.witness.layer_in(self.rounds[segment], r / 2 + g, layers), rows);
                }
            });
        }
        let mut same = vec![0u64; self.rounds.len() * ROW];
        let ones = round.field.to_poly(kappa);
        for (row, &r) in same.chunks_exact_mut(ROW).zip(&self.rounds) {
            let block = self.witness.layer(r, zero.trailing_zeros() as usize);
            for j in 0..BITS {
                let mask = words(block, j)[0];
                row[j] = mask & ones[0];
                row[BITS + j] = mask & ones[1];
            }
        }
        round.pass(layout, table, pads, point, Some(self.witness), PassOrder::table(), scratch, |(wide, layers), rows, segment, r| {
            for (g, rows) in rows.as_chunks_mut::<{ 2 * ROW }>().0.iter_mut().enumerate() {
                let index = r / 2 + g;
                if zero >> index & 1 != 0 {
                    for dst in rows.chunks_exact_mut(ROW) {
                        dst.copy_from_slice(&same[segment * ROW..][..ROW]);
                    }
                } else {
                    build(wide, self.witness.layer_in(self.rounds[segment], index, layers), rows);
                }
            }
        })
    }
}

/// lvm6 `warm-fold`: the order of a [`Round::pass`]'s tasks and how many of its last tasks store their rows
/// ordinarily rather than streaming them. The table pass keeps its last rows in cache and the folds run backwards,
/// so the first fold starts on rows still in cache. Order changes no sum (the sums are XORs).
#[derive(Clone, Copy)]
struct PassOrder {
    reverse: bool,
    cached_tail: usize,
}

impl PassOrder {
    fn env(name: &str, default: usize) -> usize {
        std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
    }

    fn table() -> Self {
        // The last 160 of the P17S tree table's 256 tasks of four rows (16 MiB of its 26 MiB, half the L3): 128 to
        // 192 measured alike, 64 and 256 slower.
        Self { reverse: false, cached_tail: Self::env("LVM6_TAB_TAIL", 160) }
    }

    fn fold() -> Self {
        Self { reverse: Self::env("LVM6_FOLD_REV", 1) != 0, cached_tail: 0 }
    }
}

/// The sums a pass accumulates over quads of rows, unreduced ([`Round::add`]).
#[derive(Clone, Copy, Default)]
struct Sums([[u64; 6]; 8]);

impl Sums {
    fn merge(mut self, other: Self) -> Self {
        for (x, y) in self.0.as_flattened_mut().iter_mut().zip(other.0.as_flattened()) {
            *x ^= y;
        }
        self
    }
}

/// The round after a pass's next one, summed over the quads of rows `R0..R3` its pairs fold from, before the next
/// round's challenge is known: `F(R0)`, `F(R1)`, `Q(R0 + R1)`, `Q(R0 + R2)`, `Q(R1 + R3)` and
/// `Q(R0 + R1 + R2 + R3)`, with `F` a row's value at `0` and `Q` the quadratic part of `F`, the value at infinity
/// of a pair whose rows sum to its argument.
struct Quad([F128; 6]);

impl Quad {
    /// The round's values at `0` and at infinity once the round before it binds `r`.
    ///
    /// Its pairs are `A = R0 + r (R0 + R1)` and `B = R2 + r (R2 + R3)`. `F` is quadratic, so
    /// `F(X + r Y) = F(X) + r (F(X + Y) + F(X) + Q(Y)) + r^2 Q(Y)`, and likewise `Q` with `Q` for `F`: `F(A)` is
    /// that at `X = R0`, `Y = R0 + R1`, and `Q(A + B)` at `X = R0 + R2`, `Y = R0 + R1 + R2 + R3`.
    fn at(&self, r: F128) -> (F128, F128) {
        let [f0, f1, q01, q02, q13, q0123] = self.0;
        let r2 = r.square();
        (
            f0 + r * (f0 + f1 + q01) + r2 * q01,
            q02 + r * (q02 + q13 + q0123) + r2 * q0123,
        )
    }
}

enum RoundEval<'a> {
    Borrowed(&'a PolyEval),
    Owned(PolyEval),
}

impl RoundEval<'_> {
    #[inline(always)]
    fn eval(&self, words: &[u64]) -> F128 {
        match self {
            Self::Borrowed(e) => e.eval(words),
            Self::Owned(e) => e.eval(words),
        }
    }
}

/// What a round needs of the claim, by word as a table row is: the position weights, as the split constants a row
/// is multiplied by, and each position's constant `kappa * (weights[j] + weights[j + 2])`.
struct Round<'a> {
    field: &'a PowerField,
    eval: RoundEval<'a>,
    weights: Vec<u64>,
    constant: Vec<u64>,
    first_row: bool,
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
    cycle: Option<crate::cycle::Plan>,
}

impl<'a> Round<'a> {
    /// Weight and constant pairs in the table basis.
    /// lvm6 `par-layer`: `consts[j]` is `kappa * (w[j] + w[j + 2 along])` in the power basis (made on the pool).
    fn new(field: &'a PowerField, pairs: &[(Element, Element)], eval: RoundEval<'a>) -> Self {
        let (mut weights, mut constant) = (vec![0u64; ROW], vec![0u64; ROW]);
        for j in 0..BITS {
            set(&mut weights, BITS, j, &pairs[j].0);
            set(&mut constant, BITS, j, &pairs[j].1);
        }
        Self {
            field,
            eval,
            weights: field.split_row(&weights, BITS),
            // In the first digest-only layer chi's two cyclic neighbours stay in the
            // same five-lane row. Check both coefficients before dropping a summand.
            first_row: pairs[5 * 64..BITS].iter().all(|&(w, c)| w == [0; 2] && c == [0; 2]),
            constant,
            #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
            cycle: None,
        }
    }

    /// Add a quad of rows to a pass's sums, weighted by `eq`. With `F` a row's value at `0`,
    /// `sum over positions of B[j] * T[j + 2]`, where
    /// `B[j] = weights[j] * (kappa + T[j + 1]) + kappa * weights[j + 2]`, which is
    /// `weights[j] * T[j + 1] + constant[j]`, and `Q` its quadratic part, the value at infinity of a pair whose
    /// rows sum to its argument, they are [`PowerField::quad_sums`]'s: the values of the quad's two pairs, then
    /// what the round after takes ([`Quad`]).
    fn add(&self, sums: &mut Sums, rows: [&[u64]; 4], eq: F128) {
        if eq.is_zero() {
            return;
        }
        // A lane is 64 positions, five lanes to a row.
        let terms = cfg_select! {
            all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq") => {
                if let Some(plan) = &self.cycle {
                    plan.sums(rows)
                } else {
                    self.field.chi_quad(&self.weights, &self.constant, rows, self.first_row)
                }
            }
            _ => { self.field.chi_quad(&self.weights, &self.constant, rows, self.first_row) }
        };
        let weight = self.field.to_poly(eq);
        for (sum, term) in sums.0.iter_mut().zip(&terms) {
            add_mul(sum, term, &weight);
        }
    }

    /// One pass over the table: write the rows laid out as `to` into `dst`, `write(scratch, rows, segment, r)`
    /// giving a segment's rows from `r` on, and sum over them, while they are in cache, the round that binds
    /// their first variable, `point` the claim's coordinates after it.
    ///
    /// Where a segment holds quads of rows, a quad's weight is `eq` at the coordinates after the first, which
    /// splits it between the quad's two pairs. Its sums then give the round after's values too ([`Quad`]), so the
    /// next pass binds both variables and reads the rows once. Elsewhere a pair is summed as the quad of its rows
    /// twice, and so is the last row, whose sums nothing reads.
    fn pass<S: Send>(
        &self,
        to: Rows,
        dst: &mut [u64],
        pads: &[u64],
        point: &[F128],
        initial: Option<&Witness>,
        order: PassOrder,
        scratch: impl Fn() -> S + Sync,
        write: impl Fn(&mut S, &mut [u64], usize, usize) + Sync,
    ) -> ((F128, F128), Option<Quad>) {
        let group = to.m.min(4);
        let mut eq = eq_table(if group == 4 { &point[1..] } else { point });
        if group == 4 && let Some(w) = initial {
            w.merge_zero_weights(&mut eq, -1);
        }
        // A task per group of rows written, the last of a segment filled with its padding row.
        let (tasks, groups) = (to.live.div_ceil(group), to.m / group);
        let ptr = parallel::SendPtr(dst[..to.len() * ROW].as_mut_ptr());
        // Adaptive non-temporal streaming (matching `submissions/every`'s `Round::pass`): write directly into `dst`
        // (zero scratch copy, zero `vmovntdq`/`sfence`) whenever the output table fits in cache.
        let stream_nt = to.len() * ROW * 8 >= (24 << 20);
        let mut sums = if stream_nt {
            parallel::map_reduce_chunks_with_state(
                to.segments * tasks,
                || {
                    // SAFETY: `u64` is plain; `write` overwrites `rows[..n * ROW]` before any read.
                    let rows = unsafe { primitives::uninit_vec(group * ROW) };
                    (scratch(), rows)
                },
                Sums::default,
                |(st, rows), sums, lo, hi| {
                    let stream = primitives::stream::Stream::new();
                    let n_all = to.segments * tasks;
                    for task in lo..hi {
                        // `reverse`: the last rows written by the pass before (left in cache) are read first.
                        let task = if order.reverse { n_all - 1 - task } else { task };
                        let (segment, t) = (task / tasks, task % tasks);
                        let n = (to.live - group * t).min(group);
                        write(st, &mut rows[..n * ROW], segment, group * t);
                        let row = |k: usize| {
                            if k % group < n {
                                &rows[k % group * ROW..][..ROW]
                            } else {
                                &pads[segment * ROW..][..ROW]
                            }
                        };
                        self.add(sums, std::array::from_fn(row), eq[groups * segment + t]);
                        // SAFETY: each task owns its rows of `dst`, among the `to.len()` it holds.
                        let out = unsafe { ptr.slice((to.live * segment + group * t) * ROW, n * ROW) };
                        if task + order.cached_tail >= n_all {
                            // The pass's last tasks: ordinary stores, so the next pass (reversed) finds them in cache.
                            out.copy_from_slice(&rows[..n * ROW]);
                        } else {
                            stream.copy(out, &rows[..n * ROW]);
                        }
                    }
                },
                Sums::merge,
            )
        } else {
            parallel::map_reduce_with_state(
                to.segments * tasks,
                scratch,
                Sums::default,
                |scratch, sums, task| {
                    let task = if order.reverse { to.segments * tasks - 1 - task } else { task };
                    let (segment, t) = (task / tasks, task % tasks);
                    let n = (to.live - group * t).min(group);
                    // SAFETY: each task owns its rows of `dst`, among the `to.len()` it holds.
                    let out = unsafe { ptr.slice((to.live * segment + group * t) * ROW, n * ROW) };
                    write(scratch, out, segment, group * t);
                    let row = |k: usize| {
                        if k % group < n {
                            &out[k % group * ROW..][..ROW]
                        } else {
                            &pads[segment * ROW..][..ROW]
                        }
                    };
                    self.add(sums, std::array::from_fn(row), eq[groups * segment + t]);
                },
                Sums::merge,
            )
        };
        // The groups of padding rows alone: each segment's padding row, once, at the sum of their weights.
        if tasks < groups {
            for (pad, eq) in pads.as_chunks::<ROW>().0.iter().zip(eq.chunks_exact(groups)) {
                self.add(&mut sums, [pad; 4], eq[tasks..].iter().sum());
            }
        }
        let [f0, q01, f2, q23, f1, q02, q13, q0123] = sums.0.map(|sum| self.eval.eval(&sum));
        if group < 4 {
            return ((f0, q01), None);
        }
        (
            (interp(f0, f2, point[0]), interp(q01, q23, point[0])),
            Some(Quad([f0, f1, q01, q02, q13, q0123])),
        )
    }

    /// Bind one or two variables, at `challenges`, on the rows of `src`, laid out as `from`, into `dst`, and
    /// sum over what was written ([`Self::pass`]). Rows are in the order their variables bind them, so a row
    /// written is the two or four it folds from, weighted by `eq` of the challenges.
    fn fold(
        &self,
        src: &[u64],
        from: Rows,
        dst: &mut [u64],
        pads: &[u64],
        challenges: &[F128],
        point: &[F128],
    ) -> ((F128, F128), Option<Quad>) {
        let to = challenges.iter().fold(from, |layout, _| layout.next());
        let eq: Vec<Element> = eq_table(challenges).iter().map(|&e| self.field.to_poly(e)).collect();
        let write = |_: &mut (), rows: &mut [u64], segment: usize, r: usize| {
            for (v, out) in (to.m * segment + r..).zip(rows.as_chunks_mut::<ROW>().0) {
                let row = |b: usize| {
                    let u = eq.len() * v + b;
                    from.row(src, pads, u / from.m, u % from.m)
                };
                let other = |b: usize| (row(b + 1), &eq[b + 1]);
                match eq.len() {
                    2 => self.field.fold_row(out, row(0), [other(0)], BITS),
                    _ => self.field.fold_row(out, row(0), [other(0), other(1), other(2)], BITS),
                }
            }
        };
        self.pass(to, dst, pads, point, None, PassOrder::fold(), || (), write)
    }

    /// Final fold down to one row (`dst[..ROW]`): skips `rf_chi_quad`, `eq_table`, `PolyEval`, and pool dispatch.
    fn fold_final(&self, src: &[u64], from: Rows, dst: &mut [u64], pads: &[u64], challenges: &[F128]) {
        let eq: Vec<Element> = eq_table(challenges).iter().map(|&e| self.field.to_poly(e)).collect();
        let row = |b: usize| from.row(src, pads, b / from.m, b % from.m);
        let other = |b: usize| (row(b + 1), &eq[b + 1]);
        match eq.len() {
            2 => self.field.fold_row(&mut dst[..ROW], row(0), [other(0)], BITS),
            _ => self.field.fold_row(&mut dst[..ROW], row(0), [other(0), other(1), other(2)], BITS),
        }
    }
}

/// The rows of the table the tail folds: per segment, the first `live` of `m`, then, if there are
/// fewer, the padding row every later one equals, kept apart. Once a segment is down to one row, the segments'
/// rows are those of one segment.
#[derive(Clone, Copy)]
struct Rows {
    m: usize,
    live: usize,
    segments: usize,
}

impl Rows {
    fn len(&self) -> usize {
        self.segments * self.live
    }

    /// The layout once the next variable is bound: the group, the block's, then the segment's.
    fn next(&self) -> Self {
        match self.m {
            // The fold writes every segment's row, a padding one included.
            2 => Self {
                m: self.segments,
                live: self.segments,
                segments: 1,
            },
            m => Self {
                m: m / 2,
                live: self.live.div_ceil(2),
                ..*self
            },
        }
    }

    fn row<'t>(&self, table: &'t [u64], pads: &'t [u64], segment: usize, r: usize) -> &'t [u64] {
        if r < self.live {
            &table[(self.live * segment + r) * ROW..][..ROW]
        } else {
            &pads[segment * ROW..][..ROW]
        }
    }
}

/// A round of the sumcheck over bit positions, on small tables in the standard basis, entry `j`
/// holding `w, t0, t1, t2` there: the coefficients of `sum_j w (kappa t0 + (kappa + t1) t2)` in
/// the variable being bound.
/// lvm6 `par-layer`: pairs per task of a pooled local round.
const LOCAL_CHUNK: usize = 64;
/// n1: entries from which a local round is pooled (lvm6 `par-layer` used `4 * LOCAL_CHUNK`).
const LOCAL_PAR_MIN: usize = usize::MAX;

// The last six products per pair enter only a sum. Keep the four
// coefficients in the unreduced basis until the end of the chunk.
fn local_round(tables: &[[F128; 4]], kappa: F128) -> [F128; 4] {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
    let (tables, partial) = {
        use primitives::field::x8::{F128x8 as Wide, Sum8};
        let mut h = [Sum8::ZERO; 4];
        let (chunks, rest) = tables.as_chunks::<16>();
        let k = Wide::splat(kappa);
        for rows in chunks {
            // Runs are adjacent pairs [w,t0,t1,t2] followed by their partners.
            let [w, x, y, z, w1, x1, y1, z1] = Wide::load_runs(rows.as_flattened().try_into().unwrap());
            let (dw, dx, dy, dz) = (w + w1, x + x1, y + y1, z + z1);
            let u = k + y;
            let a = k * x + u * z;
            let b = k * dx + u * dz + dy * z;
            let c = dy * dz;
            h[0] ^= w.mul_sum(a);
            h[1] ^= w.mul_sum(b) ^ dw.mul_sum(a);
            h[2] ^= w.mul_sum(c) ^ dw.mul_sum(b);
            h[3] ^= dw.mul_sum(c);
        }
        (rest, h.map(Sum8::reduce))
    };
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq")))]
    let partial = [F128::ZERO; 4];
    if tables.is_empty() {
        return partial;
    }
    let mut h = [F128Unreduced::ZERO; 4];
    for pair in tables.as_chunks::<2>().0 {
        let [w, x, y, z] = pair[0];
        let [w1, x1, y1, z1] = pair[1];
        let (dw, dx, dy, dz) = (w + w1, x + x1, y + y1, z + z1);
        let u = kappa + y;
        let a = (kappa.mul_unreduced(x) ^ u.mul_unreduced(z)).reduce();
        let b = (kappa.mul_unreduced(dx) ^ u.mul_unreduced(dz) ^ dy.mul_unreduced(z)).reduce();
        let c = dy * dz;
        h[0] ^= w.mul_unreduced(a);
        h[1] ^= w.mul_unreduced(b) ^ dw.mul_unreduced(a);
        h[2] ^= w.mul_unreduced(c) ^ dw.mul_unreduced(b);
        h[3] ^= dw.mul_unreduced(c);
    }
    std::array::from_fn(|i| partial[i] + h[i].reduce())
}

/// The table the rounds after the bit-level ones fold, and the half they fold it into: reused
/// from layer to layer.
pub struct Scratch {
    table: Vec<u64>,
    /// Each segment's padding row.
    pads: Vec<u64>,
}

impl Scratch {
    // The full T24 table and its fold buffer share one allocation. Each
    // row is a whole number of cache lines, so align just the first row.
    fn table_slack(shape: Shape) -> usize {
        const { assert!(ROW.is_multiple_of(8)); }
        if cfg!(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))
            && shape.depth() == 24 && shape.n_blocks() == 512
        {
            7
        } else {
            0
        }
    }

    pub fn new(shape: Shape) -> Self {
        let rows = 1usize << (shape.y_vars() - SKIP);
        // SAFETY: every pass writes the rows it reads. Slack is never read.
        let table = unsafe { primitives::uninit_vec(rows * ROW + rows * ROW / 2 + Self::table_slack(shape)) };
        let pads = vec![0u64; ROW << shape.seg_log()];
        Self { table, pads }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        primitives::release::give(std::mem::take(&mut self.table));
    }
}

/// The sparse reduction field and byte tables are fixed across all
/// challenges. The dynamic field is still built from the transcript.
fn fixed_tables() -> (&'static PowerField, &'static PolyEval) {
    const T: F128 = F128::new(0x2ecf5bb745ec6a45, 0x08e3172783a23f37);
    static SPARSE: std::sync::OnceLock<PowerField> = std::sync::OnceLock::new();
    static SPARSE_EVAL: std::sync::OnceLock<PolyEval> = std::sync::OnceLock::new();
    let f = SPARSE.get_or_init(|| {
        let f = PowerField::new(T).expect("degree 128");
        assert_eq!(f.split(&[0, 1])[1], [0x87, 0]);
        f
    });
    (f, SPARSE_EVAL.get_or_init(|| PolyEval::new(T, 48)))
}

pub fn prepare_public_tables() {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    let _ = fixed_tables();
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
    let _ = crate::cycle::sqrt(F128::ONE);
}

/// Prove one layer, as `crates/verifier`'s `keccak.rs` checks it: a claim on the states `step`
/// layers below the outputs becomes one on the states a layer further down.
pub fn prove_layer(
    ps: &mut ProverState,
    witness: &Witness,
    scratch: &mut Scratch,
    step: usize,
    claim: &Claim,
) -> Claim {
    let shape = witness.shape;
    let layer = Layer {
        witness,
        rounds: (0..shape.segments()).map(|segment| shape.round(segment, step)).collect(),
    };
    let per_pack = tracing::info_span!("Product").in_scope(|| layer.pack_products(claim));
    crate::witness::gate_finish();
    let pack_weights = eq_table(&claim.point[..SKIP + 1]);
    let product: [F128; PRODUCT_BITS] =
        std::array::from_fn(|c| (0..PACKS).map(|q| pack_weights[q] * per_pack[q][c]).sum());
    ps.add_scalars(&product);
    // `s`: the product polynomial has degree PRODUCT_BITS - 1.
    // Bad event, probability `2^-64`: `s` in `K` (which holds every proper subfield) has no power basis. A verifier
    // accepts any passing nonce, so the prover grinds on.
    let bits = fiat_shamir::grinding_bits(PRODUCT_BITS as u128 - 1);
    let s = ps.grind_sample(bits, |s| s.to_limbs()[1] != 0);
    let kappa = mu_at(s).iter().sum();
    let mut value = poly_eval(&product, s);
    let field = PowerField::new(s).expect("an `s` outside `K` has a power basis");

    // The packs of a group, from sums of bit-level products. A pack's own sum is its product
    // polynomial at `s`, over both groups of the block.
    let at_s = evals_at(&per_pack, s);
    let binary: [F128; GROUP] = std::array::from_fn(|q| {
        let half = claim.point[SKIP];
        (F128::ONE + half) * at_s[q] + half * at_s[GROUP + q]
    });
    // Skip still sees powers of the actual transcript point s. In the
    // table phase the byte maps can directly produce coefficients in a
    // sparse, fixed power basis at no extra cost per witness position.
    // This root of X^128 + X^7 + X^2 + X + 1 in the native tower field
    // was obtained by factoring the polynomial via binary trace splits.
    let (table_field, round_eval) = if cfg!(all(target_arch = "x86_64", target_feature = "avx2")) {
        let (f, ev) = fixed_tables();
        (f, RoundEval::Borrowed(ev))
    } else {
        (&field, RoundEval::Owned(PolyEval::new(s, 48)))
    };
    let w = &claim.weights;
    let ordinary = |round_eval| {
        let (polys, rows): (Vec<Element>, Vec<(Element, Element)>) =
            parallel::map_collect(BITS, |j| {
                let a = field.to_poly(w[j]);
                let b = if std::ptr::eq(table_field, &field) { a } else { table_field.to_poly(w[j]) };
                let c = table_field.to_poly(kappa * (w[j] + w[along(j, 2)]));
                (a, (b, c))
            })
            .into_iter()
            .unzip();
        (polys, Round::new(table_field, &rows, round_eval))
    };
    let (polys, round) = cfg_select! {
        all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq") => {
            // An affine coordinate change would translate implicit zero
            // rows too. Use it only for large, fully populated segments.
            if shape.n_blocks() >= 512 && witness.written() == shape.n_blocks()
                && shape.segments().is_power_of_two() && witness.zero_blocks() == 0
                && let Some(plan) = crate::cycle::Plan::new(table_field, w, kappa)
            {
                let polys = parallel::map_collect(BITS, |j| field.to_poly(w[j]));
                let round = Round {
                    field: table_field,
                    eval: round_eval,
                    weights: Vec::new(),
                    constant: Vec::new(),
                    first_row: false,
                    cycle: Some(plan),
                };
                (polys, round)
            } else {
                ordinary(round_eval)
            }
        }
        _ => { ordinary(round_eval) }
    };
    let mut sums = tracing::info_span!("Skip").in_scope(|| layer.skip_sums(claim, &polys, &field, s, &binary));
    let mut point = Vec::with_capacity(claim.point.len());
    for i in 0..SKIP {
        let later = eq_table(&claim.point[i + 1..SKIP]);
        let mut h = [F128::ZERO; 3];
        for (b, &eq) in later.iter().enumerate() {
            for (d, h) in h.iter_mut().enumerate() {
                *h += eq * sums[d + 3 * ternary(b)];
            }
        }
        let coeffs = [h[0], h[0] + h[1] + h[2], h[2]];
        let challenge = bind(ps, &coeffs, &mut value, &mut point);
        sums = sums
            .as_chunks::<3>()
            .0
            .iter()
            .map(|v| v[0] + challenge * (v[0] + v[1]) + (challenge.square() + challenge) * v[2])
            .collect();
    }

    // The groups, blocks and segments, on a table in the power basis. Each pass over it writes the rows after the
    // one or two variables bound since the last one, and sums the next round's values over them, or the next
    // two rounds'.
    let mut layout = Rows {
        m: 2 * shape.n_blocks(),
        live: 2 * witness.written(),
        segments: 1 << shape.seg_log(),
    };
    let words = layout.m * layout.segments * ROW;
    let start = if Scratch::table_slack(shape) != 0 { scratch.table.as_ptr().align_offset(64) } else { 0 };
    let (mut src, mut dst) = scratch.table[start..][..words + words / 2].split_at_mut(words);
    let pads = &mut scratch.pads;
    let (mut values, mut quad) = tracing::info_span!("Tables")
        .in_scope(|| layer.table(&round, &field, kappa, &point, &claim.point[SKIP + 1..], layout, src, pads));
    let tail = tracing::info_span!("Tail").entered();
    // The challenges bound since the table was last written.
    let mut bound = Vec::with_capacity(2);
    for i in SKIP..claim.point.len() {
        let coeffs = round_coefficients(values.0, values.1, value, claim.point[i]);
        let challenge = bind(ps, &coeffs, &mut value, &mut point);
        bound.push(challenge);
        if i + 1 == claim.point.len() {
            debug_assert!(quad.is_none());
            round.fold_final(src, layout, dst, pads, &bound);
            bound.clear();
            src = dst;
            break;
        }
        if let Some(quad) = quad.take() {
            // The next round's values are known: its variable is bound in the same pass.
            values = quad.at(challenge);
            continue;
        }
        let later = claim.point.get(i + 2..).unwrap_or(&[]);
        (values, quad) = round.fold(src, layout, dst, pads, &bound, later);
        layout = bound.drain(..).fold(layout, |layout, _| layout.next());
        (src, dst) = (dst, src);
    }
    let table = &src[..ROW];
    drop(tail);

    // The bit positions, in the standard basis. The cube's entries past the positions are zero,
    // so the tables hold only the positions, and a zero where a round's last pair needs one.
    // lvm6 `par-layer`: on the pool (the same elements)
    let original = || parallel::map_collect(BITS, |j| table_field.to_field(&get(table, BITS, j)));
    let t0: Vec<F128> = cfg_select! {
        all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq") => {
            round.cycle.as_ref().map_or_else(original, |plan| plan.decode(table_field, table))
        }
        _ => { original() }
    };
    let mut tables: Vec<[F128; 4]> = (0..BITS)
        .map(|j| [claim.weights[j], t0[j], t0[along(j, 1)], t0[along(j, 2)]])
        .collect();
    let mut local = Vec::with_capacity(LOCAL_BITS);
    for _ in 0..LOCAL_BITS {
        if tables.len() % 2 == 1 {
            tables.push([F128::ZERO; 4]);
        }
        // lvm6 `par-layer`: the first rounds' sums and folds on the pool, in chunks of `LOCAL_CHUNK` pairs (sums in
        // `E` are exact, so any order gives the same element)
        // n1 (experiment b): the pooled rounds only when a table is large; LOCAL_PAR_MIN = usize::MAX runs every
        // round on this thread.
        let par = tables.len() >= LOCAL_PAR_MIN;
        let coeffs = if par {
            let n = tables.len().div_ceil(2 * LOCAL_CHUNK);
            parallel::map_reduce(
                n,
                || [F128::ZERO; 4],
                |c| local_round(&tables[2 * LOCAL_CHUNK * c..(2 * LOCAL_CHUNK * (c + 1)).min(tables.len())], kappa),
                |a, b| std::array::from_fn(|k| a[k] + b[k]),
            )
        } else {
            local_round(&tables, kappa)
        };
        ps.add_round_poly(&coeffs, false);
        let challenge = ps.sample();
        local.push(challenge);
        let fold = |[lo, hi]: &[[F128; 4]; 2]| -> [F128; 4] { std::array::from_fn(|k| interp(lo[k], hi[k], challenge)) };
        tables = if par {
            let pairs = tables.as_chunks::<2>().0;
            parallel::map_collect(pairs.len(), |i| fold(&pairs[i]))
        } else {
            tables.as_chunks::<2>().0.iter().map(fold).collect()
        };
    }
    let t = [1, 2, 3].map(|k| tables[0][k]);
    ps.add_scalars(&t);
    // `beta`: the next claim is quadratic in it.
    ps.grind(fiat_shamir::grinding_bits(2));
    let beta = ps.sample();
    Claim {
        value: t[0] + beta * (t[1] + beta * t[2]),
        mu: mu_at(s),
        point,
        weights: linear_transpose(&chi_weights(&eq_table(&local), beta)),
    }
}

/// The values at `s` of product polynomials (`PRODUCT_BITS` coefficients, constant first).
///
/// n1: as dot products with the powers of `s`, eight lane-wise products at a time, summed unreduced and reduced once
/// per polynomial (field arithmetic is exact: the same elements as Horner's rule gives).
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
fn evals_at(polys: &[[F128; PRODUCT_BITS]], s: F128) -> Vec<F128> {
    use primitives::field::x8::{F128x8, Sum8};
    const N: usize = PRODUCT_BITS.div_ceil(8);
    const TAIL: usize = PRODUCT_BITS - 8 * (N - 1);
    let mut powers = [F128::ZERO; 8 * N];
    let mut power = F128::ONE;
    for p in powers.iter_mut().take(PRODUCT_BITS) {
        *p = power;
        power *= s;
    }
    let powers: [F128x8; N] = std::array::from_fn(|k| F128x8::load(powers[8 * k..8 * k + 8].try_into().expect("eight")));
    polys
        .iter()
        .map(|c| {
            let mut acc = Sum8::ZERO;
            for (k, &pw) in powers.iter().enumerate().take(N - 1) {
                acc ^= F128x8::load(c[8 * k..8 * k + 8].try_into().expect("eight")).mul_sum(pw);
            }
            // the last coefficients, padded with zeros (their powers are zero as well)
            let mut last = [F128::ZERO; 8];
            last[..TAIL].copy_from_slice(&c[8 * (N - 1)..]);
            acc ^= F128x8::load(&last).mul_sum(powers[N - 1]);
            acc.reduce()
        })
        .collect()
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "avx512bw", target_feature = "vpclmulqdq")))]
fn evals_at(polys: &[[F128; PRODUCT_BITS]], s: F128) -> Vec<F128> {
    polys.iter().map(|c| poly_eval(c, s)).collect()
}

/// Send a normalized round of the sumcheck over the packs and segments and bind its variable.
fn bind(ps: &mut ProverState, coeffs: &[F128; 3], value: &mut F128, point: &mut Vec<F128>) -> F128 {
    ps.add_round_poly(coeffs, true);
    let challenge = ps.sample();
    *value = poly_eval(coeffs, challenge);
    point.push(challenge);
    challenge
}

/// The coefficients of a round polynomial `h` from its values at `0` and infinity:
/// `(1 + r) h(0) + r h(1) = value` gives the value at one.
fn round_coefficients(zero: F128, infinity: F128, value: F128, r: F128) -> [F128; 3] {
    let (c0, c2) = (zero, infinity);
    // value = c0 + r (c1 + c2).
    let c1 = (value + c0) * r.inv() + c2;
    [c0, c1, c2]
}

#[cfg(test)]
mod tests {
    use primitives::test_rng::Rng;

    use super::*;

    /// The digit buckets' rows against summing the payloads bit by bit, on random weights and the
    /// nibble edges.
    #[test]
    fn rows_are_the_weighted_sums() {
        let mut rng = Rng::new(0xB0C);
        let mut weights: Vec<F128> = (0..BITS).map(|_| rng.ext()).collect();
        weights[0] = F128::new(u64::MAX, u64::MAX);
        weights[1] = F128::ZERO;
        weights[2] = F128::new(0x0F0F_0F0F_0F0F_0F0F, 0xF0F0_F0F0_F0F0_F0F0);
        let payloads: [Part; BITS] = std::array::from_fn(|_| Part(std::array::from_fn(|_| rng.next_u64())));
        let mut rows = [Part(std::array::from_fn(|_| rng.next_u64())); 128];
        Groups::new(&weights).add_rows(&payloads, &mut rows);
        for (r, row) in rows.iter().enumerate() {
            let mut want = Part::ZERO;
            for (weight, payload) in weights.iter().zip(&payloads) {
                if weight.to_limbs()[r / 64] >> (r % 64) & 1 == 1 {
                    want.add(payload);
                }
            }
            assert_eq!(row.0, want.0, "row {r}");
        }
    }
}

#[cfg(all(test, target_arch = "x86_64", target_feature = "avx2", target_feature = "gfni"))]
mod gfni_tests {
    use primitives::test_rng::Rng;

    use super::*;
    use crate::protocol::first_claim;
    use primitives::hash::STATE_LANES;

    /// The GFNI outer products give the digit buckets' sums, on dense, sparse and zero weights,
    /// with and without a padding block.
    #[test]
    fn gfni_pack_products_equal_the_buckets() {
        // 1100 instances: three blocks written, a padding block for the fourth.
        {
            let (n, depth, seed) = (1100, 12, 2);
            let mut rng = Rng::new(seed);
            let inputs: Vec<[u64; STATE_LANES]> = (0..n).map(|_| std::array::from_fn(|_| rng.next_u64())).collect();
            let shape = Shape::new(n, depth);
            let mut committed = vec![primitives::field::F64(0); 1 << shape.stack_log()];
            let witness = Witness::generate(shape, &inputs, &mut committed);
            assert!(witness.written() < shape.n_blocks(), "a padding block");
            for (step, mode) in [(0, "dense"), (depth - 1, "sparse"), (depth / 2, "lanes"), (1, "zero")] {
                let layer = Layer {
                    witness: &witness,
                    rounds: (0..shape.segments()).map(|m| shape.round(m, step)).collect(),
                };
                let mut claim = first_claim(shape, &rng.ext_vec(4), rng.ext_vec(shape.y_vars()), &rng.ext_vec(5));
                claim.weights = (0..BITS)
                    .map(|j| {
                        // Sparse: whole lane bytes and some single positions are zero. Lanes: only
                        // lanes 0..3 weigh, so rows with no active lane at all are skipped.
                        if mode == "zero"
                            || (mode == "sparse" && ((j / 8) % 3 == 1 || j % 7 == 0))
                            || (mode == "lanes" && j >= 4 * 64)
                        {
                            F128::ZERO
                        } else {
                            rng.ext()
                        }
                    })
                    .collect();
                assert!(
                    layer.pack_products_gfni(&claim) == layer.pack_products_buckets(&claim),
                    "n {n} depth {depth} step {step} {mode}"
                );
            }
        }
    }
}
