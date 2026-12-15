//! lvm6 (not leanVM; `PATCHES.md`, WP R2): the tree batch of `docs/lvm6/design/FORMAT6.md` §6.2 (BLUEPRINT §2.3 v3).
//!
//! The batch is the heap of `2N` rows of the data tree over `N = 2^k` blocks: row 1 is the root, row 0 a spare
//! whose left child is itself, row `κ = b + 2j` is child `b` of parent row `j`, leaf `i` is row `N + i`. `D(row)` is
//! output lanes 0–3 of the row's permutation. Committed per row, one stack slot (`2^(k+1)` words) each:
//! - slots 0–7, raw words: parent rows `j < N`: `D(2j)` then `D(2j+1)` (row 0: `0^4` then `h = D(1)`); leaf rows:
//!   block `x_i`, then zeros (FORMAT6 §2.1);
//! - slots 8–32: the state after 12 rounds;
//! - slots 33–63: zero here (other blocks of the real stack ride them; every opening below reads them).
//!
//! The permutation's input is never committed: it is `B_t(slots 0–7) + c_t` (the bytes `0x44 ‖ l ‖ r` or
//! `0x48 ‖ x` with Keccak-256 padding), and only the two ends of the reduction see that map. The 12 layers are
//! leanVM's `prover::prove_layer`, unchanged, on a [`Witness`] generated from those inputs.
//!
//! Ends, against leanVM's `Witness::prove` and `open.rs`:
//! - start (§6.2 rows 1–7): `δ = D(0)` as four `K` words, `ρ`, `D⁰`, `D¹`, `u`, the 21 other output lanes, then
//!   leanVM's first claim at `instance = (u, ρ)` with the committed middle at slot `8 + l` (leanVM: `25 + l`);
//! - middle opening (row 9): leanVM's `open_outputs` with the word weights on slots `8 + l`;
//! - input opening (row 10): the constants off the claim, 4 low row bits, the top row bit, 6 slot bits, then the
//!   64 slices, with the pull-back weights `pw^P`, `pw^L` on slots 0–7 and `pw^M` on slots 8–32.

//!
//! **R4 T24 (leaf prototype; the idea of a depth-24 tree GKR is PR #44's public note, not ours).** The batch is proved
//! as ONE 24-round chain (Keccak-GKR shape 24 × 1) and no Keccak state is committed: slots 0–7 hold the raw words and
//! no slot holds the state after 12 rounds. Against the text above: there is no segment challenge and no `c_st` (the
//! first claim is `Σ_l eq(r_lane, l)·o_l` on the output), 24 layers of `prove_layer` each over `2^κ` instances (layer
//! `s` at round `24 − s`), no middle opening, and the input opening pulls the last claim back onto slots 0–7 only
//! (`pw^P`, `pw^L`; no `pw^M`). Rows 1–5, the wiring and root claims and the 64 slices are unchanged.

use std::borrow::Cow;

use primitives::bit_fold::{BLOCK as ROWS, BitFold};
use primitives::field::{F64, F128, F128Unreduced, F128x8, Prod8};
use primitives::hash::STATE_LANES;
use primitives::field::{dot_base, dot_base4, dot_base8};
use primitives::multilinear::{eq_table, interp, packed_eq, poly_eval};
use primitives::transcript::ProverState;
use verifier::keccak::LANE_BITS;

use crate::open::Opening;
use crate::protocol::{Claim, dot};
use crate::{OutputClaim, Shape, Witness};

/// R4 T24: a row's raw words are slots `0..RAW`; no slot holds a Keccak state (the parent kept the state after 12
/// rounds in slots `8..33`, `MID = 8`).
pub const RAW: usize = 8;
/// Slots of a stack row (`2^6`).
pub const SLOTS: usize = 64;
pub const TAG_ITEM: u8 = 0x48;
pub const TAG_NODE: u8 = 0x44;
/// FORMAT6 §6.2: `c^P` and `c^L` as (lane, bit).
pub const CP_BITS: [(usize, usize); 4] = [(0, 2), (0, 6), (8, 8), (16, 63)];
pub const CL_BITS: [(usize, usize); 4] = [(0, 3), (0, 6), (4, 8), (16, 63)];
/// FORMAT6 §6.2 grinds outside the reduction core (P18's `P.groups`, fixed for every shape).
pub const GRIND_RHO: u32 = 5;
pub const GRIND_U: u32 = 1;

/// The lanes of `w << 8` (`Sh_ℓ`), for an `8`-word string: lane `ℓ` of the byte string shifted by one byte.
fn shifted(words: &[u64; 8], lanes: &mut [u64; STATE_LANES]) {
    for l in 0..=8 {
        let lo = if l >= 1 { words[l - 1] >> 56 } else { 0 };
        let hi = if l < 8 { words[l] << 8 } else { 0 };
        lanes[l] ^= lo ^ hi;
    }
}

fn set_bits(lanes: &mut [u64; STATE_LANES], bits: &[(usize, usize)]) {
    for &(l, b) in bits {
        lanes[l] ^= 1 << b;
    }
}

/// The input of a parent row: `0x44 ‖ l ‖ r`, padded (BLUEPRINT §2.3, T1's `nodeLanes`).
pub fn node_lanes(l: &[u64; 4], r: &[u64; 4]) -> [u64; STATE_LANES] {
    let mut lanes = [0; STATE_LANES];
    shifted(&[l[0], l[1], l[2], l[3], r[0], r[1], r[2], r[3]], &mut lanes);
    set_bits(&mut lanes, &CP_BITS);
    lanes
}

/// The input of a leaf row: `0x48 ‖ x`, padded (T1's `itemLanes`).
pub fn item_lanes(x: &[u64; 4]) -> [u64; STATE_LANES] {
    let mut lanes = [0; STATE_LANES];
    shifted(&[x[0], x[1], x[2], x[3], 0, 0, 0, 0], &mut lanes);
    set_bits(&mut lanes, &CL_BITS);
    lanes
}

fn digest_of(input: &[u64; STATE_LANES]) -> [u64; 4] {
    let s = permuted(input);
    [s[0], s[1], s[2], s[3]]
}

/// Lanes 0–3 of a state (`D` of a row's output).
fn lanes4(s: &[u64; STATE_LANES]) -> [u64; 4] {
    [s[0], s[1], s[2], s[3]]
}

/// lvm6 `subtrees`: the leaves of a subtree [`Tree::new`] builds in one task, its rows permuted eight states at a
/// time (leanVM's `keccak_f_many`).
const SUBTREE_LOG: usize = 10;

/// Transpose both children and the fresh leaf words in disjoint row tiles.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod raw_avx2 {
    use super::{F64, RAW};
    use core::arch::x86_64::*;

    // Every supported tree has 2^k rows per half, k >= 12.
    const TILE: usize = 2048;

    // SAFETY: the four rows at src plus 0, STRIDE, 2*STRIDE, 3*STRIDE are valid.
    #[inline]
    unsafe fn transpose4<const STRIDE: usize>(src: *const [u64; 4]) -> [__m256i; 4] {
        unsafe {
            let a = _mm256_loadu_si256(src.cast());
            let b = _mm256_loadu_si256(src.add(STRIDE).cast());
            let c = _mm256_loadu_si256(src.add(2 * STRIDE).cast());
            let d = _mm256_loadu_si256(src.add(3 * STRIDE).cast());
            let ab0 = _mm256_unpacklo_epi64(a, b);
            let ab1 = _mm256_unpackhi_epi64(a, b);
            let cd0 = _mm256_unpacklo_epi64(c, d);
            let cd1 = _mm256_unpackhi_epi64(c, d);
            [
                _mm256_permute2x128_si256::<0x20>(ab0, cd0),
                _mm256_permute2x128_si256::<0x20>(ab1, cd1),
                _mm256_permute2x128_si256::<0x31>(ab0, cd0),
                _mm256_permute2x128_si256::<0x31>(ab1, cd1),
            ]
        }
    }

    // SAFETY: this task owns eight words starting at dst in each of four
    // columns spaced n words apart. Read eight complete rows at stride STRIDE starting at src.
    #[inline]
    unsafe fn store8<const STRIDE: usize>(src: *const [u64; 4], dst: *mut F64, n: usize) {
        unsafe {
            let lo = transpose4::<STRIDE>(src);
            let hi = transpose4::<STRIDE>(src.add(4 * STRIDE));
            for m in 0..4 {
                let col = dst.add(m * n);
                _mm256_storeu_si256(col.cast(), lo[m]);
                _mm256_storeu_si256(col.add(4).cast(), hi[m]);
            }
        }
    }

    // SAFETY: the passed buffers own exactly the tile's parent and leaf intervals
    // at offsets m*n for all eight m. Their corresponding inputs are disjoint.
    unsafe fn project_tile(
        parents: *mut F64, leaves: *mut F64, n: usize, d: &[[u64; 4]], b: &[[u64; 4]], first: bool,
    ) {
        debug_assert_eq!(d.len(), 2 * TILE);
        debug_assert_eq!(b.len(), TILE);
        unsafe {
            for j in (0..TILE).step_by(8) {
                let p = d.as_ptr().add(2 * j);
                store8::<2>(p, parents.add(j), n);
                store8::<2>(p.add(1), parents.add(4 * n + j), n);
            }
            if first {
                // Digest zero exists but cannot be its own left child. The right child is digest one.
                for m in 0..4 {
                    parents.add(m * n).write(F64(0));
                }
            }
            for j in (0..TILE).step_by(8) {
                store8::<1>(b.as_ptr().add(j), leaves.add(j), n);
            }
            for m in 4..8 {
                std::ptr::write_bytes(leaves.add(m * n), 0, TILE);
            }
        }
    }

    #[inline(never)]
    pub(super) fn project(raw: &mut [F64], digests: &[[u64; 4]], blocks: &[[u64; 4]]) {
        const { assert!(RAW == 8 && TILE >= 8 && TILE % 8 == 0) };
        let half = blocks.len();
        let n = 2 * half;
        assert!(raw.len() == RAW * n && digests.len() == n && half % TILE == 0);
        let ptr = parallel::SendPtr(raw.as_mut_ptr());
        parallel::for_each(half / TILE, |task| {
            let lo = task * TILE;
            let d = &digests[2 * lo..][..2 * TILE];
            let b = &blocks[lo..][..TILE];
            // SAFETY: task t owns rows [t*TILE,(t+1)*TILE) in each half of every
            // output column. The upper bound on the final store is 8*n words.
            unsafe { project_tile(ptr.add(lo), ptr.add(half + lo), n, d, b, lo == 0) }
        });
    }
}

/// The permutation's output state (R6: kept per row, so §6.2's output claim needs no second permutation).
fn permuted(input: &[u64; STATE_LANES]) -> [u64; STATE_LANES] {
    let mut s = *input;
    primitives::hash::keccak_f(&mut s);
    s
}

/// Write `outs` (`w <= 1024`, power of two, aligned at `r0` inside 1024-row block `b`) into blocked lane-major
/// `outputs`, using 64-row L1-tiled streaming stores for `w >= 64` to avoid RFO reads and L3 pollution.
///
/// # Safety
/// Every target element `((b * STATE_LANES + l) << 10) + r0..r0+w` must be writable and owned exclusively by the caller.
#[inline]
unsafe fn write_outputs_block(
    op: &parallel::SendPtr<F64>,
    b: usize,
    r0: usize,
    outs: &[[u64; STATE_LANES]],
    stream: &primitives::stream::Stream,
) {
    let w = outs.len();
    if w >= 64 {
        let mut tile = [F64(0); 64];
        for t0 in (0..w).step_by(64) {
            let chunk = &outs[t0..t0 + 64];
            for l in 0..STATE_LANES {
                for (d, o) in tile.iter_mut().zip(chunk) {
                    *d = F64(o[l]);
                }
                // SAFETY: forwarded to the caller's obligation; `tile` is disjoint from `outputs`.
                unsafe {
                    let dst = op.add(((b * STATE_LANES + l) << 10) + r0 + t0);
                    stream.copy_uninit(dst, &tile);
                }
            }
        }
    } else {
        for l in 0..STATE_LANES {
            let base = ((b * STATE_LANES + l) << 10) + r0;
            // SAFETY: forwarded to the caller's obligation.
            let dst = unsafe { op.slice(base, w) };
            for (dst_w, o) in dst.iter_mut().zip(outs.iter()) {
                *dst_w = F64(o[l]);
            }
        }
    }
}

/// The heap of the data tree over `blocks` (a power of two, at least `2^12`).
pub struct Tree<'a> {
    pub log_blocks: usize,
    /// The original little-endian input where a checked borrow is possible.
    pub blocks: Cow<'a, [[u64; 4]]>,
    /// The permutation input of every row.
    pub inputs: Vec<[u64; STATE_LANES]>,
    /// `D(row)`.
    pub digests: Vec<[u64; 4]>,
    /// The permutation's whole output state of every row in blocked lane-major layout:
    /// `[block_of_1024][lane 0..25][row_in_block 0..1024]` (`25 * 2 * n` `F64` words).
    pub outputs: Vec<F64>,
    /// Dev forgeries (R2's tests): `(row, m, xor)` on a parent row's raw slot, the tree above it rehashed.
    pub forged: Vec<(usize, usize, u64)>,
}

impl<'a> Tree<'a> {
    /// Hash the tree level by level (each level on the pool; every digest a function of its index). R6: a level's
    /// inputs are written, then permuted eight at a time by leanVM's `keccak_f_many` (`keccak256`'s lanes), and every
    /// row's whole output state is kept for §6.2's output claim.
    pub fn new(blocks: Vec<[u64; 4]>) -> Self {
        let n = blocks.len();
        assert!(n.is_power_of_two() && n >= 1 << 12, "the tree batch takes 2^k blocks, k ≥ 12");
        let log_blocks = n.ilog2() as usize;
        // `no-zero`: not zeroed first (a 2 × 52 MB memset on one thread): every row is written below.
        // SAFETY: `[u64; 25]`, `[u64; 4]`, and `F64` are plain; every element is written before it is read (below).
        let mut inputs: Vec<[u64; STATE_LANES]> = unsafe { primitives::uninit_vec(2 * n) };
        let mut outputs: Vec<F64> = unsafe { primitives::uninit_vec(STATE_LANES * 2 * n) };
        let mut digests: Vec<[u64; 4]> = unsafe { primitives::uninit_vec(2 * n) };
        // lvm6 `subtrees`: one task per subtree of `2^SUBTREE_LOG` leaves builds its rows level by level, leaves
        // first, each row's input, permutation and digest together, writing `outputs` directly into blocked
        // lane-major layout `[block_of_1024][lane][row]` so `output_claim_with_low` runs zero-transpose `dot_base`.
        let top = log_blocks - SUBTREE_LOG.min(log_blocks);
        let (ip, op, dp) = (parallel::SendPtr(inputs.as_mut_ptr()), parallel::SendPtr(outputs.as_mut_ptr()), parallel::SendPtr(digests.as_mut_ptr()));
        parallel::map_reduce_with_state(
            1 << top,
            || vec![[0u64; STATE_LANES]; 1 << SUBTREE_LOG],
            || (),
            |buf, _, k| {
                let stream = primitives::stream::Stream::new();
                for t in (top..=log_blocks).rev() {
                    let w = 1usize << (t - top);
                    let lo = (1usize << t) + k * w;
                    // SAFETY: rows `lo .. lo + w` of level `t` are subtree `k`'s alone, and the children it reads (rows
                    // `2j`, `2j + 1`, of level `t + 1`) are its own, written by this task at the level before.
                    let (ins, ds) = unsafe { (ip.slice(lo, w), dp.slice(lo, w)) };
                    for (j, x) in (lo..).zip(ins.iter_mut()) {
                        *x = if t == log_blocks {
                            item_lanes(&blocks[j - n])
                        } else {
                            // SAFETY: as above.
                            let (l, r) = unsafe { (&*dp.add(2 * j), &*dp.add(2 * j + 1)) };
                            node_lanes(l, r)
                        };
                    }
                    let outs = &mut buf[..w];
                    outs.copy_from_slice(ins);
                    primitives::hash::keccak_f_many(outs);
                    for (d, o) in ds.iter_mut().zip(outs.iter()) {
                        *d = lanes4(o);
                    }
                    // Write blocked lane-major outputs: `w <= 1024` and `lo` is aligned to `w`, so `lo..lo+w`
                    // lies strictly inside one 1024-row block `b = lo >> 10` at local offset `r0 = lo & 1023`.
                    let b = lo >> 10;
                    let r0 = lo & 1023;
                    // SAFETY: disjoint `(b, l, r0..r0+w)` across tasks `k` and levels `t`.
                    unsafe { write_outputs_block(&op, b, r0, outs, &stream) };
                }
            },
            |_, _| (),
        );
        for j in (1..1usize << top).rev() {
            inputs[j] = node_lanes(&digests[2 * j], &digests[2 * j + 1]);
            let out = permuted(&inputs[j]);
            digests[j] = lanes4(&out);
            let (b, r0) = (j >> 10, j & 1023);
            for l in 0..STATE_LANES {
                outputs[((b * STATE_LANES + l) << 10) + r0] = F64(out[l]);
            }
        }
        inputs[0] = node_lanes(&[0; 4], &digests[1]);
        let out0 = permuted(&inputs[0]);
        digests[0] = lanes4(&out0);
        for l in 0..STATE_LANES {
            outputs[l << 10] = F64(out0[l]);
        }
        Self { log_blocks, blocks: Cow::Owned(blocks), inputs, digests, outputs, forged: Vec::new() }
    }

    /// Fast tree construction that computes ONLY `digests` (8 MiB) + blocked lane-major `outputs` (lanes `4..25`
    /// for `output_claim_with_low(..., Some(low4))`) without allocating/writing the 52 MiB `inputs` buffer.
    /// Pair with [`Self::witness_deferred`].
    pub fn new_fast_outputs(blocks: Vec<[u64; 4]>) -> Self {
        let n = blocks.len();
        assert!(n.is_power_of_two() && n >= 1 << 12, "the tree batch takes 2^k blocks, k >= 12");
        let log_blocks = n.ilog2() as usize;
        // SAFETY: `F64` and `[u64; 4]` are plain; every entry read by `output_claim_with_low(..., Some(low4))`
        // (lanes `4..25`) and every digest is written below.
        let mut outputs: Vec<F64> = unsafe { primitives::uninit_vec(STATE_LANES * 2 * n) };
        let mut digests: Vec<[u64; 4]> = unsafe { primitives::uninit_vec(2 * n) };
        let top = log_blocks - SUBTREE_LOG.min(log_blocks);
        let (op, dp) = (parallel::SendPtr(outputs.as_mut_ptr()), parallel::SendPtr(digests.as_mut_ptr()));
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        parallel::for_each(1 << top, |k| {
            let stream = primitives::stream::Stream::new();
            let mut st = [[0u64; 8]; STATE_LANES];
            // L1-resident 64-row streaming tile for lanes `4..25` (21 * 64 * 8 = 10.5 KiB).
            let mut tile = [[[F64(0); 8]; 8]; STATE_LANES - 4];
            for t in (top..=log_blocks).rev() {
                let w = 1usize << (t - top);
                let lo = (1usize << t) + k * w;
                let b = lo >> 10;
                let r0 = lo & 1023;
                if w >= 64 {
                    for off in (0..w).step_by(64) {
                        for grp in 0..8 {
                            let row = lo + off + grp * 8;
                            // SAFETY: rows `row..row+8` belong to subtree `k`; children `2*row..2*row+16` were
                            // written by this task at level `t + 1`.
                            let dst_d: &mut [[u64; 4]; 8] = unsafe { dp.slice(row, 8).try_into().unwrap() };
                            if t == log_blocks {
                                let src_b: &[[u64; 4]; 8] = blocks[row - n..row - n + 8].try_into().unwrap();
                                primitives::hash::permute8_tree_items(src_b, dst_d, &mut st);
                            } else {
                                let ch: &[[u64; 4]; 16] =
                                    unsafe { std::slice::from_raw_parts(dp.add(2 * row).cast_const(), 16).try_into().unwrap() };
                                primitives::hash::permute8_tree_nodes(ch, dst_d, &mut st);
                            }
                            for l in 4..STATE_LANES {
                                // SAFETY: `F64` is `#[repr(transparent)]` over `u64`.
                                tile[l - 4][grp] = unsafe { core::mem::transmute::<[u64; 8], [F64; 8]>(st[l]) };
                            }
                        }
                        for l in 4..STATE_LANES {
                            // SAFETY: disjoint `(b, l, r0 + off..+64)` across tasks `k` and levels `t`.
                            unsafe {
                                let dst = op.add(((b * STATE_LANES + l) << 10) + r0 + off);
                                stream.copy_uninit(dst, tile[l - 4].as_flattened());
                            }
                        }
                    }
                } else if w >= 8 {
                    for off in (0..w).step_by(8) {
                        let row = lo + off;
                        // SAFETY: disjoint rows owned by subtree `k`.
                        let dst_d: &mut [[u64; 4]; 8] = unsafe { dp.slice(row, 8).try_into().unwrap() };
                        if t == log_blocks {
                            let src_b: &[[u64; 4]; 8] = blocks[row - n..row - n + 8].try_into().unwrap();
                            primitives::hash::permute8_tree_items(src_b, dst_d, &mut st);
                        } else {
                            let ch: &[[u64; 4]; 16] =
                                unsafe { std::slice::from_raw_parts(dp.add(2 * row).cast_const(), 16).try_into().unwrap() };
                            primitives::hash::permute8_tree_nodes(ch, dst_d, &mut st);
                        }
                        for l in 4..STATE_LANES {
                            // SAFETY: disjoint `(b, l, r0 + off..+8)` across tasks `k` and levels `t`.
                            unsafe {
                                let dst = op.slice(((b * STATE_LANES + l) << 10) + r0 + off, 8);
                                let src: [F64; 8] = core::mem::transmute(st[l]);
                                dst.copy_from_slice(&src);
                            }
                        }
                    }
                } else {
                    for off in 0..w {
                        let row = lo + off;
                        let inp = if t == log_blocks {
                            item_lanes(&blocks[row - n])
                        } else {
                            // SAFETY: children `2*row, 2*row+1` were computed by this task at level `t + 1`.
                            let (l, r) = unsafe { (&*dp.add(2 * row), &*dp.add(2 * row + 1)) };
                            node_lanes(l, r)
                        };
                        let out = permuted(&inp);
                        unsafe { *dp.add(row) = lanes4(&out) };
                        for l in 4..STATE_LANES {
                            unsafe { *op.add(((b * STATE_LANES + l) << 10) + r0 + off) = F64(out[l]) };
                        }
                    }
                }
            }
        });
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
        parallel::map_reduce_with_state(
            1 << top,
            || vec![[0u64; STATE_LANES]; 1 << SUBTREE_LOG],
            || (),
            |buf, _, k| {
                let stream = primitives::stream::Stream::new();
                for t in (top..=log_blocks).rev() {
                    let w = 1usize << (t - top);
                    let lo = (1usize << t) + k * w;
                    let outs = &mut buf[..w];
                    for (j, x) in (lo..).zip(outs.iter_mut()) {
                        *x = if t == log_blocks {
                            item_lanes(&blocks[j - n])
                        } else {
                            // SAFETY: children `2j, 2j+1` were computed by this task at level `t + 1`.
                            let (l, r) = unsafe { (&*dp.add(2 * j), &*dp.add(2 * j + 1)) };
                            node_lanes(l, r)
                        };
                    }
                    primitives::hash::keccak_f_many(outs);
                    let ds = unsafe { dp.slice(lo, w) };
                    for (d, o) in ds.iter_mut().zip(outs.iter()) {
                        *d = lanes4(o);
                    }
                    let b = lo >> 10;
                    let r0 = lo & 1023;
                    // SAFETY: disjoint `(b, l, r0..r0+w)` across tasks `k` and levels `t`.
                    unsafe { write_outputs_block(&op, b, r0, outs, &stream) };
                }
            },
            |_, _| (),
        );
        for j in (1..1usize << top).rev() {
            let inp = node_lanes(&digests[2 * j], &digests[2 * j + 1]);
            let out = permuted(&inp);
            digests[j] = lanes4(&out);
            let (b, r0) = (j >> 10, j & 1023);
            for l in 0..STATE_LANES {
                outputs[((b * STATE_LANES + l) << 10) + r0] = F64(out[l]);
            }
        }
        let inp0 = node_lanes(&[0; 4], &digests[1]);
        let out0 = permuted(&inp0);
        digests[0] = lanes4(&out0);
        for l in 0..STATE_LANES {
            outputs[l << 10] = F64(out0[l]);
        }
        Self { log_blocks, blocks: Cow::Owned(blocks), inputs: Vec::new(), digests, outputs, forged: Vec::new() }
    }

    /// Production tree for a four-lane output claim. The other 21 output lanes are never opened.
    /// As in new_digests_only, witness construction derives inputs from blocks and child digests.
    pub fn new_fast_digests(blocks: Vec<[u64; 4]>) -> Self {
        Self::fast_blocks(Cow::Owned(blocks))
    }

    /// Keep a shared input slice through the last tree witness reader.
    /// Unaligned inputs and big-endian targets decode into owned words.
    pub fn from_le_bytes(xs: &'a [u8]) -> Self {
        assert_eq!(xs.len() % 32, 0, "incomplete tree block");
        #[cfg(target_endian = "little")]
        if xs.as_ptr().cast::<[u64; 4]>().is_aligned() {
            let blocks = primitives::cast_slice::<u8, [u64; 4]>(xs);
            return Self::fast_blocks(Cow::Borrowed(blocks));
        }
        let blocks = xs.chunks_exact(32).map(|b| {
            std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
        }).collect();
        Self::new_fast_digests(blocks)
    }

    fn fast_blocks(blocks: Cow<'a, [[u64; 4]]>) -> Self {
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
        {
            Self::digest_blocks(blocks)
        }
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        {
            let n = blocks.len();
            assert!(n.is_power_of_two() && n >= 1 << 12, "the tree batch takes 2^k blocks, k >= 12");
            let log_blocks = n.ilog2() as usize;
            let mut digests = vec![[0u64; 4]; 2 * n];
            let top = log_blocks - SUBTREE_LOG.min(log_blocks);
            let dp = parallel::SendPtr(digests.as_mut_ptr());
            parallel::for_each(1 << top, |k| {
                let mut st = [[0u64; 8]; STATE_LANES];
                for t in (top..=log_blocks).rev() {
                    let w = 1usize << (t - top);
                    let lo = (1usize << t) + k * w;
                    if w >= 8 {
                        for row in (lo..lo + w).step_by(8) {
                            // SAFETY: the eight parents are exclusive to k at level t. Their sixteen
                            // children are disjoint and were written by this task at level t + 1.
                            let dst: &mut [[u64; 4]; 8] = unsafe { dp.slice(row, 8).try_into().unwrap() };
                            if t == log_blocks {
                                let src: &[[u64; 4]; 8] = blocks[row - n..row - n + 8].try_into().unwrap();
                                primitives::hash::permute8_tree_items(src, dst, &mut st);
                            } else {
                                let ch: &[[u64; 4]; 16] =
                                    unsafe { std::slice::from_raw_parts(dp.add(2 * row).cast_const(), 16).try_into().unwrap() };
                                primitives::hash::permute8_tree_nodes(ch, dst, &mut st);
                            }
                        }
                    } else {
                        // The leaves have width 2^SUBTREE_LOG. The last 4, 2 and 1 parents
                        // of each subtree always have children at the preceding level.
                        debug_assert!(t < log_blocks);
                        for row in lo..lo + w {
                            // SAFETY: same partition and children-before-parent order as above.
                            let inp = unsafe { node_lanes(&*dp.add(2 * row), &*dp.add(2 * row + 1)) };
                            unsafe { *dp.add(row) = lanes4(&permuted(&inp)) };
                        }
                    }
                }
            });
            for j in (1..1usize << top).rev() {
                let inp = node_lanes(&digests[2 * j], &digests[2 * j + 1]);
                digests[j] = lanes4(&permuted(&inp));
            }
            let inp0 = node_lanes(&[0; 4], &digests[1]);
            digests[0] = lanes4(&permuted(&inp0));
            Self { log_blocks, blocks, inputs: Vec::new(), digests, outputs: Vec::new(), forged: Vec::new() }
        }
    }

    /// Fast tree construction that computes ONLY `digests` (8 MiB, L3-resident) so `tr.root()` and `hdr_tx.send`
    /// fire ~10 ms earlier without allocating or writing the 104 MiB `inputs` + `outputs` buffers up front.
    /// Pair with [`Self::witness_with_outputs`], which synthesizes block inputs in L1 cache and populates
    /// `self.outputs` + `stack` + `Rounds24` in one pass while `witness_upper` runs concurrently.
    pub fn new_digests_only(blocks: Vec<[u64; 4]>) -> Self {
        Self::digest_blocks(Cow::Owned(blocks))
    }

    fn digest_blocks(blocks: Cow<'a, [[u64; 4]]>) -> Self {
        let n = blocks.len();
        assert!(n.is_power_of_two() && n >= 1 << 12, "the tree batch takes 2^k blocks, k >= 12");
        let log_blocks = n.ilog2() as usize;
        // SAFETY: `[u64; 4]` is plain; every entry `0..2*n` is written below before read.
        let mut digests: Vec<[u64; 4]> = unsafe { primitives::uninit_vec(2 * n) };
        let top = log_blocks - SUBTREE_LOG.min(log_blocks);
        let dp = parallel::SendPtr(digests.as_mut_ptr());
        parallel::map_reduce_with_state(
            1 << top,
            || vec![[0u64; STATE_LANES]; 1 << SUBTREE_LOG],
            || (),
            |buf, _, k| {
                for t in (top..=log_blocks).rev() {
                    let w = 1usize << (t - top);
                    let lo = (1usize << t) + k * w;
                    let outs = &mut buf[..w];
                    for (j, x) in (lo..).zip(outs.iter_mut()) {
                        *x = if t == log_blocks {
                            item_lanes(&blocks[j - n])
                        } else {
                            // SAFETY: children `2j, 2j+1` were computed by this task at level `t + 1`.
                            let (l, r) = unsafe { (&*dp.add(2 * j), &*dp.add(2 * j + 1)) };
                            node_lanes(l, r)
                        };
                    }
                    primitives::hash::keccak_f_many(outs);
                    // SAFETY: rows `lo..lo+w` belong exclusively to task `k`.
                    let ds = unsafe { dp.slice(lo, w) };
                    for (d, o) in ds.iter_mut().zip(outs.iter()) {
                        *d = lanes4(o);
                    }
                }
            },
            |_, _| (),
        );
        for j in (1..1usize << top).rev() {
            let inp = node_lanes(&digests[2 * j], &digests[2 * j + 1]);
            digests[j] = lanes4(&permuted(&inp));
        }
        let inp0 = node_lanes(&[0; 4], &digests[1]);
        digests[0] = lanes4(&permuted(&inp0));
        Self { log_blocks, blocks, inputs: Vec::new(), digests, outputs: Vec::new(), forged: Vec::new() }
    }

    /// Reconstruct row `row`'s 25 output lanes from the blocked lane-major `outputs` buffer.
    pub fn output_row(&self, row: usize) -> [u64; STATE_LANES] {
        let (b, r0) = (row >> 10, row & 1023);
        std::array::from_fn(|l| self.outputs[((b * STATE_LANES + l) << 10) + r0].0)
    }

    /// Dev (TOY2's A1): parent row `row ≥ 1` commits a wrong word in slot `m < 8` and is hashed from it, and so is
    /// every row above it; `h` becomes the forged root. Only the wiring (W) at that slot is broken.
    pub fn forge(&mut self, row: usize, m: usize, xor: u64) {
        assert!(row >= 1 && row < 1 << self.log_blocks && m < 8);
        self.forged.push((row, m, xor));
        let mut k = row;
        while k >= 1 {
            let w: [u64; 8] = std::array::from_fn(|j| self.raw(k, j));
            self.inputs[k] = node_lanes(&[w[0], w[1], w[2], w[3]], &[w[4], w[5], w[6], w[7]]);
            let out = permuted(&self.inputs[k]);
            let (b, r0) = (k >> 10, k & 1023);
            for l in 0..STATE_LANES {
                self.outputs[((b * STATE_LANES + l) << 10) + r0] = F64(out[l]);
            }
            self.digests[k] = digest_of(&self.inputs[k]);
            k /= 2;
        }
        self.inputs[0] = node_lanes(&[0; 4], &self.digests[1]);
        let out0 = permuted(&self.inputs[0]);
        for l in 0..STATE_LANES {
            self.outputs[l << 10] = F64(out0[l]);
        }
        self.digests[0] = digest_of(&self.inputs[0]);
    }

    pub fn rows(&self) -> usize {
        2 << self.log_blocks
    }

    /// `OutputClaim::of_inputs(self.shape(), &self.inputs, instance)` without permuting again (R6): every row is
    /// an instance, so there is no padding one, and the sums are the same field elements. Per block of `2^10` rows,
    /// each lane's words go through leanVM's MLE kernel (`packed_eq` of the low 10 variables, `dot_base`), scaled
    /// by `eq` of the high ones. When `lanes0_3` is `Some`, lanes 0–3 are filled from it instead of recomputed.
    pub fn output_claim_with_low(&self, instance: Vec<F128>, lanes0_3: Option<[F128; 4]>) -> OutputClaim {
        const LOW: usize = 10;
        assert_eq!(instance.len(), self.shape().n_log());
        assert!(instance.len() >= LOW);
        let low = packed_eq(&instance[..LOW]);
        let high = eq_table(&instance[LOW..]);
        let start_lane = if lanes0_3.is_some() { 4 } else { 0 };
        let mut lanes = parallel::fold_reduce(
            self.rows() >> LOW,
            || [F128Unreduced::ZERO; STATE_LANES],
            |acc, b| {
                let hb = high[b];
                let base = (b * STATE_LANES) << LOW;
                let mut l = start_lane;
                while l + 8 <= STATE_LANES {
                    let ds = dot_base8(
                        &low,
                        std::array::from_fn(|j| &self.outputs[base + ((l + j) << LOW)..][..1 << LOW]),
                    );
                    for j in 0..8 {
                        acc[l + j] ^= hb.mul_unreduced(ds[j].reduce());
                    }
                    l += 8;
                }
                while l + 4 <= STATE_LANES {
                    let ds = dot_base4(
                        &low,
                        [
                            &self.outputs[base + (l << LOW)..][..1 << LOW],
                            &self.outputs[base + ((l + 1) << LOW)..][..1 << LOW],
                            &self.outputs[base + ((l + 2) << LOW)..][..1 << LOW],
                            &self.outputs[base + ((l + 3) << LOW)..][..1 << LOW],
                        ],
                    );
                    for j in 0..4 {
                        acc[l + j] ^= hb.mul_unreduced(ds[j].reduce());
                    }
                    l += 4;
                }
                while l < STATE_LANES {
                    let col = &self.outputs[base + (l << LOW)..][..1 << LOW];
                    acc[l] ^= hb.mul_unreduced(dot_base(&low, col).reduce());
                    l += 1;
                }
            },
            |mut a, b| {
                for (a, b) in a.iter_mut().zip(b) {
                    *a ^= b;
                }
                a
            },
        )
        .map(F128Unreduced::reduce);
        if let Some(d) = lanes0_3 {
            lanes[..4].copy_from_slice(&d);
        }
        OutputClaim { instance, lanes }
    }

    pub fn output_claim(&self, instance: Vec<F128>) -> OutputClaim {
        self.output_claim_with_low(instance, None)
    }

    /// The batch's [`Shape`]: `2N` permutations, depth 24 (R4 T24: one segment; the parent's was depth 12, two).
    pub fn shape(&self) -> Shape {
        Shape::new(self.rows(), 24)
    }

    /// `h = D(1)`, as 32 bytes (`dataRoot` of the blocks).
    pub fn root(&self) -> [u8; 32] {
        let mut h = [0u8; 32];
        for (m, w) in self.digests[1].iter().enumerate() {
            h[8 * m..8 * m + 8].copy_from_slice(&w.to_le_bytes());
        }
        h
    }

    /// Raw word `m < 8` of a row's slots 0–7 (FORMAT6 §2.1's honest values).
    pub fn raw(&self, row: usize, m: usize) -> u64 {
        let n = 1usize << self.log_blocks;
        let forged = self.forged.iter().filter(|f| (f.0, f.1) == (row, m)).fold(0, |a, f| a ^ f.2);
        forged ^ match (row < n, m < 4) {
            (true, true) if row == 0 => 0,
            (true, true) => self.digests[2 * row][m],
            (true, false) => self.digests[2 * row + 1][m - 4],
            (false, true) => self.blocks[row - n][m],
            (false, false) => 0,
        }
    }

    /// The witness and the committed stack (`2^(k+1+6)` words, slot `s` of row `r` at `s·2N + r`).
    pub fn witness(&self) -> (Witness, Vec<F64>) {
        let shape = self.shape();
        let n = shape.n();
        assert_eq!(n, self.rows());
        // `no-zero`: not zeroed first. Every word is written below before anything reads it: the witness writes
        // slots 8–32 (it only stores into them), slots 33–63 are zeroed, and the raw words fill slots 0–7. (Checked: a stack filled with a nonzero pattern
        // here gives the same proofs.)
        // SAFETY: `F64` is plain; every element is written before it is read (above).
        let mut stack: Vec<F64> = unsafe { primitives::uninit_vec(SLOTS * n) };
        // `placed-witness`: leanVM's layout has the inputs at slots 0–24 and the middle states at 25–49, which were
        // then moved to slots 8–32 (the inputs' slots being overwritten by the move and the raw words); the witness
        // now writes the middle states straight to slots 8–32 and the inputs nowhere: the same words.
        // R4 T24: one segment, so leanVM's only committed lanes are the inputs (its slots 0–24), which the placed
        // witness skips: it stores no stack word at all, and every slot from `RAW` on is zeroed here.
        assert_eq!(shape.slots(), STATE_LANES);
        let witness = Witness::generate_placed(shape, &self.inputs, &mut stack, STATE_LANES, RAW);
        // `no-zero`: on the pool
        parallel::chunks_mut(&mut stack[RAW * n..], 1 << 15, |_, c| c.fill(F64(0)));
        let (raw, _) = stack.split_at_mut(RAW * n);
        parallel::chunks_mut(raw, n, |m, col| {
            if !self.forged.is_empty() {
                for (row, w) in col.iter_mut().enumerate() {
                    *w = F64(self.raw(row, m));
                }
                return;
            }
            // R6: `raw` without the forgery lookup, a column at a time (the same words).
            let (parents, leaves) = col.split_at_mut(n / 2);
            for (row, w) in parents.iter_mut().enumerate() {
                *w = F64(if m < 4 { if row == 0 { 0 } else { self.digests[2 * row][m] } } else { self.digests[2 * row + 1][m - 4] });
            }
            for (block, w) in self.blocks.iter().zip(leaves) {
                *w = F64(if m < 4 { block[m] } else { 0 });
            }
        });
        (witness, stack)
    }

    /// Generate the GKR witness, `stack`, and blocked lane-major `self.outputs` in one pass from `self.blocks`
    /// and `self.digests`, synthesizing each 512-row block's Keccak inputs in L1 cache (eliminating the 52 MiB
    /// `self.inputs` buffer) and zeroing only `slots 33..zero_slots_end` (`46` for P17S, skipping 36 MiB of
    /// never-read slots `46..64`).
    pub fn witness_with_outputs(&mut self, zero_slots_end: usize) -> (Witness, Vec<F64>) {
        let shape = self.shape();
        let n = shape.n();
        let half = n / 2;
        assert_eq!(n, self.rows());
        assert!(self.forged.is_empty(), "witness_with_outputs assumes unforged tree");
        let zero_end = zero_slots_end.clamp(RAW, SLOTS);
        let written = n / crate::witness::BLOCK;
        let derived = if cfg!(all(target_arch = "x86_64", target_feature = "avx512f")) {
            std::env::var("LVM6_DERIVE_ODD").is_ok_and(|v| v == "1")
        } else {
            true
        };
        let mut extent = if derived {
            crate::witness::Extent::new_packed_pub(0, written)
        } else {
            crate::witness::Extent::new_rounds24(0, written)
        };
        let slots: Vec<crate::witness::Slot> = (0..written).map(|g| extent.slot(g)).collect();
        // SAFETY: `F64` is plain; every live slot `0..zero_end` and every entry of `outputs` is written below.
        let mut stack: Vec<F64> = unsafe { primitives::uninit_vec(SLOTS * n) };
        let mut outputs: Vec<F64> = unsafe { primitives::uninit_vec(STATE_LANES * n) };
        let sp = parallel::SendPtr(stack.as_mut_ptr().cast::<u64>());
        let op = parallel::SendPtr(outputs.as_mut_ptr().cast::<u64>());
        let blocks = &self.blocks;
        let digests = &self.digests;

        parallel::map_reduce_with_state(
            written,
            || vec![[0u64; STATE_LANES]; crate::witness::BLOCK],
            || (),
            |ins_buf, _, g| {
                let row_base = g << 9;
                if row_base >= half {
                    let leaf_base = row_base - half;
                    for i in 0..512 {
                        ins_buf[i] = item_lanes(&blocks[leaf_base + i]);
                    }
                } else {
                    for i in 0..512 {
                        let row = row_base + i;
                        ins_buf[i] = if row == 0 {
                            node_lanes(&[0; 4], &digests[1])
                        } else {
                            node_lanes(&digests[2 * row], &digests[2 * row + 1])
                        };
                    }
                }
                let stream = primitives::stream::Stream::new();
                // SAFETY: block `g` owns `slots[g]` and `outputs` rows `row_base..+512` (R4 T24: depth 24, so the only
                // state `commit` is handed is the input, which is not committed: no stack word is written here).
                unsafe {
                    crate::witness::block_from_with_output(
                        24,
                        ins_buf,
                        Some(slots[g]),
                        !derived,
                        |slot_idx, _, _| debug_assert!(slot_idx < STATE_LANES, "T24 commits no state"),
                        |lane, w, words64| {
                            let r_abs = row_base + (w << 6);
                            let b = r_abs >> 10;
                            let r0 = r_abs & 1023;
                            let out_dst = op.add(((b * STATE_LANES + lane) << 10) + r0);
                            stream.copy_uninit(out_dst, words64);
                        },
                    );
                }
            },
            |_, _| (),
        );

        let _ = sp;
        if zero_end > RAW {
            parallel::chunks_mut(&mut stack[RAW * n..zero_end * n], 1 << 15, |_, c| c.fill(F64(0)));
        }
        let (raw, _) = stack.split_at_mut(RAW * n);
        parallel::chunks_mut(raw, n, |m, col| {
            let (parents, leaves) = col.split_at_mut(half);
            for (row, w) in parents.iter_mut().enumerate() {
                *w = F64(if m < 4 { if row == 0 { 0 } else { digests[2 * row][m] } } else { digests[2 * row + 1][m - 4] });
            }
            for (block, w) in blocks.iter().zip(leaves) {
                *w = F64(if m < 4 { block[m] } else { 0 });
            }
        });

        self.outputs = outputs;
        // SAFETY: all `written` blocks of `extent` were populated just above.
        let witness = unsafe { Witness::from_tree_extent(shape, extent, written, derived) };
        (witness, stack)
    }

    /// R4 T24 deferred tree witness. No Keccak state is committed, so the stack (`stack[0..zero_slots_end]`: the raw
    /// words, then zeros) is complete as soon as the raw words are written, and the whole Keccak witness (rounds
    /// `1..=24` of every 512-row block) is a queue ([`crate::witness::TreeFill24`]): the first `pre` blocks run here
    /// on the pool (half of them by default, the share of work the parent's rounds `1..=12` were;
    /// `LVM6_T24_PRE=<blocks>` overrides, dev), the rest beside and after `commit0` as the parent's rounds `13..=24`.
    ///
    /// R11 (the port to PR #78's single-buffer pipeline): the raw words go straight into `stack_lo` (length
    /// `>= RAW * n`, the lower prefix of a caller-owned stack whose slots from `RAW` on are filled concurrently on
    /// another thread); unlike #78's 12+12 `TreeFill`, the returned queue holds no pointer into the stack.
    ///
    /// # Safety
    /// The returned [`crate::witness::TreeFill24`] reads `self.blocks` and `self.digests` through raw pointers and
    /// writes the returned witness's extent: the caller finishes `claim_all()` (joining any thread running it) before
    /// `prove_tree_live` and before `self` or the witness are dropped.
    pub unsafe fn witness_deferred_into(&self, stack_lo: &mut [F64]) -> (Witness, crate::witness::TreeFill24) {
        let shape = self.shape();
        let n = shape.n();
        let half = n / 2;
        assert_eq!(n, self.rows());
        assert!(self.forged.is_empty(), "witness_deferred assumes unforged tree");
        assert!(stack_lo.len() >= RAW * n, "stack_lo must hold the raw slots 0..RAW");
        let written = n / crate::witness::BLOCK;
        let derived = if cfg!(all(target_arch = "x86_64", target_feature = "avx512f")) {
            std::env::var("LVM6_DERIVE_ODD").is_ok_and(|v| v == "1")
        } else {
            true
        };
        let mut extent = if derived {
            crate::witness::Extent::new_packed_pub(0, written)
        } else {
            crate::witness::Extent::new_rounds24(0, written)
        };
        let slots: Vec<crate::witness::Slot> = (0..written).map(|g| extent.slot(g)).collect();
        let blocks = &self.blocks;
        let digests = &self.digests;

        // Block `g`'s 512 Keccak inputs: `B_t(raw) + c_t` of rows `512g ..` (parents below `half`, leaves above).
        let (bp, dp) = (parallel::SendPtr(blocks.as_ptr().cast_mut()), parallel::SendPtr(digests.as_ptr().cast_mut()));
        let (n_blocks, n_digests) = (blocks.len(), digests.len());
        let inputs = move |g: usize, ins_buf: &mut [[u64; STATE_LANES]]| {
            // SAFETY: `self.blocks` and `self.digests` are not moved or freed while the fill runs (the caller's contract
            // below: `prove6` joins the fill before it releases the tree's buffers).
            // (the wrappers are captured whole: a closure capturing the bare pointer fields is neither `Send` nor `Sync`)
            let (bp, dp) = (bp, dp);
            let (blocks, digests) = unsafe {
                (std::slice::from_raw_parts(bp.0.cast_const(), n_blocks), std::slice::from_raw_parts(dp.0.cast_const(), n_digests))
            };
            let row_base = g << 9;
            if row_base >= half {
                let leaf_base = row_base - half;
                for i in 0..512 {
                    ins_buf[i] = item_lanes(&blocks[leaf_base + i]);
                }
            } else {
                for i in 0..512 {
                    let row = row_base + i;
                    ins_buf[i] = if row == 0 {
                        node_lanes(&[0; 4], &digests[1])
                    } else {
                        node_lanes(&digests[2 * row], &digests[2 * row + 1])
                    };
                }
            }
        };

        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        let fill = if !derived {
            // SAFETY: the slots are `extent`'s (a `Rounds24` extent, alive inside the returned `Witness`), written by
            // the fill alone; the caller finishes `claim_all()` and joins any worker before `prove_tree_live` and
            // before `self.blocks`/`self.digests` or the witness are dropped.
            unsafe {
                crate::witness::TreeFill24::new_tree(
                    slots,
                    blocks.as_ptr(),
                    blocks.len(),
                    digests.as_ptr(),
                    digests.len(),
                    half,
                )
            }
        } else {
            // `derive-odd` (dev): every round up front, as on a target without AVX-512.
            parallel::map_reduce_with_state(
                written,
                || vec![[0u64; STATE_LANES]; crate::witness::BLOCK],
                || (),
                |ins_buf, _, g| {
                    inputs(g, ins_buf);
                    // SAFETY: block `g` owns `slots[g]`; depth 24 commits no state.
                    unsafe {
                        crate::witness::block_from_with_output(24, ins_buf, Some(slots[g]), !derived, |_, _, _| {}, |_, _, _| {});
                    }
                },
                |_, _| (),
            );
            crate::witness::TreeFill24::empty()
        };
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
        let fill = {
            parallel::map_reduce_with_state(
                written,
                || vec![[0u64; STATE_LANES]; crate::witness::BLOCK],
                || (),
                |ins_buf, _, g| {
                    inputs(g, ins_buf);
                    // SAFETY: block `g` owns `slots[g]`; depth 24 commits no state.
                    unsafe {
                        crate::witness::block_from_with_output(24, ins_buf, Some(slots[g]), !derived, |_, _, _| {}, |_, _, _| {});
                    }
                },
                |_, _| (),
            );
            crate::witness::TreeFill24::empty()
        };

        // Run half the blocks during `witness` so the rest overlap cleanly on the background thread
        // with `run_upper` and `commit0`.
        let pre = std::env::var("LVM6_T24_PRE")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .unwrap_or(written / 2);
        fill.run_first(pre);

        let raw = &mut stack_lo[..RAW * n];
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        raw_avx2::project(raw, digests, blocks);
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        parallel::chunks_mut(raw, n, |m, col| {
            let (parents, leaves) = col.split_at_mut(half);
            for (row, w) in parents.iter_mut().enumerate() {
                *w = F64(if m < 4 { if row == 0 { 0 } else { digests[2 * row][m] } } else { digests[2 * row + 1][m - 4] });
            }
            for (block, w) in blocks.iter().zip(leaves) {
                *w = F64(if m < 4 { block[m] } else { 0 });
            }
        });

        // SAFETY: the blocks `run_first` claimed are populated, and `TreeFill24::claim_all()` finishes the others before
        // `prove_tree` reads any layer.
        let witness = unsafe { Witness::from_tree_extent(shape, extent, written, derived) };
        (witness, fill)
    }

    /// R4 T24's allocating form (the stack `stack[0..zero_slots_end]`: the raw words, then zeros), over
    /// [`Self::witness_deferred_into`].
    pub fn witness_deferred(&self, zero_slots_end: usize) -> (Witness, Vec<F64>, crate::witness::TreeFill24) {
        let n = self.shape().n();
        let zero_end = zero_slots_end.clamp(RAW, SLOTS);
        // SAFETY: `F64` is plain; slots `0..RAW` are written by `witness_deferred_into` and `RAW..zero_end` below.
        let mut stack: Vec<F64> = unsafe { primitives::uninit_vec(SLOTS * n) };
        // SAFETY: the caller's contract is `witness_deferred_into`'s.
        let (witness, fill) = unsafe { self.witness_deferred_into(&mut stack[..RAW * n]) };
        if zero_end > RAW {
            parallel::chunks_mut(&mut stack[RAW * n..zero_end * n], 1 << 15, |_, c| c.fill(F64(0)));
        }
        (witness, stack, fill)
    }
}

/// What §6.2 leaves for the stacked opening (FORMAT6 §6.5 claims 1–14).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeOpenings {
    pub delta: [u64; 4],
    pub rho: Vec<F128>,
    /// `D⁰_m`, `D¹_m`.
    pub d: [[F128; 4]; 2],
    /// The input opening (R4 T24: there is no middle opening, so no `c_out` claim): the 64 slices at `(ϱ_low, r_mid, ϱ_top, ϱ_slot)`.
    pub inputs: Opening,
    /// Unshifted bit evaluations on half-slots at (low, r_mid), in physical
    /// stack order. These are local intermediates and never enter the proof.
    pub input_lanes: Vec<[F128; 64]>,
}

impl TreeOpenings {
    /// The stack points (row variables then slot variables) and values of the 8 wiring and 4 root claims, in §6.5's
    /// order: `q̃((ρ,0), slot m) = D⁰_m + eq(ρ,0)·δ_m`, `q̃((ρ,0), slot 4+m) = D¹_m`, `q(row 0, slot 4+m) = h_m`.
    pub fn wiring_claims(&self, h: &[u64; 4]) -> Vec<(Vec<F128>, F128)> {
        let eq0: F128 = self.rho.iter().map(|&r| F128::ONE + r).product();
        let slot = |s: usize| (0..6).map(|b| F128::new((s >> b & 1) as u64, 0)).collect::<Vec<_>>();
        let row = [&self.rho[..], &[F128::ZERO]].concat();
        let zero_row = vec![F128::ZERO; row.len()];
        let mut v = Vec::new();
        for m in 0..4 {
            v.push(([&row[..], &slot(m)].concat(), self.d[0][m] + eq0 * F128::new(self.delta[m], 0)));
        }
        for m in 0..4 {
            v.push(([&row[..], &slot(4 + m)].concat(), self.d[1][m]));
        }
        for (m, &w) in h.iter().enumerate() {
            v.push(([&zero_row[..], &slot(4 + m)].concat(), F128::new(w, 0)));
        }
        v
    }
}

/// A dev tamper (R2's tests): one prover message of §6.2 off by one bit, the prover going on with it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tamper {
    None,
    /// `δ₀`.
    Delta,
    /// `D⁰₀`.
    D0,
    /// `o₇`.
    O7,
    /// `s₅`.
    Slice5,
}

fn flip(x: F128, on: bool) -> F128 {
    if on { x + F128::ONE } else { x }
}

/// §6.2, on a v6 transcript right after §6.1 (`y₀` pending): rows 1–10.
pub fn prove_tree(ps: &mut ProverState, tree: &Tree<'_>, witness: &Witness, stack: &[F64]) -> TreeOpenings {
    prove_tree_live(ps, tree, witness, stack, SLOTS)
}

/// [`prove_tree`] when only slots `0..live_slots` of `stack` can be non-zero (slots `live_slots..SLOTS` are zero).
pub fn prove_tree_live(
    ps: &mut ProverState,
    tree: &Tree<'_>,
    witness: &Witness,
    stack: &[F64],
    live_slots: usize,
) -> TreeOpenings {
    prove_tree_with_live(ps, tree, witness, stack, Tamper::None, live_slots)
}

/// [`prove_tree`] with a [`Tamper`].
pub fn prove_tree_with(ps: &mut ProverState, tree: &Tree<'_>, witness: &Witness, stack: &[F64], tamper: Tamper) -> TreeOpenings {
    prove_tree_with_live(ps, tree, witness, stack, tamper, SLOTS)
}

fn prove_tree_with_live(
    ps: &mut ProverState,
    tree: &Tree<'_>,
    witness: &Witness,
    stack: &[F64],
    tamper: Tamper,
    live_slots: usize,
) -> TreeOpenings {
    let shape = witness.shape;
    let n = shape.n();
    let half = n / 2;
    assert_eq!((shape.depth(), shape.segments(), n, stack.len()), (24, 1, tree.rows(), SLOTS * n));
    // 1. δ = D(0) (row 0's slots 0–3 are zero), four K words.
    let mut delta = tree.digests[0];
    delta[0] ^= u64::from(tamper == Tamper::Delta);
    ps.chain().expect("§6.2 runs on the v6 transcript").absorb_k(&delta);
    // 2. ρ ∈ E^(k): G(5), D(k−1).
    ps.grind(GRIND_RHO);
    let rho = ps.sample_vec(shape.n_log() - 1);
    // 3. D^b_m = Σ_j eq(ρ, j)·D_m(b + 2j) via packed_eq + dot_base (8-way AVX-512 VPCLMULQDQ).
    const D_LOW: usize = 10;
    let low_d = packed_eq(&rho[..D_LOW]);
    let high_d = eq_table(&rho[D_LOW..]);
    let sums = parallel::map_reduce_with_state(
        half >> D_LOW,
        || vec![F64(0); 8 << D_LOW],
        || [F128Unreduced::ZERO; 8],
        |cols, acc, blk| {
            let base = blk << (D_LOW + 1);
            for r in 0..(1 << D_LOW) {
                let d0 = tree.digests[base + 2 * r];
                let d1 = tree.digests[base + 2 * r + 1];
                for m in 0..4 {
                    cols[(m << D_LOW) + r] = F64(d0[m]);
                    cols[((4 + m) << D_LOW) + r] = F64(d1[m]);
                }
            }
            let hb = high_d[blk];
            let ds = dot_base8(&low_d, std::array::from_fn(|j| &cols[j << D_LOW..(j + 1) << D_LOW]));
            for j in 0..8 {
                acc[j] ^= hb.mul_unreduced(ds[j].reduce());
            }
        },
        |mut a, b| {
            for (a, b) in a.iter_mut().zip(b) {
                *a ^= b;
            }
            a
        },
    )
    .map(F128Unreduced::reduce);
    let mut d: [[F128; 4]; 2] = std::array::from_fn(|b| std::array::from_fn(|m| sums[4 * b + m]));
    let honest_d = d;
    d[0][0] = flip(d[0][0], tamper == Tamper::D0);
    ps.add_scalars(&d[0]);
    ps.add_scalars(&d[1]);
    // 4. u: G(1).
    ps.grind(GRIND_U);
    let u = ps.sample();
    let instance = [&[u][..], &rho].concat();
    // 5. o₄ … o₂₄ (o₀ … o₃ are V's own, from D⁰, D¹).
    // K1z gives zero weight to o4..o24. Keep their transcript positions and absorb
    // canonical zeros, with no full-state output table or evaluation needed.
    let low4: [F128; 4] = std::array::from_fn(|m| (F128::ONE + u) * honest_d[0][m] + u * honest_d[1][m]);
    let mut output = OutputClaim { instance, lanes: [F128::ZERO; STATE_LANES] };
    output.lanes[..4].copy_from_slice(&low4);
    output.lanes[7] = flip(output.lanes[7], tamper == Tamper::O7);
    ps.add_scalars(&output.lanes[4..]);
    // 6–10. leanVM's reduction with the tree's ends.
    let (inputs, input_lanes) = reduce(ps, witness, stack, &output, tamper, live_slots, tree.forged.is_empty());
    TreeOpenings { delta, rho, d, inputs, input_lanes }
}

/// Rows 6–10 (R4 T24): leanVM's `Witness::prove` at one segment (no committed scalar, no output opening) with the
/// tree's input opening.
fn reduce(
    ps: &mut ProverState,
    witness: &Witness,
    stack: &[F64],
    output: &OutputClaim,
    tamper: Tamper,
    live_slots: usize,
    unforged: bool,
) -> (Opening, Vec<[F128; 64]>) {
    let shape = witness.shape;
    let n = shape.n();
    assert!(live_slots <= SLOTS && live_slots >= RAW && shape.seg_log() == 0);
    // 6–7. The lane point `r_lane ∈ E^5` (one group of five coordinates: `G(3), D(4)`); no segment challenge and no
    // `c_st`: the first claim is the output's, `Σ_l eq(r_lane, l)·o_l`.
    ps.grind(fiat_shamir::grinding_bits(LANE_BITS as u128));
    let mut r_lane = ps.sample_vec(LANE_BITS);
    // Preserve the five-coordinate draw. The data tree alone uses the two-bit digest lane point.
    r_lane[2..].fill(F128::ZERO);
    let first = crate::first(shape, output, Vec::new(), &r_lane);
    // lvm6 `zero-map` for the input opening's slices: a flag per `2^ZCHUNK_LOG`-word chunk of the live slots. The raw
    // slots are dense (the leaf half of slots 4–7 is zero on an unforged tree); the other live slots are scanned.
    // (The parent got these flags from the pass that evaluated the middle word claim, which T24 does not have.)
    let chunks_per_slot = n >> ZCHUNK_LOG;
    let zero: Vec<bool> = parallel::map_collect(live_slots, |slot| {
        let col = &stack[slot * n..][..n];
        if slot < 4 {
            let mut z = vec![false; chunks_per_slot];
            if unforged && (4..8).contains(&slot) {
                z[chunks_per_slot / 2..].fill(true);
            }
            z
        } else {
            zero_map(col)
        }
    })
    .concat();

    // 8. The 24 layers.
    // (a layer's messages do not depend on the claim's value, so a layer is tampered in `π` itself: `refv-tree --flips`)
    let mut claim = first;
    let mut scratch = crate::prover::Scratch::new(shape);
    for step in 0..shape.depth() {
        claim = crate::prover::prove_layer(ps, witness, &mut scratch, step, &claim);
    }
    drop(scratch);
    // 9. No middle opening. 10. The input opening.
    open_inputs(ps, shape, stack, &zero, live_slots, &claim, tamper == Tamper::Slice5)
}

/// `pw(o, z)`: the weight of bit `z` of raw word `o` under `w << 8` (`weights_{64o+z+8}`, `z < 56`;
/// `weights_{64(o+1)+z−56}`, `z ≥ 56`).
fn pull_back(weights: &[F128], o: usize, z: usize) -> F128 {
    if z < 56 { weights[64 * o + z + 8] } else { weights[64 * (o + 1) + z - 56] }
}

/// The weight the claim (constants taken off) puts on bit `z` of slot `s` of a row with top bit `t`, without the
/// `eq(r_top, t)` factor: `pw^t(s, z)` on the raw slots (R4 T24: one segment, so the parent's factor `(1+r'_seg)` is
/// `1` and its `r'_seg·pw^M` term on the middle slots is absent). Entry `64·s + z`, `s < RAW`.
fn top_weights(claim: &Claim, t: usize) -> Vec<F128> {
    let mut w = vec![F128::ZERO; 64 * RAW];
    let raw = if t == 0 { 8 } else { 4 };
    for s in 0..raw {
        for z in 0..64 {
            w[64 * s + z] = pull_back(&claim.weights, s, z);
        }
    }
    w
}

/// `C^t = Σ weights_j` over the set bits of `c_t`.
fn constants(claim: &Claim, bits: &[(usize, usize)]) -> F128 {
    bits.iter().map(|&(l, b)| claim.weights[64 * l + b]).sum()
}

/// Row 10 (R4 T24): the claim after 24 layers, on the inputs `B_t(slots 0–7) + c_t`, to the 64 slices of the stack at
/// one point.
fn open_inputs(
    ps: &mut ProverState,
    shape: Shape,
    stack: &[F64],
    zero: &[bool],
    live_slots: usize,
    claim: &Claim,
    tamper5: bool,
) -> (Opening, Vec<[F128; 64]>) {
    let n = shape.n();
    let pv = shape.pack_vars();
    assert_eq!(claim.point.len(), pv, "one segment: the claim's point is the pack's");
    let pack = &claim.point[..pv];
    let (r_mid, r_top) = (&pack[..pv - 1], pack[pv - 1]);
    let mubar: F128 = claim.mu.iter().copied().sum();
    let mut value =
        claim.value + mubar * ((F128::ONE + r_top) * constants(claim, &CP_BITS) + r_top * constants(claim, &CL_BITS));
    let wt = [top_weights(claim, 0), top_weights(claim, 1)];
    let eq_top = [F128::ONE + r_top, r_top];
    // slices[t·live_slots + s][i][z] = Σ_pm eq(r_mid, pm)·bit z of q[i + 16·pm + t·n/2, s].
    let slices = instance_slices(stack, zero, n, live_slots, r_mid);
    let per_instance: Vec<F128> = (0..16)
        .map(|i| {
            let mut acc = F128::ZERO;
            for t in 0..2 {
                let mut inner = F128::ZERO;
                for s in 0..RAW {
                    inner += dot(&wt[t][64 * s..][..64], &slices[live_slots * t + s][i]);
                }
                acc += eq_top[t] * inner;
            }
            acc
        })
        .collect();
    let (_, mu, low) = prove_rounds(ps, per_instance, claim.mu.to_vec(), 1, F128::ONE, &mut value);
    let eq_low = eq_table(&low);
    let mut table = vec![F128::ZERO; 2 * 64 * SLOTS];
    let mut weights = vec![F128::ZERO; 2 * 64 * SLOTS];
    for s in 0..live_slots {
        for t in 0..2 {
            let at = 64 * (t + 2 * s);
            for z in 0..64 {
                table[at + z] = (0..16).map(|i| eq_low[i] * slices[live_slots * t + s][i][z]).sum();
                if s < RAW {
                    weights[at + z] = eq_top[t] * wt[t][64 * s + z];
                }
            }
        }
    }
    // Before folding t and s into the proof, lane 2*s+t holds all 64
    // bit evaluations of stack[s*n + t*n/2 ..][..n/2]. This includes
    // zero chunks and the relocated lanes packed before commitment.
    let input_lanes = table[..2 * live_slots * 64].as_chunks::<64>().0.to_vec();
    let (mut s_z, _, rest) = prove_rounds(ps, table, weights, 64, mu[0], &mut value);
    s_z[5] = flip(s_z[5], tamper5);
    ps.add_scalars(&s_z);
    (Opening { point: [&low[..], r_mid, &rest[..]].concat(), slices: s_z }, input_lanes)
}

/// Byte `b` of word `x` at `8x + b` (zero-copy on little-endian).
#[inline(always)]
fn as_le_bytes(words: &[u64; 8]) -> &[u8; 64] {
    #[cfg(target_endian = "little")]
    // SAFETY: `[u64; 8]` is 64 contiguous little-endian bytes with alignment >= 1.
    unsafe { &*words.as_ptr().cast::<[u8; 64]>() }
}

/// lvm6 `zero-map`: the chunk the words' pass flags zero, [`instance_slices`]'s chunk.
const ZCHUNK_LOG: usize = 12;

#[inline(always)]
fn is_all_zero_f64(chunk: &[F64]) -> bool {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        use core::arch::x86_64::*;
        // SAFETY: AVX-512F (which implies AVX2/AVX) is enabled at compile time; `F64` is `repr(transparent)` over `u64`.
        unsafe {
            let ptr = chunk.as_ptr().cast::<u64>();
            let mut i = 0;
            while i + 64 <= chunk.len() {
                let a0 = _mm512_or_si512(_mm512_loadu_si512(ptr.add(i).cast()), _mm512_loadu_si512(ptr.add(i + 8).cast()));
                let a1 = _mm512_or_si512(
                    _mm512_loadu_si512(ptr.add(i + 16).cast()),
                    _mm512_loadu_si512(ptr.add(i + 24).cast()),
                );
                let a2 = _mm512_or_si512(
                    _mm512_loadu_si512(ptr.add(i + 32).cast()),
                    _mm512_loadu_si512(ptr.add(i + 40).cast()),
                );
                let a3 = _mm512_or_si512(
                    _mm512_loadu_si512(ptr.add(i + 48).cast()),
                    _mm512_loadu_si512(ptr.add(i + 56).cast()),
                );
                let acc = _mm512_or_si512(_mm512_or_si512(a0, a1), _mm512_or_si512(a2, a3));
                let half = _mm256_or_si256(_mm512_castsi512_si256(acc), _mm512_extracti64x4_epi64::<1>(acc));
                if _mm256_testz_si256(half, half) == 0 {
                    return false;
                }
                i += 64;
            }
            chunk[i..].iter().all(|w| w.0 == 0)
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        chunk.chunks_exact(64).all(|b| b.iter().fold(0, |a, w| a | w.0) == 0)
    }
}

/// Per `2^ZCHUNK_LOG`-word chunk of a slot, whether it is zero (the flags [`instance_slices`] skips by).
fn zero_map(table: &[F64]) -> Vec<bool> {
    assert!(table.len().is_multiple_of(1 << ZCHUNK_LOG));
    table.chunks_exact(1 << ZCHUNK_LOG).map(is_all_zero_f64).collect()
}

/// For each top bit `t`, live slot `s < live_slots` and instance `i` of a pack: the 64 slices of the stack's
/// column `s` over the rows `i + 16·pm + t·n/2` at `r_mid` (`2^|r_mid|` rows each). Entry `[live_slots*t + s][i][z]`.
fn instance_slices(stack: &[F64], zero: &[bool], n: usize, live_slots: usize, r_mid: &[F128]) -> Vec<[[F128; 64]; 16]> {
    assert_eq!(zero.len() << ZCHUNK_LOG, live_slots * n, "a flag per chunk of the live slots");
    assert!(r_mid.len() >= 8 && 16 << r_mid.len() == n / 2);
    let (lo, hi) = r_mid.split_at(8);
    let fold = BitFold::new(&eq_table(lo));
    let high = eq_table(hi);
    let half = n / 2;
    parallel::map_collect(2 * live_slots, |task| {
        let (t, s) = (task / live_slots, task % live_slots);
        let col = &stack[s * n + t * half..][..half];
        let z_base = (s * n + t * half) >> ZCHUNK_LOG;
        let mut acc = [[Prod8::ZERO; 8]; 16];
        for (c, &scale) in high.iter().enumerate() {
            if zero[z_base + c] || scale.is_zero() {
                continue;
            }
            let sv = F128x8::splat(scale);
            let chunk = &col[c << 12..][..1 << 12];
            for (i, acc) in acc.iter_mut().enumerate() {
                let mut cols = [core::mem::MaybeUninit::<[u8; ROWS]>::uninit(); 32];
                for (g, col) in cols.iter_mut().enumerate() {
                    let base = i + (g << 7);
                    let words: [u64; 8] = [
                        chunk[base].0,
                        chunk[base + 16].0,
                        chunk[base + 32].0,
                        chunk[base + 48].0,
                        chunk[base + 64].0,
                        chunk[base + 80].0,
                        chunk[base + 96].0,
                        chunk[base + 112].0,
                    ];
                    primitives::bits::bit_transpose_64bytes_into(as_le_bytes(&words), col);
                }
                let mut sums = [F128::ZERO; ROWS];
                // SAFETY: the loop above initialized all 32 entries of `cols`.
                fold.fold_columns(unsafe { &*cols.as_ptr().cast::<[[u8; ROWS]; 32]>() }, &mut sums);
                for (a, s8) in acc.iter_mut().zip(sums.as_chunks::<8>().0) {
                    *a ^= sv.mul_unreduced(F128x8::from_array(s8));
                }
            }
        }
        acc.map(|a| {
            let mut out = [F128::ZERO; 64];
            for (dst, p) in out.as_chunks_mut::<8>().0.iter_mut().zip(a) {
                *dst = p.reduce_lanes().to_array();
            }
            out
        })
    })
}

// ------------------------------------------------------------------ leanVM's `open.rs` round helpers (private there)

/// The sum over rows of the two tables' dot product: its round values at `0` and infinity.
fn round_values(a: &[F128], b: &[F128], width: usize) -> (F128, F128) {
    let mut zero = F128::ZERO;
    let mut infinity = F128::ZERO;
    for (a, b) in a.chunks_exact(2 * width).zip(b.chunks_exact(2 * width)) {
        for j in 0..width {
            zero += a[j] * b[j];
            infinity += (a[j] + a[width + j]) * (b[j] + b[width + j]);
        }
    }
    (zero, infinity)
}

fn fold(table: &[F128], width: usize, challenge: F128) -> Vec<F128> {
    table
        .chunks_exact(2 * width)
        .flat_map(|pair| (0..width).map(move |j| interp(pair[j], pair[width + j], challenge)))
        .collect()
}

/// Bind the leading variable of `scale * sum of a * b` in every round, down to one row of `a` (plain rounds
/// `R(2, g)`: `c₀, c₂` sent).
fn prove_rounds(
    ps: &mut ProverState,
    mut a: Vec<F128>,
    mut b: Vec<F128>,
    width: usize,
    scale: F128,
    value: &mut F128,
) -> (Vec<F128>, Vec<F128>, Vec<F128>) {
    let mut point = Vec::new();
    while a.len() > width {
        let (zero, infinity) = round_values(&a, &b, width);
        let (zero, infinity) = (scale * zero, scale * infinity);
        let coeffs = [zero, *value + infinity, infinity];
        ps.add_round_poly(&coeffs, false);
        let challenge = ps.sample();
        *value = poly_eval(&coeffs, challenge);
        point.push(challenge);
        a = fold(&a, width, challenge);
        b = fold(&b, width, challenge);
    }
    (a, b, point)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The lane maps are the bytes `0x44 ‖ l ‖ r` / `0x48 ‖ x` with Keccak-256 padding (FORMAT6 §6.2's bit sets).
    #[test]
    fn lanes_are_the_padded_bytes() {
        let mut x = 0x1234_5678_9abc_def0u64;
        let mut next = || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        for _ in 0..100 {
            let (l, r): ([u64; 4], [u64; 4]) = (std::array::from_fn(|_| next()), std::array::from_fn(|_| next()));
            let block = |msg: &[u8]| {
                let mut b = [0u8; 200];
                b[..msg.len()].copy_from_slice(msg);
                b[msg.len()] ^= 1;
                b[135] ^= 0x80;
                std::array::from_fn::<u64, 25, _>(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
            };
            let bytes = |w: &[u64]| w.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
            let node = [&[TAG_NODE][..], &bytes(&l), &bytes(&r)].concat();
            let item = [&[TAG_ITEM][..], &bytes(&l)].concat();
            assert_eq!(node_lanes(&l, &r), block(&node));
            assert_eq!(item_lanes(&l), block(&item));
            // And the digest is Keccak-256 of those bytes.
            let d = digest_of(&node_lanes(&l, &r));
            assert_eq!(bytes(&d), primitives::hash::hash(&node).to_vec());
        }
    }
}
