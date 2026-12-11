//! Unpacked (`packBits = 0`, no RMFE) Keccak-f\[1600\] GKR prover for Shape B (`D = 3, S = 8`).
//!
//! Each layer eliminates the 47-scalar RMFE product polynomial and `s` challenge (`κ = 1`),
//! running `n_log + seg_log` normalized eq-mode rounds directly over the bit-sliced states:
//! - Pass 1 (rounds `0..4`): bit-sliced `k = 4` SVO (`3^4 = 81` ternary points) folded with [`BitFold`].
//! - Pass 2 (rounds `4..6`): streaming 16-bit byte-LUT materialization of 4-row quads into L2 cache
//!   (`one u64 word = one quad`) with `F128x8` / `Prod8` SIMD quad accumulation.
//! - Pass 3 (rounds `6..8`): 64-bit byte-LUT materialization of the `2^(y_vars - 6)`-row `F128x8`
//!   table (`52 MB` at `n_log = 14, S = 8`, reused across layers) + `Quad` accumulation.
//! - Pass 4 (rounds `8..y_vars`): repeated 4-to-1 (and final 2-to-1 if odd) `F128x8` quad folds.
//! - Local stage: 11 position sumcheck rounds with `κ = 1`, followed by `t[0..3]` and `β`.
//!
//! Input opening skips the 4 low-bit instance rounds and runs only the `slot_log` slot rounds
//! directly on all `1 << slot_log` committed slots folded at `claim.point[..n_log]`.

use core::mem::MaybeUninit;

use primitives::bit_fold::{BLOCK as ROWS, BitFold};
use primitives::bits::bit_transpose_64bytes;
use primitives::field::{F64, F128, F128Unreduced, F128x8, Prod8, dot_base, dot_base4};
use primitives::hash::{RC, STATE_LANES};
use primitives::multilinear::{eq_table, interp, packed_eq, poly_eval};
use primitives::transcript::ProverState;
use verifier::keccak::{BITS, LANE_BITS, LOCAL_BITS, along, linear_transpose};

use crate::OutputClaim;
use crate::open::{Opening, Openings, WordOpening, le_bytes, prove_rounds};
use crate::protocol::{chi_weights, dot};
use crate::witness::{BLOCK_WORDS, LayerScratch, Shape, Witness, words};

const K_SVO: usize = 4;
const TERNARY_4: usize = 81;
const VEC_ROW: usize = BITS / 8;
const LOCAL_CHUNK: usize = 64;
const CHUNK_VARS: usize = 8;

/// For each Keccak lane `l < 25`, the base `F128x8` vector indices of `along(64*l, 1)` and `along(64*l, 2)`.
const SHIFTED_VECS: [(usize, usize); STATE_LANES] = {
    let mut out = [(0usize, 0usize); STATE_LANES];
    let mut l = 0;
    while l < STATE_LANES {
        let base = 5 * (l / 5);
        let l1 = (l % 5 + 1) % 5 + base;
        let l2 = (l % 5 + 2) % 5 + base;
        out[l] = (8 * l1, 8 * l2);
        l += 1;
    }
    out
};

/// True iff ternary index `t ∈ 0..81` has no digit equal to `2` (`∞`).
const IS_BINARY_T: [bool; TERNARY_4] = {
    let mut out = [false; TERNARY_4];
    let mut t = 0;
    while t < TERNARY_4 {
        out[t] = (t % 3 != 2) && ((t / 3) % 3 != 2) && ((t / 9) % 3 != 2) && (t / 27 != 2);
        t += 1;
    }
    out
};

#[derive(Clone)]
struct UnpackedClaim {
    value: F128,
    /// `shape.n_log` instance coordinates followed by `shape.seg_log()` segment coordinates.
    point: Vec<F128>,
    weights: Vec<F128>,
}

struct Quad([F128; 6]);

impl Quad {
    fn at(&self, r: F128) -> (F128, F128) {
        let [f0, f1, q01, q02, q13, q0123] = self.0;
        let r2 = r.square();
        (
            f0 + r * (f0 + f1 + q01) + r2 * q01,
            q02 + r * (q02 + q13 + q0123) + r2 * q0123,
        )
    }
}

type Row = [F128x8; VEC_ROW];
type ScratchRow = [MaybeUninit<F128x8>; VEC_ROW];

/// Reusable `F128x8` ping-pong table for `rounds 6..y_vars`.
struct UnpackedScratch {
    src: Vec<ScratchRow>,
    dst: Vec<ScratchRow>,
}

/// Read a prefix after its producer has written every vector in every row.
///
/// # Safety
/// All vectors in `rows` must have been initialized.
#[inline]
unsafe fn initialized_rows(rows: &[ScratchRow]) -> &[Row] {
    // SAFETY: MaybeUninit<T> has T's size and alignment, so both row layouts match.
    // The caller guarantees the entire slice is initialized.
    unsafe { core::slice::from_raw_parts(rows.as_ptr().cast::<Row>(), rows.len()) }
}

impl UnpackedScratch {
    fn new(shape: Shape) -> Self {
        let rows = 1usize << (shape.n_log + shape.seg_log() - 6);
        Self {
            src: vec![[MaybeUninit::uninit(); VEC_ROW]; rows],
            dst: vec![[MaybeUninit::uninit(); VEC_ROW]; (rows / 4).max(1)],
        }
    }
}

#[inline(always)]
fn pack4(v: u64) -> u64 {
    (v | (v >> 15) | (v >> 30) | (v >> 45)) & 0xF
}

/// Expand one `u64` word (4 groups of 16 instances) into 81 4-bit ternary masks.
#[inline(always)]
fn expand_word_ternary4(w: u64) -> [u64; TERNARY_4] {
    const M0: u64 = 0x5555_5555_5555_5555;
    const M1: u64 = 0x1111_1111_1111_1111;
    const M2: u64 = 0x0101_0101_0101_0101;
    const M3: u64 = 0x0001_0001_0001_0001;

    let a0_0 = w & M0;
    let a0_1 = (w >> 1) & M0;
    let a0 = [a0_0, a0_1, a0_0 ^ a0_1];

    let mut a1 = [0u64; 9];
    for d0 in 0..3 {
        let x = a0[d0];
        let e = x & M1;
        let o = (x >> 2) & M1;
        a1[d0] = e;
        a1[d0 + 3] = o;
        a1[d0 + 6] = e ^ o;
    }

    let mut a2 = [0u64; 27];
    for idx in 0..9 {
        let x = a1[idx];
        let e = x & M2;
        let o = (x >> 4) & M2;
        a2[idx] = e;
        a2[idx + 9] = o;
        a2[idx + 18] = e ^ o;
    }

    let mut out = [0u64; TERNARY_4];
    for idx in 0..27 {
        let x = a2[idx];
        let e = x & M3;
        let o = (x >> 8) & M3;
        out[idx] = pack4(e);
        out[idx + 27] = pack4(o);
        out[idx + 54] = pack4(e ^ o);
    }
    out
}

fn ternary(b: usize) -> usize {
    (0..K_SVO).fold(0, |acc, k| acc + (b >> k & 1) * 3usize.pow(k as u32))
}

fn bind(ps: &mut ProverState, coeffs: &[F128; 3], value: &mut F128, point: &mut Vec<F128>) -> F128 {
    ps.add_round_poly(coeffs, true);
    let challenge = ps.sample();
    *value = poly_eval(coeffs, challenge);
    point.push(challenge);
    challenge
}

fn round_coefficients(zero: F128, infinity: F128, value: F128, r: F128) -> [F128; 3] {
    let (c0, c2) = (zero, infinity);
    let c1 = (value + c0) * r.inv() + c2;
    [c0, c1, c2]
}

fn build_byte_lut(weights: &[F128; 8]) -> [F128; 256] {
    let mut lut = [F128::ZERO; 256];
    for b in 1..256usize {
        let lsb = b.trailing_zeros() as usize;
        lut[b] = lut[b ^ (1 << lsb)] + weights[lsb];
    }
    lut
}

fn pack_weights_vec(weights: &[F128]) -> ([F128x8; VEC_ROW], [F128x8; VEC_ROW]) {
    let mut w_vec = [F128x8::splat(F128::ZERO); VEC_ROW];
    let mut wc_vec = [F128x8::splat(F128::ZERO); VEC_ROW];
    for v in 0..VEC_ROW {
        let base = 8 * v;
        let w8: [F128; 8] = weights[base..][..8].try_into().unwrap();
        let wc8: [F128; 8] = std::array::from_fn(|k| w8[k] + weights[along(base + k, 2)]);
        w_vec[v] = F128x8::from_array(&w8);
        wc_vec[v] = F128x8::from_array(&wc8);
    }
    (w_vec, wc_vec)
}

/// Evaluate the 8 quad sums `[f0, q01, f2, q23, f1, q02, q13, q0123]` over 4 `F128x8` rows.
#[inline(always)]
fn quad_sums_vec(
    w_vec: &[F128x8; VEC_ROW],
    wc_vec: &[F128x8; VEC_ROW],
    rows: [&[F128x8; VEC_ROW]; 4],
) -> [F128; 8] {
    let [r0, r1, r2, r3] = rows;
    let mut a_f0 = Prod8::ZERO;
    let mut a_q01 = Prod8::ZERO;
    let mut a_f2 = Prod8::ZERO;
    let mut a_q23 = Prod8::ZERO;
    let mut a_f1 = Prod8::ZERO;
    let mut a_q02 = Prod8::ZERO;
    let mut a_q13 = Prod8::ZERO;
    let mut a_q0123 = Prod8::ZERO;
    for (lane, &(v1_base, v2_base)) in SHIFTED_VECS.iter().enumerate() {
        let v0_base = 8 * lane;
        for s in 0..8 {
            let v = v0_base + s;
            let v1 = v1_base + s;
            let v2 = v2_base + s;
            let w = w_vec[v];
            let wc = wc_vec[v];
            let wr0 = w * r0[v1];
            let wr1 = w * r1[v1];
            let wr2 = w * r2[v1];
            let wr3 = w * r3[v1];
            let b0 = r0[v2];
            let b1 = r1[v2];
            let b2 = r2[v2];
            let b3 = r3[v2];
            let wr01 = wr0 + wr1;
            let wr23 = wr2 + wr3;
            let b01 = b0 + b1;
            let b23 = b2 + b3;
            a_f0 ^= (wc + wr0).mul_unreduced(b0);
            a_q01 ^= wr01.mul_unreduced(b01);
            a_f2 ^= (wc + wr2).mul_unreduced(b2);
            a_q23 ^= wr23.mul_unreduced(b23);
            a_f1 ^= (wc + wr1).mul_unreduced(b1);
            a_q02 ^= (wr0 + wr2).mul_unreduced(b0 + b2);
            a_q13 ^= (wr1 + wr3).mul_unreduced(b1 + b3);
            a_q0123 ^= (wr01 + wr23).mul_unreduced(b01 + b23);
        }
    }
    [
        a_f0.reduce(),
        a_q01.reduce(),
        a_f2.reduce(),
        a_q23.reduce(),
        a_f1.reduce(),
        a_q02.reduce(),
        a_q13.reduce(),
        a_q0123.reduce(),
    ]
}

/// Evaluate `(f0, q01)` for a final pair of rows (when `y_vars - 6` is odd).
fn pair_sums_vec(
    w_vec: &[F128x8; VEC_ROW],
    wc_vec: &[F128x8; VEC_ROW],
    r0: &[F128x8; VEC_ROW],
    r1: &[F128x8; VEC_ROW],
) -> (F128, F128) {
    let mut a_f0 = Prod8::ZERO;
    let mut a_q01 = Prod8::ZERO;
    for (lane, &(v1_base, v2_base)) in SHIFTED_VECS.iter().enumerate() {
        let v0_base = 8 * lane;
        for s in 0..8 {
            let v = v0_base + s;
            let v1 = v1_base + s;
            let v2 = v2_base + s;
            let w = w_vec[v];
            let wc = wc_vec[v];
            let wr0 = w * r0[v1];
            let wr1 = w * r1[v1];
            let b0 = r0[v2];
            let b1 = r1[v2];
            a_f0 ^= (wc + wr0).mul_unreduced(b0);
            a_q01 ^= (wr0 + wr1).mul_unreduced(b0 + b1);
        }
    }
    (a_f0.reduce(), a_q01.reduce())
}

fn local_round_unpacked(tables: &[[F128; 4]]) -> [F128; 4] {
    let mut h = [F128::ZERO; 4];
    for pair in tables.as_chunks::<2>().0 {
        let [w, t0, t1, t2] = std::array::from_fn(|k| (pair[0][k], pair[0][k] + pair[1][k]));
        let u = (F128::ONE + t1.0, t1.1);
        let a = [
            t0.0 + u.0 * t2.0,
            t0.1 + u.0 * t2.1 + u.1 * t2.0,
            u.1 * t2.1,
        ];
        h[0] += w.0 * a[0];
        h[1] += w.0 * a[1] + w.1 * a[0];
        h[2] += w.0 * a[2] + w.1 * a[1];
        h[3] += w.1 * a[2];
    }
    h
}

/// Pass 1: bit-sliced `k = 4` SVO over the first 4 instance variables.
fn svo4_sums(
    witness: &Witness,
    rounds: &[usize],
    point: &[F128],
    w_vec: &[F128x8; VEC_ROW],
) -> Vec<F128> {
    let shape = witness.shape;
    let n_blocks = shape.n_blocks();
    let total_blks = shape.segments() * n_blocks;
    let n_chunks = total_blks.div_ceil(2);
    let y_vars = point.len();
    let (eq_lo, eq_hi) = if y_vars >= 10 {
        (eq_table(&point[4..10]), eq_table(&point[10..]))
    } else {
        let mut lo = eq_table(&point[4..9]);
        lo.resize(64, F128::ZERO);
        (lo, vec![F128::ONE])
    };
    let fold = BitFold::new(&eq_lo);
    let sums = parallel::map_reduce_with_state(
        n_chunks,
        || (LayerScratch::default(), LayerScratch::default(), vec![0u64; 5 * TERNARY_4 * 64]),
        || [F128Unreduced::ZERO; TERNARY_4],
        |(s0, s1, u_bits), acc, chunk| {
            let eq_chunk = eq_hi[chunk];
            if eq_chunk.is_zero() {
                return;
            }
            let g0 = 2 * chunk;
            let g1 = g0 + 1;
            let blk0 = witness.layer_in(rounds[g0 / n_blocks], g0 % n_blocks, s0);
            let blk1 = (g1 < total_blks).then(|| witness.layer_in(rounds[g1 / n_blocks], g1 % n_blocks, s1));

            let mut rows = [[0u8; 8]; ROWS];
            let mut bf = [F128::ZERO; ROWS];
            for row_y in 0..5 {
                for x in 0..5 {
                    let lane = 5 * row_y + x;
                    for z in 0..64 {
                        let j = 64 * lane + z;
                        let w0 = words(blk0, j);
                        let mut acc_t = [0u64; TERNARY_4];
                        for wi in 0..BLOCK_WORDS {
                            let nib = expand_word_ternary4(w0[wi]);
                            let sh = 4 * wi;
                            for t in 0..TERNARY_4 {
                                acc_t[t] |= nib[t] << sh;
                            }
                        }
                        if let Some(b1) = blk1 {
                            let w1 = words(b1, j);
                            for wi in 0..BLOCK_WORDS {
                                let nib = expand_word_ternary4(w1[wi]);
                                let sh = 32 + 4 * wi;
                                for t in 0..TERNARY_4 {
                                    acc_t[t] |= nib[t] << sh;
                                }
                            }
                        }
                        for t in 0..TERNARY_4 {
                            u_bits[(x * TERNARY_4 + t) * 64 + z] = acc_t[t];
                        }
                    }
                }

                for t in 0..TERNARY_4 {
                    let is_bin = IS_BINARY_T[t];
                    let mut lane_acc = Prod8::ZERO;
                    for x in 0..5 {
                        let lane = 5 * row_y + x;
                        let ba = (x * TERNARY_4 + t) * 64;
                        let bb = (((x + 1) % 5) * TERNARY_4 + t) * 64;
                        let bc = (((x + 2) % 5) * TERNARY_4 + t) * 64;
                        if is_bin {
                            for z in 0..64 {
                                let m = u_bits[ba + z] ^ (!u_bits[bb + z] & u_bits[bc + z]);
                                rows[z] = m.to_le_bytes();
                            }
                        } else {
                            for z in 0..64 {
                                let m = u_bits[bb + z] & u_bits[bc + z];
                                rows[z] = m.to_le_bytes();
                            }
                        }
                        fold.fold_block::<8>(&rows, &mut bf);
                        for s in 0..8 {
                            let v = F128x8::from_array(bf[8 * s..][..8].try_into().unwrap());
                            lane_acc ^= w_vec[8 * lane + s].mul_unreduced(v);
                        }
                    }
                    acc[t] ^= eq_chunk.mul_unreduced(lane_acc.reduce());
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
    sums.into_iter().map(F128Unreduced::reduce).collect()
}

/// Pass 2: streaming `lut4` quad pass for rounds `4, 5` (no large table allocation).
fn quad_pass_45(
    witness: &Witness,
    rounds: &[usize],
    c04: &[F128],
    claim_tail: &[F128],
    w_vec: &[F128x8; VEC_ROW],
    wc_vec: &[F128x8; VEC_ROW],
) -> ((F128, F128), Quad) {
    let shape = witness.shape;
    let n_blocks = shape.n_blocks();
    let total_blks = shape.segments() * n_blocks;
    let eq4 = eq_table(c04);
    let lut_lo = build_byte_lut(eq4[0..8].try_into().unwrap());
    let lut_hi = build_byte_lut(eq4[8..16].try_into().unwrap());
    let eq_q = eq_table(&claim_tail[1..]);

    let acc = parallel::map_reduce_with_state(
        total_blks,
        || {
            let z = [F128x8::splat(F128::ZERO); VEC_ROW];
            (LayerScratch::default(), vec![z; 4])
        },
        || [F128Unreduced::ZERO; 8],
        |(scratch, rows), acc, gb| {
            let blk = witness.layer_in(rounds[gb / n_blocks], gb % n_blocks, scratch);
            for wi in 0..BLOCK_WORDS {
                let eqv = eq_q[gb * BLOCK_WORDS + wi];
                if eqv.is_zero() {
                    continue;
                }
                for v in 0..VEC_ROW {
                    let base = 8 * v;
                    let mut a0 = [F128::ZERO; 8];
                    let mut a1 = [F128::ZERO; 8];
                    let mut a2 = [F128::ZERO; 8];
                    let mut a3 = [F128::ZERO; 8];
                    for k in 0..8 {
                        let bs = words(blk, base + k)[wi].to_le_bytes();
                        a0[k] = lut_lo[bs[0] as usize] + lut_hi[bs[1] as usize];
                        a1[k] = lut_lo[bs[2] as usize] + lut_hi[bs[3] as usize];
                        a2[k] = lut_lo[bs[4] as usize] + lut_hi[bs[5] as usize];
                        a3[k] = lut_lo[bs[6] as usize] + lut_hi[bs[7] as usize];
                    }
                    rows[0][v] = F128x8::from_array(&a0);
                    rows[1][v] = F128x8::from_array(&a1);
                    rows[2][v] = F128x8::from_array(&a2);
                    rows[3][v] = F128x8::from_array(&a3);
                }
                let qs = quad_sums_vec(w_vec, wc_vec, [&rows[0], &rows[1], &rows[2], &rows[3]]);
                for k in 0..8 {
                    acc[k] ^= eqv.mul_unreduced(qs[k]);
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
    let [f0, q01, f2, q23, f1, q02, q13, q0123] = acc.map(F128Unreduced::reduce);
    (
        (interp(f0, f2, claim_tail[0]), interp(q01, q23, claim_tail[0])),
        Quad([f0, f1, q01, q02, q13, q0123]),
    )
}

/// Pass 3: build `2^(y_vars - 6)`-row `F128x8` table via `lut6` and compute `Quad` for rounds `6, 7`.
fn build_table_and_quad_67(
    witness: &Witness,
    rounds: &[usize],
    c06: &[F128],
    claim_tail: &[F128],
    w_vec: &[F128x8; VEC_ROW],
    wc_vec: &[F128x8; VEC_ROW],
    dst: &mut [ScratchRow],
) -> ((F128, F128), Quad) {
    let shape = witness.shape;
    let n_blocks = shape.n_blocks();
    let total_blks = shape.segments() * n_blocks;
    let eq6 = eq_table(c06);
    assert_eq!(dst.len(), total_blks * BLOCK_WORDS);
    let lut6: [[F128; 256]; 8] =
        std::array::from_fn(|b| build_byte_lut(eq6[8 * b..][..8].try_into().unwrap()));
    let eq_q = eq_table(&claim_tail[1..]);
    let ptr = parallel::SendPtr(dst.as_mut_ptr());

    let acc = parallel::map_reduce_with_state(
        total_blks,
        LayerScratch::default,
        || [F128Unreduced::ZERO; 8],
        |scratch, acc, gb| {
            let blk = witness.layer_in(rounds[gb / n_blocks], gb % n_blocks, scratch);
            // SAFETY: each block `gb` owns disjoint rows `gb * 8 .. (gb + 1) * 8`.
            let out = unsafe { ptr.slice(gb * BLOCK_WORDS, BLOCK_WORDS) };
            for wi in 0..BLOCK_WORDS {
                let row = &mut out[wi];
                for v in 0..VEC_ROW {
                    let base = 8 * v;
                    let mut vals = [F128::ZERO; 8];
                    for k in 0..8 {
                        let bs = words(blk, base + k)[wi].to_le_bytes();
                        vals[k] = (lut6[0][bs[0] as usize] + lut6[1][bs[1] as usize])
                            + (lut6[2][bs[2] as usize] + lut6[3][bs[3] as usize])
                            + (lut6[4][bs[4] as usize] + lut6[5][bs[5] as usize])
                            + (lut6[6][bs[6] as usize] + lut6[7][bs[7] as usize]);
                    }
                    row[v].write(F128x8::from_array(&vals));
                }
            }
            // SAFETY: the loops above wrote every vector in this task's rows.
            let out = unsafe { initialized_rows(out) };
            // Two quads per block (`0..4` and `4..8`) while hot in cache.
            for q_sub in 0..2 {
                let eqv = eq_q[gb * 2 + q_sub];
                if eqv.is_zero() {
                    continue;
                }
                let base = q_sub * 4;
                let qs = quad_sums_vec(
                    w_vec,
                    wc_vec,
                    [&out[base], &out[base + 1], &out[base + 2], &out[base + 3]],
                );
                for k in 0..8 {
                    acc[k] ^= eqv.mul_unreduced(qs[k]);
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
    let [f0, q01, f2, q23, f1, q02, q13, q0123] = acc.map(F128Unreduced::reduce);
    (
        (interp(f0, f2, claim_tail[0]), interp(q01, q23, claim_tail[0])),
        Quad([f0, f1, q01, q02, q13, q0123]),
    )
}

/// Fold `src` (length `4 * m_out`) into `dst` (length `m_out`) with `[c0, c1]`, and compute next round's
/// `Quad` (if `m_out >= 4`) or pair (if `m_out == 2`) while rows are hot in cache.
fn fold4_and_sum(
    src: &[Row],
    dst: &mut [ScratchRow],
    chals: [F128; 2],
    claim_tail: &[F128],
    w_vec: &[F128x8; VEC_ROW],
    wc_vec: &[F128x8; VEC_ROW],
) -> ((F128, F128), Option<Quad>) {
    let m_out = dst.len();
    assert!(m_out.is_power_of_two() && src.len() == 4 * m_out);
    let eq_f = eq_table(&chals);
    let [e0, e1, e2, e3] = [
        F128x8::splat(eq_f[0]),
        F128x8::splat(eq_f[1]),
        F128x8::splat(eq_f[2]),
        F128x8::splat(eq_f[3]),
    ];
    let fold_row = |out_idx: usize, dst_row: &mut ScratchRow| {
        let base = 4 * out_idx;
        let r0 = &src[base];
        let r1 = &src[base + 1];
        let r2 = &src[base + 2];
        let r3 = &src[base + 3];
        for v in 0..VEC_ROW {
            let acc = (e0.mul_unreduced(r0[v]) ^ e1.mul_unreduced(r1[v]))
                ^ (e2.mul_unreduced(r2[v]) ^ e3.mul_unreduced(r3[v]));
            dst_row[v].write(acc.reduce_lanes());
        }
    };

    if m_out >= 4 {
        let n_quads = m_out / 4;
        let eq_q = eq_table(&claim_tail[1..]);
        let ptr = parallel::SendPtr(dst.as_mut_ptr());
        let acc = parallel::map_reduce(
            n_quads,
            || [F128Unreduced::ZERO; 8],
            |q| {
                // SAFETY: each quad `q` owns disjoint rows `4 * q .. 4 * q + 4`.
                let out = unsafe { ptr.slice(4 * q, 4) };
                for k in 0..4 {
                    fold_row(4 * q + k, &mut out[k]);
                }
                let eqv = eq_q[q];
                if eqv.is_zero() {
                    return [F128Unreduced::ZERO; 8];
                }
                // SAFETY: fold_row wrote all four rows above.
                let out = unsafe { initialized_rows(out) };
                let qs = quad_sums_vec(w_vec, wc_vec, [&out[0], &out[1], &out[2], &out[3]]);
                std::array::from_fn(|k| eqv.mul_unreduced(qs[k]))
            },
            |mut a, b| {
                for (x, y) in a.iter_mut().zip(b) {
                    *x ^= y;
                }
                a
            },
        );
        let [f0, q01, f2, q23, f1, q02, q13, q0123] = acc.map(F128Unreduced::reduce);
        (
            (interp(f0, f2, claim_tail[0]), interp(q01, q23, claim_tail[0])),
            Some(Quad([f0, f1, q01, q02, q13, q0123])),
        )
    } else if m_out == 2 {
        fold_row(0, &mut dst[0]);
        fold_row(1, &mut dst[1]);
        // SAFETY: fold_row filled both destination rows.
        let rows = unsafe { initialized_rows(dst) };
        let (f0, q01) = pair_sums_vec(w_vec, wc_vec, &rows[0], &rows[1]);
        ((f0, q01), None)
    } else {
        debug_assert_eq!(m_out, 1);
        fold_row(0, &mut dst[0]);
        ((F128::ZERO, F128::ZERO), None)
    }
}

fn prove_layer_unpacked(
    ps: &mut ProverState,
    witness: &Witness,
    scratch: &mut UnpackedScratch,
    step: usize,
    claim: &UnpackedClaim,
) -> UnpackedClaim {
    let shape = witness.shape;
    let y_vars = claim.point.len();
    debug_assert_eq!(y_vars, shape.n_log + shape.seg_log());
    let rounds: Vec<usize> = (0..shape.segments()).map(|m| shape.round(m, step)).collect();

    // Stage 0: subtract iota.
    let seg_eq = eq_table(&claim.point[shape.n_log..]);
    let mut iota = F128::ZERO;
    for (m, &sm) in seg_eq.iter().enumerate() {
        let rc = RC[rounds[m] - 1];
        let mut s = F128::ZERO;
        for z in 0..64 {
            if (rc >> z) & 1 == 1 {
                s += claim.weights[z];
            }
        }
        iota += sm * s;
    }
    let mut value = claim.value + iota;
    let (w_vec, wc_vec) = pack_weights_vec(&claim.weights);

    // Pass 1: rounds 0..4 via k=4 bit-sliced SVO.
    let mut sums = tracing::info_span!("SVO4").in_scope(|| svo4_sums(witness, &rounds, &claim.point, &w_vec));
    let mut point = Vec::with_capacity(y_vars);
    for i in 0..K_SVO {
        let later = eq_table(&claim.point[i + 1..K_SVO]);
        let mut h = [F128::ZERO; 3];
        for (b, &eqv) in later.iter().enumerate() {
            let tb = ternary(b);
            for d in 0..3 {
                h[d] += eqv * sums[d + 3 * tb];
            }
        }
        let coeffs = [h[0], h[0] + h[1] + h[2], h[2]];
        debug_assert_eq!(coeffs[0] + claim.point[i] * (coeffs[1] + coeffs[2]), value);
        let chal = bind(ps, &coeffs, &mut value, &mut point);
        sums = sums
            .as_chunks::<3>()
            .0
            .iter()
            .map(|v| v[0] + chal * (v[0] + v[1]) + (chal.square() + chal) * v[2])
            .collect();
    }

    // Pass 2: rounds 4, 5 streaming via lut4 + Quad.
    let (vals4, quad45) = tracing::info_span!("Pass45").in_scope(|| {
        quad_pass_45(witness, &rounds, &point[..4], &claim.point[5..], &w_vec, &wc_vec)
    });
    let coeffs4 = round_coefficients(vals4.0, vals4.1, value, claim.point[4]);
    let c4 = bind(ps, &coeffs4, &mut value, &mut point);
    let vals5 = quad45.at(c4);
    let coeffs5 = round_coefficients(vals5.0, vals5.1, value, claim.point[5]);
    let _c5 = bind(ps, &coeffs5, &mut value, &mut point);

    // Pass 3: build 2^(y_vars - 6)-row table via lut6 and compute rounds 6, 7.
    let mut cur_len = 1usize << (y_vars - 6);
    let (mut vals, mut quad) = tracing::info_span!("Pass67").in_scope(|| {
        let (v, q) = build_table_and_quad_67(
            witness,
            &rounds,
            &point[..6],
            &claim.point[7..],
            &w_vec,
            &wc_vec,
            &mut scratch.src[..cur_len],
        );
        (v, Some(q))
    });

    // Pass 4: rounds 6..y_vars on ping-pong F128x8 tables.
    let mut i = 6;
    let mut src_is_a = true;
    while i < y_vars {
        if let Some(q) = quad.take() {
            let coeffs0 = round_coefficients(vals.0, vals.1, value, claim.point[i]);
            let c0 = bind(ps, &coeffs0, &mut value, &mut point);
            let vals1 = q.at(c0);
            let coeffs1 = round_coefficients(vals1.0, vals1.1, value, claim.point[i + 1]);
            let c1 = bind(ps, &coeffs1, &mut value, &mut point);
            i += 2;
            let next_len = cur_len / 4;
            let tail = claim.point.get(i + 1..).unwrap_or(&[]);
            let (nv, nq) = if src_is_a {
                fold4_and_sum(
                    // SAFETY: pass 3 or the preceding fold filled the active prefix.
                    unsafe { initialized_rows(&scratch.src[..cur_len]) },
                    &mut scratch.dst[..next_len],
                    [c0, c1],
                    tail,
                    &w_vec,
                    &wc_vec,
                )
            } else {
                fold4_and_sum(
                    // SAFETY: the preceding fold filled the active prefix.
                    unsafe { initialized_rows(&scratch.dst[..cur_len]) },
                    &mut scratch.src[..next_len],
                    [c0, c1],
                    tail,
                    &w_vec,
                    &wc_vec,
                )
            };
            vals = nv;
            quad = nq;
            cur_len = next_len;
            src_is_a = !src_is_a;
        } else {
            debug_assert_eq!(cur_len, 2);
            debug_assert_eq!(i + 1, y_vars);
            let coeffs = round_coefficients(vals.0, vals.1, value, claim.point[i]);
            let c0 = bind(ps, &coeffs, &mut value, &mut point);
            i += 1;
            let ch = F128x8::splat(c0);
            let (src, dst) = if src_is_a {
                (&scratch.src, &mut scratch.dst)
            } else {
                (&scratch.dst, &mut scratch.src)
            };
            // SAFETY: pass 3 or the last fold initialized both active rows.
            let rows = unsafe { initialized_rows(&src[..2]) };
            for v in 0..VEC_ROW {
                let lo = rows[0][v];
                let hi = rows[1][v];
                dst[0][v].write(lo + ch * (lo + hi));
            }
            cur_len = 1;
            src_is_a = !src_is_a;
        }
    }
    debug_assert_eq!(cur_len, 1);
    let final_table = if src_is_a { &scratch.src } else { &scratch.dst };
    // SAFETY: the last fold initialized the final row.
    let final_row = &unsafe { initialized_rows(&final_table[..1]) }[0];
    let mut t0 = [F128::ZERO; BITS];
    for (v, dst) in final_row.iter().zip(t0.as_chunks_mut::<8>().0) {
        *dst = v.to_array();
    }

    // Local 11 position rounds (κ = 1).
    let mut tables: Vec<[F128; 4]> = (0..BITS)
        .map(|j| [claim.weights[j], t0[j], t0[along(j, 1)], t0[along(j, 2)]])
        .collect();
    let mut local = Vec::with_capacity(LOCAL_BITS);
    for _ in 0..LOCAL_BITS {
        if tables.len() % 2 == 1 {
            tables.push([F128::ZERO; 4]);
        }
        let par = tables.len() >= 4 * LOCAL_CHUNK;
        let coeffs = if par {
            let n = tables.len().div_ceil(2 * LOCAL_CHUNK);
            parallel::map_reduce(
                n,
                || [F128::ZERO; 4],
                |c| {
                    local_round_unpacked(
                        &tables[2 * LOCAL_CHUNK * c..(2 * LOCAL_CHUNK * (c + 1)).min(tables.len())],
                    )
                },
                |a, b| std::array::from_fn(|k| a[k] + b[k]),
            )
        } else {
            local_round_unpacked(&tables)
        };
        ps.add_round_poly(&coeffs, false);
        let chal = ps.sample();
        local.push(chal);
        let fold = |[lo, hi]: &[[F128; 4]; 2]| -> [F128; 4] {
            std::array::from_fn(|k| interp(lo[k], hi[k], chal))
        };
        tables = if par {
            let pairs = tables.as_chunks::<2>().0;
            parallel::map_collect(pairs.len(), |idx| fold(&pairs[idx]))
        } else {
            tables.as_chunks::<2>().0.iter().map(fold).collect()
        };
    }

    let t = [1, 2, 3].map(|k| tables[0][k]);
    ps.add_scalars(&t);
    ps.grind(fiat_shamir::grinding_bits(2));
    let beta = ps.sample();
    UnpackedClaim {
        value: t[0] + beta * (t[1] + beta * t[2]),
        point,
        weights: linear_transpose(&chi_weights(&eq_table(&local), beta)),
    }
}

/// Slot weights for an unpacked claim (`point = inst ++ seg`, length `n_log + seg_log`).
fn slot_weights_unpacked(shape: Shape, claim: &UnpackedClaim, first: usize, count: usize) -> Vec<F128> {
    let segments = eq_table(&claim.point[shape.n_log..]);
    let mut out = vec![F128::ZERO; 64 << shape.slot_log()];
    for segment in 0..count {
        let base = 64 * STATE_LANES * (first + segment);
        for j in 0..BITS {
            out[base + j] = segments[segment] * claim.weights[j];
        }
    }
    out
}

fn word_weights_unpacked(shape: Shape, claim: &UnpackedClaim) -> Vec<F128> {
    slot_weights_unpacked(shape, claim, 1, shape.segments() - 1)
        .into_iter()
        .step_by(64)
        .collect()
}

/// Fold bit-slices `0..64` of ALL `1 << shape.slot_log()` committed slots at `instance` using [`BitFold`].
fn all_slices(shape: Shape, committed: &[F64], instance: &[F128]) -> Vec<F128> {
    let (n, n_slots) = (shape.n(), 1usize << shape.slot_log());
    let (low, high) = instance.split_at(CHUNK_VARS);
    let (fold, high) = (BitFold::new(&eq_table(low)), eq_table(high));
    let n_chunks = n >> CHUNK_VARS;
    let slices = parallel::fold_reduce(
        n_chunks * n_slots,
        || vec![[F128Unreduced::ZERO; 64]; n_slots],
        |acc, task| {
            let (chunk, slot) = (task / n_slots, task % n_slots);
            let steps = &committed[slot * n + (chunk << CHUNK_VARS)..][..1 << CHUNK_VARS];
            if steps.iter().all(|w| w.0 == 0) {
                return;
            }
            let mut cols = [[0u8; ROWS]; (1 << CHUNK_VARS) / 8];
            for (col, steps) in cols.iter_mut().zip(steps.as_chunks::<8>().0) {
                bit_transpose_64bytes(&le_bytes(&steps.map(|step| step.0)), col);
            }
            let mut sums = [F128::ZERO; ROWS];
            fold.fold_columns(&cols, &mut sums);
            for (a, sum) in acc[slot].iter_mut().zip(sums) {
                *a ^= high[chunk].mul_unreduced(sum);
            }
        },
        |mut a, b| {
            for (x, y) in a.iter_mut().flatten().zip(b.iter().flatten()) {
                *x ^= *y;
            }
            a
        },
    );
    let mut out = Vec::with_capacity(64 * n_slots);
    for slot in slices {
        for s in slot {
            out.push(s.reduce());
        }
    }
    out
}

/// Unpacked (`packBits = 0`) Keccak GKR reduction for Shape B (`D = 3, S = 8`).
pub(crate) fn prove_unpacked(
    witness: &Witness,
    ps: &mut ProverState,
    committed: &[F64],
    output: &OutputClaim,
) -> Openings {
    let shape = witness.shape;
    assert_eq!(committed.len(), 1 << shape.stack_log(), "whole committed block");
    assert_eq!(output.instance.len(), shape.n_log);

    ps.grind(fiat_shamir::grinding_bits((shape.seg_log() + LANE_BITS) as u128));
    let (segment, r_lane) = (ps.sample_vec(shape.seg_log()), ps.sample_vec(LANE_BITS));

    let lanes_eq = eq_table(&r_lane);
    let last = eq_table(&segment)[shape.segments() - 1] * dot(&lanes_eq[..STATE_LANES], &output.lanes);
    let mut first = UnpackedClaim {
        value: last,
        point: [&output.instance[..], &segment[..]].concat(),
        weights: (0..BITS)
            .map(|j| lanes_eq[j / 64] * F128::new(1 << (j % 64), 0))
            .collect(),
    };

    let instance = &output.instance;
    let n = shape.n();
    let (folded, committed_value) = tracing::info_span!("Outputs").in_scope(|| {
        let total_slots = 1usize << shape.slot_log();
        let eq = packed_eq(instance);
        let mut words = vec![F128::ZERO; total_slots];
        let vals: Vec<[F128; 4]> = parallel::map_collect(total_slots / 4, |g| {
            let base = 4 * g;
            let slices: [&[F64]; 4] = std::array::from_fn(|k| &committed[(base + k) * n..][..n]);
            let live: [bool; 4] = std::array::from_fn(|k| slices[k].iter().any(|w| w.0 != 0));
            if !live[0] && !live[1] && !live[2] && !live[3] {
                return [F128::ZERO; 4];
            }
            if live[0] && live[1] && live[2] && live[3] {
                return dot_base4(&eq, slices).map(F128Unreduced::reduce);
            }
            std::array::from_fn(|k| if live[k] { dot_base(&eq, slices[k]).reduce() } else { F128::ZERO })
        });
        for (g, v) in vals.into_iter().enumerate() {
            words[4 * g..4 * g + 4].copy_from_slice(&v);
        }
        let value = dot(&words, &word_weights_unpacked(shape, &first));
        (words, value)
    });
    if shape.segments() > 1 {
        ps.add_scalar(committed_value);
    }
    first.value += committed_value;

    let mut claim = first.clone();
    let mut scratch = UnpackedScratch::new(shape);
    for step in 0..shape.depth {
        claim = tracing::info_span!("Layer", step)
            .in_scope(|| prove_layer_unpacked(ps, witness, &mut scratch, step, &claim));
    }

    let _span = tracing::info_span!("Openings").entered();
    let outputs = (shape.segments() > 1).then(|| {
        let mut val = committed_value;
        let (word, _, slot) =
            prove_rounds(ps, folded, word_weights_unpacked(shape, &first), 1, F128::ONE, &mut val);
        let word = word[0];
        ps.add_scalar(word);
        WordOpening {
            point: [instance.as_slice(), &slot].concat(),
            value: word,
        }
    });

    let inst_end = &claim.point[..shape.n_log];
    let at_instance = all_slices(shape, committed, inst_end);
    let weights = slot_weights_unpacked(shape, &claim, 0, shape.segments());
    let mut value = claim.value;
    debug_assert_eq!(dot(&at_instance, &weights), value);
    let (slices, _, slot) = prove_rounds(ps, at_instance, weights, 64, F128::ONE, &mut value);
    ps.add_scalars(&slices);
    let inputs = Opening {
        point: [inst_end, &slot].concat(),
        slices,
    };

    Openings { outputs, inputs }
}
