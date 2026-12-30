//! Standalone independent Rust verifier for `SmallCapsS2` + `stage2A` (`PH` 37 riding stretches + `H(0)` + `Mask24` +
//! unpadded exact-length `minPackedBytes2..=packedBytes2` wire proofs), plus the `verify6` and `stream16` CLI drivers.
//!
//! Normative Lean references:
//! - `SmallCapsDense2.lean`, `SmallCapsS2V.lean`, `SmallCapsS2Verify.lean`, `MultiproofCodec.lean`
//! - `Lvm6RideSched17.lean`, `Lvm6RideSound.lean`, `Lvm6RideTwin.lean`, `Lvm6RideTwinK.lean`, `Lvm6RideTwinD.lean`
//! - `Lvm6RideAdv2.lean`, `TailAdvice2.lean`

use std::collections::HashMap;
use std::path::Path;
use std::time::Instant;

use fs6::codec;
use fs6::merkle::{node_query_trimmed, positions as draw_merkle_positions};
use fs6::params::{EVERY_L0_LEAF, P17_EVERY};
use fs6::schedule::{MAGIC, STAGE2A_PH, Stage2Rider};
use fs6::{Digest, Oracle, Trace};
use primitives::field::{F64, F128};
use primitives::multilinear::{eq_table, poly_eval};
use r3core::claim::{PClaim, RingMap, batch_scales, eq_eval, mle_ext, selector};
use r3core::layout::{HALF_LOG, MSG_LANES, SP17, SPLIT, XL};
use r3typed::Acc;
use r3typed::circuit::{Circuit, PHI_VARS, X_VARS};
use verifier::keccak::{
    BITS, EMBED_BITS, LANE_BITS, PACK, PRODUCT_BITS, RMFE_EMBED, RMFE_PROJECT, along, h_lane_weights,
    linear_transpose,
};
use verifier::{K, Subspace};

use crate::format::{QUERY_CAP, Signed, from_file, sig_ok, to_file, toy_sign, trace_digest};
use crate::keccak::{leaf_stmt, node_stmt};
use crate::smallcaps::{
    CK_CHAIN, FRONT_BYTES, SHORT_FRONT_BYTES, checkpoint_of, expand_front_with_end, is_compact_len,
};

const STATE_LANES: usize = 25;
const PACK_BITS: usize = 4;

/// Live 24 half-slots in descending L0 `Mask24` leaf order (`EV544_LIVE_SLOTS_24`).
const MASK24_LIVE_SLOTS: [usize; 24] = [
    30, 29, 28, 27, 26, 25, 24,
    20, 19, 18, 17, 16,
    14, 12, 10, 8,
    7, 6, 5, 4, 3, 2, 1, 0,
];

/// Keccak-f[1600] round constants (FIPS 202).
const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B,
    0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088,
    0x0000000080008009, 0x000000008000000A, 0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
    0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

const CP_BITS: [(usize, usize); 4] = [(0, 2), (0, 6), (8, 8), (16, 63)];
const CL_BITS: [(usize, usize); 4] = [(0, 3), (0, 6), (4, 8), (16, 63)];

/// Summary of an accepted `SmallCapsS2` + `stage2A` signed proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyReport {
    pub is_node: bool,
    pub pi_bytes: usize,
    pub payload_bytes: usize,
    pub trace_queries: usize,
    pub chain_queries: usize,
    pub acc_out: Acc,
}

#[inline]
fn req(cond: bool, msg: impl Into<String>) -> Result<(), String> {
    if cond { Ok(()) } else { Err(msg.into()) }
}

#[inline]
fn f_of(e: fs6::E) -> F128 {
    F128::new(e[0], e[1])
}

#[inline]
fn fs_f(x: F128) -> fs6::E {
    [x.c0, x.c1]
}

#[inline]
fn dot_f(a: &[F128], b: &[F128]) -> F128 {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(F128::ZERO, |acc, (&x, &y)| acc + x * y)
}

fn instance_weights(s: F128) -> [F128; PACK] {
    let mut powers = [F128::ONE; EMBED_BITS];
    for b in 1..EMBED_BITS {
        powers[b] = powers[b - 1] * s;
    }
    std::array::from_fn(|idx| {
        let e = RMFE_EMBED[idx];
        (0..EMBED_BITS)
            .filter(|b| (e >> b) & 1 == 1)
            .fold(F128::ZERO, |acc, b| acc + powers[b])
    })
}

fn pull_back(w: &[F128], o: usize, z: usize) -> F128 {
    if z < 56 { w[64 * o + z + 8] } else { w[64 * (o + 1) + z - 56] }
}

#[derive(Clone, Copy)]
struct FoldRoundF {
    alpha: F128,
    beta: F128,
}

impl FoldRoundF {
    fn next_claim(&self, claim: F128, t: &[F128; 4]) -> F128 {
        let (u0, w, c0, c1) = (t[0], t[1], t[2], t[3]);
        let (a, b) = (self.alpha, self.beta);
        u0 + b * c0 + a * (u0 + claim + a * w + b * (c0 + c1))
    }
}

fn fold_row_f(mut v: Vec<F128>, x: K, rounds: &[FoldRoundF]) -> F128 {
    for r in rounds {
        let bx = F128::new(x.0, 0);
        let affine = r.alpha + r.beta * bx;
        let half = v.len() / 2;
        for i in 0..half {
            v[i] = v[2 * i + 1] + affine * v[2 * i];
        }
        v.truncate(half);
    }
    assert_eq!(v.len(), 1);
    v[0]
}

fn novel_basis_k(what: &[K], count: usize) -> Vec<K> {
    let mut basis = vec![K(1)];
    for &v in what {
        if basis.len() >= count {
            break;
        }
        let doubled: Vec<K> = basis.iter().map(|&b| b * v).collect();
        basis.extend(doubled);
    }
    basis.truncate(count);
    basis
}

fn novel_eval_f(p: &[F128], what: &[K]) -> F128 {
    let basis = novel_basis_k(what, p.len());
    p.iter()
        .zip(basis)
        .fold(F128::ZERO, |acc, (&c, b)| acc + c.mul_base(F64(b.0)))
}

fn induced_weight_f(mu: usize, queries: &[usize], weights: &[F128], point: &[F128]) -> F128 {
    assert_eq!(point.len(), mu);
    let sub = Subspace::new(mu);
    let mut total = F128::ZERO;
    for (&w, &q) in weights.iter().zip(queries) {
        let what = sub.at(K(q as u64));
        let mut prod = w;
        for (&c, &v) in point.iter().zip(&what) {
            prod *= F128::ONE + c.mul_base(F64(1 ^ v.0));
        }
        total += prod;
    }
    total
}

fn powers_f(base: F128, count: usize) -> Vec<F128> {
    let mut out = Vec::with_capacity(count);
    let mut p = F128::ONE;
    for _ in 0..count {
        out.push(p);
        p *= base;
    }
    out
}

/// Unpack a `192 B` L0 `Mask24` leaf into the `32`-element `F128` row folded by WHIR level 0.
fn unpack_mask24_leaf(leaf: &[u8]) -> Result<Vec<F128>, String> {
    req(leaf.len() == EVERY_L0_LEAF, "L0 leaf byte length mismatch")?;
    let mut row = vec![F128::ZERO; 32];
    for (idx, chunk) in leaf.chunks_exact(8).enumerate() {
        let slot = MASK24_LIVE_SLOTS[idx];
        row[slot] = F128::new(u64::from_le_bytes(chunk.try_into().unwrap()), 0);
    }
    Ok(row)
}

fn unpack_ext_leaf(leaf: &[u8]) -> Vec<F128> {
    leaf.chunks_exact(16).map(|b| f_of(codec::get_e(b))).collect()
}

/// Exact replica of Lean `MultiproofCodec.Reader` (`252`-bit nibble-paired siblings, reset per `climb 0`).
struct PayloadReader<'a> {
    input: &'a [u8],
    next: usize,
    nib: Option<u8>,
}

impl<'a> PayloadReader<'a> {
    fn new(input: &'a [u8]) -> Self {
        Self { input, next: 0, nib: None }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        req(self.nib.is_none(), "MultiproofCodec.Reader.take while nibble pending")?;
        req(self.next + n <= self.input.len(), "multiproof payload underflow in take")?;
        let s = &self.input[self.next..self.next + n];
        self.next += n;
        Ok(s)
    }

    fn digest(&mut self) -> Result<Digest, String> {
        match self.nib {
            None => {
                req(self.next + 32 <= self.input.len(), "multiproof payload underflow in digest (32B)")?;
                let shared = self.input[self.next + 24];
                let b24 = shared & 0xF0;
                let rem = (shared & 0x0F) << 4;
                let mut d = [0u8; 32];
                d[..24].copy_from_slice(&self.input[self.next..self.next + 24]);
                d[24] = b24;
                d[25..32].copy_from_slice(&self.input[self.next + 25..self.next + 32]);
                self.next += 32;
                self.nib = Some(rem);
                Ok(d)
            }
            Some(b24) => {
                req(self.next + 31 <= self.input.len(), "multiproof payload underflow in digest (31B)")?;
                let mut d = [0u8; 32];
                d[..24].copy_from_slice(&self.input[self.next..self.next + 24]);
                d[24] = b24;
                d[25..32].copy_from_slice(&self.input[self.next + 24..self.next + 31]);
                self.next += 31;
                self.nib = None;
                Ok(d)
            }
        }
    }

    fn finish_batch(&mut self) {
        self.nib = None;
    }

    fn is_at_exact_end(&self) -> bool {
        self.next == self.input.len() && self.nib.is_none()
    }
}

/// Strict Fiat-Shamir chain reader replaying against the physical signed trace `tr`.
/// Queries `0..838`, `2188..2219`, `2955..2969`, `3462..3471` are Fiat-Shamir chain queries (`892` total);
/// opening batches sit at `i0 = [838, 2219, 2969]`.
struct ChainReplay<'a> {
    tr: &'a [(Vec<u8>, Digest)],
    tr_pos: usize,
    chain_queries: usize,
    ck: Digest,
    checked_ck: bool,
    front: Vec<u8>,
    off: usize,
    st: Digest,
    buf: Vec<u8>,
    in_group: bool,
    forbidden: Vec<usize>,
}

impl<'a> ChainReplay<'a> {
    fn start(tr: &'a [(Vec<u8>, Digest)], front: Vec<u8>, hdr_len: usize, ck: Digest) -> Result<Self, String> {
        let mut s = Self {
            tr,
            tr_pos: 0,
            chain_queries: 0,
            ck,
            checked_ck: false,
            front,
            off: hdr_len,
            st: [0u8; 32],
            buf: Vec::new(),
            in_group: false,
            forbidden: P17_EVERY.forbidden_lengths(),
        };
        let a0 = s.ask_chain(&fs6::transcript::Q0)?;
        let mut seed_q = Vec::with_capacity(32 + hdr_len);
        seed_q.extend_from_slice(&a0);
        seed_q.extend_from_slice(&s.front[..hdr_len]);
        s.st = s.ask_chain(&seed_q)?;
        Ok(s)
    }

    fn ask_raw(&mut self, expected_q: &[u8]) -> Result<Digest, String> {
        let idx = self.tr_pos;
        let (tq, ta) = self.tr.get(idx).ok_or_else(|| format!("trace truncated at query {idx}"))?;
        if tq.as_slice() != expected_q {
            return Err(format!(
                "trace query mismatch at tr[{idx}] (got {} B, want {} B)",
                tq.len(),
                expected_q.len()
            ));
        }
        self.tr_pos += 1;
        Ok(*ta)
    }

    fn ask_chain(&mut self, q: &[u8]) -> Result<Digest, String> {
        req(!self.forbidden.contains(&q.len()), format!("forbidden chain query length {}", q.len()))?;
        let idx = self.tr_pos;
        let ans = self.ask_raw(q)?;
        self.chain_queries += 1;
        if idx == CK_CHAIN {
            req(ans == self.ck, "ckByte2 checkpoint mismatch at trace[794]")?;
            self.checked_ck = true;
        }
        Ok(ans)
    }

    /// Fill a derived `FE2` scalar at `front[byte_off..byte_off + 16]` (checking that it was zero-initialized by `expand_front`).
    fn fill_derived_e(&mut self, byte_off: usize, val: F128) -> Result<(), String> {
        req(byte_off + 16 <= self.front.len(), "derived scalar out of front bounds")?;
        req(
            self.front[byte_off..byte_off + 16].iter().all(|&b| b == 0),
            format!("derived slot @{byte_off} not zero-initialized"),
        )?;
        let mut b = Vec::with_capacity(16);
        codec::put_e(&mut b, fs_f(val));
        self.front[byte_off..byte_off + 16].copy_from_slice(&b);
        Ok(())
    }

    fn peek_e_after(&self, skip_bytes: usize, count: usize) -> Result<Vec<F128>, String> {
        let start = self.off + skip_bytes;
        req(start + 16 * count <= self.front.len(), "front underflow in peek_e_after")?;
        Ok((0..count).map(|k| f_of(codec::get_e(&self.front[start + 16 * k..]))).collect())
    }

    fn read_bytes(&mut self, n: usize) -> Result<&[u8], String> {
        req(self.off + n <= self.front.len(), "front underflow")?;
        let s = &self.front[self.off..self.off + n];
        self.off += n;
        Ok(s)
    }

    fn read_e(&mut self, count: usize) -> Result<Vec<F128>, String> {
        let start = self.off;
        let bytes = self.read_bytes(16 * count)?.to_vec();
        self.buf.extend_from_slice(&bytes);
        self.in_group = false;
        Ok((0..count).map(|k| f_of(codec::get_e(&self.front[start + 16 * k..]))).collect())
    }

    fn read_k(&mut self, count: usize) -> Result<Vec<u64>, String> {
        let bytes = self.read_bytes(8 * count)?.to_vec();
        self.buf.extend_from_slice(&bytes);
        self.in_group = false;
        Ok(bytes.chunks_exact(8).map(codec::le64).collect())
    }

    fn read_cap(&mut self, lv: u32) -> Result<Vec<Digest>, String> {
        let n = 1usize << lv;
        let bytes = self.read_bytes(32 * n)?.to_vec();
        self.buf.extend_from_slice(&bytes);
        self.in_group = false;
        Ok(bytes.chunks_exact(32).map(|c| c.try_into().unwrap()).collect())
    }

    fn bind(&mut self) -> Result<(), String> {
        req(!self.buf.is_empty(), "bind with empty absorb buffer")?;
        if self.forbidden.contains(&(32 + self.buf.len())) {
            // Match `Transcript::step`: pad forbidden length if any (FORMAT6 §3).
            return Err(format!("bind hit forbidden query length {}", 32 + self.buf.len()));
        }
        let mut q = Vec::with_capacity(32 + self.buf.len());
        q.extend_from_slice(&self.st);
        q.extend_from_slice(&self.buf);
        self.buf.clear();
        self.st = self.ask_chain(&q)?;
        self.in_group = true;
        Ok(())
    }

    fn ground(&mut self, g: u32) -> Result<F128, String> {
        req(!self.buf.is_empty() || self.in_group, "ground on empty state outside group")?;
        if g >= 15 {
            req(self.buf.len() <= 56, format!("FORMAT6 bind rule violated: g={g}, |buf|={}", self.buf.len()))?;
        }
        let nonce_bytes = self.read_bytes(8)?.to_vec();
        let mut q = Vec::with_capacity(32 + self.buf.len() + 8);
        q.extend_from_slice(&self.st);
        q.extend_from_slice(&self.buf);
        q.extend_from_slice(&nonce_bytes);
        self.buf.clear();
        let ans = self.ask_chain(&q)?;
        req(codec::pow_ok(&ans, g), format!("PoW check failed (g={g}) at tr[{}]", self.tr_pos - 1))?;
        self.st = ans;
        self.in_group = true;
        Ok(f_of(codec::chi(&ans)))
    }

    fn draw(&mut self) -> Result<F128, String> {
        req(self.in_group && self.buf.is_empty(), "D(1) draw outside active group")?;
        let st = self.st;
        let ans = self.ask_chain(&st)?;
        self.st = ans;
        Ok(f_of(codec::chi(&ans)))
    }

    fn draws(&mut self, count: usize) -> Result<Vec<F128>, String> {
        (0..count).map(|_| self.draw()).collect()
    }

    fn group(&mut self, g: u32, total: usize) -> Result<Vec<F128>, String> {
        assert!(total >= 1);
        let mut out = Vec::with_capacity(total);
        out.push(self.ground(g)?);
        out.extend(self.draws(total - 1)?);
        Ok(out)
    }

    /// Read one normalized sumcheck round polynomial (`count = deg + 1` coefficients) and draw its `G(2)` challenge.
    fn sumcheck_round(&mut self, claim: F128, count: usize, eq_r: Option<F128>, g: u32) -> Result<(F128, F128), String> {
        let poly = match eq_r {
            None => {
                let c0 = self.read_e(1)?[0];
                let tail = self.read_e(count - 2)?;
                let tail_sum = tail.iter().copied().fold(F128::ZERO, |a, b| a + b);
                let mut p = Vec::with_capacity(count);
                p.push(c0);
                p.push(claim + tail_sum);
                p.extend_from_slice(&tail);
                p
            }
            Some(r) => {
                let tail = self.read_e(count - 1)?;
                let tail_sum = tail.iter().copied().fold(F128::ZERO, |a, b| a + b);
                let mut p = Vec::with_capacity(count);
                p.push(claim + r * tail_sum);
                p.extend_from_slice(&tail);
                p
            }
        };
        let x = self.ground(g)?;
        Ok((x, poly_eval(&poly, x)))
    }

    /// Verify one `MultiproofCodec.openCompressed` batch against `self.tr` (physical layer-major order).
    fn open_compressed(
        &mut self,
        reader: &mut PayloadReader<'_>,
        ht: u32,
        lv: u32,
        wire_leaf_bytes: usize,
        cap: &[Digest],
        positions: &[usize],
        recover_tail: Option<&dyn Fn(usize, &mut Vec<u8>) -> Result<(), String>>,
    ) -> Result<Vec<Vec<u8>>, String> {
        let path = (ht - lv) as usize;
        let mut rows: HashMap<usize, Vec<u8>> = HashMap::with_capacity(positions.len());
        for &p in positions {
            req(p < (1usize << ht), "Merkle query position out of range")?;
            if !rows.contains_key(&p) {
                let wire = reader.take(wire_leaf_bytes)?;
                let mut leaf = wire.to_vec();
                if let Some(rec) = recover_tail {
                    rec(p, &mut leaf)?;
                }
                rows.insert(p, leaf);
            }
        }
        let mut nodes: HashMap<usize, Digest> = HashMap::with_capacity(2 * positions.len());
        for &p in positions {
            let ans = self.ask_raw(&rows[&p])?;
            nodes.insert(p, ans);
        }
        for lvl in 0..path {
            for &p in positions {
                let sib = (p >> lvl) ^ 1;
                if !nodes.contains_key(&sib) {
                    let s = reader.digest()?;
                    nodes.insert(sib, s);
                }
            }
            let mut next_nodes: HashMap<usize, Digest> = HashMap::with_capacity(positions.len());
            for &p in positions {
                let k = p >> lvl;
                let q = node_query_trimmed(&nodes[&k], &nodes[&(k ^ 1)], (k & 1) == 1);
                let ans = self.ask_raw(&q)?;
                next_nodes.insert(k >> 1, ans);
            }
            nodes = next_nodes;
        }
        reader.finish_batch();
        for &p in positions {
            let top = p >> path;
            req(nodes[&top] == cap[top], format!("Merkle cap mismatch at top index {top}"))?;
        }
        Ok(positions.iter().map(|p| rows[p].clone()).collect())
    }
}

struct KeccakClaim {
    value: F128,
    mu: Vec<F128>,
    point: Vec<F128>,
    weights: Vec<F128>,
}

struct RiderState {
    tau: Vec<F128>,
    r_sp: Vec<F128>,
    v_sp: [F128; STATE_LANES],
    sl_sp: Vec<F128>,
    cst_sp: F128,
    sp_claim: KeccakClaim,
    kchal: Vec<F128>,
    pts: [Vec<F128>; 11],
    held: [F128; 11],
    // Completed outputs:
    r_x: Vec<F128>,
    abc: [F128; 3],
    gamma: F128,
    r_y: Vec<F128>,
    mats: [F128; 4],
    regions: [F128; 4],
    acc_out: Option<Acc>,
    sp_out_slot: Vec<F128>,
    sp_c_out: F128,
    sp_end_pt: Vec<F128>,
    sp_slices: Vec<F128>,
    rho_p: Vec<F128>,
    link_vals: [F128; 4],
}

#[inline]
fn rider_idx(r: Stage2Rider) -> usize {
    match r {
        Stage2Rider::Zc => 0,
        Stage2Rider::Wire => 1,
        Stage2Rider::SpL0 => 2,
        Stage2Rider::SpL1 => 3,
        Stage2Rider::SpL2 => 4,
        Stage2Rider::SpL3 => 5,
        Stage2Rider::SpL4 => 6,
        Stage2Rider::SpL5 => 7,
        Stage2Rider::SpEnd => 8,
        Stage2Rider::SpOut => 9,
        Stage2Rider::Link => 10,
    }
}

fn sp_step_of(r: Stage2Rider) -> usize {
    match r {
        Stage2Rider::SpL0 => 0,
        Stage2Rider::SpL1 => 1,
        Stage2Rider::SpL2 => 2,
        Stage2Rider::SpL3 => 3,
        Stage2Rider::SpL4 => 4,
        Stage2Rider::SpL5 => 5,
        _ => unreachable!(),
    }
}

fn sponge_iota(step: usize, point: &[F128], weights: &[F128]) -> F128 {
    // Sponge on `P17_EVERY`: `D = 6, S = 4`, `sp_log = 12`.
    let seg_eq = eq_table(&point[12..14]);
    let mut iota = F128::ZERO;
    for (seg, &w_seg) in seg_eq.iter().enumerate().take(4) {
        let rc = RC[6 * (seg + 1) - step - 1];
        let rc_sum = (0..64)
            .filter(|z| (rc >> z) & 1 == 1)
            .fold(F128::ZERO, |acc, z| acc + weights[z]);
        iota += w_seg * rc_sum;
    }
    iota
}

fn rider_start(r: Stage2Rider, st: &RiderState) -> F128 {
    match r {
        Stage2Rider::Zc | Stage2Rider::Link => F128::ZERO,
        Stage2Rider::Wire => st.abc[0] + st.gamma * st.abc[1] + st.gamma * st.gamma * st.abc[2],
        Stage2Rider::SpL0
        | Stage2Rider::SpL1
        | Stage2Rider::SpL2
        | Stage2Rider::SpL3
        | Stage2Rider::SpL4
        | Stage2Rider::SpL5 => st.sp_claim.value + sponge_iota(sp_step_of(r), &st.sp_claim.point, &st.sp_claim.weights),
        Stage2Rider::SpEnd => st.sp_claim.value,
        Stage2Rider::SpOut => st.cst_sp,
    }
}

fn rider_end(
    ch: &mut ChainReplay<'_>,
    r: Stage2Rider,
    st: &mut RiderState,
    circ: &Circuit,
    pub_words: &[u64],
    acc_in: &Acc,
) -> Result<F128, String> {
    let pt = st.pts[rider_idx(r)].clone();
    req(pt.len() == r.len(), format!("rider {r:?} bound {} coords, want {}", pt.len(), r.len()))?;
    match r {
        Stage2Rider::Zc => {
            let v = ch.read_e(3)?;
            let gamma = ch.ground(2)?;
            st.r_x = pt.clone();
            st.abc = [v[0], v[1], v[2]];
            st.gamma = gamma;
            Ok(eq_eval(&st.tau, &pt) * (v[0] * v[1] + v[2]))
        }
        Stage2Rider::Wire => {
            let mats_v = ch.read_e(4)?;
            let regs_v = ch.read_e(4)?;
            let kappa_ty = vec![ch.ground(1)?, ch.ground(1)?];
            // Derive `h[1]` (`Lvm6RideAdv2.deriveLine`) into `front` at `ch.off + 16` before `read_e(44)`.
            let eqk = eq_table(&kappa_ty);
            let own = (0..4).fold(F128::ZERO, |acc, o| acc + eqk[o] * mats_v[o]);
            let h0 = ch.peek_e_after(0, 1)?[0];
            let h_tail = ch.peek_e_after(32, PHI_VARS - 1)?;
            let h1 = own + h0 + h_tail.iter().copied().fold(F128::ZERO, |a, b| a + b);
            req(
                ch.off + 16 >= 2_048 && ch.off + 32 <= 50_656,
                "Wire deriveLine offset outside [fillLo2, fillHi2)",
            )?;
            ch.fill_derived_e(ch.off + 16, h1)?;
            let h = ch.read_e(PHI_VARS + 1)?;
            let t = ch.ground(6)?;
            req(h[0] == acc_in.y, "typed Wire AccIn mismatch: h[0] != acc_in.y")?;
            req(
                h.iter().copied().fold(F128::ZERO, |a, b| a + b) == own,
                "typed Wire AccOwn mismatch: sum(h) != own",
            )?;
            let b_pt: Vec<F128> = kappa_ty.iter().chain(&st.r_x).chain(&pt).copied().collect();
            let line_t: Vec<F128> = acc_in.pt.iter().zip(&b_pt).map(|(&a, &b)| a + t * (a + b)).collect();
            let ht = poly_eval(&h, t);
            req(circ.phi_q(&line_t) == ht, "typed Wire AccPhi mismatch: Phi_Q(line(t)) != h(t)")?;

            let g2 = st.gamma * st.gamma;
            let wg = mats_v[0] + st.gamma * mats_v[1] + g2 * (mats_v[2] + mats_v[3]);
            let zr = regs_v.iter().copied().fold(F128::ZERO, |a, b| a + b) + circ.virt(&pt, pub_words);
            st.r_y = pt;
            st.mats = [mats_v[0], mats_v[1], mats_v[2], mats_v[3]];
            st.regions = [regs_v[0], regs_v[1], regs_v[2], regs_v[3]];
            st.acc_out = Some(Acc { pt: line_t, y: ht });
            Ok(wg * zr)
        }
        Stage2Rider::SpL0
        | Stage2Rider::SpL1
        | Stage2Rider::SpL2
        | Stage2Rider::SpL3
        | Stage2Rider::SpL4
        | Stage2Rider::SpL5 => {
            let t = ch.read_e(3)?;
            let beta = ch.ground(2)?;
            let (inst_pt, local) = pt.split_at(14);
            let eq_pre = eq_eval(&st.sp_claim.point, inst_pt);
            let eq_z = eq_table(&local[..6]);
            let eq_lane = eq_table(&local[6..]);
            let at_local = st
                .sp_claim
                .weights
                .chunks_exact(64)
                .zip(&eq_lane)
                .fold(F128::ZERO, |acc, (w_l, &el)| acc + el * dot_f(&eq_z, w_l));
            let end_val = eq_pre * (at_local * (t[0] + (F128::ONE + t[1]) * t[2]));
            let lane_w: [F128; STATE_LANES] = std::array::from_fn(|lane| {
                let sh = |k| eq_lane[along(64 * lane, k) / 64];
                eq_lane[lane] + beta * (sh(4) + beta * sh(3))
            });
            let next_w: Vec<F128> = (0..BITS).map(|j| lane_w[j / 64] * eq_z[j % 64]).collect();
            st.sp_claim = KeccakClaim {
                value: t[0] + beta * (t[1] + beta * t[2]),
                mu: Vec::new(),
                point: inst_pt.to_vec(),
                weights: linear_transpose(&next_w),
            };
            Ok(end_val)
        }
        Stage2Rider::SpOut => {
            let cout = ch.read_e(1)?[0];
            let seg_eq = eq_table(&st.sl_sp[..2]);
            let lane_eq = eq_table(&st.sl_sp[2..]);
            let slot_eq = eq_table(&pt);
            let mut w0 = F128::ZERO;
            for seg in 0..3 {
                for l in 0..STATE_LANES {
                    w0 += seg_eq[seg] * slot_eq[STATE_LANES * (1 + seg) + l] * lane_eq[l];
                }
            }
            st.sp_out_slot = pt;
            st.sp_c_out = cout;
            Ok(w0 * cout)
        }
        Stage2Rider::SpEnd => {
            let s = ch.read_e(64)?;
            let seg_eq = eq_table(&st.sp_claim.point[12..14]);
            let slot_eq = eq_table(&pt);
            let mut row_w = [F128::ZERO; 64];
            for seg in 0..4 {
                for l in 0..STATE_LANES {
                    let scale = seg_eq[seg] * slot_eq[STATE_LANES * seg + l];
                    for z in 0..64 {
                        row_w[z] += scale * st.sp_claim.weights[64 * l + z];
                    }
                }
            }
            let end_val = dot_f(&row_w, &s);
            st.sp_end_pt = [&st.sp_claim.point[..12], &pt[..]].concat();
            st.sp_slices = s;
            Ok(end_val)
        }
        Stage2Rider::Link => {
            let vals = ch.read_e(4)?;
            let rho = &st.kchal[..12];
            let eq_rho = eq_table(rho);
            let eq_rhop = eq_table(&pt);
            let cont_rows = r3sponge::cont_rows();
            let mut sc = F128::ZERO;
            for &i in &cont_rows {
                if i >= 1 && i < eq_rho.len() {
                    sc += eq_rho[i] * eq_rhop[i - 1];
                }
            }
            let sel: F128 = pt[XL..HALF_LOG].iter().copied().product();
            let end_val = sc * vals[0] + eq_eval(rho, &pt) * (vals[1] + vals[2] + sel * vals[3]);
            st.rho_p = pt;
            st.link_vals = [vals[0], vals[1], vals[2], vals[3]];
            Ok(end_val)
        }
    }
}

/// Build all 49 `P17_EVERY` stack claims purely from the verified transcript quantities.
#[allow(clippy::too_many_arguments)]
fn build_verified_stack_claims(
    circ: &Circuit,
    h_root: &Digest,
    z0: Vec<F128>,
    y0: F128,
    delta: [u64; 4],
    rho_tree: &[F128],
    d_tree: &[[F128; 4]; 2],
    tree_slice_pt: Vec<F128>,
    tree_slices: Vec<F128>,
    st: &RiderState,
) -> Vec<PClaim> {
    let mut claims = Vec::with_capacity(49);
    // 0: §6.1 commitment OOD
    claims.push(PClaim::point("0 ood", 0, z0, y0));
    // 1: §6.2 tree ring-switch claim
    claims.push(PClaim::ring("1 tree ring", 0, tree_slice_pt, tree_slices, 0));
    // 2..13: §6.2 tree wiring (8) + root (4)
    let eq0 = rho_tree.iter().fold(F128::ONE, |acc, &r| acc * (F128::ONE + r));
    let slot_bits = |s: usize| -> Vec<F128> {
        (0..3)
            .map(|b| F128::new(((s >> b) & 1) as u64, 0))
            .chain(std::iter::once(F128::ZERO))
            .collect()
    };
    let row = [&rho_tree[..], &[F128::ZERO]].concat();
    let zero_row = vec![F128::ZERO; row.len()];
    for m in 0..4 {
        claims.push(PClaim::point(
            format!("{} wiring slot {m}", 2 + m),
            0,
            [&row[..], &slot_bits(m)].concat(),
            d_tree[0][m] + eq0 * F128::new(delta[m], 0),
        ));
    }
    for m in 0..4 {
        claims.push(PClaim::point(
            format!("{} wiring slot {}", 6 + m, 4 + m),
            0,
            [&row[..], &slot_bits(4 + m)].concat(),
            d_tree[1][m],
        ));
    }
    for m in 0..4 {
        let hw = u64::from_le_bytes(h_root[8 * m..8 * m + 8].try_into().unwrap());
        claims.push(PClaim::point(
            format!("{} root {m}", 10 + m),
            0,
            [&zero_row[..], &slot_bits(4 + m)].concat(),
            F128::new(hw, 0),
        ));
    }

    // 14..44: §6.3 sponge claims (31 claims on `SP17`)
    let lay = SP17;
    let (sp_off, sp_mu) = (lay.sp_off(), lay.sp_mu());
    claims.push(PClaim::ring("15 sponge ring", sp_off, st.sp_end_pt.clone(), st.sp_slices.clone(), 1));
    claims.push(PClaim::point(
        "16 sponge c_out",
        sp_off,
        [&st.r_sp[..], &st.sp_out_slot[..]].concat(),
        st.sp_c_out,
    ));
    for (l, &vl) in st.v_sp.iter().enumerate() {
        claims.push(PClaim::point(format!("{} sponge Y{l}(r)", 17 + l), lay.y_off(l), st.r_sp.clone(), vl));
    }
    let om = eq_table(&st.kchal[12..17]);
    let eq1 = eq_table(&st.rho_p);
    let (y_off, y_mu, _) = r3sponge::prove::block_y_on(&lay);
    let y_terms = (0..STATE_LANES).map(|l| (lay.y_idx(0, l), st.rho_p.clone(), om[l])).collect();
    claims.push(PClaim::points("42 link Y", y_off, y_mu, st.link_vals[0], y_terms));

    let in_terms = (0..STATE_LANES).map(|l| (lay.sp_idx(0, l), st.rho_p.clone(), om[l])).collect();
    claims.push(PClaim::points("43 link in", sp_off, sp_mu, st.link_vals[1], in_terms));

    let (m_off, m_mu, m_base) = r3sponge::prove::block_m_on(&lay);
    {
        let (om_c, eq1_c) = (om.clone(), eq1);
        let support = vec![(lay.streams[0] - m_base, SPLIT * MSG_LANES)];
        claims.push(PClaim::dense_on("44 link M", m_off, m_mu, st.link_vals[2], support, move |s, w| {
            let som: [F128; MSG_LANES] = std::array::from_fn(|l| s * om_c[l]);
            let w_base = lay.m_idx(0, 0, 0) - m_base;
            for (xp, &e) in eq1_c[..SPLIT].iter().enumerate() {
                let dst = &mut w[w_base + MSG_LANES * xp..][..MSG_LANES];
                for l in 0..MSG_LANES {
                    dst[l] += som[l] * e;
                }
            }
        }));
    }

    let (x_off, x_mu, _) = r3sponge::prove::block_x_on(&lay);
    let x_pt = r3sponge::prove::x_point(&lay, &st.rho_p);
    let x_terms = (0..MSG_LANES).map(|l| (lay.x_idx(0, l), x_pt.clone(), om[l])).collect();
    claims.push(PClaim::points("45 link X", x_off, x_mu, st.link_vals[3], x_terms));

    // 45..48: §6.4a typed region claims (`Sflat`, `Sigma`, `Com`, `Ks`)
    claims.extend(r3typed::prove::claims(circ, &st.r_y, &st.regions, &[], F128::ZERO));
    assert_eq!(claims.len(), 49);
    claims
}

/// Fast 512-entry `TailAdvice2` batched weight table `T[0..512]` at `point = alphas[0..13] ++ tail_bits(k)`.
fn build_tail_weight_table(
    claims: &[PClaim],
    scales: &[F128],
    maps: &[RingMap; 2],
    alphas: &[F128],
    glued: &[(F128, usize, GluedKind)],
) -> Vec<F128> {
    assert_eq!(alphas.len(), 13);
    let ring_coefs = [maps[0].coefficients(), maps[1].coefficients()];
    // Pre-fold `44 link M` (`Weight::Dense`, `off = 39, mu = 16`) on its low 8 variables `alphas[5..13]` ONCE!
    let mut dense_pre: Vec<(usize, usize, F128, Vec<F128>)> = Vec::new();
    for (c, &sc) in claims.iter().zip(scales) {
        if let r3core::claim::Weight::Dense { off, mu, fill, .. } = &c.weight {
            assert_eq!(*mu, 16);
            let mut cur = vec![F128::ZERO; 1 << 16];
            fill(F128::ONE, &mut cur);
            for &r in &alphas[5..13] {
                let half = cur.len() / 2;
                for i in 0..half {
                    cur[i] = cur[2 * i] + r * (cur[2 * i] + cur[2 * i + 1]);
                }
                cur.truncate(half);
            }
            assert_eq!(cur.len(), 256);
            dense_pre.push((*off, *mu, sc, cur));
        }
    }

    let mut tab = vec![F128::ZERO; 512];
    for (k, slot) in tab.iter_mut().enumerate() {
        let tail_bits: [F128; 9] = std::array::from_fn(|b| F128::new(((k >> b) & 1) as u64, 0));
        // `point = alphas[0..13] ++ tail_bits[0..9]`, `coords = point[5..] ++ point[..5]`.
        let mut point = [F128::ZERO; 22];
        point[..13].copy_from_slice(alphas);
        point[13..].copy_from_slice(&tail_bits);
        let mut coords = [F128::ZERO; 22];
        coords[..17].copy_from_slice(&point[5..]);
        coords[17..].copy_from_slice(&point[..5]);

        let mut w = F128::ZERO;
        for (c, &sc) in claims.iter().zip(scales) {
            match &c.weight {
                r3core::claim::Weight::Dense { .. } => {}
                r3core::claim::Weight::Ring { off, point: rpt, map, .. } => {
                    let mu = rpt.len();
                    w += sc * selector(*off, &coords[mu..]) * RingMap::weight_at(&ring_coefs[*map], rpt, &coords[..mu]);
                }
                _ => {
                    w += sc * c.weight_at(&coords, maps);
                }
            }
        }
        for (off, mu, sc, cur256) in &dense_pre {
            w += *sc * selector(*off, &coords[*mu..]) * cur256[k & 255];
        }
        for (g_sc, fold_start, kind) in glued {
            let sub_pt = &point[*fold_start..];
            let gw = match kind {
                GluedKind::Ood(z) => eq_eval(z, sub_pt),
                GluedKind::Queries { mu, pos, qw } => induced_weight_f(*mu, pos, qw, sub_pt),
            };
            w += *g_sc * gw;
        }
        *slot = w;
    }
    tab
}

enum GluedKind {
    Ood(Vec<F128>),
    Queries { mu: usize, pos: Vec<usize>, qw: Vec<F128> },
}

/// Full independent verification of a signed `SmallCapsS2` (`stage2A`) proof file (`first` leaf or `step` node).
pub fn verify_signed_file(
    vk: &Digest,
    c_stmt: &Digest,
    file: &[u8],
    oracle_key: Option<&[u8; 32]>,
) -> Result<VerifyReport, String> {
    let sh = &P17_EVERY;
    let circ = r3typed::circuit();
    let signed = from_file(file).ok_or_else(|| "malformed signed proof file".to_string())?;

    // 1. Trace length, query cap, WOTS/Merkle signature, and optional keyed-oracle check.
    req(
        signed.tr.len() == sh.qs,
        format!("trace query count {} != {}", signed.tr.len(), sh.qs),
    )?;
    req(
        signed.tr.iter().all(|(q, _)| q.len() <= QUERY_CAP),
        "trace query exceeds QUERY_CAP (2^20 B)",
    )?;
    let td = trace_digest(&signed.tr);
    req(sig_ok(vk, &td, &signed.sig), "WOTS/Merkle signature verification failed")?;
    if let Some(key) = oracle_key {
        let loc = fs6::oracle::Local::keyed(key);
        for (idx, (q, a)) in signed.tr.iter().enumerate() {
            req(loc.ask(q) == *a, format!("oracle answer mismatch at tr[{idx}]"))?;
        }
    }

    // 2. Unpadded SmallCapsS2 compact wire size (`76,424 <= |pi| <= 146,132`) and front expansion.
    req(
        is_compact_len(signed.pi.len()),
        format!(
            "proof size {} outside unpadded SmallCapsS2 range [76424, 146132]",
            signed.pi.len()
        ),
    )?;
    let ck = checkpoint_of(&signed.pi).ok_or_else(|| "checkpoint_of failed".to_string())?;
    let (front, payload_off) = expand_front_with_end(&signed.pi).ok_or_else(|| "expand_front failed".to_string())?;
    assert_eq!(front.len(), FRONT_BYTES);
    req(payload_off <= SHORT_FRONT_BYTES && payload_off <= signed.pi.len(), "invalid payload_off")?;
    let payload = &signed.pi[payload_off..];

    // 3. Header parse & statement / accumulator check (`SmallCapsS2V` + `Lvm6TyProg`).
    let hdr_len = sh.hdr_len();
    req(&front[..8] == MAGIC.as_slice(), "HDR magic mismatch")?;
    let b = codec::le64(&front[8..16]);
    req(b <= 1, format!("invalid HDR mode b={b}"))?;
    let is_node = b == 1;
    let n = codec::le64(&front[16..24]);
    req(n == (1u64 << sh.log_blocks), format!("invalid HDR block count n={n}"))?;
    let h_root: Digest = front[24..56].try_into().unwrap();
    let c_prev: Digest = front[56..88].try_into().unwrap();
    let hdr_vk: Digest = front[88..120].try_into().unwrap();
    req(&hdr_vk == vk, "HDR vk mismatch")?;
    if !is_node {
        req(c_prev == [0u8; 32], "leaf HDR must have zero c_prev")?;
    }
    let leaf_c = leaf_stmt(&h_root, n);
    let expected_c = if is_node { node_stmt(&c_prev, &leaf_c) } else { leaf_c };
    req(&expected_c == c_stmt, "HDR statement c mismatch")?;

    let acc_hdr_es: Vec<fs6::E> = (0..=PHI_VARS).map(|k| codec::get_e(&front[120 + 16 * k..])).collect();
    let acc_in = Acc::from_hdr(&acc_hdr_es);
    if !is_node {
        req(
            acc_in.pt.iter().all(|x| x.is_zero()),
            "leaf HDR acc_in.pt must be 0^43",
        )?;
    }
    req(circ.phi_q(&acc_in.pt) == acc_in.y, "HDR Phi_Q(acc_in.pt) != acc_in.y")?;
    let pub_words = r3typed::pub_lanes(&fs6::schedule::hdr_pub(&front[..hdr_len]));

    // 4. Start Fiat-Shamir replay + §6.1 commitment.
    let mut ch = ChainReplay::start(&signed.tr, front, hdr_len, ck)?;
    let cap0 = ch.read_cap(sh.levels[0].lv)?;
    ch.bind()?;
    let z0 = ch.group(sh.levels[0].grind_ood, sh.stack_log as usize)?;
    let y0 = ch.read_e(1)?[0];

    // 5. §6.2 `stage2A` tree head + riders preamble.
    let dk = ch.read_k(4)?;
    let delta = [dk[0], dk[1], dk[2], dk[3]];
    let rho_tree = ch.group(5, sh.log_blocks as usize)?;
    let d_raw = ch.read_e(8)?;
    let d_tree: [[F128; 4]; 2] = [
        [d_raw[0], d_raw[1], d_raw[2], d_raw[3]],
        [d_raw[4], d_raw[5], d_raw[6], d_raw[7]],
    ];
    let u = ch.ground(1)?;
    let mut o_lanes = vec![F128::ZERO; STATE_LANES];
    for m in 0..4 {
        o_lanes[m] = (F128::ONE + u) * d_tree[0][m] + u * d_tree[1][m];
    }
    let o_hi = ch.read_e(21)?;
    o_lanes[4..].copy_from_slice(&o_hi);
    let tree_inst = [&[u][..], &rho_tree[..]].concat();

    let mut r_lane_tree = ch.group(3, LANE_BITS)?;
    r_lane_tree[2..].fill(F128::ZERO);

    // Preamble: tau (20x G(1)) ++ r_sp (12x G(1), E(25)) ++ coreHead (G(4) D(6), E(1)) ++ kchal (17x G(1)).
    let tau: Vec<F128> = (0..X_VARS).map(|_| ch.ground(1)).collect::<Result<_, _>>()?;
    let r_sp: Vec<F128> = (0..12).map(|_| ch.ground(1)).collect::<Result<_, _>>()?;
    let v_sp_vec = ch.read_e(STATE_LANES)?;
    let v_sp: [F128; STATE_LANES] = v_sp_vec.try_into().unwrap();
    let sl_sp = ch.group(4, 2 + LANE_BITS)?;
    let cst_sp = ch.read_e(1)?[0];
    let kchal: Vec<F128> = (0..17).map(|_| ch.ground(1)).collect::<Result<_, _>>()?;

    let sp_seg_eq = eq_table(&sl_sp[..2]);
    let sp_lane_eq = eq_table(&sl_sp[2..]);
    let sp_last = sp_seg_eq[3] * dot_f(&sp_lane_eq[..STATE_LANES], &v_sp);
    let sp_first = KeccakClaim {
        value: sp_last + cst_sp,
        mu: Vec::new(),
        point: [&r_sp[..], &sl_sp[..2]].concat(),
        weights: (0..BITS)
            .map(|j| sp_lane_eq[j / 64] * F128::new(1 << (j % 64), 0))
            .collect(),
    };

    let mut rst = RiderState {
        tau,
        r_sp,
        v_sp,
        sl_sp,
        cst_sp,
        sp_claim: sp_first,
        kchal,
        pts: std::array::from_fn(|_| Vec::new()),
        held: [F128::ZERO; 11],
        r_x: Vec::new(),
        abc: [F128::ZERO; 3],
        gamma: F128::ZERO,
        r_y: Vec::new(),
        mats: [F128::ZERO; 4],
        regions: [F128::ZERO; 4],
        acc_out: None,
        sp_out_slot: Vec::new(),
        sp_c_out: F128::ZERO,
        sp_end_pt: Vec::new(),
        sp_slices: Vec::new(),
        rho_p: Vec::new(),
        link_vals: [F128::ZERO; 4],
    };

    let tree_lane_eq = eq_table(&r_lane_tree);
    let mut host_claim = KeccakClaim {
        value: dot_f(&tree_lane_eq[..STATE_LANES], &o_lanes),
        mu: eq_table(&tree_inst[..PACK_BITS]),
        point: tree_inst[PACK_BITS..].to_vec(),
        weights: (0..BITS)
            .map(|j| tree_lane_eq[j / 64] * F128::new(1 << (j % 64), 0))
            .collect(),
    };

    // 24 tree host layers (`L0` `K` with 3 vacuous rounds + `deriveT0`; `L1..23` `H(0)` with `m0, m1` pivot).
    for layer in 0..24usize {
        // `deriveP0`: fill `product[0]` at `ch.off` from `product[1..47]`.
        let p_tail = ch.peek_e_after(16, PRODUCT_BITS - 1)?;
        let func = |c: usize| -> F128 {
            (0..PACK)
                .filter(|&i| (RMFE_PROJECT[i] >> c) & 1 == 1)
                .fold(F128::ZERO, |acc, i| acc + host_claim.mu[i])
        };
        let f0 = func(0);
        req(!f0.is_zero(), format!("deriveP0 zero coefficient at tree layer {layer}"))?;
        let rc = RC[24 - layer - 1];
        let iota = (0..64)
            .filter(|z| (rc >> z) & 1 == 1)
            .fold(F128::ZERO, |acc, z| acc + host_claim.weights[z]);
        let mu_sum = host_claim.mu.iter().copied().fold(F128::ZERO, |a, b| a + b);
        let proj_tail = (1..PRODUCT_BITS).fold(F128::ZERO, |acc, c| acc + func(c) * p_tail[c - 1]);
        let p0 = (host_claim.value + iota * mu_sum + proj_tail) * f0.inv();
        req(
            ch.off >= 2_048 && ch.off + 16 <= 50_656,
            "deriveP0 offset outside [fillLo2, fillHi2)",
        )?;
        ch.fill_derived_e(ch.off, p0)?;

        let product = ch.read_e(PRODUCT_BITS)?;
        let projected = (0..PRODUCT_BITS).fold(F128::ZERO, |acc, c| acc + func(c) * product[c]);
        req(
            projected + iota * mu_sum == host_claim.value,
            format!("tree layer {layer} RMFE product check failed"),
        )?;

        let s_pt = ch.ground(6)?;
        let next_mu = instance_weights(s_pt).to_vec();
        let kappa = next_mu.iter().copied().fold(F128::ZERO, |a, b| a + b);
        let mut cur_val = poly_eval(&product, s_pt);

        // 14 pack equality rounds (`R(2, 2)`).
        let mut next_point = Vec::with_capacity(host_claim.point.len());
        for &eq_coord in &host_claim.point {
            let (x, v) = ch.sumcheck_round(cur_val, 3, Some(eq_coord), 2)?;
            next_point.push(x);
            cur_val = v;
        }

        // Host position rounds (`L0`: 8 ridden cubic + 3 vacuous cubic; `L1..23`: 9 ridden rounds).
        let mut acts: Vec<(Stage2Rider, F128)> = Vec::new();
        let ridden_rounds = if layer == 0 { 8usize } else { 9usize };
        let mut xs = Vec::with_capacity(if layer == 0 { 11 } else { 9 });
        for h in 0..ridden_rounds {
            // `fJoins`
            for s in &STAGE2A_PH {
                if s.layer == layer && s.h0 == h {
                    let mu_join = ch.ground(1)?;
                    let b_in = if s.k0 == 0 { rider_start(s.r, &rst) } else { rst.held[rider_idx(s.r)] };
                    cur_val += mu_join * b_in;
                    acts.insert(0, (s.r, mu_join));
                }
            }
            let deg = if layer == 0 {
                3usize
            } else {
                let mut d = if h < 6 { 3usize } else { 2usize };
                for s in &STAGE2A_PH {
                    if s.layer == layer && s.h0 <= h && h < s.h0 + s.n {
                        d = d.max(s.r.deg());
                    }
                }
                d
            };
            let (x, v) = ch.sumcheck_round(cur_val, deg + 1, None, 2)?;
            cur_val = v;
            xs.push(x);
            for s in &STAGE2A_PH {
                if s.layer == layer && s.h0 <= h && h < s.h0 + s.n {
                    rst.pts[rider_idx(s.r)].push(x);
                }
            }
            // `fEnds`
            for s in &STAGE2A_PH {
                if s.layer == layer && s.h0 + s.n == h + 1 && s.k0 + s.n == s.r.len() {
                    let mu_r = acts.iter().find(|&&(r, _)| r == s.r).expect("active rider mu").1;
                    let end_v = rider_end(&mut ch, s.r, &mut rst, circ, &pub_words, &acc_in)?;
                    cur_val += mu_r * end_v;
                }
            }
        }

        if layer == 0 {
            // 3 vacuous cubic rounds (`fVacRounds`: messages `[0, 0, 0]` already zero in `front`, bind bit to `0`).
            for _ in 0..3 {
                let z3 = ch.read_e(3)?;
                req(z3.iter().all(|v| v.is_zero()), "L0 vacuous round polynomial nonzero")?;
                let _ignored = ch.ground(2)?;
                xs.push(F128::ZERO);
            }
            let inflight: Vec<_> = STAGE2A_PH
                .iter()
                .filter(|s| s.layer == 0 && s.k0 + s.n < s.r.len())
                .collect();
            assert!(inflight.is_empty(), "no riders in flight at L0 close");

            // `deriveT0` at `ch.off` from `t[1], t[2]`.
            let eq_z = eq_table(&xs[..6]);
            let eq_lane = eq_table(&xs[6..11]);
            let at_local = host_claim
                .weights
                .chunks_exact(64)
                .zip(&eq_lane)
                .fold(F128::ZERO, |acc, (w_l, &el)| acc + el * dot_f(&eq_z, w_l));
            req(!at_local.is_zero() && !kappa.is_zero(), "L0 deriveT0 zero denominator")?;
            let t12 = ch.peek_e_after(16, 2)?;
            let t0 = (cur_val * at_local.inv() + (kappa + t12[0]) * t12[1]) * kappa.inv();
            req(
                ch.off >= 2_048 && ch.off + 16 <= 50_656,
                "L0 deriveT0 offset outside [fillLo2, fillHi2)",
            )?;
            ch.fill_derived_e(ch.off, t0)?;

            let t = ch.read_e(3)?;
            req(
                at_local * (kappa * t[0] + (kappa + t[1]) * t[2]) == cur_val,
                "tree L0 close equation failed",
            )?;
            let beta = ch.ground(2)?;
            let lane_w: [F128; STATE_LANES] = std::array::from_fn(|lane| {
                let sh_l = |k| eq_lane[along(64 * lane, k) / 64];
                eq_lane[lane] + beta * (sh_l(4) + beta * sh_l(3))
            });
            let w_pre: Vec<F128> = (0..BITS).map(|j| lane_w[j / 64] * eq_z[j % 64]).collect();
            host_claim = KeccakClaim {
                value: t[0] + beta * (t[1] + beta * t[2]),
                mu: next_mu,
                point: next_point,
                weights: linear_transpose(&w_pre),
            };
        } else {
            // `H(0)` pivot (`fPivotR`: `m0, m1`, `inflight` held claims `bs`, `beta`).
            let m = ch.read_e(2)?;
            let (m0, m1) = (m[0], m[1]);
            let inflight: Vec<_> = STAGE2A_PH
                .iter()
                .filter(|s| s.layer == layer && s.k0 + s.n < s.r.len())
                .collect();
            let bs = ch.read_e(inflight.len())?;
            let beta = ch.ground(2)?;

            let mut bsum_p = F128::ZERO;
            for (sx, &b_val) in inflight.iter().zip(&bs) {
                let mu_r = acts.iter().find(|&&(r, _)| r == sx.r).expect("inflight rider mu").1;
                let held_fac = xs[sx.h0 + sx.n..9].iter().copied().fold(F128::ONE, |a, x| a * x);
                bsum_p += mu_r * held_fac * b_val;
                rst.held[rider_idx(sx.r)] = b_val;
            }
            let host_end_val = cur_val + bsum_p;
            let eq_z = eq_table(&xs[..6]);
            let e_l = eq_table(&xs[6..9]);
            let w_lane: [F128; STATE_LANES] =
                std::array::from_fn(|l| dot_f(&eq_z, &host_claim.weights[64 * l..64 * (l + 1)]));
            let y_lane = h_lane_weights(&w_lane, &e_l, m0, m1, beta, kappa);
            let next_val = host_end_val + beta * (m0 + beta * (m1 + e_l[7]));
            let w_pre: Vec<F128> = (0..BITS).map(|j| y_lane[j / 64] * eq_z[j % 64]).collect();
            host_claim = KeccakClaim {
                value: next_val,
                mu: next_mu,
                point: next_point,
                weights: linear_transpose(&w_pre),
            };
        }
    }

    // `treeEnd` (`8` plain rounds + `deriveS0` + `64` slices).
    let pv = host_claim.point.len();
    assert_eq!(pv, 14);
    let (r_mid, r_top) = (&host_claim.point[..pv - 1], host_claim.point[pv - 1]);
    let mubar = host_claim.mu.iter().copied().fold(F128::ZERO, |a, b| a + b);
    let cset = |bits: &[(usize, usize)]| {
        bits.iter()
            .fold(F128::ZERO, |acc, &(l, b)| acc + host_claim.weights[64 * l + b])
    };
    let mut end_val = host_claim.value + mubar * ((F128::ONE + r_top) * cset(&CP_BITS) + r_top * cset(&CL_BITS));
    let mut low = Vec::with_capacity(4);
    for _ in 0..4 {
        let (x, v) = ch.sumcheck_round(end_val, 3, None, 2)?;
        low.push(x);
        end_val = v;
    }
    let mut rest = Vec::with_capacity(4);
    for _ in 0..4 {
        let (x, v) = ch.sumcheck_round(end_val, 3, None, 2)?;
        rest.push(x);
        end_val = v;
    }
    let (rho_top, rho_slot) = (rest[0], &rest[1..4]);
    let eq_o = eq_table(rho_slot);
    let a_p = (F128::ONE + r_top) * (F128::ONE + rho_top);
    let a_l = r_top * rho_top;
    let big_w: Vec<F128> = (0..64)
        .map(|z| {
            let mut acc = F128::ZERO;
            for o in 0..8 {
                let pb = pull_back(&host_claim.weights, o, z);
                let factor = a_p + if o < 4 { a_l } else { F128::ZERO };
                acc += eq_o[o] * factor * pb;
            }
            acc
        })
        .collect();
    let mu_low = mle_ext(&host_claim.mu, &low);
    let denom = mu_low * big_w[0];
    req(!denom.is_zero(), "treeEnd deriveS0 zero denominator")?;
    let s_tail = ch.peek_e_after(16, 63)?;
    let tail_dot = (1..64).fold(F128::ZERO, |acc, z| acc + big_w[z] * s_tail[z - 1]);
    let s0 = (end_val + mu_low * tail_dot) * denom.inv();
    req(
        ch.off >= 2_048 && ch.off + 16 <= 50_656,
        "treeEnd deriveS0 offset outside [fillLo2, fillHi2)",
    )?;
    ch.fill_derived_e(ch.off, s0)?;
    let tree_slices = ch.read_e(64)?;
    req(mu_low * dot_f(&big_w, &tree_slices) == end_val, "treeEnd input opening check failed")?;
    let tree_slice_pt = [&low[..], r_mid, &rest[..], &[F128::ZERO]].concat();

    let acc_out = rst
        .acc_out
        .clone()
        .ok_or_else(|| "Wire rider did not produce acc_out".to_string())?;
    req(circ.phi_q(&acc_out.pt) == acc_out.y, "Phi_Q(acc_out.pt) != acc_out.y")?;

    // 6. §6.5 ring-switch maps + `lambda_0` batch of all 49 stack claims.
    ch.bind()?;
    let ring_draws = ch.group(sh.grind_batch, 33)?;
    let maps = [
        RingMap::from_draws(&ring_draws[0..16]),
        RingMap::from_draws(&ring_draws[16..32]),
    ];
    let lambda0 = ring_draws[32];
    let claims = build_verified_stack_claims(
        circ,
        &h_root,
        z0,
        y0,
        delta,
        &rho_tree,
        &d_tree,
        tree_slice_pt,
        tree_slices,
        &rst,
    );
    let scales = batch_scales(&claims, lambda0);
    let mut running_claim = claims
        .iter()
        .zip(&scales)
        .fold(F128::ZERO, |acc, (c, &sc)| acc + sc * c.batch_value(&maps));

    // 7. §6.6 3-level WHIR opening + `MultiproofCodec.Reader` + `TailAdvice2`.
    let mut reader = PayloadReader::new(payload);
    let mut cap = cap0;
    let mut alphas: Vec<F128> = Vec::with_capacity(13);
    let mut glued: Vec<(F128, usize, GluedKind)> = Vec::new();
    let expected_open_i0 = crate::smallcaps::OPEN_GROUPS.map(|g| g.0);

    for (i, l) in sh.levels.iter().enumerate() {
        let mut rounds = Vec::with_capacity(l.fold);
        for _ in 0..l.fold {
            let tb = ch.read_e(4)?;
            let alpha = ch.ground(l.grind_fold)?;
            let beta = ch.draw()?;
            let r = FoldRoundF { alpha, beta };
            running_claim = r.next_claim(running_claim, &[tb[0], tb[1], tb[2], tb[3]]);
            alphas.push(alpha);
            rounds.push(r);
        }
        let mu = l.log_msg_cols as usize;
        let sub = Subspace::new(mu);

        if i + 1 < sh.levels.len() {
            let next_l = &sh.levels[i + 1];
            let high = ch.read_e(l.fold)?;
            ch.bind()?;
            let next_cap = ch.read_cap(next_l.lv)?;
            ch.bind()?;
            let z_ood = ch.group(next_l.grind_ood, mu)?;
            let y_ood = ch.read_e(1)?[0];
            let pos_draws: Vec<fs6::E> = ch
                .group(l.grind_query, l.position_draws())?
                .into_iter()
                .map(fs_f)
                .collect();
            let pos = draw_merkle_positions(&pos_draws, l.ht, l.queries);
            let lambda = ch.draw()?;

            req(
                ch.tr_pos == expected_open_i0[i],
                format!("WHIR level {i} open start tr_pos {} != {}", ch.tr_pos, expected_open_i0[i]),
            )?;
            let leaves = ch.open_compressed(&mut reader, l.ht, l.lv, l.leaf_bytes, &cap, &pos, None)?;

            let qw = powers_f(lambda, pos.len());
            let mut batched = F128::ZERO;
            for ((&p, &w), leaf) in pos.iter().zip(&qw).zip(&leaves) {
                let row_lanes = if i == 0 { unpack_mask24_leaf(leaf)? } else { unpack_ext_leaf(leaf) };
                let x = K(p as u64);
                let what = sub.at(x);
                let corr = novel_eval_f(&high, &what).mul_base(F64(what[mu].0));
                batched += w * (fold_row_f(row_lanes, x, &rounds) + corr);
            }
            running_claim += lambda * y_ood + lambda * lambda * batched;
            glued.push((lambda, alphas.len(), GluedKind::Ood(z_ood)));
            glued.push((
                lambda * lambda,
                alphas.len(),
                GluedKind::Queries { mu, pos, qw },
            ));
            cap = next_cap;
        } else {
            // Final level `i = 2`: `E(512)`, `B`, `G(16) D(...)`, `Open(2)` with `L2Recover` (`240B + 16B`), `9` tail rounds.
            let folded = ch.read_e(sh.final_coeffs)?;
            ch.bind()?;
            let pos_draws: Vec<fs6::E> = ch
                .group(l.grind_query, l.position_draws())?
                .into_iter()
                .map(fs_f)
                .collect();
            let pos = draw_merkle_positions(&pos_draws, l.ht, l.queries);
            req(
                ch.tr_pos == expected_open_i0[i],
                format!("WHIR level 2 open start tr_pos {} != {}", ch.tr_pos, expected_open_i0[i]),
            )?;
            let recover_l2 = |p: usize, leaf: &mut Vec<u8>| -> Result<(), String> {
                let x = K(p as u64);
                leaf.extend_from_slice(&[0u8; 16]);
                let v0 = fold_row_f(unpack_ext_leaf(leaf), x, &rounds);
                let last = novel_eval_f(&folded, &sub.at(x)) + v0;
                let n = leaf.len();
                let mut b = Vec::with_capacity(16);
                codec::put_e(&mut b, fs_f(last));
                leaf[n - 16..].copy_from_slice(&b);
                Ok(())
            };
            let leaves = ch.open_compressed(&mut reader, l.ht, l.lv, l.leaf_bytes - 16, &cap, &pos, Some(&recover_l2))?;
            for (&p, leaf) in pos.iter().zip(&leaves) {
                let x = K(p as u64);
                let v = fold_row_f(unpack_ext_leaf(leaf), x, &rounds);
                req(v == novel_eval_f(&folded, &sub.at(x)), "WHIR level 2 final query check failed")?;
            }

            // `TailAdvice2`: compute `T[0..512]` and `M = folded[0..512]`, fill derived `[c0, c2]` in each of 9 rounds.
            let mut t_tab = build_tail_weight_table(&claims, &scales, &maps, &alphas, &glued);
            let mut m_tab = folded[..1 << mu].to_vec();
            let mut tail = Vec::with_capacity(sh.tail_rounds);
            for _ in 0..sh.tail_rounds {
                req(ch.off >= 60_632, "TailAdvice2 offset below tailLo2 (60632)")?;
                let half = t_tab.len() / 2;
                let mut c0 = F128::ZERO;
                let mut c2 = F128::ZERO;
                for k in 0..half {
                    c0 += t_tab[2 * k] * m_tab[2 * k];
                    c2 += (t_tab[2 * k] + t_tab[2 * k + 1]) * (m_tab[2 * k] + m_tab[2 * k + 1]);
                }
                ch.fill_derived_e(ch.off, c0)?;
                ch.fill_derived_e(ch.off + 16, c2)?;
                let (r, next_c) = ch.sumcheck_round(running_claim, 3, None, sh.grind_tail)?;
                running_claim = next_c;
                tail.push(r);
                let fold = |v: &[F128]| -> Vec<F128> {
                    v.chunks_exact(2).map(|p| p[0] + r * (p[0] + p[1])).collect()
                };
                t_tab = fold(&t_tab);
                m_tab = fold(&m_tab);
            }

            // Independent full-point terminal check (`SmallCapsS2Verify.finish` / `refv::whir::verify`).
            let point = [&alphas[..], &tail[..]].concat();
            let f0 = sh.levels[0].fold;
            let coords = [&point[f0..], &point[..f0]].concat();
            let mut total_w = claims
                .iter()
                .zip(&scales)
                .fold(F128::ZERO, |acc, (c, &sc)| acc + sc * c.weight_at(&coords, &maps));
            for (g_sc, fold_start, kind) in &glued {
                let sub_pt = &point[*fold_start..];
                let gw = match kind {
                    GluedKind::Ood(z) => eq_eval(z, sub_pt),
                    GluedKind::Queries { mu, pos, qw } => induced_weight_f(*mu, pos, qw, sub_pt),
                };
                total_w += *g_sc * gw;
            }
            let terminal = total_w * mle_ext(&folded[..1 << mu], &tail);
            req(terminal == running_claim, "WHIR terminal equation failed")?;
        }
    }

    // 8. Final consumption checks (`finish` / `finishFast`): front, trace, checkpoint, and exact unpadded payload end.
    req(ch.off == FRONT_BYTES, format!("front bytes unconsumed: {} / {FRONT_BYTES}", ch.off))?;
    req(ch.tr_pos == sh.qs, format!("trace entries unconsumed: {} / {}", ch.tr_pos, sh.qs))?;
    req(ch.checked_ck, "checkpoint trace[794] was not visited")?;
    req(ch.chain_queries == 892, format!("unexpected chain query count {}", ch.chain_queries))?;
    req(
        reader.is_at_exact_end(),
        format!(
            "multiproof payload not at exact unpadded end (next={} / len={}, nib={:?})",
            reader.next,
            payload.len(),
            reader.nib
        ),
    )?;

    Ok(VerifyReport {
        is_node,
        pi_bytes: signed.pi.len(),
        payload_bytes: payload.len(),
        trace_queries: signed.tr.len(),
        chain_queries: ch.chain_queries,
        acc_out,
    })
}

fn parse_hex32(s: &str) -> Digest {
    assert_eq!(s.len(), 64, "expected 64-char hex digest");
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("hex byte"))
}

/// CLI: `lvm6-prover verify6 DIR` (verifies `DIR/full6.signed` against `DIR/meta.txt`).
pub fn run_verify6(args: &[String]) -> i32 {
    let Some(dir) = args.get(2) else {
        eprintln!("usage: lvm6-prover verify6 DIR");
        return 2;
    };
    let dir = Path::new(dir);
    let meta = std::fs::read_to_string(dir.join("meta.txt")).expect("read meta.txt");
    let field = |k: &str| -> Digest {
        let h = meta
            .lines()
            .find_map(|l| l.strip_prefix(k))
            .unwrap_or_else(|| panic!("missing {k} in meta.txt"));
        parse_hex32(h.trim())
    };
    let key = field("key ");
    let vk = field("vk ");
    let c = field("c ");
    let file = std::fs::read(dir.join("full6.signed")).expect("read full6.signed");
    parallel::init();
    let t = Instant::now();
    match verify_signed_file(&vk, &c, &file, Some(&key)) {
        Ok(rep) => {
            println!(
                "verify6 {}: ACCEPT (mode {}, |pi| {} B, payload {} B, trace {}, chain {}) in {:.3} s",
                dir.display(),
                if rep.is_node { "node" } else { "leaf" },
                rep.pi_bytes,
                rep.payload_bytes,
                rep.trace_queries,
                rep.chain_queries,
                t.elapsed().as_secs_f64()
            );
            0
        }
        Err(e) => {
            eprintln!("verify6 {}: REJECT ({e})", dir.display());
            1
        }
    }
}

/// CLI: `lvm6-prover stream16 OUT_DIR [SEED]` — runs a full 16-step recursive stream (`Step 1` leaf + `Steps 2..=16`
/// chained nodes), independently verifying every single step via [`verify_signed_file`] and reporting `max_i |pi_i|`.
pub fn run_stream16(args: &[String]) -> i32 {
    use crate::full6::{KEY, SIGN_SEED};
    use crate::prove6::{Child, Opts, SigmaLeaf, child_acc_out, preload, prove6};
    use crate::smoke::SplitMix;

    let out = std::path::PathBuf::from(args.get(2).expect("OUT_DIR"));
    let seed0: u64 = args.get(3).map_or(1, |v| v.parse().expect("SEED"));
    std::fs::create_dir_all(&out).expect("create OUT_DIR");

    parallel::init();
    crate::oracle::install(Box::new(crate::oracle::Local::keyed(&KEY)));
    let _ = crate::mem::prefault(crate::mem::STEP_BYTES + crate::mem::PRELOAD_BYTES);
    crate::mem::early_release();
    preload();

    let n = 1usize << P17_EVERY.log_blocks;
    let (vk, _) = toy_sign(SIGN_SEED, &[0u8; 32]);
    let (_, sig_leaf_raw) = toy_sign(SIGN_SEED, &trace_digest(&Trace::new()));
    let sigma_leaf = SigmaLeaf::ready(sig_leaf_raw);
    let opts = Opts::default();

    let make_data = |s: u64| -> Vec<u8> {
        let mut rng = SplitMix(s ^ (n as u64));
        (0..4 * n).flat_map(|_| rng.next_u64().to_le_bytes()).collect()
    };

    let mut prev: Option<(Signed, Digest)> = None;
    let mut sizes = Vec::with_capacity(16);
    let mut prove_secs = 0.0f64;
    let mut verify_secs = 0.0f64;
    let mut phase_sums: std::collections::BTreeMap<&'static str, f64> = std::collections::BTreeMap::new();

    for step in 1..=16usize {
        let xs = make_data(seed0 + (step as u64 - 1));
        let t_p = Instant::now();
        let proved = if let Some((ref prev_signed, prev_c)) = prev {
            let acc_in = child_acc_out(prev_signed);
            let ch = Child {
                c_prev: prev_c,
                signed: prev_signed,
                sigma_leaf: &sigma_leaf,
                acc_out: acc_in,
            };
            prove6(n as u64, &xs, &vk, Some(&ch), &opts)
        } else {
            prove6(n as u64, &xs, &vk, None, &opts)
        };
        let dt_p = t_p.elapsed().as_secs_f64();
        prove_secs += dt_p;
        for &(k, v) in &proved.times {
            *phase_sums.entry(k).or_insert(0.0) += v;
        }
        let ph_line: String = proved
            .times
            .iter()
            .map(|(k, v)| format!("{k} {v:.3}"))
            .collect::<Vec<_>>()
            .join(", ");

        let (vk_check, sig) = toy_sign(SIGN_SEED, &trace_digest(&proved.trace));
        assert_eq!(vk, vk_check);
        let signed = Signed {
            pi: proved.pi.clone(),
            tr: proved.trace.clone(),
            sig,
        };
        let file = to_file(&signed);
        std::fs::write(out.join(format!("step{step:02}.signed")), &file).expect("write step signed proof");

        let t_v = Instant::now();
        let rep = verify_signed_file(&vk, &proved.c, &file, Some(&KEY))
            .unwrap_or_else(|e| panic!("step {step} failed independent verification: {e}"));
        let dt_v = t_v.elapsed().as_secs_f64();
        verify_secs += dt_v;

        let recomputed_acc = child_acc_out(&signed);
        assert_eq!(Some(&rep.acc_out), proved.acc_out.as_ref(), "step {step} verifier acc_out != prover acc_out");
        assert_eq!(recomputed_acc, rep.acc_out, "step {step} child_acc_out != verifier acc_out");

        sizes.push(rep.pi_bytes);
        println!(
            "stream16 step {step:02}/16 ({:<4}): |pi| = {:>6} B (payload {:>5} B) | prove {dt_p:.3} s [{ph_line}] | verify {dt_v:.3} s | ACCEPT",
            if rep.is_node { "node" } else { "leaf" },
            rep.pi_bytes,
            rep.payload_bytes,
        );
        prev = Some((signed, proved.c));
    }

    let min_b = *sizes.iter().min().unwrap();
    let max_b = *sizes.iter().max().unwrap();
    let sum_b: usize = sizes.iter().sum();
    let mean_b = sum_b as f64 / sizes.len() as f64;
    let avg_ph: String = ["witness", "commit", "6.2 tree", "6.5 batch", "6.6 L0", "6.6 L1", "6.6 L2+tail", "open"]
        .into_iter()
        .filter_map(|k| phase_sums.get(k).map(|s| format!("{k}={:.2}ms", (s / 16.0) * 1000.0)))
        .collect::<Vec<_>>()
        .join(", ");
    println!(
        "stream16 SUMMARY (seed={seed0}): steps=16/16 VERIFIED | min={min_b} B | mean={mean_b:.1} B | max_i |pi_i| = {max_b} B (vs {} B padded: {:+} B) | total prove {prove_secs:.3} s ({:.3} s/step) | avg [{avg_ph}] | total verify {verify_secs:.3} s",
        crate::smallcaps::PACKED_BYTES,
        max_b as isize - crate::smallcaps::PACKED_BYTES as isize,
        prove_secs / 16.0,
    );
    0
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::full6::{KEY, SIGN_SEED};
    use crate::prove6::{Child, Opts, SigmaLeaf, child_acc_out, preload, prove6};
    use crate::smallcaps::CK_OFFSET;
    use crate::smoke::SplitMix;

    #[test]
    fn stage2a_step1_and_step2_verify_and_reject_all_tampers() {
        parallel::init();
        crate::oracle::install(Box::new(crate::oracle::Local::keyed(&KEY)));
        preload();

        let n = 1usize << P17_EVERY.log_blocks;
        let (vk, _) = toy_sign(SIGN_SEED, &[0u8; 32]);
        let opts = Opts { check: true, ..Opts::default() };

        let mk_xs = |seed: u64| -> Vec<u8> {
            let mut rng = SplitMix(seed ^ (n as u64));
            (0..4 * n).flat_map(|_| rng.next_u64().to_le_bytes()).collect()
        };

        // 1. Generate & independently verify Step 1 (leaf, b = 0).
        let p1 = prove6(n as u64, &mk_xs(1), &vk, None, &opts);
        let (_, sig1) = toy_sign(SIGN_SEED, &trace_digest(&p1.trace));
        let s1 = Signed { pi: p1.pi.clone(), tr: p1.trace.clone(), sig: sig1 };
        let f1 = to_file(&s1);
        let rep1 = verify_signed_file(&vk, &p1.c, &f1, Some(&KEY)).expect("Step 1 honest proof must verify");
        assert!(!rep1.is_node);
        assert_eq!(Some(rep1.acc_out.clone()), p1.acc_out);
        assert_eq!(child_acc_out(&s1), rep1.acc_out);

        // 2. Generate & independently verify Step 2 (node, b = 1) chained from Step 1.
        let (_, sig_leaf_raw) = toy_sign(SIGN_SEED, &trace_digest(&Trace::new()));
        let sigma_leaf = SigmaLeaf::ready(sig_leaf_raw);
        let child = Child {
            c_prev: p1.c,
            signed: &s1,
            sigma_leaf: &sigma_leaf,
            acc_out: rep1.acc_out,
        };
        let p2 = prove6(n as u64, &mk_xs(2), &vk, Some(&child), &opts);
        let (_, sig2) = toy_sign(SIGN_SEED, &trace_digest(&p2.trace));
        let s2 = Signed { pi: p2.pi.clone(), tr: p2.trace.clone(), sig: sig2 };
        let f2 = to_file(&s2);
        let rep2 = verify_signed_file(&vk, &p2.c, &f2, Some(&KEY)).expect("Step 2 honest proof must verify");
        assert!(rep2.is_node);
        assert_eq!(Some(rep2.acc_out), p2.acc_out);

        // 3. Adversarial tamper rejection suite on Step 1:
        // (a) Appended trailing 0x00 byte (`|pi| + 1`, still <= 146,132 B!) -> must reject unpadded exact-end!
        assert!(s1.pi.len() < crate::smallcaps::PACKED_BYTES, "unpadded proof has room below PACKED_BYTES");
        {
            let mut bad = s1.clone();
            bad.pi.push(0x00);
            let res = verify_signed_file(&vk, &p1.c, &to_file(&bad), Some(&KEY));
            assert!(res.is_err(), "trailing 0x00 byte must be rejected: {res:?}");
        }
        // (b) Appended trailing 0x01 byte -> must reject!
        {
            let mut bad = s1.clone();
            bad.pi.push(0x01);
            let res = verify_signed_file(&vk, &p1.c, &to_file(&bad), Some(&KEY));
            assert!(res.is_err(), "trailing 0x01 byte must be rejected: {res:?}");
        }
        // (c) Truncated last multiproof payload byte (`|pi| - 1`) -> must reject!
        {
            let mut bad = s1.clone();
            bad.pi.pop();
            let res = verify_signed_file(&vk, &p1.c, &to_file(&bad), Some(&KEY));
            assert!(res.is_err(), "truncated payload byte must be rejected: {res:?}");
        }
        // (d) Flipped bit in `ckByte2` (`@55,080`) -> must reject!
        {
            let mut bad = s1.clone();
            bad.pi[CK_OFFSET + 7] ^= 0x04;
            let res = verify_signed_file(&vk, &p1.c, &to_file(&bad), Some(&KEY));
            assert!(res.is_err(), "corrupted ckByte2 must be rejected: {res:?}");
        }
        // (e) Flipped bit in stored front scalar (`@2,200`) -> must reject!
        {
            let mut bad = s1.clone();
            bad.pi[2_200] ^= 0x01;
            let res = verify_signed_file(&vk, &p1.c, &to_file(&bad), Some(&KEY));
            assert!(res.is_err(), "corrupted stored front scalar must be rejected: {res:?}");
        }
        // (f) Flipped bit in multiproof payload byte -> must reject!
        {
            let mut bad = s1.clone();
            bad.pi[SHORT_FRONT_BYTES + 32] ^= 0x10;
            let res = verify_signed_file(&vk, &p1.c, &to_file(&bad), Some(&KEY));
            assert!(res.is_err(), "corrupted multiproof payload byte must be rejected: {res:?}");
        }
        // (g) Flipped bit in WOTS signature -> must reject!
        {
            let mut bad = s1.clone();
            bad.sig.ots[42][5] ^= 0x80;
            let res = verify_signed_file(&vk, &p1.c, &to_file(&bad), Some(&KEY));
            assert!(res.is_err(), "corrupted WOTS signature must be rejected: {res:?}");
        }
    }
}
