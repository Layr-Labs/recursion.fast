//! FORMAT6 §5: Merkle commitments over the oracle, with caps and no root.
//!
//! - leaf digest `O(leaf bytes)` (368 B at level 0, 256 B at levels 1–4);
//! - node at height `t ≥ 1`, index `j`: `O(node_{t−1,2j} ‖ node_{t−1,2j+1})` (64 B);
//! - the cap: the `2^lv` nodes at height `ht − lv`, in index order (sent in `BODY` and absorbed, never hashed);
//! - the opening of `p` in `BODY`: leaf bytes, then `ht − lv` siblings, lowest first; V asks the leaf query, then for
//!   `t = 0 … ht−lv−1` `d ‖ s` if bit `t` of `p` is 0, else `s ‖ d`, and compares with cap entry `p >> (ht − lv)`;
//! - no deduplication: every opening asks all `1 + ht − lv` queries, in the order the positions were drawn;
//! - positions: a draw `N = c₀ + 2^64·c₁` gives `(N >> (j·ht)) mod 2^ht`, `j < ⌊128/ht⌋`; the level's `t` positions
//!   are the first `t` of its draws.
//!
//! Built by whole levels through [`oracle::batch`] (batches of 4,096 queries over the connections); every answer
//! is a function of its query, so the tree is the same for any batching or thread count.

use crate::codec::E;
use crate::oracle::{self, Oracle};
use crate::{Digest, Trace};

/// A tree from its leaves up to its cap: `levels[t]` holds the `2^(ht−skip−t)` nodes of height `skip + t`,
/// `t ≤ ht − lv − skip`. When `skip == 0` (the default), every level `0..=ht−lv` is stored. When `skip > 0`,
/// bottom levels `0..skip` were climbed in L1 scratch during [`InlineMerkle`] and are rebuilt on demand for
/// the opened subtrees only (eliminating `1 - 2^-skip` of DRAM footprint and write bandwidth).
pub struct Tree6 {
    pub ht: u32,
    pub lv: u32,
    pub truncated: bool,
    skip: usize,
    levels: Vec<Vec<Digest>>,
}

/// On-demand bottom-`skip` levels rebuilt for the unique subtrees `p >> skip` touched by an opening.
pub struct SubtreeCache {
    skip: usize,
    /// `subtrees[&sub][lvl][local]` is node `(sub << (skip - lvl)) | local` at height `lvl < skip`.
    subtrees: std::collections::HashMap<usize, Vec<Vec<Digest>>>,
}

impl SubtreeCache {
    /// Build a cache for `subs` directly from each subtree's raw leaf row bytes, fusing leaf hashing and
    /// `1..skip` tree climbing per subtree in L1 cache and parallelizing across `subs` on the local oracle.
    pub fn build_from_rows<'a>(
        o: &dyn Oracle,
        skip: usize,
        truncated: bool,
        subs: &[usize],
        stride: usize,
        off: usize,
        len: usize,
        subtree_bytes: &(dyn Fn(usize) -> &'a [u8] + Sync),
    ) -> Self {
        let leaf_n = 1usize << skip;
        let climb_one = |idx: usize| -> Vec<Vec<Digest>> {
            let mut lvls = Vec::with_capacity(skip);
            let mut lvl0 = vec![[0u8; 32]; leaf_n];
            let bytes = subtree_bytes(idx);
            if truncated && crate::params::B_SWAP && len == 368 {
                o.ask_many_here(&mut lvl0, &|i, b: &mut Vec<u8>| {
                    b.extend_from_slice(&leaf_query(&bytes[i * stride + off..][..368]));
                });
            } else {
                ask_leaf_rows_here(o, &mut lvl0, bytes, stride, off, len, truncated);
            }
            lvls.push(lvl0);
            for l in 1..skip {
                let prev = &lvls[l - 1];
                let mut cur = vec![[0u8; 32]; prev.len() / 2];
                ask_nodes_here(o, &mut cur, prev, truncated, l - 1);
                lvls.push(cur);
            }
            lvls
        };
        let built: Vec<Vec<Vec<Digest>>> = if o.name() == "local"
            && subs.len() >= 16
            && !parallel::in_task()
            && parallel::num_threads() > 1
        {
            parallel::map_collect(subs.len(), climb_one)
        } else {
            (0..subs.len()).map(climb_one).collect()
        };
        let mut subtrees = std::collections::HashMap::with_capacity(subs.len());
        for (&sub, lvls) in subs.iter().zip(built) {
            subtrees.insert(sub, lvls);
        }
        Self { skip, subtrees }
    }

    #[inline(always)]
    fn get(&self, lvl: usize, node_idx: usize) -> &Digest {
        let shift = self.skip - lvl;
        let sub = node_idx >> shift;
        let local = node_idx & ((1usize << shift) - 1);
        &self.subtrees[&sub][lvl][local]
    }
}

/// Project a full 368-byte Shape-B L0 row into its 237-byte Merkle leaf query (`Leaf.project`):
/// 27 wide words (`216 B`) + 5 folded narrow lanes (slots `35, 34, 33, 31, 29`, `20 B`) + tag `0x01`.
pub fn leaf_query(row: &[u8]) -> [u8; 237] {
    assert_eq!(row.len(), 368);
    let mut out = [0u8; 237];
    let mut at = 0usize;
    for (lo, hi) in [
        (32, 80),
        (104, 112),
        (120, 128),
        (136, 152),
        (160, 184),
        (208, 248),
        (272, 312),
        (336, 368),
    ] {
        let n = hi - lo;
        out[at..at + n].copy_from_slice(&row[lo..hi]);
        at += n;
    }
    debug_assert_eq!(at, 216);
    for base in [80usize, 88, 96, 112, 128] {
        for j in 0..4 {
            out[at + j] = row[base + j] ^ row[base + j + 4];
        }
        at += 4;
    }
    out[236] = 1;
    out
}

/// Clear bytes 24..27 of a digest (`Multiproof.TruncatedMerkle.trimDigest`; H: all of byte 27 too, `trimDigest224`).
#[inline(always)]
pub fn trim_digest(d: &mut Digest) {
    d[24] = 0;
    d[25] = 0;
    d[26] = 0;
    if crate::params::B_BIP224 {
        d[27] = 0;
    } else if crate::params::B_LABEL228 {
        // L8 (a): also the low nibble of byte 27 (the low 28 bits of word 3)
        d[27] &= !15;
    }
}

/// L8 (a): the bits of a pruned sibling label on the wire: 232 (29 bytes) or, with [`crate::params::B_LABEL228`], 228.
/// H (bip224): 224 (28 bytes).
pub const LABEL_BITS: usize = if crate::params::B_BIP224 {
    224
} else if crate::params::B_LABEL228 {
    228
} else {
    232
};

/// L8 (a): append `bits` low bits of `value` at bit offset `shift` of the payload's last byte (little-endian bit
/// fields; a batch's unused high bits stay zero).
#[inline(always)]
fn push_bits(out: &mut Vec<u8>, shift: &mut u8, value: u8, bits: u8) {
    if *shift == 0 {
        out.push(value);
    } else {
        *out.last_mut().expect("a partial byte") |= value << *shift;
        if *shift + bits > 8 {
            out.push(value >> (8 - *shift));
        }
    }
    *shift = (*shift + bits) % 8;
}

/// L8 (a): pack a 228-bit label (`0..24`, the high nibble of byte 27, `28..32`) at bit offset `shift`
/// (`CompactBCodec.Reader.digest` of 62d0a5bc).
#[inline(always)]
pub fn pack228(d: &Digest, out: &mut Vec<u8>, shift: &mut u8) {
    for &b in &d[..24] {
        push_bits(out, shift, b, 8);
    }
    push_bits(out, shift, d[27] >> 4, 4);
    for &b in &d[28..] {
        push_bits(out, shift, b, 8);
    }
}

/// H (bip224): the 28 kept bytes of a digest (`0..24` ++ `28..32`), byte-aligned.
#[inline(always)]
pub fn pack28(d: &Digest, out: &mut Vec<u8>) {
    out.extend_from_slice(&d[..24]);
    out.extend_from_slice(&d[28..32]);
}

/// The leaf queries of `2^k` raw rows `data[i·stride + off ..][..len]`: a truncated tree's (shape B's) are tagged
/// `row ‖ 0x00` under [`crate::params::B_BIP224`] ([`Oracle::ask_rows_tag0_here`]).
#[inline]
pub fn ask_leaf_rows_here(o: &dyn Oracle, out: &mut [Digest], data: &[u8], stride: usize, off: usize, len: usize, truncated: bool) {
    if truncated && crate::params::B_BIP224 {
        o.ask_rows_tag0_here(out, data, stride, off, len);
    } else {
        o.ask_rows_here(out, data, stride, off, len);
    }
}

/// A truncated tree's leaf query for an unprojected row (`row ‖ 0x00` under [`crate::params::B_BIP224`]).
pub fn raw_leaf_query(row: &[u8], truncated: bool) -> Vec<u8> {
    let mut q = Vec::with_capacity(row.len() + 1);
    q.extend_from_slice(row);
    if truncated && crate::params::B_BIP224 {
        q.push(keccak256::LEAF_TAG);
    }
    q
}

/// Pack the 29 kept bytes of a digest (`0..24` ++ `27..32`) for `CompactBCodec.Reader.digest`.
#[inline(always)]
pub fn pack29(d: &Digest, out: &mut Vec<u8>) {
    out.extend_from_slice(&d[..24]);
    out.extend_from_slice(&d[27..32]);
}

/// Hash pairs `prev[2*i] ‖ prev[2*i+1]` into `out[i]` on the calling thread, preserving full untrimmed digests in `prev`.
/// `level`: the children's height (0: leaves), which tags a truncated node query under [`crate::params::B_BIP224`].
#[inline]
fn ask_nodes_here(o: &dyn Oracle, out: &mut [Digest], prev: &[Digest], truncated: bool, level: usize) {
    debug_assert_eq!(prev.len(), 2 * out.len());
    if !truncated {
        o.ask_rows_here(out, prev.as_flattened(), 64, 0, 64);
    } else {
        o.ask_pairs_trimmed_here(out, prev, level);
    }
}

/// Hash pairs `prev[2*i] ‖ prev[2*i+1]` into `out[i]` via [`oracle::batch_rows`], preserving full untrimmed digests in `prev`.
fn batch_nodes(o: &dyn Oracle, out: &mut [Digest], prev: &[Digest], truncated: bool, level: usize) {
    debug_assert_eq!(prev.len(), 2 * out.len());
    if !truncated {
        oracle::batch_rows(o, out, prev.as_flattened(), 64, 0, 64);
    } else if crate::params::B_BIP224 {
        oracle::batch(o, out, &|i, b: &mut Vec<u8>| {
            b.extend_from_slice(&node_query_trimmed(&prev[2 * i], &prev[2 * i + 1], false, level));
        });
    } else {
        let mut trimmed = prev.to_vec();
        for d in &mut trimmed {
            trim_digest(d);
        }
        oracle::batch_rows(o, out, trimmed.as_flattened(), 64, 0, 64);
    }
}

impl Tree6 {
    /// Hash the `2^ht` leaves `leaf(p, buf)` writes, then the levels up to the cap.
    pub fn build(o: &dyn Oracle, ht: u32, lv: u32, leaf: &(dyn Fn(usize, &mut Vec<u8>) + Sync)) -> Self {
        let mut level0 = vec![[0u8; 32]; 1usize << ht];
        oracle::batch(o, &mut level0, leaf);
        Self::from_leaf_digests(o, ht, lv, level0)
    }

    /// H4: [`Tree6::build`] with leaf `p`'s bytes `data[p·stride + off ..][..len]` (`len` a multiple of 8), hashed in
    /// place ([`oracle::batch_rows`]): the same tree.
    pub fn build_rows(o: &dyn Oracle, ht: u32, lv: u32, data: &[u8], stride: usize, off: usize, len: usize) -> Self {
        let mut level0 = vec![[0u8; 32]; 1usize << ht];
        oracle::batch_rows(o, &mut level0, data, stride, off, len);
        Self::from_leaf_digests(o, ht, lv, level0)
    }

    /// The levels above given leaf digests.
    pub fn from_leaf_digests(o: &dyn Oracle, ht: u32, lv: u32, level0: Vec<Digest>) -> Self {
        assert!(lv <= ht && level0.len() == 1usize << ht, "2^ht leaves, a cap of at most 2^ht nodes");
        if o.name() == "local" && lv < ht && !parallel::in_task() && parallel::num_threads() > 1 {
            return Self::by_subtrees(o, ht, lv, level0);
        }
        let mut levels = vec![level0];
        for _ in 0..ht - lv {
            let prev = levels.last().unwrap();
            // `no-zero-digests`: not zeroed (one thread's `memset`, 16 MiB at height 20): `batch_rows` writes every
            // node of the level (each `ask_rows_here` answers its whole chunk) before anything reads it.
            let mut next: Vec<Digest> = Vec::with_capacity(prev.len() / 2);
            // SAFETY: the capacity holds the level; `[u8; 32]` has no invalid bit patterns, and every element is
            // written (above) before it is read.
            unsafe { next.set_len(prev.len() / 2) };
            // H4: node `j`'s query `prev[2j] ‖ prev[2j+1]` is 64 contiguous bytes of the level: read in place.
            oracle::batch_rows(o, &mut next, prev.as_flattened(), 64, 0, 64);
            levels.push(next);
        }
        Self { ht, lv, truncated: false, skip: 0, levels }
    }

    /// lvm6 `subtrees`: [`Tree6::from_leaf_digests`] with the in-process oracle, one pool task per subtree of
    /// `2^(ht − s)` leaves hashing its nodes level by level up to the cap, `2^s` subtrees, `s = min(lv, 6)` (was a
    /// dispatch per level in chunks of 4,096 nodes, so every level below 8,192 nodes on one thread). Every node is
    /// the answer to the same 64-byte query, so the same tree. The service oracle keeps whole levels per batch.
    fn by_subtrees(o: &dyn Oracle, ht: u32, lv: u32, level0: Vec<Digest>) -> Self {
        let t0 = std::time::Instant::now();
        let (ht_, h) = (ht as usize, (ht - lv) as usize);
        let s = 6.min(ht_);
        let h_sub = (ht_ - s).min(h);
        let mut levels = vec![level0];
        for t in 1..=h {
            let mut next: Vec<Digest> = Vec::with_capacity(1 << (ht_ - t));
            // SAFETY: `[u8; 32]` has no invalid bit patterns, and the tasks below write every node before any read.
            unsafe { next.set_len(1 << (ht_ - t)) };
            levels.push(next);
        }
        let ptrs: Vec<parallel::SendPtr<Digest>> = levels.iter_mut().map(|v| parallel::SendPtr(v.as_mut_ptr())).collect();
        parallel::for_each(1 << s, |k| {
            for t in 1..=h_sub {
                let w = 1usize << (ht_ - t - s);
                // SAFETY: nodes `k·w .. (k+1)·w` of height `t` are subtree `k`'s alone, and their children, nodes
                // `2k·w .. 2(k+1)·w` of height `t − 1`, are its leaves or nodes this task wrote at the height before.
                let (prev, out) = unsafe {
                    (std::slice::from_raw_parts(ptrs[t - 1].add(2 * k * w).cast_const(), 2 * w), ptrs[t].slice(k * w, w))
                };
                o.ask_rows_here(out, prev.as_flattened(), 64, 0, 64);
            }
        });
        for t in (h_sub + 1)..=h {
            let (prev_slice, out_slice) = levels.split_at_mut(t);
            let prev = &prev_slice[t - 1];
            let out = &mut out_slice[0];
            o.ask_rows_here(out, prev.as_flattened(), 64, 0, 64);
        }
        let n = (1u64 << ht) - (1u64 << lv);
        oracle::note_counts(n, 64 * n, oracle::perms(64) * n, t0);
        Self { ht, lv, truncated: false, skip: 0, levels }
    }

    /// Finish a full-32B tree whose bottom `0..=done` levels were already populated inline during the NTT sink.
    pub fn from_preallocated_levels(o: &dyn Oracle, ht: u32, lv: u32, levels: Vec<Vec<Digest>>, done: usize) -> Self {
        Self::from_preallocated_levels_with_mode(o, ht, lv, levels, done, false)
    }

    /// Finish a tree (full 32B or truncated 29B) whose bottom `0..=done` levels were already populated inline.
    pub fn from_preallocated_levels_with_mode(
        o: &dyn Oracle,
        ht: u32,
        lv: u32,
        levels: Vec<Vec<Digest>>,
        done: usize,
        truncated: bool,
    ) -> Self {
        Self::from_pruned_levels(o, ht, lv, levels, 0, done, truncated)
    }

    /// Finish a tree (full 32B or truncated 29B) whose stored levels start at height `skip` (`levels[0]` = height
    /// `skip`) and whose heights `skip..=done` were already populated inline.
    pub fn from_pruned_levels(
        o: &dyn Oracle,
        ht: u32,
        lv: u32,
        mut levels: Vec<Vec<Digest>>,
        skip: usize,
        done: usize,
        truncated: bool,
    ) -> Self {
        let (ht_, h) = (ht as usize, (ht - lv) as usize);
        assert!(lv <= ht && skip <= done && done <= h && levels.len() == h - skip + 1);
        if done == h {
            return Self { ht, lv, truncated, skip, levels };
        }
        if o.name() != "local" {
            for t in (done + 1)..=h {
                let idx = t - skip;
                let (prev_slice, out_slice) = levels.split_at_mut(idx);
                batch_nodes(o, &mut out_slice[0], &prev_slice[idx - 1], truncated, t - 1);
            }
            return Self { ht, lv, truncated, skip, levels };
        }
        let t0 = std::time::Instant::now();
        let rem_ht = ht_ - done;
        let use_par = !parallel::in_task() && parallel::num_threads() > 1 && rem_ht > 6;
        if use_par {
            let s = 6.min(rem_ht);
            let h_sub = (ht_ - s).min(h);
            if h_sub > done {
                let ptrs: Vec<parallel::SendPtr<Digest>> = levels.iter_mut().map(|v| parallel::SendPtr(v.as_mut_ptr())).collect();
                parallel::for_each(1 << s, |k| {
                    for t in (done + 1)..=h_sub {
                        let w = 1usize << (ht_ - t - s);
                        let idx = t - skip;
                        // SAFETY: disjoint subtrees, each level depends only on `t - 1` of this subtree.
                        let (prev, out) = unsafe {
                            (
                                std::slice::from_raw_parts(ptrs[idx - 1].add(2 * k * w).cast_const(), 2 * w),
                                ptrs[idx].slice(k * w, w),
                            )
                        };
                        ask_nodes_here(o, out, prev, truncated, t - 1);
                    }
                });
            }
            for t in (h_sub.max(done) + 1)..=h {
                let idx = t - skip;
                let (prev_slice, out_slice) = levels.split_at_mut(idx);
                ask_nodes_here(o, &mut out_slice[0], &prev_slice[idx - 1], truncated, t - 1);
            }
        } else {
            for t in (done + 1)..=h {
                let idx = t - skip;
                let (prev_slice, out_slice) = levels.split_at_mut(idx);
                ask_nodes_here(o, &mut out_slice[0], &prev_slice[idx - 1], truncated, t - 1);
            }
        }
        let n = (1u64 << (ht_ - done)) - (1u64 << lv);
        oracle::note_counts(n, 64 * n, oracle::perms(64) * n, t0);
        Self { ht, lv, truncated, skip, levels }
    }

    pub fn skip(&self) -> usize {
        self.skip
    }

    #[inline(always)]
    fn node_at<'a>(&'a self, lvl: usize, idx: usize, cache: Option<&'a SubtreeCache>) -> &'a Digest {
        if lvl < self.skip {
            cache.expect("pruned Tree6 opening requires SubtreeCache").get(lvl, idx)
        } else {
            &self.levels[lvl - self.skip][idx]
        }
    }

    pub fn into_levels(self) -> Vec<Vec<Digest>> {
        self.levels
    }

    pub fn cap(&self) -> &[Digest] {
        self.levels.last().unwrap()
    }

    pub fn leaf_digest(&self, p: usize) -> Digest {
        assert_eq!(self.skip, 0, "leaf_digest requires unpruned Tree6");
        self.levels[0][p]
    }

    /// The `ht − lv` siblings of `p`, lowest first.
    pub fn siblings(&self, p: usize) -> Vec<Digest> {
        self.siblings_cached(p, None)
    }

    /// The `ht − lv` siblings of `p`, lowest first, using `cache` for heights `< self.skip`.
    pub fn siblings_cached(&self, p: usize, cache: Option<&SubtreeCache>) -> Vec<Digest> {
        (0..(self.ht - self.lv) as usize).map(|t| *self.node_at(t, (p >> t) ^ 1, cache)).collect()
    }

    /// V's queries for the opening of `p` and their answers, from the stored nodes (no oracle call).
    pub fn opening_trace(&self, p: usize, leaf: &[u8], tr: &mut Trace) {
        self.opening_trace_cached(p, leaf, tr, None);
    }

    /// V's queries for the opening of `p` and their answers, using `cache` for heights `< self.skip`.
    pub fn opening_trace_cached(&self, p: usize, leaf: &[u8], tr: &mut Trace, cache: Option<&SubtreeCache>) {
        tr.push((leaf.to_vec(), *self.node_at(0, p, cache)));
        for t in 0..(self.ht - self.lv) as usize {
            let d = self.node_at(t, p >> t, cache);
            let s = self.node_at(t, (p >> t) ^ 1, cache);
            let parent = *self.node_at(t + 1, p >> (t + 1), cache);
            tr.push((node_query(d, s, (p >> t) & 1 == 1).to_vec(), parent));
        }
    }

    /// Compact pruned multiproof (`CompactBCodec.openCompressed`): emits deduplicated leaf rows (with `zeros`
    /// recoverable bytes and `tail_omit` trailing recoverable bytes omitted on the wire) then level-by-level
    /// pruned 29-byte truncated sibling digests into `payload`, and pushes the verifier's exact level-major leaf
    /// and parent queries into `tr`.
    pub fn open_compact(
        &self,
        positions: &[usize],
        zeros: usize,
        tail_omit: usize,
        leaf: &dyn Fn(usize, &mut Vec<u8>),
        payload: &mut Vec<u8>,
        tr: &mut Trace,
    ) {
        self.open_compact_cached(positions, zeros, tail_omit, leaf, payload, tr, None);
    }

    /// Same as [`Self::open_compact`], reading heights `< self.skip` from `cache`.
    #[allow(clippy::too_many_arguments)]
    pub fn open_compact_cached(
        &self,
        positions: &[usize],
        zeros: usize,
        tail_omit: usize,
        leaf: &dyn Fn(usize, &mut Vec<u8>),
        payload: &mut Vec<u8>,
        tr: &mut Trace,
        cache: Option<&SubtreeCache>,
    ) {
        use std::collections::{HashMap, HashSet};
        assert!(self.truncated, "compact Shape-B multiproofs require truncated Merkle trees");
        let mut row_map: HashMap<usize, Vec<u8>> = HashMap::with_capacity(positions.len());
        for &p in positions {
            row_map.entry(p).or_insert_with(|| {
                let mut b = Vec::new();
                leaf(p, &mut b);
                // Preserve the full authenticated row in the trace.
                if zeros == crate::params::PB_L0_OMIT && crate::params::B_SWAP && b.len() == 368 {
                    // Four zero lanes (42..=45), ten fixed lanes (`fixed::lanes`), 32 dynamic words (five narrow subfield)
                    assert_eq!(tail_omit, 0);
                    assert_eq!(&b[..32], &[0; 32]);
                    let fixed = crate::fixed::lanes(p);
                    let mut sent = 0;
                    for lane in (0..42).rev() {
                        let start = 8 * (45 - lane);
                        match crate::fixed::FIXED.iter().find(|entry| entry.0 == lane) {
                            Some(&(_, which)) => assert_eq!(b[start..start + 8], fixed[which].to_le_bytes(), "fixed lane {lane} at {p}"),
                            None if matches!(lane, 29 | 31 | 33 | 34 | 35) => {
                                let word = u64::from_le_bytes(b[start..start + 8].try_into().unwrap());
                                let narrow = u32::try_from(verifier::subdomain::contract(word)).expect("subfield lane overflow");
                                payload.extend_from_slice(&narrow.to_le_bytes());
                                sent += 4;
                            }
                            None => {
                                payload.extend_from_slice(&b[start..start + 8]);
                                sent += 8;
                            }
                        }
                    }
                    assert_eq!(sent, crate::params::PB_L0_WIRE);
                } else if zeros == 24 && b.len() == 400 {
                    assert_eq!((b.len(), tail_omit), (400, 0));
                    let gap = crate::params::PB_ZERO_OFFSET;
                    assert_eq!(&b[gap..gap + 8], &[0; 8]);
                    payload.extend_from_slice(&b[8..144]);
                    payload.extend_from_slice(&b[152..gap]);
                    payload.extend_from_slice(&b[gap + 8..]);
                } else {
                    assert!(b[..zeros].iter().all(|&x| x == 0));
                    payload.extend_from_slice(&b[zeros..b.len() - tail_omit]);
                }
                b
            });
        }
        // `mapO hashLeaf rows`: one leaf query per drawn position, repeats included.
        let projected = zeros == crate::params::PB_L0_OMIT && crate::params::B_SWAP;
        for &p in positions {
            let row = &row_map[&p];
            let q = if projected && row.len() == 368 { leaf_query(row).to_vec() } else { raw_leaf_query(row, true) };
            tr.push((q, *self.node_at(0, p, cache)));
        }
        // `climb path 0 heads next`: level-major 29-byte (L8: 228-bit) siblings + trimmed parent queries.
        let path = (self.ht - self.lv) as usize;
        let mut shift = 0u8;
        for lvl in 0..path {
            let mut known: HashSet<usize> = HashSet::with_capacity(positions.len() * 2);
            for &p in positions {
                known.insert(p >> lvl);
            }
            for &p in positions {
                let sib_key = (p >> lvl) ^ 1;
                if known.insert(sib_key) {
                    let sib = self.node_at(lvl, sib_key, cache);
                    if crate::params::B_BIP224 {
                        pack28(sib, payload);
                    } else if crate::params::B_LABEL228 {
                        pack228(sib, payload, &mut shift);
                    } else {
                        pack29(sib, payload);
                    }
                }
            }
            for &p in positions {
                let d = self.node_at(lvl, p >> lvl, cache);
                let s = self.node_at(lvl, (p >> lvl) ^ 1, cache);
                let q = node_query_trimmed(d, s, (p >> lvl) & 1 == 1, lvl);
                tr.push((q, *self.node_at(lvl + 1, p >> (lvl + 1), cache)));
            }
        }
    }
}

std::thread_local! {
    static INLINE_SCRATCH: std::cell::RefCell<(Vec<Digest>, Vec<Digest>)> =
        const { std::cell::RefCell::new((Vec::new(), Vec::new())) };
}

/// Incremental bottom-levels Merkle builder used inside an NTT `RowSink`: hashes each finished block of `k`
/// leaves and immediately climbs internal levels while digests are hot in L1 cache, keeping `w >= 8` per
/// inline hash call for full 8-way SIMD throughput. When `skip > 0`, levels `0..skip` stay strictly inside a
/// thread-local L1 buffer and only heights `skip..=h` are allocated and written to DRAM.
pub struct InlineMerkle {
    ht: u32,
    lv: u32,
    truncated: bool,
    skip: usize,
    levels: Vec<Vec<Digest>>,
    ptrs: Vec<parallel::SendPtr<Digest>>,
    min_done: std::sync::atomic::AtomicUsize,
}

impl InlineMerkle {
    pub fn new(ht: u32, lv: u32) -> Self {
        Self::new_with_mode(ht, lv, false, 0)
    }

    pub fn new_truncated(ht: u32, lv: u32) -> Self {
        Self::new_with_mode(ht, lv, true, 0)
    }

    /// Pruned-bottom builder: skips storing levels `0..skip` in DRAM (computed in TLS L1 scratch inside `sink_rows`
    /// and rebuilt on demand for opened subtrees). Caller must ensure every `sink_rows` call has `k >= 1 << skip`
    /// and `(first | k)` aligned to `1 << skip`.
    pub fn new_pruned(ht: u32, lv: u32, truncated: bool, skip: usize) -> Self {
        let h = (ht - lv) as usize;
        Self::new_with_mode(ht, lv, truncated, skip.min(h))
    }

    fn new_with_mode(ht: u32, lv: u32, truncated: bool, skip: usize) -> Self {
        let (ht_, h) = (ht as usize, (ht - lv) as usize);
        let mut levels = Vec::with_capacity(h - skip + 1);
        for t in skip..=h {
            let len = 1usize << (ht_ - t);
            let mut v: Vec<Digest> = Vec::with_capacity(len);
            // SAFETY: `[u8; 32]` has no invalid bit patterns; every element is written before read.
            unsafe { v.set_len(len) };
            levels.push(v);
        }
        let ptrs = levels.iter_mut().map(|v| parallel::SendPtr(v.as_mut_ptr())).collect();
        let max_inline = h.min(10).max(skip);
        Self {
            ht,
            lv,
            truncated,
            skip,
            levels,
            ptrs,
            min_done: std::sync::atomic::AtomicUsize::new(max_inline),
        }
    }

    fn window_roots(
        &self,
        o: &dyn Oracle,
        first: usize,
        k: usize,
        layout: keccak256::WindowRows,
        bytes: &[u8],
    ) -> bool {
        let skip = self.skip;
        if !matches!(skip, 5 | 6 | 7)
            || k == 0
            || (first | k) & ((1 << skip) - 1) != 0
            || (k >> skip) % keccak256::LANES != 0
        {
            return false;
        }
        let end = 1usize << self.ht;
        assert!(first <= end && k <= end - first);
        // SAFETY: each sink receives a disjoint aligned range. Only these
        // roots belong to that range. Workers join before the following pass.
        let roots = unsafe { self.ptrs[0].slice(first >> skip, k >> skip) };
        o.windows(layout, bytes, skip, self.truncated, roots)
    }

    fn window_roots_distinct32(&self, o: &dyn Oracle, first: usize, k: usize, rows32: &[u64]) -> bool {
        let skip = self.skip;
        if !matches!(skip, 5 | 6 | 7)
            || k == 0
            || (first | k) & ((1 << skip) - 1) != 0
            || (k >> skip) % keccak256::LANES != 0
        {
            return false;
        }
        let end = 1usize << self.ht;
        assert!(first <= end && k <= end - first);
        // SAFETY: each sink receives a disjoint aligned range. Only these
        // roots belong to that range. Workers join before the following pass.
        let roots = unsafe { self.ptrs[0].slice(first >> skip, k >> skip) };
        o.windows_distinct32(rows32, skip, self.truncated, roots)
    }

    pub fn sink_rows(&self, o: &dyn Oracle, first: usize, bytes: &[u8], stride: usize, off: usize, len: usize, k: usize) {
        // Keep only the empirically winning window layouts (Aligned46, Aligned28); Full32 (256 B L1)
        // regressed on Zen 4 8T vs the specialized 256 B keyed path and stays on `ask_rows_here`.
        let layout = match (stride, off, len) {
            (384, 16, 368) => Some(keccak256::WindowRows::Aligned46),
            (256, 32, 224) => Some(keccak256::WindowRows::Aligned28),
            (224, 0, 224) => Some(keccak256::WindowRows::Packed28),
            _ => None,
        };
        if self.skip > 0 && layout.is_some_and(|kind| self.window_roots(o, first, k, kind, bytes)) {
            self.finish_inline_above(o, first, k);
            return;
        }
        self.sink_with(o, first, k, |out| ask_leaf_rows_here(o, out, bytes, stride, off, len, self.truncated));
    }

    pub fn sink_distinct32_rows(&self, o: &dyn Oracle, first: usize, rows32: &[u64]) {
        let k = rows32.len() / 32;
        assert_eq!(rows32.len(), k * 32);
        if self.skip > 0 && self.window_roots_distinct32(o, first, k, rows32) {
            self.finish_inline_above(o, first, k);
            return;
        }
        self.sink_with(o, first, k, |out| o.ask_distinct32_here(out, rows32));
    }

    fn finish_inline_above(&self, o: &dyn Oracle, first: usize, k: usize) {
        let skip = self.skip;
        let mut reached = skip;
        if o.name() == "local" {
            let max_inline = ((self.ht - self.lv) as usize).min(10).max(skip);
            for lvl in (skip + 1)..=max_inline {
                let step = 1usize << lvl;
                if k < (step << 3) || ((first | k) & (step - 1)) != 0 {
                    break;
                }
                let w = k >> lvl;
                let dst = first >> lvl;
                let idx = lvl - skip;
                // SAFETY: `first..first+k` is disjoint across sink calls and aligned to `2^lvl`, so
                // `levels[idx-1][2*dst..2*(dst+w)]` was just written by this call and `levels[idx][dst..dst+w]` is ours alone.
                let (prev, out) = unsafe {
                    (
                        std::slice::from_raw_parts(self.ptrs[idx - 1].add(2 * dst).cast_const(), 2 * w),
                        self.ptrs[idx].slice(dst, w),
                    )
                };
                ask_nodes_here(o, out, prev, self.truncated, lvl - 1);
                reached = lvl;
            }
        }
        self.min_done.fetch_min(reached, std::sync::atomic::Ordering::Relaxed);
    }

    fn sink_with(&self, o: &dyn Oracle, first: usize, k: usize, hash_leaves: impl FnOnce(&mut [Digest])) {
        let skip = self.skip;
        if skip == 0 {
            // SAFETY: the NTT hands every row index `first..first+k` to the sink exactly once.
            let out0 = unsafe { self.ptrs[0].slice(first, k) };
            hash_leaves(out0);
        } else {
            let step = 1usize << skip;
            assert!(
                k >= step && ((first | k) & (step - 1)) == 0,
                "pruned InlineMerkle(skip={skip}) requires k={k} >= {step} and aligned first={first}"
            );
            INLINE_SCRATCH.with(|cell| {
                let (ref mut buf_a, ref mut buf_b) = *cell.borrow_mut();
                if buf_a.len() < k {
                    buf_a.resize(k, [0u8; 32]);
                }
                if skip > 1 && buf_b.len() < (k >> 1) {
                    buf_b.resize(k >> 1, [0u8; 32]);
                }
                hash_leaves(&mut buf_a[..k]);
                let mut cur_w = k;
                let mut a_is_cur = true;
                for lvl in 1..skip {
                    let next_w = cur_w >> 1;
                    if a_is_cur {
                        ask_nodes_here(o, &mut buf_b[..next_w], &buf_a[..cur_w], self.truncated, lvl - 1);
                    } else {
                        ask_nodes_here(o, &mut buf_a[..next_w], &buf_b[..cur_w], self.truncated, lvl - 1);
                    }
                    cur_w = next_w;
                    a_is_cur = !a_is_cur;
                }
                let out_skip = unsafe { self.ptrs[0].slice(first >> skip, k >> skip) };
                let prev_slice = if a_is_cur { &buf_a[..cur_w] } else { &buf_b[..cur_w] };
                ask_nodes_here(o, out_skip, prev_slice, self.truncated, skip - 1);
            });
        }
        self.finish_inline_above(o, first, k);
    }

    pub fn finish(self, o: &dyn Oracle) -> Tree6 {
        let done = self.min_done.into_inner();
        Tree6::from_pruned_levels(o, self.ht, self.lv, self.levels, self.skip, done, self.truncated)
    }
}

/// Exact byte length emitted by [`Tree6::open_compact`] (`CompactBCodec.openCompressed`) for `positions` (29-byte siblings).
pub fn compact_batch_bytes(positions: &[usize], path: usize, leaf_bytes: usize) -> usize {
    // At depth 'path' the opening is a forest under the cap. Sorted adjacent
    // leaves share their entire upper path above their highest differing bit.
    fn count(sorted: &mut [usize], path: usize, leaf_bytes: usize) -> usize {
        if sorted.is_empty() {
            return 0;
        }
        sorted.sort_unstable();
        let mut leaves = 1;
        let mut roots = 1;
        let mut edges = path;
        for pair in sorted.windows(2) {
            let difference = pair[0] ^ pair[1];
            if difference == 0 {
                continue;
            }
            leaves += 1;
            let suffix = (usize::BITS - difference.leading_zeros()) as usize;
            edges += suffix.min(path);
            if suffix > path {
                roots += 1;
            }
        }
        // A forest with U leaves and R roots has U-R binary branch points.
        // Each contributes two occupied edges. Every remaining edge needs a sibling.
        let siblings = edges - 2 * (leaves - roots);
        leaves * leaf_bytes + (LABEL_BITS * siblings).div_ceil(8)
    }

    const STACK_CAPACITY: usize = 256;
    if positions.len() <= STACK_CAPACITY {
        let mut storage = [0; STACK_CAPACITY];
        let sorted = &mut storage[..positions.len()];
        sorted.copy_from_slice(positions);
        count(sorted, path, leaf_bytes)
    } else {
        count(&mut positions.to_vec(), path, leaf_bytes)
    }
}

#[cfg(test)]
mod trie_size_tests {
    use super::{compact_batch_bytes, LABEL_BITS};
    use std::collections::BTreeSet;

    #[test]
    fn adjacent_suffix_count_matches_levelwise_openings() {
        let mut state = 71_u64;
        for length in [0, 1, 2, 17, 24, 30, 255, 256, 257, 513] {
            let positions: Vec<usize> = (0..length).map(|i| {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                if i % 5 == 0 { 7 } else { (state >> 41) as usize }
            }).collect();
            for height in [0_usize, 1, 8, 21, 22, 24] {
                let mut live: BTreeSet<usize> = positions.iter().copied().collect();
                let leaves = live.len();
                let mut siblings = 0;
                for _ in 0..height {
                    siblings += live.iter().filter(|&&x| !live.contains(&(x ^ 1))).count();
                    live = live.iter().map(|&x| x >> 1).collect();
                }
                let want = leaves * 232 + (siblings * LABEL_BITS).div_ceil(8);
                assert_eq!(compact_batch_bytes(&positions, height, 232), want);
            }
        }
    }
}

/// The node query at a path step: `d ‖ s` if the bit is 0, `s ‖ d` if it is 1.
pub fn node_query(d: &Digest, s: &Digest, bit: bool) -> [u8; 64] {
    let mut q = [0u8; 64];
    let (l, r) = if bit { (s, d) } else { (d, s) };
    q[..32].copy_from_slice(l);
    q[32..].copy_from_slice(r);
    q
}

/// Truncated node query at a path step (`Lvm.FST.pathQuery`): `trim(d) ‖ trim(s)` if bit is 0, `trim(s) ‖ trim(d)` if 1.
/// H (bip224, `Lvm.Bip.pathQueryBip`): then the tag of `level` (the children's height): `0x01` (65 B) on even,
/// `0x02 0x02` (66 B) on odd levels.
pub fn node_query_trimmed(d: &Digest, s: &Digest, bit: bool, level: usize) -> Vec<u8> {
    let mut q = node_query(d, s, bit);
    let (l, r) = q.split_at_mut(32);
    trim_digest(l.try_into().expect("left child"));
    trim_digest(r.try_into().expect("right child"));
    let mut v = Vec::with_capacity(66);
    v.extend_from_slice(&q);
    v.extend_from_slice(keccak256::node_tag(level));
    v
}

/// V's side of an opening, asking the oracle (for callers that hold only the leaf and the siblings, e.g. leanVM's
/// `MerklePath`s): the queries in V's order with their answers, and the cap entry index `p >> (ht − lv)`. The last
/// answer is what V compares with that cap entry.
pub fn opening_trace_asked(o: &dyn Oracle, p: usize, leaf: &[u8], siblings: &[Digest], tr: &mut Trace) -> usize {
    let mut d = oracle::ask(o, leaf);
    tr.push((leaf.to_vec(), d));
    for (t, s) in siblings.iter().enumerate() {
        let q = node_query(&d, s, (p >> t) & 1 == 1);
        d = oracle::ask(o, &q);
        tr.push((q.to_vec(), d));
    }
    p >> siblings.len()
}

/// Write the `out.len()` positions of a level into `out` without heap allocation.
pub fn positions_into(draws: &[E], ht: u32, out: &mut [usize]) {
    let per = 128 / ht as usize;
    let t = out.len();
    assert!(draws.len() * per >= t, "enough draws for the positions");
    let mask = (1u128 << ht) - 1;
    let mut k = 0usize;
    for &[c0, c1] in draws {
        let mut n = c0 as u128 | (c1 as u128) << 64;
        for _ in 0..per {
            if k == t {
                return;
            }
            out[k] = (n & mask) as usize;
            n >>= ht;
            k += 1;
        }
    }
}

/// The positions of a level: the first `t` of `(N >> (j·ht)) mod 2^ht`, `j < ⌊128/ht⌋`, over the draws in order.
pub fn positions(draws: &[E], ht: u32, t: usize) -> Vec<usize> {
    let mut out = vec![0usize; t];
    positions_into(draws, ht, &mut out);
    out
}

#[cfg(test)]
mod window_tests {
    use super::*;

    fn ref_tree(key: &Digest, mut cur: Vec<Digest>, trim: bool) -> Vec<Digest> {
        let mut next = Vec::new();
        let mut level = 0;
        while cur.len() > keccak256::LANES {
            next.resize(cur.len() / 2, [0u8; 32]);
            if trim {
                // the one-query scalar form (`Local::ask` of `node_query_trimmed`), not the kernel under test
                let o = crate::oracle::Local::keyed(key);
                for (i, n) in next.iter_mut().enumerate() {
                    *n = o.ask(&node_query_trimmed(&cur[2 * i], &cur[2 * i + 1], false, level));
                }
            } else {
                keccak256::hash_many_keyed(key, cur.as_flattened(), 64, 0, 64, &mut next);
            }
            core::mem::swap(&mut cur, &mut next);
            level += 1;
        }
        cur
    }

    #[test]
    fn windows_match_reference() {
        if keccak256::LANES < 2 {
            return;
        }
        let key = [0x3Cu8; 32];
        for depth in [5usize, 6, 7] {
            let n = keccak256::LANES << depth;
            let mut d48 = vec![0u8; n * 384];
            for (i, b) in d48.iter_mut().enumerate() {
                *b = (i.wrapping_mul(37) ^ (i >> 5)) as u8;
            }
            let mut leaves = vec![[0u8; 32]; n];
            keccak256::hash_many_keyed(&key, &d48, 384, 16, 368, &mut leaves);
            let want = ref_tree(&key, leaves, false);
            let mut got = vec![[0u8; 32]; keccak256::LANES];
            assert!(keccak256::hash_windows(&key, keccak256::WindowRows::Aligned46, &d48, depth, false, &mut got));
            assert_eq!(got, want, "Aligned46 depth={depth}");

            let d32 = d48[..n * 256].to_vec();
            for trim in [false, true] {
                let mut leaves = vec![[0u8; 32]; n];
                keccak256::hash_many_keyed(&key, &d32, 256, 32, 224, &mut leaves);
                let want = ref_tree(&key, leaves, trim);
                let mut got = vec![[0u8; 32]; keccak256::LANES];
                // H (bip224): the raw-leaf windows decline truncated trees (their leaves are tagged)
                let served = !(trim && crate::params::B_BIP224);
                assert_eq!(keccak256::hash_windows(&key, keccak256::WindowRows::Aligned28, &d32, depth, trim, &mut got), served);
                if served {
                    assert_eq!(got, want, "Aligned28 depth={depth} trim={trim}");
                }

                let mut leaves = vec![[0u8; 32]; n];
                keccak256::hash_many_keyed(&key, &d32, 256, 0, 256, &mut leaves);
                let want = ref_tree(&key, leaves, trim);
                let mut got = vec![[0u8; 32]; keccak256::LANES];
                assert_eq!(keccak256::hash_windows(&key, keccak256::WindowRows::Full32, &d32, depth, trim, &mut got), served);
                if served {
                    assert_eq!(got, want, "Full32 depth={depth} trim={trim}");
                }
            }

            let rows32: Vec<u64> = (0..n * 32).map(|i| (i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)).collect();
            let o = crate::oracle::Local::keyed(&key);
            let mut leaves = vec![[0u8; 32]; n];
            keccak256::hash_distinct32_237(&key, &rows32, &mut leaves);
            for i in 0..n {
                let s = &rows32[i * 32..][..32];
                let mut d = [0u64; 46];
                d[4..19].copy_from_slice(&s[..15]);
                d[19] = 0x3333;
                d[20..23].copy_from_slice(&s[15..18]);
                d[23..26].fill(0x2222);
                d[26..31].copy_from_slice(&s[18..23]);
                d[31..34].fill(0x1111);
                d[34..39].copy_from_slice(&s[23..28]);
                d[39..42].fill(0x1111);
                d[42..46].copy_from_slice(&s[28..32]);
                let mut row368 = [0u8; 368];
                for (w, &x) in d.iter().enumerate() {
                    row368[8 * w..8 * w + 8].copy_from_slice(&x.to_le_bytes());
                }
                let q237 = leaf_query(&row368);
                assert_eq!(q237, keccak256::distinct_query_237(s), "leaf_query == distinct_query_237 at {i}");
                assert_eq!(leaves[i], o.ask(&q237), "hash_distinct32_237 == scalar at {i}");
            }
            let want = ref_tree(&key, leaves, true);
            let mut got = vec![[0u8; 32]; keccak256::LANES];
            assert!(keccak256::hash_windows_distinct32(&key, &rows32, depth, true, &mut got));
            assert_eq!(got, want, "Distinct32 depth={depth}");
        }
    }

    /// H (bip224): every tier's kernels (run this test in a v2, a v4p and a v4 build) against the one-query scalar
    /// form, and the layout lane 34 certifies (results/r3-bip-terminal-lean/WIRE.md): 65/66-byte node queries, level 0
    /// the leaves' parent, bytes 24..27 of both children zero, `row ‖ 0x00` raw leaves, 28-byte labels.
    #[test]
    fn bip224_kernels_match_scalar() {
        if !crate::params::B_BIP224 {
            return;
        }
        let key = [0xA5u8; 32];
        let o = crate::oracle::Local::keyed(&key);
        let digest = |i: usize| -> Digest { core::array::from_fn(|j| (i * 131 + j * 7 + 0xF0) as u8) };
        for level in 0..4 {
            let (d, s) = (digest(2 * level), digest(2 * level + 1));
            for bit in [false, true] {
                let q = node_query_trimmed(&d, &s, bit, level);
                assert_eq!(q.len(), if level % 2 == 0 { 65 } else { 66 });
                assert_eq!(&q[64..], if level % 2 == 0 { &[1u8][..] } else { &[2u8, 2][..] });
                let (l, r) = if bit { (&s, &d) } else { (&d, &s) };
                for (half, c) in [(0usize, l), (32, r)] {
                    assert_eq!(&q[half..half + 24], &c[..24]);
                    assert_eq!(&q[half + 24..half + 28], &[0u8; 4]);
                    assert_eq!(&q[half + 28..half + 32], &c[28..]);
                }
            }
        }
        // the multi-way pair kernel (full groups and a tail) at both parities
        for n in [1usize, 7, 8, 9, 23, 64] {
            let prev: Vec<Digest> = (0..2 * n).map(digest).collect();
            for level in 0..3 {
                let mut got = vec![[0u8; 32]; n];
                keccak256::hash_pairs_keyed_trimmed(&key, &prev, &mut got, level);
                let mut via = vec![[0u8; 32]; n];
                o.ask_pairs_trimmed_here(&mut via, &prev, level);
                for i in 0..n {
                    let want = o.ask(&node_query_trimmed(&prev[2 * i], &prev[2 * i + 1], false, level));
                    assert_eq!(got[i], want, "pair kernel n={n} level={level} i={i}");
                    assert_eq!(via[i], want, "Local::ask_pairs_trimmed_here n={n} level={level} i={i}");
                }
            }
        }
        // tagged raw leaves (L1 256 B, L2 512 B; strided as the codewords are) through `Local` and the kernels
        for (len, stride, off) in [(256usize, 256usize, 0usize), (512, 512, 0), (256, 384, 16), (224, 256, 32)] {
            for n in [1usize, 8, 13] {
                let data: Vec<u8> = (0..n * stride + off + len).map(|i| (i.wrapping_mul(29) ^ (i >> 7)) as u8).collect();
                let mut got = vec![[0u8; 32]; n];
                o.ask_rows_tag0_here(&mut got, &data, stride, off, len);
                let mut raw = vec![[0u8; 32]; n];
                keccak256::hash_many_keyed_tag0(&key, &data, stride, off, len, &mut raw);
                for i in 0..n {
                    let row = &data[i * stride + off..][..len];
                    let want = o.ask(&raw_leaf_query(row, true));
                    assert_eq!(raw_leaf_query(row, true).len(), len + 1);
                    assert_eq!(got[i], want, "tagged leaf len={len} n={n} i={i}");
                    assert_eq!(raw[i], want, "hash_many_keyed_tag0 len={len} n={n} i={i}");
                }
            }
        }
        // a pruned truncated tree with tagged leaves and inline levels against a scalar climb
        let (ht, k) = (10u32, 1usize << 10);
        let rows: Vec<u8> = (0..k * 256).map(|i| (i.wrapping_mul(113) >> 3) as u8).collect();
        for skip in [0usize, 5, 6] {
            let m = InlineMerkle::new_pruned(ht, 0, true, skip);
            m.sink_rows(&o, 0, &rows, 256, 0, 256, k);
            let t = m.finish(&o);
            let mut cur: Vec<Digest> = (0..k).map(|p| o.ask(&raw_leaf_query(&rows[256 * p..][..256], true))).collect();
            for level in 0..ht as usize {
                cur = (0..cur.len() / 2).map(|j| o.ask(&node_query_trimmed(&cur[2 * j], &cur[2 * j + 1], false, level))).collect();
            }
            assert_eq!(t.cap(), &cur[..], "truncated tree skip={skip}");
        }
        // the label: 28 bytes, digest bytes 0..24 then 28..32
        let d = digest(5);
        let mut w = Vec::new();
        pack28(&d, &mut w);
        assert_eq!(w.len(), 28);
        assert_eq!(&w[..24], &d[..24]);
        assert_eq!(&w[24..], &d[28..]);
        assert_eq!(LABEL_BITS, 224);
    }
}
