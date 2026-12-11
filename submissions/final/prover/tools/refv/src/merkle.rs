//! FORMAT6 §5: positions, and V's side of an opening against a cap (no root, no deduplication).

use crate::chain::VChain;
use crate::shape::Level;
use crate::{Digest, E, Reject, Res, fs_e, require};

/// The level's positions: `G(g_q)`, `D(d − 1)`, each draw `N = c₀ + 2^64·c₁` giving `(N >> (j·ht)) mod 2^ht` for
/// `j < ⌊128/ht⌋`, the first `t` kept (`fs6::merkle::positions`).
pub fn positions(ch: &mut VChain, l: &Level) -> Res<Vec<usize>> {
    let draws: Vec<fs6::E> = ch.group(l.grind_query, l.position_draws())?.into_iter().map(fs_e).collect();
    Ok(fs6::merkle::positions(&draws, l.ht, l.queries))
}

/// The opening of position `p` (`BODY`: the leaf bytes, then `ht − lv` siblings, lowest first): V asks the leaf
/// query, then `d ‖ s` or `s ‖ d` by bit `t` of `p`, and compares the last answer with cap entry `p >> (ht − lv)`.
/// Returns the leaf bytes.
pub fn open<'a>(ch: &mut VChain<'a>, level: usize, l: &Level, cap: &[Digest], p: usize) -> Res<&'a [u8]> {
    let leaf = ch.read_plain(l.leaf_bytes)?;
    let mut d = ch.ask_plain(leaf)?;
    for t in 0..l.path() {
        let s: Digest = ch.read_plain(32)?.try_into().unwrap();
        d = ch.ask_plain(&fs6::merkle::node_query(&d, &s, (p >> t) & 1 == 1))?;
    }
    require(d == cap[p >> l.path()], Reject::MerkleCap(level))?;
    Ok(leaf)
}

/// A level-0 leaf (slot 45 first, slot 0 last) as the fold's lanes: lane `s` = slot `s`, then zero lanes up to 64
/// (season 1's `padRow` reversed, as `L:whir.rs:262` reverses level 0's leaf image).
pub fn lanes0(leaf: &[u8], lanes: usize) -> Vec<E> {
    lanes0_of(leaf, lanes, 64)
}

/// H6: [`lanes0`] for a row of `width` lanes (64 at P17; 32 at shape B: level 0 folds 5 slot variables).
pub fn lanes0_of(leaf: &[u8], lanes: usize, width: usize) -> Vec<E> {
    let w: Vec<u64> = leaf.chunks_exact(8).map(fs6::codec::le64).collect();
    assert_eq!(w.len(), lanes);
    (0..width).map(|s| if s < lanes { E::new(w[lanes - 1 - s], 0) } else { E::new(0, 0) }).collect()
}

/// A level-`i ≥ 1` leaf: lane `u` = the `E` value at bytes `16u` (`L:whir.rs:85`, `ext_row`).
pub fn lanes_e(leaf: &[u8]) -> Vec<E> {
    leaf.chunks_exact(16).map(|x| crate::e_of(fs6::codec::get_e(x))).collect()
}

/// CompactB's `OPEN(i)` (`CompactBCodec.openCompressed`, `fs6::merkle::Tree6::open_compact`), in this entry's
/// truncated form (L6 port of 6fb4cd8e's wire format): from the payload, the distinct leaves in first-drawn order, each
/// without its `zeros` leading zero bytes and its `tail` recoverable trailing bytes (`recover(p, wire)` appends them),
/// then level by level the siblings not derivable from the batch as 228-bit labels (bytes `0..24`, the high nibble of
/// byte 27, bytes `28..32`; the low 28 bits of word 3 are zero in every node query), one bit stream a batch. V asks one leaf query per drawn position (repeats included), then level-major the
/// trimmed node query `trim(d) ‖ trim(s)` of every position, and compares each position's last answer, untrimmed,
/// with its cap entry. Returns the full leaf of every drawn position.
#[allow(clippy::too_many_arguments)]
pub fn open_compact(
    ch: &mut VChain<'_>,
    level: usize,
    l: &Level,
    cap: &[Digest],
    pos: &[usize],
    zeros: usize,
    tail: usize,
    recover: Option<&dyn Fn(usize, &mut Vec<u8>) -> Res<()>>,
) -> Res<Vec<Vec<u8>>> {
    use std::collections::HashMap;
    let mut rows: HashMap<usize, Vec<u8>> = HashMap::with_capacity(pos.len());
    for &p in pos {
        if !rows.contains_key(&p) {
            let wire = ch.read_payload(l.leaf_bytes - zeros - tail)?;
            let mut leaf = vec![0u8; zeros];
            leaf.extend_from_slice(wire);
            if tail > 0 {
                (recover.expect("a recovery for the omitted tail"))(p, &mut leaf)?;
            }
            assert_eq!(leaf.len(), l.leaf_bytes);
            rows.insert(p, leaf);
        }
    }
    // the digest of node `k` at the current height (full answers; trimmed in the next node query)
    let mut node: HashMap<usize, Digest> = HashMap::with_capacity(2 * pos.len());
    for &p in pos {
        let d = ch.ask_plain(&rows[&p])?;
        node.insert(p, d);
    }
    // the siblings of one batch are one bit stream (the last byte zero-filled)
    let mut bits = 0usize;
    for lvl in 0..l.path() {
        for &p in pos {
            let sib = (p >> lvl) ^ 1;
            if !node.contains_key(&sib) {
                // a 228-bit label at the batch's bit cursor: bytes 0..24, the high nibble of byte 27, bytes 28..32
                let rest = ch.payload_rest();
                require(8 * rest.len() >= bits + 228, Reject::BodyShort(ch.part()))?;
                let byte_at = |b: usize| -> u8 {
                    let (i, sh) = (b / 8, b % 8);
                    if sh == 0 { rest[i] } else { (rest[i] >> sh) | (rest.get(i + 1).copied().unwrap_or(0) << (8 - sh)) }
                };
                let mut s: Digest = [0; 32];
                for (j, x) in s[..24].iter_mut().enumerate() {
                    *x = byte_at(bits + 8 * j);
                }
                s[27] = byte_at(bits + 192) << 4;
                for (j, x) in s[28..].iter_mut().enumerate() {
                    *x = byte_at(bits + 196 + 8 * j);
                }
                bits += 228;
                node.insert(sib, s);
            }
        }
        let mut up: HashMap<usize, Digest> = HashMap::with_capacity(pos.len());
        for &p in pos {
            let k = p >> lvl;
            let q = fs6::merkle::node_query_trimmed(&node[&k], &node[&(k ^ 1)], k & 1 == 1);
            let a = ch.ask_plain(&q)?;
            up.insert(k >> 1, a);
        }
        node = up;
    }
    ch.read_payload(bits.div_ceil(8))?;
    for &p in pos {
        require(node[&(p >> l.path())] == cap[p >> l.path()], Reject::MerkleCap(level))?;
    }
    Ok(pos.iter().map(|p| rows[p].clone()).collect())
}
