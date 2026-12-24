//! FORMAT6 §5: positions, and V's side of an opening against a cap (no root, no deduplication).

use crate::chain::VChain;
use crate::shape::Level;
use crate::{Digest, E, Reject, Res, fs_e, require};

/// The level's positions: `G(g_q)`, `D(d − 1)`, each draw `N = c₀ + 2^64·c₁` giving `(N >> (j·ht)) mod 2^ht` for
/// `j < ⌊128/ht⌋`, the first `t` kept (`fs6::merkle::positions`).
/// L11a B_FRAC: `t`, the group's fractional threshold (`None`: `2^(64 − g_q)`).
pub fn positions(ch: &mut VChain, l: &Level, t: Option<u64>) -> Res<Vec<usize>> {
    let draws: Vec<fs6::E> = ch.group_t(l.grind_query, t, l.position_draws())?.into_iter().map(fs_e).collect();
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
/// without its `zeros` recoverable bytes and its `tail` recoverable trailing bytes (`recover(p, wire)` appends them),
/// then level by level the siblings not derivable from the batch as 29 bytes (`0..24 ‖ 27..32`; bytes `24..27` are
/// zero in every node query; L8 (a): as 228-bit labels, `VChain::read_label228`). V asks one leaf query per drawn position (repeats included), then level-major the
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
    let constants = if zeros == 24 && l.leaf_bytes == 400 { ch.read_payload(16)? } else { &[] };
    let mut rows: HashMap<usize, Vec<u8>> = HashMap::with_capacity(pos.len());
    for &p in pos {
        if !rows.contains_key(&p) {
            let wire = ch.read_payload(l.leaf_bytes - zeros - tail)?;
            let mut leaf = Vec::with_capacity(l.leaf_bytes);
            if zeros == fs6::params::PB_L0_OMIT && fs6::params::B_SWAP && l.leaf_bytes == 368 {
                // C34, C36: four zero lanes, ten fixed lanes from the position, 32 sent words
                leaf.resize(32, 0);
                let fixed = fs6::fixed::lanes(p);
                let mut words = wire.chunks_exact(8);
                for lane in (0..42).rev() {
                    match fs6::fixed::FIXED.iter().find(|entry| entry.0 == lane) {
                        Some(&(_, which)) => leaf.extend_from_slice(&fixed[which].to_le_bytes()),
                        None => leaf.extend_from_slice(words.next().unwrap()),
                    }
                }
            } else if !fs6::params::B_SWAP
                && fs6::params::PB_L0_OMIT > 0
                && zeros == 0
                && tail == fs6::params::PB_L0_OMIT
                && l.leaf_bytes == fs6::sub32_l0::L0_RAW_BYTES
            {
                leaf = fs6::sub32_l0::expand_l0_row(wire);
            } else if !constants.is_empty() {
                let at = |buf: &[u8], i: usize| crate::K(u64::from_le_bytes(buf[8*i..8*i+8].try_into().unwrap()));
                let sig = |i: usize, c: usize| (at(constants, c) + at(wire, i) + crate::K(p as u64) * at(wire, i+1)).0.to_le_bytes();
                leaf.extend_from_slice(&sig(7, 1));
                leaf.extend_from_slice(&wire[..136]);
                leaf.extend_from_slice(&sig(15, 0));
                leaf.extend_from_slice(&wire[136..144]);
                leaf.extend_from_slice(&[0; 8]);
                leaf.extend_from_slice(&wire[144..]);
            } else {
                leaf.resize(zeros, 0);
                leaf.extend_from_slice(wire);
            }
            if tail > 0 && !(l.leaf_bytes == fs6::sub32_l0::L0_RAW_BYTES && tail == fs6::params::PB_L0_OMIT && zeros == 0 && !fs6::params::B_SWAP) {
                (recover.expect("a recovery for the omitted tail"))(p, &mut leaf)?;
            }
            assert_eq!(leaf.len(), l.leaf_bytes);
            rows.insert(p, leaf);
        }
    }
    // the digest of node `k` at the current height (full answers; trimmed in the next node query)
    let mut node: HashMap<usize, Digest> = HashMap::with_capacity(2 * pos.len());
    for &p in pos {
        let d = if fs6::params::B_LABEL224 {
            let mut lq = rows[&p].clone();
            lq.push(0);
            ch.ask_plain(&lq)?
        } else {
            ch.ask_plain(&rows[&p])?
        };
        node.insert(p, d);
    }
    for lvl in 0..l.path() {
        for &p in pos {
            let sib = (p >> lvl) ^ 1;
            if !node.contains_key(&sib) {
                let s = if fs6::params::B_LABEL224 {
                    ch.read_label224()?
                } else if fs6::params::B_LABEL228 {
                    ch.read_label228()?
                } else {
                    let w = ch.read_payload(29)?;
                    let mut s: Digest = [0; 32];
                    s[..24].copy_from_slice(&w[..24]);
                    s[27..].copy_from_slice(&w[24..]);
                    s
                };
                node.insert(sib, s);
            }
        }
        let mut up: HashMap<usize, Digest> = HashMap::with_capacity(pos.len());
        for &p in pos {
            let k = p >> lvl;
            let a = if fs6::params::B_LABEL224 {
                let q = fs6::merkle::node_query_bip224(lvl, &node[&k], &node[&(k ^ 1)], k & 1 == 1);
                ch.ask_plain(&q)?
            } else {
                let q = fs6::merkle::node_query_trimmed(&node[&k], &node[&(k ^ 1)], k & 1 == 1);
                ch.ask_plain(&q)?
            };
            up.insert(k >> 1, a);
        }
        node = up;
    }
    for &p in pos {
        require(node[&(p >> l.path())] == cap[p >> l.path()], Reject::MerkleCap(level))?;
    }
    Ok(pos.iter().map(|p| rows[p].clone()).collect())
}
