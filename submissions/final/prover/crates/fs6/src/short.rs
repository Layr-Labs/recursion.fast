//! The short-nonce wire format of shape B's final proof (`CompactNCodec.lean`).
//!
//! Shape B's compact proof is `front ‖ payload` (`PB_COMPACT_FRONT + PB_COMPACT_PAYLOAD` bytes); its front carries
//! every grind nonce as an 8-byte word. Most grinds are a few bits, so the least nonce is tiny. The short format cuts
//! the nonce of a ground group `G(g)` with `g ≤ 18` to [`width`]`(g)` bytes and moves it out of the front:
//!
//! ```text
//! short proof = W ‖ NA ‖ payload
//!   W   the front's 8-byte words in order, without the short nonces' words
//!   NA  the short nonces, by decreasing width and then transcript order, little-endian, packed next-fit into
//!       8-byte words (a nonce never straddles a word; unused bytes are zero)
//! ```
//!
//! A level's position grind (the group before its opening) and any `G(g)` above 18 bits keep their 8-byte word in
//! place: the final step retries position nonces to fit the payload, so they are not the least ones. Nothing the
//! verifier hashes changes: it rebuilds the front (each short nonce zero-extended to its word) and runs the compact
//! verifier on it. A nonce above its width cannot be written; [`shrink`] returns it (`g ≤ 3` in one byte fails with
//! probability `(7/8)^256 < 2^-49` a nonce, every other class below `2^-90`).

use crate::params::{PB, PB_COMPACT_FRONT, Shape};
use crate::schedule::{Item, parts_of};

/// Bytes of a `G(g)` nonce in the short format; 8 means the word stays in place.
pub const fn width(g: u32) -> usize {
    if g <= 3 {
        1
    } else if g <= 10 {
        2
    } else if g <= 18 {
        3
    } else {
        8
    }
}

/// Every nonce of `sh`'s proof in transcript order: `(offset in the compact front, g, is a position grind)`. The
/// compact front is the proof without its openings, so the offset counts every byte but theirs.
pub fn nonces(sh: &Shape) -> Vec<(usize, u32, bool)> {
    let mut off = sh.hdr_len();
    let mut v = Vec::new();
    for (_, items) in parts_of(sh) {
        for (k, it) in items.iter().enumerate() {
            match *it {
                Item::E(n) => off += 16 * n,
                Item::K(n) => off += 8 * n,
                Item::Cap(i) => off += sh.levels[i].cap_bytes(),
                Item::G(g) => {
                    // a position grind: the next item that is not a further draw is the level's opening
                    let pos = matches!(items[k + 1..].iter().find(|x| !matches!(x, Item::D(_))), Some(Item::Open(_)));
                    v.push((off, g, pos));
                    off += 8;
                }
                Item::D(_) | Item::B | Item::Open(_) => {}
            }
        }
    }
    v
}

/// The short format's layout: the short nonces and the two lengths.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    /// `(offset in the compact front, width, byte offset in NA)` of every short nonce, in transcript order.
    pub shorts: Vec<(usize, usize, usize)>,
    /// `|W|`.
    pub w_len: usize,
    /// `|NA|`.
    pub na_len: usize,
}

impl Layout {
    /// The layout of a shape whose compact front has `front` bytes.
    pub fn of(sh: &Shape, front: usize) -> Layout {
        let mut shorts: Vec<(usize, usize, usize)> =
            nonces(sh).into_iter().filter(|&(_, g, pos)| !pos && width(g) < 8).map(|(o, g, _)| (o, width(g), 0)).collect();
        // NA: by decreasing width, then transcript order (a stable sort keeps it), next-fit into 8-byte words
        let mut order: Vec<usize> = (0..shorts.len()).collect();
        order.sort_by_key(|&k| std::cmp::Reverse(shorts[k].1));
        let mut cur = 0;
        for k in order {
            let w = shorts[k].1;
            if cur % 8 + w > 8 {
                cur += 8 - cur % 8;
            }
            shorts[k].2 = cur;
            cur += w;
        }
        Layout { w_len: front - 8 * shorts.len(), na_len: cur.div_ceil(8) * 8, shorts }
    }

    /// `|W| + |NA|`.
    pub fn short_front(&self) -> usize {
        self.w_len + self.na_len
    }
}

/// Shape B's layout.
pub fn layout_b() -> &'static Layout {
    static L: std::sync::OnceLock<Layout> = std::sync::OnceLock::new();
    L.get_or_init(|| Layout::of(&PB, PB_COMPACT_FRONT))
}

/// The short front of a compact front; `Err((front offset, nonce))` if a short nonce is above its width.
pub fn shrink_with(l: &Layout, front: &[u8]) -> Result<Vec<u8>, (usize, u64)> {
    assert_eq!(front.len(), l.w_len + 8 * l.shorts.len(), "a compact front");
    let mut out = Vec::with_capacity(l.short_front());
    let mut area = vec![0u8; l.na_len];
    let mut next = 0;
    for &(o, w, at) in &l.shorts {
        out.extend_from_slice(&front[next..o]);
        let v = u64::from_le_bytes(front[o..o + 8].try_into().unwrap());
        if v >> (8 * w) != 0 {
            return Err((o, v));
        }
        area[at..at + w].copy_from_slice(&front[o..o + w]);
        next = o + 8;
    }
    out.extend_from_slice(&front[next..]);
    debug_assert_eq!(out.len(), l.w_len);
    out.extend_from_slice(&area);
    Ok(out)
}

/// The compact front of a short front (what the verifier rebuilds).
pub fn expand_with(l: &Layout, short: &[u8]) -> Vec<u8> {
    assert_eq!(short.len(), l.short_front(), "a short front");
    let mut out = Vec::with_capacity(l.w_len + 8 * l.shorts.len());
    let mut src = 0;
    for &(o, w, at) in &l.shorts {
        let n = o - out.len();
        out.extend_from_slice(&short[src..src + n]);
        src += n;
        out.extend_from_slice(&short[l.w_len + at..l.w_len + at + w]);
        out.extend(std::iter::repeat_n(0u8, 8 - w));
    }
    out.extend_from_slice(&short[src..l.w_len]);
    out
}

/// Shape B: the short front of a compact front.
pub fn shrink(front: &[u8]) -> Result<Vec<u8>, (usize, u64)> {
    shrink_with(layout_b(), front)
}

/// Shape B: the compact front of a short front.
pub fn expand(short: &[u8]) -> Vec<u8> {
    expand_with(layout_b(), short)
}
