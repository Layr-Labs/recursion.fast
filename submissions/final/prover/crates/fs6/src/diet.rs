//! L9 DIET (`notes/l9-proto.md` §3): shape B's CompactB front on a diet. Wire only: the logical front (`HDR ‖ BODY`
//! without the openings), the Fiat–Shamir transcript and the trace are unchanged; [`pack`] drops and packs, [`unpack`]
//! re-inserts. Three parts, each a static property of the 8-byte words of the logical front ([`layout`]):
//!
//! - **H0**: `HDR`'s constant words are not sent: the magic (word 0, [`MAGIC_B`]), `b` (word 1, always 1: shape B is a
//!   node proof), `n` (word 2, `2^17`) and `vk` (words 11–14, `V`'s own argument). [`unpack`] writes them back.
//! - **D**: ten derived `E` scalars are not sent ([`derived_words`]). Each one is pinned by a check that is linear in
//!   it with a coefficient the verifier knows before the next draw, so the verifier solves the check for it and
//!   absorbs the solved value (`refv` `VChain::settle`). [`unpack`] writes zeros there; the verifier's walk overwrites
//!   them before they are absorbed.
//! - **Nonce packing**: every nonce word is sent as a little-endian bit field of [`nonce_bits`] bits; the fields of all
//!   nonces, in front order, form one bit stream after the data words, zero-padded to a byte (nonzero padding rejects).
//!
//! Wire front = the kept data words in front order ‖ the nonce stream. Its length is [`wire_len`].

use crate::Digest;
use crate::params::PB;
use crate::schedule::{FrontNonce, Item, MAGIC_B, fixed_parts_b, front_words_b};

/// One 8-byte word of the logical front.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Word {
    /// Sent as is (8 bytes).
    Data,
    /// H0: a header constant, not sent.
    Const,
    /// D: a word of a derived `E` scalar, not sent.
    Derived,
    /// A nonce word, sent as a field of this many bits in the nonce stream.
    Nonce(usize),
}

/// H0: the header words not sent: magic, `b`, `n`, `vk` (bytes 0..24 and 88..120 of `HDR`).
pub const HDR_CONST_WORDS: [usize; 7] = [0, 1, 2, 11, 12, 13, 14];

/// D: the input slice of §6.3's input opening that is derived (the check `Σ_z row_z·slice_z = value`).
pub const SLICE_DERIVED: usize = 0;

/// The derived scalars of shape B's schedule.
pub const DERIVED: usize = 10;

/// A nonce's field width. A one-shot grind's nonce is the least passing one: it is `≥ 2^(g+5)` with probability
/// `(1 − 2^-g)^(2^(g+5)) < e^-32` (the same margin `l8` gives `G(3)`'s one byte). A query grind's nonce is the
/// prover's adaptive search's (at most `max_tries ≤ 2^20` passing nonces, `r3core::open6::compact_level_budget`): `g +
/// 22` bits hold `2^22` expected passes.
pub fn nonce_bits(n: &FrontNonce) -> usize {
    n.g as usize + if n.query { 22 } else { 5 }
}

/// D: the logical word index of every derived scalar (its first word), in front order:
/// - §6.3's core: each layer's `t₀` (`at_local·(t₀ + (1 + t₁)·t₂) = value`: the 12th `E(3)` of each layer, element
///   0); `c_out` (`w₀·c_out = value`: the core's second `E(1)`); input slice [`SLICE_DERIVED`] of the `E(64)`;
/// - §6.3's link: `in` (`fin = shift·Y + eq·(in + M + sel·X)`: the `E(4)`, element 1);
/// - §6.4a: `abc₂` (`fin = abc₀·abc₁ + abc₂`: the `E(3)`, element 2); `h₁(0) = accIn.y` and `h₂(0) = y_AB` (element 0
///   of the two `E(φ+1)`); `h₂`'s top coefficient (`f·Σ h₂ = own`: element `φ` of the second).
pub fn derived_words() -> Vec<usize> {
    let sh = &PB;
    let phi = sh.phi_vars + 1;
    let mut out = Vec::new();
    let mut w = sh.hdr_len() / 8;
    for (name, items) in fixed_parts_b(sh) {
        let (mut e1, mut e3, mut ephi) = (0, 0, 0);
        for it in &items {
            let n_words = match *it {
                Item::E(n) => 2 * n,
                Item::K(n) => n,
                Item::Cap(i) => sh.levels[i].cap_bytes() / 8,
                Item::G(_) => 1,
                Item::D(_) | Item::B | Item::Open(_) => 0,
            };
            let mut take = |k: usize| out.push(w + 2 * k);
            match (name.as_str(), *it) {
                ("6.3core", Item::E(3)) => {
                    if e3 % 12 == 11 {
                        take(0);
                    }
                    e3 += 1;
                }
                ("6.3core", Item::E(1)) => {
                    if e1 == 1 {
                        take(0);
                    }
                    e1 += 1;
                }
                ("6.3core", Item::E(64)) => take(SLICE_DERIVED),
                ("6.3link", Item::E(4)) => take(1),
                ("6.4ty", Item::E(3)) => take(2),
                ("6.4ty", Item::E(n)) if n == phi => {
                    take(0);
                    if ephi == 1 {
                        take(phi - 1);
                    }
                    ephi += 1;
                }
                _ => {}
            }
            w += n_words;
        }
        if name == "6.3core" {
            assert_eq!((e1, e3), (2, 3 * 12), "§6.3's core: two E(1), three layers of 11 R(3, 2) and t");
        }
    }
    assert_eq!(out.len(), DERIVED);
    out
}

/// Every word of the logical front, classified.
pub fn layout() -> Vec<Word> {
    let mut v: Vec<Word> = front_words_b(&PB).iter().map(|x| x.as_ref().map_or(Word::Data, |n| Word::Nonce(nonce_bits(n)))).collect();
    for k in HDR_CONST_WORDS {
        assert_eq!(v[k], Word::Data);
        v[k] = Word::Const;
    }
    for k in derived_words() {
        for j in [k, k + 1] {
            assert_eq!(v[j], Word::Data, "a derived scalar is a data word");
            v[j] = Word::Derived;
        }
    }
    v
}

/// The wire front's length: 8 bytes per kept data word, then the nonce stream rounded up to a byte.
pub fn wire_len() -> usize {
    let l = layout();
    let data = l.iter().filter(|w| **w == Word::Data).count();
    let bits: usize = l.iter().map(|w| if let Word::Nonce(b) = w { *b } else { 0 }).sum();
    8 * data + bits.div_ceil(8)
}

/// The header constants' words (`vk` given).
fn const_word(k: usize, vk: &Digest) -> [u8; 8] {
    match k {
        0 => MAGIC_B,
        1 => 1u64.to_le_bytes(),
        2 => (1u64 << PB.log_blocks).to_le_bytes(),
        11..=14 => vk[8 * (k - 11)..8 * (k - 10)].try_into().unwrap(),
        _ => unreachable!("not a header constant"),
    }
}

/// The logical front (`PB_COMPACT_FRONT` bytes) to the wire front ([`wire_len`] bytes). Asserts the header's magic,
/// `b` and `n` are the constants and every nonce fits its field.
pub fn pack(front: &[u8]) -> Vec<u8> {
    let l = layout();
    assert_eq!(front.len(), 8 * l.len());
    let mut out = Vec::with_capacity(wire_len());
    let (mut acc, mut nbits, mut stream) = (0u128, 0usize, Vec::new());
    for (k, w) in l.iter().enumerate() {
        let word = &front[8 * k..8 * k + 8];
        match *w {
            Word::Data => out.extend_from_slice(word),
            Word::Const => {
                if k < 3 {
                    assert_eq!(word, const_word(k, &[0; 32]), "HDR word {k} is shape B's constant");
                }
            }
            Word::Derived => {}
            Word::Nonce(b) => {
                let v = u64::from_le_bytes(word.try_into().unwrap());
                assert!(b >= 64 || v >> b == 0, "DIET nonce overflow at logical word {k}: {v:#x} in {b} bits");
                acc |= (v as u128) << nbits;
                nbits += b;
                while nbits >= 8 {
                    stream.push(acc as u8);
                    acc >>= 8;
                    nbits -= 8;
                }
            }
        }
    }
    if nbits > 0 {
        stream.push(acc as u8);
    }
    out.extend_from_slice(&stream);
    assert_eq!(out.len(), wire_len());
    out
}

/// The wire front back to the logical front: header constants written (with `vk`), derived scalars zero (the
/// verifier's walk solves them), nonces zero-extended. `None` if the length is wrong or the stream's padding bits
/// are not zero.
pub fn unpack(wire: &[u8], vk: &Digest) -> Option<Vec<u8>> {
    let l = layout();
    if wire.len() != wire_len() {
        return None;
    }
    let data = 8 * l.iter().filter(|w| **w == Word::Data).count();
    let (mut d, stream) = (&wire[..data], &wire[data..]);
    let mut out = Vec::with_capacity(8 * l.len());
    let mut bit = 0usize;
    for (k, w) in l.iter().enumerate() {
        match *w {
            Word::Data => {
                out.extend_from_slice(&d[..8]);
                d = &d[8..];
            }
            Word::Const => out.extend_from_slice(&const_word(k, vk)),
            Word::Derived => out.extend_from_slice(&[0; 8]),
            Word::Nonce(b) => {
                let mut v = 0u64;
                for j in 0..b {
                    let at = bit + j;
                    v |= u64::from(stream[at / 8] >> (at % 8) & 1) << j;
                }
                bit += b;
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
    }
    // the stream's padding: zero bits after the last field
    if (bit..8 * stream.len()).any(|at| stream[at / 8] >> (at % 8) & 1 == 1) {
        return None;
    }
    Some(out)
}

/// D: the derived scalars' offsets in `BODY` (the logical front after `HDR`), for the verifier's walk.
pub fn derived_body_offsets() -> Vec<usize> {
    derived_words().into_iter().map(|k| 8 * k - PB.hdr_len()).collect()
}
