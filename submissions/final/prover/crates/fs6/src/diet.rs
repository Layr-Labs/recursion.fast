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

/// The derived scalars of shape B's schedule (8 under `B_ONEFOLD`, 10 with fold 2).
pub const DERIVED: usize = if crate::params::B_ONEFOLD { 8 } else { 10 };

/// A nonce's field width. A one-shot grind's nonce is the least passing one: it is `≥ 2^(g+5)` with probability
/// `(1 − 2^-g)^(2^(g+5)) < e^-32` (the same margin `l8` gives `G(3)`'s one byte). A query grind's nonce is the
/// prover's adaptive search's (at most `max_tries ≤ 2^20` passing nonces, `r3core::open6::compact_level_budget`): `g +
/// 22` bits hold `2^22` expected passes.
/// L11a B_OOD2: a two-sample OOD group has grind 0 and its nonce is the constant 0 (the prover never searches; `V` reads
/// the zero `unpack` writes): no bits (no other group has grind 0).
pub fn nonce_bits(n: &FrontNonce) -> usize {
    if n.g == 0 {
        return 0;
    }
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

/// Shape B uses a 14,732-byte terminal front. Byte 0 is 0x53, bytes 1..7 hold
/// 48 tail nonce bits and byte 7 is 0x03. Then come 1,820 full data words
/// and six 10-bit selectors, 1,251 main nonce bits and a zero pad bit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WireWord {
    /// Stored as an 8-byte aligned little-endian word in the data prefix (starting at byte 8).
    Data,
    /// Constant header word (`MAGIC_B`, `b=1`, `n=2^17`), reconstructed without being sent.
    Const(u64),
    /// Guaranteed zero (`L0 hi[4]`), not sent.
    Zero,
    /// Guaranteed copy of an earlier logical data word, not sent.
    Copy(usize),
    /// Nonce word, packed as a little-endian bit field of this width in the nonce bit stream.
    Nonce(usize),
}

/// Number of trailing nonce bits packed into physical header bytes `1..7` (the 8 tail `G(2)` nonces × 6 bits = 48 bits).
pub const WIRE_HDR_NONCE_BITS: usize = 48;

/// Each selector adds 32 to logical word 193+c. Zero is a no-op.
/// Targets 194..=1216 cannot affect the header or any Merkle cap.
pub const SELECTOR_BITS: usize = 60;
const SELECTOR_BIAS: usize = 193;

/// Only the last eleven G(1) descendants per run use two candidates.
/// Early G(2) nonces have a low five-bit field plus the shared selectors.
pub fn wire_nonce_bits(n: &FrontNonce) -> usize {
    if n.g == 0 {
        return 0;
    }
    if n.g == 1 {
        let run = match n.part.as_str() {
            "6.3caller" => 14,
            "6.3link" => 19,
            "6.4ty" => 21,
            _ => 0,
        };
        if n.idx < run {
            return if n.idx == 0 { 8 } else if n.idx + 11 >= run { 1 } else { 2 };
        }
    }
    if n.query {
        // `narrow`: the adaptive query nonce is the least nonce whose draw passes the level's fractional PoW and
        // whose positions fit the level's byte target. Each trial below `2^w` does both with probability at least
        // `p = min_fit · T / 2^64`, so a level misses its field with probability at most `(1 − p)^(2^w)`
        // (`tools/projected_risk.py`, exact integer occupancy counts): L0 29 bits 1.4e-21, L1 28 bits 4.1e-19,
        // L2 28 bits 1.4e-16, near the one-shot `g + 5` margin (e^-32 = 1.3e-14).
        if crate::params::B_NARROW {
            match n.part.as_str() {
                "6.6L0" => 29,
                "6.6L1" => 28,
                _ => 28,
            }
        } else {
            30
        }
    } else if crate::params::B_NARROW && n.part == "6.4ty" && n.g == 4 {
        // `narrow`: the typed G(4) (not 6.4a's first ground group)
        7
    } else if n.g == 2 && matches!(n.part.as_str(), "6.3core" | "6.4ty") {
        crate::params::NARROW_G2_BITS
    } else if crate::params::B_NARROW && n.part == "6.4mb" && n.g == 3 {
        // `narrow`: a Hotwire row nonce (6.4b's first ground group, the G(1) at index 0, is the re-roll point)
        6
    } else if crate::params::B_NARROW && n.part == "6.4ty" && n.g == 1 {
        // `narrow`: the two typed one-shot G(1) nonces after the run (6.4a's re-roll point is its first G(2))
        4
    } else {
        n.g as usize + 4
    }
}

/// Logical word classification for DIET-Wire v2.
pub fn wire_diet_layout() -> Vec<WireWord> {
    let sh = &PB;
    let phi = if crate::params::B_TOP3 { sh.phi_vars - 2 } else { sh.phi_vars + 1 };
    let acc_y = sh.hdr_len() / 8 - 2;
    let mut v: Vec<WireWord> = front_words_b(sh)
        .iter()
        .map(|x| x.as_ref().map_or(WireWord::Data, |n| WireWord::Nonce(wire_nonce_bits(n))))
        .collect();
    // Header constants: magic (word 0), b=1 (word 1), n=2^17 (word 2)
    assert_eq!((v[0], v[1], v[2]), (WireWord::Data, WireWord::Data, WireWord::Data));
    v[0] = WireWord::Const(u64::from_le_bytes(MAGIC_B));
    v[1] = WireWord::Const(1);
    v[2] = WireWord::Const(1u64 << sh.log_blocks);
    let mut w = sh.hdr_len() / 8;
    let (mut did_zc0, mut did_h1, mut did_l0hi) = (false, crate::params::B_NOFOLD, false);
    for (name, items) in fixed_parts_b(sh) {
        for it in &items {
            let n_words = match *it {
                Item::E(n) => 2 * n,
                Item::K(n) => n,
                Item::Cap(i) => sh.levels[i].cap_bytes() / 8,
                Item::G(_) => 1,
                Item::D(_) | Item::B | Item::Open(_) => 0,
            };
            match (name.as_str(), *it) {
                // §6.4a zerocheck round 0: in char 2 with every gate satisfied, c₂ = c₁ identically
                ("6.4ty", Item::E(2)) if !did_zc0 => {
                    assert_eq!((v[w], v[w + 1], v[w + 2], v[w + 3]), (WireWord::Data, WireWord::Data, WireWord::Data, WireWord::Data));
                    v[w + 2] = WireWord::Copy(w);
                    v[w + 3] = WireWord::Copy(w + 1);
                    did_zc0 = true;
                }
                // §6.4a line fold h₁: h₁(0) = accIn.y identically (`no-fold`: no h₁)
                ("6.4ty", Item::E(n)) if !crate::params::B_NOFOLD && n == phi && !did_h1 => {
                    assert_eq!((v[w], v[w + 1]), (WireWord::Data, WireWord::Data));
                    v[w] = WireWord::Copy(acc_y);
                    v[w + 1] = WireWord::Copy(acc_y + 1);
                    did_h1 = true;
                }
                // Hotwire row side: the sent bit-slices of the pointer column ([`crate::params::HOT_ZERO_SLICE`] is
                // identically zero, so its scalar is 0 at every point)
                ("6.4mb", Item::E(n)) if crate::params::B_HOT_ZERO && n == crate::params::HOT_BITS - crate::params::HOT_D => {
                    let z = w + 2 * crate::params::HOT_ZERO_SENT;
                    assert_eq!((v[z], v[z + 1]), (WireWord::Data, WireWord::Data));
                    v[z] = WireWord::Zero;
                    v[z + 1] = WireWord::Zero;
                }
                ("6.6L0", Item::E(n)) if n == sh.levels[0].fold && !did_l0hi => {
                    let hi4 = w + 2 * (n - 1);
                    assert_eq!((v[hi4], v[hi4 + 1]), (WireWord::Data, WireWord::Data));
                    if !crate::params::B_SWAP {
                        v[hi4] = WireWord::Zero;
                        v[hi4 + 1] = WireWord::Zero;
                    }
                    did_l0hi = true;
                }
                _ => {}
            }
            w += n_words;
        }
    }
    assert!(did_zc0 && did_h1 && did_l0hi, "DIET-Wire v2 targets must all be located");
    assert_eq!(w, v.len());
    v
}

/// Exact `(arg, width)` slot table for all logical words in DIET-Wire v2 (matching Lean `ShortFrontBDef.frontSlots`):
/// - `width = 65`: constant 64-bit word `arg`
/// - `width = 0`: constant zero word
/// - `1..=64`: little-endian bit field of `width` bits at bit offset `arg` in the physical wire front.
pub fn wire_diet_slots() -> Vec<(u64, usize)> {
    let l = wire_diet_layout();
    let mut data_idx = vec![usize::MAX; l.len()];
    let mut n_data = 0usize;
    let mut total_bits = 0usize;
    for (k, w) in l.iter().enumerate() {
        match *w {
            WireWord::Data => {
                data_idx[k] = n_data;
                n_data += 1;
            }
            WireWord::Nonce(b) => total_bits += b,
            _ => {}
        }
    }
    let main_bits = total_bits - WIRE_HDR_NONCE_BITS;
    let stream_bit_base = 64 * (1 + n_data) + SELECTOR_BITS;
    let mut bit = 0usize;
    l.iter()
        .enumerate()
        .map(|(k, w)| match *w {
            WireWord::Data => (64 * (1 + data_idx[k]) as u64, 64),
            WireWord::Const(val) => (val, 65),
            WireWord::Zero => (0, 0),
            WireWord::Copy(src) => {
                assert_ne!(data_idx[src], usize::MAX, "Copy source must be a Data word");
                (64 * (1 + data_idx[src]) as u64, 64)
            }
            WireWord::Nonce(0) => (0, 0),
            WireWord::Nonce(b) => {
                let off = if bit < main_bits {
                    assert!(bit + b <= main_bits, "nonce must not straddle the main/header bit boundary");
                    stream_bit_base + bit
                } else {
                    8 + (bit - main_bits)
                };
                bit += b;
                (off as u64, b)
            }
        })
        .collect()
}

/// DIET-Wire v2 front length: 8-byte dispatch/tail-nonce prefix + 8 bytes per kept data word + main nonce stream.
pub fn wire_diet_len() -> usize {
    let l = wire_diet_layout();
    let data = l.iter().filter(|w| **w == WireWord::Data).count();
    let bits: usize = l.iter().map(|w| if let WireWord::Nonce(b) = w { *b } else { 0 }).sum();
    let main_bits = bits - WIRE_HDR_NONCE_BITS;
    8 + 8 * data + (main_bits + SELECTOR_BITS).div_ceil(8)
}

/// Pack logical front (`PB_COMPACT_FRONT` bytes) to DIET-Wire v2 front (`wire_diet_len()` bytes).
pub fn pack_wire(front: &[u8]) -> Vec<u8> {
    let l = wire_diet_layout();
    assert_eq!(front.len(), 8 * l.len());
    let total_bits: usize = l.iter().map(|w| if let WireWord::Nonce(b) = w { *b } else { 0 }).sum();
    let main_bits = total_bits - WIRE_HDR_NONCE_BITS;
    let mut out = Vec::with_capacity(wire_diet_len());
    // Reserve 8-byte prefix: byte 0 = 0x53 (isS), bytes 1..7 = final 48 nonce bits, byte 7 = 0x03 (isB)
    out.extend_from_slice(&[0x53, 0, 0, 0, 0, 0, 0, 0x03]);
    let mut stream = Vec::new();
    // Store the number of 32s removed from each early G(2) value by
    // repeating its logical slot index. The actual oracle nonce is unchanged.
    const G2: usize = crate::params::NARROW_G2_BITS;
    let mut selectors = 0u64;
    let mut used = 0usize;
    for (k, w) in l.iter().enumerate() {
        if *w != WireWord::Nonce(G2) || !(221..=1146).contains(&k) {
            continue;
        }
        let value = u64::from_le_bytes(front[8*k..8*k+8].try_into().unwrap());
        for _ in 0..(value >> G2) {
            assert!(used < SELECTOR_BITS, "terminal nonce selector overflow");
            selectors |= ((k - SELECTOR_BIAS) as u64) << used;
            used += 10;
        }
    }
    let (mut acc, mut nbits) = (selectors as u128, SELECTOR_BITS);
    let (mut hdr_acc, mut hdr_nbits) = (0u64, 0usize);
    let mut bit = 0usize;
    for (k, w) in l.iter().enumerate() {
        let word = &front[8 * k..8 * k + 8];
        match *w {
            WireWord::Data => out.extend_from_slice(word),
            WireWord::Const(val) => {
                assert_eq!(word, &val.to_le_bytes(), "DIET-Wire v2 const word {k} mismatch");
            }
            WireWord::Zero => assert_eq!(word, &[0u8; 8], "DIET-Wire v2 zero word {k} is nonzero"),
            WireWord::Copy(src) => {
                assert_eq!(word, &front[8 * src..8 * src + 8], "DIET-Wire v2 copy word {k} != word {src}");
            }
            WireWord::Nonce(b) => {
                let v = u64::from_le_bytes(word.try_into().unwrap());
                let v = if b == G2 && (221..=1146).contains(&k) { v & ((1 << G2) - 1) } else { v };
                assert!(b >= 64 || v >> b == 0, "DIET-Wire v2 nonce overflow at logical word {k}: {v:#x} in {b} bits");
                if bit < main_bits {
                    assert!(bit + b <= main_bits, "nonce crosses main/header split");
                    acc |= (v as u128) << nbits;
                    nbits += b;
                    while nbits >= 8 {
                        stream.push(acc as u8);
                        acc >>= 8;
                        nbits -= 8;
                    }
                } else {
                    hdr_acc |= v << hdr_nbits;
                    hdr_nbits += b;
                }
                bit += b;
            }
        }
    }
    assert_eq!(hdr_nbits, WIRE_HDR_NONCE_BITS, "header nonce bits must be exact");
    out[1..7].copy_from_slice(&hdr_acc.to_le_bytes()[..6]);
    if nbits > 0 {
        stream.push(acc as u8);
    }
    out.extend_from_slice(&stream);
    assert_eq!(out.len(), wire_diet_len());
    out
}

/// Unpack DIET-Wire v2 front back to the logical front; `None` if length/tags are wrong or trailing pad bits nonzero.
pub fn unpack_wire(wire: &[u8]) -> Option<Vec<u8>> {
    let l = wire_diet_layout();
    if wire.len() != wire_diet_len() || wire[0] != 0x53 || wire[7] != 0x03 {
        return None;
    }
    let data = 8 * l.iter().filter(|w| **w == WireWord::Data).count();
    let total_bits: usize = l.iter().map(|w| if let WireWord::Nonce(b) = w { *b } else { 0 }).sum();
    let main_bits = total_bits - WIRE_HDR_NONCE_BITS;
    let (mut d, stream) = (&wire[8..8 + data], &wire[8 + data..]);
    let hdr_bytes = &wire[1..7];
    let mut out = Vec::with_capacity(8 * l.len());
    let mut bit = 0usize;
    for w in &l {
        match *w {
            WireWord::Data => {
                out.extend_from_slice(&d[..8]);
                d = &d[8..];
            }
            WireWord::Const(val) => out.extend_from_slice(&val.to_le_bytes()),
            WireWord::Zero => out.extend_from_slice(&[0u8; 8]),
            WireWord::Copy(src) => {
                let s = 8 * src;
                let word: [u8; 8] = out[s..s + 8].try_into().unwrap();
                out.extend_from_slice(&word);
            }
            WireWord::Nonce(b) => {
                let mut v = 0u64;
                if bit < main_bits {
                    for j in 0..b {
                        let at = SELECTOR_BITS + bit + j;
                        v |= u64::from((stream[at / 8] >> (at % 8)) & 1) << j;
                    }
                } else {
                    let hbit = bit - main_bits;
                    for j in 0..b {
                        let at = hbit + j;
                        v |= u64::from((hdr_bytes[at / 8] >> (at % 8)) & 1) << j;
                    }
                }
                bit += b;
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
    }
    let tags = u64::from_le_bytes(stream[..8].try_into().unwrap());
    for shift in (0..SELECTOR_BITS).step_by(10) {
        let code = ((tags >> shift) & 1023) as usize;
        if code != 0 {
            let p = (SELECTOR_BIAS + code) * 8;
            let word = u64::from_le_bytes(out[p..p+8].try_into().unwrap());
            out[p..p+8].copy_from_slice(&word.wrapping_add(1 << crate::params::NARROW_G2_BITS).to_le_bytes());
        }
    }
    if (SELECTOR_BITS + main_bits..8 * stream.len()).any(|at| (stream[at / 8] >> (at % 8)) & 1 == 1) {
        return None;
    }
    Some(out)
}
