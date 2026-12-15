//! CompactE (`320,000 B` fixed-size deduplicated wire format for unified `3L-766` `P17S` proofs).
//!
//! Layout (`COMPACT_LEN = 320_000` bytes = 40,000 64-bit words):
//! - `0..94_552`: contiguous logical front (`F0 || F1 || F2 || F3`), preserving bytes `0..89_256` verbatim
//!   (including the `'S'` (`0x53`) tag, 824-byte `HDR`, `Cap(0)`, `§6.2..§6.5`, and `Cap(1)`).
//! - `94_552..320_000`: deduplicated opening batches for `Open(0)`, `Open(1)`, `Open(2)` in sequence,
//!   followed by canonical zero padding up to `320_000`.
//!   Each level `(t, leaf_bytes, path)` encodes:
//!   1. Bit-packed flags (`(t * (1 + path)).div_ceil(8)` bytes, LSB-first):
//!      for each opening `q < t`: 1 leaf flag (`1` = literal `leaf_bytes`, `0` = `u8` index into seen leaves),
//!      followed by `path` sibling-hash flags (`1` = literal 32-byte digest, `0` = `u16` LE index into seen digests).
//!   2. Data stream in exact flag order.
//!
//! If a pathological draw exceeds `COMPACT_LEN`, [`pack_or_raw`] returns the raw `324_408`-byte proof verbatim
//! (which the certified verifier `verifyE` also accepts).

use std::collections::HashMap;

pub const RAW_LEN: usize = 324_408;
pub const COMPACT_LEN: usize = 320_000;
pub const FRONT_LEN: usize = 94_552;

/// The 4 non-opening front spans `(start, len)` in a raw `324_408`-byte `3L-766` proof.
pub const FRONT_SPANS: [(usize, usize); 4] = [
    (0, 89_256),
    (223_464, 2_520),
    (289_984, 2_496),
    (324_128, 280),
];

/// The 3 opening spans `(start, t, leaf_bytes, path)` in a raw `324_408`-byte `3L-766` proof.
pub const OPEN_SPECS: [(usize, usize, usize, usize); 3] = [
    (89_256, 233, 224, 11),
    (225_984, 80, 512, 9),
    (292_480, 43, 512, 7),
];

const _: () = {
    assert!(FRONT_SPANS[0].1 + FRONT_SPANS[1].1 + FRONT_SPANS[2].1 + FRONT_SPANS[3].1 == FRONT_LEN);
    assert!(OPEN_SPECS[0].0 + OPEN_SPECS[0].1 * (OPEN_SPECS[0].2 + 32 * OPEN_SPECS[0].3) == FRONT_SPANS[1].0);
    assert!(OPEN_SPECS[1].0 + OPEN_SPECS[1].1 * (OPEN_SPECS[1].2 + 32 * OPEN_SPECS[1].3) == FRONT_SPANS[2].0);
    assert!(OPEN_SPECS[2].0 + OPEN_SPECS[2].1 * (OPEN_SPECS[2].2 + 32 * OPEN_SPECS[2].3) == FRONT_SPANS[3].0);
    assert!(FRONT_SPANS[3].0 + FRONT_SPANS[3].1 == RAW_LEN);
    assert!(COMPACT_LEN % 8 == 0 && FRONT_LEN % 8 == 0);
};

fn pack_level(raw: &[u8], start: usize, t: usize, leaf_bytes: usize, path: usize, out: &mut Vec<u8>) {
    let n_bits = t * (1 + path);
    let flag_bytes = n_bits.div_ceil(8);
    let flag_off = out.len();
    out.resize(flag_off + flag_bytes, 0);

    let mut seen_leaves: HashMap<&[u8], u8> = HashMap::with_capacity(t);
    let mut seen_hashes: HashMap<[u8; 32], u16> = HashMap::with_capacity(t * path);
    let mut n_leaves = 0usize;
    let mut n_hashes = 0usize;
    let mut bit_idx = 0usize;
    let mut pos = start;

    for _ in 0..t {
        let leaf = &raw[pos..pos + leaf_bytes];
        pos += leaf_bytes;
        if let Some(&idx) = seen_leaves.get(leaf) {
            out.push(idx);
        } else {
            out[flag_off + (bit_idx >> 3)] |= 1u8 << (bit_idx & 7);
            if n_leaves < 256 {
                seen_leaves.insert(leaf, n_leaves as u8);
            }
            n_leaves += 1;
            out.extend_from_slice(leaf);
        }
        bit_idx += 1;

        for _ in 0..path {
            let h: [u8; 32] = raw[pos..pos + 32].try_into().unwrap();
            pos += 32;
            if let Some(&idx) = seen_hashes.get(&h) {
                out.extend_from_slice(&idx.to_le_bytes());
            } else {
                out[flag_off + (bit_idx >> 3)] |= 1u8 << (bit_idx & 7);
                if n_hashes < 65536 {
                    seen_hashes.insert(h, n_hashes as u16);
                }
                n_hashes += 1;
                out.extend_from_slice(&h);
            }
            bit_idx += 1;
        }
    }
}

/// Pack a raw `324_408`-byte `3L-766` proof into `COMPACT_LEN` (`320_000`) bytes, if it fits.
pub fn pack(raw: &[u8]) -> Option<Vec<u8>> {
    if raw.len() != RAW_LEN || raw.first() != Some(&b'S') {
        return None;
    }
    let mut out = Vec::with_capacity(COMPACT_LEN);
    for &(start, len) in &FRONT_SPANS {
        out.extend_from_slice(&raw[start..start + len]);
    }
    for &(start, t, leaf_bytes, path) in &OPEN_SPECS {
        pack_level(raw, start, t, leaf_bytes, path, &mut out);
    }
    if out.len() > COMPACT_LEN {
        return None;
    }
    out.resize(COMPACT_LEN, 0);
    Some(out)
}

/// Pack into `COMPACT_LEN` (`320_000`) bytes, falling back to `raw` (`324_408`) if it would overflow.
pub fn pack_or_raw(raw: &[u8]) -> Vec<u8> {
    pack(raw).unwrap_or_else(|| raw.to_vec())
}

fn unpack_level(
    inp: &[u8],
    cursor: &mut usize,
    t: usize,
    leaf_bytes: usize,
    path: usize,
    out: &mut Vec<u8>,
) -> Option<()> {
    let n_bits = t * (1 + path);
    let flag_bytes = n_bits.div_ceil(8);
    if *cursor + flag_bytes > inp.len() {
        return None;
    }
    let flag_off = *cursor;
    *cursor += flag_bytes;

    let mut leaves: Vec<usize> = Vec::with_capacity(t);
    let mut hashes: Vec<usize> = Vec::with_capacity(t * path);
    let mut bit_idx = 0usize;

    for _ in 0..t {
        let is_new_leaf = (inp[flag_off + (bit_idx >> 3)] >> (bit_idx & 7)) & 1 != 0;
        bit_idx += 1;
        if is_new_leaf {
            if *cursor + leaf_bytes > inp.len() {
                return None;
            }
            let src = *cursor;
            leaves.push(src);
            out.extend_from_slice(&inp[src..src + leaf_bytes]);
            *cursor += leaf_bytes;
        } else {
            if *cursor + 1 > inp.len() {
                return None;
            }
            let idx = inp[*cursor] as usize;
            *cursor += 1;
            let &src = leaves.get(idx)?;
            out.extend_from_slice(&inp[src..src + leaf_bytes]);
        }

        for _ in 0..path {
            let is_new_hash = (inp[flag_off + (bit_idx >> 3)] >> (bit_idx & 7)) & 1 != 0;
            bit_idx += 1;
            if is_new_hash {
                if *cursor + 32 > inp.len() {
                    return None;
                }
                let src = *cursor;
                hashes.push(src);
                out.extend_from_slice(&inp[src..src + 32]);
                *cursor += 32;
            } else {
                if *cursor + 2 > inp.len() {
                    return None;
                }
                let idx = u16::from_le_bytes([inp[*cursor], inp[*cursor + 1]]) as usize;
                *cursor += 2;
                let &src = hashes.get(idx)?;
                out.extend_from_slice(&inp[src..src + 32]);
            }
        }
    }
    // Check unused high bits in the final flag byte are zero.
    let rem_bits = n_bits & 7;
    if rem_bits != 0 && (inp[flag_off + flag_bytes - 1] >> rem_bits) != 0 {
        return None;
    }
    Some(())
}

/// Unpack a `320_000`-byte CompactE proof back into the exact `324_408`-byte raw `3L-766` proof.
pub fn unpack(compact: &[u8]) -> Option<Vec<u8>> {
    if compact.len() != COMPACT_LEN || compact.first() != Some(&b'S') {
        return None;
    }
    let mut raw = Vec::with_capacity(RAW_LEN);
    let mut f_off = 0usize;
    let mut cursor = FRONT_LEN;

    // F0
    raw.extend_from_slice(&compact[f_off..f_off + FRONT_SPANS[0].1]);
    f_off += FRONT_SPANS[0].1;
    // Open(0)
    unpack_level(compact, &mut cursor, OPEN_SPECS[0].1, OPEN_SPECS[0].2, OPEN_SPECS[0].3, &mut raw)?;
    // F1
    raw.extend_from_slice(&compact[f_off..f_off + FRONT_SPANS[1].1]);
    f_off += FRONT_SPANS[1].1;
    // Open(1)
    unpack_level(compact, &mut cursor, OPEN_SPECS[1].1, OPEN_SPECS[1].2, OPEN_SPECS[1].3, &mut raw)?;
    // F2
    raw.extend_from_slice(&compact[f_off..f_off + FRONT_SPANS[2].1]);
    f_off += FRONT_SPANS[2].1;
    // Open(2)
    unpack_level(compact, &mut cursor, OPEN_SPECS[2].1, OPEN_SPECS[2].2, OPEN_SPECS[2].3, &mut raw)?;
    // F3
    raw.extend_from_slice(&compact[f_off..f_off + FRONT_SPANS[3].1]);

    // Canonical zero tail check
    if !compact[cursor..].iter().all(|&b| b == 0) {
        return None;
    }
    debug_assert_eq!(raw.len(), RAW_LEN);
    Some(raw)
}
