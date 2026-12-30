//! SmallCaps compact wire format for the `EV-KING-544-1OOD Fix 1A` `P17_EVERY` shape (`wt-every-evking-544`, commit `72d3423`):
//! - `FRONT_BYTES = 71,496` (`SmallCapsVerify.frontBytes`), `RAW_BYTES = 175,096` (Mask27), `TRACE_LEN = 3,340`,
//!   `FALLBACK_BYTES = 281,976` (`175,096 + 3,340 * 32`).
//! - `SHORT_FRONT_BYTES = 65,320`, `PAYLOAD_CAP = 85,880`, `PACKED_BYTES = 151,200`, `L0_LIM = 43,560`, `L1_CUM = 69,880`.

/// Non-opening proof front length in bytes (`SmallCapsVerify.frontBytes`).
pub const FRONT_BYTES: usize = fs6::params::EVERY_FRONT_RAW;
/// Compressed front length in bytes (`SmallCapsDense.shortFrontBytes`).
pub const SHORT_FRONT_BYTES: usize = fs6::params::EVERY_FRONT_PACKED;
/// Maximum compressed opening payload bytes (`PACKED_BYTES - SHORT_FRONT_BYTES`).
pub const PAYLOAD_CAP: usize = fs6::params::EVERY_PAYLOAD_CAP;
/// Fixed compact proof size on the wire (`SmallCapsDense.packedBytes`).
pub const PACKED_BYTES: usize = fs6::params::EVERY_PACKED_LEN;
/// Raw (uncompressed row-major) proof length (`SmallCapsVerify.rawBytes`).
pub const RAW_BYTES: usize = fs6::params::P17_EVERY.pi_len;
/// Fallback proof length (`SmallCapsFallback.answerFallbackBytes`: `175,096 + 3,340 * 32`).
pub const FALLBACK_BYTES: usize = fs6::params::EVERY_FALLBACK_LEN;
/// Number of oracle queries in a `P17_EVERY` trace (`Lvm6.P17.qS`).
pub const TRACE_LEN: usize = fs6::params::P17_EVERY.qs;

/// Physical opening groups `(i0, t, path, leaf_bytes)` (`SmallCapsMap.lean`: `o0`, `o1`, `o2`).
const OPEN_GROUPS: [(usize, usize, usize, usize); 3] = [
    (993, 78, 14, fs6::params::EVERY_L0_LEAF),
    (2_193, 47, 11, 512),
    (2_770, 30, 10, 256),
];

/// Non-opening front byte offsets where `o0`, `o1`, `o2` weave into the raw proof (`SmallCapsVerify.weave`).
const WEAVE_OFFS: [usize; 3] = [62_544, 64_040, 66_448];

/// Runs `(count, width_bytes)` of stored word widths in the shortened front (`SmallCapsDense.frontWidths`).
/// Exact `SmallCapsDense.frontWidths` table from `72d3423` compressing `71,496 B` -> `65,320 B` (1,689 runs).
pub const FRONT_WIDTHS: &[(u16, u8)] = &[(8341,8)];

const _: () = {
    let mut words = 0usize;
    let mut bytes = 0usize;
    let mut i = 0usize;
    while i < FRONT_WIDTHS.len() {
        let (c, w) = FRONT_WIDTHS[i];
        words += c as usize;
        bytes += (c as usize) * (w as usize);
        i += 1;
    }
    assert!(words * 8 == FRONT_BYTES);
    assert!(bytes == SHORT_FRONT_BYTES);
    assert!(SHORT_FRONT_BYTES + PAYLOAD_CAP == PACKED_BYTES);
    assert!(RAW_BYTES + TRACE_LEN * 32 == FALLBACK_BYTES);
};

/// Compress a `FRONT_BYTES`-byte unpacked front into `SHORT_FRONT_BYTES` bytes.
/// Returns `None` if any word's upper bytes above its stored width are non-zero (triggers fallback).
pub fn pack_front(front: &[u8]) -> Option<Vec<u8>> {
    if front.len() != FRONT_BYTES {
        return None;
    }
    let mut out = Vec::with_capacity(SHORT_FRONT_BYTES);
    let mut off = 0usize;
    for &(count, width) in FRONT_WIDTHS {
        let (count, width) = (count as usize, width as usize);
        if width == 8 {
            let len = count * 8;
            out.extend_from_slice(&front[off..off + len]);
            off += len;
        } else {
            for _ in 0..count {
                let word = &front[off..off + 8];
                if word[width..].iter().any(|&b| b != 0) {
                    return None;
                }
                out.extend_from_slice(&word[..width]);
                off += 8;
            }
        }
    }
    debug_assert_eq!(off, FRONT_BYTES);
    debug_assert_eq!(out.len(), SHORT_FRONT_BYTES);
    Some(out)
}

/// Inflate the `SHORT_FRONT_BYTES` prefix of a `PACKED_BYTES` compact proof back to `FRONT_BYTES` bytes
/// (used by `child_acc_out` in node mode to extract `accIn` and `h` from the child's compact `π'`).
pub fn expand_front(packed: &[u8]) -> Option<Vec<u8>> {
    if packed.len() != PACKED_BYTES {
        return None;
    }
    let mut front = Vec::with_capacity(FRONT_BYTES);
    let mut off = 0usize;
    for &(count, width) in FRONT_WIDTHS {
        let (count, width) = (count as usize, width as usize);
        if width == 8 {
            let len = count * 8;
            front.extend_from_slice(&packed[off..off + len]);
            off += len;
        } else {
            let pad = 8 - width;
            for _ in 0..count {
                front.extend_from_slice(&packed[off..off + width]);
                front.resize(front.len() + pad, 0);
                off += width;
            }
        }
    }
    if front.len() == FRONT_BYTES && off == SHORT_FRONT_BYTES {
        Some(front)
    } else {
        None
    }
}

/// Map a canonical (row-major) trace index `i < TRACE_LEN` to its physical (layer-major) index (`SmallCapsMap.toSigned`).
fn to_physical(i: usize) -> usize {
    for &(i0, t, path, _) in &OPEN_GROUPS {
        let span = t * (1 + path);
        if i >= i0 && i < i0 + span {
            let rel = i - i0;
            let row = rel / (1 + path);
            let slot = rel % (1 + path);
            return i0 + slot * t + row;
        }
    }
    i
}

/// Encode the `FALLBACK_BYTES`-byte fallback proof (`SmallCapsAnswerEncoding.encodeFallback`):
/// reconstructed `RAW_BYTES`-byte raw proof followed by all `TRACE_LEN` oracle answers in canonical (row-major) order.
pub fn encode_fallback(front: &[u8], trace: &fs6::Trace, positions: &[Vec<usize>]) -> Vec<u8> {
    assert_eq!(front.len(), FRONT_BYTES);
    assert_eq!(trace.len(), TRACE_LEN);
    assert_eq!(positions.len(), 3);
    let mut ops: [Vec<u8>; 3] = std::array::from_fn(|_| Vec::new());
    for (k, &(i0, t, path, leaf_b)) in OPEN_GROUPS.iter().enumerate() {
        assert_eq!(positions[k].len(), t);
        let op = &mut ops[k];
        op.reserve(t * (leaf_b + 32 * path));
        for row in 0..t {
            let leaf = &trace[i0 + row].0;
            assert_eq!(leaf.len(), leaf_b);
            op.extend_from_slice(leaf);
            let pos = positions[k][row];
            for lvl in 0..path {
                let q = &trace[i0 + t + lvl * t + row].0;
                assert_eq!(q.len(), 64);
                let sib = if (pos >> lvl) & 1 == 0 { &q[32..64] } else { &q[0..32] };
                op.extend_from_slice(sib);
            }
        }
    }
    // `SmallCapsVerify.weave`: interleave front regions and raw openings into the `RAW_BYTES`-byte proof.
    let mut out = Vec::with_capacity(FALLBACK_BYTES);
    out.extend_from_slice(&front[0..WEAVE_OFFS[0]]);
    out.extend_from_slice(&ops[0]);
    out.extend_from_slice(&front[WEAVE_OFFS[0]..WEAVE_OFFS[1]]);
    out.extend_from_slice(&ops[1]);
    out.extend_from_slice(&front[WEAVE_OFFS[1]..WEAVE_OFFS[2]]);
    out.extend_from_slice(&ops[2]);
    out.extend_from_slice(&front[WEAVE_OFFS[2]..FRONT_BYTES]);
    assert_eq!(out.len(), RAW_BYTES);
    // Append all `TRACE_LEN` oracle answers in canonical (row-major) order.
    for i in 0..TRACE_LEN {
        out.extend_from_slice(&trace[to_physical(i)].1);
    }
    assert_eq!(out.len(), FALLBACK_BYTES);
    out
}

/// Pack `(front, payload)` into the `PACKED_BYTES`-byte SmallCaps proof (`short_front ‖ payload ‖ zeros`),
/// falling back to `FALLBACK_BYTES`-byte [`encode_fallback`] if `payload.len() > PAYLOAD_CAP` or any front word overflows.
pub fn pack(front: &[u8], payload: &[u8], trace: &fs6::Trace, positions: &[Vec<usize>]) -> Vec<u8> {
    assert_eq!(front.len(), FRONT_BYTES, "SmallCaps front must be {FRONT_BYTES} bytes");
    assert_eq!(trace.len(), TRACE_LEN, "SmallCaps trace must have {TRACE_LEN} queries");
    if payload.len() <= PAYLOAD_CAP
        && let Some(short_front) = pack_front(front)
    {
        let mut pi = Vec::with_capacity(PACKED_BYTES);
        pi.extend_from_slice(&short_front);
        pi.extend_from_slice(payload);
        pi.resize(PACKED_BYTES, 0);
        debug_assert_eq!(expand_front(&pi).as_deref(), Some(front));
        return pi;
    }
    eprintln!(
        "smallcaps: falling back to {FALLBACK_BYTES} B answer-tape proof (payload {} B vs cap {PAYLOAD_CAP} B)",
        payload.len()
    );
    encode_fallback(front, trace, positions)
}
