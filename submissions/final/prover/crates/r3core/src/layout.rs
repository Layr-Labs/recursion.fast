//! The stack layout (BLUEPRINT v3 §2.2; FORMAT6 v2.4 §6.3, §6.5, §T; v2.6 / P17-freeze §3.3 for `P17`). Stack
//! index `x = r + 2^ROW_LOG·slot`, `r < 2^ROW_LOG`, `slot < 64`; slots `≥ LANES` are never committed (zero). A
//! *block* of `2^μ` words at block offset `off` is the aligned range `[off·2^μ, (off+1)·2^μ)`; FORMAT6 §6.5's
//! placement weight of a claim on it is `eq(bits(off), x[μ..M])·W(x[..μ])`.
//!
//! R9: the slot map is one table per shape ([`Place`]: [`P18_PLACE`], [`P17_PLACE`]), chosen by the build's shape
//! (`fs6::params::SHAPE`); the constants below are read off [`PLACE`], and the `const` asserts at the end tie every
//! block to its slot and to the shape. refv reads this module too, so its ACCEPT says nothing about placement:
//! the asserts and P17-freeze §3.3 are the check.
//!
//! | block | `P18` (slots of `2^19` words) | `P17` (slots of `2^18` words) |
//! |---|---|---|
//! | tree inputs, middle state | 0–32 | 0–32 |
//! | `STREAM` (`C_rec`) | 33, `σ'` at word `2^18` | 33, `σ'` at word `2^17` |
//! | `SP` (`2^19` words) | 35 (block offset 35) | 34–35 (block offset 17) |
//! | `Y` (`25·2^13` words) | 36, low half | 40 |
//! | mini-bus columns | 36, words `2^18 …` | 41 |
//! | `X` (`17·2^10` words) | 37 (inside `T`) | 42 |
//! | `T` (`com` targets) | 37–45 (the stub's `com`: 38–39) | 36–39 (`com`: 36–39) |
//! | zero | 34 | 43–45 |
//!
//! Constants marked STUB are not frozen by FORMAT6 (§T: CD fixes `STREAM`, `X`, the mini-bus columns and the
//! windows); they are `Shape` constants that change no count, and both the prover and the R3 dev verifier read
//! them from here.

/// One shape's slot map (stack indices; see the table above).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    /// `M` and the slot size `2^row_log` (`= 2^κ`: a slot is one row-block of the tree batch).
    pub stack_log: usize,
    pub row_log: usize,
    pub lanes: usize,
    /// `STREAM`'s slot and the word of `σ'` in it (`sB`; `σ_leaf` at `sB + 597`).
    pub slot_stream: usize,
    pub stream_sig: usize,
    /// `SP`'s first slot (a block of `2^SP_MU` words).
    pub slot_sp: usize,
    /// `Y`'s slot (words `0 … 25·2^13 − 1` of it).
    pub slot_y: usize,
    /// The mini-bus columns' region `[mb_lo, mb_hi)` (one block of `2^r3mb::MB_MU` words).
    pub mb_lo: usize,
    pub mb_hi: usize,
    /// `X`'s first word (`17·2^10` words from it).
    pub x_base: usize,
    /// `T`, the slots `com` targets may use, and the stub circuit's `com` region (`2^20` words).
    pub slot_t: usize,
    pub t_slots: usize,
    pub stub_com: usize,
}

const fn at(slot: usize, r: usize, row_log: usize) -> usize {
    r + (slot << row_log)
}

/// `P18` (BLUEPRINT v3 §2.2, CD-circuit.md §0): unchanged from r8.
pub const P18_PLACE: Place = Place {
    stack_log: 25,
    row_log: 19,
    lanes: 46,
    slot_stream: 33,
    stream_sig: 1 << 18,
    slot_sp: 35,
    slot_y: 36,
    mb_lo: at(36, 1 << 18, 19),
    mb_hi: at(37, 0, 19),
    x_base: at(37, 0, 19),
    slot_t: 37,
    t_slots: 9,
    stub_com: at(38, 0, 19),
};

/// `P17` (P17-freeze §3.3 with the coordinator's slot-42 decision for `X`; `r3mb::MB_MU = 18` kept: the mini-bus
/// columns fill slot 41 alone).
pub const P17_PLACE: Place = Place {
    stack_log: 24,
    row_log: 18,
    lanes: 46,
    slot_stream: 33,
    stream_sig: 1 << 17,
    slot_sp: 34,
    slot_y: 40,
    mb_lo: at(41, 0, 18),
    mb_hi: at(42, 0, 18),
    x_base: at(42, 0, 18),
    slot_t: 36,
    t_slots: 4,
    stub_com: at(36, 0, 18),
};

/// The build's shape and its slot map.
pub const SHAPE: fs6::params::Shape = fs6::params::SHAPE;
pub const PLACE: Place = if SHAPE.log_blocks == 17 { P17_PLACE } else { P18_PLACE };

/// `M`.
pub const STACK_LOG: usize = PLACE.stack_log;
/// Rows of the stack (`2^κ`); one slot = one row-block of `2^ROW_LOG` words.
pub const ROW_LOG: usize = PLACE.row_log;
pub const ROWS: usize = 1 << ROW_LOG;
/// Committed slots (lanes).
pub const LANES: usize = PLACE.lanes;

/// Stack index of word `r` of slot `slot`.
#[inline]
pub const fn idx(slot: usize, r: usize) -> usize {
    r + (slot << ROW_LOG)
}

// ---- tree batch (R2, `keccak_gkr::tree`): slots 0–7 raw words, 8–32 middle state.
pub const SLOT_TREE_IN: usize = 0;
pub const SLOT_TREE_MID: usize = 8;

// ---- STREAM (CD-circuit.md §0, frozen): slot 33 only, stride 1: word `w` at stack index `idx(33, 0) + w`. The
// trace from word 0 (the `0x54` tag at byte 0), `σ'` at word `STREAM_SIG` (`2^18` at `P18`, `2^17` at `P17`; 597
// words, `readSig`'s order), `σ_leaf` at `STREAM_SIG + 597` (also `readSig`'s order). `C_rec`'s window = slot 33
// (`⟨κ, 33·2^κ⟩`); `C_main`'s window = the whole stack (`⟨M, 0⟩`).
pub const SLOT_STREAM: usize = PLACE.slot_stream;
pub const STREAM_WORDS: usize = ROWS;
pub const STREAM_SIG: usize = PLACE.stream_sig;
pub const STREAM_SIG_LEAF: usize = STREAM_SIG + 597;
#[inline]
pub const fn stream_idx(w: usize) -> usize {
    idx(SLOT_STREAM, 0) + w
}

// ---- SP (`P18`: slot 35; `P17`: slots 34–35): the sponge batch, `2^13` rows × 64 slots, word `row + 2^13·spslot`;
// slots 0–24 inputs, 25–49 middle state (leanVM's numbering), 50–63 zero. One block of `2^19` words at block offset
// `SP_OFF` (35 at `P18`, 17 at `P17`).
pub const SLOT_SP: usize = PLACE.slot_sp;
pub const SP_LOG: usize = 13;
pub const SP_ROWS: usize = 1 << SP_LOG;
/// `2^13` rows × 64 slots: `μ = 19` at every shape (R9: no longer `ROW_LOG`).
pub const SP_MU: usize = SP_LOG + 6;
pub const SP_OFF: usize = idx(SLOT_SP, 0) >> SP_MU;
#[inline]
pub const fn sp_idx(row: usize, spslot: usize) -> usize {
    idx(SLOT_SP, 0) + row + (spslot << SP_LOG)
}

// ---- Y (slot `SLOT_Y`, words 0 … 25·2^13 − 1): output lane `l` of sponge row `x` at word `x + 2^13·l`; lane `l` is
// the block of `2^13` words at block offset `SLOT_Y·2^(ROW_LOG − 13) + l` (`36·64 + l` at `P18`, `40·32 + l` at
// `P17`).
pub const SLOT_Y: usize = PLACE.slot_y;
pub const Y_MU: usize = SP_LOG;
#[inline]
pub const fn y_off(lane: usize) -> usize {
    (SLOT_Y << (ROW_LOG - SP_LOG)) + lane
}
#[inline]
pub const fn y_idx(row: usize, lane: usize) -> usize {
    idx(SLOT_Y, 0) + row + (lane << SP_LOG)
}

// ---- the sponge link (FORMAT6 §6.3 L1–L3; `ksLinkProgE2 13 xl rows`).
pub const XL: usize = 10;
/// `split = 2^13 − 2^xl`: rows below take their message from `STREAM` (`M(x, l)` = `STREAM` word `17x + l`), rows
/// from it from `X`.
pub const SPLIT: usize = SP_ROWS - (1 << XL);
pub const MSG_LANES: usize = 17;
#[inline]
pub const fn m_idx(x: usize, lane: usize) -> usize {
    stream_idx(MSG_LANES * x + lane)
}
/// STUB (CD places `X`): `X(i, l)` (sponge row `split + i`, `i < 2^xl`, lane `l < 17`) is word `i` of the block of
/// `2^xl` words at block offset `X_OFF0 + l`, i.e. words `l·2^10 + i` from `PLACE.x_base` (slot 37 at `P18`, inside
/// `T`; slot 42 at `P17`).
pub const X_OFF0: usize = PLACE.x_base >> XL;
#[inline]
pub const fn x_idx(i: usize, lane: usize) -> usize {
    ((X_OFF0 + lane) << XL) + i
}
/// STUB: the words reserved for `X`; at `P18` the typed backend lays `T` out around them.
pub const X_WORDS: usize = MSG_LANES << XL;

// ---- mini-bus columns: STUB (`P18`: slot 36 words `2^18 … 2^19 − 1`, above `Y`'s `25·2^13 = 204,800` words;
// `P17`: slot 41).
pub const MB_LO: usize = PLACE.mb_lo;
pub const MB_HI: usize = PLACE.mb_hi;

// ---- T: typed result memory (`com` targets; `P18`: slots 37–45, ≤ 9·2^19 words, except `X`'s words above;
// `P17`: slots 36–39).
pub const SLOT_T: usize = PLACE.slot_t;
pub const T_SLOTS: usize = PLACE.t_slots;
/// The stub circuit's `com` region (`2^20` words: slots 38–39 at `P18`, 36–39 at `P17`).
pub const STUB_COM: usize = PLACE.stub_com;

// ------------------------------------------------------------------------------------------ the static checks

/// Blocks `[lo, hi)` in address order: each non-empty, disjoint from the next, the last inside the committed lanes.
const fn ordered(b: &[(usize, usize)]) -> bool {
    let mut i = 0;
    while i < b.len() {
        if b[i].0 >= b[i].1 || (i > 0 && b[i - 1].1 > b[i].0) {
            return false;
        }
        i += 1;
    }
    b[b.len() - 1].1 <= LANES << ROW_LOG
}

// the shape: `M = κ + 6` (a row is 64 slots of `2^κ` words), `κ = log N★ + 1`, the lanes
const _: () = assert!(STACK_LOG == SHAPE.stack_log as usize && ROW_LOG == SHAPE.kappa as usize && ROW_LOG + 6 == STACK_LOG);
const _: () = assert!(LANES == SHAPE.lanes && ROW_LOG == SHAPE.log_blocks as usize + 1);
// STREAM: one slot = `C_rec` (`relayout = κ`), the trace below `σ'`, both signatures in the slot, `σ` (2^11) aligned
const _: () = assert!(STREAM_WORDS == 1 << SHAPE.relayout && STREAM_SIG_LEAF + 597 <= STREAM_WORDS);
const _: () = assert!(STREAM_SIG % (1 << 11) == 0 && STREAM_SIG + (1 << 11) <= STREAM_WORDS);
const _: () = assert!(MSG_LANES * SPLIT <= STREAM_SIG, "the sponge's STREAM messages lie below σ'");
// the child's trace stream (`B` blocks of 136 bytes = 17 words; `write_stream` checks `B` at run time) below `σ'`
const _: () = assert!(MSG_LANES * SHAPE.trace_rows <= STREAM_SIG && SHAPE.trace_rows <= SPLIT);
// SP: an aligned block of `2^19` words on whole slots
const _: () = assert!(SP_OFF << SP_MU == idx(SLOT_SP, 0) && SP_MU >= ROW_LOG);
// Y: lane blocks of `2^13` words at `y_off`, all 25 in slot `SLOT_Y`
const _: () = assert!(y_off(0) << Y_MU == idx(SLOT_Y, 0) && y_idx(SP_ROWS - 1, 24) < idx(SLOT_Y + 1, 0));
// X: 17 lane blocks of `2^10` words from `x_base`, inside one slot
const _: () = assert!(X_OFF0 << XL == PLACE.x_base && x_idx((1 << XL) - 1, MSG_LANES - 1) + 1 == PLACE.x_base + X_WORDS);
const _: () = assert!(PLACE.x_base >> ROW_LOG == (PLACE.x_base + X_WORDS - 1) >> ROW_LOG);
// the mini-bus region: one aligned block of `2^18` words (`r3mb::MB_MU`)
const _: () = assert!(MB_HI - MB_LO == 1 << 18 && MB_LO % (1 << 18) == 0);
// T and the stub's `com` region (`2^20` words, aligned) inside it
const _: () = assert!(STUB_COM % (1 << 20) == 0 && STUB_COM >= idx(SLOT_T, 0) && STUB_COM + (1 << 20) <= idx(SLOT_T + T_SLOTS, 0));
const _: () = assert!(SLOT_T + T_SLOTS <= LANES);
// the blocks, in address order, disjoint, inside the lanes (`T` itself is left out: at `P18` it holds `X`)
const _: () = assert!(ordered(&if SHAPE.log_blocks == 17 {
    [
        (0, idx(SLOT_STREAM, 0)),
        (idx(SLOT_STREAM, 0), idx(SLOT_STREAM + 1, 0)),
        (idx(SLOT_SP, 0), idx(SLOT_SP, 0) + (1 << SP_MU)),
        (STUB_COM, STUB_COM + (1 << 20)),
        (idx(SLOT_Y, 0), y_idx(SP_ROWS - 1, 24) + 1),
        (MB_LO, MB_HI),
        (PLACE.x_base, PLACE.x_base + X_WORDS),
    ]
} else {
    [
        (0, idx(SLOT_STREAM, 0)),
        (idx(SLOT_STREAM, 0), idx(SLOT_STREAM + 1, 0)),
        (idx(SLOT_SP, 0), idx(SLOT_SP, 0) + (1 << SP_MU)),
        (idx(SLOT_Y, 0), y_idx(SP_ROWS - 1, 24) + 1),
        (MB_LO, MB_HI),
        (PLACE.x_base, PLACE.x_base + X_WORDS),
        (STUB_COM, STUB_COM + (1 << 20)),
    ]
}));
// P17-freeze §3.3's offsets, literally (`P17`): STREAM 33·2^18, `sB = 2^17`, SP 17·2^19 (selector 17 on 5 bits),
// com 9·2^20, Y 40·2^18 (lane index 40·32), counts 41·2^18, X 42·2^18 (the slot-42 decision)
const _: () = assert!(
    SHAPE.log_blocks != 17
        || (idx(SLOT_STREAM, 0) == 8_650_752
            && STREAM_SIG == 131_072
            && idx(SLOT_SP, 0) == 17 << 19
            && SP_OFF == 17
            && STACK_LOG - SP_MU == 5
            && STUB_COM == 9 << 20
            && idx(SLOT_Y, 0) == 10_485_760
            && y_off(0) == 40 * 32
            && MB_LO == 41 << 18
            && PLACE.x_base == 42 << 18)
);
// and r8's (`P18`), unchanged
const _: () = assert!(
    SHAPE.log_blocks != 18
        || (idx(SLOT_STREAM, 0) == 33 << 19
            && STREAM_SIG == 1 << 18
            && SP_OFF == 35
            && y_off(0) == 36 * 64
            && MB_LO == (36 << 19) + (1 << 18)
            && MB_HI == 37 << 19
            && X_OFF0 == (37 << 19) >> 10
            && SLOT_T == 37
            && T_SLOTS == 9
            && STUB_COM == 38 << 19)
);

// ------------------------------------------------------------------------------------------ H6: the generic layout

/// H6: the sponge batch's placement, generic over the shape (`P17`'s node step, or shape B's pure node with two
/// child halves on row bit 13, `h6-work/SPEC-B.md` §3.2). `r3sponge` reads every position from here.
///
/// Row `x` of the batch (`x < 2^sp_log`) is row `x' = x mod 2^13` of half `t = x >> 13` (`t < halves`). Its message
/// `Msg(x, l)` is `STREAM_t` word `17x' + l` below `split = 2^13 − 2^xl`, else `X(x' − split + 2^xl·t, l)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpLay {
    /// `M`.
    pub stack_log: usize,
    /// `κ_s`: rows `2^sp_log`.
    pub sp_log: usize,
    /// Log2 of committed sub-slot count in `SP` (`6` for `D = 12, S = 2`; `8` for `D = 3, S = 8`).
    pub sp_slot_log: usize,
    /// Keccak GKR segment depth (`12` for P17, `3` for Shape B).
    pub sp_depth: usize,
    /// `SP`'s first word (a block of `2^(sp_log + sp_slot_log)` words).
    pub sp_base: usize,
    /// `Y`'s first word: lane `l` of row `x` at `y_base + x + 2^sp_log·l`.
    pub y_base: usize,
    /// The halves (one per child) and each half's `STREAM` base.
    pub halves: usize,
    pub streams: [usize; 2],
    /// `X`'s first word and its lane stride `2^x_log` (`X(i, l)` at `x_base + 2^x_log·l + i`).
    pub x_base: usize,
    pub x_log: usize,
}

/// One half's rows: `2^13` (the P17 child's batch).
pub const HALF_LOG: usize = 13;

impl SpLay {
    pub const fn rows(&self) -> usize {
        1 << self.sp_log
    }
    pub const fn sp_mu(&self) -> usize {
        self.sp_log + self.sp_slot_log
    }
    pub const fn sp_off(&self) -> usize {
        self.sp_base >> self.sp_mu()
    }
    pub const fn sp_idx(&self, row: usize, spslot: usize) -> usize {
        self.sp_base + row + (spslot << self.sp_log)
    }
    pub const fn y_idx(&self, row: usize, lane: usize) -> usize {
        self.y_base + row + (lane << self.sp_log)
    }
    /// Lane `l` of `Y`: the block of `2^sp_log` words at block offset `y_off(l)`.
    pub const fn y_off(&self, lane: usize) -> usize {
        (self.y_base >> self.sp_log) + lane
    }
    /// `M_t(x', l)`: `STREAM_t` word `17x' + l`.
    pub const fn m_idx(&self, t: usize, x: usize, lane: usize) -> usize {
        self.streams[t] + MSG_LANES * x + lane
    }
    /// `X(i, l)`, `i < 2^x_log`.
    pub const fn x_idx(&self, i: usize, lane: usize) -> usize {
        self.x_base + (lane << self.x_log) + i
    }
    /// The stack word `Msg(x, l)` reads.
    pub const fn msg_idx(&self, x: usize, lane: usize) -> usize {
        let (t, xp) = (x >> HALF_LOG, x & ((1 << HALF_LOG) - 1));
        if xp < SPLIT { self.m_idx(t, xp, lane) } else { self.x_idx(xp - SPLIT + (t << XL), lane) }
    }
}

/// `P17`'s sponge placement (the constants above, unchanged).
pub const SP17: SpLay = SpLay {
    stack_log: STACK_LOG,
    sp_log: SP_LOG,
    sp_slot_log: 6,
    sp_depth: 12,
    sp_base: idx(SLOT_SP, 0),
    y_base: idx(SLOT_Y, 0),
    halves: 1,
    streams: [idx(SLOT_STREAM, 0), idx(SLOT_STREAM, 0)],
    x_base: PLACE.x_base,
    x_log: XL,
};
// the generic forms are the constants' at P17 (and P18)
const _: () = assert!(SP17.sp_mu() == SP_MU && SP17.sp_off() == SP_OFF && SP17.rows() == SP_ROWS);
const _: () = assert!(SP17.sp_idx(5, 7) == sp_idx(5, 7) && SP17.y_idx(9, 3) == y_idx(9, 3) && SP17.y_off(4) == y_off(4));
const _: () = assert!(SP17.msg_idx(100, 3) == m_idx(100, 3) && SP17.msg_idx(SPLIT + 7, 2) == x_idx(7, 2));

/// Shape B commits 46 2^17-word lanes, of which 43 can be nonzero. SP, Y, pointers and X end before lane 29.
/// Traces use lanes 30 and 32. Lanes 29, 31, 33..=42 and lane 28's spare ranges carry
/// the two copies' referenced result pages, which also contain both signature prefixes; lanes 43..=45 are zero.
pub mod b {
    use super::{SpLay, MSG_LANES, XL};
    pub const STACK_LOG: usize = 23;
    pub const ROW_LOG: usize = 18;
    pub const LANES: usize = 26;
    pub const fn at(slot: usize, r: usize) -> usize {
        r + (slot << ROW_LOG)
    }
    /// `com` of copy `c` (`2^20` words: slots `16..20` for `c = 0`, `20..24` for `c = 1`).
    pub const fn com_base(c: usize) -> usize {
        (4 + c) << 20
    }
    pub const SP_BASE: usize = at(0, 0);
    pub const Y_BASE: usize = 200 << 14;
    pub const fn stream_base(c: usize) -> usize {
        if c == 0 { at(15, 0) } else if fs6::params::B_SWAP { at(16, 0) } else { at(24, 0) }
    }
    pub const X_BASE: usize = 228 << 14;
    pub const X_LOG: usize = XL + 1;
    /// The mini-bus counts of copy `c` (each `< 8192` words, packed in `SP` sub-slot 225).
    pub const fn counts_base(c: usize) -> usize {
        (225 << 14) + 8192 * c
    }
    /// L6/C12 (`fs6::params::B_HOTWIRE`): the Hotwire lookup's pointer column, `2^HOT_M` words in the counts' place
    /// (which the lookup does not commit), aligned.
    pub const PTR_BASE: usize = counts_base(0);
    const _: () = assert!(PTR_BASE % (1 << fs6::params::HOT_M) == 0 && (1 << fs6::params::HOT_M) <= 2 * 8192);
    pub const SP: SpLay = SpLay {
        stack_log: STACK_LOG,
        sp_log: 14,
        sp_slot_log: 8,
        sp_depth: 3,
        sp_base: SP_BASE,
        y_base: Y_BASE,
        halves: 2,
        streams: [stream_base(0), stream_base(1)],
        x_base: X_BASE,
        x_log: X_LOG,
    };
    // Static layout invariants for Stage 4b tight spare-slot packing
    // Lane 29 starts after X and holds result piece 0.
    const _: () = assert!(SP.x_idx((1 << X_LOG) - 1, MSG_LANES - 1) < (29 << 17));
    const _: () = assert!(stream_base(0) == (30 << 17));
    const _: () = assert!(SP.sp_off() == 0 && SP.sp_mu() == 22 && SP.y_off(0) == 200);
    const _: () = assert!(SP.y_idx(0, 0) == 200 << 14 && SP.y_idx((1 << 14) - 1, 24) < counts_base(0));
    const _: () = assert!(counts_base(1) + 8192 <= X_BASE && X_BASE % (1 << 16) == 0);
    const _: () = assert!(SP.x_idx((1 << X_LOG) - 1, MSG_LANES - 1) < stream_base(0));
    const _: () = assert!(stream_base(0) == 15 << 18 && stream_base(0) + (1 << 18) == com_base(0));
    const _: () = assert!(com_base(0) == 4 << 20 && com_base(1) == 5 << 20);
    const _: () = assert!(!fs6::params::B_SWAP || stream_base(1) == 32 << 17);
    const _: () = assert!(fs6::params::B_SWAP || stream_base(1) + (1 << 18) == at(LANES - 1, 0));

    pub const RESULT_RUNS: [(usize, usize, usize); 340] = [
        (13, 37376, 37504), (12, 37440, 37568), (11, 37472, 37600), (10, 37488, 37616), (9, 37496, 37624),
        (8, 37500, 37628), (8, 45388, 45420), (13, 40256, 40320), (10, 40208, 40720), (9, 40216, 40728),
        (9, 45384, 45416), (11, 45952, 45968), (12, 45504, 45536), (13, 40384, 40448), (10, 29456, 29504),
        (9, 29464, 29512), (9, 46288, 46292), (7, 45056, 45120), (7, 43889, 43891), (8, 46528, 46530),
        (9, 46448, 46452), (10, 46256, 46264), (12, 45440, 45472), (12, 40224, 40736), (11, 29520, 29536),
        (10, 43408, 43416), (8, 43760, 43764), (7, 45058, 45122), (7, 43763, 43767), (9, 46440, 46444),
        (11, 45920, 45936), (9, 46432, 46436), (8, 46524, 46526), (7, 45118, 45182), (7, 43893, 43895),
        (7, 46574, 46575), (7, 43924, 43925), (7, 43926, 43927), (7, 46572, 46573), (9, 46424, 46428),
        (11, 45888, 45904), (10, 46240, 46248), (9, 46416, 46420), (7, 46566, 46567), (7, 43897, 43899),
        (8, 46520, 46522), (15, 35840, 36096), (14, 37632, 37760), (13, 40512, 40576), (9, 29552, 29568),
        (9, 46280, 46284), (10, 45104, 45168), (9, 45984, 45992), (9, 46408, 46412), (10, 46224, 46232),
        (12, 42240, 42272), (9, 40640, 40768), (8, 45116, 45180), (7, 46176, 46184), (7, 40647, 40775),
        (10, 45856, 45872), (11, 45088, 45152), (12, 40672, 40800), (7, 43888, 43890), (7, 45057, 45121),
        (7, 43762, 43766), (7, 45059, 45123), (9, 45060, 45124), (10, 45064, 45128), (11, 45072, 45136),
        (11, 40656, 40784), (10, 29560, 29576), (9, 39688, 39816), (8, 40644, 40772), (7, 43892, 43894),
        (7, 45119, 45183), (13, 40832, 40896), (12, 42304, 42336), (11, 29584, 29600), (10, 40648, 40776),
        (10, 45864, 45880), (11, 29616, 29632), (9, 43776, 43780), (9, 46400, 46404), (10, 46208, 46216),
        (11, 29648, 29664), (7, 43928, 43929), (7, 46570, 46571), (7, 43930, 43931), (7, 46568, 46569),
        (9, 46392, 46396), (10, 46192, 46200), (11, 29680, 43008), (8, 42372, 42404), (8, 45826, 45842),
        (9, 45828, 45844), (10, 45832, 45848), (11, 43024, 43040), (10, 43424, 43432), (9, 43784, 43788),
        (7, 43932, 43933), (7, 43896, 43898), (8, 43556, 43564), (8, 42368, 42400), (7, 46178, 46186),
        (7, 42371, 42403), (8, 45824, 45840), (7, 46180, 46188), (7, 42375, 42407), (10, 45376, 45408),
        (11, 42384, 42416), (10, 43440, 43448), (7, 40646, 40774), (7, 46177, 46185), (7, 42370, 42402),
        (7, 46179, 46187), (7, 42374, 42406), (7, 46181, 46189), (7, 43802, 43806), (7, 46183, 46191),
        (9, 43744, 43752), (8, 42708, 42740), (7, 42462, 42494), (7, 45799, 45815), (10, 45800, 45816),
        (11, 43056, 43072), (10, 43456, 43464), (9, 43792, 43796), (7, 43934, 43935), (7, 43558, 43566),
        (8, 40204, 40716), (10, 43472, 43480), (8, 43800, 43804), (7, 46182, 46190), (7, 43803, 43807),
        (9, 46384, 46388), (10, 43488, 43496), (9, 43808, 43812), (9, 46376, 46380), (7, 43936, 43937),
        (7, 46562, 46563), (7, 43938, 43939), (7, 46560, 46561), (7, 43940, 43941), (7, 46558, 46559),
        (7, 43942, 43943), (7, 46556, 46557), (7, 43944, 43945), (7, 46554, 46555), (7, 43946, 43947),
        (7, 46552, 46553), (9, 46368, 46372), (10, 43504, 43512), (10, 46160, 46168), (11, 42432, 42464),
        (10, 42448, 42480), (9, 42456, 42488), (8, 42460, 42492), (7, 45798, 45814), (7, 42463, 42495),
        (11, 43088, 43104), (9, 43816, 43820), (7, 43948, 43949), (7, 46550, 46551), (8, 46508, 46510),
        (10, 46144, 46152), (11, 43120, 43136), (11, 45760, 45776), (14, 37888, 38016), (8, 43900, 43902),
        (8, 46504, 46506), (9, 46360, 46364), (10, 46128, 46136), (11, 43152, 43168), (10, 43520, 43528),
        (7, 43950, 43951), (7, 46548, 46549), (8, 46500, 46502), (9, 46352, 46356), (11, 43184, 43200),
        (13, 44928, 44992), (14, 38144, 38272), (14, 38400, 38528), (13, 40960, 41024), (12, 42496, 42528),
        (10, 43536, 43544), (7, 43952, 43953), (7, 42706, 42738), (8, 46496, 46498), (9, 46344, 46348),
        (11, 45728, 45744), (13, 41088, 41152), (12, 42560, 42592), (11, 43216, 43232), (9, 43552, 43560),
        (8, 46516, 46518), (7, 46564, 46565), (7, 43559, 43567), (10, 46112, 46120), (12, 42624, 42656),
        (11, 43248, 43264), (10, 43568, 43576), (8, 43904, 43906), (8, 39692, 39820), (8, 43748, 43756),
        (8, 46338, 46342), (11, 42688, 42720), (8, 42704, 42736), (7, 46546, 46547), (7, 42707, 42739),
        (8, 45796, 45812), (8, 42710, 42742), (10, 46000, 46008), (10, 42376, 42408), (9, 40220, 40732),
        (8, 37502, 37630), (8, 45390, 45422), (11, 45392, 45424), (8, 43908, 43910), (8, 46488, 46490),
        (9, 43824, 43828), (10, 43584, 43592), (10, 43600, 43608), (7, 43954, 43955), (7, 46544, 46545),
        (8, 46484, 46486), (9, 46328, 46332), (12, 42752, 42784), (13, 41216, 41280), (14, 38656, 38784),
        (14, 38912, 39040), (13, 41344, 41408), (11, 43280, 43296), (10, 43616, 43624), (10, 46096, 46104),
        (12, 45312, 45344), (8, 43912, 43914), (8, 46480, 46482), (7, 46542, 46543), (7, 43956, 43957),
        (8, 43916, 43918), (10, 43632, 43640), (10, 43648, 43656), (10, 46080, 46088), (12, 42816, 42848),
        (13, 41472, 41536), (14, 39168, 39296), (15, 36352, 36608), (12, 42880, 42912), (9, 43832, 43836),
        (9, 46320, 46324), (10, 46064, 46072), (11, 45696, 45712), (13, 44800, 44864), (14, 44288, 44416),
        (10, 40192, 40704), (9, 40200, 40712), (8, 46512, 46514), (8, 40206, 40718), (11, 45664, 45680),
        (12, 45248, 45280), (13, 44672, 44736), (14, 44032, 44160), (16, 29696, 30208), (16, 31744, 32256),
        (16, 33792, 34304), (16, 34816, 35328), (14, 39424, 39552), (13, 41600, 41664), (12, 42944, 42976),
        (10, 43664, 43672), (7, 43958, 43959), (7, 46540, 46541), (8, 46476, 46478), (9, 46312, 46316),
        (10, 43680, 43688), (7, 43960, 43961), (7, 46538, 46539), (8, 46472, 46474), (9, 46304, 46308),
        (12, 28832, 28864), (9, 43840, 43844), (8, 43920, 43922), (8, 46468, 46470), (10, 46048, 46056),
        (11, 45632, 45648), (12, 28896, 28928), (7, 43962, 43963), (7, 46536, 46537), (8, 46464, 46466),
        (9, 46296, 46300), (10, 46032, 46040), (11, 45600, 45616), (11, 43312, 43328), (9, 43848, 43852),
        (9, 29468, 29516), (10, 43696, 43704), (9, 43856, 43860), (7, 43964, 43965), (7, 46534, 46535),
        (8, 46460, 46462), (10, 43712, 43720), (11, 45568, 45584), (13, 41728, 41792), (15, 36864, 37120),
        (11, 43344, 43360), (9, 43864, 43868), (7, 43966, 43967), (7, 46532, 46533), (8, 46456, 46458),
        (10, 46016, 46024), (12, 28960, 28992), (13, 41856, 41920), (13, 41984, 42048), (12, 29024, 29056),
        (11, 43376, 43392), (10, 43728, 43736), (10, 42712, 42744), (10, 39680, 39808), (9, 45112, 45176),
        (8, 46492, 46494), (8, 39694, 39822), (11, 39696, 39824), (12, 39712, 39840), (13, 39744, 39872),
        (12, 29088, 29120), (9, 43872, 43876), (9, 29556, 29572), (9, 43880, 43884), (9, 46272, 46276),
        (9, 43768, 43772), (9, 45988, 45996), (9, 45792, 45808), (8, 46336, 46340), (8, 43750, 43758),
        (13, 42112, 42176), (14, 39936, 40064), (12, 29152, 29472), (12, 45184, 45216), (13, 44544, 44608),
    ];

    pub const PAGE_LOG: usize = 7;
    pub const TRACE_TAIL_PAGE: usize = 544;
    const fn result_pages() -> [[usize; 2]; 7680] {
        let mut pages = [[0; 2]; 7680];
        let mut assigned = [false; 46 * 1024];
        let mut begin = 0;
        let mut index = 0;
        while index < RESULT_RUNS.len() {
            let (log, first, second) = RESULT_RUNS[index];
            assert!(log >= PAGE_LOG && log <= 16);
            let count = 1 << (log - PAGE_LOG);
            assert!(begin % count == 0 && first % count == 0 && second % count == 0);
            let mut delta = 0;
            while delta < count {
                let pair = [first + delta, second + delta];
                let mut copy = 0;
                while copy < 2 {
                    let page = pair[copy];
                    let (lane, at) = (page / 1024, page % 1024);
                    assert!(matches!(lane, 29 | 31 | 33..=45)
                        || (lane == 28 && ((at >= 160 && at < 512) || at >= 784)));
                    assert!(!assigned[page]);
                    assigned[page] = true;
                    copy += 1;
                }
                pages[begin + delta] = pair;
                delta += 1;
            }
            begin += count;
            index += 1;
        }
        assert!(begin == pages.len());
        pages
    }

    static RESULT_PAGES: [[usize; 2]; 7680] = result_pages();

    pub fn com_pos(c: usize, y: usize) -> Option<usize> {
        if !fs6::params::B_SWAP {
            return Some(com_base(c) + y);
        }
        RESULT_PAGES.get(y >> PAGE_LOG).map(|pair| (pair[c] << PAGE_LOG) + (y & ((1 << PAGE_LOG) - 1)))
    }

    /// The signatures start halfway into each copy of piece 7. Only 1194 words are prescribed.
    /// The unused flat-stream suffix aliases the existing stack words beyond those prefixes.
    pub const SIG_LANE: usize = (39 << 17) + (1 << 15);
    pub const fn stream_pos(c: usize, w: usize) -> Option<usize> {
        if !fs6::params::B_SWAP || w < (1 << 17) {
            Some(stream_base(c) + w)
        } else if w < (1 << 17) + (1 << 16) {
            Some(SIG_LANE + (c << 16) + (w - (1 << 17)))
        } else {
            None
        }
    }

    /// The stack word of shape B that holds what a P17 node step keeps at stack word `i17` of copy `c`'s child
    /// (`T`/`com`, `STREAM`, `Y`, the mini-bus counts, `X`; SPEC-B §3.1). Panics on any other P17 word, and (l33)
    /// on an unreferenced word with no place.
    pub fn reloc(c: usize, i17: usize) -> usize {
        reloc_opt(c, i17).unwrap_or_else(|| panic!("P17 stack word {i17} of copy {c} has no shape-B place (l33)"))
    }

    /// [`reloc`], with `None` for the l33 words that have no place (they are zero in the assignment).
    pub fn reloc_opt(c: usize, i17: usize) -> Option<usize> {
        use super::P17_PLACE as P;
        assert!(c < 2);
        let (slot, w) = (i17 >> P.row_log, i17 & ((1 << P.row_log) - 1));
        if i17 >= P.stub_com && i17 < P.stub_com + (1 << 20) {
            com_pos(c, i17 - P.stub_com)
        } else if slot == P.slot_stream {
            stream_pos(c, w)
        } else {
            Some(reloc_fixed(c, i17))
        }
    }

    fn reloc_fixed(c: usize, i17: usize) -> usize {
        use super::P17_PLACE as P;
        let (slot, w) = (i17 >> P.row_log, i17 & ((1 << P.row_log) - 1));
        if slot == P.slot_y {
            // P17: row + 2^13·lane
            let (row, lane) = (w & 8191, w >> 13);
            SP.y_idx(row + 8192 * c, lane)
        } else if i17 >= P.mb_lo && i17 < P.mb_hi {
            assert!(i17 - P.mb_lo < 8192, "a P17 mini-bus count word inside the first 8192");
            counts_base(c) + (i17 - P.mb_lo)
        } else if i17 >= P.x_base && i17 < P.x_base + (MSG_LANES << XL) {
            let (i, lane) = (w & ((1 << XL) - 1), w >> XL);
            SP.x_idx(i + (c << XL), lane)
        } else {
            panic!("P17 stack word {i17} (slot {slot}) has no shape-B place")
        }
    }

    // C27 (review 1): the result runs use lane 28 from page 160 of 128 words, directly after the pointer column
    // (`2^HOT_M` words from `PTR_BASE`). The mini-bus build would copy 8,192 count words per copy there instead, so
    // the swap layout is only for the one-hot lookup with at most 2^12 pointer words.
    const _: () = assert!(!fs6::params::B_SWAP || (fs6::params::B_HOTWIRE && PTR_BASE + (1 << fs6::params::HOT_M) <= (28 << 17) + (160 << PAGE_LOG)));
}
