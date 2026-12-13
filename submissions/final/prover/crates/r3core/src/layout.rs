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
/// `Msg(x, l)` is `STREAM_t` word `17x' + l` below `msg_rows`, zero from there to `split = 2^13 − 2^xl`, else
/// `X(x' − split + 2^xl·t, l)` (`msg_rows = split` at P17; C41, shape B: `msg_rows = 4096`, so the rows from 4096 to
/// the split absorb zero whatever the trace lanes hold from stream word 69,632 on; Lean `Lvm6PhBSp.mOfB`).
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
    /// The rows of a half (from 0) whose message is the stream's; the rows from here to `split` absorb zero.
    pub msg_rows: usize,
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
    /// The stack word `Msg(x, l)` reads (`None`: the message is zero).
    pub const fn msg_idx(&self, x: usize, lane: usize) -> Option<usize> {
        let (t, xp) = (x >> HALF_LOG, x & ((1 << HALF_LOG) - 1));
        if xp < self.msg_rows {
            Some(self.m_idx(t, xp, lane))
        } else if xp < SPLIT {
            None
        } else {
            Some(self.x_idx(xp - SPLIT + (t << XL), lane))
        }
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
    msg_rows: SPLIT,
};
// the generic forms are the constants' at P17 (and P18)
const _: () = assert!(SP17.sp_mu() == SP_MU && SP17.sp_off() == SP_OFF && SP17.rows() == SP_ROWS);
const _: () = assert!(SP17.sp_idx(5, 7) == sp_idx(5, 7) && SP17.y_idx(9, 3) == y_idx(9, 3) && SP17.y_off(4) == y_off(4));
const _: () = assert!(matches!(SP17.msg_idx(100, 3), Some(i) if i == m_idx(100, 3)) && matches!(SP17.msg_idx(SPLIT + 7, 2), Some(i) if i == x_idx(7, 2)));

/// Shape B commits 46 2^17-word lanes, of which 41 can be nonzero (C41). SP, Y, pointers and X end before lane 29.
/// Traces use lanes 30 and 32 below stream word 69,632. Lanes 29, 31, 33..=40, lane 28's spare ranges and the trace
/// lanes' tails carry the two copies' referenced result pages, which also contain both signature prefixes; lanes
/// 41..=45 are zero.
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
        msg_rows: MSG_ROWS,
    };
    /// C41: the rows of a half that absorb the child's trace; the rows from here to the split absorb zero, so the
    /// trace lanes are free from stream word `17·4096 = 69,632`.
    pub const MSG_ROWS: usize = if fs6::params::B_SWAP { 4096 } else { super::SPLIT };
    const _: () = assert!(MSG_ROWS >= fs6::params::SHAPE.trace_rows && MSG_ROWS <= super::SPLIT);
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

    pub const RESULT_RUNS: [(usize, usize, usize); 3970] = [
        (14, 236544, 250880), (13, 230912, 236032), (7, 321616, 321624), (7, 354496, 354504), (7, 325712, 325720),
        (7, 354560, 354568), (7, 321632, 321640), (7, 354512, 354520), (7, 321648, 321656), (7, 354576, 354584),
        (7, 325728, 325736), (7, 354528, 354536), (7, 334400, 334408), (7, 354592, 354600), (7, 325744, 325752),
        (7, 354544, 354552), (7, 334416, 334424), (7, 354608, 354616), (7, 307968, 307976), (7, 354624, 354632),
        (7, 308032, 308040), (7, 354688, 354696), (7, 307984, 307992), (7, 354640, 354648), (7, 308048, 308056),
        (7, 354704, 354712), (7, 308000, 308008), (7, 354656, 354664), (7, 308064, 308072), (7, 354720, 354728),
        (7, 308016, 308024), (7, 354672, 354680), (7, 308080, 308088), (7, 354736, 354744), (7, 308096, 308104),
        (7, 354752, 354760), (7, 308160, 308168), (7, 354816, 354824), (7, 308112, 308120), (7, 354768, 354776),
        (7, 308176, 308184), (7, 354832, 354840), (7, 308128, 308136), (7, 354784, 354792), (7, 308192, 308200),
        (7, 354848, 354856), (7, 308144, 308152), (7, 354800, 354808), (7, 308208, 308216), (7, 354864, 354872),
        (7, 308224, 308232), (7, 354880, 354888), (7, 308288, 308296), (7, 354944, 354952), (7, 308240, 308248),
        (7, 354896, 354904), (7, 308304, 308312), (7, 354960, 354968), (7, 308256, 308264), (7, 354912, 354920),
        (7, 308320, 308328), (7, 354976, 354984), (7, 308272, 308280), (7, 354928, 354936), (7, 308336, 308344),
        (7, 354992, 355000), (7, 307648, 307656), (7, 357376, 357384), (7, 307680, 307688), (7, 355008, 355016),
        (7, 307664, 307672), (7, 357392, 357400), (7, 307696, 307704), (7, 355024, 355032), (7, 334656, 334664),
        (7, 362944, 362952), (7, 334672, 334680), (7, 355040, 355048), (8, 333888, 333904), (5, 321612, 321614),
        (4, 325708, 325709), (4, 362976, 362977), (6, 362992, 362996), (7, 355056, 355064), (5, 303104, 303106),
        (4, 302208, 302209), (4, 350208, 350209), (5, 303168, 303170), (4, 302240, 302241), (4, 350240, 350241),
        (5, 303136, 303138), (4, 302224, 302225), (4, 350224, 350225), (5, 303200, 303202), (4, 302256, 302257),
        (4, 350256, 350257), (5, 303120, 303122), (4, 302212, 302213), (4, 350212, 350213), (5, 303184, 303186),
        (4, 302244, 302245), (4, 350244, 350245), (5, 303152, 303154), (4, 302228, 302229), (4, 350228, 350229),
        (5, 303216, 303218), (4, 302260, 302261), (4, 350260, 350261), (5, 303108, 303110), (4, 302210, 302211),
        (4, 350210, 350211), (5, 303172, 303174), (4, 302242, 302243), (4, 350242, 350243), (5, 303140, 303142),
        (4, 302226, 302227), (4, 350226, 350227), (5, 303204, 303206), (4, 302258, 302259), (4, 350258, 350259),
        (5, 303124, 303126), (4, 302214, 302215), (4, 350214, 350215), (5, 303188, 303190), (4, 302246, 302247),
        (4, 350246, 350247), (5, 303156, 303158), (4, 302230, 302231), (4, 350230, 350231), (5, 303220, 303222),
        (4, 302262, 302263), (4, 350262, 350263), (5, 303112, 303114), (4, 302216, 302217), (4, 350216, 350217),
        (5, 303176, 303178), (4, 302248, 302249), (4, 350248, 350249), (5, 303144, 303146), (4, 302232, 302233),
        (4, 350232, 350233), (5, 303208, 303210), (4, 302264, 302265), (4, 350264, 350265), (5, 303128, 303130),
        (4, 302220, 302221), (4, 350220, 350221), (5, 303192, 303194), (4, 302252, 302253), (4, 350252, 350253),
        (5, 303160, 303162), (4, 302236, 302237), (4, 350236, 350237), (5, 303224, 303226), (4, 302268, 302269),
        (4, 350268, 350269), (5, 303116, 303118), (4, 302218, 302219), (4, 350218, 350219), (5, 303180, 303182),
        (4, 302250, 302251), (4, 350250, 350251), (5, 303148, 303150), (4, 302234, 302235), (4, 350234, 350235),
        (5, 303212, 303214), (4, 302266, 302267), (4, 350266, 350267), (5, 303132, 303134), (4, 302222, 302223),
        (4, 350222, 350223), (5, 303196, 303198), (4, 302254, 302255), (4, 350254, 350255), (5, 303164, 303166),
        (4, 302238, 302239), (4, 350238, 350239), (5, 303228, 303230), (4, 302270, 302271), (4, 350270, 350271),
        (5, 303296, 303298), (4, 302272, 302273), (4, 350272, 350273), (5, 303360, 303362), (4, 302304, 302305),
        (4, 350304, 350305), (5, 303424, 303426), (4, 302336, 302337), (4, 350336, 350337), (5, 303488, 303490),
        (4, 302368, 302369), (4, 350368, 350369), (5, 303328, 303330), (4, 302276, 302277), (4, 350276, 350277),
        (5, 303392, 303394), (4, 302308, 302309), (4, 350308, 350309), (5, 303456, 303458), (4, 302340, 302341),
        (4, 350340, 350341), (5, 303520, 303522), (4, 302372, 302373), (4, 350372, 350373), (5, 303300, 303302),
        (4, 302274, 302275), (4, 350274, 350275), (5, 303364, 303366), (4, 302306, 302307), (4, 350306, 350307),
        (5, 303428, 303430), (4, 302338, 302339), (4, 350338, 350339), (5, 303492, 303494), (4, 302370, 302371),
        (4, 350370, 350371), (5, 303332, 303334), (4, 302278, 302279), (4, 350278, 350279), (5, 303396, 303398),
        (4, 302310, 302311), (4, 350310, 350311), (5, 303460, 303462), (4, 302342, 302343), (4, 350342, 350343),
        (5, 303524, 303526), (4, 302374, 302375), (4, 350374, 350375), (5, 303304, 303306), (4, 302280, 302281),
        (4, 350280, 350281), (5, 303368, 303370), (4, 302312, 302313), (4, 350312, 350313), (5, 303432, 303434),
        (4, 302344, 302345), (4, 350344, 350345), (5, 303496, 303498), (4, 302376, 302377), (4, 350376, 350377),
        (5, 303336, 303338), (4, 302284, 302285), (4, 350284, 350285), (5, 303400, 303402), (4, 302316, 302317),
        (4, 350316, 350317), (5, 303464, 303466), (4, 302348, 302349), (4, 350348, 350349), (5, 303528, 303530),
        (4, 302380, 302381), (4, 350380, 350381), (5, 303308, 303310), (4, 302282, 302283), (4, 350282, 350283),
        (5, 303372, 303374), (4, 302314, 302315), (4, 350314, 350315), (5, 303436, 303438), (4, 302346, 302347),
        (4, 350346, 350347), (5, 303500, 303502), (4, 302378, 302379), (4, 350378, 350379), (5, 303340, 303342),
        (4, 302286, 302287), (4, 350286, 350287), (5, 303404, 303406), (4, 302318, 302319), (4, 350318, 350319),
        (5, 303468, 303470), (4, 302350, 302351), (4, 350350, 350351), (5, 303532, 303534), (4, 302382, 302383),
        (4, 350382, 350383), (5, 303312, 303314), (4, 302288, 302289), (4, 350288, 350289), (5, 303376, 303378),
        (4, 302320, 302321), (4, 350320, 350321), (5, 303440, 303442), (4, 302352, 302353), (4, 350352, 350353),
        (5, 303504, 303506), (4, 302384, 302385), (4, 350384, 350385), (5, 303344, 303346), (4, 302292, 302293),
        (4, 350292, 350293), (5, 303408, 303410), (4, 302324, 302325), (4, 350324, 350325), (5, 303472, 303474),
        (4, 302356, 302357), (4, 350356, 350357), (5, 303536, 303538), (4, 302388, 302389), (4, 350388, 350389),
        (5, 303316, 303318), (4, 302290, 302291), (4, 350290, 350291), (5, 303380, 303382), (4, 302322, 302323),
        (4, 350322, 350323), (5, 303444, 303446), (4, 302354, 302355), (4, 350354, 350355), (5, 303508, 303510),
        (4, 302386, 302387), (4, 350386, 350387), (5, 303348, 303350), (4, 302294, 302295), (4, 350294, 350295),
        (5, 303412, 303414), (4, 302326, 302327), (4, 350326, 350327), (5, 303476, 303478), (4, 302358, 302359),
        (4, 350358, 350359), (5, 303540, 303542), (4, 302390, 302391), (4, 350390, 350391), (5, 303320, 303322),
        (4, 302296, 302297), (4, 350296, 350297), (5, 303384, 303386), (4, 302328, 302329), (4, 350328, 350329),
        (5, 303448, 303450), (4, 302360, 302361), (4, 350360, 350361), (5, 303512, 303514), (4, 302392, 302393),
        (4, 350392, 350393), (5, 303352, 303354), (4, 302300, 302301), (4, 350300, 350301), (5, 303416, 303418),
        (4, 302332, 302333), (4, 350332, 350333), (5, 303480, 303482), (4, 302364, 302365), (4, 350364, 350365),
        (5, 303544, 303546), (4, 302396, 302397), (4, 350396, 350397), (5, 303324, 303326), (4, 302298, 302299),
        (4, 350298, 350299), (5, 303388, 303390), (4, 302330, 302331), (4, 350330, 350331), (5, 303452, 303454),
        (4, 302362, 302363), (4, 350362, 350363), (5, 303516, 303518), (4, 302394, 302395), (4, 350394, 350395),
        (5, 303356, 303358), (4, 302302, 302303), (4, 350302, 350303), (5, 303420, 303422), (4, 302334, 302335),
        (4, 350334, 350335), (5, 303484, 303486), (4, 302366, 302367), (4, 350366, 350367), (5, 303548, 303550),
        (4, 302398, 302399), (4, 350398, 350399), (5, 303040, 303042), (4, 334848, 334849), (4, 363072, 363073),
        (5, 303056, 303058), (4, 334856, 334857), (4, 363080, 363081), (5, 303072, 303074), (4, 334864, 334865),
        (4, 363088, 363089), (5, 303088, 303090), (4, 334872, 334873), (4, 363096, 363097), (5, 303048, 303050),
        (4, 334852, 334853), (4, 363076, 363077), (5, 303064, 303066), (4, 334860, 334861), (4, 363084, 363085),
        (5, 303080, 303082), (4, 334868, 334869), (4, 363092, 363093), (5, 303096, 303098), (4, 334876, 334877),
        (4, 363100, 363101), (5, 303044, 303046), (4, 334850, 334851), (4, 363074, 363075), (5, 303060, 303062),
        (4, 334858, 334859), (4, 363082, 363083), (5, 303076, 303078), (4, 334866, 334867), (4, 363090, 363091),
        (5, 303092, 303094), (4, 334874, 334875), (4, 363098, 363099), (5, 303052, 303054), (4, 334854, 334855),
        (4, 363078, 363079), (5, 303068, 303070), (4, 334862, 334863), (4, 363086, 363087), (5, 303084, 303086),
        (4, 334870, 334871), (4, 363094, 363095), (5, 303100, 303102), (4, 334878, 334879), (4, 363102, 363103),
        (5, 334880, 334882), (4, 334896, 334897), (4, 362984, 362985), (5, 334884, 334886), (4, 334898, 334899),
        (4, 362986, 362987), (6, 334912, 334916), (4, 325710, 325711), (4, 362978, 362979), (5, 363104, 363106),
        (8, 357504, 357520), (9, 357568, 357600), (11, 346112, 346240), (12, 343040, 343296), (8, 313280, 313296),
        (5, 304704, 304706), (5, 351168, 351170), (6, 352576, 352580), (7, 355072, 355080), (8, 313344, 313360),
        (5, 304708, 304710), (5, 351172, 351174), (6, 352584, 352588), (7, 355088, 355096), (8, 313408, 313424),
        (5, 304712, 304714), (5, 351176, 351178), (6, 352592, 352596), (7, 355104, 355112), (8, 313472, 313488),
        (5, 304716, 304718), (5, 351180, 351182), (6, 352600, 352604), (7, 355120, 355128), (8, 313536, 313552),
        (5, 304720, 304722), (5, 351184, 351186), (6, 352640, 352644), (7, 355136, 355144), (8, 313600, 313616),
        (5, 304724, 304726), (5, 351188, 351190), (6, 352648, 352652), (7, 355152, 355160), (8, 313664, 313680),
        (5, 304728, 304730), (5, 351192, 351194), (6, 352656, 352660), (7, 355168, 355176), (8, 313728, 313744),
        (5, 304732, 304734), (5, 351196, 351198), (6, 352664, 352668), (7, 355184, 355192), (8, 313312, 313328),
        (5, 304736, 304738), (5, 351200, 351202), (6, 352608, 352612), (7, 355200, 355208), (8, 313376, 313392),
        (5, 304740, 304742), (5, 351204, 351206), (6, 352616, 352620), (7, 355216, 355224), (8, 313440, 313456),
        (5, 304744, 304746), (5, 351208, 351210), (6, 352624, 352628), (7, 355232, 355240), (8, 313504, 313520),
        (5, 304748, 304750), (5, 351212, 351214), (6, 352632, 352636), (7, 355248, 355256), (8, 313568, 313584),
        (5, 304752, 304754), (5, 351216, 351218), (6, 352672, 352676), (7, 355264, 355272), (8, 313632, 313648),
        (5, 304756, 304758), (5, 351220, 351222), (6, 352680, 352684), (7, 355280, 355288), (8, 313696, 313712),
        (5, 304760, 304762), (5, 351224, 351226), (6, 352688, 352692), (7, 355296, 355304), (8, 313760, 313776),
        (5, 304764, 304766), (5, 351228, 351230), (6, 352696, 352700), (7, 355312, 355320), (8, 313792, 313808),
        (5, 304768, 304770), (5, 351232, 351234), (6, 352704, 352708), (7, 355328, 355336), (8, 313856, 313872),
        (5, 304772, 304774), (5, 351236, 351238), (6, 352712, 352716), (7, 355344, 355352), (8, 313920, 313936),
        (5, 304776, 304778), (5, 351240, 351242), (6, 352720, 352724), (7, 355360, 355368), (8, 313984, 314000),
        (5, 304780, 304782), (5, 351244, 351246), (6, 352728, 352732), (7, 355376, 355384), (8, 314048, 314064),
        (5, 304784, 304786), (5, 351248, 351250), (6, 352768, 352772), (7, 355392, 355400), (8, 314112, 314128),
        (5, 304788, 304790), (5, 351252, 351254), (6, 352776, 352780), (7, 355408, 355416), (8, 314176, 314192),
        (5, 304792, 304794), (5, 351256, 351258), (6, 352784, 352788), (7, 355424, 355432), (8, 314240, 314256),
        (5, 304796, 304798), (5, 351260, 351262), (6, 352792, 352796), (7, 355440, 355448), (8, 313824, 313840),
        (5, 304800, 304802), (5, 351264, 351266), (6, 352736, 352740), (7, 355456, 355464), (8, 313888, 313904),
        (5, 304804, 304806), (5, 351268, 351270), (6, 352744, 352748), (7, 355472, 355480), (8, 313952, 313968),
        (5, 304808, 304810), (5, 351272, 351274), (6, 352752, 352756), (7, 355488, 355496), (8, 314016, 314032),
        (5, 304812, 304814), (5, 351276, 351278), (6, 352760, 352764), (7, 355504, 355512), (8, 314080, 314096),
        (5, 304816, 304818), (5, 351280, 351282), (6, 352800, 352804), (7, 355520, 355528), (8, 314144, 314160),
        (5, 304820, 304822), (5, 351284, 351286), (6, 352808, 352812), (7, 355536, 355544), (8, 314208, 314224),
        (5, 304824, 304826), (5, 351288, 351290), (6, 352816, 352820), (7, 355552, 355560), (8, 314272, 314288),
        (5, 304828, 304830), (5, 351292, 351294), (6, 352824, 352828), (7, 355568, 355576), (8, 314304, 314320),
        (5, 304832, 304834), (5, 351296, 351298), (6, 352832, 352836), (7, 355584, 355592), (8, 314368, 314384),
        (5, 304836, 304838), (5, 351300, 351302), (6, 352840, 352844), (7, 355600, 355608), (8, 314432, 314448),
        (5, 304840, 304842), (5, 351304, 351306), (6, 352848, 352852), (7, 355616, 355624), (8, 314496, 314512),
        (5, 304844, 304846), (5, 351308, 351310), (6, 352856, 352860), (7, 355632, 355640), (8, 314560, 314576),
        (5, 304848, 304850), (5, 351312, 351314), (6, 352896, 352900), (7, 355648, 355656), (8, 314624, 314640),
        (5, 304852, 304854), (5, 351316, 351318), (6, 352904, 352908), (7, 355664, 355672), (8, 314688, 314704),
        (5, 304856, 304858), (5, 351320, 351322), (6, 352912, 352916), (7, 355680, 355688), (8, 314752, 314768),
        (5, 304860, 304862), (5, 351324, 351326), (6, 352920, 352924), (7, 355696, 355704), (8, 314336, 314352),
        (5, 304864, 304866), (5, 351328, 351330), (6, 352864, 352868), (7, 355712, 355720), (8, 314400, 314416),
        (5, 304868, 304870), (5, 351332, 351334), (6, 352872, 352876), (7, 355728, 355736), (8, 314464, 314480),
        (5, 304872, 304874), (5, 351336, 351338), (6, 352880, 352884), (7, 355744, 355752), (8, 314528, 314544),
        (5, 304876, 304878), (5, 351340, 351342), (6, 352888, 352892), (7, 355760, 355768), (8, 314592, 314608),
        (5, 304880, 304882), (5, 351344, 351346), (6, 352928, 352932), (7, 355776, 355784), (8, 314656, 314672),
        (5, 304884, 304886), (5, 351348, 351350), (6, 352936, 352940), (7, 355792, 355800), (8, 314720, 314736),
        (5, 304888, 304890), (5, 351352, 351354), (6, 352944, 352948), (7, 355808, 355816), (8, 314784, 314800),
        (5, 304892, 304894), (5, 351356, 351358), (6, 352952, 352956), (7, 355824, 355832), (8, 314816, 314832),
        (5, 304896, 304898), (5, 351360, 351362), (6, 352960, 352964), (7, 355840, 355848), (8, 314880, 314896),
        (5, 304900, 304902), (5, 351364, 351366), (6, 352968, 352972), (7, 355856, 355864), (8, 314944, 314960),
        (5, 304904, 304906), (5, 351368, 351370), (6, 352976, 352980), (7, 355872, 355880), (8, 315008, 315024),
        (5, 304908, 304910), (5, 351372, 351374), (6, 352984, 352988), (7, 355888, 355896), (8, 315072, 315088),
        (5, 304912, 304914), (5, 351376, 351378), (6, 353024, 353028), (7, 355904, 355912), (8, 315136, 315152),
        (5, 304916, 304918), (5, 351380, 351382), (6, 353032, 353036), (7, 355920, 355928), (8, 315200, 315216),
        (5, 304920, 304922), (5, 351384, 351386), (6, 353040, 353044), (7, 355936, 355944), (8, 315264, 315280),
        (5, 304924, 304926), (5, 351388, 351390), (6, 353048, 353052), (7, 355952, 355960), (8, 314848, 314864),
        (5, 304928, 304930), (5, 351392, 351394), (6, 352992, 352996), (7, 355968, 355976), (8, 314912, 314928),
        (5, 304932, 304934), (5, 351396, 351398), (6, 353000, 353004), (7, 355984, 355992), (8, 314976, 314992),
        (5, 304936, 304938), (5, 351400, 351402), (6, 353008, 353012), (7, 356000, 356008), (8, 315040, 315056),
        (5, 304940, 304942), (5, 351404, 351406), (6, 353016, 353020), (7, 356016, 356024), (8, 315104, 315120),
        (5, 304944, 304946), (5, 351408, 351410), (6, 353056, 353060), (7, 356032, 356040), (8, 315168, 315184),
        (5, 304948, 304950), (5, 351412, 351414), (6, 353064, 353068), (7, 356048, 356056), (8, 315232, 315248),
        (5, 304952, 304954), (5, 351416, 351418), (6, 353072, 353076), (7, 356064, 356072), (8, 315296, 315312),
        (5, 304956, 304958), (5, 351420, 351422), (6, 353080, 353084), (7, 356080, 356088), (8, 315328, 315344),
        (5, 304960, 304962), (5, 351424, 351426), (6, 353088, 353092), (7, 356096, 356104), (8, 315392, 315408),
        (5, 304964, 304966), (5, 351428, 351430), (6, 353096, 353100), (7, 356112, 356120), (8, 315456, 315472),
        (5, 304968, 304970), (5, 351432, 351434), (6, 353104, 353108), (7, 356128, 356136), (8, 315520, 315536),
        (5, 304972, 304974), (5, 351436, 351438), (6, 353112, 353116), (7, 356144, 356152), (8, 315584, 315600),
        (5, 304976, 304978), (5, 351440, 351442), (6, 353152, 353156), (7, 356160, 356168), (8, 315648, 315664),
        (5, 304980, 304982), (5, 351444, 351446), (6, 353160, 353164), (7, 356176, 356184), (8, 315712, 315728),
        (5, 304984, 304986), (5, 351448, 351450), (6, 353168, 353172), (7, 356192, 356200), (8, 315776, 315792),
        (5, 304988, 304990), (5, 351452, 351454), (6, 353176, 353180), (7, 356208, 356216), (8, 315360, 315376),
        (5, 304992, 304994), (5, 351456, 351458), (6, 353120, 353124), (7, 356224, 356232), (8, 315424, 315440),
        (5, 304996, 304998), (5, 351460, 351462), (6, 353128, 353132), (7, 356240, 356248), (8, 315488, 315504),
        (5, 305000, 305002), (5, 351464, 351466), (6, 353136, 353140), (7, 356256, 356264), (8, 315552, 315568),
        (5, 305004, 305006), (5, 351468, 351470), (6, 353144, 353148), (7, 356272, 356280), (8, 315616, 315632),
        (5, 305008, 305010), (5, 351472, 351474), (6, 353184, 353188), (7, 356288, 356296), (8, 315680, 315696),
        (5, 305012, 305014), (5, 351476, 351478), (6, 353192, 353196), (7, 356304, 356312), (8, 315744, 315760),
        (5, 305016, 305018), (5, 351480, 351482), (6, 353200, 353204), (7, 356320, 356328), (8, 315808, 315824),
        (5, 305020, 305022), (5, 351484, 351486), (6, 353208, 353212), (7, 356336, 356344), (8, 315840, 315856),
        (5, 305024, 305026), (5, 351488, 351490), (6, 353216, 353220), (7, 356352, 356360), (8, 315904, 315920),
        (5, 305028, 305030), (5, 351492, 351494), (6, 353224, 353228), (7, 356368, 356376), (8, 315968, 315984),
        (5, 305032, 305034), (5, 351496, 351498), (6, 353232, 353236), (7, 356384, 356392), (8, 316032, 316048),
        (5, 305036, 305038), (5, 351500, 351502), (6, 353240, 353244), (7, 356400, 356408), (8, 316096, 316112),
        (5, 305040, 305042), (5, 351504, 351506), (6, 353280, 353284), (7, 356416, 356424), (8, 316160, 316176),
        (5, 305044, 305046), (5, 351508, 351510), (6, 353288, 353292), (7, 356432, 356440), (8, 316224, 316240),
        (5, 305048, 305050), (5, 351512, 351514), (6, 353296, 353300), (7, 356448, 356456), (8, 316288, 316304),
        (5, 305052, 305054), (5, 351516, 351518), (6, 353304, 353308), (7, 356464, 356472), (8, 315872, 315888),
        (5, 305056, 305058), (5, 351520, 351522), (6, 353248, 353252), (7, 356480, 356488), (8, 315936, 315952),
        (5, 305060, 305062), (5, 351524, 351526), (6, 353256, 353260), (7, 356496, 356504), (8, 316000, 316016),
        (5, 305064, 305066), (5, 351528, 351530), (6, 353264, 353268), (7, 356512, 356520), (8, 316064, 316080),
        (5, 305068, 305070), (5, 351532, 351534), (6, 353272, 353276), (7, 356528, 356536), (8, 316128, 316144),
        (5, 305072, 305074), (5, 351536, 351538), (6, 353312, 353316), (7, 356544, 356552), (8, 316192, 316208),
        (5, 305076, 305078), (5, 351540, 351542), (6, 353320, 353324), (7, 356560, 356568), (8, 316256, 316272),
        (5, 305080, 305082), (5, 351544, 351546), (6, 353328, 353332), (7, 356576, 356584), (8, 316320, 316336),
        (5, 305084, 305086), (5, 351548, 351550), (6, 353336, 353340), (7, 356592, 356600), (8, 316352, 316368),
        (5, 305088, 305090), (5, 351552, 351554), (6, 353344, 353348), (7, 356608, 356616), (8, 316416, 316432),
        (5, 305092, 305094), (5, 351556, 351558), (6, 353352, 353356), (7, 356624, 356632), (8, 316480, 316496),
        (5, 305096, 305098), (5, 351560, 351562), (6, 353360, 353364), (7, 356640, 356648), (8, 316544, 316560),
        (5, 305100, 305102), (5, 351564, 351566), (6, 353368, 353372), (7, 356656, 356664), (8, 316608, 316624),
        (5, 305104, 305106), (5, 351568, 351570), (6, 353408, 353412), (7, 356672, 356680), (8, 316672, 316688),
        (5, 305108, 305110), (5, 351572, 351574), (6, 353416, 353420), (7, 356688, 356696), (8, 316736, 316752),
        (5, 305112, 305114), (5, 351576, 351578), (6, 353424, 353428), (7, 356704, 356712), (8, 316800, 316816),
        (5, 305116, 305118), (5, 351580, 351582), (6, 353432, 353436), (7, 356720, 356728), (8, 316384, 316400),
        (5, 305120, 305122), (5, 351584, 351586), (6, 353376, 353380), (7, 356736, 356744), (8, 316448, 316464),
        (5, 305124, 305126), (5, 351588, 351590), (6, 353384, 353388), (7, 356752, 356760), (8, 316512, 316528),
        (5, 305128, 305130), (5, 351592, 351594), (6, 353392, 353396), (7, 356768, 356776), (8, 316576, 316592),
        (5, 305132, 305134), (5, 351596, 351598), (6, 353400, 353404), (7, 356784, 356792), (8, 316640, 316656),
        (5, 305136, 305138), (5, 351600, 351602), (6, 353440, 353444), (7, 356800, 356808), (8, 316704, 316720),
        (5, 305140, 305142), (5, 351604, 351606), (6, 353448, 353452), (7, 356816, 356824), (8, 316768, 316784),
        (5, 305144, 305146), (5, 351608, 351610), (6, 353456, 353460), (7, 356832, 356840), (8, 316832, 316848),
        (5, 305148, 305150), (5, 351612, 351614), (6, 353464, 353468), (7, 356848, 356856), (8, 333920, 333936),
        (5, 334928, 334930), (5, 363120, 363122), (6, 363840, 363844), (7, 357408, 357416), (8, 335168, 335184),
        (5, 334932, 334934), (5, 363124, 363126), (6, 363848, 363852), (7, 357424, 357432), (10, 358848, 360384),
        (11, 346368, 346496), (12, 230656, 235776), (10, 329088, 331392), (10, 358912, 360448), (11, 346624, 346752),
        (7, 308352, 308360), (7, 356864, 356872), (7, 308416, 308424), (7, 356928, 356936), (7, 308368, 308376),
        (7, 356880, 356888), (7, 308432, 308440), (7, 356944, 356952), (7, 308384, 308392), (7, 356896, 356904),
        (7, 308448, 308456), (7, 356960, 356968), (7, 308400, 308408), (7, 356912, 356920), (7, 308464, 308472),
        (7, 356976, 356984), (7, 308480, 308488), (7, 356992, 357000), (7, 308544, 308552), (7, 357056, 357064),
        (7, 308496, 308504), (7, 357008, 357016), (7, 308560, 308568), (7, 357072, 357080), (7, 308512, 308520),
        (7, 357024, 357032), (7, 308576, 308584), (7, 357088, 357096), (7, 308528, 308536), (7, 357040, 357048),
        (7, 308592, 308600), (7, 357104, 357112), (7, 307712, 307720), (7, 354432, 354440), (7, 307744, 307752),
        (7, 354464, 354472), (7, 307728, 307736), (7, 354448, 354456), (7, 307760, 307768), (7, 354480, 354488),
        (10, 358976, 360512), (11, 346880, 347008), (12, 343552, 343808), (5, 303552, 303554), (4, 302400, 302401),
        (4, 350400, 350401), (5, 303616, 303618), (4, 302432, 302433), (4, 350432, 350433), (5, 303680, 303682),
        (4, 302464, 302465), (4, 350464, 350465), (5, 303744, 303746), (4, 302496, 302497), (4, 350496, 350497),
        (5, 303584, 303586), (4, 302404, 302405), (4, 350404, 350405), (5, 303648, 303650), (4, 302436, 302437),
        (4, 350436, 350437), (5, 303712, 303714), (4, 302468, 302469), (4, 350468, 350469), (5, 303776, 303778),
        (4, 302500, 302501), (4, 350500, 350501), (5, 303556, 303558), (4, 302402, 302403), (4, 350402, 350403),
        (5, 303620, 303622), (4, 302434, 302435), (4, 350434, 350435), (5, 303684, 303686), (4, 302466, 302467),
        (4, 350466, 350467), (5, 303748, 303750), (4, 302498, 302499), (4, 350498, 350499), (5, 303588, 303590),
        (4, 302406, 302407), (4, 350406, 350407), (5, 303652, 303654), (4, 302438, 302439), (4, 350438, 350439),
        (5, 303716, 303718), (4, 302470, 302471), (4, 350470, 350471), (5, 303780, 303782), (4, 302502, 302503),
        (4, 350502, 350503), (5, 303560, 303562), (4, 302408, 302409), (4, 350408, 350409), (5, 303624, 303626),
        (4, 302440, 302441), (4, 350440, 350441), (5, 303688, 303690), (4, 302472, 302473), (4, 350472, 350473),
        (5, 303752, 303754), (4, 302504, 302505), (4, 350504, 350505), (5, 303592, 303594), (4, 302412, 302413),
        (4, 350412, 350413), (5, 303656, 303658), (4, 302444, 302445), (4, 350444, 350445), (5, 303720, 303722),
        (4, 302476, 302477), (4, 350476, 350477), (5, 303784, 303786), (4, 302508, 302509), (4, 350508, 350509),
        (5, 303564, 303566), (4, 302410, 302411), (4, 350410, 350411), (5, 303628, 303630), (4, 302442, 302443),
        (4, 350442, 350443), (5, 303692, 303694), (4, 302474, 302475), (4, 350474, 350475), (5, 303756, 303758),
        (4, 302506, 302507), (4, 350506, 350507), (5, 303596, 303598), (4, 302414, 302415), (4, 350414, 350415),
        (5, 303660, 303662), (4, 302446, 302447), (4, 350446, 350447), (5, 303724, 303726), (4, 302478, 302479),
        (4, 350478, 350479), (5, 303788, 303790), (4, 302510, 302511), (4, 350510, 350511), (5, 303568, 303570),
        (4, 302416, 302417), (4, 350416, 350417), (5, 303632, 303634), (4, 302448, 302449), (4, 350448, 350449),
        (5, 303696, 303698), (4, 302480, 302481), (4, 350480, 350481), (5, 303760, 303762), (4, 302512, 302513),
        (4, 350512, 350513), (5, 303600, 303602), (4, 302420, 302421), (4, 350420, 350421), (5, 303664, 303666),
        (4, 302452, 302453), (4, 350452, 350453), (5, 303728, 303730), (4, 302484, 302485), (4, 350484, 350485),
        (5, 303792, 303794), (4, 302516, 302517), (4, 350516, 350517), (5, 303572, 303574), (4, 302418, 302419),
        (4, 350418, 350419), (5, 303636, 303638), (4, 302450, 302451), (4, 350450, 350451), (5, 303700, 303702),
        (4, 302482, 302483), (4, 350482, 350483), (5, 303764, 303766), (4, 302514, 302515), (4, 350514, 350515),
        (5, 303604, 303606), (4, 302422, 302423), (4, 350422, 350423), (5, 303668, 303670), (4, 302454, 302455),
        (4, 350454, 350455), (5, 303732, 303734), (4, 302486, 302487), (4, 350486, 350487), (5, 303796, 303798),
        (4, 302518, 302519), (4, 350518, 350519), (5, 303576, 303578), (4, 302424, 302425), (4, 350424, 350425),
        (5, 303640, 303642), (4, 302456, 302457), (4, 350456, 350457), (5, 303704, 303706), (4, 302488, 302489),
        (4, 350488, 350489), (5, 303768, 303770), (4, 302520, 302521), (4, 350520, 350521), (5, 303608, 303610),
        (4, 302428, 302429), (4, 350428, 350429), (5, 303672, 303674), (4, 302460, 302461), (4, 350460, 350461),
        (5, 303736, 303738), (4, 302492, 302493), (4, 350492, 350493), (5, 303800, 303802), (4, 302524, 302525),
        (4, 350524, 350525), (5, 303580, 303582), (4, 302426, 302427), (4, 350426, 350427), (5, 303644, 303646),
        (4, 302458, 302459), (4, 350458, 350459), (5, 303708, 303710), (4, 302490, 302491), (4, 350490, 350491),
        (5, 303772, 303774), (4, 302522, 302523), (4, 350522, 350523), (5, 303612, 303614), (4, 302430, 302431),
        (4, 350430, 350431), (5, 303676, 303678), (4, 302462, 302463), (4, 350462, 350463), (5, 303740, 303742),
        (4, 302494, 302495), (4, 350494, 350495), (5, 303804, 303806), (4, 302526, 302527), (4, 350526, 350527),
        (5, 334944, 334946), (4, 334016, 334017), (4, 363872, 363873), (5, 334960, 334962), (4, 334024, 334025),
        (4, 363880, 363881), (5, 334936, 334938), (4, 334904, 334905), (4, 363112, 363113), (5, 334032, 334034),
        (4, 334908, 334909), (4, 363116, 363117), (5, 334952, 334954), (4, 334020, 334021), (4, 363876, 363877),
        (5, 334968, 334970), (4, 334028, 334029), (4, 363884, 363885), (5, 334888, 334890), (4, 334900, 334901),
        (4, 362988, 362989), (5, 334892, 334894), (4, 334902, 334903), (4, 362990, 362991), (5, 334948, 334950),
        (4, 334018, 334019), (4, 363874, 363875), (5, 334964, 334966), (4, 334026, 334027), (4, 363882, 363883),
        (5, 334940, 334942), (4, 334906, 334907), (4, 363114, 363115), (5, 334036, 334038), (4, 334910, 334911),
        (4, 363118, 363119), (5, 334956, 334958), (4, 334022, 334023), (4, 363878, 363879), (5, 334972, 334974),
        (4, 334030, 334031), (4, 363886, 363887), (6, 334920, 334924), (6, 363000, 363004), (10, 359040, 360576),
        (11, 347136, 347264), (7, 308608, 308616), (5, 303808, 303810), (4, 302528, 302529), (4, 350528, 350529),
        (6, 353472, 353476), (7, 308672, 308680), (5, 303840, 303842), (4, 302532, 302533), (4, 350532, 350533),
        (6, 353536, 353540), (7, 308624, 308632), (5, 303812, 303814), (4, 302530, 302531), (4, 350530, 350531),
        (6, 353480, 353484), (7, 308688, 308696), (5, 303844, 303846), (4, 302534, 302535), (4, 350534, 350535),
        (6, 353544, 353548), (7, 308640, 308648), (5, 303816, 303818), (4, 302536, 302537), (4, 350536, 350537),
        (6, 353488, 353492), (7, 308704, 308712), (5, 303848, 303850), (4, 302540, 302541), (4, 350540, 350541),
        (6, 353552, 353556), (7, 308656, 308664), (5, 303820, 303822), (4, 302538, 302539), (4, 350538, 350539),
        (6, 353496, 353500), (7, 308720, 308728), (5, 303852, 303854), (4, 302542, 302543), (4, 350542, 350543),
        (6, 353560, 353564), (7, 308736, 308744), (5, 303824, 303826), (4, 302544, 302545), (4, 350544, 350545),
        (6, 353600, 353604), (7, 308800, 308808), (5, 303856, 303858), (4, 302548, 302549), (4, 350548, 350549),
        (6, 353664, 353668), (7, 308752, 308760), (5, 303828, 303830), (4, 302546, 302547), (4, 350546, 350547),
        (6, 353608, 353612), (7, 308816, 308824), (5, 303860, 303862), (4, 302550, 302551), (4, 350550, 350551),
        (6, 353672, 353676), (7, 308768, 308776), (5, 303832, 303834), (4, 302552, 302553), (4, 350552, 350553),
        (6, 353616, 353620), (7, 308832, 308840), (5, 303864, 303866), (4, 302556, 302557), (4, 350556, 350557),
        (6, 353680, 353684), (7, 308784, 308792), (5, 303836, 303838), (4, 302554, 302555), (4, 350554, 350555),
        (6, 353624, 353628), (7, 308848, 308856), (5, 303868, 303870), (4, 302558, 302559), (4, 350558, 350559),
        (6, 353688, 353692), (7, 308864, 308872), (5, 303872, 303874), (4, 302560, 302561), (4, 350560, 350561),
        (6, 353504, 353508), (7, 308928, 308936), (5, 303904, 303906), (4, 302564, 302565), (4, 350564, 350565),
        (6, 353568, 353572), (7, 308880, 308888), (5, 303876, 303878), (4, 302562, 302563), (4, 350562, 350563),
        (6, 353512, 353516), (7, 308944, 308952), (5, 303908, 303910), (4, 302566, 302567), (4, 350566, 350567),
        (6, 353576, 353580), (7, 308896, 308904), (5, 303880, 303882), (4, 302568, 302569), (4, 350568, 350569),
        (6, 353520, 353524), (7, 308960, 308968), (5, 303912, 303914), (4, 302572, 302573), (4, 350572, 350573),
        (6, 353584, 353588), (7, 308912, 308920), (5, 303884, 303886), (4, 302570, 302571), (4, 350570, 350571),
        (6, 353528, 353532), (7, 308976, 308984), (5, 303916, 303918), (4, 302574, 302575), (4, 350574, 350575),
        (6, 353592, 353596), (7, 308992, 309000), (5, 303888, 303890), (4, 302576, 302577), (4, 350576, 350577),
        (6, 353632, 353636), (7, 309056, 309064), (5, 303920, 303922), (4, 302580, 302581), (4, 350580, 350581),
        (6, 353696, 353700), (7, 309008, 309016), (5, 303892, 303894), (4, 302578, 302579), (4, 350578, 350579),
        (6, 353640, 353644), (7, 309072, 309080), (5, 303924, 303926), (4, 302582, 302583), (4, 350582, 350583),
        (6, 353704, 353708), (7, 309024, 309032), (5, 303896, 303898), (4, 302584, 302585), (4, 350584, 350585),
        (6, 353648, 353652), (7, 309088, 309096), (5, 303928, 303930), (4, 302588, 302589), (4, 350588, 350589),
        (6, 353712, 353716), (7, 309040, 309048), (5, 303900, 303902), (4, 302586, 302587), (4, 350586, 350587),
        (6, 353656, 353660), (7, 309104, 309112), (5, 303932, 303934), (4, 302590, 302591), (4, 350590, 350591),
        (6, 353720, 353724), (7, 309120, 309128), (5, 303936, 303938), (4, 302592, 302593), (4, 350592, 350593),
        (6, 353728, 353732), (7, 309184, 309192), (5, 303968, 303970), (4, 302596, 302597), (4, 350596, 350597),
        (6, 353792, 353796), (7, 309136, 309144), (5, 303940, 303942), (4, 302594, 302595), (4, 350594, 350595),
        (6, 353736, 353740), (7, 309200, 309208), (5, 303972, 303974), (4, 302598, 302599), (4, 350598, 350599),
        (6, 353800, 353804), (7, 309152, 309160), (5, 303944, 303946), (4, 302600, 302601), (4, 350600, 350601),
        (6, 353744, 353748), (7, 309216, 309224), (5, 303976, 303978), (4, 302604, 302605), (4, 350604, 350605),
        (6, 353808, 353812), (7, 309168, 309176), (5, 303948, 303950), (4, 302602, 302603), (4, 350602, 350603),
        (6, 353752, 353756), (7, 309232, 309240), (5, 303980, 303982), (4, 302606, 302607), (4, 350606, 350607),
        (6, 353816, 353820), (7, 309248, 309256), (5, 303952, 303954), (4, 302608, 302609), (4, 350608, 350609),
        (6, 353856, 353860), (7, 309312, 309320), (5, 303984, 303986), (4, 302612, 302613), (4, 350612, 350613),
        (6, 353920, 353924), (7, 309264, 309272), (5, 303956, 303958), (4, 302610, 302611), (4, 350610, 350611),
        (6, 353864, 353868), (7, 309328, 309336), (5, 303988, 303990), (4, 302614, 302615), (4, 350614, 350615),
        (6, 353928, 353932), (7, 309280, 309288), (5, 303960, 303962), (4, 302616, 302617), (4, 350616, 350617),
        (6, 353872, 353876), (7, 309344, 309352), (5, 303992, 303994), (4, 302620, 302621), (4, 350620, 350621),
        (6, 353936, 353940), (7, 309296, 309304), (5, 303964, 303966), (4, 302618, 302619), (4, 350618, 350619),
        (6, 353880, 353884), (7, 309360, 309368), (5, 303996, 303998), (4, 302622, 302623), (4, 350622, 350623),
        (6, 353944, 353948), (7, 309376, 309384), (5, 304000, 304002), (4, 302624, 302625), (4, 350624, 350625),
        (6, 353760, 353764), (7, 309440, 309448), (5, 304032, 304034), (4, 302628, 302629), (4, 350628, 350629),
        (6, 353824, 353828), (7, 309392, 309400), (5, 304004, 304006), (4, 302626, 302627), (4, 350626, 350627),
        (6, 353768, 353772), (7, 309456, 309464), (5, 304036, 304038), (4, 302630, 302631), (4, 350630, 350631),
        (6, 353832, 353836), (7, 309408, 309416), (5, 304008, 304010), (4, 302632, 302633), (4, 350632, 350633),
        (6, 353776, 353780), (7, 309472, 309480), (5, 304040, 304042), (4, 302636, 302637), (4, 350636, 350637),
        (6, 353840, 353844), (7, 309424, 309432), (5, 304012, 304014), (4, 302634, 302635), (4, 350634, 350635),
        (6, 353784, 353788), (7, 309488, 309496), (5, 304044, 304046), (4, 302638, 302639), (4, 350638, 350639),
        (6, 353848, 353852), (7, 309504, 309512), (5, 304016, 304018), (4, 302640, 302641), (4, 350640, 350641),
        (6, 353888, 353892), (7, 309568, 309576), (5, 304048, 304050), (4, 302644, 302645), (4, 350644, 350645),
        (6, 353952, 353956), (7, 309520, 309528), (5, 304020, 304022), (4, 302642, 302643), (4, 350642, 350643),
        (6, 353896, 353900), (7, 309584, 309592), (5, 304052, 304054), (4, 302646, 302647), (4, 350646, 350647),
        (6, 353960, 353964), (7, 309536, 309544), (5, 304024, 304026), (4, 302648, 302649), (4, 350648, 350649),
        (6, 353904, 353908), (7, 309600, 309608), (5, 304056, 304058), (4, 302652, 302653), (4, 350652, 350653),
        (6, 353968, 353972), (7, 309552, 309560), (5, 304028, 304030), (4, 302650, 302651), (4, 350650, 350651),
        (6, 353912, 353916), (7, 309616, 309624), (5, 304060, 304062), (4, 302654, 302655), (4, 350654, 350655),
        (6, 353976, 353980), (7, 309632, 309640), (5, 334272, 334274), (4, 334048, 334049), (4, 363968, 363969),
        (6, 352384, 352388), (7, 309696, 309704), (5, 334288, 334290), (4, 334052, 334053), (4, 363972, 363973),
        (6, 352416, 352420), (7, 309648, 309656), (5, 334276, 334278), (4, 334050, 334051), (4, 363970, 363971),
        (6, 352392, 352396), (7, 309712, 309720), (5, 334292, 334294), (4, 334054, 334055), (4, 363974, 363975),
        (6, 352424, 352428), (7, 309664, 309672), (5, 334280, 334282), (4, 334056, 334057), (4, 363976, 363977),
        (6, 352400, 352404), (7, 309728, 309736), (5, 334296, 334298), (4, 334060, 334061), (4, 363980, 363981),
        (6, 352432, 352436), (7, 309680, 309688), (5, 334284, 334286), (4, 334058, 334059), (4, 363978, 363979),
        (6, 352408, 352412), (7, 309744, 309752), (5, 334300, 334302), (4, 334062, 334063), (4, 363982, 363983),
        (6, 352440, 352444), (7, 307776, 307784), (5, 335552, 335554), (4, 335584, 335585), (4, 363888, 363889),
        (6, 362688, 362692), (7, 307808, 307816), (5, 335560, 335562), (4, 335588, 335589), (4, 363892, 363893),
        (6, 362704, 362708), (7, 307792, 307800), (5, 335556, 335558), (4, 335586, 335587), (4, 363890, 363891),
        (6, 362696, 362700), (7, 307824, 307832), (5, 335564, 335566), (4, 335590, 335591), (4, 363894, 363895),
        (6, 362712, 362716), (7, 334688, 334696), (5, 335600, 335602), (4, 335592, 335593), (4, 363896, 363897),
        (6, 364000, 364004), (7, 334704, 334712), (5, 335604, 335606), (4, 335594, 335595), (4, 363898, 363899),
        (6, 364008, 364012), (9, 357632, 357664), (11, 235648, 321664), (9, 318464, 318496), (9, 357696, 357728),
        (10, 359104, 360640), (7, 309760, 309768), (7, 357120, 357128), (7, 309824, 309832), (7, 357184, 357192),
        (7, 309776, 309784), (7, 357136, 357144), (7, 309840, 309848), (7, 357200, 357208), (7, 309792, 309800),
        (7, 357152, 357160), (7, 309856, 309864), (7, 357216, 357224), (7, 309808, 309816), (7, 357168, 357176),
        (7, 309872, 309880), (7, 357232, 357240), (7, 333952, 333960), (7, 361984, 361992), (7, 333968, 333976),
        (7, 362016, 362024), (9, 357760, 357792), (10, 359168, 360704), (10, 329152, 331456), (8, 335200, 335216),
        (5, 333984, 333986), (4, 333992, 333993), (4, 362980, 362981), (6, 363008, 363012), (7, 363040, 363048),
        (9, 357824, 357856), (11, 347392, 347520), (12, 250112, 266496), (10, 329216, 331520), (6, 334000, 334004),
        (5, 333988, 333990), (4, 333994, 333995), (4, 362982, 362983), (7, 363056, 363064), (8, 361920, 361936),
        (8, 333824, 333840), (7, 334720, 334728), (6, 334008, 334012), (4, 333996, 333997), (4, 363024, 363025),
        (5, 363108, 363110), (6, 334752, 334756), (5, 334768, 334770), (5, 363032, 363034), (7, 362000, 362008),
        (8, 361952, 361968), (8, 333856, 333872), (7, 334736, 334744), (4, 333998, 333999), (4, 363026, 363027),
        (5, 363036, 363038), (6, 363016, 363020), (7, 334784, 334792), (5, 334772, 334774), (5, 362112, 362114),
        (6, 362128, 362132), (8, 357536, 357552), (9, 357888, 357920), (11, 325760, 293888), (7, 309888, 309896),
        (7, 357248, 357256), (7, 309952, 309960), (7, 357312, 357320), (7, 309904, 309912), (7, 357264, 357272),
        (7, 309968, 309976), (7, 357328, 357336), (7, 309920, 309928), (7, 357280, 357288), (7, 309984, 309992),
        (7, 357344, 357352), (7, 309936, 309944), (7, 357296, 357304), (7, 310000, 310008), (7, 357360, 357368),
        (10, 329280, 331584), (10, 359232, 360768), (11, 347648, 347776), (6, 305216, 305220), (5, 304064, 304066),
        (5, 351040, 351042), (6, 305280, 305284), (5, 334976, 334978), (5, 362144, 362146), (6, 305224, 305228),
        (5, 304096, 304098), (5, 351072, 351074), (6, 305288, 305292), (5, 334816, 334818), (5, 364032, 364034),
        (6, 305232, 305236), (5, 304068, 304070), (5, 351044, 351046), (6, 305296, 305300), (5, 334980, 334982),
        (5, 362148, 362150), (6, 305240, 305244), (5, 304100, 304102), (5, 351076, 351078), (6, 305304, 305308),
        (5, 334820, 334822), (5, 364036, 364038), (6, 305248, 305252), (5, 304072, 304074), (5, 351048, 351050),
        (6, 305312, 305316), (5, 334984, 334986), (5, 362152, 362154), (6, 305256, 305260), (5, 304104, 304106),
        (5, 351080, 351082), (6, 305320, 305324), (5, 334824, 334826), (5, 364040, 364042), (6, 305264, 305268),
        (5, 304076, 304078), (5, 351052, 351054), (6, 305328, 305332), (5, 334988, 334990), (5, 362156, 362158),
        (6, 305272, 305276), (5, 304108, 304110), (5, 351084, 351086), (6, 305336, 305340), (5, 334828, 334830),
        (5, 364044, 364046), (6, 305344, 305348), (5, 304080, 304082), (5, 351056, 351058), (6, 335424, 335428),
        (5, 334992, 334994), (5, 362160, 362162), (6, 305352, 305356), (5, 304112, 304114), (5, 351088, 351090),
        (6, 335432, 335436), (5, 334040, 334042), (5, 363128, 363130), (6, 305360, 305364), (5, 304084, 304086),
        (5, 351060, 351062), (6, 335440, 335444), (5, 334996, 334998), (5, 362164, 362166), (6, 305368, 305372),
        (5, 304116, 304118), (5, 351092, 351094), (6, 335448, 335452), (5, 334044, 334046), (5, 363132, 363134),
        (6, 305376, 305380), (5, 304088, 304090), (5, 351064, 351066), (6, 335616, 335620), (5, 335000, 335002),
        (5, 362168, 362170), (6, 305384, 305388), (5, 304120, 304122), (5, 351096, 351098), (6, 335624, 335628),
        (5, 334776, 334778), (5, 362116, 362118), (6, 305392, 305396), (5, 304092, 304094), (5, 351068, 351070),
        (6, 334760, 334764), (5, 335004, 335006), (5, 362172, 362174), (6, 305400, 305404), (5, 304124, 304126),
        (5, 351100, 351102), (7, 334800, 334808), (4, 335648, 335649), (4, 363028, 363029), (5, 362120, 362122),
        (6, 362136, 362140), (7, 362032, 362040), (8, 362560, 362576), (9, 357952, 357984), (10, 359296, 360832),
        (11, 347904, 348032), (8, 316864, 316880), (7, 310016, 310024), (5, 305152, 305154), (4, 335744, 335745),
        (4, 364064, 364065), (6, 353984, 353988), (8, 316928, 316944), (7, 310032, 310040), (5, 305156, 305158),
        (4, 335746, 335747), (4, 364066, 364067), (6, 353992, 353996), (8, 316992, 317008), (7, 310048, 310056),
        (5, 305160, 305162), (4, 335748, 335749), (4, 364068, 364069), (6, 354000, 354004), (8, 317056, 317072),
        (7, 310064, 310072), (5, 305164, 305166), (4, 335750, 335751), (4, 364070, 364071), (6, 354008, 354012),
        (8, 317120, 317136), (7, 310080, 310088), (5, 305168, 305170), (4, 335752, 335753), (4, 364072, 364073),
        (6, 354048, 354052), (8, 317184, 317200), (7, 310096, 310104), (5, 305172, 305174), (4, 335754, 335755),
        (4, 364074, 364075), (6, 354056, 354060), (8, 317248, 317264), (7, 310112, 310120), (5, 305176, 305178),
        (4, 335756, 335757), (4, 364076, 364077), (6, 354064, 354068), (8, 317312, 317328), (7, 310128, 310136),
        (5, 305180, 305182), (4, 335758, 335759), (4, 364078, 364079), (6, 354072, 354076), (8, 316896, 316912),
        (7, 310144, 310152), (5, 305184, 305186), (4, 335760, 335761), (4, 364080, 364081), (6, 354016, 354020),
        (8, 316960, 316976), (7, 310160, 310168), (5, 305188, 305190), (4, 335762, 335763), (4, 364082, 364083),
        (6, 354024, 354028), (8, 317024, 317040), (7, 310176, 310184), (5, 305192, 305194), (4, 335764, 335765),
        (4, 364084, 364085), (6, 354032, 354036), (8, 317088, 317104), (7, 310192, 310200), (5, 305196, 305198),
        (4, 335766, 335767), (4, 364086, 364087), (6, 354040, 354044), (8, 317152, 317168), (7, 310208, 310216),
        (5, 305200, 305202), (4, 335768, 335769), (4, 364088, 364089), (6, 354080, 354084), (8, 317216, 317232),
        (7, 310224, 310232), (5, 305204, 305206), (4, 335770, 335771), (4, 364090, 364091), (6, 354088, 354092),
        (8, 317280, 317296), (7, 310240, 310248), (5, 305208, 305210), (4, 335772, 335773), (4, 364092, 364093),
        (6, 354096, 354100), (8, 317344, 317360), (7, 310256, 310264), (5, 305212, 305214), (4, 335774, 335775),
        (4, 364094, 364095), (6, 354104, 354108), (8, 317376, 317392), (7, 310272, 310280), (5, 335008, 335010),
        (4, 335664, 335665), (4, 364096, 364097), (6, 354112, 354116), (8, 317440, 317456), (7, 310288, 310296),
        (5, 335012, 335014), (4, 335666, 335667), (4, 364098, 364099), (6, 354120, 354124), (8, 317504, 317520),
        (7, 310304, 310312), (5, 335016, 335018), (4, 335668, 335669), (4, 364100, 364101), (6, 354128, 354132),
        (8, 317568, 317584), (7, 310320, 310328), (5, 335020, 335022), (4, 335670, 335671), (4, 364102, 364103),
        (6, 354136, 354140), (8, 317632, 317648), (7, 310336, 310344), (5, 335024, 335026), (4, 335672, 335673),
        (4, 364104, 364105), (6, 364128, 364132), (8, 317696, 317712), (7, 310352, 310360), (5, 335028, 335030),
        (4, 335674, 335675), (4, 364106, 364107), (6, 364136, 364140), (8, 317760, 317776), (7, 310368, 310376),
        (5, 335032, 335034), (4, 335676, 335677), (4, 364108, 364109), (6, 364144, 364148), (8, 335360, 335376),
        (7, 310384, 310392), (5, 335036, 335038), (4, 335678, 335679), (4, 364110, 364111), (6, 364152, 364156),
        (8, 317408, 317424), (7, 310400, 310408), (5, 334832, 334834), (4, 335656, 335657), (4, 364112, 364113),
        (6, 354144, 354148), (8, 317472, 317488), (7, 310416, 310424), (5, 334836, 334838), (4, 335658, 335659),
        (4, 364114, 364115), (6, 354152, 354156), (8, 317536, 317552), (7, 310432, 310440), (5, 334840, 334842),
        (4, 335660, 335661), (4, 364116, 364117), (6, 354160, 354164), (8, 317600, 317616), (7, 310448, 310456),
        (5, 334844, 334846), (4, 335662, 335663), (4, 364118, 364119), (6, 354168, 354172), (8, 317664, 317680),
        (7, 334432, 334440), (5, 335776, 335778), (4, 335652, 335653), (4, 364120, 364121), (6, 363856, 363860),
        (8, 317728, 317744), (7, 334448, 334456), (5, 335780, 335782), (4, 335654, 335655), (4, 364122, 364123),
        (6, 363864, 363868), (8, 317792, 317808), (7, 335488, 335496), (5, 334780, 334782), (4, 335650, 335651),
        (4, 363030, 363031), (6, 364160, 364164), (9, 318528, 318560), (7, 335504, 335512), (7, 364192, 364200),
        (8, 362496, 362512), (9, 358016, 358048), (10, 359360, 360896), (7, 310464, 310472), (4, 334064, 334065),
        (4, 363984, 363985), (5, 362304, 362306), (6, 352448, 352452), (7, 310528, 310536), (4, 334068, 334069),
        (4, 363988, 363989), (5, 362320, 362322), (6, 352480, 352484), (7, 310480, 310488), (4, 334066, 334067),
        (4, 363986, 363987), (5, 362308, 362310), (6, 352456, 352460), (7, 310544, 310552), (4, 334070, 334071),
        (4, 363990, 363991), (5, 362324, 362326), (6, 352488, 352492), (7, 310496, 310504), (4, 334072, 334073),
        (4, 363992, 363993), (5, 362312, 362314), (6, 352464, 352468), (7, 310560, 310568), (4, 334076, 334077),
        (4, 363996, 363997), (5, 362328, 362330), (6, 352496, 352500), (7, 310512, 310520), (4, 334074, 334075),
        (4, 363994, 363995), (5, 362316, 362318), (6, 352472, 352476), (7, 310576, 310584), (4, 334078, 334079),
        (4, 363998, 363999), (5, 362332, 362334), (6, 352504, 352508), (12, 344064, 344320), (7, 310592, 310600),
        (6, 305408, 305412), (4, 302656, 302657), (4, 350656, 350657), (5, 351616, 351618), (7, 310656, 310664),
        (6, 305416, 305420), (4, 302660, 302661), (4, 350660, 350661), (5, 351680, 351682), (7, 310608, 310616),
        (6, 305424, 305428), (4, 302658, 302659), (4, 350658, 350659), (5, 351620, 351622), (7, 310672, 310680),
        (6, 305432, 305436), (4, 302662, 302663), (4, 350662, 350663), (5, 351684, 351686), (7, 310624, 310632),
        (6, 305440, 305444), (4, 302664, 302665), (4, 350664, 350665), (5, 351624, 351626), (7, 310688, 310696),
        (6, 305448, 305452), (4, 302668, 302669), (4, 350668, 350669), (5, 351688, 351690), (7, 310640, 310648),
        (6, 305456, 305460), (4, 302666, 302667), (4, 350666, 350667), (5, 351628, 351630), (7, 310704, 310712),
        (6, 305464, 305468), (4, 302670, 302671), (4, 350670, 350671), (5, 351692, 351694), (7, 310720, 310728),
        (6, 305472, 305476), (4, 302672, 302673), (4, 350672, 350673), (5, 351632, 351634), (7, 310784, 310792),
        (6, 305480, 305484), (4, 302676, 302677), (4, 350676, 350677), (5, 351696, 351698), (7, 310736, 310744),
        (6, 305488, 305492), (4, 302674, 302675), (4, 350674, 350675), (5, 351636, 351638), (7, 310800, 310808),
        (6, 305496, 305500), (4, 302678, 302679), (4, 350678, 350679), (5, 351700, 351702), (7, 310752, 310760),
        (6, 305504, 305508), (4, 302680, 302681), (4, 350680, 350681), (5, 351640, 351642), (7, 310816, 310824),
        (6, 305512, 305516), (4, 302684, 302685), (4, 350684, 350685), (5, 351704, 351706), (7, 310768, 310776),
        (6, 305520, 305524), (4, 302682, 302683), (4, 350682, 350683), (5, 351644, 351646), (7, 310832, 310840),
        (6, 305528, 305532), (4, 302686, 302687), (4, 350686, 350687), (5, 351708, 351710), (7, 310848, 310856),
        (6, 305536, 305540), (4, 302688, 302689), (4, 350688, 350689), (5, 351648, 351650), (7, 310912, 310920),
        (6, 305544, 305548), (4, 302692, 302693), (4, 350692, 350693), (5, 351712, 351714), (7, 310864, 310872),
        (6, 305552, 305556), (4, 302690, 302691), (4, 350690, 350691), (5, 351652, 351654), (7, 310928, 310936),
        (6, 305560, 305564), (4, 302694, 302695), (4, 350694, 350695), (5, 351716, 351718), (7, 310880, 310888),
        (6, 305568, 305572), (4, 302696, 302697), (4, 350696, 350697), (5, 351656, 351658), (7, 310944, 310952),
        (6, 305576, 305580), (4, 302700, 302701), (4, 350700, 350701), (5, 351720, 351722), (7, 310896, 310904),
        (6, 305584, 305588), (4, 302698, 302699), (4, 350698, 350699), (5, 351660, 351662), (7, 310960, 310968),
        (6, 305592, 305596), (4, 302702, 302703), (4, 350702, 350703), (5, 351724, 351726), (7, 310976, 310984),
        (6, 305600, 305604), (4, 302704, 302705), (4, 350704, 350705), (5, 351664, 351666), (7, 311040, 311048),
        (6, 305608, 305612), (4, 302708, 302709), (4, 350708, 350709), (5, 351728, 351730), (7, 310992, 311000),
        (6, 305616, 305620), (4, 302706, 302707), (4, 350706, 350707), (5, 351668, 351670), (7, 311056, 311064),
        (6, 305624, 305628), (4, 302710, 302711), (4, 350710, 350711), (5, 351732, 351734), (7, 311008, 311016),
        (6, 305632, 305636), (4, 302712, 302713), (4, 350712, 350713), (5, 351672, 351674), (7, 311072, 311080),
        (6, 305640, 305644), (4, 302716, 302717), (4, 350716, 350717), (5, 351736, 351738), (7, 311024, 311032),
        (6, 305648, 305652), (4, 302714, 302715), (4, 350714, 350715), (5, 351676, 351678), (7, 311088, 311096),
        (6, 305656, 305660), (4, 302718, 302719), (4, 350718, 350719), (5, 351740, 351742), (7, 311104, 311112),
        (6, 305664, 305668), (4, 302720, 302721), (4, 350720, 350721), (5, 351744, 351746), (7, 311168, 311176),
        (6, 305672, 305676), (4, 302724, 302725), (4, 350724, 350725), (5, 351808, 351810), (7, 311120, 311128),
        (6, 305680, 305684), (4, 302722, 302723), (4, 350722, 350723), (5, 351748, 351750), (7, 311184, 311192),
        (6, 305688, 305692), (4, 302726, 302727), (4, 350726, 350727), (5, 351812, 351814), (7, 311136, 311144),
        (6, 305696, 305700), (4, 302728, 302729), (4, 350728, 350729), (5, 351752, 351754), (7, 311200, 311208),
        (6, 305704, 305708), (4, 302732, 302733), (4, 350732, 350733), (5, 351816, 351818), (7, 311152, 311160),
        (6, 305712, 305716), (4, 302730, 302731), (4, 350730, 350731), (5, 351756, 351758), (7, 311216, 311224),
        (6, 305720, 305724), (4, 302734, 302735), (4, 350734, 350735), (5, 351820, 351822), (7, 311232, 311240),
        (6, 305728, 305732), (4, 302736, 302737), (4, 350736, 350737), (5, 351760, 351762), (7, 311296, 311304),
        (6, 305736, 305740), (4, 302740, 302741), (4, 350740, 350741), (5, 351824, 351826), (7, 311248, 311256),
        (6, 305744, 305748), (4, 302738, 302739), (4, 350738, 350739), (5, 351764, 351766), (7, 311312, 311320),
        (6, 305752, 305756), (4, 302742, 302743), (4, 350742, 350743), (5, 351828, 351830), (7, 311264, 311272),
        (6, 305760, 305764), (4, 302744, 302745), (4, 350744, 350745), (5, 351768, 351770), (7, 311328, 311336),
        (6, 305768, 305772), (4, 302748, 302749), (4, 350748, 350749), (5, 351832, 351834), (7, 311280, 311288),
        (6, 305776, 305780), (4, 302746, 302747), (4, 350746, 350747), (5, 351772, 351774), (7, 311344, 311352),
        (6, 305784, 305788), (4, 302750, 302751), (4, 350750, 350751), (5, 351836, 351838), (7, 311360, 311368),
        (6, 305792, 305796), (4, 302752, 302753), (4, 350752, 350753), (5, 351776, 351778), (7, 311424, 311432),
        (6, 305800, 305804), (4, 302756, 302757), (4, 350756, 350757), (5, 351840, 351842), (7, 311376, 311384),
        (6, 305808, 305812), (4, 302754, 302755), (4, 350754, 350755), (5, 351780, 351782), (7, 311440, 311448),
        (6, 305816, 305820), (4, 302758, 302759), (4, 350758, 350759), (5, 351844, 351846), (7, 311392, 311400),
        (6, 305824, 305828), (4, 302760, 302761), (4, 350760, 350761), (5, 351784, 351786), (7, 311456, 311464),
        (6, 305832, 305836), (4, 302764, 302765), (4, 350764, 350765), (5, 351848, 351850), (7, 311408, 311416),
        (6, 305840, 305844), (4, 302762, 302763), (4, 350762, 350763), (5, 351788, 351790), (7, 311472, 311480),
        (6, 305848, 305852), (4, 302766, 302767), (4, 350766, 350767), (5, 351852, 351854), (7, 311488, 311496),
        (6, 305856, 305860), (4, 302768, 302769), (4, 350768, 350769), (5, 351792, 351794), (7, 311552, 311560),
        (6, 305864, 305868), (4, 302772, 302773), (4, 350772, 350773), (5, 351856, 351858), (7, 311504, 311512),
        (6, 305872, 305876), (4, 302770, 302771), (4, 350770, 350771), (5, 351796, 351798), (7, 311568, 311576),
        (6, 305880, 305884), (4, 302774, 302775), (4, 350774, 350775), (5, 351860, 351862), (7, 311520, 311528),
        (6, 305888, 305892), (4, 302776, 302777), (4, 350776, 350777), (5, 351800, 351802), (7, 311584, 311592),
        (6, 305896, 305900), (4, 302780, 302781), (4, 350780, 350781), (5, 351864, 351866), (7, 311536, 311544),
        (6, 305904, 305908), (4, 302778, 302779), (4, 350778, 350779), (5, 351804, 351806), (7, 311600, 311608),
        (6, 305912, 305916), (4, 302782, 302783), (4, 350782, 350783), (5, 351868, 351870), (7, 335520, 335528),
        (5, 335792, 335794), (5, 362124, 362126), (6, 364168, 364172), (8, 362528, 362544), (9, 358080, 358112),
        (10, 359424, 360960), (7, 311616, 311624), (5, 334304, 334306), (5, 362336, 362338), (6, 354176, 354180),
        (7, 311680, 311688), (5, 334320, 334322), (5, 362352, 362354), (6, 354240, 354244), (7, 311632, 311640),
        (5, 334308, 334310), (5, 362340, 362342), (6, 354184, 354188), (7, 311696, 311704), (5, 334324, 334326),
        (5, 362356, 362358), (6, 354248, 354252), (7, 311648, 311656), (5, 334312, 334314), (5, 362344, 362346),
        (6, 354192, 354196), (7, 311712, 311720), (5, 334328, 334330), (5, 362360, 362362), (6, 354256, 354260),
        (7, 311664, 311672), (5, 334316, 334318), (5, 362348, 362350), (6, 354200, 354204), (7, 311728, 311736),
        (5, 334332, 334334), (5, 362364, 362366), (6, 354264, 354268), (7, 307840, 307848), (5, 335568, 335570),
        (5, 364176, 364178), (6, 362720, 362724), (7, 307872, 307880), (5, 335576, 335578), (5, 364184, 364186),
        (6, 362736, 362740), (7, 307856, 307864), (5, 335572, 335574), (5, 364180, 364182), (6, 362728, 362732),
        (7, 307888, 307896), (5, 335580, 335582), (5, 364188, 364190), (6, 362744, 362748), (4, 335800, 335801),
        (4, 364124, 364125), (5, 364288, 364290), (6, 364304, 364308), (7, 362960, 362968), (8, 362592, 362608),
        (9, 358144, 358176), (7, 311744, 311752), (4, 335808, 335809), (4, 364320, 364321), (5, 364352, 364354),
        (6, 354208, 354212), (7, 311808, 311816), (4, 335812, 335813), (4, 364324, 364325), (5, 364368, 364370),
        (6, 354272, 354276), (7, 311760, 311768), (4, 335810, 335811), (4, 364322, 364323), (5, 364356, 364358),
        (6, 354216, 354220), (7, 311824, 311832), (4, 335814, 335815), (4, 364326, 364327), (5, 364372, 364374),
        (6, 354280, 354284), (7, 311776, 311784), (4, 335816, 335817), (4, 364328, 364329), (5, 364360, 364362),
        (6, 354224, 354228), (7, 311840, 311848), (4, 335820, 335821), (4, 364332, 364333), (5, 364376, 364378),
        (6, 354288, 354292), (7, 311792, 311800), (4, 335818, 335819), (4, 364330, 364331), (5, 364364, 364366),
        (6, 354232, 354236), (7, 311856, 311864), (4, 335822, 335823), (4, 364334, 364335), (5, 364380, 364382),
        (6, 354296, 354300), (7, 311872, 311880), (6, 305920, 305924), (4, 302784, 302785), (4, 350784, 350785),
        (5, 351872, 351874), (7, 311936, 311944), (6, 305928, 305932), (4, 302788, 302789), (4, 350788, 350789),
        (5, 351936, 351938), (7, 311888, 311896), (6, 305936, 305940), (4, 302786, 302787), (4, 350786, 350787),
        (5, 351876, 351878), (7, 311952, 311960), (6, 305944, 305948), (4, 302790, 302791), (4, 350790, 350791),
        (5, 351940, 351942), (7, 311904, 311912), (6, 305952, 305956), (4, 302792, 302793), (4, 350792, 350793),
        (5, 351880, 351882), (7, 311968, 311976), (6, 305960, 305964), (4, 302796, 302797), (4, 350796, 350797),
        (5, 351944, 351946), (7, 311920, 311928), (6, 305968, 305972), (4, 302794, 302795), (4, 350794, 350795),
        (5, 351884, 351886), (7, 311984, 311992), (6, 305976, 305980), (4, 302798, 302799), (4, 350798, 350799),
        (5, 351948, 351950), (7, 312000, 312008), (6, 305984, 305988), (4, 302800, 302801), (4, 350800, 350801),
        (5, 351888, 351890), (7, 312064, 312072), (6, 305992, 305996), (4, 302804, 302805), (4, 350804, 350805),
        (5, 351952, 351954), (7, 312016, 312024), (6, 306000, 306004), (4, 302802, 302803), (4, 350802, 350803),
        (5, 351892, 351894), (7, 312080, 312088), (6, 306008, 306012), (4, 302806, 302807), (4, 350806, 350807),
        (5, 351956, 351958), (7, 312032, 312040), (6, 306016, 306020), (4, 302808, 302809), (4, 350808, 350809),
        (5, 351896, 351898), (7, 312096, 312104), (6, 306024, 306028), (4, 302812, 302813), (4, 350812, 350813),
        (5, 351960, 351962), (7, 312048, 312056), (6, 306032, 306036), (4, 302810, 302811), (4, 350810, 350811),
        (5, 351900, 351902), (7, 312112, 312120), (6, 306040, 306044), (4, 302814, 302815), (4, 350814, 350815),
        (5, 351964, 351966), (7, 312128, 312136), (6, 306048, 306052), (4, 302816, 302817), (4, 350816, 350817),
        (5, 351904, 351906), (7, 312192, 312200), (6, 306056, 306060), (4, 302820, 302821), (4, 350820, 350821),
        (5, 351968, 351970), (7, 312144, 312152), (6, 306064, 306068), (4, 302818, 302819), (4, 350818, 350819),
        (5, 351908, 351910), (7, 312208, 312216), (6, 306072, 306076), (4, 302822, 302823), (4, 350822, 350823),
        (5, 351972, 351974), (7, 312160, 312168), (6, 306080, 306084), (4, 302824, 302825), (4, 350824, 350825),
        (5, 351912, 351914), (7, 312224, 312232), (6, 306088, 306092), (4, 302828, 302829), (4, 350828, 350829),
        (5, 351976, 351978), (7, 312176, 312184), (6, 306096, 306100), (4, 302826, 302827), (4, 350826, 350827),
        (5, 351916, 351918), (7, 312240, 312248), (6, 306104, 306108), (4, 302830, 302831), (4, 350830, 350831),
        (5, 351980, 351982), (7, 312256, 312264), (6, 306112, 306116), (4, 302832, 302833), (4, 350832, 350833),
        (5, 351920, 351922), (7, 312320, 312328), (6, 306120, 306124), (4, 302836, 302837), (4, 350836, 350837),
        (5, 351984, 351986), (7, 312272, 312280), (6, 306128, 306132), (4, 302834, 302835), (4, 350834, 350835),
        (5, 351924, 351926), (7, 312336, 312344), (6, 306136, 306140), (4, 302838, 302839), (4, 350838, 350839),
        (5, 351988, 351990), (7, 312288, 312296), (6, 306144, 306148), (4, 302840, 302841), (4, 350840, 350841),
        (5, 351928, 351930), (7, 312352, 312360), (6, 306152, 306156), (4, 302844, 302845), (4, 350844, 350845),
        (5, 351992, 351994), (7, 312304, 312312), (6, 306160, 306164), (4, 302842, 302843), (4, 350842, 350843),
        (5, 351932, 351934), (7, 312368, 312376), (6, 306168, 306172), (4, 302846, 302847), (4, 350846, 350847),
        (5, 351996, 351998), (7, 312384, 312392), (6, 306176, 306180), (4, 302848, 302849), (4, 350848, 350849),
        (5, 352000, 352002), (7, 312448, 312456), (6, 306184, 306188), (4, 302852, 302853), (4, 350852, 350853),
        (5, 352064, 352066), (7, 312400, 312408), (6, 306192, 306196), (4, 302850, 302851), (4, 350850, 350851),
        (5, 352004, 352006), (7, 312464, 312472), (6, 306200, 306204), (4, 302854, 302855), (4, 350854, 350855),
        (5, 352068, 352070), (7, 312416, 312424), (6, 306208, 306212), (4, 302856, 302857), (4, 350856, 350857),
        (5, 352008, 352010), (7, 312480, 312488), (6, 306216, 306220), (4, 302860, 302861), (4, 350860, 350861),
        (5, 352072, 352074), (7, 312432, 312440), (6, 306224, 306228), (4, 302858, 302859), (4, 350858, 350859),
        (5, 352012, 352014), (7, 312496, 312504), (6, 306232, 306236), (4, 302862, 302863), (4, 350862, 350863),
        (5, 352076, 352078), (7, 312512, 312520), (6, 306240, 306244), (4, 302864, 302865), (4, 350864, 350865),
        (5, 352016, 352018), (7, 312576, 312584), (6, 306248, 306252), (4, 302868, 302869), (4, 350868, 350869),
        (5, 352080, 352082), (7, 312528, 312536), (6, 306256, 306260), (4, 302866, 302867), (4, 350866, 350867),
        (5, 352020, 352022), (7, 312592, 312600), (6, 306264, 306268), (4, 302870, 302871), (4, 350870, 350871),
        (5, 352084, 352086), (7, 312544, 312552), (6, 306272, 306276), (4, 302872, 302873), (4, 350872, 350873),
        (5, 352024, 352026), (7, 312608, 312616), (6, 306280, 306284), (4, 302876, 302877), (4, 350876, 350877),
        (5, 352088, 352090), (7, 312560, 312568), (6, 306288, 306292), (4, 302874, 302875), (4, 350874, 350875),
        (5, 352028, 352030), (7, 312624, 312632), (6, 306296, 306300), (4, 302878, 302879), (4, 350878, 350879),
        (5, 352092, 352094), (7, 312640, 312648), (6, 306304, 306308), (4, 302880, 302881), (4, 350880, 350881),
        (5, 352032, 352034), (7, 312704, 312712), (6, 306312, 306316), (4, 302884, 302885), (4, 350884, 350885),
        (5, 352096, 352098), (7, 312656, 312664), (6, 306320, 306324), (4, 302882, 302883), (4, 350882, 350883),
        (5, 352036, 352038), (7, 312720, 312728), (6, 306328, 306332), (4, 302886, 302887), (4, 350886, 350887),
        (5, 352100, 352102), (7, 312672, 312680), (6, 306336, 306340), (4, 302888, 302889), (4, 350888, 350889),
        (5, 352040, 352042), (7, 312736, 312744), (6, 306344, 306348), (4, 302892, 302893), (4, 350892, 350893),
        (5, 352104, 352106), (7, 312688, 312696), (6, 306352, 306356), (4, 302890, 302891), (4, 350890, 350891),
        (5, 352044, 352046), (7, 312752, 312760), (6, 306360, 306364), (4, 302894, 302895), (4, 350894, 350895),
        (5, 352108, 352110), (7, 312768, 312776), (6, 306368, 306372), (4, 302896, 302897), (4, 350896, 350897),
        (5, 352048, 352050), (7, 312832, 312840), (6, 306376, 306380), (4, 302900, 302901), (4, 350900, 350901),
        (5, 352112, 352114), (7, 312784, 312792), (6, 306384, 306388), (4, 302898, 302899), (4, 350898, 350899),
        (5, 352052, 352054), (7, 312848, 312856), (6, 306392, 306396), (4, 302902, 302903), (4, 350902, 350903),
        (5, 352116, 352118), (7, 312800, 312808), (6, 306400, 306404), (4, 302904, 302905), (4, 350904, 350905),
        (5, 352056, 352058), (7, 312864, 312872), (6, 306408, 306412), (4, 302908, 302909), (4, 350908, 350909),
        (5, 352120, 352122), (7, 312816, 312824), (6, 306416, 306420), (4, 302906, 302907), (4, 350906, 350907),
        (5, 352060, 352062), (7, 312880, 312888), (6, 306424, 306428), (4, 302910, 302911), (4, 350910, 350911),
        (5, 352124, 352126), (7, 312896, 312904), (5, 304128, 304130), (5, 351104, 351106), (6, 354304, 354308),
        (7, 312960, 312968), (5, 304160, 304162), (5, 351136, 351138), (6, 354368, 354372), (7, 312912, 312920),
        (5, 304132, 304134), (5, 351108, 351110), (6, 354312, 354316), (7, 312976, 312984), (5, 304164, 304166),
        (5, 351140, 351142), (6, 354376, 354380), (7, 312928, 312936), (5, 304136, 304138), (5, 351112, 351114),
        (6, 354320, 354324), (7, 312992, 313000), (5, 304168, 304170), (5, 351144, 351146), (6, 354384, 354388),
        (7, 312944, 312952), (5, 304140, 304142), (5, 351116, 351118), (6, 354328, 354332), (7, 313008, 313016),
        (5, 304172, 304174), (5, 351148, 351150), (6, 354392, 354396), (7, 313024, 313032), (5, 304144, 304146),
        (5, 351120, 351122), (6, 352512, 352516), (7, 313088, 313096), (5, 304176, 304178), (5, 351152, 351154),
        (6, 352544, 352548), (7, 313040, 313048), (5, 304148, 304150), (5, 351124, 351126), (6, 352520, 352524),
        (7, 313104, 313112), (5, 304180, 304182), (5, 351156, 351158), (6, 352552, 352556), (7, 313056, 313064),
        (5, 304152, 304154), (5, 351128, 351130), (6, 352528, 352532), (7, 313120, 313128), (5, 304184, 304186),
        (5, 351160, 351162), (6, 352560, 352564), (7, 313072, 313080), (5, 304156, 304158), (5, 351132, 351134),
        (6, 352536, 352540), (7, 313136, 313144), (5, 304188, 304190), (5, 351164, 351166), (6, 352568, 352572),
        (7, 313152, 313160), (5, 334080, 334082), (5, 364384, 364386), (6, 354336, 354340), (7, 313216, 313224),
        (5, 334096, 334098), (5, 364400, 364402), (6, 354400, 354404), (7, 313168, 313176), (5, 334084, 334086),
        (5, 364388, 364390), (6, 354344, 354348), (7, 313232, 313240), (5, 334100, 334102), (5, 364404, 364406),
        (6, 354408, 354412), (7, 313184, 313192), (5, 334088, 334090), (5, 364392, 364394), (6, 354352, 354356),
        (7, 313248, 313256), (5, 334104, 334106), (5, 364408, 364410), (6, 354416, 354420), (7, 313200, 313208),
        (5, 334092, 334094), (5, 364396, 364398), (6, 354360, 354364), (7, 313264, 313272), (5, 334108, 334110),
        (5, 364412, 364414), (6, 354424, 354428), (7, 307904, 307912), (5, 335608, 335610), (5, 364336, 364338),
        (6, 364016, 364020), (7, 307936, 307944), (5, 335612, 335614), (5, 364344, 364346), (6, 364024, 364028),
        (7, 307920, 307928), (6, 335632, 335636), (4, 335596, 335597), (4, 363900, 363901), (5, 364340, 364342),
        (7, 307952, 307960), (6, 335640, 335644), (4, 335598, 335599), (4, 363902, 363903), (5, 364348, 364350),
        (10, 329344, 331648), (13, 250368, 266752), (13, 322048, 326144), (12, 321792, 325888), (6, 335840, 335844),
        (5, 335824, 335826), (4, 334336, 334337), (4, 364296, 364297), (6, 334352, 334356), (5, 335832, 335834),
        (4, 334338, 334339), (4, 364298, 364299), (6, 335848, 335852), (4, 335802, 335803), (4, 364126, 364127),
        (5, 364292, 364294), (5, 334344, 334346), (4, 335804, 335805), (4, 362752, 362753), (6, 364312, 364316),
        (9, 358208, 358240), (10, 359488, 361024), (11, 348160, 348288), (6, 306432, 306436), (5, 304192, 304194),
        (4, 302912, 302913), (4, 350912, 350913), (6, 306496, 306500), (5, 304256, 304258), (4, 302976, 302977),
        (4, 350976, 350977), (6, 306440, 306444), (5, 304224, 304226), (4, 302916, 302917), (4, 350916, 350917),
        (6, 306504, 306508), (5, 304288, 304290), (4, 302980, 302981), (4, 350980, 350981), (6, 306448, 306452),
        (5, 304196, 304198), (4, 302914, 302915), (4, 350914, 350915), (6, 306512, 306516), (5, 304260, 304262),
        (4, 302978, 302979), (4, 350978, 350979), (6, 306456, 306460), (5, 304228, 304230), (4, 302918, 302919),
        (4, 350918, 350919), (6, 306520, 306524), (5, 304292, 304294), (4, 302982, 302983), (4, 350982, 350983),
        (6, 306464, 306468), (5, 304200, 304202), (4, 302920, 302921), (4, 350920, 350921), (6, 306528, 306532),
        (5, 304264, 304266), (4, 302984, 302985), (4, 350984, 350985), (6, 306472, 306476), (5, 304232, 304234),
        (4, 302924, 302925), (4, 350924, 350925), (6, 306536, 306540), (5, 304296, 304298), (4, 302988, 302989),
        (4, 350988, 350989), (6, 306480, 306484), (5, 304204, 304206), (4, 302922, 302923), (4, 350922, 350923),
        (6, 306544, 306548), (5, 304268, 304270), (4, 302986, 302987), (4, 350986, 350987), (6, 306488, 306492),
        (5, 304236, 304238), (4, 302926, 302927), (4, 350926, 350927), (6, 306552, 306556), (5, 304300, 304302),
        (4, 302990, 302991), (4, 350990, 350991), (6, 306560, 306564), (5, 304208, 304210), (4, 302928, 302929),
        (4, 350928, 350929), (6, 306624, 306628), (5, 304272, 304274), (4, 302992, 302993), (4, 350992, 350993),
        (6, 306568, 306572), (5, 304240, 304242), (4, 302932, 302933), (4, 350932, 350933), (6, 306632, 306636),
        (5, 304304, 304306), (4, 302996, 302997), (4, 350996, 350997), (6, 306576, 306580), (5, 304212, 304214),
        (4, 302930, 302931), (4, 350930, 350931), (6, 306640, 306644), (5, 304276, 304278), (4, 302994, 302995),
        (4, 350994, 350995), (6, 306584, 306588), (5, 304244, 304246), (4, 302934, 302935), (4, 350934, 350935),
        (6, 306648, 306652), (5, 304308, 304310), (4, 302998, 302999), (4, 350998, 350999), (6, 306592, 306596),
        (5, 304216, 304218), (4, 302936, 302937), (4, 350936, 350937), (6, 306656, 306660), (5, 304280, 304282),
        (4, 303000, 303001), (4, 351000, 351001), (6, 306600, 306604), (5, 304248, 304250), (4, 302940, 302941),
        (4, 350940, 350941), (6, 306664, 306668), (5, 304312, 304314), (4, 303004, 303005), (4, 351004, 351005),
        (6, 306608, 306612), (5, 304220, 304222), (4, 302938, 302939), (4, 350938, 350939), (6, 306672, 306676),
        (5, 304284, 304286), (4, 303002, 303003), (4, 351002, 351003), (6, 306616, 306620), (5, 304252, 304254),
        (4, 302942, 302943), (4, 350942, 350943), (6, 306680, 306684), (5, 304316, 304318), (4, 303006, 303007),
        (4, 351006, 351007), (6, 306688, 306692), (5, 304320, 304322), (4, 302944, 302945), (4, 350944, 350945),
        (6, 306752, 306756), (5, 304384, 304386), (4, 303008, 303009), (4, 351008, 351009), (6, 306696, 306700),
        (5, 304352, 304354), (4, 302948, 302949), (4, 350948, 350949), (6, 306760, 306764), (5, 304416, 304418),
        (4, 303012, 303013), (4, 351012, 351013), (6, 306704, 306708), (5, 304324, 304326), (4, 302946, 302947),
        (4, 350946, 350947), (6, 306768, 306772), (5, 304388, 304390), (4, 303010, 303011), (4, 351010, 351011),
        (6, 306712, 306716), (5, 304356, 304358), (4, 302950, 302951), (4, 350950, 350951), (6, 306776, 306780),
        (5, 304420, 304422), (4, 303014, 303015), (4, 351014, 351015), (6, 306720, 306724), (5, 304328, 304330),
        (4, 302952, 302953), (4, 350952, 350953), (6, 306784, 306788), (5, 304392, 304394), (4, 303016, 303017),
        (4, 351016, 351017), (6, 306728, 306732), (5, 304360, 304362), (4, 302956, 302957), (4, 350956, 350957),
        (6, 306792, 306796), (5, 304424, 304426), (4, 303020, 303021), (4, 351020, 351021), (6, 306736, 306740),
        (5, 304332, 304334), (4, 302954, 302955), (4, 350954, 350955), (6, 306800, 306804), (5, 304396, 304398),
        (4, 303018, 303019), (4, 351018, 351019), (6, 306744, 306748), (5, 304364, 304366), (4, 302958, 302959),
        (4, 350958, 350959), (6, 306808, 306812), (5, 304428, 304430), (4, 303022, 303023), (4, 351022, 351023),
        (6, 306816, 306820), (5, 304336, 304338), (4, 302960, 302961), (4, 350960, 350961), (6, 306880, 306884),
        (5, 304400, 304402), (4, 303024, 303025), (4, 351024, 351025), (6, 306824, 306828), (5, 304368, 304370),
        (4, 302964, 302965), (4, 350964, 350965), (6, 306888, 306892), (5, 304432, 304434), (4, 303028, 303029),
        (4, 351028, 351029), (6, 306832, 306836), (5, 304340, 304342), (4, 302962, 302963), (4, 350962, 350963),
        (6, 306896, 306900), (5, 304404, 304406), (4, 303026, 303027), (4, 351026, 351027), (6, 306840, 306844),
        (5, 304372, 304374), (4, 302966, 302967), (4, 350966, 350967), (6, 306904, 306908), (5, 304436, 304438),
        (4, 303030, 303031), (4, 351030, 351031), (6, 306848, 306852), (5, 304344, 304346), (4, 302968, 302969),
        (4, 350968, 350969), (6, 306912, 306916), (5, 304408, 304410), (4, 303032, 303033), (4, 351032, 351033),
        (6, 306856, 306860), (5, 304376, 304378), (4, 302972, 302973), (4, 350972, 350973), (6, 306920, 306924),
        (5, 304440, 304442), (4, 303036, 303037), (4, 351036, 351037), (6, 306864, 306868), (5, 304348, 304350),
        (4, 302970, 302971), (4, 350970, 350971), (6, 306928, 306932), (5, 304412, 304414), (4, 303034, 303035),
        (4, 351034, 351035), (6, 306872, 306876), (5, 304380, 304382), (4, 302974, 302975), (4, 350974, 350975),
        (6, 306936, 306940), (5, 304444, 304446), (4, 303038, 303039), (4, 351038, 351039), (12, 288768, 289024),
        (6, 306944, 306948), (5, 303232, 303234), (4, 334368, 334369), (4, 362784, 362785), (6, 307008, 307012),
        (5, 303264, 303266), (4, 334384, 334385), (4, 362800, 362801), (6, 306952, 306956), (5, 303248, 303250),
        (4, 334372, 334373), (4, 362788, 362789), (6, 307016, 307020), (5, 303280, 303282), (4, 334388, 334389),
        (4, 362804, 362805), (6, 306960, 306964), (5, 303236, 303238), (4, 334370, 334371), (4, 362786, 362787),
        (6, 307024, 307028), (5, 303268, 303270), (4, 334386, 334387), (4, 362802, 362803), (6, 306968, 306972),
        (5, 303252, 303254), (4, 334374, 334375), (4, 362790, 362791), (6, 307032, 307036), (5, 303284, 303286),
        (4, 334390, 334391), (4, 362806, 362807), (6, 306976, 306980), (5, 303240, 303242), (4, 334376, 334377),
        (4, 362792, 362793), (6, 307040, 307044), (5, 303272, 303274), (4, 334392, 334393), (4, 362808, 362809),
        (6, 306984, 306988), (5, 303256, 303258), (4, 334380, 334381), (4, 362796, 362797), (6, 307048, 307052),
        (5, 303288, 303290), (4, 334396, 334397), (4, 362812, 362813), (6, 306992, 306996), (5, 303244, 303246),
        (4, 334378, 334379), (4, 362794, 362795), (6, 307056, 307060), (5, 303276, 303278), (4, 334394, 334395),
        (4, 362810, 362811), (6, 307000, 307004), (5, 303260, 303262), (4, 334382, 334383), (4, 362798, 362799),
        (6, 307064, 307068), (5, 303292, 303294), (4, 334398, 334399), (4, 362814, 362815), (6, 334208, 334212),
        (5, 335828, 335830), (4, 334340, 334341), (4, 364300, 364301), (6, 334216, 334220), (5, 335836, 335838),
        (4, 334342, 334343), (4, 364302, 364303), (4, 335806, 335807), (4, 362754, 362755), (5, 362760, 362762),
        (6, 334360, 334364), (5, 334348, 334350), (5, 362764, 362766), (6, 362768, 362772), (9, 358272, 358304),
        (10, 359552, 361088), (6, 307072, 307076), (5, 304448, 304450), (5, 352128, 352130), (6, 307136, 307140),
        (5, 304512, 304514), (5, 352192, 352194), (6, 307080, 307084), (5, 304480, 304482), (5, 352256, 352258),
        (6, 307144, 307148), (5, 304544, 304546), (5, 352320, 352322), (6, 307088, 307092), (5, 304452, 304454),
        (5, 352132, 352134), (6, 307152, 307156), (5, 304516, 304518), (5, 352196, 352198), (6, 307096, 307100),
        (5, 304484, 304486), (5, 352260, 352262), (6, 307160, 307164), (5, 304548, 304550), (5, 352324, 352326),
        (6, 307104, 307108), (5, 304456, 304458), (5, 352136, 352138), (6, 307168, 307172), (5, 304520, 304522),
        (5, 352200, 352202), (6, 307112, 307116), (5, 304488, 304490), (5, 352264, 352266), (6, 307176, 307180),
        (5, 304552, 304554), (5, 352328, 352330), (6, 307120, 307124), (5, 304460, 304462), (5, 352140, 352142),
        (6, 307184, 307188), (5, 304524, 304526), (5, 352204, 352206), (6, 307128, 307132), (5, 304492, 304494),
        (5, 352268, 352270), (6, 307192, 307196), (5, 304556, 304558), (5, 352332, 352334), (6, 307200, 307204),
        (5, 304464, 304466), (5, 352144, 352146), (6, 307264, 307268), (5, 304528, 304530), (5, 352208, 352210),
        (6, 307208, 307212), (5, 304496, 304498), (5, 352272, 352274), (6, 307272, 307276), (5, 304560, 304562),
        (5, 352336, 352338), (6, 307216, 307220), (5, 304468, 304470), (5, 352148, 352150), (6, 307280, 307284),
        (5, 304532, 304534), (5, 352212, 352214), (6, 307224, 307228), (5, 304500, 304502), (5, 352276, 352278),
        (6, 307288, 307292), (5, 304564, 304566), (5, 352340, 352342), (6, 307232, 307236), (5, 304472, 304474),
        (5, 352152, 352154), (6, 307296, 307300), (5, 304536, 304538), (5, 352216, 352218), (6, 307240, 307244),
        (5, 304504, 304506), (5, 352280, 352282), (6, 307304, 307308), (5, 304568, 304570), (5, 352344, 352346),
        (6, 307248, 307252), (5, 304476, 304478), (5, 352156, 352158), (6, 307312, 307316), (5, 304540, 304542),
        (5, 352220, 352222), (6, 307256, 307260), (5, 304508, 304510), (5, 352284, 352286), (6, 307320, 307324),
        (5, 304572, 304574), (5, 352348, 352350), (6, 307328, 307332), (5, 304576, 304578), (5, 352160, 352162),
        (6, 307392, 307396), (5, 304640, 304642), (5, 352224, 352226), (6, 307336, 307340), (5, 304608, 304610),
        (5, 352288, 352290), (6, 307400, 307404), (5, 304672, 304674), (5, 352352, 352354), (6, 307344, 307348),
        (5, 304580, 304582), (5, 352164, 352166), (6, 307408, 307412), (5, 304644, 304646), (5, 352228, 352230),
        (6, 307352, 307356), (5, 304612, 304614), (5, 352292, 352294), (6, 307416, 307420), (5, 304676, 304678),
        (5, 352356, 352358), (6, 307360, 307364), (5, 304584, 304586), (5, 352168, 352170), (6, 307424, 307428),
        (5, 304648, 304650), (5, 352232, 352234), (6, 307368, 307372), (5, 304616, 304618), (5, 352296, 352298),
        (6, 307432, 307436), (5, 304680, 304682), (5, 352360, 352362), (6, 307376, 307380), (5, 304588, 304590),
        (5, 352172, 352174), (6, 307440, 307444), (5, 304652, 304654), (5, 352236, 352238), (6, 307384, 307388),
        (5, 304620, 304622), (5, 352300, 352302), (6, 307448, 307452), (5, 304684, 304686), (5, 352364, 352366),
        (6, 307456, 307460), (5, 304592, 304594), (5, 352176, 352178), (6, 307520, 307524), (5, 304656, 304658),
        (5, 352240, 352242), (6, 307464, 307468), (5, 304624, 304626), (5, 352304, 352306), (6, 307528, 307532),
        (5, 304688, 304690), (5, 352368, 352370), (6, 307472, 307476), (5, 304596, 304598), (5, 352180, 352182),
        (6, 307536, 307540), (5, 304660, 304662), (5, 352244, 352246), (6, 307480, 307484), (5, 304628, 304630),
        (5, 352308, 352310), (6, 307544, 307548), (5, 304692, 304694), (5, 352372, 352374), (6, 307488, 307492),
        (5, 304600, 304602), (5, 352184, 352186), (6, 307552, 307556), (5, 304664, 304666), (5, 352248, 352250),
        (6, 307496, 307500), (5, 304632, 304634), (5, 352312, 352314), (6, 307560, 307564), (5, 304696, 304698),
        (5, 352376, 352378), (6, 307504, 307508), (5, 304604, 304606), (5, 352188, 352190), (6, 307568, 307572),
        (5, 304668, 304670), (5, 352252, 352254), (6, 307512, 307516), (5, 304636, 304638), (5, 352316, 352318),
        (6, 307576, 307580), (5, 304700, 304702), (5, 352380, 352382), (6, 335456, 335460), (5, 334112, 334114),
        (5, 364048, 364050), (6, 334240, 334244), (5, 335040, 335042), (5, 363136, 363138), (6, 335464, 335468),
        (5, 334128, 334130), (5, 363152, 363154), (6, 334248, 334252), (5, 335784, 335786), (5, 363160, 363162),
        (6, 335472, 335476), (5, 334116, 334118), (5, 364052, 364054), (6, 334256, 334260), (5, 335044, 335046),
        (5, 363140, 363142), (6, 335480, 335484), (5, 334132, 334134), (5, 363156, 363158), (6, 334264, 334268),
        (5, 335788, 335790), (5, 363164, 363166), (6, 335856, 335860), (5, 334120, 334122), (5, 364056, 364058),
        (6, 335072, 335076), (5, 335048, 335050), (5, 363144, 363146), (6, 335864, 335868), (5, 334136, 334138),
        (5, 363168, 363170), (6, 335080, 335084), (5, 335796, 335798), (5, 363176, 363178), (6, 334224, 334228),
        (5, 334124, 334126), (5, 364060, 364062), (6, 334232, 334236), (5, 335052, 335054), (5, 363148, 363150),
        (4, 335056, 335057), (4, 362756, 362757), (5, 363172, 363174), (5, 334140, 334142), (4, 335058, 335059),
        (4, 362758, 362759), (5, 335064, 335066), (5, 363180, 363182), (6, 362776, 362780), (11, 348416, 348544),
        (11, 294016, 294144), (9, 318592, 318624), (6, 335104, 335108), (5, 335068, 335070), (5, 363184, 363186),
        (7, 364208, 364216), (8, 363200, 363216), (10, 359616, 361152), (7, 335536, 335544), (5, 335120, 335122),
        (4, 335136, 335137), (4, 363192, 363193), (6, 363456, 363460), (8, 357440, 357456), (7, 363392, 363400),
        (4, 363194, 363195), (4, 335138, 335139), (5, 335124, 335126), (6, 335112, 335116), (8, 333696, 333712),
        (10, 329408, 331712), (10, 329472, 331776), (4, 335060, 335061), (4, 363488, 363489), (5, 363188, 363190),
        (6, 363504, 363508), (7, 363520, 363528), (8, 357472, 357488), (9, 358336, 358368), (11, 294272, 294400),
        (10, 329536, 331840), (9, 318656, 318688), (8, 333728, 333744), (5, 335144, 335146), (4, 335062, 335063),
        (4, 363490, 363491), (6, 363464, 363468), (7, 363584, 363592), (11, 294528, 294656), (10, 329600, 331904),
        (9, 318720, 318752), (8, 317824, 317840), (5, 335152, 335154), (4, 335160, 335161), (4, 363496, 363497),
        (6, 363552, 363556), (7, 363600, 363608), (11, 294784, 294912), (10, 329664, 331968), (9, 318784, 318816),
        (8, 317856, 317872), (5, 335156, 335158), (4, 335162, 335163), (4, 363498, 363499), (6, 363560, 363564),
        (7, 363408, 363416), (11, 295040, 295168), (10, 329728, 332032), (9, 318848, 318880), (8, 317888, 317904),
        (5, 335232, 335234), (4, 335264, 335265), (4, 363776, 363777), (6, 363264, 363268), (7, 362368, 362376),
        (11, 295296, 295424), (10, 329792, 332096), (9, 318912, 318944), (8, 317920, 317936), (5, 335236, 335238),
        (4, 335266, 335267), (4, 363778, 363779), (6, 363272, 363276), (7, 363648, 363656), (11, 295552, 295680),
        (10, 329856, 332160), (9, 318976, 319008), (8, 317952, 317968), (5, 335240, 335242), (4, 335272, 335273),
        (4, 363784, 363785), (6, 363296, 363300), (7, 363664, 363672), (11, 295808, 295936), (10, 329920, 332224),
        (9, 319040, 319072), (8, 317984, 318000), (5, 335244, 335246), (4, 335274, 335275), (4, 363786, 363787),
        (6, 363304, 363308), (7, 362384, 362392), (11, 296064, 296192), (10, 329984, 332288), (9, 319104, 319136),
        (8, 318016, 318032), (5, 335248, 335250), (4, 335280, 335281), (4, 363792, 363793), (6, 363328, 363332),
        (7, 362400, 362408), (11, 296320, 296448), (10, 330048, 332352), (9, 319168, 319200), (8, 318048, 318064),
        (5, 335252, 335254), (4, 335282, 335283), (4, 363794, 363795), (6, 363336, 363340), (7, 363712, 363720),
        (11, 296576, 296704), (10, 330112, 332416), (9, 319232, 319264), (8, 318080, 318096), (5, 335256, 335258),
        (4, 335288, 335289), (4, 363800, 363801), (6, 363360, 363364), (7, 363728, 363736), (11, 296832, 296960),
        (10, 330176, 332480), (9, 319296, 319328), (8, 318112, 318128), (5, 335260, 335262), (4, 335290, 335291),
        (4, 363802, 363803), (6, 363368, 363372), (7, 362416, 362424), (13, 320512, 321024), (11, 297088, 297216),
        (9, 319360, 319392), (8, 335392, 335408), (6, 335296, 335300), (5, 335148, 335150), (5, 363808, 363810),
        (7, 363536, 363544), (10, 359680, 361216), (12, 344576, 344832), (7, 335328, 335336), (5, 335128, 335130),
        (4, 335140, 335141), (4, 363196, 363197), (6, 363472, 363476), (8, 363232, 363248), (7, 363424, 363432),
        (4, 363198, 363199), (4, 335142, 335143), (5, 335132, 335134), (6, 335304, 335308), (8, 333760, 333776),
        (10, 330240, 332544), (10, 330304, 332608), (10, 359744, 361280), (11, 297344, 297472), (10, 330368, 332672),
        (9, 319424, 319456), (8, 333792, 333808), (4, 335312, 335313), (4, 363492, 363493), (5, 363812, 363814),
        (6, 363480, 363484), (7, 363616, 363624), (11, 297600, 297728), (10, 330432, 332736), (9, 327680, 327712),
        (8, 318144, 318160), (4, 335164, 335165), (4, 363500, 363501), (5, 363816, 363818), (6, 363568, 363572),
        (7, 363632, 363640), (11, 297856, 297984), (10, 330496, 332800), (9, 327744, 327776), (8, 318176, 318192),
        (4, 335166, 335167), (4, 363502, 363503), (5, 363820, 363822), (6, 363576, 363580), (7, 363440, 363448),
        (11, 298112, 298240), (10, 330560, 332864), (9, 327808, 327840), (8, 318208, 318224), (4, 335268, 335269),
        (4, 363780, 363781), (5, 363904, 363906), (6, 363280, 363284), (7, 362432, 362440), (11, 298368, 298496),
        (10, 330624, 332928), (9, 327872, 327904), (8, 318240, 318256), (4, 335270, 335271), (4, 363782, 363783),
        (5, 363908, 363910), (6, 363288, 363292), (7, 363680, 363688), (11, 298624, 298752), (10, 330688, 332992),
        (9, 327936, 327968), (8, 318272, 318288), (4, 335276, 335277), (4, 363788, 363789), (5, 363912, 363914),
        (6, 363312, 363316), (7, 363696, 363704), (11, 298880, 299008), (10, 330752, 333056), (9, 328000, 328032),
        (8, 318304, 318320), (4, 335278, 335279), (4, 363790, 363791), (5, 363916, 363918), (6, 363320, 363324),
        (7, 362448, 362456), (11, 299136, 299264), (10, 330816, 333120), (9, 328064, 328096), (8, 318336, 318352),
        (4, 335284, 335285), (4, 363796, 363797), (5, 363920, 363922), (6, 363344, 363348), (7, 362464, 362472),
        (11, 299392, 299520), (10, 330880, 333184), (9, 328128, 328160), (8, 318368, 318384), (4, 335286, 335287),
        (4, 363798, 363799), (5, 363924, 363926), (6, 363352, 363356), (7, 363744, 363752), (11, 299648, 299776),
        (10, 330944, 333248), (9, 328192, 328224), (8, 318400, 318416), (4, 335292, 335293), (4, 363804, 363805),
        (5, 363928, 363930), (6, 363376, 363380), (7, 363760, 363768), (11, 299904, 300032), (10, 331008, 333312),
        (9, 328256, 328288), (8, 318432, 318448), (4, 335294, 335295), (4, 363806, 363807), (5, 363932, 363934),
        (6, 363384, 363388), (7, 362480, 362488), (14, 267264, 322560), (12, 289280, 289536), (8, 335680, 335696),
        (7, 335344, 335352), (4, 335314, 335315), (4, 363494, 363495), (5, 363824, 363826), (6, 363512, 363516),
        (9, 358400, 358432), (10, 359808, 361344), (11, 348672, 348800), (13, 339968, 340480), (14, 335872, 336896),
        (10, 321536, 325632), (7, 321600, 325696), (6, 321608, 325704), (6, 363936, 363940), (8, 364224, 364240),
        (9, 358464, 358496), (11, 348928, 349056), (12, 345088, 345344), (13, 340992, 341504), (14, 337920, 338944),
        (16, 237568, 241664), (16, 253952, 258048), (16, 270336, 274432), (16, 278528, 282624), (14, 326656, 268288),
        (13, 323584, 324096), (12, 289792, 290048), (9, 328320, 328352), (8, 335712, 335728), (8, 362816, 362832),
        (10, 359872, 361408), (7, 334592, 334600), (5, 335320, 335322), (5, 363828, 363830), (6, 363944, 363948),
        (8, 364256, 364272), (5, 334624, 334626), (4, 335316, 335317), (4, 363832, 363833), (6, 363952, 363956),
        (7, 362880, 362888), (5, 334628, 334630), (4, 335318, 335319), (4, 363834, 363835), (6, 363960, 363964),
        (6, 334640, 334644), (6, 362912, 362916), (10, 359936, 361472), (12, 290304, 290560), (9, 328384, 328416),
        (8, 334144, 334160), (8, 362848, 362864), (10, 360000, 361536), (11, 349184, 349312), (12, 290816, 291072),
        (6, 334648, 334652), (6, 362920, 362924), (7, 362176, 362184), (8, 362240, 362256), (9, 358528, 358560),
        (10, 360064, 361600), (11, 349440, 349568), (11, 300160, 300288), (8, 334176, 334192), (7, 334608, 334616),
        (7, 362192, 362200), (9, 328448, 328480), (9, 328512, 328544), (8, 334464, 334480), (8, 362272, 362288),
        (9, 328576, 328608), (7, 334528, 334536), (7, 362896, 362904), (8, 362624, 362640), (9, 328640, 328672),
        (9, 358592, 358624), (11, 349696, 349824), (13, 324608, 325120), (15, 231424, 251904), (12, 291328, 291584),
        (11, 300416, 300544), (9, 328704, 328736), (6, 334544, 334548), (5, 335324, 335326), (5, 362928, 362930),
        (7, 362208, 362216), (8, 362656, 362672), (10, 360128, 361664), (13, 286720, 287232), (14, 269312, 319488),
        (11, 300672, 300800), (10, 331072, 333376), (10, 360192, 361728), (12, 291840, 292096), (13, 287744, 288256),
        (12, 292352, 292608), (11, 300928, 301056), (9, 328768, 328800), (9, 358656, 358688), (9, 328832, 328864),
        (9, 358720, 358752), (10, 360256, 361792), (10, 331136, 333440), (11, 301184, 301312), (12, 292864, 293120),
        (12, 293376, 293632), (8, 334496, 334512), (8, 362048, 362064), (9, 328896, 328928), (10, 331200, 333504),
        (11, 301440, 301568), (11, 301696, 301824), (9, 328960, 328992), (7, 307584, 307592), (7, 362224, 362232),
        (7, 362080, 362088), (7, 307600, 307608), (10, 331264, 333568), (11, 301952, 302080), (10, 331328, 333632),
        (9, 329024, 329056), (7, 307616, 307624), (6, 334552, 334556), (6, 362936, 362940), (5, 362932, 362934),
        (5, 334632, 334634), (6, 334560, 334564), (7, 307632, 307640), (6, 335088, 335092), (5, 334636, 334638),
        (5, 362096, 362098), (5, 362100, 362102), (4, 363836, 363837), (4, 334576, 334577), (6, 334568, 334572),
        (6, 335096, 335100), (4, 334578, 334579), (4, 363838, 363839), (5, 334584, 334586), (4, 334580, 334581),
        (4, 362104, 362105), (5, 334588, 334590), (4, 334582, 334583), (4, 362106, 362107), (5, 362108, 362110),
        (9, 358784, 358816), (10, 360320, 361856), (11, 349952, 350080), (12, 345600, 345856), (13, 342016, 342528),
    ];

    /// rf-l67's 16-word packer with C41's lanes (`tools/pack248.py`): live pages also fill the two trace lanes from
    /// page 4,352 (stream word 69,632, which the sponge rows from `MSG_ROWS` do not absorb). Every cap read stays
    /// inside a whole aligned 64-word block. Runs landing on lanes 41 through 45 have no referenced word.
    pub const PAGE_LOG: usize = 4;
    pub const TRACE_TAIL_PAGE: usize = 4352;
    const LANE_PAGES: usize = 1 << (17 - PAGE_LOG);
    const fn result_pages() -> [[usize; 2]; 61440] {
        let mut pages = [[0; 2]; 61440];
        let mut assigned = [false; 46 * LANE_PAGES];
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
                    let (lane, at) = (page / LANE_PAGES, page % LANE_PAGES);
                    assert!(matches!(lane, 29 | 31 | 33..=45)
                        || (lane == 28 && ((at >= 1280 && at < 4096) || at >= 6272))
                        || (matches!(lane, 30 | 32) && at >= TRACE_TAIL_PAGE));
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

    static RESULT_PAGES: [[usize; 2]; 61440] = result_pages();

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
        if !fs6::params::B_SWAP || w < MSG_LANES * MSG_ROWS {
            Some(stream_base(c) + w)
        } else if w < (1 << 17) {
            // C41: no place from stream word 69,632 to the signature (the trace lane holds result pages there, and
            // the copy's view reads zero: Lean `Lvm6NodeBView.viewB`)
            None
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

    // C27 (review 1), C36: the result runs use lane 28 from word 20,480 (page 1280 of 16 words), directly after the pointer column
    // (`2^HOT_M` words from `PTR_BASE`). The mini-bus build would copy 8,192 count words per copy there instead, so
    // the swap layout is only for the one-hot lookup with at most 2^12 pointer words.
    const _: () = assert!(!fs6::params::B_SWAP || (fs6::params::B_HOTWIRE && PTR_BASE + (1 << fs6::params::HOT_M) <= (28 << 17) + (1280 << PAGE_LOG)));
}
