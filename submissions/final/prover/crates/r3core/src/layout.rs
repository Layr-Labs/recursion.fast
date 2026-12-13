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
/// `X(x' − split + 2^xl·t, l)` (`msg_rows = split` at P17; C36, shape B: `msg_rows = 4096`, so the rows from 4096 to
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

/// Shape B commits 46 2^17-word lanes, of which 41 can be nonzero. SP, Y, pointers and X end before lane 29.
/// Traces use lanes 30 and 32. Lanes 29, 31, 33..=40, lane 28's spare ranges and the trace lanes' tails carry
/// the two copies' referenced result pages, which also contain both signature prefixes; lanes 41..=45 are zero.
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
    /// C36: the rows of a half that absorb the child's trace (`TRACE_ROWS = 3,892` of them are the digest's); the
    /// rows from here to the split absorb zero, so the trace lanes are free from stream word `17·4096 = 69,632`.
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

    pub const RESULT_RUNS: [(usize, usize, usize); 2510] = [
        (14, 118272, 125440), (13, 115456, 118016), (7, 158640, 158644), (7, 178336, 178340), (7, 158648, 158652), (7, 178344, 178348),
        (7, 158656, 158660), (7, 178352, 178356), (7, 158664, 158668), (7, 178360, 178364), (7, 158672, 158676), (7, 178368, 178372),
        (7, 158680, 158684), (7, 178376, 178380), (7, 158688, 158692), (7, 178384, 178388), (7, 158696, 158700), (7, 178392, 178396),
        (7, 158704, 158708), (7, 178400, 178404), (7, 158712, 158716), (7, 178408, 178412), (7, 158720, 158724), (7, 178416, 178420),
        (7, 158728, 158732), (7, 178424, 178428), (7, 158736, 158740), (7, 178432, 178436), (7, 158744, 158748), (7, 178440, 178444),
        (7, 158752, 158756), (7, 178448, 178452), (7, 158760, 158764), (7, 178456, 178460), (7, 158768, 158772), (7, 178464, 178468),
        (7, 158776, 158780), (7, 178472, 178476), (7, 158784, 158788), (7, 178480, 178484), (7, 158792, 158796), (7, 178488, 178492),
        (7, 158800, 158804), (7, 178496, 178500), (7, 158808, 158812), (7, 178504, 178508), (7, 158816, 158820), (7, 178512, 178516),
        (7, 158824, 158828), (7, 178520, 178524), (7, 158832, 158836), (7, 178528, 178532), (7, 158840, 158844), (7, 178536, 178540),
        (7, 158848, 158852), (7, 178544, 178548), (7, 158856, 158860), (7, 178552, 178556), (7, 158864, 158868), (7, 178560, 178564),
        (7, 158872, 158876), (7, 178568, 178572), (7, 158880, 158884), (7, 178576, 178580), (7, 158888, 158892), (7, 178584, 178588),
        (7, 158896, 158900), (7, 178592, 178596), (7, 158904, 158908), (7, 178600, 178604), (7, 158912, 158916), (7, 178608, 178612),
        (7, 158920, 158924), (7, 178616, 178620), (7, 158928, 158932), (7, 178624, 178628), (7, 158936, 158940), (7, 178632, 178636),
        (8, 160808, 162856), (6, 160806, 162854), (6, 180192, 180194), (7, 178640, 178644), (11, 117824, 160832), (12, 115328, 117888),
        (10, 152128, 152160), (7, 158944, 158948), (6, 165688, 165690), (5, 167056, 167057), (5, 181404, 181405), (8, 177984, 177992),
        (9, 177344, 177360), (11, 174080, 174144), (12, 172544, 172672), (8, 155744, 155752), (5, 167058, 167059), (5, 181406, 181407),
        (6, 180196, 180198), (7, 178648, 178652), (8, 155760, 155768), (5, 167060, 167061), (5, 181408, 181409), (6, 180200, 180202),
        (7, 178656, 178660), (8, 155776, 155784), (5, 167062, 167063), (5, 181410, 181411), (6, 180204, 180206), (7, 178664, 178668),
        (8, 155792, 155800), (5, 167064, 167065), (5, 181412, 181413), (6, 180208, 180210), (7, 178672, 178676), (8, 155808, 155816),
        (5, 167066, 167067), (5, 181414, 181415), (6, 180212, 180214), (7, 178680, 178684), (8, 155824, 155832), (5, 167068, 167069),
        (5, 181416, 181417), (6, 180216, 180218), (7, 178688, 178692), (8, 155840, 155848), (5, 167070, 167071), (5, 181418, 181419),
        (6, 180220, 180222), (7, 178696, 178700), (8, 155856, 155864), (5, 167072, 167073), (5, 181420, 181421), (6, 180224, 180226),
        (7, 178704, 178708), (8, 155872, 155880), (5, 167074, 167075), (5, 181422, 181423), (6, 180228, 180230), (7, 178712, 178716),
        (8, 155888, 155896), (5, 167076, 167077), (5, 181424, 181425), (6, 180232, 180234), (7, 178720, 178724), (8, 155904, 155912),
        (5, 167078, 167079), (5, 181426, 181427), (6, 180236, 180238), (7, 178728, 178732), (8, 155920, 155928), (5, 167080, 167081),
        (5, 181428, 181429), (6, 180240, 180242), (7, 178736, 178740), (8, 155936, 155944), (5, 167082, 167083), (5, 181430, 181431),
        (6, 180244, 180246), (7, 178744, 178748), (8, 155952, 155960), (5, 167084, 167085), (5, 181432, 181433), (6, 180248, 180250),
        (7, 178752, 178756), (8, 155968, 155976), (5, 167086, 167087), (5, 181434, 181435), (6, 180252, 180254), (7, 178760, 178764),
        (8, 155984, 155992), (5, 167088, 167089), (5, 181436, 181437), (6, 180256, 180258), (7, 178768, 178772), (8, 156000, 156008),
        (5, 167090, 167091), (5, 181438, 181439), (6, 180260, 180262), (7, 178776, 178780), (8, 156016, 156024), (5, 167092, 167093),
        (5, 181440, 181441), (6, 180264, 180266), (7, 178784, 178788), (8, 156032, 156040), (5, 167094, 167095), (5, 181442, 181443),
        (6, 180268, 180270), (7, 178792, 178796), (8, 156048, 156056), (5, 167096, 167097), (5, 181444, 181445), (6, 180272, 180274),
        (7, 178800, 178804), (8, 156064, 156072), (5, 167098, 167099), (5, 181446, 181447), (6, 180276, 180278), (7, 178808, 178812),
        (8, 156080, 156088), (5, 167100, 167101), (5, 181448, 181449), (6, 180280, 180282), (7, 178816, 178820), (8, 156096, 156104),
        (5, 167102, 167103), (5, 181450, 181451), (6, 180284, 180286), (7, 178824, 178828), (8, 156112, 156120), (5, 167104, 167105),
        (5, 181452, 181453), (6, 180288, 180290), (7, 178832, 178836), (8, 156128, 156136), (5, 167106, 167107), (5, 181454, 181455),
        (6, 180292, 180294), (7, 178840, 178844), (8, 156144, 156152), (5, 167108, 167109), (5, 181456, 181457), (6, 180296, 180298),
        (7, 178848, 178852), (8, 156160, 156168), (5, 167110, 167111), (5, 181458, 181459), (6, 180300, 180302), (7, 178856, 178860),
        (8, 156176, 156184), (5, 167112, 167113), (5, 181460, 181461), (6, 180304, 180306), (7, 178864, 178868), (8, 156192, 156200),
        (5, 167114, 167115), (5, 181462, 181463), (6, 180308, 180310), (7, 178872, 178876), (8, 156208, 156216), (5, 167116, 167117),
        (5, 181464, 181465), (6, 180312, 180314), (7, 178880, 178884), (8, 156224, 156232), (5, 167118, 167119), (5, 181466, 181467),
        (6, 180316, 180318), (7, 178888, 178892), (8, 156240, 156248), (5, 167120, 167121), (5, 181468, 181469), (6, 180320, 180322),
        (7, 178896, 178900), (8, 156256, 156264), (5, 167122, 167123), (5, 181470, 181471), (6, 180324, 180326), (7, 178904, 178908),
        (8, 156272, 156280), (5, 167124, 167125), (5, 181472, 181473), (6, 180328, 180330), (7, 178912, 178916), (8, 156288, 156296),
        (5, 167126, 167127), (5, 181474, 181475), (6, 180332, 180334), (7, 178920, 178924), (8, 156304, 156312), (5, 167128, 167129),
        (5, 181476, 181477), (6, 180336, 180338), (7, 178928, 178932), (8, 156320, 156328), (5, 167130, 167131), (5, 181478, 181479),
        (6, 180340, 180342), (7, 178936, 178940), (8, 156336, 156344), (5, 167132, 167133), (5, 181480, 181481), (6, 180344, 180346),
        (7, 178944, 178948), (8, 156352, 156360), (5, 167134, 167135), (5, 181482, 181483), (6, 180348, 180350), (7, 178952, 178956),
        (8, 156368, 156376), (5, 167136, 167137), (5, 181484, 181485), (6, 180352, 180354), (7, 178960, 178964), (8, 156384, 156392),
        (5, 167138, 167139), (5, 181486, 181487), (6, 180356, 180358), (7, 178968, 178972), (8, 156400, 156408), (5, 167140, 167141),
        (5, 181488, 181489), (6, 180360, 180362), (7, 178976, 178980), (8, 156416, 156424), (5, 167142, 167143), (5, 181490, 181491),
        (6, 180364, 180366), (7, 178984, 178988), (8, 156432, 156440), (5, 167144, 167145), (5, 181492, 181493), (6, 180368, 180370),
        (7, 178992, 178996), (8, 156448, 156456), (5, 167146, 167147), (5, 181494, 181495), (6, 180372, 180374), (7, 179000, 179004),
        (8, 156464, 156472), (5, 167148, 167149), (5, 181496, 181497), (6, 180376, 180378), (7, 179008, 179012), (8, 156480, 156488),
        (5, 167150, 167151), (5, 181498, 181499), (6, 180380, 180382), (7, 179016, 179020), (8, 156496, 156504), (5, 167152, 167153),
        (5, 181500, 181501), (6, 180384, 180386), (7, 179024, 179028), (8, 156512, 156520), (5, 167154, 167155), (5, 181502, 181503),
        (6, 180388, 180390), (7, 179032, 179036), (8, 156528, 156536), (5, 167156, 167157), (5, 181504, 181505), (6, 180392, 180394),
        (7, 179040, 179044), (8, 156544, 156552), (5, 167158, 167159), (5, 181506, 181507), (6, 180396, 180398), (7, 179048, 179052),
        (8, 156560, 156568), (5, 167160, 167161), (5, 181508, 181509), (6, 180400, 180402), (7, 179056, 179060), (8, 156576, 156584),
        (5, 167162, 167163), (5, 181510, 181511), (6, 180404, 180406), (7, 179064, 179068), (8, 156592, 156600), (5, 167164, 167165),
        (5, 181512, 181513), (6, 180408, 180410), (7, 179072, 179076), (8, 156608, 156616), (5, 167166, 167167), (5, 181514, 181515),
        (6, 180412, 180414), (7, 179080, 179084), (8, 156624, 156632), (5, 167168, 167169), (5, 181516, 181517), (6, 180416, 180418),
        (7, 179088, 179092), (8, 156640, 156648), (5, 167170, 167171), (5, 181518, 181519), (6, 180420, 180422), (7, 179096, 179100),
        (8, 156656, 156664), (5, 167172, 167173), (5, 181520, 181521), (6, 180424, 180426), (7, 179104, 179108), (8, 156672, 156680),
        (5, 167174, 167175), (5, 181522, 181523), (6, 180428, 180430), (7, 179112, 179116), (8, 156688, 156696), (5, 167176, 167177),
        (5, 181524, 181525), (6, 180432, 180434), (7, 179120, 179124), (8, 156704, 156712), (5, 167178, 167179), (5, 181526, 181527),
        (6, 180436, 180438), (7, 179128, 179132), (8, 156720, 156728), (5, 167180, 167181), (5, 181528, 181529), (6, 180440, 180442),
        (7, 179136, 179140), (8, 156736, 156744), (5, 167182, 167183), (5, 181530, 181531), (6, 180444, 180446), (7, 179144, 179148),
        (8, 156752, 156760), (5, 167184, 167185), (5, 181532, 181533), (6, 180448, 180450), (7, 179152, 179156), (8, 156768, 156776),
        (5, 167186, 167187), (5, 181534, 181535), (6, 180452, 180454), (7, 179160, 179164), (8, 156784, 156792), (5, 167188, 167189),
        (5, 181536, 181537), (6, 180456, 180458), (7, 179168, 179172), (8, 156800, 156808), (5, 167190, 167191), (5, 181538, 181539),
        (6, 180460, 180462), (7, 179176, 179180), (8, 156816, 156824), (5, 167192, 167193), (5, 181540, 181541), (6, 180464, 180466),
        (7, 179184, 179188), (8, 156832, 156840), (5, 167194, 167195), (5, 181542, 181543), (6, 180468, 180470), (7, 179192, 179196),
        (8, 156848, 156856), (5, 167196, 167197), (5, 181544, 181545), (6, 180472, 180474), (7, 179200, 179204), (8, 156864, 156872),
        (5, 167198, 167199), (5, 181546, 181547), (6, 180476, 180478), (7, 179208, 179212), (8, 156880, 156888), (5, 167200, 167201),
        (5, 181548, 181549), (6, 180480, 180482), (7, 179216, 179220), (8, 156896, 156904), (5, 167202, 167203), (5, 181550, 181551),
        (6, 180484, 180486), (7, 179224, 179228), (8, 156912, 156920), (5, 167204, 167205), (5, 181552, 181553), (6, 180488, 180490),
        (7, 179232, 179236), (8, 156928, 156936), (5, 167206, 167207), (5, 181554, 181555), (6, 180492, 180494), (7, 179240, 179244),
        (8, 156944, 156952), (5, 167208, 167209), (5, 181556, 181557), (6, 180496, 180498), (7, 179248, 179252), (8, 156960, 156968),
        (5, 167210, 167211), (5, 181558, 181559), (6, 180500, 180502), (7, 179256, 179260), (8, 156976, 156984), (5, 167212, 167213),
        (5, 181560, 181561), (6, 180504, 180506), (7, 179264, 179268), (8, 156992, 157000), (5, 167214, 167215), (5, 181562, 181563),
        (6, 180508, 180510), (7, 179272, 179276), (8, 157008, 157016), (5, 167216, 167217), (5, 181564, 181565), (6, 180512, 180514),
        (7, 179280, 179284), (8, 157024, 157032), (5, 167218, 167219), (5, 181566, 181567), (6, 180516, 180518), (7, 179288, 179292),
        (8, 157040, 157048), (5, 167220, 167221), (5, 181568, 181569), (6, 180520, 180522), (7, 179296, 179300), (8, 157056, 157064),
        (5, 167222, 167223), (5, 181570, 181571), (6, 180524, 180526), (7, 179304, 179308), (8, 157072, 157080), (5, 167224, 167225),
        (5, 181572, 181573), (6, 180528, 180530), (7, 179312, 179316), (8, 157088, 157096), (5, 167226, 167227), (5, 181574, 181575),
        (6, 180532, 180534), (7, 179320, 179324), (8, 157104, 157112), (5, 167228, 167229), (5, 181576, 181577), (6, 180536, 180538),
        (7, 179328, 179332), (8, 157120, 157128), (5, 167230, 167231), (5, 181578, 181579), (6, 180540, 180542), (7, 179336, 179340),
        (8, 157136, 157144), (5, 167232, 167233), (5, 181580, 181581), (6, 180544, 180546), (7, 179344, 179348), (8, 157152, 157160),
        (5, 167234, 167235), (5, 181582, 181583), (6, 180548, 180550), (7, 179352, 179356), (8, 157168, 157176), (5, 167236, 167237),
        (5, 181584, 181585), (6, 180552, 180554), (7, 179360, 179364), (8, 157184, 157192), (5, 167238, 167239), (5, 181586, 181587),
        (6, 180556, 180558), (7, 179368, 179372), (8, 157200, 157208), (5, 167240, 167241), (5, 181588, 181589), (6, 180560, 180562),
        (7, 179376, 179380), (8, 157216, 157224), (5, 167242, 167243), (5, 181590, 181591), (6, 180564, 180566), (7, 179384, 179388),
        (8, 157232, 157240), (5, 167244, 167245), (5, 181592, 181593), (6, 180568, 180570), (7, 179392, 179396), (8, 157248, 157256),
        (5, 167246, 167247), (5, 181594, 181595), (6, 180572, 180574), (7, 179400, 179404), (8, 157264, 157272), (5, 167248, 167249),
        (5, 181596, 181597), (6, 180576, 180578), (7, 179408, 179412), (8, 157280, 157288), (5, 167250, 167251), (5, 181598, 181599),
        (6, 180580, 180582), (7, 179416, 179420), (8, 157296, 157304), (5, 167252, 167253), (5, 181600, 181601), (6, 180584, 180586),
        (7, 179424, 179428), (8, 157312, 157320), (5, 167254, 167255), (5, 181602, 181603), (6, 180588, 180590), (7, 179432, 179436),
        (8, 157328, 157336), (5, 167256, 167257), (5, 181604, 181605), (6, 180592, 180594), (7, 179440, 179444), (8, 157344, 157352),
        (5, 167258, 167259), (5, 181606, 181607), (6, 180596, 180598), (7, 179448, 179452), (8, 157360, 157368), (5, 167260, 167261),
        (5, 181608, 181609), (6, 180600, 180602), (7, 179456, 179460), (8, 157376, 157384), (5, 167262, 167263), (5, 181610, 181611),
        (6, 180604, 180606), (7, 179464, 179468), (8, 157392, 157400), (5, 167264, 167265), (5, 181612, 181613), (6, 180608, 180610),
        (7, 179472, 179476), (8, 157408, 157416), (5, 167266, 167267), (5, 181614, 181615), (6, 180612, 180614), (7, 179480, 179484),
        (8, 157424, 157432), (5, 167268, 167269), (5, 181616, 181617), (6, 180616, 180618), (7, 179488, 179492), (8, 157440, 157448),
        (5, 167270, 167271), (5, 181618, 181619), (6, 180620, 180622), (7, 179496, 179500), (8, 157456, 157464), (5, 167272, 167273),
        (5, 181620, 181621), (6, 180624, 180626), (7, 179504, 179508), (8, 157472, 157480), (5, 167274, 167275), (5, 181622, 181623),
        (6, 180628, 180630), (7, 179512, 179516), (8, 157488, 157496), (5, 167276, 167277), (5, 181624, 181625), (6, 180632, 180634),
        (7, 179520, 179524), (8, 157504, 157512), (5, 167278, 167279), (5, 181626, 181627), (6, 180636, 180638), (7, 179528, 179532),
        (8, 157520, 157528), (5, 167280, 167281), (5, 181628, 181629), (6, 180640, 180642), (7, 179536, 179540), (8, 157536, 157544),
        (5, 167282, 167283), (5, 181630, 181631), (6, 180644, 180646), (7, 179544, 179548), (8, 157552, 157560), (5, 167284, 167285),
        (5, 181632, 181633), (6, 180648, 180650), (7, 179552, 179556), (10, 175744, 175776), (11, 174208, 174272), (12, 125056, 133248),
        (9, 160816, 162864), (9, 177376, 177392), (10, 175808, 175840), (11, 174336, 174400), (7, 158952, 158956), (7, 179560, 179564),
        (7, 158960, 158964), (7, 179568, 179572), (7, 158968, 158972), (7, 179576, 179580), (7, 158976, 158980), (7, 179584, 179588),
        (7, 158984, 158988), (7, 179592, 179596), (7, 158992, 158996), (7, 179600, 179604), (7, 159000, 159004), (7, 179608, 179612),
        (7, 159008, 159012), (7, 179616, 179620), (7, 159016, 159020), (7, 179624, 179628), (7, 159024, 159028), (7, 179632, 179636),
        (7, 159032, 159036), (7, 179640, 179644), (7, 159040, 159044), (7, 179648, 179652), (7, 159048, 159052), (7, 179656, 179660),
        (7, 159056, 159060), (7, 179664, 179668), (7, 159064, 159068), (7, 179672, 179676), (7, 159072, 159076), (7, 179680, 179684),
        (7, 159080, 159084), (7, 179688, 179692), (7, 159088, 159092), (7, 179696, 179700), (9, 177408, 177424), (10, 175872, 175904),
        (11, 174464, 174528), (11, 162880, 147712), (10, 152192, 152224), (9, 154496, 154512), (7, 159096, 159100), (6, 165692, 165694),
        (6, 180652, 180654), (8, 178000, 178008), (7, 159104, 159108), (6, 165696, 165698), (6, 180656, 180658), (7, 159112, 159116),
        (6, 165700, 165702), (6, 180660, 180662), (7, 159120, 159124), (6, 165704, 165706), (6, 180664, 180666), (7, 159128, 159132),
        (6, 165708, 165710), (6, 180668, 180670), (7, 159136, 159140), (6, 165712, 165714), (6, 180672, 180674), (7, 159144, 159148),
        (6, 165716, 165718), (6, 180676, 180678), (7, 159152, 159156), (6, 165720, 165722), (6, 180680, 180682), (7, 159160, 159164),
        (6, 165724, 165726), (6, 180684, 180686), (7, 159168, 159172), (6, 165728, 165730), (6, 180688, 180690), (7, 159176, 159180),
        (6, 165732, 165734), (6, 180692, 180694), (7, 159184, 159188), (6, 165736, 165738), (6, 180696, 180698), (7, 159192, 159196),
        (6, 165740, 165742), (6, 180700, 180702), (7, 159200, 159204), (6, 165744, 165746), (6, 180704, 180706), (7, 159208, 159212),
        (6, 165748, 165750), (6, 180708, 180710), (7, 159216, 159220), (6, 165752, 165754), (6, 180712, 180714), (7, 159224, 159228),
        (6, 165756, 165758), (6, 180716, 180718), (7, 159232, 159236), (6, 165760, 165762), (6, 180720, 180722), (7, 159240, 159244),
        (6, 165764, 165766), (6, 180724, 180726), (7, 159248, 159252), (6, 165768, 165770), (6, 180728, 180730), (7, 159256, 159260),
        (6, 165772, 165774), (6, 180732, 180734), (7, 159264, 159268), (6, 165776, 165778), (6, 180736, 180738), (7, 159272, 159276),
        (6, 165780, 165782), (6, 180740, 180742), (7, 159280, 159284), (6, 165784, 165786), (6, 180744, 180746), (7, 159288, 159292),
        (6, 165788, 165790), (6, 180748, 180750), (7, 159296, 159300), (6, 165792, 165794), (6, 180752, 180754), (7, 159304, 159308),
        (6, 165796, 165798), (6, 180756, 180758), (7, 159312, 159316), (6, 165800, 165802), (6, 180760, 180762), (7, 159320, 159324),
        (6, 165804, 165806), (6, 180764, 180766), (7, 159328, 159332), (6, 165808, 165810), (6, 180768, 180770), (7, 159336, 159340),
        (6, 165812, 165814), (6, 180772, 180774), (7, 159344, 159348), (6, 165816, 165818), (6, 180776, 180778), (7, 159352, 159356),
        (6, 165820, 165822), (6, 180780, 180782), (7, 159360, 159364), (6, 165824, 165826), (6, 180784, 180786), (7, 159368, 159372),
        (6, 165828, 165830), (6, 180788, 180790), (7, 159376, 159380), (6, 165832, 165834), (6, 180792, 180794), (7, 159384, 159388),
        (6, 165836, 165838), (6, 180796, 180798), (7, 159392, 159396), (6, 165840, 165842), (6, 180800, 180802), (7, 159400, 159404),
        (6, 165844, 165846), (6, 180804, 180806), (7, 159408, 159412), (6, 165848, 165850), (6, 180808, 180810), (7, 159416, 159420),
        (6, 165852, 165854), (6, 180812, 180814), (7, 159424, 159428), (6, 165856, 165858), (6, 180816, 180818), (7, 159432, 159436),
        (6, 165860, 165862), (6, 180820, 180822), (7, 159440, 159444), (6, 165864, 165866), (6, 180824, 180826), (7, 159448, 159452),
        (6, 165868, 165870), (6, 180828, 180830), (7, 159456, 159460), (6, 165872, 165874), (6, 180832, 180834), (7, 159464, 159468),
        (6, 165876, 165878), (6, 180836, 180838), (7, 159472, 159476), (6, 165880, 165882), (6, 180840, 180842), (7, 159480, 159484),
        (6, 165884, 165886), (6, 180844, 180846), (7, 159488, 159492), (6, 165888, 165890), (6, 180848, 180850), (7, 159496, 159500),
        (6, 165892, 165894), (6, 180852, 180854), (7, 159504, 159508), (6, 165896, 165898), (6, 180856, 180858), (7, 159512, 159516),
        (6, 165900, 165902), (6, 180860, 180862), (7, 159520, 159524), (6, 165904, 165906), (6, 180864, 180866), (7, 159528, 159532),
        (6, 165908, 165910), (6, 180868, 180870), (7, 159536, 159540), (6, 165912, 165914), (6, 180872, 180874), (7, 159544, 159548),
        (6, 165916, 165918), (6, 180876, 180878), (7, 159552, 159556), (6, 165920, 165922), (6, 180880, 180882), (7, 159560, 159564),
        (6, 165924, 165926), (6, 180884, 180886), (9, 177440, 177456), (10, 175936, 175968), (11, 147776, 147840), (9, 154528, 154544),
        (9, 177472, 177488), (10, 176000, 176032), (7, 159568, 159572), (7, 179704, 179708), (7, 159576, 159580), (7, 179712, 179716),
        (7, 159584, 159588), (7, 179720, 179724), (7, 159592, 159596), (7, 179728, 179732), (7, 159600, 159604), (7, 179736, 179740),
        (7, 159608, 159612), (7, 179744, 179748), (7, 159616, 159620), (7, 179752, 179756), (7, 159624, 159628), (7, 179760, 179764),
        (7, 159632, 159636), (7, 179768, 179772), (7, 159640, 159644), (7, 179776, 179780), (9, 177504, 177520), (10, 176064, 176096),
        (10, 152256, 152288), (8, 157568, 157576), (6, 165928, 165930), (6, 180888, 180890), (7, 179784, 179788), (9, 177536, 177552),
        (11, 174592, 174656), (12, 172800, 172928), (12, 160896, 162944), (10, 152320, 152352), (7, 159648, 159652), (7, 179792, 179796),
        (8, 178016, 178024), (8, 157584, 157592), (7, 159656, 159660), (6, 165932, 165934), (5, 167286, 167287), (5, 181634, 181635),
        (6, 165936, 165938), (5, 167288, 167289), (5, 181636, 181637), (7, 179800, 179804), (8, 157600, 157608), (6, 165940, 165942),
        (5, 167290, 167291), (5, 181638, 181639), (7, 179808, 179812), (7, 159664, 159668), (5, 167292, 167293), (5, 181640, 181641),
        (6, 180892, 180894), (10, 176128, 176160), (11, 147904, 147968), (7, 159672, 159676), (7, 179816, 179820), (7, 159680, 159684),
        (7, 179824, 179828), (7, 159688, 159692), (7, 179832, 179836), (7, 159696, 159700), (7, 179840, 179844), (7, 159704, 159708),
        (7, 179848, 179852), (7, 159712, 159716), (7, 179856, 179860), (7, 159720, 159724), (7, 179864, 179868), (7, 159728, 159732),
        (7, 179872, 179876), (10, 152384, 152416), (10, 176192, 176224), (11, 174720, 174784), (6, 165944, 165946), (5, 167294, 167295),
        (5, 181642, 181643), (6, 165948, 165950), (5, 167296, 167297), (5, 181644, 181645), (6, 165952, 165954), (5, 167298, 167299),
        (5, 181646, 181647), (6, 165956, 165958), (5, 167300, 167301), (5, 181648, 181649), (6, 165960, 165962), (5, 167302, 167303),
        (5, 181650, 181651), (6, 165964, 165966), (5, 167304, 167305), (5, 181652, 181653), (6, 165968, 165970), (5, 167306, 167307),
        (5, 181654, 181655), (6, 165972, 165974), (5, 167308, 167309), (5, 181656, 181657), (6, 165976, 165978), (5, 167310, 167311),
        (5, 181658, 181659), (6, 165980, 165982), (5, 167312, 167313), (5, 181660, 181661), (6, 165984, 165986), (5, 167314, 167315),
        (5, 181662, 181663), (6, 165988, 165990), (5, 167316, 167317), (5, 181664, 181665), (6, 165992, 165994), (5, 167318, 167319),
        (5, 181666, 181667), (6, 165996, 165998), (5, 167320, 167321), (5, 181668, 181669), (6, 166000, 166002), (5, 167322, 167323),
        (5, 181670, 181671), (6, 166004, 166006), (5, 167324, 167325), (5, 181672, 181673), (6, 166008, 166010), (5, 167326, 167327),
        (5, 181674, 181675), (6, 166012, 166014), (5, 167328, 167329), (5, 181676, 181677), (6, 166016, 166018), (5, 167330, 167331),
        (5, 181678, 181679), (6, 166020, 166022), (5, 167332, 167333), (5, 181680, 181681), (6, 166024, 166026), (5, 167334, 167335),
        (5, 181682, 181683), (6, 166028, 166030), (5, 167336, 167337), (5, 181684, 181685), (6, 166032, 166034), (5, 167338, 167339),
        (5, 181686, 181687), (6, 166036, 166038), (5, 167340, 167341), (5, 181688, 181689), (6, 166040, 166042), (5, 167342, 167343),
        (5, 181690, 181691), (6, 166044, 166046), (5, 167344, 167345), (5, 181692, 181693), (6, 166048, 166050), (5, 167346, 167347),
        (5, 181694, 181695), (6, 166052, 166054), (5, 167348, 167349), (5, 181696, 181697), (6, 166056, 166058), (5, 167350, 167351),
        (5, 181698, 181699), (6, 166060, 166062), (5, 167352, 167353), (5, 181700, 181701), (6, 166064, 166066), (5, 167354, 167355),
        (5, 181702, 181703), (7, 159736, 159740), (5, 167356, 167357), (5, 181704, 181705), (6, 180896, 180898), (7, 179880, 179884),
        (8, 178032, 178040), (9, 177568, 177584), (10, 176256, 176288), (11, 174848, 174912), (13, 171008, 171264), (8, 157616, 157624),
        (7, 163840, 163844), (6, 166068, 166070), (6, 180900, 180902), (8, 157632, 157640), (7, 163848, 163852), (6, 166072, 166074),
        (6, 180904, 180906), (8, 157648, 157656), (7, 163856, 163860), (6, 166076, 166078), (6, 180908, 180910), (8, 157664, 157672),
        (7, 163864, 163868), (6, 166080, 166082), (6, 180912, 180914), (8, 157680, 157688), (7, 163872, 163876), (6, 166084, 166086),
        (6, 180916, 180918), (8, 157696, 157704), (7, 163880, 163884), (6, 166088, 166090), (6, 180920, 180922), (8, 157712, 157720),
        (7, 163888, 163892), (6, 166092, 166094), (6, 180924, 180926), (8, 157728, 157736), (7, 163896, 163900), (6, 166096, 166098),
        (6, 180928, 180930), (8, 157744, 157752), (7, 163904, 163908), (6, 166100, 166102), (6, 180932, 180934), (8, 157760, 157768),
        (7, 163912, 163916), (6, 166104, 166106), (6, 180936, 180938), (8, 157776, 157784), (7, 163920, 163924), (6, 166108, 166110),
        (6, 180940, 180942), (8, 157792, 157800), (7, 163928, 163932), (6, 166112, 166114), (6, 180944, 180946), (8, 157808, 157816),
        (7, 163936, 163940), (6, 166116, 166118), (6, 180948, 180950), (8, 157824, 157832), (7, 163944, 163948), (6, 166120, 166122),
        (6, 180952, 180954), (8, 157840, 157848), (7, 163952, 163956), (6, 166124, 166126), (6, 180956, 180958), (8, 157856, 157864),
        (7, 163960, 163964), (6, 166128, 166130), (6, 180960, 180962), (8, 157872, 157880), (7, 163968, 163972), (6, 166132, 166134),
        (6, 180964, 180966), (8, 157888, 157896), (7, 163976, 163980), (6, 166136, 166138), (6, 180968, 180970), (8, 157904, 157912),
        (7, 163984, 163988), (6, 166140, 166142), (6, 180972, 180974), (8, 157920, 157928), (7, 163992, 163996), (6, 166144, 166146),
        (6, 180976, 180978), (8, 157936, 157944), (7, 164000, 164004), (6, 166148, 166150), (6, 180980, 180982), (8, 157952, 157960),
        (7, 164008, 164012), (6, 166152, 166154), (6, 180984, 180986), (8, 157968, 157976), (7, 164016, 164020), (6, 166156, 166158),
        (6, 180988, 180990), (8, 157984, 157992), (7, 164024, 164028), (6, 166160, 166162), (6, 180992, 180994), (8, 158000, 158008),
        (7, 164032, 164036), (6, 166164, 166166), (6, 180996, 180998), (8, 158016, 158024), (7, 164040, 164044), (6, 166168, 166170),
        (6, 181000, 181002), (8, 158032, 158040), (7, 164048, 164052), (6, 166172, 166174), (6, 181004, 181006), (8, 158048, 158056),
        (7, 164056, 164060), (6, 166176, 166178), (6, 181008, 181010), (8, 158064, 158072), (7, 164064, 164068), (6, 166180, 166182),
        (6, 181012, 181014), (8, 158080, 158088), (7, 164072, 164076), (6, 166184, 166186), (6, 181016, 181018), (8, 158096, 158104),
        (7, 164080, 164084), (6, 166188, 166190), (6, 181020, 181022), (9, 154560, 154576), (7, 164088, 164092), (7, 179888, 179892),
        (8, 178048, 178056), (9, 177600, 177616), (10, 176320, 176352), (7, 164096, 164100), (5, 167358, 167359), (5, 181706, 181707),
        (6, 181024, 181026), (7, 164104, 164108), (5, 167360, 167361), (5, 181708, 181709), (6, 181028, 181030), (7, 164112, 164116),
        (5, 167362, 167363), (5, 181710, 181711), (6, 181032, 181034), (7, 164120, 164124), (5, 167364, 167365), (5, 181712, 181713),
        (6, 181036, 181038), (7, 164128, 164132), (5, 167366, 167367), (5, 181714, 181715), (6, 181040, 181042), (7, 164136, 164140),
        (5, 167368, 167369), (5, 181716, 181717), (6, 181044, 181046), (7, 164144, 164148), (5, 167370, 167371), (5, 181718, 181719),
        (6, 181048, 181050), (7, 164152, 164156), (5, 167372, 167373), (5, 181720, 181721), (6, 181052, 181054), (12, 173056, 173184),
        (7, 164160, 164164), (6, 166192, 166194), (5, 167374, 167375), (5, 181722, 181723), (7, 164168, 164172), (6, 166196, 166198),
        (5, 167376, 167377), (5, 181724, 181725), (7, 164176, 164180), (6, 166200, 166202), (5, 167378, 167379), (5, 181726, 181727),
        (7, 164184, 164188), (6, 166204, 166206), (5, 167380, 167381), (5, 181728, 181729), (7, 164192, 164196), (6, 166208, 166210),
        (5, 167382, 167383), (5, 181730, 181731), (7, 164200, 164204), (6, 166212, 166214), (5, 167384, 167385), (5, 181732, 181733),
        (7, 164208, 164212), (6, 166216, 166218), (5, 167386, 167387), (5, 181734, 181735), (7, 164216, 164220), (6, 166220, 166222),
        (5, 167388, 167389), (5, 181736, 181737), (7, 164224, 164228), (6, 166224, 166226), (5, 167390, 167391), (5, 181738, 181739),
        (7, 164232, 164236), (6, 166228, 166230), (5, 167392, 167393), (5, 181740, 181741), (7, 164240, 164244), (6, 166232, 166234),
        (5, 167394, 167395), (5, 181742, 181743), (7, 164248, 164252), (6, 166236, 166238), (5, 167396, 167397), (5, 181744, 181745),
        (7, 164256, 164260), (6, 166240, 166242), (5, 167398, 167399), (5, 181746, 181747), (7, 164264, 164268), (6, 166244, 166246),
        (5, 167400, 167401), (5, 181748, 181749), (7, 164272, 164276), (6, 166248, 166250), (5, 167402, 167403), (5, 181750, 181751),
        (7, 164280, 164284), (6, 166252, 166254), (5, 167404, 167405), (5, 181752, 181753), (7, 164288, 164292), (6, 166256, 166258),
        (5, 167406, 167407), (5, 181754, 181755), (7, 164296, 164300), (6, 166260, 166262), (5, 167408, 167409), (5, 181756, 181757),
        (7, 164304, 164308), (6, 166264, 166266), (5, 167410, 167411), (5, 181758, 181759), (7, 164312, 164316), (6, 166268, 166270),
        (5, 167412, 167413), (5, 181760, 181761), (7, 164320, 164324), (6, 166272, 166274), (5, 167414, 167415), (5, 181762, 181763),
        (7, 164328, 164332), (6, 166276, 166278), (5, 167416, 167417), (5, 181764, 181765), (7, 164336, 164340), (6, 166280, 166282),
        (5, 167418, 167419), (5, 181766, 181767), (7, 164344, 164348), (6, 166284, 166286), (5, 167420, 167421), (5, 181768, 181769),
        (7, 164352, 164356), (6, 166288, 166290), (5, 167422, 167423), (5, 181770, 181771), (7, 164360, 164364), (6, 166292, 166294),
        (5, 167424, 167425), (5, 181772, 181773), (7, 164368, 164372), (6, 166296, 166298), (5, 167426, 167427), (5, 181774, 181775),
        (7, 164376, 164380), (6, 166300, 166302), (5, 167428, 167429), (5, 181776, 181777), (7, 164384, 164388), (6, 166304, 166306),
        (5, 167430, 167431), (5, 181778, 181779), (7, 164392, 164396), (6, 166308, 166310), (5, 167432, 167433), (5, 181780, 181781),
        (7, 164400, 164404), (6, 166312, 166314), (5, 167434, 167435), (5, 181782, 181783), (7, 164408, 164412), (6, 166316, 166318),
        (5, 167436, 167437), (5, 181784, 181785), (7, 164416, 164420), (6, 166320, 166322), (5, 167438, 167439), (5, 181786, 181787),
        (7, 164424, 164428), (6, 166324, 166326), (5, 167440, 167441), (5, 181788, 181789), (7, 164432, 164436), (6, 166328, 166330),
        (5, 167442, 167443), (5, 181790, 181791), (7, 164440, 164444), (6, 166332, 166334), (5, 167444, 167445), (5, 181792, 181793),
        (7, 164448, 164452), (6, 166336, 166338), (5, 167446, 167447), (5, 181794, 181795), (7, 164456, 164460), (6, 166340, 166342),
        (5, 167448, 167449), (5, 181796, 181797), (7, 164464, 164468), (6, 166344, 166346), (5, 167450, 167451), (5, 181798, 181799),
        (7, 164472, 164476), (6, 166348, 166350), (5, 167452, 167453), (5, 181800, 181801), (7, 164480, 164484), (6, 166352, 166354),
        (5, 167454, 167455), (5, 181802, 181803), (7, 164488, 164492), (6, 166356, 166358), (5, 167456, 167457), (5, 181804, 181805),
        (7, 164496, 164500), (6, 166360, 166362), (5, 167458, 167459), (5, 181806, 181807), (7, 164504, 164508), (6, 166364, 166366),
        (5, 167460, 167461), (5, 181808, 181809), (7, 164512, 164516), (6, 166368, 166370), (5, 167462, 167463), (5, 181810, 181811),
        (7, 164520, 164524), (6, 166372, 166374), (5, 167464, 167465), (5, 181812, 181813), (7, 164528, 164532), (6, 166376, 166378),
        (5, 167466, 167467), (5, 181814, 181815), (7, 164536, 164540), (6, 166380, 166382), (5, 167468, 167469), (5, 181816, 181817),
        (7, 164544, 164548), (6, 166384, 166386), (5, 167470, 167471), (5, 181818, 181819), (7, 164552, 164556), (6, 166388, 166390),
        (5, 167472, 167473), (5, 181820, 181821), (7, 164560, 164564), (6, 166392, 166394), (5, 167474, 167475), (5, 181822, 181823),
        (7, 164568, 164572), (6, 166396, 166398), (5, 167476, 167477), (5, 181824, 181825), (7, 164576, 164580), (6, 166400, 166402),
        (5, 167478, 167479), (5, 181826, 181827), (7, 164584, 164588), (6, 166404, 166406), (5, 167480, 167481), (5, 181828, 181829),
        (7, 164592, 164596), (6, 166408, 166410), (5, 167482, 167483), (5, 181830, 181831), (7, 164600, 164604), (6, 166412, 166414),
        (5, 167484, 167485), (5, 181832, 181833), (7, 164608, 164612), (6, 166416, 166418), (5, 167486, 167487), (5, 181834, 181835),
        (7, 164616, 164620), (6, 166420, 166422), (5, 167488, 167489), (5, 181836, 181837), (7, 164624, 164628), (6, 166424, 166426),
        (5, 167490, 167491), (5, 181838, 181839), (7, 164632, 164636), (6, 166428, 166430), (5, 167492, 167493), (5, 181840, 181841),
        (7, 164640, 164644), (6, 166432, 166434), (5, 167494, 167495), (5, 181842, 181843), (7, 164648, 164652), (6, 166436, 166438),
        (5, 167496, 167497), (5, 181844, 181845), (7, 164656, 164660), (6, 166440, 166442), (5, 167498, 167499), (5, 181846, 181847),
        (7, 164664, 164668), (6, 166444, 166446), (5, 167500, 167501), (5, 181848, 181849), (7, 164672, 164676), (5, 167502, 167503),
        (5, 181850, 181851), (6, 181056, 181058), (8, 178064, 178072), (9, 177632, 177648), (10, 176384, 176416), (7, 164680, 164684),
        (5, 167504, 167505), (5, 181852, 181853), (6, 181060, 181062), (7, 164688, 164692), (5, 167506, 167507), (5, 181854, 181855),
        (6, 181064, 181066), (7, 164696, 164700), (5, 167508, 167509), (5, 181856, 181857), (6, 181068, 181070), (7, 164704, 164708),
        (5, 167510, 167511), (5, 181858, 181859), (6, 181072, 181074), (7, 164712, 164716), (5, 167512, 167513), (5, 181860, 181861),
        (6, 181076, 181078), (7, 164720, 164724), (5, 167514, 167515), (5, 181862, 181863), (6, 181080, 181082), (7, 164728, 164732),
        (5, 167516, 167517), (5, 181864, 181865), (6, 181084, 181086), (7, 164736, 164740), (5, 167518, 167519), (5, 181866, 181867),
        (6, 181088, 181090), (7, 164744, 164748), (5, 167520, 167521), (5, 181868, 181869), (6, 181092, 181094), (7, 164752, 164756),
        (5, 167522, 167523), (5, 181870, 181871), (6, 181096, 181098), (7, 164760, 164764), (5, 167524, 167525), (5, 181872, 181873),
        (6, 181100, 181102), (7, 164768, 164772), (5, 167526, 167527), (5, 181874, 181875), (6, 181104, 181106), (5, 167528, 167529),
        (5, 181876, 181877), (6, 181108, 181110), (7, 179896, 179900), (8, 178080, 178088), (9, 177664, 177680), (7, 164776, 164780),
        (5, 167530, 167531), (5, 181878, 181879), (6, 181112, 181114), (7, 164784, 164788), (5, 167532, 167533), (5, 181880, 181881),
        (6, 181116, 181118), (7, 164792, 164796), (5, 167534, 167535), (5, 181882, 181883), (6, 181120, 181122), (7, 164800, 164804),
        (5, 167536, 167537), (5, 181884, 181885), (6, 181124, 181126), (7, 164808, 164812), (5, 167538, 167539), (5, 181886, 181887),
        (6, 181128, 181130), (7, 164816, 164820), (5, 167540, 167541), (5, 181888, 181889), (6, 181132, 181134), (7, 164824, 164828),
        (5, 167542, 167543), (5, 181890, 181891), (6, 181136, 181138), (7, 164832, 164836), (5, 167544, 167545), (5, 181892, 181893),
        (6, 181140, 181142), (7, 164840, 164844), (6, 166448, 166450), (5, 167546, 167547), (5, 181894, 181895), (7, 164848, 164852),
        (6, 166452, 166454), (5, 167548, 167549), (5, 181896, 181897), (7, 164856, 164860), (6, 166456, 166458), (5, 167550, 167551),
        (5, 181898, 181899), (7, 164864, 164868), (6, 166460, 166462), (5, 167552, 167553), (5, 181900, 181901), (7, 164872, 164876),
        (6, 166464, 166466), (5, 167554, 167555), (5, 181902, 181903), (7, 164880, 164884), (6, 166468, 166470), (5, 167556, 167557),
        (5, 181904, 181905), (7, 164888, 164892), (6, 166472, 166474), (5, 167558, 167559), (5, 181906, 181907), (7, 164896, 164900),
        (6, 166476, 166478), (5, 167560, 167561), (5, 181908, 181909), (7, 164904, 164908), (6, 166480, 166482), (5, 167562, 167563),
        (5, 181910, 181911), (7, 164912, 164916), (6, 166484, 166486), (5, 167564, 167565), (5, 181912, 181913), (7, 164920, 164924),
        (6, 166488, 166490), (5, 167566, 167567), (5, 181914, 181915), (7, 164928, 164932), (6, 166492, 166494), (5, 167568, 167569),
        (5, 181916, 181917), (7, 164936, 164940), (6, 166496, 166498), (5, 167570, 167571), (5, 181918, 181919), (7, 164944, 164948),
        (6, 166500, 166502), (5, 167572, 167573), (5, 181920, 181921), (7, 164952, 164956), (6, 166504, 166506), (5, 167574, 167575),
        (5, 181922, 181923), (7, 164960, 164964), (6, 166508, 166510), (5, 167576, 167577), (5, 181924, 181925), (7, 164968, 164972),
        (6, 166512, 166514), (5, 167578, 167579), (5, 181926, 181927), (7, 164976, 164980), (6, 166516, 166518), (5, 167580, 167581),
        (5, 181928, 181929), (7, 164984, 164988), (6, 166520, 166522), (5, 167582, 167583), (5, 181930, 181931), (7, 164992, 164996),
        (6, 166524, 166526), (5, 167584, 167585), (5, 181932, 181933), (7, 165000, 165004), (6, 166528, 166530), (5, 167586, 167587),
        (5, 181934, 181935), (7, 165008, 165012), (6, 166532, 166534), (5, 167588, 167589), (5, 181936, 181937), (7, 165016, 165020),
        (6, 166536, 166538), (5, 167590, 167591), (5, 181938, 181939), (7, 165024, 165028), (6, 166540, 166542), (5, 167592, 167593),
        (5, 181940, 181941), (7, 165032, 165036), (6, 166544, 166546), (5, 167594, 167595), (5, 181942, 181943), (7, 165040, 165044),
        (6, 166548, 166550), (5, 167596, 167597), (5, 181944, 181945), (7, 165048, 165052), (6, 166552, 166554), (5, 167598, 167599),
        (5, 181946, 181947), (7, 165056, 165060), (6, 166556, 166558), (5, 167600, 167601), (5, 181948, 181949), (7, 165064, 165068),
        (6, 166560, 166562), (5, 167602, 167603), (5, 181950, 181951), (7, 165072, 165076), (6, 166564, 166566), (5, 167604, 167605),
        (5, 181952, 181953), (7, 165080, 165084), (6, 166568, 166570), (5, 167606, 167607), (5, 181954, 181955), (7, 165088, 165092),
        (6, 166572, 166574), (5, 167608, 167609), (5, 181956, 181957), (7, 165096, 165100), (6, 166576, 166578), (5, 167610, 167611),
        (5, 181958, 181959), (7, 165104, 165108), (6, 166580, 166582), (5, 167612, 167613), (5, 181960, 181961), (7, 165112, 165116),
        (6, 166584, 166586), (5, 167614, 167615), (5, 181962, 181963), (7, 165120, 165124), (6, 166588, 166590), (5, 167616, 167617),
        (5, 181964, 181965), (7, 165128, 165132), (6, 166592, 166594), (5, 167618, 167619), (5, 181966, 181967), (7, 165136, 165140),
        (6, 166596, 166598), (5, 167620, 167621), (5, 181968, 181969), (7, 165144, 165148), (6, 166600, 166602), (5, 167622, 167623),
        (5, 181970, 181971), (7, 165152, 165156), (6, 166604, 166606), (5, 167624, 167625), (5, 181972, 181973), (7, 165160, 165164),
        (6, 166608, 166610), (5, 167626, 167627), (5, 181974, 181975), (7, 165168, 165172), (6, 166612, 166614), (5, 167628, 167629),
        (5, 181976, 181977), (7, 165176, 165180), (6, 166616, 166618), (5, 167630, 167631), (5, 181978, 181979), (7, 165184, 165188),
        (6, 166620, 166622), (5, 167632, 167633), (5, 181980, 181981), (7, 165192, 165196), (6, 166624, 166626), (5, 167634, 167635),
        (5, 181982, 181983), (7, 165200, 165204), (6, 166628, 166630), (5, 167636, 167637), (5, 181984, 181985), (7, 165208, 165212),
        (6, 166632, 166634), (5, 167638, 167639), (5, 181986, 181987), (7, 165216, 165220), (6, 166636, 166638), (5, 167640, 167641),
        (5, 181988, 181989), (7, 165224, 165228), (6, 166640, 166642), (5, 167642, 167643), (5, 181990, 181991), (7, 165232, 165236),
        (6, 166644, 166646), (5, 167644, 167645), (5, 181992, 181993), (7, 165240, 165244), (6, 166648, 166650), (5, 167646, 167647),
        (5, 181994, 181995), (7, 165248, 165252), (6, 166652, 166654), (5, 167648, 167649), (5, 181996, 181997), (7, 165256, 165260),
        (6, 166656, 166658), (5, 167650, 167651), (5, 181998, 181999), (7, 165264, 165268), (6, 166660, 166662), (5, 167652, 167653),
        (5, 182000, 182001), (7, 165272, 165276), (6, 166664, 166666), (5, 167654, 167655), (5, 182002, 182003), (7, 165280, 165284),
        (6, 166668, 166670), (5, 167656, 167657), (5, 182004, 182005), (7, 165288, 165292), (6, 166672, 166674), (5, 167658, 167659),
        (5, 182006, 182007), (7, 165296, 165300), (6, 166676, 166678), (5, 167660, 167661), (5, 182008, 182009), (7, 165304, 165308),
        (6, 166680, 166682), (5, 167662, 167663), (5, 182010, 182011), (7, 165312, 165316), (6, 166684, 166686), (5, 167664, 167665),
        (5, 182012, 182013), (7, 165320, 165324), (6, 166688, 166690), (5, 167666, 167667), (5, 182014, 182015), (7, 165328, 165332),
        (6, 166692, 166694), (5, 167668, 167669), (5, 182016, 182017), (7, 165336, 165340), (6, 166696, 166698), (5, 167670, 167671),
        (5, 182018, 182019), (7, 165344, 165348), (6, 166700, 166702), (5, 167672, 167673), (5, 182020, 182021), (7, 165352, 165356),
        (5, 167674, 167675), (5, 182022, 182023), (6, 181144, 181146), (7, 165360, 165364), (5, 167676, 167677), (5, 182024, 182025),
        (6, 181148, 181150), (7, 165368, 165372), (5, 167678, 167679), (5, 182026, 182027), (6, 181152, 181154), (7, 165376, 165380),
        (5, 167680, 167681), (5, 182028, 182029), (6, 181156, 181158), (7, 165384, 165388), (5, 167682, 167683), (5, 182030, 182031),
        (6, 181160, 181162), (7, 165392, 165396), (5, 167684, 167685), (5, 182032, 182033), (6, 181164, 181166), (7, 165400, 165404),
        (5, 167686, 167687), (5, 182034, 182035), (6, 181168, 181170), (7, 165408, 165412), (5, 167688, 167689), (5, 182036, 182037),
        (6, 181172, 181174), (7, 165416, 165420), (5, 167690, 167691), (5, 182038, 182039), (6, 181176, 181178), (7, 165424, 165428),
        (5, 167692, 167693), (5, 182040, 182041), (6, 181180, 181182), (7, 165432, 165436), (5, 167694, 167695), (5, 182042, 182043),
        (6, 181184, 181186), (7, 165440, 165444), (5, 167696, 167697), (5, 182044, 182045), (6, 181188, 181190), (7, 165448, 165452),
        (5, 167698, 167699), (5, 182046, 182047), (6, 181192, 181194), (7, 165456, 165460), (5, 167700, 167701), (5, 182048, 182049),
        (6, 181196, 181198), (7, 165464, 165468), (5, 167702, 167703), (5, 182050, 182051), (6, 181200, 181202), (7, 165472, 165476),
        (5, 167704, 167705), (5, 182052, 182053), (6, 181204, 181206), (7, 165480, 165484), (5, 167706, 167707), (5, 182054, 182055),
        (6, 181208, 181210), (7, 165488, 165492), (5, 167708, 167709), (5, 182056, 182057), (6, 181212, 181214), (7, 165496, 165500),
        (5, 167710, 167711), (5, 182058, 182059), (6, 181216, 181218), (7, 165504, 165508), (5, 167712, 167713), (5, 182060, 182061),
        (6, 181220, 181222), (7, 165512, 165516), (5, 167714, 167715), (5, 182062, 182063), (6, 181224, 181226), (7, 165520, 165524),
        (5, 167716, 167717), (5, 182064, 182065), (6, 181228, 181230), (7, 165528, 165532), (5, 167718, 167719), (5, 182066, 182067),
        (6, 181232, 181234), (7, 165536, 165540), (5, 167720, 167721), (5, 182068, 182069), (6, 181236, 181238), (7, 165544, 165548),
        (5, 167722, 167723), (5, 182070, 182071), (6, 181240, 181242), (7, 165552, 165556), (5, 167724, 167725), (5, 182072, 182073),
        (6, 181244, 181246), (7, 165560, 165564), (6, 166704, 166706), (5, 167726, 167727), (5, 182074, 182075), (7, 165568, 165572),
        (6, 166708, 166710), (5, 167728, 167729), (5, 182076, 182077), (10, 152448, 152480), (13, 125184, 133376), (13, 161024, 163072),
        (12, 145408, 145536), (7, 165576, 165580), (6, 166712, 166714), (6, 181248, 181250), (7, 165584, 165588), (6, 166716, 166718),
        (5, 167730, 167731), (5, 182078, 182079), (6, 166720, 166722), (6, 181252, 181254), (7, 179904, 179908), (8, 178096, 178104),
        (10, 176448, 176480), (11, 174976, 175040), (13, 160256, 160512), (12, 145664, 145792), (11, 148032, 148096), (8, 158112, 158120),
        (5, 167732, 167733), (5, 182080, 182081), (6, 166724, 166726), (5, 167734, 167735), (5, 182082, 182083), (6, 181256, 181258),
        (9, 177696, 177712), (10, 176512, 176544), (6, 166728, 166730), (5, 167736, 167737), (5, 182084, 182085), (6, 166732, 166734),
        (5, 167738, 167739), (5, 182086, 182087), (6, 166736, 166738), (5, 167740, 167741), (5, 182088, 182089), (6, 166740, 166742),
        (5, 167742, 167743), (5, 182090, 182091), (6, 166744, 166746), (5, 167744, 167745), (5, 182092, 182093), (6, 166748, 166750),
        (5, 167746, 167747), (5, 182094, 182095), (6, 166752, 166754), (5, 167748, 167749), (5, 182096, 182097), (6, 166756, 166758),
        (5, 167750, 167751), (5, 182098, 182099), (6, 166760, 166762), (5, 167752, 167753), (5, 182100, 182101), (6, 166764, 166766),
        (5, 167754, 167755), (5, 182102, 182103), (6, 166768, 166770), (5, 167756, 167757), (5, 182104, 182105), (6, 166772, 166774),
        (5, 167758, 167759), (5, 182106, 182107), (6, 166776, 166778), (5, 167760, 167761), (5, 182108, 182109), (6, 166780, 166782),
        (5, 167762, 167763), (5, 182110, 182111), (6, 166784, 166786), (5, 167764, 167765), (5, 182112, 182113), (6, 166788, 166790),
        (5, 167766, 167767), (5, 182114, 182115), (6, 166792, 166794), (5, 167768, 167769), (5, 182116, 182117), (6, 166796, 166798),
        (5, 167770, 167771), (5, 182118, 182119), (6, 166800, 166802), (5, 167772, 167773), (5, 182120, 182121), (6, 166804, 166806),
        (5, 167774, 167775), (5, 182122, 182123), (6, 166808, 166810), (5, 167776, 167777), (5, 182124, 182125), (6, 166812, 166814),
        (5, 167778, 167779), (5, 182126, 182127), (6, 166816, 166818), (5, 167780, 167781), (5, 182128, 182129), (6, 166820, 166822),
        (5, 167782, 167783), (5, 182130, 182131), (6, 166824, 166826), (5, 167784, 167785), (5, 182132, 182133), (6, 166828, 166830),
        (5, 167786, 167787), (5, 182134, 182135), (6, 166832, 166834), (5, 167788, 167789), (5, 182136, 182137), (6, 166836, 166838),
        (5, 167790, 167791), (5, 182138, 182139), (6, 166840, 166842), (5, 167792, 167793), (5, 182140, 182141), (6, 166844, 166846),
        (5, 167794, 167795), (5, 182142, 182143), (6, 166848, 166850), (5, 167796, 167797), (5, 182144, 182145), (6, 166852, 166854),
        (5, 167798, 167799), (5, 182146, 182147), (6, 166856, 166858), (5, 167800, 167801), (5, 182148, 182149), (6, 166860, 166862),
        (5, 167802, 167803), (5, 182150, 182151), (6, 166864, 166866), (5, 167804, 167805), (5, 182152, 182153), (6, 166868, 166870),
        (5, 167806, 167807), (5, 182154, 182155), (6, 166872, 166874), (5, 167808, 167809), (5, 182156, 182157), (6, 166876, 166878),
        (5, 167810, 167811), (5, 182158, 182159), (6, 166880, 166882), (5, 167812, 167813), (5, 182160, 182161), (6, 166884, 166886),
        (5, 167814, 167815), (5, 182162, 182163), (6, 166888, 166890), (5, 167816, 167817), (5, 182164, 182165), (6, 166892, 166894),
        (5, 167818, 167819), (5, 182166, 182167), (6, 166896, 166898), (5, 167820, 167821), (5, 182168, 182169), (6, 166900, 166902),
        (5, 167822, 167823), (5, 182170, 182171), (6, 166904, 166906), (5, 167824, 167825), (5, 182172, 182173), (6, 166908, 166910),
        (5, 167826, 167827), (5, 182174, 182175), (6, 166912, 166914), (5, 167828, 167829), (5, 182176, 182177), (6, 166916, 166918),
        (5, 167830, 167831), (5, 182178, 182179), (6, 166920, 166922), (5, 167832, 167833), (5, 182180, 182181), (6, 166924, 166926),
        (5, 167834, 167835), (5, 182182, 182183), (6, 166928, 166930), (5, 167836, 167837), (5, 182184, 182185), (6, 166932, 166934),
        (5, 167838, 167839), (5, 182186, 182187), (6, 166936, 166938), (5, 167840, 167841), (5, 182188, 182189), (6, 166940, 166942),
        (5, 167842, 167843), (5, 182190, 182191), (6, 166944, 166946), (5, 167844, 167845), (5, 182192, 182193), (6, 166948, 166950),
        (5, 167846, 167847), (5, 182194, 182195), (6, 166952, 166954), (5, 167848, 167849), (5, 182196, 182197), (6, 166956, 166958),
        (5, 167850, 167851), (5, 182198, 182199), (5, 167852, 167853), (5, 182200, 182201), (6, 166960, 166962), (5, 167854, 167855),
        (5, 182202, 182203), (6, 181260, 181262), (9, 177728, 177744), (11, 148160, 148224), (9, 154592, 154608), (5, 167856, 167857),
        (5, 182204, 182205), (6, 181264, 181266), (7, 179912, 179916), (8, 178112, 178120), (10, 176576, 176608), (12, 173312, 173440),
        (7, 165592, 165596), (6, 166964, 166966), (6, 181268, 181270), (8, 178128, 178136), (7, 179920, 179924), (7, 165600, 165604),
        (8, 158128, 158136), (10, 152512, 152544), (10, 152576, 152608), (5, 167858, 167859), (5, 182206, 182207), (6, 181272, 181274),
        (7, 179928, 179932), (8, 178144, 178152), (9, 177760, 177776), (11, 148288, 148352), (10, 152640, 152672), (9, 154624, 154640),
        (8, 158144, 158152), (6, 166968, 166970), (6, 181276, 181278), (7, 179936, 179940), (11, 148416, 148480), (10, 152704, 152736),
        (9, 154656, 154672), (8, 158160, 158168), (6, 166972, 166974), (6, 181280, 181282), (7, 179944, 179948), (11, 148544, 148608),
        (10, 152768, 152800), (9, 154688, 154704), (8, 158176, 158184), (6, 166976, 166978), (6, 181284, 181286), (7, 179952, 179956),
        (11, 148672, 148736), (10, 152832, 152864), (9, 154720, 154736), (8, 158192, 158200), (6, 166980, 166982), (6, 181288, 181290),
        (7, 179960, 179964), (11, 148800, 148864), (10, 152896, 152928), (9, 154752, 154768), (8, 158208, 158216), (6, 166984, 166986),
        (6, 181292, 181294), (7, 179968, 179972), (11, 148928, 148992), (10, 152960, 152992), (9, 154784, 154800), (8, 158224, 158232),
        (6, 166988, 166990), (6, 181296, 181298), (7, 179976, 179980), (11, 149056, 149120), (10, 153024, 153056), (9, 154816, 154832),
        (8, 158240, 158248), (6, 166992, 166994), (6, 181300, 181302), (7, 179984, 179988), (11, 149184, 149248), (10, 153088, 153120),
        (9, 154848, 154864), (8, 158256, 158264), (6, 166996, 166998), (6, 181304, 181306), (7, 179992, 179996), (11, 149312, 149376),
        (10, 153152, 153184), (9, 154880, 154896), (8, 158272, 158280), (6, 167000, 167002), (6, 181308, 181310), (7, 180000, 180004),
        (11, 149440, 149504), (10, 153216, 153248), (9, 154912, 154928), (8, 158288, 158296), (6, 167004, 167006), (6, 181312, 181314),
        (7, 180008, 180012), (11, 149568, 149632), (10, 153280, 153312), (9, 154944, 154960), (8, 158304, 158312), (6, 167008, 167010),
        (6, 181316, 181318), (7, 180016, 180020), (13, 161792, 162048), (11, 149696, 149760), (9, 154976, 154992), (8, 158320, 158328),
        (6, 167012, 167014), (5, 167860, 167861), (5, 182208, 182209), (7, 180024, 180028), (10, 176640, 176672), (12, 173568, 173696),
        (7, 165608, 165612), (6, 167016, 167018), (6, 181320, 181322), (8, 178160, 178168), (7, 180032, 180036), (7, 165616, 165620),
        (8, 158336, 158344), (10, 153344, 153376), (10, 153408, 153440), (10, 176704, 176736), (11, 149824, 149888), (10, 153472, 153504),
        (9, 155008, 155024), (8, 158352, 158360), (5, 167862, 167863), (5, 182210, 182211), (6, 181324, 181326), (7, 180040, 180044),
        (11, 149952, 150016), (10, 153536, 153568), (9, 155040, 155056), (8, 158368, 158376), (5, 167864, 167865), (5, 182212, 182213),
        (6, 181328, 181330), (7, 180048, 180052), (11, 150080, 150144), (10, 153600, 153632), (9, 155072, 155088), (8, 158384, 158392),
        (5, 167866, 167867), (5, 182214, 182215), (6, 181332, 181334), (7, 180056, 180060), (11, 150208, 150272), (10, 153664, 153696),
        (9, 155104, 155120), (8, 158400, 158408), (5, 167868, 167869), (5, 182216, 182217), (6, 181336, 181338), (7, 180064, 180068),
        (11, 150336, 150400), (10, 153728, 153760), (9, 155136, 155152), (8, 158416, 158424), (5, 167870, 167871), (5, 182218, 182219),
        (6, 181340, 181342), (7, 180072, 180076), (11, 150464, 150528), (10, 153792, 153824), (9, 155168, 155184), (8, 158432, 158440),
        (5, 167872, 167873), (5, 182220, 182221), (6, 181344, 181346), (7, 180080, 180084), (11, 150592, 150656), (10, 153856, 153888),
        (9, 155200, 155216), (8, 158448, 158456), (5, 167874, 167875), (5, 182222, 182223), (6, 181348, 181350), (7, 180088, 180092),
        (11, 150720, 150784), (10, 153920, 153952), (9, 155232, 155248), (8, 158464, 158472), (5, 167876, 167877), (5, 182224, 182225),
        (6, 181352, 181354), (7, 180096, 180100), (11, 150848, 150912), (10, 153984, 154016), (9, 155264, 155280), (8, 158480, 158488),
        (5, 167878, 167879), (5, 182226, 182227), (6, 181356, 181358), (7, 180104, 180108), (11, 150976, 151040), (10, 154048, 154080),
        (9, 155296, 155312), (8, 158496, 158504), (5, 167880, 167881), (5, 182228, 182229), (6, 181360, 181362), (7, 180112, 180116),
        (11, 151104, 151168), (10, 154112, 154144), (9, 155328, 155344), (8, 158512, 158520), (5, 167882, 167883), (5, 182230, 182231),
        (6, 181364, 181366), (7, 180120, 180124), (14, 133632, 161280), (12, 145920, 146048), (8, 158528, 158536), (7, 165624, 165628),
        (5, 167884, 167885), (5, 182232, 182233), (6, 181368, 181370), (9, 177792, 177808), (10, 176768, 176800), (11, 175104, 175168),
        (13, 171520, 171776), (14, 167936, 168448), (10, 160768, 162816), (7, 160800, 162848), (6, 160804, 162852), (6, 181372, 181374),
        (8, 178176, 178184), (9, 177824, 177840), (11, 175232, 175296), (12, 173824, 173952), (13, 172032, 172288), (14, 168960, 169472),
        (16, 118784, 120832), (16, 126976, 129024), (16, 135168, 137216), (16, 139264, 141312), (14, 163328, 134144), (13, 162304, 162560),
        (12, 146176, 146304), (9, 155360, 155376), (6, 167020, 167022), (6, 181376, 181378), (7, 180128, 180132), (8, 178192, 178200),
        (10, 176832, 176864), (7, 165632, 165636), (5, 167886, 167887), (5, 182234, 182235), (6, 181380, 181382), (6, 167024, 167026),
        (5, 167888, 167889), (5, 182236, 182237), (7, 180136, 180140), (6, 167028, 167030), (6, 181384, 181386), (7, 180144, 180148),
        (6, 167032, 167034), (6, 181388, 181390), (6, 167036, 167038), (6, 181392, 181394), (10, 176896, 176928), (12, 146432, 146560),
        (9, 155392, 155408), (8, 158544, 158552), (8, 178208, 178216), (10, 176960, 176992), (11, 175360, 175424), (12, 146688, 146816),
        (6, 167040, 167042), (6, 181396, 181398), (7, 180152, 180156), (8, 178224, 178232), (9, 177856, 177872), (10, 177024, 177056),
        (11, 175488, 175552), (11, 151232, 151296), (8, 158560, 158568), (7, 165640, 165644), (7, 180160, 180164), (9, 155424, 155440),
        (9, 155456, 155472), (7, 165648, 165652), (7, 180168, 180172), (8, 178240, 178248), (9, 155488, 155504), (7, 165656, 165660),
        (7, 180176, 180180), (8, 178256, 178264), (9, 155520, 155536), (9, 177888, 177904), (11, 175616, 175680), (13, 143360, 143616),
        (15, 115712, 125952), (11, 151360, 151424), (9, 155552, 155568), (6, 167044, 167046), (5, 167890, 167891), (5, 182238, 182239),
        (7, 180184, 180188), (8, 178272, 178280), (10, 177088, 177120), (12, 146944, 147072), (13, 143872, 144128), (14, 134656, 159744),
        (10, 154176, 154208), (10, 177152, 177184), (11, 151488, 151552), (12, 147200, 147328), (13, 144384, 144640), (11, 151616, 151680),
        (10, 154240, 154272), (9, 155584, 155600), (9, 177920, 177936), (9, 155616, 155632), (9, 177952, 177968), (10, 177216, 177248),
        (11, 151744, 151808), (13, 144896, 145152), (10, 154304, 154336), (9, 155648, 155664), (8, 178288, 178296), (8, 158576, 158584),
        (11, 151872, 151936), (12, 147456, 147584), (9, 155680, 155696), (8, 158592, 158600), (8, 178304, 178312), (10, 154368, 154400),
        (11, 152000, 152064), (10, 154432, 154464), (9, 155712, 155728), (8, 158608, 158616), (7, 165664, 165668), (6, 167048, 167050),
        (6, 181400, 181402), (5, 182240, 182241), (5, 167892, 167893), (6, 167052, 167054), (7, 165672, 165676), (7, 165680, 165684),
        (5, 167894, 167895), (5, 182242, 182243), (5, 182244, 182245), (5, 167896, 167897), (8, 158624, 158632), (8, 178320, 178328),
        (10, 177280, 177312), (14, 169984, 170496),
    ];

    /// C29: `com` pages are 32 words (C27's were 128). Live pages lie on lanes 29, 31, 33..=40, in lane 28's two spare
    /// ranges (words 20,480..65,536 and 100,352..) and in the trace lanes from page 2,176 (stream words from 69,632, which
    /// `Q` never references; C36: the sponge rows from 4,096 on absorb zero and do not read them, `MSG_ROWS`). Pages with
    /// no referenced word go to lanes 41..=45, which stay zero. On rf-l65's circuit the 2,510 runs (at most 2^16 words each; maximal aligned blocks of the
    /// referenced pages, placed by a buddy allocator) leave 38 live pages free. Every cap read block of 64 words lies in
    /// one run, so its two pages are adjacent on the B stack (`pages_audit`; Lean `NodeB.comB`'s hot branch).
    pub const PAGE_LOG: usize = 5;
    pub const TRACE_TAIL_PAGE: usize = 2176;
    const LANE_PAGES: usize = 1 << (17 - PAGE_LOG);
    const fn result_pages() -> [[usize; 2]; 30720] {
        let mut pages = [[0; 2]; 30720];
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
                        || (lane == 28 && ((at >= 640 && at < 2048) || at >= 3136))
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

    static RESULT_PAGES: [[usize; 2]; 30720] = result_pages();

    /// C36: the first destination page of the zero lanes 41..=45. A run of `RESULT_RUNS` whose destination lies
    /// there holds no referenced word; its words have no place (Lean `Lvm6NodeBView.comDead`: the copy's view reads
    /// zero, and the region weight has no term for them).
    pub const DEAD_PAGE: usize = 41 * LANE_PAGES;

    pub fn com_pos(c: usize, y: usize) -> Option<usize> {
        if !fs6::params::B_SWAP {
            return Some(com_base(c) + y);
        }
        let page = RESULT_PAGES.get(y >> PAGE_LOG)?[c];
        (page < DEAD_PAGE).then(|| (page << PAGE_LOG) + (y & ((1 << PAGE_LOG) - 1)))
    }

    /// The signatures start halfway into each copy of piece 7. Only 1194 words are prescribed.
    /// The unused flat-stream suffix aliases the existing stack words beyond those prefixes.
    pub const SIG_LANE: usize = (39 << 17) + (1 << 15);
    pub const fn stream_pos(c: usize, w: usize) -> Option<usize> {
        if !fs6::params::B_SWAP || w < MSG_LANES * MSG_ROWS {
            Some(stream_base(c) + w)
        } else if w < (1 << 17) {
            // C36: no place from stream word 69,632 to the signature (the trace lane holds result pages there, and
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

    // C27 (review 1), C29: the result runs use lane 28 from word 20,480 (page 640 of 32 words), directly after the pointer column
    // (`2^HOT_M` words from `PTR_BASE`). The mini-bus build would copy 8,192 count words per copy there instead, so
    // the swap layout is only for the one-hot lookup with at most 2^12 pointer words.
    const _: () = assert!(!fs6::params::B_SWAP || (fs6::params::B_HOTWIRE && PTR_BASE + (1 << fs6::params::HOT_M) <= (28 << 17) + (640 << PAGE_LOG)));
}
