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

    /// Aligned 16-word pages. Blocks 8 through 11 are intact and slot 35 takes binary pages.
    /// A repeated destination in the zero suffix is a sentinel for no placement at all.
    pub const RESULT_RUNS: [(usize, usize, usize); 4202] = [
        (13, 326144, 322048), (12, 325888, 321792), (11, 325760, 321664), (10, 330624, 330688), (9, 325728, 321632), (8, 325712, 321616),
        (8, 344064, 344064), (13, 266752, 250368), (10, 330752, 330816), (9, 318848, 318880), (9, 344064, 344064), (11, 344064, 344064),
        (12, 344064, 344064), (7, 309856, 309864), (7, 344064, 344064), (7, 309872, 309880), (7, 344064, 344064), (7, 309888, 309896),
        (7, 344064, 344064), (7, 309904, 309912), (7, 344064, 344064), (7, 309920, 309928), (7, 344064, 344064), (7, 309936, 309944),
        (7, 344064, 344064), (7, 309952, 309960), (7, 344064, 344064), (7, 309968, 309976), (7, 344064, 344064), (7, 309984, 309992),
        (7, 344064, 344064), (7, 310000, 310008), (7, 344064, 344064), (7, 310016, 310024), (7, 344064, 344064), (7, 310032, 310040),
        (7, 344064, 344064), (7, 310048, 310056), (7, 344064, 344064), (7, 310064, 310072), (7, 344064, 344064), (7, 310080, 310088),
        (7, 344064, 344064), (7, 310096, 310104), (7, 344064, 344064), (7, 310112, 310120), (7, 344064, 344064), (7, 310128, 310136),
        (7, 344064, 344064), (7, 310144, 310152), (7, 344064, 344064), (7, 310160, 310168), (7, 344064, 344064), (7, 310176, 310184),
        (7, 344064, 344064), (7, 310192, 310200), (7, 344064, 344064), (7, 310208, 310216), (7, 344064, 344064), (7, 310224, 310232),
        (7, 344064, 344064), (7, 310240, 310248), (7, 344064, 344064), (7, 310256, 310264), (7, 344064, 344064), (7, 310272, 310280),
        (7, 344064, 344064), (7, 310288, 310296), (7, 344064, 344064), (7, 310304, 310312), (7, 344064, 344064), (7, 310320, 310328),
        (7, 344064, 344064), (7, 310336, 310344), (7, 344064, 344064), (7, 310352, 310360), (7, 344064, 344064), (7, 310368, 310376),
        (7, 344064, 344064), (7, 310384, 310392), (7, 344064, 344064), (7, 310400, 310408), (7, 344064, 344064), (7, 310416, 310424),
        (7, 344064, 344064), (7, 310432, 310440), (7, 344064, 344064), (7, 310448, 310456), (7, 344064, 344064), (9, 344064, 344064),
        (11, 344064, 344064), (12, 344064, 344064), (5, 302016, 302018), (4, 325707, 321611), (4, 344064, 344064), (5, 302020, 302022),
        (4, 296452, 296453), (4, 344064, 344064), (5, 302024, 302026), (4, 296454, 296455), (4, 344064, 344064), (5, 302028, 302030),
        (4, 296456, 296457), (4, 344064, 344064), (5, 302032, 302034), (4, 296458, 296459), (4, 344064, 344064), (5, 302036, 302038),
        (4, 296460, 296461), (4, 344064, 344064), (5, 302040, 302042), (4, 296462, 296463), (4, 344064, 344064), (5, 302044, 302046),
        (4, 296464, 296465), (4, 344064, 344064), (5, 302048, 302050), (4, 296466, 296467), (4, 344064, 344064), (5, 302052, 302054),
        (4, 296468, 296469), (4, 344064, 344064), (5, 302056, 302058), (4, 296470, 296471), (4, 344064, 344064), (5, 302060, 302062),
        (4, 296472, 296473), (4, 344064, 344064), (5, 302064, 302066), (4, 296474, 296475), (4, 344064, 344064), (5, 302068, 302070),
        (4, 296476, 296477), (4, 344064, 344064), (5, 302072, 302074), (4, 296478, 296479), (4, 344064, 344064), (5, 302076, 302078),
        (4, 296480, 296481), (4, 344064, 344064), (5, 302080, 302082), (4, 296482, 296483), (4, 344064, 344064), (5, 302084, 302086),
        (4, 296484, 296485), (4, 344064, 344064), (5, 302088, 302090), (4, 296486, 296487), (4, 344064, 344064), (5, 302092, 302094),
        (4, 296488, 296489), (4, 344064, 344064), (5, 302096, 302098), (4, 296490, 296491), (4, 344064, 344064), (5, 302100, 302102),
        (4, 296492, 296493), (4, 344064, 344064), (5, 302104, 302106), (4, 296494, 296495), (4, 344064, 344064), (5, 302108, 302110),
        (4, 296496, 296497), (4, 344064, 344064), (5, 302112, 302114), (4, 296498, 296499), (4, 344064, 344064), (5, 302116, 302118),
        (4, 296500, 296501), (4, 344064, 344064), (5, 302120, 302122), (4, 296502, 296503), (4, 344064, 344064), (5, 302124, 302126),
        (4, 296504, 296505), (4, 344064, 344064), (5, 302128, 302130), (4, 296506, 296507), (4, 344064, 344064), (5, 302132, 302134),
        (4, 296508, 296509), (4, 344064, 344064), (5, 302136, 302138), (4, 296510, 296511), (4, 344064, 344064), (5, 302140, 302142),
        (4, 296512, 296513), (4, 344064, 344064), (5, 302144, 302146), (4, 296514, 296515), (4, 344064, 344064), (5, 302148, 302150),
        (4, 296516, 296517), (4, 344064, 344064), (5, 302152, 302154), (4, 296518, 296519), (4, 344064, 344064), (5, 302156, 302158),
        (4, 296520, 296521), (4, 344064, 344064), (5, 302160, 302162), (4, 296522, 296523), (4, 344064, 344064), (5, 302164, 302166),
        (4, 296524, 296525), (4, 344064, 344064), (5, 302168, 302170), (4, 296526, 296527), (4, 344064, 344064), (5, 302172, 302174),
        (4, 296528, 296529), (4, 344064, 344064), (5, 302176, 302178), (4, 296530, 296531), (4, 344064, 344064), (5, 302180, 302182),
        (4, 296532, 296533), (4, 344064, 344064), (5, 302184, 302186), (4, 296534, 296535), (4, 344064, 344064), (5, 302188, 302190),
        (4, 296536, 296537), (4, 344064, 344064), (5, 302192, 302194), (4, 296538, 296539), (4, 344064, 344064), (5, 302196, 302198),
        (4, 296540, 296541), (4, 344064, 344064), (5, 302200, 302202), (4, 296542, 296543), (4, 344064, 344064), (5, 302204, 302206),
        (4, 296544, 296545), (4, 344064, 344064), (5, 302208, 302210), (4, 296546, 296547), (4, 344064, 344064), (5, 302212, 302214),
        (4, 296548, 296549), (4, 344064, 344064), (5, 302216, 302218), (4, 296550, 296551), (4, 344064, 344064), (5, 302220, 302222),
        (4, 296552, 296553), (4, 344064, 344064), (5, 302224, 302226), (4, 296554, 296555), (4, 344064, 344064), (5, 302228, 302230),
        (4, 296556, 296557), (4, 344064, 344064), (5, 302232, 302234), (4, 296558, 296559), (4, 344064, 344064), (5, 302236, 302238),
        (4, 296560, 296561), (4, 344064, 344064), (5, 302240, 302242), (4, 296562, 296563), (4, 344064, 344064), (5, 302244, 302246),
        (4, 296564, 296565), (4, 344064, 344064), (5, 302248, 302250), (4, 296566, 296567), (4, 344064, 344064), (5, 302252, 302254),
        (4, 296568, 296569), (4, 344064, 344064), (5, 302256, 302258), (4, 296570, 296571), (4, 344064, 344064), (5, 302260, 302262),
        (4, 296572, 296573), (4, 344064, 344064), (5, 302264, 302266), (4, 296574, 296575), (4, 344064, 344064), (5, 302268, 302270),
        (4, 296576, 296577), (4, 344064, 344064), (5, 302272, 302274), (4, 296578, 296579), (4, 344064, 344064), (5, 302276, 302278),
        (4, 296580, 296581), (4, 344064, 344064), (5, 302280, 302282), (4, 296582, 296583), (4, 344064, 344064), (5, 302284, 302286),
        (4, 296584, 296585), (4, 344064, 344064), (5, 302288, 302290), (4, 296586, 296587), (4, 344064, 344064), (5, 302292, 302294),
        (4, 296588, 296589), (4, 344064, 344064), (5, 302296, 302298), (4, 296590, 296591), (4, 344064, 344064), (5, 302300, 302302),
        (4, 296592, 296593), (4, 344064, 344064), (5, 302304, 302306), (4, 296594, 296595), (4, 344064, 344064), (5, 302308, 302310),
        (4, 296596, 296597), (4, 344064, 344064), (5, 302312, 302314), (4, 296598, 296599), (4, 344064, 344064), (5, 302316, 302318),
        (4, 296600, 296601), (4, 344064, 344064), (5, 302320, 302322), (4, 296602, 296603), (4, 344064, 344064), (5, 302324, 302326),
        (4, 296604, 296605), (4, 344064, 344064), (5, 302328, 302330), (4, 296606, 296607), (4, 344064, 344064), (5, 302332, 302334),
        (4, 296608, 296609), (4, 344064, 344064), (5, 302336, 302338), (4, 296610, 296611), (4, 344064, 344064), (5, 302340, 302342),
        (4, 296612, 296613), (4, 344064, 344064), (5, 302344, 302346), (4, 296614, 296615), (4, 344064, 344064), (5, 302348, 302350),
        (4, 296616, 296617), (4, 344064, 344064), (5, 302352, 302354), (4, 296618, 296619), (4, 344064, 344064), (5, 302356, 302358),
        (4, 296620, 296621), (4, 344064, 344064), (5, 302360, 302362), (4, 296622, 296623), (4, 344064, 344064), (5, 302364, 302366),
        (4, 296624, 296625), (4, 344064, 344064), (5, 302368, 302370), (4, 296626, 296627), (4, 344064, 344064), (5, 302372, 302374),
        (4, 296628, 296629), (4, 344064, 344064), (5, 302376, 302378), (4, 296630, 296631), (4, 344064, 344064), (5, 302380, 302382),
        (4, 296632, 296633), (4, 344064, 344064), (5, 302384, 302386), (4, 296634, 296635), (4, 344064, 344064), (5, 302388, 302390),
        (4, 296636, 296637), (4, 344064, 344064), (5, 302392, 302394), (4, 296638, 296639), (4, 344064, 344064), (5, 302396, 302398),
        (4, 296640, 296641), (4, 344064, 344064), (5, 302400, 302402), (4, 296642, 296643), (4, 344064, 344064), (5, 302404, 302406),
        (4, 296644, 296645), (4, 344064, 344064), (5, 302408, 302410), (4, 296646, 296647), (4, 344064, 344064), (5, 302412, 302414),
        (4, 296648, 296649), (4, 344064, 344064), (5, 302416, 302418), (4, 296650, 296651), (4, 344064, 344064), (5, 302420, 302422),
        (4, 296652, 296653), (4, 344064, 344064), (5, 302424, 302426), (4, 296654, 296655), (4, 344064, 344064), (5, 302428, 302430),
        (4, 296656, 296657), (4, 344064, 344064), (5, 302432, 302434), (4, 296658, 296659), (4, 344064, 344064), (5, 302436, 302438),
        (4, 296660, 296661), (4, 344064, 344064), (5, 302440, 302442), (4, 296662, 296663), (4, 344064, 344064), (5, 302444, 302446),
        (4, 296664, 296665), (4, 344064, 344064), (5, 302448, 302450), (4, 296666, 296667), (4, 344064, 344064), (5, 302452, 302454),
        (4, 296668, 296669), (4, 344064, 344064), (5, 302456, 302458), (4, 296670, 296671), (4, 344064, 344064), (5, 302460, 302462),
        (4, 296672, 296673), (4, 344064, 344064), (5, 302464, 302466), (4, 296674, 296675), (4, 344064, 344064), (6, 325708, 321612),
        (4, 296676, 296677), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064),
        (13, 344064, 344064), (8, 313216, 313232), (5, 302468, 302470), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 313248, 313264), (5, 302472, 302474), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 313280, 313296),
        (5, 302476, 302478), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 313312, 313328), (5, 302480, 302482),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 313344, 313360), (5, 302484, 302486), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 313376, 313392), (5, 302488, 302490), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 313408, 313424), (5, 302492, 302494), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 313440, 313456), (5, 302496, 302498), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 313472, 313488),
        (5, 302500, 302502), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 313504, 313520), (5, 302504, 302506),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 313536, 313552), (5, 302508, 302510), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 313568, 313584), (5, 302512, 302514), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 313600, 313616), (5, 302516, 302518), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 313632, 313648), (5, 302520, 302522), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 313664, 313680),
        (5, 302524, 302526), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 313696, 313712), (5, 302528, 302530),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 313728, 313744), (5, 302532, 302534), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 313760, 313776), (5, 302536, 302538), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 313792, 313808), (5, 302540, 302542), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 313824, 313840), (5, 302544, 302546), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 313856, 313872),
        (5, 302548, 302550), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 313888, 313904), (5, 302552, 302554),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 313920, 313936), (5, 302556, 302558), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 313952, 313968), (5, 302560, 302562), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 313984, 314000), (5, 302564, 302566), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 314016, 314032), (5, 302568, 302570), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 314048, 314064),
        (5, 302572, 302574), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 314080, 314096), (5, 302576, 302578),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 314112, 314128), (5, 302580, 302582), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 314144, 314160), (5, 302584, 302586), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314176, 314192), (5, 302588, 302590), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 314208, 314224), (5, 302592, 302594), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 314240, 314256),
        (5, 302596, 302598), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 314272, 314288), (5, 302600, 302602),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 314304, 314320), (5, 302604, 302606), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 314336, 314352), (5, 302608, 302610), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314368, 314384), (5, 302612, 302614), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 314400, 314416), (5, 302616, 302618), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 314432, 314448),
        (5, 302620, 302622), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 314464, 314480), (5, 302624, 302626),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 314496, 314512), (5, 302628, 302630), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 314528, 314544), (5, 302632, 302634), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314560, 314576), (5, 302636, 302638), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 314592, 314608), (5, 302640, 302642), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 314624, 314640),
        (5, 302644, 302646), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 314656, 314672), (5, 302648, 302650),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 314688, 314704), (5, 302652, 302654), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 314720, 314736), (5, 302656, 302658), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314752, 314768), (5, 302660, 302662), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 314784, 314800), (5, 302664, 302666), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 314816, 314832),
        (5, 302668, 302670), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 314848, 314864), (5, 302672, 302674),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 314880, 314896), (5, 302676, 302678), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 314912, 314928), (5, 302680, 302682), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314944, 314960), (5, 302684, 302686), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 314976, 314992), (5, 302688, 302690), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 315008, 315024),
        (5, 302692, 302694), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 315040, 315056), (5, 302696, 302698),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 315072, 315088), (5, 302700, 302702), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 315104, 315120), (5, 302704, 302706), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 315136, 315152), (5, 302708, 302710), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 315168, 315184), (5, 302712, 302714), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 315200, 315216),
        (5, 302716, 302718), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 315232, 315248), (5, 302720, 302722),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 315264, 315280), (5, 302724, 302726), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 315296, 315312), (5, 302728, 302730), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 315328, 315344), (5, 302732, 302734), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 315360, 315376), (5, 302736, 302738), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307200, 307216),
        (5, 302740, 302742), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307232, 307248), (5, 302744, 302746),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307264, 307280), (5, 302748, 302750), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 307296, 307312), (5, 302752, 302754), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307328, 307344), (5, 302756, 302758), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 307360, 307376), (5, 302760, 302762), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307392, 307408),
        (5, 302764, 302766), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307424, 307440), (5, 302768, 302770),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307456, 307472), (5, 302772, 302774), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 307488, 307504), (5, 302776, 302778), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307520, 307536), (5, 302780, 302782), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 307552, 307568), (5, 302784, 302786), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307584, 307600),
        (5, 302788, 302790), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307616, 307632), (5, 302792, 302794),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307648, 307664), (5, 302796, 302798), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 307680, 307696), (5, 302800, 302802), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307712, 307728), (5, 302804, 302806), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 307744, 307760), (5, 302808, 302810), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307776, 307792),
        (5, 302812, 302814), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307808, 307824), (5, 302816, 302818),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307840, 307856), (5, 302820, 302822), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 307872, 307888), (5, 302824, 302826), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307904, 307920), (5, 302828, 302830), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 307936, 307952), (5, 302832, 302834), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307968, 307984),
        (5, 302836, 302838), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 308000, 308016), (5, 302840, 302842),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 308032, 308048), (5, 302844, 302846), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 308064, 308080), (5, 302848, 302850), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308096, 308112), (5, 302852, 302854), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 308128, 308144), (5, 302856, 302858), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 308160, 308176),
        (5, 302860, 302862), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 308192, 308208), (5, 302864, 302866),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 308224, 308240), (5, 302868, 302870), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 308256, 308272), (5, 302872, 302874), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308288, 308304), (5, 302876, 302878), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 308320, 308336), (5, 302880, 302882), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 308352, 308368),
        (5, 302884, 302886), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 308384, 308400), (5, 302888, 302890),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 308416, 308432), (5, 302892, 302894), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 308448, 308464), (5, 302896, 302898), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308480, 308496), (5, 302900, 302902), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (8, 308512, 308528), (5, 302904, 302906), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 308544, 308560),
        (5, 302908, 302910), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 308576, 308592), (5, 302912, 302914),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 308608, 308624), (5, 302916, 302918), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (9, 344064, 344064), (10, 344064, 344064), (11, 344064, 344064), (12, 266496, 250112),
        (9, 318912, 318944), (9, 344064, 344064), (10, 344064, 344064), (11, 344064, 344064), (7, 310464, 310472), (7, 344064, 344064),
        (7, 310480, 310488), (7, 344064, 344064), (7, 310496, 310504), (7, 344064, 344064), (7, 310512, 310520), (7, 344064, 344064),
        (7, 310528, 310536), (7, 344064, 344064), (7, 310544, 310552), (7, 344064, 344064), (7, 310560, 310568), (7, 344064, 344064),
        (7, 310576, 310584), (7, 344064, 344064), (7, 310592, 310600), (7, 344064, 344064), (7, 310608, 310616), (7, 344064, 344064),
        (7, 310624, 310632), (7, 344064, 344064), (7, 310640, 310648), (7, 344064, 344064), (7, 310656, 310664), (7, 344064, 344064),
        (7, 310672, 310680), (7, 344064, 344064), (7, 310688, 310696), (7, 344064, 344064), (7, 310704, 310712), (7, 344064, 344064),
        (7, 310720, 310728), (7, 344064, 344064), (7, 310736, 310744), (7, 344064, 344064), (9, 344064, 344064), (10, 344064, 344064),
        (11, 344064, 344064), (5, 302920, 302922), (4, 296678, 296679), (4, 344064, 344064), (5, 302924, 302926), (4, 296680, 296681),
        (4, 344064, 344064), (5, 302928, 302930), (4, 296682, 296683), (4, 344064, 344064), (5, 302932, 302934), (4, 296684, 296685),
        (4, 344064, 344064), (5, 302936, 302938), (4, 296686, 296687), (4, 344064, 344064), (5, 302940, 302942), (4, 296688, 296689),
        (4, 344064, 344064), (5, 302944, 302946), (4, 296690, 296691), (4, 344064, 344064), (5, 302948, 302950), (4, 296692, 296693),
        (4, 344064, 344064), (5, 302952, 302954), (4, 296694, 296695), (4, 344064, 344064), (5, 302956, 302958), (4, 296696, 296697),
        (4, 344064, 344064), (5, 302960, 302962), (4, 296698, 296699), (4, 344064, 344064), (5, 302964, 302966), (4, 296700, 296701),
        (4, 344064, 344064), (5, 302968, 302970), (4, 296702, 296703), (4, 344064, 344064), (5, 302972, 302974), (4, 296704, 296705),
        (4, 344064, 344064), (5, 302976, 302978), (4, 296706, 296707), (4, 344064, 344064), (5, 302980, 302982), (4, 296708, 296709),
        (4, 344064, 344064), (5, 302984, 302986), (4, 296710, 296711), (4, 344064, 344064), (5, 302988, 302990), (4, 296712, 296713),
        (4, 344064, 344064), (5, 302992, 302994), (4, 296714, 296715), (4, 344064, 344064), (5, 302996, 302998), (4, 296716, 296717),
        (4, 344064, 344064), (5, 303000, 303002), (4, 296718, 296719), (4, 344064, 344064), (5, 303004, 303006), (4, 296720, 296721),
        (4, 344064, 344064), (5, 303008, 303010), (4, 296722, 296723), (4, 344064, 344064), (5, 303012, 303014), (4, 296724, 296725),
        (4, 344064, 344064), (5, 303016, 303018), (4, 296726, 296727), (4, 344064, 344064), (5, 303020, 303022), (4, 296728, 296729),
        (4, 344064, 344064), (5, 303024, 303026), (4, 296730, 296731), (4, 344064, 344064), (5, 303028, 303030), (4, 296732, 296733),
        (4, 344064, 344064), (5, 303032, 303034), (4, 296734, 296735), (4, 344064, 344064), (5, 303036, 303038), (4, 296736, 296737),
        (4, 344064, 344064), (5, 303040, 303042), (4, 296738, 296739), (4, 344064, 344064), (5, 303044, 303046), (4, 296740, 296741),
        (4, 344064, 344064), (5, 303048, 303050), (4, 296742, 296743), (4, 344064, 344064), (5, 303052, 303054), (4, 296744, 296745),
        (4, 344064, 344064), (5, 303056, 303058), (4, 296746, 296747), (4, 344064, 344064), (5, 303060, 303062), (4, 296748, 296749),
        (4, 344064, 344064), (5, 303064, 303066), (4, 296750, 296751), (4, 344064, 344064), (5, 303068, 303070), (4, 296752, 296753),
        (4, 344064, 344064), (5, 303072, 303074), (4, 296754, 296755), (4, 344064, 344064), (5, 303076, 303078), (4, 296756, 296757),
        (4, 344064, 344064), (5, 303080, 303082), (4, 296758, 296759), (4, 344064, 344064), (5, 303084, 303086), (4, 296760, 296761),
        (4, 344064, 344064), (5, 303088, 303090), (4, 296762, 296763), (4, 344064, 344064), (5, 303092, 303094), (4, 296764, 296765),
        (4, 344064, 344064), (5, 303096, 303098), (4, 296766, 296767), (4, 344064, 344064), (5, 303100, 303102), (4, 296768, 296769),
        (4, 344064, 344064), (5, 294912, 294914), (4, 296770, 296771), (4, 344064, 344064), (5, 294916, 294918), (4, 296772, 296773),
        (4, 344064, 344064), (5, 294920, 294922), (4, 296774, 296775), (4, 344064, 344064), (5, 294924, 294926), (4, 296776, 296777),
        (4, 344064, 344064), (5, 294928, 294930), (4, 296778, 296779), (4, 344064, 344064), (5, 294932, 294934), (4, 296780, 296781),
        (4, 344064, 344064), (5, 294936, 294938), (4, 296782, 296783), (4, 344064, 344064), (5, 294940, 294942), (4, 296784, 296785),
        (4, 344064, 344064), (5, 294944, 294946), (4, 296786, 296787), (4, 344064, 344064), (5, 294948, 294950), (4, 296788, 296789),
        (4, 344064, 344064), (5, 294952, 294954), (4, 296790, 296791), (4, 344064, 344064), (5, 294956, 294958), (4, 296792, 296793),
        (4, 344064, 344064), (5, 294960, 294962), (4, 296794, 296795), (4, 344064, 344064), (5, 294964, 294966), (4, 296796, 296797),
        (4, 344064, 344064), (6, 307152, 307156), (6, 344064, 344064), (7, 344064, 344064), (7, 310752, 310760), (4, 296798, 296799),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 310768, 310776), (4, 296800, 296801), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 310784, 310792), (4, 296802, 296803), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 310800, 310808), (4, 296804, 296805), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 310816, 310824), (4, 296806, 296807), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 310832, 310840),
        (4, 296808, 296809), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 310848, 310856), (4, 296810, 296811),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 310864, 310872), (4, 296812, 296813), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 310880, 310888), (4, 296814, 296815), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 310896, 310904), (4, 296816, 296817), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 310912, 310920), (4, 296818, 296819), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 310928, 310936),
        (4, 296820, 296821), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 310944, 310952), (4, 296822, 296823),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 310960, 310968), (4, 296824, 296825), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 310976, 310984), (4, 296826, 296827), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 310992, 311000), (4, 296828, 296829), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 311008, 311016), (4, 296830, 296831), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 311024, 311032),
        (4, 296832, 296833), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 311040, 311048), (4, 296834, 296835),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 311056, 311064), (4, 296836, 296837), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 311072, 311080), (4, 296838, 296839), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 311088, 311096), (4, 296840, 296841), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 311104, 311112), (4, 296842, 296843), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 311120, 311128),
        (4, 296844, 296845), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 311136, 311144), (4, 296846, 296847),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 311152, 311160), (4, 296848, 296849), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 311168, 311176), (4, 296850, 296851), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 311184, 311192), (4, 296852, 296853), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 311200, 311208), (4, 296854, 296855), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 311216, 311224),
        (4, 296856, 296857), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 311232, 311240), (4, 296858, 296859),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 311248, 311256), (4, 296860, 296861), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 311264, 311272), (4, 296862, 296863), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 311280, 311288), (4, 296864, 296865), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 303104, 303112), (4, 296866, 296867), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 303120, 303128),
        (4, 296868, 296869), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 303136, 303144), (4, 296870, 296871),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 303152, 303160), (4, 296872, 296873), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 303168, 303176), (4, 296874, 296875), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 303184, 303192), (4, 296876, 296877), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 303200, 303208), (4, 296878, 296879), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 303216, 303224),
        (4, 296880, 296881), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 303232, 303240), (4, 296882, 296883),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 303248, 303256), (4, 296884, 296885), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 303264, 303272), (4, 296886, 296887), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 303280, 303288), (4, 296888, 296889), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 303296, 303304), (4, 296890, 296891), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 303312, 303320),
        (4, 296892, 296893), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 303328, 303336), (4, 296894, 296895),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 303344, 303352), (4, 296896, 296897), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 303360, 303368), (4, 296898, 296899), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 303376, 303384), (4, 296900, 296901), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 303392, 303400), (4, 296902, 296903), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 303408, 303416),
        (4, 296904, 296905), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 303424, 303432), (4, 296906, 296907),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 303440, 303448), (4, 296908, 296909), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 303456, 303464), (4, 296910, 296911), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 303472, 303480), (4, 296912, 296913), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 303488, 303496), (4, 296914, 296915), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 303504, 303512),
        (4, 296916, 296917), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (10, 344064, 344064), (11, 235648, 232448),
        (9, 318976, 319008), (9, 344064, 344064), (10, 344064, 344064), (7, 303520, 303528), (7, 344064, 344064), (7, 303536, 303544),
        (7, 344064, 344064), (7, 303552, 303560), (7, 344064, 344064), (7, 303568, 303576), (7, 344064, 344064), (7, 303584, 303592),
        (7, 344064, 344064), (7, 303600, 303608), (7, 344064, 344064), (7, 303616, 303624), (7, 344064, 344064), (7, 303632, 303640),
        (7, 344064, 344064), (7, 303648, 303656), (7, 344064, 344064), (7, 303664, 303672), (7, 344064, 344064), (9, 344064, 344064),
        (10, 344064, 344064), (5, 294968, 294970), (4, 296918, 296919), (4, 344064, 344064), (5, 294972, 294974), (4, 296920, 296921),
        (4, 344064, 344064), (5, 294976, 294978), (4, 296922, 296923), (4, 344064, 344064), (5, 294980, 294982), (4, 296924, 296925),
        (4, 344064, 344064), (5, 294984, 294986), (4, 296926, 296927), (4, 344064, 344064), (5, 294988, 294990), (4, 296928, 296929),
        (4, 344064, 344064), (5, 294992, 294994), (4, 296930, 296931), (4, 344064, 344064), (5, 294996, 294998), (4, 296932, 296933),
        (4, 344064, 344064), (5, 295000, 295002), (4, 296934, 296935), (4, 344064, 344064), (5, 295004, 295006), (4, 296936, 296937),
        (4, 344064, 344064), (5, 295008, 295010), (4, 296938, 296939), (4, 344064, 344064), (5, 295012, 295014), (4, 296940, 296941),
        (4, 344064, 344064), (5, 295016, 295018), (4, 296942, 296943), (4, 344064, 344064), (5, 295020, 295022), (4, 296944, 296945),
        (4, 344064, 344064), (5, 295024, 295026), (4, 296946, 296947), (4, 344064, 344064), (5, 295028, 295030), (4, 296948, 296949),
        (4, 344064, 344064), (5, 295032, 295034), (4, 296950, 296951), (4, 344064, 344064), (5, 295036, 295038), (4, 296952, 296953),
        (4, 344064, 344064), (5, 295040, 295042), (4, 296954, 296955), (4, 344064, 344064), (5, 295044, 295046), (4, 296956, 296957),
        (4, 344064, 344064), (5, 295048, 295050), (4, 296958, 296959), (4, 344064, 344064), (5, 295052, 295054), (4, 296960, 296961),
        (4, 344064, 344064), (5, 295056, 295058), (4, 296962, 296963), (4, 344064, 344064), (5, 295060, 295062), (4, 296964, 296965),
        (4, 344064, 344064), (5, 295064, 295066), (4, 296966, 296967), (4, 344064, 344064), (5, 295068, 295070), (4, 296968, 296969),
        (4, 344064, 344064), (5, 295072, 295074), (4, 296970, 296971), (4, 344064, 344064), (5, 295076, 295078), (4, 296972, 296973),
        (4, 344064, 344064), (5, 295080, 295082), (4, 296974, 296975), (4, 344064, 344064), (5, 295084, 295086), (4, 296976, 296977),
        (4, 344064, 344064), (5, 295088, 295090), (4, 296978, 296979), (4, 344064, 344064), (5, 295092, 295094), (4, 296980, 296981),
        (4, 344064, 344064), (5, 295096, 295098), (4, 296982, 296983), (4, 344064, 344064), (5, 295100, 295102), (4, 296984, 296985),
        (4, 344064, 344064), (5, 295104, 295106), (4, 296986, 296987), (4, 344064, 344064), (6, 344064, 344064), (8, 344064, 344064),
        (9, 344064, 344064), (10, 344064, 344064), (12, 235776, 230656), (8, 308640, 308656), (8, 344064, 344064), (9, 344064, 344064),
        (10, 344064, 344064), (11, 232576, 232704), (7, 303680, 303688), (7, 344064, 344064), (7, 303696, 303704), (7, 344064, 344064),
        (7, 303712, 303720), (7, 344064, 344064), (7, 303728, 303736), (7, 344064, 344064), (7, 303744, 303752), (7, 344064, 344064),
        (7, 303760, 303768), (7, 344064, 344064), (7, 303776, 303784), (7, 344064, 344064), (7, 303792, 303800), (7, 344064, 344064),
        (9, 319040, 319072), (8, 308672, 308688), (6, 307160, 307164), (5, 295108, 295110), (5, 344064, 344064), (7, 344064, 344064),
        (10, 344064, 344064), (6, 307168, 307172), (5, 295112, 295114), (5, 344064, 344064), (6, 307176, 307180), (5, 295116, 295118),
        (5, 344064, 344064), (6, 307184, 307188), (5, 295120, 295122), (5, 344064, 344064), (6, 307192, 307196), (5, 295124, 295126),
        (5, 344064, 344064), (6, 299008, 299012), (5, 295128, 295130), (5, 344064, 344064), (6, 299016, 299020), (5, 295132, 295134),
        (5, 344064, 344064), (6, 299024, 299028), (5, 295136, 295138), (5, 344064, 344064), (6, 299032, 299036), (5, 295140, 295142),
        (5, 344064, 344064), (6, 299040, 299044), (5, 295144, 295146), (5, 344064, 344064), (6, 299048, 299052), (5, 295148, 295150),
        (5, 344064, 344064), (6, 299056, 299060), (5, 295152, 295154), (5, 344064, 344064), (6, 299064, 299068), (5, 295156, 295158),
        (5, 344064, 344064), (6, 299072, 299076), (5, 295160, 295162), (5, 344064, 344064), (6, 299080, 299084), (5, 295164, 295166),
        (5, 344064, 344064), (6, 299088, 299092), (5, 295168, 295170), (5, 344064, 344064), (6, 299096, 299100), (5, 295172, 295174),
        (5, 344064, 344064), (6, 299104, 299108), (5, 295176, 295178), (5, 344064, 344064), (6, 299112, 299116), (5, 295180, 295182),
        (5, 344064, 344064), (6, 299120, 299124), (5, 295184, 295186), (5, 344064, 344064), (6, 299128, 299132), (5, 295188, 295190),
        (5, 344064, 344064), (6, 299136, 299140), (5, 295192, 295194), (5, 344064, 344064), (6, 299144, 299148), (5, 295196, 295198),
        (5, 344064, 344064), (6, 299152, 299156), (5, 295200, 295202), (5, 344064, 344064), (6, 299160, 299164), (5, 295204, 295206),
        (5, 344064, 344064), (6, 299168, 299172), (5, 295208, 295210), (5, 344064, 344064), (6, 299176, 299180), (5, 295212, 295214),
        (5, 344064, 344064), (6, 299184, 299188), (5, 295216, 295218), (4, 296988, 296989), (4, 344064, 344064), (7, 344064, 344064),
        (8, 308704, 308720), (7, 303808, 303816), (6, 299192, 299196), (4, 296990, 296991), (4, 344064, 344064), (5, 344064, 344064),
        (6, 299200, 299204), (4, 296992, 296993), (4, 344064, 344064), (5, 344064, 344064), (7, 344064, 344064), (7, 303824, 303832),
        (6, 299208, 299212), (5, 295220, 295222), (4, 296994, 296995), (4, 344064, 344064), (6, 299216, 299220), (4, 296996, 296997),
        (4, 344064, 344064), (5, 344064, 344064), (7, 344064, 344064), (7, 303840, 303848), (4, 296998, 296999), (4, 344064, 344064),
        (5, 344064, 344064), (6, 299224, 299228), (4, 297000, 297001), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (6, 299232, 299236), (5, 295224, 295226), (4, 297002, 297003), (4, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064),
        (10, 330880, 330944), (9, 319104, 319136), (9, 344064, 344064), (7, 303856, 303864), (7, 344064, 344064), (7, 303872, 303880),
        (7, 344064, 344064), (7, 303888, 303896), (7, 344064, 344064), (7, 303904, 303912), (7, 344064, 344064), (7, 303920, 303928),
        (7, 344064, 344064), (7, 303936, 303944), (7, 344064, 344064), (9, 344064, 344064), (9, 319168, 319200), (8, 308736, 308752),
        (7, 303952, 303960), (5, 295228, 295230), (5, 344064, 344064), (6, 344064, 344064), (10, 344064, 344064), (6, 299240, 299244),
        (4, 297004, 297005), (4, 344064, 344064), (5, 344064, 344064), (6, 299248, 299252), (4, 297006, 297007), (4, 344064, 344064),
        (5, 344064, 344064), (6, 299256, 299260), (4, 297008, 297009), (4, 344064, 344064), (5, 344064, 344064), (6, 299264, 299268),
        (4, 297010, 297011), (4, 344064, 344064), (5, 344064, 344064), (6, 299272, 299276), (4, 297012, 297013), (4, 344064, 344064),
        (5, 344064, 344064), (6, 299280, 299284), (4, 297014, 297015), (4, 344064, 344064), (5, 344064, 344064), (6, 299288, 299292),
        (4, 297016, 297017), (4, 344064, 344064), (5, 344064, 344064), (6, 299296, 299300), (4, 297018, 297019), (4, 344064, 344064),
        (5, 344064, 344064), (6, 299304, 299308), (4, 297020, 297021), (4, 344064, 344064), (5, 344064, 344064), (6, 299312, 299316),
        (4, 297022, 297023), (4, 344064, 344064), (5, 344064, 344064), (6, 299320, 299324), (4, 297024, 297025), (4, 344064, 344064),
        (5, 344064, 344064), (6, 299328, 299332), (4, 297026, 297027), (4, 344064, 344064), (5, 344064, 344064), (6, 299336, 299340),
        (4, 297028, 297029), (4, 344064, 344064), (5, 344064, 344064), (6, 299344, 299348), (4, 297030, 297031), (4, 344064, 344064),
        (5, 344064, 344064), (6, 299352, 299356), (4, 297032, 297033), (4, 344064, 344064), (5, 344064, 344064), (6, 299360, 299364),
        (4, 297034, 297035), (4, 344064, 344064), (5, 344064, 344064), (6, 299368, 299372), (4, 297036, 297037), (4, 344064, 344064),
        (5, 344064, 344064), (6, 299376, 299380), (4, 297038, 297039), (4, 344064, 344064), (5, 344064, 344064), (6, 299384, 299388),
        (4, 297040, 297041), (4, 344064, 344064), (5, 344064, 344064), (6, 299392, 299396), (4, 297042, 297043), (4, 344064, 344064),
        (5, 344064, 344064), (6, 299400, 299404), (4, 297044, 297045), (4, 344064, 344064), (5, 344064, 344064), (6, 299408, 299412),
        (4, 297046, 297047), (4, 344064, 344064), (5, 344064, 344064), (6, 299416, 299420), (4, 297048, 297049), (4, 344064, 344064),
        (5, 344064, 344064), (6, 299424, 299428), (4, 297050, 297051), (4, 344064, 344064), (5, 344064, 344064), (6, 299432, 299436),
        (4, 297052, 297053), (4, 344064, 344064), (5, 344064, 344064), (6, 299440, 299444), (4, 297054, 297055), (4, 344064, 344064),
        (5, 344064, 344064), (6, 299448, 299452), (4, 297056, 297057), (4, 344064, 344064), (5, 344064, 344064), (6, 299456, 299460),
        (4, 297058, 297059), (4, 344064, 344064), (5, 344064, 344064), (5, 295232, 295234), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 344064, 344064), (5, 295236, 295238), (4, 297060, 297061), (4, 344064, 344064), (5, 295240, 295242),
        (4, 297062, 297063), (4, 344064, 344064), (5, 295244, 295246), (4, 297064, 297065), (4, 344064, 344064), (5, 295248, 295250),
        (4, 297066, 297067), (4, 344064, 344064), (5, 295252, 295254), (4, 297068, 297069), (4, 344064, 344064), (5, 295256, 295258),
        (4, 297070, 297071), (4, 344064, 344064), (5, 295260, 295262), (4, 297072, 297073), (4, 344064, 344064), (5, 295264, 295266),
        (4, 297074, 297075), (4, 344064, 344064), (5, 295268, 295270), (4, 297076, 297077), (4, 344064, 344064), (5, 295272, 295274),
        (4, 297078, 297079), (4, 344064, 344064), (5, 295276, 295278), (4, 297080, 297081), (4, 344064, 344064), (5, 295280, 295282),
        (4, 297082, 297083), (4, 344064, 344064), (5, 295284, 295286), (4, 297084, 297085), (4, 344064, 344064), (5, 295288, 295290),
        (4, 297086, 297087), (4, 344064, 344064), (5, 295292, 295294), (4, 297088, 297089), (4, 344064, 344064), (5, 295296, 295298),
        (4, 297090, 297091), (4, 344064, 344064), (5, 295300, 295302), (4, 297092, 297093), (4, 344064, 344064), (5, 295304, 295306),
        (4, 297094, 297095), (4, 344064, 344064), (5, 295308, 295310), (4, 297096, 297097), (4, 344064, 344064), (5, 295312, 295314),
        (4, 297098, 297099), (4, 344064, 344064), (5, 295316, 295318), (4, 297100, 297101), (4, 344064, 344064), (5, 295320, 295322),
        (4, 297102, 297103), (4, 344064, 344064), (5, 295324, 295326), (4, 297104, 297105), (4, 344064, 344064), (5, 295328, 295330),
        (4, 297106, 297107), (4, 344064, 344064), (5, 295332, 295334), (4, 297108, 297109), (4, 344064, 344064), (5, 295336, 295338),
        (4, 297110, 297111), (4, 344064, 344064), (5, 295340, 295342), (4, 297112, 297113), (4, 344064, 344064), (5, 295344, 295346),
        (4, 297114, 297115), (4, 344064, 344064), (7, 303968, 303976), (6, 299464, 299468), (5, 295348, 295350), (5, 344064, 344064),
        (8, 308768, 308784), (4, 297116, 297117), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (9, 344064, 344064), (10, 344064, 344064), (7, 303984, 303992), (4, 297118, 297119), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 304000, 304008), (4, 297120, 297121), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 304016, 304024), (4, 297122, 297123), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 304032, 304040),
        (4, 297124, 297125), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 304048, 304056), (4, 297126, 297127),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 304064, 304072), (4, 297128, 297129), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 304080, 304088), (4, 297130, 297131), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 304096, 304104), (4, 297132, 297133), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (11, 344064, 344064), (7, 304112, 304120), (6, 299472, 299476), (4, 297134, 297135), (4, 344064, 344064), (5, 344064, 344064),
        (7, 304128, 304136), (6, 299480, 299484), (4, 297136, 297137), (4, 344064, 344064), (5, 344064, 344064), (7, 304144, 304152),
        (6, 299488, 299492), (4, 297138, 297139), (4, 344064, 344064), (5, 344064, 344064), (7, 304160, 304168), (6, 299496, 299500),
        (4, 297140, 297141), (4, 344064, 344064), (5, 344064, 344064), (7, 304176, 304184), (6, 299504, 299508), (4, 297142, 297143),
        (4, 344064, 344064), (5, 344064, 344064), (7, 304192, 304200), (6, 299512, 299516), (4, 297144, 297145), (4, 344064, 344064),
        (5, 344064, 344064), (7, 304208, 304216), (6, 299520, 299524), (4, 297146, 297147), (4, 344064, 344064), (5, 344064, 344064),
        (7, 304224, 304232), (6, 299528, 299532), (4, 297148, 297149), (4, 344064, 344064), (5, 344064, 344064), (7, 304240, 304248),
        (6, 299536, 299540), (4, 297150, 297151), (4, 344064, 344064), (5, 344064, 344064), (7, 304256, 304264), (6, 299544, 299548),
        (4, 297152, 297153), (4, 344064, 344064), (5, 344064, 344064), (7, 304272, 304280), (6, 299552, 299556), (4, 297154, 297155),
        (4, 344064, 344064), (5, 344064, 344064), (7, 304288, 304296), (6, 299560, 299564), (4, 297156, 297157), (4, 344064, 344064),
        (5, 344064, 344064), (7, 304304, 304312), (6, 299568, 299572), (4, 297158, 297159), (4, 344064, 344064), (5, 344064, 344064),
        (7, 304320, 304328), (6, 299576, 299580), (4, 297160, 297161), (4, 344064, 344064), (5, 344064, 344064), (7, 304336, 304344),
        (6, 299584, 299588), (4, 297162, 297163), (4, 344064, 344064), (5, 344064, 344064), (7, 304352, 304360), (6, 299592, 299596),
        (4, 297164, 297165), (4, 344064, 344064), (5, 344064, 344064), (7, 304368, 304376), (6, 299600, 299604), (4, 297166, 297167),
        (4, 344064, 344064), (5, 344064, 344064), (7, 304384, 304392), (6, 299608, 299612), (4, 297168, 297169), (4, 344064, 344064),
        (5, 344064, 344064), (7, 304400, 304408), (6, 299616, 299620), (4, 297170, 297171), (4, 344064, 344064), (5, 344064, 344064),
        (7, 304416, 304424), (6, 299624, 299628), (4, 297172, 297173), (4, 344064, 344064), (5, 344064, 344064), (7, 304432, 304440),
        (6, 299632, 299636), (4, 297174, 297175), (4, 344064, 344064), (5, 344064, 344064), (7, 304448, 304456), (6, 299640, 299644),
        (4, 297176, 297177), (4, 344064, 344064), (5, 344064, 344064), (7, 304464, 304472), (6, 299648, 299652), (4, 297178, 297179),
        (4, 344064, 344064), (5, 344064, 344064), (7, 304480, 304488), (6, 299656, 299660), (4, 297180, 297181), (4, 344064, 344064),
        (5, 344064, 344064), (7, 304496, 304504), (6, 299664, 299668), (4, 297182, 297183), (4, 344064, 344064), (5, 344064, 344064),
        (7, 304512, 304520), (6, 299672, 299676), (4, 297184, 297185), (4, 344064, 344064), (5, 344064, 344064), (7, 304528, 304536),
        (6, 299680, 299684), (4, 297186, 297187), (4, 344064, 344064), (5, 344064, 344064), (7, 304544, 304552), (6, 299688, 299692),
        (4, 297188, 297189), (4, 344064, 344064), (5, 344064, 344064), (7, 304560, 304568), (6, 299696, 299700), (4, 297190, 297191),
        (4, 344064, 344064), (5, 344064, 344064), (7, 304576, 304584), (6, 299704, 299708), (4, 297192, 297193), (4, 344064, 344064),
        (5, 344064, 344064), (7, 304592, 304600), (6, 299712, 299716), (4, 297194, 297195), (4, 344064, 344064), (5, 344064, 344064),
        (7, 304608, 304616), (6, 299720, 299724), (4, 297196, 297197), (4, 344064, 344064), (5, 344064, 344064), (7, 304624, 304632),
        (6, 299728, 299732), (4, 297198, 297199), (4, 344064, 344064), (5, 344064, 344064), (7, 304640, 304648), (6, 299736, 299740),
        (4, 297200, 297201), (4, 344064, 344064), (5, 344064, 344064), (7, 304656, 304664), (6, 299744, 299748), (4, 297202, 297203),
        (4, 344064, 344064), (5, 344064, 344064), (7, 304672, 304680), (6, 299752, 299756), (4, 297204, 297205), (4, 344064, 344064),
        (5, 344064, 344064), (7, 304688, 304696), (6, 299760, 299764), (4, 297206, 297207), (4, 344064, 344064), (5, 344064, 344064),
        (7, 304704, 304712), (6, 299768, 299772), (4, 297208, 297209), (4, 344064, 344064), (5, 344064, 344064), (7, 304720, 304728),
        (6, 299776, 299780), (4, 297210, 297211), (4, 344064, 344064), (5, 344064, 344064), (7, 304736, 304744), (6, 299784, 299788),
        (4, 297212, 297213), (4, 344064, 344064), (5, 344064, 344064), (7, 304752, 304760), (6, 299792, 299796), (4, 297214, 297215),
        (4, 344064, 344064), (5, 344064, 344064), (7, 304768, 304776), (6, 299800, 299804), (4, 297216, 297217), (4, 344064, 344064),
        (5, 344064, 344064), (7, 304784, 304792), (6, 299808, 299812), (4, 297218, 297219), (4, 344064, 344064), (5, 344064, 344064),
        (7, 304800, 304808), (6, 299816, 299820), (4, 297220, 297221), (4, 344064, 344064), (5, 344064, 344064), (7, 304816, 304824),
        (6, 299824, 299828), (4, 297222, 297223), (4, 344064, 344064), (5, 344064, 344064), (7, 304832, 304840), (6, 299832, 299836),
        (4, 297224, 297225), (4, 344064, 344064), (5, 344064, 344064), (7, 304848, 304856), (6, 299840, 299844), (4, 297226, 297227),
        (4, 344064, 344064), (5, 344064, 344064), (7, 304864, 304872), (6, 299848, 299852), (4, 297228, 297229), (4, 344064, 344064),
        (5, 344064, 344064), (7, 304880, 304888), (6, 299856, 299860), (4, 297230, 297231), (4, 344064, 344064), (5, 344064, 344064),
        (7, 304896, 304904), (6, 299864, 299868), (4, 297232, 297233), (4, 344064, 344064), (5, 344064, 344064), (7, 304912, 304920),
        (6, 299872, 299876), (4, 297234, 297235), (4, 344064, 344064), (5, 344064, 344064), (7, 304928, 304936), (6, 299880, 299884),
        (4, 297236, 297237), (4, 344064, 344064), (5, 344064, 344064), (7, 304944, 304952), (6, 299888, 299892), (4, 297238, 297239),
        (4, 344064, 344064), (5, 344064, 344064), (7, 304960, 304968), (6, 299896, 299900), (4, 297240, 297241), (4, 344064, 344064),
        (5, 344064, 344064), (7, 304976, 304984), (6, 299904, 299908), (4, 297242, 297243), (4, 344064, 344064), (5, 344064, 344064),
        (7, 304992, 305000), (6, 299912, 299916), (4, 297244, 297245), (4, 344064, 344064), (5, 344064, 344064), (7, 305008, 305016),
        (6, 299920, 299924), (4, 297246, 297247), (4, 344064, 344064), (5, 344064, 344064), (7, 305024, 305032), (6, 299928, 299932),
        (4, 297248, 297249), (4, 344064, 344064), (5, 344064, 344064), (7, 305040, 305048), (6, 299936, 299940), (4, 297250, 297251),
        (4, 344064, 344064), (5, 344064, 344064), (7, 305056, 305064), (6, 299944, 299948), (4, 297252, 297253), (4, 344064, 344064),
        (5, 344064, 344064), (7, 305072, 305080), (6, 299952, 299956), (4, 297254, 297255), (4, 344064, 344064), (5, 344064, 344064),
        (7, 305088, 305096), (6, 299960, 299964), (4, 297256, 297257), (4, 344064, 344064), (5, 344064, 344064), (7, 305104, 305112),
        (6, 299968, 299972), (4, 297258, 297259), (4, 344064, 344064), (5, 344064, 344064), (7, 305120, 305128), (6, 299976, 299980),
        (4, 297260, 297261), (4, 344064, 344064), (5, 344064, 344064), (7, 305136, 305144), (5, 295352, 295354), (5, 344064, 344064),
        (6, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064), (10, 344064, 344064), (7, 305152, 305160), (5, 295356, 295358),
        (5, 344064, 344064), (6, 344064, 344064), (7, 305168, 305176), (5, 295360, 295362), (5, 344064, 344064), (6, 344064, 344064),
        (7, 305184, 305192), (5, 295364, 295366), (5, 344064, 344064), (6, 344064, 344064), (7, 305200, 305208), (5, 295368, 295370),
        (5, 344064, 344064), (6, 344064, 344064), (7, 305216, 305224), (5, 295372, 295374), (5, 344064, 344064), (6, 344064, 344064),
        (7, 305232, 305240), (5, 295376, 295378), (5, 344064, 344064), (6, 344064, 344064), (7, 305248, 305256), (5, 295380, 295382),
        (5, 344064, 344064), (6, 344064, 344064), (7, 305264, 305272), (5, 295384, 295386), (5, 344064, 344064), (6, 344064, 344064),
        (7, 305280, 305288), (5, 295388, 295390), (5, 344064, 344064), (6, 344064, 344064), (7, 305296, 305304), (5, 295392, 295394),
        (5, 344064, 344064), (6, 344064, 344064), (7, 305312, 305320), (5, 295396, 295398), (5, 344064, 344064), (6, 344064, 344064),
        (7, 305328, 305336), (5, 295400, 295402), (5, 344064, 344064), (6, 344064, 344064), (4, 297262, 297263), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064), (7, 305344, 305352),
        (4, 297264, 297265), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305360, 305368), (4, 297266, 297267),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305376, 305384), (4, 297268, 297269), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 305392, 305400), (4, 297270, 297271), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 305408, 305416), (4, 297272, 297273), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 305424, 305432), (4, 297274, 297275), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305440, 305448),
        (4, 297276, 297277), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305456, 305464), (4, 297278, 297279),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (13, 344064, 344064), (7, 305472, 305480), (6, 299984, 299988),
        (4, 297280, 297281), (4, 344064, 344064), (5, 344064, 344064), (7, 305488, 305496), (6, 299992, 299996), (4, 297282, 297283),
        (4, 344064, 344064), (5, 344064, 344064), (7, 305504, 305512), (6, 300000, 300004), (4, 297284, 297285), (4, 344064, 344064),
        (5, 344064, 344064), (7, 305520, 305528), (6, 300008, 300012), (4, 297286, 297287), (4, 344064, 344064), (5, 344064, 344064),
        (7, 305536, 305544), (6, 300016, 300020), (4, 297288, 297289), (4, 344064, 344064), (5, 344064, 344064), (7, 305552, 305560),
        (6, 300024, 300028), (4, 297290, 297291), (4, 344064, 344064), (5, 344064, 344064), (7, 305568, 305576), (6, 300032, 300036),
        (4, 297292, 297293), (4, 344064, 344064), (5, 344064, 344064), (7, 305584, 305592), (6, 300040, 300044), (4, 297294, 297295),
        (4, 344064, 344064), (5, 344064, 344064), (7, 305600, 305608), (6, 300048, 300052), (4, 297296, 297297), (4, 344064, 344064),
        (5, 344064, 344064), (7, 305616, 305624), (6, 300056, 300060), (4, 297298, 297299), (4, 344064, 344064), (5, 344064, 344064),
        (7, 305632, 305640), (6, 300064, 300068), (4, 297300, 297301), (4, 344064, 344064), (5, 344064, 344064), (7, 305648, 305656),
        (6, 300072, 300076), (4, 297302, 297303), (4, 344064, 344064), (5, 344064, 344064), (7, 305664, 305672), (6, 300080, 300084),
        (4, 297304, 297305), (4, 344064, 344064), (5, 344064, 344064), (7, 305680, 305688), (6, 300088, 300092), (4, 297306, 297307),
        (4, 344064, 344064), (5, 344064, 344064), (7, 305696, 305704), (6, 300096, 300100), (4, 297308, 297309), (4, 344064, 344064),
        (5, 344064, 344064), (7, 305712, 305720), (6, 300104, 300108), (4, 297310, 297311), (4, 344064, 344064), (5, 344064, 344064),
        (7, 305728, 305736), (6, 300112, 300116), (4, 297312, 297313), (4, 344064, 344064), (5, 344064, 344064), (7, 305744, 305752),
        (6, 300120, 300124), (4, 297314, 297315), (4, 344064, 344064), (5, 344064, 344064), (7, 305760, 305768), (6, 300128, 300132),
        (4, 297316, 297317), (4, 344064, 344064), (5, 344064, 344064), (7, 305776, 305784), (6, 300136, 300140), (4, 297318, 297319),
        (4, 344064, 344064), (5, 344064, 344064), (7, 305792, 305800), (6, 300144, 300148), (4, 297320, 297321), (4, 344064, 344064),
        (5, 344064, 344064), (7, 305808, 305816), (6, 300152, 300156), (4, 297322, 297323), (4, 344064, 344064), (5, 344064, 344064),
        (7, 305824, 305832), (6, 300160, 300164), (4, 297324, 297325), (4, 344064, 344064), (5, 344064, 344064), (7, 305840, 305848),
        (6, 300168, 300172), (4, 297326, 297327), (4, 344064, 344064), (5, 344064, 344064), (7, 305856, 305864), (6, 300176, 300180),
        (4, 297328, 297329), (4, 344064, 344064), (5, 344064, 344064), (7, 305872, 305880), (6, 300184, 300188), (4, 297330, 297331),
        (4, 344064, 344064), (5, 344064, 344064), (7, 305888, 305896), (6, 300192, 300196), (4, 297332, 297333), (4, 344064, 344064),
        (5, 344064, 344064), (7, 305904, 305912), (6, 300200, 300204), (4, 297334, 297335), (4, 344064, 344064), (5, 344064, 344064),
        (7, 305920, 305928), (6, 300208, 300212), (4, 297336, 297337), (4, 344064, 344064), (5, 344064, 344064), (7, 305936, 305944),
        (6, 300216, 300220), (4, 297338, 297339), (4, 344064, 344064), (5, 344064, 344064), (7, 305952, 305960), (6, 300224, 300228),
        (4, 297340, 297341), (4, 344064, 344064), (5, 344064, 344064), (7, 305968, 305976), (6, 300232, 300236), (4, 297342, 297343),
        (4, 344064, 344064), (5, 344064, 344064), (7, 305984, 305992), (6, 300240, 300244), (4, 297344, 297345), (4, 344064, 344064),
        (5, 344064, 344064), (7, 306000, 306008), (6, 300248, 300252), (4, 297346, 297347), (4, 344064, 344064), (5, 344064, 344064),
        (7, 306016, 306024), (6, 300256, 300260), (4, 297348, 297349), (4, 344064, 344064), (5, 344064, 344064), (7, 306032, 306040),
        (6, 300264, 300268), (4, 297350, 297351), (4, 344064, 344064), (5, 344064, 344064), (7, 306048, 306056), (6, 300272, 300276),
        (4, 297352, 297353), (4, 344064, 344064), (5, 344064, 344064), (7, 306064, 306072), (6, 300280, 300284), (4, 297354, 297355),
        (4, 344064, 344064), (5, 344064, 344064), (7, 306080, 306088), (6, 300288, 300292), (4, 297356, 297357), (4, 344064, 344064),
        (5, 344064, 344064), (7, 306096, 306104), (6, 300296, 300300), (4, 297358, 297359), (4, 344064, 344064), (5, 344064, 344064),
        (7, 306112, 306120), (6, 300304, 300308), (4, 297360, 297361), (4, 344064, 344064), (5, 344064, 344064), (7, 306128, 306136),
        (6, 300312, 300316), (4, 297362, 297363), (4, 344064, 344064), (5, 344064, 344064), (7, 306144, 306152), (6, 300320, 300324),
        (4, 297364, 297365), (4, 344064, 344064), (5, 344064, 344064), (7, 306160, 306168), (6, 300328, 300332), (4, 297366, 297367),
        (4, 344064, 344064), (5, 344064, 344064), (7, 306176, 306184), (6, 300336, 300340), (4, 297368, 297369), (4, 344064, 344064),
        (5, 344064, 344064), (7, 306192, 306200), (6, 300344, 300348), (4, 297370, 297371), (4, 344064, 344064), (5, 344064, 344064),
        (7, 306208, 306216), (6, 300352, 300356), (4, 297372, 297373), (4, 344064, 344064), (5, 344064, 344064), (7, 306224, 306232),
        (6, 300360, 300364), (4, 297374, 297375), (4, 344064, 344064), (5, 344064, 344064), (7, 306240, 306248), (6, 300368, 300372),
        (4, 297376, 297377), (4, 344064, 344064), (5, 344064, 344064), (7, 306256, 306264), (6, 300376, 300380), (4, 297378, 297379),
        (4, 344064, 344064), (5, 344064, 344064), (7, 306272, 306280), (6, 300384, 300388), (4, 297380, 297381), (4, 344064, 344064),
        (5, 344064, 344064), (7, 306288, 306296), (6, 300392, 300396), (4, 297382, 297383), (4, 344064, 344064), (5, 344064, 344064),
        (7, 306304, 306312), (6, 300400, 300404), (4, 297384, 297385), (4, 344064, 344064), (5, 344064, 344064), (7, 306320, 306328),
        (6, 300408, 300412), (4, 297386, 297387), (4, 344064, 344064), (5, 344064, 344064), (7, 306336, 306344), (6, 300416, 300420),
        (4, 297388, 297389), (4, 344064, 344064), (5, 344064, 344064), (7, 306352, 306360), (6, 300424, 300428), (4, 297390, 297391),
        (4, 344064, 344064), (5, 344064, 344064), (7, 306368, 306376), (6, 300432, 300436), (4, 297392, 297393), (4, 344064, 344064),
        (5, 344064, 344064), (7, 306384, 306392), (6, 300440, 300444), (4, 297394, 297395), (4, 344064, 344064), (5, 344064, 344064),
        (7, 306400, 306408), (6, 300448, 300452), (4, 297396, 297397), (4, 344064, 344064), (5, 344064, 344064), (7, 306416, 306424),
        (6, 300456, 300460), (4, 297398, 297399), (4, 344064, 344064), (5, 344064, 344064), (7, 306432, 306440), (6, 300464, 300468),
        (4, 297400, 297401), (4, 344064, 344064), (5, 344064, 344064), (7, 306448, 306456), (6, 300472, 300476), (4, 297402, 297403),
        (4, 344064, 344064), (5, 344064, 344064), (7, 306464, 306472), (6, 300480, 300484), (4, 297404, 297405), (4, 344064, 344064),
        (5, 344064, 344064), (7, 306480, 306488), (6, 300488, 300492), (4, 297406, 297407), (4, 344064, 344064), (5, 344064, 344064),
        (7, 306496, 306504), (5, 295404, 295406), (5, 344064, 344064), (6, 344064, 344064), (7, 306512, 306520), (5, 295408, 295410),
        (5, 344064, 344064), (6, 344064, 344064), (7, 306528, 306536), (5, 295412, 295414), (5, 344064, 344064), (6, 344064, 344064),
        (7, 306544, 306552), (5, 295416, 295418), (5, 344064, 344064), (6, 344064, 344064), (7, 306560, 306568), (5, 295420, 295422),
        (5, 344064, 344064), (6, 344064, 344064), (7, 306576, 306584), (5, 295424, 295426), (5, 344064, 344064), (6, 344064, 344064),
        (7, 306592, 306600), (5, 295428, 295430), (5, 344064, 344064), (6, 344064, 344064), (7, 306608, 306616), (5, 295432, 295434),
        (5, 344064, 344064), (6, 344064, 344064), (7, 306624, 306632), (5, 295436, 295438), (5, 344064, 344064), (6, 344064, 344064),
        (7, 306640, 306648), (5, 295440, 295442), (5, 344064, 344064), (6, 344064, 344064), (7, 306656, 306664), (5, 295444, 295446),
        (5, 344064, 344064), (6, 344064, 344064), (7, 306672, 306680), (5, 295448, 295450), (5, 344064, 344064), (6, 344064, 344064),
        (7, 306688, 306696), (5, 295452, 295454), (5, 344064, 344064), (6, 344064, 344064), (7, 306704, 306712), (5, 295456, 295458),
        (5, 344064, 344064), (6, 344064, 344064), (7, 306720, 306728), (5, 295460, 295462), (5, 344064, 344064), (6, 344064, 344064),
        (7, 306736, 306744), (5, 295464, 295466), (5, 344064, 344064), (6, 344064, 344064), (7, 306752, 306760), (5, 295468, 295470),
        (5, 344064, 344064), (6, 344064, 344064), (7, 306768, 306776), (5, 295472, 295474), (5, 344064, 344064), (6, 344064, 344064),
        (7, 306784, 306792), (5, 295476, 295478), (5, 344064, 344064), (6, 344064, 344064), (7, 306800, 306808), (5, 295480, 295482),
        (5, 344064, 344064), (6, 344064, 344064), (7, 306816, 306824), (5, 295484, 295486), (5, 344064, 344064), (6, 344064, 344064),
        (7, 306832, 306840), (5, 295488, 295490), (5, 344064, 344064), (6, 344064, 344064), (7, 306848, 306856), (5, 295492, 295494),
        (5, 344064, 344064), (6, 344064, 344064), (7, 306864, 306872), (5, 295496, 295498), (5, 344064, 344064), (6, 344064, 344064),
        (7, 306880, 306888), (5, 295500, 295502), (5, 344064, 344064), (6, 344064, 344064), (7, 306896, 306904), (5, 295504, 295506),
        (5, 344064, 344064), (6, 344064, 344064), (7, 306912, 306920), (6, 300496, 300500), (4, 297408, 297409), (4, 344064, 344064),
        (5, 344064, 344064), (7, 306928, 306936), (6, 300504, 300508), (4, 297410, 297411), (4, 344064, 344064), (5, 344064, 344064),
        (10, 331008, 331072), (13, 236032, 230912), (13, 267264, 267776), (12, 269312, 269568), (9, 319232, 319264), (8, 308800, 308816),
        (6, 300512, 300516), (5, 295508, 295510), (5, 344064, 344064), (6, 300520, 300524), (5, 295512, 295514), (4, 297412, 297413),
        (4, 344064, 344064), (6, 300528, 300532), (4, 297414, 297415), (4, 344064, 344064), (5, 344064, 344064), (5, 295516, 295518),
        (4, 297416, 297417), (4, 344064, 344064), (6, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064), (11, 344064, 344064),
        (6, 300536, 300540), (5, 295520, 295522), (4, 297418, 297419), (4, 344064, 344064), (6, 300544, 300548), (5, 295524, 295526),
        (4, 297420, 297421), (4, 344064, 344064), (6, 300552, 300556), (5, 295528, 295530), (4, 297422, 297423), (4, 344064, 344064),
        (6, 300560, 300564), (5, 295532, 295534), (4, 297424, 297425), (4, 344064, 344064), (6, 300568, 300572), (5, 295536, 295538),
        (4, 297426, 297427), (4, 344064, 344064), (6, 300576, 300580), (5, 295540, 295542), (4, 297428, 297429), (4, 344064, 344064),
        (6, 300584, 300588), (5, 295544, 295546), (4, 297430, 297431), (4, 344064, 344064), (6, 300592, 300596), (5, 295548, 295550),
        (4, 297432, 297433), (4, 344064, 344064), (6, 300600, 300604), (5, 295552, 295554), (4, 297434, 297435), (4, 344064, 344064),
        (6, 300608, 300612), (5, 295556, 295558), (4, 297436, 297437), (4, 344064, 344064), (6, 300616, 300620), (5, 295560, 295562),
        (4, 297438, 297439), (4, 344064, 344064), (6, 300624, 300628), (5, 295564, 295566), (4, 297440, 297441), (4, 344064, 344064),
        (6, 300632, 300636), (5, 295568, 295570), (4, 297442, 297443), (4, 344064, 344064), (6, 300640, 300644), (5, 295572, 295574),
        (4, 297444, 297445), (4, 344064, 344064), (6, 300648, 300652), (5, 295576, 295578), (4, 297446, 297447), (4, 344064, 344064),
        (6, 300656, 300660), (5, 295580, 295582), (4, 297448, 297449), (4, 344064, 344064), (6, 300664, 300668), (5, 295584, 295586),
        (4, 297450, 297451), (4, 344064, 344064), (6, 300672, 300676), (5, 295588, 295590), (4, 297452, 297453), (4, 344064, 344064),
        (6, 300680, 300684), (5, 295592, 295594), (4, 297454, 297455), (4, 344064, 344064), (6, 300688, 300692), (5, 295596, 295598),
        (4, 297456, 297457), (4, 344064, 344064), (6, 300696, 300700), (5, 295600, 295602), (4, 297458, 297459), (4, 344064, 344064),
        (6, 300704, 300708), (5, 295604, 295606), (4, 297460, 297461), (4, 344064, 344064), (6, 300712, 300716), (5, 295608, 295610),
        (4, 297462, 297463), (4, 344064, 344064), (6, 300720, 300724), (5, 295612, 295614), (4, 297464, 297465), (4, 344064, 344064),
        (6, 300728, 300732), (5, 295616, 295618), (4, 297466, 297467), (4, 344064, 344064), (6, 300736, 300740), (5, 295620, 295622),
        (4, 297468, 297469), (4, 344064, 344064), (6, 300744, 300748), (5, 295624, 295626), (4, 297470, 297471), (4, 344064, 344064),
        (6, 300752, 300756), (5, 295628, 295630), (4, 297472, 297473), (4, 344064, 344064), (6, 300760, 300764), (5, 295632, 295634),
        (4, 297474, 297475), (4, 344064, 344064), (6, 300768, 300772), (5, 295636, 295638), (4, 297476, 297477), (4, 344064, 344064),
        (6, 300776, 300780), (5, 295640, 295642), (4, 297478, 297479), (4, 344064, 344064), (6, 300784, 300788), (5, 295644, 295646),
        (4, 297480, 297481), (4, 344064, 344064), (6, 300792, 300796), (5, 295648, 295650), (4, 297482, 297483), (4, 344064, 344064),
        (6, 300800, 300804), (5, 295652, 295654), (4, 297484, 297485), (4, 344064, 344064), (6, 300808, 300812), (5, 295656, 295658),
        (4, 297486, 297487), (4, 344064, 344064), (6, 300816, 300820), (5, 295660, 295662), (4, 297488, 297489), (4, 344064, 344064),
        (6, 300824, 300828), (5, 295664, 295666), (4, 297490, 297491), (4, 344064, 344064), (6, 300832, 300836), (5, 295668, 295670),
        (4, 297492, 297493), (4, 344064, 344064), (6, 300840, 300844), (5, 295672, 295674), (4, 297494, 297495), (4, 344064, 344064),
        (6, 300848, 300852), (5, 295676, 295678), (4, 297496, 297497), (4, 344064, 344064), (6, 300856, 300860), (5, 295680, 295682),
        (4, 297498, 297499), (4, 344064, 344064), (6, 300864, 300868), (5, 295684, 295686), (4, 297500, 297501), (4, 344064, 344064),
        (6, 300872, 300876), (5, 295688, 295690), (4, 297502, 297503), (4, 344064, 344064), (6, 300880, 300884), (5, 295692, 295694),
        (4, 297504, 297505), (4, 344064, 344064), (6, 300888, 300892), (5, 295696, 295698), (4, 297506, 297507), (4, 344064, 344064),
        (6, 300896, 300900), (5, 295700, 295702), (4, 297508, 297509), (4, 344064, 344064), (6, 300904, 300908), (5, 295704, 295706),
        (4, 297510, 297511), (4, 344064, 344064), (6, 300912, 300916), (5, 295708, 295710), (4, 297512, 297513), (4, 344064, 344064),
        (6, 300920, 300924), (5, 295712, 295714), (4, 297514, 297515), (4, 344064, 344064), (6, 300928, 300932), (5, 295716, 295718),
        (4, 297516, 297517), (4, 344064, 344064), (6, 300936, 300940), (5, 295720, 295722), (4, 297518, 297519), (4, 344064, 344064),
        (6, 300944, 300948), (5, 295724, 295726), (4, 297520, 297521), (4, 344064, 344064), (6, 300952, 300956), (5, 295728, 295730),
        (4, 297522, 297523), (4, 344064, 344064), (6, 300960, 300964), (5, 295732, 295734), (4, 297524, 297525), (4, 344064, 344064),
        (6, 300968, 300972), (5, 295736, 295738), (4, 297526, 297527), (4, 344064, 344064), (6, 300976, 300980), (5, 295740, 295742),
        (4, 297528, 297529), (4, 344064, 344064), (6, 300984, 300988), (5, 295744, 295746), (4, 297530, 297531), (4, 344064, 344064),
        (6, 300992, 300996), (5, 295748, 295750), (4, 297532, 297533), (4, 344064, 344064), (6, 301000, 301004), (5, 295752, 295754),
        (4, 297534, 297535), (4, 344064, 344064), (6, 301008, 301012), (5, 295756, 295758), (4, 297536, 297537), (4, 344064, 344064),
        (6, 301016, 301020), (5, 295760, 295762), (4, 297538, 297539), (4, 344064, 344064), (6, 301024, 301028), (5, 295764, 295766),
        (4, 297540, 297541), (4, 344064, 344064), (6, 301032, 301036), (5, 295768, 295770), (4, 297542, 297543), (4, 344064, 344064),
        (6, 301040, 301044), (5, 295772, 295774), (4, 297544, 297545), (4, 344064, 344064), (6, 301048, 301052), (5, 295776, 295778),
        (4, 297546, 297547), (4, 344064, 344064), (6, 301056, 301060), (5, 295780, 295782), (4, 297548, 297549), (4, 344064, 344064),
        (6, 301064, 301068), (5, 295784, 295786), (4, 297550, 297551), (4, 344064, 344064), (6, 301072, 301076), (5, 295788, 295790),
        (4, 297552, 297553), (4, 344064, 344064), (6, 301080, 301084), (5, 295792, 295794), (4, 297554, 297555), (4, 344064, 344064),
        (6, 301088, 301092), (5, 295796, 295798), (4, 297556, 297557), (4, 344064, 344064), (6, 301096, 301100), (5, 295800, 295802),
        (4, 297558, 297559), (4, 344064, 344064), (6, 301104, 301108), (5, 295804, 295806), (4, 297560, 297561), (4, 344064, 344064),
        (6, 301112, 301116), (5, 295808, 295810), (4, 297562, 297563), (4, 344064, 344064), (6, 301120, 301124), (5, 295812, 295814),
        (4, 297564, 297565), (4, 344064, 344064), (6, 301128, 301132), (5, 295816, 295818), (4, 297566, 297567), (4, 344064, 344064),
        (6, 301136, 301140), (5, 295820, 295822), (4, 297568, 297569), (4, 344064, 344064), (6, 301144, 301148), (5, 295824, 295826),
        (4, 297570, 297571), (4, 344064, 344064), (6, 301152, 301156), (5, 295828, 295830), (4, 297572, 297573), (4, 344064, 344064),
        (6, 301160, 301164), (5, 295832, 295834), (4, 297574, 297575), (4, 344064, 344064), (6, 301168, 301172), (5, 295836, 295838),
        (4, 297576, 297577), (4, 344064, 344064), (6, 301176, 301180), (5, 295840, 295842), (4, 297578, 297579), (4, 344064, 344064),
        (6, 301184, 301188), (5, 295844, 295846), (4, 297580, 297581), (4, 344064, 344064), (6, 301192, 301196), (5, 295848, 295850),
        (4, 297582, 297583), (4, 344064, 344064), (6, 301200, 301204), (5, 295852, 295854), (4, 297584, 297585), (4, 344064, 344064),
        (6, 301208, 301212), (5, 295856, 295858), (4, 297586, 297587), (4, 344064, 344064), (6, 301216, 301220), (5, 295860, 295862),
        (4, 297588, 297589), (4, 344064, 344064), (6, 301224, 301228), (5, 295864, 295866), (4, 297590, 297591), (4, 344064, 344064),
        (6, 301232, 301236), (5, 295868, 295870), (4, 297592, 297593), (4, 344064, 344064), (6, 301240, 301244), (5, 295872, 295874),
        (4, 297594, 297595), (4, 344064, 344064), (6, 301248, 301252), (5, 295876, 295878), (4, 297596, 297597), (4, 344064, 344064),
        (6, 301256, 301260), (5, 295880, 295882), (4, 297598, 297599), (4, 344064, 344064), (6, 301264, 301268), (5, 295884, 295886),
        (4, 297600, 297601), (4, 344064, 344064), (6, 301272, 301276), (5, 295888, 295890), (4, 297602, 297603), (4, 344064, 344064),
        (6, 301280, 301284), (5, 295892, 295894), (4, 297604, 297605), (4, 344064, 344064), (6, 301288, 301292), (5, 295896, 295898),
        (4, 297606, 297607), (4, 344064, 344064), (6, 301296, 301300), (5, 295900, 295902), (4, 297608, 297609), (4, 344064, 344064),
        (6, 301304, 301308), (5, 295904, 295906), (4, 297610, 297611), (4, 344064, 344064), (6, 301312, 301316), (5, 295908, 295910),
        (4, 297612, 297613), (4, 344064, 344064), (6, 301320, 301324), (5, 295912, 295914), (4, 297614, 297615), (4, 344064, 344064),
        (6, 301328, 301332), (5, 295916, 295918), (4, 297616, 297617), (4, 344064, 344064), (6, 301336, 301340), (5, 295920, 295922),
        (4, 297618, 297619), (4, 344064, 344064), (6, 301344, 301348), (5, 295924, 295926), (4, 297620, 297621), (4, 344064, 344064),
        (6, 301352, 301356), (5, 295928, 295930), (4, 297622, 297623), (4, 344064, 344064), (6, 301360, 301364), (5, 295932, 295934),
        (4, 297624, 297625), (4, 344064, 344064), (6, 301368, 301372), (5, 295936, 295938), (4, 297626, 297627), (4, 344064, 344064),
        (6, 301376, 301380), (5, 295940, 295942), (4, 297628, 297629), (4, 344064, 344064), (6, 301384, 301388), (5, 295944, 295946),
        (4, 297630, 297631), (4, 344064, 344064), (6, 301392, 301396), (5, 295948, 295950), (4, 297632, 297633), (4, 344064, 344064),
        (6, 301400, 301404), (5, 295952, 295954), (4, 297634, 297635), (4, 344064, 344064), (6, 301408, 301412), (5, 295956, 295958),
        (4, 297636, 297637), (4, 344064, 344064), (6, 301416, 301420), (5, 295960, 295962), (4, 297638, 297639), (4, 344064, 344064),
        (6, 301424, 301428), (5, 295964, 295966), (4, 297640, 297641), (4, 344064, 344064), (6, 301432, 301436), (5, 295968, 295970),
        (4, 297642, 297643), (4, 344064, 344064), (4, 297644, 297645), (4, 344064, 344064), (5, 344064, 344064), (6, 301440, 301444),
        (5, 295972, 295974), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (9, 344064, 344064), (10, 344064, 344064),
        (6, 301448, 301452), (5, 295976, 295978), (5, 344064, 344064), (6, 301456, 301460), (5, 295980, 295982), (5, 344064, 344064),
        (6, 301464, 301468), (5, 295984, 295986), (5, 344064, 344064), (6, 301472, 301476), (5, 295988, 295990), (5, 344064, 344064),
        (6, 301480, 301484), (5, 295992, 295994), (5, 344064, 344064), (6, 301488, 301492), (5, 295996, 295998), (5, 344064, 344064),
        (6, 301496, 301500), (5, 296000, 296002), (5, 344064, 344064), (6, 301504, 301508), (5, 296004, 296006), (5, 344064, 344064),
        (6, 301512, 301516), (5, 296008, 296010), (5, 344064, 344064), (6, 301520, 301524), (5, 296012, 296014), (5, 344064, 344064),
        (6, 301528, 301532), (5, 296016, 296018), (5, 344064, 344064), (6, 301536, 301540), (5, 296020, 296022), (5, 344064, 344064),
        (6, 301544, 301548), (5, 296024, 296026), (5, 344064, 344064), (6, 301552, 301556), (5, 296028, 296030), (5, 344064, 344064),
        (6, 301560, 301564), (5, 296032, 296034), (5, 344064, 344064), (6, 301568, 301572), (5, 296036, 296038), (5, 344064, 344064),
        (6, 301576, 301580), (5, 296040, 296042), (5, 344064, 344064), (6, 301584, 301588), (5, 296044, 296046), (5, 344064, 344064),
        (6, 301592, 301596), (5, 296048, 296050), (5, 344064, 344064), (6, 301600, 301604), (5, 296052, 296054), (5, 344064, 344064),
        (6, 301608, 301612), (5, 296056, 296058), (5, 344064, 344064), (6, 301616, 301620), (5, 296060, 296062), (5, 344064, 344064),
        (6, 301624, 301628), (5, 296064, 296066), (5, 344064, 344064), (6, 301632, 301636), (5, 296068, 296070), (5, 344064, 344064),
        (6, 301640, 301644), (5, 296072, 296074), (5, 344064, 344064), (6, 301648, 301652), (5, 296076, 296078), (5, 344064, 344064),
        (6, 301656, 301660), (5, 296080, 296082), (5, 344064, 344064), (6, 301664, 301668), (5, 296084, 296086), (5, 344064, 344064),
        (6, 301672, 301676), (5, 296088, 296090), (5, 344064, 344064), (6, 301680, 301684), (5, 296092, 296094), (5, 344064, 344064),
        (6, 301688, 301692), (5, 296096, 296098), (5, 344064, 344064), (6, 301696, 301700), (5, 296100, 296102), (5, 344064, 344064),
        (6, 301704, 301708), (5, 296104, 296106), (5, 344064, 344064), (6, 301712, 301716), (5, 296108, 296110), (5, 344064, 344064),
        (6, 301720, 301724), (5, 296112, 296114), (5, 344064, 344064), (6, 301728, 301732), (5, 296116, 296118), (5, 344064, 344064),
        (6, 301736, 301740), (5, 296120, 296122), (5, 344064, 344064), (6, 301744, 301748), (5, 296124, 296126), (5, 344064, 344064),
        (6, 301752, 301756), (5, 296128, 296130), (5, 344064, 344064), (6, 301760, 301764), (5, 296132, 296134), (5, 344064, 344064),
        (6, 301768, 301772), (5, 296136, 296138), (5, 344064, 344064), (6, 301776, 301780), (5, 296140, 296142), (5, 344064, 344064),
        (6, 301784, 301788), (5, 296144, 296146), (5, 344064, 344064), (6, 301792, 301796), (5, 296148, 296150), (5, 344064, 344064),
        (6, 301800, 301804), (5, 296152, 296154), (5, 344064, 344064), (6, 301808, 301812), (5, 296156, 296158), (5, 344064, 344064),
        (6, 301816, 301820), (5, 296160, 296162), (5, 344064, 344064), (6, 301824, 301828), (5, 296164, 296166), (5, 344064, 344064),
        (6, 301832, 301836), (5, 296168, 296170), (5, 344064, 344064), (6, 301840, 301844), (5, 296172, 296174), (5, 344064, 344064),
        (6, 301848, 301852), (5, 296176, 296178), (5, 344064, 344064), (6, 301856, 301860), (5, 296180, 296182), (5, 344064, 344064),
        (6, 301864, 301868), (5, 296184, 296186), (5, 344064, 344064), (6, 301872, 301876), (5, 296188, 296190), (5, 344064, 344064),
        (6, 301880, 301884), (5, 296192, 296194), (5, 344064, 344064), (6, 301888, 301892), (5, 296196, 296198), (5, 344064, 344064),
        (6, 301896, 301900), (5, 296200, 296202), (5, 344064, 344064), (6, 301904, 301908), (5, 296204, 296206), (5, 344064, 344064),
        (6, 301912, 301916), (5, 296208, 296210), (5, 344064, 344064), (6, 301920, 301924), (5, 296212, 296214), (5, 344064, 344064),
        (4, 297646, 297647), (4, 344064, 344064), (5, 344064, 344064), (5, 296216, 296218), (4, 297648, 297649), (4, 344064, 344064),
        (5, 296220, 296222), (5, 344064, 344064), (6, 344064, 344064), (8, 344064, 344064), (11, 232832, 232960), (7, 306944, 306952),
        (4, 297650, 297651), (4, 344064, 344064), (5, 296224, 296226), (4, 297652, 297653), (4, 344064, 344064), (5, 344064, 344064),
        (8, 344064, 344064), (9, 344064, 344064), (10, 344064, 344064), (5, 296228, 296230), (4, 297654, 297655), (4, 344064, 344064),
        (5, 296232, 296234), (4, 297656, 297657), (4, 344064, 344064), (5, 296236, 296238), (4, 297658, 297659), (4, 344064, 344064),
        (5, 296240, 296242), (4, 297660, 297661), (4, 344064, 344064), (5, 296244, 296246), (4, 297662, 297663), (4, 344064, 344064),
        (5, 296248, 296250), (4, 297664, 297665), (4, 344064, 344064), (5, 296252, 296254), (4, 297666, 297667), (4, 344064, 344064),
        (5, 296256, 296258), (4, 297668, 297669), (4, 344064, 344064), (5, 296260, 296262), (4, 297670, 297671), (4, 344064, 344064),
        (5, 296264, 296266), (4, 297672, 297673), (4, 344064, 344064), (5, 296268, 296270), (4, 297674, 297675), (4, 344064, 344064),
        (5, 296272, 296274), (4, 297676, 297677), (4, 344064, 344064), (5, 296276, 296278), (4, 297678, 297679), (4, 344064, 344064),
        (5, 296280, 296282), (4, 297680, 297681), (4, 344064, 344064), (5, 296284, 296286), (4, 297682, 297683), (4, 344064, 344064),
        (5, 296288, 296290), (4, 297684, 297685), (4, 344064, 344064), (5, 296292, 296294), (4, 297686, 297687), (4, 344064, 344064),
        (5, 296296, 296298), (4, 297688, 297689), (4, 344064, 344064), (5, 296300, 296302), (4, 297690, 297691), (4, 344064, 344064),
        (5, 296304, 296306), (4, 297692, 297693), (4, 344064, 344064), (5, 296308, 296310), (4, 297694, 297695), (4, 344064, 344064),
        (5, 296312, 296314), (4, 297696, 297697), (4, 344064, 344064), (5, 296316, 296318), (4, 297698, 297699), (4, 344064, 344064),
        (5, 296320, 296322), (4, 297700, 297701), (4, 344064, 344064), (5, 296324, 296326), (4, 297702, 297703), (4, 344064, 344064),
        (5, 296328, 296330), (4, 297704, 297705), (4, 344064, 344064), (5, 296332, 296334), (4, 297706, 297707), (4, 344064, 344064),
        (6, 344064, 344064), (8, 344064, 344064), (11, 344064, 344064), (7, 306960, 306968), (5, 296336, 296338), (4, 297708, 297709),
        (4, 344064, 344064), (6, 344064, 344064), (8, 344064, 344064), (7, 344064, 344064), (4, 344064, 344064), (4, 297710, 297711),
        (5, 296340, 296342), (6, 301928, 301932), (8, 308832, 308848), (10, 331136, 331200), (10, 331264, 331328), (4, 297712, 297713),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064),
        (11, 233088, 233216), (10, 331392, 331456), (9, 319296, 319328), (8, 308864, 308880), (5, 296344, 296346), (4, 297714, 297715),
        (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 233344, 331776), (10, 331520, 331584), (9, 319360, 319392),
        (8, 308896, 308912), (5, 296348, 296350), (4, 297716, 297717), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (11, 331904, 332032), (10, 331648, 331712), (9, 319424, 319456), (8, 308928, 308944), (5, 296352, 296354), (4, 297718, 297719),
        (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 332160, 332288), (10, 315392, 315456), (9, 311296, 311328),
        (8, 308960, 308976), (5, 296356, 296358), (4, 297720, 297721), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (11, 332416, 332544), (10, 315520, 315584), (9, 311360, 311392), (8, 308992, 309008), (5, 296360, 296362), (4, 297722, 297723),
        (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 332672, 332800), (10, 315648, 315712), (9, 311424, 311456),
        (8, 309024, 309040), (5, 296364, 296366), (4, 297724, 297725), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (11, 332928, 333056), (10, 315776, 315840), (9, 311488, 311520), (8, 309056, 309072), (5, 296368, 296370), (4, 297726, 297727),
        (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 333184, 333312), (10, 315904, 315968), (9, 311552, 311584),
        (8, 309088, 309104), (5, 296372, 296374), (4, 297728, 297729), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (11, 333440, 333568), (10, 316032, 316096), (9, 311616, 311648), (8, 309120, 309136), (5, 296376, 296378), (4, 297730, 297731),
        (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 333696, 333824), (10, 316160, 316224), (9, 311680, 311712),
        (8, 309152, 309168), (5, 296380, 296382), (4, 297732, 297733), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (11, 333952, 334080), (10, 316288, 316352), (9, 311744, 311776), (8, 309184, 309200), (5, 296384, 296386), (4, 297734, 297735),
        (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (13, 250880, 251392), (11, 334208, 334336), (9, 311808, 311840),
        (8, 309216, 309232), (6, 301936, 301940), (5, 296388, 296390), (5, 344064, 344064), (7, 344064, 344064), (10, 344064, 344064),
        (12, 344064, 344064), (7, 306976, 306984), (5, 296392, 296394), (4, 297736, 297737), (4, 344064, 344064), (6, 344064, 344064),
        (8, 344064, 344064), (7, 344064, 344064), (4, 344064, 344064), (4, 297738, 297739), (5, 296396, 296398), (6, 301944, 301948),
        (8, 309248, 309264), (10, 316416, 316480), (9, 311872, 311904), (8, 309280, 309296), (7, 306992, 307000), (6, 301952, 301956),
        (5, 296400, 296402), (4, 297740, 297741), (4, 344064, 344064), (10, 344064, 344064), (11, 334464, 334592), (10, 316544, 316608),
        (9, 311936, 311968), (8, 309312, 309328), (4, 297742, 297743), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (11, 334720, 334848), (10, 316672, 316736), (9, 312000, 312032), (8, 309344, 309360), (4, 297744, 297745),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 334976, 335104), (10, 316800, 316864),
        (9, 312064, 312096), (8, 309376, 309392), (4, 297746, 297747), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (11, 335232, 335360), (10, 316928, 316992), (9, 312128, 312160), (8, 309408, 309424), (4, 297748, 297749),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 335488, 335616), (10, 317056, 317120),
        (9, 312192, 312224), (8, 309440, 309456), (4, 297750, 297751), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (11, 335744, 327680), (10, 317184, 317248), (9, 312256, 312288), (8, 309472, 309488), (4, 297752, 297753),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 327808, 327936), (10, 317312, 317376),
        (9, 312320, 312352), (8, 309504, 309520), (4, 297754, 297755), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (11, 328064, 328192), (10, 317440, 317504), (9, 312384, 312416), (8, 309536, 309552), (4, 297756, 297757),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 328320, 328448), (10, 317568, 317632),
        (9, 312448, 312480), (8, 309568, 309584), (4, 297758, 297759), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (11, 328576, 328704), (10, 317696, 317760), (9, 312512, 312544), (8, 309600, 309616), (4, 297760, 297761),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 328832, 328960), (10, 317824, 317888),
        (9, 312576, 312608), (8, 309632, 309648), (4, 297762, 297763), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (14, 326656, 322560), (12, 269824, 270080), (8, 309664, 309680), (7, 307008, 307016), (4, 297764, 297765),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (9, 344064, 344064), (10, 344064, 344064), (11, 344064, 344064),
        (13, 344064, 344064), (14, 344064, 344064), (15, 344064, 344064), (16, 237568, 241664), (16, 253952, 258048), (16, 270336, 274432),
        (16, 278528, 282624), (14, 290816, 291840), (13, 292864, 293376), (11, 287232, 287360), (7, 290336, 290344), (6, 290592, 290596),
        (5, 290632, 290634), (5, 296404, 296406), (8, 309696, 309712), (9, 289408, 289440), (9, 289472, 289504), (6, 290600, 290604),
        (5, 290636, 290638), (5, 296408, 296410), (7, 290352, 290360), (8, 290112, 290128), (10, 288768, 288832), (5, 296412, 296414),
        (4, 297766, 297767), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064),
        (7, 290368, 290376), (5, 290640, 290642), (5, 344064, 344064), (6, 344064, 344064), (5, 290644, 290646), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (5, 290648, 290650), (4, 290684, 290685), (4, 344064, 344064), (6, 344064, 344064),
        (5, 290652, 290654), (5, 344064, 344064), (6, 344064, 344064), (5, 290656, 290658), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (5, 290660, 290662), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064),
        (9, 344064, 344064), (5, 296416, 296418), (5, 290664, 290666), (6, 290608, 290612), (7, 290384, 290392), (4, 290686, 290687),
        (4, 297768, 297769), (5, 296420, 296422), (6, 301960, 301964), (7, 307024, 307032), (9, 312640, 312672), (10, 317952, 318016),
        (11, 329088, 329216), (9, 312704, 312736), (7, 307040, 307048), (6, 301968, 301972), (5, 296424, 296426), (4, 297770, 297771),
        (4, 344064, 344064), (8, 344064, 344064), (10, 344064, 344064), (11, 344064, 344064), (12, 251904, 252160), (6, 301976, 301980),
        (6, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064), (10, 344064, 344064), (11, 344064, 344064),
        (11, 287488, 287616), (8, 290144, 290160), (7, 290400, 290408), (7, 344064, 344064), (9, 289536, 289568), (9, 289600, 289632),
        (7, 290416, 290424), (7, 344064, 344064), (8, 344064, 344064), (9, 289664, 289696), (7, 290432, 290440), (7, 344064, 344064),
        (8, 344064, 344064), (9, 289728, 289760), (8, 290176, 290192), (7, 290448, 290456), (7, 344064, 344064), (11, 344064, 344064),
        (13, 236544, 237056), (12, 286720, 286976), (12, 252416, 252672), (13, 323584, 324096), (13, 324608, 325120), (13, 293888, 294400),
        (11, 287744, 287872), (9, 312768, 312800), (6, 301984, 301988), (5, 296428, 296430), (5, 344064, 344064), (7, 344064, 344064),
        (8, 344064, 344064), (10, 344064, 344064), (12, 252928, 253184), (13, 319488, 320000), (13, 320512, 321024), (12, 253440, 253696),
        (11, 329344, 329472), (11, 288000, 288128), (10, 288896, 288960), (10, 344064, 344064), (11, 288256, 288384), (11, 288512, 288640),
        (10, 289024, 289088), (10, 318080, 318144), (13, 268288, 268800), (12, 231424, 231680), (10, 318208, 318272), (9, 289792, 289824),
        (9, 344064, 344064), (9, 289856, 289888), (9, 344064, 344064), (10, 344064, 344064), (10, 289152, 289216), (10, 318336, 318400),
        (11, 329600, 329728), (12, 231936, 232192), (11, 329856, 329984), (10, 318464, 318528), (9, 312832, 312864), (9, 289920, 289952),
        (9, 289984, 290016), (8, 344064, 344064), (8, 290208, 290224), (10, 289280, 289344), (11, 330112, 330240), (11, 330368, 330496),
        (10, 318592, 318656), (9, 312896, 312928), (8, 290240, 290256), (7, 290464, 290472), (5, 290668, 290670), (4, 290688, 290689),
        (4, 344064, 344064), (5, 290672, 290674), (4, 290690, 290691), (4, 344064, 344064), (8, 290272, 290288), (7, 290480, 290488),
        (7, 344064, 344064), (7, 344064, 344064), (7, 290496, 290504), (8, 290304, 290320), (7, 290512, 290520), (7, 307056, 307064),
        (8, 309728, 309744), (9, 312960, 312992), (10, 318720, 318784), (9, 313024, 313056), (8, 309760, 309776), (7, 307072, 307080),
        (7, 290528, 290536), (7, 290544, 290552), (5, 290676, 290678), (4, 290692, 290693), (4, 344064, 344064), (6, 290616, 290620),
        (5, 290680, 290682), (4, 290694, 290695), (4, 344064, 344064), (6, 290624, 290628), (7, 290560, 290568), (9, 290048, 290080),
        (7, 290576, 290584), (7, 307088, 307096), (8, 309792, 309808), (9, 313088, 313120), (9, 313152, 313184), (7, 307104, 307112),
        (6, 301992, 301996), (6, 344064, 344064), (5, 344064, 344064), (5, 296432, 296434), (6, 302000, 302004), (7, 307120, 307128),
        (8, 309824, 309840), (5, 296436, 296438), (5, 344064, 344064), (5, 344064, 344064), (4, 344064, 344064), (4, 297772, 297773),
        (7, 307136, 307144), (6, 302008, 302012), (5, 296440, 296442), (4, 344064, 344064), (4, 297774, 297775), (5, 296444, 296446),
        (4, 344064, 344064), (4, 297776, 297777), (5, 296448, 296450), (4, 297778, 297779), (4, 344064, 344064), (8, 344064, 344064),
        (12, 344064, 344064), (13, 344064, 344064),
    ];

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
                    if page < DEAD_PAGE {
                        assert!(lane != 39 || at % 4096 < 2048 || at % 4096 >= 2123);
                        assert!(!assigned[page]);
                        assigned[page] = true;
                    }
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

    #[allow(long_running_const_eval)]
    static RESULT_PAGES: [[usize; 2]; 61440] = result_pages();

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

    // C27 (review 1), C29: the result runs use lane 28 from word 20,480 (page 1280 of 16 words), directly after the pointer column
    // (`2^HOT_M` words from `PTR_BASE`). The mini-bus build would copy 8,192 count words per copy there instead, so
    // the swap layout is only for the one-hot lookup with at most 2^12 pointer words.
    const _: () = assert!(!fs6::params::B_SWAP || (fs6::params::B_HOTWIRE && PTR_BASE + (1 << fs6::params::HOT_M) <= (28 << 17) + (1280 << PAGE_LOG)));
}
