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

    /// C44: aligned 16-word pages on rf-l72's circuit. Blocks 8 through 11 are intact in slots 29, 31, 33 and 34; slot 35
    /// holds only pages whose referenced words are bits.
    /// A repeated destination in the zero suffix is a sentinel for no placement at all.
    pub const RESULT_RUNS: [(usize, usize, usize); 3768] = [
        (13, 326144, 322048), (12, 325888, 321792), (11, 325760, 321664), (10, 331392, 331456), (9, 325728, 321632),
        (6, 325708, 321612), (5, 295432, 295434), (4, 325707, 321611), (4, 344064, 344064), (6, 300448, 300452),
        (5, 295436, 295438), (4, 297180, 297181), (4, 344064, 344064), (8, 344064, 344064), (13, 266752, 250368),
        (11, 235648, 331776), (11, 344064, 344064), (12, 344064, 344064), (7, 303648, 303656), (7, 344064, 344064),
        (7, 303664, 303672), (7, 344064, 344064), (7, 303680, 303688), (7, 344064, 344064), (7, 303696, 303704),
        (7, 344064, 344064), (7, 303712, 303720), (7, 344064, 344064), (7, 303728, 303736), (7, 344064, 344064),
        (7, 303744, 303752), (7, 344064, 344064), (7, 303760, 303768), (7, 344064, 344064), (7, 303776, 303784),
        (7, 344064, 344064), (7, 303792, 303800), (7, 344064, 344064), (7, 303808, 303816), (7, 344064, 344064),
        (7, 303824, 303832), (7, 344064, 344064), (7, 303840, 303848), (7, 344064, 344064), (7, 303856, 303864),
        (7, 344064, 344064), (7, 303872, 303880), (7, 344064, 344064), (7, 303888, 303896), (7, 344064, 344064),
        (7, 303904, 303912), (7, 344064, 344064), (7, 303920, 303928), (7, 344064, 344064), (7, 303936, 303944),
        (7, 344064, 344064), (7, 303952, 303960), (7, 344064, 344064), (7, 303968, 303976), (7, 344064, 344064),
        (7, 303984, 303992), (7, 344064, 344064), (7, 304000, 304008), (7, 344064, 344064), (7, 304016, 304024),
        (7, 344064, 344064), (7, 304032, 304040), (7, 344064, 344064), (7, 304048, 304056), (7, 344064, 344064),
        (7, 304064, 304072), (7, 344064, 344064), (7, 304080, 304088), (7, 344064, 344064), (7, 304096, 304104),
        (7, 344064, 344064), (7, 304112, 304120), (7, 344064, 344064), (7, 304128, 304136), (7, 344064, 344064),
        (7, 304144, 304152), (7, 344064, 344064), (7, 304160, 304168), (7, 344064, 344064), (7, 304176, 304184),
        (7, 344064, 344064), (7, 304192, 304200), (7, 344064, 344064), (7, 304208, 304216), (7, 344064, 344064),
        (7, 304224, 304232), (7, 344064, 344064), (7, 304240, 304248), (7, 344064, 344064), (7, 304256, 304264),
        (7, 344064, 344064), (7, 304272, 304280), (7, 344064, 344064), (11, 344064, 344064), (12, 344064, 344064),
        (5, 295440, 295442), (4, 297182, 297183), (4, 344064, 344064), (5, 295444, 295446), (4, 297184, 297185),
        (4, 344064, 344064), (5, 295448, 295450), (4, 297186, 297187), (4, 344064, 344064), (5, 295452, 295454),
        (4, 297188, 297189), (4, 344064, 344064), (5, 295456, 295458), (4, 297190, 297191), (4, 344064, 344064),
        (5, 295460, 295462), (4, 297192, 297193), (4, 344064, 344064), (5, 295464, 295466), (4, 297194, 297195),
        (4, 344064, 344064), (5, 295468, 295470), (4, 297196, 297197), (4, 344064, 344064), (5, 295472, 295474),
        (4, 297198, 297199), (4, 344064, 344064), (5, 295476, 295478), (4, 297200, 297201), (4, 344064, 344064),
        (5, 295480, 295482), (4, 297202, 297203), (4, 344064, 344064), (5, 295484, 295486), (4, 297204, 297205),
        (4, 344064, 344064), (5, 295488, 295490), (4, 297206, 297207), (4, 344064, 344064), (5, 295492, 295494),
        (4, 297208, 297209), (4, 344064, 344064), (5, 295496, 295498), (4, 297210, 297211), (4, 344064, 344064),
        (5, 295500, 295502), (4, 297212, 297213), (4, 344064, 344064), (5, 295504, 295506), (4, 297214, 297215),
        (4, 344064, 344064), (5, 295508, 295510), (4, 297216, 297217), (4, 344064, 344064), (5, 295512, 295514),
        (4, 297218, 297219), (4, 344064, 344064), (5, 295516, 295518), (4, 297220, 297221), (4, 344064, 344064),
        (5, 295520, 295522), (4, 297222, 297223), (4, 344064, 344064), (5, 295524, 295526), (4, 297224, 297225),
        (4, 344064, 344064), (5, 295528, 295530), (4, 297226, 297227), (4, 344064, 344064), (5, 295532, 295534),
        (4, 297228, 297229), (4, 344064, 344064), (5, 295536, 295538), (4, 297230, 297231), (4, 344064, 344064),
        (5, 295540, 295542), (4, 297232, 297233), (4, 344064, 344064), (5, 295544, 295546), (4, 297234, 297235),
        (4, 344064, 344064), (5, 295548, 295550), (4, 297236, 297237), (4, 344064, 344064), (5, 295552, 295554),
        (4, 297238, 297239), (4, 344064, 344064), (5, 295556, 295558), (4, 297240, 297241), (4, 344064, 344064),
        (5, 295560, 295562), (4, 297242, 297243), (4, 344064, 344064), (5, 295564, 295566), (4, 297244, 297245),
        (4, 344064, 344064), (5, 295568, 295570), (4, 297246, 297247), (4, 344064, 344064), (5, 295572, 295574),
        (4, 297248, 297249), (4, 344064, 344064), (5, 295576, 295578), (4, 297250, 297251), (4, 344064, 344064),
        (5, 295580, 295582), (4, 297252, 297253), (4, 344064, 344064), (5, 295584, 295586), (4, 297254, 297255),
        (4, 344064, 344064), (5, 295588, 295590), (4, 297256, 297257), (4, 344064, 344064), (5, 295592, 295594),
        (4, 297258, 297259), (4, 344064, 344064), (5, 295596, 295598), (4, 297260, 297261), (4, 344064, 344064),
        (5, 295600, 295602), (4, 297262, 297263), (4, 344064, 344064), (5, 295604, 295606), (4, 297264, 297265),
        (4, 344064, 344064), (5, 295608, 295610), (4, 297266, 297267), (4, 344064, 344064), (5, 295612, 295614),
        (4, 297268, 297269), (4, 344064, 344064), (5, 295616, 295618), (4, 297270, 297271), (4, 344064, 344064),
        (5, 295620, 295622), (4, 297272, 297273), (4, 344064, 344064), (5, 295624, 295626), (4, 297274, 297275),
        (4, 344064, 344064), (5, 295628, 295630), (4, 297276, 297277), (4, 344064, 344064), (5, 295632, 295634),
        (4, 297278, 297279), (4, 344064, 344064), (5, 295636, 295638), (4, 297280, 297281), (4, 344064, 344064),
        (5, 295640, 295642), (4, 297282, 297283), (4, 344064, 344064), (5, 295644, 295646), (4, 297284, 297285),
        (4, 344064, 344064), (5, 295648, 295650), (4, 297286, 297287), (4, 344064, 344064), (5, 295652, 295654),
        (4, 297288, 297289), (4, 344064, 344064), (5, 295656, 295658), (4, 297290, 297291), (4, 344064, 344064),
        (5, 295660, 295662), (4, 297292, 297293), (4, 344064, 344064), (5, 295664, 295666), (4, 297294, 297295),
        (4, 344064, 344064), (5, 295668, 295670), (4, 297296, 297297), (4, 344064, 344064), (5, 295672, 295674),
        (4, 297298, 297299), (4, 344064, 344064), (5, 295676, 295678), (4, 297300, 297301), (4, 344064, 344064),
        (5, 295680, 295682), (4, 297302, 297303), (4, 344064, 344064), (5, 295684, 295686), (4, 297304, 297305),
        (4, 344064, 344064), (5, 295688, 295690), (4, 297306, 297307), (4, 344064, 344064), (5, 295692, 295694),
        (4, 297308, 297309), (4, 344064, 344064), (5, 295696, 295698), (4, 297310, 297311), (4, 344064, 344064),
        (5, 295700, 295702), (4, 297312, 297313), (4, 344064, 344064), (5, 295704, 295706), (4, 297314, 297315),
        (4, 344064, 344064), (5, 295708, 295710), (4, 297316, 297317), (4, 344064, 344064), (5, 295712, 295714),
        (4, 297318, 297319), (4, 344064, 344064), (5, 295716, 295718), (4, 297320, 297321), (4, 344064, 344064),
        (5, 295720, 295722), (4, 297322, 297323), (4, 344064, 344064), (5, 295724, 295726), (4, 297324, 297325),
        (4, 344064, 344064), (5, 295728, 295730), (4, 297326, 297327), (4, 344064, 344064), (5, 295732, 295734),
        (4, 297328, 297329), (4, 344064, 344064), (5, 295736, 295738), (4, 297330, 297331), (4, 344064, 344064),
        (5, 295740, 295742), (4, 297332, 297333), (4, 344064, 344064), (5, 295744, 295746), (4, 297334, 297335),
        (4, 344064, 344064), (5, 295748, 295750), (4, 297336, 297337), (4, 344064, 344064), (5, 295752, 295754),
        (4, 297338, 297339), (4, 344064, 344064), (5, 295756, 295758), (4, 297340, 297341), (4, 344064, 344064),
        (5, 295760, 295762), (4, 297342, 297343), (4, 344064, 344064), (5, 295764, 295766), (4, 297344, 297345),
        (4, 344064, 344064), (5, 295768, 295770), (4, 297346, 297347), (4, 344064, 344064), (5, 295772, 295774),
        (4, 297348, 297349), (4, 344064, 344064), (5, 295776, 295778), (4, 297350, 297351), (4, 344064, 344064),
        (5, 295780, 295782), (4, 297352, 297353), (4, 344064, 344064), (5, 295784, 295786), (4, 297354, 297355),
        (4, 344064, 344064), (5, 295788, 295790), (4, 297356, 297357), (4, 344064, 344064), (5, 295792, 295794),
        (4, 297358, 297359), (4, 344064, 344064), (5, 295796, 295798), (4, 297360, 297361), (4, 344064, 344064),
        (5, 295800, 295802), (4, 297362, 297363), (4, 344064, 344064), (5, 295804, 295806), (4, 297364, 297365),
        (4, 344064, 344064), (5, 295808, 295810), (4, 297366, 297367), (4, 344064, 344064), (5, 295812, 295814),
        (4, 297368, 297369), (4, 344064, 344064), (5, 295816, 295818), (4, 297370, 297371), (4, 344064, 344064),
        (5, 295820, 295822), (4, 297372, 297373), (4, 344064, 344064), (5, 295824, 295826), (4, 297374, 297375),
        (4, 344064, 344064), (5, 295828, 295830), (4, 297376, 297377), (4, 344064, 344064), (5, 295832, 295834),
        (4, 297378, 297379), (4, 344064, 344064), (5, 295836, 295838), (4, 297380, 297381), (4, 344064, 344064),
        (5, 295840, 295842), (4, 297382, 297383), (4, 344064, 344064), (5, 295844, 295846), (4, 297384, 297385),
        (4, 344064, 344064), (5, 295848, 295850), (4, 297386, 297387), (4, 344064, 344064), (5, 295852, 295854),
        (4, 297388, 297389), (4, 344064, 344064), (5, 295856, 295858), (4, 297390, 297391), (4, 344064, 344064),
        (5, 295860, 295862), (4, 297392, 297393), (4, 344064, 344064), (5, 295864, 295866), (4, 297394, 297395),
        (4, 344064, 344064), (5, 295868, 295870), (4, 297396, 297397), (4, 344064, 344064), (5, 295872, 295874),
        (4, 297398, 297399), (4, 344064, 344064), (5, 295876, 295878), (4, 297400, 297401), (4, 344064, 344064),
        (5, 295880, 295882), (4, 297402, 297403), (4, 344064, 344064), (5, 295884, 295886), (4, 297404, 297405),
        (4, 344064, 344064), (5, 295888, 295890), (4, 297406, 297407), (4, 344064, 344064), (5, 295892, 295894),
        (4, 297408, 297409), (4, 344064, 344064), (5, 295896, 295898), (4, 297410, 297411), (4, 344064, 344064),
        (5, 295900, 295902), (4, 297412, 297413), (4, 344064, 344064), (5, 295904, 295906), (4, 297414, 297415),
        (4, 344064, 344064), (5, 295908, 295910), (4, 297416, 297417), (4, 344064, 344064), (5, 295912, 295914),
        (4, 297418, 297419), (4, 344064, 344064), (5, 295916, 295918), (4, 297420, 297421), (4, 344064, 344064),
        (6, 300456, 300460), (4, 297422, 297423), (4, 344064, 344064), (5, 344064, 344064), (7, 344064, 344064),
        (8, 344064, 344064), (8, 325712, 321616), (5, 295920, 295922), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 313728, 313744), (5, 295924, 295926), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 313760, 313776), (5, 295928, 295930), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 313792, 313808), (5, 295932, 295934), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 313824, 313840), (5, 295936, 295938), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 313856, 313872), (5, 295940, 295942), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 313888, 313904), (5, 295944, 295946), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 313920, 313936), (5, 295948, 295950), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 313952, 313968), (5, 295952, 295954), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 313984, 314000), (5, 295956, 295958), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314016, 314032), (5, 295960, 295962), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314048, 314064), (5, 295964, 295966), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314080, 314096), (5, 295968, 295970), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314112, 314128), (5, 295972, 295974), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314144, 314160), (5, 295976, 295978), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314176, 314192), (5, 295980, 295982), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314208, 314224), (5, 295984, 295986), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314240, 314256), (5, 295988, 295990), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314272, 314288), (5, 295992, 295994), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314304, 314320), (5, 295996, 295998), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314336, 314352), (5, 296000, 296002), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314368, 314384), (5, 296004, 296006), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314400, 314416), (5, 296008, 296010), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314432, 314448), (5, 296012, 296014), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314464, 314480), (5, 296016, 296018), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314496, 314512), (5, 296020, 296022), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314528, 314544), (5, 296024, 296026), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314560, 314576), (5, 296028, 296030), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314592, 314608), (5, 296032, 296034), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314624, 314640), (5, 296036, 296038), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314656, 314672), (5, 296040, 296042), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314688, 314704), (5, 296044, 296046), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314720, 314736), (5, 296048, 296050), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314752, 314768), (5, 296052, 296054), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314784, 314800), (5, 296056, 296058), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314816, 314832), (5, 296060, 296062), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314848, 314864), (5, 296064, 296066), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314880, 314896), (5, 296068, 296070), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314912, 314928), (5, 296072, 296074), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314944, 314960), (5, 296076, 296078), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 314976, 314992), (5, 296080, 296082), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 315008, 315024), (5, 296084, 296086), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 315040, 315056), (5, 296088, 296090), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 315072, 315088), (5, 296092, 296094), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 315104, 315120), (5, 296096, 296098), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 315136, 315152), (5, 296100, 296102), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 315168, 315184), (5, 296104, 296106), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 315200, 315216), (5, 296108, 296110), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 315232, 315248), (5, 296112, 296114), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 315264, 315280), (5, 296116, 296118), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 315296, 315312), (5, 296120, 296122), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 315328, 315344), (5, 296124, 296126), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 315360, 315376), (5, 296128, 296130), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307200, 307216), (5, 296132, 296134), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307232, 307248), (5, 296136, 296138), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307264, 307280), (5, 296140, 296142), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307296, 307312), (5, 296144, 296146), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307328, 307344), (5, 296148, 296150), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307360, 307376), (5, 296152, 296154), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307392, 307408), (5, 296156, 296158), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307424, 307440), (5, 296160, 296162), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307456, 307472), (5, 296164, 296166), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307488, 307504), (5, 296168, 296170), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307520, 307536), (5, 296172, 296174), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307552, 307568), (5, 296176, 296178), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307584, 307600), (5, 296180, 296182), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307616, 307632), (5, 296184, 296186), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307648, 307664), (5, 296188, 296190), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307680, 307696), (5, 296192, 296194), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307712, 307728), (5, 296196, 296198), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307744, 307760), (5, 296200, 296202), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307776, 307792), (5, 296204, 296206), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307808, 307824), (5, 296208, 296210), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307840, 307856), (5, 296212, 296214), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307872, 307888), (5, 296216, 296218), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307904, 307920), (5, 296220, 296222), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307936, 307952), (5, 296224, 296226), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 307968, 307984), (5, 296228, 296230), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308000, 308016), (5, 296232, 296234), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308032, 308048), (5, 296236, 296238), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308064, 308080), (5, 296240, 296242), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308096, 308112), (5, 296244, 296246), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308128, 308144), (5, 296248, 296250), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308160, 308176), (5, 296252, 296254), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308192, 308208), (5, 296256, 296258), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308224, 308240), (5, 296260, 296262), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308256, 308272), (5, 296264, 296266), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308288, 308304), (5, 296268, 296270), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308320, 308336), (5, 296272, 296274), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308352, 308368), (5, 296276, 296278), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308384, 308400), (5, 296280, 296282), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308416, 308432), (5, 296284, 296286), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308448, 308464), (5, 296288, 296290), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308480, 308496), (5, 296292, 296294), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308512, 308528), (5, 296296, 296298), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308544, 308560), (5, 296300, 296302), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308576, 308592), (5, 296304, 296306), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308608, 308624), (5, 296308, 296310), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308640, 308656), (5, 296312, 296314), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308672, 308688), (5, 296316, 296318), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308704, 308720), (5, 296320, 296322), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308736, 308752), (5, 296324, 296326), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308768, 308784), (5, 296328, 296330), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308800, 308816), (5, 296332, 296334), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308832, 308848), (5, 296336, 296338), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308864, 308880), (5, 296340, 296342), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308896, 308912), (5, 296344, 296346), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308928, 308944), (5, 296348, 296350), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308960, 308976), (5, 296352, 296354), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 308992, 309008), (5, 296356, 296358), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 309024, 309040), (5, 296360, 296362), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 309056, 309072), (5, 296364, 296366), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 309088, 309104), (5, 296368, 296370), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 309120, 309136), (5, 296372, 296374), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 309152, 309168), (5, 296376, 296378), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 309184, 309200), (5, 296380, 296382), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 309216, 309232), (5, 296384, 296386), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 309248, 309264), (5, 296388, 296390), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 309280, 309296), (5, 296392, 296394), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 309312, 309328), (5, 296396, 296398), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (12, 344064, 344064), (12, 266496, 250112), (10, 331520, 331584), (10, 344064, 344064),
        (11, 344064, 344064), (7, 304288, 304296), (7, 344064, 344064), (7, 304304, 304312), (7, 344064, 344064),
        (7, 304320, 304328), (7, 344064, 344064), (7, 304336, 304344), (7, 344064, 344064), (7, 304352, 304360),
        (7, 344064, 344064), (7, 304368, 304376), (7, 344064, 344064), (7, 304384, 304392), (7, 344064, 344064),
        (7, 304400, 304408), (7, 344064, 344064), (7, 304416, 304424), (7, 344064, 344064), (7, 304432, 304440),
        (7, 344064, 344064), (7, 304448, 304456), (7, 344064, 344064), (7, 304464, 304472), (7, 344064, 344064),
        (7, 304480, 304488), (7, 344064, 344064), (7, 304496, 304504), (7, 344064, 344064), (7, 304512, 304520),
        (7, 344064, 344064), (7, 304528, 304536), (7, 344064, 344064), (7, 304544, 304552), (7, 344064, 344064),
        (7, 304560, 304568), (7, 344064, 344064), (7, 304576, 304584), (7, 344064, 344064), (7, 304592, 304600),
        (7, 344064, 344064), (10, 344064, 344064), (11, 344064, 344064), (11, 331904, 332032), (9, 311552, 311584),
        (6, 300464, 300468), (6, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064), (10, 344064, 344064),
        (12, 235776, 230656), (14, 326656, 322560), (6, 300472, 300476), (5, 296400, 296402), (4, 297424, 297425),
        (4, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064), (8, 309344, 309360), (7, 304608, 304616),
        (6, 300480, 300484), (5, 296404, 296406), (5, 344064, 344064), (6, 300488, 300492), (5, 296408, 296410),
        (4, 297426, 297427), (4, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064), (8, 309376, 309392),
        (6, 300496, 300500), (6, 344064, 344064), (7, 344064, 344064), (11, 344064, 344064), (11, 332160, 332288),
        (9, 311616, 311648), (9, 344064, 344064), (10, 344064, 344064), (7, 304624, 304632), (7, 344064, 344064),
        (7, 304640, 304648), (7, 344064, 344064), (7, 304656, 304664), (7, 344064, 344064), (7, 304672, 304680),
        (7, 344064, 344064), (7, 304688, 304696), (7, 344064, 344064), (7, 304704, 304712), (7, 344064, 344064),
        (7, 304720, 304728), (7, 344064, 344064), (7, 304736, 304744), (7, 344064, 344064), (7, 304752, 304760),
        (7, 344064, 344064), (7, 304768, 304776), (7, 344064, 344064), (9, 344064, 344064), (10, 344064, 344064),
        (10, 331648, 331712), (8, 309408, 309424), (7, 304784, 304792), (4, 297428, 297429), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (9, 344064, 344064), (11, 344064, 344064), (7, 304800, 304808),
        (4, 297430, 297431), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 304816, 304824),
        (4, 297432, 297433), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 304832, 304840),
        (4, 297434, 297435), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 304848, 304856),
        (4, 297436, 297437), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 304864, 304872),
        (4, 297438, 297439), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 304880, 304888),
        (4, 297440, 297441), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 304896, 304904),
        (4, 297442, 297443), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 304912, 304920),
        (4, 297444, 297445), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 304928, 304936),
        (4, 297446, 297447), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 304944, 304952),
        (4, 297448, 297449), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 304960, 304968),
        (4, 297450, 297451), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 304976, 304984),
        (4, 297452, 297453), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 304992, 305000),
        (4, 297454, 297455), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305008, 305016),
        (4, 297456, 297457), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305024, 305032),
        (4, 297458, 297459), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305040, 305048),
        (4, 297460, 297461), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305056, 305064),
        (4, 297462, 297463), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305072, 305080),
        (4, 297464, 297465), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305088, 305096),
        (4, 297466, 297467), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305104, 305112),
        (4, 297468, 297469), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305120, 305128),
        (4, 297470, 297471), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305136, 305144),
        (4, 297472, 297473), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305152, 305160),
        (4, 297474, 297475), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305168, 305176),
        (4, 297476, 297477), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305184, 305192),
        (4, 297478, 297479), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305200, 305208),
        (4, 297480, 297481), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305216, 305224),
        (4, 297482, 297483), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305232, 305240),
        (4, 297484, 297485), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305248, 305256),
        (4, 297486, 297487), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305264, 305272),
        (4, 297488, 297489), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305280, 305288),
        (4, 297490, 297491), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305296, 305304),
        (4, 297492, 297493), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305312, 305320),
        (4, 297494, 297495), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305328, 305336),
        (4, 297496, 297497), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305344, 305352),
        (4, 297498, 297499), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305360, 305368),
        (4, 297500, 297501), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305376, 305384),
        (4, 297502, 297503), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305392, 305400),
        (4, 297504, 297505), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305408, 305416),
        (4, 297506, 297507), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305424, 305432),
        (4, 297508, 297509), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305440, 305448),
        (4, 297510, 297511), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305456, 305464),
        (4, 297512, 297513), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305472, 305480),
        (4, 297514, 297515), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (5, 296412, 296414),
        (4, 297516, 297517), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (10, 344064, 344064),
        (8, 309440, 309456), (6, 300504, 300508), (6, 344064, 344064), (7, 344064, 344064), (8, 309472, 309488),
        (6, 300512, 300516), (6, 344064, 344064), (7, 344064, 344064), (8, 309504, 309520), (6, 300520, 300524),
        (6, 344064, 344064), (7, 344064, 344064), (8, 309536, 309552), (6, 300528, 300532), (6, 344064, 344064),
        (7, 344064, 344064), (8, 309568, 309584), (6, 300536, 300540), (6, 344064, 344064), (7, 344064, 344064),
        (8, 309600, 309616), (6, 300544, 300548), (6, 344064, 344064), (7, 344064, 344064), (8, 309632, 309648),
        (6, 300552, 300556), (6, 344064, 344064), (7, 344064, 344064), (8, 309664, 309680), (6, 300560, 300564),
        (6, 344064, 344064), (7, 344064, 344064), (8, 309696, 309712), (6, 300568, 300572), (6, 344064, 344064),
        (7, 344064, 344064), (8, 309728, 309744), (6, 300576, 300580), (6, 344064, 344064), (7, 344064, 344064),
        (8, 309760, 309776), (6, 300584, 300588), (6, 344064, 344064), (7, 344064, 344064), (8, 309792, 309808),
        (6, 300592, 300596), (6, 344064, 344064), (7, 344064, 344064), (8, 309824, 309840), (6, 300600, 300604),
        (6, 344064, 344064), (7, 344064, 344064), (8, 309856, 309872), (6, 300608, 300612), (6, 344064, 344064),
        (7, 344064, 344064), (8, 309888, 309904), (6, 300616, 300620), (6, 344064, 344064), (7, 344064, 344064),
        (8, 309920, 309936), (6, 300624, 300628), (6, 344064, 344064), (7, 344064, 344064), (8, 309952, 309968),
        (6, 300632, 300636), (6, 344064, 344064), (7, 344064, 344064), (8, 309984, 310000), (6, 300640, 300644),
        (6, 344064, 344064), (7, 344064, 344064), (8, 310016, 310032), (6, 300648, 300652), (6, 344064, 344064),
        (7, 344064, 344064), (8, 310048, 310064), (6, 300656, 300660), (6, 344064, 344064), (7, 344064, 344064),
        (8, 310080, 310096), (6, 300664, 300668), (6, 344064, 344064), (7, 344064, 344064), (8, 310112, 310128),
        (6, 300672, 300676), (6, 344064, 344064), (7, 344064, 344064), (8, 310144, 310160), (6, 300680, 300684),
        (6, 344064, 344064), (7, 344064, 344064), (8, 310176, 310192), (6, 300688, 300692), (6, 344064, 344064),
        (7, 344064, 344064), (8, 310208, 310224), (6, 300696, 300700), (6, 344064, 344064), (7, 344064, 344064),
        (8, 310240, 310256), (6, 300704, 300708), (6, 344064, 344064), (7, 344064, 344064), (8, 310272, 310288),
        (6, 300712, 300716), (6, 344064, 344064), (7, 344064, 344064), (8, 310304, 310320), (6, 300720, 300724),
        (6, 344064, 344064), (7, 344064, 344064), (8, 310336, 310352), (6, 300728, 300732), (6, 344064, 344064),
        (7, 344064, 344064), (8, 310368, 310384), (6, 300736, 300740), (6, 344064, 344064), (7, 344064, 344064),
        (8, 310400, 310416), (6, 300744, 300748), (6, 344064, 344064), (7, 344064, 344064), (8, 310432, 310448),
        (6, 300752, 300756), (6, 344064, 344064), (7, 344064, 344064), (8, 310464, 310480), (6, 300760, 300764),
        (6, 344064, 344064), (7, 344064, 344064), (8, 310496, 310512), (6, 300768, 300772), (6, 344064, 344064),
        (7, 344064, 344064), (8, 310528, 310544), (6, 300776, 300780), (6, 344064, 344064), (7, 344064, 344064),
        (8, 310560, 310576), (6, 300784, 300788), (6, 344064, 344064), (7, 344064, 344064), (8, 310592, 310608),
        (6, 300792, 300796), (6, 344064, 344064), (7, 344064, 344064), (8, 310624, 310640), (6, 300800, 300804),
        (6, 344064, 344064), (7, 344064, 344064), (8, 310656, 310672), (6, 300808, 300812), (6, 344064, 344064),
        (7, 344064, 344064), (8, 310688, 310704), (6, 300816, 300820), (6, 344064, 344064), (7, 344064, 344064),
        (8, 310720, 310736), (6, 300824, 300828), (6, 344064, 344064), (7, 344064, 344064), (8, 310752, 310768),
        (6, 300832, 300836), (6, 344064, 344064), (7, 344064, 344064), (8, 310784, 310800), (6, 300840, 300844),
        (6, 344064, 344064), (7, 344064, 344064), (8, 310816, 310832), (6, 300848, 300852), (5, 296416, 296418),
        (5, 344064, 344064), (6, 300856, 300860), (4, 297518, 297519), (4, 344064, 344064), (5, 344064, 344064),
        (9, 311680, 311712), (7, 305488, 305496), (6, 300864, 300868), (4, 297520, 297521), (4, 344064, 344064),
        (5, 344064, 344064), (8, 344064, 344064), (10, 344064, 344064), (7, 305504, 305512), (4, 297522, 297523),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305520, 305528), (4, 297524, 297525),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305536, 305544), (4, 297526, 297527),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305552, 305560), (4, 297528, 297529),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305568, 305576), (4, 297530, 297531),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305584, 305592), (4, 297532, 297533),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305600, 305608), (4, 297534, 297535),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 305616, 305624), (4, 297536, 297537),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (11, 344064, 344064), (7, 305632, 305640),
        (6, 300872, 300876), (4, 297538, 297539), (4, 344064, 344064), (5, 344064, 344064), (7, 305648, 305656),
        (6, 300880, 300884), (4, 297540, 297541), (4, 344064, 344064), (5, 344064, 344064), (7, 305664, 305672),
        (6, 300888, 300892), (4, 297542, 297543), (4, 344064, 344064), (5, 344064, 344064), (7, 305680, 305688),
        (6, 300896, 300900), (4, 297544, 297545), (4, 344064, 344064), (5, 344064, 344064), (7, 305696, 305704),
        (6, 300904, 300908), (4, 297546, 297547), (4, 344064, 344064), (5, 344064, 344064), (7, 305712, 305720),
        (6, 300912, 300916), (4, 297548, 297549), (4, 344064, 344064), (5, 344064, 344064), (7, 305728, 305736),
        (6, 300920, 300924), (4, 297550, 297551), (4, 344064, 344064), (5, 344064, 344064), (7, 305744, 305752),
        (6, 300928, 300932), (4, 297552, 297553), (4, 344064, 344064), (5, 344064, 344064), (7, 305760, 305768),
        (6, 300936, 300940), (4, 297554, 297555), (4, 344064, 344064), (5, 344064, 344064), (7, 305776, 305784),
        (6, 300944, 300948), (4, 297556, 297557), (4, 344064, 344064), (5, 344064, 344064), (7, 305792, 305800),
        (6, 300952, 300956), (4, 297558, 297559), (4, 344064, 344064), (5, 344064, 344064), (7, 305808, 305816),
        (6, 300960, 300964), (4, 297560, 297561), (4, 344064, 344064), (5, 344064, 344064), (7, 305824, 305832),
        (6, 300968, 300972), (4, 297562, 297563), (4, 344064, 344064), (5, 344064, 344064), (7, 305840, 305848),
        (6, 300976, 300980), (4, 297564, 297565), (4, 344064, 344064), (5, 344064, 344064), (7, 305856, 305864),
        (6, 300984, 300988), (4, 297566, 297567), (4, 344064, 344064), (5, 344064, 344064), (7, 305872, 305880),
        (6, 300992, 300996), (4, 297568, 297569), (4, 344064, 344064), (5, 344064, 344064), (7, 305888, 305896),
        (6, 301000, 301004), (4, 297570, 297571), (4, 344064, 344064), (5, 344064, 344064), (7, 305904, 305912),
        (6, 301008, 301012), (4, 297572, 297573), (4, 344064, 344064), (5, 344064, 344064), (7, 305920, 305928),
        (6, 301016, 301020), (4, 297574, 297575), (4, 344064, 344064), (5, 344064, 344064), (7, 305936, 305944),
        (6, 301024, 301028), (4, 297576, 297577), (4, 344064, 344064), (5, 344064, 344064), (7, 305952, 305960),
        (6, 301032, 301036), (4, 297578, 297579), (4, 344064, 344064), (5, 344064, 344064), (7, 305968, 305976),
        (6, 301040, 301044), (4, 297580, 297581), (4, 344064, 344064), (5, 344064, 344064), (7, 305984, 305992),
        (6, 301048, 301052), (4, 297582, 297583), (4, 344064, 344064), (5, 344064, 344064), (7, 306000, 306008),
        (6, 301056, 301060), (4, 297584, 297585), (4, 344064, 344064), (5, 344064, 344064), (7, 306016, 306024),
        (6, 301064, 301068), (4, 297586, 297587), (4, 344064, 344064), (5, 344064, 344064), (7, 306032, 306040),
        (6, 301072, 301076), (4, 297588, 297589), (4, 344064, 344064), (5, 344064, 344064), (7, 306048, 306056),
        (6, 301080, 301084), (4, 297590, 297591), (4, 344064, 344064), (5, 344064, 344064), (7, 306064, 306072),
        (6, 301088, 301092), (4, 297592, 297593), (4, 344064, 344064), (5, 344064, 344064), (7, 306080, 306088),
        (6, 301096, 301100), (4, 297594, 297595), (4, 344064, 344064), (5, 344064, 344064), (7, 306096, 306104),
        (6, 301104, 301108), (4, 297596, 297597), (4, 344064, 344064), (5, 344064, 344064), (7, 306112, 306120),
        (6, 301112, 301116), (4, 297598, 297599), (4, 344064, 344064), (5, 344064, 344064), (7, 306128, 306136),
        (6, 301120, 301124), (4, 297600, 297601), (4, 344064, 344064), (5, 344064, 344064), (7, 306144, 306152),
        (6, 301128, 301132), (4, 297602, 297603), (4, 344064, 344064), (5, 344064, 344064), (7, 306160, 306168),
        (6, 301136, 301140), (4, 297604, 297605), (4, 344064, 344064), (5, 344064, 344064), (7, 306176, 306184),
        (6, 301144, 301148), (4, 297606, 297607), (4, 344064, 344064), (5, 344064, 344064), (7, 306192, 306200),
        (6, 301152, 301156), (4, 297608, 297609), (4, 344064, 344064), (5, 344064, 344064), (7, 306208, 306216),
        (6, 301160, 301164), (4, 297610, 297611), (4, 344064, 344064), (5, 344064, 344064), (7, 306224, 306232),
        (6, 301168, 301172), (4, 297612, 297613), (4, 344064, 344064), (5, 344064, 344064), (7, 306240, 306248),
        (6, 301176, 301180), (4, 297614, 297615), (4, 344064, 344064), (5, 344064, 344064), (7, 306256, 306264),
        (6, 301184, 301188), (4, 297616, 297617), (4, 344064, 344064), (5, 344064, 344064), (7, 306272, 306280),
        (6, 301192, 301196), (4, 297618, 297619), (4, 344064, 344064), (5, 344064, 344064), (7, 306288, 306296),
        (6, 301200, 301204), (4, 297620, 297621), (4, 344064, 344064), (5, 344064, 344064), (7, 306304, 306312),
        (6, 301208, 301212), (4, 297622, 297623), (4, 344064, 344064), (5, 344064, 344064), (7, 306320, 306328),
        (6, 301216, 301220), (4, 297624, 297625), (4, 344064, 344064), (5, 344064, 344064), (7, 306336, 306344),
        (6, 301224, 301228), (4, 297626, 297627), (4, 344064, 344064), (5, 344064, 344064), (7, 306352, 306360),
        (6, 301232, 301236), (4, 297628, 297629), (4, 344064, 344064), (5, 344064, 344064), (7, 306368, 306376),
        (6, 301240, 301244), (4, 297630, 297631), (4, 344064, 344064), (5, 344064, 344064), (7, 306384, 306392),
        (6, 301248, 301252), (4, 297632, 297633), (4, 344064, 344064), (5, 344064, 344064), (7, 306400, 306408),
        (6, 301256, 301260), (4, 297634, 297635), (4, 344064, 344064), (5, 344064, 344064), (7, 306416, 306424),
        (6, 301264, 301268), (4, 297636, 297637), (4, 344064, 344064), (5, 344064, 344064), (7, 306432, 306440),
        (6, 301272, 301276), (4, 297638, 297639), (4, 344064, 344064), (5, 344064, 344064), (7, 306448, 306456),
        (6, 301280, 301284), (4, 297640, 297641), (4, 344064, 344064), (5, 344064, 344064), (7, 306464, 306472),
        (6, 301288, 301292), (4, 297642, 297643), (4, 344064, 344064), (5, 344064, 344064), (7, 306480, 306488),
        (6, 301296, 301300), (4, 297644, 297645), (4, 344064, 344064), (5, 344064, 344064), (7, 306496, 306504),
        (6, 301304, 301308), (4, 297646, 297647), (4, 344064, 344064), (5, 344064, 344064), (7, 306512, 306520),
        (6, 301312, 301316), (4, 297648, 297649), (4, 344064, 344064), (5, 344064, 344064), (7, 306528, 306536),
        (6, 301320, 301324), (4, 297650, 297651), (4, 344064, 344064), (5, 344064, 344064), (7, 306544, 306552),
        (6, 301328, 301332), (4, 297652, 297653), (4, 344064, 344064), (5, 344064, 344064), (7, 306560, 306568),
        (6, 301336, 301340), (4, 297654, 297655), (4, 344064, 344064), (5, 344064, 344064), (7, 306576, 306584),
        (6, 301344, 301348), (4, 297656, 297657), (4, 344064, 344064), (5, 344064, 344064), (7, 306592, 306600),
        (6, 301352, 301356), (4, 297658, 297659), (4, 344064, 344064), (5, 344064, 344064), (7, 306608, 306616),
        (6, 301360, 301364), (4, 297660, 297661), (4, 344064, 344064), (5, 344064, 344064), (7, 306624, 306632),
        (6, 301368, 301372), (4, 297662, 297663), (4, 344064, 344064), (5, 344064, 344064), (7, 306640, 306648),
        (6, 301376, 301380), (4, 297664, 297665), (4, 344064, 344064), (5, 344064, 344064), (7, 306656, 306664),
        (5, 296420, 296422), (5, 344064, 344064), (6, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064),
        (10, 344064, 344064), (7, 306672, 306680), (5, 296424, 296426), (5, 344064, 344064), (6, 344064, 344064),
        (7, 306688, 306696), (5, 296428, 296430), (5, 344064, 344064), (6, 344064, 344064), (7, 306704, 306712),
        (5, 296432, 296434), (5, 344064, 344064), (6, 344064, 344064), (7, 306720, 306728), (5, 296436, 296438),
        (5, 344064, 344064), (6, 344064, 344064), (7, 306736, 306744), (5, 296440, 296442), (5, 344064, 344064),
        (6, 344064, 344064), (7, 306752, 306760), (5, 296444, 296446), (5, 344064, 344064), (6, 344064, 344064),
        (7, 306768, 306776), (5, 296448, 296450), (5, 344064, 344064), (6, 344064, 344064), (7, 306784, 306792),
        (5, 296452, 296454), (5, 344064, 344064), (6, 344064, 344064), (7, 306800, 306808), (5, 296456, 296458),
        (5, 344064, 344064), (6, 344064, 344064), (7, 306816, 306824), (5, 296460, 296462), (5, 344064, 344064),
        (6, 344064, 344064), (7, 306832, 306840), (5, 296464, 296466), (5, 344064, 344064), (6, 344064, 344064),
        (7, 306848, 306856), (5, 296468, 296470), (5, 344064, 344064), (6, 344064, 344064), (4, 297666, 297667),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064),
        (9, 344064, 344064), (7, 306864, 306872), (4, 297668, 297669), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 306880, 306888), (4, 297670, 297671), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 306896, 306904), (4, 297672, 297673), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 306912, 306920), (4, 297674, 297675), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 306928, 306936), (4, 297676, 297677), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 306944, 306952), (4, 297678, 297679), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 306960, 306968), (4, 297680, 297681), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 306976, 306984), (4, 297682, 297683), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 306992, 307000), (6, 301384, 301388), (4, 297684, 297685), (4, 344064, 344064),
        (5, 344064, 344064), (7, 307008, 307016), (6, 301392, 301396), (4, 297686, 297687), (4, 344064, 344064),
        (5, 344064, 344064), (7, 307024, 307032), (6, 301400, 301404), (4, 297688, 297689), (4, 344064, 344064),
        (5, 344064, 344064), (7, 307040, 307048), (6, 301408, 301412), (4, 297690, 297691), (4, 344064, 344064),
        (5, 344064, 344064), (7, 307056, 307064), (6, 301416, 301420), (4, 297692, 297693), (4, 344064, 344064),
        (5, 344064, 344064), (7, 307072, 307080), (6, 301424, 301428), (4, 297694, 297695), (4, 344064, 344064),
        (5, 344064, 344064), (7, 307088, 307096), (6, 301432, 301436), (4, 297696, 297697), (4, 344064, 344064),
        (5, 344064, 344064), (7, 307104, 307112), (6, 301440, 301444), (4, 297698, 297699), (4, 344064, 344064),
        (5, 344064, 344064), (7, 307120, 307128), (6, 301448, 301452), (4, 297700, 297701), (4, 344064, 344064),
        (5, 344064, 344064), (7, 307136, 307144), (6, 301456, 301460), (4, 297702, 297703), (4, 344064, 344064),
        (5, 344064, 344064), (7, 307152, 307160), (6, 301464, 301468), (4, 297704, 297705), (4, 344064, 344064),
        (5, 344064, 344064), (7, 307168, 307176), (6, 301472, 301476), (4, 297706, 297707), (4, 344064, 344064),
        (5, 344064, 344064), (7, 307184, 307192), (6, 301480, 301484), (4, 297708, 297709), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299008, 299016), (6, 301488, 301492), (4, 297710, 297711), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299024, 299032), (6, 301496, 301500), (4, 297712, 297713), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299040, 299048), (6, 301504, 301508), (4, 297714, 297715), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299056, 299064), (6, 301512, 301516), (4, 297716, 297717), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299072, 299080), (6, 301520, 301524), (4, 297718, 297719), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299088, 299096), (6, 301528, 301532), (4, 297720, 297721), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299104, 299112), (6, 301536, 301540), (4, 297722, 297723), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299120, 299128), (6, 301544, 301548), (4, 297724, 297725), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299136, 299144), (6, 301552, 301556), (4, 297726, 297727), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299152, 299160), (6, 301560, 301564), (4, 297728, 297729), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299168, 299176), (6, 301568, 301572), (4, 297730, 297731), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299184, 299192), (6, 301576, 301580), (4, 297732, 297733), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299200, 299208), (6, 301584, 301588), (4, 297734, 297735), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299216, 299224), (6, 301592, 301596), (4, 297736, 297737), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299232, 299240), (6, 301600, 301604), (4, 297738, 297739), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299248, 299256), (6, 301608, 301612), (4, 297740, 297741), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299264, 299272), (6, 301616, 301620), (4, 297742, 297743), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299280, 299288), (6, 301624, 301628), (4, 297744, 297745), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299296, 299304), (6, 301632, 301636), (4, 297746, 297747), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299312, 299320), (6, 301640, 301644), (4, 297748, 297749), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299328, 299336), (6, 301648, 301652), (4, 297750, 297751), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299344, 299352), (6, 301656, 301660), (4, 297752, 297753), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299360, 299368), (6, 301664, 301668), (4, 297754, 297755), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299376, 299384), (6, 301672, 301676), (4, 297756, 297757), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299392, 299400), (6, 301680, 301684), (4, 297758, 297759), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299408, 299416), (6, 301688, 301692), (4, 297760, 297761), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299424, 299432), (6, 301696, 301700), (4, 297762, 297763), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299440, 299448), (6, 301704, 301708), (4, 297764, 297765), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299456, 299464), (6, 301712, 301716), (4, 297766, 297767), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299472, 299480), (6, 301720, 301724), (4, 297768, 297769), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299488, 299496), (6, 301728, 301732), (4, 297770, 297771), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299504, 299512), (6, 301736, 301740), (4, 297772, 297773), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299520, 299528), (6, 301744, 301748), (4, 297774, 297775), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299536, 299544), (6, 301752, 301756), (4, 297776, 297777), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299552, 299560), (6, 301760, 301764), (4, 297778, 297779), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299568, 299576), (6, 301768, 301772), (4, 297780, 297781), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299584, 299592), (6, 301776, 301780), (4, 297782, 297783), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299600, 299608), (6, 301784, 301788), (4, 297784, 297785), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299616, 299624), (6, 301792, 301796), (4, 297786, 297787), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299632, 299640), (6, 301800, 301804), (4, 297788, 297789), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299648, 299656), (6, 301808, 301812), (4, 297790, 297791), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299664, 299672), (6, 301816, 301820), (4, 297792, 297793), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299680, 299688), (6, 301824, 301828), (4, 297794, 297795), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299696, 299704), (6, 301832, 301836), (4, 297796, 297797), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299712, 299720), (6, 301840, 301844), (4, 297798, 297799), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299728, 299736), (6, 301848, 301852), (4, 297800, 297801), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299744, 299752), (6, 301856, 301860), (4, 297802, 297803), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299760, 299768), (6, 301864, 301868), (4, 297804, 297805), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299776, 299784), (6, 301872, 301876), (4, 297806, 297807), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299792, 299800), (6, 301880, 301884), (4, 297808, 297809), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299808, 299816), (6, 301888, 301892), (4, 297810, 297811), (4, 344064, 344064),
        (5, 344064, 344064), (7, 299824, 299832), (5, 296472, 296474), (5, 344064, 344064), (6, 344064, 344064),
        (7, 299840, 299848), (5, 296476, 296478), (5, 344064, 344064), (6, 344064, 344064), (7, 299856, 299864),
        (5, 296480, 296482), (5, 344064, 344064), (6, 344064, 344064), (7, 299872, 299880), (5, 296484, 296486),
        (5, 344064, 344064), (6, 344064, 344064), (7, 299888, 299896), (5, 296488, 296490), (5, 344064, 344064),
        (6, 344064, 344064), (7, 299904, 299912), (5, 296492, 296494), (5, 344064, 344064), (6, 344064, 344064),
        (7, 299920, 299928), (5, 296496, 296498), (5, 344064, 344064), (6, 344064, 344064), (7, 299936, 299944),
        (5, 296500, 296502), (5, 344064, 344064), (6, 344064, 344064), (7, 299952, 299960), (5, 296504, 296506),
        (5, 344064, 344064), (6, 344064, 344064), (7, 299968, 299976), (5, 296508, 296510), (5, 344064, 344064),
        (6, 344064, 344064), (7, 299984, 299992), (5, 296512, 296514), (5, 344064, 344064), (6, 344064, 344064),
        (7, 300000, 300008), (5, 296516, 296518), (5, 344064, 344064), (6, 344064, 344064), (7, 300016, 300024),
        (5, 296520, 296522), (5, 344064, 344064), (6, 344064, 344064), (7, 300032, 300040), (5, 296524, 296526),
        (5, 344064, 344064), (6, 344064, 344064), (7, 300048, 300056), (5, 296528, 296530), (5, 344064, 344064),
        (6, 344064, 344064), (7, 300064, 300072), (5, 296532, 296534), (5, 344064, 344064), (6, 344064, 344064),
        (7, 300080, 300088), (5, 296536, 296538), (5, 344064, 344064), (6, 344064, 344064), (7, 300096, 300104),
        (5, 296540, 296542), (5, 344064, 344064), (6, 344064, 344064), (7, 300112, 300120), (5, 296544, 296546),
        (5, 344064, 344064), (6, 344064, 344064), (7, 300128, 300136), (5, 296548, 296550), (5, 344064, 344064),
        (6, 344064, 344064), (7, 300144, 300152), (5, 296552, 296554), (5, 344064, 344064), (6, 344064, 344064),
        (7, 300160, 300168), (5, 296556, 296558), (5, 344064, 344064), (6, 344064, 344064), (7, 300176, 300184),
        (5, 296560, 296562), (5, 344064, 344064), (6, 344064, 344064), (7, 300192, 300200), (5, 296564, 296566),
        (5, 344064, 344064), (6, 344064, 344064), (7, 300208, 300216), (5, 296568, 296570), (5, 344064, 344064),
        (6, 344064, 344064), (7, 300224, 300232), (5, 296572, 296574), (5, 344064, 344064), (6, 344064, 344064),
        (7, 300240, 300248), (6, 301896, 301900), (4, 297812, 297813), (4, 344064, 344064), (5, 344064, 344064),
        (7, 300256, 300264), (6, 301904, 301908), (4, 297814, 297815), (4, 344064, 344064), (5, 344064, 344064),
        (10, 315392, 315456), (13, 236032, 230912), (13, 236544, 237056), (11, 332416, 332544), (10, 315520, 315584),
        (9, 311744, 311776), (8, 310848, 310864), (5, 296576, 296578), (4, 297816, 297817), (4, 344064, 344064),
        (6, 344064, 344064), (6, 301912, 301916), (5, 296580, 296582), (4, 297818, 297819), (4, 344064, 344064),
        (6, 301920, 301924), (4, 297820, 297821), (4, 344064, 344064), (5, 344064, 344064), (5, 296584, 296586),
        (4, 297822, 297823), (4, 344064, 344064), (6, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064),
        (10, 344064, 344064), (11, 344064, 344064), (6, 301928, 301932), (5, 296588, 296590), (4, 297824, 297825),
        (4, 344064, 344064), (6, 301936, 301940), (5, 296592, 296594), (4, 297826, 297827), (4, 344064, 344064),
        (6, 301944, 301948), (5, 296596, 296598), (4, 297828, 297829), (4, 344064, 344064), (6, 301952, 301956),
        (5, 296600, 296602), (4, 297830, 297831), (4, 344064, 344064), (6, 301960, 301964), (5, 296604, 296606),
        (4, 297832, 297833), (4, 344064, 344064), (6, 301968, 301972), (5, 296608, 296610), (4, 297834, 297835),
        (4, 344064, 344064), (6, 301976, 301980), (5, 296612, 296614), (4, 297836, 297837), (4, 344064, 344064),
        (6, 301984, 301988), (5, 296616, 296618), (4, 297838, 297839), (4, 344064, 344064), (6, 301992, 301996),
        (5, 296620, 296622), (4, 297840, 297841), (4, 344064, 344064), (6, 302000, 302004), (5, 296624, 296626),
        (4, 297842, 297843), (4, 344064, 344064), (6, 302008, 302012), (5, 296628, 296630), (4, 297844, 297845),
        (4, 344064, 344064), (6, 302016, 302020), (5, 296632, 296634), (4, 297846, 297847), (4, 344064, 344064),
        (6, 302024, 302028), (5, 296636, 296638), (4, 297848, 297849), (4, 344064, 344064), (6, 302032, 302036),
        (5, 296640, 296642), (4, 297850, 297851), (4, 344064, 344064), (6, 302040, 302044), (5, 296644, 296646),
        (4, 297852, 297853), (4, 344064, 344064), (6, 302048, 302052), (5, 296648, 296650), (4, 297854, 297855),
        (4, 344064, 344064), (6, 302056, 302060), (5, 296652, 296654), (4, 297856, 297857), (4, 344064, 344064),
        (6, 302064, 302068), (5, 296656, 296658), (4, 297858, 297859), (4, 344064, 344064), (6, 302072, 302076),
        (5, 296660, 296662), (4, 297860, 297861), (4, 344064, 344064), (6, 302080, 302084), (5, 296664, 296666),
        (4, 297862, 297863), (4, 344064, 344064), (6, 302088, 302092), (5, 296668, 296670), (4, 297864, 297865),
        (4, 344064, 344064), (6, 302096, 302100), (5, 296672, 296674), (4, 297866, 297867), (4, 344064, 344064),
        (6, 302104, 302108), (5, 296676, 296678), (4, 297868, 297869), (4, 344064, 344064), (6, 302112, 302116),
        (5, 296680, 296682), (4, 297870, 297871), (4, 344064, 344064), (6, 302120, 302124), (5, 296684, 296686),
        (4, 297872, 297873), (4, 344064, 344064), (6, 302128, 302132), (5, 296688, 296690), (4, 297874, 297875),
        (4, 344064, 344064), (6, 302136, 302140), (5, 296692, 296694), (4, 297876, 297877), (4, 344064, 344064),
        (6, 302144, 302148), (5, 296696, 296698), (4, 297878, 297879), (4, 344064, 344064), (6, 302152, 302156),
        (5, 296700, 296702), (4, 297880, 297881), (4, 344064, 344064), (6, 302160, 302164), (5, 296704, 296706),
        (4, 297882, 297883), (4, 344064, 344064), (6, 302168, 302172), (5, 296708, 296710), (4, 297884, 297885),
        (4, 344064, 344064), (6, 302176, 302180), (5, 296712, 296714), (4, 297886, 297887), (4, 344064, 344064),
        (6, 302184, 302188), (5, 296716, 296718), (4, 297888, 297889), (4, 344064, 344064), (6, 302192, 302196),
        (5, 296720, 296722), (4, 297890, 297891), (4, 344064, 344064), (6, 302200, 302204), (5, 296724, 296726),
        (4, 297892, 297893), (4, 344064, 344064), (6, 302208, 302212), (5, 296728, 296730), (4, 297894, 297895),
        (4, 344064, 344064), (6, 302216, 302220), (5, 296732, 296734), (4, 297896, 297897), (4, 344064, 344064),
        (6, 302224, 302228), (5, 296736, 296738), (4, 297898, 297899), (4, 344064, 344064), (6, 302232, 302236),
        (5, 296740, 296742), (4, 297900, 297901), (4, 344064, 344064), (6, 302240, 302244), (5, 296744, 296746),
        (4, 297902, 297903), (4, 344064, 344064), (6, 302248, 302252), (5, 296748, 296750), (4, 297904, 297905),
        (4, 344064, 344064), (6, 302256, 302260), (5, 296752, 296754), (4, 297906, 297907), (4, 344064, 344064),
        (6, 302264, 302268), (5, 296756, 296758), (4, 297908, 297909), (4, 344064, 344064), (6, 302272, 302276),
        (5, 296760, 296762), (4, 297910, 297911), (4, 344064, 344064), (6, 302280, 302284), (5, 296764, 296766),
        (4, 297912, 297913), (4, 344064, 344064), (6, 302288, 302292), (5, 296768, 296770), (4, 297914, 297915),
        (4, 344064, 344064), (6, 302296, 302300), (5, 296772, 296774), (4, 297916, 297917), (4, 344064, 344064),
        (6, 302304, 302308), (5, 296776, 296778), (4, 297918, 297919), (4, 344064, 344064), (6, 302312, 302316),
        (5, 296780, 296782), (4, 297920, 297921), (4, 344064, 344064), (6, 302320, 302324), (5, 296784, 296786),
        (4, 297922, 297923), (4, 344064, 344064), (6, 302328, 302332), (5, 296788, 296790), (4, 297924, 297925),
        (4, 344064, 344064), (6, 302336, 302340), (5, 296792, 296794), (4, 297926, 297927), (4, 344064, 344064),
        (6, 302344, 302348), (5, 296796, 296798), (4, 297928, 297929), (4, 344064, 344064), (6, 302352, 302356),
        (5, 296800, 296802), (4, 297930, 297931), (4, 344064, 344064), (6, 302360, 302364), (5, 296804, 296806),
        (4, 297932, 297933), (4, 344064, 344064), (6, 302368, 302372), (5, 296808, 296810), (4, 297934, 297935),
        (4, 344064, 344064), (6, 302376, 302380), (5, 296812, 296814), (4, 297936, 297937), (4, 344064, 344064),
        (6, 302384, 302388), (5, 296816, 296818), (4, 297938, 297939), (4, 344064, 344064), (6, 302392, 302396),
        (5, 296820, 296822), (4, 297940, 297941), (4, 344064, 344064), (6, 302400, 302404), (5, 296824, 296826),
        (4, 297942, 297943), (4, 344064, 344064), (6, 302408, 302412), (5, 296828, 296830), (4, 297944, 297945),
        (4, 344064, 344064), (6, 302416, 302420), (5, 296832, 296834), (4, 297946, 297947), (4, 344064, 344064),
        (6, 302424, 302428), (5, 296836, 296838), (4, 297948, 297949), (4, 344064, 344064), (6, 302432, 302436),
        (5, 296840, 296842), (4, 297950, 297951), (4, 344064, 344064), (6, 302440, 302444), (5, 296844, 296846),
        (4, 297952, 297953), (4, 344064, 344064), (6, 302448, 302452), (5, 296848, 296850), (4, 297954, 297955),
        (4, 344064, 344064), (6, 302456, 302460), (5, 296852, 296854), (4, 297956, 297957), (4, 344064, 344064),
        (6, 302464, 302468), (5, 296856, 296858), (4, 297958, 297959), (4, 344064, 344064), (6, 302472, 302476),
        (5, 296860, 296862), (4, 297960, 297961), (4, 344064, 344064), (6, 302480, 302484), (5, 296864, 296866),
        (4, 297962, 297963), (4, 344064, 344064), (6, 302488, 302492), (5, 296868, 296870), (4, 297964, 297965),
        (4, 344064, 344064), (6, 302496, 302500), (5, 296872, 296874), (4, 297966, 297967), (4, 344064, 344064),
        (6, 302504, 302508), (5, 296876, 296878), (4, 297968, 297969), (4, 344064, 344064), (6, 302512, 302516),
        (5, 296880, 296882), (4, 297970, 297971), (4, 344064, 344064), (6, 302520, 302524), (5, 296884, 296886),
        (4, 297972, 297973), (4, 344064, 344064), (6, 302528, 302532), (5, 296888, 296890), (4, 297974, 297975),
        (4, 344064, 344064), (6, 302536, 302540), (5, 296892, 296894), (4, 297976, 297977), (4, 344064, 344064),
        (6, 302544, 302548), (5, 296896, 296898), (4, 297978, 297979), (4, 344064, 344064), (6, 302552, 302556),
        (5, 296900, 296902), (4, 297980, 297981), (4, 344064, 344064), (6, 302560, 302564), (5, 296904, 296906),
        (4, 297982, 297983), (4, 344064, 344064), (6, 302568, 302572), (5, 296908, 296910), (4, 297984, 297985),
        (4, 344064, 344064), (6, 302576, 302580), (5, 296912, 296914), (4, 297986, 297987), (4, 344064, 344064),
        (6, 302584, 302588), (5, 296916, 296918), (4, 297988, 297989), (4, 344064, 344064), (6, 302592, 302596),
        (5, 296920, 296922), (4, 297990, 297991), (4, 344064, 344064), (6, 302600, 302604), (5, 296924, 296926),
        (4, 297992, 297993), (4, 344064, 344064), (6, 302608, 302612), (5, 296928, 296930), (4, 297994, 297995),
        (4, 344064, 344064), (6, 302616, 302620), (5, 296932, 296934), (4, 297996, 297997), (4, 344064, 344064),
        (6, 302624, 302628), (5, 296936, 296938), (4, 297998, 297999), (4, 344064, 344064), (6, 302632, 302636),
        (5, 296940, 296942), (4, 298000, 298001), (4, 344064, 344064), (6, 302640, 302644), (5, 296944, 296946),
        (4, 298002, 298003), (4, 344064, 344064), (6, 302648, 302652), (5, 296948, 296950), (4, 298004, 298005),
        (4, 344064, 344064), (6, 302656, 302660), (5, 296952, 296954), (4, 298006, 298007), (4, 344064, 344064),
        (6, 302664, 302668), (5, 296956, 296958), (4, 298008, 298009), (4, 344064, 344064), (6, 302672, 302676),
        (5, 296960, 296962), (4, 298010, 298011), (4, 344064, 344064), (6, 302680, 302684), (5, 296964, 296966),
        (4, 298012, 298013), (4, 344064, 344064), (6, 302688, 302692), (5, 296968, 296970), (4, 298014, 298015),
        (4, 344064, 344064), (6, 302696, 302700), (5, 296972, 296974), (4, 298016, 298017), (4, 344064, 344064),
        (6, 302704, 302708), (5, 296976, 296978), (4, 298018, 298019), (4, 344064, 344064), (6, 302712, 302716),
        (5, 296980, 296982), (4, 298020, 298021), (4, 344064, 344064), (6, 302720, 302724), (5, 296984, 296986),
        (4, 298022, 298023), (4, 344064, 344064), (6, 302728, 302732), (5, 296988, 296990), (4, 298024, 298025),
        (4, 344064, 344064), (6, 302736, 302740), (5, 296992, 296994), (4, 298026, 298027), (4, 344064, 344064),
        (6, 302744, 302748), (5, 296996, 296998), (4, 298028, 298029), (4, 344064, 344064), (6, 302752, 302756),
        (5, 297000, 297002), (4, 298030, 298031), (4, 344064, 344064), (6, 302760, 302764), (5, 297004, 297006),
        (4, 298032, 298033), (4, 344064, 344064), (6, 302768, 302772), (5, 297008, 297010), (4, 298034, 298035),
        (4, 344064, 344064), (6, 302776, 302780), (5, 297012, 297014), (4, 298036, 298037), (4, 344064, 344064),
        (6, 302784, 302788), (5, 297016, 297018), (4, 298038, 298039), (4, 344064, 344064), (6, 302792, 302796),
        (5, 297020, 297022), (4, 298040, 298041), (4, 344064, 344064), (6, 302800, 302804), (5, 297024, 297026),
        (4, 298042, 298043), (4, 344064, 344064), (6, 302808, 302812), (5, 297028, 297030), (4, 298044, 298045),
        (4, 344064, 344064), (6, 302816, 302820), (5, 297032, 297034), (4, 298046, 298047), (4, 344064, 344064),
        (6, 302824, 302828), (5, 297036, 297038), (4, 298048, 298049), (4, 344064, 344064), (6, 302832, 302836),
        (5, 297040, 297042), (4, 298050, 298051), (4, 344064, 344064), (6, 302840, 302844), (5, 297044, 297046),
        (4, 298052, 298053), (4, 344064, 344064), (6, 302848, 302852), (5, 297048, 297050), (4, 298054, 298055),
        (4, 344064, 344064), (6, 302856, 302860), (5, 297052, 297054), (4, 298056, 298057), (4, 344064, 344064),
        (6, 302864, 302868), (5, 297056, 297058), (4, 298058, 298059), (4, 344064, 344064), (6, 302872, 302876),
        (5, 297060, 297062), (4, 298060, 298061), (4, 344064, 344064), (6, 302880, 302884), (5, 297064, 297066),
        (4, 298062, 298063), (4, 344064, 344064), (4, 298064, 298065), (4, 344064, 344064), (5, 344064, 344064),
        (5, 297068, 297070), (4, 298066, 298067), (4, 344064, 344064), (5, 297072, 297074), (5, 344064, 344064),
        (6, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064), (6, 302888, 302892), (4, 298068, 298069),
        (4, 344064, 344064), (5, 344064, 344064), (6, 302896, 302900), (4, 298070, 298071), (4, 344064, 344064),
        (5, 344064, 344064), (6, 302904, 302908), (4, 298072, 298073), (4, 344064, 344064), (5, 344064, 344064),
        (6, 302912, 302916), (4, 298074, 298075), (4, 344064, 344064), (5, 344064, 344064), (6, 302920, 302924),
        (4, 298076, 298077), (4, 344064, 344064), (5, 344064, 344064), (6, 302928, 302932), (4, 298078, 298079),
        (4, 344064, 344064), (5, 344064, 344064), (6, 302936, 302940), (4, 298080, 298081), (4, 344064, 344064),
        (5, 344064, 344064), (6, 302944, 302948), (4, 298082, 298083), (4, 344064, 344064), (5, 344064, 344064),
        (6, 302952, 302956), (4, 298084, 298085), (4, 344064, 344064), (5, 344064, 344064), (6, 302960, 302964),
        (4, 298086, 298087), (4, 344064, 344064), (5, 344064, 344064), (6, 302968, 302972), (4, 298088, 298089),
        (4, 344064, 344064), (5, 344064, 344064), (6, 302976, 302980), (4, 298090, 298091), (4, 344064, 344064),
        (5, 344064, 344064), (6, 302984, 302988), (4, 298092, 298093), (4, 344064, 344064), (5, 344064, 344064),
        (6, 302992, 302996), (4, 298094, 298095), (4, 344064, 344064), (5, 344064, 344064), (6, 303000, 303004),
        (4, 298096, 298097), (4, 344064, 344064), (5, 344064, 344064), (6, 303008, 303012), (4, 298098, 298099),
        (4, 344064, 344064), (5, 344064, 344064), (6, 303016, 303020), (4, 298100, 298101), (4, 344064, 344064),
        (5, 344064, 344064), (6, 303024, 303028), (4, 298102, 298103), (4, 344064, 344064), (5, 344064, 344064),
        (6, 303032, 303036), (4, 298104, 298105), (4, 344064, 344064), (5, 344064, 344064), (6, 303040, 303044),
        (4, 298106, 298107), (4, 344064, 344064), (5, 344064, 344064), (6, 303048, 303052), (4, 298108, 298109),
        (4, 344064, 344064), (5, 344064, 344064), (6, 303056, 303060), (4, 298110, 298111), (4, 344064, 344064),
        (5, 344064, 344064), (6, 303064, 303068), (4, 298112, 298113), (4, 344064, 344064), (5, 344064, 344064),
        (6, 303072, 303076), (4, 298114, 298115), (4, 344064, 344064), (5, 344064, 344064), (6, 303080, 303084),
        (4, 298116, 298117), (4, 344064, 344064), (5, 344064, 344064), (6, 303088, 303092), (4, 298118, 298119),
        (4, 344064, 344064), (5, 344064, 344064), (6, 303096, 303100), (4, 298120, 298121), (4, 344064, 344064),
        (5, 344064, 344064), (6, 294912, 294916), (4, 298122, 298123), (4, 344064, 344064), (5, 344064, 344064),
        (6, 294920, 294924), (4, 298124, 298125), (4, 344064, 344064), (5, 344064, 344064), (6, 294928, 294932),
        (4, 298126, 298127), (4, 344064, 344064), (5, 344064, 344064), (6, 294936, 294940), (4, 298128, 298129),
        (4, 344064, 344064), (5, 344064, 344064), (6, 294944, 294948), (4, 298130, 298131), (4, 344064, 344064),
        (5, 344064, 344064), (6, 294952, 294956), (4, 298132, 298133), (4, 344064, 344064), (5, 344064, 344064),
        (6, 294960, 294964), (4, 298134, 298135), (4, 344064, 344064), (5, 344064, 344064), (6, 294968, 294972),
        (4, 298136, 298137), (4, 344064, 344064), (5, 344064, 344064), (6, 294976, 294980), (4, 298138, 298139),
        (4, 344064, 344064), (5, 344064, 344064), (6, 294984, 294988), (4, 298140, 298141), (4, 344064, 344064),
        (5, 344064, 344064), (6, 294992, 294996), (4, 298142, 298143), (4, 344064, 344064), (5, 344064, 344064),
        (6, 295000, 295004), (4, 298144, 298145), (4, 344064, 344064), (5, 344064, 344064), (6, 295008, 295012),
        (4, 298146, 298147), (4, 344064, 344064), (5, 344064, 344064), (6, 295016, 295020), (4, 298148, 298149),
        (4, 344064, 344064), (5, 344064, 344064), (6, 295024, 295028), (4, 298150, 298151), (4, 344064, 344064),
        (5, 344064, 344064), (6, 295032, 295036), (4, 298152, 298153), (4, 344064, 344064), (5, 344064, 344064),
        (6, 295040, 295044), (4, 298154, 298155), (4, 344064, 344064), (5, 344064, 344064), (6, 295048, 295052),
        (4, 298156, 298157), (4, 344064, 344064), (5, 344064, 344064), (6, 295056, 295060), (4, 298158, 298159),
        (4, 344064, 344064), (5, 344064, 344064), (6, 295064, 295068), (4, 298160, 298161), (4, 344064, 344064),
        (5, 344064, 344064), (6, 295072, 295076), (4, 298162, 298163), (4, 344064, 344064), (5, 344064, 344064),
        (6, 295080, 295084), (4, 298164, 298165), (4, 344064, 344064), (5, 344064, 344064), (6, 295088, 295092),
        (4, 298166, 298167), (4, 344064, 344064), (5, 344064, 344064), (6, 295096, 295100), (4, 298168, 298169),
        (4, 344064, 344064), (5, 344064, 344064), (6, 295104, 295108), (4, 298170, 298171), (4, 344064, 344064),
        (5, 344064, 344064), (6, 295112, 295116), (4, 298172, 298173), (4, 344064, 344064), (5, 344064, 344064),
        (6, 295120, 295124), (4, 298174, 298175), (4, 344064, 344064), (5, 344064, 344064), (6, 295128, 295132),
        (4, 298176, 298177), (4, 344064, 344064), (5, 344064, 344064), (6, 295136, 295140), (4, 298178, 298179),
        (4, 344064, 344064), (5, 344064, 344064), (6, 295144, 295148), (4, 298180, 298181), (4, 344064, 344064),
        (5, 344064, 344064), (6, 295152, 295156), (4, 298182, 298183), (4, 344064, 344064), (5, 344064, 344064),
        (6, 295160, 295164), (4, 298184, 298185), (4, 344064, 344064), (5, 344064, 344064), (6, 295168, 295172),
        (4, 298186, 298187), (4, 344064, 344064), (5, 344064, 344064), (6, 295176, 295180), (4, 298188, 298189),
        (4, 344064, 344064), (5, 344064, 344064), (6, 295184, 295188), (4, 298190, 298191), (4, 344064, 344064),
        (5, 344064, 344064), (6, 295192, 295196), (4, 298192, 298193), (4, 344064, 344064), (5, 344064, 344064),
        (6, 295200, 295204), (4, 298194, 298195), (4, 344064, 344064), (5, 344064, 344064), (6, 295208, 295212),
        (4, 298196, 298197), (4, 344064, 344064), (5, 344064, 344064), (6, 295216, 295220), (4, 298198, 298199),
        (4, 344064, 344064), (5, 344064, 344064), (6, 295224, 295228), (4, 298200, 298201), (4, 344064, 344064),
        (5, 344064, 344064), (6, 295232, 295236), (4, 298202, 298203), (4, 344064, 344064), (5, 344064, 344064),
        (6, 295240, 295244), (4, 298204, 298205), (4, 344064, 344064), (5, 344064, 344064), (6, 295248, 295252),
        (4, 298206, 298207), (4, 344064, 344064), (5, 344064, 344064), (6, 295256, 295260), (4, 298208, 298209),
        (4, 344064, 344064), (5, 344064, 344064), (6, 295264, 295268), (4, 298210, 298211), (4, 344064, 344064),
        (5, 344064, 344064), (6, 295272, 295276), (4, 298212, 298213), (4, 344064, 344064), (5, 344064, 344064),
        (6, 295280, 295284), (4, 298214, 298215), (4, 344064, 344064), (5, 344064, 344064), (6, 295288, 295292),
        (4, 298216, 298217), (4, 344064, 344064), (5, 344064, 344064), (6, 295296, 295300), (4, 298218, 298219),
        (4, 344064, 344064), (5, 344064, 344064), (6, 295304, 295308), (4, 298220, 298221), (4, 344064, 344064),
        (5, 344064, 344064), (6, 295312, 295316), (4, 298222, 298223), (4, 344064, 344064), (5, 344064, 344064),
        (6, 295320, 295324), (4, 298224, 298225), (4, 344064, 344064), (5, 344064, 344064), (6, 295328, 295332),
        (4, 298226, 298227), (4, 344064, 344064), (5, 344064, 344064), (7, 300272, 300280), (6, 295336, 295340),
        (4, 298228, 298229), (4, 344064, 344064), (5, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064),
        (10, 344064, 344064), (12, 344064, 344064), (7, 300288, 300296), (5, 297076, 297078), (4, 298230, 298231),
        (4, 344064, 344064), (6, 344064, 344064), (8, 344064, 344064), (7, 344064, 344064), (4, 344064, 344064),
        (4, 298232, 298233), (5, 297080, 297082), (6, 295344, 295348), (8, 310880, 310896), (10, 315648, 315712),
        (10, 315776, 315840), (4, 298234, 298235), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064), (11, 332672, 332800), (10, 315904, 315968),
        (9, 311808, 311840), (8, 310912, 310928), (5, 297084, 297086), (4, 298236, 298237), (4, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (11, 332928, 333056), (10, 316032, 316096), (9, 311872, 311904),
        (8, 310944, 310960), (5, 297088, 297090), (4, 298238, 298239), (4, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (11, 333184, 333312), (10, 316160, 316224), (9, 311936, 311968), (8, 310976, 310992),
        (5, 297092, 297094), (4, 298240, 298241), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (11, 333440, 333568), (10, 316288, 316352), (9, 312000, 312032), (8, 311008, 311024), (5, 297096, 297098),
        (4, 298242, 298243), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 333696, 333824),
        (10, 316416, 316480), (9, 312064, 312096), (8, 311040, 311056), (5, 297100, 297102), (4, 298244, 298245),
        (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 333952, 334080), (10, 316544, 316608),
        (9, 312128, 312160), (8, 311072, 311088), (5, 297104, 297106), (4, 298246, 298247), (4, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (11, 334208, 334336), (10, 316672, 316736), (9, 312192, 312224),
        (8, 311104, 311120), (5, 297108, 297110), (4, 298248, 298249), (4, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (11, 334464, 334592), (10, 316800, 316864), (9, 312256, 312288), (8, 311136, 311152),
        (5, 297112, 297114), (4, 298250, 298251), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (11, 334720, 334848), (10, 316928, 316992), (9, 312320, 312352), (8, 311168, 311184), (5, 297116, 297118),
        (4, 298252, 298253), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 334976, 335104),
        (10, 317056, 317120), (9, 312384, 312416), (8, 311200, 311216), (5, 297120, 297122), (4, 298254, 298255),
        (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 335232, 335360), (10, 317184, 317248),
        (9, 312448, 312480), (8, 311232, 311248), (5, 297124, 297126), (4, 298256, 298257), (4, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (13, 323584, 324096), (11, 335488, 335616), (9, 312512, 312544),
        (8, 311264, 311280), (6, 295352, 295356), (5, 297128, 297130), (5, 344064, 344064), (7, 344064, 344064),
        (10, 344064, 344064), (12, 344064, 344064), (7, 300304, 300312), (5, 297132, 297134), (4, 298258, 298259),
        (4, 344064, 344064), (6, 344064, 344064), (8, 344064, 344064), (7, 344064, 344064), (4, 344064, 344064),
        (4, 298260, 298261), (5, 297136, 297138), (6, 295360, 295364), (8, 303104, 303120), (10, 317312, 317376),
        (9, 312576, 312608), (8, 303136, 303152), (7, 300320, 300328), (6, 295368, 295372), (5, 297140, 297142),
        (4, 298262, 298263), (4, 344064, 344064), (10, 344064, 344064), (11, 335744, 327680), (10, 317440, 317504),
        (9, 312640, 312672), (8, 303168, 303184), (4, 298264, 298265), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (11, 327808, 327936), (10, 317568, 317632), (9, 312704, 312736),
        (8, 303200, 303216), (4, 298266, 298267), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (11, 328064, 328192), (10, 317696, 317760), (9, 312768, 312800), (8, 303232, 303248),
        (4, 298268, 298269), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (11, 328320, 328448), (10, 317824, 317888), (9, 312832, 312864), (8, 303264, 303280), (4, 298270, 298271),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 328576, 328704),
        (10, 317952, 318016), (9, 312896, 312928), (8, 303296, 303312), (4, 298272, 298273), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 328832, 328960), (10, 318080, 318144),
        (9, 312960, 312992), (8, 303328, 303344), (4, 298274, 298275), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (11, 329088, 329216), (10, 318208, 318272), (9, 313024, 313056),
        (8, 303360, 303376), (4, 298276, 298277), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (11, 329344, 329472), (10, 318336, 318400), (9, 313088, 313120), (8, 303392, 303408),
        (4, 298278, 298279), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (11, 329600, 329728), (10, 318464, 318528), (9, 313152, 313184), (8, 303424, 303440), (4, 298280, 298281),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 329856, 329984),
        (10, 318592, 318656), (9, 313216, 313248), (8, 303456, 303472), (4, 298282, 298283), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 330112, 330240), (10, 318720, 318784),
        (9, 313280, 313312), (8, 303488, 303504), (4, 298284, 298285), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (14, 267264, 250880), (12, 252928, 253184), (8, 303520, 303536),
        (7, 300336, 300344), (4, 298286, 298287), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (9, 344064, 344064), (10, 344064, 344064), (11, 344064, 344064), (13, 344064, 344064), (14, 344064, 344064),
        (15, 344064, 344064), (16, 237568, 241664), (16, 253952, 258048), (16, 270336, 274432), (16, 278528, 282624),
        (14, 290816, 291840), (13, 292864, 293376), (11, 287232, 287360), (8, 290048, 290064), (6, 290352, 290356),
        (5, 290400, 290402), (5, 297144, 297146), (7, 300352, 300360), (9, 289536, 289568), (10, 288768, 288832),
        (7, 290208, 290216), (6, 290360, 290364), (5, 290404, 290406), (4, 290420, 290421), (4, 298288, 298289),
        (5, 297148, 297150), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (9, 344064, 344064),
        (10, 344064, 344064), (7, 290224, 290232), (5, 290408, 290410), (5, 344064, 344064), (6, 344064, 344064),
        (6, 290368, 290372), (4, 290422, 290423), (4, 344064, 344064), (5, 344064, 344064), (7, 344064, 344064),
        (6, 290376, 290380), (6, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064), (10, 344064, 344064),
        (5, 297152, 297154), (5, 290412, 290414), (6, 290384, 290388), (7, 290240, 290248), (4, 290424, 290425),
        (4, 298290, 298291), (5, 297156, 297158), (6, 295376, 295380), (7, 300368, 300376), (9, 313344, 313376),
        (10, 318848, 318912), (11, 330368, 330496), (9, 313408, 313440), (7, 300384, 300392), (6, 295384, 295388),
        (5, 297160, 297162), (4, 298292, 298293), (4, 344064, 344064), (8, 344064, 344064), (10, 344064, 344064),
        (11, 344064, 344064), (12, 253440, 253696), (6, 295392, 295396), (6, 344064, 344064), (7, 344064, 344064),
        (8, 344064, 344064), (9, 344064, 344064), (10, 344064, 344064), (11, 344064, 344064), (11, 287488, 287616),
        (10, 288896, 288960), (9, 289600, 289632), (8, 290080, 290096), (8, 344064, 344064), (9, 289664, 289696),
        (7, 290256, 290264), (7, 344064, 344064), (8, 344064, 344064), (10, 344064, 344064), (11, 344064, 344064),
        (13, 324608, 325120), (12, 293888, 294144), (12, 231424, 231680), (13, 319488, 320000), (13, 320512, 321024),
        (12, 231936, 232192), (12, 294400, 294656), (12, 286720, 286976), (11, 287744, 287872), (9, 313472, 313504),
        (6, 295400, 295404), (5, 297164, 297166), (5, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064),
        (10, 344064, 344064), (13, 268288, 268800), (13, 269312, 269824), (12, 232448, 232704), (11, 330624, 330752),
        (11, 288000, 288128), (10, 289024, 289088), (10, 344064, 344064), (11, 288256, 288384), (11, 288512, 288640),
        (10, 289152, 289216), (10, 318976, 319040), (13, 251904, 252416), (10, 319104, 319168), (10, 289280, 289344),
        (9, 344064, 344064), (9, 289728, 289760), (10, 344064, 344064), (9, 344064, 344064), (9, 289792, 289824),
        (9, 289856, 289888), (9, 313536, 313568), (11, 330880, 331008), (12, 232960, 233216), (10, 319232, 319296),
        (9, 313600, 313632), (9, 289920, 289952), (9, 289984, 290016), (8, 344064, 344064), (8, 290112, 290128),
        (10, 289408, 289472), (11, 331136, 331264), (10, 319360, 319424), (8, 303552, 303568), (8, 290144, 290160),
        (7, 290272, 290280), (7, 344064, 344064), (7, 344064, 344064), (7, 290288, 290296), (7, 290304, 290312),
        (7, 300400, 300408), (8, 303584, 303600), (9, 313664, 313696), (10, 311296, 311360), (8, 303616, 303632),
        (7, 300416, 300424), (7, 290320, 290328), (6, 290392, 290396), (5, 290416, 290418), (4, 290426, 290427),
        (4, 344064, 344064), (7, 290336, 290344), (8, 290176, 290192), (10, 311424, 311488), (6, 344064, 344064),
        (5, 344064, 344064), (5, 297168, 297170), (7, 300432, 300440), (6, 295408, 295412), (5, 297172, 297174),
        (5, 344064, 344064), (5, 344064, 344064), (4, 344064, 344064), (4, 298294, 298295), (6, 295416, 295420),
        (6, 295424, 295428), (4, 344064, 344064), (4, 298296, 298297), (4, 298298, 298299), (4, 344064, 344064),
        (5, 297176, 297178), (5, 344064, 344064), (6, 344064, 344064), (8, 344064, 344064), (10, 344064, 344064),
        (11, 344064, 344064), (12, 344064, 344064), (14, 344064, 344064),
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
