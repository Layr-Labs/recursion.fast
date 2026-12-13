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

    /// C43: aligned 16-word pages on rf-l68's circuit. Blocks 8 through 11 are intact in slots 29, 31, 33 and 34.
    /// A repeated destination in the zero suffix is a sentinel for no placement at all.
    pub const RESULT_RUNS: [(usize, usize, usize); 4105] = [
        (14, 326656, 322560), (13, 326144, 322048), (7, 302016, 302024), (7, 344064, 344064), (7, 302032, 302040),
        (7, 344064, 344064), (7, 302048, 302056), (7, 344064, 344064), (7, 302064, 302072), (7, 344064, 344064),
        (7, 302080, 302088), (7, 344064, 344064), (7, 302096, 302104), (7, 344064, 344064), (7, 302112, 302120),
        (7, 344064, 344064), (7, 302128, 302136), (7, 344064, 344064), (7, 302144, 302152), (7, 344064, 344064),
        (7, 302160, 302168), (7, 344064, 344064), (7, 302176, 302184), (7, 344064, 344064), (7, 302192, 302200),
        (7, 344064, 344064), (7, 302208, 302216), (7, 344064, 344064), (7, 302224, 302232), (7, 344064, 344064),
        (7, 302240, 302248), (7, 344064, 344064), (7, 302256, 302264), (7, 344064, 344064), (7, 302272, 302280),
        (7, 344064, 344064), (7, 302288, 302296), (7, 344064, 344064), (7, 302304, 302312), (7, 344064, 344064),
        (7, 302320, 302328), (7, 344064, 344064), (7, 302336, 302344), (7, 344064, 344064), (7, 302352, 302360),
        (7, 344064, 344064), (7, 302368, 302376), (7, 344064, 344064), (7, 302384, 302392), (7, 344064, 344064),
        (7, 302400, 302408), (7, 344064, 344064), (7, 302416, 302424), (7, 344064, 344064), (7, 302432, 302440),
        (7, 344064, 344064), (7, 302448, 302456), (7, 344064, 344064), (7, 302464, 302472), (7, 344064, 344064),
        (7, 302480, 302488), (7, 344064, 344064), (7, 302496, 302504), (7, 344064, 344064), (7, 302512, 302520),
        (7, 344064, 344064), (7, 302528, 302536), (7, 344064, 344064), (7, 302544, 302552), (7, 344064, 344064),
        (7, 302560, 302568), (7, 344064, 344064), (7, 302576, 302584), (7, 344064, 344064), (7, 302592, 302600),
        (7, 344064, 344064), (7, 302608, 302616), (7, 344064, 344064), (8, 325712, 321616), (5, 294840, 294842),
        (4, 325707, 321611), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (5, 294844, 294846),
        (4, 289516, 289517), (4, 344064, 344064), (5, 294848, 294850), (4, 289518, 289519), (4, 344064, 344064),
        (5, 294852, 294854), (4, 289520, 289521), (4, 344064, 344064), (5, 294856, 294858), (4, 289522, 289523),
        (4, 344064, 344064), (5, 294860, 294862), (4, 289524, 289525), (4, 344064, 344064), (5, 294864, 294866),
        (4, 289526, 289527), (4, 344064, 344064), (5, 294868, 294870), (4, 289528, 289529), (4, 344064, 344064),
        (5, 294872, 294874), (4, 289530, 289531), (4, 344064, 344064), (5, 294876, 294878), (4, 289532, 289533),
        (4, 344064, 344064), (5, 294880, 294882), (4, 289534, 289535), (4, 344064, 344064), (5, 294884, 294886),
        (4, 289536, 289537), (4, 344064, 344064), (5, 294888, 294890), (4, 289538, 289539), (4, 344064, 344064),
        (5, 294892, 294894), (4, 289540, 289541), (4, 344064, 344064), (5, 294896, 294898), (4, 289542, 289543),
        (4, 344064, 344064), (5, 294900, 294902), (4, 289544, 289545), (4, 344064, 344064), (5, 294904, 294906),
        (4, 289546, 289547), (4, 344064, 344064), (5, 294908, 294910), (4, 289548, 289549), (4, 344064, 344064),
        (5, 286720, 286722), (4, 289550, 289551), (4, 344064, 344064), (5, 286724, 286726), (4, 289552, 289553),
        (4, 344064, 344064), (5, 286728, 286730), (4, 289554, 289555), (4, 344064, 344064), (5, 286732, 286734),
        (4, 289556, 289557), (4, 344064, 344064), (5, 286736, 286738), (4, 289558, 289559), (4, 344064, 344064),
        (5, 286740, 286742), (4, 289560, 289561), (4, 344064, 344064), (5, 286744, 286746), (4, 289562, 289563),
        (4, 344064, 344064), (5, 286748, 286750), (4, 289564, 289565), (4, 344064, 344064), (5, 286752, 286754),
        (4, 289566, 289567), (4, 344064, 344064), (5, 286756, 286758), (4, 289568, 289569), (4, 344064, 344064),
        (5, 286760, 286762), (4, 289570, 289571), (4, 344064, 344064), (5, 286764, 286766), (4, 289572, 289573),
        (4, 344064, 344064), (5, 286768, 286770), (4, 289574, 289575), (4, 344064, 344064), (5, 286772, 286774),
        (4, 289576, 289577), (4, 344064, 344064), (5, 286776, 286778), (4, 289578, 289579), (4, 344064, 344064),
        (5, 286780, 286782), (4, 289580, 289581), (4, 344064, 344064), (5, 286784, 286786), (4, 289582, 289583),
        (4, 344064, 344064), (5, 286788, 286790), (4, 289584, 289585), (4, 344064, 344064), (5, 286792, 286794),
        (4, 289586, 289587), (4, 344064, 344064), (5, 286796, 286798), (4, 289588, 289589), (4, 344064, 344064),
        (5, 286800, 286802), (4, 289590, 289591), (4, 344064, 344064), (5, 286804, 286806), (4, 289592, 289593),
        (4, 344064, 344064), (5, 286808, 286810), (4, 289594, 289595), (4, 344064, 344064), (5, 286812, 286814),
        (4, 289596, 289597), (4, 344064, 344064), (5, 286816, 286818), (4, 289598, 289599), (4, 344064, 344064),
        (5, 286820, 286822), (4, 289600, 289601), (4, 344064, 344064), (5, 286824, 286826), (4, 289602, 289603),
        (4, 344064, 344064), (5, 286828, 286830), (4, 289604, 289605), (4, 344064, 344064), (5, 286832, 286834),
        (4, 289606, 289607), (4, 344064, 344064), (5, 286836, 286838), (4, 289608, 289609), (4, 344064, 344064),
        (5, 286840, 286842), (4, 289610, 289611), (4, 344064, 344064), (5, 286844, 286846), (4, 289612, 289613),
        (4, 344064, 344064), (5, 286848, 286850), (4, 289614, 289615), (4, 344064, 344064), (5, 286852, 286854),
        (4, 289616, 289617), (4, 344064, 344064), (5, 286856, 286858), (4, 289618, 289619), (4, 344064, 344064),
        (5, 286860, 286862), (4, 289620, 289621), (4, 344064, 344064), (5, 286864, 286866), (4, 289622, 289623),
        (4, 344064, 344064), (5, 286868, 286870), (4, 289624, 289625), (4, 344064, 344064), (5, 286872, 286874),
        (4, 289626, 289627), (4, 344064, 344064), (5, 286876, 286878), (4, 289628, 289629), (4, 344064, 344064),
        (5, 286880, 286882), (4, 289630, 289631), (4, 344064, 344064), (5, 286884, 286886), (4, 289632, 289633),
        (4, 344064, 344064), (5, 286888, 286890), (4, 289634, 289635), (4, 344064, 344064), (5, 286892, 286894),
        (4, 289636, 289637), (4, 344064, 344064), (5, 286896, 286898), (4, 289638, 289639), (4, 344064, 344064),
        (5, 286900, 286902), (4, 289640, 289641), (4, 344064, 344064), (5, 286904, 286906), (4, 289642, 289643),
        (4, 344064, 344064), (5, 286908, 286910), (4, 289644, 289645), (4, 344064, 344064), (5, 286912, 286914),
        (4, 289646, 289647), (4, 344064, 344064), (5, 286916, 286918), (4, 289648, 289649), (4, 344064, 344064),
        (5, 286920, 286922), (4, 289650, 289651), (4, 344064, 344064), (5, 286924, 286926), (4, 289652, 289653),
        (4, 344064, 344064), (5, 286928, 286930), (4, 289654, 289655), (4, 344064, 344064), (5, 286932, 286934),
        (4, 289656, 289657), (4, 344064, 344064), (5, 286936, 286938), (4, 289658, 289659), (4, 344064, 344064),
        (5, 286940, 286942), (4, 289660, 289661), (4, 344064, 344064), (5, 286944, 286946), (4, 289662, 289663),
        (4, 344064, 344064), (5, 286948, 286950), (4, 289664, 289665), (4, 344064, 344064), (5, 286952, 286954),
        (4, 289666, 289667), (4, 344064, 344064), (5, 286956, 286958), (4, 289668, 289669), (4, 344064, 344064),
        (5, 286960, 286962), (4, 289670, 289671), (4, 344064, 344064), (5, 286964, 286966), (4, 289672, 289673),
        (4, 344064, 344064), (5, 286968, 286970), (4, 289674, 289675), (4, 344064, 344064), (5, 286972, 286974),
        (4, 289676, 289677), (4, 344064, 344064), (5, 286976, 286978), (4, 289678, 289679), (4, 344064, 344064),
        (5, 286980, 286982), (4, 289680, 289681), (4, 344064, 344064), (5, 286984, 286986), (4, 289682, 289683),
        (4, 344064, 344064), (5, 286988, 286990), (4, 289684, 289685), (4, 344064, 344064), (5, 286992, 286994),
        (4, 289686, 289687), (4, 344064, 344064), (5, 286996, 286998), (4, 289688, 289689), (4, 344064, 344064),
        (5, 287000, 287002), (4, 289690, 289691), (4, 344064, 344064), (5, 287004, 287006), (4, 289692, 289693),
        (4, 344064, 344064), (5, 287008, 287010), (4, 289694, 289695), (4, 344064, 344064), (5, 287012, 287014),
        (4, 289696, 289697), (4, 344064, 344064), (5, 287016, 287018), (4, 289698, 289699), (4, 344064, 344064),
        (5, 287020, 287022), (4, 289700, 289701), (4, 344064, 344064), (5, 287024, 287026), (4, 289702, 289703),
        (4, 344064, 344064), (5, 287028, 287030), (4, 289704, 289705), (4, 344064, 344064), (5, 287032, 287034),
        (4, 289706, 289707), (4, 344064, 344064), (5, 287036, 287038), (4, 289708, 289709), (4, 344064, 344064),
        (5, 287040, 287042), (4, 289710, 289711), (4, 344064, 344064), (5, 287044, 287046), (4, 289712, 289713),
        (4, 344064, 344064), (5, 287048, 287050), (4, 289714, 289715), (4, 344064, 344064), (5, 287052, 287054),
        (4, 289716, 289717), (4, 344064, 344064), (5, 287056, 287058), (4, 289718, 289719), (4, 344064, 344064),
        (5, 287060, 287062), (4, 289720, 289721), (4, 344064, 344064), (5, 287064, 287066), (4, 289722, 289723),
        (4, 344064, 344064), (5, 287068, 287070), (4, 289724, 289725), (4, 344064, 344064), (5, 287072, 287074),
        (4, 289726, 289727), (4, 344064, 344064), (5, 287076, 287078), (4, 289728, 289729), (4, 344064, 344064),
        (5, 287080, 287082), (4, 289730, 289731), (4, 344064, 344064), (5, 287084, 287086), (4, 289732, 289733),
        (4, 344064, 344064), (5, 287088, 287090), (4, 289734, 289735), (4, 344064, 344064), (5, 287092, 287094),
        (4, 289736, 289737), (4, 344064, 344064), (5, 287096, 287098), (4, 289738, 289739), (4, 344064, 344064),
        (5, 287100, 287102), (4, 289740, 289741), (4, 344064, 344064), (5, 287104, 287106), (4, 289742, 289743),
        (4, 344064, 344064), (6, 325708, 321612), (4, 289744, 289745), (4, 344064, 344064), (5, 344064, 344064),
        (8, 344064, 344064), (9, 344064, 344064), (11, 344064, 344064), (12, 344064, 344064), (8, 304448, 304464),
        (5, 287108, 287110), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304480, 304496),
        (5, 287112, 287114), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304512, 304528),
        (5, 287116, 287118), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304544, 304560),
        (5, 287120, 287122), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304576, 304592),
        (5, 287124, 287126), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304608, 304624),
        (5, 287128, 287130), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304640, 304656),
        (5, 287132, 287134), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304672, 304688),
        (5, 287136, 287138), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304704, 304720),
        (5, 287140, 287142), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304736, 304752),
        (5, 287144, 287146), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304768, 304784),
        (5, 287148, 287150), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304800, 304816),
        (5, 287152, 287154), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304832, 304848),
        (5, 287156, 287158), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304864, 304880),
        (5, 287160, 287162), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304896, 304912),
        (5, 287164, 287166), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304928, 304944),
        (5, 287168, 287170), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304960, 304976),
        (5, 287172, 287174), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 304992, 305008),
        (5, 287176, 287178), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305024, 305040),
        (5, 287180, 287182), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305056, 305072),
        (5, 287184, 287186), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305088, 305104),
        (5, 287188, 287190), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305120, 305136),
        (5, 287192, 287194), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305152, 305168),
        (5, 287196, 287198), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305184, 305200),
        (5, 287200, 287202), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305216, 305232),
        (5, 287204, 287206), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305248, 305264),
        (5, 287208, 287210), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305280, 305296),
        (5, 287212, 287214), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305312, 305328),
        (5, 287216, 287218), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305344, 305360),
        (5, 287220, 287222), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305376, 305392),
        (5, 287224, 287226), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305408, 305424),
        (5, 287228, 287230), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305440, 305456),
        (5, 287232, 287234), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305472, 305488),
        (5, 287236, 287238), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305504, 305520),
        (5, 287240, 287242), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305536, 305552),
        (5, 287244, 287246), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305568, 305584),
        (5, 287248, 287250), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305600, 305616),
        (5, 287252, 287254), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305632, 305648),
        (5, 287256, 287258), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305664, 305680),
        (5, 287260, 287262), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305696, 305712),
        (5, 287264, 287266), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305728, 305744),
        (5, 287268, 287270), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305760, 305776),
        (5, 287272, 287274), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305792, 305808),
        (5, 287276, 287278), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305824, 305840),
        (5, 287280, 287282), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305856, 305872),
        (5, 287284, 287286), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305888, 305904),
        (5, 287288, 287290), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305920, 305936),
        (5, 287292, 287294), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305952, 305968),
        (5, 287296, 287298), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 305984, 306000),
        (5, 287300, 287302), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306016, 306032),
        (5, 287304, 287306), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306048, 306064),
        (5, 287308, 287310), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306080, 306096),
        (5, 287312, 287314), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306112, 306128),
        (5, 287316, 287318), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306144, 306160),
        (5, 287320, 287322), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306176, 306192),
        (5, 287324, 287326), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306208, 306224),
        (5, 287328, 287330), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306240, 306256),
        (5, 287332, 287334), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306272, 306288),
        (5, 287336, 287338), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306304, 306320),
        (5, 287340, 287342), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306336, 306352),
        (5, 287344, 287346), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306368, 306384),
        (5, 287348, 287350), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306400, 306416),
        (5, 287352, 287354), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306432, 306448),
        (5, 287356, 287358), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306464, 306480),
        (5, 287360, 287362), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306496, 306512),
        (5, 287364, 287366), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306528, 306544),
        (5, 287368, 287370), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306560, 306576),
        (5, 287372, 287374), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306592, 306608),
        (5, 287376, 287378), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306624, 306640),
        (5, 287380, 287382), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306656, 306672),
        (5, 287384, 287386), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306688, 306704),
        (5, 287388, 287390), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306720, 306736),
        (5, 287392, 287394), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306752, 306768),
        (5, 287396, 287398), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306784, 306800),
        (5, 287400, 287402), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306816, 306832),
        (5, 287404, 287406), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306848, 306864),
        (5, 287408, 287410), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306880, 306896),
        (5, 287412, 287414), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306912, 306928),
        (5, 287416, 287418), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306944, 306960),
        (5, 287420, 287422), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 306976, 306992),
        (5, 287424, 287426), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307008, 307024),
        (5, 287428, 287430), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307040, 307056),
        (5, 287432, 287434), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307072, 307088),
        (5, 287436, 287438), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307104, 307120),
        (5, 287440, 287442), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307136, 307152),
        (5, 287444, 287446), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 307168, 307184),
        (5, 287448, 287450), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299008, 299024),
        (5, 287452, 287454), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299040, 299056),
        (5, 287456, 287458), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299072, 299088),
        (5, 287460, 287462), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299104, 299120),
        (5, 287464, 287466), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299136, 299152),
        (5, 287468, 287470), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299168, 299184),
        (5, 287472, 287474), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299200, 299216),
        (5, 287476, 287478), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299232, 299248),
        (5, 287480, 287482), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299264, 299280),
        (5, 287484, 287486), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299296, 299312),
        (5, 287488, 287490), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299328, 299344),
        (5, 287492, 287494), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299360, 299376),
        (5, 287496, 287498), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299392, 299408),
        (5, 287500, 287502), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299424, 299440),
        (5, 287504, 287506), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299456, 299472),
        (5, 287508, 287510), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299488, 299504),
        (5, 287512, 287514), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299520, 299536),
        (5, 287516, 287518), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299552, 299568),
        (5, 287520, 287522), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299584, 299600),
        (5, 287524, 287526), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299616, 299632),
        (5, 287528, 287530), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299648, 299664),
        (5, 287532, 287534), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299680, 299696),
        (5, 287536, 287538), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299712, 299728),
        (5, 287540, 287542), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299744, 299760),
        (5, 287544, 287546), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299776, 299792),
        (5, 287548, 287550), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299808, 299824),
        (5, 287552, 287554), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299840, 299856),
        (5, 287556, 287558), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 299872, 299888),
        (5, 287560, 287562), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (10, 344064, 344064),
        (11, 344064, 344064), (12, 325888, 321792), (10, 313984, 314048), (10, 344064, 344064), (11, 344064, 344064),
        (7, 302624, 302632), (7, 344064, 344064), (7, 302640, 302648), (7, 344064, 344064), (7, 302656, 302664),
        (7, 344064, 344064), (7, 302672, 302680), (7, 344064, 344064), (7, 302688, 302696), (7, 344064, 344064),
        (7, 302704, 302712), (7, 344064, 344064), (7, 302720, 302728), (7, 344064, 344064), (7, 302736, 302744),
        (7, 344064, 344064), (7, 302752, 302760), (7, 344064, 344064), (7, 302768, 302776), (7, 344064, 344064),
        (7, 302784, 302792), (7, 344064, 344064), (7, 302800, 302808), (7, 344064, 344064), (7, 302816, 302824),
        (7, 344064, 344064), (7, 302832, 302840), (7, 344064, 344064), (7, 302848, 302856), (7, 344064, 344064),
        (7, 302864, 302872), (7, 344064, 344064), (7, 302880, 302888), (7, 344064, 344064), (7, 302896, 302904),
        (7, 344064, 344064), (7, 302912, 302920), (7, 344064, 344064), (7, 302928, 302936), (7, 344064, 344064),
        (10, 344064, 344064), (11, 344064, 344064), (12, 344064, 344064), (5, 287564, 287566), (4, 289746, 289747),
        (4, 344064, 344064), (5, 287568, 287570), (4, 289748, 289749), (4, 344064, 344064), (5, 287572, 287574),
        (4, 289750, 289751), (4, 344064, 344064), (5, 287576, 287578), (4, 289752, 289753), (4, 344064, 344064),
        (5, 287580, 287582), (4, 289754, 289755), (4, 344064, 344064), (5, 287584, 287586), (4, 289756, 289757),
        (4, 344064, 344064), (5, 287588, 287590), (4, 289758, 289759), (4, 344064, 344064), (5, 287592, 287594),
        (4, 289760, 289761), (4, 344064, 344064), (5, 287596, 287598), (4, 289762, 289763), (4, 344064, 344064),
        (5, 287600, 287602), (4, 289764, 289765), (4, 344064, 344064), (5, 287604, 287606), (4, 289766, 289767),
        (4, 344064, 344064), (5, 287608, 287610), (4, 289768, 289769), (4, 344064, 344064), (5, 287612, 287614),
        (4, 289770, 289771), (4, 344064, 344064), (5, 287616, 287618), (4, 289772, 289773), (4, 344064, 344064),
        (5, 287620, 287622), (4, 289774, 289775), (4, 344064, 344064), (5, 287624, 287626), (4, 289776, 289777),
        (4, 344064, 344064), (5, 287628, 287630), (4, 289778, 289779), (4, 344064, 344064), (5, 287632, 287634),
        (4, 289780, 289781), (4, 344064, 344064), (5, 287636, 287638), (4, 289782, 289783), (4, 344064, 344064),
        (5, 287640, 287642), (4, 289784, 289785), (4, 344064, 344064), (5, 287644, 287646), (4, 289786, 289787),
        (4, 344064, 344064), (5, 287648, 287650), (4, 289788, 289789), (4, 344064, 344064), (5, 287652, 287654),
        (4, 289790, 289791), (4, 344064, 344064), (5, 287656, 287658), (4, 289792, 289793), (4, 344064, 344064),
        (5, 287660, 287662), (4, 289794, 289795), (4, 344064, 344064), (5, 287664, 287666), (4, 289796, 289797),
        (4, 344064, 344064), (5, 287668, 287670), (4, 289798, 289799), (4, 344064, 344064), (5, 287672, 287674),
        (4, 289800, 289801), (4, 344064, 344064), (5, 287676, 287678), (4, 289802, 289803), (4, 344064, 344064),
        (5, 287680, 287682), (4, 289804, 289805), (4, 344064, 344064), (5, 287684, 287686), (4, 289806, 289807),
        (4, 344064, 344064), (5, 287688, 287690), (4, 289808, 289809), (4, 344064, 344064), (5, 287692, 287694),
        (4, 289810, 289811), (4, 344064, 344064), (5, 287696, 287698), (4, 289812, 289813), (4, 344064, 344064),
        (5, 287700, 287702), (4, 289814, 289815), (4, 344064, 344064), (5, 287704, 287706), (4, 289816, 289817),
        (4, 344064, 344064), (5, 287708, 287710), (4, 289818, 289819), (4, 344064, 344064), (5, 287712, 287714),
        (4, 289820, 289821), (4, 344064, 344064), (5, 287716, 287718), (4, 289822, 289823), (4, 344064, 344064),
        (5, 287720, 287722), (4, 289824, 289825), (4, 344064, 344064), (5, 287724, 287726), (4, 289826, 289827),
        (4, 344064, 344064), (5, 287728, 287730), (4, 289828, 289829), (4, 344064, 344064), (5, 287732, 287734),
        (4, 289830, 289831), (4, 344064, 344064), (5, 287736, 287738), (4, 289832, 289833), (4, 344064, 344064),
        (5, 287740, 287742), (4, 289834, 289835), (4, 344064, 344064), (5, 287744, 287746), (4, 289836, 289837),
        (4, 344064, 344064), (5, 287748, 287750), (4, 289838, 289839), (4, 344064, 344064), (5, 287752, 287754),
        (4, 289840, 289841), (4, 344064, 344064), (5, 287756, 287758), (4, 289842, 289843), (4, 344064, 344064),
        (5, 287760, 287762), (4, 289844, 289845), (4, 344064, 344064), (5, 287764, 287766), (4, 289846, 289847),
        (4, 344064, 344064), (5, 287768, 287770), (4, 289848, 289849), (4, 344064, 344064), (5, 287772, 287774),
        (4, 289850, 289851), (4, 344064, 344064), (5, 287776, 287778), (4, 289852, 289853), (4, 344064, 344064),
        (5, 287780, 287782), (4, 289854, 289855), (4, 344064, 344064), (5, 287784, 287786), (4, 289856, 289857),
        (4, 344064, 344064), (5, 287788, 287790), (4, 289858, 289859), (4, 344064, 344064), (5, 287792, 287794),
        (4, 289860, 289861), (4, 344064, 344064), (5, 287796, 287798), (4, 289862, 289863), (4, 344064, 344064),
        (5, 287800, 287802), (4, 289864, 289865), (4, 344064, 344064), (5, 287804, 287806), (4, 289866, 289867),
        (4, 344064, 344064), (5, 287808, 287810), (4, 289868, 289869), (4, 344064, 344064), (5, 287812, 287814),
        (4, 289870, 289871), (4, 344064, 344064), (5, 287816, 287818), (4, 289872, 289873), (4, 344064, 344064),
        (5, 287820, 287822), (4, 289874, 289875), (4, 344064, 344064), (5, 287824, 287826), (4, 289876, 289877),
        (4, 344064, 344064), (5, 287828, 287830), (4, 289878, 289879), (4, 344064, 344064), (5, 287832, 287834),
        (4, 289880, 289881), (4, 344064, 344064), (5, 287836, 287838), (4, 289882, 289883), (4, 344064, 344064),
        (5, 287840, 287842), (4, 289884, 289885), (4, 344064, 344064), (5, 287844, 287846), (4, 289886, 289887),
        (4, 344064, 344064), (5, 287848, 287850), (4, 289888, 289889), (4, 344064, 344064), (5, 287852, 287854),
        (4, 289890, 289891), (4, 344064, 344064), (5, 287856, 287858), (4, 289892, 289893), (4, 344064, 344064),
        (5, 287860, 287862), (4, 289894, 289895), (4, 344064, 344064), (5, 287864, 287866), (4, 289896, 289897),
        (4, 344064, 344064), (5, 287868, 287870), (4, 289898, 289899), (4, 344064, 344064), (5, 287872, 287874),
        (4, 289900, 289901), (4, 344064, 344064), (6, 291840, 291844), (6, 344064, 344064), (10, 344064, 344064),
        (11, 344064, 344064), (7, 302944, 302952), (5, 287876, 287878), (4, 289902, 289903), (4, 344064, 344064),
        (6, 344064, 344064), (7, 302960, 302968), (5, 287880, 287882), (4, 289904, 289905), (4, 344064, 344064),
        (6, 344064, 344064), (7, 302976, 302984), (5, 287884, 287886), (4, 289906, 289907), (4, 344064, 344064),
        (6, 344064, 344064), (7, 302992, 303000), (5, 287888, 287890), (4, 289908, 289909), (4, 344064, 344064),
        (6, 344064, 344064), (7, 303008, 303016), (5, 287892, 287894), (4, 289910, 289911), (4, 344064, 344064),
        (6, 344064, 344064), (7, 303024, 303032), (5, 287896, 287898), (4, 289912, 289913), (4, 344064, 344064),
        (6, 344064, 344064), (7, 303040, 303048), (5, 287900, 287902), (4, 289914, 289915), (4, 344064, 344064),
        (6, 344064, 344064), (7, 303056, 303064), (5, 287904, 287906), (4, 289916, 289917), (4, 344064, 344064),
        (6, 344064, 344064), (7, 303072, 303080), (5, 287908, 287910), (4, 289918, 289919), (4, 344064, 344064),
        (6, 344064, 344064), (7, 303088, 303096), (5, 287912, 287914), (4, 289920, 289921), (4, 344064, 344064),
        (6, 344064, 344064), (7, 294912, 294920), (5, 287916, 287918), (4, 289922, 289923), (4, 344064, 344064),
        (6, 344064, 344064), (7, 294928, 294936), (5, 287920, 287922), (4, 289924, 289925), (4, 344064, 344064),
        (6, 344064, 344064), (7, 294944, 294952), (5, 287924, 287926), (4, 289926, 289927), (4, 344064, 344064),
        (6, 344064, 344064), (7, 294960, 294968), (5, 287928, 287930), (4, 289928, 289929), (4, 344064, 344064),
        (6, 344064, 344064), (7, 294976, 294984), (5, 287932, 287934), (4, 289930, 289931), (4, 344064, 344064),
        (6, 344064, 344064), (7, 294992, 295000), (5, 287936, 287938), (4, 289932, 289933), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295008, 295016), (5, 287940, 287942), (4, 289934, 289935), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295024, 295032), (5, 287944, 287946), (4, 289936, 289937), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295040, 295048), (5, 287948, 287950), (4, 289938, 289939), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295056, 295064), (5, 287952, 287954), (4, 289940, 289941), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295072, 295080), (5, 287956, 287958), (4, 289942, 289943), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295088, 295096), (5, 287960, 287962), (4, 289944, 289945), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295104, 295112), (5, 287964, 287966), (4, 289946, 289947), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295120, 295128), (5, 287968, 287970), (4, 289948, 289949), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295136, 295144), (5, 287972, 287974), (4, 289950, 289951), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295152, 295160), (5, 287976, 287978), (4, 289952, 289953), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295168, 295176), (5, 287980, 287982), (4, 289954, 289955), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295184, 295192), (5, 287984, 287986), (4, 289956, 289957), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295200, 295208), (5, 287988, 287990), (4, 289958, 289959), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295216, 295224), (5, 287992, 287994), (4, 289960, 289961), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295232, 295240), (5, 287996, 287998), (4, 289962, 289963), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295248, 295256), (5, 288000, 288002), (4, 289964, 289965), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295264, 295272), (5, 288004, 288006), (4, 289966, 289967), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295280, 295288), (5, 288008, 288010), (4, 289968, 289969), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295296, 295304), (5, 288012, 288014), (4, 289970, 289971), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295312, 295320), (5, 288016, 288018), (4, 289972, 289973), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295328, 295336), (5, 288020, 288022), (4, 289974, 289975), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295344, 295352), (5, 288024, 288026), (4, 289976, 289977), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295360, 295368), (5, 288028, 288030), (4, 289978, 289979), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295376, 295384), (5, 288032, 288034), (4, 289980, 289981), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295392, 295400), (5, 288036, 288038), (4, 289982, 289983), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295408, 295416), (5, 288040, 288042), (4, 289984, 289985), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295424, 295432), (5, 288044, 288046), (4, 289986, 289987), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295440, 295448), (5, 288048, 288050), (4, 289988, 289989), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295456, 295464), (5, 288052, 288054), (4, 289990, 289991), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295472, 295480), (5, 288056, 288058), (4, 289992, 289993), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295488, 295496), (5, 288060, 288062), (4, 289994, 289995), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295504, 295512), (5, 288064, 288066), (4, 289996, 289997), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295520, 295528), (5, 288068, 288070), (4, 289998, 289999), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295536, 295544), (5, 288072, 288074), (4, 290000, 290001), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295552, 295560), (5, 288076, 288078), (4, 290002, 290003), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295568, 295576), (5, 288080, 288082), (4, 290004, 290005), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295584, 295592), (5, 288084, 288086), (4, 290006, 290007), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295600, 295608), (5, 288088, 288090), (4, 290008, 290009), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295616, 295624), (5, 288092, 288094), (4, 290010, 290011), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295632, 295640), (5, 288096, 288098), (4, 290012, 290013), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295648, 295656), (5, 288100, 288102), (4, 290014, 290015), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295664, 295672), (5, 288104, 288106), (4, 290016, 290017), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295680, 295688), (5, 288108, 288110), (4, 290018, 290019), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295696, 295704), (5, 288112, 288114), (4, 290020, 290021), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295712, 295720), (5, 288116, 288118), (4, 290022, 290023), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295728, 295736), (5, 288120, 288122), (4, 290024, 290025), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295744, 295752), (5, 288124, 288126), (4, 290026, 290027), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295760, 295768), (5, 288128, 288130), (4, 290028, 290029), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295776, 295784), (5, 288132, 288134), (4, 290030, 290031), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295792, 295800), (5, 288136, 288138), (4, 290032, 290033), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295808, 295816), (5, 288140, 288142), (4, 290034, 290035), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295824, 295832), (5, 288144, 288146), (4, 290036, 290037), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295840, 295848), (5, 288148, 288150), (4, 290038, 290039), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295856, 295864), (5, 288152, 288154), (4, 290040, 290041), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295872, 295880), (5, 288156, 288158), (4, 290042, 290043), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295888, 295896), (5, 288160, 288162), (4, 290044, 290045), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295904, 295912), (5, 288164, 288166), (4, 290046, 290047), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295920, 295928), (5, 288168, 288170), (4, 290048, 290049), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295936, 295944), (5, 288172, 288174), (4, 290050, 290051), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295952, 295960), (5, 288176, 288178), (4, 290052, 290053), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295968, 295976), (5, 288180, 288182), (4, 290054, 290055), (4, 344064, 344064),
        (6, 344064, 344064), (7, 295984, 295992), (5, 288184, 288186), (4, 290056, 290057), (4, 344064, 344064),
        (6, 344064, 344064), (9, 344064, 344064), (11, 325760, 321664), (9, 325728, 321632), (9, 344064, 344064),
        (10, 344064, 344064), (7, 296000, 296008), (7, 344064, 344064), (7, 296016, 296024), (7, 344064, 344064),
        (7, 296032, 296040), (7, 344064, 344064), (7, 296048, 296056), (7, 344064, 344064), (7, 296064, 296072),
        (7, 344064, 344064), (7, 296080, 296088), (7, 344064, 344064), (7, 296096, 296104), (7, 344064, 344064),
        (7, 296112, 296120), (7, 344064, 344064), (7, 296128, 296136), (7, 344064, 344064), (7, 296144, 296152),
        (7, 344064, 344064), (9, 344064, 344064), (10, 344064, 344064), (10, 314112, 314176), (8, 299904, 299920),
        (5, 288188, 288190), (4, 290058, 290059), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (9, 344064, 344064), (11, 344064, 344064), (12, 266496, 250112), (10, 314240, 314304), (6, 291848, 291852),
        (5, 288192, 288194), (4, 290060, 290061), (4, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064),
        (8, 299936, 299952), (7, 296160, 296168), (6, 291856, 291860), (4, 290062, 290063), (4, 344064, 344064),
        (5, 344064, 344064), (6, 291864, 291868), (5, 288196, 288198), (5, 344064, 344064), (7, 344064, 344064),
        (8, 344064, 344064), (8, 299968, 299984), (7, 296176, 296184), (4, 290064, 290065), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 296192, 296200), (5, 288200, 288202), (5, 344064, 344064),
        (6, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064), (11, 235648, 330240), (7, 296208, 296216),
        (7, 344064, 344064), (7, 296224, 296232), (7, 344064, 344064), (7, 296240, 296248), (7, 344064, 344064),
        (7, 296256, 296264), (7, 344064, 344064), (7, 296272, 296280), (7, 344064, 344064), (7, 296288, 296296),
        (7, 344064, 344064), (7, 296304, 296312), (7, 344064, 344064), (7, 296320, 296328), (7, 344064, 344064),
        (10, 314368, 314432), (10, 344064, 344064), (11, 344064, 344064), (6, 291872, 291876), (5, 288204, 288206),
        (5, 344064, 344064), (6, 291880, 291884), (5, 288208, 288210), (5, 344064, 344064), (6, 291888, 291892),
        (5, 288212, 288214), (5, 344064, 344064), (6, 291896, 291900), (5, 288216, 288218), (5, 344064, 344064),
        (6, 291904, 291908), (5, 288220, 288222), (5, 344064, 344064), (6, 291912, 291916), (5, 288224, 288226),
        (5, 344064, 344064), (6, 291920, 291924), (5, 288228, 288230), (5, 344064, 344064), (6, 291928, 291932),
        (5, 288232, 288234), (5, 344064, 344064), (6, 291936, 291940), (5, 288236, 288238), (5, 344064, 344064),
        (6, 291944, 291948), (5, 288240, 288242), (5, 344064, 344064), (6, 291952, 291956), (5, 288244, 288246),
        (5, 344064, 344064), (6, 291960, 291964), (5, 288248, 288250), (5, 344064, 344064), (6, 291968, 291972),
        (5, 288252, 288254), (5, 344064, 344064), (6, 291976, 291980), (5, 288256, 288258), (5, 344064, 344064),
        (6, 291984, 291988), (5, 288260, 288262), (5, 344064, 344064), (6, 291992, 291996), (5, 288264, 288266),
        (5, 344064, 344064), (6, 292000, 292004), (5, 288268, 288270), (5, 344064, 344064), (6, 292008, 292012),
        (5, 288272, 288274), (5, 344064, 344064), (6, 292016, 292020), (5, 288276, 288278), (5, 344064, 344064),
        (6, 292024, 292028), (5, 288280, 288282), (5, 344064, 344064), (6, 292032, 292036), (5, 288284, 288286),
        (5, 344064, 344064), (6, 292040, 292044), (5, 288288, 288290), (5, 344064, 344064), (6, 292048, 292052),
        (5, 288292, 288294), (5, 344064, 344064), (6, 292056, 292060), (5, 288296, 288298), (5, 344064, 344064),
        (6, 292064, 292068), (5, 288300, 288302), (5, 344064, 344064), (6, 292072, 292076), (5, 288304, 288306),
        (5, 344064, 344064), (6, 292080, 292084), (5, 288308, 288310), (5, 344064, 344064), (6, 292088, 292092),
        (5, 288312, 288314), (5, 344064, 344064), (6, 292096, 292100), (5, 288316, 288318), (5, 344064, 344064),
        (6, 292104, 292108), (5, 288320, 288322), (5, 344064, 344064), (6, 292112, 292116), (5, 288324, 288326),
        (5, 344064, 344064), (7, 296336, 296344), (4, 290066, 290067), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064), (10, 344064, 344064),
        (11, 344064, 344064), (8, 300000, 300016), (7, 296352, 296360), (5, 288328, 288330), (4, 290068, 290069),
        (4, 344064, 344064), (6, 344064, 344064), (8, 300032, 300048), (7, 296368, 296376), (5, 288332, 288334),
        (4, 290070, 290071), (4, 344064, 344064), (6, 344064, 344064), (8, 300064, 300080), (7, 296384, 296392),
        (5, 288336, 288338), (4, 290072, 290073), (4, 344064, 344064), (6, 344064, 344064), (8, 300096, 300112),
        (7, 296400, 296408), (5, 288340, 288342), (4, 290074, 290075), (4, 344064, 344064), (6, 344064, 344064),
        (8, 300128, 300144), (7, 296416, 296424), (5, 288344, 288346), (4, 290076, 290077), (4, 344064, 344064),
        (6, 344064, 344064), (8, 300160, 300176), (7, 296432, 296440), (5, 288348, 288350), (4, 290078, 290079),
        (4, 344064, 344064), (6, 344064, 344064), (8, 300192, 300208), (7, 296448, 296456), (5, 288352, 288354),
        (4, 290080, 290081), (4, 344064, 344064), (6, 344064, 344064), (8, 300224, 300240), (7, 296464, 296472),
        (5, 288356, 288358), (4, 290082, 290083), (4, 344064, 344064), (6, 344064, 344064), (8, 300256, 300272),
        (7, 296480, 296488), (5, 288360, 288362), (4, 290084, 290085), (4, 344064, 344064), (6, 344064, 344064),
        (8, 300288, 300304), (7, 296496, 296504), (5, 288364, 288366), (4, 290086, 290087), (4, 344064, 344064),
        (6, 344064, 344064), (8, 300320, 300336), (7, 296512, 296520), (5, 288368, 288370), (4, 290088, 290089),
        (4, 344064, 344064), (6, 344064, 344064), (8, 300352, 300368), (7, 296528, 296536), (5, 288372, 288374),
        (4, 290090, 290091), (4, 344064, 344064), (6, 344064, 344064), (8, 300384, 300400), (7, 296544, 296552),
        (5, 288376, 288378), (4, 290092, 290093), (4, 344064, 344064), (6, 344064, 344064), (8, 300416, 300432),
        (7, 296560, 296568), (5, 288380, 288382), (4, 290094, 290095), (4, 344064, 344064), (6, 344064, 344064),
        (8, 300448, 300464), (7, 296576, 296584), (5, 288384, 288386), (4, 290096, 290097), (4, 344064, 344064),
        (6, 344064, 344064), (8, 300480, 300496), (7, 296592, 296600), (5, 288388, 288390), (4, 290098, 290099),
        (4, 344064, 344064), (6, 344064, 344064), (8, 300512, 300528), (7, 296608, 296616), (5, 288392, 288394),
        (4, 290100, 290101), (4, 344064, 344064), (6, 344064, 344064), (8, 300544, 300560), (7, 296624, 296632),
        (5, 288396, 288398), (4, 290102, 290103), (4, 344064, 344064), (6, 344064, 344064), (8, 300576, 300592),
        (7, 296640, 296648), (5, 288400, 288402), (4, 290104, 290105), (4, 344064, 344064), (6, 344064, 344064),
        (8, 300608, 300624), (7, 296656, 296664), (5, 288404, 288406), (4, 290106, 290107), (4, 344064, 344064),
        (6, 344064, 344064), (8, 300640, 300656), (7, 296672, 296680), (5, 288408, 288410), (4, 290108, 290109),
        (4, 344064, 344064), (6, 344064, 344064), (8, 300672, 300688), (7, 296688, 296696), (5, 288412, 288414),
        (4, 290110, 290111), (4, 344064, 344064), (6, 344064, 344064), (8, 300704, 300720), (7, 296704, 296712),
        (5, 288416, 288418), (4, 290112, 290113), (4, 344064, 344064), (6, 344064, 344064), (8, 300736, 300752),
        (7, 296720, 296728), (5, 288420, 288422), (4, 290114, 290115), (4, 344064, 344064), (6, 344064, 344064),
        (8, 300768, 300784), (7, 296736, 296744), (5, 288424, 288426), (4, 290116, 290117), (4, 344064, 344064),
        (6, 344064, 344064), (8, 300800, 300816), (7, 296752, 296760), (5, 288428, 288430), (4, 290118, 290119),
        (4, 344064, 344064), (6, 344064, 344064), (8, 300832, 300848), (7, 296768, 296776), (5, 288432, 288434),
        (4, 290120, 290121), (4, 344064, 344064), (6, 344064, 344064), (8, 300864, 300880), (7, 296784, 296792),
        (5, 288436, 288438), (4, 290122, 290123), (4, 344064, 344064), (6, 344064, 344064), (8, 300896, 300912),
        (7, 296800, 296808), (5, 288440, 288442), (4, 290124, 290125), (4, 344064, 344064), (6, 344064, 344064),
        (8, 300928, 300944), (7, 296816, 296824), (5, 288444, 288446), (4, 290126, 290127), (4, 344064, 344064),
        (6, 344064, 344064), (8, 300960, 300976), (7, 296832, 296840), (5, 288448, 288450), (4, 290128, 290129),
        (4, 344064, 344064), (6, 344064, 344064), (9, 310272, 310304), (7, 296848, 296856), (7, 344064, 344064),
        (8, 344064, 344064), (9, 344064, 344064), (10, 344064, 344064), (7, 296864, 296872), (4, 290130, 290131),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 296880, 296888), (4, 290132, 290133),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 296896, 296904), (4, 290134, 290135),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 296912, 296920), (4, 290136, 290137),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 296928, 296936), (4, 290138, 290139),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 296944, 296952), (4, 290140, 290141),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 296960, 296968), (4, 290142, 290143),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 296976, 296984), (4, 290144, 290145),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (12, 344064, 344064), (7, 296992, 297000),
        (6, 292120, 292124), (4, 290146, 290147), (4, 344064, 344064), (5, 344064, 344064), (7, 297008, 297016),
        (6, 292128, 292132), (4, 290148, 290149), (4, 344064, 344064), (5, 344064, 344064), (7, 297024, 297032),
        (6, 292136, 292140), (4, 290150, 290151), (4, 344064, 344064), (5, 344064, 344064), (7, 297040, 297048),
        (6, 292144, 292148), (4, 290152, 290153), (4, 344064, 344064), (5, 344064, 344064), (7, 297056, 297064),
        (6, 292152, 292156), (4, 290154, 290155), (4, 344064, 344064), (5, 344064, 344064), (7, 297072, 297080),
        (6, 292160, 292164), (4, 290156, 290157), (4, 344064, 344064), (5, 344064, 344064), (7, 297088, 297096),
        (6, 292168, 292172), (4, 290158, 290159), (4, 344064, 344064), (5, 344064, 344064), (7, 297104, 297112),
        (6, 292176, 292180), (4, 290160, 290161), (4, 344064, 344064), (5, 344064, 344064), (7, 297120, 297128),
        (6, 292184, 292188), (4, 290162, 290163), (4, 344064, 344064), (5, 344064, 344064), (7, 297136, 297144),
        (6, 292192, 292196), (4, 290164, 290165), (4, 344064, 344064), (5, 344064, 344064), (7, 297152, 297160),
        (6, 292200, 292204), (4, 290166, 290167), (4, 344064, 344064), (5, 344064, 344064), (7, 297168, 297176),
        (6, 292208, 292212), (4, 290168, 290169), (4, 344064, 344064), (5, 344064, 344064), (7, 297184, 297192),
        (6, 292216, 292220), (4, 290170, 290171), (4, 344064, 344064), (5, 344064, 344064), (7, 297200, 297208),
        (6, 292224, 292228), (4, 290172, 290173), (4, 344064, 344064), (5, 344064, 344064), (7, 297216, 297224),
        (6, 292232, 292236), (4, 290174, 290175), (4, 344064, 344064), (5, 344064, 344064), (7, 297232, 297240),
        (6, 292240, 292244), (4, 290176, 290177), (4, 344064, 344064), (5, 344064, 344064), (7, 297248, 297256),
        (6, 292248, 292252), (4, 290178, 290179), (4, 344064, 344064), (5, 344064, 344064), (7, 297264, 297272),
        (6, 292256, 292260), (4, 290180, 290181), (4, 344064, 344064), (5, 344064, 344064), (7, 297280, 297288),
        (6, 292264, 292268), (4, 290182, 290183), (4, 344064, 344064), (5, 344064, 344064), (7, 297296, 297304),
        (6, 292272, 292276), (4, 290184, 290185), (4, 344064, 344064), (5, 344064, 344064), (7, 297312, 297320),
        (6, 292280, 292284), (4, 290186, 290187), (4, 344064, 344064), (5, 344064, 344064), (7, 297328, 297336),
        (6, 292288, 292292), (4, 290188, 290189), (4, 344064, 344064), (5, 344064, 344064), (7, 297344, 297352),
        (6, 292296, 292300), (4, 290190, 290191), (4, 344064, 344064), (5, 344064, 344064), (7, 297360, 297368),
        (6, 292304, 292308), (4, 290192, 290193), (4, 344064, 344064), (5, 344064, 344064), (7, 297376, 297384),
        (6, 292312, 292316), (4, 290194, 290195), (4, 344064, 344064), (5, 344064, 344064), (7, 297392, 297400),
        (6, 292320, 292324), (4, 290196, 290197), (4, 344064, 344064), (5, 344064, 344064), (7, 297408, 297416),
        (6, 292328, 292332), (4, 290198, 290199), (4, 344064, 344064), (5, 344064, 344064), (7, 297424, 297432),
        (6, 292336, 292340), (4, 290200, 290201), (4, 344064, 344064), (5, 344064, 344064), (7, 297440, 297448),
        (6, 292344, 292348), (4, 290202, 290203), (4, 344064, 344064), (5, 344064, 344064), (7, 297456, 297464),
        (6, 292352, 292356), (4, 290204, 290205), (4, 344064, 344064), (5, 344064, 344064), (7, 297472, 297480),
        (6, 292360, 292364), (4, 290206, 290207), (4, 344064, 344064), (5, 344064, 344064), (7, 297488, 297496),
        (6, 292368, 292372), (4, 290208, 290209), (4, 344064, 344064), (5, 344064, 344064), (7, 297504, 297512),
        (6, 292376, 292380), (4, 290210, 290211), (4, 344064, 344064), (5, 344064, 344064), (7, 297520, 297528),
        (6, 292384, 292388), (4, 290212, 290213), (4, 344064, 344064), (5, 344064, 344064), (7, 297536, 297544),
        (6, 292392, 292396), (4, 290214, 290215), (4, 344064, 344064), (5, 344064, 344064), (7, 297552, 297560),
        (6, 292400, 292404), (4, 290216, 290217), (4, 344064, 344064), (5, 344064, 344064), (7, 297568, 297576),
        (6, 292408, 292412), (4, 290218, 290219), (4, 344064, 344064), (5, 344064, 344064), (7, 297584, 297592),
        (6, 292416, 292420), (4, 290220, 290221), (4, 344064, 344064), (5, 344064, 344064), (7, 297600, 297608),
        (6, 292424, 292428), (4, 290222, 290223), (4, 344064, 344064), (5, 344064, 344064), (7, 297616, 297624),
        (6, 292432, 292436), (4, 290224, 290225), (4, 344064, 344064), (5, 344064, 344064), (7, 297632, 297640),
        (6, 292440, 292444), (4, 290226, 290227), (4, 344064, 344064), (5, 344064, 344064), (7, 297648, 297656),
        (6, 292448, 292452), (4, 290228, 290229), (4, 344064, 344064), (5, 344064, 344064), (7, 297664, 297672),
        (6, 292456, 292460), (4, 290230, 290231), (4, 344064, 344064), (5, 344064, 344064), (7, 297680, 297688),
        (6, 292464, 292468), (4, 290232, 290233), (4, 344064, 344064), (5, 344064, 344064), (7, 297696, 297704),
        (6, 292472, 292476), (4, 290234, 290235), (4, 344064, 344064), (5, 344064, 344064), (7, 297712, 297720),
        (6, 292480, 292484), (4, 290236, 290237), (4, 344064, 344064), (5, 344064, 344064), (7, 297728, 297736),
        (6, 292488, 292492), (4, 290238, 290239), (4, 344064, 344064), (5, 344064, 344064), (7, 297744, 297752),
        (6, 292496, 292500), (4, 290240, 290241), (4, 344064, 344064), (5, 344064, 344064), (7, 297760, 297768),
        (6, 292504, 292508), (4, 290242, 290243), (4, 344064, 344064), (5, 344064, 344064), (7, 297776, 297784),
        (6, 292512, 292516), (4, 290244, 290245), (4, 344064, 344064), (5, 344064, 344064), (7, 297792, 297800),
        (6, 292520, 292524), (4, 290246, 290247), (4, 344064, 344064), (5, 344064, 344064), (7, 297808, 297816),
        (6, 292528, 292532), (4, 290248, 290249), (4, 344064, 344064), (5, 344064, 344064), (7, 297824, 297832),
        (6, 292536, 292540), (4, 290250, 290251), (4, 344064, 344064), (5, 344064, 344064), (7, 297840, 297848),
        (6, 292544, 292548), (4, 290252, 290253), (4, 344064, 344064), (5, 344064, 344064), (7, 297856, 297864),
        (6, 292552, 292556), (4, 290254, 290255), (4, 344064, 344064), (5, 344064, 344064), (7, 297872, 297880),
        (6, 292560, 292564), (4, 290256, 290257), (4, 344064, 344064), (5, 344064, 344064), (7, 297888, 297896),
        (6, 292568, 292572), (4, 290258, 290259), (4, 344064, 344064), (5, 344064, 344064), (7, 297904, 297912),
        (6, 292576, 292580), (4, 290260, 290261), (4, 344064, 344064), (5, 344064, 344064), (7, 297920, 297928),
        (6, 292584, 292588), (4, 290262, 290263), (4, 344064, 344064), (5, 344064, 344064), (7, 297936, 297944),
        (6, 292592, 292596), (4, 290264, 290265), (4, 344064, 344064), (5, 344064, 344064), (7, 297952, 297960),
        (6, 292600, 292604), (4, 290266, 290267), (4, 344064, 344064), (5, 344064, 344064), (7, 297968, 297976),
        (6, 292608, 292612), (4, 290268, 290269), (4, 344064, 344064), (5, 344064, 344064), (7, 297984, 297992),
        (6, 292616, 292620), (4, 290270, 290271), (4, 344064, 344064), (5, 344064, 344064), (7, 298000, 298008),
        (6, 292624, 292628), (4, 290272, 290273), (4, 344064, 344064), (5, 344064, 344064), (7, 298016, 298024),
        (5, 288452, 288454), (5, 344064, 344064), (6, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064),
        (10, 344064, 344064), (7, 298032, 298040), (5, 288456, 288458), (5, 344064, 344064), (6, 344064, 344064),
        (7, 298048, 298056), (5, 288460, 288462), (5, 344064, 344064), (6, 344064, 344064), (7, 298064, 298072),
        (5, 288464, 288466), (5, 344064, 344064), (6, 344064, 344064), (7, 298080, 298088), (5, 288468, 288470),
        (5, 344064, 344064), (6, 344064, 344064), (7, 298096, 298104), (5, 288472, 288474), (5, 344064, 344064),
        (6, 344064, 344064), (7, 298112, 298120), (5, 288476, 288478), (5, 344064, 344064), (6, 344064, 344064),
        (7, 298128, 298136), (5, 288480, 288482), (5, 344064, 344064), (6, 344064, 344064), (7, 298144, 298152),
        (5, 288484, 288486), (5, 344064, 344064), (6, 344064, 344064), (7, 298160, 298168), (5, 288488, 288490),
        (5, 344064, 344064), (6, 344064, 344064), (7, 298176, 298184), (5, 288492, 288494), (5, 344064, 344064),
        (6, 344064, 344064), (7, 298192, 298200), (5, 288496, 288498), (5, 344064, 344064), (6, 344064, 344064),
        (7, 298208, 298216), (5, 288500, 288502), (5, 344064, 344064), (6, 344064, 344064), (4, 290274, 290275),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064),
        (9, 344064, 344064), (7, 298224, 298232), (4, 290276, 290277), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 298240, 298248), (4, 290278, 290279), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 298256, 298264), (4, 290280, 290281), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 298272, 298280), (4, 290282, 290283), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 298288, 298296), (4, 290284, 290285), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 298304, 298312), (4, 290286, 290287), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 298320, 298328), (4, 290288, 290289), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 298336, 298344), (4, 290290, 290291), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 298352, 298360), (6, 292632, 292636), (4, 290292, 290293), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298368, 298376), (6, 292640, 292644), (4, 290294, 290295), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298384, 298392), (6, 292648, 292652), (4, 290296, 290297), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298400, 298408), (6, 292656, 292660), (4, 290298, 290299), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298416, 298424), (6, 292664, 292668), (4, 290300, 290301), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298432, 298440), (6, 292672, 292676), (4, 290302, 290303), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298448, 298456), (6, 292680, 292684), (4, 290304, 290305), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298464, 298472), (6, 292688, 292692), (4, 290306, 290307), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298480, 298488), (6, 292696, 292700), (4, 290308, 290309), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298496, 298504), (6, 292704, 292708), (4, 290310, 290311), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298512, 298520), (6, 292712, 292716), (4, 290312, 290313), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298528, 298536), (6, 292720, 292724), (4, 290314, 290315), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298544, 298552), (6, 292728, 292732), (4, 290316, 290317), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298560, 298568), (6, 292736, 292740), (4, 290318, 290319), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298576, 298584), (6, 292744, 292748), (4, 290320, 290321), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298592, 298600), (6, 292752, 292756), (4, 290322, 290323), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298608, 298616), (6, 292760, 292764), (4, 290324, 290325), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298624, 298632), (6, 292768, 292772), (4, 290326, 290327), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298640, 298648), (6, 292776, 292780), (4, 290328, 290329), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298656, 298664), (6, 292784, 292788), (4, 290330, 290331), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298672, 298680), (6, 292792, 292796), (4, 290332, 290333), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298688, 298696), (6, 292800, 292804), (4, 290334, 290335), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298704, 298712), (6, 292808, 292812), (4, 290336, 290337), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298720, 298728), (6, 292816, 292820), (4, 290338, 290339), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298736, 298744), (6, 292824, 292828), (4, 290340, 290341), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298752, 298760), (6, 292832, 292836), (4, 290342, 290343), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298768, 298776), (6, 292840, 292844), (4, 290344, 290345), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298784, 298792), (6, 292848, 292852), (4, 290346, 290347), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298800, 298808), (6, 292856, 292860), (4, 290348, 290349), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298816, 298824), (6, 292864, 292868), (4, 290350, 290351), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298832, 298840), (6, 292872, 292876), (4, 290352, 290353), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298848, 298856), (6, 292880, 292884), (4, 290354, 290355), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298864, 298872), (6, 292888, 292892), (4, 290356, 290357), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298880, 298888), (6, 292896, 292900), (4, 290358, 290359), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298896, 298904), (6, 292904, 292908), (4, 290360, 290361), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298912, 298920), (6, 292912, 292916), (4, 290362, 290363), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298928, 298936), (6, 292920, 292924), (4, 290364, 290365), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298944, 298952), (6, 292928, 292932), (4, 290366, 290367), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298960, 298968), (6, 292936, 292940), (4, 290368, 290369), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298976, 298984), (6, 292944, 292948), (4, 290370, 290371), (4, 344064, 344064),
        (5, 344064, 344064), (7, 298992, 299000), (6, 292952, 292956), (4, 290372, 290373), (4, 344064, 344064),
        (5, 344064, 344064), (7, 290816, 290824), (6, 292960, 292964), (4, 290374, 290375), (4, 344064, 344064),
        (5, 344064, 344064), (7, 290832, 290840), (6, 292968, 292972), (4, 290376, 290377), (4, 344064, 344064),
        (5, 344064, 344064), (7, 290848, 290856), (6, 292976, 292980), (4, 290378, 290379), (4, 344064, 344064),
        (5, 344064, 344064), (7, 290864, 290872), (6, 292984, 292988), (4, 290380, 290381), (4, 344064, 344064),
        (5, 344064, 344064), (7, 290880, 290888), (6, 292992, 292996), (4, 290382, 290383), (4, 344064, 344064),
        (5, 344064, 344064), (7, 290896, 290904), (6, 293000, 293004), (4, 290384, 290385), (4, 344064, 344064),
        (5, 344064, 344064), (7, 290912, 290920), (6, 293008, 293012), (4, 290386, 290387), (4, 344064, 344064),
        (5, 344064, 344064), (7, 290928, 290936), (6, 293016, 293020), (4, 290388, 290389), (4, 344064, 344064),
        (5, 344064, 344064), (7, 290944, 290952), (6, 293024, 293028), (4, 290390, 290391), (4, 344064, 344064),
        (5, 344064, 344064), (7, 290960, 290968), (6, 293032, 293036), (4, 290392, 290393), (4, 344064, 344064),
        (5, 344064, 344064), (7, 290976, 290984), (6, 293040, 293044), (4, 290394, 290395), (4, 344064, 344064),
        (5, 344064, 344064), (7, 290992, 291000), (6, 293048, 293052), (4, 290396, 290397), (4, 344064, 344064),
        (5, 344064, 344064), (7, 291008, 291016), (6, 293056, 293060), (4, 290398, 290399), (4, 344064, 344064),
        (5, 344064, 344064), (7, 291024, 291032), (6, 293064, 293068), (4, 290400, 290401), (4, 344064, 344064),
        (5, 344064, 344064), (7, 291040, 291048), (6, 293072, 293076), (4, 290402, 290403), (4, 344064, 344064),
        (5, 344064, 344064), (7, 291056, 291064), (6, 293080, 293084), (4, 290404, 290405), (4, 344064, 344064),
        (5, 344064, 344064), (7, 291072, 291080), (6, 293088, 293092), (4, 290406, 290407), (4, 344064, 344064),
        (5, 344064, 344064), (7, 291088, 291096), (6, 293096, 293100), (4, 290408, 290409), (4, 344064, 344064),
        (5, 344064, 344064), (7, 291104, 291112), (6, 293104, 293108), (4, 290410, 290411), (4, 344064, 344064),
        (5, 344064, 344064), (7, 291120, 291128), (6, 293112, 293116), (4, 290412, 290413), (4, 344064, 344064),
        (5, 344064, 344064), (7, 291136, 291144), (6, 293120, 293124), (4, 290414, 290415), (4, 344064, 344064),
        (5, 344064, 344064), (7, 291152, 291160), (6, 293128, 293132), (4, 290416, 290417), (4, 344064, 344064),
        (5, 344064, 344064), (7, 291168, 291176), (6, 293136, 293140), (4, 290418, 290419), (4, 344064, 344064),
        (5, 344064, 344064), (7, 291184, 291192), (5, 288504, 288506), (5, 344064, 344064), (6, 344064, 344064),
        (7, 291200, 291208), (5, 288508, 288510), (5, 344064, 344064), (6, 344064, 344064), (7, 291216, 291224),
        (5, 288512, 288514), (5, 344064, 344064), (6, 344064, 344064), (7, 291232, 291240), (5, 288516, 288518),
        (5, 344064, 344064), (6, 344064, 344064), (7, 291248, 291256), (5, 288520, 288522), (5, 344064, 344064),
        (6, 344064, 344064), (7, 291264, 291272), (5, 288524, 288526), (5, 344064, 344064), (6, 344064, 344064),
        (7, 291280, 291288), (5, 288528, 288530), (5, 344064, 344064), (6, 344064, 344064), (7, 291296, 291304),
        (5, 288532, 288534), (5, 344064, 344064), (6, 344064, 344064), (7, 291312, 291320), (5, 288536, 288538),
        (5, 344064, 344064), (6, 344064, 344064), (7, 291328, 291336), (5, 288540, 288542), (5, 344064, 344064),
        (6, 344064, 344064), (7, 291344, 291352), (5, 288544, 288546), (5, 344064, 344064), (6, 344064, 344064),
        (7, 291360, 291368), (5, 288548, 288550), (5, 344064, 344064), (6, 344064, 344064), (7, 291376, 291384),
        (5, 288552, 288554), (5, 344064, 344064), (6, 344064, 344064), (7, 291392, 291400), (5, 288556, 288558),
        (5, 344064, 344064), (6, 344064, 344064), (7, 291408, 291416), (5, 288560, 288562), (5, 344064, 344064),
        (6, 344064, 344064), (7, 291424, 291432), (5, 288564, 288566), (5, 344064, 344064), (6, 344064, 344064),
        (7, 291440, 291448), (5, 288568, 288570), (5, 344064, 344064), (6, 344064, 344064), (7, 291456, 291464),
        (5, 288572, 288574), (5, 344064, 344064), (6, 344064, 344064), (7, 291472, 291480), (5, 288576, 288578),
        (5, 344064, 344064), (6, 344064, 344064), (7, 291488, 291496), (5, 288580, 288582), (5, 344064, 344064),
        (6, 344064, 344064), (7, 291504, 291512), (5, 288584, 288586), (5, 344064, 344064), (6, 344064, 344064),
        (7, 291520, 291528), (5, 288588, 288590), (5, 344064, 344064), (6, 344064, 344064), (7, 291536, 291544),
        (5, 288592, 288594), (5, 344064, 344064), (6, 344064, 344064), (7, 291552, 291560), (5, 288596, 288598),
        (5, 344064, 344064), (6, 344064, 344064), (7, 291568, 291576), (5, 288600, 288602), (5, 344064, 344064),
        (6, 344064, 344064), (7, 291584, 291592), (5, 288604, 288606), (5, 344064, 344064), (6, 344064, 344064),
        (7, 291600, 291608), (6, 293144, 293148), (4, 290420, 290421), (4, 344064, 344064), (5, 344064, 344064),
        (7, 291616, 291624), (6, 293152, 293156), (4, 290422, 290423), (4, 344064, 344064), (5, 344064, 344064),
        (10, 314496, 314560), (13, 266752, 250368), (13, 236032, 230912), (12, 235776, 230656), (6, 293160, 293164),
        (5, 288608, 288610), (4, 290424, 290425), (4, 344064, 344064), (6, 293168, 293172), (5, 288612, 288614),
        (4, 290426, 290427), (4, 344064, 344064), (6, 293176, 293180), (4, 290428, 290429), (4, 344064, 344064),
        (5, 344064, 344064), (5, 288616, 288618), (4, 290430, 290431), (4, 344064, 344064), (6, 344064, 344064),
        (9, 344064, 344064), (10, 344064, 344064), (11, 344064, 344064), (6, 293184, 293188), (5, 288620, 288622),
        (4, 290432, 290433), (4, 344064, 344064), (6, 293192, 293196), (5, 288624, 288626), (4, 290434, 290435),
        (4, 344064, 344064), (6, 293200, 293204), (5, 288628, 288630), (4, 290436, 290437), (4, 344064, 344064),
        (6, 293208, 293212), (5, 288632, 288634), (4, 290438, 290439), (4, 344064, 344064), (6, 293216, 293220),
        (5, 288636, 288638), (4, 290440, 290441), (4, 344064, 344064), (6, 293224, 293228), (5, 288640, 288642),
        (4, 290442, 290443), (4, 344064, 344064), (6, 293232, 293236), (5, 288644, 288646), (4, 290444, 290445),
        (4, 344064, 344064), (6, 293240, 293244), (5, 288648, 288650), (4, 290446, 290447), (4, 344064, 344064),
        (6, 293248, 293252), (5, 288652, 288654), (4, 290448, 290449), (4, 344064, 344064), (6, 293256, 293260),
        (5, 288656, 288658), (4, 290450, 290451), (4, 344064, 344064), (6, 293264, 293268), (5, 288660, 288662),
        (4, 290452, 290453), (4, 344064, 344064), (6, 293272, 293276), (5, 288664, 288666), (4, 290454, 290455),
        (4, 344064, 344064), (6, 293280, 293284), (5, 288668, 288670), (4, 290456, 290457), (4, 344064, 344064),
        (6, 293288, 293292), (5, 288672, 288674), (4, 290458, 290459), (4, 344064, 344064), (6, 293296, 293300),
        (5, 288676, 288678), (4, 290460, 290461), (4, 344064, 344064), (6, 293304, 293308), (5, 288680, 288682),
        (4, 290462, 290463), (4, 344064, 344064), (6, 293312, 293316), (5, 288684, 288686), (4, 290464, 290465),
        (4, 344064, 344064), (6, 293320, 293324), (5, 288688, 288690), (4, 290466, 290467), (4, 344064, 344064),
        (6, 293328, 293332), (5, 288692, 288694), (4, 290468, 290469), (4, 344064, 344064), (6, 293336, 293340),
        (5, 288696, 288698), (4, 290470, 290471), (4, 344064, 344064), (6, 293344, 293348), (5, 288700, 288702),
        (4, 290472, 290473), (4, 344064, 344064), (6, 293352, 293356), (5, 288704, 288706), (4, 290474, 290475),
        (4, 344064, 344064), (6, 293360, 293364), (5, 288708, 288710), (4, 290476, 290477), (4, 344064, 344064),
        (6, 293368, 293372), (5, 288712, 288714), (4, 290478, 290479), (4, 344064, 344064), (6, 293376, 293380),
        (5, 288716, 288718), (4, 290480, 290481), (4, 344064, 344064), (6, 293384, 293388), (5, 288720, 288722),
        (4, 290482, 290483), (4, 344064, 344064), (6, 293392, 293396), (5, 288724, 288726), (4, 290484, 290485),
        (4, 344064, 344064), (6, 293400, 293404), (5, 288728, 288730), (4, 290486, 290487), (4, 344064, 344064),
        (6, 293408, 293412), (5, 288732, 288734), (4, 290488, 290489), (4, 344064, 344064), (6, 293416, 293420),
        (5, 288736, 288738), (4, 290490, 290491), (4, 344064, 344064), (6, 293424, 293428), (5, 288740, 288742),
        (4, 290492, 290493), (4, 344064, 344064), (6, 293432, 293436), (5, 288744, 288746), (4, 290494, 290495),
        (4, 344064, 344064), (6, 293440, 293444), (5, 288748, 288750), (4, 290496, 290497), (4, 344064, 344064),
        (6, 293448, 293452), (5, 288752, 288754), (4, 290498, 290499), (4, 344064, 344064), (6, 293456, 293460),
        (5, 288756, 288758), (4, 290500, 290501), (4, 344064, 344064), (6, 293464, 293468), (5, 288760, 288762),
        (4, 290502, 290503), (4, 344064, 344064), (6, 293472, 293476), (5, 288764, 288766), (4, 290504, 290505),
        (4, 344064, 344064), (6, 293480, 293484), (5, 288768, 288770), (4, 290506, 290507), (4, 344064, 344064),
        (6, 293488, 293492), (5, 288772, 288774), (4, 290508, 290509), (4, 344064, 344064), (6, 293496, 293500),
        (5, 288776, 288778), (4, 290510, 290511), (4, 344064, 344064), (6, 293504, 293508), (5, 288780, 288782),
        (4, 290512, 290513), (4, 344064, 344064), (6, 293512, 293516), (5, 288784, 288786), (4, 290514, 290515),
        (4, 344064, 344064), (6, 293520, 293524), (5, 288788, 288790), (4, 290516, 290517), (4, 344064, 344064),
        (6, 293528, 293532), (5, 288792, 288794), (4, 290518, 290519), (4, 344064, 344064), (6, 293536, 293540),
        (5, 288796, 288798), (4, 290520, 290521), (4, 344064, 344064), (6, 293544, 293548), (5, 288800, 288802),
        (4, 290522, 290523), (4, 344064, 344064), (6, 293552, 293556), (5, 288804, 288806), (4, 290524, 290525),
        (4, 344064, 344064), (6, 293560, 293564), (5, 288808, 288810), (4, 290526, 290527), (4, 344064, 344064),
        (6, 293568, 293572), (5, 288812, 288814), (4, 290528, 290529), (4, 344064, 344064), (6, 293576, 293580),
        (5, 288816, 288818), (4, 290530, 290531), (4, 344064, 344064), (6, 293584, 293588), (5, 288820, 288822),
        (4, 290532, 290533), (4, 344064, 344064), (6, 293592, 293596), (5, 288824, 288826), (4, 290534, 290535),
        (4, 344064, 344064), (6, 293600, 293604), (5, 288828, 288830), (4, 290536, 290537), (4, 344064, 344064),
        (6, 293608, 293612), (5, 288832, 288834), (4, 290538, 290539), (4, 344064, 344064), (6, 293616, 293620),
        (5, 288836, 288838), (4, 290540, 290541), (4, 344064, 344064), (6, 293624, 293628), (5, 288840, 288842),
        (4, 290542, 290543), (4, 344064, 344064), (6, 293632, 293636), (5, 288844, 288846), (4, 290544, 290545),
        (4, 344064, 344064), (6, 293640, 293644), (5, 288848, 288850), (4, 290546, 290547), (4, 344064, 344064),
        (6, 293648, 293652), (5, 288852, 288854), (4, 290548, 290549), (4, 344064, 344064), (6, 293656, 293660),
        (5, 288856, 288858), (4, 290550, 290551), (4, 344064, 344064), (6, 293664, 293668), (5, 288860, 288862),
        (4, 290552, 290553), (4, 344064, 344064), (6, 293672, 293676), (5, 288864, 288866), (4, 290554, 290555),
        (4, 344064, 344064), (6, 293680, 293684), (5, 288868, 288870), (4, 290556, 290557), (4, 344064, 344064),
        (6, 293688, 293692), (5, 288872, 288874), (4, 290558, 290559), (4, 344064, 344064), (6, 293696, 293700),
        (5, 288876, 288878), (4, 290560, 290561), (4, 344064, 344064), (6, 293704, 293708), (5, 288880, 288882),
        (4, 290562, 290563), (4, 344064, 344064), (6, 293712, 293716), (5, 288884, 288886), (4, 290564, 290565),
        (4, 344064, 344064), (6, 293720, 293724), (5, 288888, 288890), (4, 290566, 290567), (4, 344064, 344064),
        (6, 293728, 293732), (5, 288892, 288894), (4, 290568, 290569), (4, 344064, 344064), (6, 293736, 293740),
        (5, 288896, 288898), (4, 290570, 290571), (4, 344064, 344064), (6, 293744, 293748), (5, 288900, 288902),
        (4, 290572, 290573), (4, 344064, 344064), (6, 293752, 293756), (5, 288904, 288906), (4, 290574, 290575),
        (4, 344064, 344064), (6, 293760, 293764), (5, 288908, 288910), (4, 290576, 290577), (4, 344064, 344064),
        (6, 293768, 293772), (5, 288912, 288914), (4, 290578, 290579), (4, 344064, 344064), (6, 293776, 293780),
        (5, 288916, 288918), (4, 290580, 290581), (4, 344064, 344064), (6, 293784, 293788), (5, 288920, 288922),
        (4, 290582, 290583), (4, 344064, 344064), (6, 293792, 293796), (5, 288924, 288926), (4, 290584, 290585),
        (4, 344064, 344064), (6, 293800, 293804), (5, 288928, 288930), (4, 290586, 290587), (4, 344064, 344064),
        (6, 293808, 293812), (5, 288932, 288934), (4, 290588, 290589), (4, 344064, 344064), (6, 293816, 293820),
        (5, 288936, 288938), (4, 290590, 290591), (4, 344064, 344064), (6, 293824, 293828), (5, 288940, 288942),
        (4, 290592, 290593), (4, 344064, 344064), (6, 293832, 293836), (5, 288944, 288946), (4, 290594, 290595),
        (4, 344064, 344064), (6, 293840, 293844), (5, 288948, 288950), (4, 290596, 290597), (4, 344064, 344064),
        (6, 293848, 293852), (5, 288952, 288954), (4, 290598, 290599), (4, 344064, 344064), (6, 293856, 293860),
        (5, 288956, 288958), (4, 290600, 290601), (4, 344064, 344064), (6, 293864, 293868), (5, 288960, 288962),
        (4, 290602, 290603), (4, 344064, 344064), (6, 293872, 293876), (5, 288964, 288966), (4, 290604, 290605),
        (4, 344064, 344064), (6, 293880, 293884), (5, 288968, 288970), (4, 290606, 290607), (4, 344064, 344064),
        (6, 293888, 293892), (5, 288972, 288974), (4, 290608, 290609), (4, 344064, 344064), (6, 293896, 293900),
        (5, 288976, 288978), (4, 290610, 290611), (4, 344064, 344064), (6, 293904, 293908), (5, 288980, 288982),
        (4, 290612, 290613), (4, 344064, 344064), (6, 293912, 293916), (5, 288984, 288986), (4, 290614, 290615),
        (4, 344064, 344064), (6, 293920, 293924), (5, 288988, 288990), (4, 290616, 290617), (4, 344064, 344064),
        (6, 293928, 293932), (5, 288992, 288994), (4, 290618, 290619), (4, 344064, 344064), (6, 293936, 293940),
        (5, 288996, 288998), (4, 290620, 290621), (4, 344064, 344064), (6, 293944, 293948), (5, 289000, 289002),
        (4, 290622, 290623), (4, 344064, 344064), (6, 293952, 293956), (5, 289004, 289006), (4, 290624, 290625),
        (4, 344064, 344064), (6, 293960, 293964), (5, 289008, 289010), (4, 290626, 290627), (4, 344064, 344064),
        (6, 293968, 293972), (5, 289012, 289014), (4, 290628, 290629), (4, 344064, 344064), (6, 293976, 293980),
        (5, 289016, 289018), (4, 290630, 290631), (4, 344064, 344064), (6, 293984, 293988), (5, 289020, 289022),
        (4, 290632, 290633), (4, 344064, 344064), (6, 293992, 293996), (5, 289024, 289026), (4, 290634, 290635),
        (4, 344064, 344064), (6, 294000, 294004), (5, 289028, 289030), (4, 290636, 290637), (4, 344064, 344064),
        (6, 294008, 294012), (5, 289032, 289034), (4, 290638, 290639), (4, 344064, 344064), (6, 294016, 294020),
        (5, 289036, 289038), (4, 290640, 290641), (4, 344064, 344064), (6, 294024, 294028), (5, 289040, 289042),
        (4, 290642, 290643), (4, 344064, 344064), (6, 294032, 294036), (5, 289044, 289046), (4, 290644, 290645),
        (4, 344064, 344064), (6, 294040, 294044), (5, 289048, 289050), (4, 290646, 290647), (4, 344064, 344064),
        (6, 294048, 294052), (5, 289052, 289054), (4, 290648, 290649), (4, 344064, 344064), (6, 294056, 294060),
        (5, 289056, 289058), (4, 290650, 290651), (4, 344064, 344064), (6, 294064, 294068), (5, 289060, 289062),
        (4, 290652, 290653), (4, 344064, 344064), (6, 294072, 294076), (5, 289064, 289066), (4, 290654, 290655),
        (4, 344064, 344064), (6, 294080, 294084), (5, 289068, 289070), (4, 290656, 290657), (4, 344064, 344064),
        (6, 294088, 294092), (5, 289072, 289074), (4, 290658, 290659), (4, 344064, 344064), (4, 290660, 290661),
        (4, 344064, 344064), (5, 344064, 344064), (6, 294096, 294100), (5, 289076, 289078), (5, 344064, 344064),
        (6, 344064, 344064), (9, 344064, 344064), (10, 344064, 344064), (6, 294104, 294108), (5, 289080, 289082),
        (5, 344064, 344064), (6, 294112, 294116), (5, 289084, 289086), (5, 344064, 344064), (6, 294120, 294124),
        (5, 289088, 289090), (5, 344064, 344064), (6, 294128, 294132), (5, 289092, 289094), (5, 344064, 344064),
        (6, 294136, 294140), (5, 289096, 289098), (5, 344064, 344064), (6, 294144, 294148), (5, 289100, 289102),
        (5, 344064, 344064), (6, 294152, 294156), (5, 289104, 289106), (5, 344064, 344064), (6, 294160, 294164),
        (5, 289108, 289110), (5, 344064, 344064), (6, 294168, 294172), (5, 289112, 289114), (5, 344064, 344064),
        (6, 294176, 294180), (5, 289116, 289118), (5, 344064, 344064), (6, 294184, 294188), (5, 289120, 289122),
        (5, 344064, 344064), (6, 294192, 294196), (5, 289124, 289126), (5, 344064, 344064), (6, 294200, 294204),
        (5, 289128, 289130), (5, 344064, 344064), (6, 294208, 294212), (5, 289132, 289134), (5, 344064, 344064),
        (6, 294216, 294220), (5, 289136, 289138), (5, 344064, 344064), (6, 294224, 294228), (5, 289140, 289142),
        (5, 344064, 344064), (6, 294232, 294236), (5, 289144, 289146), (5, 344064, 344064), (6, 294240, 294244),
        (5, 289148, 289150), (5, 344064, 344064), (6, 294248, 294252), (5, 289152, 289154), (5, 344064, 344064),
        (6, 294256, 294260), (5, 289156, 289158), (5, 344064, 344064), (6, 294264, 294268), (5, 289160, 289162),
        (5, 344064, 344064), (6, 294272, 294276), (5, 289164, 289166), (5, 344064, 344064), (6, 294280, 294284),
        (5, 289168, 289170), (5, 344064, 344064), (6, 294288, 294292), (5, 289172, 289174), (5, 344064, 344064),
        (6, 294296, 294300), (5, 289176, 289178), (5, 344064, 344064), (6, 294304, 294308), (5, 289180, 289182),
        (5, 344064, 344064), (6, 294312, 294316), (5, 289184, 289186), (5, 344064, 344064), (6, 294320, 294324),
        (5, 289188, 289190), (5, 344064, 344064), (6, 294328, 294332), (5, 289192, 289194), (5, 344064, 344064),
        (6, 294336, 294340), (5, 289196, 289198), (5, 344064, 344064), (6, 294344, 294348), (5, 289200, 289202),
        (5, 344064, 344064), (6, 294352, 294356), (5, 289204, 289206), (5, 344064, 344064), (6, 294360, 294364),
        (5, 289208, 289210), (5, 344064, 344064), (6, 294368, 294372), (5, 289212, 289214), (5, 344064, 344064),
        (6, 294376, 294380), (5, 289216, 289218), (5, 344064, 344064), (6, 294384, 294388), (5, 289220, 289222),
        (5, 344064, 344064), (6, 294392, 294396), (5, 289224, 289226), (5, 344064, 344064), (6, 294400, 294404),
        (5, 289228, 289230), (5, 344064, 344064), (6, 294408, 294412), (5, 289232, 289234), (5, 344064, 344064),
        (6, 294416, 294420), (5, 289236, 289238), (5, 344064, 344064), (6, 294424, 294428), (5, 289240, 289242),
        (5, 344064, 344064), (6, 294432, 294436), (5, 289244, 289246), (5, 344064, 344064), (6, 294440, 294444),
        (5, 289248, 289250), (5, 344064, 344064), (6, 294448, 294452), (5, 289252, 289254), (5, 344064, 344064),
        (6, 294456, 294460), (5, 289256, 289258), (5, 344064, 344064), (6, 294464, 294468), (5, 289260, 289262),
        (5, 344064, 344064), (6, 294472, 294476), (5, 289264, 289266), (5, 344064, 344064), (6, 294480, 294484),
        (5, 289268, 289270), (5, 344064, 344064), (6, 294488, 294492), (5, 289272, 289274), (5, 344064, 344064),
        (6, 294496, 294500), (5, 289276, 289278), (5, 344064, 344064), (6, 294504, 294508), (5, 289280, 289282),
        (5, 344064, 344064), (6, 294512, 294516), (5, 289284, 289286), (5, 344064, 344064), (6, 294520, 294524),
        (5, 289288, 289290), (5, 344064, 344064), (6, 294528, 294532), (5, 289292, 289294), (5, 344064, 344064),
        (6, 294536, 294540), (5, 289296, 289298), (5, 344064, 344064), (6, 294544, 294548), (5, 289300, 289302),
        (5, 344064, 344064), (6, 294552, 294556), (5, 289304, 289306), (5, 344064, 344064), (6, 294560, 294564),
        (5, 289308, 289310), (5, 344064, 344064), (6, 294568, 294572), (5, 289312, 289314), (5, 344064, 344064),
        (6, 294576, 294580), (5, 289316, 289318), (5, 344064, 344064), (6, 294584, 294588), (5, 289320, 289322),
        (5, 344064, 344064), (6, 294592, 294596), (5, 289324, 289326), (5, 344064, 344064), (6, 294600, 294604),
        (5, 289328, 289330), (5, 344064, 344064), (6, 294608, 294612), (5, 289332, 289334), (5, 344064, 344064),
        (6, 294616, 294620), (5, 289336, 289338), (5, 344064, 344064), (6, 294624, 294628), (5, 289340, 289342),
        (5, 344064, 344064), (6, 294632, 294636), (5, 289344, 289346), (5, 344064, 344064), (6, 294640, 294644),
        (5, 289348, 289350), (5, 344064, 344064), (6, 294648, 294652), (5, 289352, 289354), (5, 344064, 344064),
        (6, 294656, 294660), (5, 289356, 289358), (5, 344064, 344064), (6, 294664, 294668), (5, 289360, 289362),
        (5, 344064, 344064), (6, 294672, 294676), (5, 289364, 289366), (5, 344064, 344064), (6, 294680, 294684),
        (5, 289368, 289370), (5, 344064, 344064), (6, 294688, 294692), (5, 289372, 289374), (5, 344064, 344064),
        (6, 294696, 294700), (5, 289376, 289378), (5, 344064, 344064), (6, 294704, 294708), (5, 289380, 289382),
        (5, 344064, 344064), (6, 294712, 294716), (5, 289384, 289386), (5, 344064, 344064), (6, 294720, 294724),
        (5, 289388, 289390), (5, 344064, 344064), (4, 290662, 290663), (4, 344064, 344064), (5, 344064, 344064),
        (5, 289392, 289394), (4, 290664, 290665), (4, 344064, 344064), (5, 289396, 289398), (5, 344064, 344064),
        (6, 344064, 344064), (11, 344064, 344064), (11, 330368, 330496), (9, 310336, 310368), (6, 294728, 294732),
        (5, 289400, 289402), (5, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064), (10, 344064, 344064),
        (7, 291632, 291640), (5, 289404, 289406), (4, 290666, 290667), (4, 344064, 344064), (6, 344064, 344064),
        (8, 344064, 344064), (7, 344064, 344064), (4, 344064, 344064), (4, 290668, 290669), (5, 289408, 289410),
        (6, 294736, 294740), (8, 300992, 301008), (10, 314624, 314688), (10, 314752, 314816), (4, 290670, 290671),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064),
        (9, 344064, 344064), (11, 330624, 330752), (10, 314880, 314944), (9, 310400, 310432), (8, 301024, 301040),
        (5, 289412, 289414), (4, 290672, 290673), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (11, 330880, 331008), (10, 315008, 315072), (9, 310464, 310496), (8, 301056, 301072), (5, 289416, 289418),
        (4, 290674, 290675), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 331136, 331264),
        (10, 315136, 315200), (9, 310528, 310560), (8, 301088, 301104), (5, 289420, 289422), (4, 290676, 290677),
        (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 331392, 331520), (10, 315264, 315328),
        (9, 310592, 310624), (8, 301120, 301136), (5, 289424, 289426), (4, 290678, 290679), (4, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (11, 331648, 315392), (10, 307200, 307264), (9, 310656, 310688),
        (8, 301152, 301168), (5, 289428, 289430), (4, 290680, 290681), (4, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (11, 315520, 315648), (10, 307328, 307392), (9, 310720, 310752), (8, 301184, 301200),
        (5, 289432, 289434), (4, 290682, 290683), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (11, 315776, 315904), (10, 307456, 307520), (9, 310784, 310816), (8, 301216, 301232), (5, 289436, 289438),
        (4, 290684, 290685), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 316032, 316160),
        (10, 307584, 307648), (9, 310848, 310880), (8, 301248, 301264), (5, 289440, 289442), (4, 290686, 290687),
        (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 316288, 316416), (10, 307712, 307776),
        (9, 310912, 310944), (8, 301280, 301296), (5, 289444, 289446), (4, 290688, 290689), (4, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (11, 316544, 316672), (10, 307840, 307904), (9, 310976, 311008),
        (8, 301312, 301328), (5, 289448, 289450), (4, 290690, 290691), (4, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (11, 316800, 316928), (10, 307968, 308032), (9, 311040, 311072), (8, 301344, 301360),
        (5, 289452, 289454), (4, 290692, 290693), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (13, 252928, 253440), (11, 317056, 317184), (9, 311104, 311136), (8, 301376, 301392), (6, 294744, 294748),
        (5, 289456, 289458), (5, 344064, 344064), (7, 344064, 344064), (10, 344064, 344064), (12, 344064, 344064),
        (7, 291648, 291656), (5, 289460, 289462), (4, 290694, 290695), (4, 344064, 344064), (6, 344064, 344064),
        (8, 344064, 344064), (7, 344064, 344064), (4, 344064, 344064), (4, 290696, 290697), (5, 289464, 289466),
        (6, 294752, 294756), (8, 301408, 301424), (10, 308096, 308160), (9, 311168, 311200), (8, 301440, 301456),
        (7, 291664, 291672), (6, 294760, 294764), (5, 289468, 289470), (4, 290698, 290699), (4, 344064, 344064),
        (10, 344064, 344064), (11, 317312, 317440), (10, 308224, 308288), (9, 311232, 311264), (8, 301472, 301488),
        (4, 290700, 290701), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (11, 317568, 317696), (10, 308352, 308416), (9, 303104, 303136), (8, 301504, 301520), (4, 290702, 290703),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 317824, 317952),
        (10, 308480, 308544), (9, 303168, 303200), (8, 301536, 301552), (4, 290704, 290705), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 318080, 318208), (10, 308608, 308672),
        (9, 303232, 303264), (8, 301568, 301584), (4, 290706, 290707), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (11, 318336, 318464), (10, 308736, 308800), (9, 303296, 303328),
        (8, 301600, 301616), (4, 290708, 290709), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (11, 318592, 318720), (10, 308864, 308928), (9, 303360, 303392), (8, 301632, 301648),
        (4, 290710, 290711), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (11, 318848, 318976), (10, 308992, 309056), (9, 303424, 303456), (8, 301664, 301680), (4, 290712, 290713),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 319104, 319232),
        (10, 309120, 309184), (9, 303488, 303520), (8, 301696, 301712), (4, 290714, 290715), (4, 344064, 344064),
        (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064), (11, 319360, 311296), (10, 309248, 309312),
        (9, 303552, 303584), (8, 301728, 301744), (4, 290716, 290717), (4, 344064, 344064), (5, 344064, 344064),
        (6, 344064, 344064), (7, 344064, 344064), (11, 311424, 311552), (10, 309376, 309440), (9, 303616, 303648),
        (8, 301760, 301776), (4, 290718, 290719), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064),
        (7, 344064, 344064), (11, 311680, 311808), (10, 309504, 309568), (9, 303680, 303712), (8, 301792, 301808),
        (4, 290720, 290721), (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (14, 267264, 250880), (12, 333824, 334080), (8, 301824, 301840), (7, 291680, 291688), (4, 290722, 290723),
        (4, 344064, 344064), (5, 344064, 344064), (6, 344064, 344064), (9, 344064, 344064), (10, 344064, 344064),
        (11, 344064, 344064), (13, 344064, 344064), (14, 344064, 344064), (15, 344064, 344064), (16, 237568, 241664),
        (16, 253952, 258048), (16, 270336, 274432), (16, 278528, 282624), (14, 236544, 268288), (13, 231424, 231936),
        (12, 334336, 334592), (9, 303744, 303776), (8, 301856, 301872), (8, 344064, 344064), (10, 344064, 344064),
        (7, 291696, 291704), (5, 289472, 289474), (5, 344064, 344064), (6, 344064, 344064), (8, 344064, 344064),
        (5, 289476, 289478), (4, 290724, 290725), (4, 344064, 344064), (6, 344064, 344064), (7, 344064, 344064),
        (5, 289480, 289482), (4, 290726, 290727), (4, 344064, 344064), (6, 344064, 344064), (6, 294768, 294772),
        (6, 344064, 344064), (10, 344064, 344064), (12, 334848, 335104), (9, 303808, 303840), (7, 291712, 291720),
        (6, 294776, 294780), (5, 289484, 289486), (4, 290728, 290729), (4, 344064, 344064), (8, 344064, 344064),
        (10, 344064, 344064), (11, 344064, 344064), (12, 335360, 335616), (6, 294784, 294788), (6, 344064, 344064),
        (7, 344064, 344064), (8, 344064, 344064), (9, 344064, 344064), (10, 344064, 344064), (11, 344064, 344064),
        (11, 311936, 312064), (8, 301888, 301904), (7, 291728, 291736), (7, 344064, 344064), (9, 303872, 303904),
        (9, 303936, 303968), (8, 301920, 301936), (8, 344064, 344064), (9, 304000, 304032), (7, 291744, 291752),
        (7, 344064, 344064), (8, 344064, 344064), (9, 304064, 304096), (9, 344064, 344064), (11, 344064, 344064),
        (13, 232448, 232960), (15, 323584, 319488), (12, 327680, 327936), (11, 312192, 312320), (9, 304128, 304160),
        (6, 294792, 294796), (5, 289488, 289490), (5, 344064, 344064), (7, 344064, 344064), (8, 344064, 344064),
        (10, 344064, 344064), (13, 331776, 332288), (14, 269312, 251904), (11, 312448, 312576), (10, 309632, 309696),
        (10, 344064, 344064), (12, 328192, 328448), (13, 332800, 333312), (12, 328704, 328960), (11, 312704, 312832),
        (9, 304192, 304224), (9, 344064, 344064), (9, 304256, 304288), (9, 344064, 344064), (10, 344064, 344064),
        (10, 309760, 309824), (11, 312960, 313088), (12, 329216, 329472), (12, 329728, 329984), (8, 301952, 301968),
        (8, 344064, 344064), (9, 304320, 304352), (10, 309888, 309952), (11, 313216, 313344), (11, 313472, 313600),
        (8, 301984, 302000), (7, 291760, 291768), (5, 289492, 289494), (4, 290730, 290731), (4, 344064, 344064),
        (5, 289496, 289498), (4, 290732, 290733), (4, 344064, 344064), (7, 291776, 291784), (7, 344064, 344064),
        (7, 344064, 344064), (7, 291792, 291800), (10, 310016, 310080), (11, 313728, 313856), (10, 310144, 310208),
        (9, 304384, 304416), (7, 291808, 291816), (6, 294800, 294804), (6, 344064, 344064), (5, 344064, 344064),
        (5, 289500, 289502), (6, 294808, 294812), (7, 291824, 291832), (6, 294816, 294820), (5, 289504, 289506),
        (5, 344064, 344064), (5, 344064, 344064), (4, 344064, 344064), (4, 290734, 290735), (6, 294824, 294828),
        (6, 294832, 294836), (4, 290736, 290737), (4, 344064, 344064), (5, 289508, 289510), (4, 290738, 290739),
        (4, 344064, 344064), (5, 289512, 289514), (4, 290740, 290741), (4, 344064, 344064), (5, 344064, 344064),
        (9, 344064, 344064), (10, 344064, 344064), (11, 344064, 344064), (12, 344064, 344064), (13, 344064, 344064),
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
