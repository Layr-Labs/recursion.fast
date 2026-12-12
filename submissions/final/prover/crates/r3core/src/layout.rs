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

/// Shape B has 44 live 2^17-word lanes (w44; 43 with w43: piece 1 moves into 64-word blocks, piece 12 to lane 33). SP, Y, pointers and X end before lane 29.
/// Traces use lanes 30 and 32. Lanes 29, 31 and 33..43 carry thirteen whole result pieces; pieces 0 and 7
/// and both signature prefixes live in unreferenced blocks of pieces 2, 3, 12 and 14.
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
    // Lane 29 starts after X and holds result piece 13 (w44).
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

    /// w44: result pieces 0 and 7 and the empty piece 15 have no lane. The copy bit stays at bit 16. Pieces 13
    /// and 14 use lanes 29 and 31, pieces 1..6 lanes 33..38 and pieces 8..12 lanes 39..43, so shape B has 44 lanes.
    ///
    /// w43 (`fs6::params::B_W43`): piece 1 has no lane either (its referenced 64-word blocks move through [`REL1`]),
    /// and piece 12 takes its lane 33, so shape B has 43 lanes.
    pub const COM_SWAP_EMPTY: usize = 15;
    pub const fn piece_lane(k: usize) -> Option<usize> {
        match k {
            1 if fs6::params::B_W43 => None,
            12 if fs6::params::B_W43 => Some(33),
            1..=6 => Some(32 + k),
            8..=12 => Some(31 + k),
            13 => Some(29),
            14 => Some(31),
            _ => None,
        }
    }
    /// The 1024-word blocks of pieces 0 and 7 that `Q` references, in order (44 + 5).
    pub const REL_SRC: [(usize, usize); 49] = {
        let mut v = [(0usize, 0usize); 49];
        let mut i = 0;
        let mut b = 0;
        while b < 56 {
            if b < 26 || (b >= 32 && b < 42) || b >= 48 {
                v[i] = (0, b);
                i += 1;
            }
            b += 1;
        }
        let mut b = 0;
        while b < 5 {
            v[i] = (7, b);
            i += 1;
            b += 1;
        }
        assert!(i == 49);
        v
    };
    /// Unreferenced 1024-word blocks of pieces 2, 3, 14 and 12 that receive them (same index, same copy half).
    pub const REL_DST: [(usize, usize); 49] = [
        (2, 8), (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (2, 14), (2, 15), (2, 35), (2, 39), (2, 42), (2, 43),
        (2, 53), (2, 54), (2, 55),
        (3, 3), (3, 11), (3, 14), (3, 15), (3, 33), (3, 40), (3, 41), (3, 42), (3, 43), (3, 44), (3, 45), (3, 46),
        (3, 47),
        (14, 22), (14, 52), (14, 53), (14, 54), (14, 55), (14, 56), (14, 57), (14, 58), (14, 59), (14, 60), (14, 61),
        (14, 62), (14, 63),
        (12, 37), (12, 38), (12, 39), (12, 45), (12, 46), (12, 47), (12, 54), (12, 55),
    ];
    /// The relocated block of 1024-word block `b` of piece `k` (pieces 0 and 7 only).
    pub const fn rel_dst(k: usize, b: usize) -> Option<(usize, usize)> {
        let mut i = 0;
        while i < 49 {
            if REL_SRC[i].0 == k && REL_SRC[i].1 == b {
                return Some(REL_DST[i]);
            }
            i += 1;
        }
        None
    }
    /// w43: result piece 1's 64-word blocks: entry `b` is `(host piece << 10 | host 64-word block) + 1` for a block
    /// `Q` references, `0` for one it does not (it has no place and is zero in the assignment). The hosts are aligned
    /// 64-word blocks of pieces 2–6 and 12 that `Q` does not reference, outside w44's 1024-word hosts and the
    /// signature window (`tests/w44_audit.rs` checks the placement against `Q`).
    pub const REL1: [u32; 1024] = [
        2051, 2052, 2055, 2056, 2059, 0, 0, 0, 2060, 2063, 2064, 2067, 2068, 0, 0, 0,
        2071, 2072, 2075, 2076, 2079, 0, 0, 0, 2080, 2083, 2084, 2087, 2088, 0, 0, 0,
        2091, 2092, 2095, 2096, 2099, 0, 0, 0, 2100, 2103, 2104, 2107, 2108, 0, 0, 0,
        2111, 2112, 2170, 2171, 2172, 0, 0, 0, 2173, 2174, 2175, 2176, 2308, 0, 0, 0,
        2312, 2316, 2320, 2324, 2328, 0, 0, 0, 2332, 2336, 2340, 2344, 2348, 0, 0, 0,
        2352, 2356, 2360, 2364, 2368, 0, 0, 0, 2372, 2376, 2380, 2384, 2388, 0, 0, 0,
        2392, 2396, 2400, 2404, 2408, 0, 0, 0, 2412, 2416, 2420, 2424, 2428, 0, 0, 0,
        2432, 2436, 2440, 2444, 2448, 0, 0, 0, 2452, 2456, 2460, 2464, 2468, 0, 0, 0,
        2472, 2476, 2480, 2484, 2488, 0, 0, 0, 2492, 2496, 2500, 2504, 2508, 0, 0, 0,
        2512, 2516, 2520, 2524, 2528, 0, 0, 0, 2601, 2602, 2603, 2604, 2605, 0, 0, 0,
        2606, 2607, 2608, 2627, 2628, 0, 0, 0, 2631, 2632, 2635, 2636, 2639, 0, 0, 0,
        2640, 2643, 2644, 2647, 2648, 0, 0, 0, 2651, 2652, 2655, 2656, 2659, 0, 0, 0,
        2660, 2663, 2664, 2665, 2666, 0, 0, 0, 2667, 2668, 2669, 2670, 2671, 0, 0, 0,
        2672, 2719, 2720, 2811, 2812, 0, 0, 0, 2813, 2814, 2815, 2816, 2851, 0, 0, 0,
        2852, 2855, 2856, 2859, 2860, 0, 0, 0, 2863, 2864, 2867, 2868, 2871, 0, 0, 0,
        2872, 2875, 2876, 2879, 2880, 0, 0, 0, 2896, 3003, 3004, 3005, 3006, 0, 0, 0,
        3007, 3008, 3019, 3020, 3033, 0, 0, 0, 3034, 3035, 3036, 3037, 3038, 0, 0, 0,
        3039, 3040, 3065, 3066, 3067, 0, 0, 0, 3068, 3069, 3070, 3071, 3072, 0, 0, 0,
        3075, 3076, 3079, 3080, 3083, 0, 0, 0, 3084, 3087, 3088, 3091, 3092, 0, 0, 0,
        3095, 3096, 3097, 3098, 3099, 0, 0, 0, 3100, 3101, 3102, 3103, 3104, 0, 0, 0,
        3120, 3196, 3197, 3198, 3199, 0, 0, 0, 3200, 3230, 3231, 3232, 3242, 0, 0, 0,
        3243, 3244, 3245, 3246, 3247, 0, 0, 0, 3248, 3268, 3272, 3276, 3280, 0, 0, 0,
        3284, 3288, 3292, 3296, 3588, 0, 0, 0, 3589, 3590, 3591, 3592, 3593, 0, 0, 0,
        3594, 3595, 3596, 3597, 3598, 0, 0, 0, 3599, 3600, 3620, 3624, 3628, 0, 0, 0,
        3632, 3636, 3640, 3644, 3648, 0, 0, 0, 3652, 3656, 3660, 3664, 3666, 0, 0, 0,
        3667, 3668, 3669, 3670, 3671, 0, 0, 0, 3672, 3673, 3674, 3675, 3676, 0, 0, 0,
        3677, 3678, 3679, 3680, 3684, 0, 0, 0, 3688, 3692, 3696, 3700, 3704, 0, 0, 0,
        3708, 3712, 4100, 4104, 4108, 0, 0, 0, 4112, 4116, 4120, 4124, 4128, 0, 0, 0,
        4132, 4136, 4140, 4144, 4148, 0, 0, 0, 4152, 4156, 4160, 4164, 4168, 0, 0, 0,
        4172, 4176, 4180, 4184, 4188, 0, 0, 0, 4192, 4196, 4200, 4556, 4562, 0, 0, 0,
        4563, 4564, 4565, 4566, 4567, 0, 0, 0, 4568, 4569, 4570, 4571, 4572, 0, 0, 0,
        4573, 4574, 4575, 4576, 4577, 0, 0, 0, 4578, 4579, 4580, 4581, 4582, 0, 0, 0,
        4583, 4584, 4585, 4586, 4587, 0, 0, 0, 4588, 4589, 4590, 4591, 4592, 0, 0, 0,
        4593, 4594, 4595, 4596, 4597, 0, 0, 0, 4598, 4599, 4600, 4601, 4602, 0, 0, 0,
        4603, 4604, 4605, 4606, 4607, 0, 0, 0, 4608, 4846, 4847, 4848, 4849, 0, 0, 0,
        4850, 4851, 4852, 4853, 4854, 0, 0, 0, 4855, 4856, 4857, 4858, 4859, 0, 0, 0,
        4860, 4861, 4862, 4863, 4864, 0, 0, 0, 4980, 4981, 4982, 4983, 4984, 0, 0, 0,
        4985, 4986, 4987, 4988, 4989, 0, 0, 0, 4990, 4991, 4992, 5024, 5054, 0, 0, 0,
        5055, 5056, 5057, 5058, 5059, 0, 0, 0, 5060, 5061, 5062, 5063, 5064, 0, 0, 0,
        5065, 5066, 5067, 5068, 5069, 0, 0, 0, 5070, 5071, 5072, 5073, 5074, 0, 0, 0,
        5075, 5076, 5077, 5078, 5079, 0, 0, 0, 5080, 5081, 5082, 5083, 5084, 0, 0, 0,
        5085, 5086, 5087, 5088, 5089, 0, 0, 0, 5090, 5091, 5092, 5093, 5094, 0, 0, 0,
        5095, 5096, 5097, 5098, 5099, 0, 0, 0, 5100, 5101, 5102, 5103, 5104, 0, 0, 0,
        5105, 5106, 5107, 5108, 5109, 0, 0, 0, 5110, 5111, 5112, 5113, 5114, 0, 0, 0,
        5115, 5116, 5117, 5118, 5119, 0, 0, 0, 5120, 5124, 5125, 5126, 5127, 0, 0, 0,
        5128, 5129, 5130, 5170, 5171, 0, 0, 0, 5172, 5173, 5174, 5175, 5176, 0, 0, 0,
        5177, 5178, 5179, 5180, 5181, 0, 0, 0, 5182, 5183, 5184, 5246, 5247, 0, 0, 0,
        5248, 5310, 5311, 5312, 5374, 0, 0, 0, 5375, 5376, 5438, 5439, 5440, 0, 0, 0,
        5502, 5503, 5504, 5566, 5567, 0, 0, 0, 5568, 5630, 5631, 5632, 5694, 0, 0, 0,
        5695, 5696, 5758, 5759, 5760, 0, 0, 0, 5822, 5823, 5824, 5886, 5887, 0, 0, 0,
        5888, 6063, 6064, 6065, 6066, 0, 0, 0, 6067, 6068, 6069, 6070, 6071, 0, 0, 0,
        6072, 6073, 6074, 6075, 6076, 0, 0, 0, 6077, 6078, 6079, 6080, 6081, 0, 0, 0,
        6082, 6083, 6084, 6085, 6086, 0, 0, 0, 6087, 6088, 6089, 6090, 6091, 0, 0, 0,
        6092, 6093, 6094, 6095, 6096, 0, 0, 0, 6097, 6098, 6099, 6100, 6101, 0, 0, 0,
        6102, 6103, 6104, 6105, 6106, 0, 0, 0, 6107, 6108, 6109, 6110, 6111, 0, 0, 0,
        6112, 6113, 6114, 6115, 6116, 0, 0, 0, 6117, 6118, 6119, 6120, 6121, 0, 0, 0,
        6122, 6123, 6124, 6125, 6126, 0, 0, 0, 6127, 6128, 6129, 6130, 6131, 0, 0, 0,
        6132, 6133, 6134, 6135, 6136, 0, 0, 0, 6137, 6138, 6139, 6140, 6141, 0, 0, 0,
        6142, 6143, 6144, 6148, 6149, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        6150, 6151, 6152, 6153, 6154, 6193, 6194, 6195, 6196, 6197, 6198, 6199, 6200, 6201, 6202, 6203,
        6204, 6205, 6206, 6207, 6208, 6270, 6271, 6272, 6334, 6335, 6336, 6398, 6399, 6400, 6462, 6463,
        6464, 6526, 6527, 6528, 6590, 6591, 6592, 6654, 6655, 6656, 6718, 6719, 6720, 6782, 6783, 6784,
        6846, 6847, 6848, 6910, 6911, 6912, 12754, 12755, 12756, 12757, 12758, 12759, 12760, 12761, 12762, 12763,
    ];
    /// w43: the host `(piece, 64-word block)` of 64-word block `b` of piece 1.
    pub const fn rel1_dst(b: usize) -> Option<(usize, usize)> {
        let e = REL1[b] as usize;
        if e == 0 { None } else { Some(((e - 1) >> 10, (e - 1) & 1023)) }
    }
    const fn lane_of(k: usize) -> usize {
        match piece_lane(k) {
            Some(l) => l,
            None => panic!("a host piece has a lane"),
        }
    }
    pub const fn com_pos(c: usize, y: usize) -> Option<usize> {
        if !fs6::params::B_SWAP {
            return Some(com_base(c) + y);
        }
        let k = y >> 16;
        if !fs6::params::B_W44 {
            // l35: pieces 0 and 14 use lanes 29 and 31, pieces 1..13 lanes 33..45
            return if k == COM_SWAP_EMPTY {
                None
            } else {
                let lane = match k { 0 => 29, 14 => 31, _ => 32 + k };
                Some((y & 0xFFFF) + (c << 16) + (lane << 17))
            };
        }
        if let Some(lane) = piece_lane(k) {
            return Some((y & 0xFFFF) + (c << 16) + (lane << 17));
        }
        if fs6::params::B_W43 && k == 1 {
            return match rel1_dst((y >> 6) & 1023) {
                Some((hk, hb)) => Some((y & 63) + (hb << 6) + (c << 16) + (lane_of(hk) << 17)),
                None => None,
            };
        }
        match rel_dst(k, (y >> 10) & 63) {
            Some((hk, hb)) => Some((y & 1023) + (hb << 10) + (c << 16) + (lane_of(hk) << 17)),
            None => None,
        }
    }
    /// The signature prefixes start at block 30 of each copy's half of piece 2 (2048 aligned words, 1194 used).
    /// (l35: halfway into each copy of piece 7, with a `2^16`-word window.)
    pub const SIG_LANE: usize = if fs6::params::B_W44 { (34 << 17) + (30 << 10) } else { (39 << 17) + (1 << 15) };
    /// The stream words from `2^17` that have a place: `2^11` (w44) or `2^16` (l35).
    pub const SIG_WINDOW: usize = if fs6::params::B_W44 { 1 << 11 } else { 1 << 16 };
    pub const fn stream_pos(c: usize, w: usize) -> Option<usize> {
        if !fs6::params::B_SWAP || w < (1 << 17) {
            Some(stream_base(c) + w)
        } else if w < (1 << 17) + SIG_WINDOW {
            Some(SIG_LANE + (c << 16) + (w - (1 << 17)))
        } else {
            None
        }
    }
    const _: () = assert!(lane_of(2) == 34 && SIG_LANE % (1 << 11) == 0 || !fs6::params::B_W44);
    // every target is distinct, below lane 44 and outside the traces (lanes 30 and 32)
    const _: () = {
        let mut i = 0;
        while i < 49 {
            assert!(REL_SRC[i].1 < 64 && REL_DST[i].1 < 64, "blocks lie inside one copy's half");
            assert!(piece_lane(REL_SRC[i].0).is_none() && piece_lane(REL_DST[i].0).is_some());
            assert!(!(REL_DST[i].0 == 2 && (REL_DST[i].1 == 30 || REL_DST[i].1 == 31)));
            let mut j = i + 1;
            while j < 49 {
                assert!(REL_DST[i].0 != REL_DST[j].0 || REL_DST[i].1 != REL_DST[j].1);
                j += 1;
            }
            i += 1;
        }
        let mut k = 0;
        while k < 16 {
            if let Some(l) = piece_lane(k) {
                assert!(l >= 29 && l < fs6::params::PB_L0_WORDS && l != 30 && l != 32);
                let mut k2 = k + 1;
                while k2 < 16 {
                    if let Some(l2) = piece_lane(k2) {
                        assert!(l != l2, "whole pieces have distinct lanes");
                    }
                    k2 += 1;
                }
            }
            k += 1;
        }
    };

    // w43: every piece-1 host is a distinct aligned 64-word block of a whole piece other than 1, outside w44's
    // 1024-word hosts and the signature blocks (piece 2, blocks 30 and 31)
    const _: () = {
        let mut used = [false; 16 * 1024];
        let mut b = 0;
        let mut n = 0;
        while b < 1024 {
            if let Some((hk, hb)) = rel1_dst(b) {
                assert!(hk < 16 && hb < 1024 && hk != 1);
                assert!(piece_lane(hk).is_some(), "a host piece has a lane");
                assert!(!(hk == 2 && (hb >> 4 == 30 || hb >> 4 == 31)), "not the signature blocks");
                let mut i = 0;
                while i < 49 {
                    assert!(!(REL_DST[i].0 == hk && REL_DST[i].1 == hb >> 4), "not a w44 host block");
                    i += 1;
                }
                assert!(!used[(hk << 10) | hb], "distinct hosts");
                used[(hk << 10) | hb] = true;
                n += 1;
            }
            b += 1;
        }
        assert!(!fs6::params::B_W43 || n == 649, "w43 moves all 649 referenced blocks of piece 1");
    };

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
}
