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

/// The parent's `P17` slot map (PR #46 and every revision since P17-freeze §3.3: 46 lanes, the tree's middle state in
/// slots 8–32). No proof of this build uses it; it is kept because the parent's circuit `Q`, which the R4 leaf
/// prototype embeds byte for byte, names stack words in it ([`t24::reloc`]).
pub const P17_PLACE_PARENT: Place = Place {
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

/// R4 T24 (leaf prototype): `P17` with no committed Keccak state. Raw words in slots 0–7; `Q`'s committed words (`T`,
/// a `2^20`-word block at a multiple of `2^20`) in 8–11; `SP` (`2^19` words at a multiple of `2^19`) in 12–13;
/// `STREAM` 14; `Y` 15; the mini-bus counts 16; `X` 17. 18 lanes: a level-0 row is 144 bytes.
pub const P17_PLACE: Place = Place {
    stack_log: 24,
    row_log: 18,
    lanes: 18,
    slot_stream: 14,
    stream_sig: 1 << 17,
    slot_sp: 12,
    slot_y: 15,
    mb_lo: at(16, 0, 18),
    mb_hi: at(17, 0, 18),
    x_base: at(17, 0, 18),
    slot_t: 8,
    t_slots: 4,
    stub_com: at(8, 0, 18),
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

// ---- tree batch (R2, `keccak_gkr::tree`): slots 0–7 raw words. R4 T24: no slot holds the middle state (the
// parent's `SLOT_TREE_MID = 8` is gone); the first slot after the raw words is `SLOT_TREE_END`.
pub const SLOT_TREE_IN: usize = 0;
pub const SLOT_TREE_END: usize = 8;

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
const _: () = assert!(LANES == 18 && SHAPE.lanes == 28 && ROW_LOG == SHAPE.log_blocks as usize + 1);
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
// (R4 T24 at `P17`: the raw words, `T`, `SP`, `STREAM`, `Y`, the counts, `X`)
const _: () = assert!(ordered(&if SHAPE.log_blocks == 17 {
    [
        (0, idx(SLOT_TREE_END, 0)),
        (STUB_COM, STUB_COM + (1 << 20)),
        (idx(SLOT_SP, 0), idx(SLOT_SP, 0) + (1 << SP_MU)),
        (idx(SLOT_STREAM, 0), idx(SLOT_STREAM + 1, 0)),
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
// R4 T24: the literal offsets above are the parent's (`P17_PLACE_PARENT`); the prototype's are
// T 2·2^20, SP 6·2^19 (selector 6 on 5 bits), STREAM 14·2^18, `sB = 2^17`, Y 15·2^18 (lane index 15·32),
// counts 16·2^18, X 17·2^18, and the lanes end at 18·2^18.
const _: () = assert!(
    SHAPE.log_blocks != 17
        || (idx(SLOT_STREAM, 0) == 14 << 18
            && STREAM_SIG == 131_072
            && idx(SLOT_SP, 0) == 6 << 19
            && SP_OFF == 6
            && STACK_LOG - SP_MU == 5
            && STUB_COM == 2 << 20
            && idx(SLOT_Y, 0) == 15 << 18
            && y_off(0) == 15 * 32
            && MB_LO == 16 << 18
            && PLACE.x_base == 17 << 18
            && LANES == 18)
);
const _: () = assert!({
    let p = P17_PLACE_PARENT;
    at(p.slot_stream, 0, 18) == 8_650_752 && at(p.slot_sp, 0, 18) == 17 << 19 && p.stub_com == 9 << 20
        && at(p.slot_y, 0, 18) == 10_485_760 && p.mb_lo == 41 << 18 && p.x_base == 42 << 18
});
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
pub mod t24 {
    use super::{P17_PLACE as N, P17_PLACE_PARENT as P};
    /// The slot of this build that holds what the parent keeps in slot `old`: a raw-word slot (0–7) is itself; none
    /// for a middle-state slot (8–32) or a zero lane.
    pub const fn slot(old: usize) -> Option<usize> {
        if old < super::SLOT_TREE_END {
            Some(old)
        } else if old == P.slot_stream {
            Some(N.slot_stream)
        } else if old >= P.slot_sp && old < P.slot_sp + 2 {
            Some(N.slot_sp + (old - P.slot_sp))
        } else if old >= P.slot_t && old < P.slot_t + P.t_slots {
            Some(N.slot_t + (old - P.slot_t))
        } else if old == P.slot_y {
            Some(N.slot_y)
        } else if old == P.mb_lo >> P.row_log {
            Some(N.mb_lo >> N.row_log)
        } else if old == P.x_base >> P.row_log {
            Some(N.x_base >> N.row_log)
        } else {
            None
        }
    }
    /// The stack word of this build for the parent's stack word `i`. Panics on a word of a slot with no image.
    pub fn reloc(i: usize) -> usize {
        let (s, w) = (i >> P.row_log, i & ((1 << P.row_log) - 1));
        match slot(s) {
            Some(t) => (t << N.row_log) + w,
            None => panic!("T24: the parent's stack word {i} (slot {s}) has no place in the 18-lane layout"),
        }
    }
    /// [`reloc`] of the aligned block `[off, off + len)` (`len` a power of two, `off` a multiple of it): its image
    /// is one aligned block of the same length.
    pub fn reloc_block(off: usize, len: usize) -> usize {
        let to = reloc(off);
        assert!(len.is_power_of_two() && off % len == 0 && to % len == 0, "T24: block {off}+{len} loses its alignment");
        assert_eq!(reloc(off + len - 1), to + len - 1, "T24: block {off}+{len} maps onto one run");
        to
    }
    // every image slot is distinct, inside the lanes, and the three multi-slot blocks keep their alignment
    const _: () = assert!(N.lanes == 18 && N.row_log == P.row_log && N.stack_log == P.stack_log && N.stream_sig == P.stream_sig);
    const _: () = assert!((N.slot_t << N.row_log) % (1 << 20) == 0 && (N.slot_sp << N.row_log) % (1 << 19) == 0);
    const _: () = assert!({
        let mut seen = [false; 64];
        let mut s = 0;
        let mut ok = true;
        let mut n = 0;
        while s < 64 {
            if let Some(t) = slot(s) {
                ok = ok && t < N.lanes && !seen[t] && (s < super::SLOT_TREE_END) == (t < super::SLOT_TREE_END);
                seen[t] = true;
                n += 1;
            }
            s += 1;
        }
        // a bijection onto the 18 lanes
        ok && n == N.lanes
    });
}

/// Shape B's stack (`D = 3, S = 8` multi-segment sponge GKR with tight spare-slot packing):
/// `M = 23`, slots of `2^18`, 26 committed lanes (slot 25 is a committed zero lane).
/// `SP` occupies slots `0..16` (256 sub-slots of `2^14`): active Keccak states in `0..200`,
/// with `Y` (`200..225`), `counts` (`225`), `X` (`228..232`), and `STREAM_0` (`240..256` = slot 15)
/// packed inside `SP`'s spare sub-slots; `com_0` in `16..20`, `com_1` in `20..24`, `STREAM_1` in `24`.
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
    pub const RESULT_RUNS: [(usize, usize, usize); 2616] = [
        (11, 325760, 321664), (10, 331392, 331456), (5, 295208, 295210), (4, 325707, 321611), (4, 360448, 360448),
        (5, 295212, 295214), (4, 296576, 296577), (4, 360448, 360448), (5, 295216, 295218), (4, 296578, 296579),
        (4, 360448, 360448), (5, 295220, 295222), (4, 296580, 296581), (4, 360448, 360448), (5, 295224, 295226),
        (4, 296582, 296583), (4, 360448, 360448), (5, 295228, 295230), (4, 296584, 296585), (4, 360448, 360448),
        (5, 295232, 295234), (4, 296586, 296587), (4, 360448, 360448), (5, 295236, 295238), (4, 296588, 296589),
        (4, 360448, 360448), (5, 295240, 295242), (4, 296590, 296591), (4, 360448, 360448), (5, 295244, 295246),
        (4, 296592, 296593), (4, 360448, 360448), (5, 295248, 295250), (4, 296594, 296595), (4, 360448, 360448),
        (5, 295252, 295254), (4, 296596, 296597), (4, 360448, 360448), (5, 295256, 295258), (4, 296598, 296599),
        (4, 360448, 360448), (5, 295260, 295262), (4, 296600, 296601), (4, 360448, 360448), (7, 305568, 305576),
        (12, 325888, 321792), (13, 326144, 322048), (10, 331520, 331584), (9, 325728, 321632), (7, 305584, 305592),
        (6, 325708, 321612), (5, 295264, 295266), (5, 360448, 360448), (8, 360448, 360448), (11, 360448, 360448),
        (12, 360448, 360448), (13, 360448, 360448), (13, 266752, 250368), (10, 331648, 331712), (9, 307968, 308000),
        (9, 360448, 360448), (11, 360448, 360448), (12, 360448, 360448), (7, 305600, 305608), (7, 360448, 360448),
        (7, 305616, 305624), (7, 360448, 360448), (7, 305632, 305640), (7, 360448, 360448), (7, 305648, 305656),
        (7, 360448, 360448), (7, 305664, 305672), (7, 360448, 360448), (7, 305680, 305688), (7, 360448, 360448),
        (7, 305696, 305704), (7, 360448, 360448), (7, 305712, 305720), (7, 360448, 360448), (7, 305728, 305736),
        (7, 360448, 360448), (7, 305744, 305752), (7, 360448, 360448), (7, 305760, 305768), (7, 360448, 360448),
        (7, 305776, 305784), (7, 360448, 360448), (7, 305792, 305800), (7, 360448, 360448), (7, 305808, 305816),
        (7, 360448, 360448), (7, 305824, 305832), (7, 360448, 360448), (7, 305840, 305848), (7, 360448, 360448),
        (7, 305856, 305864), (7, 360448, 360448), (7, 305872, 305880), (7, 360448, 360448), (7, 305888, 305896),
        (7, 360448, 360448), (7, 305904, 305912), (7, 360448, 360448), (7, 305920, 305928), (7, 360448, 360448),
        (7, 305936, 305944), (7, 360448, 360448), (7, 305952, 305960), (7, 360448, 360448), (7, 305968, 305976),
        (7, 360448, 360448), (7, 305984, 305992), (7, 360448, 360448), (7, 306000, 306008), (7, 360448, 360448),
        (7, 306016, 306024), (7, 360448, 360448), (7, 306032, 306040), (7, 360448, 360448), (7, 306048, 306056),
        (7, 360448, 360448), (7, 306064, 306072), (7, 360448, 360448), (7, 306080, 306088), (7, 360448, 360448),
        (7, 306096, 306104), (7, 360448, 360448), (7, 306112, 306120), (7, 360448, 360448), (7, 306128, 306136),
        (7, 360448, 360448), (7, 306144, 306152), (7, 360448, 360448), (7, 306160, 306168), (7, 360448, 360448),
        (7, 306176, 306184), (7, 360448, 360448), (7, 306192, 306200), (7, 360448, 360448), (9, 360448, 360448),
        (11, 360448, 360448), (12, 360448, 360448), (5, 295268, 295270), (4, 296602, 296603), (4, 360448, 360448),
        (5, 295272, 295274), (4, 296604, 296605), (4, 360448, 360448), (5, 295276, 295278), (4, 296606, 296607),
        (4, 360448, 360448), (5, 295280, 295282), (4, 296608, 296609), (4, 360448, 360448), (5, 295284, 295286),
        (4, 296610, 296611), (4, 360448, 360448), (5, 295288, 295290), (4, 296612, 296613), (4, 360448, 360448),
        (5, 295292, 295294), (4, 296614, 296615), (4, 360448, 360448), (5, 295296, 295298), (4, 296616, 296617),
        (4, 360448, 360448), (5, 295300, 295302), (4, 296618, 296619), (4, 360448, 360448), (5, 295304, 295306),
        (4, 296620, 296621), (4, 360448, 360448), (5, 295308, 295310), (4, 296622, 296623), (4, 360448, 360448),
        (5, 295312, 295314), (4, 296624, 296625), (4, 360448, 360448), (5, 295316, 295318), (4, 296626, 296627),
        (4, 360448, 360448), (5, 295320, 295322), (4, 296628, 296629), (4, 360448, 360448), (5, 295324, 295326),
        (4, 296630, 296631), (4, 360448, 360448), (5, 295328, 295330), (4, 296632, 296633), (4, 360448, 360448),
        (5, 295332, 295334), (4, 296634, 296635), (4, 360448, 360448), (5, 295336, 295338), (4, 296636, 296637),
        (4, 360448, 360448), (5, 295340, 295342), (4, 296638, 296639), (4, 360448, 360448), (5, 295344, 295346),
        (4, 296640, 296641), (4, 360448, 360448), (5, 295348, 295350), (4, 296642, 296643), (4, 360448, 360448),
        (5, 295352, 295354), (4, 296644, 296645), (4, 360448, 360448), (5, 295356, 295358), (4, 296646, 296647),
        (4, 360448, 360448), (5, 295360, 295362), (4, 296648, 296649), (4, 360448, 360448), (5, 295364, 295366),
        (4, 296650, 296651), (4, 360448, 360448), (5, 295368, 295370), (4, 296652, 296653), (4, 360448, 360448),
        (5, 295372, 295374), (4, 296654, 296655), (4, 360448, 360448), (5, 295376, 295378), (4, 296656, 296657),
        (4, 360448, 360448), (5, 295380, 295382), (4, 296658, 296659), (4, 360448, 360448), (5, 295384, 295386),
        (4, 296660, 296661), (4, 360448, 360448), (5, 295388, 295390), (4, 296662, 296663), (4, 360448, 360448),
        (5, 295392, 295394), (4, 296664, 296665), (4, 360448, 360448), (5, 295396, 295398), (4, 296666, 296667),
        (4, 360448, 360448), (5, 295400, 295402), (4, 296668, 296669), (4, 360448, 360448), (5, 295404, 295406),
        (4, 296670, 296671), (4, 360448, 360448), (5, 295408, 295410), (4, 296672, 296673), (4, 360448, 360448),
        (5, 295412, 295414), (4, 296674, 296675), (4, 360448, 360448), (5, 295416, 295418), (4, 296676, 296677),
        (4, 360448, 360448), (5, 295420, 295422), (4, 296678, 296679), (4, 360448, 360448), (5, 295424, 295426),
        (4, 296680, 296681), (4, 360448, 360448), (5, 295428, 295430), (4, 296682, 296683), (4, 360448, 360448),
        (5, 295432, 295434), (4, 296684, 296685), (4, 360448, 360448), (5, 295436, 295438), (4, 296686, 296687),
        (4, 360448, 360448), (5, 295440, 295442), (4, 296688, 296689), (4, 360448, 360448), (5, 295444, 295446),
        (4, 296690, 296691), (4, 360448, 360448), (5, 295448, 295450), (4, 296692, 296693), (4, 360448, 360448),
        (5, 295452, 295454), (4, 296694, 296695), (4, 360448, 360448), (5, 295456, 295458), (4, 296696, 296697),
        (4, 360448, 360448), (5, 295460, 295462), (4, 296698, 296699), (4, 360448, 360448), (5, 295464, 295466),
        (4, 296700, 296701), (4, 360448, 360448), (5, 295468, 295470), (4, 296702, 296703), (4, 360448, 360448),
        (5, 295472, 295474), (4, 296704, 296705), (4, 360448, 360448), (5, 295476, 295478), (4, 296706, 296707),
        (4, 360448, 360448), (5, 295480, 295482), (4, 296708, 296709), (4, 360448, 360448), (5, 295484, 295486),
        (4, 296710, 296711), (4, 360448, 360448), (5, 295488, 295490), (4, 296712, 296713), (4, 360448, 360448),
        (5, 295492, 295494), (4, 296714, 296715), (4, 360448, 360448), (5, 295496, 295498), (4, 296716, 296717),
        (4, 360448, 360448), (5, 295500, 295502), (4, 296718, 296719), (4, 360448, 360448), (5, 295504, 295506),
        (4, 296720, 296721), (4, 360448, 360448), (5, 295508, 295510), (4, 296722, 296723), (4, 360448, 360448),
        (5, 295512, 295514), (4, 296724, 296725), (4, 360448, 360448), (5, 295516, 295518), (4, 296726, 296727),
        (4, 360448, 360448), (5, 295520, 295522), (4, 296728, 296729), (4, 360448, 360448), (5, 295524, 295526),
        (4, 296730, 296731), (4, 360448, 360448), (5, 295528, 295530), (4, 296732, 296733), (4, 360448, 360448),
        (5, 295532, 295534), (4, 296734, 296735), (4, 360448, 360448), (5, 295536, 295538), (4, 296736, 296737),
        (4, 360448, 360448), (5, 295540, 295542), (4, 296738, 296739), (4, 360448, 360448), (5, 295544, 295546),
        (4, 296740, 296741), (4, 360448, 360448), (5, 295548, 295550), (4, 296742, 296743), (4, 360448, 360448),
        (5, 295552, 295554), (4, 296744, 296745), (4, 360448, 360448), (5, 295556, 295558), (4, 296746, 296747),
        (4, 360448, 360448), (5, 295560, 295562), (4, 296748, 296749), (4, 360448, 360448), (5, 295564, 295566),
        (4, 296750, 296751), (4, 360448, 360448), (5, 295568, 295570), (4, 296752, 296753), (4, 360448, 360448),
        (5, 295572, 295574), (4, 296754, 296755), (4, 360448, 360448), (5, 295576, 295578), (4, 296756, 296757),
        (4, 360448, 360448), (5, 295580, 295582), (4, 296758, 296759), (4, 360448, 360448), (5, 295584, 295586),
        (4, 296760, 296761), (4, 360448, 360448), (5, 295588, 295590), (4, 296762, 296763), (4, 360448, 360448),
        (5, 295592, 295594), (4, 296764, 296765), (4, 360448, 360448), (5, 295596, 295598), (4, 296766, 296767),
        (4, 360448, 360448), (5, 295600, 295602), (4, 296768, 296769), (4, 360448, 360448), (5, 295604, 295606),
        (4, 296770, 296771), (4, 360448, 360448), (5, 295608, 295610), (4, 296772, 296773), (4, 360448, 360448),
        (5, 295612, 295614), (4, 296774, 296775), (4, 360448, 360448), (5, 295616, 295618), (4, 296776, 296777),
        (4, 360448, 360448), (5, 295620, 295622), (4, 296778, 296779), (4, 360448, 360448), (5, 295624, 295626),
        (4, 296780, 296781), (4, 360448, 360448), (5, 295628, 295630), (4, 296782, 296783), (4, 360448, 360448),
        (5, 295632, 295634), (4, 296784, 296785), (4, 360448, 360448), (5, 295636, 295638), (4, 296786, 296787),
        (4, 360448, 360448), (5, 295640, 295642), (4, 296788, 296789), (4, 360448, 360448), (5, 295644, 295646),
        (4, 296790, 296791), (4, 360448, 360448), (5, 295648, 295650), (4, 296792, 296793), (4, 360448, 360448),
        (5, 295652, 295654), (4, 296794, 296795), (4, 360448, 360448), (5, 295656, 295658), (4, 296796, 296797),
        (4, 360448, 360448), (5, 295660, 295662), (4, 296798, 296799), (4, 360448, 360448), (5, 295664, 295666),
        (4, 296800, 296801), (4, 360448, 360448), (5, 295668, 295670), (4, 296802, 296803), (4, 360448, 360448),
        (5, 295672, 295674), (4, 296804, 296805), (4, 360448, 360448), (5, 295676, 295678), (4, 296806, 296807),
        (4, 360448, 360448), (5, 295680, 295682), (4, 296808, 296809), (4, 360448, 360448), (5, 295684, 295686),
        (4, 296810, 296811), (4, 360448, 360448), (5, 295688, 295690), (4, 296812, 296813), (4, 360448, 360448),
        (5, 295692, 295694), (4, 296814, 296815), (4, 360448, 360448), (5, 295696, 295698), (4, 296816, 296817),
        (4, 360448, 360448), (5, 295700, 295702), (4, 296818, 296819), (4, 360448, 360448), (5, 295704, 295706),
        (4, 296820, 296821), (4, 360448, 360448), (5, 295708, 295710), (4, 296822, 296823), (4, 360448, 360448),
        (5, 295712, 295714), (4, 296824, 296825), (4, 360448, 360448), (5, 295716, 295718), (4, 296826, 296827),
        (4, 360448, 360448), (5, 295720, 295722), (4, 296828, 296829), (4, 360448, 360448), (7, 306208, 306216),
        (8, 325712, 321616), (9, 308032, 308064), (11, 235648, 343552), (10, 315392, 315456), (9, 308096, 308128),
        (8, 303744, 303760), (7, 306224, 306232), (5, 295724, 295726), (4, 296830, 296831), (4, 360448, 360448),
        (6, 360448, 360448), (12, 360448, 360448), (14, 360448, 360448), (12, 266496, 250112), (10, 315520, 315584),
        (4, 296832, 296833), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (9, 360448, 360448), (11, 360448, 360448), (12, 235776, 230656), (10, 315648, 315712),
        (4, 296834, 296835), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (9, 360448, 360448), (11, 360448, 360448), (12, 268288, 268544), (10, 315776, 315840),
        (4, 296836, 296837), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (9, 360448, 360448), (11, 360448, 360448), (12, 268800, 269056), (10, 315904, 315968),
        (9, 308160, 308192), (8, 303776, 303792), (7, 306240, 306248), (6, 301776, 301780), (5, 295728, 295730),
        (4, 296838, 296839), (4, 360448, 360448), (11, 360448, 360448), (11, 343680, 343808), (10, 316032, 316096),
        (9, 308224, 308256), (8, 303808, 303824), (5, 295732, 295734), (4, 296840, 296841), (4, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (11, 343936, 335872), (10, 316160, 316224), (9, 308288, 308320),
        (8, 303840, 303856), (5, 295736, 295738), (4, 296842, 296843), (4, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (11, 336000, 336128), (10, 316288, 316352), (9, 308352, 308384), (8, 303872, 303888),
        (5, 295740, 295742), (4, 296844, 296845), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (11, 336256, 336384), (10, 316416, 316480), (9, 308416, 308448), (8, 303904, 303920), (5, 295744, 295746),
        (4, 296846, 296847), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 336512, 336640),
        (10, 316544, 316608), (9, 308480, 308512), (8, 303936, 303952), (5, 295748, 295750), (4, 296848, 296849),
        (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 336768, 336896), (10, 316672, 316736),
        (9, 308544, 308576), (8, 303968, 303984), (5, 295752, 295754), (4, 296850, 296851), (4, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (11, 337024, 337152), (10, 316800, 316864), (9, 308608, 308640),
        (8, 304000, 304016), (5, 295756, 295758), (4, 296852, 296853), (4, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (11, 337280, 337408), (10, 316928, 316992), (9, 308672, 308704), (8, 304032, 304048),
        (5, 295760, 295762), (4, 296854, 296855), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (11, 337536, 337664), (10, 317056, 317120), (9, 308736, 308768), (8, 304064, 304080), (5, 295764, 295766),
        (4, 296856, 296857), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 337792, 337920),
        (10, 317184, 317248), (9, 308800, 308832), (8, 304096, 304112), (5, 295768, 295770), (4, 296858, 296859),
        (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 338048, 338176), (10, 317312, 317376),
        (9, 308864, 308896), (8, 304128, 304144), (5, 295772, 295774), (4, 296860, 296861), (4, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (11, 338304, 338432), (10, 317440, 317504), (9, 308928, 308960),
        (8, 304160, 304176), (5, 295776, 295778), (4, 296862, 296863), (4, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (11, 338560, 338688), (10, 317568, 317632), (9, 308992, 309024), (8, 304192, 304208),
        (5, 295780, 295782), (4, 296864, 296865), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (11, 338816, 338944), (10, 317696, 317760), (9, 309056, 309088), (8, 304224, 304240), (5, 295784, 295786),
        (4, 296866, 296867), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 339072, 339200),
        (10, 317824, 317888), (9, 309120, 309152), (8, 304256, 304272), (5, 295788, 295790), (4, 296868, 296869),
        (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 339328, 339456), (10, 317952, 318016),
        (9, 309184, 309216), (8, 304288, 304304), (5, 295792, 295794), (4, 296870, 296871), (4, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (11, 339584, 339712), (10, 318080, 318144), (9, 309248, 309280),
        (8, 304320, 304336), (5, 295796, 295798), (4, 296872, 296873), (4, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (11, 339840, 331776), (10, 318208, 318272), (9, 309312, 309344), (8, 304352, 304368),
        (5, 295800, 295802), (4, 296874, 296875), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (11, 331904, 332032), (10, 318336, 318400), (9, 309376, 309408), (8, 304384, 304400), (5, 295804, 295806),
        (4, 296876, 296877), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 332160, 332288),
        (10, 318464, 318528), (9, 309440, 309472), (8, 304416, 304432), (5, 295808, 295810), (4, 296878, 296879),
        (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 332416, 332544), (10, 318592, 318656),
        (9, 309504, 309536), (8, 304448, 304464), (5, 295812, 295814), (4, 296880, 296881), (4, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (11, 332672, 332800), (10, 318720, 318784), (9, 309568, 309600),
        (8, 304480, 304496), (5, 295816, 295818), (4, 296882, 296883), (4, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (11, 332928, 333056), (10, 318848, 318912), (9, 309632, 309664), (8, 304512, 304528),
        (5, 295820, 295822), (4, 296884, 296885), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (12, 269312, 269568), (12, 269824, 270080), (7, 306256, 306264), (6, 301784, 301788), (4, 296886, 296887),
        (4, 360448, 360448), (5, 360448, 360448), (8, 360448, 360448), (9, 360448, 360448), (10, 318976, 319040),
        (10, 319104, 319168), (5, 295824, 295826), (4, 296888, 296889), (4, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (8, 360448, 360448), (9, 360448, 360448), (8, 304544, 304560), (4, 296890, 296891),
        (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (8, 304576, 304592),
        (4, 296892, 296893), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (10, 319232, 319296), (10, 319360, 319424), (7, 306272, 306280), (6, 301792, 301796), (5, 295828, 295830),
        (4, 296894, 296895), (4, 360448, 360448), (8, 360448, 360448), (9, 360448, 360448), (11, 333184, 333312),
        (10, 311296, 311360), (6, 301800, 301804), (5, 295832, 295834), (5, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (9, 360448, 360448), (7, 306288, 306296), (7, 360448, 360448), (7, 306304, 306312),
        (7, 360448, 360448), (7, 306320, 306328), (7, 360448, 360448), (7, 306336, 306344), (7, 360448, 360448),
        (7, 306352, 306360), (7, 360448, 360448), (7, 306368, 306376), (7, 360448, 360448), (7, 306384, 306392),
        (7, 360448, 360448), (7, 306400, 306408), (7, 360448, 360448), (7, 306416, 306424), (7, 360448, 360448),
        (7, 306432, 306440), (7, 360448, 360448), (7, 306448, 306456), (7, 360448, 360448), (7, 306464, 306472),
        (7, 360448, 360448), (7, 306480, 306488), (7, 360448, 360448), (7, 306496, 306504), (7, 360448, 360448),
        (7, 306512, 306520), (7, 360448, 360448), (7, 306528, 306536), (7, 360448, 360448), (7, 306544, 306552),
        (7, 360448, 360448), (7, 306560, 306568), (7, 360448, 360448), (7, 306576, 306584), (7, 360448, 360448),
        (7, 306592, 306600), (7, 360448, 360448), (10, 360448, 360448), (11, 360448, 360448), (5, 295836, 295838),
        (4, 296896, 296897), (4, 360448, 360448), (5, 295840, 295842), (4, 296898, 296899), (4, 360448, 360448),
        (5, 295844, 295846), (4, 296900, 296901), (4, 360448, 360448), (5, 295848, 295850), (4, 296902, 296903),
        (4, 360448, 360448), (5, 295852, 295854), (4, 296904, 296905), (4, 360448, 360448), (5, 295856, 295858),
        (4, 296906, 296907), (4, 360448, 360448), (5, 295860, 295862), (4, 296908, 296909), (4, 360448, 360448),
        (5, 295864, 295866), (4, 296910, 296911), (4, 360448, 360448), (5, 295868, 295870), (4, 296912, 296913),
        (4, 360448, 360448), (5, 295872, 295874), (4, 296914, 296915), (4, 360448, 360448), (5, 295876, 295878),
        (4, 296916, 296917), (4, 360448, 360448), (5, 295880, 295882), (4, 296918, 296919), (4, 360448, 360448),
        (5, 295884, 295886), (4, 296920, 296921), (4, 360448, 360448), (5, 295888, 295890), (4, 296922, 296923),
        (4, 360448, 360448), (5, 295892, 295894), (4, 296924, 296925), (4, 360448, 360448), (5, 295896, 295898),
        (4, 296926, 296927), (4, 360448, 360448), (5, 295900, 295902), (4, 296928, 296929), (4, 360448, 360448),
        (5, 295904, 295906), (4, 296930, 296931), (4, 360448, 360448), (5, 295908, 295910), (4, 296932, 296933),
        (4, 360448, 360448), (5, 295912, 295914), (4, 296934, 296935), (4, 360448, 360448), (5, 295916, 295918),
        (4, 296936, 296937), (4, 360448, 360448), (5, 295920, 295922), (4, 296938, 296939), (4, 360448, 360448),
        (5, 295924, 295926), (4, 296940, 296941), (4, 360448, 360448), (5, 295928, 295930), (4, 296942, 296943),
        (4, 360448, 360448), (5, 295932, 295934), (4, 296944, 296945), (4, 360448, 360448), (5, 295936, 295938),
        (4, 296946, 296947), (4, 360448, 360448), (5, 295940, 295942), (4, 296948, 296949), (4, 360448, 360448),
        (5, 295944, 295946), (4, 296950, 296951), (4, 360448, 360448), (5, 295948, 295950), (4, 296952, 296953),
        (4, 360448, 360448), (5, 295952, 295954), (4, 296954, 296955), (4, 360448, 360448), (5, 295956, 295958),
        (4, 296956, 296957), (4, 360448, 360448), (5, 295960, 295962), (4, 296958, 296959), (4, 360448, 360448),
        (5, 295964, 295966), (4, 296960, 296961), (4, 360448, 360448), (5, 295968, 295970), (4, 296962, 296963),
        (4, 360448, 360448), (5, 295972, 295974), (4, 296964, 296965), (4, 360448, 360448), (5, 295976, 295978),
        (4, 296966, 296967), (4, 360448, 360448), (5, 295980, 295982), (4, 296968, 296969), (4, 360448, 360448),
        (5, 295984, 295986), (4, 296970, 296971), (4, 360448, 360448), (5, 295988, 295990), (4, 296972, 296973),
        (4, 360448, 360448), (5, 295992, 295994), (4, 296974, 296975), (4, 360448, 360448), (5, 295996, 295998),
        (4, 296976, 296977), (4, 360448, 360448), (5, 296000, 296002), (4, 296978, 296979), (4, 360448, 360448),
        (5, 296004, 296006), (4, 296980, 296981), (4, 360448, 360448), (5, 296008, 296010), (4, 296982, 296983),
        (4, 360448, 360448), (5, 296012, 296014), (4, 296984, 296985), (4, 360448, 360448), (5, 296016, 296018),
        (4, 296986, 296987), (4, 360448, 360448), (5, 296020, 296022), (4, 296988, 296989), (4, 360448, 360448),
        (5, 296024, 296026), (4, 296990, 296991), (4, 360448, 360448), (5, 296028, 296030), (4, 296992, 296993),
        (4, 360448, 360448), (5, 296032, 296034), (4, 296994, 296995), (4, 360448, 360448), (5, 296036, 296038),
        (4, 296996, 296997), (4, 360448, 360448), (5, 296040, 296042), (4, 296998, 296999), (4, 360448, 360448),
        (5, 296044, 296046), (4, 297000, 297001), (4, 360448, 360448), (5, 296048, 296050), (4, 297002, 297003),
        (4, 360448, 360448), (5, 296052, 296054), (4, 297004, 297005), (4, 360448, 360448), (5, 296056, 296058),
        (4, 297006, 297007), (4, 360448, 360448), (5, 296060, 296062), (4, 297008, 297009), (4, 360448, 360448),
        (5, 296064, 296066), (4, 297010, 297011), (4, 360448, 360448), (5, 296068, 296070), (4, 297012, 297013),
        (4, 360448, 360448), (5, 296072, 296074), (4, 297014, 297015), (4, 360448, 360448), (5, 296076, 296078),
        (4, 297016, 297017), (4, 360448, 360448), (5, 296080, 296082), (4, 297018, 297019), (4, 360448, 360448),
        (5, 296084, 296086), (4, 297020, 297021), (4, 360448, 360448), (5, 296088, 296090), (4, 297022, 297023),
        (4, 360448, 360448), (5, 296092, 296094), (4, 297024, 297025), (4, 360448, 360448), (5, 296096, 296098),
        (4, 297026, 297027), (4, 360448, 360448), (5, 296100, 296102), (4, 297028, 297029), (4, 360448, 360448),
        (5, 296104, 296106), (4, 297030, 297031), (4, 360448, 360448), (5, 296108, 296110), (4, 297032, 297033),
        (4, 360448, 360448), (5, 296112, 296114), (4, 297034, 297035), (4, 360448, 360448), (5, 296116, 296118),
        (4, 297036, 297037), (4, 360448, 360448), (5, 296120, 296122), (4, 297038, 297039), (4, 360448, 360448),
        (5, 296124, 296126), (4, 297040, 297041), (4, 360448, 360448), (5, 296128, 296130), (4, 297042, 297043),
        (4, 360448, 360448), (5, 296132, 296134), (4, 297044, 297045), (4, 360448, 360448), (5, 296136, 296138),
        (4, 297046, 297047), (4, 360448, 360448), (5, 296140, 296142), (4, 297048, 297049), (4, 360448, 360448),
        (5, 296144, 296146), (4, 297050, 297051), (4, 360448, 360448), (7, 306608, 306616), (10, 311424, 311488),
        (11, 333440, 333568), (11, 333696, 333824), (10, 311552, 311616), (9, 309696, 309728), (8, 304608, 304624),
        (4, 297052, 297053), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (11, 333952, 334080), (10, 311680, 311744), (9, 309760, 309792), (8, 304640, 304656), (4, 297054, 297055),
        (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 334208, 334336),
        (10, 311808, 311872), (9, 309824, 309856), (8, 304672, 304688), (4, 297056, 297057), (4, 360448, 360448),
        (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 334464, 334592), (10, 311936, 312000),
        (9, 309888, 309920), (8, 304704, 304720), (4, 297058, 297059), (4, 360448, 360448), (5, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (11, 334720, 334848), (10, 312064, 312128), (9, 309952, 309984),
        (8, 304736, 304752), (4, 297060, 297061), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (11, 334976, 335104), (10, 312192, 312256), (9, 310016, 310048), (8, 304768, 304784),
        (4, 297062, 297063), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (11, 335232, 335360), (10, 312320, 312384), (9, 310080, 310112), (8, 304800, 304816), (4, 297064, 297065),
        (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 335488, 335616),
        (10, 312448, 312512), (9, 310144, 310176), (8, 304832, 304848), (4, 297066, 297067), (4, 360448, 360448),
        (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 335744, 327680), (10, 312576, 312640),
        (9, 310208, 310240), (8, 304864, 304880), (4, 297068, 297069), (4, 360448, 360448), (5, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (11, 327808, 327936), (10, 312704, 312768), (9, 310272, 310304),
        (8, 304896, 304912), (4, 297070, 297071), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (11, 328064, 328192), (10, 312832, 312896), (9, 310336, 310368), (8, 304928, 304944),
        (4, 297072, 297073), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (10, 312960, 313024), (8, 304960, 304976), (6, 301808, 301812), (4, 297074, 297075), (4, 360448, 360448),
        (5, 360448, 360448), (7, 360448, 360448), (8, 304992, 305008), (6, 301816, 301820), (4, 297076, 297077),
        (4, 360448, 360448), (5, 360448, 360448), (7, 360448, 360448), (11, 328320, 328448), (14, 326656, 322560),
        (10, 313088, 313152), (9, 310400, 310432), (7, 306624, 306632), (5, 296148, 296150), (4, 297078, 297079),
        (4, 360448, 360448), (6, 360448, 360448), (7, 306640, 306648), (5, 296152, 296154), (4, 297080, 297081),
        (4, 360448, 360448), (6, 360448, 360448), (11, 328576, 328704), (8, 305024, 305040), (7, 306656, 306664),
        (5, 296156, 296158), (5, 360448, 360448), (6, 360448, 360448), (9, 360448, 360448), (10, 360448, 360448),
        (11, 360448, 360448), (10, 313216, 313280), (9, 310464, 310496), (8, 305056, 305072), (7, 306672, 306680),
        (4, 297082, 297083), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (10, 313344, 313408),
        (9, 310528, 310560), (8, 305088, 305104), (7, 306688, 306696), (4, 297084, 297085), (4, 360448, 360448),
        (5, 360448, 360448), (6, 360448, 360448), (7, 306704, 306712), (6, 301824, 301828), (6, 360448, 360448),
        (8, 360448, 360448), (9, 360448, 360448), (10, 360448, 360448), (11, 360448, 360448), (11, 328832, 328960),
        (9, 310592, 310624), (9, 360448, 360448), (10, 360448, 360448), (7, 306720, 306728), (7, 360448, 360448),
        (7, 306736, 306744), (7, 360448, 360448), (7, 306752, 306760), (7, 360448, 360448), (7, 306768, 306776),
        (7, 360448, 360448), (7, 306784, 306792), (7, 360448, 360448), (7, 306800, 306808), (7, 360448, 360448),
        (7, 306816, 306824), (7, 360448, 360448), (7, 306832, 306840), (7, 360448, 360448), (7, 306848, 306856),
        (7, 360448, 360448), (7, 306864, 306872), (7, 360448, 360448), (9, 360448, 360448), (10, 360448, 360448),
        (12, 251904, 252160), (10, 313472, 313536), (9, 310656, 310688), (8, 305120, 305136), (5, 296160, 296162),
        (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (10, 313600, 313664), (6, 301832, 301836),
        (4, 297086, 297087), (4, 360448, 360448), (5, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448),
        (9, 360448, 360448), (11, 329088, 329216), (7, 306880, 306888), (7, 360448, 360448), (7, 306896, 306904),
        (7, 360448, 360448), (7, 306912, 306920), (7, 360448, 360448), (7, 306928, 306936), (7, 360448, 360448),
        (7, 306944, 306952), (7, 360448, 360448), (7, 306960, 306968), (7, 360448, 360448), (7, 306976, 306984),
        (7, 360448, 360448), (7, 306992, 307000), (7, 360448, 360448), (12, 252416, 252672), (12, 252928, 253184),
        (10, 313728, 313792), (9, 310720, 310752), (8, 305152, 305168), (7, 307008, 307016), (6, 301840, 301844),
        (5, 296164, 296166), (5, 360448, 360448), (11, 360448, 360448), (11, 329344, 329472), (10, 313856, 313920),
        (8, 305184, 305200), (5, 296168, 296170), (4, 297088, 297089), (4, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (9, 360448, 360448), (11, 329600, 329728), (10, 313984, 314048), (8, 305216, 305232),
        (5, 296172, 296174), (4, 297090, 297091), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (9, 360448, 360448), (10, 314112, 314176), (9, 310784, 310816), (7, 307024, 307032), (6, 301848, 301852),
        (5, 296176, 296178), (4, 297092, 297093), (4, 360448, 360448), (8, 305248, 305264), (11, 360448, 360448),
        (12, 360448, 360448), (7, 307040, 307048), (6, 301856, 301860), (4, 297094, 297095), (4, 360448, 360448),
        (5, 360448, 360448), (7, 307056, 307064), (6, 301864, 301868), (4, 297096, 297097), (4, 360448, 360448),
        (5, 360448, 360448), (7, 307072, 307080), (6, 301872, 301876), (4, 297098, 297099), (4, 360448, 360448),
        (5, 360448, 360448), (7, 307088, 307096), (6, 301880, 301884), (4, 297100, 297101), (4, 360448, 360448),
        (5, 360448, 360448), (7, 307104, 307112), (6, 301888, 301892), (4, 297102, 297103), (4, 360448, 360448),
        (5, 360448, 360448), (7, 307120, 307128), (6, 301896, 301900), (4, 297104, 297105), (4, 360448, 360448),
        (5, 360448, 360448), (7, 307136, 307144), (6, 301904, 301908), (4, 297106, 297107), (4, 360448, 360448),
        (5, 360448, 360448), (7, 307152, 307160), (6, 301912, 301916), (4, 297108, 297109), (4, 360448, 360448),
        (5, 360448, 360448), (7, 307168, 307176), (6, 301920, 301924), (4, 297110, 297111), (4, 360448, 360448),
        (5, 360448, 360448), (7, 307184, 307192), (6, 301928, 301932), (4, 297112, 297113), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299008, 299016), (6, 301936, 301940), (4, 297114, 297115), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299024, 299032), (6, 301944, 301948), (4, 297116, 297117), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299040, 299048), (6, 301952, 301956), (4, 297118, 297119), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299056, 299064), (6, 301960, 301964), (4, 297120, 297121), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299072, 299080), (6, 301968, 301972), (4, 297122, 297123), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299088, 299096), (6, 301976, 301980), (4, 297124, 297125), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299104, 299112), (6, 301984, 301988), (4, 297126, 297127), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299120, 299128), (6, 301992, 301996), (4, 297128, 297129), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299136, 299144), (6, 302000, 302004), (4, 297130, 297131), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299152, 299160), (6, 302008, 302012), (4, 297132, 297133), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299168, 299176), (6, 302016, 302020), (4, 297134, 297135), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299184, 299192), (6, 302024, 302028), (4, 297136, 297137), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299200, 299208), (6, 302032, 302036), (4, 297138, 297139), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299216, 299224), (6, 302040, 302044), (4, 297140, 297141), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299232, 299240), (6, 302048, 302052), (4, 297142, 297143), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299248, 299256), (6, 302056, 302060), (4, 297144, 297145), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299264, 299272), (6, 302064, 302068), (4, 297146, 297147), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299280, 299288), (6, 302072, 302076), (4, 297148, 297149), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299296, 299304), (6, 302080, 302084), (4, 297150, 297151), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299312, 299320), (6, 302088, 302092), (4, 297152, 297153), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299328, 299336), (6, 302096, 302100), (4, 297154, 297155), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299344, 299352), (6, 302104, 302108), (4, 297156, 297157), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299360, 299368), (6, 302112, 302116), (4, 297158, 297159), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299376, 299384), (6, 302120, 302124), (4, 297160, 297161), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299392, 299400), (6, 302128, 302132), (4, 297162, 297163), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299408, 299416), (6, 302136, 302140), (4, 297164, 297165), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299424, 299432), (6, 302144, 302148), (4, 297166, 297167), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299440, 299448), (6, 302152, 302156), (4, 297168, 297169), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299456, 299464), (6, 302160, 302164), (4, 297170, 297171), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299472, 299480), (6, 302168, 302172), (4, 297172, 297173), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299488, 299496), (6, 302176, 302180), (4, 297174, 297175), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299504, 299512), (6, 302184, 302188), (4, 297176, 297177), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299520, 299528), (6, 302192, 302196), (4, 297178, 297179), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299536, 299544), (6, 302200, 302204), (4, 297180, 297181), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299552, 299560), (6, 302208, 302212), (4, 297182, 297183), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299568, 299576), (6, 302216, 302220), (4, 297184, 297185), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299584, 299592), (6, 302224, 302228), (4, 297186, 297187), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299600, 299608), (6, 302232, 302236), (4, 297188, 297189), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299616, 299624), (6, 302240, 302244), (4, 297190, 297191), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299632, 299640), (6, 302248, 302252), (4, 297192, 297193), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299648, 299656), (6, 302256, 302260), (4, 297194, 297195), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299664, 299672), (6, 302264, 302268), (4, 297196, 297197), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299680, 299688), (6, 302272, 302276), (4, 297198, 297199), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299696, 299704), (6, 302280, 302284), (4, 297200, 297201), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299712, 299720), (6, 302288, 302292), (4, 297202, 297203), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299728, 299736), (6, 302296, 302300), (4, 297204, 297205), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299744, 299752), (6, 302304, 302308), (4, 297206, 297207), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299760, 299768), (6, 302312, 302316), (4, 297208, 297209), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299776, 299784), (6, 302320, 302324), (4, 297210, 297211), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299792, 299800), (6, 302328, 302332), (4, 297212, 297213), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299808, 299816), (6, 302336, 302340), (4, 297214, 297215), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299824, 299832), (6, 302344, 302348), (4, 297216, 297217), (4, 360448, 360448),
        (5, 360448, 360448), (7, 299840, 299848), (6, 302352, 302356), (4, 297218, 297219), (4, 360448, 360448),
        (5, 360448, 360448), (8, 360448, 360448), (7, 299856, 299864), (5, 296180, 296182), (5, 360448, 360448),
        (6, 360448, 360448), (7, 299872, 299880), (5, 296184, 296186), (5, 360448, 360448), (6, 360448, 360448),
        (7, 299888, 299896), (5, 296188, 296190), (5, 360448, 360448), (6, 360448, 360448), (7, 299904, 299912),
        (5, 296192, 296194), (5, 360448, 360448), (6, 360448, 360448), (7, 299920, 299928), (5, 296196, 296198),
        (5, 360448, 360448), (6, 360448, 360448), (7, 299936, 299944), (5, 296200, 296202), (5, 360448, 360448),
        (6, 360448, 360448), (7, 299952, 299960), (5, 296204, 296206), (5, 360448, 360448), (6, 360448, 360448),
        (7, 299968, 299976), (5, 296208, 296210), (5, 360448, 360448), (6, 360448, 360448), (7, 299984, 299992),
        (5, 296212, 296214), (5, 360448, 360448), (6, 360448, 360448), (7, 300000, 300008), (5, 296216, 296218),
        (5, 360448, 360448), (6, 360448, 360448), (7, 300016, 300024), (5, 296220, 296222), (5, 360448, 360448),
        (6, 360448, 360448), (7, 300032, 300040), (5, 296224, 296226), (5, 360448, 360448), (6, 360448, 360448),
        (10, 314240, 314304), (8, 305280, 305296), (6, 302360, 302364), (4, 297220, 297221), (4, 360448, 360448),
        (5, 360448, 360448), (7, 360448, 360448), (9, 360448, 360448), (10, 360448, 360448), (11, 360448, 360448),
        (13, 360448, 360448), (7, 300048, 300056), (6, 302368, 302372), (4, 297222, 297223), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300064, 300072), (6, 302376, 302380), (4, 297224, 297225), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300080, 300088), (6, 302384, 302388), (4, 297226, 297227), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300096, 300104), (6, 302392, 302396), (4, 297228, 297229), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300112, 300120), (6, 302400, 302404), (4, 297230, 297231), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300128, 300136), (6, 302408, 302412), (4, 297232, 297233), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300144, 300152), (6, 302416, 302420), (4, 297234, 297235), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300160, 300168), (6, 302424, 302428), (4, 297236, 297237), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300176, 300184), (6, 302432, 302436), (4, 297238, 297239), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300192, 300200), (6, 302440, 302444), (4, 297240, 297241), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300208, 300216), (6, 302448, 302452), (4, 297242, 297243), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300224, 300232), (6, 302456, 302460), (4, 297244, 297245), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300240, 300248), (6, 302464, 302468), (4, 297246, 297247), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300256, 300264), (6, 302472, 302476), (4, 297248, 297249), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300272, 300280), (6, 302480, 302484), (4, 297250, 297251), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300288, 300296), (6, 302488, 302492), (4, 297252, 297253), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300304, 300312), (6, 302496, 302500), (4, 297254, 297255), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300320, 300328), (6, 302504, 302508), (4, 297256, 297257), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300336, 300344), (6, 302512, 302516), (4, 297258, 297259), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300352, 300360), (6, 302520, 302524), (4, 297260, 297261), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300368, 300376), (6, 302528, 302532), (4, 297262, 297263), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300384, 300392), (6, 302536, 302540), (4, 297264, 297265), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300400, 300408), (6, 302544, 302548), (4, 297266, 297267), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300416, 300424), (6, 302552, 302556), (4, 297268, 297269), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300432, 300440), (6, 302560, 302564), (4, 297270, 297271), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300448, 300456), (6, 302568, 302572), (4, 297272, 297273), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300464, 300472), (6, 302576, 302580), (4, 297274, 297275), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300480, 300488), (6, 302584, 302588), (4, 297276, 297277), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300496, 300504), (6, 302592, 302596), (4, 297278, 297279), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300512, 300520), (6, 302600, 302604), (4, 297280, 297281), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300528, 300536), (6, 302608, 302612), (4, 297282, 297283), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300544, 300552), (6, 302616, 302620), (4, 297284, 297285), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300560, 300568), (6, 302624, 302628), (4, 297286, 297287), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300576, 300584), (6, 302632, 302636), (4, 297288, 297289), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300592, 300600), (6, 302640, 302644), (4, 297290, 297291), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300608, 300616), (6, 302648, 302652), (4, 297292, 297293), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300624, 300632), (6, 302656, 302660), (4, 297294, 297295), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300640, 300648), (6, 302664, 302668), (4, 297296, 297297), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300656, 300664), (6, 302672, 302676), (4, 297298, 297299), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300672, 300680), (6, 302680, 302684), (4, 297300, 297301), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300688, 300696), (6, 302688, 302692), (4, 297302, 297303), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300704, 300712), (6, 302696, 302700), (4, 297304, 297305), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300720, 300728), (6, 302704, 302708), (4, 297306, 297307), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300736, 300744), (6, 302712, 302716), (4, 297308, 297309), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300752, 300760), (6, 302720, 302724), (4, 297310, 297311), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300768, 300776), (6, 302728, 302732), (4, 297312, 297313), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300784, 300792), (6, 302736, 302740), (4, 297314, 297315), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300800, 300808), (6, 302744, 302748), (4, 297316, 297317), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300816, 300824), (6, 302752, 302756), (4, 297318, 297319), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300832, 300840), (6, 302760, 302764), (4, 297320, 297321), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300848, 300856), (6, 302768, 302772), (4, 297322, 297323), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300864, 300872), (6, 302776, 302780), (4, 297324, 297325), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300880, 300888), (6, 302784, 302788), (4, 297326, 297327), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300896, 300904), (6, 302792, 302796), (4, 297328, 297329), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300912, 300920), (6, 302800, 302804), (4, 297330, 297331), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300928, 300936), (6, 302808, 302812), (4, 297332, 297333), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300944, 300952), (6, 302816, 302820), (4, 297334, 297335), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300960, 300968), (6, 302824, 302828), (4, 297336, 297337), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300976, 300984), (6, 302832, 302836), (4, 297338, 297339), (4, 360448, 360448),
        (5, 360448, 360448), (7, 300992, 301000), (6, 302840, 302844), (4, 297340, 297341), (4, 360448, 360448),
        (5, 360448, 360448), (7, 301008, 301016), (6, 302848, 302852), (4, 297342, 297343), (4, 360448, 360448),
        (5, 360448, 360448), (7, 301024, 301032), (6, 302856, 302860), (4, 297344, 297345), (4, 360448, 360448),
        (5, 360448, 360448), (7, 301040, 301048), (6, 302864, 302868), (4, 297346, 297347), (4, 360448, 360448),
        (5, 360448, 360448), (8, 360448, 360448), (7, 301056, 301064), (5, 296228, 296230), (5, 360448, 360448),
        (6, 360448, 360448), (7, 301072, 301080), (5, 296232, 296234), (5, 360448, 360448), (6, 360448, 360448),
        (7, 301088, 301096), (5, 296236, 296238), (5, 360448, 360448), (6, 360448, 360448), (7, 301104, 301112),
        (5, 296240, 296242), (5, 360448, 360448), (6, 360448, 360448), (7, 301120, 301128), (5, 296244, 296246),
        (5, 360448, 360448), (6, 360448, 360448), (7, 301136, 301144), (5, 296248, 296250), (5, 360448, 360448),
        (6, 360448, 360448), (7, 301152, 301160), (5, 296252, 296254), (5, 360448, 360448), (6, 360448, 360448),
        (7, 301168, 301176), (5, 296256, 296258), (5, 360448, 360448), (6, 360448, 360448), (7, 301184, 301192),
        (5, 296260, 296262), (5, 360448, 360448), (6, 360448, 360448), (7, 301200, 301208), (5, 296264, 296266),
        (5, 360448, 360448), (6, 360448, 360448), (7, 301216, 301224), (5, 296268, 296270), (5, 360448, 360448),
        (6, 360448, 360448), (7, 301232, 301240), (5, 296272, 296274), (5, 360448, 360448), (6, 360448, 360448),
        (7, 301248, 301256), (5, 296276, 296278), (5, 360448, 360448), (6, 360448, 360448), (7, 301264, 301272),
        (5, 296280, 296282), (5, 360448, 360448), (6, 360448, 360448), (7, 301280, 301288), (5, 296284, 296286),
        (5, 360448, 360448), (6, 360448, 360448), (7, 301296, 301304), (5, 296288, 296290), (5, 360448, 360448),
        (6, 360448, 360448), (7, 301312, 301320), (5, 296292, 296294), (5, 360448, 360448), (6, 360448, 360448),
        (7, 301328, 301336), (5, 296296, 296298), (5, 360448, 360448), (6, 360448, 360448), (7, 301344, 301352),
        (5, 296300, 296302), (5, 360448, 360448), (6, 360448, 360448), (7, 301360, 301368), (5, 296304, 296306),
        (5, 360448, 360448), (6, 360448, 360448), (7, 301376, 301384), (5, 296308, 296310), (5, 360448, 360448),
        (6, 360448, 360448), (7, 301392, 301400), (5, 296312, 296314), (5, 360448, 360448), (6, 360448, 360448),
        (7, 301408, 301416), (5, 296316, 296318), (5, 360448, 360448), (6, 360448, 360448), (7, 301424, 301432),
        (5, 296320, 296322), (5, 360448, 360448), (6, 360448, 360448), (7, 301440, 301448), (5, 296324, 296326),
        (5, 360448, 360448), (6, 360448, 360448), (7, 301456, 301464), (5, 296328, 296330), (5, 360448, 360448),
        (6, 360448, 360448), (4, 297348, 297349), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (8, 360448, 360448), (7, 301472, 301480), (6, 302872, 302876), (4, 297350, 297351),
        (4, 360448, 360448), (5, 360448, 360448), (7, 301488, 301496), (6, 302880, 302884), (4, 297352, 297353),
        (4, 360448, 360448), (5, 360448, 360448), (9, 310848, 310880), (8, 305312, 305328), (7, 301504, 301512),
        (6, 302888, 302892), (4, 297354, 297355), (4, 360448, 360448), (5, 360448, 360448), (9, 360448, 360448),
        (10, 360448, 360448), (11, 360448, 360448), (9, 310912, 310944), (6, 302896, 302900), (5, 296332, 296334),
        (5, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448), (9, 310976, 311008), (6, 302904, 302908),
        (5, 296336, 296338), (5, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448), (9, 311040, 311072),
        (6, 302912, 302916), (5, 296340, 296342), (5, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448),
        (4, 297356, 297357), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (9, 360448, 360448), (10, 314368, 314432), (7, 301520, 301528), (6, 302920, 302924),
        (6, 360448, 360448), (8, 360448, 360448), (9, 360448, 360448), (10, 314496, 314560), (7, 301536, 301544),
        (6, 302928, 302932), (6, 360448, 360448), (8, 360448, 360448), (9, 360448, 360448), (10, 314624, 314688),
        (7, 301552, 301560), (6, 302936, 302940), (6, 360448, 360448), (8, 360448, 360448), (9, 360448, 360448),
        (10, 314752, 314816), (7, 301568, 301576), (6, 302944, 302948), (6, 360448, 360448), (8, 360448, 360448),
        (9, 360448, 360448), (9, 311104, 311136), (6, 302952, 302956), (6, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (10, 360448, 360448), (11, 360448, 360448), (9, 311168, 311200), (6, 302960, 302964),
        (5, 296344, 296346), (5, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448), (9, 311232, 311264),
        (6, 302968, 302972), (5, 296348, 296350), (5, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448),
        (9, 303104, 303136), (6, 302976, 302980), (5, 296352, 296354), (5, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (9, 303168, 303200), (6, 302984, 302988), (5, 296356, 296358), (5, 360448, 360448),
        (7, 360448, 360448), (8, 360448, 360448), (4, 297358, 297359), (4, 360448, 360448), (5, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448), (7, 301584, 301592), (6, 302992, 302996),
        (4, 297360, 297361), (4, 360448, 360448), (5, 360448, 360448), (7, 301600, 301608), (6, 303000, 303004),
        (4, 297362, 297363), (4, 360448, 360448), (5, 360448, 360448), (7, 301616, 301624), (5, 296360, 296362),
        (5, 360448, 360448), (6, 360448, 360448), (8, 360448, 360448), (7, 301632, 301640), (5, 296364, 296366),
        (5, 360448, 360448), (6, 360448, 360448), (7, 301648, 301656), (5, 296368, 296370), (5, 360448, 360448),
        (6, 360448, 360448), (11, 329856, 329984), (12, 253440, 253696), (11, 330112, 330240), (9, 303232, 303264),
        (5, 296372, 296374), (4, 297364, 297365), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (10, 314880, 314944), (12, 231424, 231680), (12, 231936, 232192), (9, 303296, 303328),
        (8, 305344, 305360), (6, 303008, 303012), (5, 296376, 296378), (4, 297366, 297367), (4, 360448, 360448),
        (7, 360448, 360448), (10, 360448, 360448), (11, 360448, 360448), (6, 303016, 303020), (5, 296380, 296382),
        (4, 297368, 297369), (4, 360448, 360448), (6, 303024, 303028), (5, 296384, 296386), (4, 297370, 297371),
        (4, 360448, 360448), (6, 303032, 303036), (5, 296388, 296390), (4, 297372, 297373), (4, 360448, 360448),
        (6, 303040, 303044), (5, 296392, 296394), (4, 297374, 297375), (4, 360448, 360448), (6, 303048, 303052),
        (5, 296396, 296398), (4, 297376, 297377), (4, 360448, 360448), (6, 303056, 303060), (5, 296400, 296402),
        (4, 297378, 297379), (4, 360448, 360448), (6, 303064, 303068), (5, 296404, 296406), (4, 297380, 297381),
        (4, 360448, 360448), (6, 303072, 303076), (5, 296408, 296410), (4, 297382, 297383), (4, 360448, 360448),
        (6, 303080, 303084), (5, 296412, 296414), (4, 297384, 297385), (4, 360448, 360448), (6, 303088, 303092),
        (5, 296416, 296418), (4, 297386, 297387), (4, 360448, 360448), (6, 303096, 303100), (5, 296420, 296422),
        (4, 297388, 297389), (4, 360448, 360448), (6, 294912, 294916), (5, 296424, 296426), (4, 297390, 297391),
        (4, 360448, 360448), (6, 294920, 294924), (5, 296428, 296430), (4, 297392, 297393), (4, 360448, 360448),
        (6, 294928, 294932), (5, 296432, 296434), (4, 297394, 297395), (4, 360448, 360448), (6, 294936, 294940),
        (5, 296436, 296438), (4, 297396, 297397), (4, 360448, 360448), (6, 294944, 294948), (5, 296440, 296442),
        (4, 297398, 297399), (4, 360448, 360448), (6, 294952, 294956), (5, 296444, 296446), (4, 297400, 297401),
        (4, 360448, 360448), (6, 294960, 294964), (5, 296448, 296450), (4, 297402, 297403), (4, 360448, 360448),
        (6, 294968, 294972), (5, 296452, 296454), (4, 297404, 297405), (4, 360448, 360448), (6, 294976, 294980),
        (5, 296456, 296458), (4, 297406, 297407), (4, 360448, 360448), (6, 294984, 294988), (5, 296460, 296462),
        (4, 297408, 297409), (4, 360448, 360448), (6, 294992, 294996), (5, 296464, 296466), (4, 297410, 297411),
        (4, 360448, 360448), (6, 295000, 295004), (5, 296468, 296470), (4, 297412, 297413), (4, 360448, 360448),
        (6, 295008, 295012), (5, 296472, 296474), (4, 297414, 297415), (4, 360448, 360448), (6, 295016, 295020),
        (5, 296476, 296478), (4, 297416, 297417), (4, 360448, 360448), (6, 295024, 295028), (5, 296480, 296482),
        (4, 297418, 297419), (4, 360448, 360448), (6, 295032, 295036), (5, 296484, 296486), (4, 297420, 297421),
        (4, 360448, 360448), (6, 295040, 295044), (5, 296488, 296490), (4, 297422, 297423), (4, 360448, 360448),
        (6, 295048, 295052), (5, 296492, 296494), (4, 297424, 297425), (4, 360448, 360448), (6, 295056, 295060),
        (5, 296496, 296498), (4, 297426, 297427), (4, 360448, 360448), (6, 295064, 295068), (5, 296500, 296502),
        (4, 297428, 297429), (4, 360448, 360448), (6, 295072, 295076), (5, 296504, 296506), (4, 297430, 297431),
        (4, 360448, 360448), (6, 295080, 295084), (5, 296508, 296510), (4, 297432, 297433), (4, 360448, 360448),
        (6, 295088, 295092), (5, 296512, 296514), (4, 297434, 297435), (4, 360448, 360448), (6, 295096, 295100),
        (5, 296516, 296518), (4, 297436, 297437), (4, 360448, 360448), (6, 295104, 295108), (5, 296520, 296522),
        (4, 297438, 297439), (4, 360448, 360448), (6, 295112, 295116), (5, 296524, 296526), (4, 297440, 297441),
        (4, 360448, 360448), (6, 295120, 295124), (5, 296528, 296530), (4, 297442, 297443), (4, 360448, 360448),
        (8, 305376, 305392), (10, 315008, 315072), (11, 330368, 330496), (12, 232448, 232704), (10, 315136, 315200),
        (8, 305408, 305424), (7, 301664, 301672), (7, 360448, 360448), (9, 360448, 360448), (11, 360448, 360448),
        (13, 360448, 360448), (16, 237568, 241664), (16, 253952, 258048), (16, 270336, 274432), (16, 278528, 282624),
        (14, 267264, 250880), (14, 290816, 291840), (13, 292864, 293376), (12, 232960, 233216), (9, 303360, 303392),
        (7, 301680, 301688), (5, 296532, 296534), (4, 297444, 297445), (4, 360448, 360448), (6, 360448, 360448),
        (8, 360448, 360448), (10, 360448, 360448), (8, 305440, 305456), (4, 297446, 297447), (4, 360448, 360448),
        (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (9, 360448, 360448), (5, 296536, 296538),
        (4, 297448, 297449), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448),
        (5, 296540, 296542), (4, 297450, 297451), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (5, 296544, 296546), (5, 290352, 290354), (6, 290336, 290340), (7, 290240, 290248),
        (4, 290364, 290365), (4, 297452, 297453), (5, 296548, 296550), (6, 295128, 295132), (7, 301696, 301704),
        (9, 303424, 303456), (10, 315264, 315328), (11, 330624, 330752), (9, 303488, 303520), (7, 301712, 301720),
        (6, 295136, 295140), (5, 296552, 296554), (4, 297454, 297455), (4, 360448, 360448), (8, 360448, 360448),
        (10, 360448, 360448), (11, 360448, 360448), (12, 339968, 340224), (6, 295144, 295148), (6, 360448, 360448),
        (7, 360448, 360448), (8, 360448, 360448), (9, 360448, 360448), (10, 360448, 360448), (11, 360448, 360448),
        (11, 288256, 288384), (8, 290048, 290064), (7, 290256, 290264), (7, 360448, 360448), (9, 289536, 289568),
        (9, 289600, 289632), (8, 290080, 290096), (8, 360448, 360448), (9, 289664, 289696), (7, 290272, 290280),
        (7, 360448, 360448), (8, 360448, 360448), (9, 289728, 289760), (9, 360448, 360448), (11, 360448, 360448),
        (13, 236032, 230912), (12, 286720, 286976), (12, 340480, 340736), (13, 324608, 325120), (13, 319488, 320000),
        (12, 340992, 341248), (12, 287232, 287488), (13, 293888, 294400), (11, 288512, 288640), (9, 303552, 303584),
        (6, 295152, 295156), (5, 296556, 296558), (5, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448),
        (10, 360448, 360448), (12, 341504, 341760), (14, 236544, 323584), (12, 342016, 342272), (11, 288768, 288896),
        (10, 360448, 360448), (10, 289024, 289088), (12, 287744, 288000), (12, 342528, 342784), (13, 320512, 321024),
        (10, 307200, 307264), (9, 289792, 289824), (9, 360448, 360448), (9, 289856, 289888), (9, 360448, 360448),
        (10, 360448, 360448), (10, 289152, 289216), (10, 307328, 307392), (11, 330880, 331008), (12, 343040, 343296),
        (10, 307456, 307520), (10, 289280, 289344), (9, 289920, 289952), (8, 360448, 360448), (8, 290112, 290128),
        (10, 289408, 289472), (11, 331136, 331264), (10, 307584, 307648), (9, 303616, 303648), (8, 305472, 305488),
        (8, 290144, 290160), (5, 290356, 290358), (4, 290366, 290367), (4, 360448, 360448), (5, 290360, 290362),
        (4, 290368, 290369), (4, 360448, 360448), (7, 290288, 290296), (8, 360448, 360448), (9, 289984, 290016),
        (10, 307712, 307776), (10, 307840, 307904), (8, 305504, 305520), (8, 290176, 290192), (7, 290304, 290312),
        (6, 290344, 290348), (6, 295160, 295164), (8, 290208, 290224), (7, 290320, 290328), (7, 301728, 301736),
        (8, 305536, 305552), (9, 303680, 303712), (7, 301744, 301752), (6, 295168, 295172), (6, 360448, 360448),
        (5, 360448, 360448), (5, 296560, 296562), (6, 295176, 295180), (7, 301760, 301768), (6, 295184, 295188),
        (5, 296564, 296566), (5, 360448, 360448), (5, 360448, 360448), (4, 360448, 360448), (4, 297456, 297457),
        (6, 295192, 295196), (6, 295200, 295204), (4, 297458, 297459), (4, 360448, 360448), (5, 296568, 296570),
        (4, 297460, 297461), (4, 360448, 360448), (5, 296572, 296574), (4, 297462, 297463), (4, 360448, 360448),
        (5, 360448, 360448), (11, 360448, 360448), (12, 360448, 360448), (13, 360448, 360448), (14, 360448, 360448),
        (15, 360448, 360448),
    ];

    pub const PAGE_LOG: usize = 4;
    pub const TRACE_TAIL_PAGE: usize = 4352;
    const LANE_PAGES: usize = 1 << (17 - PAGE_LOG);
    const fn result_pages() -> [[usize; 2]; 65536] {
        let mut pages = [[0; 2]; 65536];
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
    static RESULT_PAGES: [[usize; 2]; 65536] = result_pages();

    /// C36: the first destination page of the zero lanes 41..=45. A run of `RESULT_RUNS` whose destination lies
    /// there holds no referenced word; its words have no place (Lean `Lvm6NodeBView.comDead`: the copy's view reads
    /// zero, and the region weight has no term for them).
    pub const DEAD_PAGE: usize = 42 * LANE_PAGES;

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
