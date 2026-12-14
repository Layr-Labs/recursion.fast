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
    pub const RESULT_RUNS: [(usize, usize, usize); 2583] = [
        (11, 325760, 321664), (10, 314496, 314560), (5, 294760, 294762), (4, 325707, 321611), (4, 360448, 360448),
        (5, 294764, 294766), (4, 287936, 287937), (4, 360448, 360448), (5, 294768, 294770), (4, 287938, 287939),
        (4, 360448, 360448), (5, 294772, 294774), (4, 287940, 287941), (4, 360448, 360448), (5, 294776, 294778),
        (4, 287942, 287943), (4, 360448, 360448), (5, 294780, 294782), (4, 287944, 287945), (4, 360448, 360448),
        (5, 294784, 294786), (4, 287946, 287947), (4, 360448, 360448), (5, 294788, 294790), (4, 287948, 287949),
        (4, 360448, 360448), (5, 294792, 294794), (4, 287950, 287951), (4, 360448, 360448), (5, 294796, 294798),
        (4, 287952, 287953), (4, 360448, 360448), (5, 294800, 294802), (4, 287954, 287955), (4, 360448, 360448),
        (5, 294804, 294806), (4, 287956, 287957), (4, 360448, 360448), (5, 294808, 294810), (4, 287958, 287959),
        (4, 360448, 360448), (5, 294812, 294814), (4, 287960, 287961), (4, 360448, 360448), (7, 296928, 296936),
        (12, 325888, 321792), (13, 326144, 322048), (10, 314624, 314688), (9, 325728, 321632), (7, 296944, 296952),
        (6, 325708, 321612), (5, 294816, 294818), (5, 360448, 360448), (8, 360448, 360448), (11, 360448, 360448),
        (12, 360448, 360448), (13, 360448, 360448), (13, 266752, 250368), (10, 314752, 314816), (9, 299008, 299040),
        (9, 360448, 360448), (11, 360448, 360448), (12, 360448, 360448), (7, 296960, 296968), (7, 360448, 360448),
        (7, 296976, 296984), (7, 360448, 360448), (7, 296992, 297000), (7, 360448, 360448), (7, 297008, 297016),
        (7, 360448, 360448), (7, 297024, 297032), (7, 360448, 360448), (7, 297040, 297048), (7, 360448, 360448),
        (7, 297056, 297064), (7, 360448, 360448), (7, 297072, 297080), (7, 360448, 360448), (7, 297088, 297096),
        (7, 360448, 360448), (7, 297104, 297112), (7, 360448, 360448), (7, 297120, 297128), (7, 360448, 360448),
        (7, 297136, 297144), (7, 360448, 360448), (7, 297152, 297160), (7, 360448, 360448), (7, 297168, 297176),
        (7, 360448, 360448), (7, 297184, 297192), (7, 360448, 360448), (7, 297200, 297208), (7, 360448, 360448),
        (7, 297216, 297224), (7, 360448, 360448), (7, 297232, 297240), (7, 360448, 360448), (7, 297248, 297256),
        (7, 360448, 360448), (7, 297264, 297272), (7, 360448, 360448), (7, 297280, 297288), (7, 360448, 360448),
        (7, 297296, 297304), (7, 360448, 360448), (7, 297312, 297320), (7, 360448, 360448), (7, 297328, 297336),
        (7, 360448, 360448), (7, 297344, 297352), (7, 360448, 360448), (7, 297360, 297368), (7, 360448, 360448),
        (7, 297376, 297384), (7, 360448, 360448), (7, 297392, 297400), (7, 360448, 360448), (7, 297408, 297416),
        (7, 360448, 360448), (7, 297424, 297432), (7, 360448, 360448), (7, 297440, 297448), (7, 360448, 360448),
        (7, 297456, 297464), (7, 360448, 360448), (7, 297472, 297480), (7, 360448, 360448), (7, 297488, 297496),
        (7, 360448, 360448), (7, 297504, 297512), (7, 360448, 360448), (7, 297520, 297528), (7, 360448, 360448),
        (7, 297536, 297544), (7, 360448, 360448), (7, 297552, 297560), (7, 360448, 360448), (9, 360448, 360448),
        (11, 360448, 360448), (12, 360448, 360448), (5, 294820, 294822), (4, 287962, 287963), (4, 360448, 360448),
        (5, 294824, 294826), (4, 287964, 287965), (4, 360448, 360448), (5, 294828, 294830), (4, 287966, 287967),
        (4, 360448, 360448), (5, 294832, 294834), (4, 287968, 287969), (4, 360448, 360448), (5, 294836, 294838),
        (4, 287970, 287971), (4, 360448, 360448), (5, 294840, 294842), (4, 287972, 287973), (4, 360448, 360448),
        (5, 294844, 294846), (4, 287974, 287975), (4, 360448, 360448), (5, 294848, 294850), (4, 287976, 287977),
        (4, 360448, 360448), (5, 294852, 294854), (4, 287978, 287979), (4, 360448, 360448), (5, 294856, 294858),
        (4, 287980, 287981), (4, 360448, 360448), (5, 294860, 294862), (4, 287982, 287983), (4, 360448, 360448),
        (5, 294864, 294866), (4, 287984, 287985), (4, 360448, 360448), (5, 294868, 294870), (4, 287986, 287987),
        (4, 360448, 360448), (5, 294872, 294874), (4, 287988, 287989), (4, 360448, 360448), (5, 294876, 294878),
        (4, 287990, 287991), (4, 360448, 360448), (5, 294880, 294882), (4, 287992, 287993), (4, 360448, 360448),
        (5, 294884, 294886), (4, 287994, 287995), (4, 360448, 360448), (5, 294888, 294890), (4, 287996, 287997),
        (4, 360448, 360448), (5, 294892, 294894), (4, 287998, 287999), (4, 360448, 360448), (5, 294896, 294898),
        (4, 288000, 288001), (4, 360448, 360448), (5, 294900, 294902), (4, 288002, 288003), (4, 360448, 360448),
        (5, 294904, 294906), (4, 288004, 288005), (4, 360448, 360448), (5, 294908, 294910), (4, 288006, 288007),
        (4, 360448, 360448), (5, 286720, 286722), (4, 288008, 288009), (4, 360448, 360448), (5, 286724, 286726),
        (4, 288010, 288011), (4, 360448, 360448), (5, 286728, 286730), (4, 288012, 288013), (4, 360448, 360448),
        (5, 286732, 286734), (4, 288014, 288015), (4, 360448, 360448), (5, 286736, 286738), (4, 288016, 288017),
        (4, 360448, 360448), (5, 286740, 286742), (4, 288018, 288019), (4, 360448, 360448), (5, 286744, 286746),
        (4, 288020, 288021), (4, 360448, 360448), (5, 286748, 286750), (4, 288022, 288023), (4, 360448, 360448),
        (5, 286752, 286754), (4, 288024, 288025), (4, 360448, 360448), (5, 286756, 286758), (4, 288026, 288027),
        (4, 360448, 360448), (5, 286760, 286762), (4, 288028, 288029), (4, 360448, 360448), (5, 286764, 286766),
        (4, 288030, 288031), (4, 360448, 360448), (5, 286768, 286770), (4, 288032, 288033), (4, 360448, 360448),
        (5, 286772, 286774), (4, 288034, 288035), (4, 360448, 360448), (5, 286776, 286778), (4, 288036, 288037),
        (4, 360448, 360448), (5, 286780, 286782), (4, 288038, 288039), (4, 360448, 360448), (5, 286784, 286786),
        (4, 288040, 288041), (4, 360448, 360448), (5, 286788, 286790), (4, 288042, 288043), (4, 360448, 360448),
        (5, 286792, 286794), (4, 288044, 288045), (4, 360448, 360448), (5, 286796, 286798), (4, 288046, 288047),
        (4, 360448, 360448), (5, 286800, 286802), (4, 288048, 288049), (4, 360448, 360448), (5, 286804, 286806),
        (4, 288050, 288051), (4, 360448, 360448), (5, 286808, 286810), (4, 288052, 288053), (4, 360448, 360448),
        (5, 286812, 286814), (4, 288054, 288055), (4, 360448, 360448), (5, 286816, 286818), (4, 288056, 288057),
        (4, 360448, 360448), (5, 286820, 286822), (4, 288058, 288059), (4, 360448, 360448), (5, 286824, 286826),
        (4, 288060, 288061), (4, 360448, 360448), (5, 286828, 286830), (4, 288062, 288063), (4, 360448, 360448),
        (5, 286832, 286834), (4, 288064, 288065), (4, 360448, 360448), (5, 286836, 286838), (4, 288066, 288067),
        (4, 360448, 360448), (5, 286840, 286842), (4, 288068, 288069), (4, 360448, 360448), (5, 286844, 286846),
        (4, 288070, 288071), (4, 360448, 360448), (5, 286848, 286850), (4, 288072, 288073), (4, 360448, 360448),
        (5, 286852, 286854), (4, 288074, 288075), (4, 360448, 360448), (5, 286856, 286858), (4, 288076, 288077),
        (4, 360448, 360448), (5, 286860, 286862), (4, 288078, 288079), (4, 360448, 360448), (5, 286864, 286866),
        (4, 288080, 288081), (4, 360448, 360448), (5, 286868, 286870), (4, 288082, 288083), (4, 360448, 360448),
        (5, 286872, 286874), (4, 288084, 288085), (4, 360448, 360448), (5, 286876, 286878), (4, 288086, 288087),
        (4, 360448, 360448), (5, 286880, 286882), (4, 288088, 288089), (4, 360448, 360448), (5, 286884, 286886),
        (4, 288090, 288091), (4, 360448, 360448), (5, 286888, 286890), (4, 288092, 288093), (4, 360448, 360448),
        (5, 286892, 286894), (4, 288094, 288095), (4, 360448, 360448), (5, 286896, 286898), (4, 288096, 288097),
        (4, 360448, 360448), (5, 286900, 286902), (4, 288098, 288099), (4, 360448, 360448), (5, 286904, 286906),
        (4, 288100, 288101), (4, 360448, 360448), (5, 286908, 286910), (4, 288102, 288103), (4, 360448, 360448),
        (5, 286912, 286914), (4, 288104, 288105), (4, 360448, 360448), (5, 286916, 286918), (4, 288106, 288107),
        (4, 360448, 360448), (5, 286920, 286922), (4, 288108, 288109), (4, 360448, 360448), (5, 286924, 286926),
        (4, 288110, 288111), (4, 360448, 360448), (5, 286928, 286930), (4, 288112, 288113), (4, 360448, 360448),
        (5, 286932, 286934), (4, 288114, 288115), (4, 360448, 360448), (5, 286936, 286938), (4, 288116, 288117),
        (4, 360448, 360448), (5, 286940, 286942), (4, 288118, 288119), (4, 360448, 360448), (5, 286944, 286946),
        (4, 288120, 288121), (4, 360448, 360448), (5, 286948, 286950), (4, 288122, 288123), (4, 360448, 360448),
        (5, 286952, 286954), (4, 288124, 288125), (4, 360448, 360448), (5, 286956, 286958), (4, 288126, 288127),
        (4, 360448, 360448), (5, 286960, 286962), (4, 288128, 288129), (4, 360448, 360448), (5, 286964, 286966),
        (4, 288130, 288131), (4, 360448, 360448), (5, 286968, 286970), (4, 288132, 288133), (4, 360448, 360448),
        (5, 286972, 286974), (4, 288134, 288135), (4, 360448, 360448), (5, 286976, 286978), (4, 288136, 288137),
        (4, 360448, 360448), (5, 286980, 286982), (4, 288138, 288139), (4, 360448, 360448), (5, 286984, 286986),
        (4, 288140, 288141), (4, 360448, 360448), (5, 286988, 286990), (4, 288142, 288143), (4, 360448, 360448),
        (5, 286992, 286994), (4, 288144, 288145), (4, 360448, 360448), (5, 286996, 286998), (4, 288146, 288147),
        (4, 360448, 360448), (5, 287000, 287002), (4, 288148, 288149), (4, 360448, 360448), (5, 287004, 287006),
        (4, 288150, 288151), (4, 360448, 360448), (5, 287008, 287010), (4, 288152, 288153), (4, 360448, 360448),
        (5, 287012, 287014), (4, 288154, 288155), (4, 360448, 360448), (5, 287016, 287018), (4, 288156, 288157),
        (4, 360448, 360448), (5, 287020, 287022), (4, 288158, 288159), (4, 360448, 360448), (5, 287024, 287026),
        (4, 288160, 288161), (4, 360448, 360448), (5, 287028, 287030), (4, 288162, 288163), (4, 360448, 360448),
        (5, 287032, 287034), (4, 288164, 288165), (4, 360448, 360448), (5, 287036, 287038), (4, 288166, 288167),
        (4, 360448, 360448), (5, 287040, 287042), (4, 288168, 288169), (4, 360448, 360448), (5, 287044, 287046),
        (4, 288170, 288171), (4, 360448, 360448), (5, 287048, 287050), (4, 288172, 288173), (4, 360448, 360448),
        (5, 287052, 287054), (4, 288174, 288175), (4, 360448, 360448), (5, 287056, 287058), (4, 288176, 288177),
        (4, 360448, 360448), (5, 287060, 287062), (4, 288178, 288179), (4, 360448, 360448), (5, 287064, 287066),
        (4, 288180, 288181), (4, 360448, 360448), (5, 287068, 287070), (4, 288182, 288183), (4, 360448, 360448),
        (5, 287072, 287074), (4, 288184, 288185), (4, 360448, 360448), (5, 287076, 287078), (4, 288186, 288187),
        (4, 360448, 360448), (5, 287080, 287082), (4, 288188, 288189), (4, 360448, 360448), (7, 297568, 297576),
        (8, 325712, 321616), (9, 299072, 299104), (11, 235648, 334336), (10, 314880, 314944), (9, 299136, 299168),
        (8, 295104, 295120), (7, 297584, 297592), (5, 287084, 287086), (4, 288190, 288191), (4, 360448, 360448),
        (6, 360448, 360448), (12, 360448, 360448), (14, 360448, 360448), (12, 266496, 250112), (10, 315008, 315072),
        (4, 288192, 288193), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (9, 360448, 360448), (11, 360448, 360448), (12, 235776, 230656), (10, 315136, 315200),
        (4, 288194, 288195), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (9, 360448, 360448), (11, 360448, 360448), (12, 340992, 341248), (10, 315264, 315328),
        (4, 288196, 288197), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (9, 360448, 360448), (11, 360448, 360448), (12, 341504, 341760), (10, 307200, 307264),
        (9, 299200, 299232), (8, 295136, 295152), (7, 297600, 297608), (6, 293152, 293156), (5, 287088, 287090),
        (4, 288198, 288199), (4, 360448, 360448), (11, 360448, 360448), (11, 334464, 334592), (10, 307328, 307392),
        (9, 299264, 299296), (8, 295168, 295184), (5, 287092, 287094), (4, 288200, 288201), (4, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (11, 334720, 334848), (10, 307456, 307520), (9, 299328, 299360),
        (8, 295200, 295216), (5, 287096, 287098), (4, 288202, 288203), (4, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (11, 334976, 335104), (10, 307584, 307648), (9, 299392, 299424), (8, 295232, 295248),
        (5, 287100, 287102), (4, 288204, 288205), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (11, 335232, 335360), (10, 307712, 307776), (9, 299456, 299488), (8, 295264, 295280), (5, 287104, 287106),
        (4, 288206, 288207), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 335488, 335616),
        (10, 307840, 307904), (9, 299520, 299552), (8, 295296, 295312), (5, 287108, 287110), (4, 288208, 288209),
        (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 335744, 327680), (10, 307968, 308032),
        (9, 299584, 299616), (8, 295328, 295344), (5, 287112, 287114), (4, 288210, 288211), (4, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (11, 327808, 327936), (10, 308096, 308160), (9, 299648, 299680),
        (8, 295360, 295376), (5, 287116, 287118), (4, 288212, 288213), (4, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (11, 328064, 328192), (10, 308224, 308288), (9, 299712, 299744), (8, 295392, 295408),
        (5, 287120, 287122), (4, 288214, 288215), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (11, 328320, 328448), (10, 308352, 308416), (9, 299776, 299808), (8, 295424, 295440), (5, 287124, 287126),
        (4, 288216, 288217), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 328576, 328704),
        (10, 308480, 308544), (9, 299840, 299872), (8, 295456, 295472), (5, 287128, 287130), (4, 288218, 288219),
        (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 328832, 328960), (10, 308608, 308672),
        (9, 299904, 299936), (8, 295488, 295504), (5, 287132, 287134), (4, 288220, 288221), (4, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (11, 329088, 329216), (10, 308736, 308800), (9, 299968, 300000),
        (8, 295520, 295536), (5, 287136, 287138), (4, 288222, 288223), (4, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (11, 329344, 329472), (10, 308864, 308928), (9, 300032, 300064), (8, 295552, 295568),
        (5, 287140, 287142), (4, 288224, 288225), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (11, 329600, 329728), (10, 308992, 309056), (9, 300096, 300128), (8, 295584, 295600), (5, 287144, 287146),
        (4, 288226, 288227), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 329856, 329984),
        (10, 309120, 309184), (9, 300160, 300192), (8, 295616, 295632), (5, 287148, 287150), (4, 288228, 288229),
        (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 330112, 330240), (10, 309248, 309312),
        (9, 300224, 300256), (8, 295648, 295664), (5, 287152, 287154), (4, 288230, 288231), (4, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (11, 330368, 330496), (10, 309376, 309440), (9, 300288, 300320),
        (8, 295680, 295696), (5, 287156, 287158), (4, 288232, 288233), (4, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (11, 330624, 330752), (10, 309504, 309568), (9, 300352, 300384), (8, 295712, 295728),
        (5, 287160, 287162), (4, 288234, 288235), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (11, 330880, 331008), (10, 309632, 309696), (9, 300416, 300448), (8, 295744, 295760), (5, 287164, 287166),
        (4, 288236, 288237), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 331136, 331264),
        (10, 309760, 309824), (9, 300480, 300512), (8, 295776, 295792), (5, 287168, 287170), (4, 288238, 288239),
        (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 331392, 331520), (10, 309888, 309952),
        (9, 300544, 300576), (8, 295808, 295824), (5, 287172, 287174), (4, 288240, 288241), (4, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (11, 331648, 315392), (10, 310016, 310080), (9, 300608, 300640),
        (8, 295840, 295856), (5, 287176, 287178), (4, 288242, 288243), (4, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (11, 315520, 315648), (10, 310144, 310208), (9, 300672, 300704), (8, 295872, 295888),
        (5, 287180, 287182), (4, 288244, 288245), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (12, 342016, 342272), (12, 342528, 342784), (7, 297616, 297624), (6, 293160, 293164), (4, 288246, 288247),
        (4, 360448, 360448), (5, 360448, 360448), (8, 360448, 360448), (9, 360448, 360448), (10, 310272, 310336),
        (10, 310400, 310464), (5, 287184, 287186), (4, 288248, 288249), (4, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (8, 360448, 360448), (9, 360448, 360448), (8, 295904, 295920), (4, 288250, 288251),
        (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (8, 295936, 295952),
        (4, 288252, 288253), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (10, 310528, 310592), (10, 310656, 310720), (7, 297632, 297640), (6, 293168, 293172), (5, 287188, 287190),
        (4, 288254, 288255), (4, 360448, 360448), (8, 360448, 360448), (9, 360448, 360448), (11, 315776, 315904),
        (10, 310784, 310848), (6, 293176, 293180), (5, 287192, 287194), (5, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (9, 360448, 360448), (7, 297648, 297656), (7, 360448, 360448), (7, 297664, 297672),
        (7, 360448, 360448), (7, 297680, 297688), (7, 360448, 360448), (7, 297696, 297704), (7, 360448, 360448),
        (7, 297712, 297720), (7, 360448, 360448), (7, 297728, 297736), (7, 360448, 360448), (7, 297744, 297752),
        (7, 360448, 360448), (7, 297760, 297768), (7, 360448, 360448), (7, 297776, 297784), (7, 360448, 360448),
        (7, 297792, 297800), (7, 360448, 360448), (7, 297808, 297816), (7, 360448, 360448), (7, 297824, 297832),
        (7, 360448, 360448), (7, 297840, 297848), (7, 360448, 360448), (7, 297856, 297864), (7, 360448, 360448),
        (7, 297872, 297880), (7, 360448, 360448), (7, 297888, 297896), (7, 360448, 360448), (7, 297904, 297912),
        (7, 360448, 360448), (7, 297920, 297928), (7, 360448, 360448), (7, 297936, 297944), (7, 360448, 360448),
        (7, 297952, 297960), (7, 360448, 360448), (10, 360448, 360448), (11, 360448, 360448), (5, 287196, 287198),
        (4, 288256, 288257), (4, 360448, 360448), (5, 287200, 287202), (4, 288258, 288259), (4, 360448, 360448),
        (5, 287204, 287206), (4, 288260, 288261), (4, 360448, 360448), (5, 287208, 287210), (4, 288262, 288263),
        (4, 360448, 360448), (5, 287212, 287214), (4, 288264, 288265), (4, 360448, 360448), (5, 287216, 287218),
        (4, 288266, 288267), (4, 360448, 360448), (5, 287220, 287222), (4, 288268, 288269), (4, 360448, 360448),
        (5, 287224, 287226), (4, 288270, 288271), (4, 360448, 360448), (5, 287228, 287230), (4, 288272, 288273),
        (4, 360448, 360448), (5, 287232, 287234), (4, 288274, 288275), (4, 360448, 360448), (5, 287236, 287238),
        (4, 288276, 288277), (4, 360448, 360448), (5, 287240, 287242), (4, 288278, 288279), (4, 360448, 360448),
        (5, 287244, 287246), (4, 288280, 288281), (4, 360448, 360448), (5, 287248, 287250), (4, 288282, 288283),
        (4, 360448, 360448), (5, 287252, 287254), (4, 288284, 288285), (4, 360448, 360448), (5, 287256, 287258),
        (4, 288286, 288287), (4, 360448, 360448), (5, 287260, 287262), (4, 288288, 288289), (4, 360448, 360448),
        (5, 287264, 287266), (4, 288290, 288291), (4, 360448, 360448), (5, 287268, 287270), (4, 288292, 288293),
        (4, 360448, 360448), (5, 287272, 287274), (4, 288294, 288295), (4, 360448, 360448), (5, 287276, 287278),
        (4, 288296, 288297), (4, 360448, 360448), (5, 287280, 287282), (4, 288298, 288299), (4, 360448, 360448),
        (5, 287284, 287286), (4, 288300, 288301), (4, 360448, 360448), (5, 287288, 287290), (4, 288302, 288303),
        (4, 360448, 360448), (5, 287292, 287294), (4, 288304, 288305), (4, 360448, 360448), (5, 287296, 287298),
        (4, 288306, 288307), (4, 360448, 360448), (5, 287300, 287302), (4, 288308, 288309), (4, 360448, 360448),
        (5, 287304, 287306), (4, 288310, 288311), (4, 360448, 360448), (5, 287308, 287310), (4, 288312, 288313),
        (4, 360448, 360448), (5, 287312, 287314), (4, 288314, 288315), (4, 360448, 360448), (5, 287316, 287318),
        (4, 288316, 288317), (4, 360448, 360448), (5, 287320, 287322), (4, 288318, 288319), (4, 360448, 360448),
        (5, 287324, 287326), (4, 288320, 288321), (4, 360448, 360448), (5, 287328, 287330), (4, 288322, 288323),
        (4, 360448, 360448), (5, 287332, 287334), (4, 288324, 288325), (4, 360448, 360448), (5, 287336, 287338),
        (4, 288326, 288327), (4, 360448, 360448), (5, 287340, 287342), (4, 288328, 288329), (4, 360448, 360448),
        (5, 287344, 287346), (4, 288330, 288331), (4, 360448, 360448), (5, 287348, 287350), (4, 288332, 288333),
        (4, 360448, 360448), (5, 287352, 287354), (4, 288334, 288335), (4, 360448, 360448), (5, 287356, 287358),
        (4, 288336, 288337), (4, 360448, 360448), (5, 287360, 287362), (4, 288338, 288339), (4, 360448, 360448),
        (5, 287364, 287366), (4, 288340, 288341), (4, 360448, 360448), (5, 287368, 287370), (4, 288342, 288343),
        (4, 360448, 360448), (5, 287372, 287374), (4, 288344, 288345), (4, 360448, 360448), (5, 287376, 287378),
        (4, 288346, 288347), (4, 360448, 360448), (5, 287380, 287382), (4, 288348, 288349), (4, 360448, 360448),
        (5, 287384, 287386), (4, 288350, 288351), (4, 360448, 360448), (5, 287388, 287390), (4, 288352, 288353),
        (4, 360448, 360448), (5, 287392, 287394), (4, 288354, 288355), (4, 360448, 360448), (5, 287396, 287398),
        (4, 288356, 288357), (4, 360448, 360448), (5, 287400, 287402), (4, 288358, 288359), (4, 360448, 360448),
        (5, 287404, 287406), (4, 288360, 288361), (4, 360448, 360448), (5, 287408, 287410), (4, 288362, 288363),
        (4, 360448, 360448), (5, 287412, 287414), (4, 288364, 288365), (4, 360448, 360448), (5, 287416, 287418),
        (4, 288366, 288367), (4, 360448, 360448), (5, 287420, 287422), (4, 288368, 288369), (4, 360448, 360448),
        (5, 287424, 287426), (4, 288370, 288371), (4, 360448, 360448), (5, 287428, 287430), (4, 288372, 288373),
        (4, 360448, 360448), (5, 287432, 287434), (4, 288374, 288375), (4, 360448, 360448), (5, 287436, 287438),
        (4, 288376, 288377), (4, 360448, 360448), (5, 287440, 287442), (4, 288378, 288379), (4, 360448, 360448),
        (5, 287444, 287446), (4, 288380, 288381), (4, 360448, 360448), (5, 287448, 287450), (4, 288382, 288383),
        (4, 360448, 360448), (5, 287452, 287454), (4, 288384, 288385), (4, 360448, 360448), (5, 287456, 287458),
        (4, 288386, 288387), (4, 360448, 360448), (5, 287460, 287462), (4, 288388, 288389), (4, 360448, 360448),
        (5, 287464, 287466), (4, 288390, 288391), (4, 360448, 360448), (5, 287468, 287470), (4, 288392, 288393),
        (4, 360448, 360448), (5, 287472, 287474), (4, 288394, 288395), (4, 360448, 360448), (5, 287476, 287478),
        (4, 288396, 288397), (4, 360448, 360448), (5, 287480, 287482), (4, 288398, 288399), (4, 360448, 360448),
        (5, 287484, 287486), (4, 288400, 288401), (4, 360448, 360448), (5, 287488, 287490), (4, 288402, 288403),
        (4, 360448, 360448), (5, 287492, 287494), (4, 288404, 288405), (4, 360448, 360448), (5, 287496, 287498),
        (4, 288406, 288407), (4, 360448, 360448), (5, 287500, 287502), (4, 288408, 288409), (4, 360448, 360448),
        (5, 287504, 287506), (4, 288410, 288411), (4, 360448, 360448), (7, 297968, 297976), (10, 310912, 310976),
        (11, 316032, 316160), (11, 316288, 316416), (10, 311040, 311104), (9, 300736, 300768), (8, 295968, 295984),
        (4, 288412, 288413), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (11, 316544, 316672), (10, 311168, 311232), (9, 300800, 300832), (8, 296000, 296016), (4, 288414, 288415),
        (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 316800, 316928),
        (10, 303104, 303168), (9, 300864, 300896), (8, 296032, 296048), (4, 288416, 288417), (4, 360448, 360448),
        (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 317056, 317184), (10, 303232, 303296),
        (9, 300928, 300960), (8, 296064, 296080), (4, 288418, 288419), (4, 360448, 360448), (5, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (11, 317312, 317440), (10, 303360, 303424), (9, 300992, 301024),
        (8, 296096, 296112), (4, 288420, 288421), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (11, 317568, 317696), (10, 303488, 303552), (9, 301056, 301088), (8, 296128, 296144),
        (4, 288422, 288423), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (11, 317824, 317952), (10, 303616, 303680), (9, 301120, 301152), (8, 296160, 296176), (4, 288424, 288425),
        (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 318080, 318208),
        (10, 303744, 303808), (9, 301184, 301216), (8, 296192, 296208), (4, 288426, 288427), (4, 360448, 360448),
        (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (11, 318336, 318464), (10, 303872, 303936),
        (9, 301248, 301280), (8, 296224, 296240), (4, 288428, 288429), (4, 360448, 360448), (5, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (11, 318592, 318720), (10, 304000, 304064), (9, 301312, 301344),
        (8, 296256, 296272), (4, 288430, 288431), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (11, 318848, 318976), (10, 304128, 304192), (9, 301376, 301408), (8, 296288, 296304),
        (4, 288432, 288433), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (10, 304256, 304320), (8, 296320, 296336), (6, 293184, 293188), (4, 288434, 288435), (4, 360448, 360448),
        (5, 360448, 360448), (7, 360448, 360448), (8, 296352, 296368), (6, 293192, 293196), (4, 288436, 288437),
        (4, 360448, 360448), (5, 360448, 360448), (7, 360448, 360448), (11, 319104, 319232), (14, 326656, 322560),
        (10, 304384, 304448), (9, 301440, 301472), (7, 297984, 297992), (5, 287508, 287510), (4, 288438, 288439),
        (4, 360448, 360448), (6, 360448, 360448), (7, 298000, 298008), (5, 287512, 287514), (4, 288440, 288441),
        (4, 360448, 360448), (6, 360448, 360448), (11, 319360, 311296), (8, 296384, 296400), (7, 298016, 298024),
        (5, 287516, 287518), (5, 360448, 360448), (6, 360448, 360448), (9, 360448, 360448), (10, 360448, 360448),
        (11, 360448, 360448), (10, 304512, 304576), (9, 301504, 301536), (8, 296416, 296432), (7, 298032, 298040),
        (4, 288442, 288443), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (10, 304640, 304704),
        (9, 301568, 301600), (8, 296448, 296464), (7, 298048, 298056), (4, 288444, 288445), (4, 360448, 360448),
        (5, 360448, 360448), (6, 360448, 360448), (7, 298064, 298072), (6, 293200, 293204), (6, 360448, 360448),
        (8, 360448, 360448), (9, 360448, 360448), (10, 360448, 360448), (11, 360448, 360448), (11, 311424, 311552),
        (9, 301632, 301664), (9, 360448, 360448), (10, 360448, 360448), (7, 298080, 298088), (7, 360448, 360448),
        (7, 298096, 298104), (7, 360448, 360448), (7, 298112, 298120), (7, 360448, 360448), (7, 298128, 298136),
        (7, 360448, 360448), (7, 298144, 298152), (7, 360448, 360448), (7, 298160, 298168), (7, 360448, 360448),
        (7, 298176, 298184), (7, 360448, 360448), (7, 298192, 298200), (7, 360448, 360448), (7, 298208, 298216),
        (7, 360448, 360448), (7, 298224, 298232), (7, 360448, 360448), (9, 360448, 360448), (10, 360448, 360448),
        (12, 343040, 343296), (10, 304768, 304832), (9, 301696, 301728), (8, 296480, 296496), (5, 287520, 287522),
        (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (10, 304896, 304960), (6, 293208, 293212),
        (4, 288446, 288447), (4, 360448, 360448), (5, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448),
        (9, 360448, 360448), (11, 311680, 311808), (7, 298240, 298248), (7, 360448, 360448), (7, 298256, 298264),
        (7, 360448, 360448), (7, 298272, 298280), (7, 360448, 360448), (7, 298288, 298296), (7, 360448, 360448),
        (7, 298304, 298312), (7, 360448, 360448), (7, 298320, 298328), (7, 360448, 360448), (7, 298336, 298344),
        (7, 360448, 360448), (7, 298352, 298360), (7, 360448, 360448), (12, 343552, 343808), (12, 335872, 336128),
        (10, 305024, 305088), (9, 301760, 301792), (8, 296512, 296528), (7, 298368, 298376), (6, 293216, 293220),
        (5, 287524, 287526), (5, 360448, 360448), (11, 360448, 360448), (11, 311936, 312064), (10, 305152, 305216),
        (8, 296544, 296560), (5, 287528, 287530), (4, 288448, 288449), (4, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (9, 360448, 360448), (11, 312192, 312320), (10, 305280, 305344), (8, 296576, 296592),
        (5, 287532, 287534), (4, 288450, 288451), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (9, 360448, 360448), (10, 305408, 305472), (9, 301824, 301856), (7, 298384, 298392), (6, 293224, 293228),
        (5, 287536, 287538), (4, 288452, 288453), (4, 360448, 360448), (8, 296608, 296624), (11, 360448, 360448),
        (12, 360448, 360448), (7, 298400, 298408), (6, 293232, 293236), (4, 288454, 288455), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298416, 298424), (6, 293240, 293244), (4, 288456, 288457), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298432, 298440), (6, 293248, 293252), (4, 288458, 288459), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298448, 298456), (6, 293256, 293260), (4, 288460, 288461), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298464, 298472), (6, 293264, 293268), (4, 288462, 288463), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298480, 298488), (6, 293272, 293276), (4, 288464, 288465), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298496, 298504), (6, 293280, 293284), (4, 288466, 288467), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298512, 298520), (6, 293288, 293292), (4, 288468, 288469), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298528, 298536), (6, 293296, 293300), (4, 288470, 288471), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298544, 298552), (6, 293304, 293308), (4, 288472, 288473), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298560, 298568), (6, 293312, 293316), (4, 288474, 288475), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298576, 298584), (6, 293320, 293324), (4, 288476, 288477), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298592, 298600), (6, 293328, 293332), (4, 288478, 288479), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298608, 298616), (6, 293336, 293340), (4, 288480, 288481), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298624, 298632), (6, 293344, 293348), (4, 288482, 288483), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298640, 298648), (6, 293352, 293356), (4, 288484, 288485), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298656, 298664), (6, 293360, 293364), (4, 288486, 288487), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298672, 298680), (6, 293368, 293372), (4, 288488, 288489), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298688, 298696), (6, 293376, 293380), (4, 288490, 288491), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298704, 298712), (6, 293384, 293388), (4, 288492, 288493), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298720, 298728), (6, 293392, 293396), (4, 288494, 288495), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298736, 298744), (6, 293400, 293404), (4, 288496, 288497), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298752, 298760), (6, 293408, 293412), (4, 288498, 288499), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298768, 298776), (6, 293416, 293420), (4, 288500, 288501), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298784, 298792), (6, 293424, 293428), (4, 288502, 288503), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298800, 298808), (6, 293432, 293436), (4, 288504, 288505), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298816, 298824), (6, 293440, 293444), (4, 288506, 288507), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298832, 298840), (6, 293448, 293452), (4, 288508, 288509), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298848, 298856), (6, 293456, 293460), (4, 288510, 288511), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298864, 298872), (6, 293464, 293468), (4, 288512, 288513), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298880, 298888), (6, 293472, 293476), (4, 288514, 288515), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298896, 298904), (6, 293480, 293484), (4, 288516, 288517), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298912, 298920), (6, 293488, 293492), (4, 288518, 288519), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298928, 298936), (6, 293496, 293500), (4, 288520, 288521), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298944, 298952), (6, 293504, 293508), (4, 288522, 288523), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298960, 298968), (6, 293512, 293516), (4, 288524, 288525), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298976, 298984), (6, 293520, 293524), (4, 288526, 288527), (4, 360448, 360448),
        (5, 360448, 360448), (7, 298992, 299000), (6, 293528, 293532), (4, 288528, 288529), (4, 360448, 360448),
        (5, 360448, 360448), (7, 290816, 290824), (6, 293536, 293540), (4, 288530, 288531), (4, 360448, 360448),
        (5, 360448, 360448), (7, 290832, 290840), (6, 293544, 293548), (4, 288532, 288533), (4, 360448, 360448),
        (5, 360448, 360448), (7, 290848, 290856), (6, 293552, 293556), (4, 288534, 288535), (4, 360448, 360448),
        (5, 360448, 360448), (7, 290864, 290872), (6, 293560, 293564), (4, 288536, 288537), (4, 360448, 360448),
        (5, 360448, 360448), (7, 290880, 290888), (6, 293568, 293572), (4, 288538, 288539), (4, 360448, 360448),
        (5, 360448, 360448), (7, 290896, 290904), (6, 293576, 293580), (4, 288540, 288541), (4, 360448, 360448),
        (5, 360448, 360448), (7, 290912, 290920), (6, 293584, 293588), (4, 288542, 288543), (4, 360448, 360448),
        (5, 360448, 360448), (7, 290928, 290936), (6, 293592, 293596), (4, 288544, 288545), (4, 360448, 360448),
        (5, 360448, 360448), (7, 290944, 290952), (6, 293600, 293604), (4, 288546, 288547), (4, 360448, 360448),
        (5, 360448, 360448), (7, 290960, 290968), (6, 293608, 293612), (4, 288548, 288549), (4, 360448, 360448),
        (5, 360448, 360448), (7, 290976, 290984), (6, 293616, 293620), (4, 288550, 288551), (4, 360448, 360448),
        (5, 360448, 360448), (7, 290992, 291000), (6, 293624, 293628), (4, 288552, 288553), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291008, 291016), (6, 293632, 293636), (4, 288554, 288555), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291024, 291032), (6, 293640, 293644), (4, 288556, 288557), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291040, 291048), (6, 293648, 293652), (4, 288558, 288559), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291056, 291064), (6, 293656, 293660), (4, 288560, 288561), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291072, 291080), (6, 293664, 293668), (4, 288562, 288563), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291088, 291096), (6, 293672, 293676), (4, 288564, 288565), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291104, 291112), (6, 293680, 293684), (4, 288566, 288567), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291120, 291128), (6, 293688, 293692), (4, 288568, 288569), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291136, 291144), (6, 293696, 293700), (4, 288570, 288571), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291152, 291160), (6, 293704, 293708), (4, 288572, 288573), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291168, 291176), (6, 293712, 293716), (4, 288574, 288575), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291184, 291192), (6, 293720, 293724), (4, 288576, 288577), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291200, 291208), (6, 293728, 293732), (4, 288578, 288579), (4, 360448, 360448),
        (5, 360448, 360448), (8, 360448, 360448), (7, 291216, 291224), (5, 287540, 287542), (5, 360448, 360448),
        (6, 360448, 360448), (7, 291232, 291240), (5, 287544, 287546), (5, 360448, 360448), (6, 360448, 360448),
        (7, 291248, 291256), (5, 287548, 287550), (5, 360448, 360448), (6, 360448, 360448), (7, 291264, 291272),
        (5, 287552, 287554), (5, 360448, 360448), (6, 360448, 360448), (7, 291280, 291288), (5, 287556, 287558),
        (5, 360448, 360448), (6, 360448, 360448), (7, 291296, 291304), (5, 287560, 287562), (5, 360448, 360448),
        (6, 360448, 360448), (7, 291312, 291320), (5, 287564, 287566), (5, 360448, 360448), (6, 360448, 360448),
        (7, 291328, 291336), (5, 287568, 287570), (5, 360448, 360448), (6, 360448, 360448), (7, 291344, 291352),
        (5, 287572, 287574), (5, 360448, 360448), (6, 360448, 360448), (7, 291360, 291368), (5, 287576, 287578),
        (5, 360448, 360448), (6, 360448, 360448), (7, 291376, 291384), (5, 287580, 287582), (5, 360448, 360448),
        (6, 360448, 360448), (7, 291392, 291400), (5, 287584, 287586), (5, 360448, 360448), (6, 360448, 360448),
        (10, 305536, 305600), (8, 296640, 296656), (6, 293736, 293740), (4, 288580, 288581), (4, 360448, 360448),
        (5, 360448, 360448), (7, 360448, 360448), (9, 360448, 360448), (10, 360448, 360448), (11, 360448, 360448),
        (13, 360448, 360448), (7, 291408, 291416), (6, 293744, 293748), (4, 288582, 288583), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291424, 291432), (6, 293752, 293756), (4, 288584, 288585), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291440, 291448), (6, 293760, 293764), (4, 288586, 288587), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291456, 291464), (6, 293768, 293772), (4, 288588, 288589), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291472, 291480), (6, 293776, 293780), (4, 288590, 288591), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291488, 291496), (6, 293784, 293788), (4, 288592, 288593), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291504, 291512), (6, 293792, 293796), (4, 288594, 288595), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291520, 291528), (6, 293800, 293804), (4, 288596, 288597), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291536, 291544), (6, 293808, 293812), (4, 288598, 288599), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291552, 291560), (6, 293816, 293820), (4, 288600, 288601), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291568, 291576), (6, 293824, 293828), (4, 288602, 288603), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291584, 291592), (6, 293832, 293836), (4, 288604, 288605), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291600, 291608), (6, 293840, 293844), (4, 288606, 288607), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291616, 291624), (6, 293848, 293852), (4, 288608, 288609), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291632, 291640), (6, 293856, 293860), (4, 288610, 288611), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291648, 291656), (6, 293864, 293868), (4, 288612, 288613), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291664, 291672), (6, 293872, 293876), (4, 288614, 288615), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291680, 291688), (6, 293880, 293884), (4, 288616, 288617), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291696, 291704), (6, 293888, 293892), (4, 288618, 288619), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291712, 291720), (6, 293896, 293900), (4, 288620, 288621), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291728, 291736), (6, 293904, 293908), (4, 288622, 288623), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291744, 291752), (6, 293912, 293916), (4, 288624, 288625), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291760, 291768), (6, 293920, 293924), (4, 288626, 288627), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291776, 291784), (6, 293928, 293932), (4, 288628, 288629), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291792, 291800), (6, 293936, 293940), (4, 288630, 288631), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291808, 291816), (6, 293944, 293948), (4, 288632, 288633), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291824, 291832), (6, 293952, 293956), (4, 288634, 288635), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291840, 291848), (6, 293960, 293964), (4, 288636, 288637), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291856, 291864), (6, 293968, 293972), (4, 288638, 288639), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291872, 291880), (6, 293976, 293980), (4, 288640, 288641), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291888, 291896), (6, 293984, 293988), (4, 288642, 288643), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291904, 291912), (6, 293992, 293996), (4, 288644, 288645), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291920, 291928), (6, 294000, 294004), (4, 288646, 288647), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291936, 291944), (6, 294008, 294012), (4, 288648, 288649), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291952, 291960), (6, 294016, 294020), (4, 288650, 288651), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291968, 291976), (6, 294024, 294028), (4, 288652, 288653), (4, 360448, 360448),
        (5, 360448, 360448), (7, 291984, 291992), (6, 294032, 294036), (4, 288654, 288655), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292000, 292008), (6, 294040, 294044), (4, 288656, 288657), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292016, 292024), (6, 294048, 294052), (4, 288658, 288659), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292032, 292040), (6, 294056, 294060), (4, 288660, 288661), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292048, 292056), (6, 294064, 294068), (4, 288662, 288663), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292064, 292072), (6, 294072, 294076), (4, 288664, 288665), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292080, 292088), (6, 294080, 294084), (4, 288666, 288667), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292096, 292104), (6, 294088, 294092), (4, 288668, 288669), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292112, 292120), (6, 294096, 294100), (4, 288670, 288671), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292128, 292136), (6, 294104, 294108), (4, 288672, 288673), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292144, 292152), (6, 294112, 294116), (4, 288674, 288675), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292160, 292168), (6, 294120, 294124), (4, 288676, 288677), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292176, 292184), (6, 294128, 294132), (4, 288678, 288679), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292192, 292200), (6, 294136, 294140), (4, 288680, 288681), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292208, 292216), (6, 294144, 294148), (4, 288682, 288683), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292224, 292232), (6, 294152, 294156), (4, 288684, 288685), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292240, 292248), (6, 294160, 294164), (4, 288686, 288687), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292256, 292264), (6, 294168, 294172), (4, 288688, 288689), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292272, 292280), (6, 294176, 294180), (4, 288690, 288691), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292288, 292296), (6, 294184, 294188), (4, 288692, 288693), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292304, 292312), (6, 294192, 294196), (4, 288694, 288695), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292320, 292328), (6, 294200, 294204), (4, 288696, 288697), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292336, 292344), (6, 294208, 294212), (4, 288698, 288699), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292352, 292360), (6, 294216, 294220), (4, 288700, 288701), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292368, 292376), (6, 294224, 294228), (4, 288702, 288703), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292384, 292392), (6, 294232, 294236), (4, 288704, 288705), (4, 360448, 360448),
        (5, 360448, 360448), (7, 292400, 292408), (6, 294240, 294244), (4, 288706, 288707), (4, 360448, 360448),
        (5, 360448, 360448), (8, 360448, 360448), (7, 292416, 292424), (5, 287588, 287590), (5, 360448, 360448),
        (6, 360448, 360448), (7, 292432, 292440), (5, 287592, 287594), (5, 360448, 360448), (6, 360448, 360448),
        (7, 292448, 292456), (5, 287596, 287598), (5, 360448, 360448), (6, 360448, 360448), (7, 292464, 292472),
        (5, 287600, 287602), (5, 360448, 360448), (6, 360448, 360448), (7, 292480, 292488), (5, 287604, 287606),
        (5, 360448, 360448), (6, 360448, 360448), (7, 292496, 292504), (5, 287608, 287610), (5, 360448, 360448),
        (6, 360448, 360448), (7, 292512, 292520), (5, 287612, 287614), (5, 360448, 360448), (6, 360448, 360448),
        (7, 292528, 292536), (5, 287616, 287618), (5, 360448, 360448), (6, 360448, 360448), (7, 292544, 292552),
        (5, 287620, 287622), (5, 360448, 360448), (6, 360448, 360448), (7, 292560, 292568), (5, 287624, 287626),
        (5, 360448, 360448), (6, 360448, 360448), (7, 292576, 292584), (5, 287628, 287630), (5, 360448, 360448),
        (6, 360448, 360448), (7, 292592, 292600), (5, 287632, 287634), (5, 360448, 360448), (6, 360448, 360448),
        (7, 292608, 292616), (5, 287636, 287638), (5, 360448, 360448), (6, 360448, 360448), (7, 292624, 292632),
        (5, 287640, 287642), (5, 360448, 360448), (6, 360448, 360448), (7, 292640, 292648), (5, 287644, 287646),
        (5, 360448, 360448), (6, 360448, 360448), (7, 292656, 292664), (5, 287648, 287650), (5, 360448, 360448),
        (6, 360448, 360448), (7, 292672, 292680), (5, 287652, 287654), (5, 360448, 360448), (6, 360448, 360448),
        (7, 292688, 292696), (5, 287656, 287658), (5, 360448, 360448), (6, 360448, 360448), (7, 292704, 292712),
        (5, 287660, 287662), (5, 360448, 360448), (6, 360448, 360448), (7, 292720, 292728), (5, 287664, 287666),
        (5, 360448, 360448), (6, 360448, 360448), (7, 292736, 292744), (5, 287668, 287670), (5, 360448, 360448),
        (6, 360448, 360448), (7, 292752, 292760), (5, 287672, 287674), (5, 360448, 360448), (6, 360448, 360448),
        (7, 292768, 292776), (5, 287676, 287678), (5, 360448, 360448), (6, 360448, 360448), (7, 292784, 292792),
        (5, 287680, 287682), (5, 360448, 360448), (6, 360448, 360448), (7, 292800, 292808), (5, 287684, 287686),
        (5, 360448, 360448), (6, 360448, 360448), (7, 292816, 292824), (5, 287688, 287690), (5, 360448, 360448),
        (6, 360448, 360448), (4, 288708, 288709), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448),
        (7, 360448, 360448), (8, 360448, 360448), (7, 292832, 292840), (6, 294248, 294252), (4, 288710, 288711),
        (4, 360448, 360448), (5, 360448, 360448), (7, 292848, 292856), (6, 294256, 294260), (4, 288712, 288713),
        (4, 360448, 360448), (5, 360448, 360448), (9, 301888, 301920), (8, 296672, 296688), (7, 292864, 292872),
        (6, 294264, 294268), (4, 288714, 288715), (4, 360448, 360448), (5, 360448, 360448), (9, 360448, 360448),
        (10, 360448, 360448), (11, 360448, 360448), (9, 301952, 301984), (6, 294272, 294276), (5, 287692, 287694),
        (5, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448), (9, 302016, 302048), (6, 294280, 294284),
        (5, 287696, 287698), (5, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448), (9, 302080, 302112),
        (6, 294288, 294292), (5, 287700, 287702), (5, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448),
        (4, 288716, 288717), (4, 360448, 360448), (5, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (9, 360448, 360448), (10, 305664, 305728), (7, 292880, 292888), (6, 294296, 294300),
        (6, 360448, 360448), (8, 360448, 360448), (9, 360448, 360448), (10, 305792, 305856), (7, 292896, 292904),
        (6, 294304, 294308), (6, 360448, 360448), (8, 360448, 360448), (9, 360448, 360448), (10, 305920, 305984),
        (7, 292912, 292920), (6, 294312, 294316), (6, 360448, 360448), (8, 360448, 360448), (9, 360448, 360448),
        (10, 306048, 306112), (7, 292928, 292936), (6, 294320, 294324), (6, 360448, 360448), (8, 360448, 360448),
        (9, 360448, 360448), (9, 302144, 302176), (6, 294328, 294332), (6, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (10, 360448, 360448), (11, 360448, 360448), (9, 302208, 302240), (6, 294336, 294340),
        (5, 287704, 287706), (5, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448), (9, 302272, 302304),
        (6, 294344, 294348), (5, 287708, 287710), (5, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448),
        (9, 302336, 302368), (6, 294352, 294356), (5, 287712, 287714), (5, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (9, 302400, 302432), (6, 294360, 294364), (5, 287716, 287718), (5, 360448, 360448),
        (7, 360448, 360448), (8, 360448, 360448), (4, 288718, 288719), (4, 360448, 360448), (5, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448), (7, 292944, 292952), (6, 294368, 294372),
        (4, 288720, 288721), (4, 360448, 360448), (5, 360448, 360448), (7, 292960, 292968), (6, 294376, 294380),
        (4, 288722, 288723), (4, 360448, 360448), (5, 360448, 360448), (7, 292976, 292984), (5, 287720, 287722),
        (5, 360448, 360448), (6, 360448, 360448), (8, 360448, 360448), (7, 292992, 293000), (5, 287724, 287726),
        (5, 360448, 360448), (6, 360448, 360448), (7, 293008, 293016), (5, 287728, 287730), (5, 360448, 360448),
        (6, 360448, 360448), (11, 312448, 312576), (12, 336384, 336640), (11, 312704, 312832), (9, 302464, 302496),
        (5, 287732, 287734), (4, 288724, 288725), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448),
        (8, 360448, 360448), (10, 306176, 306240), (12, 336896, 337152), (12, 337408, 337664), (9, 302528, 302560),
        (8, 296704, 296720), (6, 294384, 294388), (5, 287736, 287738), (4, 288726, 288727), (4, 360448, 360448),
        (7, 360448, 360448), (10, 360448, 360448), (11, 360448, 360448), (6, 294392, 294396), (5, 287740, 287742),
        (4, 288728, 288729), (4, 360448, 360448), (6, 294400, 294404), (5, 287744, 287746), (4, 288730, 288731),
        (4, 360448, 360448), (6, 294408, 294412), (5, 287748, 287750), (4, 288732, 288733), (4, 360448, 360448),
        (6, 294416, 294420), (5, 287752, 287754), (4, 288734, 288735), (4, 360448, 360448), (6, 294424, 294428),
        (5, 287756, 287758), (4, 288736, 288737), (4, 360448, 360448), (6, 294432, 294436), (5, 287760, 287762),
        (4, 288738, 288739), (4, 360448, 360448), (6, 294440, 294444), (5, 287764, 287766), (4, 288740, 288741),
        (4, 360448, 360448), (6, 294448, 294452), (5, 287768, 287770), (4, 288742, 288743), (4, 360448, 360448),
        (6, 294456, 294460), (5, 287772, 287774), (4, 288744, 288745), (4, 360448, 360448), (6, 294464, 294468),
        (5, 287776, 287778), (4, 288746, 288747), (4, 360448, 360448), (6, 294472, 294476), (5, 287780, 287782),
        (4, 288748, 288749), (4, 360448, 360448), (6, 294480, 294484), (5, 287784, 287786), (4, 288750, 288751),
        (4, 360448, 360448), (6, 294488, 294492), (5, 287788, 287790), (4, 288752, 288753), (4, 360448, 360448),
        (6, 294496, 294500), (5, 287792, 287794), (4, 288754, 288755), (4, 360448, 360448), (6, 294504, 294508),
        (5, 287796, 287798), (4, 288756, 288757), (4, 360448, 360448), (6, 294512, 294516), (5, 287800, 287802),
        (4, 288758, 288759), (4, 360448, 360448), (6, 294520, 294524), (5, 287804, 287806), (4, 288760, 288761),
        (4, 360448, 360448), (6, 294528, 294532), (5, 287808, 287810), (4, 288762, 288763), (4, 360448, 360448),
        (6, 294536, 294540), (5, 287812, 287814), (4, 288764, 288765), (4, 360448, 360448), (6, 294544, 294548),
        (5, 287816, 287818), (4, 288766, 288767), (4, 360448, 360448), (6, 294552, 294556), (5, 287820, 287822),
        (4, 288768, 288769), (4, 360448, 360448), (6, 294560, 294564), (5, 287824, 287826), (4, 288770, 288771),
        (4, 360448, 360448), (6, 294568, 294572), (5, 287828, 287830), (4, 288772, 288773), (4, 360448, 360448),
        (6, 294576, 294580), (5, 287832, 287834), (4, 288774, 288775), (4, 360448, 360448), (6, 294584, 294588),
        (5, 287836, 287838), (4, 288776, 288777), (4, 360448, 360448), (6, 294592, 294596), (5, 287840, 287842),
        (4, 288778, 288779), (4, 360448, 360448), (6, 294600, 294604), (5, 287844, 287846), (4, 288780, 288781),
        (4, 360448, 360448), (6, 294608, 294612), (5, 287848, 287850), (4, 288782, 288783), (4, 360448, 360448),
        (6, 294616, 294620), (5, 287852, 287854), (4, 288784, 288785), (4, 360448, 360448), (6, 294624, 294628),
        (5, 287856, 287858), (4, 288786, 288787), (4, 360448, 360448), (6, 294632, 294636), (5, 287860, 287862),
        (4, 288788, 288789), (4, 360448, 360448), (6, 294640, 294644), (5, 287864, 287866), (4, 288790, 288791),
        (4, 360448, 360448), (6, 294648, 294652), (5, 287868, 287870), (4, 288792, 288793), (4, 360448, 360448),
        (6, 294656, 294660), (5, 287872, 287874), (4, 288794, 288795), (4, 360448, 360448), (6, 294664, 294668),
        (5, 287876, 287878), (4, 288796, 288797), (4, 360448, 360448), (6, 294672, 294676), (5, 287880, 287882),
        (4, 288798, 288799), (4, 360448, 360448), (6, 294680, 294684), (5, 287884, 287886), (4, 288800, 288801),
        (4, 360448, 360448), (6, 294688, 294692), (5, 287888, 287890), (4, 288802, 288803), (4, 360448, 360448),
        (8, 296736, 296752), (10, 306304, 306368), (11, 312960, 313088), (12, 337920, 338176), (10, 306432, 306496),
        (8, 296768, 296784), (7, 293024, 293032), (7, 360448, 360448), (9, 360448, 360448), (11, 360448, 360448),
        (13, 360448, 360448), (16, 237568, 241664), (16, 253952, 258048), (16, 270336, 274432), (16, 278528, 282624),
        (15, 323584, 319488), (13, 236032, 230912), (12, 338432, 338688), (9, 302592, 302624), (7, 293040, 293048),
        (5, 287892, 287894), (4, 288804, 288805), (4, 360448, 360448), (6, 360448, 360448), (8, 360448, 360448),
        (10, 360448, 360448), (8, 296800, 296816), (4, 288806, 288807), (4, 360448, 360448), (5, 360448, 360448),
        (6, 360448, 360448), (7, 360448, 360448), (9, 360448, 360448), (5, 287896, 287898), (4, 288808, 288809),
        (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448), (5, 287900, 287902),
        (4, 288810, 288811), (4, 360448, 360448), (6, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448),
        (12, 338944, 339200), (9, 302656, 302688), (7, 293056, 293064), (6, 294696, 294700), (5, 287904, 287906),
        (4, 288812, 288813), (4, 360448, 360448), (8, 360448, 360448), (10, 360448, 360448), (11, 360448, 360448),
        (12, 339456, 339712), (6, 294704, 294708), (6, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448),
        (9, 360448, 360448), (10, 360448, 360448), (11, 360448, 360448), (11, 313216, 313344), (8, 296832, 296848),
        (7, 293072, 293080), (7, 360448, 360448), (9, 302720, 302752), (9, 302784, 302816), (8, 296864, 296880),
        (8, 360448, 360448), (9, 302848, 302880), (7, 293088, 293096), (7, 360448, 360448), (8, 360448, 360448),
        (9, 302912, 302944), (9, 360448, 360448), (11, 360448, 360448), (13, 252928, 253440), (14, 267264, 250880),
        (14, 236544, 268288), (13, 231424, 231936), (11, 313472, 313600), (9, 302976, 303008), (6, 294712, 294716),
        (5, 287908, 287910), (5, 360448, 360448), (7, 360448, 360448), (8, 360448, 360448), (10, 360448, 360448),
        (12, 331776, 332032), (14, 269312, 251904), (12, 332288, 332544), (11, 313728, 313856), (10, 360448, 360448),
        (10, 306560, 306624), (13, 232448, 232960), (13, 339968, 340480), (10, 306688, 306752), (9, 303040, 303072),
        (9, 360448, 360448), (9, 294912, 294944), (9, 360448, 360448), (10, 360448, 360448), (12, 332800, 333056),
        (12, 333312, 333568), (11, 313984, 314112), (9, 294976, 295008), (8, 360448, 360448), (8, 296896, 296912),
        (10, 306816, 306880), (12, 333824, 334080), (5, 287912, 287914), (4, 288814, 288815), (4, 360448, 360448),
        (5, 287916, 287918), (4, 288816, 288817), (4, 360448, 360448), (7, 293104, 293112), (8, 360448, 360448),
        (9, 295040, 295072), (10, 306944, 307008), (11, 314240, 314368), (10, 307072, 307136), (7, 293120, 293128),
        (6, 294720, 294724), (6, 360448, 360448), (5, 360448, 360448), (5, 287920, 287922), (6, 294728, 294732),
        (7, 293136, 293144), (6, 294736, 294740), (5, 287924, 287926), (5, 360448, 360448), (5, 360448, 360448),
        (4, 360448, 360448), (4, 288818, 288819), (6, 294744, 294748), (6, 294752, 294756), (4, 288820, 288821),
        (4, 360448, 360448), (5, 287928, 287930), (4, 288822, 288823), (4, 360448, 360448), (5, 287932, 287934),
        (4, 288824, 288825), (4, 360448, 360448), (5, 360448, 360448), (11, 360448, 360448), (12, 360448, 360448),
        (13, 360448, 360448), (14, 360448, 360448), (15, 360448, 360448),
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
