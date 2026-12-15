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
    pub slot_tree_in: usize,
    pub slot_tree_mid: usize,
    /// `STREAM`'s slot, base word, log2 word count (`C_rec` = `2^stream_log`), and the word of `σ'` in it (`sB`; `σ_leaf` at `sB + 597`).
    pub slot_stream: usize,
    pub stream_base: usize,
    pub stream_log: usize,
    pub stream_sig: usize,
    /// `SP`'s first slot, sub-slot bit width, and segment depth.
    pub slot_sp: usize,
    pub sp_slot_log: usize,
    pub sp_depth: usize,
    /// `Y`'s first word (`25·2^SP_LOG` words from it).
    pub y_base: usize,
    /// The mini-bus columns' region `[mb_lo, mb_hi)` (one block of `2^mb_mu` words).
    pub mb_lo: usize,
    pub mb_hi: usize,
    pub mb_mu: usize,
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
    slot_tree_in: 0,
    slot_tree_mid: 8,
    slot_stream: 33,
    stream_base: at(33, 0, 19),
    stream_log: 19,
    stream_sig: 1 << 18,
    slot_sp: 35,
    sp_slot_log: 6,
    sp_depth: 12,
    y_base: at(36, 0, 19),
    mb_lo: at(36, 1 << 18, 19),
    mb_hi: at(37, 0, 19),
    mb_mu: 18,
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
    slot_tree_in: 0,
    slot_tree_mid: 8,
    slot_stream: 33,
    stream_base: at(33, 0, 18),
    stream_log: 18,
    stream_sig: 1 << 17,
    slot_sp: 34,
    sp_slot_log: 6,
    sp_depth: 12,
    y_base: at(40, 0, 18),
    mb_lo: at(41, 0, 18),
    mb_hi: at(42, 0, 18),
    mb_mu: 18,
    x_base: at(42, 0, 18),
    slot_t: 36,
    t_slots: 4,
    stub_com: at(36, 0, 18),
};

/// Strike 2B Option C `P17` placement (`Lvm6Place.place17`, `M = 22`, `slotLog = 17`, `32` power-of-2 lanes,
/// `κ_s = 12`, zero-midstate tree, no mini-bus):
/// - `tree_in`: `[0, 2^21)` (half-slots `0..15`, 8 raw lanes × `2^18` words, no committed midstate)
/// - `SP`: `[2^21, 2^21 + 200·2^12)` (`slot_sp = 16`, `spSel = 2` on 2 bits, `SP_MU = 20`)
/// - `X`: `2^21 + 200·2^12 = 2848·2^10 = 89·2^15` (17 lanes × `2^10`)
/// - `STREAM` (`C_rec`): `45·2^16 = 2^21 + 208·2^12` (`2^16` words, `recSlot = 45`, `sB = 31·2^11 = 63,488`)
/// - `Y`: `2^21 + 224·2^12 = 736·2^12 = 23·2^17` (25 lanes × `2^12`)
/// - `com`: `3·2^20 = 24·2^17` (half-slots `24..31`, `2^20` words)
pub const P17_EVERY_PLACE: Place = Place {
    stack_log: 22,
    row_log: 17,
    lanes: 32,
    slot_tree_in: 0,
    slot_tree_mid: 0,
    slot_stream: 22,
    stream_base: 45 << 16,
    stream_log: 16,
    stream_sig: 31 << 11,
    slot_sp: 16,
    sp_slot_log: 8,
    sp_depth: 3,
    y_base: (1 << 21) + (224 << 12),
    // Unused under `every` (mini-bus is disabled); kept aligned so `r3mb` compiles cleanly.
    mb_lo: 0,
    mb_hi: 1 << 14,
    mb_mu: 14,
    x_base: (1 << 21) + (200 << 12),
    slot_t: 24,
    t_slots: 8,
    stub_com: 3 << 20,
};

/// The build's shape and its slot map.
pub const SHAPE: fs6::params::Shape = fs6::params::SHAPE;
#[cfg(any(feature = "every", feature = "p17"))]
pub const PLACE: Place = P17_EVERY_PLACE;
#[cfg(not(any(feature = "every", feature = "p17")))]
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
pub const SLOT_TREE_IN: usize = PLACE.slot_tree_in;
pub const SLOT_TREE_MID: usize = PLACE.slot_tree_mid;

// ---- STREAM (CD-circuit.md §0, frozen): slot 33 only, stride 1: word `w` at stack index `idx(33, 0) + w`. The
// trace from word 0 (the `0x54` tag at byte 0), `σ'` at word `STREAM_SIG` (`2^18` at `P18`, `2^17` at `P17`; 597
// words, `readSig`'s order), `σ_leaf` at `STREAM_SIG + 597` (also `readSig`'s order). `C_rec`'s window = slot 33
// (`⟨κ, 33·2^κ⟩`); `C_main`'s window = the whole stack (`⟨M, 0⟩`).
pub const SLOT_STREAM: usize = PLACE.slot_stream;
pub const STREAM_BASE: usize = PLACE.stream_base;
pub const STREAM_LOG: usize = PLACE.stream_log;
pub const STREAM_WORDS: usize = 1 << STREAM_LOG;
pub const REC_OFF: usize = STREAM_BASE >> STREAM_LOG;
pub const STREAM_SIG: usize = PLACE.stream_sig;
pub const STREAM_SIG_LEAF: usize = STREAM_SIG + 597;
#[inline]
pub const fn stream_idx(w: usize) -> usize {
    STREAM_BASE + w
}

// ---- SP (`P18`: slot 35; `P17`: slots 34–35): the sponge batch, `2^13` rows × 64 slots, word `row + 2^13·spslot`;
// slots 0–24 inputs, 25–49 middle state (leanVM's numbering), 50–63 zero. One block of `2^19` words at block offset
// `SP_OFF` (35 at `P18`, 17 at `P17`).
pub const SLOT_SP: usize = PLACE.slot_sp;
pub const SP_LOG: usize = SHAPE.kappa_s as usize;
pub const SP_ROWS: usize = 1 << SP_LOG;
pub const SP_SLOT_LOG: usize = PLACE.sp_slot_log;
pub const SP_DEPTH: usize = PLACE.sp_depth;
/// `2^SP_LOG` rows × `2^SP_SLOT_LOG` sub-slots: `μ = 19` (`D = 12, S = 2`) or `μ = 20` (`D = 3, S = 8, κ_s = 12`).
pub const SP_MU: usize = SP_LOG + SP_SLOT_LOG;
pub const SP_OFF: usize = idx(SLOT_SP, 0) >> SP_MU;
#[inline]
pub const fn sp_idx(row: usize, spslot: usize) -> usize {
    idx(SLOT_SP, 0) + row + (spslot << SP_LOG)
}

// ---- Y (`Y_BASE`, `25·2^SP_LOG` words): output lane `l` of sponge row `x` at word `Y_BASE + x + 2^SP_LOG·l`;
// lane `l` is the block of `2^SP_LOG` words at block offset `(Y_BASE >> SP_LOG) + l`.
pub const Y_BASE: usize = PLACE.y_base;
pub const Y_MU: usize = SP_LOG;
#[inline]
pub const fn y_off(lane: usize) -> usize {
    (Y_BASE >> Y_MU) + lane
}
#[inline]
pub const fn y_idx(row: usize, lane: usize) -> usize {
    Y_BASE + row + (lane << SP_LOG)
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
pub const MB_MU: usize = PLACE.mb_mu;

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

// the shape: `M = 22` (`ROW_LOG = 17, LANES = 32`) for Strike 2B `every`; `M = κ + 6` (`ROW_LOG = κ`) otherwise
#[cfg(any(feature = "every", feature = "p17"))]
const _: () = assert!(
    STACK_LOG == SHAPE.stack_log as usize
        && ROW_LOG == SHAPE.log_blocks as usize
        && ROW_LOG + 5 == STACK_LOG
        && LANES == SHAPE.lanes
);
#[cfg(not(any(feature = "every", feature = "p17")))]
const _: () = assert!(
    STACK_LOG == SHAPE.stack_log as usize
        && ROW_LOG == SHAPE.kappa as usize
        && ROW_LOG + 6 == STACK_LOG
        && LANES == SHAPE.lanes
        && ROW_LOG == SHAPE.log_blocks as usize + 1
);
// STREAM: aligned `C_rec` block (`2^STREAM_LOG` words at `REC_OFF << STREAM_LOG`), trace below `σ'`, both sigs fit
const _: () = assert!(REC_OFF << STREAM_LOG == STREAM_BASE && STREAM_LOG <= ROW_LOG);
const _: () = assert!((SHAPE.relayout == 0 || STREAM_WORDS == 1 << SHAPE.relayout) && STREAM_SIG_LEAF + 597 <= STREAM_WORDS);
const _: () = assert!(STREAM_SIG % (1 << 11) == 0 && STREAM_SIG + (1 << 11) <= STREAM_WORDS);
const _: () = assert!(MSG_LANES * SPLIT <= STREAM_SIG, "the sponge's STREAM messages lie below σ'");
// the child's trace stream (`B` blocks of 136 bytes = 17 words; `write_stream` checks `B` at run time) below `σ'`
const _: () = assert!(MSG_LANES * SHAPE.trace_rows <= STREAM_SIG && SHAPE.trace_rows <= SPLIT);
// SP: an aligned block of `2^SP_MU` words on whole slots
const _: () = assert!(SP_OFF << SP_MU == idx(SLOT_SP, 0) && SP_MU >= ROW_LOG);
// Y: lane blocks of `2^SP_LOG` words at `y_off`, all 25 inside one slot
const _: () = assert!(y_off(0) << Y_MU == Y_BASE && (Y_BASE >> ROW_LOG) == (y_idx(SP_ROWS - 1, 24) >> ROW_LOG));
// X: 17 lane blocks of `2^10` words from `x_base`, inside one slot
const _: () = assert!(X_OFF0 << XL == PLACE.x_base && x_idx((1 << XL) - 1, MSG_LANES - 1) + 1 == PLACE.x_base + X_WORDS);
const _: () = assert!(PLACE.x_base >> ROW_LOG == (PLACE.x_base + X_WORDS - 1) >> ROW_LOG);
// the mini-bus region: one aligned block of `2^MB_MU` words (`r3mb::MB_MU`)
const _: () = assert!(MB_HI - MB_LO == 1 << MB_MU && MB_LO % (1 << MB_MU) == 0);
// T and the stub's `com` region (`2^20` words, aligned) inside it
const _: () = assert!(STUB_COM % (1 << 20) == 0 && STUB_COM >= idx(SLOT_T, 0) && STUB_COM + (1 << 20) <= idx(SLOT_T + T_SLOTS, 0));
const _: () = assert!(SLOT_T + T_SLOTS <= LANES);
#[cfg(any(feature = "every", feature = "p17"))]
const _: () = assert!(ordered(&[
    (0, 1 << 21),
    (idx(SLOT_SP, 0), idx(SLOT_SP, 0) + (200 << SP_LOG)),
    (PLACE.x_base, PLACE.x_base + X_WORDS),
    (STREAM_BASE, STREAM_BASE + STREAM_WORDS),
    (Y_BASE, y_idx(SP_ROWS - 1, 24) + 1),
    (STUB_COM, STUB_COM + (1 << 20)),
]));
#[cfg(not(any(feature = "every", feature = "p17")))]
const _: () = assert!(ordered(&if SHAPE.log_blocks == 17 {
    [
        (0, idx(SLOT_STREAM, 0)),
        (idx(SLOT_STREAM, 0), idx(SLOT_STREAM + 1, 0)),
        (idx(SLOT_SP, 0), idx(SLOT_SP, 0) + (1 << SP_MU)),
        (STUB_COM, STUB_COM + (1 << 20)),
        (Y_BASE, y_idx(SP_ROWS - 1, 24) + 1),
        (MB_LO, MB_HI),
        (PLACE.x_base, PLACE.x_base + X_WORDS),
    ]
} else {
    [
        (0, idx(SLOT_STREAM, 0)),
        (idx(SLOT_STREAM, 0), idx(SLOT_STREAM + 1, 0)),
        (idx(SLOT_SP, 0), idx(SLOT_SP, 0) + (1 << SP_MU)),
        (Y_BASE, y_idx(SP_ROWS - 1, 24) + 1),
        (MB_LO, MB_HI),
        (PLACE.x_base, PLACE.x_base + X_WORDS),
        (STUB_COM, STUB_COM + (1 << 20)),
    ]
}));
#[cfg(any(feature = "every", feature = "p17"))]
const _: () = assert!(
    STACK_LOG == 22
        && ROW_LOG == 17
        && LANES == 32
        && idx(SLOT_SP, 0) == 1 << 21
        && SP_OFF == 2
        && SP_LOG == 12
        && SP_MU == 20
        && STACK_LOG - SP_MU == 2
        && PLACE.x_base == (1 << 21) + (200 << 12)
        && X_OFF0 == 2_848
        && STREAM_BASE == 45 << 16
        && STREAM_LOG == 16
        && REC_OFF == 45
        && STREAM_SIG == 31 << 11
        && Y_BASE == (1 << 21) + (224 << 12)
        && y_off(0) == 736
        && STUB_COM == 3 << 20
        && SLOT_T == 24
        && T_SLOTS == 8
        && SLOT_TREE_IN == 0
        && SPLIT == 3072
);
#[cfg(not(any(feature = "every", feature = "p17")))]
const _: () = assert!(
    SHAPE.log_blocks != 17
        || (idx(SLOT_STREAM, 0) == 8_650_752
            && STREAM_SIG == 131_072
            && idx(SLOT_SP, 0) == 17 << 19
            && SP_OFF == 17
            && STACK_LOG - SP_MU == 5
            && STUB_COM == 9 << 20
            && Y_BASE == 10_485_760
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

/// One half's rows: `2^SP_LOG` (`2^12` under Strike 2A `every`, `2^13` otherwise).
pub const HALF_LOG: usize = SP_LOG;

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
    sp_slot_log: SP_SLOT_LOG,
    sp_depth: SP_DEPTH,
    sp_base: idx(SLOT_SP, 0),
    y_base: Y_BASE,
    halves: 1,
    streams: [STREAM_BASE, STREAM_BASE],
    x_base: PLACE.x_base,
    x_log: XL,
};
// the generic forms are the constants' at P17 (and P18)
const _: () = assert!(SP17.sp_mu() == SP_MU && SP17.sp_off() == SP_OFF && SP17.rows() == SP_ROWS);
const _: () = assert!(SP17.sp_idx(5, 7) == sp_idx(5, 7) && SP17.y_idx(9, 3) == y_idx(9, 3) && SP17.y_off(4) == y_off(4));
const _: () = assert!(SP17.msg_idx(100, 3) == m_idx(100, 3) && SP17.msg_idx(SPLIT + 7, 2) == x_idx(7, 2));

/// CONV-CROWN-24 Shape B (`M = 22`, `slotLog = 16`, `58` occupied half-slots, `Lvm6Q2Place.placeB`,
/// `Lvm6NodeBView.viewB`):
/// - half-slots `0..24` (`[0, 200*2^13)`): active `SP` (`2^13` rows x 200 sub-slots, `spOff = 0`, `spSelBits = 1`)
/// - half-slots `25..28` (`[200*2^13, 225*2^13)`): `Y` (`25` lanes x `2^13` words)
/// - half-slot `29` (`29*2^16`): `X` (`17` lanes x `2^11` words, blocks `928..944`)
/// - half-slot `30` (`30*2^16`): `STREAM_A` + `sigma_A` (`+31*2^11`)
/// - half-slot `31` (`31*2^16`): `STREAM_B` + `sigma_B` (`+31*2^11`)
/// - half-slots `32..57` (`[2^21, 58*2^16)`): interleaved `com` copies 0 & 1 (`13` half-slots each)
/// - half-slots `58..63`: zero padding (`6` half-slots, `lanes = 58`).
pub mod b {
    use super::{MSG_LANES, P17_EVERY_PLACE, SpLay, XL};

    pub const STACK_LOG: usize = 22;
    pub const ROW_LOG: usize = 16;
    pub const LANES: usize = 58;
    pub const RESULT_BASE: usize = 32 << ROW_LOG;
    pub const COM_HALF_SLOTS: usize = 13;
    pub const SP_BASE: usize = 0;
    pub const Y_BASE: usize = 200 << 13;
    pub const X_BASE: usize = 29 << ROW_LOG;
    pub const X_LOG: usize = XL + 1;
    /// Unused placeholder (`B_HOTWIRE = false`), kept aligned so `r3mb` compiles cleanly.
    pub const PTR_BASE: usize = 0;

    pub const fn at(slot: usize, r: usize) -> usize {
        r + (slot << ROW_LOG)
    }

    pub const fn stream_base(c: usize) -> usize {
        (30 + c) << ROW_LOG
    }

    // Old 512-word block to its new rank, shared by the two copies.
    pub const FORWARD: [u16; 1664] = [
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
        16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 1481, 1482, 1483, 1484,
        1485, 1486, 1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494, 1495, 1496, 1497, 1498, 1499, 1500,
        1501, 40, 41, 1502, 42, 43, 1503, 44, 45, 1504, 46, 47, 1505, 48, 1506, 49,
        1507, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 1508, 62, 63,
        1509, 64, 65, 1510, 66, 67, 1511, 68, 69, 70, 1512, 1513, 71, 72, 1514, 1515,
        73, 74, 1516, 1517, 75, 76, 77, 78, 1518, 1519, 1520, 1521, 1522, 1523, 1524, 1525,
        1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 79, 80, 81, 82, 83, 84, 85, 86,
        809, 87, 88, 89, 28, 90, 29, 1534, 1535, 1536, 1537, 1538, 30, 1539, 31, 1540,
        32, 1541, 33, 1542, 1543, 1544, 1545, 1546, 91, 92, 93, 94, 95, 96, 97, 98,
        99, 100, 101, 102, 1547, 1548, 103, 104, 105, 106, 107, 34, 1549, 108, 109, 110,
        35, 36, 37, 38, 111, 112, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819,
        820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835,
        836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851,
        852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867,
        868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883,
        884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899,
        900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915,
        916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931,
        932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947,
        948, 949, 950, 951, 952, 953, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626,
        627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642,
        643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658,
        659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674,
        675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690,
        691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 706,
        707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722,
        723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738,
        739, 740, 741, 742, 743, 744, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963,
        964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979,
        980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 995,
        996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011,
        1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027,
        1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043,
        1044, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 113, 114, 115, 116, 117, 118, 119, 120,
        121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136,
        137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152,
        153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168,
        169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184,
        185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200,
        201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216,
        217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232,
        233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248,
        249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264,
        265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280,
        281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296,
        297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312,
        313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328,
        329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344,
        345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360,
        361, 362, 363, 364, 365, 366, 367, 39, 1550, 1551, 1552, 368, 369, 370, 371, 372,
        373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 1553, 1554, 1555, 1556, 1557,
        1558, 1559, 1560, 1561, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395,
        396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411,
        412, 413, 414, 415, 416, 1562, 1563, 1564, 1565, 1566, 1567, 417, 418, 419, 420, 421,
        422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 1568, 1569,
        1570, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450,
        451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466,
        467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482,
        483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498,
        499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514,
        515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530,
        531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546,
        547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562,
        563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578,
        579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 745, 746, 747, 748,
        749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764,
        765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780,
        781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796,
        797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 1052, 1053, 1054, 1055,
        1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071,
        1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1571, 1572, 591, 592, 1573, 1574,
        1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097,
        1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113,
        1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129,
        1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145,
        1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161,
        1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177,
        1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193,
        1194, 1195, 1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209,
        1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225,
        1226, 1227, 1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241,
        1242, 1243, 1244, 1245, 1246, 1247, 1248, 1249, 1250, 1251, 1252, 1253, 1254, 1255, 1256, 1257,
        1258, 1259, 1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268, 1269, 1270, 1271, 1272, 1273,
        1274, 1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284, 1285, 1286, 1287, 1288, 1289,
        1290, 1291, 1292, 1293, 1294, 1295, 1296, 1297, 1298, 1299, 1300, 1301, 1302, 1303, 1304, 1305,
        1306, 1307, 1308, 1309, 1310, 1311, 1312, 1313, 1314, 1315, 1316, 1317, 1318, 1319, 1320, 1321,
        1322, 1323, 1324, 1325, 1326, 1327, 1328, 1329, 1330, 1331, 1332, 1333, 1334, 1335, 1336, 1337,
        1338, 1339, 1340, 1341, 1342, 1343, 1344, 1345, 1346, 1347, 1348, 1349, 1350, 1351, 1352, 1353,
        1354, 1355, 1356, 1357, 1358, 1359, 1360, 1361, 1362, 1363, 1364, 1365, 1366, 1367, 1368, 1369,
        1370, 1371, 1372, 1373, 1374, 1375, 1376, 1377, 1378, 1379, 1380, 1381, 1382, 1383, 1384, 1385,
        1386, 1387, 1388, 1389, 1390, 1391, 1392, 1393, 1394, 1395, 1396, 1397, 1398, 1399, 1400, 1401,
        1402, 1403, 1404, 1405, 1406, 1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1416, 1417,
        1418, 1419, 1420, 1421, 1422, 1423, 1424, 1425, 1426, 1427, 1428, 1429, 1430, 1431, 1432, 1433,
        1434, 1435, 1436, 1437, 1438, 1439, 1440, 1441, 1442, 1443, 1444, 1445, 1446, 1447, 1448, 1449,
        1450, 1451, 1452, 1453, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462, 1463, 1464, 1465,
        1466, 1467, 1468, 1469, 1470, 1575, 1576, 1577, 1471, 1472, 1473, 1474, 1578, 1579, 1580, 1581,
        593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 1582, 1583, 1584, 1585, 1586, 1587,
        603, 604, 1588, 605, 606, 607, 608, 609, 610, 1589, 1590, 1591, 1592, 1593, 1594, 1595,
        1475, 1476, 1477, 1596, 1597, 1598, 1599, 1600, 1478, 1479, 1480, 1601, 1602, 1603, 1604, 1605,
        1606, 611, 612, 613, 614, 615, 616, 1607, 1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615,
        1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631,
        1632, 1633, 1634, 1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647,
        1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663,
    ];

    /// The 112 spare blocks after Y and 60 after X precede the result lanes.
    /// Ranks 0..40 and 617..809 share a block after checking equality.
    pub fn com_pos(c: usize, u: usize) -> Option<usize> {
        if c >= 2 || u >= (COM_HALF_SLOTS << ROW_LOG) { return None; }
        let rank = FORWARD[u / 512] as usize;
        let block = match rank {
            0..40 => rank,
            40..617 => 2 * rank - 40 + c,
            617..809 => rank + 577,
            _ => 2 * rank - 232 + c,
        };
        let actual = match block {
            0..112 => 3600 + block,
            112..172 => 3780 + block - 112,
            _ => 4096 + block - 172,
        };
        Some(actual * 512 + u % 512)
    }

    pub const SP: SpLay = SpLay {
        stack_log: STACK_LOG,
        sp_log: 13,
        sp_slot_log: 8,
        sp_depth: 3,
        sp_base: SP_BASE,
        y_base: Y_BASE,
        halves: 2,
        streams: [stream_base(0), stream_base(1)],
        x_base: X_BASE,
        x_log: X_LOG,
    };

    const _: () = assert!(
        STACK_LOG == fs6::params::PB.stack_log as usize
            && ROW_LOG + fs6::params::PB.levels[0].fold == STACK_LOG
            && LANES == fs6::params::PB.lanes
            && RESULT_BASE == 1 << 21
            && SP.sp_off() == 0
            && SP.sp_mu() == 21
            && SP.y_off(0) == 200
            && SP.y_idx(0, 0) == 200 << 13
            && SP.y_idx((1 << 13) - 1, 24) == 1_843_199
            && SP.y_idx((1 << 13) - 1, 24) < X_BASE
            && X_BASE >> X_LOG == 928
            && SP.x_idx((1 << X_LOG) - 1, MSG_LANES - 1) < stream_base(0)
            && stream_base(0) == 30 << 16
            && stream_base(1) == 31 << 16
            && stream_base(1) + (1 << 16) == RESULT_BASE
            && RESULT_BASE + (2 * COM_HALF_SLOTS << 16) == LANES << ROW_LOG
            && (LANES << ROW_LOG) <= (1 << STACK_LOG)
    );

    /// Map a `P17_EVERY_PLACE` (`M = 22`) stack word `i17` of copy `c` (`0` or `1`) to its `placeB` address
    /// (`Lvm6NodeBView.viewB`). Returns `None` for unused `com` half-slots `13..15` and outside the 5 live blocks.
    pub fn reloc_opt(c: usize, i17: usize) -> Option<usize> {
        const P: super::Place = P17_EVERY_PLACE;
        assert!(c < 2);
        const SP_START: usize = 1 << 21;
        const SP_END: usize = SP_START + (200 << 12);
        const X_START: usize = P.x_base;
        const X_END: usize = X_START + (MSG_LANES << XL);
        const ST_START: usize = P.stream_base;
        const ST_END: usize = ST_START + (1 << P.stream_log);
        const Y_START: usize = P.y_base;
        const Y_END: usize = Y_START + (25 << 12);
        const COM_START: usize = P.stub_com;
        const COM_END: usize = COM_START + (1 << 20);

        if (SP_START..SP_END).contains(&i17) {
            let u = i17 - SP_START;
            Some(SP.sp_idx((u & ((1 << 12) - 1)) + (c << 12), u >> 12))
        } else if (X_START..X_END).contains(&i17) {
            let u = i17 - X_START;
            Some(SP.x_idx((u & ((1 << XL) - 1)) + (c << XL), u >> XL))
        } else if (ST_START..ST_END).contains(&i17) {
            Some(stream_base(c) + (i17 - ST_START))
        } else if (Y_START..Y_END).contains(&i17) {
            let u = i17 - Y_START;
            Some(SP.y_idx((u & ((1 << 12) - 1)) + (c << 12), u >> 12))
        } else if (COM_START..COM_END).contains(&i17) {
            com_pos(c, i17 - COM_START)
        } else {
            None
        }
    }

    /// [`reloc_opt`], panicking if `i17` has no Shape-B place.
    pub fn reloc(c: usize, i17: usize) -> usize {
        reloc_opt(c, i17).unwrap_or_else(|| panic!("P17 stack word {i17} of copy {c} has no Shape-B place"))
    }
}
