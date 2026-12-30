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

/// S4 `Mask24` `P17` placement (`Lvm6Place.place17`, `M = 22`, `slotLog = 17`, `32` power-of-2 lanes,
/// `κ_s = 12`, `D = 6, S = 4` sponge, zero-midstate tree, no mini-bus):
/// - `tree_in`: `[0, 2^21)` (half-slots `0..15`, 8 raw lanes × `2^18` words, no committed midstate)
/// - `SP`: `[2^21, 2^21 + 100·2^12)` (`slot_sp = 16`, `spSel = 2` on 2 bits, `SP_MU = 20`, `spSegs = 4`)
/// - `X`: `2^21 + 104·2^12 = 2464·2^10 = 2,523,136` (17 lanes × `2^10`)
/// - `STREAM` (`C_rec`): `39·2^16 = 2^21 + 112·2^12 = 2,555,904` (`2^16` words, `recSlot = 39`, `sB = 31·2^11 = 63,488`)
/// - `Y`: `2^21 + 128·2^12 = 640·2^12 = 20·2^17 = 2,621,440` (25 lanes × `2^12`)
/// - half-slots `21, 22, 23`: identically zero
/// - `com`: `3·2^20 = 24·2^17` (half-slots `24..31`, `2^20` words; half-slot `31` zero)
pub const P17_EVERY_PLACE: Place = Place {
    stack_log: 22,
    row_log: 17,
    lanes: 32,
    slot_tree_in: 0,
    slot_tree_mid: 0,
    slot_stream: 19,
    stream_base: 39 << 16,
    stream_log: 16,
    stream_sig: 31 << 11,
    slot_sp: 16,
    sp_slot_log: 8,
    sp_depth: 6,
    y_base: (1 << 21) + (128 << 12),
    // Unused under `every` (mini-bus is disabled); kept aligned so `r3mb` compiles cleanly.
    mb_lo: 0,
    mb_hi: 1 << 14,
    mb_mu: 14,
    x_base: (1 << 21) + (104 << 12),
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
    (idx(SLOT_SP, 0), idx(SLOT_SP, 0) + (100 << SP_LOG)),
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
        && SP_DEPTH == 6
        && STACK_LOG - SP_MU == 2
        && PLACE.x_base == (1 << 21) + (104 << 12)
        && X_OFF0 == 2_464
        && STREAM_BASE == 39 << 16
        && STREAM_LOG == 16
        && REC_OFF == 39
        && STREAM_SIG == 31 << 11
        && Y_BASE == (1 << 21) + (128 << 12)
        && y_off(0) == 640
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

/// EV544-C5 Shape B (`M = 22`, `slotLog = 16`, `60` occupied half-slots, `Lvm6Q2Place.placeB`,
/// `Lvm6NodeBView.viewB`):
/// - half-slots `0..24` (`[0, 200*2^13)`): active `SP` (`2^13` rows x 200 sub-slots, `spOff = 0`, `spSelBits = 1`)
/// - half-slots `25..28` (`[200*2^13, 225*2^13)`): `Y` (`25` lanes x `2^13` words)
/// - half-slot `29` (`29*2^16`): `X` (`17` lanes x `2^11` words, blocks `928..944`)
/// - half-slot `30` (`30*2^16`): `STREAM_A` + `sigma_A` (`+31*2^11`)
/// - half-slot `31` (`31*2^16`): `STREAM_B` + `sigma_B` (`+31*2^11`)
/// - half-slots `32..59` (`[2^21, 60*2^16)`): interleaved `com` copies 0 & 1 (`14` half-slots each, `yTop <= 14*2^16`)
/// - half-slots `60..63`: zero padding (`4` half-slots, `zpB = 4`, `lanes = 60`).
pub mod b {
    use super::{MSG_LANES, P17_EVERY_PLACE, SpLay, XL};

    pub const STACK_LOG: usize = 22;
    pub const ROW_LOG: usize = 16;
    pub const LANES: usize = 60;
    pub const RESULT_BASE: usize = 32 << ROW_LOG;
    pub const COM_HALF_SLOTS: usize = 14;
    pub const SP_BASE: usize = 0;
    pub const Y_BASE: usize = 200 << 13;
    pub const X_BASE: usize = 29 << ROW_LOG;
    pub const X_LOG: usize = XL + 1;
    /// Unused placeholder (`B_HOTWIRE = false`), kept aligned so `r3mb` compiles cleanly.
    pub const PTR_BASE: usize = 0;

    pub const fn at(slot: usize, r: usize) -> usize {
        r + (slot << ROW_LOG)
    }

    /// Y1 (Lean `Lvm6PhBSp.yOfB`): `Y` of a sponge row `x` with `x mod 2^12 < Y_VIRT` is not committed. Its
    /// successor continues the trace hash, so `Y(x, l) = S0(x + 1, l) + [l < 17]·M(x + 1, l)`; the claims read
    /// those cells instead. `Y` is stored for the rows `[Y_VIRT, 2^12)` of each half: blocks `[3008, 3072)` and
    /// `[3072, 4096)`. The cells `y_idx(x, l)` of the virtual rows are free (`relocated_b` puts `com` pages there).
    pub const Y_VIRT: usize = 3008;

    /// Whether row `x` (13 bits) has a virtual `Y`.
    pub const fn y_virtual(x: usize) -> bool {
        x & ((1 << 12) - 1) < Y_VIRT
    }

    pub const fn stream_base(c: usize) -> usize {
        (30 + c) << ROW_LOG
    }

    /// D2 (Lean `Lvm6DupB.dupAddr`): each copy of `Q` checks a signature on the empty trace for a witness-sending
    /// right leaf; in the final proof both copies get the same `σ_leaf`, so the sponge rows `DUP_ROW0 … 2^13 − 1`
    /// (half 1, rows `3584 … 4095`) of the sub-slots below `DUP_SLOTS` (`SP` states and `Y`) repeat half 0's. They
    /// are not committed: the sponge relation, the sponge claims and copy 1's view read them from their twins
    /// (address − 4096), and `relocated_b` puts `com` pages on the cells.
    pub const DUP_ROW0: usize = 7680;
    pub const DUP_SLOTS: usize = 225;

    /// Whether stack word `a` is a duplicated cell (read from `a − 4096`).
    pub const fn dup_cell(a: usize) -> bool {
        a < DUP_SLOTS << 13 && a & ((1 << 13) - 1) >= DUP_ROW0
    }

    pub const X_FRESH: usize = 256;

    /// The first signature rows start new sponges. Their 17 message words
    /// are present in the input checkpoint and need no second physical cell.
    pub const fn x_source(i: usize, lane: usize) -> usize {
        let local = i & ((1 << XL) - 1);
        if local < X_FRESH {
            SP.sp_idx(((i >> XL) << super::HALF_LOG) + super::SPLIT + local, lane)
        } else {
            SP.x_idx(i, lane)
        }
    }

    /// The committed cell behind logical stack address `a` (Lean `Lvm6.Dup.dupAddr`).
    pub const fn dup_addr(a: usize) -> usize {
        if dup_cell(a) { a - 4096 } else { a }
    }

    /// Stage 3: the free tail of a stream half-slot, stream words `STREAM_TAIL0 .. STREAM_TAIL1` (pages 816 … 991 of
    /// 64 words): above the sponge's message words (`17·x + l`, `x < split`), below the signatures (`STREAM_SIG`), and
    /// no word of it is referenced by `Q` (`r3typed` test `pages_audit`). `relocated_b` may put `com` pages there; a
    /// copy's view reads them as stream words too, so the prover mirrors them into the copy's `sflat` assignment.
    pub const STREAM_TAIL0: usize = MSG_LANES * super::SPLIT;
    pub const STREAM_TAIL1: usize = P17_EVERY_PLACE.stream_sig;

    /// Whether stack word `a` lies in a stream half-slot's free tail.
    pub const fn stream_tail(a: usize) -> bool {
        let w = a & ((1 << ROW_LOG) - 1);
        a >= stream_base(0) && a < stream_base(1) + (1 << ROW_LOG) && ((w >= STREAM_TAIL0 && w < STREAM_TAIL1) || w >= 64_704)
    }

    /// The logical stack `q ∘ dup_addr` of a committed stack `q` (Lean `Lvm6.Dup.dupS`), its first `len` words.
    pub fn dup_stack<T: Copy>(q: &[T], len: usize) -> Vec<T> {
        assert!(len <= q.len() && len % (1 << 13) == 0);
        let mut out = q[..len].to_vec();
        for k in 0..DUP_SLOTS.min(len >> 13) {
            let at = (k << 13) + DUP_ROW0;
            out.copy_within(at - 4096..at - 4096 + ((1 << 13) - DUP_ROW0), at);
        }
        out
    }

    /// Closed-form interleaved `com` placement (`Lvm6NodeBView.comB`):
    /// `comB c u = 2^21 + 2^16 * (2 * (u / 2^16) + c) + (u % 2^16)` for `u < 14 * 2^16`, else `None`.
    pub const fn com_pos(c: usize, u: usize) -> Option<usize> {
        if u < (COM_HALF_SLOTS << ROW_LOG) {
            Some(RESULT_BASE + ((2 * (u >> ROW_LOG) + c) << ROW_LOG) + (u & ((1 << ROW_LOG) - 1)))
        } else {
            None
        }
    }

    pub const SP: SpLay = SpLay {
        stack_log: STACK_LOG,
        sp_log: 13,
        sp_slot_log: 7,
        sp_depth: 6,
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
            && fs6::params::PB.lanes == 43 && fs6::params::PB.lanes <= LANES
            && RESULT_BASE == 1 << 21
            && SP.sp_off() == 0
            && SP.sp_mu() == 20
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
            && Y_VIRT % 64 == 0
            && Y_VIRT < super::SPLIT
            && super::HALF_LOG == 12
            // D2: the duplicated rows are the last 512 of half 1, above the virtual rows and the trace rows;
            // every `SP` state and `Y` lane is duplicated, `X` and the streams are not
            && DUP_ROW0 == (1 << 13) - 512
            && DUP_ROW0 - 4096 >= super::SPLIT
            && DUP_SLOTS << 13 == SP.y_idx(0, 24) + (1 << 13)
            && DUP_SLOTS << 13 <= X_BASE
            // stage 3: the stream tails are whole pages of 64 words between the messages and the signatures
            && STREAM_TAIL0 == 816 * 64
            && STREAM_TAIL1 == 992 * 64
            && P17_EVERY_PLACE.stream_log == ROW_LOG
    );

    /// Map a `P17_EVERY_PLACE` (`M = 22`) stack word `i17` of copy `c` (`0` or `1`) to its `placeB` address
    /// (`Lvm6NodeBView.viewB`). Returns `None` for unused `com` half-slots `13..15` and outside the 5 live blocks.
    /// D2: not injective any more: copy 1's `SP` and `Y` words on the rows `3584 … 4095` map to copy 0's cells.
    pub fn reloc_opt(c: usize, i17: usize) -> Option<usize> {
        const P: super::Place = P17_EVERY_PLACE;
        assert!(c < 2);
        const SP_START: usize = 1 << 21;
        const SP_END: usize = SP_START + (100 << 12);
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
            // D2: copy 1's rows `3584 … 4095` are read from copy 0 (Lean `Lvm6NodeBReloc.vB`)
            Some(dup_addr(SP.sp_idx((u & ((1 << 12) - 1)) + (c << 12), u >> 12)))
        } else if (X_START..X_END).contains(&i17) {
            let u = i17 - X_START;
            Some(x_source((u & ((1 << XL) - 1)) + (c << XL), u >> XL))
        } else if (ST_START..ST_END).contains(&i17) {
            Some(stream_base(c) + (i17 - ST_START))
        } else if (Y_START..Y_END).contains(&i17) {
            let u = i17 - Y_START;
            Some(dup_addr(SP.y_idx((u & ((1 << 12) - 1)) + (c << 12), u >> 12)))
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
