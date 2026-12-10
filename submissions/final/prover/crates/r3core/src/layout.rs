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
    /// `SP`'s first word (a block of `2^(sp_log + 6)` words).
    pub sp_base: usize,
    /// `Y`'s first word: lane `l` of row `x` at `y_base + x + 2^sp_log·l`.
    pub y_base: usize,
    /// The halves (one per child) and each half's `STREAM` base.
    pub halves: usize,
    pub streams: [usize; 2],
    /// `X`'s first word and its lane stride `2^x_log` (`X(i, l)` at `x_base + 2^x_log·l + i`).
    pub x_base: usize,
    pub x_log: usize,
    /// C1: the Keccak GKR's depth (12 at P17; shape B's `fs6::params::B_SPONGE_DEPTH`): `SP` holds `25·24/depth`
    /// committed lanes a row, in `2^slot_log` sub-slots of `2^sp_log` words.
    pub depth: usize,
    /// C11: `log₂` of the instances to an RMFE pack in the Keccak GKR's layers: 4 at P17 (the `(16, 24)` RMFE); shape
    /// B's `fs6::params::B_PACK_BITS` (0: unpacked layers).
    pub pack_bits: usize,
}

/// One half's rows: `2^13` (the P17 child's batch).
pub const HALF_LOG: usize = 13;

impl SpLay {
    pub const fn rows(&self) -> usize {
        1 << self.sp_log
    }
    /// C1: `log₂` of `SP`'s sub-slots (`⌈log₂ 25S⌉`, 6 at depth 12).
    pub const fn slot_log(&self) -> usize {
        fs6::params::core_dims(self.depth).2
    }
    /// C1: `SP`'s committed lanes (`25S`).
    pub const fn sp_slots(&self) -> usize {
        25 * fs6::params::core_dims(self.depth).0
    }
    pub const fn sp_mu(&self) -> usize {
        self.sp_log + self.slot_log()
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
    sp_base: idx(SLOT_SP, 0),
    y_base: idx(SLOT_Y, 0),
    halves: 1,
    streams: [idx(SLOT_STREAM, 0), idx(SLOT_STREAM, 0)],
    x_base: PLACE.x_base,
    x_log: XL,
    depth: 12,
    pack_bits: 4,
};
// the generic forms are the constants' at P17 (and P18)
const _: () = assert!(SP17.sp_mu() == SP_MU && SP17.sp_off() == SP_OFF && SP17.rows() == SP_ROWS);
const _: () = assert!(SP17.sp_idx(5, 7) == sp_idx(5, 7) && SP17.y_idx(9, 3) == y_idx(9, 3) && SP17.y_off(4) == y_off(4));
const _: () = assert!(SP17.msg_idx(100, 3) == m_idx(100, 3) && SP17.msg_idx(SPLIT + 7, 2) == x_idx(7, 2));

/// Shape B's stack (`h6-work/SPEC-B.md` §3.1): `M = 23`, slots of `2^18`. C1: three placements ([`BPlace`]): H6's
/// ([`b::H6`], 18 lanes, only at sponge depth 12), the packed one of `proto/b-shallow` ([`b::packed`]) and the Lean
/// plan's at depth 6 ([`b::LEAN6`]), chosen by `fs6::params::B_LAYOUT`.
pub mod b {
    use super::{SpLay, MSG_LANES, XL};
    pub const STACK_LOG: usize = 23;
    pub const ROW_LOG: usize = 18;
    pub const fn at(slot: usize, r: usize) -> usize {
        r + (slot << ROW_LOG)
    }

    /// C1: where shape B's blocks sit (stack words).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct BPlace {
        /// Committed lanes.
        pub lanes: usize,
        /// `com` of copy `c` (`2^20` words each, `2^20`-aligned).
        pub com: [usize; 2],
        /// `SP` (a `2^(14 + slot_log)`-aligned block) and `Y` (25 lanes of `2^14` words, `2^14`-aligned).
        pub sp: usize,
        pub y: usize,
        /// `STREAM` of copy `c` (one slot each, slot-aligned: `C_rec`'s window).
        pub stream: [usize; 2],
        /// `X` (`17·2^11` words, `2^16`-aligned), then the copies' mini-bus counts at `x + 2^16 + 8192c`.
        pub x: usize,
    }

    /// H6's placement (SPEC-B §3.1): `com` 0–7, `SP` 8–11, `Y` 12–13, `STREAM`s 14, 15, `X` and the counts 16, a zero
    /// lane 17 (17 lanes would make a 136-byte leaf, a chain query's length).
    pub const H6: BPlace = BPlace { lanes: 18, com: [0, 1 << 20], sp: at(8, 0), y: 3 << 20, stream: [at(14, 0), at(15, 0)], x: at(16, 0) };

    /// C1's packed placement at sponge depth `depth` (`S = 24/depth` segments), in sub-slots of `2^14` words (16 a
    /// slot): `SP` at word 0 (`25S` sub-slots used of `2^slot_log`), `Y` right after its lanes (sub-slot `25S`), then
    /// `X` (8-sub-slot aligned), the `STREAM`s and `com` where they fit, aligned (the GKR's openings are of the whole
    /// `SP` block, its spare sub-slots folded in: `keccak_gkr::open`'s `spare_slices`).
    pub const fn packed(depth: usize) -> BPlace {
        const fn sub(k: usize) -> usize {
            k << 14
        }
        match depth {
            // SP 0–49, Y 50–74, X 80 (slot 5), STREAMs 6, 7, com 8–15: 16 lanes, 18 committed (128 and 136 B are chain lengths)
            12 => BPlace { lanes: 18, com: [2 << 20, 3 << 20], sp: 0, y: sub(50), stream: [at(6, 0), at(7, 0)], x: at(5, 0) },
            // SP 0–74, Y 75–99, X 104 (slot 6.5), STREAM 7, com 8–15, STREAM 16, zero lane 17: 18 lanes
            8 => BPlace { lanes: 18, com: [2 << 20, 3 << 20], sp: 0, y: sub(75), stream: [at(7, 0), at(16, 0)], x: sub(104) },
            // SP 0–99, Y 100–124, com 8–15, X 16, STREAMs 17, 18: 19 lanes
            6 => BPlace { lanes: 19, com: [2 << 20, 3 << 20], sp: 0, y: sub(100), stream: [at(17, 0), at(18, 0)], x: at(16, 0) },
            // SP 0–149, Y 150–174, X 176 (slot 11), com 12–19, STREAMs 20, 21: 22 lanes, 23 committed (176 B is a chain length)
            4 => BPlace { lanes: 23, com: [3 << 20, 4 << 20], sp: 0, y: sub(150), stream: [at(20, 0), at(21, 0)], x: at(11, 0) },
            // SP 0–199, Y 200–224, X 232 (slot 14.5), STREAM 15, com 16–23, STREAM 24: 25 lanes, 26 committed (200 B is a chain length)
            3 => BPlace { lanes: 26, com: [4 << 20, 5 << 20], sp: 0, y: sub(200), stream: [at(15, 0), at(24, 0)], x: sub(232) },
            _ => panic!("shape B's sponge depth: one of 3, 4, 6, 8, 12"),
        }
    }

    /// The Lean plan's placement at depth 6 (`b-shallow-lean-plan.md` §3.2, `S = 4`): H6's `com` 0–7, `Y` 12–13 and
    /// `STREAM`s 14, 15 unchanged; `SP` the `2^21`-word block at `2^22` (slots 16–23, sub-slots 0–99 used, so slots
    /// 16–22.25); `X` and the counts at slot 8 (counts at `2^21 + 2^16 + 8192c`); 23 lanes (a 184-byte leaf).
    pub const LEAN6: BPlace = BPlace { lanes: 23, com: [0, 1 << 20], sp: 1 << 22, y: 3 << 20, stream: [at(14, 0), at(15, 0)], x: at(8, 0) };

    /// This build's placement (`fs6::params::B_LAYOUT`).
    pub const PLACE: BPlace = match fs6::params::B_LAYOUT {
        0 => H6,
        2 => LEAN6,
        _ => packed(fs6::params::B_SPONGE_DEPTH),
    };
    pub const LANES: usize = PLACE.lanes;
    const _: () = assert!(LANES == fs6::params::B_LANES && LANES <= 32);

    /// `com` of copy `c` (2^20 words).
    pub const fn com_base(c: usize) -> usize {
        PLACE.com[c]
    }
    pub const SP_BASE: usize = PLACE.sp;
    pub const Y_BASE: usize = PLACE.y;
    pub const fn stream_base(c: usize) -> usize {
        PLACE.stream[c]
    }
    pub const X_BASE: usize = PLACE.x;
    pub const X_LOG: usize = XL + 1;
    /// The mini-bus counts of copy `c` (each `< 8192` words from its base).
    pub const fn counts_base(c: usize) -> usize {
        X_BASE + (1 << 16) + 8192 * c
    }
    pub const SP: SpLay = SpLay {
        stack_log: STACK_LOG,
        sp_log: 14,
        sp_base: SP_BASE,
        y_base: Y_BASE,
        halves: 2,
        streams: [stream_base(0), stream_base(1)],
        x_base: X_BASE,
        x_log: X_LOG,
        depth: fs6::params::B_SPONGE_DEPTH,
        pack_bits: fs6::params::B_PACK_BITS,
    };
    // SPEC-B §3.1's literals (H6)
    const _: () = assert!(
        fs6::params::B_LAYOUT != 0
            || (SP.sp_off() == 2 && SP.sp_mu() == 20 && SP.y_off(0) == 192 && SP.y_idx(0, 0) == at(12, 0)
                && SP.y_idx((1 << 14) - 1, 24) < at(14, 0) && stream_base(1) == 15 << 18 && com_base(1) + (1 << 20) == SP_BASE)
    );
    const _: () = assert!(SP.x_idx((1 << X_LOG) - 1, MSG_LANES - 1) < counts_base(0));

    /// The placement's blocks as stack-word ranges, `(lo, hi, name)`: `SP`'s used lanes, `Y`, `X` and the counts, the
    /// `STREAM`s, the `com`s.
    pub const fn blocks(p: &BPlace, depth: usize) -> [(usize, usize); 8] {
        let sp_used = 25 * fs6::params::core_dims(depth).0;
        [
            (p.sp, p.sp + (sp_used << 14)),
            (p.y, p.y + (25 << 14)),
            (p.x, p.x + (MSG_LANES << X_LOG)),
            (p.x + (1 << 16), p.x + (1 << 16) + 2 * 8192),
            (p.stream[0], p.stream[0] + (1 << ROW_LOG)),
            (p.stream[1], p.stream[1] + (1 << ROW_LOG)),
            (p.com[0], p.com[0] + (1 << 20)),
            (p.com[1], p.com[1] + (1 << 20)),
        ]
    }

    /// The static checks of a placement: alignments, the blocks pairwise disjoint and inside the committed lanes,
    /// and `SP` a whole aligned block of the stack.
    pub const fn check(p: &BPlace, depth: usize) -> bool {
        let slot_log = fs6::params::core_dims(depth).2;
        let b = blocks(p, depth);
        let mut ok = p.sp % (1 << (14 + slot_log)) == 0
            && p.y % (1 << 14) == 0
            && p.x % (1 << 16) == 0
            && p.stream[0] % (1 << ROW_LOG) == 0
            && p.stream[1] % (1 << ROW_LOG) == 0
            && p.com[0] % (1 << 20) == 0
            && p.com[1] % (1 << 20) == 0
            && p.sp + (1 << (14 + slot_log)) <= 1 << STACK_LOG;
        let mut i = 0;
        while i < b.len() {
            ok = ok && b[i].0 < b[i].1 && b[i].1 <= p.lanes << ROW_LOG;
            let mut j = i + 1;
            while j < b.len() {
                ok = ok && (b[i].1 <= b[j].0 || b[j].1 <= b[i].0);
                j += 1;
            }
            i += 1;
        }
        // the lanes hold the blocks, with at most two zero lanes (the length rule's)
        let mut top = 0;
        let mut k = 0;
        while k < b.len() {
            if b[k].1 > top {
                top = b[k].1;
            }
            k += 1;
        }
        let need = top.div_ceil(1 << ROW_LOG);
        ok && p.lanes >= need && p.lanes <= need + 2
    }
    const _: () = assert!(check(&H6, 12) && check(&packed(12), 12) && check(&packed(8), 8) && check(&packed(6), 6));
    const _: () = assert!(check(&packed(4), 4) && check(&packed(3), 3) && check(&LEAN6, 6));
    // the Lean plan's literals: `SP` selector `2` on 2 bits, counts base `2^21 + 2^16`, `Y` and the `com`s as H6's
    const _: () = assert!(
        fs6::params::B_LAYOUT != 2
            || (SP.sp_mu() == 21 && SP.sp_off() == 2 && counts_base(0) == (1 << 21) + (1 << 16) && SP.y_off(0) == 192
                && X_BASE >> 11 == 1 << 10 && SP_BASE >> 14 == 256 && com_base(0) == 0 && stream_base(0) == 14 << 18)
    );
    const _: () = assert!(check(&PLACE, fs6::params::B_SPONGE_DEPTH));

    /// The stack word of shape B that holds what a P17 node step keeps at stack word `i17` of copy `c`'s child
    /// (`T`/`com`, `STREAM`, `Y`, the mini-bus counts, `X`; SPEC-B §3.1). Panics on any other P17 word.
    pub fn reloc(c: usize, i17: usize) -> usize {
        use super::P17_PLACE as P;
        assert!(c < 2);
        let (slot, w) = (i17 >> P.row_log, i17 & ((1 << P.row_log) - 1));
        if i17 >= P.stub_com && i17 < P.stub_com + (1 << 20) {
            com_base(c) + (i17 - P.stub_com)
        } else if slot == P.slot_stream {
            stream_base(c) + w
        } else if slot == P.slot_y {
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
