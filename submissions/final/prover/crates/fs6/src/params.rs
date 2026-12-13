//! `docs/lvm6/wp/PARAM/params6.json` (frozen 2026-11-22) and FORMAT6's `Shape` as constants: the prover reads
//! every WHIR parameter from here, never from leanVM's `f64` search (FORMAT6 §9, P1 §5). `tests::matches_json`
//! checks these literals against the JSON file when it is present.

/// One WHIR level (FORMAT6 §5 table, `params6.json` `levels[i]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Level {
    /// `log2` of the positions (= leaves): `log_msg_cols + log_inv_rate`.
    pub ht: u32,
    /// `log2` of the cap.
    pub lv: u32,
    /// Bytes of one leaf: 368 at level 0 (46 `K` words), 256 at levels 1–4 (16 `E` values).
    pub leaf_bytes: usize,
    /// Openings `t`.
    pub queries: usize,
    /// Fold rounds `ℓ` (initial fold at level 0).
    pub fold: usize,
    pub log_msg_cols: u32,
    pub log_inv_rate: u32,
    pub agreement_end: u64,
    pub grind_fold: u32,
    pub grind_ood: u32,
    pub grind_query: u32,
}

impl Level {
    /// Path queries of one opening: `ht − lv` node queries.
    pub const fn path(&self) -> usize {
        (self.ht - self.lv) as usize
    }
    /// Positions one draw gives: `⌊128/ht⌋`.
    pub const fn per_draw(&self) -> usize {
        128 / self.ht as usize
    }
    /// Draws for the positions: `⌈t / ⌊128/ht⌋⌉`.
    pub const fn position_draws(&self) -> usize {
        self.queries.div_ceil(self.per_draw())
    }
    /// Bytes of one opening in `BODY`: the leaf and `ht − lv` siblings.
    pub const fn opening_bytes(&self) -> usize {
        self.leaf_bytes + 32 * self.path()
    }
    /// Cap bytes `32·2^lv`.
    pub const fn cap_bytes(&self) -> usize {
        32 << self.lv
    }
}

/// FORMAT6's `Shape` (the constants V_S, R1 and the prover share). Sub-schedules of §T are not frozen: their
/// counts are not here (see `schedule.rs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// `log2 N★` (blocks of a leaf): 18 (`P18`), 17 (`P17`).
    pub log_blocks: u32,
    /// Stack variables `M`: 25 (`P18`), 24 (`P17`).
    pub stack_log: u32,
    /// Tree batch `κ` and sponge batch `κ_s`.
    pub kappa: u32,
    pub kappa_s: u32,
    /// Occupied stack lanes (slots): 46.
    pub lanes: usize,
    /// `v = phiVars` of the accumulator point in `HDR` (≤ 56). NOT FROZEN (§T, CD): provisional value.
    pub phi_vars: usize,
    /// The WHIR levels (FORMAT6 v2.2: generic in their number; `P18` has 5, refv's `T15` 3).
    pub levels: &'static [Level],
    /// `λ₀` batch grind (§6.5).
    pub grind_batch: u32,
    /// Final polynomial coefficients sent at level 4 (`2^3 + 4`).
    pub final_coeffs: usize,
    /// Tail sumcheck rounds after `OPEN(4)` and their grind.
    pub tail_rounds: usize,
    pub grind_tail: u32,
    /// `J₀`: `V_S` rejects more stacked claims.
    pub j0: usize,
    /// `qV` of `claim.json`.
    pub qv: usize,
    /// R9 (FORMAT6 v2.6): §6.4a's relayout rounds (`C_rec`'s window is `2^relayout` words: one stack slot).
    pub relayout: usize,
    /// R9: §6.3's `B = ⌊L/136⌋ + 1`, the sponge rows of the child's trace digest (`L = hashedLen6 (planOf sh)`).
    pub trace_rows: usize,
    /// R9: §7's `qS` and `|π|` (literals; `kat.rs` checks them against the schedule).
    pub qs: usize,
    pub pi_len: usize,
}

const fn level(
    ht: u32,
    lv: u32,
    leaf_bytes: usize,
    queries: usize,
    fold: usize,
    log_msg_cols: u32,
    log_inv_rate: u32,
    agreement_end: u64,
    grind_query: u32,
) -> Level {
    Level { ht, lv, leaf_bytes, queries, fold, log_msg_cols, log_inv_rate, agreement_end, grind_fold: 10, grind_ood: 18, grind_query }
}

const P18_LEVELS: [Level; 5] = [
    level(21, 7, 368, 110, 6, 19, 2, 1_053_300, 19),
    level(20, 6, 256, 45, 4, 15, 5, 188_173, 17),
    level(19, 5, 256, 28, 4, 11, 8, 34_227, 18),
    level(18, 5, 256, 21, 4, 7, 11, 6_525, 17),
    level(17, 5, 256, 18, 4, 3, 14, 1_548, 13),
];

/// `P18`, the season-6 shape before the port (rate ¼, `M = 25`).
pub const P18: Shape = Shape {
    log_blocks: 18,
    stack_log: 25,
    kappa: 19,
    kappa_s: 13,
    lanes: 46,
    phi_vars: PHI_VARS_PROVISIONAL,
    levels: &P18_LEVELS,
    grind_batch: 17,
    final_coeffs: 12,
    tail_rounds: 3,
    grind_tail: 2,
    j0: 1024,
    qv: 16384,
    relayout: 19,
    trace_rows: 4002,
    qs: 4349,
    pi_len: 238_152,
};

/// R9 (P17-freeze §1.1, FORMAT6 v2.6): the levels of `P17` (`M = 24`, `n = 2^17`). Queries, caps and folds as `P18`;
/// heights one lower; level 4's query grind 18 (no bind, v2.6 §4).
const P17_LEVELS: [Level; 5] = [
    level(20, 7, 368, 110, 6, 18, 2, 526_656, 19),
    level(19, 6, 256, 45, 4, 14, 5, 94_049, 17),
    level(18, 5, 256, 28, 4, 10, 8, 17_103, 18),
    level(17, 5, 256, 21, 4, 6, 11, 3_282, 17),
    level(16, 5, 256, 18, 4, 2, 14, 933, 18),
];

/// R9: `P17`, the shape at `n = 2^17` blocks a step (P17-freeze §1.1): `κ = 18`, `M = 24`, `tail = 2`,
/// `finalLen = 8`, 18 relayout rounds, `B = 3,816`; `qS = 4,106`, `|π| = 230,424`.
pub const P17: Shape = Shape {
    log_blocks: 17,
    stack_log: 24,
    kappa: 18,
    kappa_s: 13,
    lanes: 46,
    phi_vars: PHI_VARS_PROVISIONAL,
    levels: &P17_LEVELS,
    grind_batch: 17,
    final_coeffs: 8,
    tail_rounds: 2,
    grind_tail: 2,
    j0: 1024,
    qv: 16384,
    relayout: 18,
    trace_rows: 3816,
    qs: 4106,
    pi_len: 230_424,
};

/// P17F: one WHIR level of a final-step shape (its own fold, OOD and query grinds).
#[allow(clippy::too_many_arguments)]
const fn level_f(
    ht: u32,
    lv: u32,
    leaf_bytes: usize,
    queries: usize,
    fold: usize,
    log_msg_cols: u32,
    log_inv_rate: u32,
    agreement_end: u64,
    grind_fold: u32,
    grind_ood: u32,
    grind_query: u32,
) -> Level {
    Level { ht, lv, leaf_bytes, queries, fold, log_msg_cols, log_inv_rate, agreement_end, grind_fold, grind_ood, grind_query }
}

/// H7 (`h7-work/SPEC-S.md` v2; frozen 2026-11-27 07:35 as "C4″", `H7-LOG.md` FREEZE): the levels of `P17S`, the speed
/// shape of every `P17`-class proof (node steps 1–15 and step 16's leaf child). Level 0 as `P17` (height 20, fold 6,
/// rate ¼, cap `2^7`), 117 queries; later rates `1/16, 2^-8, 2^-9, 2^-10` (heights 18, 18, 15, 12: levels 1 and 2 share
/// height 18 and cap `2^6`); caps `2^[7,6,6,6,6]`; queries `[117, 56, 28, 28, 29]`; fold grind 10, OOD grinds
/// `[16, 16, 16, 16, 13]`, query grinds `[14, 18, 20, 12, 10]`; batch grind 17. `|π| = 247,528`, `qS = 4,270`.
const P17S_LEVELS: [Level; 5] = [
    level_f(20, 7, 368, 117, 6, 18, 2, 528_103, 10, 16, 14),
    level_f(18, 6, 256, 56, 4, 14, 4, 66_791, 10, 16, 18),
    P17S_L2,
    level_f(15, 6, 256, 28, 4, 6, 9, 1_640, 10, 16, 12),
    level_f(12, 6, 256, 29, 4, 2, 10, 235, 10, 13, 10),
];

/// H7: `P17S`, the shape of a `p17` build (it replaces `P17`, which no build produces any more): `P17` with the levels
/// [`P17S_LEVELS`] (batch grind 17, `P17`'s). Every part from §6.2 to §6.4b is `P17`'s item for item (the same layout,
/// `κ`, `κ_s`, sub-schedules; §6.1's OOD grind is level 0's 16), except that a node step's sponge reads a `P17S` child's
/// trace digest: `B = 4,020` rows (`schedule::trace_len`). `qS = 4,270`, `|π| = 247,528` (`kat.rs` checks all three).
pub const P17S: Shape = Shape {
    levels: &P17S_LEVELS,
    grind_batch: if S_J0 { 13 } else { 17 },
    j0: if S_J0 { P17S_J0 } else { 1024 },
    trace_rows: P17S_TRACE_ROWS,
    qs: if S_L2Q { 4284 } else { 4270 },
    pi_len: if S_L2Q { 248_168 } else { 247_528 },
    ..P17
};
/// `P17S`'s `B = ⌊L/136⌋ + 1` (the test `kat::p17s_counts` checks it against `schedule::trace_len`): 4,032 with the
/// 29th level-2 opening ([`S_L2Q`]), else 4,020.
const P17S_TRACE_ROWS: usize = if S_L2Q { 4032 } else { 4020 };

/// m2a (d), Q re-freeze: `P17S`'s batch row `(J₀ + 3)·L₀` at the actual counts. `J₀` = 53, the stacked claims every
/// `P17S` transcript has (Lean `Lvm6NodeTail.stacked_len`: claim 0, 13 tree, 30 sponge, 4 typed, 3 mini-bus, and the two
/// slice sets; refv's `FULL_CLAIMS`), and `L₀` = 69, level 0's list (Lean `L₀_P17`), so the row is `56·69 = 3,864`
/// and the least admitted batch grind is 13 (`8·3,864 ≤ 7·2^13`; 12 fails), was 17 at `(1024 + 3)·111`. `V_S` already
/// rejects more than `J₀` claims (`stack::batch`), so an honest proof meets the bound exactly. 1 (default): on; 0: H7's row.
/// Dev: the build-time variable `LVM6_S_J0`.
pub const S_J0: bool = match env_usize(option_env!("LVM6_S_J0"), 1) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_S_J0: 0 or 1"),
};
/// `J₀` of `P17S` under [`S_J0`].
pub const P17S_J0: usize = 53;
/// m2a (c), Q re-freeze: `P17S` level 2 opens 29 positions (was 28) at query grind 16 (was 20): the least grind its
/// query message admits at 29 (`queryMsgOK` at `A_end = 17,812`, `ℓ' = 106` (level 3's list): `g* = 15.78`), and 28 fail at 16
/// (`queryOK`'s minimality). `+640 B` per `P17S` proof (one 256-B leaf and 12 siblings), `qS + 14` (13 opening
/// queries, one position draw), the trace stream's `B` 4,020 → 4,032; `2^20 − 2^16 = 983,040` fewer expected grind
/// hashes per proof. 1 (default): on; 0: H7's level. Dev: the build-time variable `LVM6_S_L2Q`.
pub const S_L2Q: bool = match env_usize(option_env!("LVM6_S_L2Q"), 1) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_S_L2Q: 0 or 1"),
};
/// `P17S`'s level 2 under [`S_L2Q`].
const P17S_L2: Level =
    if S_L2Q { level_f(18, 6, 256, 29, 4, 10, 8, 17_812, 10, 16, 16) } else { level_f(18, 6, 256, 28, 4, 10, 8, 17_812, 10, 16, 20) };

/// P17F (dev alternative, superseded by [`P17G`]): `P17` with the level-0 rate `1/16` (heights 22…18), five levels, so that its read
/// widths are `P17`'s item for item; caps `2^[6,5,5,6,5]` (level 3's and 4's caps are `P17`'s at the same
/// `(height, row width)`, the scheme's cap rule `capOfL`); queries `[53, 31, 22, 17, 15]`; fold grind 12, OOD grinds
/// `[19, 20, 20, 20, 19]`, query grinds `[23, 21, 20, 21, 22]`; batch grind 18 (`ℓ₀ = 166`). `p17f-work/model`
/// (`p17f4.json`): every ledger row passes the transcribed `Lvm6Params17` checks; `|π| = 176,840`, `qS = 3,273`.
const P17F_LEVELS: [Level; 5] = [
    level_f(22, 6, 368, 53, 6, 18, 4, 1_058_082, 12, 19, 23),
    level_f(21, 5, 256, 31, 4, 14, 7, 188_492, 12, 20, 21),
    level_f(20, 5, 256, 22, 4, 10, 10, 34_253, 12, 20, 20),
    level_f(19, 6, 256, 17, 4, 6, 13, 6_567, 12, 20, 21),
    level_f(18, 5, 256, 15, 4, 2, 16, 1_866, 12, 19, 22),
];

/// P17F (dev alternative): a final step's shape (`HDR` magic [`crate::schedule::MAGIC_F`], `b = 1`); every part before
/// the opening is `P17`'s, so the same layout, circuit `Q` and sub-schedules serve both.
pub const P17F: Shape = Shape { levels: &P17F_LEVELS, grind_batch: 18, qs: 3273, pi_len: 176_840, ..P17 };

/// P17G (the shipped final-step shape; lead decision 2026-11-26, LEAN's CONTRACT CHANGE REQUEST, Lean commit 611317c):
/// `P17F` with `P17`'s grinds where the WHIR layer freezes them, fold grind 10 and OOD grind 18 at every level, so that
/// `Whir.RowsOK` holds as is (`lean/Lvm6Params17G.lean`, `rowsOK_P17G`). Heights 22…18, caps `2^[6,5,5,6,5]`, read
/// widths and magic as `P17F`; queries `[54, 31, 22, 18, 15]`, query grinds `[22, 22, 21, 18, 22]`, batch grind 18
/// (`ℓ₀ = 136`); agreement ends from `p17f-work/lean-model/p17g.json`. `|π| = 178,392`, `qS = 3,304`.
const P17G_LEVELS: [Level; 5] = [
    level_f(22, 6, 368, 54, 6, 18, 4, 1_060_198, 10, 18, 22),
    level_f(21, 5, 256, 31, 4, 14, 7, 191_450, 10, 18, 22),
    level_f(20, 5, 256, 22, 4, 10, 10, 35_745, 10, 18, 21),
    level_f(19, 6, 256, 18, 4, 6, 13, 7_261, 10, 18, 18),
    level_f(18, 5, 256, 15, 4, 2, 16, 1_908, 10, 18, 22),
];
pub const P17G: Shape = Shape { levels: &P17G_LEVELS, grind_batch: 18, qs: 3304, pi_len: 178_392, ..P17 };

/// H3 (P17H, the shipped final-step shape): `P17G` without its level 4. Levels 0–3 are `P17G`'s (heights 22…19, caps
/// `2^[6,5,5,6]`, queries `[54,31,22,18]`, fold grind 10, OOD grind 18, query grinds `[22,22,21,18]`, batch 18); level 3
/// is the final level: its residual polynomial (6 variables) is sent in the clear, `2^6 + 4 = 68` coefficients, then
/// 6 tail rounds. Level 3's query row now has no next list (`ℓ' = 0`): 18 queries at grind 18 still pass.
/// `h3-work/model/price_h3.py`: every ledger row passes the transcribed checks; `|π| = 168,024`, `qS = 3,079`.
/// Read widths: `P17`'s up to level 3's fold rounds, then the final level's own (the union scheme's read rule needs the
/// statement-dependent `rw`).
const P17H_LEVELS: [Level; 4] = [P17G_LEVELS[0], P17G_LEVELS[1], P17G_LEVELS[2], P17G_LEVELS[3]];
pub const P17H: Shape =
    Shape { levels: &P17H_LEVELS, grind_batch: 18, final_coeffs: 68, tail_rounds: 6, qs: 3079, pi_len: 168_024, ..P17 };

/// Offsets into the committed row, before packing. Stack lane 29 is the unused
/// sponge range [232,240) in units of 2^14 words. The leaf stores slots 49 down to 0.
pub const PB_ZERO_OFFSET: usize = (50 - 1 - 29) * 8;

/// Shape B (pure-node final proof, `D = 3, S = 8` multi-segment sponge GKR, tight spare-slot packing,
/// 3-level rate-jump WHIR B1): stack `2^23`; the deployed C2 row (l22) commits 46 `2^17`-word lanes
/// (368-B L0 leaf), folds [6, 4, 5], R = [6, 9, 13], heights [23, 22, 21]. The other rows describe development variants.
/// Shape B uses κ_s = 14, tail = 8 and 261 final coefficients followed by a final-level bind.
/// The no-fold schedule with slice zero derived has raw length 101,960 bytes and qS = 2,195.
/// See schedule::fixed_parts_b and the shape counts in kat.rs.
const PB_LEVELS: [Level; 3] = pb_slack_levels(pb_ood2_levels(PB_LEVELS_LADDER));
const PB_LEVELS_LADDER: [Level; 3] = if B_C2 {
    // l22: asymmetric ks=(6,4,5) on ht=[23,22,21] (R=[6,9,13], lanes=50, queries=[36,24,17],
    // fold=[10,10,11], OOD=[20,19,21], query=[21,22,20], batch=19; A_end=[1_064_880, 195_268, 25_457], lists=[227, 208, 515]).
    [
        level_f(23, 0, if B_SWAP { 8 * PB_L0_WORDS } else { 400 }, 36, 6, 17, 6, 1_064_880, 10, 20, 21),
        level_f(22, 0, 256, 24, 4, 13, 9, 195_268, 10, 19, 22),
        level_f(21, 0, 512, 17, 5, 8, 13, 25_457, 11, 21, 20),
    ]
} else if B_DRAWS {
    // L8 (b), 081de799's cheaper conditional draws on this ladder: lower agreement ends at levels 1 and 2 cut their
    // query grinds 22 → 20 and 18 → 16; the larger lists (274, 231) raise their OOD grinds to 20 and 19. Every row
    // passes `Params17B.whirOK` (transcribed in `tools/l8-sim/whir.py`; witnesses in `Params17B.levels`, notes §3).
    [
        level_f(24, 0, 208, 36, 5, 18, 6, 2_149_686, 10, 18, 22),
        level_f(23, 0, 512, 22, 5, 13, 10, 277_432, 10, 20, 20),
        level_f(22, 0, 512, 17, 5, 8, 14, 43_251, 10, 19, 16),
    ]
} else {
    [
        level_f(24, 0, 208, 36, 5, 18, 6, 2_149_686, 10, 18, 22),
        level_f(23, 0, 512, 22, 5, 13, 10, 288_744, 10, 18, 22),
        level_f(22, 0, 512, 17, 5, 8, 14, 45_856, 10, 18, 18),
    ]
};
pub const PB: Shape = Shape {
    // H7: built on `P17S`: `trace_rows` is the children's `B` (both children are `P17S` proofs); `P17S` and `P17`
    // agree on every other field shape B inherits (`log_blocks`, `κ`, `phiVars`, `relayout`, `J₀`, `qV`)
    stack_log: 23,
    kappa_s: 14,
    lanes: if B_C2 && B_SWAP { PB_L0_WORDS } else if B_C2 { 50 } else { 26 },
    levels: &PB_LEVELS,
    grind_batch: if B_FRAC { crate::codec::t_ceil_bits(PB_POW.batch) } else if B_J0 { PB_J0_BATCH_GRIND } else if B_C2 { 19 } else { 18 },
    final_coeffs: 261,
    tail_rounds: 8,
    qs: (2258 + PB_DQ + PB_C2_DQ + PB_OOD2_DQ) as usize,
    pi_len: (105_264 + PB_DB + PB_C2_DB + PB_OOD2_DB) as usize,
    // m2a: shape B keeps its own `J₀` (Lean `Params17B.stackedClaims`), whatever `P17S`'s; B_J0: the actual claim count
    j0: if B_J0 { PB_J0 } else { 1024 },
    ..P17S
};

/// A build-time variable as a number (`default` if unset).
const fn env_usize(v: Option<&str>, default: usize) -> usize {
    match v {
        None => default,
        Some(s) => {
            let b = s.as_bytes();
            assert!(!b.is_empty(), "an empty number");
            let (mut i, mut n) = (0, 0);
            while i < b.len() {
                assert!(b[i].is_ascii_digit(), "a decimal number");
                n = 10 * n + (b[i] - b'0') as usize;
                i += 1;
            }
            n
        }
    }
}

/// L7/C12 (H+, ported from L6's `6fdd84c`, `notes/c12-typed-minibus.md` §3.2): shape B replaces its mini-bus
/// (offline memory checking of the children's cap-digest `readd`s: fingerprint, push/pull/count grand-product GKR at
/// depth 13) by a Hotwire-style one-hot lookup: one committed pointer word per read row (`2^HOT_M` rows, the counts'
/// words), four one-hot chunks of 3 bits; the index side (`HOT_W` rounds of degree 2) batched into §6.4a's wiring
/// sumcheck, the row side (`HOT_M` eq-factored rounds of degree 5, the mirror one-hot check folded in) after the
/// folds, and the pointers' 32 bit-slices ring-switched with §6.5's (otherwise unused in shape B) tree map. 1
/// (default): the lookup, this entry's bytes (`l7-hplus`). Dev only: the build-time variable `LVM6_B_HOTWIRE=0`
/// rebuilds d1fe85b6's mini-bus.
pub const B_HOTWIRE: bool = match env_usize(option_env!("LVM6_B_HOTWIRE"), 1) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_B_HOTWIRE: 0 or 1"),
};
/// L8 (a), 62d0a5bc's packed labels: shape B's truncated Merkle trees clear the low 28 bits of each child's word 3
/// (bytes 24..27 and the low nibble of byte 27) in node queries, and the compact payload carries each pruned sibling
/// as a 228-bit label (bytes 0..24, the high nibble of byte 27, bytes 28..32; little-endian bit fields), each opening
/// batch starting on a byte. 1 (default): this entry's bytes (`l8`); 0: 29-byte siblings. Dev: the build-time variable
/// `LVM6_B_LABEL228` (0 or 1); `keccak256` reads the same variable for its in-register trim mask.
pub const B_LABEL228: bool = match env_usize(option_env!("LVM6_B_LABEL228"), 1) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_B_LABEL228: 0 or 1"),
};
const _: () = assert!(B_LABEL228 == keccak256::TRIM_LABEL228, "fs6 and keccak256 must agree on LVM6_B_LABEL228");
/// L8 (b), 081de799's cheaper conditional draws: the lower level-1/2 query grinds of [`PB_LEVELS`] and the
/// cost-priced opening thresholds (`r3core::open6::compact_level_budget`). 1 (default): this entry's ladder and
/// cascade (`l8`); 0: l7-hplus's. Dev: the build-time variable `LVM6_B_DRAWS` (0 or 1).
pub const B_DRAWS: bool = match env_usize(option_env!("LVM6_B_DRAWS"), 1) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_B_DRAWS: 0 or 1"),
};
/// L9 C2 (`notes/l9-proto.md` §2): shape B's WHIR ladder with a per-level fold grind (12 at level 2), level 2 at 16
/// queries, query grinds `[21, 20, 20]`, OOD grinds `[20, 20, 21]`, batch grind 19 and the re-priced opening tables and
/// payload cap. 1 (default): this entry's bytes (`l9`); 0: `l8`'s ladder and bytes. Dev: the build-time variable
/// `LVM6_B_C2` (0 or 1).
pub const B_C2: bool = match env_usize(option_env!("LVM6_B_C2"), 1) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_B_C2: 0 or 1"),
};
const _: () = assert!(!B_C2 || (B_DRAWS && B_LABEL228 && B_HOTWIRE), "C2 is priced on l8's labels, draws and H+");
/// l18-k645 (`B_C2`): ks=(6,4,5) on ht=[23,22,21] (`qS = 2,196`, raw `|π| = 102,640`).
const PB_Q35: bool = PB_SLACK_LADDER && B_FRAC && B_FOLDG && B_SWAP;
pub const PB_C2_DQ: isize = (if PB_Q35 { -31 - 25 } else if B_C2 { -31 } else { 0 }) + PB_R7_DQ;
/// C32 B_R7: 35 openings of 24 trace entries and 7 position draws become 30 of 25 and 6 (`-91`); the raw openings
/// `35·(368 + 32·23)` become `30·(368 + 32·24)` (`-4,560` bytes).
pub const PB_R7_DQ: isize = if B_R7 { 30 * 25 + 6 - (35 * 24 + 7) } else { 0 };
pub const PB_R7_DB: isize = if B_R7 { 30 * (368 + 32 * 24) - 35 * (368 + 32 * 23) } else { 0 };
pub const PB_C2_DB: isize = if B_C2 && B_SWAP {
    let row = 8 * PB_L0_WORDS as isize;
    800 - 36 * (400 - row) - (if PB_Q35 { row + 23 * 32 } else { 0 }) + PB_R7_DB
} else if B_C2 { 800 } else { 0 };
/// L37s: the slack package (`notes/l37s-slack-port.md`): B_J0 + B_OOD2 (levels 0–2, independent points) + B_FRAC +
/// B_FOLDG, this entry's bytes. 1 (default): each of those flags defaults to on; 0: each defaults to off, which rebuilds
/// this base's (398b348, e212043a) proof byte for byte. Each flag can still be set on its own (A/B). Dev: `LVM6_B_SLACK` (0 or 1).
pub const B_SLACK: bool = match env_usize(option_env!("LVM6_B_SLACK"), 1) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_B_SLACK: 0 or 1"),
};
/// L11a B_J0 (study, `notes/l11a-slack-proto.md` §1): shape B's `J₀` is the schedule's actual stacked-claim count, not
/// the cap 1024, so the batch row `(J₀ + 3)·ℓ₀` (ℓ₀ = 227, level 0's list) admits grind 12 instead of 19. `V` already
/// rejects more than `J₀` claims (refv `stack::batch`), so honest proofs meet the guard with equality. 0 (default):
/// `J₀ = 1024`, batch grind 19. Dev: the build-time variable `LVM6_B_J0` (0 or 1).
pub const B_J0: bool = match env_usize(option_env!("LVM6_B_J0"), B_SLACK as usize) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_B_J0: 0 or 1"),
};
const _: () = assert!(!B_J0 || (B_C2 && B_WIRE_DIET && B_ONEFOLD && B_SWAP), "B_J0 is priced on this base's ladder with DIET-Wire v2 and one-fold");
/// B_J0: shape B's stacked claims (l29): the commitment (claim 0), the sponge's input ring, `MidSumB`, the caller
/// opening and `LinkSumB`, the typed region total, read sum and seed value, the pointer ring (`prove_b`'s assert;
/// refv `FULL_CLAIMS_B`).
/// B_OOD2 with level 0: the second OOD claim of §6.1 (claim 1) makes one more.
pub const PB_CLAIMS: usize = (if B_NOLINK { 9 } else { 12 }) + B_OOD2_L0 as usize;
/// B_J0: level 0's list at this base's end `A₀ = 1,064,880` (`listOf`, `Params17B.lists_eq`); the re-optimised ladder's at
/// its end ([`PB_SLACK_LISTS`]).
pub const PB_LIST0: usize = if PB_SLACK_LADDER { PB_SLACK_LISTS[0] } else { 227 };
/// B_J0: `J₀` and the least batch grind its row admits (`8·(J₀ + 3)·ℓ₀ ≤ 7·2^g`: 12·227 = 2,724, g 12; 11 fails).
pub const PB_J0: usize = PB_CLAIMS;
pub const PB_J0_BATCH_GRIND: u32 = grind_for(((PB_J0 + 3) * PB_LIST0) as u128);
const _: () = assert!(!B_J0 || PB_J0_BATCH_GRIND == 12 || PB_SLACK_LADDER);
/// L11a B_OOD2 (study, `notes/l11a-slack-proto.md` §2): two OOD samples per WHIR level of shape B. The level's OOD
/// group draws two points `z, z'` (`G(g), D(2ν − 1)`) and the prover sends both answers (`E(2)`). Two distinct list
/// members agree on both independent points with probability `≤ (μ/|E|)²`, so the row is `C(ℓ,2)·μ²/|E|` (≈ 2^-228)
/// and the grind 0: the group's nonce is the constant 0 (absorbed in the logical proof, 0 bytes in the ShortFront).
/// The query batch after the two claims is `λ·y + λ²·y' + λ³·Σ λ^q`, so the next level's query row carries
/// `(w + 2)·ℓ'` (was `w + 1`): levels 0 and 1 keep or lower their ends (`PB_OOD2_ENDS`, `tmp/l37s/sim/ends.py`; lists and
/// integer grinds unchanged). `LVM6_B_OOD2=1`: levels 1 and 2 (the OOD groups after levels 0
/// and 1). Level 0 (§6.1, over the 2^23-word stack) also, with `LVM6_B_OOD2_L0=1` (independent second point; its
/// claim is claim 1 of §6.5's batch, `J₀` 10) or `LVM6_B_OOD2_L0M=m` (`1 ≤ m ≤ 10`: `z'` shares `z`'s first `m`
/// coordinates; pair error `≤ m/|E| + ((μ−m)/|E|)²`, so the row is `C(ℓ₀,2)·m + 1` and the grind is
/// `grind_for` of it; the prover folds the shared variables once). 0 (default): one sample.
pub const B_OOD2: bool = match env_usize(option_env!("LVM6_B_OOD2"), B_SLACK as usize) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_B_OOD2: 0 or 1"),
};
pub const B_OOD2_L0M: usize = env_usize(option_env!("LVM6_B_OOD2_L0M"), 0);
pub const B_OOD2_L0: bool = B_OOD2_L0M > 0
    || match env_usize(option_env!("LVM6_B_OOD2_L0"), (B_SLACK && B_OOD2) as usize) {
        0 => false,
        1 => true,
        _ => panic!("LVM6_B_OOD2_L0: 0 or 1"),
    };
const _: () = assert!(!B_OOD2_L0 || B_OOD2, "B_OOD2_L0(M) needs B_OOD2");
const _: () = assert!(!B_OOD2 || (B_C2 && B_WIRE_DIET && B_ONEFOLD && B_SWAP), "B_OOD2 is priced on this base's ladder with DIET-Wire v2 and one-fold");
const _: () = assert!(B_OOD2_L0M <= 10, "LVM6_B_OOD2_L0M: 0..=10 (the low variables of one evaluation row)");
/// B_OOD2: the OOD samples of level `i`'s point (level 0's is §6.1's).
pub const fn pb_ood_samples(i: usize) -> usize {
    if (i == 0 && B_OOD2_L0) || (i > 0 && B_OOD2) { 2 } else { 1 }
}
/// B_OOD2: level 0's OOD grind with the shared-prefix second point (`C(ℓ₀,2)·m + 1`; 0 for independent points).
pub const PB_OOD2_L0_GRIND: u32 = if B_OOD2_L0M == 0 { 0 } else { grind_for((PB_LIST0 * (PB_LIST0 - 1) / 2 * B_OOD2_L0M + 1) as u128) };
const fn pb_ood2_levels(mut l: [Level; 3]) -> [Level; 3] {
    if B_OOD2 {
        l[1].grind_ood = 0;
        l[2].grind_ood = 0;
        // the query rows of levels 0 and 1 with `(w + 2)·ℓ'` (`tmp/l37s/sim/ends.py`)
        l[0].agreement_end = PB_OOD2_ENDS[0];
        l[1].agreement_end = PB_OOD2_ENDS[1];
    }
    if B_OOD2_L0 {
        l[0].grind_ood = PB_OOD2_L0_GRIND;
    }
    l
}
/// B_OOD2: the second points' further draws (`ν` per level: 17 and 13 after 6 and 4 fold rounds; level 0 shares `m` =
/// 23) and answers (16 B each).
pub const PB_OOD2_DQ: isize = (if B_OOD2 { 17 + 13 } else { 0 }) + if B_OOD2_L0 { 23 - B_OOD2_L0M as isize } else { 0 };
pub const PB_OOD2_DB: isize = 16 * ((B_OOD2 as isize) * 2 + B_OOD2_L0 as isize);
/// B_OOD2 alone: the largest ends of levels 0 and 1 whose query rows hold with `(w + 2)·ℓ'` at this base's integer
/// query grinds [21, 22]: 1,064,880 → 1,064,876 and 195,268 → 195,267 (lists unchanged; `tmp/l37s/sim/ends.py`).
pub const PB_OOD2_ENDS: [u64; 2] = [1_064_876, 195_267];
/// L11a B_FRAC (study, `notes/l11a-slack-proto.md` §3): fractional PoW thresholds for shape B's WHIR groups. A ground
/// draw passes iff its PoW lane is `< T` for any `T` (today `T = 2^(64−g)`); the group's escape is `c·T/2^192`, so a row
/// with numerator `c` admits the largest `T` with `8·c·T ≤ 7·2^64`: fold `b·T ≤ 7·2^61` (`b` the witnesses' need),
/// OOD `C(ℓ,2)·μ·T ≤ 7·2^61`, batch `(J₀+3)·ℓ₀·T ≤ 7·2^61`, query `8·T·[(A−1)^w·2^128 + (w+s')ℓ'·n^w] ≤ 7·2^64·n^w`
/// (`tmp/l37s/sim/fract37.py`). The schedule, DIET-Wire's nonce widths and the search windows use `⌈64 − log₂ T⌉`.
/// Alone: this base's ends. With B_J0 and B_OOD2 (+ level 0, independent): the ends re-optimised for continuous grinds
/// (`tmp/l37s/sim/opt37.py`, S at 8.8 ns per expected hash), new opening tables and payload cap. The tail grinds and
/// every group outside WHIR keep `2^(64−g)`. 0 (default): integer grinds. Dev: `LVM6_B_FRAC` (0 or 1).
pub const B_FRAC: bool = match env_usize(option_env!("LVM6_B_FRAC"), B_SLACK as usize) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_B_FRAC: 0 or 1"),
};
/// L11a B_FOLDG (`notes/beep-deep-revisited.md` by-product, CWYZ only): raise shape B's fold grinds where the
/// agreement-end floors bind, and re-optimise the ends (`tmp/l37s/sim/grid*.out`, floors `tmp/l18s/sim/floors*.log`).
/// With B_FRAC: see [`PB_SLACK_ENDS`]. Integer (without B_FRAC): fold grinds 10/11/11, query grinds 21/21/20.
/// Needs B_J0 and B_OOD2 with level 0 (independent). Dev: `LVM6_B_FOLDG` (0 or 1).
pub const B_FOLDG: bool =
    match env_usize(option_env!("LVM6_B_FOLDG"), (B_SLACK && B_J0 && B_OOD2 && B_OOD2_L0 && B_OOD2_L0M == 0) as usize) {
        0 => false,
        1 => true,
        _ => panic!("LVM6_B_FOLDG: 0 or 1"),
    };
/// C32 B_R7: level 0 at rate `2^-7` (domain `2^24` rows, Merkle height 24) with 30 openings at the end `1,490,581`
/// (the least admissible at fold budget 3,584, Lean `Params17BS.levels`), query threshold `1,642,942,618,660`
/// (30 queries, `s = 2`, `ℓ' = 991`), list 1,004 and batch threshold `1,236,661,129,673,295`. Levels 1 and 2 are
/// unchanged. 1 (default); dev: `LVM6_B_R7=0` rebuilds `w41c`'s prover (it needs `w41c`'s Lean to verify end to end).
pub const B_R7: bool = match env_usize(option_env!("LVM6_B_R7"), 1) {
    0 => false,
    1 => PB_SLACK_LADDER && B_FRAC && B_FOLDG && B_SWAP,
    _ => panic!("LVM6_B_R7: 0 or 1"),
};
/// B_FRAC/B_FOLDG: the re-optimised ladder applies (B_J0 and B_OOD2 at every level, level 0 independent).
pub const PB_SLACK_LADDER: bool = B_J0 && B_OOD2 && B_OOD2_L0 && B_OOD2_L0M == 0 && (B_FRAC || B_FOLDG);
const _: () = assert!(!B_FOLDG || PB_SLACK_LADDER, "B_FOLDG needs B_J0 and B_OOD2 with level 0 (independent)");
const _: () = assert!(!B_FRAC || PB_SLACK_LADDER || (!B_J0 && !B_OOD2), "B_FRAC: alone, or with B_J0 + B_OOD2 (+ level 0)");
const _: () = assert!(!B_FRAC || (B_C2 && B_WIRE_DIET && B_ONEFOLD && B_SWAP), "B_FRAC is priced on this base's ladder with DIET-Wire v2 and one-fold");
/// B_FRAC: the thresholds of shape B's WHIR groups (`ood[i]` unused at a two-sample level: grind 0).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PbPow {
    pub fold: [u64; 3],
    pub ood: [u64; 3],
    pub query: [u64; 3],
    pub batch: u64,
}
/// B_FRAC: the thresholds (`tmp/l37s/sim/fract-*.json`).
pub const PB_POW: PbPow = if !B_FRAC {
    PbPow { fold: [0; 3], ood: [0; 3], query: [0; 3], batch: 0 }
} else if !PB_SLACK_LADDER {
    // alone, at this base's ends (1,064,880 / 195,268 / 25,457; lists 227/208/515; J₀ 1024): fold bits 9.722/9.483/
    // 10.796, OOD 19.363/18.674/20.907, query 20.99999928/21.99984/19.99985, batch 18.023 (`tmp/l37s/sim/fract-alone.json`)
    PbPow {
        fold: [21_841_544_065_623_623, 25_784_187_003_986_993, 10_373_329_732_966_489],
        ood: [27_358_711_440_177, 44_103_714_627_450, 9_380_890_591_152],
        query: [8_796_097_412_220, 4_398_525_618_538, 17_593_977_142_976],
        batch: 69_235_921_161_656,
    }
} else if !B_FOLDG {
    PB_POW_COMBO
} else {
    PB_POW_FOLDG
};
/// B_FRAC/B_FOLDG: the re-optimised ends, fold grinds and (without B_FRAC) integer query grinds (`tmp/l37s/sim/grid*.out`,
/// `sel.out`; every row with the two-sample `(w + 2)·ℓ'`, `J₀` 10; witnesses at each end and fold budget in
/// `tmp/l37s/sim/fract-*.json`, CWYZ `wit2` search; floors `tmp/l18s/sim/floors*.log`: the same geometry as l18s, so the
/// same ladders). The two-sample OOD rows free
/// the lists, so the ends drop towards their fold-grind floors and the query grinds with them.
/// - B_FRAC (frac_ood): fold 10/10/11 (this base's), S-optimal continuous query grinds `2^[20.85, 21.5, 19.75]`;
/// - B_FRAC + B_FOLDG (frac_foldg): fold 12/12/12 (the S-optimal integer fold budgets of the grid), query
///   `2^[20.45, 20.6, 19.2]`, batch `2^13.64`; this entry's ladder;
/// - B_FOLDG integer (int_foldg): fold 10/11/11, query 21/21/20.
pub const PB_SLACK_ENDS: ([u64; 3], [u32; 3], [u32; 3]) = match (B_FRAC, B_FOLDG) {
    (true, false) => ([1_061_735, 192_450, 25_198], [10, 10, 11], [0; 3]),
    (true, true) => ([if B_R7 { 1_490_581 } else { 1_052_893 }, 187_436, 24_640], [12, 12, 12], [0; 3]),
    _ => ([1_064_712, 189_679, 25_457], [10, 11, 11], [21, 21, 20]),
};
/// B_FRAC/B_FOLDG: the lists at [`PB_SLACK_ENDS`] (`listOf`).
pub const PB_SLACK_LISTS: [usize; 3] = match (B_FRAC, B_FOLDG) {
    (true, false) => [281, 290, 584],
    (true, true) => [if B_R7 { 1_004 } else { 857 }, 991, 829],
    _ => [230, 474, 515],
};
/// B_FRAC + B_J0 + B_OOD2 (frac_ood, `tmp/l37s/sim/fract-frac_ood.json`): fold bits 9.958/9.961/10.980, batch 12.028
/// (`13·281`), query 20.850/21.500/19.749; the OOD groups are two-sample (grind 0).
const PB_POW_COMBO: PbPow = PbPow {
    fold: [18_552_759_844_248_112, 18_510_207_642_770_478, 9_134_635_576_964_265],
    ood: [0; 3],
    query: [9_760_116_242_059, 6_220_159_698_567, 20_934_691_766_765],
    batch: 4_418_533_004_241_953,
};
/// B_FRAC + B_FOLDG (frac_foldg): fold bits 11.938/11.837/11.983, batch 13.636 (`13·857`), query 23.406/20.600/19.200;
/// C32 (B_R7): level 0 fold 12.000, query 23.421, batch 13.865 (`13·1004`); the OOD groups are two-sample (grind 0).
const PB_POW_FOLDG: PbPow = PbPow {
    fold: [if B_R7 { 4_503_599_627_370_496 } else { 4_700_320_636_137_407 }, 5_042_455_815_212_701, 4_555_715_795_793_355],
    ood: [0; 3],
    query: [if B_R7 { 1_642_942_618_660 } else { 1_660_198_132_846 }, 11_607_141_741_667, 30_634_053_343_870],
    batch: if B_R7 { 1_236_661_129_673_295 } else { 1_448_783_867_201_854 },
};
pub const PB_SLACK_CAP: usize = match (B_FRAC, B_FOLDG) {
    (true, true) => if B_R7 { 58_882 } else { 61_700 },
    _ => 64_336 - 36 * (368 - PB_L0_WIRE),
};
/// B_FRAC: the group kinds with a threshold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PbGroup {
    Fold(usize),
    Ood(usize),
    Query(usize),
    Batch,
}
/// B_FRAC: the threshold of a shape-B group, `None` without B_FRAC (or at a grind-0 OOD group): `2^(64−g)` applies.
pub const fn pb_t(k: PbGroup) -> Option<u64> {
    let i = match k {
        PbGroup::Fold(i) | PbGroup::Ood(i) | PbGroup::Query(i) => i,
        PbGroup::Batch => 0,
    };
    if !B_FRAC || i >= 3 {
        return None;
    }
    match k {
        PbGroup::Fold(i) => Some(PB_POW.fold[i]),
        PbGroup::Ood(i) => if pb_ood_samples(i) == 2 { None } else { Some(PB_POW.ood[i]) },
        PbGroup::Query(i) => Some(PB_POW.query[i]),
        PbGroup::Batch => Some(PB_POW.batch),
    }
}
const fn pb_slack_levels(mut l: [Level; 3]) -> [Level; 3] {
    if PB_SLACK_LADDER {
        if PB_Q35 {
            l[0].queries = 35;
        }
        if B_R7 {
            l[0].ht = 24;
            l[0].log_inv_rate = 7;
            l[0].queries = 30;
        }
        let (ends, gf, gq) = PB_SLACK_ENDS;
        let mut i = 0;
        while i < 3 {
            l[i].agreement_end = ends[i];
            l[i].grind_fold = gf[i];
            if !B_FRAC {
                // B_FOLDG integer: the ladder's integer query grinds
                l[i].grind_query = gq[i];
            }
            i += 1;
        }
    }
    if B_FRAC {
        let mut i = 0;
        while i < 3 {
            l[i].grind_fold = crate::codec::t_ceil_bits(PB_POW.fold[i]);
            l[i].grind_query = crate::codec::t_ceil_bits(PB_POW.query[i]);
            if pb_ood_samples(i) == 1 {
                l[i].grind_ood = crate::codec::t_ceil_bits(PB_POW.ood[i]);
            }
            i += 1;
        }
    }
    l
}
/// L9 DIET (`notes/l9-proto.md` §3): C4's front diet on the CompactB wire only (the logical proof and the Fiat–Shamir
/// transcript are unchanged): the header constants (magic, `b`, `n`, `vk`) are not sent (H0), ten derived scalars
/// are not sent (D: the verifier solves the check that pins each one), and the nonces are bit-packed after the data
/// words. 0 (default): `DIET-Wire` (`B_WIRE_DIET`) or `l8`'s ShortFront. Dev: the build-time variable `LVM6_B_DIET` (0 or 1).
pub const B_DIET: bool = match env_usize(option_env!("LVM6_B_DIET"), 0) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_B_DIET: 0 or 1"),
};
/// DIET-Wire: sound, HDR-intact, zero-arithmetic wire compression of shape B's front (`-108 B` vs `l9` ShortFront:
/// bit-packed nonces `-60 B`, `h1[0]=accIn.y` `-16 B`, `zerocheck r0 c₂=c₁` `-16 B`, `L0 hi[4]=0` `-16 B`).
/// 1 (default): this entry's wire front (`17,538 B` with C2). Dev: `LVM6_B_WIRE_DIET` (0 or 1).
pub const B_WIRE_DIET: bool = match env_usize(option_env!("LVM6_B_WIRE_DIET"), 1) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_B_WIRE_DIET: 0 or 1"),
};
/// C12: the lookup's row variables (`2·2^11` read rows: each copy's 1,152 rows of 40 read tables, aligned), index
/// variables (`2·2^11` entries: each copy's 101 seed blocks of 16 stream cells), chunks and chunk width.
pub const HOT_M: usize = 12;
pub const HOT_W: usize = 12;
pub const HOT_D: usize = 4;
pub const HOT_CHUNK: usize = 3;
/// C12: the bits of a pointer word that hold chunks (`HOT_D` one-hot blocks of `2^HOT_CHUNK` bits); the others are 0.
pub const HOT_BITS: usize = HOT_D << HOT_CHUNK;
const _: () = assert!(HOT_D * HOT_CHUNK == HOT_W && HOT_BITS <= 64);
/// C12: the lookup's grinds: the link group `(τ ∈ E^m, γ, γ₂)` `c = m + 1`; the fresh one-hot coefficients
/// `α₀ … α₃` `c = 1`; a row round (`eq·Π₄` chunks) degree 5.
pub const G_HOT_LINK: u32 = grind_for(HOT_M as u128 + 1);
pub const G_HOT_ALPHA: u32 = grind_for(1);
pub const G_HOT_ROW: u32 = grind_for(HOT_D as u128 + 1);
const _: () = assert!(G_HOT_LINK == 4 && G_HOT_ALPHA == 1 && G_HOT_ROW == 3);

/// C12: `(body, queries)` of the mini-bus at walk depth `mu` (`schedule::mini_bus_at`).
pub const fn mini_bus_counts(mu: usize) -> (usize, usize) {
    let (mut body, mut q) = (8 + 32, 5);
    let first = if mu % 2 == 1 {
        body += 8 + 96 + 8;
        q += 2;
        1
    } else {
        0
    };
    let steps = (mu - first) / 2;
    let mut j = 0;
    while j < steps {
        let r = first + 2 * j;
        body += 8 + r * 72 + 3 * 64 + 8;
        q += 1 + r + 2;
        j += 1;
    }
    (body, q)
}

/// C12: `(body, queries)` the Hotwire lookup adds to shape B: in §6.4a the link group `G(4), D(13)`, the read sum
/// `E(1)`, the batching coefficient `D(1)` beside `γ`, the seeds' value `E(1)`; the row side `G(1), D(3)`, `HOT_M`
/// rounds `R(4, 3)`, seven slices per chunk `E(28)`.
pub const fn hot_counts() -> (usize, usize) {
    let typed = (8 + 16 + 16, 14 + 1);
    let rows = (8 + HOT_M * (16 * HOT_D + 8) + 16 * (HOT_BITS - HOT_D), HOT_D + HOT_M);
    (typed.0 + rows.0, typed.1 + rows.1)
}

/// C12: `(added body, added queries, removed body, removed queries)` of [`B_HOTWIRE`] (all zero without it).
pub const HOT_DELTA: (usize, usize, usize, usize) = if B_HOTWIRE {
    let h = hot_counts();
    let m = mini_bus_counts(13);
    (h.0, h.1, m.0, m.1)
} else {
    (0, 0, 0, 0)
};
const _: () = assert!(mini_bus_counts(13).0 == 3992 && mini_bus_counts(12).0 == 3448 && hot_counts().0 == 1360);
/// L7: shape B's `qS` and raw `|π|` moves from d1fe85b6's (2,258, 105,264) by H+ (to 2,228, 102,696).
pub const B_ONEFOLD: bool = match env_usize(option_env!("LVM6_B_ONEFOLD"), 1) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_B_ONEFOLD: 0 or 1"),
};
const _: () = assert!(!(B_ONEFOLD && B_DIET), "the dev diet derives h₂'s scalars; it is not ported to one-fold");
pub const FOLD_DELTA: (isize, isize) = if B_ONEFOLD { (-712, -1) } else { (0, 0) };
/// `top3`: the verifier derives `h₁`'s three leading coefficients from `Q`'s constants (`Σ c`, `Σ c·bit_i`,
/// `Σ c·bit_i·bit_j`; Lean `Lvm6PhiTop3`), so fold 1 sends `E(41)`, not `E(44)` (`-48` bytes). Dev: `LVM6_B_TOP3=0`.
pub const B_TOP3: bool = match env_usize(option_env!("LVM6_B_TOP3"), 1) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_B_TOP3: 0 or 1"),
};
const _: () = assert!(!B_TOP3 || B_ONEFOLD, "top3 is priced on one-fold");
pub const TOP3_DELTA: isize = if B_TOP3 { -48 } else { 0 };
/// `no-fold`: shape B's accumulator drops its last line fold (`h₁`, `t₁`). V₁₆ checks `Φ_Q(a) = y_A` and
/// `F·Φ_Q(κ ‖ r_xy) = y_own(κ)` directly and computes `y_B := Φ_Q(p_B)` itself (three `Φ_Q` evaluations; Lean
/// `Lvm6Fold3`), so §6.4a loses `E(41)` and `G(6)` (`656 + 8` bytes) and the queries one. Dev: `LVM6_B_NOFOLD=0`
/// rebuilds `top3`'s fold.
pub const B_NOFOLD: bool = match env_usize(option_env!("LVM6_B_NOFOLD"), 1) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_B_NOFOLD: 0 or 1"),
};
const _: () = assert!(!B_NOFOLD || (B_TOP3 && B_ONEFOLD), "no-fold is priced on top3");
pub const NOFOLD_DELTA: (isize, isize) = if B_NOFOLD { (-664, -1) } else { (0, 0) };
/// `abc2`: the verifier derives the zerocheck's `abc₂ = fin + abc₀·abc₁` (its check, in characteristic 2), so §6.4a
/// sends `E(2)`, not `E(3)` (`-16` bytes). Dev: `LVM6_B_ABC2=0`.
pub const B_ABC2: bool = match env_usize(option_env!("LVM6_B_ABC2"), 1) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_B_ABC2: 0 or 1"),
};
const _: () = assert!(!B_ABC2 || (B_TOP3 && !B_DIET), "abc2 is priced on top3; the dev diet derives abc₂ itself");
pub const ABC2_DELTA: isize = if B_ABC2 { -16 } else { 0 };
/// `cout`: the verifier derives the sponge core's middle value `c_out = value·w₀⁻¹` (shape B's unpacked core,
/// `keccak_gkr::unpacked::DERIVE_C_OUT`, which must agree), so §6.3 sends one `E(1)` fewer (`-16` bytes).
pub const B_COUT: bool = true;
pub const COUT_DELTA: isize = if B_COUT { -16 } else { 0 };
/// `link-in`: the verifier derives the §6.3 link's `in = (fin + shift·Y)·eq⁻¹ + M + sel·X` (shape B only), so the link
/// sends `E(3)` (`Y, M, X`), not `E(4)` (`-16` bytes); the check itself stays.
pub const B_LINKIN: bool = true;
pub const LINKIN_DELTA: isize = if B_LINKIN { -16 } else { 0 };
/// `layer-t0`: the verifier derives each §6.3 core layer's `t₀ = value·at_local⁻¹ + (1 + t₁)·t₂` (shape B's three
/// unpacked layers, `keccak_gkr::unpacked::DERIVE_T0`, which must agree), so a layer sends `E(2)` (`-48` bytes).
pub const B_T0: bool = true;
pub const T0_DELTA: isize = if B_T0 { -48 } else { 0 };
/// Both signature prefixes alias unused cells of result piece 7. Dev: `LVM6_B_SWAP=0` restores l31.
pub const B_SWAP: bool = match env_usize(option_env!("LVM6_B_SWAP"), 1) {
    0 => false,
    1 => true,
    _ => panic!("LVM6_B_SWAP: 0 or 1"),
};
/// l54 commits all 46 lanes. w41c (32-word result pages): lanes 41..=45 are checked zeros, so an L0 wire row leaves
/// out its five leading words (w42/cbaa880e: lanes 42..=45, four words).
pub const PB_L0_WORDS: usize = 46;
pub const PB_L0_OMIT: usize = 40;
pub const PB_L0_WIRE: usize = 8 * PB_L0_WORDS - PB_L0_OMIT;
/// The shared recovery constants at the start of the shape-B payload.
pub const PB_RECOVERY_CONSTS: usize = if B_SWAP { 0 } else { 2 };
/// Shape B sends input slices 1..64, deriving slice zero from the final slot-round value.
pub const B_SLICE0: bool = true;
pub const SLICE0_DELTA: isize = if B_SLICE0 { -16 } else { 0 };
/// `b1-mid`: shape B's sponge core leaves the committed middle states' value `c_st` as a weighted stack claim
/// (`Σ_{m<7, l<25} eq(r_seg, m)·eq(r_lane, l)·sp̃(r, 25(m+1)+l) = c_st`, the verifier evaluates the weight at
/// WHIR's point) instead of opening it with 8 slot rounds, so §6.3 loses `8 × R(2, 2)` (`-320` bytes) and 8 queries
/// (`keccak_gkr::unpacked::DERIVE_MID`, which must agree; Lean `Lvm6KMultiHead.kHead6Multi`, `Lvm6PhBSp.cOutB`).
pub const B_NOMID: bool = true;
pub const NOMID_DELTA: (isize, isize) = if B_NOMID { (-320, -8) } else { (0, 0) };
/// `b1-link`: shape B's §6.3 link keeps only its coordinates `ρ ‖ λ` (`19 × G(1)`); the zero test at `(ρ, λ)` is one
/// stack claim of value 0 (shifted `Y`, `in`, `M`, `sel·X` at `ρ`; the verifier evaluates `contShift(ρ, z)` at WHIR's
/// point `z`), so §6.3 loses the 14 shift rounds `R(2, 2)` and the link's `E(3)` (`-608` bytes, 14 queries; Lean
/// `Lvm6KsHLink.ksLinkProgB`, `Lvm6PhBSp.cLinkB`).
pub const B_NOLINK: bool = true;
pub const NOLINK_DELTA: (isize, isize) = if B_NOLINK { (-560 - if B_LINKIN { 48 } else { 64 }, -14) } else { (0, 0) };
pub const PB_DQ: isize = HOT_DELTA.1 as isize - HOT_DELTA.3 as isize + FOLD_DELTA.1 + NOFOLD_DELTA.1 + NOMID_DELTA.1 + NOLINK_DELTA.1;
/// Four committed sources enter the wiring equation only through their sum.
pub const REGION_DELTA: isize = -3 * 16;
/// The unpacked caller sends one weighted Y evaluation in place of 25.
pub const CALLER_DELTA: isize = -24 * 16;
pub const PB_DB: isize = HOT_DELTA.0 as isize - HOT_DELTA.2 as isize + FOLD_DELTA.0 + TOP3_DELTA + ABC2_DELTA + COUT_DELTA + LINKIN_DELTA + T0_DELTA + SLICE0_DELTA + NOFOLD_DELTA.0 + NOMID_DELTA.0 + NOLINK_DELTA.0 + REGION_DELTA + CALLER_DELTA;
/// L7: the short-front move of H+: its logical move, then the nonce bytes the short front no longer saves: the
/// mini-bus's 51 nonces saved 354 bytes in d1fe85b6's table (`G(17)` at 4 bytes, the other 50 at 1), the lookup's
/// 14 save 97 (`G(4)` at 2, `G(1)` and 12 `G(3)` at 1). `kat.rs` checks it against the generated table.
/// `one-fold`: fold 2's `t₂` nonce took 2 bytes of the short front, so it moves by `-712 + 6`; `no-fold`'s `t₁` likewise.
pub const PB_DS: isize = if B_HOTWIRE { PB_DB + 354 - 97 + if B_ONEFOLD { 6 } else { 0 } + if B_NOFOLD { 6 } else { 0 } } else { 0 };

/// Compact Shape-B wire format (`CompactBVerify.lean` + `ShortFrontBDef.lean`):
/// compressed non-opening `short_front` + pruned 29-byte truncated multiproof `payload`
/// with 8 leading zero bytes stripped from L0 rows and 16-byte additive last-lane recovery
/// on L2 rows (`|π| = 82,921 B` with H+; 85,232 B with d1fe85b6's mini-bus).
pub const PB_COMPACT_FRONT: usize = (22_000 + PB_DB + PB_OOD2_DB) as usize;
/// L7: the short front's length: `PB_DIET_FRONT` if `B_DIET`, `PB_WIRE_DIET_FRONT` (`16,727 B` with `B_ONEFOLD`+`B_TOP3`)
/// if `B_WIRE_DIET`, else [`short_front_widths`]'s total.
pub const PB_COMPACT_SHORT_FRONT: usize = if B_DIET {
    PB_DIET_FRONT
} else if B_WIRE_DIET {
    PB_WIRE_DIET_FRONT
} else {
    (19_952 + PB_DS + PB_C2_DS) as usize
};
/// L9 C2: level 2's five fold nonces at grind 12 take 3 bytes (the width rule's `g ≤ 16` step) instead of 2.
pub const PB_C2_DS: isize = if B_C2 { 5 } else { 0 };
/// L9 DIET: the wire front's length (`diet::wire_len`, checked by `kat.rs`): kept data words, then the nonce stream.
pub const PB_DIET_FRONT: usize = if B_C2 { 17_370 } else { 17_368 };
/// DIET-Wire v2 front length (`diet::wire_diet_len`, checked by `kat.rs`):
/// `8 B` header (`0x53` + 48 tail nonce bits + `0x03`) + `2,062 * 8 = 16,496 B` data (under `B_ONEFOLD`+`B_TOP3`)
/// + `223 B` nonces = `16,727 B` (`-105 B` vs `ref-gunjoh-r5`'s `16,832 B`).
/// `l12-derive`: `abc₂`, `c_out`, `in` and the three `t₀` leave (12 data words, `-96 B`). `no-fold`: `h₁`'s 80 data
/// words (its two copy words cost nothing) and `t₁`'s 10-bit nonce leave (`-640 B`; the trailing nonce stream goes
/// 1,783 → 1,773 bits, 223 → 222 B with 3 padding bits: `-1 B`). Slice zero saves two more words. l22 uses all three pad bits.
/// L37s: `+ PB_SLACK_WIRE_DS` under the slack flags.
pub const PB_WIRE_DIET_FRONT: usize = ((match (B_C2, B_ONEFOLD, B_TOP3) {
    (true, true, true) => 16_727,
    (true, true, false) => 16_775,
    (true, false, false) => 17_481,
    (false, true, true) => 16_726,
    (false, true, false) => 16_774,
    (false, false, false) => 17_480,
    _ => panic!("B_TOP3 requires B_ONEFOLD"),
}) as isize - if B_ABC2 { 16 } else { 0 } - if B_COUT { 16 } else { 0 } - if B_LINKIN { 16 } else { 0 }
    - if B_T0 { 48 } else { 0 } - if B_SLICE0 { 16 } else { 0 } - if B_NOFOLD { 641 } else { 0 }
    - if B_NOMID { 262 } else { 0 } - if B_NOLINK { 506 } else { 0 }
    - 384 - 48 - if B_HOTWIRE { (HOT_D * 16) as isize } else { 0 } + PB_SLACK_WIRE_DS) as usize;
/// L18s (the slack flags on DIET-Wire v2): `diet::wire_nonce_bits` of a shape-B WHIR group (`g + 4` one-shot; query
/// `g + 13` at L0, `g + 15` at L1, `g + 24` at L2 (l22); a grind-0 two-sample OOD group's constant nonce takes no bits).
const fn wire_nonce_bits(g: u32, query: Option<usize>) -> isize {
    match query {
        _ if g == 0 => 0,
        None => g as isize + 4,
        Some(0) => if g > 21 { 34 } else { g as isize + 13 },
        Some(1) => g as isize + 15,
        Some(_) => g as isize + 24,
    }
}
/// L37s: the nonce-stream bits the slack flags move against this base's ladder (batch 19; per level fold `[10, 10, 11]`
/// (`fold` rounds each: 6, 4, 5), OOD `[20, 19, 21]`, query `[21, 22, 20]`): 0 with every slack flag off.
pub const PB_SLACK_NONCE_DBITS: isize = {
    let (gf0, go0, gq0) = ([10u32, 10, 11], [20u32, 19, 21], [21u32, 22, 20]);
    let mut d = wire_nonce_bits(PB.grind_batch, None) - wire_nonce_bits(19, None);
    let mut i = 0;
    while i < 3 {
        let l = &PB_LEVELS[i];
        d += l.fold as isize * (wire_nonce_bits(l.grind_fold, None) - wire_nonce_bits(gf0[i], None));
        d += wire_nonce_bits(l.grind_ood, None) - wire_nonce_bits(go0[i], None);
        d += wire_nonce_bits(l.grind_query, Some(i)) - wire_nonce_bits(gq0[i], Some(i));
        i += 1;
    }
    d
};
/// L18s: the DIET-Wire v2 front's move under the slack flags: the second OOD answers (`PB_OOD2_DB`, data words) and
/// the main nonce stream re-rounded (this base's stream is 1,692 bits: 48 in the prefix, 1,644 after the data words in
/// 206 B with 4 pad bits, as `kat.rs` checks; the 48 prefix bits are the 8 tail `G(2)` nonces, which the flags do not
/// touch).
pub const PB_SLACK_WIRE_DS: isize = PB_OOD2_DB + (1_644 + PB_SLACK_NONCE_DBITS + 7) / 8 - 206;
const _: () = assert!(PB_SLACK_NONCE_DBITS == 0 && PB_OOD2_DB == 0 || (B_C2 && B_ONEFOLD && B_WIRE_DIET && !B_DIET));
/// L8: the payload capacity of each variant, the least multiple of 8 whose opening policy costs no more expected
/// query-grind hashes than this entry's 65,280 B cascade (`tools/l8-sim`, notes §4): (a) 64,608, (b) 64,888, both 64,232.
/// l31: 64,552 bytes including two constants, with three words recovered per unique L0 row.
/// With no-fold and the derived input slice the short front is 15,974 B, so `|π_16| = 81,086 B`.
/// l33: 296 fewer (8 B on each of 36 distinct L0 rows and one constant fewer).
pub const PB_COMPACT_PAYLOAD: usize = match (B_LABEL228, B_DRAWS) {
    _ if PB_SLACK_LADDER => PB_SLACK_CAP,
    _ if B_C2 && B_SWAP => 64_248 - 36 * (368 - PB_L0_WIRE),
    _ if B_C2 => 64_552,
    (false, false) => 65_280,
    (true, false) => 64_608,
    (false, true) => 64_888,
    (true, true) => 64_232,
};
pub const PB_COMPACT_LEN: usize = PB_COMPACT_SHORT_FRONT + PB_COMPACT_PAYLOAD;
/// l49: the final proof no longer carries all of its zero padding. A payload ends at the largest cut below
/// `PB_COMPACT_PAYLOAD` that still leaves room for its content, so a proof has one of eight sizes
/// (`CompactBVerify.cutsBC`: cuts fitted jointly with the search budgets). `V` accepts a size only if the
/// content does not fit the next smaller one (`tightBC`), so the size is a function of the content.
/// Dev: `LVM6_B_VARLEN=0` selects the fixed capacity.
pub const B_VARLEN: bool = match env_usize(option_env!("LVM6_B_VARLEN"), 1) {
    0 => false,
    1 => B_SWAP && B_C2,
    _ => panic!("LVM6_B_VARLEN: 0 or 1"),
};
pub const PB_COMPACT_CUTS: &[usize] = if B_VARLEN { &[0, 57, 114, 199, 427, 456, 513, 598] } else { &[0] };
/// l49: the payload size of a payload whose content takes `used` bytes: the least admissible size holding it
/// (`None`: above the capacity).
pub fn compact_payload_len(used: usize) -> Option<usize> {
    PB_COMPACT_CUTS.iter().rev().map(|d| PB_COMPACT_PAYLOAD - d).find(|&n| used <= n)
}
/// l49: whether `len` is one of the CompactB proof sizes.
pub fn compact_len_ok(len: usize) -> bool {
    PB_COMPACT_CUTS.iter().any(|d| len == PB_COMPACT_LEN - d)
}

/// Run-length encoded `(count, byte_width)` table of d1fe85b6's mini-bus build (`LVM6_B_HOTWIRE=0`), kept as the
/// reference [`short_front_widths`] reproduces there (`kat.rs`); H+'s table is generated (`ShortFrontBDef.frontWidths`).
pub const PB_COMPACT_FRONT_WIDTHS: &[(usize, usize)] = &[
    (193, 8), (1, 4), (2, 8), (14, 1), (50, 8), (1, 2), (6, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8),
    (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8),
    (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8),
    (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8),
    (1, 1), (6, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8),
    (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8), (1, 1), (6, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (6, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (128, 8), (19, 1),
    (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
    (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
    (4, 8), (1, 1), (4, 8), (1, 1), (8, 8), (21, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (6, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8),
    (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1),
    (16, 8), (2, 1), (88, 8), (1, 2), (88, 8), (1, 2), (1, 4), (4, 8), (1, 1), (12, 8), (2, 1),
    (8, 8), (1, 1), (24, 8), (2, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (24, 8),
    (2, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1),
    (24, 8), (2, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8),
    (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (24, 8), (2, 1), (8, 8), (1, 1), (8, 8), (1, 1),
    (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1),
    (8, 8), (1, 1), (24, 8), (2, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8),
    (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8), (1, 1), (8, 8),
    (1, 1), (8, 8), (1, 1), (24, 8), (1, 1), (1, 4), (8, 8), (1, 2), (8, 8), (1, 2), (8, 8),
    (1, 2), (8, 8), (1, 2), (8, 8), (1, 3), (14, 8), (1, 4), (11, 8), (1, 2), (8, 8), (1, 2),
    (8, 8), (1, 2), (8, 8), (1, 2), (8, 8), (1, 4), (14, 8), (1, 4), (11, 8), (1, 2), (8, 8),
    (1, 2), (8, 8), (1, 2), (8, 8), (1, 2), (8, 8), (1, 2), (527, 8), (1, 1), (4, 8), (1, 1),
    (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 1), (4, 8), (1, 3),
];

/// Pack the logical Shape-B front (`hdr || body`, 19,432 B with H+; 22,000 with the mini-bus) into the `ShortFront`
/// prefix (17,641 B; 19,952).
/// Asserts that every truncated high byte of every compressed nonce word is zero.
pub fn pack_compact_front(front: &[u8]) -> Vec<u8> {
    assert_eq!(front.len(), PB_COMPACT_FRONT, "logical Shape-B front must be PB_COMPACT_FRONT bytes");
    if B_DIET {
        return crate::diet::pack(front);
    }
    if B_WIRE_DIET {
        return crate::diet::pack_wire(front);
    }
    let mut out = Vec::with_capacity(PB_COMPACT_SHORT_FRONT);
    let mut off = 0usize;
    // L7: the table of this build's schedule (equal to `PB_COMPACT_FRONT_WIDTHS` in the mini-bus build, `kat.rs`)
    for &(count, width) in &short_front_widths() {
        if width == 8 {
            let bytes = count * 8;
            out.extend_from_slice(&front[off..off + bytes]);
            off += bytes;
        } else {
            for _ in 0..count {
                let word = &front[off..off + 8];
                assert!(
                    word[width..].iter().all(|&b| b == 0),
                    "ShortFront nonce overflow at logical byte offset {off} (width {width}): {word:02x?}"
                );
                out.extend_from_slice(&word[..width]);
                off += 8;
            }
        }
    }
    assert_eq!(off, PB_COMPACT_FRONT, "frontWidths must cover all PB_COMPACT_FRONT logical bytes");
    assert_eq!(out.len(), PB_COMPACT_SHORT_FRONT, "packed short front must be PB_COMPACT_SHORT_FRONT bytes");
    out
}

/// L7 (dev verifiers): the inverse of [`pack_compact_front`]: a CompactB proof (`short front ‖ payload`) back to its
/// logical form (`hdr ‖ body ‖ payload`), every short nonce zero-extended to 8 bytes; `None` at the wrong length.
/// L9 DIET: the header constants come back with `vk` (`V`'s argument), the derived scalars as zeros (the verifier's
/// walk solves them: `crate::diet`), and `None` also on nonzero padding of the nonce stream.
pub fn unpack_compact(pi: &[u8], vk: &crate::Digest) -> Option<Vec<u8>> {
    if !compact_len_ok(pi.len()) {
        return None;
    }
    if B_DIET {
        let mut out = crate::diet::unpack(&pi[..PB_COMPACT_SHORT_FRONT], vk)?;
        out.extend_from_slice(&pi[PB_COMPACT_SHORT_FRONT..]);
        return Some(out);
    }
    if B_WIRE_DIET {
        let mut out = crate::diet::unpack_wire(&pi[..PB_COMPACT_SHORT_FRONT])?;
        out.extend_from_slice(&pi[PB_COMPACT_SHORT_FRONT..]);
        return Some(out);
    }
    let _ = vk;
    let mut out = Vec::with_capacity(PB_COMPACT_FRONT + PB_COMPACT_PAYLOAD);
    let mut off = 0usize;
    for &(count, width) in &short_front_widths() {
        for _ in 0..count {
            out.extend_from_slice(&pi[off..off + width]);
            out.extend(std::iter::repeat_n(0u8, 8 - width));
            off += width;
        }
    }
    assert_eq!((off, out.len()), (PB_COMPACT_SHORT_FRONT, PB_COMPACT_FRONT));
    out.extend_from_slice(&pi[off..]);
    Some(out)
}

/// L7: the ShortFront nonce width rule that reproduces [`PB_COMPACT_FRONT_WIDTHS`] from the schedule
/// (`schedule::front_words_b`, checked by `kat.rs`): §6.6's query grinds 8 bytes, the next level's OOD grinds 4; the
/// leader's §6.6 exceptions (L0's last fold grind 3, L1's 4, the final level's last tail grind 3); otherwise by the
/// grind `g`: 1 byte for `g ≤ 3`, 2 for `g ≤ 10`, 4 above. Only §6.6 departs from the plain rule, and neither the
/// Hotwire lookup nor the mini-bus touch §6.6.
pub fn short_front_width(n: &crate::schedule::FrontNonce) -> usize {
    let last_fold = |i: usize, lv: &str| n.part == lv && !n.query && !n.ood && n.idx + 1 == PB_LEVELS[i].fold;
    if n.g == 0 {
        // B_OOD2: a grind-0 group's nonce is the constant 0 (no other group has grind 0)
        0
    } else if n.query {
        8
    } else if n.ood {
        4
    } else if last_fold(0, "6.6L0") {
        3
    } else if last_fold(1, "6.6L1") {
        4
    } else if n.part == format!("6.6L{}", PB_LEVELS.len() - 1) && n.last {
        3
    } else if n.g <= 3 {
        1
    } else if n.g <= 10 {
        2
    } else if B_C2 && n.g <= 16 {
        // L9 C2: level 2's fold grind 12 (no other nonce outside the query and OOD grinds has `10 < g ≤ 16`)
        3
    } else {
        4
    }
}

/// L7: this build's ShortFront `(count, width)` table: [`short_front_width`] over shape B's schedule.
pub fn short_front_widths() -> Vec<(usize, usize)> {
    crate::schedule::short_front_widths_b(&PB, short_front_width)
}

/// P17F-3 (alternative, rate `1/8`, heights 21…17): caps `2^[7,6,6,5,5]`, queries `[71, 36, 24, 19, 17]`, fold grind
/// 10, OOD `[19, 20, 20, 19, 18]`, query `[23, 21, 22, 18, 16]`, batch 18; `|π| = 194,824`, `qS = 3,474`.
const P17F3_LEVELS: [Level; 5] = [
    level_f(21, 7, 368, 71, 6, 18, 3, 745_551, 10, 19, 23),
    level_f(20, 6, 256, 36, 4, 14, 6, 132_637, 10, 20, 21),
    level_f(19, 6, 256, 24, 4, 10, 9, 24_069, 10, 20, 22),
    level_f(18, 5, 256, 19, 4, 6, 12, 4_662, 10, 19, 18),
    level_f(17, 5, 256, 17, 4, 2, 15, 1_319, 10, 18, 16),
];
pub const P17F3: Shape = Shape { levels: &P17F3_LEVELS, grind_batch: 18, qs: 3474, pi_len: 194_824, ..P17 };

/// The final step's single-proof shape (dev only since H6: the shipped final step is shape B, [`final_is_b`]): [`P17H`]
/// in a `p17` build (H7: whose `SHAPE` is `P17S`; `P17H`'s levels are unchanged, its children `P17S` proofs), none at
/// any other build shape. The shipped binary reads no environment variable here. Dev only,
/// with the cargo feature `dev-final` (never in `build-asm.sh`): `LVM6_FINAL=off` (no final shape: step 16 at `P17`),
/// `=p17f` ([`P17F`]), `=p17f3` ([`P17F3`]) or `=p17g` ([`P17G`], the shape of submission 47cf7854).
pub fn final_shape() -> Option<Shape> {
    if SHAPE != P17S {
        return None;
    }
    #[cfg(feature = "dev-final")]
    match std::env::var("LVM6_FINAL").ok().as_deref() {
        Some("off") => return None,
        Some("p17f") => return Some(P17F),
        Some("p17f3") => return Some(P17F3),
        Some("p17g") => return Some(P17G),
        Some("p17h") => return Some(P17H),
        _ => {}
    }
    match FINAL_STEP {
        FinalStep::P17S => None,
        FinalStep::B | FinalStep::P17H => Some(P17H),
    }
}

/// `final-step`: the shipped final step's shape. [`FinalStep::B`] (H6/H7: the leaf proof plus shape B's pure-node
/// proof, |π| 131,784 B at rate 1/16 or 125,944 B at rate 1/32), [`FinalStep::P17H`] (one proof at [`P17H`], 168,024 B) or [`FinalStep::P17S`] (one proof at
/// the build's shape `P17S`, 247,528 B: every step the same shape, the fastest stream). The verifier and its Lean
/// certificate accept all three (the `every` track checks every step's `P17S` proof with the same verifier).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FinalStep {
    B,
    P17H,
    P17S,
}

/// `final-step`: this entry's choice (Compact Shape B: pure-node step 16 with `D = 3, S = 8` sponge GKR,
/// 3-level rate-jump WHIR B1, `ShortFront`, pruned 29-byte truncated Merkle multiproofs, L2 last-lane recovery,
/// `lv = [0, 0, 0]`; H+'s lookup in place of the mini-bus, `|π| = 82,921 B`).
pub const FINAL_STEP: FinalStep = FinalStep::B;

/// H6: whether the final step (the child's one-time index 28) makes shape B's pure-node proof ([`PB`],
/// `h6-work/SPEC-B.md`) instead of [`final_shape`]'s: yes in a `P17` build. Dev only, with `dev-final`:
/// `LVM6_FINAL=off|p17h|p17g|p17f|p17f3` keeps the single-proof final step.
pub fn final_is_b() -> bool {
    if SHAPE != P17S {
        return false;
    }
    #[cfg(feature = "dev-final")]
    if let Ok(v) = std::env::var("LVM6_FINAL") {
        return v == "b";
    }
    FINAL_STEP == FinalStep::B
}

/// R9: the shape this build proves and verifies: `P18` by default, `P17S` (H7; before H7 `P17`) with the cargo feature
/// `p17` (of `fs6`;
/// `lvm6-prover/p17`, `refv/p17` and `r3v/p17` forward it). Every crate reads the shape (and `r3core::layout` the
/// slot map) from here, so one build is one shape: the circuit `Q` it embeds is one shape's too.
#[cfg(not(feature = "p17"))]
pub const SHAPE: Shape = P18;
#[cfg(feature = "p17")]
pub const SHAPE: Shape = P17S;

/// `phiVars` (FORMAT6 v2.3: `κ ∈ E^2`, `r_x ∈ E^20`, `r_y ∈ E^21`, so 43; `|HDR| = 824`). PARAM's bound is 56.
/// The name is kept from v2.2, when the value was provisional.
pub const PHI_VARS_PROVISIONAL: usize = 2 + TY_X + TY_Y;

/// §6.4a's zerocheck variables (`r_x`) and wiring variables (`r_y`).
pub const TY_X: usize = 20;
pub const TY_Y: usize = 21;
/// §6.4a's relayout rounds (19 at `P18`, 18 at `P17`: one stack slot, `2^κ` words).
pub const TY_RELAYOUT: usize = SHAPE.relayout;
/// §6.4b's mini-bus steps (depth).
pub const MB_STEPS: usize = 6;

/// The WHIR prover configuration of a shape, in leanVM's `ProverConfig` terms: per-level `log_inv_rate`, the
/// initial fold, the later folds, the per-level query counts.
pub struct WhirFrozen {
    pub log_inv_rates: Vec<usize>,
    pub initial_k: usize,
    pub level_ks: Vec<usize>,
    pub queries: Vec<usize>,
}

impl Shape {
    pub fn whir(&self) -> WhirFrozen {
        let l = self.levels;
        WhirFrozen {
            log_inv_rates: l.iter().map(|x| x.log_inv_rate as usize).collect(),
            initial_k: l[0].fold,
            level_ks: l[1..].iter().map(|x| x.fold).collect(),
            queries: l.iter().map(|x| x.queries).collect(),
        }
    }

    /// The lengths no chain query of this shape may have: the node class (64) and every level's leaf (§3).
    pub fn forbidden_lengths(&self) -> Vec<usize> {
        let mut v = vec![64];
        for l in self.levels {
            if !v.contains(&l.leaf_bytes) {
                v.push(l.leaf_bytes);
            }
        }
        v
    }

    /// `|HDR| = 136 + 16v` (v2.2: `vk` is a header field).
    pub const fn hdr_len(&self) -> usize {
        136 + 16 * self.phi_vars
    }

    /// The first level whose tree has `2^ht` leaves, if any (in `P18` the heights 21…17 are distinct; in `P17S` levels 1
    /// and 3 both have height 17, and the same cap `2^5`).
    pub fn level_of_height(&self, ht: u32) -> Option<usize> {
        self.levels.iter().position(|l| l.ht == ht)
    }
}

/// PARAM's admission rule as a grind: the least `g ≥ 1` with `8c ≤ 7·2^g` for a group of error `c/|E|`
/// (`params6.json` `target.admit`; `⌈log₂(8c/7)⌉`, at least 1: every challenge follows a nonce, FORMAT6 §4).
/// Every group outside WHIR takes it (1 for `c = 1`; 2 for 2–3; 3 for 4–6; 5 for `ρ`'s 18; 6 for `s`'s 46). WHIR's
/// grinds are `Level`'s constants (fold 10, OOD 18, query per level, batch 17): admissible, chosen by PARAM's cost
/// search, not least.
pub const fn grind_for(c: u128) -> u32 {
    let mut g = 1;
    while g < 64 && 8 * c > 7 * (1u128 << g) {
        g += 1;
    }
    g
}

/// The frozen WHIR configuration for a stack of `2^log_n` words at L0 rate `2^-log_inv_rate`, if it is the
/// build's shape's ([`SHAPE`]).
pub fn frozen_whir(log_n: usize, log_inv_rate: usize) -> Option<WhirFrozen> {
    (log_n == SHAPE.stack_log as usize && log_inv_rate == SHAPE.levels[0].log_inv_rate as usize).then(|| SHAPE.whir())
}

/// R9: `params6.json` of the build's shape: `$LVM6_PARAMS6_JSON`, else the repository's file (`P18`) or P0's
/// (`P17`). A missing file fails the JSON tests (r8 skipped them silently: P17-freeze §5); `LVM6_PARAMS6_JSON=skip`
/// skips them, loudly.
#[cfg(test)]
fn params6_json() -> (String, Option<String>) {
    let default = if SHAPE.log_blocks == 17 {
        "/home/devops/scratch-lvm6/P17/PARAM17/params6.json".to_string()
    } else {
        let rel = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../docs/lvm6/wp/PARAM/params6.json");
        let abs = "/home/devops/Verified-zkEVM/lvm6/docs/lvm6/wp/PARAM/params6.json";
        if std::path::Path::new(rel).exists() { rel.to_string() } else { abs.to_string() }
    };
    let path = std::env::var("LVM6_PARAMS6_JSON").unwrap_or(default);
    if path == "skip" {
        eprintln!("params6.json: skipped (LVM6_PARAMS6_JSON=skip)");
        return (path, None);
    }
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("params6.json at {path}: {e} (set LVM6_PARAMS6_JSON, or =skip)"));
    (path, Some(text))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `grind_for` on every group of `params6.json`: equal to the group's grind outside WHIR, admissible everywhere.
    #[test]
    fn grind_rule_matches_groups() {
        assert_eq!([1u128, 2, 3, 4, 6, 8, 18, 17, 46, 45, 32768].map(grind_for), [1, 2, 2, 3, 3, 4, 5, 5, 6, 6, 16]);
        let (_, Some(text)) = params6_json() else { return };
        let j: String = text.chars().filter(|c| !c.is_whitespace()).collect();
        let mut n = 0;
        for chunk in j.split("{\"phase\":\"").skip(1) {
            let phase = &chunk[..chunk.find('"').unwrap()];
            let num = |k: &str| -> u128 {
                let at = chunk.find(k).unwrap() + k.len();
                chunk[at..].split(|c: char| !c.is_ascii_digit()).next().unwrap().parse().unwrap()
            };
            let (c, g) = (num("\"numerator_ceil\":"), num("\"grind\":") as u32);
            assert!(8 * c <= 7 * (1u128 << g), "{phase}: c {c} not admitted at g {g}");
            if phase != "whir" {
                assert_eq!(grind_for(c), g, "{phase}: c {c}");
            } else if !chunk.contains("fold") {
                assert!(grind_for(c) <= g);
            }
            n += 1;
        }
        assert_eq!(n, 51, "51 groups");
    }

    /// The literals against `params6.json` (skipped when the file is not beside the workspace).
    #[test]
    fn matches_json() {
        let (_, Some(text)) = params6_json() else { return };
        let j: String = text.chars().filter(|c| !c.is_whitespace()).collect();
        let list = |xs: &[u64]| xs.iter().map(u64::to_string).collect::<Vec<_>>().join(",");
        let sh = SHAPE;
        let l = sh.levels;
        let has = |s: String| assert!(j.contains(&s), "params6.json lacks {s}");
        has(format!("\"stack_log_M\":{}", sh.stack_log));
        has(format!("\"log_inv_rate_0\":{}", l[0].log_inv_rate));
        has(format!("\"initial_fold\":{}", l[0].fold));
        has(format!("\"subsequent_fold\":{}", l[1].fold));
        has(format!("\"final_coefficients\":{}", sh.final_coeffs));
        has(format!("\"leaf0_lanes\":{}", sh.lanes));
        has(format!("\"stacked_claims_bound_J0\":{}", sh.j0));
        has(format!("\"grind_batch\":{}", sh.grind_batch));
        has(format!("\"qV\":{}", sh.qv));
        has(format!("\"qS\":{}", sh.qs));
        has(format!("\"queries\":[{}]", list(&l.iter().map(|x| x.queries as u64).collect::<Vec<_>>())));
        has(format!("\"log_caps\":[{}]", list(&l.iter().map(|x| x.lv as u64).collect::<Vec<_>>())));
        has(format!("\"fold\":[{}]", list(&l.iter().map(|x| x.grind_fold as u64).collect::<Vec<_>>())));
        has(format!("\"ood\":[{}]", list(&l.iter().map(|x| x.grind_ood as u64).collect::<Vec<_>>())));
        has(format!("\"query\":[{}]", list(&l.iter().map(|x| x.grind_query as u64).collect::<Vec<_>>())));
        has(format!("\"tail_round\":{}", sh.grind_tail));
        for x in l {
            has(format!(
                "\"log_msg_cols\":{},\"log_inv_rate\":{},\"fold\":{},\"log_block\":{},\"agreement_end\":{}",
                x.log_msg_cols, x.log_inv_rate, x.fold, x.ht, x.agreement_end
            ));
            has(format!("\"queries\":{},\"log_cap\":{},\"grind_fold\":{},\"grind_ood\":{},\"grind_query\":{}",
                x.queries, x.lv, x.grind_fold, x.grind_ood, x.grind_query));
            assert_eq!(x.ht, x.log_msg_cols + x.log_inv_rate);
        }
        // the ladder: each level's columns are the previous level's after its fold (stack M = κ + 6)
        assert_eq!(l[0].log_msg_cols as usize + l[0].fold, sh.stack_log as usize);
        for i in 1..5 {
            assert_eq!(l[i].log_msg_cols as usize + l[i].fold, l[i - 1].log_msg_cols as usize);
        }
        // the final polynomial: 2^residual + 4 coefficients, residual = level 4's columns
        assert_eq!(sh.final_coeffs, (1 << l[4].log_msg_cols) + 4);
    }
}
