// Modified for the R15/R16 final-size entry. See R15.md at the submission root.
// Based on sean-regents 4643203695ce, GumbiiDigital 60f85f2ee59b.
//! The circuit `Q` of the typed phases (FORMAT6 v2.4 §6.4a; Lean `Lvm6.Ty.TInst6`, `relE`, `PhiQE`, `virtE`,
//! `relayKernE`, `regClaimE`): four matrices `M_0 … M_3` (`A`, `B`, `D`, `W`) over `2^20` slots × `2^21` words with
//! `E` coefficients, and the word space's regions.
//!
//! - **Relation** (`relE`): at every slot `x`, `(M_0 z)(x)·(M_1 z)(x) + (M_2 z)(x) + (M_3 z)(x) = 0` in `E`, with
//!   `z : 2^21 → K` the words.
//! - **Words** (`zOf`): a word's value comes from its region's source: `com` (a stack word: the typed result memory
//!   `T`), `ks` (a stack word: the `KS` aliases), `sflat`, `sigma` (a word of `C_rec`'s window), `pub` (the public
//!   header lanes), `qlt` (public constants), `one` (the constant 1); a word in no region is 0.
//! - **`Φ_Q`** (`PhiQE`): `Σ_e c_e·eq(pt, o_e + 4·(x_e + 2^20·y_e))` in `43 = 2 + 20 + 21` variables.
//!
//! Every region is a season-1 `TReg` (`typed_prove.rs`): `2^log` words from `base`, word `base + i` ↔ target
//! `off + i`, with `base` and `off` multiples of `2^log` (season 1's blobs satisfy it; it makes every region term
//! of `virt`, `kern` and the region claims' weights a product of `eq`s, `O(25)` for `V`).
//!
//! **The blob** (a text file, season 1's token form, `typed_blob.rs`): `Q6 1`, then
//! - `TYPED n {src base log off}` (as season 1's `TYPED` regions; `com`/`ks` targets are stack indices
//!   `r + 2^19·slot`, `sflat`/`sigma` targets are `C_rec` words `< 2^19`),
//! - `ENTS n {o x y c0 c1}` (the matrices; season 1 carried the LoopIR program and compiled it, CD's generator
//!   emits the entries),
//! - `OUT n {x y}` (the witness order: row `x` defines word `y`, which occurs only in `M_2`/`M_3` of that row;
//!   season 1 ran the LoopIR program instead),
//! - `CONST n {lo len values…}` (as season 1: `QLT`'s words `lo …`),
//! - `END`.
//!
//! The circuit in use is [`circuit`]: the one [`install`]ed, else the blob at `$LVM6_Q_BLOB`, else the synthetic
//! stub ([`crate::stub::generate`]).

use std::sync::OnceLock;

use primitives::field::{F64, F128};
use primitives::multilinear::eq_table;
use r3core::layout;

/// `r_x`'s coordinates (slots).
pub const X_VARS: usize = fs6::params::TY_X;
/// `r_y`'s coordinates (words).
pub const Y_VARS: usize = fs6::params::TY_Y;
/// `C_rec`'s window size in bits (`16` for Strike 2B `every`, `18` for P17, `19` for P18).
pub const REC_VARS: usize = layout::STREAM_LOG;
const _: () = assert!(REC_VARS == layout::STREAM_LOG);
/// `Φ_Q`'s selector bits (`κ ∈ E^2`, four matrices).
pub const SEL_BITS: usize = 2;
/// `Φ_Q`'s variables: `2 + 20 + 21 = 43` (`HDR.accIn.pt ∈ E^43`).
pub const PHI_VARS: usize = SEL_BITS + X_VARS + Y_VARS;
const _: () = assert!(PHI_VARS == fs6::params::SHAPE.phi_vars);

/// `C_rec`'s window on the stack: the block of `2^REC_VARS` words at block offset `REC_OFF` (`45` at Strike 2B,
/// `33` at legacy P17/P18). A `C_rec` word `w` is stack index `REC_BASE + w`.
pub const REC_OFF: usize = layout::REC_OFF;
pub const REC_BASE: usize = layout::STREAM_BASE;
const _: () = assert!(REC_BASE == REC_OFF << REC_VARS);

/// A region's source (Lean `YSrc`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Src {
    Com,
    Ks,
    Sflat,
    Sigma,
    Pub,
    Qlt,
    One,
}

impl Src {
    pub fn name(self) -> &'static str {
        match self {
            Src::Com => "com",
            Src::Ks => "ks",
            Src::Sflat => "sflat",
            Src::Sigma => "sigma",
            Src::Pub => "pub",
            Src::Qlt => "qlt",
            Src::One => "one",
        }
    }

    pub fn parse(s: &str) -> Option<Src> {
        [Src::Com, Src::Ks, Src::Sflat, Src::Sigma, Src::Pub, Src::Qlt, Src::One].into_iter().find(|x| x.name() == s)
    }

    /// Whether the target is a stack word (`com`, `ks`) or a `C_rec` word (`sflat`, `sigma`).
    pub fn committed(self) -> bool {
        matches!(self, Src::Com | Src::Ks | Src::Sflat | Src::Sigma)
    }
}

/// A region: words `base … base + 2^log − 1` ↔ targets `off …` (`off` unused for `pub`, `qlt`, `one`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TReg {
    pub src: Src,
    pub base: usize,
    pub log: usize,
    pub off: usize,
}

impl TReg {
    pub fn len(&self) -> usize {
        1 << self.log
    }

    pub fn is_empty(&self) -> bool {
        false
    }

    /// The stack index of the target of word `base + i` (committed sources).
    pub fn stack_idx(&self, i: usize) -> usize {
        match self.src {
            Src::Com | Src::Ks => self.off + i,
            Src::Sflat | Src::Sigma => REC_BASE + self.off + i,
            _ => panic!("region {:?} has no stack target", self.src),
        }
    }
}

/// A matrix entry: `M_o[x][y] += c`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ent {
    pub o: u8,
    pub x: u32,
    pub y: u32,
    pub c: F128,
}

/// `packed-ents`: entry `i` of [`Circuit::ents`] as one word: bits 0–19 `x`, 20–21 `o`, 22–42 `y`, 43–63 the index of
/// its coefficient in `coefs`, whose entries 0 and 1 are `1` and `Y` (most of `Q`'s coefficients).
#[derive(Clone)]
pub struct PackedEnts {
    pub w: Vec<u64>,
    pub coefs: Vec<F128>,
}

impl PackedEnts {
    pub const X_MASK: u64 = (1 << 20) - 1;

    fn new(ents: &[Ent]) -> Self {
        assert!(X_VARS <= 20 && Y_VARS <= 21, "the packed fields hold x and y");
        let mut coefs = vec![F128::ONE, F128::Y];
        let mut index: std::collections::HashMap<F128, u64> = coefs.iter().enumerate().map(|(i, &c)| (c, i as u64)).collect();
        let w = ents
            .iter()
            .map(|e| {
                assert!(u64::from(e.x) <= Self::X_MASK && e.o < 4 && u64::from(e.y) < 1 << 21);
                let ci = *index.entry(e.c).or_insert_with(|| {
                    coefs.push(e.c);
                    coefs.len() as u64 - 1
                });
                assert!(ci < 1 << 21);
                u64::from(e.x) | u64::from(e.o) << 20 | u64::from(e.y) << 22 | ci << 43
            })
            .collect();
        Self { w, coefs }
    }

    /// `(x, o, y, coefficient index)` of a packed entry.
    #[inline(always)]
    pub fn unpack(e: u64) -> (usize, usize, usize, usize) {
        ((e & Self::X_MASK) as usize, (e >> 20 & 3) as usize, (e >> 22 & ((1 << 21) - 1)) as usize, (e >> 43) as usize)
    }
}

impl Ent {
    /// The entry's index on `Φ_Q`'s cube (Lean `EntT.idxE`): `o + 4·(x + 2^20·y)`.
    pub fn idx(&self) -> u64 {
        self.o as u64 + 4 * (self.x as u64 + ((self.y as u64) << X_VARS))
    }
}

/// The circuit `Q` (a swappable input).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Circuit {
    pub regs: Vec<TReg>,
    /// Sorted by `(x, o, y)`, no duplicate `(o, x, y)`, no zero coefficient ([`Circuit::normalize`]).
    pub ents: Vec<Ent>,
    /// The witness order: `(x, y)`, row `x` defines word `y`.
    pub outs: Vec<(u32, u32)>,
    /// `QLT`'s words: `(lo, values)`, word `lo + i` holds `values[i]`.
    pub qlt: Vec<(usize, Vec<u64>)>,
}

/// `eq(r, bits(v))`, `|r|` bits of `v`, low first (Lean `eqAtF`).
pub fn eq_bits(r: &[F128], v: usize) -> F128 {
    r.iter().enumerate().fold(F128::ONE, |a, (i, &ri)| a * if v >> i & 1 == 1 { ri } else { F128::ONE + ri })
}

/// `eq(l, r) = Π (1 + l_i + r_i)`.
pub fn eq2(l: &[F128], r: &[F128]) -> F128 {
    assert_eq!(l.len(), r.len());
    l.iter().zip(r).fold(F128::ONE, |a, (&x, &y)| a * (F128::ONE + x + y))
}

/// The four matrices' weights of the wiring batch: `1, γ, γ², γ²` (Lean `wGE`).
pub fn mat_weights(gamma: F128) -> [F128; 4] {
    let g2 = gamma * gamma;
    [F128::ONE, gamma, g2, g2]
}

impl Circuit {
    /// Sort the entries by `(x, o, y)`, merge duplicates, drop zeros.
    pub fn normalize(&mut self) {
        self.ents.sort_by_key(|e| (e.x, e.o, e.y));
        let mut out: Vec<Ent> = Vec::with_capacity(self.ents.len());
        for e in self.ents.drain(..) {
            match out.last_mut() {
                Some(l) if (l.x, l.o, l.y) == (e.x, e.o, e.y) => l.c += e.c,
                _ => out.push(e),
            }
        }
        out.retain(|e| !e.c.is_zero());
        self.ents = out;
        self.regs.sort_by_key(|r| r.base);
    }

    /// The static checks (panics with the first violation): shapes, alignment, disjoint regions, targets inside
    /// their windows, `com` targets inside `T`, every output word a `com` word that the row's `A`/`B` do not read.
    pub fn check(&self) {
        let ny = 1usize << Y_VARS;
        for (k, r) in self.regs.iter().enumerate() {
            assert!(r.base % r.len() == 0 && r.base + r.len() <= ny, "region {k} {r:?}: base");
            if k > 0 {
                let p = &self.regs[k - 1];
                assert!(p.base + p.len() <= r.base, "regions {} and {k} overlap", k - 1);
            }
            match r.src {
                Src::Com | Src::Ks | Src::Sflat | Src::Sigma => assert!(r.off % r.len() == 0, "region {k} {r:?}: target alignment"),
                _ => {}
            }
            match r.src {
                Src::Com => {
                    let (lo, hi) = (r.off, r.off + r.len());
                    assert!(lo >= layout::idx(layout::SLOT_T, 0) && hi <= layout::idx(layout::SLOT_T + layout::T_SLOTS, 0), "region {k}: com outside T");
                    // a `com` region may cover `X`'s words (CD places `X` in `T`): the witness then writes `X`
                }
                Src::Ks => assert!(r.off + r.len() <= layout::LANES << layout::ROW_LOG, "region {k}: ks outside the stack"),
                Src::Sflat | Src::Sigma => assert!(r.off + r.len() <= 1 << REC_VARS, "region {k}: outside C_rec"),
                Src::One => {}
                Src::Pub | Src::Qlt => {}
            }
            // R9: the `σ` region (`σ'` and `σ_leaf`, 2^11 words) starts at `STREAM_SIG` (`sB`), which differs between
            // shapes: a circuit of another shape fails here (or on a window or `T` bound above)
            if r.src == Src::Sigma {
                assert!(r.off == layout::STREAM_SIG, "region {k} {r:?}: sigma not at sB = {}", layout::STREAM_SIG);
            }
        }
        assert!(self.regs.iter().filter(|r| r.src == Src::One).count() >= 1, "no one region");
        for w in self.ents.windows(2) {
            assert!((w[0].x, w[0].o, w[0].y) < (w[1].x, w[1].o, w[1].y), "entries not normalized");
        }
        for e in &self.ents {
            assert!(e.o < 4 && (e.x as usize) < 1 << X_VARS && (e.y as usize) < ny && !e.c.is_zero(), "entry {e:?}");
        }
        let mut defined = std::collections::HashSet::new();
        for &(x, y) in &self.outs {
            assert!(matches!(self.src_of(y as usize), Some((Src::Com, _))), "out ({x}, {y}): not a com word");
            assert!(defined.insert(y), "out word {y} defined twice");
            let row = self.row(x);
            assert!(row.iter().all(|e| e.o >= 2 || e.y != y), "out ({x}, {y}): read by A or B");
            assert!(row.iter().any(|e| e.o >= 2 && e.y == y), "out ({x}, {y}): not in C");
        }
    }

    /// Row `x`'s entries.
    pub fn row(&self, x: u32) -> &[Ent] {
        let lo = self.ents.partition_point(|e| e.x < x);
        let hi = self.ents.partition_point(|e| e.x <= x);
        &self.ents[lo..hi]
    }

    /// The region of word `y` and its index in it.
    pub fn src_of(&self, y: usize) -> Option<(Src, usize)> {
        let k = self.regs.partition_point(|r| r.base <= y);
        let r = self.regs.get(k.checked_sub(1)?)?;
        (y < r.base + r.len()).then_some((r.src, y - r.base))
    }

    pub fn regs_of(&self, s: Src) -> impl Iterator<Item = &TReg> {
        self.regs.iter().filter(move |r| r.src == s)
    }

    /// `QLT`'s value of word `y` (0 if unset).
    pub fn qlt_word(&self, y: usize) -> u64 {
        for (lo, v) in &self.qlt {
            if (*lo..lo + v.len()).contains(&y) {
                return v[y - lo];
            }
        }
        0
    }

    /// `Φ_Q(pt)` (Lean `PhiQE`), `pt ∈ E^43` (selector, `x`, `y`; low bit first).
    /// Dispatches through the cached diag-stripped 2-level plan when `LVM6_PHI_2L != 0` (default `7`),
    /// or the legacy 5-table direct pass when `LVM6_PHI_2L = 0`.
    pub fn phi_q(&self, pt: &[F128]) -> F128 {
        let mode = phi_2l_mode();
        if mode != 0 {
            return self.phi_q_2l(pt, mode);
        }
        self.phi_q_legacy(pt)
    }

    /// Legacy 5-table direct pass for `Φ_Q(pt)` (`LVM6_PHI_2L = 0`).
    pub fn phi_q_legacy(&self, pt: &[F128]) -> F128 {
        assert_eq!(pt.len(), PHI_VARS);
        let (s, x, y) = (&pt[..SEL_BITS], &pt[SEL_BITS..SEL_BITS + X_VARS], &pt[SEL_BITS + X_VARS..]);
        let (xh, yh) = (X_VARS / 2, Y_VARS / 2);
        let t = PhiTabs {
            o: eq_table(s),
            xl: eq_table(&x[..xh]),
            xh: eq_table(&x[xh..]),
            yl: eq_table(&y[..yh]),
            yh: eq_table(&y[yh..]),
        };
        const CH: usize = 1 << 14;
        let parts = parallel::map_collect(self.ents.len().div_ceil(CH), |c| {
            let es = &self.ents[c * CH..((c + 1) * CH).min(self.ents.len())];
            es.iter().fold(F128::ZERO, |a, e| {
                let (xv, yv) = (e.x as usize, e.y as usize);
                a + e.c * t.o[e.o as usize] * t.xl[xv & ((1 << xh) - 1)] * t.xh[xv >> xh] * t.yl[yv & ((1 << yh) - 1)] * t.yh[yv >> yh]
            })
        });
        parts.into_iter().fold(F128::ZERO, |a, b| a + b)
    }

    /// `Φ_Q` at every point of `pts` in one pass over the entries (R5, PATCHES.md): what [`Circuit::phi_q`] gives
    /// point by point. Uses diag-stripped 2-level interning (`LVM6_PHI_2L=7|6`, default `7`) or 1-level `64×64`
    /// tiling (`LVM6_PHI_2L=0`).
    pub fn phi_q_many(&self, pts: &[Vec<F128>]) -> Vec<F128> {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum PhiOverride {
            Default,
            Runs,
            ByY,
        }
        static PHI_OVERRIDE: OnceLock<PhiOverride> = OnceLock::new();
        match *PHI_OVERRIDE.get_or_init(|| match std::env::var("LVM6_PHI").ok().as_deref() {
            Some("runs") => PhiOverride::Runs,
            Some("by_y") => PhiOverride::ByY,
            _ => PhiOverride::Default,
        }) {
            PhiOverride::Runs => return self.phi_q_many_runs(pts),
            PhiOverride::ByY => return self.phi_q_many_by_y(pts),
            PhiOverride::Default => {}
        }
        let mode = phi_2l_mode();
        if mode != 0 {
            return self.phi_q_many_2l(pts, mode);
        }
        self.phi_q_many_tiles(pts)
    }

    /// Single-point `Φ_Q(pt)` evaluated on the diag-stripped 2-level [`PhiPlan2L`] (`mode = 6` or `7`).
    pub fn phi_q_2l(&self, pt: &[F128], mode: u8) -> F128 {
        assert_eq!(pt.len(), PHI_VARS);
        let plan = self.phi_plan_2l(mode);
        let (s, x, y) = (&pt[..SEL_BITS], &pt[SEL_BITS..SEL_BITS + X_VARS], &pt[SEL_BITS + X_VARS..]);
        let eo = eq_table(s);
        let per_o = plan.eval_per_o(x, y);
        (0..4).fold(F128::ZERO, |acc, o| acc + eo[o] * per_o[o])
    }

    /// Idea 071 Part A: evaluate `[M̃_0(rx, ry), M̃_1(rx, ry), M̃_3(rx, ry)]` (`o != 2`) directly using the
    /// cached `NO-o2` `(6, 4, 10) × (6, 5, 10)` diag-stripped 2-level plan (`64 KiB` L2-hot, `~28.6k` muls,
    /// `cm = 0` on real `Q` circuits), eliminating `col_vals` and `mats_from_columns_no_d`.
    pub fn phi_eval_no_o2(&self, rx: &[F128], ry: &[F128]) -> [F128; 3] {
        let plan = self.phi_plan_no_o2();
        let per_o = plan.eval_per_o(rx, ry);
        [per_o[0], per_o[1], per_o[3]]
    }

    /// Idea 071 Part A: evaluate all four `[M̃_0, M̃_1, M̃_2, M̃_3](rx, ry)` directly using the cached `ALL-o`
    /// diag-stripped 2-level plan (reusing `PLAN2L`, `~68.9k` CLMULs with 0-CLMUL `mul_by_y`).
    pub fn phi_eval_all_o(&self, rx: &[F128], ry: &[F128]) -> [F128; 4] {
        let mode = match phi_2l_mode() {
            6 => 6,
            _ => 7,
        };
        let plan = self.phi_plan_2l(mode);
        plan.eval_per_o(rx, ry)
    }

    /// Untimed prewarm of the `NO-o2` `(6, 4, 10) × (6, 5, 10)` 2-level plan (called from `prewarm_by_y`).
    pub fn prewarm_no_o2(&self) {
        let _ = self.phi_plan_no_o2();
    }

    /// Batched `Φ_Q` evaluation via diag-stripped 2-level structural interning (`mode = 6`: `(6,5,9)×(6,5,10)`,
    /// `mode = 7`: `(7,4,9)×(7,5,9)`), using `F128x8` + `Prod8` unreduced accumulation.
    pub fn phi_q_many_2l(&self, pts: &[Vec<F128>], mode: u8) -> Vec<F128> {
        use primitives::field::{F128x8, F64x8, Prod8};
        let n = pts.len();
        if n == 0 {
            return Vec::new();
        }
        let nv = n.div_ceil(8);
        let plan = self.phi_plan_2l(mode);
        let (bx0, bx1, by0, by1) = (plan.bx0 as usize, plan.bx1 as usize, plan.by0 as usize, plan.by1 as usize);
        const { assert!(X_VARS == 20 && Y_VARS == 21) };

        struct Tabs2L {
            o: Vec<F128>,
            x_lo: Vec<F128>,
            x_mid: Vec<F128>,
            x_hi: Vec<F128>,
            y_lo: Vec<F128>,
            y_mid: Vec<F128>,
            y_hi: Vec<F128>,
        }
        let tabs: Vec<Tabs2L> = parallel::map_collect(n, |k| {
            let pt = &pts[k];
            assert_eq!(pt.len(), PHI_VARS);
            let (s, x, y) = (&pt[..SEL_BITS], &pt[SEL_BITS..SEL_BITS + X_VARS], &pt[SEL_BITS + X_VARS..]);
            Tabs2L {
                o: eq_table(s),
                x_lo: eq_table(&x[..bx0]),
                x_mid: eq_table(&x[bx0..bx0 + bx1]),
                x_hi: eq_table(&x[bx0 + bx1..]),
                y_lo: eq_table(&y[..by0]),
                y_mid: eq_table(&y[by0..by0 + by1]),
                y_hi: eq_table(&y[by0 + by1..]),
            }
        });
        let pack = |get: &(dyn Fn(&Tabs2L) -> &[F128] + Sync)| -> Vec<Vec<F128x8>> {
            let len = get(&tabs[0]).len();
            (0..nv)
                .map(|v| {
                    (0..len)
                        .map(|i| F128x8::from_array(&std::array::from_fn(|j| tabs.get(8 * v + j).map_or(F128::ZERO, |t| get(t)[i]))))
                        .collect()
                })
                .collect()
        };
        let so = pack(&|t| &t.o);
        let sx_lo = pack(&|t| &t.x_lo);
        let sx_mid = pack(&|t| &t.x_mid);
        let sx_hi = pack(&|t| &t.x_hi);
        let sy_lo = pack(&|t| &t.y_lo);
        let sy_mid = pack(&|t| &t.y_mid);
        let sy_hi = pack(&|t| &t.y_hi);

        let y_lo_mask = (1usize << by0) - 1;
        let y_mid_mask = (1usize << by1) - 1;
        let lo_table_len = 1usize << (bx0 + by0);
        let mid_table_len = 1usize << (bx1 + by1);
        let zero = F128x8::splat(F128::ZERO);

        let w_lo: Vec<Vec<F128x8>> = parallel::map_collect(nv, |v| {
            let (xl, yl) = (&sx_lo[v], &sy_lo[v]);
            let mut w = vec![zero; lo_table_len];
            for &xy in &plan.active_lo {
                let idx = xy as usize;
                w[idx] = xl[idx >> by0] * yl[idx & y_lo_mask];
            }
            w
        });
        let w_mid: Vec<Vec<F128x8>> = parallel::map_collect(nv, |v| {
            let (xm, ym) = (&sx_mid[v], &sy_mid[v]);
            let mut w = vec![zero; mid_table_len];
            for &xy in &plan.active_mid {
                let idx = xy as usize;
                w[idx] = xm[idx >> by1] * ym[idx & y_mid_mask];
            }
            w
        });

        // Stage 1: evaluate all interned low patterns into flat `[nv][n_lo]` buffer.
        let n_lo = plan.lo_pats.len();
        let n_lo_ch = plan.lo_chunks.len().saturating_sub(1);
        let mut lo_vals: Vec<F128x8> = if n_lo == 0 {
            Vec::new()
        } else {
            // SAFETY: every `(v, i)` in `0..nv * n_lo` is written by exactly one chunk task below.
            let mut v = Vec::with_capacity(nv * n_lo);
            #[allow(clippy::uninit_vec)]
            unsafe {
                v.set_len(nv * n_lo);
            }
            v
        };
        if n_lo_ch > 0 {
            let lo_ptr = parallel::SendPtr(lo_vals.as_mut_ptr());
            parallel::for_each(nv * n_lo_ch, |task| {
                let (v, c) = (task / n_lo_ch, task % n_lo_ch);
                let wl = &w_lo[v];
                let start = plan.lo_chunks[c];
                let end = plan.lo_chunks[c + 1];
                let base = v * n_lo;
                for i in start..end {
                    let pat = &plan.lo_pats[i];
                    let mut inner = zero;
                    for &xy in &pat.ones {
                        inner = inner + unsafe { *wl.get_unchecked(xy as usize) };
                    }
                    if !pat.ys.is_empty() {
                        let mut sy = zero;
                        for &xy in &pat.ys {
                            sy = sy + unsafe { *wl.get_unchecked(xy as usize) };
                        }
                        inner = inner + sy.mul_by_y();
                    }
                    if !pat.others.is_empty() {
                        let mut acc = Prod8::ZERO;
                        for (coef, xys) in &pat.others {
                            let mut sc = zero;
                            for &xy in xys {
                                sc = sc + unsafe { *wl.get_unchecked(xy as usize) };
                            }
                            if coef.c1 == 0 {
                                acc ^= sc.mul_base_unreduced(F64x8::splat(F64(coef.c0)));
                            } else if coef.c0 == 0 {
                                acc ^= sc.mul_by_y().mul_base_unreduced(F64x8::splat(F64(coef.c1)));
                            } else {
                                acc ^= F128x8::splat(*coef).mul_unreduced(sc);
                            }
                        }
                        inner = inner + acc.reduce_lanes();
                    }
                    unsafe { lo_ptr.add(base + i).write(inner) };
                }
            });
        }

        // Precompute diagonal contributions per vector `v` (`SufTDiags` when `LVM6_PACK19_PHIQ=1`, else legacy `eq_bits`).
        let diag_per_v: Vec<[F128; 8]> = if plan.diags.is_empty() {
            vec![[F128::ZERO; 8]; nv]
        } else if pack19_phiq_enabled() {
            let x_split = bx0 + bx1;
            let y_split = by0 + by1;
            let sd = &plan.suf_diags;
            let max_k = sd.max_k as usize;
            let used_mask = sd.used_k_mask;
            let eq_table_x8 = |vars: &[F128x8]| -> Vec<F128x8> {
                let mut tab = vec![F128x8::splat(F128::ONE); 1usize << vars.len()];
                for (bit, &val) in vars.iter().enumerate() {
                    let half = 1usize << bit;
                    for j in 0..half {
                        let p = tab[j] * val;
                        tab[j + half] = p;
                        tab[j] = tab[j] + p;
                    }
                }
                tab
            };
            parallel::map_collect(nv, |v| {
                let one = F128x8::splat(F128::ONE);
                let rx: [F128x8; X_VARS] = std::array::from_fn(|b| {
                    F128x8::from_array(&std::array::from_fn(|j| {
                        pts.get(8 * v + j).map_or(F128::ZERO, |p| p[SEL_BITS + b])
                    }))
                });
                let ry: [F128x8; Y_VARS] = std::array::from_fn(|b| {
                    F128x8::from_array(&std::array::from_fn(|j| {
                        pts.get(8 * v + j).map_or(F128::ZERO, |p| p[SEL_BITS + X_VARS + b])
                    }))
                });
                let mut d_pref = [one; X_VARS + 1];
                for b in 0..max_k {
                    d_pref[b + 1] = d_pref[b] * (one + rx[b] + ry[b]);
                }
                let ex_hi = &sx_hi[v];
                let ey_hi = &sy_hi[v];
                let mut x_vals: [Vec<F128x8>; X_VARS + 1] = std::array::from_fn(|_| Vec::new());
                let mut y_vals: [Vec<F128x8>; X_VARS + 1] = std::array::from_fn(|_| Vec::new());
                for k in 6..=max_k {
                    if (used_mask >> k) & 1 == 0 {
                        continue;
                    }
                    if k < x_split {
                        let sh = x_split - k;
                        let mask = (1usize << sh) - 1;
                        let x_tab = eq_table_x8(&rx[k..x_split]);
                        x_vals[k] = sd.uniq_xh[k]
                            .iter()
                            .map(|&xh| {
                                let xh = xh as usize;
                                x_tab[xh & mask] * ex_hi[xh >> sh]
                            })
                            .collect();
                    } else if k > x_split {
                        x_vals[k] = eq_table_x8(&rx[k..X_VARS]);
                    }
                    if k < y_split {
                        let sh = y_split - k;
                        let mask = (1usize << sh) - 1;
                        let y_tab = eq_table_x8(&ry[k..y_split]);
                        y_vals[k] = sd.uniq_yh[k]
                            .iter()
                            .map(|&yh| {
                                let yh = yh as usize;
                                y_tab[yh & mask] * ey_hi[yh >> sh]
                            })
                            .collect();
                    } else if k > y_split {
                        y_vals[k] = eq_table_x8(&ry[k..Y_VARS]);
                    }
                }
                let mut per_o = [zero; 4];
                for grp in &sd.groups {
                    let k = grp.k as usize;
                    let xs: &[F128x8] = if k == x_split { ex_hi } else { &x_vals[k] };
                    let ys: &[F128x8] = if k == y_split { ey_hi } else { &y_vals[k] };
                    let mut sum_u = Prod8::ZERO;
                    for &(xi, y_start, y_len) in &grp.by_x {
                        let mut y_acc = zero;
                        for &yi in &grp.y_ids[y_start as usize..(y_start + y_len) as usize] {
                            y_acc = y_acc + unsafe { *ys.get_unchecked(yi as usize) };
                        }
                        sum_u ^= unsafe { *xs.get_unchecked(xi as usize) }.mul_unreduced(y_acc);
                    }
                    let term = sum_u.reduce_lanes() * d_pref[k];
                    let val = if grp.c == F128::ONE {
                        term
                    } else if grp.c == F128::Y {
                        term.mul_by_y()
                    } else if grp.c.c1 == 0 {
                        term.mul_base_unreduced(F64x8::splat(F64(grp.c.c0))).reduce_lanes()
                    } else {
                        F128x8::splat(grp.c) * term
                    };
                    for o in 0..4 {
                        if (grp.o_mask >> o) & 1 != 0 {
                            per_o[o] = per_o[o] + val;
                        }
                    }
                }
                let eo = &so[v];
                let mut sum = Prod8::ZERO;
                for o in 0..4 {
                    sum ^= eo[o].mul_unreduced(per_o[o]);
                }
                sum.reduce_lanes().to_array()
            })
        } else {
            parallel::map_collect(nv, |v| {
                let one = F128x8::splat(F128::ONE);
                let rx: [F128x8; X_VARS] = std::array::from_fn(|b| {
                    F128x8::from_array(&std::array::from_fn(|j| {
                        pts.get(8 * v + j).map_or(F128::ZERO, |p| p[SEL_BITS + b])
                    }))
                });
                let ry: [F128x8; Y_VARS] = std::array::from_fn(|b| {
                    F128x8::from_array(&std::array::from_fn(|j| {
                        pts.get(8 * v + j).map_or(F128::ZERO, |p| p[SEL_BITS + X_VARS + b])
                    }))
                });
                let rx1: [F128x8; X_VARS] = std::array::from_fn(|b| one + rx[b]);
                let ry1: [F128x8; Y_VARS] = std::array::from_fn(|b| one + ry[b]);
                let mut d_pref = [one; X_VARS + 1];
                for b in 0..X_VARS {
                    d_pref[b + 1] = d_pref[b] * (one + rx[b] + ry[b]);
                }
                let mut per_o = [Prod8::ZERO; 4];
                for db in &plan.diags {
                    let k = db.k as usize;
                    let mut ex = one;
                    for b in k..X_VARS {
                        ex = ex * if (db.xh >> (b - k)) & 1 == 1 { rx[b] } else { rx1[b] };
                    }
                    let mut ey = one;
                    for b in k..Y_VARS {
                        ey = ey * if (db.yh >> (b - k)) & 1 == 1 { ry[b] } else { ry1[b] };
                    }
                    let term = d_pref[k] * ex;
                    let term = if db.c == F128::ONE {
                        term
                    } else if db.c == F128::Y {
                        term.mul_by_y()
                    } else if db.c.c1 == 0 {
                        term.mul_base_unreduced(F64x8::splat(F64(db.c.c0))).reduce_lanes()
                    } else {
                        F128x8::splat(db.c) * term
                    };
                    per_o[db.o as usize] ^= term.mul_unreduced(ey);
                }
                let eo = &so[v];
                let mut sum = Prod8::ZERO;
                for o in 0..4 {
                    sum ^= eo[o].mul_unreduced(per_o[o].reduce_lanes());
                }
                sum.reduce_lanes().to_array()
            })
        };

        // Stage 2 + 3 fused: evaluate mid patterns and fold directly into per-`o` accumulators.
        let n_mid_ch = plan.mid_chunks.len().saturating_sub(1);
        let mut out = vec![F128::ZERO; n];
        for (v, dp) in diag_per_v.into_iter().enumerate() {
            for (j, x) in dp.into_iter().enumerate() {
                if let Some(slot) = out.get_mut(8 * v + j) {
                    *slot += x;
                }
            }
        }
        if n_mid_ch == 0 {
            return out;
        }
        let parts = parallel::map_collect(nv * n_mid_ch, |task| {
            let (v, c) = (task / n_mid_ch, task % n_mid_ch);
            let wm = &w_mid[v];
            let lv = &lo_vals[v * n_lo..(v + 1) * n_lo];
            let exh = &sx_hi[v];
            let eyh = &sy_hi[v];
            let eo = &so[v];
            let start = plan.mid_chunks[c];
            let end = plan.mid_chunks[c + 1];
            let mut per_o = [Prod8::ZERO; 4];
            for mp in &plan.mid_pats[start..end] {
                let mut m_acc = Prod8::ZERO;
                for &(lo_id, m_start, m_len) in &mp.groups {
                    let mut w_sum = zero;
                    for &m_idx in &mp.mids[m_start as usize..(m_start + m_len) as usize] {
                        w_sum = w_sum + unsafe { *wm.get_unchecked(m_idx as usize) };
                    }
                    m_acc ^= w_sum.mul_unreduced(unsafe { *lv.get_unchecked(lo_id as usize) });
                }
                let mv = m_acc.reduce_lanes();
                let highs = &mp.highs;
                let mut i = 0;
                while i < highs.len() {
                    let o = highs[i].o as usize;
                    let mut hs = Prod8::ZERO;
                    while i < highs.len() && highs[i].o as usize == o {
                        let xh = highs[i].x as usize;
                        let mut ys = zero;
                        while i < highs.len() && highs[i].o as usize == o && highs[i].x as usize == xh {
                            ys = ys + unsafe { *eyh.get_unchecked(highs[i].y as usize) };
                            i += 1;
                        }
                        hs ^= unsafe { *exh.get_unchecked(xh) }.mul_unreduced(ys);
                    }
                    per_o[o] ^= mv.mul_unreduced(hs.reduce_lanes());
                }
            }
            let mut sum = Prod8::ZERO;
            for o in 0..4 {
                sum ^= eo[o].mul_unreduced(per_o[o].reduce_lanes());
            }
            sum.reduce_lanes().to_array()
        });
        for (task, p) in parts.into_iter().enumerate() {
            let v = task / n_mid_ch;
            for (j, x) in p.into_iter().enumerate() {
                if let Some(slot) = out.get_mut(8 * v + j) {
                    *slot += x;
                }
            }
        }
        out
    }

    /// 64×64 tile-template deduplicated `Φ_Q` evaluation (combined with `line-top`, `n = 40`, `nv = 5`).
    pub fn phi_q_many_tiles(&self, pts: &[Vec<F128>]) -> Vec<F128> {
        use primitives::field::{F128x8, Prod8};
        let n = pts.len();
        if n == 0 {
            return Vec::new();
        }
        let nv = n.div_ceil(8);
        let plan = self.phi_plan();
        struct TileTabs {
            o: Vec<F128>,
            xl: Vec<F128>,
            xh0: Vec<F128>,
            xh1: Vec<F128>,
            yl: Vec<F128>,
            yh0: Vec<F128>,
            yh1: Vec<F128>,
        }
        const { assert!(X_VARS == 20 && Y_VARS == 21) };
        let tabs: Vec<TileTabs> = parallel::map_collect(n, |k| {
            let pt = &pts[k];
            assert_eq!(pt.len(), PHI_VARS);
            let (s, x, y) = (&pt[..SEL_BITS], &pt[SEL_BITS..SEL_BITS + X_VARS], &pt[SEL_BITS + X_VARS..]);
            TileTabs {
                o: eq_table(s),
                xl: eq_table(&x[..6]),
                xh0: eq_table(&x[6..13]),
                xh1: eq_table(&x[13..20]),
                yl: eq_table(&y[..6]),
                yh0: eq_table(&y[6..14]),
                yh1: eq_table(&y[14..21]),
            }
        });
        let pack = |get: &(dyn Fn(&TileTabs) -> &[F128] + Sync)| -> Vec<Vec<F128x8>> {
            let len = get(&tabs[0]).len();
            (0..nv)
                .map(|v| {
                    (0..len)
                        .map(|i| F128x8::from_array(&std::array::from_fn(|j| tabs.get(8 * v + j).map_or(F128::ZERO, |t| get(t)[i]))))
                        .collect()
                })
                .collect()
        };
        let so = pack(&|t| &t.o);
        let sxl = pack(&|t| &t.xl);
        let sxh0 = pack(&|t| &t.xh0);
        let sxh1 = pack(&|t| &t.xh1);
        let syl = pack(&|t| &t.yl);
        let syh0 = pack(&|t| &t.yh0);
        let syh1 = pack(&|t| &t.yh1);

        // Build per-vector L2-resident `w_low[4096]` and active `eq_xhi`, `eq_yhi`.
        let w_low: Vec<Vec<F128x8>> = parallel::map_collect(nv, |v| {
            let (xl, yl) = (&sxl[v], &syl[v]);
            let mut w = Vec::with_capacity(4096);
            for &ex in xl {
                for &ey in yl {
                    w.push(ex * ey);
                }
            }
            w
        });
        let eq_xhi: Vec<Vec<F128x8>> = parallel::map_collect(nv, |v| {
            let (h0, h1) = (&sxh0[v], &sxh1[v]);
            plan.active_xhi.iter().map(|&xh| h0[(xh & 127) as usize] * h1[(xh >> 7) as usize]).collect()
        });
        let eq_yhi: Vec<Vec<F128x8>> = parallel::map_collect(nv, |v| {
            let (h0, h1) = (&syh0[v], &syh1[v]);
            plan.active_yhi.iter().map(|&yh| h0[(yh & 255) as usize] * h1[(yh >> 8) as usize]).collect()
        });

        let n_ch = plan.chunks.len().saturating_sub(1);
        if n_ch == 0 {
            return vec![F128::ZERO; n];
        }
        let zero = F128x8::splat(F128::ZERO);
        let parts = parallel::map_collect(n_ch * nv, |task| {
            let (v, c) = (task / n_ch, task % n_ch);
            let wl = &w_low[v];
            let exh = &eq_xhi[v];
            let eyh = &eq_yhi[v];
            let eo = &so[v];
            let ts = &plan.templates[plan.chunks[c]..plan.chunks[c + 1]];
            let mut per_o = [Prod8::ZERO; 4];
            for t in ts {
                let mut inner = zero;
                for &xy in &t.ones {
                    inner = inner + unsafe { *wl.get_unchecked(xy as usize) };
                }
                if !t.ys.is_empty() {
                    let mut sy = zero;
                    for &xy in &t.ys {
                        sy = sy + unsafe { *wl.get_unchecked(xy as usize) };
                    }
                    inner = inner + sy.mul_by_y();
                }
                if !t.others.is_empty() {
                    use primitives::field::F64x8;
                    let mut acc = Prod8::ZERO;
                    for (coef, xys) in &t.others {
                        let mut sc = zero;
                        for &xy in xys {
                            sc = sc + unsafe { *wl.get_unchecked(xy as usize) };
                        }
                        if coef.c1 == 0 {
                            acc ^= sc.mul_base_unreduced(F64x8::splat(F64(coef.c0)));
                        } else if coef.c0 == 0 {
                            acc ^= sc.mul_by_y().mul_base_unreduced(F64x8::splat(F64(coef.c1)));
                        } else {
                            acc ^= F128x8::splat(*coef).mul_unreduced(sc);
                        }
                    }
                    inner = inner + acc.reduce_lanes();
                }
                let highs = &t.highs;
                let mut i = 0;
                while i < highs.len() {
                    let o = highs[i].o as usize;
                    let mut hs = Prod8::ZERO;
                    while i < highs.len() && highs[i].o as usize == o {
                        let h = highs[i];
                        let x = unsafe { *exh.get_unchecked(h.x as usize) };
                        let y = unsafe { *eyh.get_unchecked(h.y as usize) };
                        hs ^= x.mul_unreduced(y);
                        i += 1;
                    }
                    per_o[o] ^= inner.mul_unreduced(hs.reduce_lanes());
                }
            }
            let mut sum = Prod8::ZERO;
            for o in 0..4 {
                sum ^= eo[o].mul_unreduced(per_o[o].reduce_lanes());
            }
            sum.reduce_lanes().to_array()
        });
        let mut out = vec![F128::ZERO; n];
        for (task, p) in parts.into_iter().enumerate() {
            let v = task / n_ch;
            for (j, x) in p.into_iter().enumerate() {
                if let Some(o) = out.get_mut(8 * v + j) {
                    *o += x;
                }
            }
        }
        out
    }

    /// H4: [`Circuit::phi_q_many`] with the entries grouped by `y` ([`PhiByY`], built once before `ready` by
    /// [`Circuit::phi_prepare`]): a group sums `c·eq(o, x_low)·eq(x_high)` over its entries (one product an entry when
    /// `c = 1`, which holds for about two thirds of `Q`'s entries; `eq(o)·eq(x_low)` is one table) and multiplies by
    /// `eq(y)` once. `Q` has about 0.77 M distinct `y` against 1.7 M runs of one `(x, o)`, so this takes about half
    /// the products of [`Circuit::phi_q_many_runs`]. Field sums are exact (`F128` addition is XOR) and products are
    /// exact, so any grouping gives the same values.
    pub fn phi_q_many_by_y(&self, pts: &[Vec<F128>]) -> Vec<F128> {
        use primitives::field::F128x8;
        let (xh, yh) = (X_VARS / 2, Y_VARS / 2);
        let n = pts.len();
        let nv = n.div_ceil(8);
        let tabs: Vec<PhiTabs> = parallel::map_collect(n, |k| {
            let pt = &pts[k];
            assert_eq!(pt.len(), PHI_VARS);
            let (s, x, y) = (&pt[..SEL_BITS], &pt[SEL_BITS..SEL_BITS + X_VARS], &pt[SEL_BITS + X_VARS..]);
            PhiTabs { o: eq_table(s), xl: eq_table(&x[..xh]), xh: eq_table(&x[xh..]), yl: eq_table(&y[..yh]), yh: eq_table(&y[yh..]) }
        });
        let wide = |get: &(dyn Fn(&PhiTabs) -> &Vec<F128> + Sync)| -> Vec<F128x8> {
            let len = tabs.first().map_or(0, |t| get(t).len());
            let mut out = vec![F128x8::splat(F128::ZERO); len * nv];
            parallel::chunks_mut(&mut out, nv, |i, row| {
                for (v, w) in row.iter_mut().enumerate() {
                    *w = F128x8::from_array(&std::array::from_fn(|j| tabs.get(8 * v + j).map_or(F128::ZERO, |t| get(t)[i])));
                }
            });
            out
        };
        let (wo, wxl, wxh, wyl, wyh) = (wide(&|t| &t.o), wide(&|t| &t.xl), wide(&|t| &t.xh), wide(&|t| &t.yl), wide(&|t| &t.yh));
        // `eq(o)·eq(x_low)`, index `o·2^xh + x_low`.
        let n_ox = (1usize << SEL_BITS) << xh;
        let mut wox = vec![F128x8::splat(F128::ZERO); n_ox * nv];
        parallel::chunks_mut(&mut wox, nv, |i, row| {
            let (o, xl) = (i >> xh, i & ((1 << xh) - 1));
            for (v, w) in row.iter_mut().enumerate() {
                *w = wo[o * nv + v] * wxl[xl * nv + v];
            }
        });
        let by = self.phi_by_y();
        let ym = (1usize << yh) - 1;
        // `phi-split`: the tables point-vector-major (`[v][index]`), and a task takes one chunk of runs for one vector
        // `v` of eight points: its rows of `eq(o)·eq(x_low)` are 512 KiB (L2) instead of all `nv` vectors' 3 MiB
        // (each entry gathered a 768-byte row from L3). The same products and sums per point, so the same values.
        let split = |w: &[F128x8]| -> Vec<Vec<F128x8>> { (0..nv).map(|v| w.iter().skip(v).step_by(nv).copied().collect()).collect() };
        let (sox, sxh, syl, syh) = (split(&wox), split(&wxh), split(&wyl), split(&wyh));
        drop((wox, wxh, wyl, wyh, wo, wxl));
        // Speed-up (exact): field products accumulate unreduced (`Acc8`, XOR of carry-less partials) and are reduced
        // once per `y` run and once per chunk; reduction is GF(2)-linear, so every sum is the same element.
        use primitives::field::Prod8 as Acc8;
        const RCH: usize = 1 << 11;
        let n_ch = by.runs.len().div_ceil(RCH);
        if n_ch == 0 {
            return vec![F128::ZERO; n];
        }
        let parts = parallel::map_collect(n_ch * nv, |t| {
            let (v, c) = (t / n_ch, t % n_ch);
            let (wox, wxh, wyl, wyh) = (&sox[v], &sxh[v], &syl[v], &syh[v]);
            let runs = &by.runs[c * RCH..((c + 1) * RCH).min(by.runs.len())];
            let mut acc = Acc8::ZERO;
            let mut grp = Acc8::ZERO;
            let mut cur_yh: Option<usize> = None;
            for r in runs {
                let mut inner = Acc8::ZERO;
                let (start, ones, end) = (r.start as usize, r.ones as usize, r.end as usize);
                // Keys are sorted by `x` within each section, so equal `x_high` are adjacent: sum `c·eq(o, x_low)`
                // over a group (XOR), then multiply by `eq(x_high)` once (exact; the same element as per-entry products).
                let keys = &by.keys[start..ones];
                let mut i = 0;
                while i < keys.len() {
                    let hk = keys[i] >> PhiByY::OX_BITS;
                    let mut sum = wox[(keys[i] & PhiByY::OX_MASK) as usize];
                    i += 1;
                    while i < keys.len() && keys[i] >> PhiByY::OX_BITS == hk {
                        sum = sum + wox[(keys[i] & PhiByY::OX_MASK) as usize];
                        i += 1;
                    }
                    inner ^= sum.mul_unreduced(wxh[hk as usize]);
                }
                let (keys, cs) = (&by.keys[ones..end], &by.cs[ones..end]);
                let mut i = 0;
                while i < keys.len() {
                    let hk = keys[i] >> PhiByY::OX_BITS;
                    let mut sum_u = Acc8::ZERO;
                    let mut sum_y = F128x8::splat(F128::ZERO);
                    let mut has_y = false;
                    let mut has_u = false;
                    while i < keys.len() && keys[i] >> PhiByY::OX_BITS == hk {
                        // the entries of one `c` (adjacent): `c·Σ eq(o, x_low)`
                        let c0 = cs[i];
                        let mut sum = wox[(keys[i] & PhiByY::OX_MASK) as usize];
                        i += 1;
                        while i < keys.len() && keys[i] >> PhiByY::OX_BITS == hk && cs[i] == c0 {
                            sum = sum + wox[(keys[i] & PhiByY::OX_MASK) as usize];
                            i += 1;
                        }
                        if c0 == F128::Y {
                            sum_y = sum_y + sum;
                            has_y = true;
                        } else if c0.c1 == 0 {
                            sum_u ^= sum.mul_base_unreduced(primitives::field::F64x8::splat(F64(c0.c0)));
                            has_u = true;
                        } else if c0.c0 == 0 {
                            sum_u ^= sum.mul_by_y().mul_base_unreduced(primitives::field::F64x8::splat(F64(c0.c1)));
                            has_u = true;
                        } else {
                            sum_u ^= F128x8::splat(c0).mul_unreduced(sum);
                            has_u = true;
                        }
                    }
                    let mut combined = if has_u { sum_u.reduce_lanes() } else { F128x8::splat(F128::ZERO) };
                    if has_y {
                        combined = combined + sum_y.mul_by_y();
                    }
                    inner ^= combined.mul_unreduced(wxh[hk as usize]);
                }
                // runs are in `y` order: sum `eq(y_low)·inner` over the runs of one `y_high`, then multiply by
                // `eq(y_high)` once (exact)
                let yv = r.y as usize;
                if cur_yh != Some(yv >> yh) {
                    if let Some(p) = cur_yh {
                        acc ^= grp.reduce_lanes().mul_unreduced(wyh[p]);
                        grp = Acc8::ZERO;
                    }
                    cur_yh = Some(yv >> yh);
                }
                grp ^= wyl[yv & ym].mul_unreduced(inner.reduce_lanes());
            }
            if let Some(p) = cur_yh {
                acc ^= grp.reduce_lanes().mul_unreduced(wyh[p]);
            }
            acc.reduce_lanes().to_array()
        });
        let mut out = vec![F128::ZERO; n];
        for (t, p) in parts.into_iter().enumerate() {
            let v = t / n_ch;
            for (j, x) in p.into_iter().enumerate() {
                if let Some(o) = out.get_mut(8 * v + j) {
                    *o += x;
                }
            }
        }
        out
    }

    /// H4 + Idea 070: build the active `Φ_Q` plan (`PhiPlan2L` when `LVM6_PHI_2L != 0`, else 1-level `PhiPlan`)
    /// and caches for this circuit now (the stream calls it before `ready`, through `prove6::preload`).
    pub fn phi_prepare(&self) {
        let mode = phi_2l_mode();
        if mode != 0 {
            let _ = self.phi_plan_2l(mode);
        } else {
            let _ = self.phi_plan();
        }
        if !(crate::prove::use_r3typed_paged() && crate::prove::use_zc_v2()) {
            let _ = self.packed();
        }
        let _ = self.phi_top();
    }

    /// `line-top`: `(Σ c, [Σ c·bit_i])` over `Q`'s entries, `bit_i` the entry's bit at coordinate `i` of `Φ_Q`'s
    /// point (`o`, then `x`, then `y`, each LSB first, as [`Circuit::phi_q`] splits it). On a line
    /// `ℓ(t) = a + t·d`, each entry's term is `c·Π_i (1 + bit_i + a_i + t·d_i)`, so `Φ_Q∘ℓ`'s two leading
    /// coefficients are `Π d · Σ c` and `Σ_i Π_{j≠i} d_j · (Σ c·(1 + a_i) + Σ c·bit_i)`: these sums are constants of
    /// `Q`, cached for the circuit in use like `phi_by_y` (made by `phi_prepare` before `ready`).
    pub fn phi_top(&self) -> std::borrow::Cow<'_, PhiTop> {
        let id = (self.ents.as_ptr() as usize, self.ents.len());
        let (p, l, top) = TOP.get_or_init(|| (id.0, id.1, PhiTop::new(&self.ents)));
        if (*p, *l) == id { std::borrow::Cow::Borrowed(top) } else { std::borrow::Cow::Owned(PhiTop::new(&self.ents)) }
    }

    /// `packed-ents`: [`Self::ents`] in their order, 8 bytes each (was 32), for §6.4a's `A·z, B·z, C·z` pass, which
    /// reads every entry once a copy and is bound by that read; cached for the circuit in use like `phi_by_y` (made by
    /// `phi_prepare` before `ready`).
    pub fn packed(&self) -> std::borrow::Cow<'_, PackedEnts> {
        let id = (self.ents.as_ptr() as usize, self.ents.len());
        let (p, l, pk) = PK.get_or_init(|| (id.0, id.1, PackedEnts::new(&self.ents)));
        if (*p, *l) == id { std::borrow::Cow::Borrowed(pk) } else { std::borrow::Cow::Owned(PackedEnts::new(&self.ents)) }
    }

    /// The entries grouped by `y`, cached for the circuit in use (another circuit, e.g. a test's, builds its own).
    fn phi_by_y(&self) -> std::borrow::Cow<'_, PhiByY> {
        let id = (self.ents.as_ptr() as usize, self.ents.len());
        let (p, l, by) = BY.get_or_init(|| (id.0, id.1, PhiByY::new(&self.ents)));
        if (*p, *l) == id { std::borrow::Cow::Borrowed(by) } else { std::borrow::Cow::Owned(PhiByY::new(&self.ents)) }
    }

    /// 64×64 tile-template plan for `Φ_Q`, cached for the circuit in use (`LVM6_PHI_2L = 0`).
    fn phi_plan(&self) -> std::borrow::Cow<'_, PhiPlan> {
        let id = (self.ents.as_ptr() as usize, self.ents.len());
        let (p, l, pl) = PLAN.get_or_init(|| (id.0, id.1, PhiPlan::new(&self.ents)));
        if (*p, *l) == id { std::borrow::Cow::Borrowed(pl) } else { std::borrow::Cow::Owned(PhiPlan::new(&self.ents)) }
    }

    /// Diag-stripped 2-level structural `Φ_Q` plan, cached for the circuit in use (`LVM6_PHI_2L = 6` or `7`).
    fn phi_plan_2l(&self, mode: u8) -> std::borrow::Cow<'_, PhiPlan2L> {
        let id = (self.ents.as_ptr() as usize, self.ents.len(), mode);
        let (p, l, m, pl) = PLAN2L.get_or_init(|| (id.0, id.1, id.2, PhiPlan2L::new(&self.ents, mode)));
        if (*p, *l, *m) == id {
            std::borrow::Cow::Borrowed(pl)
        } else {
            std::borrow::Cow::Owned(PhiPlan2L::new(&self.ents, mode))
        }
    }

    /// Idea 071 + 083A: `NO-o2` diag-stripped 2-level plan (`(6,5,9)×(7,5,9)` + `SufTDiags` when
    /// `LVM6_PACK19_PHIQ=1`, or legacy `(6,4,10)×(6,5,10)` when `=0`), cached for the circuit in use.
    fn phi_plan_no_o2(&self) -> std::borrow::Cow<'_, PhiPlan2L> {
        let (bx0, bx1, by0, by1) = if pack19_phiq_enabled() {
            if phi_no_o2_64k() { (6, 5, 6, 5) } else { (6, 5, 7, 5) }
        } else {
            (6, 4, 6, 5)
        };
        let id = (self.ents.as_ptr() as usize, self.ents.len());
        let (p, l, pl) = PLAN_NO_O2.get_or_init(|| (id.0, id.1, PhiPlan2L::new_split(&self.ents, bx0, bx1, by0, by1, true)));
        if (*p, *l) == id {
            std::borrow::Cow::Borrowed(pl)
        } else {
            std::borrow::Cow::Owned(PhiPlan2L::new_split(&self.ents, bx0, bx1, by0, by1, true))
        }
    }

    /// R5's form of [`Circuit::phi_q_many`] (runs of one `(x, o)`), kept as the dev reference (`LVM6_PHI=runs`).
    pub fn phi_q_many_runs(&self, pts: &[Vec<F128>]) -> Vec<F128> {
        use primitives::field::F128x8;
        let (xh, yh) = (X_VARS / 2, Y_VARS / 2);
        let n = pts.len();
        let nv = n.div_ceil(8);
        let tabs: Vec<PhiTabs> = parallel::map_collect(n, |k| {
            let pt = &pts[k];
            assert_eq!(pt.len(), PHI_VARS);
            let (s, x, y) = (&pt[..SEL_BITS], &pt[SEL_BITS..SEL_BITS + X_VARS], &pt[SEL_BITS + X_VARS..]);
            PhiTabs { o: eq_table(s), xl: eq_table(&x[..xh]), xh: eq_table(&x[xh..]), yl: eq_table(&y[..yh]), yh: eq_table(&y[yh..]) }
        });
        // `t[i·nv + v]`: lane `j` = point `8v + j`'s entry `i` (zero past the points).
        let wide = |get: &dyn Fn(&PhiTabs) -> &Vec<F128>| -> Vec<F128x8> {
            let len = tabs.first().map_or(0, |t| get(t).len());
            (0..len * nv)
                .map(|k| {
                    let (i, v) = (k / nv, k % nv);
                    F128x8::from_array(&std::array::from_fn(|j| tabs.get(8 * v + j).map_or(F128::ZERO, |t| get(t)[i])))
                })
                .collect()
        };
        let (wo, wxl, wxh, wyl, wyh) = (wide(&|t| &t.o), wide(&|t| &t.xl), wide(&|t| &t.xh), wide(&|t| &t.yl), wide(&|t| &t.yh));
        const CH: usize = 1 << 12;
        let (xm, ym) = ((1usize << xh) - 1, (1usize << yh) - 1);
        let zero = F128x8::splat(F128::ZERO);
        let parts = parallel::map_collect(self.ents.len().div_ceil(CH), |c| {
            let es = &self.ents[c * CH..((c + 1) * CH).min(self.ents.len())];
            let mut acc = vec![zero; nv];
            let mut inner = vec![zero; nv];
            let mut i = 0;
            while i < es.len() {
                let (x, o) = (es[i].x, es[i].o);
                inner.iter_mut().for_each(|v| *v = zero);
                while i < es.len() && es[i].x == x && es[i].o == o {
                    let yv = es[i].y as usize;
                    let cc = F128x8::splat(es[i].c);
                    let (l, h) = (&wyl[(yv & ym) * nv..][..nv], &wyh[(yv >> yh) * nv..][..nv]);
                    for v in 0..nv {
                        inner[v] = inner[v] + cc * l[v] * h[v];
                    }
                    i += 1;
                }
                let xv = x as usize;
                let (wo, l, h) = (&wo[o as usize * nv..][..nv], &wxl[(xv & xm) * nv..][..nv], &wxh[(xv >> xh) * nv..][..nv]);
                for v in 0..nv {
                    acc[v] = acc[v] + wo[v] * l[v] * h[v] * inner[v];
                }
            }
            acc.into_iter().flat_map(|a| a.to_array()).take(n).collect::<Vec<F128>>()
        });
        parts.into_iter().fold(vec![F128::ZERO; n], |mut a, p| {
            a.iter_mut().zip(p).for_each(|(a, p)| *a += p);
            a
        })
    }

    /// `Φ_Q(pt)` entry by entry (`eqWT pt (idxE e)`, 43 factors an entry): the verifier's form, independent of
    /// [`Circuit::phi_q`]'s tables.
    pub fn phi_q_direct(&self, pt: &[F128]) -> F128 {
        assert_eq!(pt.len(), PHI_VARS);
        self.ents.iter().fold(F128::ZERO, |a, e| {
            let idx = e.idx();
            a + e.c * pt.iter().enumerate().fold(F128::ONE, |p, (i, &r)| p * if idx >> i & 1 == 1 { r } else { F128::ONE + r })
        })
    }

    /// The public part of `z̃(r_y)` (Lean `virtE`): `Σ eq(r_y, y)·z(y)` over the `pub`, `qlt` and `one` regions;
    /// `pub`'s word `base + i` is `pub_words[i]` (0 past it).
    pub fn virt(&self, ry: &[F128], pub_words: &[u64]) -> F128 {
        assert_eq!(ry.len(), Y_VARS);
        let mut acc = F128::ZERO;
        for r in &self.regs {
            let hi = eq_bits(&ry[r.log..], r.base >> r.log);
            match r.src {
                Src::One => acc += hi,
                Src::Pub | Src::Qlt => {
                    let lo = eq_table(&ry[..r.log]);
                    let s = (0..r.len()).fold(F128::ZERO, |a, i| {
                        let w = if r.src == Src::Pub { pub_words.get(i).copied().unwrap_or(0) } else { self.qlt_word(r.base + i) };
                        a + lo[i].mul_base(F64(w))
                    });
                    acc += hi * s;
                }
                _ => {}
            }
        }
        acc
    }

    /// The relayout's kernel (Lean `relayKernE`): `Σ_{y ∈ sflat} eq(r_y, y)·eq(r, sflatW(y))`, `r ∈ E^REC_VARS`.
    pub fn relay_kern(&self, ry: &[F128], r: &[F128]) -> F128 {
        assert_eq!((ry.len(), r.len()), (Y_VARS, REC_VARS));
        self.regs_of(Src::Sflat).fold(F128::ZERO, |a, g| {
            a + eq2(&ry[..g.log], &r[..g.log]) * eq_bits(&ry[g.log..], g.base >> g.log) * eq_bits(&r[g.log..], g.off >> g.log)
        })
    }

    /// The weight of `s`'s region claim (Lean `regClaimE`) at a stack point `pt ∈ E^25`:
    /// `Σ_{y ∈ s} eq(r_y, y)·eq(pt, stackIdx(y))`, a product of `eq`s per region.
    pub fn region_weight_at(&self, s: Src, ry: &[F128], pt: &[F128]) -> F128 {
        assert_eq!((ry.len(), pt.len()), (Y_VARS, layout::STACK_LOG));
        self.regs_of(s).fold(F128::ZERO, |a, g| {
            a + eq2(&ry[..g.log], &pt[..g.log]) * eq_bits(&ry[g.log..], g.base >> g.log) * eq_bits(&pt[g.log..], g.stack_idx(0) >> g.log)
        })
    }

    /// The smallest aligned stack block `(off, μ)` holding every target of `s`'s regions.
    pub fn region_block(&self, s: Src) -> (usize, usize) {
        let regs: Vec<&TReg> = self.regs_of(s).collect();
        assert!(!regs.is_empty(), "no {s:?} region");
        let lo = regs.iter().map(|g| g.stack_idx(0)).min().unwrap();
        let hi = regs.iter().map(|g| g.stack_idx(0) + g.len()).max().unwrap() - 1;
        let mut mu = regs.iter().map(|g| g.log).max().unwrap();
        while lo >> mu != hi >> mu {
            mu += 1;
        }
        (lo >> mu, mu)
    }

    // ------------------------------------------------------------------------------------------------ the blob

    /// The blob text (see the module docs).
    pub fn to_blob(&self) -> String {
        use std::fmt::Write;
        let mut s = String::new();
        writeln!(s, "Q6 1").unwrap();
        writeln!(s, "TYPED {}", self.regs.len()).unwrap();
        for r in &self.regs {
            writeln!(s, "{} {} {} {}", r.src.name(), r.base, r.log, r.off).unwrap();
        }
        writeln!(s, "ENTS {}", self.ents.len()).unwrap();
        for e in &self.ents {
            writeln!(s, "{} {} {} {} {}", e.o, e.x, e.y, e.c.c0, e.c.c1).unwrap();
        }
        writeln!(s, "OUT {}", self.outs.len()).unwrap();
        for (x, y) in &self.outs {
            writeln!(s, "{x} {y}").unwrap();
        }
        write!(s, "CONST {}", self.qlt.len()).unwrap();
        for (lo, v) in &self.qlt {
            write!(s, "\n{lo} {}", v.len()).unwrap();
            for w in v {
                write!(s, " {w}").unwrap();
            }
        }
        writeln!(s, "\nEND").unwrap();
        s
    }

    /// Parse a blob; normalizes and [`Circuit::check`]s it. An optional `MINIBUS` section is skipped (r3mb's,
    /// [`parse_minibus`]); an optional trailing `CHECKSUM <hex>` is verified;
    /// `#` lines are comments.
    pub fn from_blob(text: &str) -> Circuit {
        let body = uncommented(checked_body(text));
        let mut t = body.split_ascii_whitespace();
        let mut word = || t.next().expect("Q6 blob: truncated");
        assert_eq!((word(), word()), ("Q6", "1"), "Q6 blob: header");
        assert_eq!(word(), "TYPED");
        let n: usize = num(word());
        let regs = (0..n)
            .map(|_| {
                let src = Src::parse(word()).expect("Q6 blob: region source");
                TReg { src, base: num(word()), log: num(word()), off: num(word()) }
            })
            .collect();
        assert_eq!(word(), "ENTS");
        let n: usize = num(word());
        let ents = (0..n).map(|_| Ent { o: num(word()), x: num(word()), y: num(word()), c: F128::new(num(word()), num(word())) }).collect();
        assert_eq!(word(), "OUT");
        let n: usize = num(word());
        let outs = (0..n).map(|_| (num(word()), num(word()))).collect();
        assert_eq!(word(), "CONST");
        let n: usize = num(word());
        let qlt = (0..n)
            .map(|_| {
                let lo = num(word());
                let len: usize = num(word());
                (lo, (0..len).map(|_| num(word())).collect())
            })
            .collect();
        // optional sections, each at most once, in any order (R7: `BITS`)
        let mut seen: Vec<&str> = Vec::new();
        let mut tag = word();
        while tag != "END" {
            assert!(!seen.contains(&tag), "Q6 blob: section {tag} twice");
            match tag {
                "MINIBUS" => {
                    let (ns, nr): (usize, usize) = (num(word()), num(word()));
                    for k in 0..ns + nr {
                        let limbs: usize = num(word());
                        let len = if k < ns { 4 + limbs } else { 3 + limbs };
                        (0..len).for_each(|_| _ = word());
                    }
                }
                "POWBITS" => {
                    let n: usize = num(word());
                    (0..3 * n).for_each(|_| _ = word());
                }
                "BITS" => {
                    let n: usize = num(word());
                    for _ in 0..n {
                        let _y = word();
                        let nb: usize = num(word());
                        (0..nb).for_each(|_| _ = word());
                    }
                }
                "BOUT" => {
                    let n: usize = num(word());
                    (0..4 * n).for_each(|_| _ = word());
                }
                "CSUM" => {
                    let n: usize = num(word());
                    (0..n * (1 + CSUM_BITS + 2 * CSUM_CHAINS)).for_each(|_| _ = word());
                }
                "XSRC" => {
                    let n: usize = num(word());
                    (0..3 * n).for_each(|_| _ = word());
                }
                t => panic!("Q6 blob: unknown section {t:?}"),
            }
            seen.push(tag);
            tag = word();
        }
        assert!(t.next().is_none(), "Q6 blob: nothing after END but CHECKSUM");
        let mut c = Circuit { regs, ents, outs, qlt };
        c.normalize();
        c.check();
        c
    }
}

fn num<T: std::str::FromStr>(w: &str) -> T {
    w.parse().unwrap_or_else(|_| panic!("Q6 blob: number {w:?}"))
}

/// The blob without its `CHECKSUM` line, which (if present) must be the Keccak-256 of every byte before it.
fn checked_body(text: &str) -> &str {
    match text.rfind("CHECKSUM") {
        None => text,
        Some(at) => {
            let want = text[at + 8..].trim();
            let got: String = keccak256::hash(&text.as_bytes()[..at]).iter().map(|b| format!("{b:02x}")).collect();
            assert_eq!(want, got, "Q6 blob: CHECKSUM");
            &text[..at]
        }
    }
}

/// The blob without its `#` comment lines.
fn uncommented(text: &str) -> String {
    text.lines().filter(|l| !l.trim_start().starts_with('#')).collect::<Vec<_>>().join("\n")
}

/// The blob's `CHECKSUM` line for `text` (everything before it).
pub fn checksum_line(text: &str) -> String {
    let h: String = keccak256::hash(text.as_bytes()).iter().map(|b| format!("{b:02x}")).collect();
    format!("CHECKSUM {h}\n")
}

/// The `MINIBUS` section (EXPORT.md): seeds `limbs base stride tau v_0 … v_{limbs−1} fin` and reads
/// `limbs tau addr v_0 … v_{limbs−1} cnt`, every column a stack index (`2^tau`-aligned). For r3mb's loader.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MbExport {
    /// `(limbs, base, stride, tau, value columns, finalize column)`.
    pub seeds: Vec<(usize, usize, usize, usize, Vec<usize>, usize)>,
    /// `(limbs, tau, address column, value columns, count column)`.
    pub reads: Vec<(usize, usize, usize, Vec<usize>, usize)>,
}

/// The blob's `MINIBUS` section, if any.
pub fn parse_minibus(text: &str) -> Option<MbExport> {
    let body = uncommented(checked_body(text));
    let mut t = body.split_ascii_whitespace().skip_while(|w| *w != "MINIBUS");
    t.next()?;
    let mut word = || t.next().expect("Q6 blob: MINIBUS truncated");
    let (ns, nr): (usize, usize) = (num(word()), num(word()));
    let mut m = MbExport::default();
    for _ in 0..ns {
        let (limbs, base, stride, tau) = (num(word()), num(word()), num(word()), num(word()));
        let v = (0..limbs).map(|_| num(word())).collect();
        m.seeds.push((limbs, base, stride, tau, v, num(word())));
    }
    for _ in 0..nr {
        let (limbs, tau, addr) = (num(word()), num(word()), num(word()));
        let v = (0..limbs).map(|_| num(word())).collect();
        m.reads.push((limbs, tau, addr, v, num(word())));
    }
    Some(m)
}

/// H4: `Q`'s entries grouped by `y` for [`Circuit::phi_q_many_by_y`]: per group its `y` and its range of `keys`
/// (`o·2^(X/2) + x_low` in the low [`PhiByY::OX_BITS`] bits, `x_high` above), the entries with `c = 1` first
/// (`start..ones`), then the others (`ones..end`, coefficient in `cs`).
#[derive(Clone)]
pub struct PhiByY {
    runs: Vec<YRun>,
    keys: Vec<u32>,
    cs: Vec<F128>,
}

#[derive(Clone, Copy)]
struct YRun {
    y: u32,
    start: u32,
    ones: u32,
    end: u32,
}

impl PhiByY {
    const OX_BITS: u32 = (SEL_BITS + X_VARS / 2) as u32;
    const OX_MASK: u32 = (1 << Self::OX_BITS) - 1;

    fn new(ents: &[Ent]) -> Self {
        const { assert!(SEL_BITS + X_VARS <= 32) };
        let mut idx: Vec<u32> = (0..ents.len() as u32).collect();
        idx.sort_unstable_by_key(|&i| {
            let e = &ents[i as usize];
            // within a `y`: the `c = 1` entries first, then by `x_high`, then (others) by `c`, so that both sections'
            // groups of one `x_high` and the others' runs of one `c` are adjacent
            let c = if e.c == F128::ONE { (0, 0) } else { (e.c.c0, e.c.c1) };
            (e.y, e.c != F128::ONE, e.x >> (X_VARS / 2), c, e.x, e.o)
        });
        let key = |e: &Ent| (e.o as u32) << (X_VARS / 2) | (e.x & ((1 << (X_VARS / 2)) - 1)) | (e.x >> (X_VARS / 2)) << Self::OX_BITS;
        let keys: Vec<u32> = idx.iter().map(|&i| key(&ents[i as usize])).collect();
        let cs: Vec<F128> = idx.iter().map(|&i| ents[i as usize].c).collect();
        let mut runs = Vec::new();
        let mut i = 0;
        while i < idx.len() {
            let y = ents[idx[i] as usize].y;
            let start = i;
            while i < idx.len() && ents[idx[i] as usize].y == y && ents[idx[i] as usize].c == F128::ONE {
                i += 1;
            }
            let ones = i;
            while i < idx.len() && ents[idx[i] as usize].y == y {
                i += 1;
            }
            runs.push(YRun { y, start: start as u32, ones: ones as u32, end: i as u32 });
        }
        Self { runs, keys, cs }
    }
}

#[derive(Clone, Copy)]
struct PhiHigh {
    x: u16,
    y: u16,
    o: u8,
}

#[derive(Clone)]
struct PhiTemplate {
    ones: Vec<u16>,
    ys: Vec<u16>,
    others: Vec<(F128, Vec<u16>)>,
    highs: Vec<PhiHigh>,
}

/// 64×64 tile-template deduplicated plan for `Φ_Q`.
#[derive(Clone)]
pub struct PhiPlan {
    active_xhi: Vec<u32>,
    active_yhi: Vec<u32>,
    templates: Vec<PhiTemplate>,
    chunks: Vec<usize>,
}

impl PhiPlan {
    fn new(ents: &[Ent]) -> Self {
        let mut flat: Vec<(u64, u16, F128)> = Vec::with_capacity(ents.len());
        for e in ents {
            let xh = e.x >> 6;
            let yh = e.y >> 6;
            let key = (u64::from(e.o) << 32) | (u64::from(xh) << 16) | u64::from(yh);
            let xy_lo = (((e.x & 63) << 6) | (e.y & 63)) as u16;
            flat.push((key, xy_lo, e.c));
        }
        flat.sort_unstable_by_key(|&(k, xy, _)| (k, xy));

        let mut xhi_map: std::collections::HashMap<u32, u16> = std::collections::HashMap::new();
        let mut yhi_map: std::collections::HashMap<u32, u16> = std::collections::HashMap::new();
        let mut active_xhi: Vec<u32> = Vec::new();
        let mut active_yhi: Vec<u32> = Vec::new();
        let mut tmap: std::collections::HashMap<Vec<(u16, u64, u64)>, usize> = std::collections::HashMap::new();
        let mut templates: Vec<PhiTemplate> = Vec::new();

        let mut i = 0;
        let mut pat: Vec<(u16, u64, u64)> = Vec::new();
        while i < flat.len() {
            let key = flat[i].0;
            pat.clear();
            while i < flat.len() && flat[i].0 == key {
                let xy = flat[i].1;
                let mut c = F128::ZERO;
                while i < flat.len() && flat[i].0 == key && flat[i].1 == xy {
                    c += flat[i].2;
                    i += 1;
                }
                if !c.is_zero() {
                    pat.push((xy, c.c0, c.c1));
                }
            }
            if pat.is_empty() {
                continue;
            }
            let o = (key >> 32) as u8;
            let xh = ((key >> 16) & 0xffff) as u32;
            let yh = (key & 0xffff) as u32;
            let xi = *xhi_map.entry(xh).or_insert_with(|| {
                let id = active_xhi.len() as u16;
                active_xhi.push(xh);
                id
            });
            let yi = *yhi_map.entry(yh).or_insert_with(|| {
                let id = active_yhi.len() as u16;
                active_yhi.push(yh);
                id
            });
            let tid = if let Some(&id) = tmap.get(&pat) {
                id
            } else {
                let mut ones = Vec::new();
                let mut ys = Vec::new();
                let mut other_raw: Vec<(u64, u64, u16)> = Vec::new();
                for &(xy, c0, c1) in &pat {
                    let c = F128::new(c0, c1);
                    if c == F128::ONE {
                        ones.push(xy);
                    } else if c == F128::Y {
                        ys.push(xy);
                    } else {
                        other_raw.push((c0, c1, xy));
                    }
                }
                other_raw.sort_unstable();
                let mut others: Vec<(F128, Vec<u16>)> = Vec::new();
                let mut j = 0;
                while j < other_raw.len() {
                    let (c0, c1, _) = other_raw[j];
                    let mut xys = Vec::new();
                    while j < other_raw.len() && other_raw[j].0 == c0 && other_raw[j].1 == c1 {
                        xys.push(other_raw[j].2);
                        j += 1;
                    }
                    others.push((F128::new(c0, c1), xys));
                }
                let id = templates.len();
                tmap.insert(pat.clone(), id);
                templates.push(PhiTemplate { ones, ys, others, highs: Vec::new() });
                id
            };
            templates[tid].highs.push(PhiHigh { x: xi, y: yi, o });
        }
        for t in &mut templates {
            t.highs.sort_unstable_by_key(|h| (h.o, h.x, h.y));
        }
        // Build balanced work chunks across templates.
        let costs: Vec<usize> = templates
            .iter()
            .map(|t| {
                let inner = t.ones.len() + t.ys.len() + t.others.iter().map(|(_, v)| v.len() + 2).sum::<usize>();
                inner + 2 * t.highs.len() + 4
            })
            .collect();
        let total: usize = costs.iter().sum();
        let target_chunks = 64usize.min(templates.len().max(1));
        let mut chunks = Vec::with_capacity(target_chunks + 1);
        chunks.push(0);
        let mut acc = 0usize;
        for (idx, &cost) in costs.iter().enumerate() {
            acc += cost;
            let want = (chunks.len() * total) / target_chunks;
            if acc >= want && chunks.len() < target_chunks && idx + 1 < templates.len() {
                chunks.push(idx + 1);
            }
        }
        chunks.push(templates.len());
        Self { active_xhi, active_yhi, templates, chunks }
    }
}

/// Hoisted mode for Idea 070 Part A1 diag-stripped 2-level structural `Φ_Q` interning (`LVM6_PHI_2L=0|6|7`):
/// - `0`: legacy 1-level `64×64` [`PhiPlan`] (`phi_q_many_tiles`)
/// - `6`: L2-hot 2-level `(6, 5, 9) × (6, 5, 10)` + aligned dyadic diagonal strip (`512 KiB` `w_lo`)
/// - `7` (default): global min-mul 2-level `(7, 4, 9) × (7, 5, 9)` + aligned dyadic diagonal strip
#[inline]
pub fn phi_2l_mode() -> u8 {
    static MODE: OnceLock<u8> = OnceLock::new();
    *MODE.get_or_init(|| match std::env::var("LVM6_PHI_2L").ok().as_deref() {
        Some("0") => 0,
        Some("6") => 6,
        _ => 7,
    })
}

/// Idea 083 Part A (`pack-v19`): Hoisted toggle (`LVM6_PACK19_PHIQ=1|0`, default `1`).
/// Enables `SufTDiags` (`8.3x-10.3x` fewer diagonal muls reusing `ex_hi`/`ey_hi`) and
/// `+1`-shifted asymmetric 2L splits (`(6,5,9)×(7,5,9)` on `NO-o2` `-42.9%`, `(7,5,8)×(7,6,8)` on `ALL-o` `-28.6%`).
#[inline]
pub fn pack19_phiq_enabled() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("LVM6_PACK19_PHIQ").is_none_or(|v| v != "0"))
}

/// Optional strict `64 KiB` `w_lo` cap for `NO-o2` (`LVM6_PHI_NOO2_64K=1` -> `(6,5,9)×(6,5,10)`).
#[inline]
fn phi_no_o2_64k() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("LVM6_PHI_NOO2_64K").is_some_and(|v| v == "1"))
}

#[derive(Clone, Copy)]
struct DiagBlock {
    o: u8,
    k: u8,
    xh: u32,
    yh: u32,
    c: F128,
}

/// Idea 083 Part A: `o`-mask-merged, `xh`-grouped suffix-tabled diagonal evaluator reusing `ex_hi`/`ey_hi`.
#[derive(Clone)]
struct SufDiagGroup {
    k: u8,
    o_mask: u8,
    c: F128,
    /// `(x_id, y_start, y_len)` into `y_ids` (`x_id` indexes `x_cache[k]` for `k < x_split`, `ex_hi` for `k == x_split`, `x_tab[k]` for `k > x_split`).
    by_x: Vec<(u32, u32, u32)>,
    y_ids: Vec<u32>,
}

#[derive(Clone)]
struct SufTDiags {
    max_k: u8,
    used_k_mask: u32,
    uniq_xh: [Vec<u32>; X_VARS + 1],
    uniq_yh: [Vec<u32>; X_VARS + 1],
    groups: Vec<SufDiagGroup>,
}

impl SufTDiags {
    fn build(diags: &[DiagBlock], x_split: usize, y_split: usize) -> Self {
        let mut uniq_xh: [Vec<u32>; X_VARS + 1] = std::array::from_fn(|_| Vec::new());
        let mut uniq_yh: [Vec<u32>; X_VARS + 1] = std::array::from_fn(|_| Vec::new());
        if diags.is_empty() {
            return Self { max_k: 0, used_k_mask: 0, uniq_xh, uniq_yh, groups: Vec::new() };
        }
        // 1. Merge identical `(k, xh, yh, c)` across `o in 0..4` into a single `o_mask: u8` entry.
        let mut sorted: Vec<(u8, u32, u32, u64, u64, u8)> = diags
            .iter()
            .map(|d| (d.k, d.xh, d.yh, d.c.c0, d.c.c1, d.o))
            .collect();
        sorted.sort_unstable();
        let mut merged: Vec<(u8, u8, F128, u32, u32)> = Vec::with_capacity(sorted.len());
        let mut i = 0;
        while i < sorted.len() {
            let (k, xh, yh, c0, c1, _) = sorted[i];
            let mut o_mask = 0u8;
            while i < sorted.len()
                && sorted[i].0 == k
                && sorted[i].1 == xh
                && sorted[i].2 == yh
                && sorted[i].3 == c0
                && sorted[i].4 == c1
            {
                o_mask ^= 1u8 << sorted[i].5;
                i += 1;
            }
            if o_mask != 0 {
                merged.push((k, o_mask, F128::new(c0, c1), xh, yh));
            }
        }
        let mut max_k = 0u8;
        let mut used_k_mask = 0u32;
        for &(k, _, _, xh, yh) in &merged {
            max_k = max_k.max(k);
            used_k_mask |= 1u32 << k;
            let ku = k as usize;
            if ku < x_split {
                uniq_xh[ku].push(xh);
            }
            if ku < y_split {
                uniq_yh[ku].push(yh);
            }
        }
        for k in 0..=X_VARS {
            uniq_xh[k].sort_unstable();
            uniq_xh[k].dedup();
            uniq_yh[k].sort_unstable();
            uniq_yh[k].dedup();
        }
        // 2. Map `xh`/`yh` to compact index ids and group by `(k, o_mask, c)` -> `by_x`.
        let mut keyed: Vec<(u8, u8, u64, u64, u32, u32)> = merged
            .into_iter()
            .map(|(k, o_mask, c, xh, yh)| {
                let ku = k as usize;
                let xi = if ku < x_split {
                    uniq_xh[ku].binary_search(&xh).expect("xh in uniq_xh") as u32
                } else {
                    xh
                };
                let yi = if ku < y_split {
                    uniq_yh[ku].binary_search(&yh).expect("yh in uniq_yh") as u32
                } else {
                    yh
                };
                (k, o_mask, c.c0, c.c1, xi, yi)
            })
            .collect();
        keyed.sort_unstable();
        let mut groups = Vec::new();
        let mut idx = 0;
        while idx < keyed.len() {
            let (k, o_mask, c0, c1, _, _) = keyed[idx];
            let mut by_x = Vec::new();
            let mut y_ids = Vec::new();
            while idx < keyed.len()
                && keyed[idx].0 == k
                && keyed[idx].1 == o_mask
                && keyed[idx].2 == c0
                && keyed[idx].3 == c1
            {
                let xi = keyed[idx].4;
                let y_start = y_ids.len() as u32;
                while idx < keyed.len()
                    && keyed[idx].0 == k
                    && keyed[idx].1 == o_mask
                    && keyed[idx].2 == c0
                    && keyed[idx].3 == c1
                    && keyed[idx].4 == xi
                {
                    y_ids.push(keyed[idx].5);
                    idx += 1;
                }
                by_x.push((xi, y_start, y_ids.len() as u32 - y_start));
            }
            groups.push(SufDiagGroup { k, o_mask, c: F128::new(c0, c1), by_x, y_ids });
        }
        Self { max_k, used_k_mask, uniq_xh, uniq_yh, groups }
    }
}

#[derive(Clone)]
struct LoPat {
    ones: Vec<u16>,
    ys: Vec<u16>,
    others: Vec<(F128, Vec<u16>)>,
}

#[derive(Clone)]
struct MidPat {
    /// Grouped by `lo_id`: `(lo_id, start_in_mids, len)` so identical `lo_id` entries XOR-sum `w_mid` once.
    groups: Vec<(u32, u32, u32)>,
    mids: Vec<u16>,
    /// High placements `(o, x_hi, y_hi)` sorted by `(o, x_hi, y_hi)`.
    highs: Vec<PhiHigh>,
}

/// Idea 070 Part A1 + Idea 083 Part A: diag-stripped 2-level structural `Φ_Q` evaluation plan.
#[derive(Clone)]
pub struct PhiPlan2L {
    bx0: u8,
    bx1: u8,
    by0: u8,
    by1: u8,
    active_lo: Vec<u16>,
    active_mid: Vec<u16>,
    diags: Vec<DiagBlock>,
    suf_diags: SufTDiags,
    lo_pats: Vec<LoPat>,
    lo_chunks: Vec<usize>,
    mid_pats: Vec<MidPat>,
    mid_chunks: Vec<usize>,
}

impl PhiPlan2L {
    fn build_chunks(costs: &[usize], max_chunks: usize) -> Vec<usize> {
        let len = costs.len();
        if len == 0 {
            return vec![0];
        }
        let total: usize = costs.iter().sum();
        let target = max_chunks.min(len);
        let mut chunks = Vec::with_capacity(target + 1);
        chunks.push(0);
        let mut acc = 0usize;
        for (idx, &cost) in costs.iter().enumerate() {
            acc += cost;
            let want = (chunks.len() * total) / target;
            if acc >= want && chunks.len() < target && idx + 1 < len {
                chunks.push(idx + 1);
            }
        }
        chunks.push(len);
        chunks
    }

    fn new(ents: &[Ent], mode: u8) -> Self {
        let (bx0, bx1, by0, by1): (u8, u8, u8, u8) = match (mode, pack19_phiq_enabled()) {
            (6, _) => (6, 5, 6, 5),     // (6, 5, 9) x (6, 5, 10)
            (_, true) => (7, 5, 7, 6),  // Idea 083A Plan 2: (7, 5, 8) x (7, 6, 8)
            (_, false) => (7, 4, 7, 5), // Legacy (7, 4, 9) x (7, 5, 9)
        };
        Self::new_split(ents, bx0, bx1, by0, by1, false)
    }

    fn new_split(ents: &[Ent], bx0: u8, bx1: u8, by0: u8, by1: u8, skip_o2: bool) -> Self {
        const { assert!(X_VARS == 20 && Y_VARS == 21) };
        assert!((bx0 as usize) + (by0 as usize) <= 16);
        assert!((bx1 as usize) + (by1 as usize) <= 16);
        assert!(X_VARS - (bx0 as usize + bx1 as usize) <= 12);
        assert!(Y_VARS - (by0 as usize + by1 as usize) <= 12);

        // 1. Defensively deduplicate entries by `(o, x, y)` via XOR and drop zero coefficients
        //    (when `skip_o2` is set, exclude `o == 2` upfront).
        let mut dedup: Vec<Ent> = if skip_o2 {
            ents.iter().copied().filter(|e| e.o != 2).collect()
        } else {
            ents.to_vec()
        };
        dedup.sort_unstable_by_key(|e| (e.o, e.x, e.y));
        let mut clean: Vec<Ent> = Vec::with_capacity(dedup.len());
        for e in dedup {
            match clean.last_mut() {
                Some(l) if (l.o, l.x, l.y) == (e.o, e.x, e.y) => l.c += e.c,
                _ => clean.push(e),
            }
        }
        clean.retain(|e| !e.c.is_zero());

        // 2. Characteristic-2 aligned dyadic diagonal bit-strip (`k >= 6`, `((y - x) & 63) == 0`).
        let mut ord: Vec<u32> = (0..clean.len() as u32).collect();
        ord.sort_unstable_by_key(|&idx| {
            let e = &clean[idx as usize];
            (e.o, e.c.c0, e.c.c1, (e.y as i64) - (e.x as i64), e.x)
        });
        let mut stripped = vec![false; clean.len()];
        let mut diags: Vec<DiagBlock> = Vec::new();
        let mut i = 0usize;
        while i < ord.len() {
            let e0 = clean[ord[i] as usize];
            let diff = (e0.y as i64) - (e0.x as i64);
            let mut j = i + 1;
            while j < ord.len() {
                let ej = clean[ord[j] as usize];
                if ej.o != e0.o || ej.c != e0.c || (ej.y as i64) - (ej.x as i64) != diff || ej.x != e0.x + (j - i) as u32 {
                    break;
                }
                j += 1;
            }
            let run_len = j - i;
            if run_len >= 64 && ((diff as u64) & 63) == 0 {
                let lead = ((64 - (e0.x & 63)) & 63) as usize;
                let mut pos = i + lead;
                while pos + 64 <= j {
                    let cur = clean[ord[pos] as usize];
                    let rem = j - pos;
                    let tz = (cur.x | cur.y).trailing_zeros().min(X_VARS as u32) as usize;
                    let max_k = rem.ilog2() as usize;
                    let k = tz.min(max_k);
                    debug_assert!(k >= 6);
                    let len = 1usize << k;
                    diags.push(DiagBlock {
                        o: cur.o,
                        k: k as u8,
                        xh: cur.x >> k,
                        yh: cur.y >> k,
                        c: cur.c,
                    });
                    for &idx in &ord[pos..pos + len] {
                        stripped[idx as usize] = true;
                    }
                    pos += len;
                }
            }
            i = j;
        }

        // 3. Stage 1: partition remaining non-diagonal entries into `(o, x_hi, y_hi, mid_idx, lo_idx)` and intern low patterns.
        let x_lo_mask = (1u32 << bx0) - 1;
        let x_mid_mask = (1u32 << bx1) - 1;
        let y_lo_mask = (1u32 << by0) - 1;
        let y_mid_mask = (1u32 << by1) - 1;
        let x_hi_shift = bx0 + bx1;
        let y_hi_shift = by0 + by1;

        let mut flat: Vec<(u64, u16, F128)> = Vec::with_capacity(clean.len());
        let mut lo_used = vec![false; 1usize << (bx0 + by0)];
        let mut mid_used = vec![false; 1usize << (bx1 + by1)];
        for (idx, e) in clean.iter().enumerate() {
            if stripped[idx] {
                continue;
            }
            let x_lo = e.x & x_lo_mask;
            let y_lo = e.y & y_lo_mask;
            let x_mid = (e.x >> bx0) & x_mid_mask;
            let y_mid = (e.y >> by0) & y_mid_mask;
            let x_hi = e.x >> x_hi_shift;
            let y_hi = e.y >> y_hi_shift;
            let lo_idx = ((x_lo << by0) | y_lo) as u16;
            let mid_idx = ((x_mid << by1) | y_mid) as u16;
            // `o`: 2 bits, `x_hi`: <= 9 bits, `y_hi`: <= 10 bits, `mid_idx`: <= 10 bits.
            let tile_key = (u64::from(e.o) << 40)
                | (u64::from(x_hi) << 28)
                | (u64::from(y_hi) << 16)
                | u64::from(mid_idx);
            lo_used[lo_idx as usize] = true;
            mid_used[mid_idx as usize] = true;
            flat.push((tile_key, lo_idx, e.c));
        }
        flat.sort_unstable_by_key(|&(k, lo, _)| (k, lo));

        let active_lo: Vec<u16> = lo_used
            .iter()
            .enumerate()
            .filter_map(|(i, &u)| u.then_some(i as u16))
            .collect();
        let active_mid: Vec<u16> = mid_used
            .iter()
            .enumerate()
            .filter_map(|(i, &u)| u.then_some(i as u16))
            .collect();

        let mut lo_map: std::collections::HashMap<Vec<(u16, u64, u64)>, u32> = std::collections::HashMap::new();
        let mut lo_pats: Vec<LoPat> = Vec::new();
        // `(hi_key, mid_idx, lo_id)` in exact sorted `(o, x_hi, y_hi, mid_idx)` order.
        let mut mid_flat: Vec<(u64, u16, u32)> = Vec::new();
        let mut pat: Vec<(u16, u64, u64)> = Vec::new();
        let mut i = 0usize;
        while i < flat.len() {
            let key = flat[i].0;
            pat.clear();
            while i < flat.len() && flat[i].0 == key {
                let xy = flat[i].1;
                let mut c = F128::ZERO;
                while i < flat.len() && flat[i].0 == key && flat[i].1 == xy {
                    c += flat[i].2;
                    i += 1;
                }
                if !c.is_zero() {
                    pat.push((xy, c.c0, c.c1));
                }
            }
            if pat.is_empty() {
                continue;
            }
            let lo_id = if let Some(&id) = lo_map.get(&pat) {
                id
            } else {
                let mut ones = Vec::new();
                let mut ys = Vec::new();
                let mut other_raw: Vec<(u64, u64, u16)> = Vec::new();
                for &(xy, c0, c1) in &pat {
                    let c = F128::new(c0, c1);
                    if c == F128::ONE {
                        ones.push(xy);
                    } else if c == F128::Y {
                        ys.push(xy);
                    } else {
                        other_raw.push((c0, c1, xy));
                    }
                }
                other_raw.sort_unstable();
                let mut others: Vec<(F128, Vec<u16>)> = Vec::new();
                let mut j = 0usize;
                while j < other_raw.len() {
                    let (c0, c1, _) = other_raw[j];
                    let mut xys = Vec::new();
                    while j < other_raw.len() && other_raw[j].0 == c0 && other_raw[j].1 == c1 {
                        xys.push(other_raw[j].2);
                        j += 1;
                    }
                    others.push((F128::new(c0, c1), xys));
                }
                let id = lo_pats.len() as u32;
                lo_map.insert(pat.clone(), id);
                lo_pats.push(LoPat { ones, ys, others });
                id
            };
            mid_flat.push((key >> 16, (key & 0xffff) as u16, lo_id));
        }

        // 4. Stage 2: intern mid patterns over `(o, x_hi, y_hi)` and attach fused high placements.
        let mut mid_map: std::collections::HashMap<Vec<(u16, u32)>, u32> = std::collections::HashMap::new();
        let mut mid_pats: Vec<MidPat> = Vec::new();
        let mut mpat: Vec<(u16, u32)> = Vec::new();
        let mut i = 0usize;
        while i < mid_flat.len() {
            let hi_key = mid_flat[i].0;
            mpat.clear();
            while i < mid_flat.len() && mid_flat[i].0 == hi_key {
                mpat.push((mid_flat[i].1, mid_flat[i].2));
                i += 1;
            }
            let mid_id = if let Some(&id) = mid_map.get(&mpat) {
                id
            } else {
                // Group by `lo_id` so multiple `mid_idx` sharing the same `lo_id` XOR-sum `w_mid` once.
                let mut by_lo: Vec<(u32, u16)> = mpat.iter().map(|&(m, l)| (l, m)).collect();
                by_lo.sort_unstable();
                let mut groups: Vec<(u32, u32, u32)> = Vec::new();
                let mut mids: Vec<u16> = Vec::with_capacity(by_lo.len());
                let mut j = 0usize;
                while j < by_lo.len() {
                    let lo_id = by_lo[j].0;
                    let start = mids.len() as u32;
                    while j < by_lo.len() && by_lo[j].0 == lo_id {
                        mids.push(by_lo[j].1);
                        j += 1;
                    }
                    groups.push((lo_id, start, mids.len() as u32 - start));
                }
                let id = mid_pats.len() as u32;
                mid_map.insert(mpat.clone(), id);
                mid_pats.push(MidPat { groups, mids, highs: Vec::new() });
                id
            };
            let o = (hi_key >> 24) as u8;
            let x_hi = ((hi_key >> 12) & 0xfff) as u16;
            let y_hi = (hi_key & 0xfff) as u16;
            mid_pats[mid_id as usize].highs.push(PhiHigh { x: x_hi, y: y_hi, o });
        }
        for mp in &mut mid_pats {
            mp.highs.sort_unstable_by_key(|h| (h.o, h.x, h.y));
        }

        let lo_costs: Vec<usize> = lo_pats
            .iter()
            .map(|p| p.ones.len() + p.ys.len() + p.others.iter().map(|(_, v)| v.len() + 3).sum::<usize>() + 2)
            .collect();
        let mid_costs: Vec<usize> = mid_pats
            .iter()
            .map(|m| m.mids.len() + 2 * m.groups.len() + 2 * m.highs.len() + 4)
            .collect();
        let lo_chunks = Self::build_chunks(&lo_costs, 16);
        let mid_chunks = Self::build_chunks(&mid_costs, 16);
        let suf_diags = SufTDiags::build(&diags, (bx0 + bx1) as usize, (by0 + by1) as usize);

        Self {
            bx0,
            bx1,
            by0,
            by1,
            active_lo,
            active_mid,
            diags,
            suf_diags,
            lo_pats,
            lo_chunks,
            mid_pats,
            mid_chunks,
        }
    }

    /// Evaluate `[M̃_0(x, y), M̃_1(x, y), M̃_2(x, y), M̃_3(x, y)]` at a single `(x, y)` point
    /// (0-CLMUL `mul_by_y`, unreduced accumulation across `others`, `groups`, and `highs`).
    /// When built with `skip_o2 = true`, slot 2 is `F128::ZERO`.
    fn eval_per_o(&self, x: &[F128], y: &[F128]) -> [F128; 4] {
        use primitives::field::F128Unreduced;
        assert_eq!((x.len(), y.len()), (X_VARS, Y_VARS));
        let (bx0, bx1, by0, by1) = (self.bx0 as usize, self.bx1 as usize, self.by0 as usize, self.by1 as usize);
        let ex_lo = eq_table(&x[..bx0]);
        let ex_mid = eq_table(&x[bx0..bx0 + bx1]);
        let ex_hi = eq_table(&x[bx0 + bx1..]);
        let ey_lo = eq_table(&y[..by0]);
        let ey_mid = eq_table(&y[by0..by0 + by1]);
        let ey_hi = eq_table(&y[by0 + by1..]);

        // Sparse-populated direct-indexed `w_lo` (64 KiB for NO-o2, 256 KiB for mode 7) and `w_mid` (8 KiB).
        let y_lo_mask = (1usize << by0) - 1;
        let y_mid_mask = (1usize << by1) - 1;
        let mut w_lo = vec![F128::ZERO; 1usize << (bx0 + by0)];
        for &xy in &self.active_lo {
            let idx = xy as usize;
            w_lo[idx] = ex_lo[idx >> by0] * ey_lo[idx & y_lo_mask];
        }
        let mut w_mid = vec![F128::ZERO; 1usize << (bx1 + by1)];
        for &xy in &self.active_mid {
            let idx = xy as usize;
            w_mid[idx] = ex_mid[idx >> by1] * ey_mid[idx & y_mid_mask];
        }

        // Stage 1: evaluate all interned low patterns in parallel chunks.
        let n_lo = self.lo_pats.len();
        let n_lo_ch = self.lo_chunks.len().saturating_sub(1);
        let mut lo_vals: Vec<F128> = if n_lo == 0 {
            Vec::new()
        } else {
            // SAFETY: `F128` is plain and every index in `0..n_lo` is written by exactly one chunk.
            unsafe { primitives::uninit_vec(n_lo) }
        };
        if n_lo_ch > 0 {
            let lo_ptr = parallel::SendPtr(lo_vals.as_mut_ptr());
            parallel::for_each(n_lo_ch, |c| {
                let start = self.lo_chunks[c];
                let end = self.lo_chunks[c + 1];
                for i in start..end {
                    let pat = &self.lo_pats[i];
                    let mut inner = F128::ZERO;
                    for &xy in &pat.ones {
                        inner += unsafe { *w_lo.get_unchecked(xy as usize) };
                    }
                    if !pat.ys.is_empty() {
                        let mut sy = F128::ZERO;
                        for &xy in &pat.ys {
                            sy += unsafe { *w_lo.get_unchecked(xy as usize) };
                        }
                        inner += sy.mul_by_y();
                    }
                    if !pat.others.is_empty() {
                        let mut acc = F128Unreduced::ZERO;
                        for (coef, xys) in &pat.others {
                            let mut sc = F128::ZERO;
                            for &xy in xys {
                                sc += unsafe { *w_lo.get_unchecked(xy as usize) };
                            }
                            if coef.c1 == 0 {
                                acc ^= sc.mul_base_unreduced(F64(coef.c0));
                            } else if coef.c0 == 0 {
                                acc ^= sc.mul_by_y().mul_base_unreduced(F64(coef.c1));
                            } else {
                                acc ^= coef.mul_unreduced(sc);
                            }
                        }
                        inner += acc.reduce();
                    }
                    unsafe { *lo_ptr.add(i) = inner };
                }
            });
        }

        // Stage 2 + 3 fused: evaluate mid patterns and fold straight into per-`o` accumulators.
        let n_mid_ch = self.mid_chunks.len().saturating_sub(1);
        let mut per_o = [F128::ZERO; 4];
        if n_mid_ch > 0 {
            let parts = parallel::map_collect(n_mid_ch, |c| {
                let start = self.mid_chunks[c];
                let end = self.mid_chunks[c + 1];
                let mut acc_o = [F128Unreduced::ZERO; 4];
                for mp in &self.mid_pats[start..end] {
                    let mut mv_u = F128Unreduced::ZERO;
                    for &(lo_id, m_start, m_len) in &mp.groups {
                        let mut w_sum = F128::ZERO;
                        for &m_idx in &mp.mids[m_start as usize..(m_start + m_len) as usize] {
                            w_sum += unsafe { *w_mid.get_unchecked(m_idx as usize) };
                        }
                        mv_u ^= w_sum.mul_unreduced(unsafe { *lo_vals.get_unchecked(lo_id as usize) });
                    }
                    let mv = mv_u.reduce();
                    let highs = &mp.highs;
                    let mut i = 0;
                    while i < highs.len() {
                        let o = highs[i].o as usize;
                        let mut hs_u = F128Unreduced::ZERO;
                        while i < highs.len() && highs[i].o as usize == o {
                            let xh = highs[i].x as usize;
                            let mut ys = F128::ZERO;
                            while i < highs.len() && highs[i].o as usize == o && highs[i].x as usize == xh {
                                ys += unsafe { *ey_hi.get_unchecked(highs[i].y as usize) };
                                i += 1;
                            }
                            hs_u ^= unsafe { *ex_hi.get_unchecked(xh) }.mul_unreduced(ys);
                        }
                        acc_o[o] ^= mv.mul_unreduced(hs_u.reduce());
                    }
                }
                [acc_o[0].reduce(), acc_o[1].reduce(), acc_o[2].reduce(), acc_o[3].reduce()]
            });
            for p in parts {
                for o in 0..4 {
                    per_o[o] += p[o];
                }
            }
        }

        // Add stripped dyadic diagonal blocks (`SufTDiags` reusing `ex_hi`/`ey_hi` when `LVM6_PACK19_PHIQ=1`).
        if !self.diags.is_empty() {
            if pack19_phiq_enabled() {
                let x_split = bx0 + bx1;
                let y_split = by0 + by1;
                let sd = &self.suf_diags;
                let max_k = sd.max_k as usize;
                let used_mask = sd.used_k_mask;
                let mut d_pref = [F128::ONE; X_VARS + 1];
                for b in 0..max_k {
                    d_pref[b + 1] = d_pref[b] * (F128::ONE + x[b] + y[b]);
                }
                let mut x_vals: [Vec<F128>; X_VARS + 1] = std::array::from_fn(|_| Vec::new());
                let mut y_vals: [Vec<F128>; X_VARS + 1] = std::array::from_fn(|_| Vec::new());
                for k in 6..=max_k {
                    if (used_mask >> k) & 1 == 0 {
                        continue;
                    }
                    if k < x_split {
                        let sh = x_split - k;
                        let mask = (1usize << sh) - 1;
                        let x_tab = eq_table(&x[k..x_split]);
                        x_vals[k] = sd.uniq_xh[k]
                            .iter()
                            .map(|&xh| {
                                let xh = xh as usize;
                                x_tab[xh & mask] * ex_hi[xh >> sh]
                            })
                            .collect();
                    } else if k > x_split {
                        x_vals[k] = eq_table(&x[k..X_VARS]);
                    }
                    if k < y_split {
                        let sh = y_split - k;
                        let mask = (1usize << sh) - 1;
                        let y_tab = eq_table(&y[k..y_split]);
                        y_vals[k] = sd.uniq_yh[k]
                            .iter()
                            .map(|&yh| {
                                let yh = yh as usize;
                                y_tab[yh & mask] * ey_hi[yh >> sh]
                            })
                            .collect();
                    } else if k > y_split {
                        y_vals[k] = eq_table(&y[k..Y_VARS]);
                    }
                }
                for grp in &sd.groups {
                    let k = grp.k as usize;
                    let xs: &[F128] = if k == x_split { &ex_hi } else { &x_vals[k] };
                    let ys: &[F128] = if k == y_split { &ey_hi } else { &y_vals[k] };
                    let mut sum_u = F128Unreduced::ZERO;
                    for &(xi, y_start, y_len) in &grp.by_x {
                        let mut y_acc = F128::ZERO;
                        for &yi in &grp.y_ids[y_start as usize..(y_start + y_len) as usize] {
                            y_acc += unsafe { *ys.get_unchecked(yi as usize) };
                        }
                        sum_u ^= unsafe { *xs.get_unchecked(xi as usize) }.mul_unreduced(y_acc);
                    }
                    let term = sum_u.reduce() * d_pref[k];
                    let val = if grp.c == F128::ONE {
                        term
                    } else if grp.c == F128::Y {
                        term.mul_by_y()
                    } else if grp.c.c1 == 0 {
                        term.mul_base(F64(grp.c.c0))
                    } else {
                        grp.c * term
                    };
                    for o in 0..4 {
                        if (grp.o_mask >> o) & 1 != 0 {
                            per_o[o] += val;
                        }
                    }
                }
            } else {
                let mut d_pref = [F128::ONE; X_VARS + 1];
                for b in 0..X_VARS {
                    d_pref[b + 1] = d_pref[b] * (F128::ONE + x[b] + y[b]);
                }
                for db in &self.diags {
                    let k = db.k as usize;
                    let ex = eq_bits(&x[k..X_VARS], db.xh as usize);
                    let ey = eq_bits(&y[k..Y_VARS], db.yh as usize);
                    let term = d_pref[k] * ex * ey;
                    per_o[db.o as usize] += if db.c == F128::ONE {
                        term
                    } else if db.c == F128::Y {
                        term.mul_by_y()
                    } else if db.c.c1 == 0 {
                        term.mul_base(F64(db.c.c0))
                    } else {
                        db.c * term
                    };
                }
            }
        }

        per_o
    }
}

/// `line-top`: [`Circuit::phi_top`]'s sums.
#[derive(Clone, Debug)]
pub struct PhiTop {
    /// `Σ c` over the entries.
    pub c: F128,
    /// Per coordinate `i` of `Φ_Q`'s point, `Σ c` over the entries whose bit `i` is 1.
    pub bits: Vec<F128>,
}

impl PhiTop {
    fn new(ents: &[Ent]) -> Self {
        const CH: usize = 1 << 14;
        let parts = parallel::map_collect(ents.len().div_ceil(CH), |k| {
            let mut sum = (F128::ZERO, vec![F128::ZERO; PHI_VARS]);
            for e in &ents[k * CH..((k + 1) * CH).min(ents.len())] {
                sum.0 += e.c;
                let word = u64::from(e.o) | u64::from(e.x) << SEL_BITS | u64::from(e.y) << (SEL_BITS + X_VARS);
                for (i, b) in sum.1.iter_mut().enumerate() {
                    if word >> i & 1 == 1 {
                        *b += e.c;
                    }
                }
            }
            sum
        });
        let (c, bits) = parts.into_iter().fold((F128::ZERO, vec![F128::ZERO; PHI_VARS]), |(c, mut bits), (pc, pb)| {
            bits.iter_mut().zip(pb).for_each(|(a, b)| *a += b);
            (c + pc, bits)
        });
        Self { c, bits }
    }
}

/// `top3` (dev verifiers): `Q`'s constants for `Φ_Q∘ℓ`'s three leading coefficients, `M2_ij = Σ c·bit_i·bit_j`
/// (`i < j`) beside [`PhiTop`]'s `Σ c` and `Σ c·bit_i` (Lean `Lvm6PhiTop3`).
pub struct PhiTop3 {
    pub c: F128,
    pub bits: Vec<F128>,
    pub pairs: Vec<Vec<F128>>,
}

impl PhiTop3 {
    pub fn new(ents: &[Ent]) -> Self {
        let n = PHI_VARS;
        let (mut c, mut bits, mut pairs) = (F128::ZERO, vec![F128::ZERO; n], vec![vec![F128::ZERO; n]; n]);
        for e in ents {
            let w = u64::from(e.o) | u64::from(e.x) << SEL_BITS | u64::from(e.y) << (SEL_BITS + X_VARS);
            c += e.c;
            let on: Vec<usize> = (0..n).filter(|&i| w >> i & 1 == 1).collect();
            for (k, &i) in on.iter().enumerate() {
                bits[i] += e.c;
                for &j in &on[k + 1..] {
                    pairs[i][j] += e.c;
                }
            }
        }
        Self { c, bits, pairs }
    }

    /// `[h_(n−2), h_(n−1), h_n]` of `Φ_Q(a + t·(a + b))`.
    pub fn top3(&self, a: &[F128], b: &[F128]) -> [F128; 3] {
        let n = a.len();
        let d: Vec<F128> = a.iter().zip(b).map(|(&x, &y)| x + y).collect();
        let u: Vec<F128> = a.iter().map(|&x| F128::ONE + x).collect();
        let (mut pre, mut suf) = (vec![F128::ONE; n + 1], vec![F128::ONE; n + 1]);
        for i in 0..n {
            pre[i + 1] = pre[i] * d[i];
        }
        for i in (0..n).rev() {
            suf[i] = suf[i + 1] * d[i];
        }
        let (m0, m1) = (self.c, &self.bits);
        let mut h1 = F128::ZERO;
        let mut h2 = F128::ZERO;
        for i in 0..n {
            h1 += pre[i] * suf[i + 1] * (m0 * u[i] + m1[i]);
            let mut mid = F128::ONE;
            for j in i + 1..n {
                h2 += pre[i] * mid * suf[j + 1] * (m0 * u[i] * u[j] + u[i] * m1[j] + u[j] * m1[i] + self.pairs[i][j]);
                mid *= d[j];
            }
        }
        [h2, h1, m0 * pre[n]]
    }
}

struct PhiTabs {
    o: Vec<F128>,
    xl: Vec<F128>,
    xh: Vec<F128>,
    yl: Vec<F128>,
    yh: Vec<F128>,
}

// ---------------------------------------------------------------------------------------- the circuit in use

/// A run of PoW bit words (LAY's `POWBITS`, EXPORT.md): word `bw + i` is bit `i` of `STREAM` word `w` (the child's
/// PoW lane), `i < nb = 64 − g`. Free words of `T`, not in `OUT`: the witness writes them from `C_rec` first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PowBits {
    pub w: usize,
    pub bw: usize,
    pub nb: usize,
}

/// A `POWBITS n` section (`w bw nb` lines) in `text` (a blob, or a sidecar `POWBITS n … END`), if any.
pub fn parse_powbits(text: &str) -> Option<Vec<PowBits>> {
    let body = uncommented(checked_body(text));
    let mut t = body.split_ascii_whitespace().skip_while(|w| *w != "POWBITS");
    t.next()?;
    let mut word = || t.next().expect("Q6 blob: POWBITS truncated");
    let n: usize = num(word());
    Some((0..n).map(|_| PowBits { w: num(word()), bw: num(word()), nb: num(word()) }).collect())
}

/// A BITS aux row (F2, R7's `BITS` section): word `dst[i]` (if any) is bit `i` of word `y` (any word, an `OUT` word
/// included: the witness writes the bits once `y` is known, in the rows' dependency order). The `dst` are free
/// `com` words, not in `OUT`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuxBits {
    pub y: u32,
    pub dst: Vec<Option<u32>>,
}

/// A `BITS n` section (`y nb d_0 … d_{nb−1}` lines, `-` for an unused bit) in `text`, if any.
pub fn parse_bits(text: &str) -> Option<Vec<AuxBits>> {
    let body = uncommented(checked_body(text));
    let mut t = body.split_ascii_whitespace().skip_while(|w| *w != "BITS");
    t.next()?;
    let mut word = || t.next().expect("Q6 blob: BITS truncated");
    let n: usize = num(word());
    Some(
        (0..n)
            .map(|_| {
                let y = num(word());
                let nb: usize = num(word());
                assert!(nb <= 64, "Q6 blob: BITS row of {nb} bits");
                AuxBits { y, dst: (0..nb).map(|_| Some(word()).filter(|w| *w != "-").map(num)).collect() }
            })
            .collect(),
    )
}

/// A `BOUT` line (NODE3's F2 export, Lean `LvmBits.BOut.word`): word `d` := `f_{k,a}` of word `y` (as `u64`):
/// `k = 0` `v << a`, `k = 1` `v >> a`, `k = 2` bit `a` of `v`, `k = 3` with `a = z + 64·m + 4096·dst`: the `m` bits of
/// `v` from bit `z`, placed at bit `dst` (all truncated to 64 bits).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BOut {
    pub y: u32,
    pub k: u8,
    pub a: u32,
    pub d: u32,
}

impl BOut {
    pub fn apply(&self, v: u64) -> u64 {
        let sh = |x: u64, n: u32| if n >= 64 { 0 } else { x << n };
        let sr = |x: u64, n: u32| if n >= 64 { 0 } else { x >> n };
        match self.k {
            0 => sh(v, self.a),
            1 => sr(v, self.a),
            2 => sr(v, self.a) & 1,
            3 => {
                let (z, m, dst) = (self.a % 64, (self.a / 64) % 64, self.a / 4096);
                let mask = if m >= 64 { u64::MAX } else { (1u64 << m) - 1 };
                sh(sr(v, z) & mask, dst)
            }
            k => panic!("BOUT kind {k}"),
        }
    }
}

/// A `BOUT m` section (`y k a d` lines) in `text`, if any.
pub fn parse_bout(text: &str) -> Option<Vec<BOut>> {
    let body = uncommented(checked_body(text));
    let mut t = body.split_ascii_whitespace().skip_while(|w| *w != "BOUT");
    t.next()?;
    let mut word = || t.next().expect("Q6 blob: BOUT truncated");
    let n: usize = num(word());
    Some((0..n).map(|_| BOut { y: num(word()), k: num(word()), a: num(word()), d: num(word()) }).collect())
}

/// The WOTS checksum's digit bits (`C = Σ_{i<128} (3 − d_i)`, 10 bits).
pub const CSUM_BITS: usize = 10;
/// The message chains whose digits the checksum sums.
pub const CSUM_CHAINS: usize = 128;

/// A `CSUM` line (NODE3's export, Q_sig's checksum class row `sCs`): `bw c_0 … c_9 bd_0 … bd_255`. With `d_i =
/// z[bd_2i] + 2·z[bd_2i+1]` and the integer `C = Σ_{i<128} (3 − d_i)`: word `bw + k` is bit `k` of `C` (`k < 64`), word
/// `c_k` is bit `k` of `C` (`k < 10`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Csum {
    pub bw: u32,
    pub c: Vec<u32>,
    pub bd: Vec<u32>,
}

impl Csum {
    /// `C` of the digit bit words' values.
    pub fn value(&self, z: &[F64]) -> u64 {
        (0..CSUM_CHAINS).map(|i| 3 - (z[self.bd[2 * i] as usize].0 & 1) - 2 * (z[self.bd[2 * i + 1] as usize].0 & 1)).sum()
    }

    /// The words it defines.
    pub fn outputs(&self) -> impl Iterator<Item = u32> + '_ {
        (self.bw..self.bw + 64).chain(self.c.iter().copied())
    }
}

/// A `CSUM n` section, if any.
pub fn parse_csum(text: &str) -> Option<Vec<Csum>> {
    let body = uncommented(checked_body(text));
    let mut t = body.split_ascii_whitespace().skip_while(|w| *w != "CSUM");
    t.next()?;
    let mut word = || t.next().expect("Q6 blob: CSUM truncated");
    let n: usize = num(word());
    Some(
        (0..n)
            .map(|_| Csum {
                bw: num(word()),
                c: (0..CSUM_BITS).map(|_| num(word())).collect(),
                bd: (0..2 * CSUM_CHAINS).map(|_| num(word())).collect(),
            })
            .collect(),
    )
}

/// An `XSRC n` section (`i l y`: the sponge message cell `X(i, l)` is word `y`), if any.
pub fn parse_xsrc(text: &str) -> Option<Vec<(usize, usize, u32)>> {
    let body = uncommented(checked_body(text));
    let mut t = body.split_ascii_whitespace().skip_while(|w| *w != "XSRC");
    t.next()?;
    let mut word = || t.next().expect("Q6 blob: XSRC truncated");
    let n: usize = num(word());
    Some((0..n).map(|_| (num(word()), num(word()), num(word()))).collect())
}

static CSUM: OnceLock<Vec<Csum>> = OnceLock::new();
static XSRC: OnceLock<Vec<(usize, usize, u32)>> = OnceLock::new();

/// The `CSUM` lines of `c` if it is the circuit in use, else none.
pub fn csum_of(c: &Circuit) -> &'static [Csum] {
    match CIRCUIT.get() {
        Some((cc, ..)) if std::ptr::eq(cc, c) => CSUM.get().map_or(&[], |v| v.as_slice()),
        _ => &[],
    }
}

/// The `XSRC` lines of `c` if it is the circuit in use, else none.
pub fn xsrc_of(c: &Circuit) -> &'static [(usize, usize, u32)] {
    match CIRCUIT.get() {
        Some((cc, ..)) if std::ptr::eq(cc, c) => XSRC.get().map_or(&[], |v| v.as_slice()),
        _ => &[],
    }
}

/// [`check_bits`] with `BOUT` lines too.
pub fn check_aux(c: &Circuit, pow: &[PowBits], bits: &[AuxBits], bout: &[BOut]) -> std::collections::HashSet<u32> {
    let mut taken = check_bits(c, pow, bits);
    for (k, b) in bout.iter().enumerate() {
        assert!(b.k <= 3 && (b.y as usize) < 1 << Y_VARS && b.y != b.d, "BOUT line {k}: {b:?}");
        // `LvmBits.BOut.Valid`: shifts and bits below 64; a field of `1 ≤ m` bits inside the word at both ends
        let (z, m, dst) = (b.a % 64, (b.a / 64) % 64, b.a / 4096);
        assert!(if b.k < 3 { b.a < 64 } else { m >= 1 && z + m <= 64 && dst + m <= 64 }, "BOUT line {k}: invalid {b:?}");
        assert!(matches!(c.src_of(b.d as usize), Some((Src::Com, _))), "BOUT line {k}: word {} not a com word", b.d);
        assert!(taken.insert(b.d), "BOUT line {k}: word {} defined twice", b.d);
    }
    taken
}

/// The aux-row words of `c` (`BITS`) checked against it: every destination a `com` word, defined once, not by
/// `OUT`, not a PoW bit word. Returns every defined word.
pub fn check_bits(c: &Circuit, pow: &[PowBits], bits: &[AuxBits]) -> std::collections::HashSet<u32> {
    let mut taken: std::collections::HashSet<u32> = c.outs.iter().map(|&(_, y)| y).collect();
    for p in pow {
        taken.extend((p.bw..p.bw + p.nb).map(|w| w as u32));
    }
    for (k, b) in bits.iter().enumerate() {
        assert!((b.y as usize) < 1 << Y_VARS, "BITS row {k}: source word");
        for &d in b.dst.iter().flatten() {
            assert!(d != b.y, "BITS row {k}: word {d} is its own source");
            assert!(matches!(c.src_of(d as usize), Some((Src::Com, _))), "BITS row {k}: word {d} not a com word");
            assert!(taken.insert(d), "BITS row {k}: word {d} defined twice");
        }
    }
    taken
}

type InUse = (Circuit, Vec<PowBits>, Vec<AuxBits>, Vec<BOut>);

/// The circuit in use's caches ([`Circuit::phi_top`], [`Circuit::packed`], [`Circuit::phi_by_y`]; module statics so
/// that [`release_tables`] reaches them).
static TOP: OnceLock<(usize, usize, PhiTop)> = OnceLock::new();
static PK: OnceLock<(usize, usize, PackedEnts)> = OnceLock::new();
static BY: OnceLock<(usize, usize, PhiByY)> = OnceLock::new();
static PLAN: OnceLock<(usize, usize, PhiPlan)> = OnceLock::new();
static PLAN2L: OnceLock<(usize, usize, u8, PhiPlan2L)> = OnceLock::new();
static PLAN_NO_O2: OnceLock<(usize, usize, PhiPlan2L)> = OnceLock::new();

/// lvm6 `drop-q`: hand the buffers of `Q`'s big tables (its entries, their packed form, the entries by `y` of
/// `Φ_Q`'s evaluations and of the wiring weight, the witness plan's rows) to `give`, as `(address, bytes)`. Only
/// for a process that reads none of them again: a stream step after its last §6.4a (the prover returns their pages
/// to the kernel while its last `SIGN` is in flight, so its timed exit has less to tear down).
///
/// # Safety
/// Nothing may read the circuit in use's entries, its caches or its witness plan after this call.
pub unsafe fn release_tables(give: &dyn Fn(*mut u8, usize)) {
    fn g<T>(v: &[T], give: &dyn Fn(*mut u8, usize)) {
        if !v.is_empty() {
            give(v.as_ptr().cast_mut().cast(), std::mem::size_of_val(v));
        }
    }
    if let Some((c, ..)) = CIRCUIT.get() {
        g(&c.ents, give);
        g(&c.outs, give);
    }
    if let Some(Some(r)) = REL.get() {
        g(&r.c.ents, give);
        g(&r.c.outs, give);
    }
    if let Some((_, _, pk)) = PK.get() {
        g(&pk.w, give);
        g(&pk.coefs, give);
    }
    if let Some((_, _, by)) = BY.get() {
        g(&by.runs, give);
        g(&by.keys, give);
        g(&by.cs, give);
    }
    if let Some((_, _, _, pl2)) = PLAN2L.get() {
        g(&pl2.active_lo, give);
        g(&pl2.active_mid, give);
        g(&pl2.diags, give);
        g(&pl2.lo_pats, give);
        g(&pl2.mid_pats, give);
    }
    if let Some((_, _, pl_no)) = PLAN_NO_O2.get() {
        g(&pl_no.active_lo, give);
        g(&pl_no.active_mid, give);
        g(&pl_no.diags, give);
        g(&pl_no.lo_pats, give);
        g(&pl_no.mid_pats, give);
    }
    crate::prove::release_by_y(give);
    crate::witness::release_plan(give);
}

static CIRCUIT: OnceLock<InUse> = OnceLock::new();

static MINIBUS: OnceLock<Option<MbExport>> = OnceLock::new();

/// The `MINIBUS` section of the blob in use (`$LVM6_Q_BLOB`), if any (R7: r3mb's real tables; none for the stub or
/// an [`install`]ed circuit).
pub fn minibus() -> Option<&'static MbExport> {
    circuit();
    MINIBUS.get_or_init(|| None).as_ref()
}

/// Install the circuit (CD's, once it exists) before the first [`circuit`] call. Panics if one is already in use.
pub fn install(c: Circuit) {
    install_with(c, Vec::new());
}

/// [`install`] with the circuit's PoW bit words.
pub fn install_with(c: Circuit, pow: Vec<PowBits>) {
    install_full(c, pow, Vec::new(), Vec::new());
}

/// [`install_with`] with the circuit's BITS aux rows.
pub fn install_full(c: Circuit, pow: Vec<PowBits>, bits: Vec<AuxBits>, bout: Vec<BOut>) {
    c.check();
    let _ = check_aux(&c, &pow, &bits, &bout);
    assert!(CIRCUIT.set((c, pow, bits, bout)).is_ok(), "a circuit is already installed");
}

/// The text blob at `p` with its sections and sidecar, checked (dev builds; `qpack`'s input).
pub fn load_text(p: &std::ffi::OsStr) -> crate::qbin::Loaded {
    let text = std::fs::read_to_string(p).unwrap_or_else(|e| panic!("LVM6_Q_BLOB {p:?}: {e}"));
    if !text.contains("CHECKSUM") {
        eprintln!("r3typed: warning: LVM6_Q_BLOB {p:?} has no CHECKSUM line (accepted)");
    }
    let c = Circuit::from_blob(&text);
    // PoW bits: the blob's own section, else `$LVM6_Q_POW`, else `<blob stem>.pow` next to the blob
    let pow = parse_powbits(&text).or_else(|| {
        let side = std::env::var_os("LVM6_Q_POW").map(std::path::PathBuf::from).unwrap_or_else(|| std::path::Path::new(p).with_extension("pow"));
        let t = std::fs::read_to_string(&side).ok()?;
        eprintln!("r3typed: PoW bits from {}", side.display());
        Some(parse_powbits(&t).unwrap_or_else(|| panic!("{}: no POWBITS section", side.display())))
    });
    let l = crate::qbin::Loaded {
        c,
        pow: pow.unwrap_or_default(),
        bits: parse_bits(&text).unwrap_or_default(),
        bout: parse_bout(&text).unwrap_or_default(),
        csum: parse_csum(&text).unwrap_or_default(),
        xsrc: parse_xsrc(&text).unwrap_or_default(),
        minibus: parse_minibus(&text),
    };
    l.check();
    l
}

/// R8: the circuit in use comes from the embedded form in an `embedded-q` build (the setup's raw form, else the
/// embedded compact form; `$LVM6_Q_BLOB` is ignored), else from `$LVM6_Q_BLOB` (dev), else the synthetic stub.
fn load() -> InUse {
    let l = if crate::qbin::embedded().is_some() {
        if std::env::var_os("LVM6_Q_BLOB").is_some() {
            eprintln!("r3typed: warning: LVM6_Q_BLOB ignored: this build embeds its Q");
        }
        crate::qbin::load_embedded()
    } else if let Some(p) = std::env::var_os("LVM6_Q_BLOB") {
        load_text(&p)
    } else {
        let c = crate::stub::generate(crate::stub::SEED);
        crate::qbin::Loaded { c, pow: Vec::new(), bits: Vec::new(), bout: Vec::new(), csum: Vec::new(), xsrc: Vec::new(), minibus: None }
    };
    let crate::qbin::Loaded { c, pow, bits, bout, csum, xsrc, minibus } = l;
    let _ = MINIBUS.set(minibus);
    if !csum.is_empty() || !xsrc.is_empty() {
        eprintln!("r3typed: {} CSUM lines, {} XSRC cells", csum.len(), xsrc.len());
    }
    let _ = (CSUM.set(csum), XSRC.set(xsrc));
    eprintln!("r3typed: Q {} entries, {} OUT, {} PoW runs, {} BITS rows, {} BOUT lines", c.ents.len(), c.outs.len(), pow.len(), bits.len(), bout.len());
    (c, pow, bits, bout)
}

/// v4c: the witness circuit, the base `Q`: [`install`]ed, else the embedded form or `$LVM6_Q_BLOB`, else the
/// synthetic stub. The aux sections (PoW, `BITS`, `BOUT`, `CSUM`, `XSRC`, mini-bus) and the witness plan are its.
pub fn wcircuit() -> &'static Circuit {
    &CIRCUIT.get_or_init(load).0
}

/// v4c: the relation circuit (the base `Q` with the inline set's entries substituted and its rows deleted, `OUT`
/// less the inlined words), the inlined words (the base `OUT` words it does not define, sorted) and their `T` stack
/// indices.
struct Rel {
    c: Circuit,
    words: Vec<u32>,
    at: Vec<usize>,
}

static REL: OnceLock<Option<Rel>> = OnceLock::new();

/// The relation circuit: a build with an inline set reads `$RF_SETUP/lvm6-qrel.bin` (rebuilt by `prover setup` from the
/// embedded delta, `qbin::rel_from_setup`) and panics if it is missing or not this build's (fail closed); else
/// `$LVM6_Q_REL` (dev text blob), else none (no inline set: the base `Q` is the relation). Checked: the same regions as the base, its `OUT` a subset of the base's, no entry
/// on an inlined word.
fn load_rel() -> Option<Rel> {
    let t = std::time::Instant::now();
    let l = if let Some(b) = crate::qbin::rel_from_setup() {
        // fail closed: a build with an inline set proves only against its own relation Q (`prover setup`'s file)
        let b = b.unwrap_or_else(|e| panic!("the relation Q: {e}"));
        let (_, l) = crate::qbin::decode(&b).unwrap_or_else(|e| panic!("the relation Q: {e}"));
        l.check();
        l
    } else if let Some(p) = std::env::var_os("LVM6_Q_REL") {
        load_text(&p)
    } else {
        return None;
    };
    let base = wcircuit();
    let c = l.c;
    assert!(c.regs == base.regs, "relation Q: regions differ from the base Q");
    let kept: std::collections::HashSet<u32> = c.outs.iter().map(|o| o.1).collect();
    let in_base: std::collections::HashSet<u32> = base.outs.iter().map(|o| o.1).collect();
    assert!(kept.is_subset(&in_base), "relation Q: an OUT word the base does not define");
    let mut words: Vec<u32> = base.outs.iter().map(|o| o.1).filter(|y| !kept.contains(y)).collect();
    words.sort_unstable();
    let ws: std::collections::HashSet<u32> = words.iter().copied().collect();
    assert!(c.ents.iter().all(|e| !ws.contains(&e.y)), "relation Q: an entry on an inlined word");
    let at = words
        .iter()
        .map(|&y| {
            let r = base.regs_of(Src::Com).find(|r| (r.base..r.base + r.len()).contains(&(y as usize))).expect("an inlined word is a com word");
            r.stack_idx(y as usize - r.base)
        })
        .collect();
    eprintln!("r3typed: relation Q {} entries, {} OUT, {} inlined words ({:.3} s)", c.ents.len(), c.outs.len(), words.len(), t.elapsed().as_secs_f64());
    Some(Rel { c, words, at })
}

/// The circuit in use for the proof (`Φ_Q`, the wiring weight, the accumulator, the relation check): the relation
/// circuit if this build has an inline set, else [`wcircuit`].
pub fn circuit() -> &'static Circuit {
    match REL.get_or_init(load_rel) {
        Some(r) => &r.c,
        None => wcircuit(),
    }
}

/// v4c: the inlined words (empty without an inline set).
pub fn inlined_words() -> &'static [u32] {
    REL.get_or_init(load_rel).as_ref().map_or(&[], |r| r.words.as_slice())
}

/// v4c: after the base witness, zero the inlined words in `z` and in `T` (`stack = &full_stack[base..]`): the
/// relation reads none of them, and the prover commits zero there.
pub fn zero_inlined(z: &mut [F64], stack: &mut [F64], base: usize) {
    if let Some(r) = REL.get_or_init(load_rel) {
        for (&y, &i) in r.words.iter().zip(&r.at) {
            z[y as usize] = F64(0);
            stack[i - base] = F64(0);
        }
    }
}

/// The BITS aux rows of the circuit in use.
pub fn aux_bits() -> &'static [AuxBits] {
    &CIRCUIT.get_or_init(load).2
}

/// The PoW bit words of the circuit in use.
pub fn pow_bits() -> &'static [PowBits] {
    &CIRCUIT.get_or_init(load).1
}

/// The PoW bit words of `c` if it is the circuit in use (an installed or loaded one), else none.
pub fn pow_bits_of(c: &Circuit) -> &'static [PowBits] {
    match CIRCUIT.get() {
        Some((cc, pow, _, _)) if std::ptr::eq(cc, c) => pow,
        _ => &[],
    }
}

/// The BITS aux rows of `c` if it is the circuit in use, else none.
pub fn aux_bits_of(c: &Circuit) -> &'static [AuxBits] {
    match CIRCUIT.get() {
        Some((cc, _, bits, _)) if std::ptr::eq(cc, c) => bits,
        _ => &[],
    }
}

/// The `BOUT` lines of `c` if it is the circuit in use, else none.
pub fn bout_of(c: &Circuit) -> &'static [BOut] {
    match CIRCUIT.get() {
        Some((cc, _, _, bout)) if std::ptr::eq(cc, c) => bout,
        _ => &[],
    }
}

/// `Φ_Q(pt)` of the circuit in use (the driver's `HDR.accIn = (0^43, Φ_Q(0^43))` at `b = 0`, FORMAT6 §2.1).
pub fn phi_q(pt: &[F128]) -> F128 {
    circuit().phi_q(pt)
}

#[cfg(test)]
mod phi_2l_tests {
    use super::*;

    fn next_u64(s: &mut u64) -> u64 {
        *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = *s;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn ext(s: &mut u64) -> F128 {
        F128::new(next_u64(s), next_u64(s))
    }

    #[test]
    fn phi_2l_modes_6_and_7_match_tiles_and_direct_bit_exact() {
        let mut seed = 0x070A_1001u64;
        let mut ents: Vec<Ent> = Vec::new();

        // 1. Aligned dyadic diagonal blocks (k = 6, 7, 8, 9) with leading & trailing unaligned fringes,
        //    covering both unit (`c = 1`) and non-unit coefficients across multiple `o`.
        //    - k = 6 aligned block at (x=128, y=256) with 3 leading + 5 trailing unaligned fringe rows
        let c_base = F128::new(0x1234_5678_9abc_def0, 0);
        let c_imag = F128::new(0, 0xfedc_ba98_7654_3210);
        let c_full = ext(&mut seed);
        for i in 0..72u32 {
            ents.push(Ent { o: 0, x: 125 + i, y: 253 + i, c: F128::ONE });
        }
        //    - k = 8 aligned block at (x=1024, y=4096) on o = 1 with c = 1
        for i in 0..256u32 {
            ents.push(Ent { o: 1, x: 1024 + i, y: 4096 + i, c: F128::ONE });
        }
        //    - k = 7 + k = 6 greedy dyadic split (len = 192 starting at aligned 512, 16384) on o = 2 with c_full
        for i in 0..192u32 {
            ents.push(Ent { o: 2, x: 512 + i, y: 16384 + i, c: c_full });
        }
        //    - k = 9 aligned block at (x = 0, y = 1 << 20) (exercises y bit 20!) on o = 3 with c = 1
        for i in 0..512u32 {
            ents.push(Ent { o: 3, x: i, y: (1 << 20) + i, c: F128::ONE });
        }

        // 2. Non-aligned diagonal run (`(y - x) & 63 != 0`, len = 100 -> must NOT be stripped, stays in nondiag).
        for i in 0..100u32 {
            ents.push(Ent { o: 0, x: 2048 + i, y: 2051 + i, c: F128::ONE });
        }

        // 3. Repeated low templates across multiple `mid_idx` inside the same `MidPat` AND multiple `y_hi`
        //    sharing the same `x_hi` inside the same `(o, mid_id)`, mixing `c = 1`, `c = Y`, `c1 == 0`,
        //    `c0 == 0`, and general `F128`.
        let pattern_offsets = [
            (0u32, 0u32, F128::ONE),
            (3, 5, F128::ONE),
            (7, 11, F128::Y),
            (19, 23, c_base),
            (31, 41, c_imag),
            (63, 62, c_full),
            (95, 100, F128::ONE), // crosses 6-bit vs 7-bit low tile boundary!
        ];
        for &(xh, yh) in &[(1u32, 2u32), (1, 5), (1, 9), (3, 7), (400, 500)] {
            for &(xm, ym) in &[(0u32, 0u32), (0, 3), (2, 1), (5, 7)] {
                for &(xl, yl, coef) in &pattern_offsets {
                    let x = (xh << 11) | (xm << 7) | xl;
                    let y = (yh << 12) | (ym << 7) | yl;
                    if (x as usize) < (1 << X_VARS) && (y as usize) < (1 << Y_VARS) {
                        ents.push(Ent { o: ((xh + yh) & 3) as u8, x, y, c: coef });
                    }
                }
            }
        }

        // 4. Random scattered entries across the entire 20x21 domain.
        for _ in 0..500 {
            ents.push(Ent {
                o: (next_u64(&mut seed) & 3) as u8,
                x: (next_u64(&mut seed) & ((1 << X_VARS) - 1)) as u32,
                y: (next_u64(&mut seed) & ((1 << Y_VARS) - 1)) as u32,
                c: ext(&mut seed),
            });
        }

        // 5. Duplicate entry XOR cancellation (both exact cancel to 0 and merge to non-unit).
        ents.push(Ent { o: 1, x: 77_777, y: 123_456, c: c_full });
        ents.push(Ent { o: 1, x: 77_777, y: 123_456, c: c_full }); // cancels to 0!
        ents.push(Ent { o: 2, x: 88_888, y: 234_567, c: F128::ONE });
        ents.push(Ent { o: 2, x: 88_888, y: 234_567, c: c_base }); // merges to 1 ^ c_base

        // Test un-normalized circuit (exercises PhiPlan2L deduplication directly) AND normalized circuit!
        let circ_raw = Circuit { regs: Vec::new(), ents: ents.clone(), outs: Vec::new(), qlt: Vec::new() };
        let mut circ_norm = circ_raw.clone();
        circ_norm.normalize();

        // Confirm diagonal stripping actually fired in both modes 6 and 7.
        let p6 = PhiPlan2L::new(&circ_raw.ents, 6);
        let p7 = PhiPlan2L::new(&circ_raw.ents, 7);
        assert!(p6.diags.len() >= 5, "expected stripped dyadic blocks in mode 6, got {}", p6.diags.len());
        assert!(p7.diags.len() >= 5, "expected stripped dyadic blocks in mode 7, got {}", p7.diags.len());

        // Evaluate 40 random line points (`nv = 5` F128x8 vectors, matching real prover `n = 40`).
        let pts: Vec<Vec<F128>> = (0..40).map(|_| (0..PHI_VARS).map(|_| ext(&mut seed)).collect()).collect();

        let ref_direct: Vec<F128> = pts.iter().map(|p| circ_norm.phi_q_direct(p)).collect();
        let ref_tiles = circ_norm.phi_q_many_tiles(&pts);
        let got_many_6 = circ_raw.phi_q_many_2l(&pts, 6);
        let got_many_7 = circ_raw.phi_q_many_2l(&pts, 7);
        assert_eq!(ref_tiles, ref_direct, "1L tiles vs direct");
        assert_eq!(got_many_6, ref_direct, "2L mode 6 many vs direct");
        assert_eq!(got_many_7, ref_direct, "2L mode 7 many vs direct");

        // Also test single-point `phi_q_2l` across multiple points (including non-multiple-of-8 batch size 13).
        for (idx, pt) in pts.iter().take(5).enumerate() {
            assert_eq!(circ_norm.phi_q_legacy(pt), ref_direct[idx], "legacy single pt {idx}");
            assert_eq!(circ_raw.phi_q_2l(pt, 6), ref_direct[idx], "2L mode 6 single pt {idx}");
            assert_eq!(circ_raw.phi_q_2l(pt, 7), ref_direct[idx], "2L mode 7 single pt {idx}");
        }
        assert_eq!(circ_raw.phi_q_many_2l(&pts[..13], 6), ref_direct[..13]);
        assert_eq!(circ_raw.phi_q_many_2l(&pts[..13], 7), ref_direct[..13]);
    }

    #[test]
    fn phi_eval_no_o2_and_all_o_match_direct_per_o_and_mul_by_y() {
        let mut seed = 0x071A_2002u64;
        // 1. Verify 0-CLMUL scalar `F128::mul_by_y()` matches `x * F128::Y` across 1,000 random elements.
        for _ in 0..1000 {
            let x = ext(&mut seed);
            assert_eq!(x.mul_by_y(), x * F128::Y, "scalar mul_by_y mismatch");
        }

        // 2. Build a realistic circuit where all non-{1, Y} coefficients live in `o = 2`,
        //    plus a second circuit that also has non-{1, Y} in `o != 2` (for general coverage).
        let c_base = F128::new(0x1357_9bdf_2468_ace0, 0);
        let c_imag = F128::new(0, 0xfdb9_7531_eca8_6420);
        let c_full = ext(&mut seed);
        let mut ents: Vec<Ent> = Vec::new();
        // Aligned dyadic diagonals (PureBit o = 0,1,2 with c = 1, plus o = 3 with c = Y).
        for i in 0..128u32 {
            for o in 0..3u8 {
                ents.push(Ent { o, x: 256 + i, y: 1024 + i, c: F128::ONE });
            }
            ents.push(Ent { o: 3, x: 512 + i, y: 2048 + i, c: F128::Y });
        }
        // Non-unit coeffs strictly in o = 2 (matches real Q invariant -> NO-o2 has cm = 0).
        for i in 0..96u32 {
            ents.push(Ent { o: 2, x: 1000 + i, y: 5000 + i, c: c_base });
            ents.push(Ent { o: 2, x: 2000 + i, y: 6000 + i, c: c_imag });
            ents.push(Ent { o: 2, x: 3000 + i, y: 7000 + i, c: c_full });
        }
        // Random c = 1 / c = Y across o = 0, 1, 3, and general coeffs on o = 2.
        for _ in 0..400 {
            let o = (next_u64(&mut seed) & 3) as u8;
            let x = (next_u64(&mut seed) & ((1 << X_VARS) - 1)) as u32;
            let y = (next_u64(&mut seed) & ((1 << Y_VARS) - 1)) as u32;
            let c = if o == 2 {
                ext(&mut seed)
            } else if next_u64(&mut seed) & 1 == 0 {
                F128::ONE
            } else {
                F128::Y
            };
            ents.push(Ent { o, x, y, c });
        }
        // Duplicate XOR cancellation on o = 1 and o = 2.
        ents.push(Ent { o: 1, x: 4242, y: 9898, c: F128::Y });
        ents.push(Ent { o: 1, x: 4242, y: 9898, c: F128::Y });
        ents.push(Ent { o: 2, x: 4343, y: 9797, c: c_full });
        ents.push(Ent { o: 2, x: 4343, y: 9797, c: c_full });

        let circ = Circuit { regs: Vec::new(), ents, outs: Vec::new(), qlt: Vec::new() };

        // Confirm NO-o2 `(6, 4, 10) x (6, 5, 10)` truly has `cm = 0` (`others` empty in every `LoPat`)!
        let plan_no = PhiPlan2L::new_split(&circ.ents, 6, 4, 6, 5, true);
        assert!(
            plan_no.lo_pats.iter().all(|p| p.others.is_empty()),
            "expected cm == 0 in NO-o2 plan when all non-{{1,Y}} live in o = 2"
        );

        let direct_per_o = |c: &Circuit, rx: &[F128], ry: &[F128]| -> [F128; 4] {
            let mut out = [F128::ZERO; 4];
            for e in &c.ents {
                let ex = eq_bits(rx, e.x as usize);
                let ey = eq_bits(ry, e.y as usize);
                out[e.o as usize] += e.c * ex * ey;
            }
            out
        };

        for _ in 0..4 {
            let rx: Vec<F128> = (0..X_VARS).map(|_| ext(&mut seed)).collect();
            let ry: Vec<F128> = (0..Y_VARS).map(|_| ext(&mut seed)).collect();
            let want = direct_per_o(&circ, &rx, &ry);
            let got_no = circ.phi_eval_no_o2(&rx, &ry);
            let got_all = circ.phi_eval_all_o(&rx, &ry);
            assert_eq!(got_no, [want[0], want[1], want[3]], "NO-o2 eval mismatch");
            assert_eq!(got_all, want, "ALL-o eval mismatch");
        }
    }

    #[test]
    fn pack19_suft_diags_and_shifted_splits_match_direct_across_all_k_regimes() {
        let mut seed = 0x083A_1901u64;
        let c_base = F128::new(0x1122_3344_5566_7788, 0);
        let c_full = ext(&mut seed);
        let mut ents: Vec<Ent> = Vec::new();
        // Exercise ALL THREE diagonal k-regimes relative to x_split in {11, 12} and y_split in {12, 13}:
        // - k = 6, 8 (< split)
        // - k = 11, 12, 13 (== split)
        // - k = 14 (> split)
        // Including shared `(k, xh, yh, c)` across multiple `o` (o_mask merging) and shared `xh` across multiple `yh`.
        for &(k, x0, y0, o_mask, c) in &[
            (6usize, 0x0100u32, 0x0200u32, 0b0111u8, F128::ONE),
            (6, 0x0100, 0x0600, 0b0111, F128::ONE),
            (8, 0x1000, 0x3000, 0b1011, F128::Y),
            (11, 0x08000, 0x10000, 0b0101, c_base),
            (12, 0x10000, 0x20000, 0b1111, F128::ONE),
            (13, 0x20000, 0x40000, 0b0100, c_full),
            (14, 0x40000, 0x80000, 0b0011, F128::Y),
        ] {
            let len = 1u32 << k;
            for o in 0..4u8 {
                if (o_mask >> o) & 1 != 0 {
                    for d in 0..len {
                        ents.push(Ent { o, x: x0 + d, y: y0 + d, c });
                    }
                }
            }
        }
        // Plus scattered non-diagonal entries across all 4 `o` selectors.
        for _ in 0..600 {
            let o = (next_u64(&mut seed) & 3) as u8;
            let x = (next_u64(&mut seed) & ((1 << X_VARS) - 1)) as u32;
            let y = (next_u64(&mut seed) & ((1 << Y_VARS) - 1)) as u32;
            let c = if o == 2 { ext(&mut seed) } else if next_u64(&mut seed) & 1 == 0 { F128::ONE } else { F128::Y };
            ents.push(Ent { o, x, y, c });
        }
        let circ = Circuit { regs: Vec::new(), ents, outs: Vec::new(), qlt: Vec::new() };

        // Verify both Plan 1 (`(6,5,7,5)` NO-o2) and Plan 2 (`(7,5,7,6)` ALL-o) on single-point AND 17-point batch!
        let plan_no = PhiPlan2L::new_split(&circ.ents, 6, 5, 7, 5, true);
        let plan_all = PhiPlan2L::new_split(&circ.ents, 7, 5, 7, 6, false);
        assert!(!plan_all.suf_diags.groups.is_empty(), "expected SufTDiags groups across k=6..14");

        let pts: Vec<Vec<F128>> = (0..17).map(|_| (0..PHI_VARS).map(|_| ext(&mut seed)).collect()).collect();
        let ref_batch = circ.phi_q_many_tiles(&pts);
        let got_batch = circ.phi_q_many_2l(&pts, 7);
        assert_eq!(got_batch, ref_batch, "pack19 SufTDiags + (7,5,8)x(7,6,8) phi_q_many_2l mismatch");

        for (i, pt) in pts.iter().take(6).enumerate() {
            let (s, rx, ry) = (&pt[..SEL_BITS], &pt[SEL_BITS..SEL_BITS + X_VARS], &pt[SEL_BITS + X_VARS..]);
            let eo = eq_table(s);
            let per_all = plan_all.eval_per_o(rx, ry);
            let combined: F128 = (0..4).fold(F128::ZERO, |a, o| a + eo[o] * per_all[o]);
            assert_eq!(combined, ref_batch[i], "pack19 Plan 2 eval_per_o mismatch at pt {i}");
            let per_no = plan_no.eval_per_o(rx, ry);
            assert_eq!([per_no[0], per_no[1], per_no[3]], [per_all[0], per_all[1], per_all[3]], "pack19 Plan 1 NO-o2 mismatch at pt {i}");
        }
    }
}
