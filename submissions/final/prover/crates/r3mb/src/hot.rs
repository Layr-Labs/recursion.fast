//! C12 (`proto/b-hotwire`, `fs6::params::B_HOTWIRE`; `notes/c12-typed-minibus.md` §3.2 "H+", Hotwire, Dao–Thaler–
//! Wambsgans eprint 2026/3226 §2.2, §4, §5.5): shape B's data-addressed reads proved by a one-hot lookup in place of
//! the mini-bus.
//!
//! **What is proved.** The mini-bus's tables (both copies, [`crate::export::tables_b`]) are reused as a description:
//! - a *seed table* (`2^4` stream cells of one copy) contributes entries `j = c·2^11 + 16·blk + x` of the index space
//!   (`2^HOT_W` entries), with value `M(j)` (the committed stream word), address `idx(j) = g^cell` (fixed) and the
//!   copy's separator `sep(j)` (`g^3` copy A, `g^5` copy B); entries past the seeds are 0 (`M = idx = sep = 0`);
//! - a *read table* (`2^τ` rows) contributes rows `u = c·2^11 + u₀ + x` of the row space (`2^HOT_M` rows, tables
//!   placed by decreasing `τ`, aligned), with the committed value `v(u)` and address `a(u)` (`T` words) and the
//!   table's separator `s(u)`; rows past the tables have `v = a = s = 0`.
//!
//! Each row commits a pointer word `σ(u)` (slot 8, [`r3core::layout::b::PTR_BASE`]): four one-hot chunks of 8 bits,
//! chunk `i` the bits `3i … 3i+2` of `j`. The lookup proves `(v, a, s)(u) = (M, idx, sep)(σ(u))` for every row: so
//! every read row reads the seeded value of the cell whose address it computed, in its own copy (the mini-bus's
//! `ReaddOk`); a padding row points at a zero entry.
//!
//! **Protocol** (in proof order; §6.4a's part is [`r3typed::prove::prove_typed_b`]'s, driven by [`HotWitness::index`]):
//! 1. link group `G(4), D(13)`: `τ ∈ E^12`, `γ_h`, `γ₂`; the read sum's committed part
//!    `S_com = Σ_u eq(τ, u)·(v(u) + γ_h·a(u))` (`E(1)`, a stack claim); `S = S_com + γ₂·Σ_u eq(τ, u)·s(u)`;
//! 2. `ρ` with `γ`; the index side `Σ_j access(j)·M_γ(j) = S`, `access(j) = Σ_u eq(τ, u)·êq(j, σ(u))`,
//!    `M_γ = M + γ_h·idx + γ₂·sep`, batched into the wiring sumcheck (its first 12 variables);
//!    `M(r_j)` (`E(1)`, a stack claim); `access(r_j)` is derived by V from the wiring's final claim;
//! 3. after §6.4a's folds ([`prove_rows`]): fresh `α₀ … α₃` (`G(1), D(3)`), the row side
//!    `Σ_u eq(τ, u)·(Π_i ẽ_i(r_i, u) + Σ_i α_i·ẽ_i(r_i, u)·ẽ_i(1 + r_i, u)) = access(r_j) + Σ_i α_i·π₃(r_i)` in 12
//!    eq-factored rounds of degree 5 (`R(4, 3)`), the mirror identity `ẽ(X)·ẽ(1 + X) = π_w(X)` (char 2: one-hot
//!    iff) folded in; the 32 chunk bit-slices at `r_u` (28 sent, four derived), ring-switched with §6.5's tree map (unused in
//!    shape B) as one stack claim on the pointer column.

use std::collections::HashMap;

use crate::prove::MbWitness;
use crate::tables::{MbCol, MbTab, cpoly};
use crate::transcript::ProverState;
use fs6::params::{G_HOT_ALPHA, G_HOT_ROW, HOT_BITS, HOT_CHUNK, HOT_D, HOT_M, HOT_W};
use primitives::field::{F64, F128};
use primitives::multilinear::{eq_table, poly_eval};
use r3core::claim::PClaim;
use r3core::layout::b::PTR_BASE;
use r3typed::prove::HotIndex;

/// Each copy's half of the row space and of the index space.
pub const COPY_LOG: usize = 11;
const _: () = assert!(COPY_LOG + 1 == HOT_M && COPY_LOG + 1 == HOT_W);
/// A seed table's log-height (Lean `mbBlk6`).
pub const SEED_TAU: usize = 4;
/// `HOT_M` (the link draws' `τ` length).
pub const HOT_M_ONLY: usize = HOT_M;
/// The entry padding rows point at: past copy B's seeds (checked by [`HotLayout::of`]).
pub const J_PAD: usize = (1 << HOT_W) - 1;

/// A read table of the lookup: rows `u₀ … u₀ + 2^τ − 1`, its address and value columns (stack words), its separator.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HotRead {
    pub u0: usize,
    pub tau: usize,
    pub addr: usize,
    pub val: usize,
    pub sep: F64,
}

/// A seed table of the lookup: entries `j₀ … j₀ + 15`, its value column (stack words), its fixed addresses, its
/// separator.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HotSeed {
    pub j0: usize,
    pub val: usize,
    pub idx: Vec<F64>,
    pub sep: F64,
}

/// The lookup's static description (verifier-known: the tables' shapes, placements, fixed columns).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HotLayout {
    pub reads: Vec<HotRead>,
    pub seeds: Vec<HotSeed>,
}

/// The stack word of a key coordinate's (single, coefficient-1) committed column.
fn com_col(t: &MbTab, c: &crate::leaf::Coord) -> usize {
    let m = cpoly(c);
    assert!(m.len() == 1 && m[0].0 == F64::ONE, "a lookup coordinate is one column");
    match t.cols[m[0].1.expect("a column")] {
        MbCol::Com { at } => at,
        MbCol::Fix(_) => panic!("a committed column"),
    }
}

impl HotLayout {
    /// The layout of shape B's tables (copy A's tables, then copy B's: [`crate::export::tables_b`]'s order). Panics
    /// unless every cell is a `K` cell, every seed table has `2^4` rows, and each copy's seeds and reads fit `2^11`.
    pub fn of(tabs: &[MbTab]) -> Self {
        assert!(tabs.len() % 2 == 0, "two copies' tables");
        let half = tabs.len() / 2;
        let (mut reads, mut seeds) = (Vec::new(), Vec::new());
        for c in 0..2 {
            let mine = &tabs[c * half..(c + 1) * half];
            let mut rs: Vec<&MbTab> = Vec::new();
            let mut blk = 0;
            for t in mine {
                if let [(key, _)] = &t.seeds[..] {
                    assert!(t.reads.is_empty() && key.val.len() == 1, "a seed table of K cells");
                    assert_eq!(t.tau, SEED_TAU, "a seed table has 16 cells");
                    let m = cpoly(&key.addr);
                    let MbCol::Fix(idx) = &t.cols[m[0].1.unwrap()] else { panic!("a seed's addresses are fixed") };
                    seeds.push(HotSeed { j0: (c << COPY_LOG) + (blk << SEED_TAU), val: com_col(t, &key.val[0]), idx: idx.clone(), sep: key.sep });
                    blk += 1;
                } else {
                    assert!(t.seeds.is_empty() && t.reads.len() == 1, "a read table");
                    rs.push(t);
                }
            }
            assert!(blk << SEED_TAU <= J_PAD - (c << COPY_LOG) && (blk << SEED_TAU) < 1 << COPY_LOG, "the seeds fit, the pad entry is past them");
            // size audit (`hot-zero`): no entry of this copy has chunk value `HOT_ZERO_SLICE.1` in chunk `HOT_ZERO_SLICE.0`
            // (the wire front omits that slice's scalar as zero): every seeded entry `j < (c << COPY_LOG) + (blk << SEED_TAU)`
            if fs6::params::B_HOT_ZERO {
                let (zc, zv) = fs6::params::HOT_ZERO_SLICE;
                assert!(
                    ((c << COPY_LOG)..(c << COPY_LOG) + (blk << SEED_TAU)).all(|j| chunk(j, zc) != zv) && chunk(J_PAD, zc) != zv,
                    "hot-zero: copy {c}'s {blk} seed blocks reach the omitted pointer slice"
                );
            }
            // reads by decreasing height: each table's rows start at a multiple of its height
            rs.sort_by_key(|t| std::cmp::Reverse(t.tau));
            let mut u0 = 0;
            for t in rs {
                let (key, _) = &t.reads[0];
                assert_eq!(key.val.len(), 1, "a read of a K cell");
                reads.push(HotRead { u0: (c << COPY_LOG) + u0, tau: t.tau, addr: com_col(t, &key.addr), val: com_col(t, &key.val[0]), sep: key.sep });
                u0 += 1 << t.tau;
            }
            assert!(u0 <= 1 << COPY_LOG, "a copy's reads fit 2^11 rows");
        }
        HotLayout { reads, seeds }
    }

    /// `Σ_u eq(τ, u)·s(u)`: the separators' part of the read sum.
    pub fn read_pub(&self, tau: &[F128]) -> F128 {
        self.reads.iter().fold(F128::ZERO, |a, r| a + eq_bits(&tau[r.tau..], r.u0 >> r.tau).mul_base(r.sep))
    }

    /// `(idx~(r), sep~(r))` at an index point `r ∈ E^HOT_W`.
    pub fn idx_sep_at(&self, r: &[F128]) -> (F128, F128) {
        assert_eq!(r.len(), HOT_W);
        self.seeds.iter().fold((F128::ZERO, F128::ZERO), |(i, s), sd| {
            let e = eq_bits(&r[SEED_TAU..], sd.j0 >> SEED_TAU);
            let lo = eq_table(&r[..SEED_TAU]);
            let iv = lo.iter().zip(&sd.idx).fold(F128::ZERO, |a, (&l, &k)| a + l.mul_base(k));
            (i + e * iv, s + e.mul_base(sd.sep))
        })
    }

    /// The read claim's weight at a stack point `x` (`2^23` words): `Σ_u eq(τ, u)·([v(u)] + γ_h·[a(u)])`.
    pub fn read_weight_at(&self, tau: &[F128], gamma_h: F128, x: &[F128]) -> F128 {
        self.reads.iter().fold(F128::ZERO, |acc, r| {
            let t = r.tau;
            let w = eq2(&tau[..t], &x[..t]) * eq_bits(&tau[t..], r.u0 >> t);
            acc + w * (eq_bits(&x[t..], r.val >> t) + gamma_h * eq_bits(&x[t..], r.addr >> t))
        })
    }

    /// The seed claim's weight at a stack point `x`: `Σ_j eq(r_j, j)·[M(j)]`.
    pub fn seed_weight_at(&self, r_j: &[F128], x: &[F128]) -> F128 {
        self.seeds.iter().fold(F128::ZERO, |acc, s| {
            acc + eq2(&r_j[..SEED_TAU], &x[..SEED_TAU]) * eq_bits(&r_j[SEED_TAU..], s.j0 >> SEED_TAU) * eq_bits(&x[SEED_TAU..], s.val >> SEED_TAU)
        })
    }

    /// The read claim (`S_com`) as a stack claim.
    pub fn read_claim(&self, tau: &[F128], gamma_h: F128, value: F128) -> PClaim {
        let spans: Vec<(usize, usize, usize)> = self.reads.iter().flat_map(|r| [(r.val, r.tau, 0), (r.addr, r.tau, 1)]).collect();
        let (off, mu) = block_of(spans.iter().map(|&(a, t, _)| (a, 1 << t)));
        let mut terms = Vec::with_capacity(2 * self.reads.len());
        for r in &self.reads {
            let hi = eq_bits(&tau[r.tau..], r.u0 >> r.tau);
            terms.push((r.val, tau[..r.tau].to_vec(), hi));
            terms.push((r.addr, tau[..r.tau].to_vec(), hi * gamma_h));
        }
        PClaim::points("hot read sum", off, mu, value, terms)
    }

    /// The seed claim (`M(r_j)`) as a stack claim.
    pub fn seed_claim(&self, r_j: &[F128], value: F128) -> PClaim {
        let (off, mu) = block_of(self.seeds.iter().map(|s| (s.val, 1 << SEED_TAU)));
        let terms = self
            .seeds
            .iter()
            .map(|s| (s.val, r_j[..SEED_TAU].to_vec(), eq_bits(&r_j[SEED_TAU..], s.j0 >> SEED_TAU)))
            .collect();
        PClaim::points("hot seed values", off, mu, value, terms)
    }
}

/// The smallest aligned block `(off, μ)` holding the ranges `(start, len)`.
fn block_of(spans: impl Iterator<Item = (usize, usize)>) -> (usize, usize) {
    let (mut lo, mut hi) = (usize::MAX, 0);
    for (a, n) in spans {
        lo = lo.min(a);
        hi = hi.max(a + n - 1);
    }
    let mut mu = 0;
    while lo >> mu != hi >> mu {
        mu += 1;
    }
    (lo >> mu, mu)
}

/// `eq(r, bits(v))`, low first.
pub fn eq_bits(r: &[F128], v: usize) -> F128 {
    r.iter().enumerate().fold(F128::ONE, |a, (i, &ri)| a * if v >> i & 1 == 1 { ri } else { F128::ONE + ri })
}

/// `eq(l, r)`.
pub fn eq2(l: &[F128], r: &[F128]) -> F128 {
    assert_eq!(l.len(), r.len());
    l.iter().zip(r).fold(F128::ONE, |a, (&x, &y)| a * (F128::ONE + x + y))
}

/// Chunk `i` of entry `j` (`HOT_CHUNK` bits).
pub fn chunk(j: usize, i: usize) -> usize {
    (j >> (HOT_CHUNK * i)) & ((1 << HOT_CHUNK) - 1)
}

/// The pointer word of entry `j`: chunk `i` one-hot at bits `8i … 8i + 7`.
pub fn encode(j: usize) -> u64 {
    (0..HOT_D).fold(0u64, |w, i| w | 1u64 << ((i << HOT_CHUNK) + chunk(j, i)))
}

/// `π_w(X) = Π_h X_h·(1 + X_h)`, the mirror identity's right side.
pub fn mirror(r: &[F128]) -> F128 {
    r.iter().fold(F128::ONE, |a, &x| a * x * (F128::ONE + x))
}

/// The prover's lookup: the layout, every row's entry `σ(u)` and pointer word.
pub struct HotWitness {
    pub lay: HotLayout,
    pub sigma: Vec<usize>,
    pub ptr: Vec<u64>,
}

impl HotWitness {
    /// From shape B's mini-bus witness ([`crate::export::combine_b`]): each read row's entry is the seeded cell of
    /// its copy at its address (panics if none: the mini-bus's honest tables assert the same).
    pub fn of(w: &MbWitness) -> Self {
        let lay = HotLayout::of(&w.tabs);
        let half = w.tabs.len() / 2;
        let col_of = |c: &crate::leaf::Coord| cpoly(c)[0].1.expect("a column");
        let mut sigma = vec![J_PAD; 1 << HOT_M];
        for c in 0..2 {
            // (separator, address) → (entry, seeded value)
            let mut cell: HashMap<(u64, u64), (usize, u64)> = HashMap::new();
            let (mut blk, mut reads) = (0, Vec::new());
            for t in c * half..(c + 1) * half {
                let tab = &w.tabs[t];
                if let [(key, _)] = &tab.seeds[..] {
                    let (ia, iv) = (col_of(&key.addr), col_of(&key.val[0]));
                    for x in 0..1usize << tab.tau {
                        let j = (c << COPY_LOG) + (blk << SEED_TAU) + x;
                        cell.insert((key.sep.0, w.values[t][ia][x].0), (j, w.values[t][iv][x].0));
                    }
                    blk += 1;
                } else {
                    reads.push(t);
                }
            }
            reads.sort_by_key(|&t| std::cmp::Reverse(w.tabs[t].tau));
            let mut u0 = c << COPY_LOG;
            for t in reads {
                let tab = &w.tabs[t];
                let (key, _) = &tab.reads[0];
                let (ia, iv) = (col_of(&key.addr), col_of(&key.val[0]));
                for x in 0..1usize << tab.tau {
                    let &(j, v) = cell.get(&(key.sep.0, w.values[t][ia][x].0)).unwrap_or_else(|| panic!("hot: read table {t} row {x}: no seeded cell"));
                    assert_eq!(v, w.values[t][iv][x].0, "hot: read table {t} row {x} reads its cell's seeded value");
                    sigma[u0 + x] = j;
                }
                u0 += 1 << tab.tau;
            }
        }
        let mut ptr: Vec<u64> = sigma.iter().map(|&j| encode(j)).collect();
        // dev (C12 soundness tests, never in a shipped proof): `LVM6_HOT_FORGE` makes a cheating witness that the
        // verifier must reject: `read` points read row 0 at another seeded cell of its copy (a forged read);
        // `zero` empties chunk 0 of the last (padding) row's pointer, `two` sets a second bit in it (neither changes
        // the lookup's sums: only the one-hot (mirror) check sees them)
        if let Ok(f) = std::env::var("LVM6_HOT_FORGE") {
            let last = (1 << HOT_M) - 1;
            match f.as_str() {
                "read" => {
                    let j = sigma[0];
                    sigma[0] = if j % 2 == 0 { j + 1 } else { j - 1 };
                    ptr[0] = encode(sigma[0]);
                }
                "copy" => {
                    sigma[0] ^= 1 << COPY_LOG;
                    ptr[0] = encode(sigma[0]);
                }
                "zero" => ptr[last] &= !(1u64 << chunk(sigma[last], 0)),
                "two" => ptr[last] |= 1u64 << (chunk(sigma[last], 0) ^ 1),
                _ => panic!("LVM6_HOT_FORGE: read, copy, zero or two"),
            }
            eprintln!("hot: FORGED witness ({f})");
        }
        HotWitness { lay, sigma, ptr }
    }

    /// The set bits of chunk `i` of row `u`'s pointer word (one for an honest word).
    fn chunk_bits(&self, u: usize, i: usize) -> impl Iterator<Item = usize> + '_ {
        let byte = (self.ptr[u] >> (i << HOT_CHUNK)) & ((1 << (1 << HOT_CHUNK)) - 1);
        (0..1usize << HOT_CHUNK).filter(move |v| byte >> v & 1 == 1)
    }

    /// The entries row `u`'s pointer word names: the products of its chunks' set bits (one for an honest word).
    fn entries(&self, u: usize) -> Vec<usize> {
        (0..HOT_D).fold(vec![0usize], |acc, i| {
            acc.iter().flat_map(|&j| self.chunk_bits(u, i).map(move |v| j | v << (HOT_CHUNK * i))).collect()
        })
    }

    /// Write the pointer column into shape B's stack.
    pub fn write(&self, stack: &mut [F64]) {
        for (u, &p) in self.ptr.iter().enumerate() {
            stack[PTR_BASE + u] = F64(p);
        }
    }

    /// §6.4a's index side from the link draws `τ ‖ γ_h ‖ γ₂` (`r3typed::prove::prove_typed_b`'s `hot`): the
    /// committed values read from `stack`.
    pub fn index(&self, link: &[F128], stack: &[F64]) -> HotIndex {
        assert_eq!(link.len(), HOT_M + 2);
        let (tau, gh, g2) = (&link[..HOT_M], link[HOT_M], link[HOT_M + 1]);
        let eqt = eq_table(tau);
        // `access(j) = Σ_u eq(τ, u)·Π_i e_i(j_i)(u)`: one add per row for honest words
        let mut access = vec![F128::ZERO; 1 << HOT_W];
        for u in 0..1 << HOT_M {
            for j in self.entries(u) {
                access[j] += eqt[u];
            }
        }
        let (mut m, mut pubv) = (vec![F128::ZERO; 1 << HOT_W], vec![F128::ZERO; 1 << HOT_W]);
        for s in &self.lay.seeds {
            for x in 0..1 << SEED_TAU {
                m[s.j0 + x] = F128::from(stack[s.val + x]);
                pubv[s.j0 + x] = gh.mul_base(s.idx[x]) + g2.mul_base(s.sep);
            }
        }
        let mut s_com = F128::ZERO;
        for r in &self.lay.reads {
            for x in 0..1 << r.tau {
                s_com += eqt[r.u0 + x] * (F128::from(stack[r.val + x]) + gh.mul_base(stack[r.addr + x]));
            }
        }
        HotIndex { s_com, s_pub: self.lay.read_pub(tau), access, m, pubv }
    }
}

/// What the row side leaves (dev checks): `α`, the row point, the 32 slices.
pub struct HotRows {
    pub claim: PClaim,
    pub alpha: Vec<F128>,
    pub r_u: Vec<F128>,
    pub slices: Vec<F128>,
}

/// The evaluation points of a row round's inner quartic: `0, 1, X, X + 1, X²` (`X` the field's generator).
pub fn round_points() -> [F128; 5] {
    let x = F128::new(2, 0);
    [F128::ZERO, F128::ONE, x, x + F128::ONE, x * x]
}

/// **The row side** after §6.4a (`fs6::schedule::hot_rows_b`): `α`, 12 rounds `R(4, 3)`, the slices; returns the
/// pointer column's ring claim (map 0). `tau` = `τ_hot`, `r_j` the index point, `access` = `access(r_j)`.
pub fn prove_rows(ps: &mut ProverState, hw: &HotWitness, tau: &[F128], r_j: &[F128], access: F128) -> HotRows {
    assert_eq!((tau.len(), r_j.len()), (HOT_M, HOT_W));
    ps.grind(G_HOT_ALPHA);
    let alpha: Vec<F128> = (0..HOT_D).map(|_| ps.sample()).collect();
    let ri: Vec<&[F128]> = (0..HOT_D).map(|i| &r_j[HOT_CHUNK * i..HOT_CHUNK * (i + 1)]).collect();
    let mut claim = access + (0..HOT_D).fold(F128::ZERO, |a, i| a + alpha[i] * mirror(ri[i]));
    // e_i(u) = ẽ_i(r_i, u), f_i(u) = ẽ_i(1 + r_i, u): one lookup each for a one-hot chunk
    let mut e: Vec<Vec<F128>> = Vec::new();
    let mut f: Vec<Vec<F128>> = Vec::new();
    for i in 0..HOT_D {
        let te = eq_table(ri[i]);
        let flip: Vec<F128> = ri[i].iter().map(|&x| F128::ONE + x).collect();
        let tf = eq_table(&flip);
        e.push((0..1 << HOT_M).map(|u| hw.chunk_bits(u, i).fold(F128::ZERO, |a, v| a + te[v])).collect());
        f.push((0..1 << HOT_M).map(|u| hw.chunk_bits(u, i).fold(F128::ZERO, |a, v| a + tf[v])).collect());
    }
    let xs = round_points();
    let mut r_u = Vec::with_capacity(HOT_M);
    for k in 0..HOT_M {
        let eqr = eq_table(&tau[k + 1..]);
        let mut ys = [F128::ZERO; 5];
        for (p, &x) in xs.iter().enumerate() {
            let at = |v: &[F128], j: usize| v[2 * j] + x * (v[2 * j] + v[2 * j + 1]);
            ys[p] = (0..eqr.len()).fold(F128::ZERO, |acc, j| {
                let mut prod = F128::ONE;
                let mut mir = F128::ZERO;
                for i in 0..HOT_D {
                    let (ei, fi) = (at(&e[i], j), at(&f[i], j));
                    prod *= ei;
                    mir += alpha[i] * ei * fi;
                }
                acc + eqr[j] * (prod + mir)
            });
        }
        let h = r3typed::prove::interpolate(&xs, &ys);
        assert_eq!(h.len(), HOT_D + 1);
        debug_assert_eq!(h[0] + tau[k] * (h[1] + h[2] + h[3] + h[4]), claim, "hot row round {k}");
        let mut msg = h[1..].to_vec();
        if k == 3 {
            msg[1] += r3typed::prove::hot_tamper("row");
        }
        ps.add_scalars(&msg);
        ps.grind(G_HOT_ROW);
        let r = ps.sample();
        claim = poly_eval(&h, r);
        r_u.push(r);
        for v in e.iter_mut().chain(f.iter_mut()) {
            *v = (0..v.len() / 2).map(|j| v[2 * j] + r * (v[2 * j] + v[2 * j + 1])).collect();
        }
    }
    let fin = (0..HOT_D).fold(F128::ONE, |a, i| a * e[i][0]) + (0..HOT_D).fold(F128::ZERO, |a, i| a + alpha[i] * e[i][0] * f[i][0]);
    assert_eq!(claim, fin, "hot row side's final claim");
    let eqr = eq_table(&r_u);
    let slices: Vec<F128> = (0..64)
        .map(|b| hw.ptr.iter().zip(&eqr).fold(F128::ZERO, |a, (&p, &q)| if p >> b & 1 == 1 { a + q } else { a }))
        .collect();
    assert!(slices[HOT_BITS..].iter().all(|s| s.is_zero()), "a pointer word's bits past its chunks are 0");
    // Every pointer has one set bit per chunk, including the padded rows.
    let mut msg = Vec::with_capacity(HOT_BITS - HOT_D);
    for chunk in slices[..HOT_BITS].chunks_exact(1 << HOT_CHUNK) {
        let (last, sent) = chunk.split_last().unwrap();
        assert_eq!(*last, sent.iter().fold(F128::ONE, |a, &b| a + b));
        msg.extend_from_slice(sent);
    }
    msg[5] += r3typed::prove::hot_tamper("slice");
    ps.add_scalars(&msg);
    let claim = PClaim::ring("hot pointer ring", PTR_BASE >> HOT_M, r_u.clone(), slices.clone(), 0);
    HotRows { claim, alpha, r_u, slices }
}
