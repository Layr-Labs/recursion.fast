// Modified by the submitting authors to parallelize flattened witness solving.
//! The typed phases' witness: the words `z : 2^21 → K` (Lean `zOf`) and the typed result memory `T` on the stack.
//!
//! [`witness`] reads the words the circuit takes from the stack (`ks` from their stack words, `sflat` and `sigma`
//! from `C_rec`'s window), the public ones (`pub`, `qlt`, `one`), solves the defining rows in the blob's `OUT`
//! order (row `x` gives word `y = (A·B + C')/c_y`, `C'` the rest of `M_2 z + M_3 z`), then writes every `com` word
//! to its stack word (`T`). It writes nothing else: `X`'s words, the mini-bus columns and every other block are
//! left as they are. A `com` word no row defines is zero (FORMAT6 §2.1).

use primitives::field::{F64, F128};

use crate::circuit::{AuxBits, BOut, Circuit, Csum, PowBits, REC_BASE, Src, X_VARS, Y_VARS};

/// The words and the public lanes they were built from.
pub struct TypedWitness<'c> {
    pub circ: &'c Circuit,
    /// `z(y)`, `2^21` words.
    pub z: Vec<F64>,
    /// `PUB`'s lanes (`pub`'s word `base + i` is lane `i`).
    pub pub_words: Vec<u64>,
    /// R7: the sponge message cells `X` the witness defined (stack index, value), for the caller to write before the
    /// sponge rows are generated again ([`SpongeLink`]); empty without a link.
    pub x_writes: Vec<(usize, F64)>,
    /// Whether the relation was checked here ([`first_violation_par`]); `relation-late`: [`witness_linked`] leaves it
    /// to §6.4a, which checks `A·B + C = 0` on the products it computes anyway (`prove::mat_abc_par`).
    pub checked: bool,
}

/// R7 (KSA's `ks` re-split): the node's sponge rows from `split` on absorb `X`, which `Q` reads as `ks` aliases, and
/// their outputs `Y` feed `Q` through `ks` aliases again; `X(i, l)` is the `com` word `c` of its copy row
/// (`D: c + X-alias, W: diff`). The witness runs those rows itself, in the dependency order, as one step a row.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SpongeLink {
    /// `cont[x]`: row `x` continues row `x − 1` (FORMAT6 §6.3 `contRows`).
    pub cont: Vec<bool>,
    /// Per row `split + i`: the source word of each message lane (`None`: the stack's cell as it is).
    pub xsrc: Vec<[Option<u32>; r3core::layout::MSG_LANES]>,
    /// Per row `split + i`: the `ks` alias words of its `X` cells, `(lane, word)`.
    pub xal: Vec<Vec<(usize, u32)>>,
    /// Per row `split + i`: the `ks` alias words of its output lanes, `(lane, word)`.
    pub yal: Vec<Vec<(usize, u32)>>,
}

/// The link of `circ`, if it reads any `X` cell through `ks` (none for the stub and the older blobs).
pub fn sponge_link(circ: &Circuit, cont_rows: &[usize]) -> Option<SpongeLink> {
    use r3core::layout::{MSG_LANES, SP_LOG, SP_ROWS, SPLIT, XL, Y_BASE, x_idx};
    let n = 1usize << XL;
    let (x0, x1) = (x_idx(0, 0), x_idx(0, MSG_LANES));
    let y0 = Y_BASE;
    let mut l = SpongeLink { cont: vec![false; SP_ROWS], xsrc: vec![[None; MSG_LANES]; n], xal: vec![Vec::new(); n], yal: vec![Vec::new(); n] };
    cont_rows.iter().for_each(|&x| l.cont[x] = true);
    let mut alias_x: std::collections::HashMap<u32, (usize, usize)> = std::collections::HashMap::new();
    for r in circ.regs_of(Src::Ks) {
        for k in 0..r.len() {
            let (t, a) = (r.stack_idx(k), (r.base + k) as u32);
            if (x0..x1).contains(&t) {
                let (i, lane) = ((t - x0) % n, (t - x0) >> XL);
                l.xal[i].push((lane, a));
                alias_x.insert(a, (i, lane));
            } else if t >= y0 && t < y0 + (25 << SP_LOG) {
                let (row, lane) = ((t - y0) & (SP_ROWS - 1), (t - y0) >> SP_LOG);
                if row >= SPLIT {
                    l.yal[row - SPLIT].push((lane, a));
                }
            }
        }
    }
    if alias_x.is_empty() {
        return None;
    }
    // the blob's explicit sources (`XSRC`), if any; else the copy rows
    let explicit = crate::circuit::xsrc_of(circ);
    if !explicit.is_empty() {
        explicit.iter().for_each(|&(i, lane, y)| l.xsrc[i][lane] = Some(y));
        return Some(l);
    }
    // copy rows: exactly `D: c + a` (`a` an X alias, `c` a com word), `W: d` (com), unit coefficients
    let is_com = |y: u32| matches!(circ.src_of(y as usize), Some((Src::Com, _)));
    let mut i = 0;
    while i < circ.ents.len() {
        let x = circ.ents[i].x;
        let row = circ.row(x);
        i += row.len();
        if row.len() != 3 || row.iter().any(|e| e.c != F128::ONE) {
            continue;
        }
        let ds: Vec<u32> = row.iter().filter(|e| e.o == 2).map(|e| e.y).collect();
        let ws: Vec<u32> = row.iter().filter(|e| e.o == 3).map(|e| e.y).collect();
        if ds.len() != 2 || ws.len() != 1 || !is_com(ws[0]) {
            continue;
        }
        for (a, c) in [(ds[0], ds[1]), (ds[1], ds[0])] {
            if let Some(&(xi, lane)) = alias_x.get(&a)
                && is_com(c)
                && l.xsrc[xi][lane].is_none()
            {
                l.xsrc[xi][lane] = Some(c);
            }
        }
    }
    Some(l)
}

/// `HDR` as `PUB`'s lanes: 8 bytes LE a lane (`|HDR| = 824`: 103 lanes).
pub fn pub_lanes(hdr: &[u8]) -> Vec<u64> {
    assert!(hdr.len() % 8 == 0, "HDR is whole lanes");
    hdr.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())).collect()
}

/// Why a witness is not one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WitnessError {
    /// Row `x`'s defining value of word `y` is not in `K`.
    NotK { x: u32, y: u32 },
    /// The relation fails at slot `x` (after solving: an inconsistent input).
    Relation { x: u32 },
    /// The `OUT` definitions are cyclic.
    Cycle,
}

/// Build the witness and write `T` into `stack` (`2^25` words); the PoW bit words are the circuit's if it is the
/// one in use ([`crate::circuit::pow_bits_of`]).
pub fn witness<'c>(circ: &'c Circuit, stack: &mut [F64], pub_words: &[u64]) -> Result<TypedWitness<'c>, WitnessError> {
    let aux = Aux { bits: crate::circuit::aux_bits_of(circ), bout: crate::circuit::bout_of(circ), link: None, csum: crate::circuit::csum_of(circ), readd: None };
    witness_full(circ, crate::circuit::pow_bits_of(circ), aux, stack, pub_words)
}

/// [`witness`] with the node's sponge link (R7): `cont_rows` is FORMAT6 §6.3's `contRows`. The caller writes
/// `x_writes` into the stack and generates the sponge rows again.
pub fn witness_linked<'c>(circ: &'c Circuit, stack: &mut [F64], pub_words: &[u64], link: Option<&SpongeLink>) -> Result<TypedWitness<'c>, WitnessError> {
    witness_linked_at(circ, stack, 0, pub_words, link)
}

/// Like [`witness_linked`], operating on the upper stack slice `stack = &mut full_stack[base..]`.
pub fn witness_linked_at<'c>(
    circ: &'c Circuit,
    stack: &mut [F64],
    base: usize,
    pub_words: &[u64],
    link: Option<&SpongeLink>,
) -> Result<TypedWitness<'c>, WitnessError> {
    let readd = readd_link_at(circ, stack, base);
    let aux = Aux { bits: crate::circuit::aux_bits_of(circ), bout: crate::circuit::bout_of(circ), link, csum: crate::circuit::csum_of(circ), readd: readd.as_ref() };
    witness_checked_at(circ, crate::circuit::pow_bits_of(circ), aux, stack, base, pub_words, false)
}

/// The derived words of F2 (NODE3's export): `BITS` aux rows and `BOUT` lines.
#[derive(Clone, Copy, Debug, Default)]
pub struct Aux<'a> {
    pub bits: &'a [AuxBits],
    pub bout: &'a [BOut],
    /// R7: the node's sponge link ([`sponge_link`]), if `Q` reads `X` through `ks`.
    pub link: Option<&'a SpongeLink>,
    /// R7: the WOTS checksum lines (`CSUM`).
    pub csum: &'a [Csum],
    /// R7: the mini-bus reads' value words as memory reads ([`readd_link`]).
    pub readd: Option<&'a Readd>,
}

/// R7 (MBT's semantics, season 1's): every mini-bus read (a `readd` iteration of the circuit, padded rows included)
/// reads memory: its value word is the seeded cell's value at the address the row computed (`g^cell`; the seeds'
/// cells are `STREAM` words). These words are memory reads, not `OUT` solutions (on padded rows the gated path rows
/// would solve them to data that is not the cell's): their `OUT` entries are dropped and a `Readd` step defines them
/// once the address word is known.
#[derive(Clone, Debug, Default)]
pub struct Readd {
    /// `(address word, value word)` per read row.
    pub pairs: Vec<(u32, u32)>,
    /// Seeded memory: address `g^cell` → value.
    pub mem: std::collections::HashMap<u64, u64>,
}

/// The read rows of the blob's `MINIBUS` section and the seeded memory on `stack` (`STREAM` written), if the circuit
/// in use has a `MINIBUS` section.
pub fn readd_link(circ: &Circuit, stack: &[F64]) -> Option<Readd> {
    readd_link_at(circ, stack, 0)
}

/// Like [`readd_link`], reading from the upper stack slice `stack = &full_stack[base..]`.
pub fn readd_link_at(circ: &Circuit, stack: &[F64], base: usize) -> Option<Readd> {
    let pairs = readd_pairs(circ)?;
    let m = crate::circuit::minibus()?;
    let mut rd = Readd { pairs, ..Readd::default() };
    for (limbs, base_c, stride, tau, v, _) in &m.seeds {
        assert_eq!(*limbs, 1, "K cells");
        let step = primitives::field::g_pow(*stride);
        let mut a = primitives::field::g_pow(*base_c);
        for x in 0..1usize << tau {
            assert!(rd.mem.insert(a.0, stack[v[0] + x - base].0).is_none(), "a cell is seeded once");
            a = a * step;
        }
    }
    Some(rd)
}

/// The `(address word, value word)` pairs of [`readd_link`] (static: no stack), if the circuit in use has a `MINIBUS`
/// section and `circ` is it.
pub fn readd_pairs(circ: &Circuit) -> Option<Vec<(u32, u32)>> {
    let m = crate::circuit::minibus()?;
    if !std::ptr::eq(crate::circuit::wcircuit(), circ) {
        return None;
    }
    let word_of = |at: usize| -> u32 {
        let r = circ.regs_of(Src::Com).find(|r| (r.off..r.off + r.len()).contains(&at)).expect("a mini-bus read column is a com word");
        (r.base + at - r.off) as u32
    };
    let mut pairs = Vec::new();
    for (limbs, tau, addr, v, _) in &m.reads {
        assert_eq!(*limbs, 1, "K cells");
        for x in 0..1usize << tau {
            pairs.push((word_of(addr + x), word_of(v[0] + x)));
        }
    }
    Some(pairs)
}

/// R8: the witness plan of the circuit in use ([`solve_plan_aux`] with its own aux rows, its sponge link and its
/// mini-bus read pairs), computed once by [`prewarm`] (before `ready`): it depends on `Q` only, not on the stack.
struct Cached {
    /// `link-kept`: the `contRows` the link was computed for.
    cont: Vec<usize>,
    link: Option<SpongeLink>,
    pairs: Option<Vec<(u32, u32)>>,
    plan: Vec<Step>,
    /// `mem-reuse`: per step of `plan`, its row's entry range and solver constants ([`row_fast`]).
    fast: Vec<RowFast>,
    /// `row-stream`: the fast rows' entries ([`RowStream`]).
    rs: RowStream,
    /// `par-solve`: the plan by dependency level ([`level_schedule`]).
    levels: Option<Levels>,
}

/// Hoisted ABBA toggle (`LVM6_PACK20_SUMS_OTHER=1|0`, default `0`) for Pack v20 (`093 C1`): class-split `RowStream::others` (`o in {0, 1, 2}`)
/// + 512-bit ZMM 2-entry unroll in `sums_other`.
#[inline]
fn pack20_sums_other_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| {
        std::env::var("LVM6_PACK20_SUMS_OTHER")
            .ok()
            .map_or(true, |v| v != "0" && !v.eq_ignore_ascii_case("false"))
    })
}

/// `row-stream` (made at [`prewarm`], untimed): the entries [`solve_z`]'s fast path sums, split by coefficient class
/// (`c = 1` and `c = Y` as 4-byte `u32`s `y | (o << 21)` accumulated with scalar XORs, skipping CLMUL + reduction;
/// remaining entries as 8-byte `u64`s `y | (o << 21) | (ci << 23)`).
#[derive(Default)]
struct RowStream {
    ones: Vec<u32>,
    ys: Vec<u32>,
    others: Vec<u64>,
    coefs: Vec<[u64; 4]>,
}

impl RowStream {
    /// The row sums `(A·z, B·z, rest·z)` of row `f`.
    ///
    /// # Safety
    /// `z` points to `2^Y_VARS` words, none of `f`'s entries' words written while this runs.
    #[inline]
    unsafe fn sums(&self, f: &RowFast, z: *const F64) -> [F128; 3] {
        let mut c0 = [0u64; 4];
        let mut c1 = [0u64; 4];
        for &e in &self.ones[f.one_lo as usize..f.one_hi as usize] {
            let y = (e & ((1 << 21) - 1)) as usize;
            let o = ((e >> 21) & 3) as usize;
            // SAFETY: every `y < 2^Y_VARS` checked at `prewarm`.
            c0[o] ^= unsafe { (*z.add(y)).0 };
        }
        for &e in &self.ys[f.y_lo as usize..f.y_hi as usize] {
            let y = (e & ((1 << 21) - 1)) as usize;
            let o = ((e >> 21) & 3) as usize;
            // SAFETY: every `y < 2^Y_VARS` checked at `prewarm`.
            c1[o] ^= unsafe { (*z.add(y)).0 };
        }
        let mut out = [
            F128::new(c0[0], c1[0]),
            F128::new(c0[1], c1[1]),
            F128::new(c0[2], c1[2]),
        ];
        let oth = &self.others[f.oth_lo as usize..f.oth_hi as usize];
        if !oth.is_empty() {
            if pack20_sums_other_enabled() {
                let (lo, m0, m1, hi) = (f.oth_lo as usize, f.oth_m0 as usize, f.oth_m1 as usize, f.oth_hi as usize);
                if lo < m0 {
                    out[0] += unsafe { self.sum_other_class(&self.others[lo..m0], z) };
                }
                if m0 < m1 {
                    out[1] += unsafe { self.sum_other_class(&self.others[m0..m1], z) };
                }
                if m1 < hi {
                    out[2] += unsafe { self.sum_other_class(&self.others[m1..hi], z) };
                }
            } else {
                let extra = unsafe { self.sums_other(oth, z) };
                out[0] += extra[0];
                out[1] += extra[1];
                out[2] += extra[2];
            }
        }
        out
    }

    /// Idea 093 C1: class-specialized single-`o` sum using 512-bit ZMM 2-entry unroll on AVX-512VL+VPCLMULQDQ
    /// (zero masked XORs, zero `o`-extraction, zero `has` bitmask updates).
    #[inline]
    unsafe fn sum_other_class(&self, w: &[u64], z: *const F64) -> F128 {
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "vpclmulqdq",
            target_feature = "avx512f",
            target_feature = "avx512vl"
        ))]
        // SAFETY: target features are enabled at compile time; every `y` and `ci` was bounds-checked at `prewarm`.
        unsafe {
            use core::arch::x86_64::*;
            let mut acc512 = _mm512_setzero_si512();
            let (pairs, rem) = w.as_chunks::<2>();
            for &[e0, e1] in pairs {
                let y0 = (e0 & ((1 << 21) - 1)) as usize;
                let ci0 = (e0 >> 23) as usize;
                let y1 = (e1 & ((1 << 21) - 1)) as usize;
                let ci1 = (e1 >> 23) as usize;
                let z0 = _mm256_set1_epi64x((*z.add(y0)).0 as i64);
                let z1 = _mm256_set1_epi64x((*z.add(y1)).0 as i64);
                let zv = _mm512_inserti64x4::<1>(_mm512_castsi256_si512(z0), z1);
                let c0 = _mm256_loadu_si256(self.coefs.get_unchecked(ci0).as_ptr().cast());
                let c1 = _mm256_loadu_si256(self.coefs.get_unchecked(ci1).as_ptr().cast());
                let cv = _mm512_inserti64x4::<1>(_mm512_castsi256_si512(c0), c1);
                acc512 = _mm512_xor_si512(acc512, _mm512_clmulepi64_epi128::<0x00>(cv, zv));
            }
            let mut acc = _mm256_xor_si256(
                _mm512_castsi512_si256(acc512),
                _mm512_extracti64x4_epi64::<1>(acc512),
            );
            if let Some(&e) = rem.first() {
                let y = (e & ((1 << 21) - 1)) as usize;
                let ci = (e >> 23) as usize;
                let zv = _mm256_set1_epi64x((*z.add(y)).0 as i64);
                let cv = _mm256_loadu_si256(self.coefs.get_unchecked(ci).as_ptr().cast());
                acc = _mm256_xor_si256(acc, _mm256_clmulepi64_epi128::<0x00>(cv, zv));
            }
            let mut q = [0u64; 4];
            _mm256_storeu_si256(q.as_mut_ptr().cast(), acc);
            use primitives::field::gf2_64::reduce;
            let c0 = reduce(u128::from(q[0]) | u128::from(q[1]) << 64);
            let c1 = if (q[2] | q[3]) == 0 {
                0
            } else {
                reduce(u128::from(q[2]) | u128::from(q[3]) << 64)
            };
            F128::new(c0, c1)
        }
        #[cfg(not(all(
            target_arch = "x86_64",
            target_feature = "vpclmulqdq",
            target_feature = "avx512f",
            target_feature = "avx512vl"
        )))]
        {
            let mut uk = 0u128;
            let mut un = primitives::field::F128Unreduced::ZERO;
            let mut has_k = false;
            let mut has_u = false;
            for &e in w {
                let c = self.coefs[(e >> 23) as usize];
                // SAFETY: forwarded to caller.
                let kv = unsafe { *z.add((e & ((1 << 21) - 1)) as usize) };
                if c[2] == 0 {
                    uk ^= primitives::field::gf2_64::mul_wide(c[0], kv.0);
                    has_k = true;
                } else {
                    un ^= F128::new(c[0], c[2]).mul_base_unreduced(kv);
                    has_u = true;
                }
            }
            let mut v = if has_u { un.reduce() } else { F128::ZERO };
            if has_k {
                v.c0 ^= primitives::field::gf2_64::reduce(uk);
            }
            v
        }
    }

    #[inline]
    unsafe fn sums_other(&self, w: &[u64], z: *const F64) -> [F128; 3] {
        #[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512vl"))]
        // SAFETY: the target features are enabled at compile time; every index was checked at `prewarm` (`y < 2^21
        // = z.len()`, the coefficient index in `coefs`).
        unsafe {
            use core::arch::x86_64::*;
            let (mut a, mut b, mut c) = (_mm256_setzero_si256(), _mm256_setzero_si256(), _mm256_setzero_si256());
            let mut has = 0u8;
            for &e in w {
                let y = (e & ((1 << 21) - 1)) as usize;
                let o = (e >> 21 & 3) as u32;
                let ci = (e >> 23) as usize;
                let zv = _mm256_set1_epi64x((*z.add(y)).0 as i64);
                let cv = _mm256_loadu_si256(self.coefs.get_unchecked(ci).as_ptr().cast());
                let p = _mm256_clmulepi64_epi128::<0x00>(cv, zv);
                a = _mm256_mask_xor_epi64(a, _cvtu32_mask8(u32::from(o == 0) * 15), a, p);
                b = _mm256_mask_xor_epi64(b, _cvtu32_mask8(u32::from(o == 1) * 15), b, p);
                c = _mm256_mask_xor_epi64(c, _cvtu32_mask8(u32::from(o == 2) * 15), c, p);
                has |= 1u8 << o;
            }
            let red = |v: __m256i| {
                let mut q = [0u64; 4];
                _mm256_storeu_si256(q.as_mut_ptr().cast(), v);
                use primitives::field::gf2_64::reduce;
                let c0 = reduce(u128::from(q[0]) | u128::from(q[1]) << 64);
                let c1 = if (q[2] | q[3]) == 0 {
                    0
                } else {
                    reduce(u128::from(q[2]) | u128::from(q[3]) << 64)
                };
                F128::new(c0, c1)
            };
            [
                if (has & 1) != 0 { red(a) } else { F128::ZERO },
                if (has & 2) != 0 { red(b) } else { F128::ZERO },
                if (has & 4) != 0 { red(c) } else { F128::ZERO },
            ]
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx512vl")))]
        {
            let mut uk = [0u128; 4];
            let mut un = [primitives::field::F128Unreduced::ZERO; 4];
            let mut has_k = 0u8;
            let mut has_u = 0u8;
            for &e in w {
                let o = (e >> 21 & 3) as usize;
                let c = self.coefs[(e >> 23) as usize];
                // SAFETY: forwarded to the caller
                let kv = unsafe { *z.add((e & ((1 << 21) - 1)) as usize) };
                if c[2] == 0 {
                    uk[o] ^= primitives::field::gf2_64::mul_wide(c[0], kv.0);
                    has_k |= 1u8 << o;
                } else {
                    un[o] ^= F128::new(c[0], c[2]).mul_base_unreduced(kv);
                    has_u |= 1u8 << o;
                }
            }
            let finish = |o: usize| {
                let mut v = if (has_u >> o) & 1 != 0 { un[o].reduce() } else { F128::ZERO };
                if (has_k >> o) & 1 != 0 {
                    v.c0 ^= primitives::field::gf2_64::reduce(uk[o]);
                }
                v
            };
            [finish(0), finish(1), finish(2)]
        }
    }
}

/// [`RowStream`] of the fast rows of `plan`, populating each [`RowFast`]'s class ranges.
fn row_stream(circ: &Circuit, plan: &[Step], ranges: &[(u32, u32)], fast: &mut [RowFast]) -> RowStream {
    let mut rs = RowStream::default();
    let mut index: std::collections::HashMap<F128, u64> = std::collections::HashMap::new();
    let mut oth_by_o: [Vec<u64>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    for (step, (&(lo, hi), f)) in plan.iter().zip(ranges.iter().zip(fast.iter_mut())) {
        let (Step::Row(_, ys), false) = (step, matches!(f.solve, Solve::Slow)) else { continue };
        let one_lo = rs.ones.len() as u32;
        let y_lo = rs.ys.len() as u32;
        let oth_lo = rs.others.len() as u32;
        for v in &mut oth_by_o {
            v.clear();
        }
        for e in &circ.ents[lo as usize..hi as usize] {
            if e.o >= 2 && ys.contains(&e.y) {
                continue;
            }
            assert!(u64::from(e.y) < 1 << 21 && (e.y as usize) < 1 << Y_VARS);
            let o_clamped = e.o.min(2);
            let yo = e.y | (u32::from(o_clamped) << 21);
            if e.c == F128::ONE {
                rs.ones.push(yo);
            } else if e.c == F128::Y {
                rs.ys.push(yo);
            } else {
                let ci = *index.entry(e.c).or_insert_with(|| {
                    rs.coefs.push([e.c.c0, 0, e.c.c1, 0]);
                    rs.coefs.len() as u64 - 1
                });
                assert!(ci < 1 << 40);
                oth_by_o[o_clamped as usize].push(u64::from(yo) | ci << 23);
            }
        }
        rs.others.extend_from_slice(&oth_by_o[0]);
        let oth_m0 = rs.others.len() as u32;
        rs.others.extend_from_slice(&oth_by_o[1]);
        let oth_m1 = rs.others.len() as u32;
        rs.others.extend_from_slice(&oth_by_o[2]);
        let oth_hi = rs.others.len() as u32;
        (f.one_lo, f.one_hi) = (one_lo, rs.ones.len() as u32);
        (f.y_lo, f.y_hi) = (y_lo, rs.ys.len() as u32);
        (f.oth_lo, f.oth_m0, f.oth_m1, f.oth_hi) = (oth_lo, oth_m0, oth_m1, oth_hi);
    }
    rs
}

/// `mem-reuse`: what [`solve_z`] needs of a `Step::Row(x, ys)` beyond the words, computed once at [`prewarm`]
/// (untimed start-up): the row's coefficient-class entry ranges and solver constants.
#[derive(Clone, Copy, Debug)]
struct RowFast {
    x: u32,
    y0: u32,
    y1: u32,
    one_lo: u32,
    one_hi: u32,
    y_lo: u32,
    y_hi: u32,
    oth_lo: u32,
    oth_m0: u32,
    oth_m1: u32,
    oth_hi: u32,
    solve: Solve,
}

#[derive(Clone, Copy, Debug)]
enum Solve {
    /// One `OUT` word with `c₀ = 1`: `y = v` (must be in `K`).
    OneUnit,
    /// One `OUT` word: `y = v · c₀⁻¹` (must be in `K`).
    One(F128),
    /// Two `OUT` words with `(c_a, c_b) = (1, Y)`: `y₀ = v.c0`, `y₁ = v.c1`.
    TwoUnit,
    /// Two `OUT` words with `(c_a, c_b) = (Y, 1)`: `y₀ = v.c1`, `y₁ = v.c0`.
    TwoUnitSwap,
    /// Two: the 2×2 system of [`solve_k`] with its determinant's inverse.
    Two { a0: F64, a1: F64, b0: F64, b1: F64, di: F64 },
    /// Anything else (not a row, no or more than two `OUT` words, a zero coefficient or determinant): the original
    /// per-row code.
    Slow,
}

/// [`RowFast`] and `circ.ents` `(lo, hi)` ranges of every step of `plan` (`Slow` for steps that are not rows).
fn row_fast(circ: &Circuit, plan: &[Step]) -> (Vec<RowFast>, Vec<(u32, u32)>) {
    let mut fast = Vec::with_capacity(plan.len());
    let mut ranges = Vec::with_capacity(plan.len());
    for step in plan {
        let Step::Row(x, ys) = step else {
            fast.push(RowFast {
                x: 0,
                y0: 0,
                y1: 0,
                one_lo: 0,
                one_hi: 0,
                y_lo: 0,
                y_hi: 0,
                oth_lo: 0,
                oth_m0: 0,
                oth_m1: 0,
                oth_hi: 0,
                solve: Solve::Slow,
            });
            ranges.push((0, 0));
            continue;
        };
        let lo = circ.ents.partition_point(|e| e.x < *x);
        let hi = circ.ents.partition_point(|e| e.x <= *x);
        let mut cy = vec![F128::ZERO; ys.len()];
        for e in &circ.ents[lo..hi] {
            if e.o >= 2 {
                if let Some(i) = ys.iter().position(|&y| y == e.y) {
                    cy[i] += e.c;
                }
            }
        }
        let solve = match cy[..] {
            [c0] if c0 == F128::ONE => Solve::OneUnit,
            [c0] if !c0.is_zero() => Solve::One(c0.inv()),
            [ca, cb] if ca == F128::ONE && cb == F128::Y => Solve::TwoUnit,
            [ca, cb] if ca == F128::Y && cb == F128::ONE => Solve::TwoUnitSwap,
            [ca, cb] => {
                let (a0, a1, b0, b1) = (F64(ca.c0), F64(ca.c1), F64(cb.c0), F64(cb.c1));
                let det = a0 * b1 + a1 * b0;
                if det.is_zero() { Solve::Slow } else { Solve::Two { a0, a1, b0, b1, di: det.inv() } }
            }
            _ => Solve::Slow,
        };
        fast.push(RowFast {
            x: *x,
            y0: ys.first().copied().unwrap_or(0),
            y1: ys.get(1).copied().unwrap_or(0),
            one_lo: 0,
            one_hi: 0,
            y_lo: 0,
            y_hi: 0,
            oth_lo: 0,
            oth_m0: 0,
            oth_m1: 0,
            oth_hi: 0,
            solve,
        });
        ranges.push((lo as u32, hi as u32));
    }
    (fast, ranges)
}

static PLAN: std::sync::OnceLock<Option<Cached>> = std::sync::OnceLock::new();

/// lvm6 `drop-q` ([`crate::circuit::release_tables`]): the plan's row arrays (its steps and their solve constants).
pub(crate) fn release_plan(give: &dyn Fn(*mut u8, usize)) {
    if let Some(Some(c)) = PLAN.get() {
        give(c.plan.as_ptr().cast_mut().cast(), std::mem::size_of_val(c.plan.as_slice()));
        give(c.fast.as_ptr().cast_mut().cast(), std::mem::size_of_val(c.fast.as_slice()));
        give(c.rs.ones.as_ptr().cast_mut().cast(), std::mem::size_of_val(c.rs.ones.as_slice()));
        give(c.rs.ys.as_ptr().cast_mut().cast(), std::mem::size_of_val(c.rs.ys.as_slice()));
        give(c.rs.others.as_ptr().cast_mut().cast(), std::mem::size_of_val(c.rs.others.as_slice()));
        give(c.rs.coefs.as_ptr().cast_mut().cast(), std::mem::size_of_val(c.rs.coefs.as_slice()));
        if let Some(lv) = &c.levels {
            give(lv.par_rows.as_ptr().cast_mut().cast(), std::mem::size_of_val(lv.par_rows.as_slice()));
            give(lv.par_rs.ones.as_ptr().cast_mut().cast(), std::mem::size_of_val(lv.par_rs.ones.as_slice()));
            give(lv.par_rs.ys.as_ptr().cast_mut().cast(), std::mem::size_of_val(lv.par_rs.ys.as_slice()));
            give(lv.par_rs.others.as_ptr().cast_mut().cast(), std::mem::size_of_val(lv.par_rs.others.as_slice()));
            give(lv.par_rs.coefs.as_ptr().cast_mut().cast(), std::mem::size_of_val(lv.par_rs.coefs.as_slice()));
        }
    }
}

/// Compute and keep the plan of the circuit in use for the sponge link of `cont_rows` (FORMAT6 §6.3 `contRows`).
/// Returns the seconds it took (0 if already done). A cyclic `Q` keeps no plan (the witness reports it).
pub fn prewarm(cont_rows: &[usize]) -> f64 {
    let t = std::time::Instant::now();
    let mut did = false;
    // `mem-reuse`: `Q`'s entries by `y`, for §6.4a's wiring weight (prove.rs)
    crate::prove::prewarm_by_y();
    PLAN.get_or_init(|| {
        did = true;
        let circ = crate::circuit::wcircuit();
        let link = sponge_link(circ, cont_rows);
        let pairs = readd_pairs(circ);
        let rd = pairs.clone().map(|pairs| Readd { pairs, ..Readd::default() });
        let aux = Aux { bits: crate::circuit::aux_bits_of(circ), bout: crate::circuit::bout_of(circ), link: link.as_ref(), csum: crate::circuit::csum_of(circ), readd: rd.as_ref() };
        let built = solve_plan_aux(circ, aux).ok().map(|plan| {
            let (mut fast, ranges) = row_fast(circ, &plan);
            let mut rs = row_stream(circ, &plan, &ranges, &mut fast);
            let levels = level_schedule(circ, &aux, &plan, &fast, &rs);
            if levels.is_some() {
                // `par-flat-witness`: `levels.par_rs` holds all fast-row streams in contiguous level order;
                // drop the duplicate `plan`-order `rs` buffers so `preload` adds zero extra RSS/page-faults.
                rs.ones = Vec::new();
                rs.ys = Vec::new();
                rs.others = Vec::new();
                rs.coefs = Vec::new();
            }
            (plan, fast, rs, levels)
        });
        built.map(|(plan, fast, rs, levels)| Cached { cont: cont_rows.to_vec(), link, pairs, plan, fast, rs, levels })
    });
    if did { t.elapsed().as_secs_f64() } else { 0.0 }
}

/// `link-kept`: [`sponge_link`] of `(circ, cont_rows)`, borrowed from the plan [`prewarm`] kept when it is the
/// circuit in use and the same `contRows` (the link depends on `Q` and `contRows` only), else computed.
pub fn sponge_link_kept(circ: &Circuit, cont_rows: &[usize]) -> Option<std::borrow::Cow<'static, SpongeLink>> {
    if let Some(c) = PLAN.get().and_then(|c| c.as_ref()) {
        if std::ptr::eq(crate::circuit::wcircuit(), circ) && c.cont == cont_rows {
            return c.link.as_ref().map(std::borrow::Cow::Borrowed);
        }
    }
    sponge_link(circ, cont_rows).map(std::borrow::Cow::Owned)
}

/// The same slice (address and length).
fn same<T>(a: &[T], b: &[T]) -> bool {
    a.len() == b.len() && std::ptr::eq(a.as_ptr(), b.as_ptr())
}

/// The kept plan, if it is the one [`solve_plan_aux`] would compute for `(circ, aux)`: the circuit in use, its own
/// aux rows (the same slices), the same sponge link and read pairs.
fn cached_plan(circ: &Circuit, aux: &Aux) -> Option<(&'static [Step], &'static [RowFast], &'static RowStream)> {
    let c = PLAN.get()?.as_ref()?;
    let ok = std::ptr::eq(crate::circuit::wcircuit(), circ)
        && same(aux.bits, crate::circuit::aux_bits_of(circ))
        && same(aux.bout, crate::circuit::bout_of(circ))
        && same(aux.csum, crate::circuit::csum_of(circ))
        && match (aux.link, c.link.as_ref()) {
            (Some(a), Some(b)) => std::ptr::eq(a, b) || a == b,
            (a, b) => a.is_none() && b.is_none(),
        }
        && aux.readd.map(|r| &r.pairs) == c.pairs.as_ref();
    ok.then_some((c.plan.as_slice(), c.fast.as_slice(), &c.rs))
}

/// [`witness`] with explicit PoW bit words: word `bw + i` = bit `i` of `C_rec` (`STREAM`) word `w`, written before
/// the rows are solved (a function of the child's trace: zero at `b = 0`).
pub fn witness_with<'c>(circ: &'c Circuit, pow: &[PowBits], stack: &mut [F64], pub_words: &[u64]) -> Result<TypedWitness<'c>, WitnessError> {
    witness_full(circ, pow, Aux::default(), stack, pub_words)
}

/// [`witness_with`] with F2's derived words (`BITS`: word `dst[i]` = bit `i` of word `y`; `BOUT`), written in the
/// dependency order.
pub fn witness_full<'c>(
    circ: &'c Circuit,
    pow: &[PowBits],
    aux: Aux,
    stack: &mut [F64],
    pub_words: &[u64],
) -> Result<TypedWitness<'c>, WitnessError> {
    witness_checked(circ, pow, aux, stack, pub_words, true)
}

/// [`witness_full`], with the relation checked here only if `check` (else [`TypedWitness::checked`] is false and
/// §6.4a checks it).
fn witness_checked<'c>(
    circ: &'c Circuit,
    pow: &[PowBits],
    aux: Aux,
    stack: &mut [F64],
    pub_words: &[u64],
    check: bool,
) -> Result<TypedWitness<'c>, WitnessError> {
    witness_checked_at(circ, pow, aux, stack, 0, pub_words, check)
}

fn witness_checked_at<'c>(
    circ: &'c Circuit,
    pow: &[PowBits],
    aux: Aux,
    stack: &mut [F64],
    base: usize,
    pub_words: &[u64],
    check: bool,
) -> Result<TypedWitness<'c>, WitnessError> {
    let (z, not_k, x_writes) = solve_z_at(circ, pow, aux, stack, base, pub_words, true)?;
    if let Some(&(x, y)) = not_k.first() {
        return Err(WitnessError::NotK { x, y });
    }
    if check && let Some(x) = first_violation_par(circ, &z) {
        return Err(WitnessError::Relation { x });
    }
    for r in circ.regs_of(Src::Com) {
        let lo = r.stack_idx(0) - base;
        let dst = &mut stack[lo..lo + r.len()];
        let src = &z[r.base..r.base + r.len()];
        if pt04_enabled() && r.len() >= (1 << 15) && !parallel::in_task() && parallel::num_threads() > 1 {
            const CH: usize = 1 << 15;
            parallel::chunks_mut(dst, CH, |i, d| {
                d.copy_from_slice(&src[i * CH..][..d.len()]);
            });
        } else {
            dst.copy_from_slice(src);
        }
    }
    Ok(TypedWitness { circ, z, pub_words: pub_words.to_vec(), x_writes, checked: check })
}

/// The words: the read ones, the PoW bit words, then the `OUT` rows in a dependency order. `strict`: stop at the
/// first row whose solution is not in `K`; else (dev) leave its words zero and list it.
fn solve_z(
    circ: &Circuit,
    pow: &[PowBits],
    aux: Aux,
    stack: &[F64],
    pub_words: &[u64],
    strict: bool,
) -> Result<(Vec<F64>, Vec<(u32, u32)>, Vec<(usize, F64)>), WitnessError> {
    solve_z_at(circ, pow, aux, stack, 0, pub_words, strict)
}

fn solve_z_at(
    circ: &Circuit,
    pow: &[PowBits],
    aux: Aux,
    stack: &[F64],
    base: usize,
    pub_words: &[u64],
    strict: bool,
) -> Result<(Vec<F64>, Vec<(u32, u32)>, Vec<(usize, F64)>), WitnessError> {
    assert!(base + stack.len() <= 1 << r3core::layout::STACK_LOG);
    let (mut z, z_already_zero) = match ZEROED_Z.lock().ok().and_then(|mut p| p.pop()).filter(|z| z.len() == 1 << Y_VARS) {
        Some(v) => (v, true),
        None => (vec![F64::ZERO; 1 << Y_VARS], true),
    };
    let skip_com_zero = z_already_zero && pt04_enabled();
    for r in &circ.regs {
        let words = &mut z[r.base..r.base + r.len()];
        match r.src {
            Src::Ks | Src::Sflat | Src::Sigma => {
                let lo = r.stack_idx(0) - base;
                words.copy_from_slice(&stack[lo..lo + r.len()]);
            }
            Src::Pub => words.iter_mut().enumerate().for_each(|(i, w)| *w = F64(pub_words.get(i).copied().unwrap_or(0))),
            Src::Qlt => words.iter_mut().enumerate().for_each(|(i, w)| *w = F64(circ.qlt_word(r.base + i))),
            Src::One => words.fill(F64::ONE),
            Src::Com => {
                if !skip_com_zero {
                    words.fill(F64::ZERO);
                }
            }
        }
    }
    for p in pow {
        let v = stack[REC_BASE + p.w - base].0;
        for i in 0..p.nb {
            let y = p.bw + i;
            assert!(matches!(circ.src_of(y), Some((Src::Com, _))), "PoW bit word {y}: not a com word");
            z[y] = F64(v >> i & 1);
        }
    }
    // the rows in a dependency order (the blob's `OUT` order need not be one), each row's `OUT` words together:
    // one word (`y = v/c_y ∈ K`) or an `E` twin row of two (`c_a·y_a + c_b·y_b = v` over `K`, CD's form `c_a = 1`,
    // `c_b = y`: `y_a = v.c0`, `y_b = v.c1`)
    let mut not_k = Vec::new();
    // the link's rows from `split` on: their outputs as they are computed (row `split − 1`'s from the stack)
    use r3core::layout::{MSG_LANES, x_idx};
    let ycur_len = 1usize << r3core::layout::XL;
    struct YcurGuard(Vec<[u64; 25]>);
    impl std::ops::Deref for YcurGuard {
        type Target = [[u64; 25]];
        fn deref(&self) -> &Self::Target {
            &self.0
        }
    }
    impl std::ops::DerefMut for YcurGuard {
        fn deref_mut(&mut self) -> &mut Self::Target {
            &mut self.0
        }
    }
    impl Drop for YcurGuard {
        fn drop(&mut self) {
            if !self.0.is_empty() {
                if let Ok(mut p) = YCUR_POOL.lock() {
                    if p.len() < 4 {
                        p.push(std::mem::take(&mut self.0));
                    }
                }
            }
        }
    }
    let mut ycur = YcurGuard(if aux.link.is_some() {
        YCUR_POOL
            .lock()
            .ok()
            .and_then(|mut p| p.pop())
            .filter(|v| v.len() == ycur_len)
            .unwrap_or_else(|| vec![[0; 25]; ycur_len])
    } else {
        Vec::new()
    });
    let owned;
    let owned_rs = RowStream::default();
    let (plan, fast, rs): (&[Step], &[RowFast], &RowStream) = match cached_plan(circ, &aux) {
        Some((p, f, rs)) => (p, f, rs),
        None => {
            owned = solve_plan_aux(circ, aux)?;
            (&owned, &[], &owned_rs)
        }
    };
    // `par-solve`: the plan by dependency level when enabled (shape B's copies); else in the plan's order
    let levels = (strict && PAR_SOLVE.load(std::sync::atomic::Ordering::Relaxed) && !fast.is_empty()).then(|| cached_levels()).flatten();
    match levels {
        None => {
            for (k_step, step) in plan.iter().enumerate() {
                if run_step(circ, aux, stack, base, &mut z, &mut ycur, &mut not_k, step, fast.get(k_step), rs) && strict {
                    break;
                }
            }
        }
        Some(lv) => {
            use std::sync::atomic::{AtomicBool, Ordering};
            'levels: for l in &lv.levels {
                for &k in &lv.serial[l.serial.0 as usize..l.serial.1 as usize] {
                    let k = k as usize;
                    if run_step(circ, aux, stack, base, &mut z, &mut ycur, &mut not_k, &plan[k], fast.get(k), rs) {
                        break 'levels;
                    }
                }
                let rows = &lv.par_rows[l.par_rows.0 as usize..l.par_rows.1 as usize];
                let bits = &lv.par_bits[l.par_bits.0 as usize..l.par_bits.1 as usize];
                let bouts = &lv.par_bout[l.par_bout.0 as usize..l.par_bout.1 as usize];
                let total_work = rows.len() + bits.len() + bouts.len();
                if total_work == 0 {
                    continue;
                }
                if total_work < PAR_MIN {
                    let zp = z.as_mut_ptr();
                    for f in rows {
                        match unsafe { fast_row_flat(zp, f, &lv.par_rs) } {
                            Ok(w) => w.iter().flatten().for_each(|&(y, v)| unsafe { *zp.add(y as usize) = v }),
                            Err(y) => {
                                not_k.push((f.x, y));
                                break 'levels;
                            }
                        }
                    }
                    for &bi in bits {
                        let b = &aux.bits[bi as usize];
                        let v = z[b.y as usize].0;
                        for (i, d) in b.dst.iter().enumerate() {
                            if let Some(d) = *d {
                                z[d as usize] = F64(v >> i & 1);
                            }
                        }
                    }
                    for &bi in bouts {
                        let b = &aux.bout[bi as usize];
                        z[b.d as usize] = F64(b.apply(z[b.y as usize].0));
                    }
                    continue;
                }
                let n_rc = rows.len().div_ceil(PAR_CHUNK);
                let n_bc = bits.len().div_ceil(PAR_CHUNK);
                let n_oc = bouts.len().div_ceil(PAR_CHUNK);
                // SAFETY: each step in level `l` writes strictly disjoint `z` indices (verified by `level_schedule`)
                // and reads only words from lower levels.
                let zp = parallel::SendPtr(z.as_mut_ptr());
                let has_bad = AtomicBool::new(false);
                parallel::for_each_chunk(n_rc + n_bc + n_oc, |lo, hi| {
                    let zp = &zp;
                    let r_lo = lo.min(n_rc);
                    let r_hi = hi.min(n_rc);
                    if r_lo < r_hi {
                        let start = r_lo * PAR_CHUNK;
                        let end = (r_hi * PAR_CHUNK).min(rows.len());
                        for f in &rows[start..end] {
                            match unsafe { fast_row_flat(zp.0, f, &lv.par_rs) } {
                                Ok(w) => w.iter().flatten().for_each(|&(y, v)| unsafe { *zp.0.add(y as usize) = v }),
                                Err(_) => { has_bad.store(true, Ordering::Relaxed); }
                            }
                        }
                    }
                    let b_off = n_rc;
                    let b_lo = lo.saturating_sub(b_off).min(n_bc);
                    let b_hi = hi.saturating_sub(b_off).min(n_bc);
                    if b_lo < b_hi {
                        let start = b_lo * PAR_CHUNK;
                        let end = (b_hi * PAR_CHUNK).min(bits.len());
                        for &bi in &bits[start..end] {
                            let b = &aux.bits[bi as usize];
                            let v = unsafe { (*zp.0.add(b.y as usize)).0 };
                            for (i, d) in b.dst.iter().enumerate() {
                                if let Some(d) = *d {
                                    unsafe { *zp.0.add(d as usize) = F64(v >> i & 1) };
                                }
                            }
                        }
                    }
                    let o_off = n_rc + n_bc;
                    let o_lo = lo.saturating_sub(o_off).min(n_oc);
                    let o_hi = hi.saturating_sub(o_off).min(n_oc);
                    if o_lo < o_hi {
                        let start = o_lo * PAR_CHUNK;
                        let end = (o_hi * PAR_CHUNK).min(bouts.len());
                        for &bi in &bouts[start..end] {
                            let b = &aux.bout[bi as usize];
                            let v = unsafe { (*zp.0.add(b.y as usize)).0 };
                            unsafe { *zp.0.add(b.d as usize) = F64(b.apply(v)) };
                        }
                    }
                });
                if has_bad.load(Ordering::Relaxed) {
                    for f in rows {
                        if let Err(y) = unsafe { fast_row_flat(z.as_ptr(), f, &lv.par_rs) } {
                            not_k.push((f.x, y));
                        }
                    }
                    break;
                }
            }
        }
    }
    let x_writes = aux.link.map_or(Vec::new(), |l| {
        (0..1usize << r3core::layout::XL)
            .flat_map(|i| (0..MSG_LANES).filter_map(move |lane| l.xsrc[i][lane].map(|c| (i, lane, c))))
            .map(|(i, lane, c)| (x_idx(i, lane), z[c as usize]))
            .collect()
    });
    Ok((z, not_k, x_writes))
}

/// `zeroed-z`: word tables of [`solve_z`] zeroed before they are needed ([`give_zeroed_z`]).
static ZEROED_Z: std::sync::Mutex<Vec<Vec<F64>>> = std::sync::Mutex::new(Vec::new());
/// `pack-v15` P15-2: reusable `ycur` scratch buffers (`204.8 KiB` each) across [`solve_z_at`] calls.
static YCUR_POOL: std::sync::Mutex<Vec<Vec<[u64; 25]>>> = std::sync::Mutex::new(Vec::new());

/// lvm6 `zeroed-z`: a zeroed table of `2^Y_VARS` words for a later [`solve_z`] (which otherwise allocates and zeroes
/// its own, ≈ 16 MiB, at its start): made by `preload` before `ready`, or beside shape B's copies.
pub fn zeroed_z() -> Vec<F64> {
    vec![F64::ZERO; 1 << Y_VARS]
}

/// lvm6 `zeroed-z`: keep `z` (from [`zeroed_z`], untouched) for a later [`solve_z`].
pub fn give_zeroed_z(z: Vec<F64>) {
    assert!(z.len() == 1 << Y_VARS);
    ZEROED_Z.lock().unwrap().push(z);
}

/// `par-solve`: whether [`solve_z`] runs the kept plan by dependency level, each level's fast rows on the pool
/// ([`set_par_solve`]).
static PAR_SOLVE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// `par-solve`: a level's fast rows go to the pool from this many on (fewer run on the calling thread).
const PAR_MIN: usize = 128;
/// `par-solve`: rows per pool task.
const PAR_CHUNK: usize = 64;

/// Hoisted toggle (`LVM6_PT04=1|0`, default `1`) for PT-04:
/// enables `par-solve` on the idle pool during `P17`/`every` witness generation, skips redundant `Com` zero-fill
/// on pre-zeroed `z`, and copies `Com` into `stack` in parallel.
#[inline]
pub fn pt04_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("LVM6_PT04").is_none_or(|v| v != "0"))
}

/// lvm6 `par-solve`: let [`solve_z`] (strict, on the kept plan) run each dependency level's fast rows on the pool.
/// For shape B's two copies, whose witnesses wait on nothing else; a P17S step's typed witness runs beside the
/// tree's witness on the pool and keeps the plan's order. The words are the same: every word has one definer, and a
/// row reads only words of lower levels.
pub fn set_par_solve(on: bool) {
    PAR_SOLVE.store(on, std::sync::atomic::Ordering::Relaxed);
}

/// Current `par-solve` setting (so callers like `prove_b` can restore it).
pub fn par_solve_enabled() -> bool {
    PAR_SOLVE.load(std::sync::atomic::Ordering::Relaxed)
}

/// One step of the plan on `z` (the plan's order or a level's): `true` if it found a row with no solution in `K`
/// (recorded in `not_k`).
#[allow(clippy::too_many_arguments)]
#[inline]
fn run_step(
    circ: &Circuit,
    aux: Aux,
    stack: &[F64],
    base: usize,
    z: &mut [F64],
    ycur: &mut [[u64; 25]],
    not_k: &mut Vec<(u32, u32)>,
    step: &Step,
    f: Option<&RowFast>,
    rs: &RowStream,
) -> bool {
    use r3core::layout::{MSG_LANES, SPLIT, x_idx, y_idx};
    let (x, ys) = match *step {
        Step::Sponge(i) => {
            let l = aux.link.unwrap();
            let r = SPLIT + i;
            let mut s: [u64; 25] = if !l.cont[r] {
                [0; 25]
            } else if i == 0 {
                std::array::from_fn(|lane| stack[y_idx(r - 1, lane) - base].0)
            } else {
                ycur[i - 1]
            };
            for lane in 0..MSG_LANES {
                let m = l.xsrc[i][lane].map_or(stack[x_idx(i, lane) - base].0, |c| z[c as usize].0);
                s[lane] ^= m;
            }
            for &(lane, a) in &l.xal[i] {
                z[a as usize] = F64(l.xsrc[i][lane].map_or(stack[x_idx(i, lane) - base].0, |c| z[c as usize].0));
            }
            primitives::hash::keccak_f(&mut s);
            ycur[i] = s;
            for &(lane, a) in &l.yal[i] {
                z[a as usize] = F64(s[lane]);
            }
            return false;
        }
        Step::BOut(k) => {
            let b = &aux.bout[k];
            z[b.d as usize] = F64(b.apply(z[b.y as usize].0));
            return false;
        }
        Step::Readd(k) => {
            let rd = aux.readd.unwrap();
            let (a, v) = rd.pairs[k];
            return match rd.mem.get(&z[a as usize].0) {
                Some(&m) => {
                    z[v as usize] = F64(m);
                    false
                }
                None => {
                    // an address that is no seeded cell: no memory value (the bus rejects it)
                    not_k.push((u32::MAX, v));
                    true
                }
            };
        }
        Step::Csum(k) => {
            let cs = &aux.csum[k];
            let v = cs.value(z);
            for b in 0..64 {
                z[(cs.bw + b) as usize] = F64(v >> b & 1);
            }
            for (b, &w) in cs.c.iter().enumerate() {
                z[w as usize] = F64(v >> b & 1);
            }
            return false;
        }
        Step::Bits(k) => {
            let b = &aux.bits[k];
            let v = z[b.y as usize].0;
            for (i, d) in b.dst.iter().enumerate() {
                if let Some(d) = *d {
                    z[d as usize] = F64(v >> i & 1);
                }
            }
            return false;
        }
        Step::Row(x, ref ys) => (x, ys),
    };
    // `mem-reuse`: the kept plan's fast path (RowFast), the same values as the general code below
    if let Some(f) = f.filter(|f| !matches!(f.solve, Solve::Slow)) {
        // SAFETY: `z` is the solve's word table (`2^Y_VARS` words), borrowed mutably here alone
        return match unsafe { fast_row(z.as_ptr(), ys, f, rs) } {
            Ok(w) => {
                w.iter().flatten().for_each(|&(y, v)| z[y as usize] = v);
                false
            }
            Err(y) => {
                not_k.push((x, y));
                true
            }
        };
    }
    let (mut a, mut b, mut c) = (F128::ZERO, F128::ZERO, F128::ZERO);
    let mut cy = vec![F128::ZERO; ys.len()];
    for e in circ.row(x) {
        match e.o {
            0 => a += e.c.mul_base(z[e.y as usize]),
            1 => b += e.c.mul_base(z[e.y as usize]),
            _ => match ys.iter().position(|&y| y == e.y) {
                Some(i) => cy[i] += e.c,
                None => c += e.c.mul_base(z[e.y as usize]),
            },
        }
    }
    let v = a * b + c;
    match solve_k(&cy, v) {
        Some(sol) => {
            ys.iter().zip(sol).for_each(|(&y, w)| z[y as usize] = w);
            false
        }
        None => {
            not_k.push((x, ys[0]));
            true
        }
    }
}

/// A fast row's `OUT` words and values (`Err(y₀)`: no solution in `K`).
///
/// # Safety
/// `z` points to the solve's `2^Y_VARS` words; the row's entries' words are not written while this runs.
#[inline]
unsafe fn fast_row(z: *const F64, ys: &[u32], f: &RowFast, rs: &RowStream) -> Result<[Option<(u32, F64)>; 2], u32> {
    let (y0, y1) = (ys[0], ys.get(1).copied().unwrap_or(ys[0]));
    // `row-stream`: the same three sums (field addition: any order), split by coeff class
    // SAFETY: forwarded to the caller
    let [a, b, c] = unsafe { rs.sums(f, z) };
    let v = a * b + c;
    match f.solve {
        Solve::OneUnit => match v.as_base() {
            Some(w) => Ok([Some((y0, w)), None]),
            None => Err(y0),
        },
        Solve::One(inv) => match (v * inv).as_base() {
            Some(w) => Ok([Some((y0, w)), None]),
            None => Err(y0),
        },
        Solve::TwoUnit => Ok([Some((y0, F64(v.c0))), Some((y1, F64(v.c1)))]),
        Solve::TwoUnitSwap => Ok([Some((y0, F64(v.c1))), Some((y1, F64(v.c0)))]),
        Solve::Two { a0, a1, b0, b1, di } => {
            let (v0, v1) = (F64(v.c0), F64(v.c1));
            Ok([Some((y0, (v0 * b1 + v1 * b0) * di)), Some((y1, (a0 * v1 + a1 * v0) * di))])
        }
        Solve::Slow => unreachable!(),
    }
}

#[inline]
unsafe fn fast_row_flat(z: *const F64, f: &RowFast, rs: &RowStream) -> Result<[Option<(u32, F64)>; 2], u32> {
    let (y0, y1) = (f.y0, f.y1);
    let [a, b, c] = unsafe { rs.sums(f, z) };
    let v = a * b + c;
    match f.solve {
        Solve::OneUnit => match v.as_base() {
            Some(w) => Ok([Some((y0, w)), None]),
            None => Err(y0),
        },
        Solve::One(inv) => match (v * inv).as_base() {
            Some(w) => Ok([Some((y0, w)), None]),
            None => Err(y0),
        },
        Solve::TwoUnit => Ok([Some((y0, F64(v.c0))), Some((y1, F64(v.c1)))]),
        Solve::TwoUnitSwap => Ok([Some((y0, F64(v.c1))), Some((y1, F64(v.c0)))]),
        Solve::Two { a0, a1, b0, b1, di } => {
            let (v0, v1) = (F64(v.c0), F64(v.c1));
            Ok([Some((y0, (v0 * b1 + v1 * b0) * di)), Some((y1, (a0 * v1 + a1 * v0) * di))])
        }
        Solve::Slow => unreachable!(),
    }
}

/// `par-solve`: the kept plan's steps by dependency level: per level, its serial steps (`Sponge`/`Csum`/`Readd`/`Slow`)
/// and its contiguous parallel `RowFast`, `Bits`, and `BOut` ranges, with `par_rs` laid out sequentially in `par_rows` order.
struct Levels {
    levels: Vec<Level>,
    serial: Vec<u32>,
    par_rows: Vec<RowFast>,
    par_bits: Vec<u32>,
    par_bout: Vec<u32>,
    par_rs: RowStream,
}

struct Level {
    serial: (u32, u32),
    par_rows: (u32, u32),
    par_bits: (u32, u32),
    par_bout: (u32, u32),
}

/// `par-solve`: the kept plan's [`Levels`] (made at [`prewarm`]), if every word it writes has one definer.
fn cached_levels() -> Option<&'static Levels> {
    PLAN.get()?.as_ref()?.levels.as_ref()
}

/// [`Levels`] of `plan` (topologically ordered) under `aux`: a step's level is one more than the highest level of
/// the steps defining the words it reads (a continued sponge row: also its predecessor's). `None` if a word is
/// written by two steps (the order between them would then matter).
fn level_schedule(circ: &Circuit, aux: &Aux, plan: &[Step], fast: &[RowFast], rs: &RowStream) -> Option<Levels> {
    use std::collections::HashMap;
    let mut def: HashMap<u32, u32> = HashMap::new();
    let mut level = vec![0u32; plan.len()];
    let mut sponge_at: HashMap<usize, usize> = HashMap::new();
    for (k, st) in plan.iter().enumerate() {
        let mut lv = 0u32;
        let read = |y: u32, lv: &mut u32| {
            if let Some(&d) = def.get(&y) {
                *lv = (*lv).max(level[d as usize] + 1);
            }
        };
        let writes: Vec<u32> = match st {
            Step::Row(x, ys) => {
                circ.row(*x).iter().filter(|e| !ys.contains(&e.y)).for_each(|e| read(e.y, &mut lv));
                ys.clone()
            }
            Step::Bits(b) => {
                read(aux.bits[*b].y, &mut lv);
                aux.bits[*b].dst.iter().flatten().copied().collect()
            }
            Step::BOut(b) => {
                read(aux.bout[*b].y, &mut lv);
                vec![aux.bout[*b].d]
            }
            Step::Sponge(i) => {
                let l = aux.link?;
                l.xsrc[*i].iter().flatten().for_each(|&c| read(c, &mut lv));
                if *i > 0 && l.cont[r3core::layout::SPLIT + i] {
                    lv = lv.max(level[*sponge_at.get(&(i - 1))?] + 1);
                }
                sponge_at.insert(*i, k);
                l.xal[*i].iter().chain(&l.yal[*i]).map(|&(_, a)| a).collect()
            }
            Step::Csum(c) => {
                aux.csum[*c].bd.iter().for_each(|&b| read(b, &mut lv));
                aux.csum[*c].outputs().collect()
            }
            Step::Readd(r) => {
                let (a, v) = aux.readd?.pairs[*r];
                read(a, &mut lv);
                vec![v]
            }
        };
        // a row reading its own `OUT` word at A or B reads it unwritten (zero), in any order
        level[k] = lv;
        for w in writes {
            if def.insert(w, k as u32).is_some() {
                return None;
            }
        }
    }
    let n = level.iter().max().map_or(0, |&m| m as usize + 1);
    let mut ser: Vec<Vec<u32>> = vec![Vec::new(); n];
    let mut prows: Vec<Vec<u32>> = vec![Vec::new(); n];
    let mut pbits: Vec<Vec<u32>> = vec![Vec::new(); n];
    let mut pbout: Vec<Vec<u32>> = vec![Vec::new(); n];
    for (k, st) in plan.iter().enumerate() {
        let lv_i = level[k] as usize;
        match *st {
            Step::Row(..) if fast.get(k).is_some_and(|f| !matches!(f.solve, Solve::Slow)) => {
                prows[lv_i].push(k as u32);
            }
            Step::Bits(b) => pbits[lv_i].push(b as u32),
            Step::BOut(b) => pbout[lv_i].push(b as u32),
            _ => ser[lv_i].push(k as u32),
        }
    }
    let par_rs = RowStream {
        ones: Vec::with_capacity(rs.ones.len()),
        ys: Vec::with_capacity(rs.ys.len()),
        others: Vec::with_capacity(rs.others.len()),
        coefs: rs.coefs.clone(),
    };
    let mut lv = Levels {
        levels: Vec::with_capacity(n),
        serial: Vec::new(),
        par_rows: Vec::with_capacity(plan.len()),
        par_bits: Vec::new(),
        par_bout: Vec::new(),
        par_rs,
    };
    for (((s, pr), pb), po) in ser.into_iter().zip(prows).zip(pbits).zip(pbout) {
        let s0 = lv.serial.len() as u32;
        let r0 = lv.par_rows.len() as u32;
        let b0 = lv.par_bits.len() as u32;
        let o0 = lv.par_bout.len() as u32;
        lv.serial.extend(s);
        for k in pr {
            let f = fast[k as usize];
            let one_lo = lv.par_rs.ones.len() as u32;
            lv.par_rs.ones.extend_from_slice(&rs.ones[f.one_lo as usize..f.one_hi as usize]);
            let one_hi = lv.par_rs.ones.len() as u32;
            let y_lo = lv.par_rs.ys.len() as u32;
            lv.par_rs.ys.extend_from_slice(&rs.ys[f.y_lo as usize..f.y_hi as usize]);
            let y_hi = lv.par_rs.ys.len() as u32;
            let oth_lo = lv.par_rs.others.len() as u32;
            let m0_len = f.oth_m0 - f.oth_lo;
            let m1_len = f.oth_m1 - f.oth_lo;
            lv.par_rs.others.extend_from_slice(&rs.others[f.oth_lo as usize..f.oth_hi as usize]);
            let oth_hi = lv.par_rs.others.len() as u32;
            lv.par_rows.push(RowFast {
                x: f.x,
                y0: f.y0,
                y1: f.y1,
                one_lo,
                one_hi,
                y_lo,
                y_hi,
                oth_lo,
                oth_m0: oth_lo + m0_len,
                oth_m1: oth_lo + m1_len,
                oth_hi,
                solve: f.solve,
            });
        }
        lv.par_bits.extend(pb);
        lv.par_bout.extend(po);
        lv.levels.push(Level {
            serial: (s0, lv.serial.len() as u32),
            par_rows: (r0, lv.par_rows.len() as u32),
            par_bits: (b0, lv.par_bits.len() as u32),
            par_bout: (o0, lv.par_bout.len() as u32),
        });
    }
    Some(lv)
}

/// Dev (R7): the `X` cells a non-strict solve defines (for checks when the witness fails).
pub fn x_writes_dev(circ: &Circuit, stack: &[F64], pub_words: &[u64], link: &SpongeLink) -> Vec<(usize, F64)> {
    let readd = readd_link(circ, stack);
    let aux = Aux { bits: crate::circuit::aux_bits_of(circ), bout: crate::circuit::bout_of(circ), link: Some(link), csum: crate::circuit::csum_of(circ), readd: readd.as_ref() };
    solve_z(circ, crate::circuit::pow_bits_of(circ), aux, stack, pub_words, false).map(|r| r.2).unwrap_or_default()
}

/// Dev (R7): every violated slot of the relation on `stack`/`pub_words` (the first 40 in full: each entry's matrix,
/// word, region, index in it, value, and the `OUT` row defining it, if any), and the rows whose solution is not in
/// `K`.
pub fn diagnose(circ: &Circuit, stack: &[F64], pub_words: &[u64], link: Option<SpongeLink>) -> String {
    use std::fmt::Write;
    let pow = crate::circuit::pow_bits_of(circ);
    let mut s = String::new();
    let bits = crate::circuit::aux_bits_of(circ);
    let readd = readd_link(circ, stack);
    let aux = Aux { bits, bout: crate::circuit::bout_of(circ), link: link.as_ref(), csum: crate::circuit::csum_of(circ), readd: readd.as_ref() };
    let (z, not_k, _) = match solve_z(circ, pow, aux, stack, pub_words, false) {
        Ok(v) => v,
        Err(e) => return format!("diagnose: {e:?}"),
    };
    let def: std::collections::HashMap<u32, u32> = circ.outs.iter().map(|&(x, y)| (y, x)).collect();
    let bitw: std::collections::HashMap<u32, u32> =
        bits.iter().flat_map(|b| b.dst.iter().flatten().map(move |&d| (d, b.y))).chain(aux.bout.iter().map(|b| (b.d, b.y))).collect();
    writeln!(s, "diagnose: {} rows not in K: {:?}", not_k.len(), &not_k[..not_k.len().min(20)]).unwrap();
    if let Some(l) = aux.link {
        let al: usize = l.xal.iter().map(|v| v.len()).sum();
        let lanes: std::collections::BTreeSet<(usize, usize)> = l.xal.iter().enumerate().flat_map(|(i, v)| v.iter().map(move |&(ln, _)| (i, ln))).collect();
        let src = l.xsrc.iter().map(|a| a.iter().flatten().count()).sum::<usize>();
        let nosrc: Vec<(usize, usize)> = lanes.iter().copied().filter(|&(i, ln)| l.xsrc[i][ln].is_none()).collect();
        let yal: usize = l.yal.iter().map(|v| v.len()).sum();
        writeln!(s, "diagnose: link: {al} X alias words on {} cells, {src} cells with a copy source, {} aliased cells without one (first {:?}); {yal} Y alias words", lanes.len(), nosrc.len(), &nosrc[..nosrc.len().min(12)]).unwrap();
    }
    let mut bad = Vec::new();
    let mut i = 0;
    while i < circ.ents.len() {
        let x = circ.ents[i].x;
        let mut v = [F128::ZERO; 4];
        while i < circ.ents.len() && circ.ents[i].x == x {
            let e = &circ.ents[i];
            v[e.o as usize] += e.c.mul_base(z[e.y as usize]);
            i += 1;
        }
        if !(v[0] * v[1] + v[2] + v[3]).is_zero() {
            bad.push(x);
        }
    }
    writeln!(s, "diagnose: {} violated slots; first {:?}", bad.len(), &bad[..bad.len().min(60)]).unwrap();
    // the accumulator tie (rows reading `HDR.accIn`'s `PUB` lanes 15 … 102)
    let acc = 15..15 + 2 * (crate::circuit::PHI_VARS + 1);
    let pubs: Vec<_> = circ.regs_of(Src::Pub).copied().collect();
    let mut tie: Vec<u32> = circ
        .ents
        .iter()
        .filter(|e| pubs.iter().any(|r| (r.base..r.base + r.len()).contains(&(e.y as usize)) && acc.contains(&(e.y as usize - r.base))))
        .map(|e| e.x)
        .collect();
    tie.dedup();
    let tie_bad: Vec<u32> = tie.iter().copied().filter(|x| bad.binary_search(x).is_ok()).collect();
    writeln!(s, "diagnose: accIn tie rows {}, violated {} {:?}", tie.len(), tie_bad.len(), &tie_bad[..tie_bad.len().min(10)]).unwrap();
    let show = |s: &mut String, x: u32, ind: &str| {
        for e in circ.row(x) {
            let (src, k) = circ.src_of(e.y as usize).map_or(("none".to_string(), 0), |(r, k)| (r.name().to_string(), k));
            writeln!(s, "{ind}o{} y {} c ({:#x},{:#x}) {src}[{k}] = {:#018x}", e.o, e.y, e.c.c0, e.c.c1, z[e.y as usize].0).unwrap();
        }
    };
    for &x in bad.iter().take(12) {
        writeln!(s, "slot {x} (defining rows of its OUT words):").unwrap();
        for e in circ.row(x) {
            if let Some(&r) = def.get(&e.y) {
                writeln!(s, "  word {} <- row {r}:", e.y).unwrap();
                show(&mut s, r, "    ");
            }
        }
    }
    for &x in bad.iter().take(40) {
        writeln!(s, "slot {x}:").unwrap();
        for e in circ.row(x) {
            let (src, k) = circ.src_of(e.y as usize).map_or(("none".to_string(), 0), |(r, k)| (r.name().to_string(), k));
            let pw = pow.iter().any(|p| (p.bw..p.bw + p.nb).contains(&(e.y as usize)));
            writeln!(
                s,
                "  o{} y {} c ({:#x},{:#x}) {src}[{k}] = {:#018x}{}{}{}",
                e.o,
                e.y,
                e.c.c0,
                e.c.c1,
                z[e.y as usize].0,
                def.get(&e.y).map_or(String::new(), |r| format!(" (OUT row {r})")),
                if pw { " (pow bit)" } else { "" },
                bitw.get(&e.y).map_or(String::new(), |y| format!(" (bit of {y})"))
            )
            .unwrap();
        }
    }
    s
}

/// A step of the witness: an `OUT` row with its words, or a BITS aux row (its index).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Row(u32, Vec<u32>),
    Bits(usize),
    BOut(usize),
    /// The link's sponge row `split + i` ([`SpongeLink`]).
    Sponge(usize),
    /// A `CSUM` line.
    Csum(usize),
    /// A mini-bus read row's value ([`Readd`]).
    Readd(usize),
}

/// The defining rows with their `OUT` words (in the blob's order within a row), ordered so that every row comes
/// after the rows defining the words it reads (Kahn's algorithm, ties in the blob's order: deterministic).
/// `Err(Cycle)` if the definitions are cyclic.
pub fn solve_order(circ: &Circuit) -> Result<Vec<(u32, Vec<u32>)>, WitnessError> {
    Ok(solve_plan(circ, &[])?
        .into_iter()
        .map(|s| match s {
            Step::Row(x, ys) => (x, ys),
            _ => unreachable!(),
        })
        .collect())
}

/// [`solve_order`] with the BITS aux rows as steps too: a BITS row after the step defining its source word, a row
/// after the BITS rows defining the bit words it reads. Ties: rows in the blob's order, then the BITS rows in
/// theirs.
pub fn solve_plan(circ: &Circuit, bits: &[AuxBits]) -> Result<Vec<Step>, WitnessError> {
    solve_plan_aux(circ, Aux { bits, bout: &[], link: None, csum: &[], readd: None })
}

/// [`solve_plan`] with `BOUT` lines as steps too (after the BITS rows on ties).
pub fn solve_plan_aux(circ: &Circuit, aux: Aux) -> Result<Vec<Step>, WitnessError> {
    let (bits, bout) = (aux.bits, aux.bout);
    use std::collections::{BTreeSet, HashMap};
    let mut steps: Vec<Step> = Vec::new();
    let mut at: HashMap<u32, usize> = HashMap::new();
    let read_vals: std::collections::HashSet<u32> = aux.readd.map_or_else(Default::default, |r| r.pairs.iter().map(|p| p.1).collect());
    // a row whose OUT word is a read value keeps its relation: it defines its own W word instead (the copy rows'
    // difference word, 0 on unpadded rows and gated off on padded ones), if that word has no other definer
    let mut defined: std::collections::HashSet<u32> = circ.outs.iter().map(|o| o.1).collect();
    defined.extend(aux.bits.iter().flat_map(|b| b.dst.iter().flatten().copied()));
    defined.extend(aux.bout.iter().map(|b| b.d));
    defined.extend(aux.csum.iter().flat_map(|c| c.outputs().collect::<Vec<_>>()));
    defined.extend(read_vals.iter().copied());
    let defined = std::cell::RefCell::new(defined);
    let retarget = |x: u32, y: u32| -> Option<u32> {
        if !read_vals.contains(&y) {
            return Some(y);
        }
        let ws: Vec<u32> = circ.row(x).iter().filter(|e| e.o == 3 && e.y != y && matches!(circ.src_of(e.y as usize), Some((Src::Com, _)))).map(|e| e.y).collect();
        (ws.len() == 1 && defined.borrow_mut().insert(ws[0])).then(|| ws[0])
    };
    let outs: Vec<(u32, u32)> = circ.outs.iter().filter_map(|&(x, y)| retarget(x, y).map(|w| (x, w))).collect();
    for &(x, y) in &outs {
        let k = *at.entry(x).or_insert_with(|| {
            steps.push(Step::Row(x, Vec::new()));
            steps.len() - 1
        });
        if let Step::Row(_, ys) = &mut steps[k] {
            ys.push(y);
        }
    }
    steps.extend((0..bits.len()).map(Step::Bits));
    steps.extend((0..bout.len()).map(Step::BOut));
    let n_link = aux.link.map_or(0, |l| l.xsrc.len());
    let sp0 = steps.len();
    steps.extend((0..n_link).map(Step::Sponge));
    steps.extend((0..aux.csum.len()).map(Step::Csum));
    steps.extend((0..aux.readd.map_or(0, |r| r.pairs.len())).map(Step::Readd));
    let mut def: HashMap<u32, usize> = HashMap::new();
    for (k, st) in steps.iter().enumerate() {
        match st {
            Step::Row(_, ys) => ys.iter().for_each(|&y| assert!(def.insert(y, k).is_none(), "word {y} defined twice")),
            Step::Bits(b) => bits[*b].dst.iter().flatten().for_each(|&d| assert!(def.insert(d, k).is_none(), "word {d} defined twice")),
            Step::BOut(b) => assert!(def.insert(bout[*b].d, k).is_none(), "word {} defined twice", bout[*b].d),
            Step::Sponge(i) => {
                let l = aux.link.unwrap();
                l.xal[*i].iter().chain(&l.yal[*i]).for_each(|&(_, a)| _ = def.insert(a, k));
            }
            Step::Csum(c) => aux.csum[*c].outputs().for_each(|d| assert!(def.insert(d, k).is_none(), "word {d} defined twice")),
            Step::Readd(r) => {
                let v = aux.readd.unwrap().pairs[*r].1;
                assert!(def.insert(v, k).is_none(), "word {v} defined twice");
            }
        }
    }
    let mut indeg = vec![0usize; steps.len()];
    let mut users: Vec<Vec<usize>> = vec![Vec::new(); steps.len()];
    for (k, st) in steps.iter().enumerate() {
        let mut deps: Vec<usize> = match st {
            Step::Row(x, _) => circ.row(*x).iter().filter_map(|e| def.get(&e.y).copied()).filter(|&d| d != k).collect(),
            Step::Bits(b) => def.get(&bits[*b].y).copied().into_iter().filter(|&d| d != k).collect(),
            Step::BOut(b) => def.get(&bout[*b].y).copied().into_iter().filter(|&d| d != k).collect(),
            Step::Sponge(i) => {
                let l = aux.link.unwrap();
                let r = r3core::layout::SPLIT + i;
                let mut d: Vec<usize> = l.xsrc[*i].iter().flatten().filter_map(|c| def.get(c).copied()).collect();
                if *i > 0 && l.cont[r] {
                    d.push(sp0 + i - 1);
                }
                d.retain(|&x| x != k);
                d
            }
            Step::Csum(c) => aux.csum[*c].bd.iter().filter_map(|b| def.get(b).copied()).filter(|&d| d != k).collect(),
            Step::Readd(r) => def.get(&aux.readd.unwrap().pairs[*r].0).copied().into_iter().filter(|&d| d != k).collect(),
        };
        deps.sort_unstable();
        deps.dedup();
        indeg[k] = deps.len();
        for d in deps {
            users[d].push(k);
        }
    }
    // ready steps by position (rows in blob order first, then BITS rows)
    let mut ready: BTreeSet<usize> = (0..steps.len()).filter(|&k| indeg[k] == 0).collect();
    let mut order = Vec::with_capacity(steps.len());
    while let Some(k) = ready.pop_first() {
        order.push(k);
        for &u in &users[k] {
            indeg[u] -= 1;
            if indeg[u] == 0 {
                ready.insert(u);
            }
        }
    }
    if order.len() != steps.len() {
        return Err(WitnessError::Cycle);
    }
    let mut steps: Vec<Option<Step>> = steps.into_iter().map(Some).collect();
    Ok(order.into_iter().map(|k| steps[k].take().unwrap()).collect())
}

/// `Σ_i c_i·y_i = v` with `y_i ∈ K`: one unknown (`v/c_0` must be in `K`) or two (a 2×2 system over `K` on the
/// coordinates `c₀ + c₁·y`; `c_0`, `c_1` must be `K`-independent).
pub fn solve_k(c: &[F128], v: F128) -> Option<Vec<F64>> {
    match c {
        [c0] => (v * c0.inv()).as_base().map(|k| vec![k]),
        [ca, cb] => {
            let (a0, a1, b0, b1, v0, v1) = (F64(ca.c0), F64(ca.c1), F64(cb.c0), F64(cb.c1), F64(v.c0), F64(v.c1));
            let det = a0 * b1 + a1 * b0;
            if det.is_zero() {
                return None;
            }
            let di = det.inv();
            Some(vec![(v0 * b1 + v1 * b0) * di, (a0 * v1 + a1 * v0) * di])
        }
        _ => None,
    }
}

/// `(M_o z)(x)` for `o < 4`, every slot (`2^20` values each).
pub fn mat_z(circ: &Circuit, z: &[F64]) -> [Vec<F128>; 4] {
    let mut m: [Vec<F128>; 4] = std::array::from_fn(|_| vec![F128::ZERO; 1 << X_VARS]);
    for e in &circ.ents {
        m[e.o as usize][e.x as usize] += e.c.mul_base(z[e.y as usize]);
    }
    m
}

/// The first slot where `A·B + C ≠ 0` (Lean `WiringRelE`), if any.
pub fn first_violation(circ: &Circuit, z: &[F64]) -> Option<u32> {
    let mut i = 0;
    while i < circ.ents.len() {
        let x = circ.ents[i].x;
        let mut v = [F128::ZERO; 4];
        while i < circ.ents.len() && circ.ents[i].x == x {
            let e = &circ.ents[i];
            v[e.o as usize] += e.c.mul_base(z[e.y as usize]);
            i += 1;
        }
        if !(v[0] * v[1] + v[2] + v[3]).is_zero() {
            return Some(x);
        }
    }
    None
}

/// `mem-reuse`: [`first_violation`] on the pool. The entries are cut into chunks at row boundaries (`ents` is sorted
/// by `x`, so each chunk holds whole rows, the groups [`first_violation`] forms); each chunk reports its first
/// violating row and the lowest chunk's wins: the same answer.
pub fn first_violation_par(circ: &Circuit, z: &[F64]) -> Option<u32> {
    let ents = &circ.ents;
    let n = ents.len();
    let chunks = (4 * parallel::num_threads()).max(1);
    let cut = |k: usize| {
        let mut i = n * k / chunks;
        while i > 0 && i < n && ents[i].x == ents[i - 1].x {
            i += 1;
        }
        i
    };
    let found = parallel::map_collect(chunks, |k| {
        let (mut i, end) = (cut(k), cut(k + 1));
        while i < end {
            let x = ents[i].x;
            let mut v = [F128::ZERO; 4];
            while i < end && ents[i].x == x {
                let e = &ents[i];
                v[e.o as usize] += e.c.mul_base(z[e.y as usize]);
                i += 1;
            }
            if !(v[0] * v[1] + v[2] + v[3]).is_zero() {
                return Some(x);
            }
        }
        None
    });
    found.into_iter().flatten().next()
}

/// What [`acc_tie_probe`] found.
#[derive(Debug)]
pub struct TieProbe {
    /// Rows reading a `PUB` word of `HDR.accIn` (lanes 15 … 102): the circuit's accumulator tie (CD's `qacc6`).
    pub tie_rows: usize,
    /// The witness on the honest header.
    pub honest: Result<(), WitnessError>,
    /// The witness with `accIn.pt[0]` and with `accIn.y` altered (one lane bit each).
    pub tampered: [Result<(), WitnessError>; 2],
}

/// Dev: the accumulator tie on a node stack (`b = 1`): the rows that read `accIn`, the witness on `hdr`, and on
/// `hdr` with `accIn` altered (a node whose `accIn` is not the child's `accOut` must have no witness). Works on
/// copies of the stack.
pub fn acc_tie_probe(circ: &Circuit, stack: &[F64], hdr: &[u8]) -> TieProbe {
    const ACC_LANES: std::ops::Range<usize> = 15..15 + 2 * (crate::circuit::PHI_VARS + 1);
    let pub_regs: Vec<_> = circ.regs_of(Src::Pub).copied().collect();
    let reads_acc = |y: usize| pub_regs.iter().any(|r| (r.base..r.base + r.len()).contains(&y) && ACC_LANES.contains(&(y - r.base)));
    let mut rows: Vec<u32> = circ.ents.iter().filter(|e| reads_acc(e.y as usize)).map(|e| e.x).collect();
    rows.dedup();
    let run = |h: &[u8]| {
        let mut s = stack.to_vec();
        witness(circ, &mut s, &pub_lanes(h)).map(|_| ())
    };
    let honest = run(hdr);
    let tamper = |lane: usize| {
        let mut h = hdr.to_vec();
        h[8 * lane] ^= 1;
        run(&h)
    };
    TieProbe { tie_rows: rows.len(), honest, tampered: [tamper(ACC_LANES.start), tamper(ACC_LANES.end - 2)] }
}

#[cfg(test)]
mod pack20_sums_other_tests {
    use super::*;

    fn next_u64(seed: &mut u64) -> u64 {
        *seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = *seed;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[test]
    fn pack20_sums_other_class_split_matches_baseline() {
        let mut seed = 0x20_0093_C1u64;
        let z: Vec<F64> = (0..1024).map(|_| F64(next_u64(&mut seed))).collect();
        let mut rs = RowStream::default();
        for i in 0..64 {
            let c0 = next_u64(&mut seed);
            let c1 = if i % 3 == 0 { 0 } else { next_u64(&mut seed) };
            rs.coefs.push([c0, 0, c1, 0]);
        }
        // Test both o==2-only rows and mixed o in {0, 1, 2} rows across odd & even lengths 0..=67.
        for mixed in [false, true] {
            for len in 0..=67usize {
                rs.others.clear();
                let mut buckets: [Vec<u64>; 3] = [Vec::new(), Vec::new(), Vec::new()];
                for _ in 0..len {
                    let y = (next_u64(&mut seed) as usize) % z.len();
                    let o = if mixed { (next_u64(&mut seed) as usize) % 3 } else { 2 };
                    let ci = (next_u64(&mut seed) as usize) % rs.coefs.len();
                    let packed = (y as u64) | ((o as u64) << 21) | ((ci as u64) << 23);
                    buckets[o].push(packed);
                }
                let lo = 0u32;
                rs.others.extend_from_slice(&buckets[0]);
                let m0 = rs.others.len() as u32;
                rs.others.extend_from_slice(&buckets[1]);
                let m1 = rs.others.len() as u32;
                rs.others.extend_from_slice(&buckets[2]);
                let hi = rs.others.len() as u32;

                let base = unsafe { rs.sums_other(&rs.others[lo as usize..hi as usize], z.as_ptr()) };
                let fast = [
                    if lo < m0 { unsafe { rs.sum_other_class(&rs.others[lo as usize..m0 as usize], z.as_ptr()) } } else { F128::ZERO },
                    if m0 < m1 { unsafe { rs.sum_other_class(&rs.others[m0 as usize..m1 as usize], z.as_ptr()) } } else { F128::ZERO },
                    if m1 < hi { unsafe { rs.sum_other_class(&rs.others[m1 as usize..hi as usize], z.as_ptr()) } } else { F128::ZERO },
                ];
                assert_eq!(fast, base, "sums_other mismatch mixed={mixed} len={len}");
            }
        }
    }
}
