//! Two levels of reusable sparse tiles for Φ_Q.
//!
//! Split x and y into low, middle and high bits. First intern the exact
//! (low x, low y, coefficient) patterns within a tile. Then intern the
//! (middle x, middle y, tile) patterns within each larger tile. Only
//! the high coordinates and the selector depend on the placement of
//! a larger tile. All keys describe the public circuit. The field values
//! at the current challenges are computed from scratch on every call.

use super::{Ent, PHI_VARS, SEL_BITS, X_VARS, Y_VARS};
use primitives::field::{F64, F64x8, F128, F128x8, Prod8};
use std::collections::HashMap;

const XL: usize = 5;
const YL: usize = 6;
const XM: usize = 5;
const YM: usize = 5;
const XH: usize = X_VARS - XL - XM;
const YH: usize = Y_VARS - YL - YM;
const X: usize = SEL_BITS;
const Y: usize = X + X_VARS;
const _: () = assert!(
    SEL_BITS == 2 && X_VARS == 20 && Y_VARS == 21 && XL + YL <= 16 && XM + YM <= 16 && XH <= 16 && YH + SEL_BITS <= 16
);

/// End offsets into consecutive runs of coefficient 1, Y and other scalars.
/// The two simple cases share one array of local offsets.
#[derive(Clone, Copy, Default)]
struct Low {
    start: u32,
    y: u32,
    end: u32,
    first: u32,
    last: u32,
}

#[derive(Clone, Default)]
pub(super) struct PhiPlan {
    low: Vec<Low>,
    slots: Vec<u16>,
    other: Vec<(F128, u32, u32)>,
    // Each middle tile has a contiguous range of individual products
    // followed logically by a range of products sharing one low factor.
    mid: Vec<(u32, u32, u32, u32)>,
    runs: Vec<(u32, u32, u32)>,
    positions: Vec<u16>,
    children: Vec<(u32, u16)>,
    top: Vec<(u32, u16, u16)>,
}

#[inline]
fn offset(x: u32, y: u32, u: usize, v: usize) -> u16 {
    (((x & ((1 << u) - 1)) << v) | (y & ((1 << v) - 1))) as u16
}

impl PhiPlan {
    // Identical low tiles can be shared even across different selectors.
    fn push_low(&mut self, t: &[(u16, F128)]) -> u32 {
        let begin = self.slots.len();
        for &(xy, c) in t {
            if c == F128::ONE {
                self.slots.push(xy);
            }
        }
        let y = self.slots.len();
        for &(xy, c) in t {
            if c == F128::Y {
                self.slots.push(xy);
            }
        }
        let end = self.slots.len();
        let first = self.other.len();
        let mut rest: Vec<_> =
            t.iter().filter_map(|&(xy, c)| (c != F128::ONE && c != F128::Y).then_some((c.c0, c.c1, xy))).collect();
        rest.sort_unstable();
        for g in rest.chunk_by(|a, b| a.0 == b.0 && a.1 == b.1) {
            let a = self.slots.len();
            self.slots.extend(g.iter().map(|t| t.2));
            self.other.push((F128::new(g[0].0, g[0].1), a as u32, self.slots.len() as u32));
        }
        let idx = self.low.len();
        self.low.push(Low {
            start: begin as u32,
            y: y as u32,
            end: end as u32,
            first: first as u32,
            last: self.other.len() as u32,
        });
        idx as u32
    }

    pub(super) fn new(ents: &[Ent]) -> Self {
        assert!(ents.len() <= u32::MAX as usize);
        let mut plan = Self::default();
        let mut flat = Vec::with_capacity(ents.len());
        for e in ents {
            assert!(e.o < 1 << SEL_BITS && e.x < 1 << X_VARS && e.y < 1 << Y_VARS);
            let x = e.x >> XL;
            let y = e.y >> YL;
            let hi = ((((e.o as u64) << XH) | (x as u64 >> XM)) << YH) | (y as u64 >> YM);
            let mi = offset(x, y, XM, YM);
            flat.push(((hi << (XM + YM)) | mi as u64, offset(e.x, e.y, XL, YL), e.c));
        }
        flat.sort_unstable_by_key(|e| (e.0, e.1));
        let mut seen = HashMap::new();
        let mut regions = Vec::new();
        let mut values = Vec::new();
        for t in flat.chunk_by(|a, b| a.0 == b.0) {
            values.clear();
            // Combine repeated entries at one coordinate in the field.
            for g in t.chunk_by(|a, b| a.1 == b.1) {
                let c: F128 = g.iter().map(|e| e.2).sum();
                if !c.is_zero() {
                    values.push((g[0].1, c));
                }
            }
            if values.is_empty() {
                continue;
            }
            let id = match seen.get(&values) {
                Some(&id) => id,
                None => {
                    let id = plan.push_low(&values);
                    seen.insert(values.clone(), id);
                    id
                }
            };
            regions.push((t[0].0 >> (XM + YM), id, (t[0].0 as usize % (1 << (XM + YM))) as u16));
        }
        drop(flat);
        drop(seen);
        let mut mids = HashMap::new();
        let mut key = Vec::new();
        for region in regions.chunk_by(|a, b| a.0 == b.0) {
            key.clear();
            key.extend(region.iter().map(|e| (e.1, e.2)));
            key.sort_unstable();
            let id = match mids.get(&key) {
                Some(&id) => id,
                None => {
                    let id = plan.mid.len() as u32;
                    let start = plan.children.len() as u32;
                    // The interning key is already sorted by low tile. Combine
                    // products with a shared low factor at evaluation time.
                    let first = plan.runs.len() as u32;
                    for group in key.chunk_by(|a, b| a.0 == b.0) {
                        if group.len() < 2 {
                            plan.children.extend_from_slice(group);
                        } else {
                            let begin = plan.positions.len() as u32;
                            plan.positions.extend(group.iter().map(|&(_, j)| j));
                            plan.runs.push((group[0].0, begin, plan.positions.len() as u32));
                        }
                    }
                    plan.mid.push((start, plan.children.len() as u32, first, plan.runs.len() as u32));
                    mids.insert(key.clone(), id);
                    id
                }
            };
            let code = region[0].0 as usize;
            let x = (code >> YH) % (1 << XH);
            let y = (code % (1 << YH)) | ((code >> (XH + YH)) << YH);
            plan.top.push((id, x as u16, y as u16));
        }
        plan.top.sort_unstable();
        plan
    }

    #[inline]
    fn eval_low(&self, t: &Low, w: &[F128x8]) -> F128x8 {
        let sum = |a: u32, b: u32| {
            self.slots[a as usize..b as usize].iter().fold(F128x8::splat(F128::ZERO), |s, &i| s + w[i as usize])
        };
        let mut v = sum(t.start, t.y);
        if t.y < t.end {
            v = v + sum(t.y, t.end).mul_by_y();
        }
        if t.first < t.last {
            let mut acc = Prod8::ZERO;
            for &(c, i, j) in &self.other[t.first as usize..t.last as usize] {
                let z = sum(i, j);
                if c.c1 == 0 {
                    acc ^= z.mul_base_unreduced(F64x8::splat(F64(c.c0)));
                } else if c.c0 == 0 {
                    acc ^= z.mul_by_y().mul_base_unreduced(F64x8::splat(F64(c.c1)));
                } else {
                    acc ^= z.mul_unreduced(F128x8::splat(c));
                }
            }
            v = v + acc.reduce_lanes();
        }
        v
    }

    /// `top` entries `[a, b)` (whole groups of one middle tile), each group's middle tile evaluated in place: every
    /// middle tile heads exactly one group, so it is evaluated once.
    fn eval_top_range(&self, tab: &Tabs, low: &[F128x8], a: usize, b: usize) -> F128x8 {
        let mut total = Prod8::ZERO;
        for g in self.top[a..b].chunk_by(|a, b| a.0 == b.0) {
            let mut high = Prod8::ZERO;
            for &(_, x, y) in g {
                high ^= tab.x[x as usize].mul_unreduced(tab.y[y as usize]);
            }
            let mid = self.eval_mid_lanes(self.mid[g[0].0 as usize], &tab.mi, low);
            total ^= mid.mul_unreduced(high.reduce_lanes());
        }
        total.reduce_lanes()
    }

    #[inline]
    fn eval_mid_lanes(&self, (a, b, first, last): (u32, u32, u32, u32), w: &[F128x8], low: &[F128x8]) -> F128x8 {
        let mut acc = Prod8::ZERO;
        for &(i, j) in &self.children[a as usize..b as usize] {
            acc ^= low[i as usize].mul_unreduced(w[j as usize]);
        }
        // Distribute the common low value over the exact sum of the
        // middle weights. There are no cross-lane reductions.
        for &(i, begin, end) in &self.runs[first as usize..last as usize] {
            let indices = &self.positions[begin as usize..end as usize];
            let weight = indices[1..].iter().fold(w[indices[0] as usize], |s, &j| s + w[j as usize]);
            acc ^= low[i as usize].mul_unreduced(weight);
        }
        acc.reduce_lanes()
    }

    /// `balanced-phi`: was one task per vector of eight points (five tasks for §6.4a's 40 points, so two rounds on
    /// four or eight threads). Now three dispatches with `PARTS` tasks per vector each: the tables, the low tiles
    /// (split by slot count), and the middle tiles with their top groups (split by child count). Every value is a
    /// sum of the same exact field products (`F128` addition is XOR), so every result is the same element.
    pub(super) fn eval(&self, pts: &[Vec<F128>]) -> Vec<F128> {
        const PARTS: usize = 64;
        let n = pts.len();
        let nv = n.div_ceil(8);
        if nv == 0 {
            return Vec::new();
        }
        // the four `eq` tables of each vector, one task each
        let mut tabs: Vec<Tabs> = {
            // Issue longer tables first. At this split high Y has
            // 4096 entries per group, low has 2048, and the others 1024.
            let mut parts = parallel::map_collect(4 * nv, |k| {
                let start = (k % nv) * 8;
                Tabs::table(&pts[start..n.min(start + 8)], [3, 0, 1, 2][k / nv])
            });
            (0..nv).map(|j| Tabs {
                lo: std::mem::take(&mut parts[nv + j]),
                mi: std::mem::take(&mut parts[2 * nv + j]),
                x: std::mem::take(&mut parts[3 * nv + j]),
                y: std::mem::take(&mut parts[j]),
            }).collect()
        };
        // low tiles: tile `i` owns slots `[low[i].start, low[i+1].start)`
        let n_low = self.low.len();
        // Slot counts alone underweight tiles with many nontrivial
        // coefficients. Include a fixed cost per tile and a mixed-product
        // cost per coefficient group. Each prefix is monotone, so cuts
        // still partition every complete tile exactly once.
        let work = self.slots.len() + 6 * self.other.len() + 5 * n_low;
        let low_cut: [usize; PARTS + 1] = std::array::from_fn(|p| {
            if p == 0 { return 0; }
            if p == PARTS { return n_low; }
            let (mut lo, mut hi) = (0, n_low);
            while lo < hi {
                let i = (lo + hi) / 2;
                let t = &self.low[i];
                let prefix = t.start as usize + 6 * t.first as usize + 5 * i;
                if prefix * PARTS < work * p { lo = i + 1; } else { hi = i; }
            }
            lo
        });
        // Use the spare capacity as MaybeUninit until the workers have joined.
        // The cuts refer to complete low tiles within each vector.
        let len = nv * n_low;
        // Keep the eight values in their SIMD representation across the two
        // dispatches. On v4 this avoids reordering their even and odd lanes.
        let mut low = Vec::<F128x8>::with_capacity(len);
        let mut spare = &mut low.spare_capacity_mut()[..len];
        let mut jobs = Vec::with_capacity(nv * PARTS);
        for _ in 0..nv {
            for cut in low_cut.windows(2) {
                let (dst, rest) = spare.split_at_mut(cut[1] - cut[0]);
                jobs.push(dst);
                spare = rest;
            }
        }
        assert!(spare.is_empty());
        parallel::chunks_mut(&mut jobs, 1, |k, job| {
            let (j, p) = (k / PARTS, k % PARTS);
            let w = &tabs[j].lo;
            for (i, d) in job[0].iter_mut().enumerate() {
                d.write(self.eval_low(&self.low[low_cut[p] + i], w));
            }
        });
        // SAFETY: the jobs partition exactly len slots and each worker wrote
        // every slot of its slice. A panicking dispatch never reaches this point.
        unsafe { low.set_len(len) };
        // Split by the number of remaining products. Both lists are in middle-id order.
        let n_mid = self.mid.len();
        let total_children = self.children.len() + self.runs.len();
        let mid_cut: Vec<usize> =
            (0..=PARTS).map(|p| if p == PARTS { n_mid } else { self.mid.partition_point(|m| (m.0 as usize + m.2 as usize) * PARTS < total_children * p) }).collect();
        let top_cut: Vec<usize> = mid_cut.iter().map(|&id| self.top.partition_point(|t| (t.0 as usize) < id)).collect();
        let parts = parallel::map_collect(nv * PARTS, |k| {
            let (j, p) = (k / PARTS, k % PARTS);
            self.eval_top_range(&tabs[j], &low[j * n_low..(j + 1) * n_low], top_cut[p], top_cut[p + 1])
        });
        tabs.clear();
        let mut out = Vec::with_capacity(8 * nv);
        for j in 0..nv {
            let v = parts[j * PARTS..(j + 1) * PARTS].iter().fold(F128x8::splat(F128::ZERO), |a, &b| a + b);
            out.extend(v.to_array());
        }
        out.truncate(n);
        out
    }
}

struct Tabs {
    lo: Vec<F128x8>,
    mi: Vec<F128x8>,
    x: Vec<F128x8>,
    y: Vec<F128x8>,
}

impl Tabs {
    /// The `eq` table `which` of eight points (0 `lo`: low `y` and `x` bits, 1 `mi`: middle bits, 2 `x`: high `x` bits, 3 `y`: high `y` bits and the selector).
    fn table(pts: &[Vec<F128>], which: usize) -> Vec<F128x8> {
        assert!(pts.iter().all(|p| p.len() == PHI_VARS));
        let eq = |a: std::ops::Range<usize>, b: std::ops::Range<usize>| {
            let mut table = vec![F128x8::splat(F128::ZERO); 1usize << (a.len() + b.len())];
            table[0] = F128x8::splat(F128::ONE);
            for (k, i) in a.chain(b).enumerate() {
                let r = F128x8::from_array(&std::array::from_fn(|j| pts.get(j).map_or(F128::ZERO, |p| p[i])));
                let size = 1usize << k;
                let (lo, hi) = table[..2 * size].split_at_mut(size);
                for (u, v) in lo.iter_mut().zip(hi) {
                    *v = *u * r;
                    *u = *u + *v;
                }
            }
            table
        };
        match which {
            0 => eq(Y..Y + YL, X..X + XL),
            1 => eq(Y + YL..Y + YL + YM, X + XL..X + XL + XM),
            2 => eq(X + XL + XM..Y, 0..0),
            _ => eq(Y + YL + YM..PHI_VARS, 0..SEL_BITS),
        }
    }
}

#[cfg(test)]
mod check_compact {
    use super::*;
    fn word(k: &mut u64) -> u64 {
        *k ^= *k << 13;
        *k ^= *k >> 7;
        *k ^= *k << 17;
        *k
    }
    fn points(n: usize) -> Vec<Vec<F128>> {
        let mut k = 0x472c_b641_c023_985e;
        let mut pts: Vec<_> =
            (0..n).map(|_| (0..PHI_VARS).map(|_| F128::new(word(&mut k), word(&mut k))).collect::<Vec<_>>()).collect();
        pts[0].fill(F128::ZERO);
        pts[1].fill(F128::ONE);
        pts[2].fill(F128::Y);
        pts
    }
    #[test]
    fn nested_templates() {
        let mut k = 0x27fc_0a99_9a5f_0803;
        let pts = points(17);
        let mut ents = Vec::new();
        for i in 0..95 {
            let c = match i % 6 {
                0 => F128::ONE,
                1 => F128::Y,
                2 => F128::new(0, 0),
                3 => F128::new(0, 151),
                4 => F128::new(983, 0),
                _ => F128::new(word(&mut k), word(&mut k)),
            };
            // Repeat a pattern in four high tiles. Include cancellations,
            // coincident terms with different scalars and maximum indices.
            let x = word(&mut k) as u32 % (1 << (XL + XM));
            let y = word(&mut k) as u32 % (1 << (YL + YM));
            for o in 0..4 {
                let e = Ent { o, x: x | ((o as u32) << (X_VARS - 2)), y: y | ((o as u32) << (Y_VARS - 2)), c };
                ents.push(e);
                if i % 9 == 0 {
                    ents.push(e);
                }
                if i % 7 == 0 {
                    ents.push(Ent { c: F128::Y, ..e });
                }
            }
        }
        for o in [0, 3] {
            ents.push(Ent { o, x: (1 << X_VARS) - 1, y: (1 << Y_VARS) - 1, c: F128::ONE });
        }
        assert_eq!(PhiPlan::new(&[]).eval(&pts[..1]), [F128::ZERO]);
        let refvals: Vec<F128> = pts
            .iter()
            .map(|p| {
                ents.iter()
                    .map(|e| {
                        let idx = (e.o as usize) | ((e.x as usize) << X) | ((e.y as usize) << Y);
                        p.iter()
                            .enumerate()
                            .fold(e.c, |acc, (b, &w)| acc * if idx >> b & 1 == 1 { w } else { F128::ONE + w })
                    })
                    .sum()
            })
            .collect();
        let plan = PhiPlan::new(&ents);
        for n in [0, 1, 7, 8, 9, 16, 17] {
            assert_eq!(plan.eval(&pts[..n]), &refvals[..n]);
        }
    }
    #[test]
    #[ignore = "provide the public H19 circuit in RF_Q_FILE"]
    fn full_phi() {
        let path = std::env::var("RF_Q_FILE").unwrap();
        let (_, loaded) = crate::qbin::decode(&std::fs::read(path).unwrap()).unwrap();
        let c = &loaded.c;
        let p = PhiPlan::new(&c.ents);
        let pts = points(11);
        for (&i, v) in [0, 1, 2, 3, 10].iter().zip(p.eval(&[0, 1, 2, 3, 10].map(|k| pts[k].clone()))) {
            assert_eq!(v, c.phi_q(&pts[i]));
        }
    }
}
