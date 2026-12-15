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
use crate::fxhash::FxHashMap as HashMap;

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
    mid: Vec<(u32, u32)>,
    children: Vec<(u32, u16)>,
    top: Vec<(u32, u16, u16)>,
}

#[inline]
fn offset(x: u32, y: u32, u: usize, v: usize) -> u16 {
    (((x & ((1 << u) - 1)) << v) | (y & ((1 << v) - 1))) as u16
}

impl PhiPlan {
    // Identical low tiles can be shared even across different selectors.
    fn push_low(&mut self, t: &[(u16, F128)], rest: &mut Vec<(u64, u64, u16)>) -> u32 {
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
        rest.clear();
        rest.extend(t.iter().filter_map(|&(xy, c)| (c != F128::ONE && c != F128::Y).then_some((c.c0, c.c1, xy))));
        if rest.len() > 1 {
            rest.sort_unstable();
        }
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
        let mut flat: Vec<(u64, u16, F128)> = Vec::with_capacity(ents.len());
        for e in ents {
            assert!(e.o < 1 << SEL_BITS && e.x < 1 << X_VARS && e.y < 1 << Y_VARS);
            let x = e.x >> XL;
            let y = e.y >> YL;
            let hi = ((((e.o as u64) << XH) | (x as u64 >> XM)) << YH) | (y as u64 >> YM);
            let mi = offset(x, y, XM, YM);
            let cell = (hi << (XM + YM)) | mi as u64;
            let lo = offset(e.x, e.y, XL, YL);
            flat.push((cell, lo, e.c));
        }
        if flat.len() > 1 {
            let n = flat.len();
            let mut tmp: Vec<(u64, u16, F128)> = Vec::with_capacity(n);
            #[allow(clippy::uninit_vec)]
            unsafe { tmp.set_len(n); }
            const B: usize = 1 << 11;
            const M: usize = B - 1;
            let mut cnt = [0usize; B];
            // Pass 0: lo (11 bits)
            for &(_, lo, _) in &flat {
                cnt[lo as usize] += 1;
            }
            let mut sum = 0usize;
            for c in &mut cnt {
                let v = *c;
                *c = sum;
                sum += v;
            }
            for &item in &flat {
                let b = item.1 as usize;
                let pos = cnt[b];
                cnt[b] = pos + 1;
                tmp[pos] = item;
            }
            // Pass 1: cell bits 0..11
            cnt.fill(0);
            for &(cell, _, _) in &tmp {
                cnt[(cell as usize) & M] += 1;
            }
            sum = 0;
            for c in &mut cnt {
                let v = *c;
                *c = sum;
                sum += v;
            }
            for &item in &tmp {
                let b = (item.0 as usize) & M;
                let pos = cnt[b];
                cnt[b] = pos + 1;
                flat[pos] = item;
            }
            // Pass 2: cell bits 11..22
            cnt.fill(0);
            for &(cell, _, _) in &flat {
                cnt[((cell >> 11) as usize) & M] += 1;
            }
            sum = 0;
            for c in &mut cnt {
                let v = *c;
                *c = sum;
                sum += v;
            }
            for &item in &flat {
                let b = ((item.0 >> 11) as usize) & M;
                let pos = cnt[b];
                cnt[b] = pos + 1;
                tmp[pos] = item;
            }
            flat = tmp;
        }
        let mut seen: HashMap<Vec<(u16, F128)>, u32> = HashMap::with_capacity_and_hasher(1024, Default::default());
        let mut regions = Vec::with_capacity(flat.len() / 4);
        let mut values = Vec::with_capacity(64);
        let mut rest = Vec::with_capacity(64);
        for t in flat.chunk_by(|a, b| a.0 == b.0) {
            values.clear();
            // Combine repeated entries at one coordinate in the field.
            for g in t.chunk_by(|a, b| a.1 == b.1) {
                let mut c = g[0].2;
                for e in &g[1..] {
                    c = c + e.2;
                }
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
                    let id = plan.push_low(&values, &mut rest);
                    seen.insert(values.clone(), id);
                    id
                }
            };
            regions.push((t[0].0 >> (XM + YM), id, (t[0].0 as usize % (1 << (XM + YM))) as u16));
        }
        drop(flat);
        drop(seen);
        let mut mids = HashMap::default();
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
                    plan.children.extend_from_slice(&key);
                    plan.mid.push((start, plan.children.len() as u32));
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

    #[inline]
    fn eval_mid(&self, (a, b): (u32, u32), w: &[F128x8], low: &[F128x8]) -> F128x8 {
        let mut acc = Prod8::ZERO;
        for &(i, j) in &self.children[a as usize..b as usize] {
            acc ^= low[i as usize].mul_unreduced(w[j as usize]);
        }
        acc.reduce_lanes()
    }

    fn eval_top(&self, tab: &Tabs, mid: &[F128x8]) -> [F128; 8] {
        let mut total = Prod8::ZERO;
        for g in self.top.chunk_by(|a, b| a.0 == b.0) {
            let mut high = Prod8::ZERO;
            for &(_, x, y) in g {
                high ^= tab.x[x as usize].mul_unreduced(tab.y[y as usize]);
            }
            total ^= mid[g[0].0 as usize].mul_unreduced(high.reduce_lanes());
        }
        total.reduce_lanes().to_array()
    }

    pub(super) fn eval(&self, pts: &[Vec<F128>]) -> Vec<F128> {
        use std::cell::RefCell;
        let n = pts.len();
        let nv = n.div_ceil(8);
        thread_local! {
            static SCRATCH: RefCell<(Tabs, Vec<F128x8>, Vec<F128x8>)> = RefCell::new((
                Tabs::empty(),
                Vec::new(),
                Vec::new(),
            ));
        }
        let parts = parallel::map_collect(nv, |j| {
            SCRATCH.with(|cell| {
                let mut borrow = cell.borrow_mut();
                let (tab, low, mid) = &mut *borrow;
                tab.fill(&pts[j * 8..n.min(j * 8 + 8)]);
                low.clear();
                low.extend(self.low.iter().map(|t| self.eval_low(t, &tab.lo)));
                mid.clear();
                mid.extend(self.mid.iter().map(|&t| self.eval_mid(t, &tab.mi, low)));
                self.eval_top(tab, mid)
            })
        });
        parts.into_iter().flatten().take(n).collect()
    }
}

struct Tabs {
    lo: Vec<F128x8>,
    mi: Vec<F128x8>,
    x: Vec<F128x8>,
    y: Vec<F128x8>,
}

impl Tabs {
    fn empty() -> Self {
        Self {
            lo: Vec::new(),
            mi: Vec::new(),
            x: Vec::new(),
            y: Vec::new(),
        }
    }

    fn fill(&mut self, pts: &[Vec<F128>]) {
        assert!(pts.iter().all(|p| p.len() == PHI_VARS));
        let eq_into = |table: &mut Vec<F128x8>, a: std::ops::Range<usize>, b: std::ops::Range<usize>| {
            let need = 1usize << (a.len() + b.len());
            if table.len() < need {
                table.resize(need, F128x8::splat(F128::ZERO));
            }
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
        };
        eq_into(&mut self.lo, Y..Y + YL, X..X + XL);
        eq_into(&mut self.mi, Y + YL..Y + YL + YM, X + XL..X + XL + XM);
        eq_into(&mut self.x, X + XL + XM..Y, 0..0);
        eq_into(&mut self.y, Y + YL + YM..PHI_VARS, 0..SEL_BITS);
    }

    #[allow(dead_code)]
    fn new(pts: &[Vec<F128>]) -> Self {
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
        Self {
            lo: eq(Y..Y + YL, X..X + XL),
            mi: eq(Y + YL..Y + YL + YM, X + XL..X + XL + XM),
            x: eq(X + XL + XM..Y, 0..0),
            y: eq(Y + YL + YM..PHI_VARS, 0..SEL_BITS),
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
