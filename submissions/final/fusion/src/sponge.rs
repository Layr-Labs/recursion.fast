//! Dense reference implementation of the three Keccak reductions.
//! Coordinates use low bits first, then z and y.
use super::*;
use keccak256::{PI, RC, RHO};
use verifier::keccak::linear_transpose;
type Row = [F; 5];
const EMPTY: Row = [Z; 5];
const N: usize = 32768;
pub(crate) struct Claim {
    pub value: F,
    pub point: Vec<F>,
    weights: Vec<Row>,
    back: Vec<Row>,
}

fn active(i: usize) -> bool {
    i / 4096 < 6 && i % 4096 < 29 * 128
}

impl Claim {
    pub fn endpoint(&self, value: F, top: bool) -> Endpoint {
        let rows = if top { &self.back } else { &self.weights };
        let weights = (0..1600)
            .map(|i| rows[i / 320 * 64 + i % 64][i / 64 % 5])
            .collect();
        Endpoint {
            value,
            point: self.point.clone(),
            weights,
        }
    }
    fn build(point: &[F], zy: &[F], x: &[F], value: F) -> Self {
        let w = eq(zy);
        let back: Vec<Row> = w
            .iter()
            .map(|&a| std::array::from_fn(|i| a * x[i]))
            .collect();
        let mut unrolled = vec![Z; 1600];
        for i in 0..1600 {
            unrolled[i] = back[i / 320 * 64 + i % 64][i / 64 % 5];
        }
        let transposed = linear_transpose(&unrolled);
        let mut weights = vec![EMPTY; 512];
        for i in 0..1600 {
            weights[i / 320 * 64 + i % 64][i / 64 % 5] = transposed[i];
        }
        Self {
            point: point.to_vec(),
            weights,
            back,
            value,
        }
    }
    pub fn first(r: &[F]) -> Self {
        Self::build(&r[..15], &r[15..24], &eq(&r[24..]), Z)
    }
    pub fn next(point: &[F], beta: F, value: F) -> Self {
        let b = beta * beta;
        Self::build(
            &point[..15],
            &point[15..],
            &[O, beta, b, b * beta, b * b],
            value,
        )
    }
    fn constant(&self, step: usize, weight: &[Row]) -> F {
        let w = eq(&self.point);
        let mut c = [Z; 6];
        for i in 0..6 {
            for z in 0..64 {
                if RC[4 * (i + 1) - step - 1] >> z & 1 == 1 {
                    c[i] += weight[z][0];
                }
            }
        }
        let mut total = Z;
        for blk in 0..6 {
            let base = blk * 4096;
            let cb = c[blk];
            let mut s = Z;
            for off in 0..(29 * 128) {
                s += w[base + off];
            }
            total += cb * s;
        }
        total
    }
    pub fn iota(&self, step: usize) -> F {
        self.constant(step, &self.weights)
    }
    pub fn output_iota(&self) -> F {
        self.constant(0, &self.back)
    }
}

fn linear(a: &State) -> State {
    let c: [u64; 5] = std::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]);
    let mut b = [0; 25];
    for i in 0..25 {
        b[PI[i]] = (a[i] ^ c[(i + 4) % 5] ^ c[(i + 1) % 5].rotate_left(1)).rotate_left(RHO[i]);
    }
    b
}
fn chi(b: &State) -> State {
    std::array::from_fn(|i| b[i] ^ (!b[i / 5 * 5 + (i + 1) % 5] & b[i / 5 * 5 + (i + 2) % 5]))
}
pub fn advance(mut a: State, round: usize, count: usize) -> State {
    for j in round..round + count {
        a = chi(&linear(&a));
        a[0] ^= RC[j];
    }
    a
}
// Compute the coefficients of chi or chi-inverse on a line. Each output
// coordinate has at most three powers of the challenge before weighting.
#[inline(always)]
fn columns<const INV: bool>(a: &Row, b: &Row, w: &Row, v: &Row, p: &mut Poly) {
    let d: Row = std::array::from_fn(|x| a[x] + b[x]);
    for x in 0..5 {
        let (i, j, k, l) = ((x + 1) % 5, (x + 2) % 5, (x + 3) % 5, (x + 4) % 5);
        let (mut h, mut s, mut q) = (a[j], d[j], Z);
        if INV {
            h += (O + a[k]) * a[l];
            s += (O + a[k]) * d[l] + d[k] * a[l];
            q = d[k] * d[l];
        }
        let c0 = a[x] + (O + a[i]) * h;
        let c1 = d[x] + (O + a[i]) * s + d[i] * h;
        let c2 = (O + a[i]) * q + d[i] * s;
        let c3 = d[i] * q;
        p[0] += w[x] * c0;
        p[1] += w[x] * c1;
        p[2] += w[x] * c2;
        if INV {
            p[3] += w[x] * c3;
        }
        if w[x] != v[x] {
            let t = w[x] + v[x];
            p[1] += t * c0;
            p[2] += t * c1;
            p[3] += t * c2;
            if INV {
                p[4] += t * c3;
            }
        }
    }
}

// A state contributes 320 rows. The last 192 rows are zero until the
// sumcheck reaches the within-state coordinates.
const ROWS: usize = 320;
pub(crate) const WORKERS: usize = 8;

// Each worker owns a disjoint chunk of the destination. The caller combines
// partial field sums in order, independently of thread scheduling.
pub(crate) fn chunks_mut<T: Send>(xs: &mut [T], batch: usize, f: impl Fn(usize, &mut [T]) + Sync) {
    let n = xs.len() / batch;
    assert_eq!(n * batch, xs.len());
    if n < 128 {
        f(0, xs);
        return;
    }
    let piece = n.div_ceil(WORKERS);
    let work = &f;
    std::thread::scope(|s| {
        for (i, dst) in xs.chunks_mut(piece * batch).enumerate() {
            s.spawn(move || work(i * piece, dst));
        }
    });
}

struct Table {
    raw: Vec<State>,
    data: Vec<Row>,
    scratch: Vec<Row>,
    weights: Vec<Row>,
}
impl Table {
    fn new(weights: Vec<Row>) -> Self {
        Self {
            raw: vec![[0u64; 25]; N],
            data: Vec::new(),
            scratch: Vec::new(),
            weights,
        }
    }
    // Before the first bind each line coefficient is a bit. Evaluate the
    // chi polynomials on 64 bits together. Lookup sums of eight consecutive
    // weights at a time. This avoids two full tables of extension elements.
    fn first<const INV: bool>(&self, suffix: &[F], p: &mut Poly) {
        let mut lut = vec![[Z; 256]; 200];
        for (i, table) in lut.iter_mut().enumerate() {
            for j in 1usize..256 {
                let b = j.trailing_zeros() as usize;
                table[j] =
                    table[j & (j - 1)] + self.weights[(i / 40) * 64 + 8 * (i % 8) + b][i / 8 % 5];
            }
        }
        let mut partial = vec![EMPTY; suffix.len()];
        chunks_mut(&mut partial, 1, |start, dst| {
            for (off, sums) in dst.iter_mut().enumerate() {
                let n = 2 * (start + off);
                if !active(n) {
                    continue;
                }
                let a = &self.raw[n];
                let d: State = std::array::from_fn(|i| a[i] ^ self.raw[n + 1][i]);
                for x in 0..25 {
                    let ix = |k: usize| x / 5 * 5 + (x + k) % 5;
                    let (i, j, k, l) = (ix(1), ix(2), ix(3), ix(4));
                    let (mut h, mut s, mut q) = (a[j], d[j], 0u64);
                    if INV {
                        h ^= !a[k] & a[l];
                        s ^= (!a[k] & d[l]) ^ (d[k] & a[l]);
                        q = d[k] & d[l];
                    }
                    let cs = [
                        a[x] ^ (!a[i] & h),
                        d[x] ^ (!a[i] & s) ^ (d[i] & h),
                        (!a[i] & q) ^ (d[i] & s),
                        d[i] & q,
                    ];
                    for j in 0..if INV { 4 } else { 3 } {
                        for (z, b) in cs[j].to_le_bytes().iter().enumerate() {
                            sums[j] += lut[8 * x + z][*b as usize];
                        }
                    }
                }
            }
        });
        Self::accumulate(&partial, suffix, p)
    }
    fn accumulate(partial: &[Poly], suffix: &[F], p: &mut Poly) {
        for (row, &e) in partial.iter().zip(suffix) {
            for k in 0..4 {
                p[k] += row[k] * e;
            }
        }
    }
    fn add<const INV: bool>(&self, j: usize, suffix: &[F], p: &mut Poly) {
        let v = &self.data;
        let w = &self.weights;
        if j == 0 {
            return self.first::<INV>(suffix, p);
        }
        if j < 15 {
            let mut partial = vec![EMPTY; suffix.len()];
            chunks_mut(&mut partial, 1, |start, dst| {
                for (offset, sums) in dst.iter_mut().enumerate() {
                    let a = (start + offset) * 2 * ROWS;
                    let pair = &v[a..a + 2 * ROWS];
                    for k in 0..ROWS {
                        columns::<INV>(&pair[k], &pair[ROWS + k], &w[k], &w[k], sums);
                    }
                }
            });
            Self::accumulate(&partial, suffix, p);
        } else {
            for i in 0..v.len() / 2 {
                columns::<INV>(&v[2 * i], &v[2 * i + 1], &w[2 * i], &w[2 * i + 1], p);
            }
        }
    }
    fn bind(&mut self, j: usize, t: F) {
        if j == 0 {
            let vals = [Z, O + t, t, O];
            let mut data = vec![EMPTY; ROWS * N / 2];
            chunks_mut(&mut data, ROWS, |start, dst| {
                for (n, rows) in dst.chunks_exact_mut(ROWS).enumerate() {
                    let off = 2 * (start + n);
                    if !active(off) {
                        continue;
                    }
                    for y in 0..5 {
                        for z in 0..64 {
                            rows[y * 64 + z] = std::array::from_fn(|x| {
                                let i = 5 * y + x;
                                let lo = self.raw[off][i] >> z & 1;
                                let hi = self.raw[off + 1][i] >> z & 1;
                                vals[(lo + 2 * hi) as usize]
                            });
                        }
                    }
                }
            });
            self.raw = Vec::new();
            self.data = data;
            self.scratch = vec![EMPTY; ROWS * N / 4];
        } else if j < 15 {
            let half = self.data.len() / 2;
            if self.scratch.len() < half {
                self.scratch.resize(half, EMPTY);
            } else {
                self.scratch.truncate(half);
            }
            {
                let src_all = &self.data;
                chunks_mut(&mut self.scratch[..half], ROWS, |start, dst| {
                    let mut src = src_all[2 * start * ROWS..].chunks_exact(2 * ROWS);
                    for rows in dst.chunks_exact_mut(ROWS) {
                        let pair = src.next().unwrap();
                        for i in 0..ROWS {
                            rows[i] =
                                std::array::from_fn(|x| mix(pair[i][x], pair[ROWS + i][x], t));
                        }
                    }
                });
            }
            std::mem::swap(&mut self.data, &mut self.scratch);
            self.data.truncate(half);
            if j == 14 {
                self.scratch = Vec::new();
                self.data.resize(512, EMPTY);
            }
        } else {
            for v in [&mut self.data, &mut self.weights] {
                for i in 0..v.len() / 2 {
                    v[i] = std::array::from_fn(|x| mix(v[2 * i][x], v[2 * i + 1][x], t));
                }
                v.truncate(v.len() / 2);
            }
        }
    }

    fn check<const INV: bool>(&self) -> F {
        let mut p = EMPTY;
        let r = &self.data[0];
        let w = &self.weights[0];
        columns::<INV>(r, r, w, w, &mut p);
        p[0]
    }
}
pub(crate) struct Layer {
    forward: Table,
    backward: Option<Table>,
}
impl Layer {
    pub fn new(stage: usize, segments: &[State], c: &Claim) -> Self {
        Self::from_pre(stage, segments, c, false)
    }
    pub fn from_pre(stage: usize, segments: &[State], c: &Claim, prepared: bool) -> Self {
        let mut forward = Table::new(c.weights.clone());
        let mut backward = (stage == 0).then(|| Table::new(c.back.clone()));
        if let Some(back) = &mut backward {
            std::thread::scope(|s| {
                for (blk, (f_chunk, b_chunk)) in forward
                    .raw
                    .chunks_mut(4096)
                    .zip(back.raw.chunks_mut(4096))
                    .enumerate()
                {
                    if blk >= 6 {
                        break;
                    }
                    let base = blk * 4096;
                    let n = blk * 4;
                    s.spawn(move || {
                        for off in 0..(29 * 128) {
                            let start = segments[base + off];
                            let pre = if prepared {
                                start
                            } else {
                                linear(&advance(start, n, 2 - stage))
                            };
                            f_chunk[off] = pre;
                            let mut after = chi(&pre);
                            after[0] ^= RC[n + 2];
                            b_chunk[off] = chi(&linear(&after));
                        }
                    });
                }
            });
        } else {
            std::thread::scope(|s| {
                for (blk, f_chunk) in forward.raw.chunks_mut(4096).enumerate() {
                    if blk >= 6 {
                        break;
                    }
                    let base = blk * 4096;
                    let n = blk * 4;
                    s.spawn(move || {
                        for off in 0..(29 * 128) {
                            let start = segments[base + off];
                            let pre = if prepared {
                                start
                            } else {
                                linear(&advance(start, n, 2 - stage))
                            };
                            f_chunk[off] = pre;
                        }
                    });
                }
            });
        }
        Self { forward, backward }
    }
    pub fn message(&self, point: &[F], j: usize) -> Poly {
        let mut p = EMPTY;
        let suffix = eq(point.get(j + 1..).unwrap_or_default());
        self.forward.add::<false>(j, &suffix, &mut p);
        if let Some(back) = &self.backward {
            back.add::<true>(j, &suffix, &mut p);
        }
        p
    }
    pub fn bind(&mut self, j: usize, t: F) {
        self.forward.bind(j, t);
        if let Some(back) = &mut self.backward {
            back.bind(j, t);
        }
    }
    pub fn tail(&self, value: F) -> Result<(Row, Row), &'static str> {
        let f = self.forward.data[0];
        let w = self.forward.weights[0];
        if w[0] + w[3] * (O + f[4]) + w[4] * f[1] == Z {
            return Err("singular chi tail");
        }
        let b = self.backward.as_ref().map_or(EMPTY, |b| b.data[0]);
        if self.forward.check::<false>() + self.backward.as_ref().map_or(Z, |t| t.check::<true>())
            != value
        {
            return Err("bad chi tail");
        }
        Ok((f, b))
    }
}
#[test]
fn keccak_rounds() {
    let input = std::array::from_fn(|i| i as u64 * 913);
    let mut output = input;
    keccak256::keccak_f(&mut output);
    assert_eq!(advance(input, 0, 24), output);
}
