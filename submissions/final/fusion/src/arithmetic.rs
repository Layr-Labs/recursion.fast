use super::*;
use crate::sponge::{WORKERS, chunks_mut};

pub(crate) fn eq(r: &[F]) -> Vec<F> {
    let mut v = vec![Z; 1 << r.len()];
    v[0] = O;
    for (j, &a) in r.iter().enumerate() {
        let n = 1 << j;
        if n >= 8192 {
            let (lo, hi) = v[..2 * n].split_at_mut(n);
            let piece = n.div_ceil(WORKERS);
            std::thread::scope(|s| {
                for (lo_c, hi_c) in lo.chunks_mut(piece).zip(hi.chunks_mut(piece)) {
                    s.spawn(move || {
                        for (x, y) in lo_c.iter_mut().zip(hi_c.iter_mut()) {
                            let t = a * *x;
                            *y = t;
                            *x += t;
                        }
                    });
                }
            });
        } else {
            for i in 0..n {
                v[i + n] = a * v[i];
                v[i] = v[i] + v[i + n];
            }
        }
    }
    v
}

pub(crate) fn shift(a: &[F], r: &[F]) -> Result<(F, Vec<F>), &'static str> {
    let mut d = O;
    let mut point = r.to_vec();
    for (x, &b) in point.iter_mut().zip(a) {
        let t = b + *x;
        if t == Z {
            return Err("singular matrix coordinate");
        }
        *x = *x * (O + b) * t.inv();
        d *= t;
    }
    Ok((d, point))
}

pub(crate) struct Product {
    a: Vec<F>,
    b: Vec<F>,
    c: Option<Vec<F>>,
    scratch: Vec<F>,
    suffix: Vec<F>,
    weights: Vec<F>,
    round: usize,
    pub prefix: F,
}
impl Product {
    pub fn gates(g: Gates, tau: &[F]) -> Result<Self, &'static str> {
        if [g.a.len(), g.b.len(), g.c.len()] != [1 << 20; 3] {
            return Err("gate dimensions");
        }
        let suffix = eq(tau.get(1..).unwrap_or_default());
        Ok(Self {
            a: g.a,
            b: g.b,
            c: Some(g.c),
            scratch: vec![Z; 1 << 19],
            suffix,
            weights: tau.to_vec(),
            round: 0,
            prefix: O,
        })
    }
    pub fn wire(w: Wires, a: &[F]) -> Result<Self, &'static str> {
        if [w.matrix.len(), w.witness.len()] != [1 << 21; 2] {
            return Err("wire dimensions");
        }
        let mut matrix = w.matrix;
        let complement = eq(&a.iter().map(|&x| O + x).collect::<Vec<_>>());
        let mask = (1usize << a.len()) - 1;
        chunks_mut(&mut matrix, 1, |start, dst| {
            for (off, x) in dst.iter_mut().enumerate() {
                *x *= complement[(start + off) & mask];
            }
        });
        let suffix = eq(a.get(1..).unwrap_or_default());
        Ok(Self {
            a: matrix,
            b: w.witness,
            c: None,
            scratch: vec![Z; 1 << 20],
            suffix,
            weights: a.to_vec(),
            round: 0,
            prefix: O,
        })
    }
    pub fn message(&self) -> Poly {
        let n_pairs = self.a.len() / 2;
        let s_mask = self.suffix.len() - 1;
        let mut p = [Z; 5];
        if n_pairs >= 1024 {
            let piece = n_pairs.div_ceil(WORKERS);
            let mut partials = [[Z; 5]; WORKERS];
            std::thread::scope(|s| {
                for (w_idx, out_p) in partials.iter_mut().enumerate() {
                    let i0 = w_idx * piece;
                    let i1 = (i0 + piece).min(n_pairs);
                    if i0 >= i1 {
                        continue;
                    }
                    let a_ref = &self.a;
                    let b_ref = &self.b;
                    let c_ref = self.c.as_deref();
                    let suf_ref = &self.suffix;
                    s.spawn(move || {
                        let mut loc = [Z; 5];
                        if let Some(cv) = c_ref {
                            for i in i0..i1 {
                                let a = a_ref[2 * i];
                                let da = a + a_ref[2 * i + 1];
                                let b = b_ref[2 * i];
                                let db = b + b_ref[2 * i + 1];
                                let c = cv[2 * i];
                                let dc = c + cv[2 * i + 1];
                                let w = suf_ref[i & s_mask];
                                loc[0] += w * (a * b + c);
                                loc[1] += w * (da * b + a * db + dc);
                                loc[2] += w * (da * db);
                            }
                        } else {
                            for i in i0..i1 {
                                let a = a_ref[2 * i];
                                let da = a + a_ref[2 * i + 1];
                                let b = b_ref[2 * i];
                                let db = b + b_ref[2 * i + 1];
                                let w = suf_ref[i & s_mask];
                                loc[0] += w * (a * b);
                                loc[1] += w * (da * b + a * db);
                                loc[2] += w * (da * db);
                            }
                        }
                        *out_p = loc;
                    });
                }
            });
            for loc in &partials {
                p[0] += loc[0];
                p[1] += loc[1];
                p[2] += loc[2];
            }
        } else {
            for i in 0..n_pairs {
                let a = self.a[2 * i];
                let da = a + self.a[2 * i + 1];
                let b = self.b[2 * i];
                let db = b + self.b[2 * i + 1];
                let (c, dc) = self
                    .c
                    .as_ref()
                    .map(|v| (v[2 * i], v[2 * i] + v[2 * i + 1]))
                    .unwrap_or((Z, Z));
                let w = self.suffix[i & s_mask];
                p[0] += w * (a * b + c);
                p[1] += w * (da * b + a * db + dc);
                p[2] += w * (da * db);
            }
        }
        // Only the last five gate coordinates need the explicit equality factor.
        if self.c.is_some() && self.round >= 15 {
            let e = O + self.weights[self.round];
            for i in (0..=3).rev() {
                p[i] = self.prefix * (p[i] * e + if i == 0 { Z } else { p[i - 1] });
            }
        }
        p
    }
    pub fn bind(&mut self, t: F) {
        fn bind_vec(v: &mut Vec<F>, scratch: &mut Vec<F>, t: F) {
            let half = v.len() / 2;
            if half >= 2048 {
                if scratch.len() < half {
                    scratch.resize(half, Z);
                } else {
                    scratch.truncate(half);
                }
                {
                    let src = &v[..];
                    chunks_mut(&mut scratch[..half], 1, |start, dst| {
                        for (off, out) in dst.iter_mut().enumerate() {
                            let idx = 2 * (start + off);
                            *out = mix(src[idx], src[idx + 1], t);
                        }
                    });
                }
                std::mem::swap(v, scratch);
                v.truncate(half);
            } else {
                for i in 0..half {
                    v[i] = mix(v[2 * i], v[2 * i + 1], t);
                }
                v.truncate(half);
            }
        }
        bind_vec(&mut self.a, &mut self.scratch, t);
        bind_vec(&mut self.b, &mut self.scratch, t);
        if let Some(mut cv) = self.c.take() {
            bind_vec(&mut cv, &mut self.scratch, t);
            self.c = Some(cv);
            if self.round >= 15 {
                self.prefix *= O + self.weights[self.round] + t;
            }
        }
        // Characteristic-2 identity: (1 + w)*E + w*E = E, so eq(w[1..])[m] = eq(w)[2m] + eq(w)[2m+1].
        if self.round + 1 < self.weights.len() && self.suffix.len() >= 2 {
            let half_s = self.suffix.len() / 2;
            for m in 0..half_s {
                self.suffix[m] = self.suffix[2 * m] + self.suffix[2 * m + 1];
            }
            self.suffix.truncate(half_s);
        }
        self.round += 1;
        if self.a.len() <= 2048 {
            self.scratch = Vec::new();
        }
    }
    pub fn values(&self) -> [F; 3] {
        assert_eq!(self.a.len(), 1);
        [self.a[0], self.b[0], self.c.as_ref().map_or(Z, |v| v[0])]
    }
}
