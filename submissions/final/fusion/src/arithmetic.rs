use super::*;

pub(crate) fn eq(r: &[F]) -> Vec<F> {
    let mut v = vec![Z; 1 << r.len()];
    v[0] = O;
    for (j, &a) in r.iter().enumerate() {
        let n = 1 << j;
        for i in 0..n {
            v[i + n] = a * v[i];
            v[i] = v[i] + v[i + n];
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
    weights: Vec<F>,
    round: usize,
    pub prefix: F,
}
impl Product {
    pub fn gates(g: Gates, tau: &[F]) -> Result<Self, &'static str> {
        if [g.a.len(), g.b.len(), g.c.len()] != [1 << 20; 3] {
            return Err("gate dimensions");
        }
        Ok(Self {
            a: g.a,
            b: g.b,
            c: Some(g.c),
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
        for (i, x) in matrix.iter_mut().enumerate() {
            *x *= complement[i % (1 << a.len())];
        }
        Ok(Self {
            a: matrix,
            b: w.witness,
            c: None,
            weights: a.to_vec(),
            round: 0,
            prefix: O,
        })
    }
    pub fn message(&self) -> Poly {
        let suffix = eq(self.weights.get(self.round + 1..).unwrap_or_default());
        let mut p = [Z; 5];
        for i in 0..self.a.len() / 2 {
            let a = self.a[2 * i];
            let da = a + self.a[2 * i + 1];
            let b = self.b[2 * i];
            let db = b + self.b[2 * i + 1];
            let (c, dc) = self
                .c
                .as_ref()
                .map(|v| (v[2 * i], v[2 * i] + v[2 * i + 1]))
                .unwrap_or((Z, Z));
            let w = suffix[i % suffix.len()];
            p[0] += w * (a * b + c);
            p[1] += w * (da * b + a * db + dc);
            p[2] += w * (da * db);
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
        let bind = |v: &mut Vec<F>| {
            for i in 0..v.len() / 2 {
                v[i] = mix(v[2 * i], v[2 * i + 1], t);
            }
            v.truncate(v.len() / 2);
        };
        bind(&mut self.a);
        bind(&mut self.b);
        if let Some(v) = &mut self.c {
            bind(v);
            if self.round >= 15 {
                self.prefix *= O + self.weights[self.round] + t;
            }
        }
        self.round += 1;
    }
    pub fn values(&self) -> [F; 3] {
        assert_eq!(self.a.len(), 1);
        [self.a[0], self.b[0], self.c.as_ref().map_or(Z, |v| v[0])]
    }
}
