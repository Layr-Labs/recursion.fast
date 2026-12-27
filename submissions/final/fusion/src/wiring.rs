//! Sparse gate and matrix construction from the Lean rowsKG representation.
use super::*;
const X: usize = 1 << 20;
const Y: usize = 1 << 21;

struct Entry {
    row: usize,
    col: usize,
    side: usize,
    coeff: F,
}
pub struct Matrix(Vec<Entry>);

impl Matrix {
    pub fn from_rows(data: &[u8]) -> Result<Self, &'static str> {
        if data.len() % 24 != 0 {
            return Err("truncated matrix");
        }
        let mut v = Vec::with_capacity(data.len() / 24);
        for b in data.chunks_exact(24) {
            let read = |i: usize| u64::from_le_bytes(b[i..i + 8].try_into().unwrap());
            let k = read(0) as usize;
            let col = k >> 22;
            if col >= Y {
                return Err("invalid wire index");
            }
            v.push(Entry {
                row: k >> 2 & (X - 1),
                col,
                side: k & 3,
                coeff: F::new(read(8), read(16)),
            });
        }
        Ok(Self(v))
    }
    pub fn gates(&self, z: &[F]) -> Result<Gates, &'static str> {
        if z.len() != Y {
            return Err("witness dimension");
        }
        let mut sides = [vec![Z; X], vec![Z; X], vec![Z; X]];
        for e in &self.0 {
            sides[e.side.min(2)][e.row] += z[e.col] * e.coeff;
        }
        let [a, b, c] = sides;
        if (0..X).any(|i| a[i] * b[i] != c[i]) {
            return Err("invalid gate");
        }
        Ok(Gates { a, b, c })
    }
    pub fn evaluate_rows(&self, rx: &[F], g: F) -> Vec<F> {
        assert_eq!(rx.len(), 20);
        let x = eq(rx);
        let coeff = [O, g, g * g, g * g];
        let mut m = vec![Z; Y];
        for e in &self.0 {
            m[e.col] += x[e.row] * e.coeff * coeff[e.side];
        }
        m
    }
    #[cfg(test)]
    pub(crate) fn fixture(&self) -> Vec<F> {
        // Exercise real B columns. All A and C rows vanish. This vector
        // satisfies the homogeneous gate equations only, not a node relation.
        let mut mask = vec![0u8; Y];
        for e in &self.0 {
            mask[e.col] |= 1 << e.side;
        }
        assert_eq!(mask.iter().filter(|&&m| m == 2).count(), 9613);
        mask.iter()
            .enumerate()
            .map(|(i, &m)| if m == 2 { F::new((i + 1) as u64, 0) } else { Z })
            .collect()
    }
}

impl Matrix {
    /// Compressed sparse rows from the pinned terminal prover.
    pub fn from_csr(bounds: &[usize], entries: &[[u64; 3]]) -> Result<Self, &'static str> {
        if bounds.len() != X + 1
            || bounds.first() != Some(&0)
            || bounds.last() != Some(&entries.len())
        {
            return Err("wrong row bounds");
        }
        let mut v = Vec::with_capacity(entries.len());
        for (row, w) in bounds.windows(2).enumerate() {
            for &[a, b, id] in entries.get(w[0]..w[1]).ok_or("row range")? {
                let col = id as u32 as usize;
                let side = (id >> 32) as u8 as usize;
                if col >= Y || side > 3 {
                    return Err("invalid wire");
                }
                v.push(Entry {
                    row,
                    col,
                    side,
                    coeff: F::new(a, b),
                });
            }
        }
        Ok(Self(v))
    }
}
