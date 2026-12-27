//! Sparse gate and matrix construction from the Lean rowsKG representation.
use super::*;
use crate::sponge::{WORKERS, chunks_mut};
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

/// Zero-copy borrowed CSR view for the 8-worker native prover (`0` 84 MiB `Vec<Entry>` allocation).
pub(crate) struct CsrMatrix<'a> {
    bounds: &'a [usize],
    entries: &'a [[u64; 3]],
}

impl<'a> CsrMatrix<'a> {
    pub fn new(bounds: &'a [usize], entries: &'a [[u64; 3]]) -> Result<Self, &'static str> {
        if bounds.len() != X + 1
            || bounds.first() != Some(&0)
            || bounds.last() != Some(&entries.len())
        {
            return Err("wrong row bounds");
        }
        Ok(Self { bounds, entries })
    }

    pub fn gates(&self, z: &[F]) -> Result<Gates, &'static str> {
        if z.len() != Y {
            return Err("witness dimension");
        }
        let mut a = vec![Z; X];
        let mut b = vec![Z; X];
        let mut c = vec![Z; X];
        let piece = X.div_ceil(WORKERS);
        let ok = std::sync::atomic::AtomicBool::new(true);
        std::thread::scope(|s| {
            let mut rem_a = &mut a[..];
            let mut rem_b = &mut b[..];
            let mut rem_c = &mut c[..];
            let mut row0 = 0usize;
            while !rem_a.is_empty() {
                let len = piece.min(rem_a.len());
                let (ca, ra) = rem_a.split_at_mut(len);
                let (cb, rb) = rem_b.split_at_mut(len);
                let (cc, rc) = rem_c.split_at_mut(len);
                rem_a = ra;
                rem_b = rb;
                rem_c = rc;
                let r_start = row0;
                row0 += len;
                let bounds = self.bounds;
                let entries = self.entries;
                let ok_ref = &ok;
                s.spawn(move || {
                    for off in 0..len {
                        let r = r_start + off;
                        let (w0, w1) = (bounds[r], bounds[r + 1]);
                        let (mut sa, mut sb, mut sc) = (Z, Z, Z);
                        for &[lo, hi, id] in &entries[w0..w1] {
                            let col = id as u32 as usize;
                            let side = (id >> 32) as u8 as usize;
                            if col >= Y || side > 3 {
                                ok_ref.store(false, std::sync::atomic::Ordering::Relaxed);
                                return;
                            }
                            let prod = z[col] * F::new(lo, hi);
                            match side {
                                0 => sa += prod,
                                1 => sb += prod,
                                _ => sc += prod,
                            }
                        }
                        if sa * sb != sc {
                            ok_ref.store(false, std::sync::atomic::Ordering::Relaxed);
                            return;
                        }
                        ca[off] = sa;
                        cb[off] = sb;
                        cc[off] = sc;
                    }
                });
            }
        });
        if !ok.load(std::sync::atomic::Ordering::Relaxed) {
            return Err("invalid gate or wire");
        }
        Ok(Gates { a, b, c })
    }

    pub fn evaluate_rows(&self, rx: &[F], g: F) -> Vec<F> {
        assert_eq!(rx.len(), 20);
        let x = eq(rx);
        let coeff = [O, g, g * g, g * g];
        // Partition into 4 row shards (each shard accumulates into its own 32 MiB Vec<F>,
        // then 8 workers XOR-reduce the 4 shards in parallel: GF(2^128) addition is bitwise XOR,
        // so parallel reduction is 100% bit-for-bit identical to sequential accumulation!).
        const SHARDS: usize = 4;
        let row_piece = X.div_ceil(SHARDS);
        let mut locals: Vec<Vec<F>> = (0..SHARDS).map(|_| Vec::new()).collect();
        std::thread::scope(|s| {
            for (sh_idx, dst) in locals.iter_mut().enumerate() {
                let r0 = sh_idx * row_piece;
                let r1 = (r0 + row_piece).min(X);
                let bounds = self.bounds;
                let entries = self.entries;
                let x_ref = &x;
                s.spawn(move || {
                    let mut loc = vec![Z; Y];
                    for r in r0..r1 {
                        let xr = x_ref[r];
                        if xr == Z {
                            continue;
                        }
                        let (w0, w1) = (bounds[r], bounds[r + 1]);
                        for &[lo, hi, id] in &entries[w0..w1] {
                            let col = id as u32 as usize;
                            let side = (id >> 32) as u8 as usize;
                            loc[col] += xr * F::new(lo, hi) * coeff[side];
                        }
                    }
                    *dst = loc;
                });
            }
        });
        let mut it = locals.into_iter();
        let mut m = it.next().unwrap();
        let rest: Vec<Vec<F>> = it.collect();
        chunks_mut(&mut m, 1, |start, dst| {
            for (off, out) in dst.iter_mut().enumerate() {
                let idx = start + off;
                *out += rest[0][idx] + rest[1][idx] + rest[2][idx];
            }
        });
        m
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
