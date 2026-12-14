//! A GF(2^32) opening domain lets two subfield-valued columns share one GF(2^64) transform.
use super::*;

const SOURCE: [usize; 32] = [
    42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 30, 29, 28, 27, 25, 24, 23, 19, 18, 17, 16, 15, 11,
    10, 9, 8, 7, 3, 2, 1, 0,
];
const BLOCK: usize = 1024;
type HighProjection = [[u64; 256]; 8];

#[derive(Clone, Copy)]
struct Root {
    // The outer polynomial already evaluated, and the ten inner coordinates.
    values: [F64; 3],
    weights: [F64; 10],
}

pub(super) struct Expansion {
    roots: Vec<Root>,
    shifts: Box<[F64; BLOCK]>,
    high_projection: Box<HighProjection>,
}

fn coordinates(position: usize) -> [F64; 17] {
    let mut x = F64(verifier::subdomain::expand(position as u64));
    let mut w = [F64::ZERO; 17];
    for ((slot, scale), inverse) in w.iter_mut().zip(fs6::fixed::SCALES).zip(fs6::fixed::INVERSES) {
        *slot = x * F64(inverse);
        x = x * (x + F64(scale));
    }
    w
}

fn root_at(position: usize) -> Root {
    let w = coordinates(position);
    let values = std::array::from_fn(|group| {
        let start = if group == 2 { 11 } else { 10 };
        let mut values = [F64::ZERO; 128];
        let mut len = 1usize << (17 - start);
        for (j, v) in values[..len].iter_mut().enumerate() {
            let idx = match group {
                0 => 8 * (j % 16) + j / 16,
                1 => 128 + 8 * (j % 8) + j / 16,
                _ => 192 + 8 * (j % 4) + j / 8,
            };
            *v = F64(fs6::fixed::STATES[idx]);
        }
        for &f in &w[start..] {
            len /= 2;
            for j in 0..len {
                values[j] = values[2 * j] + f * values[2 * j + 1];
            }
        }
        if group == 2 { (F64::ONE + w[10]) * values[0] } else { values[0] }
    });
    Root { values, weights: std::array::from_fn(|i| w[i]) }
}

// At an inner node with coordinate w, the two child multipliers are
// 1 + w and w. One field product and one XOR yield both children.
#[inline]
fn split8(v: &[F64; 8], w: &[F64; 8], out: &mut [F64]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
    let hi = {
        use primitives::field::x8::F64x8;
        (F64x8::load(v) * F64x8::load(w)).to_array()
    };
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq")))]
    let hi: [F64;8] = std::array::from_fn(|i| v[i] * w[i]);
    for i in 0..8 {
        out[2*i] = v[i] + hi[i];
        out[2*i+1] = hi[i];
    }
}

impl Expansion {
    fn new(height: u32) -> Self {
        let mut roots = vec![Root { values: [F64::ZERO;3], weights: [F64::ZERO;10] }; 1usize << (height - 10)];
        parallel::chunks_mut(&mut roots, 32, |t, chunk| {
            for (j, v) in chunk.iter_mut().enumerate() {
                *v = root_at((32 * t + j) * BLOCK);
            }
        });
        // The normalized subspace polynomials are additive. For a prefix p of
        // depth d the coordinate shift depends only on p, never on the block.
        let shifts = Box::new(std::array::from_fn(|i| {
            if i == 0 { return F64::ZERO; }
            let depth = i.ilog2() as usize;
            let prefix = i ^ (1 << depth);
            coordinates(prefix << (10 - depth))[9 - depth]
        }));
        let high_projection = Box::new(std::array::from_fn(|i| {
            std::array::from_fn(|b| {
                let packed = verifier::subdomain::contract((b as u64) << (8 * i));
                verifier::subdomain::expand(packed >> 32)
            })
        }));
        Self {
            roots,
            shifts,
            high_projection,
        }
    }

    #[inline]
    fn row(&self, src: &[F64], out: &mut [F64], fixed: [F64; 3]) {
        let packed = src[12].0;
        let mut hi = 0;
        for (tab, b) in self.high_projection.iter().zip(packed.to_le_bytes()) {
            hi ^= tab[b as usize];
        }
        // The tower generator is the polynomial element x, so x*hi needs one shift and a reduction.
        let lo = packed ^ (hi << 1) ^ ((0u64.wrapping_sub(hi >> 63)) & 0x1b);
        out[..5].fill(F64::ZERO);
        out[5..16].copy_from_slice(&src[..11]);
        out[16] = F64(hi);
        out[17] = src[11];
        out[18] = F64(lo);
        out[19..21].copy_from_slice(&src[13..15]);
        out[21] = fixed[2];
        out[22..25].copy_from_slice(&src[15..18]);
        out[25..28].fill(fixed[1]);
        out[28..33].copy_from_slice(&src[18..23]);
        out[33..36].fill(fixed[0]);
        out[36..41].copy_from_slice(&src[23..28]);
        out[41..44].fill(fixed[0]);
        out[44..48].copy_from_slice(&src[28..32]);
    }

    /// Expand a dyadic range within a block. At each depth, the prefix
    /// unambiguously selects its coordinate in the shared shift table.
    fn fixed(&self, first: usize, height: usize, buf: &mut [[F64; 512]; 3]) {
        let root = &self.roots[first / BLOCK];
        let pos = first % BLOCK;
        let mut values = root.values;
        let mut prefix = 1;
        for j in (height..10).rev() {
            let b = (pos >> j) & 1;
            let w = root.weights[j] + self.shifts[prefix] + F64((1 ^ b) as u64);
            for v in &mut values { *v *= w; }
            prefix = 2 * prefix + b;
        }
        for (row, x) in buf.iter_mut().zip(values) { row[0] = x; }
        let mut len = 1usize;
        for j in (0..height).rev() {
            let base = root.weights[j];
            if len < 8 {
                for i in (0..len).rev() {
                    let w = base + self.shifts[prefix + i];
                    for row in &mut *buf {
                        let x = row[i];
                        let hi = x * w;
                        row[2*i] = x + hi;
                        row[2*i+1] = hi;
                    }
                }
            } else {
                for i in (0..len).step_by(8).rev() {
                    let w = std::array::from_fn(|k| base + self.shifts[prefix + i + k]);
                    for row in &mut *buf {
                        let v: [F64;8] = row[i..i+8].try_into().unwrap();
                        split8(&v, &w, &mut row[2*i..2*i+16]);
                    }
                }
            }
            prefix *= 2;
            len *= 2;
        }
    }

    fn run(&self, first: usize, src: &[F64], dst: &mut [F64]) {
        let count = src.len() / 32;
        assert_eq!(dst.len(), count * 48);
        let mut offset = 0;
        let mut buf = [[F64::ZERO;512];3];
        while offset < count {
            let p = first + offset;
            let height = (count - offset).ilog2().min(p.trailing_zeros()).min(9) as usize;
            self.fixed(p, height, &mut buf);
            let n = 1usize << height;
            for j in 0..n {
                let row = offset + j;
                self.row(&src[32*row..32*(row+1)], &mut dst[48*row..48*(row+1)],
                    [buf[0][j],buf[1][j],buf[2][j]]);
            }
            offset += n;
        }
    }

    pub(super) fn open(&self, d: &pcs::open6::Deferred, msg: &[F64], pos: &[usize]) -> Vec<F64> {
        let source = d.rows(msg, pos);
        let mut full = vec![F64::ZERO; 48 * pos.len()];
        let mut a = 0;
        while a < pos.len() {
            let mut b = a + 1;
            while b < pos.len() && pos[b] == pos[b - 1] + 1 {
                b += 1;
            }
            self.run(pos[a], &source[32 * a..32 * b], &mut full[48 * a..48 * b]);
            a = b;
        }
        full
    }
}

pub(super) fn commit(
    o: &dyn Oracle,
    l: &fs6::params::Level,
    q: &[F64],
    r: usize,
    truncated: bool,
) -> Committed {
    const N: usize = 1 << 17;
    assert_eq!(l.ht as usize, 17 + r);
    assert!(verifier::subdomain::active());
    for &(slot, _) in &fs6::fixed::FIXED {
        assert!((0..N).all(|i| fs6::fixed::coefficient(slot, i) == Some(q[slot * N + i].0)));
    }
    assert!(q[41 * N..46 * N].iter().all(|v| *v == F64::ZERO));
    let mut msg = codeword_buffer(N * 32, N * 32);
    parallel::chunks_mut(&mut msg, 64 * 32, |t, tile| {
        for (j, &l) in SOURCE.iter().enumerate() {
            for (i, row) in tile.chunks_exact_mut(32).enumerate() {
                let k = t * 64 + i;
                let x = q[l * N + k];
                row[j] = if l == 29 {
                    let y = q[31 * N + k];
                    assert!((x.0 | y.0) <= 1);
                    F64(x.0 ^ (y.0 << 1))
                } else {
                    x
                };
            }
        }
    });
    let expansion = Expansion::new(l.ht);
    let merkle = fs6::merkle::InlineMerkle::new_pruned(l.ht, l.lv, truncated, merkle_skip(o, l));
    let sink = |first: usize, block: &[F64]| {
        thread_local! {static TILE:std::cell::RefCell<Vec<F64>>=const {std::cell::RefCell::new(Vec::new())};}
        TILE.with_borrow_mut(|tile| {
            tile.resize(512 * 48 + 8, F64::ZERO);
            let pad = tile.as_ptr().align_offset(64);
            for (i, rows) in block.chunks(512 * 32).enumerate() {
                let k = rows.len() / 32;
                let full = &mut tile[pad..pad + k * 48];
                expansion.run(first + 512 * i, rows, full);
                let bytes = primitives::cast_slice::<F64, u8>(full);
                merkle.sink_rows(o, first + 512 * i, bytes, 384, 16, 368, k);
            }
        });
    };
    let held = std::env::var("LVM6_COSET_HELD")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(16);
    let d = if o.name() == "service" {
        // The NTT can produce the next tile while a previous tile is in the
        // oracle. Ownership passes through the queues. A tile is recycled only
        // after its hashes have landed at the original row indices.
        use std::sync::{mpsc, Mutex};
        let n = parallel::num_threads().clamp(1, 30);
        let (free, available) = mpsc::sync_channel(3 * n);
        let available = Mutex::new(available);
        let (ready, waiting) = mpsc::sync_channel::<(usize, usize, Vec<F64>)>(3 * n);
        let waiting = Mutex::new(waiting);
        for _ in 0..3 * n {
            free.send(vec![F64::ZERO; 512 * 48 + 8]).unwrap();
        }
        std::thread::scope(|scope| {
            for _ in 0..n {
                scope.spawn(|| loop {
                    let item = waiting.lock().unwrap().recv();
                    let Ok((start, k, tile)) = item else { break };
                    let pad = tile.as_ptr().align_offset(64);
                    let bytes = primitives::cast_slice::<F64, u8>(&tile[pad..pad + k * 48]);
                    merkle.sink_rows(o, start, bytes, 384, 16, 368, k);
                    free.send(tile).unwrap();
                });
            }
            let produce = |first: usize, block: &[F64]| {
                for (i, rows) in block.chunks(512 * 32).enumerate() {
                    let mut tile = available.lock().unwrap().recv().unwrap();
                    let k = rows.len() / 32;
                    let start = first + 512 * i;
                    let pad = tile.as_ptr().align_offset(64);
                    expansion.run(start, rows, &mut tile[pad..pad + k * 48]);
                    ready.send((start, k, tile)).unwrap();
                }
            };
            let encoded = pcs::open6::Deferred::encode_coset(msg, 32, r, held, &produce);
            drop(ready);
            encoded
        })
    } else {
        pcs::open6::Deferred::encode_coset(msg, 32, r, held, &sink)
    };
    Committed {
        cw: Store::Packed(d, Box::new(expansion)),
        rw: 48,
        off: 2,
        n: 46,
        tree: merkle.finish(o),
    }
}
