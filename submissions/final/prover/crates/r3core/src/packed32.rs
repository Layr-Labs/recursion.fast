//! A GF(2^32) opening domain lets two subfield-valued columns share one GF(2^64) transform.
use super::*;

const SOURCE: [usize; 32] = [
    42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 30, 29, 28, 27, 25, 24, 23, 19, 18, 17, 16, 15, 11,
    10, 9, 8, 7, 3, 2, 1, 0,
];
const BLOCK: usize = 1024;
type HighProjection = [[u64; 256]; 8];

pub(super) struct Expansion {
    // For each block, position times its three fixed words is constant except at zero.
    numerators: Vec<[F64; 3]>,
    low: [F64; BLOCK],
    high_projection: Box<HighProjection>,
}

fn states_at(position: usize) -> [F64; 3] {
    let mut x = F64(verifier::subdomain::expand(position as u64));
    let mut w = [F64::ZERO; 17];
    for ((slot, scale), inverse) in w
        .iter_mut()
        .zip(fs6::fixed::SCALES)
        .zip(fs6::fixed::INVERSES)
    {
        *slot = x * F64(inverse);
        x = x * (x + F64(scale));
    }
    let scale = w[..10].iter().fold(F64::ONE, |a, &v| a * (F64::ONE + v));
    std::array::from_fn(|group| {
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
        let s = if group == 2 {
            scale * (F64::ONE + w[10])
        } else {
            scale
        };
        s * values[0]
    })
}

impl Expansion {
    fn new(height: u32) -> Self {
        let mut numerators = vec![[F64::ZERO; 3]; 1usize << (height - 10)];
        parallel::chunks_mut(&mut numerators, 32, |t, chunk| {
            for (j, v) in chunk.iter_mut().enumerate() {
                let p = (32 * t + j) * BLOCK;
                let at = states_at(p);
                *v = if p == 0 {
                    at
                } else {
                    let x = F64(verifier::subdomain::expand(p as u64));
                    at.map(|w| w * x)
                };
            }
        });
        let low = std::array::from_fn(|j| F64(verifier::subdomain::expand(j as u64)));
        let high_projection = Box::new(std::array::from_fn(|i| {
            std::array::from_fn(|b| {
                let packed = verifier::subdomain::contract((b as u64) << (8 * i));
                verifier::subdomain::expand(packed >> 32)
            })
        }));
        Self {
            numerators,
            low,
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

    fn run(&self, first: usize, src: &[F64], dst: &mut [F64]) {
        let count = src.len() / 32;
        assert_eq!(dst.len(), count * 48);
        let mut offset = 0;
        let mut prefix = [F64::ONE; BLOCK];
        while offset < count {
            let p = first + offset;
            let block = p / BLOCK;
            let lane = p % BLOCK;
            let n = (BLOCK - lane).min(count - offset);
            let numer = self.numerators[block];
            let mut inverse_product = F64::ONE;
            let base = F64(verifier::subdomain::expand((block * BLOCK) as u64));
            if block != 0 {
                for j in 0..n {
                    prefix[j] = inverse_product;
                    inverse_product *= base + self.low[lane + j];
                }
                inverse_product = inverse_product.inv();
            }
            for j in (0..n).rev() {
                let factor = if block == 0 {
                    if lane + j == 0 {
                        F64::ONE
                    } else {
                        F64::ZERO
                    }
                } else {
                    let inv = prefix[j] * inverse_product;
                    inverse_product *= base + self.low[lane + j];
                    inv
                };
                let row = offset + j;
                self.row(
                    &src[32 * row..32 * (row + 1)],
                    &mut dst[48 * row..48 * (row + 1)],
                    numer.map(|v| v * factor),
                );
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
    assert!(q[43 * N..46 * N].iter().all(|v| *v == F64::ZERO));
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
    let d = pcs::open6::Deferred::encode_coset(msg, 32, r, held, &sink);
    Committed {
        cw: Store::Packed(d, Box::new(expansion)),
        rw: 48,
        off: 2,
        n: 46,
        tree: merkle.finish(o),
    }
}
