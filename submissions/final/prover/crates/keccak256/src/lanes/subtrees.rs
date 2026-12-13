//! SIMD across independent Merkle subtrees. The leaf record is always opened in
//! full. Preserve the exact keyed sponge, but keep each child in four vectors
//! until its parent consumes it. Only the roots cross the byte boundary.
use super::*;

type Head = [Backend; 4];
type Digest = [u8; OUT_LEN];

/// The C35 transform stores 32 words. Its other inputs are the three public
/// sponge values, then the high and low projections of source word 12.
#[derive(Clone, Copy)]
pub enum LeafBatch<'a> {
    Rows {
        bytes: &'a [u8],
        stride: usize,
        offset: usize,
        len: usize,
    },
    C35 {
        packed: &'a [u8],
        extra: &'a [[u64; 5]],
    },
}

#[inline(always)]
fn hash<const N: usize>(buf: &mut [Backend; N]) -> Head {
    const {
        assert!(N >= 17 && N % 17 == 0);
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        // SAFETY: N is an integral number of padded rate blocks. Mode 1
        // requires 17 vectors for the first input and returns only five.
        let p = buf.as_mut_ptr();
        unsafe {
            x86::rf_keccak_permute8_zero_cap(p.cast(), 1, p.add(RATE_LANES).cast(), N / RATE_LANES - 1, 0);
        }
        buf[..4].try_into().unwrap()
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        let mut state = [Backend::splat(0); STATE_LANES];
        for (i, block) in buf.chunks_exact(RATE_LANES).enumerate() {
            for (a, b) in state.iter_mut().zip(block) {
                *a = a.xor(*b);
            }
            if (i + 1) * RATE_LANES == N {
                Backend::permute_state_first_row(&mut state);
            } else {
                Backend::permute_state(&mut state);
            }
        }
        state[..4].try_into().unwrap()
    }
}

#[inline(always)]
fn read<const W: usize>(dst: &mut [Backend; W], data: &[u8], at: &[usize; LANES]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        // SAFETY: the bounds test covers the last byte of every vector load.
        assert!(at.iter().all(|&a| a <= data.len() && W * 8 <= data.len() - a));
        unsafe {
            x86::absorb_keyed_const::<W>(dst, data.as_ptr(), at, 0);
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    for (j, slot) in dst.iter_mut().enumerate() {
        *slot = Backend::load(&core::array::from_fn::<_, LANES, _>(|l| {
            u64::from_le_bytes(*data[at[l] + 8 * j..].first_chunk().unwrap())
        }));
    }
}

#[inline(always)]
fn parent<const TRIM: bool>(key: Head, left: Head, right: Head) -> Head {
    let zero = Backend::splat(0);
    let mut b = [zero; 17];
    b[..4].copy_from_slice(&key);
    b[4..8].copy_from_slice(&left);
    b[8..12].copy_from_slice(&right);
    if TRIM {
        let clear = Backend::splat(!super_trim_mask());
        // chi(0, clear, x) = x & !clear.
        b[7] = Backend::chi(zero, clear, b[7]);
        b[11] = Backend::chi(zero, clear, b[11]);
    }
    b[12] = Backend::splat(PAD_FIRST.into());
    b[16] = Backend::splat(END_BIT);
    hash(&mut b)
}

/// Packet j holds the digest at offset j from the left boundary of
/// each of LANES disjoint subtrees. The binary carry combines adjacent
/// ranges in each lane, keeping left and right in their original order.
#[inline]
fn reduce<const TRIM: bool>(
    key: Head,
    depth: usize,
    out: &mut [Digest],
    mut leaf: impl FnMut(usize, usize) -> Head,
) {
    let width = 1usize << depth;
    let mut stack = [[Backend::splat(0); 4]; 11];
    for (packet, dst) in out.chunks_exact_mut(LANES).enumerate() {
        for j in 0..width {
            let mut h = leaf(packet * LANES * width + j, width);
            let carries = j.trailing_ones() as usize;
            for &left in &stack[..carries] {
                h = parent::<TRIM>(key, left, h);
            }
            stack[carries] = h;
        }
        let mut state = [Backend::splat(0); STATE_LANES];
        state[..4].copy_from_slice(&stack[depth]);
        digests(&state, dst.as_flattened_mut().try_into().unwrap());
    }
}

#[inline]
fn rows<const W: usize, const N: usize, const TRIM: bool>(
    key: Head,
    bytes: &[u8],
    stride: usize,
    off: usize,
    depth: usize,
    out: &mut [Digest],
) {
    const {
        assert!(N == ((4 + W) / RATE_LANES + 1) * RATE_LANES);
    }
    let mut b = [Backend::splat(0); N];
    b[4 + W] = Backend::splat(PAD_FIRST.into());
    b[N - 1] = b[N - 1].xor(Backend::splat(END_BIT));
    reduce::<TRIM>(key, depth, out, |start, width| {
        let at = core::array::from_fn(|l| (start + width * l) * stride + off);
        b[..4].copy_from_slice(&key);
        read::<W>((&mut b[4..4 + W]).try_into().unwrap(), bytes, &at);
        hash(&mut b)
    });
}

/// Fill the keyed 400-byte image directly from its columns. Word indices
/// below include the four key words. The five zeros, ten fixed positions
/// and tower split are identical to packed32::Expansion::row after removing
/// its two alignment words. No full expanded row is stored.
fn c35(key: Head, packed: &[u8], extra: &[[u64; 5]], depth: usize, out: &mut [Digest]) {
    let zero = Backend::splat(0);
    let mut b = [zero; 51];
    b[50] = Backend::splat(u64::from(PAD_FIRST) | END_BIT);
    reduce::<true>(key, depth, out, |start, width| {
        let idx: [usize; LANES] = core::array::from_fn(|l| start + l * width);
        let at = idx.map(|r| r * 256);
        let mut x = [zero; 32];
        read(&mut x, packed, &at);
        let [a, f, g, hi, lo] = core::array::from_fn(|j| Backend::load(&idx.map(|i| extra[i][j])));
        b[..4].copy_from_slice(&key);
        b[4..7].fill(zero);
        b[7..18].copy_from_slice(&x[..11]);
        b[18] = hi;
        b[19] = x[11];
        b[20] = lo;
        b[21..23].copy_from_slice(&x[13..15]);
        b[23] = g;
        b[24..27].copy_from_slice(&x[15..18]);
        b[27..30].fill(f);
        b[30..35].copy_from_slice(&x[18..23]);
        b[35..38].fill(a);
        b[38..43].copy_from_slice(&x[23..28]);
        b[43..46].fill(a);
        b[46..50].copy_from_slice(&x[28..32]);
        hash(&mut b)
    });
}

/// Return false without writing if a full packet or supported layout is
/// unavailable. The caller then uses the ordinary level-by-level builder.
pub fn hash_subtrees(
    key: &[u8; 32],
    batch: LeafBatch<'_>,
    depth: usize,
    trim: bool,
    out: &mut [Digest],
) -> bool {
    if !(1..=10).contains(&depth) || out.is_empty() || out.len() % LANES != 0 {
        return false;
    }
    let Some(n) = out.len().checked_mul(1usize << depth) else {
        return false;
    };
    let key =
        core::array::from_fn(|i| Backend::splat(u64::from_le_bytes(*key[8 * i..].first_chunk().unwrap())));
    match batch {
        LeafBatch::Rows {
            bytes,
            stride,
            offset,
            len,
        } => {
            let end = (n - 1)
                .checked_mul(stride)
                .and_then(|v| v.checked_add(offset))
                .and_then(|v| v.checked_add(len));
            if !matches!(end, Some(v) if v <= bytes.len()) {
                return false;
            }
            match (len, trim) {
                (368, false) => rows::<46, 51, false>(key, bytes, stride, offset, depth, out),
                (256, false) => rows::<32, 51, false>(key, bytes, stride, offset, depth, out),
                (256, true) => rows::<32, 51, true>(key, bytes, stride, offset, depth, out),
                (512, true) => rows::<64, 85, true>(key, bytes, stride, offset, depth, out),
                _ => return false,
            }
        }
        LeafBatch::C35 { packed, extra } => {
            if !trim || extra.len() != n || n.checked_mul(256) != Some(packed.len()) {
                return false;
            }
            c35(key, packed, extra, depth, out);
        }
    }
    true
}
