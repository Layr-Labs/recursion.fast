//! Adjacent input windows for pruned binary commitments. Each output packet
//! represents LANES consecutive subtrees. Pair within a packet, then join
//! the two half packets. The cursor never jumps between distant subtrees.
use super::*;

type Digests = [Backend; 4];
type Digest = [u8; 32];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WindowRows {
    /// 48 words per row, first two are alignment padding (368 B leaf).
    Aligned46,
    /// 32 words per row, first four are alignment padding (224 B H19 leaf).
    Aligned28,
    /// 32 authenticated words in a contiguous row (256 B leaf).
    Full32,
}

#[inline(always)]
fn sponge<const N: usize>(input: &mut [Backend; N]) -> Digests {
    const {
        assert!(N == 17 || N == 34 || N == 51);
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        // SAFETY: 17 readable vectors plus N/17 - 1 entire extra blocks.
        // Mode 1 only overwrites words 0..5. Callers restore them each time.
        let p = input.as_mut_ptr();
        unsafe {
            x86::rf_keccak_permute8_zero_cap(p.cast(), 1, p.add(17).cast(), N / 17 - 1, 0);
        }
        input[..4].try_into().unwrap()
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        let mut state = [Backend::splat(0); STATE_LANES];
        for (i, block) in input.chunks_exact(17).enumerate() {
            for (s, &x) in state.iter_mut().zip(block) {
                *s = s.xor(x);
            }
            if (i + 1) * 17 == N {
                Backend::permute_state_first_row(&mut state);
            } else {
                Backend::permute_state(&mut state);
            }
        }
        state[..4].try_into().unwrap()
    }
}

/// A single base address and compile-time displacements for all rows in a packet.
#[inline(always)]
fn read<const W: usize>(data: &[u8], dst: &mut [Backend; W]) {
    assert_eq!(data.len(), W * 8 * LANES);
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        let bases = core::array::from_fn(|j| j * W * 8);
        // SAFETY: the length check covers every complete row.
        unsafe {
            x86::absorb_keyed_const::<W>(dst, data.as_ptr(), &bases, 0);
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    for (i, d) in dst.iter_mut().enumerate() {
        *d = Backend::load(&core::array::from_fn::<_, LANES, _>(|j| {
            u64::from_le_bytes(*data[8 * (W * j + i)..].first_chunk().unwrap())
        }));
    }
}

#[inline(always)]
fn leaf<const W: usize>(key: &[u64; 4], b: &mut [Backend; 51], data: &[u8]) -> Digests {
    match W {
        48 => {
            // Read the aligned image. The last two key words replace the alignment words.
            read::<48>(data, (&mut b[2..50]).try_into().unwrap());
        }
        32 => read::<32>(data, (&mut b[4..36]).try_into().unwrap()),
        _ => unreachable!(),
    }
    for i in 0..4 {
        b[i] = Backend::splat(key[i]);
    }
    sponge(b)
}

#[inline(always)]
fn leaf_aligned28(key: &[u64; 4], b: &mut [Backend; 34], data: &[u8]) -> Digests {
    assert_eq!(data.len(), 32 * 8 * LANES);
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        let bases = core::array::from_fn(|j| j * 32 * 8);
        // SAFETY: length check covers 8 complete 32-word rows; words 0..4 are dead zero padding overwritten by `key`.
        unsafe {
            x86::absorb_keyed_aligned28((&mut b[4..32]).try_into().unwrap(), data.as_ptr(), &bases);
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    for i in 4..32 {
        b[i] = Backend::load(&core::array::from_fn::<_, LANES, _>(|j| {
            u64::from_le_bytes(*data[8 * (32 * j + i)..].first_chunk().unwrap())
        }));
    }
    for i in 0..4 {
        b[i] = Backend::splat(key[i]);
    }
    sponge(b)
}

#[inline(always)]
fn leaf_distinct32(
    key: &[u64; 4],
    b: &mut [Backend; 51],
    rows32: &[u64],
    f0: &[u64],
    f1: &[u64],
    f2: &[u64],
) -> Digests {
    assert_eq!(rows32.len(), 32 * LANES);
    assert_eq!(f0.len(), LANES);
    assert_eq!(f1.len(), LANES);
    assert_eq!(f2.len(), LANES);
    for i in 0..4 {
        b[i] = Backend::splat(key[i]);
    }
    // b[5..8] stay zero; restore b[4] after the previous mode-1 permutation.
    b[4] = Backend::splat(0);
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        // SAFETY: length assertions cover 8 rows of 32 words and 8 fixed words each.
        unsafe {
            x86::fill_distinct32_packet(b, rows32.as_ptr(), f0.as_ptr(), f1.as_ptr(), f2.as_ptr());
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        let v0 = Backend::load(f0);
        let v1 = Backend::load(f1);
        let v2 = Backend::load(f2);
        let mut x = [Backend::splat(0); 32];
        for (i, d) in x.iter_mut().enumerate() {
            *d = Backend::load(&core::array::from_fn::<_, LANES, _>(|j| rows32[32 * j + i]));
        }
        b[8..23].copy_from_slice(&x[..15]);
        b[23] = v2;
        b[24..27].copy_from_slice(&x[15..18]);
        b[27..30].fill(v1);
        b[30..35].copy_from_slice(&x[18..23]);
        b[35..38].fill(v0);
        b[38..43].copy_from_slice(&x[23..28]);
        b[43..46].fill(v0);
        b[46..50].copy_from_slice(&x[28..32]);
    }
    sponge(b)
}

/// Given two consecutive packets, extract even/odd children in parent order.
#[inline(always)]
fn split(a: Backend, b: Backend) -> (Backend, Backend) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        x86::siblings(a, b)
    }
    #[cfg(target_arch = "aarch64")]
    {
        arm::siblings(a, b)
    }
    #[cfg(not(any(
        target_arch = "aarch64",
        all(target_arch = "x86_64", target_feature = "avx512f")
    )))]
    {
        let mut v = [0u64; 2 * LANES];
        a.store(&mut v[..LANES]);
        b.store(&mut v[LANES..]);
        let which = |bit: usize| Backend::load(&core::array::from_fn::<_, LANES, _>(|j| v[2 * j + bit]));
        (which(0), which(1))
    }
}

#[inline(always)]
fn pair<const TRIM: bool>(key: &[u64; 4], b: &mut [Backend; 17], a: Digests, c: Digests) -> Digests {
    for i in 0..4 {
        b[i] = Backend::splat(key[i]);
    }
    for j in 0..4 {
        (b[4 + j], b[8 + j]) = split(a[j], c[j]);
    }
    if TRIM {
        let clear = Backend::splat(!super_trim_mask());
        for j in [7, 11] {
            b[j] = Backend::chi(Backend::splat(0), clear, b[j]);
        }
    }
    sponge(b)
}

/// Group four leaf packets at one cursor, fold twice, and carry the result
/// through the remaining levels (`depth` in `5..=7`). At carry level h, each
/// digest spans `4 * 2^h` leaves. Left and right always denote adjacent intervals.
fn windows<const W: usize, const TRIM: bool>(
    key: &[u64; 4],
    data: &[u8],
    depth: usize,
    roots: &mut [Digest],
) {
    const {
        assert!(W == 32 || W == 48);
    }
    let zero = Backend::splat(0);
    let mut b = [zero; 51];
    let pad = if W == 32 { 36 } else { 50 };
    b[pad] = Backend::splat(u64::from(PAD_FIRST));
    b[50] = b[50].xor(Backend::splat(END_BIT));
    let mut node = [zero; 17];
    node[12] = Backend::splat(u64::from(PAD_FIRST));
    node[16] = Backend::splat(END_BIT);
    let packet = LANES * W * 8;
    let mut pending = [[zero; 4]; 6];
    for (group, out) in data
        .chunks_exact(packet << depth)
        .zip(roots.chunks_exact_mut(LANES))
    {
        for (i, window) in group.chunks_exact(4 * packet).enumerate() {
            let l0 = leaf::<W>(key, &mut b, &window[..packet]);
            let l1 = leaf::<W>(key, &mut b, &window[packet..2 * packet]);
            let left = pair::<TRIM>(key, &mut node, l0, l1);
            let r0 = leaf::<W>(key, &mut b, &window[2 * packet..3 * packet]);
            let r1 = leaf::<W>(key, &mut b, &window[3 * packet..]);
            let right = pair::<TRIM>(key, &mut node, r0, r1);
            let mut cur = pair::<TRIM>(key, &mut node, left, right);
            let h = i.trailing_ones() as usize;
            for &prev in &pending[..h] {
                cur = pair::<TRIM>(key, &mut node, prev, cur);
            }
            pending[h] = cur;
        }
        let mut st = [zero; STATE_LANES];
        st[..4].copy_from_slice(&pending[depth - 2]);
        digests(&st, out.as_flattened_mut().try_into().unwrap());
    }
}

/// Contiguous window hashing for H19 28-column rows (`stride = 256 B`, `off = 32 B`, `len = 224 B`, 2 Keccak blocks).
fn windows_aligned28<const TRIM: bool>(
    key: &[u64; 4],
    data: &[u8],
    depth: usize,
    roots: &mut [Digest],
) {
    let zero = Backend::splat(0);
    let mut b = [zero; 34];
    b[32] = Backend::splat(u64::from(PAD_FIRST));
    b[33] = Backend::splat(END_BIT);
    let mut node = [zero; 17];
    node[12] = Backend::splat(u64::from(PAD_FIRST));
    node[16] = Backend::splat(END_BIT);
    let packet = LANES * 32 * 8;
    let mut pending = [[zero; 4]; 6];
    for (group, out) in data
        .chunks_exact(packet << depth)
        .zip(roots.chunks_exact_mut(LANES))
    {
        for (i, window) in group.chunks_exact(4 * packet).enumerate() {
            let l0 = leaf_aligned28(key, &mut b, &window[..packet]);
            let l1 = leaf_aligned28(key, &mut b, &window[packet..2 * packet]);
            let left = pair::<TRIM>(key, &mut node, l0, l1);
            let r0 = leaf_aligned28(key, &mut b, &window[2 * packet..3 * packet]);
            let r1 = leaf_aligned28(key, &mut b, &window[3 * packet..]);
            let right = pair::<TRIM>(key, &mut node, r0, r1);
            let mut cur = pair::<TRIM>(key, &mut node, left, right);
            let h = i.trailing_ones() as usize;
            for &prev in &pending[..h] {
                cur = pair::<TRIM>(key, &mut node, prev, cur);
            }
            pending[h] = cur;
        }
        let mut st = [zero; STATE_LANES];
        st[..4].copy_from_slice(&pending[depth - 2]);
        digests(&st, out.as_flattened_mut().try_into().unwrap());
    }
}

fn windows_distinct32<const TRIM: bool>(
    key: &[u64; 4],
    rows32: &[u64],
    f0: &[u64],
    f1: &[u64],
    f2: &[u64],
    depth: usize,
    roots: &mut [Digest],
) {
    let zero = Backend::splat(0);
    let mut b = [zero; 51];
    b[50] = Backend::splat(u64::from(PAD_FIRST) | END_BIT);
    let mut node = [zero; 17];
    node[12] = Backend::splat(u64::from(PAD_FIRST));
    node[16] = Backend::splat(END_BIT);
    let group_rows = LANES << depth;
    let mut pending = [[zero; 4]; 6];
    for (g, out) in roots.chunks_exact_mut(LANES).enumerate() {
        let base_row = g * group_rows;
        for i in 0..(1usize << (depth - 2)) {
            let w0 = base_row + i * 4 * LANES;
            let w1 = w0 + LANES;
            let w2 = w0 + 2 * LANES;
            let w3 = w0 + 3 * LANES;
            let l0 = leaf_distinct32(key, &mut b, &rows32[w0 * 32..(w0 + LANES) * 32], &f0[w0..w1], &f1[w0..w1], &f2[w0..w1]);
            let l1 = leaf_distinct32(key, &mut b, &rows32[w1 * 32..(w1 + LANES) * 32], &f0[w1..w2], &f1[w1..w2], &f2[w1..w2]);
            let left = pair::<TRIM>(key, &mut node, l0, l1);
            let r0 = leaf_distinct32(key, &mut b, &rows32[w2 * 32..(w2 + LANES) * 32], &f0[w2..w3], &f1[w2..w3], &f2[w2..w3]);
            let r1 = leaf_distinct32(key, &mut b, &rows32[w3 * 32..(w3 + LANES) * 32], &f0[w3..w3 + LANES], &f1[w3..w3 + LANES], &f2[w3..w3 + LANES]);
            let right = pair::<TRIM>(key, &mut node, r0, r1);
            let mut cur = pair::<TRIM>(key, &mut node, left, right);
            let h = i.trailing_ones() as usize;
            for &prev in &pending[..h] {
                cur = pair::<TRIM>(key, &mut node, prev, cur);
            }
            pending[h] = cur;
        }
        let mut st = [zero; STATE_LANES];
        st[..4].copy_from_slice(&pending[depth - 2]);
        digests(&st, out.as_flattened_mut().try_into().unwrap());
    }
}

/// Full packets only. A declined request leaves the output unchanged.
pub fn hash_windows(
    key: &Digest,
    layout: WindowRows,
    data: &[u8],
    depth: usize,
    trim: bool,
    roots: &mut [Digest],
) -> bool {
    use WindowRows::*;
    if LANES < 2 || !matches!(depth, 5 | 6 | 7) || roots.is_empty() || roots.len() % LANES != 0 {
        return false;
    }
    let stride = match layout {
        Aligned46 => 384,
        Aligned28 | Full32 => 256,
    };
    if roots.len().checked_mul(stride << depth) != Some(data.len()) {
        return false;
    }
    let k = &core::array::from_fn(|i| u64::from_le_bytes(*key[8 * i..].first_chunk().unwrap()));
    match (layout, trim) {
        (Aligned46, false) => windows::<48, false>(k, data, depth, roots),
        (Aligned28, false) => windows_aligned28::<false>(k, data, depth, roots),
        (Aligned28, true) => windows_aligned28::<true>(k, data, depth, roots),
        (Full32, false) => windows::<32, false>(k, data, depth, roots),
        (Full32, true) => windows::<32, true>(k, data, depth, roots),
        _ => return false,
    }
    true
}

/// Contiguous window hashing for 32-word distinct Shape-B L0 rows plus SoA `(f0, f1, f2)`.
pub fn hash_windows_distinct32(
    key: &Digest,
    rows32: &[u64],
    f0: &[u64],
    f1: &[u64],
    f2: &[u64],
    depth: usize,
    trim: bool,
    roots: &mut [Digest],
) -> bool {
    if LANES < 2 || !matches!(depth, 5 | 6 | 7) || roots.is_empty() || roots.len() % LANES != 0 {
        return false;
    }
    let Some(n_leaves) = roots.len().checked_shl(depth as u32) else {
        return false;
    };
    if rows32.len() != n_leaves * 32 || f0.len() != n_leaves || f1.len() != n_leaves || f2.len() != n_leaves {
        return false;
    }
    let k = &core::array::from_fn(|i| u64::from_le_bytes(*key[8 * i..].first_chunk().unwrap()));
    if trim {
        windows_distinct32::<true>(k, rows32, f0, f1, f2, depth, roots);
    } else {
        windows_distinct32::<false>(k, rows32, f0, f1, f2, depth, roots);
    }
    true
}
