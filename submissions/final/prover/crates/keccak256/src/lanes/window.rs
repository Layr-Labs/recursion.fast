//! Adjacent input windows for pruned binary commitments. Each output packet
//! represents LANES consecutive subtrees. Distinct32 and Aligned28 load
//! the four leaves of each quartet into the same lane of four packets.
//! Other layouts pair within each packet and join the two half packets.
use super::*;

type Digests = [Backend; 4];
type Digest = [u8; 32];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WindowRows {
    /// 48 words per row, first two are alignment padding (368 B leaf).
    Aligned46,
    /// 32 words per row, first four are alignment padding (224 B H19 leaf).
    Aligned28,
    /// 28 authenticated words in a contiguous child row (224 B leaf).
    Packed28,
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
fn leaf_aligned28<const CHILD: usize, const STRIDE: usize>(key: &[u64; 4], b: &mut [Backend; 34], window: &[u8]) -> Digests {
    const { assert!(CHILD < 4); }
    const { assert!(STRIDE == 224 || STRIDE == 256) };
    assert_eq!(window.len(), 4 * STRIDE * LANES);
    let data = &window[CHILD * STRIDE..];
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        // SAFETY: lane 7 reads row 28 + CHILD, at most 31 of 32 complete rows.
        unsafe {
            x86::fill_aligned28_quartet::<STRIDE, CHILD>(b, data.as_ptr());
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    for col in 4..32 {
        b[col] = Backend::load(&core::array::from_fn::<_, LANES, _>(|j| {
            u64::from_le_bytes(*data[4 * STRIDE * j + (STRIDE - 224) + 8 * (col - 4)..].first_chunk().unwrap())
        }));
    }
    for i in 0..4 {
        b[i] = Backend::splat(key[i]);
    }
    sponge(b)
}

#[inline(always)]
fn leaf_distinct32<const CHILD: usize>(key: &[u64; 4], b: &mut [Backend; 34], window: &[u64]) -> Digests {
    const { assert!(CHILD < 4); }
    assert_eq!(window.len(), 4 * 32 * LANES);
    let rows32 = &window[CHILD * 32..];
    for i in 0..4 {
        b[i] = Backend::splat(key[i]);
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        // SAFETY: lane 7 reads row 28 + CHILD, at most 31 of 32 complete rows.
        unsafe {
            x86::fill_distinct32_packet::<4>(b, rows32.as_ptr());
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        let load = |col: usize| {
            Backend::load(&core::array::from_fn::<_, LANES, _>(|j| rows32[128 * j + col]))
        };
        let f = |w: u64| u64::from((w as u32) ^ ((w >> 32) as u32));
        for i in 0..6 {
            b[4 + i] = load(i);
        }
        b[10] = load(9);
        b[11] = load(11);
        for i in 0..19 {
            b[12 + i] = load(13 + i);
        }
        b[31] = Backend::load(&core::array::from_fn::<_, LANES, _>(|j| {
            f(rows32[128 * j + 6]) | (f(rows32[128 * j + 7]) << 32)
        }));
        b[32] = Backend::load(&core::array::from_fn::<_, LANES, _>(|j| {
            f(rows32[128 * j + 8]) | (f(rows32[128 * j + 10]) << 32)
        }));
        b[33] = Backend::load(&core::array::from_fn::<_, LANES, _>(|j| {
            f(rows32[128 * j + 12]) | 0x8000_0101_0000_0000u64
        }));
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
fn pair<const TRIM: bool>(key: &[u64; 4], b: &mut [Backend; 17], a: Digests, c: Digests, level: usize) -> Digests {
    pair_impl::<TRIM, false>(key, b, a, c, level)
}

#[inline(always)]
/// `level`: the children's height (0: leaves), which tags a truncated node query under `LVM6_B_BIP224`
/// ([`crate::node_pad_word`]; the untagged lane 12 otherwise).
fn pair_impl<const TRIM: bool, const ALIGNED: bool>(
    key: &[u64; 4], b: &mut [Backend; 17], a: Digests, c: Digests, level: usize,
) -> Digests {
    for i in 0..4 {
        b[i] = Backend::splat(key[i]);
    }
    for j in 0..4 {
        (b[4 + j], b[8 + j]) = if ALIGNED { (a[j], c[j]) } else { split(a[j], c[j]) };
    }
    if TRIM {
        let clear = Backend::splat(!super_trim_mask());
        for j in [7, 11] {
            b[j] = Backend::chi(Backend::splat(0), clear, b[j]);
        }
        if crate::TRIM_BIP224 {
            b[12] = Backend::splat(crate::node_pad_word(level));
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
            let left = pair::<TRIM>(key, &mut node, l0, l1, 0);
            let r0 = leaf::<W>(key, &mut b, &window[2 * packet..3 * packet]);
            let r1 = leaf::<W>(key, &mut b, &window[3 * packet..]);
            let right = pair::<TRIM>(key, &mut node, r0, r1, 0);
            let mut cur = pair::<TRIM>(key, &mut node, left, right, 1);
            let h = i.trailing_ones() as usize;
            for (j, &prev) in pending[..h].iter().enumerate() {
                cur = pair::<TRIM>(key, &mut node, prev, cur, j + 2);
            }
            pending[h] = cur;
        }
        let mut st = [zero; STATE_LANES];
        st[..4].copy_from_slice(&pending[depth - 2]);
        digests(&st, out.as_flattened_mut().try_into().unwrap());
    }
}

/// Contiguous window hashing for H19 28-column rows (`stride = 224 or 256 B`, `off = 0 or 32 B`, `len = 224 B`, 2 Keccak blocks).
fn windows_aligned28<const TRIM: bool, const STRIDE: usize>(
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
    let packet = LANES * STRIDE;
    let mut pending = [[zero; 4]; 6];
    for (group, out) in data
        .chunks_exact(packet << depth)
        .zip(roots.chunks_exact_mut(LANES))
    {
        for (i, window) in group.chunks_exact(4 * packet).enumerate() {
            let l0 = leaf_aligned28::<0, STRIDE>(key, &mut b, window);
            let l1 = leaf_aligned28::<1, STRIDE>(key, &mut b, window);
            let left = pair_impl::<TRIM, true>(key, &mut node, l0, l1, 0);
            let r0 = leaf_aligned28::<2, STRIDE>(key, &mut b, window);
            let r1 = leaf_aligned28::<3, STRIDE>(key, &mut b, window);
            let right = pair_impl::<TRIM, true>(key, &mut node, r0, r1, 0);
            let mut cur = pair_impl::<TRIM, true>(key, &mut node, left, right, 1);
            let h = i.trailing_ones() as usize;
            for (j, &prev) in pending[..h].iter().enumerate() {
                cur = pair::<TRIM>(key, &mut node, prev, cur, j + 2);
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
    depth: usize,
    roots: &mut [Digest],
) {
    let zero = Backend::splat(0);
    let mut b = [zero; 34];
    let mut node = [zero; 17];
    node[12] = Backend::splat(u64::from(PAD_FIRST));
    node[16] = Backend::splat(END_BIT);
    let packet = LANES * 32;
    let mut pending = [[zero; 4]; 6];
    for (group, out) in rows32.chunks_exact(packet << depth).zip(roots.chunks_exact_mut(LANES)) {
        for (i, window) in group.chunks_exact(4 * packet).enumerate() {
            // Lane j carries the subtree rooted at rows 4*j through 4*j + 3.
            // These three pairs do not need any cross-lane permutations.
            let l0 = leaf_distinct32::<0>(key, &mut b, window);
            let l1 = leaf_distinct32::<1>(key, &mut b, window);
            let left = pair_impl::<TRIM, true>(key, &mut node, l0, l1, 0);
            let r0 = leaf_distinct32::<2>(key, &mut b, window);
            let r1 = leaf_distinct32::<3>(key, &mut b, window);
            let right = pair_impl::<TRIM, true>(key, &mut node, r0, r1, 0);
            let mut cur = pair_impl::<TRIM, true>(key, &mut node, left, right, 1);
            let h = i.trailing_ones() as usize;
            for (j, &prev) in pending[..h].iter().enumerate() {
                cur = pair::<TRIM>(key, &mut node, prev, cur, j + 2);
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
        Packed28 => 224,
    };
    if roots.len().checked_mul(stride << depth) != Some(data.len()) {
        return false;
    }
    // H (bip224): these kernels hash untagged leaves; a truncated tree's raw leaves are tagged (`row ‖ 0x00`)
    if trim && crate::TRIM_BIP224 {
        return false;
    }
    let k = &core::array::from_fn(|i| u64::from_le_bytes(*key[8 * i..].first_chunk().unwrap()));
    match (layout, trim) {
        (Aligned46, false) => windows::<48, false>(k, data, depth, roots),
        (Aligned28, false) => windows_aligned28::<false, 256>(k, data, depth, roots),
        (Packed28, false) => windows_aligned28::<false, 224>(k, data, depth, roots),
        (Aligned28, true) => windows_aligned28::<true, 256>(k, data, depth, roots),
        (Packed28, true) => windows_aligned28::<true, 224>(k, data, depth, roots),
        (Full32, false) => windows::<32, false>(k, data, depth, roots),
        (Full32, true) => windows::<32, true>(k, data, depth, roots),
        _ => return false,
    }
    true
}

/// Contiguous 2-block window hashing for 32-word distinct Shape-B L0 rows (237-byte projected leaves).
pub fn hash_windows_distinct32(
    key: &Digest,
    rows32: &[u64],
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
    if rows32.len() != n_leaves * 32 {
        return false;
    }
    let k = &core::array::from_fn(|i| u64::from_le_bytes(*key[8 * i..].first_chunk().unwrap()));
    if trim {
        windows_distinct32::<true>(k, rows32, depth, roots);
    } else {
        windows_distinct32::<false>(k, rows32, depth, roots);
    }
    true
}
