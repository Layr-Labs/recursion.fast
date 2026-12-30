//! TwinRows revision. Full27 and leaf2_q from odinfree 895d53b9.
//! Added position_512 for the second tree and extended the reference tests.
//! Adjacent input windows for pruned binary commitments. Each output packet
//! represents LANES consecutive subtrees. Pair within a packet, then join
//! the two half packets. The cursor never jumps between distant subtrees.
use super::*;

type Digests = [Backend; 4];
type Digest = [u8; 32];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WindowRows {
    /// 48 words per row, first two are alignment padding (3-perm).
    Aligned46,
    /// 36 source words, expanded in registers to the 46 authenticated words (3-perm).
    Distinct36,
    /// 32 authenticated words in a contiguous row (3-perm).
    Full32,
    /// 29 authenticated words (`232 B`) in a contiguous row (2-perm, `P17-2PERM`).
    Full29,
    /// 28 authenticated words (`224 B`) in a contiguous row (2-perm, `P17-2PERM`).
    Full28,
    /// 27 authenticated words (`216 B`) in a contiguous row (2-perm, `MASK27` P17_EVERY L0).
    Full27,
    /// 54 authenticated words, contiguous Mask54.
    Full54,
    /// 64 authenticated words, full four rates plus padding.
    Full64,
    /// 58 authenticated words (`464 B`) in a contiguous row (4-perm, Shape-B `58L` `PACK19_WIN4`).
    Full58,
    /// 60 authenticated words (`480 B`) in a contiguous row (4-perm, Shape-B `60L` `PACK19_WIN4`).
    Full60,
    /// 64 words per row (`512 B`), first four are alignment padding, trailing 60 authenticated (`480 B`, 4-perm).
    Aligned60,
}

#[inline(always)]
fn sponge<const N: usize>(input: &mut [Backend; N]) -> Digests {
    const {
        assert!(N == 17 || N == 34 || N == 51 || N == 68 || N == 85);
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

/// Extract `LANES` 32-byte digests directly from the four head lanes without staging a 25-lane state array.
#[inline(always)]
fn digests4(head: &Digests, out: &mut [u8; LANES * OUT_LEN]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        // SAFETY: `head` has 4 readable `Avx512` lanes and `out` is 256 writable bytes.
        unsafe { x86::digests_head_ptr(head.as_ptr(), out) };
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        let mut words = [[0u64; LANES]; 4];
        for (lane, w) in head.iter().zip(&mut words) {
            lane.store(w);
        }
        for (l, digest) in out.as_chunks_mut::<OUT_LEN>().0.iter_mut().enumerate() {
            for (w, bytes) in digest.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                *bytes = words[w][l].to_le_bytes();
            }
        }
    }
}

/// Inline copy of `Backend` lanes without triggering `vzeroupper; callq memcpy` on AVX-512.
#[inline(always)]
fn copy_lanes(dst: &mut [Backend], src: &[Backend]) {
    debug_assert_eq!(dst.len(), src.len());
    for (d, &s) in dst.iter_mut().zip(src) {
        *d = s;
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        // SAFETY: empty asm barrier prevents LoopIdiomRecognize from lowering to `memcpy`.
        unsafe {
            core::arch::asm!("", options(nostack, preserves_flags));
        }
    }
}

/// A single base address and compile-time displacements for all rows in a packet, writing directly into
/// uninitialized lane storage `dst` (`W` writable `Backend` entries).
#[inline(always)]
unsafe fn read_uninit<const W: usize>(data: &[u8], dst: *mut Backend) {
    assert_eq!(data.len(), W * 8 * LANES);
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        let bases = core::array::from_fn(|j| j * W * 8);
        // SAFETY: caller guarantees `W` writable `Avx512` lanes at `dst`; length check covers every read.
        unsafe {
            x86::absorb_keyed_const_ptr::<W>(dst, data.as_ptr(), &bases, 0);
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    for i in 0..W {
        let v = Backend::load(&core::array::from_fn::<_, LANES, _>(|j| {
            u64::from_le_bytes(*data[8 * (W * j + i)..].first_chunk().unwrap())
        }));
        // SAFETY: caller guarantees `W` writable `Backend` lanes at `dst`.
        unsafe { dst.add(i).write(v) };
    }
}

/// A single base address and compile-time displacements for all rows in a packet.
#[inline(always)]
fn read<const W: usize>(data: &[u8], dst: &mut [Backend; W]) {
    // SAFETY: `dst` has `W` writable `Backend` elements.
    unsafe { read_uninit::<W>(data, dst.as_mut_ptr()) };
}

#[inline(always)]
fn leaf<const W: usize>(key: &[u64; 4], b: &mut [Backend; 51], data: &[u8]) -> Digests {
    match W {
        48 => {
            // Read the aligned image. The last two key words replace the alignment words.
            read::<48>(data, (&mut b[2..50]).try_into().unwrap());
        }
        36 => {
            let mut x = core::mem::MaybeUninit::<[Backend; 36]>::uninit();
            // SAFETY: `read_uninit::<36>` initializes all 36 `Backend` entries before `assume_init`.
            let x = unsafe {
                read_uninit::<36>(data, x.as_mut_ptr().cast());
                x.assume_init()
            };
            // b[5] and b[6] stay zero. Restore b[4] after the previous permutation.
            b[4] = Backend::splat(0);
            copy_lanes(&mut b[7..27], &x[..20]);
            b[27..30].fill(x[20]);
            copy_lanes(&mut b[30..35], &x[21..26]);
            b[35..38].fill(x[26]);
            copy_lanes(&mut b[38..43], &x[27..32]);
            b[43..46].fill(x[26]);
            copy_lanes(&mut b[46..50], &x[32..36]);
        }
        32 => read::<32>(data, (&mut b[4..36]).try_into().unwrap()),
        _ => unreachable!(),
    }
    for i in 0..4 {
        b[i] = Backend::splat(key[i]);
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

#[inline(always)]
fn leaf2<const W: usize>(key: &[u64; 4], b: &mut [Backend; 34], data: &[u8]) -> Digests {
    const {
        assert!(W == 27 || W == 28 || W == 29);
    }
    read::<W>(data, (&mut b[4..4 + W]).try_into().unwrap());
    for i in 0..4 {
        b[i] = Backend::splat(key[i]);
    }
    sponge(b)
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
#[inline(always)]
fn leaf2_q<const W: usize, const Q: usize>(key: &[u64; 4], b: &mut [Backend; 34], chunk: &[u8], k: usize) -> Digests {
    const {
        assert!(W == 27 || W == 28 || W == 29);
    }
    read_q::<W, W, 0, Q>(chunk, k, (&mut b[4..4 + W]).try_into().unwrap());
    for i in 0..4 {
        b[i] = Backend::splat(key[i]);
    }
    sponge(b)
}

/// Hoisted toggle (`LVM6_PACK30A_WIN=8|4|0`, default `8`) for Dossier 109 Part A (`Pack-v30A`):
/// `Q=8` Octet-per-Lane (`-90.3%` `vpermt2q`) or `Q=4` Quartet-per-Lane (`-77.4%` `vpermt2q`) + Skip-Align-Load.
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
#[inline]
fn pack30a_win_mode() -> usize {
    static MODE: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *MODE.get_or_init(|| match std::env::var("LVM6_PACK30A_WIN").ok().as_deref() {
        Some("0") => 0,
        Some("4") => 4,
        _ => 8,
    })
}

/// Cross-lane-free direct sibling pair (`Pack-v30A`): lane `l` of `a` and `c` are ALREADY left/right children!
#[inline(always)]
fn pair_direct<const TRIM: bool>(key: &[u64; 4], b: &mut [Backend; 17], a: Digests, c: Digests) -> Digests {
    for i in 0..4 {
        b[i] = Backend::splat(key[i]);
    }
    for j in 0..4 {
        b[4 + j] = a[j];
        b[8 + j] = c[j];
    }
    if TRIM {
        let clear = Backend::splat(!super_trim_mask());
        for j in [7, 11] {
            b[j] = Backend::chi(Backend::splat(0), clear, b[j]);
        }
    }
    sponge(b)
}

/// Strided `Q`-leaf-per-lane transpose loader with optional `BYTE_OFF` alignment-prefix skip (`Pack-v30A`).
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
#[inline(always)]
fn read_q<const STRIDE_W: usize, const LOAD_W: usize, const BYTE_OFF: usize, const Q: usize>(
    chunk: &[u8],
    k: usize,
    dst: &mut [Backend; LOAD_W],
) {
    assert_eq!(chunk.len(), LANES * Q * STRIDE_W * 8);
    debug_assert!(k < Q);
    let bases = core::array::from_fn(|j| j * Q * STRIDE_W * 8);
    // SAFETY: `chunk.len() == LANES * Q * STRIDE_W * 8`, `k < Q`, and `BYTE_OFF + 8 * LOAD_W <= STRIDE_W * 8`.
    unsafe {
        x86::absorb_keyed_const_ptr::<LOAD_W>(
            dst.as_mut_ptr(),
            chunk.as_ptr().add(k * STRIDE_W * 8),
            &bases,
            BYTE_OFF,
        );
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
#[inline(always)]
fn leaf_q32<const Q: usize>(key: &[u64; 4], b: &mut [Backend; 51], chunk: &[u8], k: usize) -> Digests {
    read_q::<32, 32, 0, Q>(chunk, k, (&mut b[4..36]).try_into().unwrap());
    for i in 0..4 {
        b[i] = Backend::splat(key[i]);
    }
    sponge(b)
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
#[inline(always)]
fn leaf4_q<const W: usize, const Q: usize, const N: usize>(key: &[u64; 4], b: &mut [Backend; N], chunk: &[u8], k: usize) -> Digests {
    match W {
        // Skip-Align-Load (`Pack-v30A`): skip first 32 B alignment padding, load only 60 authenticated words into `b[4..64]`.
        54 => read_q::<54, 54, 0, Q>(chunk, k, (&mut b[4..58]).try_into().unwrap()),
        64 if N == 85 => read_q::<64, 64, 0, Q>(chunk, k, (&mut b[4..68]).try_into().unwrap()),
        64 => read_q::<64, 60, 32, Q>(chunk, k, (&mut b[4..64]).try_into().unwrap()),
        60 => read_q::<60, 60, 0, Q>(chunk, k, (&mut b[4..64]).try_into().unwrap()),
        58 => read_q::<58, 58, 0, Q>(chunk, k, (&mut b[4..62]).try_into().unwrap()),
        _ => unreachable!(),
    }
    for i in 0..4 {
        b[i] = Backend::splat(key[i]);
    }
    sponge(b)
}

/// Group four leaf packets at one cursor, fold twice, and carry the result
/// through the remaining three or four levels (3-perm leaves). `#[inline(never)]` keeps each
/// `(W, TRIM)` specialization in its own tight stack frame instead of bloating `hash_windows`.
#[inline(never)]
fn windows<const W: usize, const TRIM: bool>(key: &[u64; 4], data: &[u8], depth: usize, roots: &mut [Digest]) {
    const {
        assert!(W == 32 || W == 36 || W == 48);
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
    let mut pending = [[zero; 4]; 5];
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    if W == 32 && depth >= 3 && pack30a_win_mode() == 8 {
        for (group, out) in data
            .chunks_exact(packet << depth)
            .zip(roots.chunks_exact_mut(LANES))
        {
            for (i, chunk) in group.chunks_exact(8 * packet).enumerate() {
                let l0 = leaf_q32::<8>(key, &mut b, chunk, 0);
                let l1 = leaf_q32::<8>(key, &mut b, chunk, 1);
                let p0 = pair_direct::<TRIM>(key, &mut node, l0, l1);
                let l2 = leaf_q32::<8>(key, &mut b, chunk, 2);
                let l3 = leaf_q32::<8>(key, &mut b, chunk, 3);
                let p1 = pair_direct::<TRIM>(key, &mut node, l2, l3);
                let q0 = pair_direct::<TRIM>(key, &mut node, p0, p1);
                let l4 = leaf_q32::<8>(key, &mut b, chunk, 4);
                let l5 = leaf_q32::<8>(key, &mut b, chunk, 5);
                let p2 = pair_direct::<TRIM>(key, &mut node, l4, l5);
                let l6 = leaf_q32::<8>(key, &mut b, chunk, 6);
                let l7 = leaf_q32::<8>(key, &mut b, chunk, 7);
                let p3 = pair_direct::<TRIM>(key, &mut node, l6, l7);
                let q1 = pair_direct::<TRIM>(key, &mut node, p2, p3);
                let mut cur = pair_direct::<TRIM>(key, &mut node, q0, q1);
                let h = i.trailing_ones() as usize;
                for &prev in &pending[..h] {
                    cur = pair::<TRIM>(key, &mut node, prev, cur);
                }
                pending[h] = cur;
            }
            digests4(&pending[depth - 3], out.as_flattened_mut().try_into().unwrap());
        }
        return;
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    if W == 32 && depth >= 2 && pack30a_win_mode() == 4 {
        for (group, out) in data
            .chunks_exact(packet << depth)
            .zip(roots.chunks_exact_mut(LANES))
        {
            for (i, chunk) in group.chunks_exact(4 * packet).enumerate() {
                let l0 = leaf_q32::<4>(key, &mut b, chunk, 0);
                let l1 = leaf_q32::<4>(key, &mut b, chunk, 1);
                let left = pair_direct::<TRIM>(key, &mut node, l0, l1);
                let r0 = leaf_q32::<4>(key, &mut b, chunk, 2);
                let r1 = leaf_q32::<4>(key, &mut b, chunk, 3);
                let right = pair_direct::<TRIM>(key, &mut node, r0, r1);
                let mut cur = pair_direct::<TRIM>(key, &mut node, left, right);
                let h = i.trailing_ones() as usize;
                for &prev in &pending[..h] {
                    cur = pair::<TRIM>(key, &mut node, prev, cur);
                }
                pending[h] = cur;
            }
            digests4(&pending[depth - 2], out.as_flattened_mut().try_into().unwrap());
        }
        return;
    }
    for (group, out) in data
        .chunks_exact(packet << depth)
        .zip(roots.chunks_exact_mut(LANES))
    {
        for (i, window) in group.chunks_exact(4 * packet).enumerate() {
            // The four offsets are constants. A captured, out-of-line
            // closure here would require computing its row bounds per call.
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
        digests4(&pending[depth - 2], out.as_flattened_mut().try_into().unwrap());
    }
}

/// 2-perm (`[Backend; 34]`) variant of [`windows`] for `Full27` (`216 B`), `Full28` (`224 B`), and `Full29` (`232 B`)
/// leaf rows (`32 B` key + `216/224/232 B` leaf = `31/32/33` words -> 2 Keccak permutations).
#[inline(never)]
fn windows2<const W: usize, const TRIM: bool>(key: &[u64; 4], data: &[u8], depth: usize, roots: &mut [Digest]) {
    const {
        assert!(W == 27 || W == 28 || W == 29);
    }
    let zero = Backend::splat(0);
    let mut b = [zero; 34];
    if W == 27 {
        b[31] = Backend::splat(u64::from(PAD_FIRST));
        b[33] = Backend::splat(END_BIT);
    } else if W == 28 {
        b[32] = Backend::splat(u64::from(PAD_FIRST));
        b[33] = Backend::splat(END_BIT);
    } else {
        b[33] = Backend::splat(u64::from(PAD_FIRST) | END_BIT);
    }
    let mut node = [zero; 17];
    node[12] = Backend::splat(u64::from(PAD_FIRST));
    node[16] = Backend::splat(END_BIT);
    let packet = LANES * W * 8;
    let mut pending = [[zero; 4]; 5];
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    if depth >= 3 && pack30a_win_mode() == 8 {
        for (group, out) in data
            .chunks_exact(packet << depth)
            .zip(roots.chunks_exact_mut(LANES))
        {
            for (i, chunk) in group.chunks_exact(8 * packet).enumerate() {
                let l0 = leaf2_q::<W, 8>(key, &mut b, chunk, 0);
                let l1 = leaf2_q::<W, 8>(key, &mut b, chunk, 1);
                let p0 = pair_direct::<TRIM>(key, &mut node, l0, l1);
                let l2 = leaf2_q::<W, 8>(key, &mut b, chunk, 2);
                let l3 = leaf2_q::<W, 8>(key, &mut b, chunk, 3);
                let p1 = pair_direct::<TRIM>(key, &mut node, l2, l3);
                let q0 = pair_direct::<TRIM>(key, &mut node, p0, p1);
                let l4 = leaf2_q::<W, 8>(key, &mut b, chunk, 4);
                let l5 = leaf2_q::<W, 8>(key, &mut b, chunk, 5);
                let p2 = pair_direct::<TRIM>(key, &mut node, l4, l5);
                let l6 = leaf2_q::<W, 8>(key, &mut b, chunk, 6);
                let l7 = leaf2_q::<W, 8>(key, &mut b, chunk, 7);
                let p3 = pair_direct::<TRIM>(key, &mut node, l6, l7);
                let q1 = pair_direct::<TRIM>(key, &mut node, p2, p3);
                let mut cur = pair_direct::<TRIM>(key, &mut node, q0, q1);
                let h = i.trailing_ones() as usize;
                for &prev in &pending[..h] {
                    cur = pair::<TRIM>(key, &mut node, prev, cur);
                }
                pending[h] = cur;
            }
            digests4(&pending[depth - 3], out.as_flattened_mut().try_into().unwrap());
        }
        return;
    }
    for (group, out) in data
        .chunks_exact(packet << depth)
        .zip(roots.chunks_exact_mut(LANES))
    {
        for (i, window) in group.chunks_exact(4 * packet).enumerate() {
            let l0 = leaf2::<W>(key, &mut b, &window[..packet]);
            let l1 = leaf2::<W>(key, &mut b, &window[packet..2 * packet]);
            let left = pair::<TRIM>(key, &mut node, l0, l1);
            let r0 = leaf2::<W>(key, &mut b, &window[2 * packet..3 * packet]);
            let r1 = leaf2::<W>(key, &mut b, &window[3 * packet..]);
            let right = pair::<TRIM>(key, &mut node, r0, r1);
            let mut cur = pair::<TRIM>(key, &mut node, left, right);
            let h = i.trailing_ones() as usize;
            for &prev in &pending[..h] {
                cur = pair::<TRIM>(key, &mut node, prev, cur);
            }
            pending[h] = cur;
        }
        digests4(&pending[depth - 2], out.as_flattened_mut().try_into().unwrap());
    }
}

#[inline(always)]
fn leaf4<const W: usize, const N: usize>(key: &[u64; 4], b: &mut [Backend; N], data: &[u8]) -> Digests {
    match W {
        // Aligned 64-word row: first 4 words are alignment padding overwritten below by `key[0..4]`.
        54 => read::<54>(data, (&mut b[4..58]).try_into().unwrap()),
        64 if N == 85 => read::<64>(data, (&mut b[4..68]).try_into().unwrap()),
        64 => read::<64>(data, (&mut b[0..64]).try_into().unwrap()),
        60 => read::<60>(data, (&mut b[4..64]).try_into().unwrap()),
        58 => read::<58>(data, (&mut b[4..62]).try_into().unwrap()),
        _ => unreachable!(),
    }
    for i in 0..4 {
        b[i] = Backend::splat(key[i]);
    }
    sponge(b)
}

/// 4-perm (`[Backend; 68]`) variant of [`windows`] for `Full58` (`464 B`), `Full60` (`480 B`), and
/// `Aligned60` (`512 B` stride with 32 B alignment prefix + `480 B` leaf) Shape-B L0 rows.
#[inline(never)]
fn windows4<const W: usize, const TRIM: bool, const N: usize>(key: &[u64; 4], data: &[u8], depth: usize, roots: &mut [Digest]) {
    const {
        assert!((N == 68 && (W == 54 || W == 58 || W == 60 || W == 64)) || (N == 85 && W == 64));
    }
    let zero = Backend::splat(0);
    let mut b = [zero; N];
    let pad = if W == 64 && N == 68 { 64 } else { W + 4 };
    b[pad] = Backend::splat(u64::from(PAD_FIRST));
    b[N-1] = Backend::splat(END_BIT);
    let mut node = [zero; 17];
    node[12] = Backend::splat(u64::from(PAD_FIRST));
    node[16] = Backend::splat(END_BIT);
    let packet = LANES * W * 8;
    let mut pending = [[zero; 4]; 5];
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    if depth >= 2 && pack30a_win_mode() != 0 {
        for (group, out) in data
            .chunks_exact(packet << depth)
            .zip(roots.chunks_exact_mut(LANES))
        {
            for (i, chunk) in group.chunks_exact(4 * packet).enumerate() {
                let l0 = leaf4_q::<W, 4, N>(key, &mut b, chunk, 0);
                let l1 = leaf4_q::<W, 4, N>(key, &mut b, chunk, 1);
                let left = pair_direct::<TRIM>(key, &mut node, l0, l1);
                let r0 = leaf4_q::<W, 4, N>(key, &mut b, chunk, 2);
                let r1 = leaf4_q::<W, 4, N>(key, &mut b, chunk, 3);
                let right = pair_direct::<TRIM>(key, &mut node, r0, r1);
                let mut cur = pair_direct::<TRIM>(key, &mut node, left, right);
                let h = i.trailing_ones() as usize;
                for &prev in &pending[..h] {
                    cur = pair::<TRIM>(key, &mut node, prev, cur);
                }
                pending[h] = cur;
            }
            digests4(&pending[depth - 2], out.as_flattened_mut().try_into().unwrap());
        }
        return;
    }
    for (group, out) in data
        .chunks_exact(packet << depth)
        .zip(roots.chunks_exact_mut(LANES))
    {
        for (i, window) in group.chunks_exact(4 * packet).enumerate() {
            let l0 = leaf4::<W, N>(key, &mut b, &window[..packet]);
            let l1 = leaf4::<W, N>(key, &mut b, &window[packet..2 * packet]);
            let left = pair::<TRIM>(key, &mut node, l0, l1);
            let r0 = leaf4::<W, N>(key, &mut b, &window[2 * packet..3 * packet]);
            let r1 = leaf4::<W, N>(key, &mut b, &window[3 * packet..]);
            let right = pair::<TRIM>(key, &mut node, r0, r1);
            let mut cur = pair::<TRIM>(key, &mut node, left, right);
            let h = i.trailing_ones() as usize;
            for &prev in &pending[..h] {
                cur = pair::<TRIM>(key, &mut node, prev, cur);
            }
            pending[h] = cur;
        }
        digests4(&pending[depth - 2], out.as_flattened_mut().try_into().unwrap());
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
    if !matches!(depth, 5 | 6) || roots.is_empty() || roots.len() % LANES != 0 {
        return false;
    }
    let stride = match layout {
        Aligned46 => 384,
        Distinct36 => 288,
        Full32 => 256,
        Full29 => 232,
        Full28 => 224,
        Full27 => 216,
        Full54 => 432,
        Full64 => 512,
        Full58 => 464,
        Full60 => 480,
        Aligned60 => 512,
    };
    if roots.len().checked_mul(stride << depth) != Some(data.len()) {
        return false;
    }
    let k = &core::array::from_fn(|i| u64::from_le_bytes(*key[8 * i..].first_chunk().unwrap()));
    match (layout, trim) {
        (Aligned46, false) => windows::<48, false>(k, data, depth, roots),
        (Distinct36, true) => windows::<36, true>(k, data, depth, roots),
        (Full32, false) => windows::<32, false>(k, data, depth, roots),
        (Full32, true) => windows::<32, true>(k, data, depth, roots),
        (Full29, false) => windows2::<29, false>(k, data, depth, roots),
        (Full29, true) => windows2::<29, true>(k, data, depth, roots),
        (Full28, false) => windows2::<28, false>(k, data, depth, roots),
        (Full28, true) => windows2::<28, true>(k, data, depth, roots),
        (Full27, false) => windows2::<27, false>(k, data, depth, roots),
        (Full27, true) => windows2::<27, true>(k, data, depth, roots),
        (Full54, false) => windows4::<54, false, 68>(k, data, depth, roots),
        (Full54, true) => windows4::<54, true, 68>(k, data, depth, roots),
        (Full64, false) => windows4::<64, false, 85>(k, data, depth, roots),
        (Full64, true) => windows4::<64, true, 85>(k, data, depth, roots),
        (Full58, false) => windows4::<58, false, 68>(k, data, depth, roots),
        (Full58, true) => windows4::<58, true, 68>(k, data, depth, roots),
        (Full60, false) => windows4::<60, false, 68>(k, data, depth, roots),
        (Full60, true) => windows4::<60, true, 68>(k, data, depth, roots),
        (Aligned60, false) => windows4::<64, false, 68>(k, data, depth, roots),
        (Aligned60, true) => windows4::<64, true, 68>(k, data, depth, roots),
        _ => return false,
    }
    true
}

/// Two-tree final opening. Widen position_batch_pad256 to the 512-byte
/// second-tree rows. Pack four rate blocks without a per-query byte buffer.
/// The first 136 bytes (the key and the protocol's 104 zeros) are common.
/// No padding, position header, masking rule or oracle query is changed.
#[inline(never)]
pub(super) fn position_512(
    key: &Digest, data: &[u8], tag: u8, first: u32, out: &mut [Digest],
) {
    const { assert!(RATE_LANES == 17 && STATE_LANES == 25 && OUT_LEN == 32); }
    assert_eq!(out.len() % LANES, 0);
    assert_eq!(data.len(), out.len() * 512);
    if out.is_empty() { return; }
    assert!(out.len() - 1 <= (u32::MAX - first) as usize);
    let prefix = position_pad_state(key).map(Backend::splat);
    let zero = Backend::splat(0);
    let mut b = [zero; STATE_LANES + 3 * RATE_LANES];
    let fixed = u64::from(tag) | (u64::from(PAD_FIRST) << 40);
    for (g, (packet, dst)) in data.chunks_exact(512 * LANES)
        .zip(out.as_flattened_mut().as_chunks_mut::<{LANES * OUT_LEN}>().0).enumerate()
    {
        // The skew of eight places words 17..64 directly in b[25..72].
        // Read b[i+8] before overwriting b[i]. The unread words all lie
        // above the output cursor. Restore all eight capacity words.
        read::<64>(packet, (&mut b[8..72]).try_into().unwrap());
        for i in 0..17 { b[i] = b[i + 8].xor(prefix[i]); }
        copy_lanes(&mut b[17..25], &prefix[17..25]);
        // 64 words + tag + LE32(id), followed by the Keccak domain suffix.
        b[72] = Backend::load(&core::array::from_fn::<_,LANES,_>(|j|
            fixed | ((u64::from(first) + (g * LANES + j) as u64) << 8)));
        b[73] = zero;
        b[74] = zero;
        b[75] = Backend::splat(END_BIT);
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        {
            // SAFETY: b[0..25] is initialized mutable state. The disjoint
            // tail b[25..76] supplies exactly three complete rate blocks.
            // Mode 1 returns the leading digest words in the state.
            let p = b.as_mut_ptr();
            unsafe { x86::rf_keccak_permute8(p.cast(), 1, p.add(25).cast(), 3, 0); }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
        {
            let (left, tail) = b.split_at_mut(25);
            let state: &mut [Backend; STATE_LANES] = left.try_into().unwrap();
            Backend::permute_state(state);
            for (i, extra) in tail.chunks_exact(17).enumerate() {
                for (s, &x) in state.iter_mut().zip(extra) { *s = s.xor(x); }
                if i == 2 { Backend::permute_state_first_row(state); }
                else { Backend::permute_state(state); }
            }
        }
        digests4(b[..4].try_into().unwrap(), dst);
    }
}


/// Fused bottom levels of the two position-bound commitments.
/// The octet grouping for compact rows follows odinfree 895d53b9 and
/// 9323be6c. The 512-byte branch uses four rows per lane, making the
/// lane stride 2 KiB. Both branches share the same node reducer.
#[inline(always)]
fn row_packet<const WORDS: usize, const Q: usize>(
    block: &[u8], k: usize, out: &mut [Backend; WORDS],
) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    read_q::<WORDS, WORDS, 0, Q>(block, k, out);
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    for (j, d) in out.iter_mut().enumerate() {
        *d = Backend::load(&core::array::from_fn::<_, LANES, _>(|lane| {
            let offset = 8 * (WORDS * (Q * lane + k) + j);
            u64::from_le_bytes(*block[offset..].first_chunk().unwrap())
        }));
    }
}

#[derive(Clone, Copy)]
struct PositionLevel {
    tag_pad: u64,
    origin: u64,
    clear: Backend,
}

impl PositionLevel {
    #[inline(always)]
    fn word(self, first: usize, step: usize) -> Backend {
        let base = self.origin + first as u64;
        Backend::load(&core::array::from_fn::<_, LANES, _>(|i|
            self.tag_pad | ((base + (i * step) as u64) << 8)))
    }
}

/// The leading state is followed by exactly one or three additional blocks.
#[inline(always)]
fn position_digest<const MORE: usize>(b: &mut [Backend; 76]) -> Digests {
    const { assert!(MORE == 1 || MORE == 3); }
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        let p = b.as_mut_ptr();
        // SAFETY: b[0..25] and b[25..25+17*MORE] are initialized and disjoint.
        unsafe { x86::rf_keccak_permute8(p.cast(), 1, p.add(25).cast(), MORE, 0); }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        let (left, tail) = b.split_at_mut(25);
        let state: &mut [Backend; STATE_LANES] = left.try_into().unwrap();
        Backend::permute_state(state);
        for (j, block) in tail[..17 * MORE].chunks_exact(17).enumerate() {
            for (s, &a) in state.iter_mut().zip(block) { *s = s.xor(a); }
            if j + 1 == MORE { Backend::permute_state_first_row(state); }
            else { Backend::permute_state(state); }
        }
    }
    b[..4].try_into().unwrap()
}

#[inline(always)]
fn position_packet<const Q: usize>(
    prefix: &[Backend; STATE_LANES], b: &mut [Backend; 76], block: &[u8],
    k: usize, header: Backend,
) -> Digests {
    const { assert!(Q == 4 || Q == 8); }
    let z = Backend::splat(0);
    if Q == 8 {
        // The authenticated row contains words 10..21 and 30..43.
        // Words 0..10 already belong to the common prefix. The holes
        // 21..27 leave the state unchanged. Words 27..30 absorb zero.
        let mut data = [z; 24];
        row_packet::<24, Q>(block, k, &mut data);
        for j in 0..11 { b[j] = prefix[j].xor(data[j]); }
        copy_lanes(&mut b[11..25], &prefix[11..25]);
        b[25] = z; b[26] = z; b[27] = z;
        copy_lanes(&mut b[28..41], &data[11..24]);
        b[41] = header;
        position_digest::<1>(b)
    } else {
        row_packet::<64, Q>(block, k, (&mut b[8..72]).try_into().unwrap());
        for j in 0..17 { b[j] = b[j + 8].xor(prefix[j]); }
        copy_lanes(&mut b[17..25], &prefix[17..25]);
        b[72] = header; b[73] = z; b[74] = z; b[75] = Backend::splat(END_BIT);
        position_digest::<3>(b)
    }
}

#[inline(always)]
fn position_parent<const NEIGHBORS: bool>(
    key: &[Backend; 4], b: &mut [Backend; 17], level: PositionLevel,
    first: usize, step: usize, a: Digests, c: Digests,
) -> Digests {
    copy_lanes(&mut b[..4], key);
    for j in 0..4 {
        (b[j+4], b[j+8]) = if NEIGHBORS { (a[j], c[j]) } else { split(a[j], c[j]) };
    }
    for i in [7, 11] {
        b[i] = Backend::chi(Backend::splat(0), level.clear, b[i]);
    }
    b[12] = level.word(first, step);
    sponge(b)
}

#[inline(never)]
fn position_reduce<const Q: usize>(
    key: &Digest, data: &[u8], depth: usize, first: usize,
    levels: &[PositionLevel; 7], out: &mut [Digest],
) {
    const { assert!(Q == 4 || Q == 8); }
    let stride = if Q == 8 { 192 } else { 512 };
    let packet = LANES * stride;
    let prefix = position_pad_state(key).map(Backend::splat);
    let key = &core::array::from_fn(|i| Backend::splat(
        u64::from_le_bytes(*key[8*i..].first_chunk().unwrap())));
    let z = Backend::splat(0);
    let mut leaf = [z; 76];
    let mut node = [z; 17];
    node[16] = Backend::splat(END_BIT);
    let mut pending = [[z; 4]; 5];
    let base = Q.trailing_zeros() as usize;
    for (g, (data, dst)) in data.chunks_exact(packet << depth)
        .zip(out.chunks_exact_mut(LANES)).enumerate() {
        let start = first + g * (LANES << depth);
        for (i, chunk) in data.chunks_exact(packet * Q).enumerate() {
            let pos = start + i * LANES * Q;
            // Within each lane, rows are siblings in the original Merkle tree.
            let four = |k: usize, b: &mut [Backend; 76], scratch: &mut [Backend; 17]| {
                let f = |j: usize, r: &mut [Backend; 76]| {
                    position_packet::<Q>(&prefix, r, chunk, k+j, levels[0].word(pos+k+j, Q))
                };
                let left = position_parent::<true>(key, scratch, levels[1],
                    (pos+k)>>1, Q>>1, f(0,b), f(1,b));
                let right = position_parent::<true>(key, scratch, levels[1],
                    (pos+k+2)>>1, Q>>1, f(2,b), f(3,b));
                position_parent::<true>(key, scratch, levels[2], (pos+k)>>2, Q>>2, left, right)
            };
            let mut current = four(0, &mut leaf, &mut node);
            if Q == 8 {
                let right = four(4, &mut leaf, &mut node);
                current = position_parent::<true>(key, &mut node, levels[3], pos>>3, 1, current, right);
            }
            // At this point each packet contains LANES consecutive nodes.
            // Pop completed left packets from the binary carry stack. Group
            // starts and packet counts are powers of two at the chosen depth.
            let height = i.trailing_ones() as usize;
            for (m, &left) in pending[..height].iter().enumerate() {
                let next = base + m + 1;
                let beginning = start + ((i >> (m+1)) << (m+1)) * LANES * Q;
                current = position_parent::<false>(key, &mut node, levels[next], beginning>>next, 1,
                                                   left, current);
            }
            pending[height] = current;
        }
        digests4(&pending[depth-base], dst.as_flattened_mut().try_into().unwrap());
    }
}

/// Accept exactly the compact first tree or the 512-byte second tree. On
/// any other shape return false without touching the caller's output.
pub fn hash_position_windows(
    key: &Digest, data: &[u8], tree: usize, first: usize,
    widths: &[u16], depth: usize, out: &mut [Digest],
) -> bool {
    const {
        assert!(STATE_LANES == 25 && RATE_LANES == 17 && OUT_LEN == 32);
        let mut i = 0;
        while i < 24 {
            assert!(super::TERMINAL_RAW_WORDS[i] == if i < 11 { 10+i } else { 19+i });
            i += 1;
        }
    }
    let (ht,stride) = match tree { 0 => (23,192), 1 => (22,512), _ => return false };
    if !(4..=6).contains(&depth) || out.is_empty() || out.len() % LANES != 0
        || widths.len() != ht+1 || first & ((1<<depth)-1) != 0
        || out.len().checked_mul(stride<<depth) != Some(data.len())
        || first.checked_add(data.len()/stride).is_none_or(|p| p > 1<<ht)
        || widths[ht-6..].iter().any(|w| !(224..=256).contains(w)) { return false; }
    let levels = core::array::from_fn(|i| {
        let d = ht-i;
        let tag = if i == 0 { 0x80 } else { 0xc0 };
        let id = (tree<<29) + (1<<d);
        let bits = usize::from(widths[d]);
        let child = usize::from(widths[(d+1).min(ht)]);
        let extra = if tree == 0 && i == 0 { END_BIT } else { 0 };
        PositionLevel {
            tag_pad: (tag + (256-bits) as u64) | ((PAD_FIRST as u64)<<40) | extra,
            origin: id as u64,
            clear: Backend::splat(!super::graded_mask(child)),
        }
    });
    if tree == 0 { position_reduce::<8>(key, data, depth, first, &levels, out); }
    else { position_reduce::<4>(key, data, depth, first, &levels, out); }
    true
}


/// Leaf-only P17 commitments. The input to the hash is still all 27
/// authenticated words. Fifteen zero words begin the row. The first
/// thirteen of these together with the key make one common rate block.
/// Two zero words, the 12 transform outputs and padding finish it.
#[inline(always)]
fn compact_leaf(prefix: &[Backend; 25], block: &[u8], k: usize) -> Digests {
    let mut body = [Backend::splat(0); 12];
    row_packet::<12, 8>(block, k, &mut body);
    let mut st = *prefix;
    for i in 0..12 { st[2+i] = st[2+i].xor(body[i]); }
    st[14] = st[14].xor(Backend::splat(PAD_FIRST as u64));
    st[16] = st[16].xor(Backend::splat(END_BIT));
    Backend::permute_state_first_row(&mut st);
    st[..4].try_into().unwrap()
}

#[inline(never)]
pub fn hash_compact_leaf_windows(
    key: &Digest, data: &[u8], depth: usize, roots: &mut [Digest],
) -> bool {
    if !(4..=6).contains(&depth) || roots.is_empty() || roots.len() % LANES != 0
        || roots.len().checked_mul(96 << depth) != Some(data.len()) { return false; }
    let prefix = position_pad_state(key).map(Backend::splat);
    let key = &core::array::from_fn(|i| u64::from_le_bytes(*key[8*i..].first_chunk().unwrap()));
    let z = Backend::splat(0);
    let mut node = [z; 17];
    node[12] = Backend::splat(PAD_FIRST as u64);
    node[16] = Backend::splat(END_BIT);
    let mut pending = [[z; 4]; 4];
    let packet = LANES * 96;
    for (group, dst) in data.chunks_exact(packet << depth)
        .zip(roots.chunks_exact_mut(LANES)) {
        for (i, block) in group.chunks_exact(8*packet).enumerate() {
            let mut four = |k: usize| {
                let pair = |j: usize, buf: &mut [Backend; 17]| {
                    pair_direct::<true>(key, buf, compact_leaf(&prefix, block, j),
                                        compact_leaf(&prefix, block, j+1))
                };
                let l = pair(k, &mut node);
                let r = pair(k+2, &mut node);
                pair_direct::<true>(key, &mut node, l, r)
            };
            let (a,c) = (four(0),four(4));
            let mut cur = pair_direct::<true>(key,&mut node,a,c);
            let height = i.trailing_ones() as usize;
            for &prev in &pending[..height] { cur = pair::<true>(key, &mut node, prev, cur); }
            pending[height] = cur;
        }
        digests4(&pending[depth-3],dst.as_flattened_mut().try_into().unwrap());
    }
    true
}

#[cfg(test)]
mod pack12_window_tests {
    use super::*;

    fn next_u64(seed: &mut u64) -> u64 {
        *seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = *seed;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn ref_root_from_leaves(key: &Digest, mut leaves: Vec<Digest>, trim: bool) -> Digest {
        while leaves.len() > 1 {
            let mut next = Vec::with_capacity(leaves.len() / 2);
            for pair in leaves.chunks_exact(2) {
                let mut img = [0u8; 96];
                img[..32].copy_from_slice(key);
                img[32..64].copy_from_slice(&pair[0]);
                img[64..96].copy_from_slice(&pair[1]);
                if trim {
                    img[32 + 24] &= crate::TRIM_MASK_B24;
                    img[64 + 24] &= crate::TRIM_MASK_B24;
                }
                next.push(hash_from_state(&img, &[0; STATE_LANES]));
            }
            leaves = next;
        }
        leaves[0]
    }

    fn expand_distinct36(row: &[u8]) -> [u8; 46 * 8] {
        let mut out = [0u8; 46 * 8];
        let w = |i: usize| &row[8 * i..8 * i + 8];
        // Words 0..3 stay zero (matching b[4..7] = 0).
        for i in 0..20 {
            out[8 * (3 + i)..8 * (4 + i)].copy_from_slice(w(i));
        }
        for i in 0..3 {
            out[8 * (23 + i)..8 * (24 + i)].copy_from_slice(w(20));
        }
        for i in 0..5 {
            out[8 * (26 + i)..8 * (27 + i)].copy_from_slice(w(21 + i));
        }
        for i in 0..3 {
            out[8 * (31 + i)..8 * (32 + i)].copy_from_slice(w(26));
        }
        for i in 0..5 {
            out[8 * (34 + i)..8 * (35 + i)].copy_from_slice(w(27 + i));
        }
        for i in 0..3 {
            out[8 * (39 + i)..8 * (40 + i)].copy_from_slice(w(26));
        }
        for i in 0..4 {
            out[8 * (42 + i)..8 * (43 + i)].copy_from_slice(w(32 + i));
        }
        out
    }

    #[test]
    fn pack12_window_matches_reference() {
        let mut seed = 0x076C_51D0_9999_1234u64;
        let key: Digest = core::array::from_fn(|_| next_u64(&mut seed) as u8);
        let configs = [
            (WindowRows::Aligned46, false, 48usize),
            (WindowRows::Distinct36, true, 36usize),
            (WindowRows::Full32, false, 32usize),
            (WindowRows::Full32, true, 32usize),
            (WindowRows::Full29, false, 29usize),
            (WindowRows::Full29, true, 29usize),
            (WindowRows::Full27, false, 27usize),
            (WindowRows::Full27, true, 27usize),
            (WindowRows::Full54, false, 54usize),
            (WindowRows::Full54, true, 54usize),
            (WindowRows::Full64, false, 64usize),
            (WindowRows::Full64, true, 64usize),
            (WindowRows::Full28, false, 28usize),
            (WindowRows::Full28, true, 28usize),
            (WindowRows::Full58, false, 58usize),
            (WindowRows::Full58, true, 58usize),
            (WindowRows::Full60, false, 60usize),
            (WindowRows::Full60, true, 60usize),
            (WindowRows::Aligned60, false, 64usize),
            (WindowRows::Aligned60, true, 64usize),
        ];
        for &(layout, trim, words) in &configs {
            let stride = words * 8;
            for &depth in &[5usize, 6usize] {
                let n_roots = 2 * LANES;
                let n_leaves = n_roots << depth;
                let data: Vec<u8> = (0..n_leaves * stride).map(|_| next_u64(&mut seed) as u8).collect();
                let mut got = vec![[0u8; 32]; n_roots];
                assert!(hash_windows(&key, layout, &data, depth, trim, &mut got));

                // Reference: `group` holds `LANES` consecutive subtrees of `sub = 1 << depth` contiguous leaves each.
                let sub = 1usize << depth;
                let group_bytes = LANES * sub * stride;
                for g in 0..(n_roots / LANES) {
                    let group = &data[g * group_bytes..(g + 1) * group_bytes];
                    for lane in 0..LANES {
                        let sub_data = &group[lane * sub * stride..(lane + 1) * sub * stride];
                        let mut leaves = Vec::with_capacity(sub);
                        for p in 0..sub {
                            let row = &sub_data[p * stride..(p + 1) * stride];
                            let mut img = Vec::new();
                            img.extend_from_slice(&key);
                            match layout {
                                WindowRows::Aligned46 => img.extend_from_slice(&row[16..]),
                                WindowRows::Aligned60 => img.extend_from_slice(&row[32..]),
                                WindowRows::Distinct36 => img.extend_from_slice(&expand_distinct36(row)),
                                WindowRows::Full32
                                | WindowRows::Full29
                                | WindowRows::Full27 | WindowRows::Full28
                                | WindowRows::Full54 | WindowRows::Full64
                                | WindowRows::Full58
                                | WindowRows::Full60 => img.extend_from_slice(row),
                            }
                            leaves.push(hash_from_state(&img, &[0; STATE_LANES]));
                        }
                        let want = ref_root_from_leaves(&key, leaves, trim);
                        assert_eq!(
                            got[g * LANES + lane],
                            want,
                            "window mismatch layout={layout:?} trim={trim} depth={depth} g={g} lane={lane}"
                        );
                    }
                }
            }
        }
    }
}
