//! The permutation over any lane type, and the batched entry points that permute [`LANES`] states at once, one
//! vector register per state lane: AVX-512 (eight states), AVX2 (four), NEON (two, with the SHA3 instructions where
//! the target has them), or one at a time elsewhere. Every batched function is byte-identical to its one-input form.

use crate::{END_BIT, OUT_LEN, PAD_FIRST, RATE, RATE_LANES, RC, STATE_LANES, hash_from_state, keccak_f};
use core::ops::Range;

/// One state lane across [`Lane::WIDTH`] states. The permutation is written once over this trait.
pub(crate) trait Lane: Copy {
    const WIDTH: usize;

    /// The lane of every state, from `src`, which holds exactly `WIDTH` words.
    fn load(src: &[u64]) -> Self;
    /// The inverse of [`load`](Self::load).
    fn store(self, dst: &mut [u64]);
    fn splat(x: u64) -> Self;
    fn xor(self, o: Self) -> Self;
    /// Rotate left by `N`, `0 <= N < 64`.
    fn rotl<const N: i32>(self) -> Self;
    /// χ on one lane: `a ^ (!b & c)`.
    fn chi(a: Self, b: Self, c: Self) -> Self;

    #[inline(always)]
    fn xor5(a: Self, b: Self, c: Self, d: Self, e: Self) -> Self {
        a.xor(b).xor(c).xor(d).xor(e)
    }

    /// θ's column effect: `c_prev ^ rotl(c_next, 1)`.
    #[inline(always)]
    fn theta_d(c_prev: Self, c_next: Self) -> Self {
        c_prev.xor(c_next.rotl::<1>())
    }

    #[inline(always)]
    fn permute_state(a: &mut [Self; STATE_LANES]) {
        permute(a);
    }

    #[inline(always)]
    fn permute_state_first_row(a: &mut [Self; STATE_LANES]) {
        permute_first_row(a);
    }
}

/// The 24 rounds of θ, ρ, π, χ and ι, on x86. Straight-line, so every rotation is an immediate and every lane a
/// register.
///
/// Each round reads one state and writes the other, a whole output row at a time: its five lanes, rotated by their ρ
/// from where π takes them, then χ, then the row is stored and folded into the next round's column parities. A row
/// at a time keeps about sixteen values live, which fits AVX2's sixteen registers, where forming all twenty-five lanes
/// before χ spills.
// The rounds go in pairs, one into each state.
#[cfg(target_arch = "x86_64")]
const _: () = assert!(RC.len().is_multiple_of(2));

#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub(crate) fn permute<S: Lane>(a: &mut [S; STATE_LANES]) {
    let mut c: [S; 5] = core::array::from_fn(|x| S::xor5(a[x], a[x + 5], a[x + 10], a[x + 15], a[x + 20]));
    let mut e = *a;
    for &[rc0, rc1] in RC.as_chunks::<2>().0 {
        round::<S, 5>(a, &mut e, &mut c, rc0);
        round::<S, 5>(&e, a, &mut c, rc1);
    }
}

/// [`permute`] where only the first row of the result is read, as a digest, a grind's lane or a challenge reads it:
/// lanes `0..5` come out permuted, the others are left stale. The last round computes that row alone.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub(crate) fn permute_first_row<S: Lane>(a: &mut [S; STATE_LANES]) {
    let mut c: [S; 5] = core::array::from_fn(|x| S::xor5(a[x], a[x + 5], a[x + 10], a[x + 15], a[x + 20]));
    let mut e = *a;
    for &[rc0, rc1] in RC[..RC.len() - 2].as_chunks::<2>().0 {
        round::<S, 5>(a, &mut e, &mut c, rc0);
        round::<S, 5>(&e, a, &mut c, rc1);
    }
    round::<S, 5>(a, &mut e, &mut c, RC[RC.len() - 2]);
    round::<S, 1>(&e, a, &mut c, RC[RC.len() - 1]);
}

/// One round from `a` into the first `ROWS` rows of `out`, `c` holding the column parities of `a` on entry and, for a
/// whole round, of `out` on exit.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn round<S: Lane, const ROWS: usize>(a: &[S; STATE_LANES], out: &mut [S; STATE_LANES], c: &mut [S; 5], rc: u64) {
    let d: [S; 5] = core::array::from_fn(|x| S::theta_d(c[(x + 4) % 5], c[(x + 1) % 5]));
    let t = |i: usize| a[i].xor(d[i % 5]);
    // Row `y` of the output takes the lanes π sends there, each rotated by its ρ.
    let mut row = |y: usize, [b0, b1, b2, b3, b4]: [S; 5]| {
        let mut r = [
            S::chi(b0, b1, b2),
            S::chi(b1, b2, b3),
            S::chi(b2, b3, b4),
            S::chi(b3, b4, b0),
            S::chi(b4, b0, b1),
        ];
        if y == 0 {
            r[0] = r[0].xor(S::splat(rc));
        }
        for x in 0..5 {
            out[5 * y + x] = r[x];
            c[x] = if y == 0 { r[x] } else { c[x].xor(r[x]) };
        }
    };
    row(
        0,
        [
            t(0),
            t(6).rotl::<44>(),
            t(12).rotl::<43>(),
            t(18).rotl::<21>(),
            t(24).rotl::<14>(),
        ],
    );
    if ROWS > 1 {
        row(
            1,
            [
                t(3).rotl::<28>(),
                t(9).rotl::<20>(),
                t(10).rotl::<3>(),
                t(16).rotl::<45>(),
                t(22).rotl::<61>(),
            ],
        );
    }
    if ROWS > 2 {
        row(
            2,
            [
                t(1).rotl::<1>(),
                t(7).rotl::<6>(),
                t(13).rotl::<25>(),
                t(19).rotl::<8>(),
                t(20).rotl::<18>(),
            ],
        );
    }
    if ROWS > 3 {
        row(
            3,
            [
                t(4).rotl::<27>(),
                t(5).rotl::<36>(),
                t(11).rotl::<10>(),
                t(17).rotl::<15>(),
                t(23).rotl::<56>(),
            ],
        );
    }
    if ROWS > 4 {
        row(
            4,
            [
                t(2).rotl::<62>(),
                t(8).rotl::<55>(),
                t(14).rotl::<39>(),
                t(15).rotl::<41>(),
                t(21).rotl::<2>(),
            ],
        );
    }
}

/// The 24 rounds of θ, ρ, π, χ and ι, elsewhere. Straight-line, so every rotation is an immediate and every lane a
/// register.
///
/// ρ and π are written by output row, χ takes the rows in turn, and the next round's column parities accumulate from
/// the lanes χ writes, which schedules better than forming every lane before χ and every parity after it. With 32
/// vector registers (NEON) nothing spills, and the x86 form's second state only adds loads and stores.
#[cfg(not(target_arch = "x86_64"))]
#[inline(always)]
pub(crate) fn permute<S: Lane>(a: &mut [S; STATE_LANES]) {
    let mut c: [S; 5] = core::array::from_fn(|x| S::xor5(a[x], a[x + 5], a[x + 10], a[x + 15], a[x + 20]));
    for &rc in &RC {
        let d: [S; 5] = core::array::from_fn(|x| S::theta_d(c[(x + 4) % 5], c[(x + 1) % 5]));
        let t = |i: usize| a[i].xor(d[i % 5]);
        // Row `y` holds the lanes π sends there, each rotated by its ρ.
        #[rustfmt::skip]
        let rows: [[S; 5]; 5] = [
            [t(0), t(6).rotl::<44>(), t(12).rotl::<43>(), t(18).rotl::<21>(), t(24).rotl::<14>()],
            [t(3).rotl::<28>(), t(9).rotl::<20>(), t(10).rotl::<3>(), t(16).rotl::<45>(), t(22).rotl::<61>()],
            [t(1).rotl::<1>(), t(7).rotl::<6>(), t(13).rotl::<25>(), t(19).rotl::<8>(), t(20).rotl::<18>()],
            [t(4).rotl::<27>(), t(5).rotl::<36>(), t(11).rotl::<10>(), t(17).rotl::<15>(), t(23).rotl::<56>()],
            [t(2).rotl::<62>(), t(8).rotl::<55>(), t(14).rotl::<39>(), t(15).rotl::<41>(), t(21).rotl::<2>()],
        ];
        for (y, &[b0, b1, b2, b3, b4]) in rows.iter().enumerate() {
            let mut row = [
                S::chi(b0, b1, b2),
                S::chi(b1, b2, b3),
                S::chi(b2, b3, b4),
                S::chi(b3, b4, b0),
                S::chi(b4, b0, b1),
            ];
            if y == 0 {
                row[0] = row[0].xor(S::splat(rc));
            }
            for x in 0..5 {
                a[5 * y + x] = row[x];
                c[x] = if y == 0 { row[x] } else { c[x].xor(row[x]) };
            }
        }
    }
}

/// The whole [`permute`]: every lane comes out permuted, which covers the first row the callers read.
#[cfg(not(target_arch = "x86_64"))]
#[inline(always)]
pub(crate) fn permute_first_row<S: Lane>(a: &mut [S; STATE_LANES]) {
    permute(a);
}

/// One state: the scalar permutation, and the batched one where no vector backend applies.
impl Lane for u64 {
    const WIDTH: usize = 1;

    #[inline(always)]
    fn load(src: &[u64]) -> Self {
        src[0]
    }
    #[inline(always)]
    fn store(self, dst: &mut [u64]) {
        dst[0] = self;
    }
    #[inline(always)]
    fn splat(x: u64) -> Self {
        x
    }
    #[inline(always)]
    fn xor(self, o: Self) -> Self {
        self ^ o
    }
    #[inline(always)]
    fn rotl<const N: i32>(self) -> Self {
        self.rotate_left(N as u32)
    }
    #[inline(always)]
    fn chi(a: Self, b: Self, c: Self) -> Self {
        a ^ (!b & c)
    }
}

cfg_select! {
    all(target_arch = "x86_64", target_feature = "avx512f") => {
        type Backend = x86::Avx512;
    }
    all(target_arch = "x86_64", target_feature = "avx2") => {
        type Backend = x86::Avx2;
    }
    target_arch = "aarch64" => {
        type Backend = arm::Neon;
    }
    _ => {
        type Backend = u64;
    }
}

/// States the batched entry points permute together. They take any count and permute the remainder one at a time.
pub const LANES: usize = Backend::WIDTH;

/// Keccak-f\[1600\] of every state in place, [`LANES`] at a time.
pub fn keccak_f_many(states: &mut [[u64; STATE_LANES]]) {
    let (groups, rest) = states.as_chunks_mut::<LANES>();
    for group in groups {
        // Register `i` holds lane `i` of every state.
        let mut st: [Backend; STATE_LANES] =
            core::array::from_fn(|i| Backend::load(&core::array::from_fn::<u64, LANES, _>(|l| group[l][i])));
        Backend::permute_state(&mut st);
        for (i, lane) in st.iter().enumerate() {
            let mut words = [0; LANES];
            lane.store(&mut words);
            for (state, word) in group.iter_mut().zip(words) {
                state[i] = word;
            }
        }
    }
    rest.iter_mut().for_each(keccak_f);
}

/// The first of `nonces` that, written into lane `at` of `template`, leaves lane `out` of the permuted state zero under
/// `mask`, [`LANES`] nonces at a time.
pub fn first_nonce(template: &[u64; STATE_LANES], at: usize, nonces: Range<u64>, out: usize, mask: u64) -> Option<u64> {
    assert!(
        out < 5,
        "the tested lane is in the first row, all the permutation computes in full"
    );
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    if out == 2 && at < 16 {
        let pre = x86::pow_pretransform(template);
        let mut first = nonces.start;
        while first < nonces.end {
            let hit = unsafe { x86::rf_keccak_aligned_pow8(pre.as_ptr(), at, first, mask) };
            if hit != 0 {
                let l = hit.trailing_zeros() as usize;
                let n = (nonces.end - first).min(8) as usize;
                if l < n {
                    return Some(first + l as u64);
                }
            }
            first = first.saturating_add(8);
        }
        return None;
    }
    let mut first = nonces.start;
    while first < nonces.end {
        let mut st: [Backend; STATE_LANES] = core::array::from_fn(|i| Backend::splat(template[i]));
        st[at] = Backend::load(&core::array::from_fn::<u64, LANES, _>(|l| first.wrapping_add(l as u64)));
        Backend::permute_state_first_row(&mut st);
        let mut words = [0; LANES];
        st[out].store(&mut words);
        let n = (nonces.end - first).min(LANES as u64) as usize;
        if let Some(l) = words[..n].iter().position(|w| w & mask == 0) {
            return Some(first + l as u64);
        }
        first = first.saturating_add(LANES as u64);
    }
    None
}

/// Batched Keccak-256 of `data` split into `len`-byte inputs, writing one 32-byte digest per input to `out`.
pub fn hash_many(data: &[u8], len: usize, out: &mut [u8]) {
    hash_many_from_state(data, len, &[0; STATE_LANES], out);
}

/// [`hash_many`] continued from one sponge state shared by every input, which has absorbed whole blocks (see
/// [`zero_prefix_state`](crate::zero_prefix_state)). Byte-identical to hashing each full image.
pub fn hash_many_from_state(data: &[u8], len: usize, state: &[u64; STATE_LANES], out: &mut [u8]) {
    let n = out.len() / OUT_LEN;
    assert_eq!((data.len(), out.len()), (n * len, n * OUT_LEN));
    for (g, digests) in out.as_chunks_mut::<{ LANES * OUT_LEN }>().0.iter_mut().enumerate() {
        hash_group(&data[g * LANES * len..][..LANES * len], len, state, digests);
    }
    for i in n / LANES * LANES..n {
        out[i * OUT_LEN..][..OUT_LEN].copy_from_slice(&hash_from_state(&data[i * len..][..len], state));
    }
}

/// lvm6 (`grind-lanes`): `out[i]` = the digest of `rest ‖ LE64(first + i)` continued from `state` (which has absorbed
/// whole blocks), for `rest.len() + 8 < RATE`: one final block, built in the lanes (every lane but the one or two the
/// nonce covers is the same in every input), [`LANES`] nonces at a time and no staging copy of the inputs.
/// Byte-identical to [`hash_many_from_state`] on the inputs written out.
pub fn hash_nonces_from_state(state: &[u64; STATE_LANES], rest: &[u8], first: u64, out: &mut [[u8; OUT_LEN]]) {
    let len = rest.len() + 8;
    assert!(len < RATE, "one final block");
    // The final block with the nonce's bytes zero: `rest`, then the padding (`PAD_FIRST` at `len`, `PAD_LAST` last).
    let mut block = [0u8; RATE];
    block[..rest.len()].copy_from_slice(rest);
    block[len] ^= crate::PAD_FIRST;
    block[RATE - 1] ^= crate::PAD_LAST;
    let mut template = *state;
    for (t, w) in template.iter_mut().zip(block.as_chunks::<8>().0) {
        *t ^= u64::from_le_bytes(*w);
    }
    // The nonce's bytes `rest.len() .. len`: lane `at` from bit `sh`, and lane `at + 1` below `sh` when unaligned.
    let (at, sh) = (rest.len() / 8, 8 * (rest.len() % 8) as u32);
    let base: [Backend; STATE_LANES] = core::array::from_fn(|i| Backend::splat(template[i]));
    let groups = out.len() / LANES;
    let (whole, tail) = out.split_at_mut(groups * LANES);
    for (g, digest_out) in whole.as_flattened_mut().as_chunks_mut::<{ LANES * OUT_LEN }>().0.iter_mut().enumerate() {
        let f = first.wrapping_add((g * LANES) as u64);
        let nonces: [u64; LANES] = core::array::from_fn(|l| f.wrapping_add(l as u64));
        let mut st = base;
        st[at] = st[at].xor(Backend::load(&nonces.map(|v| v << sh)));
        if sh > 0 {
            st[at + 1] = st[at + 1].xor(Backend::load(&nonces.map(|v| v >> (64 - sh))));
        }
        Backend::permute_state_first_row(&mut st);
        digests(&st, digest_out);
    }
    for (i, d) in tail.iter_mut().enumerate() {
        let v = first.wrapping_add((groups * LANES + i) as u64);
        let mut st = template;
        st[at] ^= v << sh;
        if sh > 0 {
            st[at + 1] ^= v >> (64 - sh);
        }
        crate::keccak_f(&mut st);
        *d = crate::digest_of(&st);
    }
}

/// lvm6 (`grind-once`): the least nonce `v` of `nonces` whose digest of `rest ‖ LE64(v)`, continued from `state`
/// (which has absorbed whole blocks), has its lane 2 zero under `mask`, with that digest; for `rest.len() + 8 < RATE`
/// (one final block, built in the lanes as [`hash_nonces_from_state`] builds it), [`LANES`] nonces at a time. The
/// same digests as [`hash_nonces_from_state`], so the same least nonce as a scan of its output.
pub fn first_pow_nonce(state: &[u64; STATE_LANES], rest: &[u8], nonces: Range<u64>, mask: u64) -> Option<(u64, [u8; OUT_LEN])> {
    let len = rest.len() + 8;
    assert!(len < RATE, "one final block");
    let mut block = [0u8; RATE];
    block[..rest.len()].copy_from_slice(rest);
    block[len] ^= crate::PAD_FIRST;
    block[RATE - 1] ^= crate::PAD_LAST;
    let mut template = *state;
    for (t, w) in template.iter_mut().zip(block.as_chunks::<8>().0) {
        *t ^= u64::from_le_bytes(*w);
    }
    let (at, sh) = (rest.len() / 8, 8 * (rest.len() % 8) as u32);
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        if sh == 0 && at < 16 {
            let pre = x86::pow_pretransform(&template);
            let mut f = nonces.start;
            while f < nonces.end {
                let hit = unsafe { x86::rf_keccak_aligned_pow8(pre.as_ptr(), at, f, mask) };
                if hit != 0 {
                    let l = hit.trailing_zeros() as usize;
                    let n = (nonces.end - f).min(8) as usize;
                    if l < n {
                        let v = f + l as u64;
                        let mut st = template;
                        st[at] ^= v;
                        crate::keccak_f(&mut st);
                        return Some((v, crate::digest_of(&st)));
                    }
                }
                f = f.saturating_add(8);
            }
            return None;
        }
        let mut f = nonces.start;
        while f < nonces.end {
            let vs: [u64; 8] = core::array::from_fn(|l| f.wrapping_add(l as u64));
            let mut st: [Backend; STATE_LANES] = core::array::from_fn(|i| Backend::splat(template[i]));
            st[at] = st[at].xor(Backend::load(&vs.map(|v| v << sh)));
            if sh > 0 {
                st[at + 1] = st[at + 1].xor(Backend::load(&vs.map(|v| v >> (64 - sh))));
            }
            let hit = unsafe {
                x86::rf_keccak_permute8(st.as_mut_ptr().cast(), 2, core::ptr::null(), 0, mask)
            };
            if hit != 0 {
                let l = hit.trailing_zeros() as usize;
                let n = (nonces.end - f).min(8) as usize;
                if l < n {
                    let v = f + l as u64;
                    let mut sc = template;
                    sc[at] ^= v << sh;
                    if sh > 0 {
                        sc[at + 1] ^= v >> (64 - sh);
                    }
                    crate::keccak_f(&mut sc);
                    return Some((v, crate::digest_of(&sc)));
                }
            }
            f = f.saturating_add(8);
        }
        return None;
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        let base: [Backend; STATE_LANES] = core::array::from_fn(|i| Backend::splat(template[i]));
        let mut f = nonces.start;
        while f < nonces.end {
            let vs: [u64; LANES] = core::array::from_fn(|l| f.wrapping_add(l as u64));
            let mut st = base;
            st[at] = st[at].xor(Backend::load(&vs.map(|v| v << sh)));
            if sh > 0 {
                st[at + 1] = st[at + 1].xor(Backend::load(&vs.map(|v| v >> (64 - sh))));
            }
            Backend::permute_state_first_row(&mut st);
            let mut pow = [0u64; LANES];
            st[2].store(&mut pow);
            let n = (nonces.end - f).min(LANES as u64) as usize;
            if let Some(l) = pow[..n].iter().position(|w| w & mask == 0) {
                let mut words = [[0u64; LANES]; OUT_LEN / 8];
                for (lane, words) in st.iter().zip(&mut words) {
                    lane.store(words);
                }
                let mut d = [0u8; OUT_LEN];
                for (w, bytes) in d.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                    *bytes = words[w][l].to_le_bytes();
                }
                return Some((f + l as u64, d));
            }
            f = f.saturating_add(LANES as u64);
        }
        None
    }
}

/// Visit every nonce `v` in `nonces` whose digest of `rest ‖ LE64(v)`, continued from `state`, has its lane 2
/// zero under `mask`, calling `on_hit(v, digest)` in increasing `v` order. Stops early if `on_hit` returns `true`.
pub fn for_each_pow_nonce(
    state: &[u64; STATE_LANES],
    rest: &[u8],
    nonces: Range<u64>,
    mask: u64,
    mut on_hit: impl FnMut(u64, [u8; OUT_LEN]) -> bool,
) {
    let len = rest.len() + 8;
    assert!(len < RATE, "one final block");
    let mut block = [0u8; RATE];
    block[..rest.len()].copy_from_slice(rest);
    block[len] ^= crate::PAD_FIRST;
    block[RATE - 1] ^= crate::PAD_LAST;
    let mut template = *state;
    for (t, w) in template.iter_mut().zip(block.as_chunks::<8>().0) {
        *t ^= u64::from_le_bytes(*w);
    }
    let (at, sh) = (rest.len() / 8, 8 * (rest.len() % 8) as u32);
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        if sh == 0 && at < 16 {
            let pre = x86::pow_pretransform(&template);
            let mut f = nonces.start;
            while f < nonces.end {
                let mut hit = unsafe { x86::rf_keccak_aligned_pow8(pre.as_ptr(), at, f, mask) };
                if hit != 0 {
                    let n = (nonces.end - f).min(8) as usize;
                    while hit != 0 {
                        let l = hit.trailing_zeros() as usize;
                        hit &= hit - 1;
                        if l < n {
                            let v = f + l as u64;
                            let mut st = template;
                            st[at] ^= v;
                            crate::keccak_f(&mut st);
                            if on_hit(v, crate::digest_of(&st)) {
                                return;
                            }
                        }
                    }
                }
                f = f.saturating_add(8);
            }
            return;
        }
        let mut f = nonces.start;
        while f < nonces.end {
            let vs: [u64; 8] = core::array::from_fn(|l| f.wrapping_add(l as u64));
            let mut st: [Backend; STATE_LANES] = core::array::from_fn(|i| Backend::splat(template[i]));
            st[at] = st[at].xor(Backend::load(&vs.map(|v| v << sh)));
            if sh > 0 {
                st[at + 1] = st[at + 1].xor(Backend::load(&vs.map(|v| v >> (64 - sh))));
            }
            let mut hit = unsafe {
                x86::rf_keccak_permute8(st.as_mut_ptr().cast(), 2, core::ptr::null(), 0, mask)
            };
            if hit != 0 {
                let n = (nonces.end - f).min(8) as usize;
                while hit != 0 {
                    let l = hit.trailing_zeros() as usize;
                    hit &= hit - 1;
                    if l < n {
                        let v = f + l as u64;
                        let mut sc = template;
                        sc[at] ^= v << sh;
                        if sh > 0 {
                            sc[at + 1] ^= v >> (64 - sh);
                        }
                        crate::keccak_f(&mut sc);
                        if on_hit(v, crate::digest_of(&sc)) {
                            return;
                        }
                    }
                }
            }
            f = f.saturating_add(8);
        }
        return;
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        let base: [Backend; STATE_LANES] = core::array::from_fn(|i| Backend::splat(template[i]));
        let mut f = nonces.start;
        while f < nonces.end {
            let vs: [u64; LANES] = core::array::from_fn(|l| f.wrapping_add(l as u64));
            let mut st = base;
            st[at] = st[at].xor(Backend::load(&vs.map(|v| v << sh)));
            if sh > 0 {
                st[at + 1] = st[at + 1].xor(Backend::load(&vs.map(|v| v >> (64 - sh))));
            }
            Backend::permute_state_first_row(&mut st);
            let mut pow = [0u64; LANES];
            st[2].store(&mut pow);
            let n = (nonces.end - f).min(LANES as u64) as usize;
            if pow[..n].iter().any(|w| w & mask == 0) {
                let mut words = [[0u64; LANES]; OUT_LEN / 8];
                for (lane, words) in st.iter().zip(&mut words) {
                    lane.store(words);
                }
                for l in 0..n {
                    if pow[l] & mask == 0 {
                        let mut d = [0u8; OUT_LEN];
                        for (w, bytes) in d.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                            *bytes = words[w][l].to_le_bytes();
                        }
                        if on_hit(f + l as u64, d) {
                            return;
                        }
                    }
                }
            }
            f = f.saturating_add(LANES as u64);
        }
    }
}

/// Zero-copy keyed 64-byte Merkle pair hashing with 29-byte `trimDigest` masking (clearing bytes 24..27 of each
/// 32-byte child directly in registers, no staging copy). `prev` holds `2 * out.len()` 32-byte digests.
pub fn hash_pairs_keyed_trimmed(key: &[u8; 32], prev: &[[u8; OUT_LEN]], out: &mut [[u8; OUT_LEN]]) {
    const TRIM_MASK: u64 = !0x00FF_FFFFu64;
    let n = out.len();
    assert_eq!(prev.len(), 2 * n, "two children per parent");
    let key_words: [u64; 4] = core::array::from_fn(|w| u64::from_le_bytes(key[8 * w..][..8].try_into().unwrap()));
    let data = prev.as_flattened();
    let groups = n / LANES;
    for (g, digests_out) in out[..groups * LANES]
        .as_flattened_mut()
        .as_chunks_mut::<{ LANES * OUT_LEN }>()
        .0
        .iter_mut()
        .enumerate()
    {
        let bases: [usize; LANES] = core::array::from_fn(|l| (g * LANES + l) * 64);
        let mut st: [Backend; STATE_LANES] = core::array::from_fn(|_| Backend::splat(0));
        for w in 0..4 {
            st[w] = Backend::splat(key_words[w]);
        }
        for w in 0..8 {
            let mut words = [0u64; LANES];
            let mask = if w == 3 || w == 7 { TRIM_MASK } else { u64::MAX };
            for l in 0..LANES {
                let p = bases[l] + 8 * w;
                words[l] = u64::from_le_bytes(data[p..p + 8].try_into().unwrap()) & mask;
            }
            st[4 + w] = Backend::load(&words);
        }
        st[12] = Backend::splat(u64::from(PAD_FIRST));
        st[RATE_LANES - 1] = Backend::splat(END_BIT);
        Backend::permute_state_first_row(&mut st);
        digests(&st, digests_out);
    }
    let mut image = [0u8; 96];
    image[..32].copy_from_slice(key);
    for i in groups * LANES..n {
        image[32..64].copy_from_slice(&prev[2 * i]);
        image[64..96].copy_from_slice(&prev[2 * i + 1]);
        image[32 + 24] = 0;
        image[32 + 25] = 0;
        image[32 + 26] = 0;
        image[64 + 24] = 0;
        image[64 + 25] = 0;
        image[64 + 26] = 0;
        out[i] = hash_from_state(&image, &[0; STATE_LANES]);
    }
}

/// The digests of [`LANES`] inputs of `len` bytes, input `l` at `inputs[l * len..]`.
#[inline(always)]
fn hash_group(inputs: &[u8], len: usize, state: &[u64; STATE_LANES], out: &mut [u8; LANES * OUT_LEN]) {
    let (blocks, tail) = (len / RATE, len % RATE);
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    if blocks >= 1 && blocks <= 4 {
        let mut st: [Backend; STATE_LANES] = core::array::from_fn(|i| Backend::splat(state[i]));
        absorb(&mut st, inputs, len, 0, RATE_LANES);
        let mut extra = [[Backend::splat(0); RATE_LANES]; 4];
        for b in 1..blocks {
            x86::absorb_block(&mut extra[b - 1], inputs, len, b * RATE, RATE_LANES);
        }
        let (words, part) = (tail / 8, tail % 8);
        let last = &mut extra[blocks - 1];
        if words > 0 {
            x86::absorb_block(last, inputs, len, blocks * RATE, words);
        }
        if part > 0 {
            last[words] = last[words].xor(word(inputs, len, blocks * RATE + 8 * words, part));
        }
        last[words] = last[words].xor(Backend::splat(u64::from(PAD_FIRST) << (8 * part)));
        last[RATE_LANES - 1] = last[RATE_LANES - 1].xor(Backend::splat(END_BIT));
        unsafe {
            x86::rf_keccak_permute8(st.as_mut_ptr().cast(), 1, extra.as_ptr().cast(), blocks, 0);
        }
        digests(&st, out);
        return;
    }
    let mut st: [Backend; STATE_LANES] = core::array::from_fn(|i| Backend::splat(state[i]));
    for b in 0..blocks {
        absorb(&mut st, inputs, len, b * RATE, RATE_LANES);
        Backend::permute_state(&mut st);
    }
    // The final block: the tail's whole words, its last partial word, then the padding, the same in every input.
    let (words, part) = (tail / 8, tail % 8);
    absorb(&mut st, inputs, len, blocks * RATE, words);
    if part > 0 {
        st[words] = st[words].xor(word(inputs, len, blocks * RATE + 8 * words, part));
    }
    st[words] = st[words].xor(Backend::splat(u64::from(PAD_FIRST) << (8 * part)));
    st[RATE_LANES - 1] = st[RATE_LANES - 1].xor(Backend::splat(END_BIT));
    Backend::permute_state_first_row(&mut st);
    digests(&st, out);
}

/// lvm6 (H4): `out[i]` = Keccak-256 of `key ‖ data[i·stride + off ..][..len]`, [`LANES`] inputs at a time, read in
/// place (no staging copy of the inputs): a 32-byte key (FORMAT6's oracle `O(q) = Keccak-256(k ‖ q)`) and `len` a
/// multiple of 8. Byte-identical to hashing each full image `key ‖ q`.
pub fn hash_many_keyed(key: &[u8; 32], data: &[u8], stride: usize, off: usize, len: usize, out: &mut [[u8; OUT_LEN]]) {
    // These are the fixed Merkle row widths of the deployed opening schedules.
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    match len {
        64 => return hash_many_keyed_inner::<64>(key, data, stride, off, len, out),
        144 => return hash_many_keyed_inner::<144>(key, data, stride, off, len, out),
        256 => return hash_many_keyed_inner::<256>(key, data, stride, off, len, out),
        368 => return hash_many_keyed_inner::<368>(key, data, stride, off, len, out),
        _ => {}
    }
    hash_many_keyed_inner::<0>(key, data, stride, off, len, out);
}

fn hash_many_keyed_inner<const LEN: usize>(
    key: &[u8; 32],
    data: &[u8],
    stride: usize,
    off: usize,
    len: usize,
    out: &mut [[u8; OUT_LEN]],
) {
    let len = if LEN == 0 { len } else { LEN };
    assert!(len % 8 == 0, "whole words");
    let n = out.len();
    if n > 0 {
        assert!((n - 1) * stride + off + len <= data.len(), "every input in range");
    }
    let key_words: [u64; 4] = core::array::from_fn(|w| u64::from_le_bytes(key[8 * w..][..8].try_into().unwrap()));
    let groups = n / LANES;
    for (g, digests) in out[..groups * LANES].as_flattened_mut().as_chunks_mut::<{ LANES * OUT_LEN }>().0.iter_mut().enumerate() {
        let bases: [usize; LANES] = core::array::from_fn(|l| (g * LANES + l) * stride + off);
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        match LEN {
            64 => hash_group_keyed_64(&key_words, data, &bases, digests),
            144 => hash_group_keyed_blocks::<1>(&key_words, data, &bases, 4 + LEN / 8, 1, digests),
            256 | 368 => hash_group_keyed_blocks::<2>(&key_words, data, &bases, 4 + LEN / 8, 2, digests),
            _ => hash_group_keyed(&key_words, data, &bases, len, digests),
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
        hash_group_keyed(&key_words, data, &bases, len, digests);
    }
    let mut image = Vec::with_capacity(32 + len);
    for i in groups * LANES..n {
        image.clear();
        image.extend_from_slice(key);
        image.extend_from_slice(&data[i * stride + off..][..len]);
        out[i] = hash_from_state(&image, &[0; STATE_LANES]);
    }
}

/// The digests of [`LANES`] keyed inputs, input `l`'s message at `data[bases[l]..][..len]`: input word `w` is key
/// word `w` for `w < 4`, else message word `w − 4`.
#[inline(always)]
fn hash_group_keyed(key: &[u64; 4], data: &[u8], bases: &[usize; LANES], len: usize, out: &mut [u8; LANES * OUT_LEN]) {
    let total = 4 + len / 8;
    let blocks = total / RATE_LANES;
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    if (1..=4).contains(&blocks) {
        hash_group_keyed_blocks::<4>(key, data, bases, total, blocks, out);
        return;
    }
    let mut st: [Backend; STATE_LANES] = core::array::from_fn(|_| Backend::splat(0));
    // Absorb input words [w0, w1) into lanes starting at w0 mod RATE_LANES (inside one block).
    let put = |st: &mut [Backend; STATE_LANES], w0: usize, w1: usize| {
        let lane0 = w0 % RATE_LANES;
        let mut w = w0;
        while w < w1.min(4) {
            st[lane0 + w - w0] = st[lane0 + w - w0].xor(Backend::splat(key[w]));
            w += 1;
        }
        if w < w1 {
            let at: [usize; LANES] = core::array::from_fn(|l| bases[l] + 8 * (w - 4));
            absorb_keyed(st, lane0 + w - w0, data, &at, w1 - w);
        }
    };
    for b in 0..blocks {
        put(&mut st, b * RATE_LANES, (b + 1) * RATE_LANES);
        Backend::permute_state(&mut st);
    }
    let words = total - blocks * RATE_LANES;
    put(&mut st, blocks * RATE_LANES, total);
    st[words] = st[words].xor(Backend::splat(u64::from(PAD_FIRST)));
    st[RATE_LANES - 1] = st[RATE_LANES - 1].xor(Backend::splat(END_BIT));
    Backend::permute_state_first_row(&mut st);
    digests(&st, out);
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
#[inline(always)]
fn hash_group_keyed_64(key: &[u64; 4], data: &[u8], bases: &[usize; 8], out: &mut [u8; 8 * OUT_LEN]) {
    let mut st = [Backend::splat(0); STATE_LANES];
    for (lane, &word) in st[..4].iter_mut().zip(key) {
        *lane = Backend::splat(word);
    }
    x86::absorb_keyed_slice(&mut st[4..12], data, bases, 8);
    st[12] = Backend::splat(u64::from(PAD_FIRST));
    st[RATE_LANES - 1] = Backend::splat(END_BIT);
    Backend::permute_state_first_row(&mut st);
    digests(&st, out);
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
#[inline(always)]
fn hash_group_keyed_blocks<const MAX_BLOCKS: usize>(
    key: &[u64; 4],
    data: &[u8],
    bases: &[usize; 8],
    total: usize,
    blocks: usize,
    out: &mut [u8; 8 * OUT_LEN],
) {
    debug_assert!((1..=MAX_BLOCKS).contains(&blocks));
    let mut st: [Backend; STATE_LANES] = core::array::from_fn(|_| Backend::splat(0));
    for w in 0..4 {
        st[w] = Backend::splat(key[w]);
    }
    x86::absorb_keyed_slice(&mut st[4..RATE_LANES], data, bases, RATE_LANES - 4);
    let mut extra = [[Backend::splat(0); RATE_LANES]; MAX_BLOCKS];
    for b in 1..blocks {
        let w0 = b * RATE_LANES;
        let at: [usize; 8] = core::array::from_fn(|l| bases[l] + 8 * (w0 - 4));
        x86::absorb_keyed_slice(&mut extra[b - 1], data, &at, RATE_LANES);
    }
    let words = total - blocks * RATE_LANES;
    let last = &mut extra[blocks - 1];
    if words > 0 {
        let w0 = blocks * RATE_LANES;
        let at: [usize; 8] = core::array::from_fn(|l| bases[l] + 8 * (w0 - 4));
        x86::absorb_keyed_slice(&mut last[..words], data, &at, words);
    }
    last[words] = last[words].xor(Backend::splat(u64::from(PAD_FIRST)));
    last[RATE_LANES - 1] = last[RATE_LANES - 1].xor(Backend::splat(END_BIT));
    unsafe {
        x86::rf_keccak_permute8(st.as_mut_ptr().cast(), 1, extra.as_ptr().cast(), blocks, 0);
    }
    digests(&st, out);
}

cfg_select! {
    all(target_arch = "x86_64", target_feature = "avx512f") => {
        use x86::absorb_keyed;
    }
    _ => {
        /// XOR `count` little-endian words of every input, input `l`'s from byte `at[l]` of `data`, into
        /// `st[lane0..lane0 + count]`.
        #[inline(always)]
        fn absorb_keyed(st: &mut [Backend; STATE_LANES], lane0: usize, data: &[u8], at: &[usize; LANES], count: usize) {
            for (j, lane) in st[lane0..lane0 + count].iter_mut().enumerate() {
                *lane = lane.xor(Backend::load(&core::array::from_fn::<u64, LANES, _>(|l| {
                    u64::from_le_bytes(*data[at[l] + 8 * j..].first_chunk().unwrap())
                })));
            }
        }
    }
}

/// The first `n < 8` bytes of every input from byte `at` on, as a little-endian word.
#[inline(always)]
fn word(inputs: &[u8], len: usize, at: usize, n: usize) -> Backend {
    Backend::load(&core::array::from_fn::<u64, LANES, _>(|l| {
        let mut bytes = [0u8; 8];
        bytes[..n].copy_from_slice(&inputs[l * len + at..][..n]);
        u64::from_le_bytes(bytes)
    }))
}

cfg_select! {
    all(target_arch = "x86_64", target_feature = "avx512f") => {
        use x86::{absorb, digests};
    }
    target_arch = "aarch64" => {
        use arm::{absorb, digests};
    }
    _ => {
        /// XOR the `words` little-endian words of every input from byte `at` on into `st[..words]`.
        #[inline(always)]
        fn absorb(st: &mut [Backend; STATE_LANES], inputs: &[u8], len: usize, at: usize, words: usize) {
            for (w, lane) in st[..words].iter_mut().enumerate() {
                *lane = lane.xor(Backend::load(&core::array::from_fn::<u64, LANES, _>(|l| {
                    u64::from_le_bytes(*inputs[l * len + at + 8 * w..].first_chunk().unwrap())
                })));
            }
        }

        /// Every input's digest, the first [`OUT_LEN`] bytes of its state, input `l`'s at `out[l * OUT_LEN..]`.
        #[inline(always)]
        fn digests(st: &[Backend; STATE_LANES], out: &mut [u8; LANES * OUT_LEN]) {
            let mut words = [[0u64; LANES]; OUT_LEN / 8];
            for (lane, words) in st.iter().zip(&mut words) {
                lane.store(words);
            }
            for (l, digest) in out.as_chunks_mut::<OUT_LEN>().0.iter_mut().enumerate() {
                for (w, bytes) in digest.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                    *bytes = words[w][l].to_le_bytes();
                }
            }
        }
    }
}

/// The first 128 bits of the digest, little endian, of `template`'s input with `values[i]` XORed into its lanes `at`
/// and `at + 1`, into `out[i]`, [`LANES`] values at a time. `template` is that input's
/// [`final_state`](crate::final_state) with those 16 bytes zero, so a value costs one permutation.
pub fn digest_halves_from(template: &[u64; STATE_LANES], at: usize, values: &[u128], out: &mut [u128]) {
    // The final block ends in padding, so the value stops before its last lane.
    assert!(at + 2 < RATE_LANES && values.len() == out.len());
    let (groups, rest) = values.as_chunks::<LANES>();
    for (values, out) in groups.iter().zip(out.as_chunks_mut::<LANES>().0) {
        let mut st: [Backend; STATE_LANES] = core::array::from_fn(|i| Backend::splat(template[i]));
        for (j, shift) in [(0, 0), (1, 64)] {
            st[at + j] = st[at + j].xor(Backend::load(&values.map(|v| (v >> shift) as u64)));
        }
        Backend::permute_state_first_row(&mut st);
        let mut words = [[0u64; LANES]; 2];
        st[0].store(&mut words[0]);
        st[1].store(&mut words[1]);
        *out = core::array::from_fn(|l| u128::from(words[0][l]) | u128::from(words[1][l]) << 64);
    }
    for (&value, out) in rest.iter().zip(&mut out[values.len() - rest.len()..]) {
        let mut state = *template;
        state[at] ^= value as u64;
        state[at + 1] ^= (value >> 64) as u64;
        keccak_f(&mut state);
        *out = u128::from(state[0]) | u128::from(state[1]) << 64;
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod x86 {
    use super::Lane;
    #[cfg(target_feature = "avx512f")]
    use crate::{OUT_LEN, RATE_LANES, STATE_LANES};
    use core::arch::x86_64::*;

    /// Four states in a YMM register. No 64-bit rotate before AVX-512, so a rotation is a shift pair.
    #[cfg(not(target_feature = "avx512f"))]
    #[derive(Clone, Copy)]
    pub(super) struct Avx2(__m256i);

    #[cfg(not(target_feature = "avx512f"))]
    impl Lane for Avx2 {
        const WIDTH: usize = 4;

        #[inline(always)]
        fn load(src: &[u64]) -> Self {
            let src: &[u64; 4] = src.try_into().unwrap();
            // SAFETY: the module's cfg enables avx2, and `src` is 32 readable bytes.
            Self(unsafe { _mm256_loadu_si256(src.as_ptr().cast()) })
        }
        #[inline(always)]
        fn store(self, dst: &mut [u64]) {
            let dst: &mut [u64; 4] = dst.try_into().unwrap();
            // SAFETY: the module's cfg enables avx2, and `dst` is 32 writable bytes.
            unsafe { _mm256_storeu_si256(dst.as_mut_ptr().cast(), self.0) }
        }
        #[inline(always)]
        fn splat(x: u64) -> Self {
            // SAFETY: the module's cfg enables avx2.
            Self(unsafe { _mm256_set1_epi64x(x as i64) })
        }
        #[inline(always)]
        fn xor(self, o: Self) -> Self {
            // SAFETY: the module's cfg enables avx2.
            Self(unsafe { _mm256_xor_si256(self.0, o.0) })
        }
        #[inline(always)]
        fn rotl<const N: i32>(self) -> Self {
            if N == 0 {
                return self;
            }
            // SAFETY: the module's cfg enables avx2.
            unsafe {
                let l = if N == 1 {
                    _mm256_add_epi64(self.0, self.0)
                } else {
                    _mm256_sll_epi64(self.0, _mm_cvtsi32_si128(N))
                };
                let r = _mm256_srl_epi64(self.0, _mm_cvtsi32_si128(64 - N));
                Self(_mm256_or_si256(l, r))
            }
        }
        #[inline(always)]
        fn chi(a: Self, b: Self, c: Self) -> Self {
            // SAFETY: the module's cfg enables avx2.
            Self(unsafe { _mm256_xor_si256(a.0, _mm256_andnot_si256(b.0, c.0)) })
        }
    }

    /// Eight states in a ZMM register, with a native rotate and `vpternlogq` for χ and the column parity.
    #[cfg(target_feature = "avx512f")]
    #[repr(transparent)]
    #[derive(Clone, Copy)]
    pub(super) struct Avx512(__m512i);

    #[cfg(target_feature = "avx512f")]
    core::arch::global_asm!(include_str!("keccak_avx512.s"), options(att_syntax, raw));

    #[cfg(target_feature = "avx512f")]
    unsafe extern "C" {
        pub(super) fn rf_keccak_permute8(
            st: *mut u64,
            mode: u32,
            extra_blocks: *const u64,
            n_extra: usize,
            mask: u64,
        ) -> u32;
        pub(super) fn rf_keccak_aligned_pow8(
            template_pre: *const u64,
            at: usize,
            nonce_lo: u64,
            mask: u64,
        ) -> u32;
    }

    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    pub(super) fn pow_pretransform(template: &[u64; STATE_LANES]) -> [u64; STATE_LANES] {
        let c: [u64; 5] = core::array::from_fn(|x| {
            template[x] ^ template[x + 5] ^ template[x + 10] ^ template[x + 15] ^ template[x + 20]
        });
        let d: [u64; 5] = core::array::from_fn(|x| c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1));
        core::array::from_fn(|i| (template[i] ^ d[i % 5]).rotate_left(crate::RHO[i]))
    }

    #[cfg(target_feature = "avx512f")]
    impl Lane for Avx512 {
        const WIDTH: usize = 8;

        #[inline(always)]
        fn permute_state(a: &mut [Self; STATE_LANES]) {
            unsafe {
                rf_keccak_permute8(a.as_mut_ptr().cast(), 0, core::ptr::null(), 0, 0);
            }
        }
        #[inline(always)]
        fn permute_state_first_row(a: &mut [Self; STATE_LANES]) {
            unsafe {
                rf_keccak_permute8(a.as_mut_ptr().cast(), 1, core::ptr::null(), 0, 0);
            }
        }

        #[inline(always)]
        fn load(src: &[u64]) -> Self {
            let src: &[u64; 8] = src.try_into().unwrap();
            // SAFETY: the module's cfg enables avx512f, and `src` is 64 readable bytes.
            Self(unsafe { _mm512_loadu_si512(src.as_ptr().cast()) })
        }
        #[inline(always)]
        fn store(self, dst: &mut [u64]) {
            let dst: &mut [u64; 8] = dst.try_into().unwrap();
            // SAFETY: the module's cfg enables avx512f, and `dst` is 64 writable bytes.
            unsafe { _mm512_storeu_si512(dst.as_mut_ptr().cast(), self.0) }
        }
        #[inline(always)]
        fn splat(x: u64) -> Self {
            // SAFETY: the module's cfg enables avx512f.
            Self(unsafe { _mm512_set1_epi64(x as i64) })
        }
        #[inline(always)]
        fn xor(self, o: Self) -> Self {
            // SAFETY: the module's cfg enables avx512f.
            Self(unsafe { _mm512_xor_si512(self.0, o.0) })
        }
        #[inline(always)]
        fn rotl<const N: i32>(self) -> Self {
            // SAFETY: the module's cfg enables avx512f.
            Self(unsafe { _mm512_rol_epi64::<N>(self.0) })
        }
        #[inline(always)]
        fn chi(a: Self, b: Self, c: Self) -> Self {
            // The truth table of `a ^ (!b & c)` over (a, b, c) = (0xF0, 0xCC, 0xAA).
            // SAFETY: the module's cfg enables avx512f.
            Self(unsafe { _mm512_ternarylogic_epi64::<0xD2>(a.0, b.0, c.0) })
        }
        #[inline(always)]
        fn xor5(a: Self, b: Self, c: Self, d: Self, e: Self) -> Self {
            // SAFETY: the module's cfg enables avx512f.
            unsafe {
                let t = _mm512_ternarylogic_epi64::<0x96>(a.0, b.0, c.0);
                Self(_mm512_ternarylogic_epi64::<0x96>(t, d.0, e.0))
            }
        }
    }

    /// The generic `absorb` on eight inputs: each input's words in rows of eight, transposed into one register per
    /// word.
    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    pub(super) fn absorb(st: &mut [Avx512; STATE_LANES], inputs: &[u8], len: usize, at: usize, words: usize) {
        assert!(words <= RATE_LANES && at + 8 * words <= len);
        for g in 0..words.div_ceil(8) {
            let n = (words - 8 * g).min(8);
            let rows: [__m512i; 8] = core::array::from_fn(|l| {
                let row = &inputs[l * len + at + 64 * g..][..8 * n];
                // SAFETY: the module's cfg enables avx512f, and the mask reads the row's `n` words and no others.
                unsafe { _mm512_maskz_loadu_epi64(((1u32 << n) - 1) as __mmask8, row.as_ptr().cast()) }
            });
            for (lane, col) in st[8 * g..8 * g + n].iter_mut().zip(transpose8(rows)) {
                *lane = lane.xor(Avx512(col));
            }
        }
    }

    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    pub(super) fn absorb_block(dst: &mut [Avx512], inputs: &[u8], len: usize, at: usize, words: usize) {
        assert!(words <= dst.len() && at + 8 * words <= len);
        for g in 0..words.div_ceil(8) {
            let n = (words - 8 * g).min(8);
            let rows: [__m512i; 8] = core::array::from_fn(|l| {
                let row = &inputs[l * len + at + 64 * g..][..8 * n];
                unsafe { _mm512_maskz_loadu_epi64(((1u32 << n) - 1) as __mmask8, row.as_ptr().cast()) }
            });
            for (lane, col) in dst[8 * g..8 * g + n].iter_mut().zip(transpose8(rows)) {
                *lane = Avx512(col);
            }
        }
    }

    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    pub(super) fn absorb_keyed_slice(dst: &mut [Avx512], data: &[u8], at: &[usize; 8], count: usize) {
        assert!(count <= dst.len() && at.iter().all(|&a| a + 8 * count <= data.len()));
        for g in 0..count.div_ceil(8) {
            let n = (count - 8 * g).min(8);
            let rows: [__m512i; 8] = core::array::from_fn(|l| {
                let row = &data[at[l] + 64 * g..][..8 * n];
                unsafe { _mm512_maskz_loadu_epi64(((1u32 << n) - 1) as __mmask8, row.as_ptr().cast()) }
            });
            for (lane, col) in dst[8 * g..8 * g + n].iter_mut().zip(transpose8(rows)) {
                *lane = Avx512(col);
            }
        }
    }

    /// lvm6 (H4): `absorb_keyed` on eight inputs at their own byte offsets: rows of eight words, transposed into one
    /// register per word.
    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    pub(super) fn absorb_keyed(st: &mut [Avx512; STATE_LANES], lane0: usize, data: &[u8], at: &[usize; 8], count: usize) {
        assert!(lane0 + count <= RATE_LANES && at.iter().all(|&a| a + 8 * count <= data.len()));
        for g in 0..count.div_ceil(8) {
            let n = (count - 8 * g).min(8);
            let rows: [__m512i; 8] = core::array::from_fn(|l| {
                let row = &data[at[l] + 64 * g..][..8 * n];
                // SAFETY: the module's cfg enables avx512f, and the mask reads the row's `n` words and no others.
                unsafe { _mm512_maskz_loadu_epi64(((1u32 << n) - 1) as __mmask8, row.as_ptr().cast()) }
            });
            for (lane, col) in st[lane0 + 8 * g..lane0 + 8 * g + n].iter_mut().zip(transpose8(rows)) {
                *lane = lane.xor(Avx512(col));
            }
        }
    }

    /// The generic `digests` on eight inputs: the four digest lanes transposed into rows, two inputs' rows per store.
    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    pub(super) fn digests(st: &[Avx512; STATE_LANES], out: &mut [u8; 8 * OUT_LEN]) {
        // SAFETY: AVX-512F is enabled, and the output holds eight digests.
        unsafe { digests4_m512([st[0].0, st[1].0, st[2].0, st[3].0], out) }
    }

    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    unsafe fn digests4_m512(s: [__m512i; 4], out: &mut [u8; 8 * OUT_LEN]) {
        unsafe {
            let a0 = _mm512_unpacklo_epi64(s[0], s[1]);
            let a1 = _mm512_unpackhi_epi64(s[0], s[1]);
            let a2 = _mm512_unpacklo_epi64(s[2], s[3]);
            let a3 = _mm512_unpackhi_epi64(s[2], s[3]);
            let idx0 = _mm512_setr_epi64(0, 1, 8, 9, 4, 5, 12, 13);
            let idx1 = _mm512_setr_epi64(2, 3, 10, 11, 6, 7, 14, 15);
            let lo0 = _mm512_shuffle_i64x2::<0x44>(a0, a1);
            let hi0 = _mm512_shuffle_i64x2::<0x44>(a2, a3);
            let lo1 = _mm512_shuffle_i64x2::<0xEE>(a0, a1);
            let hi1 = _mm512_shuffle_i64x2::<0xEE>(a2, a3);
            let dst = out.as_mut_ptr();
            _mm512_storeu_si512(dst.cast(), _mm512_permutex2var_epi64(lo0, idx0, hi0));
            _mm512_storeu_si512(dst.add(64).cast(), _mm512_permutex2var_epi64(lo0, idx1, hi0));
            _mm512_storeu_si512(dst.add(128).cast(), _mm512_permutex2var_epi64(lo1, idx0, hi1));
            _mm512_storeu_si512(dst.add(192).cast(), _mm512_permutex2var_epi64(lo1, idx1, hi1));
        }
    }

    /// The 8x8 transpose of 64-bit words: word `j` of row `i` becomes word `i` of row `j`.
    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    fn transpose8(r: [__m512i; 8]) -> [__m512i; 8] {
        // SAFETY: the module's cfg enables avx512f.
        unsafe {
            // Pairs of words, then 128-bit lane picks to finish.
            let (a0, a1) = (_mm512_unpacklo_epi64(r[0], r[1]), _mm512_unpackhi_epi64(r[0], r[1]));
            let (a2, a3) = (_mm512_unpacklo_epi64(r[2], r[3]), _mm512_unpackhi_epi64(r[2], r[3]));
            let (a4, a5) = (_mm512_unpacklo_epi64(r[4], r[5]), _mm512_unpackhi_epi64(r[4], r[5]));
            let (a6, a7) = (_mm512_unpacklo_epi64(r[6], r[7]), _mm512_unpackhi_epi64(r[6], r[7]));
            let b0 = _mm512_shuffle_i64x2::<0x88>(a0, a2);
            let b1 = _mm512_shuffle_i64x2::<0x88>(a1, a3);
            let b2 = _mm512_shuffle_i64x2::<0xDD>(a0, a2);
            let b3 = _mm512_shuffle_i64x2::<0xDD>(a1, a3);
            let b4 = _mm512_shuffle_i64x2::<0x88>(a4, a6);
            let b5 = _mm512_shuffle_i64x2::<0x88>(a5, a7);
            let b6 = _mm512_shuffle_i64x2::<0xDD>(a4, a6);
            let b7 = _mm512_shuffle_i64x2::<0xDD>(a5, a7);
            [
                _mm512_shuffle_i64x2::<0x88>(b0, b4),
                _mm512_shuffle_i64x2::<0x88>(b1, b5),
                _mm512_shuffle_i64x2::<0x88>(b2, b6),
                _mm512_shuffle_i64x2::<0x88>(b3, b7),
                _mm512_shuffle_i64x2::<0xDD>(b0, b4),
                _mm512_shuffle_i64x2::<0xDD>(b1, b5),
                _mm512_shuffle_i64x2::<0xDD>(b2, b6),
                _mm512_shuffle_i64x2::<0xDD>(b3, b7),
            ]
        }
    }
}

#[cfg(target_arch = "aarch64")]
mod arm {
    use super::Lane;
    use crate::{OUT_LEN, RATE_LANES, STATE_LANES};
    use core::arch::aarch64::*;

    /// Two states in a NEON register. With the SHA3 extension, χ is one `BCAX`, the column parity two `EOR3` and θ's
    /// rotate-and-XOR one `RAX1`.
    #[derive(Clone, Copy)]
    pub(super) struct Neon(uint64x2_t);

    impl Lane for Neon {
        const WIDTH: usize = 2;

        #[inline(always)]
        fn load(src: &[u64]) -> Self {
            let src: &[u64; 2] = src.try_into().unwrap();
            // SAFETY: `src` is 16 readable bytes, and NEON is in the aarch64 baseline.
            Self(unsafe { vld1q_u64(src.as_ptr()) })
        }
        #[inline(always)]
        fn store(self, dst: &mut [u64]) {
            let dst: &mut [u64; 2] = dst.try_into().unwrap();
            // SAFETY: `dst` is 16 writable bytes, and NEON is in the aarch64 baseline.
            unsafe { vst1q_u64(dst.as_mut_ptr(), self.0) }
        }
        #[inline(always)]
        fn splat(x: u64) -> Self {
            // SAFETY: NEON is in the aarch64 baseline.
            Self(unsafe { vdupq_n_u64(x) })
        }
        #[inline(always)]
        fn xor(self, o: Self) -> Self {
            // SAFETY: NEON is in the aarch64 baseline.
            Self(unsafe { veorq_u64(self.0, o.0) })
        }
        #[inline(always)]
        fn rotl<const N: i32>(self) -> Self {
            if N == 0 {
                return self;
            }
            // SAFETY: NEON is in the aarch64 baseline.
            unsafe {
                let l = vshlq_u64(self.0, vdupq_n_s64(N as i64));
                let r = vshlq_u64(self.0, vdupq_n_s64(N as i64 - 64));
                Self(vorrq_u64(l, r))
            }
        }
        #[inline(always)]
        fn chi(a: Self, b: Self, c: Self) -> Self {
            #[cfg(target_feature = "sha3")]
            // BCAX(a, c, b) = a ^ (c & !b).
            // SAFETY: the cfg enables sha3.
            return Self(unsafe { vbcaxq_u64(a.0, c.0, b.0) });
            #[cfg(not(target_feature = "sha3"))]
            // SAFETY: NEON is in the aarch64 baseline.
            Self(unsafe { veorq_u64(a.0, vbicq_u64(c.0, b.0)) })
        }
        #[cfg(target_feature = "sha3")]
        #[inline(always)]
        fn xor5(a: Self, b: Self, c: Self, d: Self, e: Self) -> Self {
            // SAFETY: the cfg enables sha3.
            Self(unsafe { veor3q_u64(veor3q_u64(a.0, b.0, c.0), d.0, e.0) })
        }
        #[cfg(target_feature = "sha3")]
        #[inline(always)]
        fn theta_d(c_prev: Self, c_next: Self) -> Self {
            // SAFETY: the cfg enables sha3.
            Self(unsafe { vrax1q_u64(c_prev.0, c_next.0) })
        }
    }

    /// The generic `absorb` on two inputs: two words of each per load, `ZIP1` and `ZIP2` turning the two rows into
    /// two lanes.
    #[inline(always)]
    pub(super) fn absorb(st: &mut [Neon; STATE_LANES], inputs: &[u8], len: usize, at: usize, words: usize) {
        assert!(words <= RATE_LANES && at + 8 * words <= len);
        let (a, b) = (&inputs[at..][..8 * words], &inputs[len + at..][..8 * words]);
        for (p, (x, y)) in a.as_chunks::<16>().0.iter().zip(b.as_chunks::<16>().0).enumerate() {
            // SAFETY: `x` and `y` are 16 readable bytes each, and NEON is in the aarch64 baseline.
            unsafe {
                let (x, y) = (vld1q_u64(x.as_ptr().cast()), vld1q_u64(y.as_ptr().cast()));
                st[2 * p] = Neon(veorq_u64(st[2 * p].0, vzip1q_u64(x, y)));
                st[2 * p + 1] = Neon(veorq_u64(st[2 * p + 1].0, vzip2q_u64(x, y)));
            }
        }
        if words % 2 == 1 {
            let w = words - 1;
            let word = |input: &[u8]| u64::from_le_bytes(*input[8 * w..].first_chunk().unwrap());
            st[w] = st[w].xor(Neon::load(&[word(a), word(b)]));
        }
    }

    /// The generic `digests` on two inputs: `ZIP1` of two digest lanes is two words of the first input, `ZIP2` of
    /// the second.
    #[inline(always)]
    pub(super) fn digests(st: &[Neon; STATE_LANES], out: &mut [u8; 2 * OUT_LEN]) {
        // SAFETY: NEON is in the aarch64 baseline.
        let halves = unsafe {
            [
                vzip1q_u64(st[0].0, st[1].0),
                vzip1q_u64(st[2].0, st[3].0),
                vzip2q_u64(st[0].0, st[1].0),
                vzip2q_u64(st[2].0, st[3].0),
            ]
        };
        for (bytes, half) in out.as_chunks_mut::<16>().0.iter_mut().zip(halves) {
            // SAFETY: `bytes` is 16 writable bytes, and NEON is in the aarch64 baseline.
            unsafe { vst1q_u64(bytes.as_mut_ptr().cast(), half) }
        }
    }
}
