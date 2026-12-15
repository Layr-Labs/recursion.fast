//! The permutation over any lane type, and the batched entry points that permute [`LANES`] states at once, one
//! vector register per state lane: AVX-512 (eight states), AVX2 (four), NEON (two, with the SHA3 instructions where
//! the target has them), or one at a time elsewhere. Every batched function is byte-identical to its one-input form.

use crate::{END_BIT, OUT_LEN, PAD_FIRST, RATE, RATE_LANES, RC, STATE_LANES, hash_from_state, keccak_f};
use core::ops::Range;

pub mod window;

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

/// [`permute`] where only output lane 2 is read (PoW check): the last round computes lane 2 alone.
#[cfg(all(target_arch = "x86_64", not(target_feature = "avx512f")))]
#[inline(always)]
pub(crate) fn permute_lane2<S: Lane>(a: &mut [S; STATE_LANES]) -> S {
    let mut c: [S; 5] = core::array::from_fn(|x| S::xor5(a[x], a[x + 5], a[x + 10], a[x + 15], a[x + 20]));
    let mut e = *a;
    for &[rc0, rc1] in RC[..RC.len() - 2].as_chunks::<2>().0 {
        round::<S, 5>(a, &mut e, &mut c, rc0);
        round::<S, 5>(&e, a, &mut c, rc1);
    }
    round::<S, 5>(a, &mut e, &mut c, RC[RC.len() - 2]);
    let d2 = S::theta_d(c[1], c[3]);
    let d3 = S::theta_d(c[2], c[4]);
    let d4 = S::theta_d(c[3], c[0]);
    let b2 = e[12].xor(d2).rotl::<43>();
    let b3 = e[18].xor(d3).rotl::<21>();
    let b4 = e[24].xor(d4).rotl::<14>();
    S::chi(b2, b3, b4)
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

/// [`permute`] where only output lane 2 is read (PoW check): the last round computes lane 2 alone.
#[cfg(not(target_arch = "x86_64"))]
#[inline(always)]
pub(crate) fn permute_lane2<S: Lane>(a: &mut [S; STATE_LANES]) -> S {
    let mut c: [S; 5] = core::array::from_fn(|x| S::xor5(a[x], a[x + 5], a[x + 10], a[x + 15], a[x + 20]));
    for &rc in &RC[..RC.len() - 1] {
        let d: [S; 5] = core::array::from_fn(|x| S::theta_d(c[(x + 4) % 5], c[(x + 1) % 5]));
        let t = |i: usize| a[i].xor(d[i % 5]);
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
    let d2 = S::theta_d(c[1], c[3]);
    let d3 = S::theta_d(c[2], c[4]);
    let d4 = S::theta_d(c[3], c[0]);
    let b2 = a[12].xor(d2).rotl::<43>();
    let b3 = a[18].xor(d3).rotl::<21>();
    let b4 = a[24].xor(d4).rotl::<14>();
    S::chi(b2, b3, b4)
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
            let hit = unsafe { x86::rf_keccak_aligned_pow_scan(pre.as_ptr(), at, first, mask, 1) } as u8;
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
        let mut words = [0; LANES];
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
        if out == 2 {
            permute_lane2(&mut st).store(&mut words);
        } else {
            Backend::permute_state_first_row(&mut st);
            st[out].store(&mut words);
        }
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        {
            Backend::permute_state_first_row(&mut st);
            st[out].store(&mut words);
        }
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

/// Precomputed final-block template for repeated PoW nonce searches (`rest ‖ LE64(v)`).
/// Computes the padded `template` (and AVX-512F `pow_pretransform`) once before parallel dispatch.
#[derive(Clone, Copy)]
pub struct PowTemplate {
    template: [u64; STATE_LANES],
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    pre: [u64; STATE_LANES],
    at: usize,
    sh: u32,
}

impl PowTemplate {
    pub fn new(state: &[u64; STATE_LANES], rest: &[u8]) -> Self {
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
        let pre = if sh == 0 && at < 16 {
            x86::pow_pretransform(&template)
        } else {
            [0u64; STATE_LANES]
        };
        Self {
            template,
            #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
            pre,
            at,
            sh,
        }
    }

    /// Visit every nonce `v` in `nonces` whose digest has lane 2 zero under `mask`, in increasing `v` order.
    /// Stops early if `f >= stop.load(Relaxed)` (checked every 8 batches) or if `on_hit` returns `true`.
    /// Returns the number of nonces evaluated.
    pub fn for_each_until(
        &self,
        nonces: Range<u64>,
        mask: u64,
        stop: &core::sync::atomic::AtomicU64,
        mut on_hit: impl FnMut(u64, [u8; OUT_LEN]) -> bool,
    ) -> u64 {
        let (template, at, sh) = (&self.template, self.at, self.sh);
        let mut tested = 0u64;
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        {
            if sh == 0 && at < 16 {
                // Check cancellation at the same eight-group boundaries as the
                // other paths. A scan ends as soon as a group contains a hit.
                let mut f = nonces.start;
                while f < nonces.end && f < stop.load(core::sync::atomic::Ordering::Relaxed) {
                    let end = nonces.end.min(f.saturating_add(64));
                    while f < end {
                        let groups = (end - f).div_ceil(8) as u32;
                        // SAFETY: pre has 25 words, at is below 16, and groups is in 1..=8.
                        let scan = unsafe { x86::rf_keccak_aligned_pow_scan(self.pre.as_ptr(), at, f, mask, groups) };
                        let last = f + 8 * u64::from((scan >> 8) - 1);
                        let n = (end - last).min(8);
                        tested += (last - f) + n;
                        f = last + n;
                        let mut hit = scan as u8;
                        while hit != 0 {
                            let l = u64::from(hit.trailing_zeros());
                            hit &= hit - 1;
                            if l < n {
                                let v = last + l;
                                let mut st = *template;
                                st[at] ^= v;
                                crate::keccak_f(&mut st);
                                if on_hit(v, crate::digest_of(&st)) {
                                    return tested;
                                }
                            }
                        }
                    }
                }
                return tested;
            }
            let mut f = nonces.start;
            let mut iter = 0u32;
            while f < nonces.end {
                if (iter & 7) == 0 && f >= stop.load(core::sync::atomic::Ordering::Relaxed) {
                    break;
                }
                iter = iter.wrapping_add(1);
                let vs: [u64; 8] = core::array::from_fn(|l| f.wrapping_add(l as u64));
                let mut st: [Backend; STATE_LANES] = core::array::from_fn(|i| Backend::splat(template[i]));
                st[at] = st[at].xor(Backend::load(&vs.map(|v| v << sh)));
                if sh > 0 {
                    st[at + 1] = st[at + 1].xor(Backend::load(&vs.map(|v| v >> (64 - sh))));
                }
                let mut hit = unsafe {
                    x86::rf_keccak_permute8(st.as_mut_ptr().cast(), 2, core::ptr::null(), 0, mask)
                };
                let n = (nonces.end - f).min(8);
                tested += n;
                if hit != 0 {
                    while hit != 0 {
                        let l = hit.trailing_zeros() as usize;
                        hit &= hit - 1;
                        if (l as u64) < n {
                            let v = f + l as u64;
                            let mut sc = *template;
                            sc[at] ^= v << sh;
                            if sh > 0 {
                                sc[at + 1] ^= v >> (64 - sh);
                            }
                            crate::keccak_f(&mut sc);
                            if on_hit(v, crate::digest_of(&sc)) {
                                return tested;
                            }
                        }
                    }
                }
                f = f.saturating_add(8);
            }
            return tested;
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
        {
            let base: [Backend; STATE_LANES] = core::array::from_fn(|i| Backend::splat(template[i]));
            let mut f = nonces.start;
            let mut iter = 0u32;
            while f < nonces.end {
                if (iter & 7) == 0 && f >= stop.load(core::sync::atomic::Ordering::Relaxed) {
                    break;
                }
                iter = iter.wrapping_add(1);
                let vs: [u64; LANES] = core::array::from_fn(|l| f.wrapping_add(l as u64));
                let mut st = base;
                st[at] = st[at].xor(Backend::load(&vs.map(|v| v << sh)));
                if sh > 0 {
                    st[at + 1] = st[at + 1].xor(Backend::load(&vs.map(|v| v >> (64 - sh))));
                }
                let lane2 = permute_lane2(&mut st);
                let mut pow = [0u64; LANES];
                lane2.store(&mut pow);
                let n = (nonces.end - f).min(LANES as u64);
                tested += n;
                for l in 0..n as usize {
                    if pow[l] & mask == 0 {
                        let v = f + l as u64;
                        let mut sc = *template;
                        sc[at] ^= v << sh;
                        if sh > 0 {
                            sc[at + 1] ^= v >> (64 - sh);
                        }
                        crate::keccak_f(&mut sc);
                        if on_hit(v, crate::digest_of(&sc)) {
                            return tested;
                        }
                    }
                }
                f = f.saturating_add(LANES as u64);
            }
            tested
        }
    }
}

/// lvm6 (`grind-once`): the least nonce `v` of `nonces` whose digest of `rest ‖ LE64(v)`, continued from `state`
/// (which has absorbed whole blocks), has its lane 2 zero under `mask`, with that digest; for `rest.len() + 8 < RATE`
/// (one final block, built in the lanes as [`hash_nonces_from_state`] builds it), [`LANES`] nonces at a time. The
/// same digests as [`hash_nonces_from_state`], so the same least nonce as a scan of its output.
pub fn first_pow_nonce(state: &[u64; STATE_LANES], rest: &[u8], nonces: Range<u64>, mask: u64) -> Option<(u64, [u8; OUT_LEN])> {
    let tpl = PowTemplate::new(state, rest);
    let stop = core::sync::atomic::AtomicU64::new(u64::MAX);
    let mut found = None;
    tpl.for_each_until(nonces, mask, &stop, |v, d| {
        found = Some((v, d));
        true
    });
    found
}

/// Visit every nonce `v` in `nonces` whose digest of `rest ‖ LE64(v)`, continued from `state`, has its lane 2
/// zero under `mask`, calling `on_hit(v, digest)` in increasing `v` order. Stops early if `on_hit` returns `true`.
pub fn for_each_pow_nonce(
    state: &[u64; STATE_LANES],
    rest: &[u8],
    nonces: Range<u64>,
    mask: u64,
    on_hit: impl FnMut(u64, [u8; OUT_LEN]) -> bool,
) {
    let tpl = PowTemplate::new(state, rest);
    let stop = core::sync::atomic::AtomicU64::new(u64::MAX);
    tpl.for_each_until(nonces, mask, &stop, on_hit);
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
        if state[RATE_LANES..].iter().fold(0u64, |a, &b| a | b) == 0 {
            unsafe {
                x86::rf_keccak_permute8_zero_cap(st.as_mut_ptr().cast(), 1, extra.as_ptr().cast(), blocks, 0);
            }
        } else {
            unsafe {
                x86::rf_keccak_permute8(st.as_mut_ptr().cast(), 1, extra.as_ptr().cast(), blocks, 0);
            }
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

/// Const-specialized [`hash_many_keyed`] for a fixed message length `LEN` (a multiple of 8).
#[inline(always)]
pub fn hash_many_keyed_const<const LEN: usize>(
    key: &[u8; 32],
    data: &[u8],
    stride: usize,
    off: usize,
    out: &mut [[u8; OUT_LEN]],
) {
    hash_many_keyed(key, data, stride, off, LEN, out);
}

/// lvm6 (H4): `out[i]` = Keccak-256 of `key ‖ data[i·stride + off ..][..len]`, [`LANES`] inputs at a time, read in
/// place (no staging copy of the inputs): a 32-byte key (FORMAT6's oracle `O(q) = Keccak-256(k ‖ q)`) and `len` a
/// multiple of 8. Byte-identical to hashing each full image `key ‖ q`.
pub fn hash_many_keyed(key: &[u8; 32], data: &[u8], stride: usize, off: usize, len: usize, out: &mut [[u8; OUT_LEN]]) {
    assert!(len % 8 == 0, "whole words");
    let n = out.len();
    if n > 0 {
        assert!((n - 1) * stride + off + len <= data.len(), "every input in range");
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    match len {
        64 => return x86::hash_many_keyed_1block::<64, 8>(key, data, stride, off, out),
        224 => return x86::hash_many_keyed_multi::<224, 28, 1, 15, 34>(key, data, stride, off, out),
        144 => return x86::hash_many_keyed_multi::<144, 18, 1, 5, 34>(key, data, stride, off, out),
        208 => return x86::hash_many_keyed_multi::<208, 26, 1, 13, 34>(key, data, stride, off, out),
        256 => return x86::hash_many_keyed_multi::<256, 32, 2, 2, 51>(key, data, stride, off, out),
        344 => return x86::hash_many_keyed_multi::<344, 43, 2, 13, 51>(key, data, stride, off, out),
        352 => return x86::hash_many_keyed_multi::<352, 44, 2, 14, 51>(key, data, stride, off, out),
        368 => return x86::hash_many_keyed_multi::<368, 46, 2, 16, 51>(key, data, stride, off, out),
        400 => return x86::hash_many_keyed_multi::<400, 50, 3, 3, 68>(key, data, stride, off, out),
        512 => return x86::hash_many_keyed_multi::<512, 64, 4, 0, 85>(key, data, stride, off, out),
        _ => {}
    }
    let key_words: [u64; 4] = core::array::from_fn(|w| u64::from_le_bytes(key[8 * w..][..8].try_into().unwrap()));
    let groups = n / LANES;
    for (g, digests) in out[..groups * LANES].as_flattened_mut().as_chunks_mut::<{ LANES * OUT_LEN }>().0.iter_mut().enumerate() {
        let bases: [usize; LANES] = core::array::from_fn(|l| (g * LANES + l) * stride + off);
        hash_group_keyed(&key_words, data, &bases, len, digests);
    }
    if groups * LANES < n {
        let mut image = Vec::with_capacity(32 + len);
        for i in groups * LANES..n {
            image.clear();
            image.extend_from_slice(key);
            image.extend_from_slice(&data[i * stride + off..][..len]);
            out[i] = hash_from_state(&image, &[0; STATE_LANES]);
        }
    }
}

/// Zero-copy keyed 64-byte Merkle pair hashing with 29-byte `trimDigest` masking (clearing bytes 24..27 of each
/// 32-byte child directly in registers, no staging copy). `prev` holds `2 * out.len()` 32-byte digests.
/// L8: word 3's trim mask: the low 24 bits (29-byte labels) or, with `LVM6_B_LABEL228`, the low 28 (228-bit labels).
pub(crate) const fn super_trim_mask() -> u64 {
    if crate::TRIM_LABEL228 { !0x0FFF_FFFFu64 } else { !0x00FF_FFFFu64 }
}

pub fn hash_pairs_keyed_trimmed(key: &[u8; 32], prev: &[[u8; OUT_LEN]], out: &mut [[u8; OUT_LEN]]) {
    let n = out.len();
    assert_eq!(prev.len(), 2 * n, "two children per parent");
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        x86::hash_pairs_keyed_trimmed(key, prev, out);
        return;
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        const TRIM_MASK: u64 = super_trim_mask();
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
            if crate::TRIM_LABEL228 {
                image[32 + 27] &= !15;
                image[64 + 27] &= !15;
            }
            out[i] = hash_from_state(&image, &[0; STATE_LANES]);
        }
    }
}

/// Hash `out.len()` 32-word distinct Shape-B L0 rows plus SoA fixed sponge columns `(f0, f1, f2)` directly as
/// 46-word (368 B) keyed leaves without materializing expanded 48-word rows (4 zero lanes + 10 duplicate lanes skipped).
pub fn hash_distinct32_368(
    key: &[u8; 32],
    src: &[u64],
    f0: &[u64],
    f1: &[u64],
    f2: &[u64],
    out: &mut [[u8; OUT_LEN]],
) {
    let n = out.len();
    assert_eq!(src.len(), n * 32, "32 words per distinct row");
    assert_eq!(f0.len(), n);
    assert_eq!(f1.len(), n);
    assert_eq!(f2.len(), n);
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        x86::hash_distinct32_368(key, src, f0, f1, f2, out);
        return;
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        let mut tile = [[0u64; 46]; 64];
        let mut base = 0;
        while base < n {
            let chunk = (n - base).min(64);
            for i in 0..chunk {
                let s = &src[(base + i) * 32..][..32];
                let d = &mut tile[i];
                d[0..4].fill(0);
                d[4..19].copy_from_slice(&s[..15]);
                d[19] = f2[base + i];
                d[20..23].copy_from_slice(&s[15..18]);
                d[23..26].fill(f1[base + i]);
                d[26..31].copy_from_slice(&s[18..23]);
                d[31..34].fill(f0[base + i]);
                d[34..39].copy_from_slice(&s[23..28]);
                d[39..42].fill(f0[base + i]);
                d[42..46].copy_from_slice(&s[28..32]);
            }
            // SAFETY: `tile[..chunk]` is `chunk * 368` initialized little-endian bytes.
            let bytes = unsafe { core::slice::from_raw_parts(tile.as_ptr().cast::<u8>(), chunk * 368) };
            hash_many_keyed(key, bytes, 368, 0, 368, &mut out[base..base + chunk]);
            base += chunk;
        }
    }
}

/// The digests of [`LANES`] keyed inputs, input `l`'s message at `data[bases[l]..][..len]`: input word `w` is key
/// word `w` for `w < 4`, else message word `w − 4`.
#[inline(always)]
fn hash_group_keyed(key: &[u64; 4], data: &[u8], bases: &[usize; LANES], len: usize, out: &mut [u8; LANES * OUT_LEN]) {
    let total = 4 + len / 8;
    let blocks = total / RATE_LANES;
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    if blocks >= 1 && blocks <= 4 {
        let mut st: [Backend; STATE_LANES] = core::array::from_fn(|_| Backend::splat(0));
        for w in 0..4 {
            st[w] = Backend::splat(key[w]);
        }
        x86::absorb_keyed_slice(&mut st[4..RATE_LANES], data, bases, RATE_LANES - 4);
        let mut extra = [[Backend::splat(0); RATE_LANES]; 4];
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
            x86::rf_keccak_permute8_zero_cap(st.as_mut_ptr().cast(), 1, extra.as_ptr().cast(), blocks, 0);
        }
        digests(&st, out);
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

#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
pub use x86::{permute8_tree_items, permute8_tree_nodes};

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod x86 {
    use super::Lane;
    #[cfg(target_feature = "avx512f")]
    use crate::{END_BIT, OUT_LEN, PAD_FIRST, RATE_LANES, STATE_LANES, hash_from_state};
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
    #[inline(always)]
    pub(super) fn siblings(a: Avx512, b: Avx512) -> (Avx512, Avx512) {
        // SAFETY: only compiled on the AVX-512F tiers. Each selector indexes
        // the concatenation of the two packets, with low lanes first.
        unsafe {
            let even = _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14);
            let odd = _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15);
            (
                Avx512(_mm512_permutex2var_epi64(a.0, even, b.0)),
                Avx512(_mm512_permutex2var_epi64(a.0, odd, b.0)),
            )
        }
    }

    /// Fill `buf[8..50]` for one 8-row Shape-B distinct32 packet directly from `src` (8x32 words) and SoA `(f0, f1, f2)`.
    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    pub(super) unsafe fn fill_distinct32_packet(
        buf: &mut [Avx512; 51],
        ptr: *const u64,
        p0: *const u64,
        p1: *const u64,
        p2: *const u64,
    ) {
        // SAFETY: caller ensures `ptr` has 8*32 readable u64s and `p0/p1/p2` each have 8 readable u64s.
        unsafe {
            let v_first = Avx512(_mm512_loadu_si512(p0.cast()));
            let v_mid = Avx512(_mm512_loadu_si512(p1.cast()));
            let v_last = Avx512(_mm512_loadu_si512(p2.cast()));
            let r0: [__m512i; 8] = core::array::from_fn(|l| _mm512_loadu_si512(ptr.add(l * 32).cast()));
            let c0 = transpose8(r0);
            for i in 0..8 {
                buf[8 + i] = Avx512(c0[i]);
            }
            let r1: [__m512i; 8] = core::array::from_fn(|l| _mm512_loadu_si512(ptr.add(l * 32 + 8).cast()));
            let c1 = transpose8(r1);
            for i in 0..7 {
                buf[16 + i] = Avx512(c1[i]);
            }
            buf[23] = v_last;
            buf[24] = Avx512(c1[7]);
            let r2: [__m512i; 8] = core::array::from_fn(|l| _mm512_loadu_si512(ptr.add(l * 32 + 16).cast()));
            let c2 = transpose8(r2);
            buf[25] = Avx512(c2[0]);
            buf[26] = Avx512(c2[1]);
            buf[27] = v_mid;
            buf[28] = v_mid;
            buf[29] = v_mid;
            for i in 0..5 {
                buf[30 + i] = Avx512(c2[2 + i]);
            }
            buf[35] = v_first;
            buf[36] = v_first;
            buf[37] = v_first;
            buf[38] = Avx512(c2[7]);
            let r3: [__m512i; 8] = core::array::from_fn(|l| _mm512_loadu_si512(ptr.add(l * 32 + 24).cast()));
            let c3 = transpose8(r3);
            for i in 0..4 {
                buf[39 + i] = Avx512(c3[i]);
            }
            buf[43] = v_first;
            buf[44] = v_first;
            buf[45] = v_first;
            for i in 0..4 {
                buf[46 + i] = Avx512(c3[4 + i]);
            }
        }
    }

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
        pub(super) fn rf_keccak_permute8_zero_cap(
            st: *mut u64,
            mode: u32,
            extra_blocks: *const u64,
            n_extra: usize,
            mask: u64,
        ) -> u32;
        // Return the number of groups scanned in bits 8 and above and the
        // hit mask of the final group in bits 0..7.
        pub(super) fn rf_keccak_aligned_pow_scan(
            template_pre: *const u64,
            at: usize,
            nonce_lo: u64,
            mask: u64,
            groups: u32,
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

    /// The generic `digests` on eight inputs: 12-instruction 4×8 transpose of the four digest lanes.
    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    pub(super) fn digests(st: &[Avx512; STATE_LANES], out: &mut [u8; 8 * OUT_LEN]) {
        digests_head(&st[..4], out);
    }

    /// 12-instruction 4×8 transpose of four digest lanes into eight consecutive 32-byte digests.
    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    fn digests_head(st: &[Avx512], out: &mut [u8; 8 * OUT_LEN]) {
        // SAFETY: the module's cfg enables avx512f, `st.len() >= 4`, and `out` is 256 writable bytes.
        unsafe {
            let (r0, r1, r2, r3) = (st[0].0, st[1].0, st[2].0, st[3].0);
            let a0 = _mm512_unpacklo_epi64(r0, r1);
            let a1 = _mm512_unpackhi_epi64(r0, r1);
            let a2 = _mm512_unpacklo_epi64(r2, r3);
            let a3 = _mm512_unpackhi_epi64(r2, r3);
            let t0 = _mm512_shuffle_i64x2::<0x44>(a0, a2);
            let t1 = _mm512_shuffle_i64x2::<0xEE>(a0, a2);
            let t2 = _mm512_shuffle_i64x2::<0x44>(a1, a3);
            let t3 = _mm512_shuffle_i64x2::<0xEE>(a1, a3);
            let ptr = out.as_mut_ptr();
            _mm512_storeu_si512(ptr.cast(), _mm512_shuffle_i64x2::<0x88>(t0, t2));
            _mm512_storeu_si512(ptr.add(64).cast(), _mm512_shuffle_i64x2::<0xDD>(t0, t2));
            _mm512_storeu_si512(ptr.add(128).cast(), _mm512_shuffle_i64x2::<0x88>(t1, t3));
            _mm512_storeu_si512(ptr.add(192).cast(), _mm512_shuffle_i64x2::<0xDD>(t1, t3));
        }
    }

    /// Transposed load of words `4..32` across 8 rows of 32 words (skipping the 4 dead leading zero pad words).
    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    pub(super) unsafe fn absorb_keyed_aligned28(
        dst: &mut [Avx512; 28],
        data: *const u8,
        bases: &[usize; 8],
    ) {
        // SAFETY: caller guarantees every `bases[l] + 256 <= data.len()` and AVX-512F is enabled.
        unsafe {
            let r0 = _mm256_loadu_si256(data.add(bases[0] + 32).cast());
            let r1 = _mm256_loadu_si256(data.add(bases[1] + 32).cast());
            let r2 = _mm256_loadu_si256(data.add(bases[2] + 32).cast());
            let r3 = _mm256_loadu_si256(data.add(bases[3] + 32).cast());
            let r4 = _mm256_loadu_si256(data.add(bases[4] + 32).cast());
            let r5 = _mm256_loadu_si256(data.add(bases[5] + 32).cast());
            let r6 = _mm256_loadu_si256(data.add(bases[6] + 32).cast());
            let r7 = _mm256_loadu_si256(data.add(bases[7] + 32).cast());
            let lo01 = _mm256_unpacklo_epi64(r0, r1);
            let hi01 = _mm256_unpackhi_epi64(r0, r1);
            let lo23 = _mm256_unpacklo_epi64(r2, r3);
            let hi23 = _mm256_unpackhi_epi64(r2, r3);
            let lo45 = _mm256_unpacklo_epi64(r4, r5);
            let hi45 = _mm256_unpackhi_epi64(r4, r5);
            let lo67 = _mm256_unpacklo_epi64(r6, r7);
            let hi67 = _mm256_unpackhi_epi64(r6, r7);
            let a0123 = _mm512_inserti64x4::<1>(_mm512_castsi256_si512(lo01), lo23);
            let a4567 = _mm512_inserti64x4::<1>(_mm512_castsi256_si512(lo45), lo67);
            let b0123 = _mm512_inserti64x4::<1>(_mm512_castsi256_si512(hi01), hi23);
            let b4567 = _mm512_inserti64x4::<1>(_mm512_castsi256_si512(hi45), hi67);
            dst[0] = Avx512(_mm512_shuffle_i64x2::<0x88>(a0123, a4567));
            dst[1] = Avx512(_mm512_shuffle_i64x2::<0x88>(b0123, b4567));
            dst[2] = Avx512(_mm512_shuffle_i64x2::<0xDD>(a0123, a4567));
            dst[3] = Avx512(_mm512_shuffle_i64x2::<0xDD>(b0123, b4567));
            absorb_keyed_const::<24>(&mut dst[4..28], data, bases, 64);
        }
    }

    /// Const-count transposed load of `COUNT` 64-bit words across 8 keyed inputs, avoiding `transpose8` on 1- and
    /// 2-word tails and using unmasked full loads for 8-word chunks.
    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    pub(super) unsafe fn absorb_keyed_const<const COUNT: usize>(
        dst: &mut [Avx512],
        data: *const u8,
        bases: &[usize; 8],
        byte_off: usize,
    ) {
        debug_assert!(COUNT <= dst.len());
        let mut done = 0usize;
        while COUNT - done >= 8 {
            let off = byte_off + 8 * done;
            // SAFETY: caller guarantees every `bases[l] + byte_off + 8 * COUNT <= data.len()`.
            let rows: [__m512i; 8] = core::array::from_fn(|l| unsafe {
                _mm512_loadu_si512(data.add(bases[l] + off).cast())
            });
            for (lane, col) in dst[done..done + 8].iter_mut().zip(transpose8(rows)) {
                *lane = Avx512(col);
            }
            done += 8;
        }
        let rem = COUNT - done;
        let off = byte_off + 8 * done;
        match rem {
            0 => {}
            1 => {
                // SAFETY: caller guarantees bounds; x86_64 is little-endian.
                let w: [u64; 8] = core::array::from_fn(|l| unsafe {
                    data.add(bases[l] + off).cast::<u64>().read_unaligned()
                });
                dst[done] = Avx512(unsafe { _mm512_loadu_si512(w.as_ptr().cast()) });
            }
            2 => {
                // SAFETY: caller guarantees bounds; AVX-512F is enabled at compile time.
                unsafe {
                    let p0 = _mm_loadu_si128(data.add(bases[0] + off).cast());
                    let p1 = _mm_loadu_si128(data.add(bases[1] + off).cast());
                    let p2 = _mm_loadu_si128(data.add(bases[2] + off).cast());
                    let p3 = _mm_loadu_si128(data.add(bases[3] + off).cast());
                    let p4 = _mm_loadu_si128(data.add(bases[4] + off).cast());
                    let p5 = _mm_loadu_si128(data.add(bases[5] + off).cast());
                    let p6 = _mm_loadu_si128(data.add(bases[6] + off).cast());
                    let p7 = _mm_loadu_si128(data.add(bases[7] + off).cast());
                    let lo01 = _mm_unpacklo_epi64(p0, p1);
                    let hi01 = _mm_unpackhi_epi64(p0, p1);
                    let lo23 = _mm_unpacklo_epi64(p2, p3);
                    let hi23 = _mm_unpackhi_epi64(p2, p3);
                    let lo45 = _mm_unpacklo_epi64(p4, p5);
                    let hi45 = _mm_unpackhi_epi64(p4, p5);
                    let lo67 = _mm_unpacklo_epi64(p6, p7);
                    let hi67 = _mm_unpackhi_epi64(p6, p7);
                    let v0 = _mm512_inserti32x4::<3>(
                        _mm512_inserti32x4::<2>(
                            _mm512_inserti32x4::<1>(_mm512_castsi128_si512(lo01), lo23),
                            lo45,
                        ),
                        lo67,
                    );
                    let v1 = _mm512_inserti32x4::<3>(
                        _mm512_inserti32x4::<2>(
                            _mm512_inserti32x4::<1>(_mm512_castsi128_si512(hi01), hi23),
                            hi45,
                        ),
                        hi67,
                    );
                    dst[done] = Avx512(v0);
                    dst[done + 1] = Avx512(v1);
                }
            }
            _ => {
                let mask = ((1u32 << rem) - 1) as __mmask8;
                // SAFETY: caller guarantees bounds and the mask reads only `rem` words.
                let rows: [__m512i; 8] = core::array::from_fn(|l| unsafe {
                    _mm512_maskz_loadu_epi64(mask, data.add(bases[l] + off).cast())
                });
                let cols = transpose8(rows);
                for i in 0..rem {
                    dst[done + i] = Avx512(cols[i]);
                }
            }
        }
    }

    /// Const-specialized single-block keyed hashing (`4 + MSG_WORDS < RATE_LANES`).
    #[cfg(target_feature = "avx512f")]
    pub(super) fn hash_many_keyed_1block<const LEN: usize, const MSG_WORDS: usize>(
        key: &[u8; 32],
        data: &[u8],
        stride: usize,
        off: usize,
        out: &mut [[u8; OUT_LEN]],
    ) {
        debug_assert_eq!(LEN, 8 * MSG_WORDS);
        debug_assert!(4 + MSG_WORDS < RATE_LANES);
        let n = out.len();
        let groups = n / 8;
        let key_v: [Avx512; 4] = core::array::from_fn(|w| {
            Avx512::splat(u64::from_le_bytes(key[8 * w..][..8].try_into().unwrap()))
        });
        let zero = Avx512::splat(0);
        let pad_first = Avx512::splat(u64::from(PAD_FIRST));
        let end_bit = Avx512::splat(END_BIT);
        let pad_both = Avx512::splat(u64::from(PAD_FIRST) | END_BIT);
        let data_ptr = data.as_ptr();
        let mut st = [zero; RATE_LANES];
        if 4 + MSG_WORDS == RATE_LANES - 1 {
            st[RATE_LANES - 1] = pad_both;
        } else {
            st[4 + MSG_WORDS] = pad_first;
            st[RATE_LANES - 1] = end_bit;
        }
        let mut bases: [usize; 8] = core::array::from_fn(|l| l * stride + off);
        let step8 = 8 * stride;
        for digests_out in out[..groups * 8]
            .as_flattened_mut()
            .as_chunks_mut::<{ 8 * OUT_LEN }>()
            .0
            .iter_mut()
        {
            st[..4].copy_from_slice(&key_v);
            // SAFETY: caller asserted `(n - 1) * stride + off + LEN <= data.len()`.
            unsafe {
                if LEN == 64 && stride == 64 && off == 0 {
                    let p = data_ptr.add(bases[0]);
                    let rows: [__m512i; 8] = core::array::from_fn(|l| _mm512_loadu_si512(p.add(64 * l).cast()));
                    for (lane, col) in st[4..12].iter_mut().zip(transpose8(rows)) {
                        *lane = Avx512(col);
                    }
                } else {
                    absorb_keyed_const::<MSG_WORDS>(&mut st[4..4 + MSG_WORDS], data_ptr, &bases, 0);
                }
            }
            // SAFETY: `st` has 17 readable lanes and mode 1 writes only the first 5 lanes back;
            // `MSG_WORDS >= 1` so `st[4]` is overwritten above and `st[5..]` stays untouched.
            unsafe {
                rf_keccak_permute8_zero_cap(st.as_mut_ptr().cast(), 1, core::ptr::null(), 0, 0);
            }
            digests_head(&st[..4], digests_out);
            for b in &mut bases {
                *b += step8;
            }
        }
        if groups * 8 < n {
            let mut image = Vec::with_capacity(32 + LEN);
            for i in groups * 8..n {
                image.clear();
                image.extend_from_slice(key);
                image.extend_from_slice(&data[i * stride + off..][..LEN]);
                out[i] = hash_from_state(&image, &[0; STATE_LANES]);
            }
        }
    }

    /// Const-specialized multi-block keyed hashing (`EXTRA_BLOCKS >= 1`).
    /// Transposes all `MSG_WORDS` message words contiguously in 8-word chunks into a single flat
    /// `[Avx512; BUF_LANES]` buffer (`buf[0..17]` = initial block, `buf[17..]` = `EXTRA_BLOCKS` rate blocks),
    /// avoiding masked/scalar boundary splits at rate edges (`13`, `30`, `47`).
    #[cfg(target_feature = "avx512f")]
    pub(super) fn hash_many_keyed_multi<
        const LEN: usize,
        const MSG_WORDS: usize,
        const EXTRA_BLOCKS: usize,
        const TAIL_WORDS: usize,
        const BUF_LANES: usize,
    >(
        key: &[u8; 32],
        data: &[u8],
        stride: usize,
        off: usize,
        out: &mut [[u8; OUT_LEN]],
    ) {
        const {
            assert!(EXTRA_BLOCKS >= 1 && TAIL_WORDS < RATE_LANES);
            assert!(LEN == 8 * MSG_WORDS);
            assert!(4 + MSG_WORDS == EXTRA_BLOCKS * RATE_LANES + TAIL_WORDS);
            assert!(BUF_LANES == (1 + EXTRA_BLOCKS) * RATE_LANES);
        }
        let n = out.len();
        let groups = n / 8;
        let key_v: [Avx512; 4] = core::array::from_fn(|w| {
            Avx512::splat(u64::from_le_bytes(key[8 * w..][..8].try_into().unwrap()))
        });
        let zero = Avx512::splat(0);
        let pad_first = Avx512::splat(u64::from(PAD_FIRST));
        let end_bit = Avx512::splat(END_BIT);
        let pad_both = Avx512::splat(u64::from(PAD_FIRST) | END_BIT);
        let data_ptr = data.as_ptr();
        let mut buf = [zero; BUF_LANES];
        let last_start = EXTRA_BLOCKS * RATE_LANES;
        if TAIL_WORDS == RATE_LANES - 1 {
            buf[BUF_LANES - 1] = pad_both;
        } else {
            buf[last_start + TAIL_WORDS] = pad_first;
            buf[BUF_LANES - 1] = end_bit;
        }
        let mut bases: [usize; 8] = core::array::from_fn(|l| l * stride + off);
        let step8 = 8 * stride;
        let aligned_368 = LEN == 368 && off >= 16;
        for digests_out in out[..groups * 8]
            .as_flattened_mut()
            .as_chunks_mut::<{ 8 * OUT_LEN }>()
            .0
            .iter_mut()
        {
            buf[..4].copy_from_slice(&key_v);
            // SAFETY: caller asserted `(n - 1) * stride + off + LEN <= data.len()`.
            unsafe {
                if aligned_368 {
                    // P17S L0 rows have `stride = 384` (64B-aligned) and `off = 16`: read 6 full aligned 64B cache lines
                    // starting at `bases[l] - 16` (zero cache-line splits, zero masked loads) and discard the 2 pad words.
                    let rows0: [__m512i; 8] = core::array::from_fn(|l| {
                        _mm512_loadu_si512(data_ptr.add(bases[l] - 16).cast())
                    });
                    let cols0 = transpose8(rows0);
                    for i in 0..6 {
                        buf[4 + i] = Avx512(cols0[2 + i]);
                    }
                    absorb_keyed_const::<40>(&mut buf[10..50], data_ptr, &bases, 48);
                } else {
                    absorb_keyed_const::<MSG_WORDS>(&mut buf[4..4 + MSG_WORDS], data_ptr, &bases, 0);
                }
                rf_keccak_permute8_zero_cap(
                    buf.as_mut_ptr().cast(),
                    1,
                    buf.as_ptr().add(RATE_LANES).cast(),
                    EXTRA_BLOCKS,
                    0,
                );
            }
            digests_head(&buf[..4], digests_out);
            for b in &mut bases {
                *b += step8;
            }
        }
        if groups * 8 < n {
            let mut image = Vec::with_capacity(32 + LEN);
            for i in groups * 8..n {
                image.clear();
                image.extend_from_slice(key);
                image.extend_from_slice(&data[i * stride + off..][..LEN]);
                out[i] = hash_from_state(&image, &[0; STATE_LANES]);
            }
        }
    }

    /// Direct 32-column Shape-B L0 leaf hashing on AVX-512: transposes 32 dynamic words (4 clean 8x8 transposes),
    /// loads SoA fixed sponge vectors directly (zero transpose), skips 4 zero lanes + 10 duplicate lanes, and invokes
    /// `rf_keccak_permute8_zero_cap(mode = 1, extra = 2)`.
    #[cfg(target_feature = "avx512f")]
    pub(super) fn hash_distinct32_368(
        key: &[u8; 32],
        src: &[u64],
        f0: &[u64],
        f1: &[u64],
        f2: &[u64],
        out: &mut [[u8; OUT_LEN]],
    ) {
        let n = out.len();
        assert_eq!(src.len(), n * 32, "32 words per distinct row");
        assert_eq!(f0.len(), n);
        assert_eq!(f1.len(), n);
        assert_eq!(f2.len(), n);
        let groups = n / 8;
        let key_v: [Avx512; 4] = core::array::from_fn(|w| {
            Avx512::splat(u64::from_le_bytes(key[8 * w..][..8].try_into().unwrap()))
        });
        let zero = Avx512::splat(0);
        let pad_both = Avx512::splat(u64::from(PAD_FIRST) | END_BIT);
        let mut buf = [zero; 51];
        // Lanes 4..8 are the 4 omitted zero words; mode 1 overwrites lanes 0..5 so lanes 5..8 and 50 stay fixed.
        buf[50] = pad_both;
        let ptr = src.as_ptr();
        let p0 = f0.as_ptr();
        let p1 = f1.as_ptr();
        let p2 = f2.as_ptr();
        for (g, digests_out) in out[..groups * 8]
            .as_flattened_mut()
            .as_chunks_mut::<{ 8 * OUT_LEN }>()
            .0
            .iter_mut()
            .enumerate()
        {
            let base = g * 8 * 32;
            let row0 = g * 8;
            buf[..4].copy_from_slice(&key_v);
            buf[4] = zero;
            // SAFETY: `g * 8 + 8 <= n`, so `base + 8 * 32 <= src.len()` and `row0 + 8 <= f{0,1,2}.len()`.
            unsafe {
                let v_first = Avx512(_mm512_loadu_si512(p0.add(row0).cast()));
                let v_mid = Avx512(_mm512_loadu_si512(p1.add(row0).cast()));
                let v_last = Avx512(_mm512_loadu_si512(p2.add(row0).cast()));
                // Chunk 0: s[0..8] -> buf[8..16]
                let r0: [__m512i; 8] = core::array::from_fn(|l| _mm512_loadu_si512(ptr.add(base + l * 32).cast()));
                let c0 = transpose8(r0);
                for i in 0..8 {
                    buf[8 + i] = Avx512(c0[i]);
                }
                // Chunk 1: s[8..15] -> buf[16..23], v_last -> buf[23], s[15] -> buf[24]
                let r1: [__m512i; 8] = core::array::from_fn(|l| _mm512_loadu_si512(ptr.add(base + l * 32 + 8).cast()));
                let c1 = transpose8(r1);
                for i in 0..7 {
                    buf[16 + i] = Avx512(c1[i]);
                }
                buf[23] = v_last;
                buf[24] = Avx512(c1[7]);
                // Chunk 2: s[16..18] -> buf[25..27], v_mid -> buf[27..30], s[18..23] -> buf[30..35],
                //          v_first -> buf[35..38], s[23] -> buf[38]
                let r2: [__m512i; 8] = core::array::from_fn(|l| _mm512_loadu_si512(ptr.add(base + l * 32 + 16).cast()));
                let c2 = transpose8(r2);
                buf[25] = Avx512(c2[0]);
                buf[26] = Avx512(c2[1]);
                buf[27] = v_mid;
                buf[28] = v_mid;
                buf[29] = v_mid;
                for i in 0..5 {
                    buf[30 + i] = Avx512(c2[2 + i]);
                }
                buf[35] = v_first;
                buf[36] = v_first;
                buf[37] = v_first;
                buf[38] = Avx512(c2[7]);
                // Chunk 3: s[24..28] -> buf[39..43], v_first -> buf[43..46], s[28..32] -> buf[46..50]
                let r3: [__m512i; 8] = core::array::from_fn(|l| _mm512_loadu_si512(ptr.add(base + l * 32 + 24).cast()));
                let c3 = transpose8(r3);
                for i in 0..4 {
                    buf[39 + i] = Avx512(c3[i]);
                }
                buf[43] = v_first;
                buf[44] = v_first;
                buf[45] = v_first;
                for i in 0..4 {
                    buf[46 + i] = Avx512(c3[4 + i]);
                }
                rf_keccak_permute8_zero_cap(
                    buf.as_mut_ptr().cast(),
                    1,
                    buf.as_ptr().add(RATE_LANES).cast(),
                    2,
                    0,
                );
            }
            digests_head(&buf[..4], digests_out);
        }
        if groups * 8 < n {
            let mut image = [0u8; 32 + 368];
            image[..32].copy_from_slice(key);
            for i in groups * 8..n {
                let s = &src[i * 32..][..32];
                let mut d = [0u64; 46];
                d[4..19].copy_from_slice(&s[..15]);
                d[19] = f2[i];
                d[20..23].copy_from_slice(&s[15..18]);
                d[23..26].fill(f1[i]);
                d[26..31].copy_from_slice(&s[18..23]);
                d[31..34].fill(f0[i]);
                d[34..39].copy_from_slice(&s[23..28]);
                d[39..42].fill(f0[i]);
                d[42..46].copy_from_slice(&s[28..32]);
                for (w, &x) in d.iter().enumerate() {
                    image[32 + 8 * w..][..8].copy_from_slice(&x.to_le_bytes());
                }
                out[i] = hash_from_state(&image, &[0; STATE_LANES]);
            }
        }
    }

    /// AVX-512 zero-copy keyed Merkle pair hashing with in-register 29-byte child trimming and zero-cap Round 0.
    #[cfg(target_feature = "avx512f")]
    pub(super) fn hash_pairs_keyed_trimmed(key: &[u8; 32], prev: &[[u8; OUT_LEN]], out: &mut [[u8; OUT_LEN]]) {
        const TRIM_MASK: u64 = super::super_trim_mask();
        let n = out.len();
        let groups = n / 8;
        let key_v: [Avx512; 4] = core::array::from_fn(|w| {
            Avx512::splat(u64::from_le_bytes(key[8 * w..][..8].try_into().unwrap()))
        });
        let zero = Avx512::splat(0);
        let pad_first = Avx512::splat(u64::from(PAD_FIRST));
        let end_bit = Avx512::splat(END_BIT);
        // SAFETY: the module's cfg enables avx512f.
        let trim = unsafe { _mm512_set1_epi64(TRIM_MASK as i64) };
        let data = prev.as_flattened().as_ptr();
        let mut st = [zero; RATE_LANES];
        st[12] = pad_first;
        st[RATE_LANES - 1] = end_bit;
        for (g, digests_out) in out[..groups * 8]
            .as_flattened_mut()
            .as_chunks_mut::<{ 8 * OUT_LEN }>()
            .0
            .iter_mut()
            .enumerate()
        {
            // SAFETY: `prev.len() == 2 * n`, so `g * 512 + 512 <= 64 * n == prev.len() * 32`.
            let rows: [__m512i; 8] = core::array::from_fn(|l| unsafe {
                _mm512_loadu_si512(data.add(g * 512 + 64 * l).cast())
            });
            let mut cols = transpose8(rows);
            // SAFETY: the module's cfg enables avx512f.
            unsafe {
                cols[3] = _mm512_and_si512(cols[3], trim);
                cols[7] = _mm512_and_si512(cols[7], trim);
            }
            st[..4].copy_from_slice(&key_v);
            for w in 0..8 {
                st[4 + w] = Avx512(cols[w]);
            }
            // SAFETY: `st` has 17 readable lanes and mode 1 writes only the first 5 lanes back.
            unsafe {
                rf_keccak_permute8_zero_cap(st.as_mut_ptr().cast(), 1, core::ptr::null(), 0, 0);
            }
            digests_head(&st[..4], digests_out);
        }
        if groups * 8 < n {
            let mut image = [0u8; 96];
            image[..32].copy_from_slice(key);
            for i in groups * 8..n {
                image[32..64].copy_from_slice(&prev[2 * i]);
                image[64..96].copy_from_slice(&prev[2 * i + 1]);
                image[32 + 24] = 0;
                image[32 + 25] = 0;
                image[32 + 26] = 0;
                image[64 + 24] = 0;
                image[64 + 25] = 0;
                image[64 + 26] = 0;
                if crate::TRIM_LABEL228 {
                    image[32 + 27] &= !15;
                    image[64 + 27] &= !15;
                }
                out[i] = hash_from_state(&image, &[0; STATE_LANES]);
            }
        }
    }

    /// Direct 8-wide AVX-512 lane-major permutation of 8 leaf-item states (`0x48 ‖ block_i`, padded) using
    /// `rf_keccak_permute8_zero_cap(mode = 0)`: builds `st[0..17]` in registers without AoS staging, writes
    /// all 25 permuted lane-major vectors into `out_lanes`, and writes the 8 transposed digests into `digests`.
    #[cfg(target_feature = "avx512f")]
    #[inline]
    pub fn permute8_tree_items(
        blocks: &[[u64; 4]; 8],
        digests: &mut [[u64; 4]; 8],
        out_lanes: &mut [[u64; 8]; STATE_LANES],
    ) {
        // SAFETY: AVX-512F enabled at compile time; all array sizes are fixed and valid.
        unsafe {
            let p = blocks.as_ptr().cast::<u8>();
            let r0 = _mm512_loadu_si512(p.cast());
            let r1 = _mm512_loadu_si512(p.add(64).cast());
            let r2 = _mm512_loadu_si512(p.add(128).cast());
            let r3 = _mm512_loadu_si512(p.add(192).cast());
            let t0 = _mm512_shuffle_i64x2::<0x88>(r0, r1);
            let t1 = _mm512_shuffle_i64x2::<0x88>(r2, r3);
            let t2 = _mm512_shuffle_i64x2::<0xDD>(r0, r1);
            let t3 = _mm512_shuffle_i64x2::<0xDD>(r2, r3);
            let idx_lo = _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14);
            let idx_hi = _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15);
            let w0 = _mm512_permutex2var_epi64(t0, idx_lo, t1);
            let w1 = _mm512_permutex2var_epi64(t0, idx_hi, t1);
            let w2 = _mm512_permutex2var_epi64(t2, idx_lo, t3);
            let w3 = _mm512_permutex2var_epi64(t2, idx_hi, t3);
            let zero = _mm512_setzero_si512();
            let dst = out_lanes.as_mut_ptr().cast::<__m512i>();
            _mm512_storeu_si512(dst.add(0), _mm512_xor_si512(_mm512_slli_epi64::<8>(w0), _mm512_set1_epi64(0x48)));
            _mm512_storeu_si512(dst.add(1), _mm512_or_si512(_mm512_srli_epi64::<56>(w0), _mm512_slli_epi64::<8>(w1)));
            _mm512_storeu_si512(dst.add(2), _mm512_or_si512(_mm512_srli_epi64::<56>(w1), _mm512_slli_epi64::<8>(w2)));
            _mm512_storeu_si512(dst.add(3), _mm512_or_si512(_mm512_srli_epi64::<56>(w2), _mm512_slli_epi64::<8>(w3)));
            _mm512_storeu_si512(dst.add(4), _mm512_xor_si512(_mm512_srli_epi64::<56>(w3), _mm512_set1_epi64(0x100)));
            for k in 5..16 {
                _mm512_storeu_si512(dst.add(k), zero);
            }
            _mm512_storeu_si512(dst.add(16), _mm512_set1_epi64(END_BIT as i64));
            rf_keccak_permute8_zero_cap(out_lanes.as_mut_ptr().cast(), 0, core::ptr::null(), 0, 0);
            let head: [Avx512; 4] = core::array::from_fn(|k| Avx512(_mm512_loadu_si512(dst.add(k))));
            let out_bytes: &mut [u8; 8 * OUT_LEN] = &mut *digests.as_mut_ptr().cast();
            digests_head(&head, out_bytes);
        }
    }

    /// Direct 8-wide AVX-512 lane-major permutation of 8 internal-node states (`0x44 ‖ l_i ‖ r_i`, padded) using
    /// `rf_keccak_permute8_zero_cap(mode = 0)`: builds `st[0..17]` in registers via one `transpose8`, writes
    /// all 25 permuted lane-major vectors into `out_lanes`, and writes the 8 transposed digests into `digests`.
    #[cfg(target_feature = "avx512f")]
    #[inline]
    pub fn permute8_tree_nodes(
        children: &[[u64; 4]; 16],
        digests: &mut [[u64; 4]; 8],
        out_lanes: &mut [[u64; 8]; STATE_LANES],
    ) {
        // SAFETY: AVX-512F enabled at compile time; all array sizes are fixed and valid.
        unsafe {
            let p = children.as_ptr().cast::<u8>();
            let rows: [__m512i; 8] = core::array::from_fn(|l| _mm512_loadu_si512(p.add(64 * l).cast()));
            let w = transpose8(rows);
            let zero = _mm512_setzero_si512();
            let dst = out_lanes.as_mut_ptr().cast::<__m512i>();
            _mm512_storeu_si512(dst.add(0), _mm512_xor_si512(_mm512_slli_epi64::<8>(w[0]), _mm512_set1_epi64(0x44)));
            for k in 1..8 {
                _mm512_storeu_si512(
                    dst.add(k),
                    _mm512_or_si512(_mm512_srli_epi64::<56>(w[k - 1]), _mm512_slli_epi64::<8>(w[k])),
                );
            }
            _mm512_storeu_si512(dst.add(8), _mm512_xor_si512(_mm512_srli_epi64::<56>(w[7]), _mm512_set1_epi64(0x100)));
            for k in 9..16 {
                _mm512_storeu_si512(dst.add(k), zero);
            }
            _mm512_storeu_si512(dst.add(16), _mm512_set1_epi64(END_BIT as i64));
            rf_keccak_permute8_zero_cap(out_lanes.as_mut_ptr().cast(), 0, core::ptr::null(), 0, 0);
            let head: [Avx512; 4] = core::array::from_fn(|k| Avx512(_mm512_loadu_si512(dst.add(k))));
            let out_bytes: &mut [u8; 8 * OUT_LEN] = &mut *digests.as_mut_ptr().cast();
            digests_head(&head, out_bytes);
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

    #[inline(always)]
    pub(super) fn siblings(a: Neon, b: Neon) -> (Neon, Neon) {
        // SAFETY: NEON is enabled in this module.
        unsafe { (Neon(vuzp1q_u64(a.0, b.0)), Neon(vuzp2q_u64(a.0, b.0))) }
    }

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
