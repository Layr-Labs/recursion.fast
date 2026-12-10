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
    fn permute_all(a: &mut [Self; STATE_LANES]) {
        permute_default(a);
    }

    #[inline(always)]
    fn permute_row0(a: &mut [Self; STATE_LANES]) {
        permute_first_row_default(a);
    }
}

#[inline(always)]
pub(crate) fn permute<S: Lane>(a: &mut [S; STATE_LANES]) {
    S::permute_all(a);
}

#[inline(always)]
pub(crate) fn permute_first_row<S: Lane>(a: &mut [S; STATE_LANES]) {
    S::permute_row0(a);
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
fn permute_default<S: Lane>(a: &mut [S; STATE_LANES]) {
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
fn permute_first_row_default<S: Lane>(a: &mut [S; STATE_LANES]) {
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
fn permute_default<S: Lane>(a: &mut [S; STATE_LANES]) {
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
fn permute_first_row_default<S: Lane>(a: &mut [S; STATE_LANES]) {
    permute_default(a);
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
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        x86::keccak_f_many_avx512(states);
        return;
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    {
        let (groups, rest) = states.as_chunks_mut::<LANES>();
        for group in groups {
            // Register `i` holds lane `i` of every state.
            let mut st: [Backend; STATE_LANES] =
                core::array::from_fn(|i| Backend::load(&core::array::from_fn::<u64, LANES, _>(|l| group[l][i])));
            permute(&mut st);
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
}

/// The first of `nonces` that, written into lane `at` of `template`, leaves lane `out` of the permuted state zero under
/// `mask`, [`LANES`] nonces at a time.
pub fn first_nonce(template: &[u64; STATE_LANES], at: usize, nonces: Range<u64>, out: usize, mask: u64) -> Option<u64> {
    assert!(
        out < 5,
        "the tested lane is in the first row, all the permutation computes in full"
    );
    let template: [Backend; STATE_LANES] = core::array::from_fn(|i| Backend::splat(template[i]));
    let mut first = nonces.start;
    while first < nonces.end {
        let mut st = template;
        st[at] = Backend::load(&core::array::from_fn::<u64, LANES, _>(|l| first.wrapping_add(l as u64)));
        permute_first_row(&mut st);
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

/// Precomputed final-block sponge template for repeated PoW nonce searches (`rest.len() + 8 < RATE`).
#[derive(Clone, Copy)]
pub struct PowTemplate {
    template: [u64; STATE_LANES],
    at: usize,
    sh: u32,
}

impl PowTemplate {
    /// Prepare a PoW template from `state` (having absorbed whole `RATE`-byte blocks) and `rest` (`rest.len() + 8 < RATE`).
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
        Self { template, at, sh }
    }

    /// Compute the full 32-byte digest for a single nonce `v`.
    #[inline]
    pub fn digest_for(&self, v: u64) -> [u8; OUT_LEN] {
        let mut st = self.template;
        st[self.at] ^= v << self.sh;
        if self.sh > 0 {
            st[self.at + 1] ^= v >> (64 - self.sh);
        }
        keccak_f(&mut st);
        crate::digest_of(&st)
    }

    /// The least nonce `v` in `nonces` whose lane 2 is zero under `mask`, along with its digest.
    /// When `stop` is given, periodically exits early with `None` once `f >= stop.load(Relaxed)`.
    pub fn first_nonce_bounded(
        &self,
        nonces: Range<u64>,
        mask: u64,
        stop: Option<&core::sync::atomic::AtomicU64>,
    ) -> Option<(u64, [u8; OUT_LEN])> {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        {
            return x86::first_pow_nonce_avx512(self, nonces, mask, stop);
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
        {
            use core::sync::atomic::Ordering;
            let base: [Backend; STATE_LANES] = core::array::from_fn(|i| Backend::splat(self.template[i]));
            let mut f = nonces.start;
            let mut iters = 0u32;
            while f < nonces.end {
                if let Some(s) = stop {
                    if iters & 7 == 0 && f >= s.load(Ordering::Relaxed) {
                        return None;
                    }
                    iters = iters.wrapping_add(1);
                }
                let vs: [u64; LANES] = core::array::from_fn(|l| f.wrapping_add(l as u64));
                let mut st = base;
                st[self.at] = st[self.at].xor(Backend::load(&vs.map(|v| v << self.sh)));
                if self.sh > 0 {
                    st[self.at + 1] = st[self.at + 1].xor(Backend::load(&vs.map(|v| v >> (64 - self.sh))));
                }
                permute_first_row(&mut st);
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
        permute_first_row(&mut st);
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
    PowTemplate::new(state, rest).first_nonce_bounded(nonces, mask, None)
}

/// The digests of [`LANES`] inputs of `len` bytes, input `l` at `inputs[l * len..]`.
#[inline(always)]
fn hash_group(inputs: &[u8], len: usize, state: &[u64; STATE_LANES], out: &mut [u8; LANES * OUT_LEN]) {
    let mut st: [Backend; STATE_LANES] = core::array::from_fn(|i| Backend::splat(state[i]));
    let (blocks, tail) = (len / RATE, len % RATE);
    for b in 0..blocks {
        absorb(&mut st, inputs, len, b * RATE, RATE_LANES);
        permute(&mut st);
    }
    // The final block: the tail's whole words, its last partial word, then the padding, the same in every input.
    let (words, part) = (tail / 8, tail % 8);
    absorb(&mut st, inputs, len, blocks * RATE, words);
    if part > 0 {
        st[words] = st[words].xor(word(inputs, len, blocks * RATE + 8 * words, part));
    }
    st[words] = st[words].xor(Backend::splat(u64::from(PAD_FIRST) << (8 * part)));
    st[RATE_LANES - 1] = st[RATE_LANES - 1].xor(Backend::splat(END_BIT));
    permute_first_row(&mut st);
    digests(&st, out);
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
    let key_words: [u64; 4] = core::array::from_fn(|w| u64::from_le_bytes(key[8 * w..][..8].try_into().unwrap()));
    let groups = n / LANES;
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    {
        let chunks = out[..groups * LANES].as_flattened_mut().as_chunks_mut::<{ LANES * OUT_LEN }>().0;
        match len {
            64 => x86::hash_many_keyed_const::<64>(&key_words, data, stride, off, chunks),
            144 => x86::hash_many_keyed_const::<144>(&key_words, data, stride, off, chunks),
            256 => x86::hash_many_keyed_const::<256>(&key_words, data, stride, off, chunks),
            368 => x86::hash_many_keyed_const::<368>(&key_words, data, stride, off, chunks),
            _ => {
                for (g, digests) in chunks.iter_mut().enumerate() {
                    let bases: [usize; LANES] = core::array::from_fn(|l| (g * LANES + l) * stride + off);
                    hash_group_keyed(&key_words, data, &bases, len, digests);
                }
            }
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f")))]
    for (g, digests) in out[..groups * LANES].as_flattened_mut().as_chunks_mut::<{ LANES * OUT_LEN }>().0.iter_mut().enumerate() {
        let bases: [usize; LANES] = core::array::from_fn(|l| (g * LANES + l) * stride + off);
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
    let mut st: [Backend; STATE_LANES] = core::array::from_fn(|_| Backend::splat(0));
    let total = 4 + len / 8;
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
    let blocks = total / RATE_LANES;
    for b in 0..blocks {
        put(&mut st, b * RATE_LANES, (b + 1) * RATE_LANES);
        permute(&mut st);
    }
    let words = total - blocks * RATE_LANES;
    put(&mut st, blocks * RATE_LANES, total);
    st[words] = st[words].xor(Backend::splat(u64::from(PAD_FIRST)));
    st[RATE_LANES - 1] = st[RATE_LANES - 1].xor(Backend::splat(END_BIT));
    permute_first_row(&mut st);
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
        permute_first_row(&mut st);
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

    /// Eight states in a ZMM register, with a native rotate and `vpternlogq` for χ.
    #[cfg(target_feature = "avx512f")]
    #[derive(Clone, Copy)]
    #[repr(transparent)]
    pub(super) struct Avx512(__m512i);

    #[cfg(target_feature = "avx512f")]
    impl Lane for Avx512 {
        const WIDTH: usize = 8;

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
        #[inline(always)]
        fn permute_all(a: &mut [Self; STATE_LANES]) {
            // SAFETY: `Avx512` is `repr(transparent)` over `__m512i`, and `avx512f` is enabled.
            unsafe { permute_m512(&mut *a.as_mut_ptr().cast::<[__m512i; STATE_LANES]>()) }
        }
        #[inline(always)]
        fn permute_row0(a: &mut [Self; STATE_LANES]) {
            // SAFETY: `Avx512` is `repr(transparent)` over `__m512i`, and `avx512f` is enabled.
            unsafe { permute_row0_m512(&mut *a.as_mut_ptr().cast::<[__m512i; STATE_LANES]>()) }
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

    /// The generic `digests` on eight inputs: direct 4×8 transpose of the four digest lanes into four 64-byte
    /// stores (two 32-byte digests per store), 12 vector ops vs 32 for an 8×8 transpose with four zero rows.
    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    pub(super) fn digests(st: &[Avx512; STATE_LANES], out: &mut [u8; 8 * OUT_LEN]) {
        // SAFETY: the module's cfg enables avx512f.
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

    /// One in-place AVX-512 Keccak round over 25 ZMM registers (peak live <= 31 ZMMs: zero stack spills).
    /// Uses `vpxorq` (all 4 vector pipes on Zen 4) for theta, avoiding `vpternlogq` port contention with `vprolq`.
    #[cfg(target_feature = "avx512f")]
    macro_rules! keccak_round_avx512 {
        (
            $a0:ident, $a1:ident, $a2:ident, $a3:ident, $a4:ident,
            $a5:ident, $a6:ident, $a7:ident, $a8:ident, $a9:ident,
            $a10:ident, $a11:ident, $a12:ident, $a13:ident, $a14:ident,
            $a15:ident, $a16:ident, $a17:ident, $a18:ident, $a19:ident,
            $a20:ident, $a21:ident, $a22:ident, $a23:ident, $a24:ident,
            $rc:expr
        ) => {{
            let c0 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512($a0, $a5), _mm512_xor_si512($a10, $a15)), $a20);
            let c1 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512($a1, $a6), _mm512_xor_si512($a11, $a16)), $a21);
            let c2 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512($a2, $a7), _mm512_xor_si512($a12, $a17)), $a22);
            let c3 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512($a3, $a8), _mm512_xor_si512($a13, $a18)), $a23);
            let c4 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512($a4, $a9), _mm512_xor_si512($a14, $a19)), $a24);

            let d = _mm512_xor_si512(c4, _mm512_rol_epi64::<1>(c1));
            $a0 = _mm512_xor_si512($a0, d); $a5 = _mm512_xor_si512($a5, d); $a10 = _mm512_xor_si512($a10, d); $a15 = _mm512_xor_si512($a15, d); $a20 = _mm512_xor_si512($a20, d);
            let d = _mm512_xor_si512(c0, _mm512_rol_epi64::<1>(c2));
            $a1 = _mm512_xor_si512($a1, d); $a6 = _mm512_xor_si512($a6, d); $a11 = _mm512_xor_si512($a11, d); $a16 = _mm512_xor_si512($a16, d); $a21 = _mm512_xor_si512($a21, d);
            let d = _mm512_xor_si512(c1, _mm512_rol_epi64::<1>(c3));
            $a2 = _mm512_xor_si512($a2, d); $a7 = _mm512_xor_si512($a7, d); $a12 = _mm512_xor_si512($a12, d); $a17 = _mm512_xor_si512($a17, d); $a22 = _mm512_xor_si512($a22, d);
            let d = _mm512_xor_si512(c2, _mm512_rol_epi64::<1>(c4));
            $a3 = _mm512_xor_si512($a3, d); $a8 = _mm512_xor_si512($a8, d); $a13 = _mm512_xor_si512($a13, d); $a18 = _mm512_xor_si512($a18, d); $a23 = _mm512_xor_si512($a23, d);
            let d = _mm512_xor_si512(c3, _mm512_rol_epi64::<1>(c0));
            $a4 = _mm512_xor_si512($a4, d); $a9 = _mm512_xor_si512($a9, d); $a14 = _mm512_xor_si512($a14, d); $a19 = _mm512_xor_si512($a19, d); $a24 = _mm512_xor_si512($a24, d);

            // Rho + Pi (compile-time lane permutation)
            let b0 = $a0;
            let b1 = _mm512_rol_epi64::<44>($a6);
            let b2 = _mm512_rol_epi64::<43>($a12);
            let b3 = _mm512_rol_epi64::<21>($a18);
            let b4 = _mm512_rol_epi64::<14>($a24);

            let b5 = _mm512_rol_epi64::<28>($a3);
            let b6 = _mm512_rol_epi64::<20>($a9);
            let b7 = _mm512_rol_epi64::<3>($a10);
            let b8 = _mm512_rol_epi64::<45>($a16);
            let b9 = _mm512_rol_epi64::<61>($a22);

            let b10 = _mm512_rol_epi64::<1>($a1);
            let b11 = _mm512_rol_epi64::<6>($a7);
            let b12 = _mm512_rol_epi64::<25>($a13);
            let b13 = _mm512_rol_epi64::<8>($a19);
            let b14 = _mm512_rol_epi64::<18>($a20);

            let b15 = _mm512_rol_epi64::<27>($a4);
            let b16 = _mm512_rol_epi64::<36>($a5);
            let b17 = _mm512_rol_epi64::<10>($a11);
            let b18 = _mm512_rol_epi64::<15>($a17);
            let b19 = _mm512_rol_epi64::<56>($a23);

            let b20 = _mm512_rol_epi64::<62>($a2);
            let b21 = _mm512_rol_epi64::<55>($a8);
            let b22 = _mm512_rol_epi64::<39>($a14);
            let b23 = _mm512_rol_epi64::<41>($a15);
            let b24 = _mm512_rol_epi64::<2>($a21);

            // Chi + Iota
            $a0 = _mm512_xor_si512(_mm512_ternarylogic_epi64::<0xD2>(b0, b1, b2), _mm512_set1_epi64($rc as i64));
            $a1 = _mm512_ternarylogic_epi64::<0xD2>(b1, b2, b3);
            $a2 = _mm512_ternarylogic_epi64::<0xD2>(b2, b3, b4);
            $a3 = _mm512_ternarylogic_epi64::<0xD2>(b3, b4, b0);
            $a4 = _mm512_ternarylogic_epi64::<0xD2>(b4, b0, b1);

            $a5 = _mm512_ternarylogic_epi64::<0xD2>(b5, b6, b7);
            $a6 = _mm512_ternarylogic_epi64::<0xD2>(b6, b7, b8);
            $a7 = _mm512_ternarylogic_epi64::<0xD2>(b7, b8, b9);
            $a8 = _mm512_ternarylogic_epi64::<0xD2>(b8, b9, b5);
            $a9 = _mm512_ternarylogic_epi64::<0xD2>(b9, b5, b6);

            $a10 = _mm512_ternarylogic_epi64::<0xD2>(b10, b11, b12);
            $a11 = _mm512_ternarylogic_epi64::<0xD2>(b11, b12, b13);
            $a12 = _mm512_ternarylogic_epi64::<0xD2>(b12, b13, b14);
            $a13 = _mm512_ternarylogic_epi64::<0xD2>(b13, b14, b10);
            $a14 = _mm512_ternarylogic_epi64::<0xD2>(b14, b10, b11);

            $a15 = _mm512_ternarylogic_epi64::<0xD2>(b15, b16, b17);
            $a16 = _mm512_ternarylogic_epi64::<0xD2>(b16, b17, b18);
            $a17 = _mm512_ternarylogic_epi64::<0xD2>(b17, b18, b19);
            $a18 = _mm512_ternarylogic_epi64::<0xD2>(b18, b19, b15);
            $a19 = _mm512_ternarylogic_epi64::<0xD2>(b19, b15, b16);

            $a20 = _mm512_ternarylogic_epi64::<0xD2>(b20, b21, b22);
            $a21 = _mm512_ternarylogic_epi64::<0xD2>(b21, b22, b23);
            $a22 = _mm512_ternarylogic_epi64::<0xD2>(b22, b23, b24);
            $a23 = _mm512_ternarylogic_epi64::<0xD2>(b23, b24, b20);
            $a24 = _mm512_ternarylogic_epi64::<0xD2>(b24, b20, b21);
        }};
    }

    /// Zero-spill in-place 24-round AVX-512 Keccak-f[1600] over 8 states.
    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    unsafe fn permute_m512(st: &mut [__m512i; STATE_LANES]) {
        unsafe {
            let [
                mut a0, mut a1, mut a2, mut a3, mut a4,
                mut a5, mut a6, mut a7, mut a8, mut a9,
                mut a10, mut a11, mut a12, mut a13, mut a14,
                mut a15, mut a16, mut a17, mut a18, mut a19,
                mut a20, mut a21, mut a22, mut a23, mut a24,
            ] = *st;
            // Unroll round 0 so zero capacity/padding lanes constant-fold automatically when inlined.
            keccak_round_avx512!(
                a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
                crate::RC[0]
            );
            for &rc in &crate::RC[1..] {
                keccak_round_avx512!(
                    a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
                    rc
                );
            }
            *st = [
                a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
            ];
        }
    }

    /// Zero-spill AVX-512 Keccak-f[1600] returning only the 4 digest lanes `0..4` (final round skips rows 1..4 and lane 4).
    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    unsafe fn permute_digest_m512(st: [__m512i; STATE_LANES]) -> [__m512i; 4] {
        unsafe {
            let [
                mut a0, mut a1, mut a2, mut a3, mut a4,
                mut a5, mut a6, mut a7, mut a8, mut a9,
                mut a10, mut a11, mut a12, mut a13, mut a14,
                mut a15, mut a16, mut a17, mut a18, mut a19,
                mut a20, mut a21, mut a22, mut a23, mut a24,
            ] = st;
            keccak_round_avx512!(
                a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
                crate::RC[0]
            );
            for &rc in &crate::RC[1..23] {
                keccak_round_avx512!(
                    a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
                    rc
                );
            }
            // Final round (RC[23]): only row 0 lanes 0..4 are needed for the 32-byte digest.
            let c0 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512(a0, a5), _mm512_xor_si512(a10, a15)), a20);
            let c1 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512(a1, a6), _mm512_xor_si512(a11, a16)), a21);
            let c2 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512(a2, a7), _mm512_xor_si512(a12, a17)), a22);
            let c3 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512(a3, a8), _mm512_xor_si512(a13, a18)), a23);
            let c4 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512(a4, a9), _mm512_xor_si512(a14, a19)), a24);
            let b0 = _mm512_xor_si512(a0, _mm512_xor_si512(c4, _mm512_rol_epi64::<1>(c1)));
            let b1 = _mm512_rol_epi64::<44>(_mm512_xor_si512(a6, _mm512_xor_si512(c0, _mm512_rol_epi64::<1>(c2))));
            let b2 = _mm512_rol_epi64::<43>(_mm512_xor_si512(a12, _mm512_xor_si512(c1, _mm512_rol_epi64::<1>(c3))));
            let b3 = _mm512_rol_epi64::<21>(_mm512_xor_si512(a18, _mm512_xor_si512(c2, _mm512_rol_epi64::<1>(c4))));
            let b4 = _mm512_rol_epi64::<14>(_mm512_xor_si512(a24, _mm512_xor_si512(c3, _mm512_rol_epi64::<1>(c0))));
            [
                _mm512_xor_si512(_mm512_ternarylogic_epi64::<0xD2>(b0, b1, b2), _mm512_set1_epi64(crate::RC[23] as i64)),
                _mm512_ternarylogic_epi64::<0xD2>(b1, b2, b3),
                _mm512_ternarylogic_epi64::<0xD2>(b2, b3, b4),
                _mm512_ternarylogic_epi64::<0xD2>(b3, b4, b0),
            ]
        }
    }

    /// Zero-spill AVX-512 Keccak-f[1600] writing only row 0 (`st[0..5]`), for `permute_first_row`.
    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    unsafe fn permute_row0_m512(st: &mut [__m512i; STATE_LANES]) {
        unsafe {
            let [
                mut a0, mut a1, mut a2, mut a3, mut a4,
                mut a5, mut a6, mut a7, mut a8, mut a9,
                mut a10, mut a11, mut a12, mut a13, mut a14,
                mut a15, mut a16, mut a17, mut a18, mut a19,
                mut a20, mut a21, mut a22, mut a23, mut a24,
            ] = *st;
            keccak_round_avx512!(
                a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
                crate::RC[0]
            );
            for &rc in &crate::RC[1..23] {
                keccak_round_avx512!(
                    a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
                    rc
                );
            }
            let c0 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512(a0, a5), _mm512_xor_si512(a10, a15)), a20);
            let c1 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512(a1, a6), _mm512_xor_si512(a11, a16)), a21);
            let c2 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512(a2, a7), _mm512_xor_si512(a12, a17)), a22);
            let c3 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512(a3, a8), _mm512_xor_si512(a13, a18)), a23);
            let c4 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512(a4, a9), _mm512_xor_si512(a14, a19)), a24);
            let b0 = _mm512_xor_si512(a0, _mm512_xor_si512(c4, _mm512_rol_epi64::<1>(c1)));
            let b1 = _mm512_rol_epi64::<44>(_mm512_xor_si512(a6, _mm512_xor_si512(c0, _mm512_rol_epi64::<1>(c2))));
            let b2 = _mm512_rol_epi64::<43>(_mm512_xor_si512(a12, _mm512_xor_si512(c1, _mm512_rol_epi64::<1>(c3))));
            let b3 = _mm512_rol_epi64::<21>(_mm512_xor_si512(a18, _mm512_xor_si512(c2, _mm512_rol_epi64::<1>(c4))));
            let b4 = _mm512_rol_epi64::<14>(_mm512_xor_si512(a24, _mm512_xor_si512(c3, _mm512_rol_epi64::<1>(c0))));
            st[0] = _mm512_xor_si512(_mm512_ternarylogic_epi64::<0xD2>(b0, b1, b2), _mm512_set1_epi64(crate::RC[23] as i64));
            st[1] = _mm512_ternarylogic_epi64::<0xD2>(b1, b2, b3);
            st[2] = _mm512_ternarylogic_epi64::<0xD2>(b2, b3, b4);
            st[3] = _mm512_ternarylogic_epi64::<0xD2>(b3, b4, b0);
            st[4] = _mm512_ternarylogic_epi64::<0xD2>(b4, b0, b1);
        }
    }

    /// Zero-spill AVX-512 `keccak_f_many`: 3x `transpose8` in/out, no `vpgatherdq`, no `memcpy`, no stack spills.
    #[cfg(target_feature = "avx512f")]
    pub(super) fn keccak_f_many_avx512(states: &mut [[u64; STATE_LANES]]) {
        let (groups, rest) = states.as_chunks_mut::<8>();
        // SAFETY: the module's cfg enables avx512f; each state has 25 u64 words.
        unsafe {
            for group in groups {
                let g0 = transpose8(core::array::from_fn(|l| _mm512_loadu_si512(group[l].as_ptr().cast())));
                let g1 = transpose8(core::array::from_fn(|l| _mm512_loadu_si512(group[l].as_ptr().add(8).cast())));
                let g2 = transpose8(core::array::from_fn(|l| _mm512_loadu_si512(group[l].as_ptr().add(16).cast())));
                let s24 = _mm512_setr_epi64(
                    group[0][24] as i64, group[1][24] as i64, group[2][24] as i64, group[3][24] as i64,
                    group[4][24] as i64, group[5][24] as i64, group[6][24] as i64, group[7][24] as i64,
                );
                let mut st = [
                    g0[0], g0[1], g0[2], g0[3], g0[4], g0[5], g0[6], g0[7],
                    g1[0], g1[1], g1[2], g1[3], g1[4], g1[5], g1[6], g1[7],
                    g2[0], g2[1], g2[2], g2[3], g2[4], g2[5], g2[6], g2[7],
                    s24,
                ];
                permute_m512(&mut st);
                let r0 = transpose8([st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7]]);
                let r1 = transpose8([st[8], st[9], st[10], st[11], st[12], st[13], st[14], st[15]]);
                let r2 = transpose8([st[16], st[17], st[18], st[19], st[20], st[21], st[22], st[23]]);
                let mut w24 = [0u64; 8];
                _mm512_storeu_si512(w24.as_mut_ptr().cast(), st[24]);
                for l in 0..8 {
                    _mm512_storeu_si512(group[l].as_mut_ptr().cast(), r0[l]);
                    _mm512_storeu_si512(group[l].as_mut_ptr().add(8).cast(), r1[l]);
                    _mm512_storeu_si512(group[l].as_mut_ptr().add(16).cast(), r2[l]);
                    group[l][24] = w24[l];
                }
            }
        }
        rest.iter_mut().for_each(crate::keccak_f);
    }

    /// Zero-spill AVX-512 PoW grind: broadcasts from the 200-byte `template` without dumping 25 ZMMs to stack,
    /// injects the nonce via `match at` directly in ZMM registers, computes ONLY lane 2 in Round 24, checks all
    /// 8 lanes in one `vptestnmq`, and checks `stop` every 64 nonces to eliminate thread overrun.
    #[cfg(target_feature = "avx512f")]
    pub(super) fn first_pow_nonce_avx512(
        tmpl: &super::PowTemplate,
        nonces: core::ops::Range<u64>,
        mask: u64,
        stop: Option<&core::sync::atomic::AtomicU64>,
    ) -> Option<(u64, [u8; OUT_LEN])> {
        use core::sync::atomic::Ordering;
        let t = &tmpl.template;
        let (at, sh) = (tmpl.at, tmpl.sh);
        // SAFETY: the module's cfg enables avx512f; `at <= 15` (and `at + 1 <= 16` when `sh > 0`).
        unsafe {
            let mask_vec = _mm512_set1_epi64(mask as i64);
            let step = _mm512_set1_epi64(8);
            let mut f = nonces.start;
            let mut v_vec = _mm512_setr_epi64(
                f as i64,
                f.wrapping_add(1) as i64,
                f.wrapping_add(2) as i64,
                f.wrapping_add(3) as i64,
                f.wrapping_add(4) as i64,
                f.wrapping_add(5) as i64,
                f.wrapping_add(6) as i64,
                f.wrapping_add(7) as i64,
            );
            let mut iters = 0u32;
            while f < nonces.end {
                if let Some(s) = stop {
                    if iters & 7 == 0 && f >= s.load(Ordering::Relaxed) {
                        return None;
                    }
                    iters = iters.wrapping_add(1);
                }
                let mut a0 = _mm512_set1_epi64(t[0] as i64);
                let mut a1 = _mm512_set1_epi64(t[1] as i64);
                let mut a2 = _mm512_set1_epi64(t[2] as i64);
                let mut a3 = _mm512_set1_epi64(t[3] as i64);
                let mut a4 = _mm512_set1_epi64(t[4] as i64);
                let mut a5 = _mm512_set1_epi64(t[5] as i64);
                let mut a6 = _mm512_set1_epi64(t[6] as i64);
                let mut a7 = _mm512_set1_epi64(t[7] as i64);
                let mut a8 = _mm512_set1_epi64(t[8] as i64);
                let mut a9 = _mm512_set1_epi64(t[9] as i64);
                let mut a10 = _mm512_set1_epi64(t[10] as i64);
                let mut a11 = _mm512_set1_epi64(t[11] as i64);
                let mut a12 = _mm512_set1_epi64(t[12] as i64);
                let mut a13 = _mm512_set1_epi64(t[13] as i64);
                let mut a14 = _mm512_set1_epi64(t[14] as i64);
                let mut a15 = _mm512_set1_epi64(t[15] as i64);
                let mut a16 = _mm512_set1_epi64(t[16] as i64);
                let mut a17 = _mm512_set1_epi64(t[17] as i64);
                let mut a18 = _mm512_set1_epi64(t[18] as i64);
                let mut a19 = _mm512_set1_epi64(t[19] as i64);
                let mut a20 = _mm512_set1_epi64(t[20] as i64);
                let mut a21 = _mm512_set1_epi64(t[21] as i64);
                let mut a22 = _mm512_set1_epi64(t[22] as i64);
                let mut a23 = _mm512_set1_epi64(t[23] as i64);
                let mut a24 = _mm512_set1_epi64(t[24] as i64);

                if sh == 0 {
                    match at {
                        0 => a0 = _mm512_xor_si512(a0, v_vec),
                        1 => a1 = _mm512_xor_si512(a1, v_vec),
                        2 => a2 = _mm512_xor_si512(a2, v_vec),
                        3 => a3 = _mm512_xor_si512(a3, v_vec),
                        4 => a4 = _mm512_xor_si512(a4, v_vec),
                        5 => a5 = _mm512_xor_si512(a5, v_vec),
                        6 => a6 = _mm512_xor_si512(a6, v_vec),
                        7 => a7 = _mm512_xor_si512(a7, v_vec),
                        8 => a8 = _mm512_xor_si512(a8, v_vec),
                        9 => a9 = _mm512_xor_si512(a9, v_vec),
                        10 => a10 = _mm512_xor_si512(a10, v_vec),
                        11 => a11 = _mm512_xor_si512(a11, v_vec),
                        12 => a12 = _mm512_xor_si512(a12, v_vec),
                        13 => a13 = _mm512_xor_si512(a13, v_vec),
                        14 => a14 = _mm512_xor_si512(a14, v_vec),
                        15 => a15 = _mm512_xor_si512(a15, v_vec),
                        _ => unreachable!(),
                    }
                } else {
                    let lo = _mm512_sll_epi64(v_vec, _mm_cvtsi32_si128(sh as i32));
                    let hi = _mm512_srl_epi64(v_vec, _mm_cvtsi32_si128((64 - sh) as i32));
                    match at {
                        0 => { a0 = _mm512_xor_si512(a0, lo); a1 = _mm512_xor_si512(a1, hi); }
                        1 => { a1 = _mm512_xor_si512(a1, lo); a2 = _mm512_xor_si512(a2, hi); }
                        2 => { a2 = _mm512_xor_si512(a2, lo); a3 = _mm512_xor_si512(a3, hi); }
                        3 => { a3 = _mm512_xor_si512(a3, lo); a4 = _mm512_xor_si512(a4, hi); }
                        4 => { a4 = _mm512_xor_si512(a4, lo); a5 = _mm512_xor_si512(a5, hi); }
                        5 => { a5 = _mm512_xor_si512(a5, lo); a6 = _mm512_xor_si512(a6, hi); }
                        6 => { a6 = _mm512_xor_si512(a6, lo); a7 = _mm512_xor_si512(a7, hi); }
                        7 => { a7 = _mm512_xor_si512(a7, lo); a8 = _mm512_xor_si512(a8, hi); }
                        8 => { a8 = _mm512_xor_si512(a8, lo); a9 = _mm512_xor_si512(a9, hi); }
                        9 => { a9 = _mm512_xor_si512(a9, lo); a10 = _mm512_xor_si512(a10, hi); }
                        10 => { a10 = _mm512_xor_si512(a10, lo); a11 = _mm512_xor_si512(a11, hi); }
                        11 => { a11 = _mm512_xor_si512(a11, lo); a12 = _mm512_xor_si512(a12, hi); }
                        12 => { a12 = _mm512_xor_si512(a12, lo); a13 = _mm512_xor_si512(a13, hi); }
                        13 => { a13 = _mm512_xor_si512(a13, lo); a14 = _mm512_xor_si512(a14, hi); }
                        14 => { a14 = _mm512_xor_si512(a14, lo); a15 = _mm512_xor_si512(a15, hi); }
                        15 => { a15 = _mm512_xor_si512(a15, lo); a16 = _mm512_xor_si512(a16, hi); }
                        _ => unreachable!(),
                    }
                }

                for &rc in &crate::RC[..23] {
                    keccak_round_avx512!(
                        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
                        rc
                    );
                }

                // Final round (RC[23]): compute ONLY lane 2 = chi(b2, b3, b4) for the PoW test!
                let c0 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512(a0, a5), _mm512_xor_si512(a10, a15)), a20);
                let c1 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512(a1, a6), _mm512_xor_si512(a11, a16)), a21);
                let c2 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512(a2, a7), _mm512_xor_si512(a12, a17)), a22);
                let c3 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512(a3, a8), _mm512_xor_si512(a13, a18)), a23);
                let c4 = _mm512_xor_si512(_mm512_xor_si512(_mm512_xor_si512(a4, a9), _mm512_xor_si512(a14, a19)), a24);
                let b2 = _mm512_rol_epi64::<43>(_mm512_xor_si512(a12, _mm512_xor_si512(c1, _mm512_rol_epi64::<1>(c3))));
                let b3 = _mm512_rol_epi64::<21>(_mm512_xor_si512(a18, _mm512_xor_si512(c2, _mm512_rol_epi64::<1>(c4))));
                let b4 = _mm512_rol_epi64::<14>(_mm512_xor_si512(a24, _mm512_xor_si512(c3, _mm512_rol_epi64::<1>(c0))));
                let lane2 = _mm512_ternarylogic_epi64::<0xD2>(b2, b3, b4);

                let hit = _mm512_testn_epi64_mask(lane2, mask_vec);
                if hit != 0 {
                    let l = hit.trailing_zeros() as usize;
                    let n = (nonces.end - f).min(8) as usize;
                    if l < n {
                        let v = f + l as u64;
                        return Some((v, tmpl.digest_for(v)));
                    }
                }
                f = f.saturating_add(8);
                v_vec = _mm512_add_epi64(v_vec, step);
            }
            None
        }
    }

    /// Load `N` (`1..=8`) consecutive u64 words from 8 inputs at `ptrs[l]`, transposed into `[__m512i; N]`.
    #[cfg(target_feature = "avx512f")]
    #[inline(always)]
    unsafe fn load_cols_m512<const N: usize>(ptrs: [*const u8; 8]) -> [__m512i; N] {
        unsafe {
            if N == 8 {
                let rows: [__m512i; 8] = core::array::from_fn(|l| _mm512_loadu_si512(ptrs[l].cast()));
                let cols = transpose8(rows);
                core::array::from_fn(|j| cols[j])
            } else if N == 1 {
                let v = _mm512_setr_epi64(
                    ptrs[0].cast::<u64>().read_unaligned() as i64,
                    ptrs[1].cast::<u64>().read_unaligned() as i64,
                    ptrs[2].cast::<u64>().read_unaligned() as i64,
                    ptrs[3].cast::<u64>().read_unaligned() as i64,
                    ptrs[4].cast::<u64>().read_unaligned() as i64,
                    ptrs[5].cast::<u64>().read_unaligned() as i64,
                    ptrs[6].cast::<u64>().read_unaligned() as i64,
                    ptrs[7].cast::<u64>().read_unaligned() as i64,
                );
                core::array::from_fn(|_| v)
            } else if N == 2 {
                let lo0 = _mm_loadu_si128(ptrs[0].cast());
                let lo1 = _mm_loadu_si128(ptrs[1].cast());
                let lo2 = _mm_loadu_si128(ptrs[2].cast());
                let lo3 = _mm_loadu_si128(ptrs[3].cast());
                let hi0 = _mm_loadu_si128(ptrs[4].cast());
                let hi1 = _mm_loadu_si128(ptrs[5].cast());
                let hi2 = _mm_loadu_si128(ptrs[6].cast());
                let hi3 = _mm_loadu_si128(ptrs[7].cast());
                let lo4 = _mm512_inserti32x4::<3>(
                    _mm512_inserti32x4::<2>(
                        _mm512_inserti32x4::<1>(_mm512_castsi128_si512(lo0), lo1),
                        lo2,
                    ),
                    lo3,
                );
                let hi4 = _mm512_inserti32x4::<3>(
                    _mm512_inserti32x4::<2>(
                        _mm512_inserti32x4::<1>(_mm512_castsi128_si512(hi0), hi1),
                        hi2,
                    ),
                    hi3,
                );
                let idx0 = _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14);
                let idx1 = _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15);
                let c0 = _mm512_permutex2var_epi64(lo4, idx0, hi4);
                let c1 = _mm512_permutex2var_epi64(lo4, idx1, hi4);
                core::array::from_fn(|j| if j == 0 { c0 } else { c1 })
            } else {
                let mask = ((1u32 << N) - 1) as __mmask8;
                let rows: [__m512i; 8] = core::array::from_fn(|l| _mm512_maskz_loadu_epi64(mask, ptrs[l].cast()));
                let cols = transpose8(rows);
                core::array::from_fn(|j| cols[j])
            }
        }
    }

    /// Specialized AVX-512 `hash_many_keyed` for constant message lengths (`64, 144, 256, 368`):
    /// zero bounds checks in the inner loop, no XOR-with-0 in block 0, zero-spill permutation,
    /// fast 1/2/8-word column loads, and 12-op 4×8 digest store.
    #[cfg(target_feature = "avx512f")]
    pub(super) fn hash_many_keyed_const<const LEN: usize>(
        key: &[u64; 4],
        data: &[u8],
        stride: usize,
        off: usize,
        out: &mut [[u8; 8 * OUT_LEN]],
    ) {
        const { assert!(LEN % 8 == 0) };
        let total = 4 + LEN / 8;
        let blocks = total / RATE_LANES;
        let tail_words = total - blocks * RATE_LANES;
        let base_ptr = data.as_ptr();
        // SAFETY: caller asserted `(n - 1) * stride + off + LEN <= data.len()`, so every `bases[l] + byte_off + 8 * k <= data.len()`.
        unsafe {
            let k0 = _mm512_set1_epi64(key[0] as i64);
            let k1 = _mm512_set1_epi64(key[1] as i64);
            let k2 = _mm512_set1_epi64(key[2] as i64);
            let k3 = _mm512_set1_epi64(key[3] as i64);
            let zero = _mm512_setzero_si512();
            let pad_first = _mm512_set1_epi64(u64::from(crate::PAD_FIRST) as i64);
            let end_bit = _mm512_set1_epi64(crate::END_BIT as i64);
            for (g, digests) in out.iter_mut().enumerate() {
                let ptrs = |byte_off: usize| -> [*const u8; 8] {
                    core::array::from_fn(|l| base_ptr.add((g * 8 + l) * stride + off + byte_off))
                };
                let mut st = [zero; STATE_LANES];
                st[0] = k0;
                st[1] = k1;
                st[2] = k2;
                st[3] = k3;
                if blocks == 0 {
                    // Single block (e.g. LEN == 64: 8 msg words).
                    let msg_words = LEN / 8;
                    let mut w = 0usize;
                    while w + 8 <= msg_words {
                        let cols = load_cols_m512::<8>(ptrs(8 * w));
                        for j in 0..8 {
                            st[4 + w + j] = cols[j];
                        }
                        w += 8;
                    }
                    let rem = msg_words - w;
                    if rem > 0 {
                        let mask = ((1u32 << rem) - 1) as __mmask8;
                        let p = ptrs(8 * w);
                        let rows: [__m512i; 8] = core::array::from_fn(|l| _mm512_maskz_loadu_epi64(mask, p[l].cast()));
                        let cols = transpose8(rows);
                        for j in 0..rem {
                            st[4 + w + j] = cols[j];
                        }
                    }
                    st[tail_words] = _mm512_xor_si512(st[tail_words], pad_first);
                    st[RATE_LANES - 1] = _mm512_xor_si512(st[RATE_LANES - 1], end_bit);
                    let d = permute_digest_m512(st);
                    digests4_m512(d, digests);
                    continue;
                }
                // Block 0: 4 key words + 13 message words (8 + 5).
                let c0 = load_cols_m512::<8>(ptrs(0));
                for j in 0..8 {
                    st[4 + j] = c0[j];
                }
                let c1 = load_cols_m512::<5>(ptrs(64));
                for j in 0..5 {
                    st[12 + j] = c1[j];
                }
                permute_m512(&mut st);

                // Middle full blocks (each 17 message words: 8 + 8 + 1).
                let mut msg_w = 13usize;
                for _ in 1..blocks {
                    let c0 = load_cols_m512::<8>(ptrs(8 * msg_w));
                    for j in 0..8 {
                        st[j] = _mm512_xor_si512(st[j], c0[j]);
                    }
                    let c1 = load_cols_m512::<8>(ptrs(8 * (msg_w + 8)));
                    for j in 0..8 {
                        st[8 + j] = _mm512_xor_si512(st[8 + j], c1[j]);
                    }
                    let c2 = load_cols_m512::<1>(ptrs(8 * (msg_w + 16)));
                    st[16] = _mm512_xor_si512(st[16], c2[0]);
                    permute_m512(&mut st);
                    msg_w += RATE_LANES;
                }

                // Final partial block (`tail_words` message words + padding).
                let mut lane = 0usize;
                while lane + 8 <= tail_words {
                    let cols = load_cols_m512::<8>(ptrs(8 * (msg_w + lane)));
                    for j in 0..8 {
                        st[lane + j] = _mm512_xor_si512(st[lane + j], cols[j]);
                    }
                    lane += 8;
                }
                let rem = tail_words - lane;
                match rem {
                    0 => {}
                    1 => {
                        let cols = load_cols_m512::<1>(ptrs(8 * (msg_w + lane)));
                        st[lane] = _mm512_xor_si512(st[lane], cols[0]);
                    }
                    2 => {
                        let cols = load_cols_m512::<2>(ptrs(8 * (msg_w + lane)));
                        st[lane] = _mm512_xor_si512(st[lane], cols[0]);
                        st[lane + 1] = _mm512_xor_si512(st[lane + 1], cols[1]);
                    }
                    5 => {
                        let cols = load_cols_m512::<5>(ptrs(8 * (msg_w + lane)));
                        for j in 0..5 {
                            st[lane + j] = _mm512_xor_si512(st[lane + j], cols[j]);
                        }
                    }
                    _ => {
                        let mask = ((1u32 << rem) - 1) as __mmask8;
                        let p = ptrs(8 * (msg_w + lane));
                        let rows: [__m512i; 8] = core::array::from_fn(|l| _mm512_maskz_loadu_epi64(mask, p[l].cast()));
                        let cols = transpose8(rows);
                        for j in 0..rem {
                            st[lane + j] = _mm512_xor_si512(st[lane + j], cols[j]);
                        }
                    }
                }
                st[tail_words] = _mm512_xor_si512(st[tail_words], pad_first);
                st[RATE_LANES - 1] = _mm512_xor_si512(st[RATE_LANES - 1], end_bit);
                let d = permute_digest_m512(st);
                digests4_m512(d, digests);
            }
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
