//! One deterministic generator for this tree's tests, so a SIMD
//! kernel and its scalar oracle see the same stream on every host.
//!
//! Exported normally rather than under `#[cfg(test)]`: integration tests in
//! `pcs`, `keccak_gkr` and `primitives` are separate crates and
//! cannot reach a test-only module.

use crate::field::F128;

/// SplitMix64 with the draws this repo's tests actually need.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self(seed)
    }

    pub fn next_u32(&mut self) -> u32 {
        self.next_u64() as u32
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    pub fn next_u8(&mut self) -> u8 {
        self.next_u32() as u8
    }

    pub fn bit(&mut self) -> bool {
        self.next_u64() & 1 != 0
    }

    pub fn bits(&mut self, n: usize) -> Vec<bool> {
        (0..n).map(|_| self.bit()).collect()
    }

    pub fn ext(&mut self) -> F128 {
        F128::new(self.next_u64(), self.next_u64())
    }

    pub fn ext_vec(&mut self, n: usize) -> Vec<F128> {
        (0..n).map(|_| self.ext()).collect()
    }
}
