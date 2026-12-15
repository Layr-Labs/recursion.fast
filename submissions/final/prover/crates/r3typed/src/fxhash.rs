use core::hash::{BuildHasherDefault, Hasher};
use std::collections::{HashMap, HashSet};

#[derive(Default)]
pub struct FxHasher {
    hash: u64,
}

const K: u64 = 0x517cc1b727220a95;

impl FxHasher {
    #[inline]
    fn add_to_hash(&mut self, i: u64) {
        self.hash = self.hash.rotate_left(5).bitxor(i).wrapping_mul(K);
    }
}

use core::ops::BitXor;

impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }

    #[inline]
    fn write(&mut self, mut bytes: &[u8]) {
        while bytes.len() >= 8 {
            let v = u64::from_le_bytes(bytes[..8].try_into().unwrap());
            self.add_to_hash(v);
            bytes = &bytes[8..];
        }
        if bytes.len() >= 4 {
            let v = u32::from_le_bytes(bytes[..4].try_into().unwrap()) as u64;
            self.add_to_hash(v);
            bytes = &bytes[4..];
        }
        if bytes.len() >= 2 {
            let v = u16::from_le_bytes(bytes[..2].try_into().unwrap()) as u64;
            self.add_to_hash(v);
            bytes = &bytes[2..];
        }
        if !bytes.is_empty() {
            self.add_to_hash(bytes[0] as u64);
        }
    }

    #[inline]
    fn write_u8(&mut self, i: u8) { self.add_to_hash(i as u64); }
    #[inline]
    fn write_u16(&mut self, i: u16) { self.add_to_hash(i as u64); }
    #[inline]
    fn write_u32(&mut self, i: u32) { self.add_to_hash(i as u64); }
    #[inline]
    fn write_u64(&mut self, i: u64) { self.add_to_hash(i); }
    #[inline]
    fn write_u128(&mut self, i: u128) {
        self.add_to_hash(i as u64);
        self.add_to_hash((i >> 64) as u64);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) { self.add_to_hash(i as u64); }
}

pub type FxBuildHasher = BuildHasherDefault<FxHasher>;
pub type FxHashMap<K, V> = HashMap<K, V, FxBuildHasher>;
pub type FxHashSet<K> = HashSet<K, FxBuildHasher>;
