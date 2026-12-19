//! Independent public signature check for the exact on-disk trace encoding.
use super::{tagged, Hash};
use sha3::{Digest, Keccak256};

fn word(x: &[u8], offset: &mut usize) -> usize {
    let bytes = x[*offset..*offset + 8].try_into().unwrap();
    *offset += 8;
    u64::from_le_bytes(bytes).try_into().unwrap()
}

pub fn check(x: &[u8], vk: &str, step: usize) -> (usize, usize, usize) {
    assert!(x.len() <= 1 << 20);
    let mut off = 0;
    let size = word(x, &mut off);
    assert!(size <= x.len() - off);
    off += size;
    let count = word(x, &mut off);
    let start = off;
    assert!(count <= (x.len() - start) / 40);
    for _ in 0..count {
        let size_q = word(x, &mut off);
        assert!(size_q <= x.len() - off);
        off += size_q;
        assert!(x.len() - off >= 32);
        off += 32;
    }
    // Only the query/answer records are in traceBytes. The number of records is excluded.
    let message = tagged(0x54, &x[start..off], &[]);
    let idx = word(x, &mut off);
    assert!(idx < (1 << 16));
    assert_eq!(idx, if step == 16 { 31 } else { 2 * (step - 1) });
    assert_eq!(x.len() - off, 32 * (133 + 16));
    let mut d = [0u8; 133];
    let mut c = 0u16;
    for i in 0..128 {
        d[i] = (message[i / 4] >> (2 * (i % 4))) & 3;
        c += u16::from(3 - d[i]);
    }
    for i in 0..5 {
        d[128 + i] = ((c >> (2 * i)) & 3) as u8;
    }
    let id = (idx as u64).to_le_bytes();
    let mut leaf = Keccak256::new().chain_update([0x4b]).chain_update(id);
    for (i, digit) in d.into_iter().enumerate() {
        let mut current: Hash = x[off..off + 32].try_into().unwrap();
        off += 32;
        for s in digit..3 {
            current = Keccak256::new()
                .chain_update([0x57])
                .chain_update(id)
                .chain_update([i as u8, s])
                .chain_update(current)
                .finalize()
                .into();
        }
        leaf.update(current);
    }
    let mut root: Hash = leaf.finalize().into();
    for (level, sibling) in x[off..].chunks_exact(32).enumerate() {
        root = if (idx >> level) & 1 == 0 {
            tagged(0x4d, &root, sibling)
        } else {
            tagged(0x4d, sibling, &root)
        };
    }
    assert_eq!(super::hex(&root), vk);
    (idx, count, size)
}
