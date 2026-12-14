#![cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]

use keccak256::{hash, hash_packed43};

#[test]
fn packed_rows_match_scalar_images() {
    let mut state = 0x7bb2a13f51195351u64;
    let mut bytes = |count: usize| -> Vec<u8> {
        (0..count).map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state as u8
        }).collect()
    };
    for count in [0, 8, 16, 24, 256, 512] {
        let key: [u8; 32] = bytes(32).try_into().unwrap();
        let data = bytes(344 * count + 5);
        let rows = &data[5..];
        let mut digests = vec![[0u8; 32]; count];
        hash_packed43(&key, rows, &mut digests);
        for (input, digest) in rows.chunks_exact(344).zip(digests) {
            let mut image = key.to_vec();
            image.extend_from_slice(&[0; 24]);
            image.extend_from_slice(input);
            assert_eq!(digest, hash(&image));
        }
    }
}
