//! Check the packet ordering independently of all batched Keccak and pair helpers.
use keccak256::{LANES, TRIM_BIP224, TRIM_LABEL228, WindowRows, distinct_query_237, hash, hash_windows, hash_windows_distinct32};

fn scalar(key: &[u8; 32], rows: &[u64], trim: bool, aligned: bool) -> [u8; 32] {
    if rows.len() == 32 {
        let mut image = [0u8; 32 + 237];
        image[..32].copy_from_slice(key);
        if aligned {
            for (out, &word) in image[32..256].chunks_exact_mut(8).zip(&rows[4..]) {
                out.copy_from_slice(&word.to_le_bytes());
            }
            return hash(&image[..256]);
        }
        image[32..].copy_from_slice(&distinct_query_237(rows));
        return hash(&image);
    }
    let mut image = [0u8; 96];
    image[..32].copy_from_slice(key);
    for (out, child) in image[32..].chunks_exact_mut(32).zip(rows.chunks_exact(rows.len() / 2)) {
        out.copy_from_slice(&scalar(key, child, trim, aligned));
        if trim {
            out[24..27].fill(0);
            if TRIM_BIP224 {
                out[27] = 0;
            } else if TRIM_LABEL228 {
                out[27] &= 0xf0;
            }
        }
    }
    if trim && TRIM_BIP224 {
        let level = (rows.len() / 32).ilog2() - 1;
        let mut tagged = image.to_vec();
        if level % 2 == 0 {
            tagged.push(1);
        } else {
            tagged.extend_from_slice(&[2, 2]);
        }
        return hash(&tagged);
    }
    hash(&image)
}

#[test]
fn projected_quartets_match_scalar_trees() {
    if LANES < 2 {
        return;
    }
    let key = core::array::from_fn(|i| (53 * i + 17) as u8);
    for depth in [5, 6, 7] {
        let n = 2 * LANES;
        let words = 32 << depth;
        let data: Vec<u64> = (0..=n * words)
            .map(|i| (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left((i & 63) as u32))
            .collect();
        let rows = &data[1..];
        for trim in [false, true] {
            let mut roots = vec![[0u8; 32]; n];
            assert!(hash_windows_distinct32(&key, rows, depth, trim, &mut roots));
            for (j, row_group) in rows.chunks_exact(words).enumerate() {
                assert_eq!(roots[j], scalar(&key, row_group, trim, false), "projected depth={depth} trim={trim} root={j}");
            }
            assert!(!hash_windows_distinct32(&key, &rows[1..], depth, trim, &mut roots));
            let mut bytes = vec![0u8];
            for word in rows {
                bytes.extend_from_slice(&word.to_le_bytes());
            }
            if trim && TRIM_BIP224 {
                // Raw leaves in this mode need an extra tag. Both fast paths must decline.
                let before = roots.clone();
                assert!(!hash_windows(&key, WindowRows::Aligned28, &bytes[1..], depth, trim, &mut roots));
                assert!(!hash_windows(&key, WindowRows::Packed28, &bytes[1..1 + rows.len() * 7], depth, trim, &mut roots));
                assert_eq!(before, roots);
                continue;
            }
            assert!(hash_windows(&key, WindowRows::Aligned28, &bytes[1..], depth, trim, &mut roots));
            for (j, row_group) in rows.chunks_exact(words).enumerate() {
                assert_eq!(roots[j], scalar(&key, row_group, trim, true), "aligned depth={depth} trim={trim} root={j}");
            }
            let mut packed = vec![0x44u8; 3];
            for row in bytes[1..].chunks_exact(256) {
                packed.extend_from_slice(&row[32..]);
            }
            let mut check = vec![[0x5cu8; 32]; n + 2];
            assert!(!hash_windows(&key, WindowRows::Packed28, &packed[4..], depth, trim, &mut check[1..=n]));
            assert!(check.iter().all(|x| *x == [0x5c; 32]));
            assert!(hash_windows(&key, WindowRows::Packed28, &packed[3..], depth, trim, &mut check[1..=n]));
            assert_eq!(&check[1..=n], roots.as_slice(), "packed depth={depth} trim={trim}");
            assert_eq!(check[0], [0x5c; 32]);
            assert_eq!(check[n + 1], [0x5c; 32]);
        }
    }
}
