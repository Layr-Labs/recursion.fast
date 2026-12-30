//! Standalone Ethereum Keccak reference for 16 exact 4 MiB steps. No challenge code.
mod signature;
use sha3::{Digest, Keccak256};
use std::path::Path;
type Hash = [u8; 32];
const N: usize = 131072;

fn tagged(tag: u8, left: &[u8], right: &[u8]) -> Hash {
    Keccak256::new()
        .chain_update([tag])
        .chain_update(left)
        .chain_update(right)
        .finalize()
        .into()
}
fn hex(h: &Hash) -> String {
    use std::fmt::Write;
    h.iter().fold(String::new(), |mut t, b| {
        write!(t, "{b:02x}").unwrap();
        t
    })
}
fn data_root(data: &[u8]) -> (Hash, usize) {
    assert_eq!(data.len(), 32 * N);
    let mut digests: Vec<Hash> = data
        .chunks_exact(32)
        .map(|b| tagged(0x48, b, &[]))
        .collect();
    let mut count = digests.len();
    while digests.len() > 1 {
        assert_eq!(digests.len() % 2, 0);
        let half = digests.len() / 2;
        for j in 0..half {
            digests[j] = tagged(0x44, &digests[2 * j], &digests[2 * j + 1]);
        }
        digests.truncate(half);
        count += half;
    }
    assert_eq!(count, 2 * N - 1);
    (digests[0], count)
}
fn expand(line: &str) -> Vec<u8> {
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    assert_eq!(line.len(), 64);
    let mut shake = sha3::Shake256::default();
    shake.update(b"recursion.fast/leaf-data/v1");
    for i in (0..64).step_by(2) {
        shake.update(&[u8::from_str_radix(&line[i..i + 2], 16).unwrap()]);
    }
    let mut bytes = vec![0; N * 32];
    shake.finalize_xof().read(&mut bytes);
    bytes
}
fn main() {
    assert_eq!(
        hex(&Keccak256::digest([]).into()),
        "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
    );
    let dir = std::env::args().nth(1).unwrap();
    let root = Path::new(&dir);
    let text = std::fs::read_to_string(root.join("statements")).unwrap();
    let stmts: Vec<_> = text.lines().collect();
    assert_eq!(stmts.len(), 16);
    let seed_text = std::fs::read_to_string(root.join("leaf-seeds")).ok();
    let seeds: Vec<_> = seed_text.as_deref().unwrap_or("").lines().collect();
    assert!(seeds.is_empty() || seeds.len() == 16);
    let vk = std::fs::read_to_string(root.join("vk.hex")).unwrap();
    for step in 1..=16 {
        let raw = std::fs::read(root.join(format!("out{step}.signed"))).unwrap();
        let (id, n, size) = signature::check(&raw, vk.trim(), step);
        if step == 1 {
            assert_eq!(hex(&raw[96..128].try_into().unwrap()), vk.trim());
        }
        eprintln!(
            "step {step:2}: signature {id:2}, records {n:4}, proof {size} B, signed {} B",
            raw.len()
        );
    }
    eprintln!("All 16 public trace signatures verified.");
    if std::env::args().nth(2).as_deref() == Some("--signatures-only") {
        return;
    }
    let mut prev = [0; 32];
    let mut total = 0;
    println!("step,outputs,data_root,leaf_statement,folded_statement");
    for (i, expected) in stmts.into_iter().enumerate() {
        let path = root.join(format!("{i}.bin"));
        let payload = if seeds.is_empty() {
            std::fs::read(&path).unwrap()
        } else {
            let x = expand(seeds[i]);
            if path.exists() {
                assert!(x == std::fs::read(&path).unwrap());
            }
            x
        };
        let (h, n) = data_root(&payload);
        total += n;
        let leaf = tagged(0x4c, &h, &(N as u64).to_le_bytes());
        let folded = if i == 0 {
            leaf
        } else {
            tagged(0x4e, &prev, &leaf)
        };
        assert_eq!(hex(&folded), expected);
        if i < 15 {
            let file = std::fs::read(root.join(format!("out{}.signed", i + 1))).unwrap();
            let len = u64::from_le_bytes(file[0..8].try_into().unwrap()) as usize;
            let pi = &file[8..8 + len];
            assert_eq!(&pi[24..56], &h);
            if i > 0 {
                assert_eq!(&pi[56..88], &prev);
            }
        }
        println!(
            "{},{},{},{},{}",
            i + 1,
            n,
            hex(&h),
            hex(&leaf),
            hex(&folded)
        );
        prev = folded;
    }
    assert_eq!(total, 4194288);
    eprintln!("RustCrypto Keccak256 verified {total} data-tree outputs and 16 folded statements.");
}
