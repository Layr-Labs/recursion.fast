//! Complement the scalar differential in quartet.rs. Place alongside that test.
//! cargo test --release -p keccak256 --test quartet_edges -- --nocapture
use keccak256::{LANES, WindowRows, hash_windows, hash_windows_distinct32};

const DEPTH: usize = 6;
const ROWS: usize = 1 << DEPTH;
const WORDS: usize = 32 * ROWS;
const KEY: [u8; 32] = [0x97; 32];
const SENTINEL: [u8; 32] = [0xc7; 32];

#[test]
fn declined_inputs_preserve_output() {
    eprintln!("Keccak packet lanes = {LANES}");
    let words = vec![0u64; (LANES+1)*WORDS+1];
    let bytes = vec![0u8; (LANES+1)*WORDS*8+1];
    for (depth, count, nwords, nbytes) in [
        (DEPTH, 0, 0, 0),
        (DEPTH, LANES-1, (LANES-1)*WORDS, (LANES-1)*WORDS*8),
        (DEPTH, LANES+1, (LANES+1)*WORDS, (LANES+1)*WORDS*8),
        (DEPTH, LANES, LANES*WORDS-1, LANES*WORDS*8-1),
        (DEPTH, LANES, LANES*WORDS+1, LANES*WORDS*8+1),
        (4, LANES, LANES*WORDS/4, LANES*WORDS*2),
        (8, LANES, LANES*WORDS, LANES*WORDS*8),
        (usize::MAX, LANES, 0, 0),
    ] {
        let mut out = vec![SENTINEL; count+2];
        for trim in [false, true] {
            assert!(!hash_windows_distinct32(&KEY, &words[..nwords], depth, trim, &mut out[1..=count]));
            assert!(out.iter().all(|x| x == &SENTINEL));
            assert!(!hash_windows(&KEY, WindowRows::Aligned28, &bytes[..nbytes], depth, trim, &mut out[1..=count]));
            assert!(out.iter().all(|x| x == &SENTINEL));
        }
    }
}

fn roots(words: &[u64], projected: bool, trim: bool) -> Vec<[u8; 32]> {
    let n = words.len()/WORDS;
    assert_eq!(n*WORDS, words.len());
    let mut out = vec![SENTINEL; n+2];
    let accepted = if projected {
        hash_windows_distinct32(&KEY, words, DEPTH, trim, &mut out[1..=n])
    } else {
        let mut bytes = vec![0xf9; 3];
        for &w in words {
            bytes.extend_from_slice(&w.to_le_bytes());
        }
        hash_windows(&KEY, WindowRows::Aligned28, &bytes[3..], DEPTH, trim, &mut out[1..=n])
    };
    assert_eq!(accepted, LANES >= 2);
    assert_eq!(out[0], SENTINEL);
    assert_eq!(out[n+1], SENTINEL);
    if LANES < 2 {
        assert!(out.iter().all(|x| x == &SENTINEL));
    }
    out[1..=n].to_vec()
}

#[test]
fn packet_boundaries_pads_and_folded_columns() {
    let n = 3*LANES;
    let words: Vec<_> = (0..n*WORDS).map(|i| (i as u64).wrapping_mul(0xf1e2_d3c4_b5a6_9789)).collect();
    for projected in [false, true] {
        for trim in [false, true] {
            let base = roots(&words, projected, trim);
            if LANES < 2 {
                continue;
            }
            let packets = words.chunks_exact(LANES*WORDS)
                .flat_map(|chunk| roots(chunk, projected, trim))
                .collect::<Vec<_>>();
            assert_eq!(packets, base, "independent groups must concatenate");

            let mut same = words.clone();
            for row in same.chunks_exact_mut(32) {
                if projected {
                    // XOR of the two halves is unchanged.
                    for col in [6, 7, 8, 10, 12] {
                        row[col] ^= 0xaabb_ccdd_aabb_ccdd;
                    }
                } else {
                    row[..4].fill(u64::MAX);
                }
            }
            assert_eq!(roots(&same, projected, trim), base, "non-authenticated changes leaked");
            // Last child of a packet, first child of the next one, and
            // the last complete row in the buffer. Only its own root may change.
            for (j, which_row, col) in [(LANES-1, ROWS-1, 6), (LANES, 0, 4), (n-1, ROWS-1, 31)] {
                let offset = j*WORDS + which_row*32 + col;
                same[offset] ^= 1 << 63;
                let changed = roots(&same, projected, trim);
                same[offset] ^= 1 << 63;
                for (k, (before, after)) in base.iter().zip(changed).enumerate() {
                    assert_eq!(*before != after, k == j, "root={k} touched={j} trim={trim} projected={projected}");
                }
            }
        }
    }
}
