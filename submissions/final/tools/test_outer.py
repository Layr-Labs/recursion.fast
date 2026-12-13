"""Emit a Rust test of both bucket widths, compiled once for each CPU tier."""
from pathlib import Path


crates = Path(__file__).resolve().parents[1] / 'prover' / 'crates'
verifier = (crates / 'verifier/src/keccak.rs').read_text()
source = crates / 'keccak_gkr/src'
print('''
extern crate self as primitives;
extern crate self as verifier;
pub mod field {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct F128(pub u128);
    impl F128 { pub const ZERO: Self = Self(0); }
    impl std::ops::AddAssign for F128 {
        fn add_assign(&mut self, other: Self) { self.0 ^= other.0; }
    }
}
pub mod keccak {
    const STATE_LANES: usize = 25;
''')
print(verifier[verifier.index('const PACK_BITS:'):verifier.index('/// A batch:')])
print('''
}
mod kernels { pub const PACKS: usize = 32; }
mod witness {
    pub const BLOCK_WORDS: usize = 8;
    pub fn words(block: &[u64], position: usize) -> &[u64; BLOCK_WORDS] {
        block[8 * position..].first_chunk().unwrap()
    }
}
mod rmfe {
''')
embedding = (source / 'rmfe.rs').read_text()
print(embedding[embedding.index('use verifier::'):embedding.index('    #[cfg(test)]')])
print('''
    }
}
mod prover {
    pub const PART: usize = if cfg!(target_feature="avx512f") { 32 } else { 8 };
    pub const PART_WORDS: usize = 3 * PART / 4;
    #[derive(Clone, Copy)]
    pub struct Part(pub [u64; PART_WORDS]);
}
mod products_outer {
''')
print((source / 'products_outer.rs').read_text())
print('''
}
use field::F128;
use keccak::{BITS, PRODUCT_BITS, RMFE_EMBED};
use kernels::PACKS;
use prover::{PART, PART_WORDS, Part};

fn embed(input: u16) -> u64 {
    (0..16).filter(|bit| input >> bit & 1 != 0)
        .fold(0, |result, bit| result ^ u64::from(RMFE_EMBED[bit]))
}

fn multiply(left: u64, right: u64) -> u64 {
    (0..24).filter(|bit| right >> bit & 1 != 0)
        .fold(0, |result, bit| result ^ (left << bit))
}

fn main() {
    assert_eq!(rmfe::RMFE.emb, RMFE_EMBED);
    for input in 0..=u16::MAX {
        assert_eq!(embed(input), u64::from(rmfe::RMFE.embed(input)));
    }
    let mut random = 0xd200d71bf78f3101u64;
    let mut next = || {
        random ^= random << 13;
        random ^= random >> 7;
        random ^= random << 17;
        random
    };
    let mut parts = vec![[Part([0; PART_WORDS]); BITS]; PACKS / PART];
    let mut block = vec![0u64; BITS * 8];
    for trial in 0..20 {
        for (index, word) in block.iter_mut().enumerate() {
            let position = index / 8;
            *word = match trial {
                0 => 0,
                1 => u64::MAX,
                2 => {
                    let pair = (position % 64) * 4 + index % 4;
                    let value = match position / 64 % 5 {
                        1 => 1u64 << (pair / 16),
                        2 => 1u64 << (pair % 16),
                        _ => 0,
                    };
                    value * 0x0001000100010001
                }
                3 => 0x0001000100010001 << (position % 16),
                _ => next(),
            };
        }
        products_outer::block_payloads(&block, &mut parts);
        let mut observed = vec![F128::ZERO; PACKS * 48];
        let mut expected = vec![[F128::ZERO; PRODUCT_BITS]; PACKS];
        for position in 0..BITS {
            let weight = F128((u128::from(next()) << 64) | u128::from(next()));
            for (pack, coefficients) in expected.iter_mut().enumerate() {
                let input = |delta: usize| {
                    let lane = position / 320 * 5 + (position / 64 + delta) % 5;
                    let word = block[(lane * 64 + position % 64) * 8 + pack / 4];
                    embed((word >> (16 * (pack % 4))) as u16)
                };
                let product = multiply(input(0), embed(u16::MAX)) ^ multiply(input(1) ^ embed(u16::MAX), input(2));
                for (bit, coefficient) in coefficients.iter_mut().enumerate() {
                    if product >> bit & 1 != 0 { *coefficient += weight; }
                }
            }
            for (bit, value) in observed.iter_mut().enumerate() {
                let word = parts[bit / 64 / PART_WORDS][position].0[bit / 64 % PART_WORDS];
                if word >> (bit % 64) & 1 != 0 { *value += weight; }
            }
        }
        assert_eq!(products_outer::coefficients(&observed), expected, "trial {trial}");
    }
    println!("{PART} packs per part, 20 weighted blocks matched, all 47 coefficients");
}
''')
