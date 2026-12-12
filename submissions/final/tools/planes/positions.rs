fn main() {
    let descriptors = fs6::schedule::front_words_b(&fs6::params::PB);
    let wire = fs6::diet::wire_diet_slots();
    assert_eq!(descriptors.len(), wire.len());
    for name in std::env::args().skip(1) {
        let v = std::fs::read(&name).unwrap();
        let n = u64::from_le_bytes(v[..8].try_into().unwrap()) as usize;
        let proof = &v[8..8 + n];
        let mut trials = Vec::new();
        let mut widths = Vec::new();
        for (f, &(offset, width)) in descriptors.iter().zip(&wire) {
            if let Some(f) = f
                && f.query
            {
                let mut nonce = 0_u64;
                for i in 0..width {
                    let b = offset as usize + i;
                    nonce |= (((proof[b / 8] >> (b % 8)) & 1) as u64) << i;
                }
                trials.push(nonce + 1);
                widths.push(width);
            }
        }
        assert_eq!(trials.len(), 3);
        println!(
            "{name} {n} bytes, widths {widths:?}, position trials {trials:?} total {}",
            trials.iter().sum::<u64>()
        );
    }
}
