use std::{fs, path::PathBuf};

fn main() {
    let args: Vec<_> = std::env::args_os().collect();
    let input = PathBuf::from(&args[1]);
    let output = PathBuf::from(&args[2]);
    fs::create_dir_all(&output).unwrap();
    let meta = fs::read_to_string(input.join("meta.txt")).unwrap();
    let digest = |name: &str| {
        let hex = meta.lines().find_map(|l| l.strip_prefix(&format!("{name} "))).unwrap();
        std::array::from_fn(|i| u8::from_str_radix(&hex[2*i..2*i+2], 16).unwrap())
    };
    let (vk, c, key) = (digest("vk"), digest("c"), digest("key"));
    let signed = fs::read(input.join("full6.signed")).unwrap();
    let wire = refv::format::from_file(&signed).unwrap().pi;
    let shape = refv::shape::for_pi(&refv::shape::active(), &wire);
    let front = fs6::params::PB_COMPACT_SHORT_FRONT;
    // Coordinates from the external structural replay of the specific sample.
    let paths = args[3..].iter().map(|s| s.to_str().unwrap().parse::<usize>().unwrap()).collect::<Vec<_>>();
    assert_eq!(paths.len(),3);
    let mut cases = vec![("first-row".to_owned(), front, 1),("last-byte".to_owned(),wire.len()-1,1),
        ("nonce".to_owned(), 1, 1),("nonce-tail".to_owned(),front-1,128)];
    for (i,off) in paths.into_iter().enumerate() {
        for (tag,delta,bit) in [("row",1,1),("first",0,1),("nibble",22,8),("next",22,16),("second",23,1)] {
            cases.push((format!("level-{i}-{tag}"), if tag=="row"{off-delta}else{off+delta}, bit));
        }
    }
    for (name,index,bit) in cases {
        let mut changed = wire.clone();
        changed[index] ^= bit;
        let result = refv::full::resign_full(&shape, &vk, &c, &changed, &key, 7);
        assert!(refv::full::verify_full_file(&shape, &vk, &c, &result, Some(&key), "all").is_err());
        println!("rejected {name} @ {index} mask {bit}");
        fs::write(output.join(name), result).unwrap();
    }
}
