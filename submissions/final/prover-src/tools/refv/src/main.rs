//! `refv verify --shape p18|p17 --vk HEX --c HEX [--key HEX] FILE` — accept or reject a signed proof file.
//! `refv kat --shape t15|p18|p17 --out DIR [--seed N]` — write the honest fixture, its checkpoints and the tamper set.

use refv::{Part, hex, shape, unhex32};
use std::fmt::Write as _;

fn arg(args: &[String], name: &str) -> Option<String> {
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1).cloned())
}

/// Dev: `ShortFrontBDef.frontSpec` and its size constants for this build's shape-B schedule, from
/// `fs6::diet::wire_diet_layout` (the table the Lean decoder must carry): `(4, c)` a header constant, `(0, n)` `n`
/// kept data words, `(1, n)` `n` zero words (grind-0 nonces), `(3, w)` a nonce of `w` bits.
fn front_spec() {
    use fs6::diet::WireWord;
    let l = fs6::diet::wire_diet_layout();
    // a copy names its source by kept-data-word index (Lean `frontSpec` tag 2, `fs6::kat::wire_diet_runs`)
    let mut data_idx = vec![usize::MAX; l.len()];
    let mut n_data = 0usize;
    for (k, w) in l.iter().enumerate() {
        if *w == WireWord::Data {
            data_idx[k] = n_data;
            n_data += 1;
        }
    }
    let mut spec: Vec<(u64, u64)> = Vec::new();
    for w in &l {
        match *w {
            WireWord::Const(c) => spec.push((4, c)),
            WireWord::Data => match spec.last_mut() {
                Some((0, n)) => *n += 1,
                _ => spec.push((0, 1)),
            },
            WireWord::Zero | WireWord::Nonce(0) => match spec.last_mut() {
                Some((1, n)) => *n += 1,
                _ => spec.push((1, 1)),
            },
            WireWord::Copy(src) => spec.push((2, data_idx[src] as u64)),
            WireWord::Nonce(b) => spec.push((3, b as u64)),
        }
    }
    let data = l.iter().filter(|w| **w == WireWord::Data).count();
    let bits: usize = l.iter().map(|w| if let WireWord::Nonce(b) = w { *b } else { 0 }).sum();
    let main = bits - fs6::diet::WIRE_HDR_NONCE_BITS;
    let short = fs6::diet::wire_diet_len();
    println!("logicalFrontB {}", 8 * l.len());
    println!("shortFrontBytes {short}");
    println!("denseWordsB {}", l.len());
    println!("wireDataWordsB {data}");
    println!("wireDataBytesB {}", 8 * data);
    println!("wireDataEndB {}", 8 + 8 * data);
    println!("wireMainNonceBitsB {main}");
    println!("wireNonceBitsB {bits}");
    println!("wirePadBitsB {}", 8 * short - 8 * (8 + 8 * data) - main);
    // the logical front word of each level's cap (`capFrontWord`)
    let sh = &fs6::params::PB;
    let mut w = sh.hdr_len() / 8;
    for (_, items) in fs6::schedule::fixed_parts_b(sh) {
        for it in items {
            use fs6::schedule::Item::*;
            match it {
                E(n) => w += 2 * n,
                K(n) => w += n,
                Cap(i) => {
                    println!("capFrontWord {i} {w}");
                    w += sh.levels[i].cap_bytes() / 8;
                }
                G(_) => w += 1,
                D(_) | B | Open(_) => {}
            }
        }
    }
    println!("frontSpec entries {}", spec.len());
    println!("def frontSpec : Array (Nat × Nat) := #[");
    for (k, row) in spec.chunks(10).enumerate() {
        let line: Vec<String> = row.iter().map(|(t, a)| format!("({t}, {a})")).collect();
        println!("  {}{}", line.join(", "), if 10 * (k + 1) < spec.len() { "," } else { "" });
    }
    println!("]");
}

/// Dev: where each item of shape B's schedule sits: `part index item | logical front word | wire bit offset, width`
/// (`fs6::diet::wire_diet_slots`: width 64 a kept data word, 65 a constant, 0 a zero word, else a nonce field), for
/// tamper controls on a wire proof (`E(n)` items: their first word).
fn front_items() {
    let sh = &fs6::params::PB;
    let slots = fs6::diet::wire_diet_slots();
    let mut w = sh.hdr_len() / 8;
    for (name, items) in fs6::schedule::fixed_parts_b(sh) {
        for (k, it) in items.iter().enumerate() {
            use fs6::schedule::Item::*;
            let n = match *it {
                E(n) => 2 * n,
                K(n) => n,
                Cap(i) => sh.levels[i].cap_bytes() / 8,
                G(_) => 1,
                D(_) | B | Open(_) => 0,
            };
            if n > 0 {
                println!("{name} {k} {it:?} | word {w} | wire bit {} width {}", slots[w].0, slots[w].1);
            }
            w += n;
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    // R9: the default is the build's shape (`p18`, or `p17` in a `refv/p17` build)
    let sh = shape::by_name(&arg(&args, "--shape").unwrap_or(shape::active().name.to_ascii_lowercase())).expect("--shape p18|p17|t15");
    // R9: the verifier's layout, `C_rec` window and sponge rows are compiled for the build's shape: `P18`/`P17` other
    // than it is a usage error (refv's own `kat` generator and `T15` run at any shape)
    if args.get(1).is_some_and(|m| m != "kat") && sh.name != "T15" && sh.name != shape::active().name {
        eprintln!("refv: --shape {} in a {} build (build refv with feature p17 for P17)", sh.name, shape::active().name);
        std::process::exit(2);
    }
    if refv::chain::frozen() && args.get(1).is_some_and(|m| m != "verify-front") {
        eprintln!("refv: REFV_FROZEN is a dev control of verify-front only");
        std::process::exit(2);
    }
    match args.get(1).map(String::as_str) {
        Some("front-spec") => front_spec(),
        Some("front-items") => front_items(),
        Some("verify") => {
            let vk = unhex32(&arg(&args, "--vk").expect("--vk")).expect("vk hex");
            let c = unhex32(&arg(&args, "--c").expect("--c")).expect("c hex");
            let key = arg(&args, "--key").map(|k| unhex32(&k).expect("key hex"));
            let file = std::fs::read(args.last().unwrap()).expect("read file");
            match refv::vs::verify_file(&sh, &vk, &c, &file, key.as_ref()) {
                Ok(r) => println!("ACCEPT queries {} body {}", r.queries, r.total().body),
                Err(e) => {
                    println!("REJECT {e}");
                    std::process::exit(1);
                }
            }
        }
        Some("kat") => {
            let out = std::path::PathBuf::from(arg(&args, "--out").expect("--out DIR"));
            let seed: u64 = arg(&args, "--seed").map_or(1, |s| s.parse().unwrap());
            std::fs::create_dir_all(&out).unwrap();
            let t = std::time::Instant::now();
            let cfg = refv::prover::Cfg::new(sh.clone(), seed);
            let kat = refv::prover::prove(&cfg);
            eprintln!("proved in {:.1} s", t.elapsed().as_secs_f64());
            let rep = refv::vs::verify_file(&sh, &kat.vk, &kat.c, &kat.file, Some(&cfg.key)).expect("honest KAT accepted");
            let name = sh.name.to_ascii_lowercase();
            std::fs::write(out.join(format!("{name}.signed")), &kat.file).unwrap();
            std::fs::write(out.join(format!("{name}.json")), checkpoints_json(&sh, &cfg, &kat, &rep)).unwrap();
            println!("{}", checkpoints_json(&sh, &cfg, &kat, &rep));
            if args.iter().any(|a| a == "--tampers") {
                // Kind P tampers: one file each, and a manifest of the rejection V_S must give.
                let mut manifest = String::new();
                for (k, (t, want)) in refv::prover::tamper_set(&sh).into_iter().enumerate() {
                    let mut tc = cfg.clone();
                    tc.tamper = Some(t);
                    let tk = refv::prover::prove(&tc);
                    let got = refv::vs::verify_file(&sh, &tk.vk, &tk.c, &tk.file, Some(&cfg.key)).err();
                    assert_eq!(got.as_ref(), Some(&want), "tamper {t:?}");
                    let f = format!("{name}-tamper-{k:02}.signed");
                    std::fs::write(out.join(&f), &tk.file).unwrap();
                    let _ = writeln!(manifest, "{f}\t{t:?}\t{want:?}");
                }
                std::fs::write(out.join(format!("{name}-tampers.tsv")), manifest).unwrap();
            }
        }
        Some("verify-full") => {
            let vk = unhex32(&arg(&args, "--vk").expect("--vk")).expect("vk hex");
            let c = unhex32(&arg(&args, "--c").expect("--c")).expect("c hex");
            let key = arg(&args, "--key").map(|k| unhex32(&k).expect("key hex"));
            let parts = arg(&args, "--parts").unwrap_or("all".into());
            let file = std::fs::read(args.last().unwrap()).expect("read file");
            match refv::full::verify_full_file(&sh, &vk, &c, &file, key.as_ref(), &parts) {
                Ok(r) => println!("ACCEPT queries {} claims {} body {}", r.queries, r.claims, r.total().body),
                Err(e) => {
                    println!("REJECT {e}");
                    std::process::exit(1);
                }
            }
        }
        Some("verify-front") => {
            // dev: shape B's front up to the end of `--parts` (default `sponge`), the openings not walked
            let vk = unhex32(&arg(&args, "--vk").expect("--vk")).expect("vk hex");
            let c = unhex32(&arg(&args, "--c").expect("--c")).expect("c hex");
            let key = arg(&args, "--key").map(|k| unhex32(&k).expect("key hex"));
            let parts = arg(&args, "--parts").unwrap_or("sponge".into());
            let file = std::fs::read(args.last().unwrap()).expect("read file");
            match refv::full::verify_front_file(&sh, &vk, &c, &file, key.as_ref(), &parts) {
                // `REFV_FROZEN` (dev control, the trace's queries not compared) is never reported as `FRONT-OK`
                Ok((body, queries, deferred, claims)) => println!("{} parts {parts} body {body} queries {queries} deferred {deferred} claims {claims}", if refv::chain::frozen() { "FRONT-FROZEN" } else { "FRONT-OK" }),
                Err(e) => {
                    // RF8: the schedule item the sponge core's walk was at (empty before it)
                    let at = refv::sponge::WHERE.lock().unwrap().clone();
                    println!("REJECT {e}{}", if at.is_empty() { String::new() } else { format!(" | walk at: {at}") });
                    std::process::exit(1);
                }
            }
        }
        Some("schedule-check") => match refv::full::schedule_check() {
            // RF8 dev: the walk's reads and draws (from DESIGN-RF8 §2) against `fs6::schedule::fixed_parts_b`, no proof
            Ok((tokens, body, queries)) => println!("SCHEDULE-MATCH tokens {tokens} body {body} queries {queries} (walk = fs6::schedule::fixed_parts_b up to 6.5)"),
            Err(e) => {
                println!("SCHEDULE-DIFFER {e}");
                std::process::exit(1);
            }
        },
        Some("kat-full") => kat_full(&sh, &args),
        Some("kat-codec") => kat_codec(&args),
        Some("kat-slack") => kat_slack(&args),
        _ => {
            eprintln!("usage: refv verify|verify-full|kat|kat-full …");
            std::process::exit(2);
        }
    }
}

fn checkpoints_json(sh: &shape::Shape, cfg: &refv::prover::Cfg, kat: &refv::prover::Kat, r: &refv::vs::Report) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "{{\n  \"shape\": \"{}\", \"seed\": {}, \"sign_seed\": {},", sh.name, cfg.seed, cfg.sign_seed);
    let _ = writeln!(s, "  \"oracle_key\": \"{}\", \"vk\": \"{}\", \"c\": \"{}\", \"h\": \"{}\",", hex(&cfg.key), hex(&kat.vk), hex(&kat.c), hex(&kat.h));
    let _ = writeln!(
        s,
        "  \"pi_len\": {}, \"trace_len\": {}, \"file_len\": {}, \"file_keccak\": \"{}\",",
        kat.pi.len(),
        kat.trace.len(),
        kat.file.len(),
        hex(&refv::keccak::keccak256(&kat.file))
    );
    let _ = writeln!(s, "  \"y0\": [{}, {}], \"lambda0\": [{}, {}],", r.y0.c0, r.y0.c1, r.lambda0.c0, r.lambda0.c1);
    let _ = writeln!(s, "  \"parts\": [");
    let n = r.checkpoints.len();
    for (k, cp) in r.checkpoints.iter().enumerate() {
        let st = r.stats.get(&cp.part).cloned().unwrap_or_default();
        let _ = writeln!(
            s,
            "    {{\"part\": \"{}\", \"body\": {}, \"queries\": {}, \"nonces\": {}, \"draws\": {}, \"binds\": {}, \"body_end\": {}, \"queries_end\": {}, \"st\": \"{}\"}}{}",
            cp.part,
            if cp.part == Part::Seed { 0 } else { st.body },
            st.queries,
            st.nonces,
            st.draws,
            st.binds,
            cp.body_end,
            cp.queries_end,
            hex(&cp.st),
            if k + 1 < n { "," } else { "" }
        );
    }
    let _ = writeln!(s, "  ],");
    let pos: Vec<String> = r.trail.positions.iter().map(|p| format!("{p:?}")).collect();
    let _ = writeln!(s, "  \"positions\": [{}]\n}}", pos.join(", "));
    s
}

/// `refv kat-full --in DIR --out DIR`: the honest full proof `DIR/full6.signed` (+ `meta.txt`, `lvm6-prover full6`)
/// checked, copied, and one byte tamper per message class of every part (trace re-derived, re-signed), each with the
/// rejection `V_S` gives; `full-tampers.tsv` lists them.
fn kat_full(sh: &shape::Shape, args: &[String]) {
    use fs6::schedule::Item;
    // R9: the full `V_S` reads the build's layout and `C_rec` window, so it runs at the build's shape only
    assert_eq!(sh.name, shape::active().name, "kat-full runs at this build's shape (refv/p17 for P17)");
    let din = std::path::PathBuf::from(arg(args, "--in").expect("--in DIR"));
    let out = std::path::PathBuf::from(arg(args, "--out").expect("--out DIR"));
    std::fs::create_dir_all(&out).unwrap();
    let meta = std::fs::read_to_string(din.join("meta.txt")).expect("meta.txt");
    let field = |k: &str| meta.lines().find_map(|l| l.strip_prefix(&format!("{k} "))).map(str::to_string).expect("meta field");
    let (vk, c, key) = (unhex32(&field("vk")).unwrap(), unhex32(&field("c")).unwrap(), unhex32(&field("key")).unwrap());
    let file = std::fs::read(din.join("full6.signed")).expect("full6.signed");
    // P17F: the shape the proof is at (its `HDR` magic)
    let sh = &shape::for_pi(sh, &refv::format::from_file(&file).expect("file").pi);
    let rep = refv::full::verify_full_file(sh, &vk, &c, &file, Some(&key), "all").expect("honest full proof accepted");
    std::fs::write(out.join("full.signed"), &file).unwrap();
    let pi = refv::format::from_file(&file).unwrap().pi;
    // L6: a CompactB proof's tampers are made on its logical form (the item map's offsets; the short front's nonce
    // bytes re-expanded), which `V_S` reads as is
    // L9 DIET: the logical form with the solved derived scalars (`refv::full::logical_of`)
    let pi = if fs6::params::compact_len_ok(pi.len()) {
        refv::full::logical_of(sh, &vk, &c, &file, Some(&key)).expect("a compact proof's logical form")
    } else {
        pi
    };
    let mut info = String::new();
    // R7: the mode from `HDR.b` (lane 1), and the circuit `Q` the proof is for (`$LVM6_Q_BLOB`'s Keccak-256, or the stub)
    let mode = if pi[8] == 1 { "node" } else { "leaf" };
    let q = std::env::var_os("LVM6_Q_BLOB").map_or("stub".to_string(), |p| hex(&refv::keccak::keccak256(&std::fs::read(&p).expect("LVM6_Q_BLOB"))));
    let _ = writeln!(info, "{{\n  \"shape\": \"{}\", \"mode\": \"{mode}\", \"q_blob_keccak\": \"{q}\", \"oracle_key\": \"{}\", \"vk\": \"{}\", \"c\": \"{}\",", sh.name, hex(&key), hex(&vk), hex(&c));
    let _ = writeln!(info, "  \"pi_len\": {}, \"queries\": {}, \"claims\": {}, \"file_len\": {}, \"file_keccak\": \"{}\",", pi.len(), rep.queries, rep.claims, file.len(), hex(&refv::keccak::keccak256(&file)));
    let _ = writeln!(info, "  \"parts\": [");
    let n = rep.checkpoints.len();
    for (k, cp) in rep.checkpoints.iter().enumerate() {
        let st = rep.stats.get(&cp.part).cloned().unwrap_or_default();
        let _ = writeln!(info, "    {{\"part\": \"{}\", \"body\": {}, \"queries\": {}, \"nonces\": {}, \"binds\": {}, \"body_end\": {}, \"queries_end\": {}, \"st\": \"{}\"}}{}",
            cp.part, st.body, st.queries, st.nonces, st.binds, cp.body_end, cp.queries_end, hex(&cp.st), if k + 1 < n { "," } else { "" });
    }
    let _ = writeln!(info, "  ]\n}}");
    std::fs::write(out.join("full.json"), &info).unwrap();
    // Targets: per part, its first and last absorbed message, its first nonce, and its openings' first byte.
    let items = refv::full::item_map(sh);
    let mut targets: Vec<(String, usize, String)> = Vec::new();
    let mut parts: Vec<String> = items.iter().map(|i| i.part.clone()).collect();
    parts.dedup();
    for p in &parts {
        let mine: Vec<_> = items.iter().filter(|i| &i.part == p).collect();
        let msgs: Vec<_> = mine.iter().filter(|i| matches!(i.item, Item::E(_) | Item::K(_) | Item::Cap(_))).collect();
        if let Some(i) = msgs.first() {
            targets.push((p.clone(), i.off, format!("first message {:?} (item {})", i.item, i.index)));
        }
        if let Some(i) = msgs.last() {
            targets.push((p.clone(), i.off + i.len - 16.min(i.len), format!("last message {:?} (item {}), its last scalar", i.item, i.index)));
        }
        if let Some(i) = mine.iter().find(|i| matches!(i.item, Item::G(_))) {
            targets.push((p.clone(), i.off + 7, format!("first nonce {:?} (item {}), top byte", i.item, i.index)));
        }
        if let Some(i) = mine.iter().find(|i| matches!(i.item, Item::Open(_))) {
            targets.push((p.clone(), i.off, format!("first opening {:?}, leaf byte 0", i.item)));
        }
    }
    // Every message that a native check reads before the next group (the next item is not a `G`): a byte edit there
    // must be rejected by that check, not by a nonce.
    for w in items.windows(2) {
        let (i, next) = (&w[0], &w[1]);
        let lead = !matches!(next.item, Item::G(_) | Item::D(_) | Item::B);
        if matches!(i.item, Item::E(_)) && lead && !targets.iter().any(|t| t.1 == i.off || t.1 == i.off + i.len - 16) {
            targets.push((i.part.clone(), i.off, format!("message before a check {:?} (item {})", i.item, i.index)));
        }
    }
    // §6.4a checks made before the next group's draw: `A, B, C` (row 3, item 60) and `v_R` (row 9, the `E(1)` after
    // the relayout's rounds: item 106 + 2·relayout, 144 at `P18`, 142 at `P17`).
    // H6 shape B: 21 zerocheck rounds (`E(3)` at item 63) and 22 wiring rounds (`S_A(r), S_B(r)` at item 147)
    let is_b = sh.magic == fs6::schedule::MAGIC_B;
    // L7: the leader's shape B has no relayout (Idea 024A: `S_flat` is a direct region claim), so no `v_R` target
    let (abc_item, v_r_item) = if is_b { (63, usize::MAX) } else { (60, 106 + 2 * fs6::params::SHAPE.relayout) };
    for i in items.iter().filter(|i| i.part == "6.4ty" && (i.index == abc_item || i.index == v_r_item)) {
        targets.push((i.part.clone(), i.off, format!("message before a check {:?} (item {})", i.item, i.index)));
    }
    // P17F: the magic's version byte (2 -> 1: the body read at `P17`; 2 -> 3: no shape)
    if sh.magic == fs6::schedule::MAGIC_F {
        targets.push(("hdr".into(), 7, "magic version 2 -> 1 (cross-shape)".into()));
        targets.push(("hdr".into(), 7, "magic version 2 -> 3".into()));
    }
    // H6: shape B's version byte (3 -> 1: read as a P17 node proof; 3 -> 2: as P17H) and both line folds' `h`
    if is_b {
        targets.push(("hdr".into(), 7, "magic version 3 -> 1 (cross-shape)".into()));
        targets.push(("hdr".into(), 7, "magic version 3 -> 2 (cross-shape)".into()));
        for i in items.iter().filter(|i| i.part == "6.4ty" && i.item == Item::E(fs6::params::SHAPE.phi_vars + 1)) {
            targets.push((i.part.clone(), i.off, format!("line fold h₀ {:?} (item {})", i.item, i.index)));
            targets.push((i.part.clone(), i.off + 16, format!("line fold h₁ {:?} (item {})", i.item, i.index)));
        }
    }
    // C12: the lookup's messages: the read sum `S_com` and `M(r_j)` (stack claims' values, read before a group:
    // the opening rejects), each row round's first coefficient, the slices (the row side's final check)
    if is_b && fs6::params::B_HOTWIRE {
        let ty: Vec<_> = items.iter().filter(|i| i.part == "6.4ty").collect();
        // `S_com`: the `E(1)` after the link group; `M(r_j)`: the `E(1)` after the region sum
        for w in ty.windows(2) {
            if w[1].item == Item::E(1) && matches!(w[0].item, Item::D(13) | Item::E(4) | Item::E(1)) {
                targets.push(("6.4ty".into(), w[1].off, format!("hot {} {:?} (item {})", match w[0].item { Item::D(13) => "read sum S_com", Item::E(4) => "region sum", _ => "seed value M(r_j)" }, w[1].item, w[1].index)));
            }
        }
        for i in items.iter().filter(|i| i.part == "6.4mb" && matches!(i.item, Item::E(_))) {
            if i.item == Item::E(fs6::params::HOT_BITS - fs6::params::HOT_D) {
                targets.push((i.part.clone(), i.off, format!("hot slice 0 {:?} (item {})", i.item, i.index)));
                targets.push((i.part.clone(), i.off + 16 * 9, format!("hot slice 10 {:?} (item {})", i.item, i.index)));
            } else if i.index == 2 || i.index == 24 {
                targets.push((i.part.clone(), i.off + 16, format!("hot row round h₂ {:?} (item {})", i.item, i.index)));
            }
        }
    }
    // C12: CompactB's payload is shorter than the raw openings the item map counts: targets past `π` are skipped
    targets.retain(|t| t.1 < pi.len());
    let mut tsv = String::new();
    for (k, (p, off, what)) in targets.iter().enumerate() {
        let mut t = pi.clone();
        t[*off] ^= if what.contains("nonce") { 0x80 } else if what.contains("2 -> 1") { 3 } else if what.contains("3 -> 1") { 2 } else { 1 };
        let f = refv::full::resign_full(sh, &vk, &c, &t, &key, 7);
        let got = refv::full::verify_full_file(sh, &vk, &c, &f, Some(&key), "all").err().expect("a tamper is rejected");
        let name = format!("full-tamper-{k:02}.signed");
        std::fs::write(out.join(&name), &f).unwrap();
        let _ = writeln!(tsv, "{name}\t{p}\t{off}\t{what}\t{got:?}");
        eprintln!("{name} {p} @{off} {what}: {got:?}");
    }
    std::fs::write(out.join("full-tampers.tsv"), tsv).unwrap();
}

/// `refv kat-codec --in DIR` flips two payload words, label bits and the last padding byte.
/// In l35 the first sibling label follows 36 distinct 368-byte rows with no recovery prefix.
/// The second label starts at bit 228 of the label stream. Each mutation is
/// re-signed and re-verified. L9: the flips are made on the wire proof (not its logical form). With DIET
/// (`fs6::diet`), also: per derived scalar, the wire word after its gap and its value in the logical form (which the
/// wire cannot carry: the logical verifier rejects it and `pack` drops it); the nonce stream (the first field's low
/// bit, a one-shot nonce's top bit, each query nonce's top bit, the padding); and H0 (the old 24 header bytes put back
/// in front, a wrong `vk`). Exits nonzero if any tamper is accepted.
fn kat_codec(args: &[String]) {
    let din = std::path::PathBuf::from(arg(args, "--in").expect("--in DIR"));
    let meta = std::fs::read_to_string(din.join("meta.txt")).expect("meta.txt");
    let field = |k: &str| meta.lines().find_map(|l| l.strip_prefix(&format!("{k} "))).map(str::to_string).expect("meta field");
    let (vk, c, key) = (unhex32(&field("vk")).unwrap(), unhex32(&field("c")).unwrap(), unhex32(&field("key")).unwrap());
    let file = std::fs::read(din.join("full6.signed")).expect("full6.signed");
    let sh0 = shape::active();
    let wire = refv::format::from_file(&file).expect("file").pi;
    let sh = &shape::for_pi(&sh0, &wire);
    refv::full::verify_full_file(sh, &vk, &c, &file, Some(&key), "all").expect("honest full proof accepted");
    assert!(fs6::params::compact_len_ok(wire.len()), "a compact proof");
    let p0 = fs6::params::PB_COMPACT_SHORT_FRONT;
    let accepted = std::cell::Cell::new(0);
    let run = |t: Vec<u8>, vk_used: &[u8; 32], what: String| {
        let f = refv::full::resign_full(sh, vk_used, &c, &t, &key, 7);
        let got = refv::full::verify_full_file(sh, vk_used, &c, &f, Some(&key), "all");
        if got.is_ok() {
            accepted.set(accepted.get() + 1);
        }
        eprintln!("codec tamper {what}: {:?}", got.err().map_or("ACCEPT".to_string(), |e| format!("{e:?}")));
    };
    let l0_leaves = if matches!(sh.lanes, 46 | 50 | 58 | 60) { 8 * fs6::params::PB_RECOVERY_CONSTS + (sh.levels[0].leaf_bytes - fs6::params::PB_L0_OMIT) * sh.levels[0].queries }
        else { sh.levels[0].queries * (sh.levels[0].leaf_bytes - if sh.lanes == 26 { 8 } else { 0 }) };
    let l1 = if fs6::params::B_LABEL224 {
        (l0_leaves + 28, 1)
    } else if fs6::params::B_LABEL228 {
        (l0_leaves + 28, 0x10)
    } else {
        (l0_leaves + 29, 1)
    };
    let targets = [(0, 1, "first payload word"), (8, 1, if fs6::params::B_SWAP { "second wire word" } else { "copy B constant" }), (l0_leaves, 1u8, "label 0 byte 0 bit 0"), (l0_leaves + 24, 1, "label 0 bit 192 (byte-27 nibble)"),
        (l0_leaves + 24, 0x10, "label 0 bit 196 (byte 28)"), (l1.0, l1.1, "label 1 bit 0"), (wire.len() - p0 - 1, 1, "last payload byte (padding, if any)")];
    for (off, mask, what) in targets {
        let mut t = wire.clone();
        t[p0 + off] ^= mask;
        run(t, &vk, format!("payload @{off} ^{mask:#04x} {what}"));
    }
    // l49: every other length is rejected: each other admissible size (zero-extended or truncated), one byte more
    // or fewer, and a nonzero byte appended
    for d in fs6::params::PB_COMPACT_CUTS {
        let n = fs6::params::PB_COMPACT_LEN - d;
        if n != wire.len() {
            let mut t = wire.clone();
            t.resize(n, 0);
            run(t, &vk, format!("length {} -> admissible size {n}", wire.len()));
        }
    }
    for (n, fill, what) in [(wire.len() + 1, 0u8, "one zero byte appended"), (wire.len() + 1, 1, "one nonzero byte appended"),
        (wire.len() + 8, 0, "eight zero bytes appended"), (wire.len() - 1, 0, "last byte dropped"), (p0, 0, "payload dropped")] {
        let mut t = wire.clone();
        t.resize(n, fill);
        run(t, &vk, format!("length {} -> {n}: {what}", wire.len()));
    }
    if fs6::params::B_DIET {
        use fs6::diet::Word;
        let lay = fs6::diet::layout();
        // wire offset of each kept data word; bit offset of each nonce field (from the stream's start)
        let (mut woff, mut bit, mut at_wire, mut fields) = (0usize, 0usize, vec![None; lay.len()], Vec::new());
        for (k, w) in lay.iter().enumerate() {
            match *w {
                Word::Data => {
                    at_wire[k] = Some(woff);
                    woff += 8;
                }
                Word::Nonce(b) => {
                    fields.push((k, bit, b));
                    bit += b;
                }
                _ => {}
            }
        }
        let stream = woff;
        let fronts = fs6::schedule::front_words_b(&fs6::params::PB);
        // D: the next kept word after each derived scalar's gap, and the derived value in the logical form
        let logical = refv::full::logical_of(sh, &vk, &c, &file, Some(&key)).expect("logical form");
        for (n, k) in fs6::diet::derived_words().into_iter().enumerate() {
            let next = (k + 2..lay.len()).find(|&j| lay[j] == Word::Data).expect("a data word after it");
            let mut t = wire.clone();
            t[at_wire[next].unwrap()] ^= 1;
            run(t, &vk, format!("derived {n} (logical word {k}): wire word after the gap (logical word {next}) bit 0"));
            let mut lt = logical.clone();
            lt[8 * k] ^= 1;
            let front = &lt[..fs6::params::PB_COMPACT_FRONT];
            assert_eq!(fs6::diet::pack(front), wire[..p0], "the wire cannot carry a derived scalar");
            let f = refv::full::resign_full(sh, &vk, &c, &lt, &key, 7);
            let got = refv::full::verify_full_file(sh, &vk, &c, &f, Some(&key), "all");
            if got.is_ok() {
                accepted.set(accepted.get() + 1);
            }
            eprintln!("codec tamper derived {n} (logical word {k}) value bit 0, logical form (pack drops it): {:?}", got.err().map_or("ACCEPT".to_string(), |e| format!("{e:?}")));
        }
        // nonce stream: the first field's low bit; the first one-shot field's top bit; every query field's top bit
        let flip = |t: &mut Vec<u8>, at: usize| t[stream + at / 8] ^= 1 << (at % 8);
        let (k0, b0, _) = fields[0];
        let mut t = wire.clone();
        flip(&mut t, b0);
        run(t, &vk, format!("nonce stream: field 0 (logical word {k0}) bit 0"));
        let mut one_shot = 0;
        for &(k, at, b) in &fields {
            let n = fronts[k].as_ref().unwrap();
            if n.query || one_shot == 0 {
                let mut t = wire.clone();
                flip(&mut t, at + b - 1);
                run(t, &vk, format!("nonce stream: {} {} g{} field (logical word {k}, {b} bits) top bit", n.part, if n.query { "query" } else { "one-shot" }, n.g));
                if !n.query {
                    one_shot += 1;
                }
            }
        }
        if bit % 8 != 0 {
            let mut t = wire.clone();
            flip(&mut t, bit);
            run(t, &vk, format!("nonce stream padding bit {} (first after the last field)", bit % 8));
            let mut t = wire.clone();
            flip(&mut t, 8 * bit.div_ceil(8) - 1);
            run(t, &vk, "nonce stream padding: last bit".to_string());
        }
        // H0: the old header constants put back (24 bytes in front), a wrong `vk`
        let mut t = [fs6::schedule::MAGIC_B.to_vec(), 1u64.to_le_bytes().to_vec(), (1u64 << 17).to_le_bytes().to_vec()].concat();
        t.extend_from_slice(&wire);
        run(t, &vk, "H0: magic, b, n put back in front".to_string());
        let mut vk2 = vk;
        vk2[0] ^= 1;
        run(wire.clone(), &vk2, "H0: vk bit 0 (V's argument)".to_string());
    }
    if accepted.get() > 0 {
        eprintln!("kat-codec: {} tampers ACCEPTED", accepted.get());
        std::process::exit(1);
    }
    eprintln!("kat-codec: every tamper rejected");
}

/// L11a (study): `refv kat-slack --in DIR`: the soundness-slack flags' negative tests on an honest shape-B proof.
/// (1) the claim count: the proof is accepted at `J₀` and rejected (`StackedClaims`) with `REFV_PB_J0` = count − 1;
/// (2) threshold-edge nonces: for the WHIR groups (§6.1, §6.5, each level's first fold, OOD and query group) a nonce
/// whose PoW lane is in `[T, T')` replaces the honest one in the logical proof (`T` the group's threshold, `T'` the next
/// power of two above it, or `2T`): it passes the next weaker integer grind but not `T`; (3) every OOD answer (§6.1 and
/// the levels' `E` after `B, G, D`) gets bit 0 flipped. Each tamper is re-signed over the keyed oracle and must be
/// rejected. Exits nonzero if any tamper is accepted.
fn kat_slack(args: &[String]) {
    use fs6::schedule::Item;
    let din = std::path::PathBuf::from(arg(args, "--in").expect("--in DIR"));
    let meta = std::fs::read_to_string(din.join("meta.txt")).expect("meta.txt");
    let field = |k: &str| meta.lines().find_map(|l| l.strip_prefix(&format!("{k} "))).map(str::to_string).expect("meta field");
    let (vk, c, key) = (unhex32(&field("vk")).unwrap(), unhex32(&field("c")).unwrap(), unhex32(&field("key")).unwrap());
    let file = std::fs::read(din.join("full6.signed")).expect("full6.signed");
    let sh0 = shape::active();
    let wire = refv::format::from_file(&file).expect("file").pi;
    let sh = &shape::for_pi(&sh0, &wire);
    // SAFETY (all env edits below): set and removed around single-threaded walks of this dev tool
    unsafe { std::env::set_var("REFV_POW_LOG", "1") };
    let honest = refv::full::verify_full_file(sh, &vk, &c, &file, Some(&key), "all");
    unsafe { std::env::remove_var("REFV_POW_LOG") };
    let rep = honest.unwrap_or_else(|e| panic!("honest proof rejected: {e:?}"));
    let log = std::mem::take(&mut *refv::chain::POW_LOG.lock().unwrap());
    eprintln!("kat-slack honest: ACCEPT, claims {} (J0 {}), |pi| {}, ground groups {}", rep.claims, sh.j0, wire.len(), log.len());
    let mut accepted = 0;
    // (1) the claim count
    unsafe { std::env::set_var("REFV_PB_J0", (rep.claims - 1).to_string()) };
    let got = refv::full::verify_full_file(sh, &vk, &c, &file, Some(&key), "all");
    unsafe { std::env::remove_var("REFV_PB_J0") };
    eprintln!("kat-slack J0 = claims - 1 = {}: {:?}", rep.claims - 1, got.as_ref().err());
    if got.is_ok() {
        accepted += 1;
    }
    let logical = refv::full::logical_of(sh, &vk, &c, &file, Some(&key)).expect("logical form");
    let h = sh.hdr_len();
    let run = |t: &[u8], what: String| -> bool {
        let f = refv::full::resign_full(sh, &vk, &c, t, &key, 7);
        let got = refv::full::verify_full_file(sh, &vk, &c, &f, Some(&key), "all");
        eprintln!("kat-slack tamper {what}: {}", got.as_ref().err().map_or("ACCEPT".to_string(), |e| format!("REJECT {e:?}")));
        got.is_ok()
    };
    // (2) threshold-edge nonces
    let o = fs6::oracle::Local::keyed(&key);
    let mut seen: Vec<(refv::Part, usize)> = Vec::new();
    for (part, off, prefix, t) in &log {
        let whir = matches!(part, refv::Part::Commit | refv::Part::Batch | refv::Part::Level(_));
        let k = seen.iter().filter(|x| x.0 == *part).count();
        seen.push((*part, *off));
        // per part: §6.1/§6.5 their group; a level its first fold group (k 0) and its last two (OOD, query; the final
        // level's query is its last)
        let groups_in_part = log.iter().filter(|x| x.0 == *part).count();
        if !whir || !(k == 0 || k + 2 >= groups_in_part) {
            continue;
        }
        if *t == u64::MAX {
            eprintln!("kat-slack {part:?} group {k} @{off}: T = 2^64 (grind 0): any nonce passes; the wire carries none");
            continue;
        }
        let hi = if t.is_power_of_two() { t.saturating_mul(2) } else { t.next_power_of_two() };
        let mut nu = 0u64;
        let mut q = prefix.clone();
        q.extend_from_slice(&[0u8; 8]);
        let n = q.len();
        loop {
            q[n - 8..].copy_from_slice(&nu.to_le_bytes());
            let lane = fs6::codec::pow_lane(&fs6::Oracle::ask(&o, &q));
            if lane >= *t && lane < hi {
                break;
            }
            nu += 1;
        }
        let mut tp = logical.clone();
        tp[h + off..h + off + 8].copy_from_slice(&nu.to_le_bytes());
        if run(&tp, format!("{part:?} group {k} @{off}: nonce {nu} with lane in [T, {}) (T = {t:#x}, -log2 = {:.3} bits)", if t.is_power_of_two() { "2T" } else { "next 2^k" }, 64.0 - (*t as f64).log2())) {
            accepted += 1;
        }
    }
    // (3) OOD answers
    let items = refv::full::item_map(sh);
    for w in items.windows(4) {
        if let [a, b, cc, d] = w
            && a.item == Item::B
            && matches!(b.item, Item::G(_))
            && matches!(cc.item, Item::D(_))
            && let Item::E(k) = d.item
            && a.part == d.part
        {
            for j in 0..k {
                let mut tp = logical.clone();
                tp[d.off + 16 * j] ^= 1;
                if run(&tp, format!("OOD answer {} {:?} (item {}) scalar {j} bit 0", d.part, d.item, d.index)) {
                    accepted += 1;
                }
            }
        }
    }
    if accepted > 0 {
        eprintln!("kat-slack: {accepted} tampers ACCEPTED");
        std::process::exit(1);
    }
    eprintln!("kat-slack: every tamper rejected");
}
