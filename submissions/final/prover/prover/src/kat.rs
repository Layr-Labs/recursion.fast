//! Known-answer tests run by the binary itself (`kat`, `kat prf KEYHEX`): Keccak-256, the committed-data leaf
//! (`.contract/tests/vectors/data_root.json`), the signed-proof format and `SigOk`, and the local PRF against
//! the service's `QUERY` (PROVER.md §3: 0-, 103-, 104- and 239-byte queries).

use crate::format;
use crate::keccak::{self, Digest};
use crate::stream::{hex, unhex32};

/// `(n, dataRoot, leafStmt)` of `tests/vectors/data_root.json` (data byte `i` = `i mod 256`).
const DATA_ROOT: [(u64, &str, &str); 9] = [
    (0, "0000000000000000000000000000000000000000000000000000000000000000", "e5cccee57d4d4929ba748848efc9a66adafaade38cc37f8942d5bd5222a53b41"),
    (1, "09910f8c671ec97437b818fd5a1cb7f10ce4be81bf37778b0605b381eaabbe69", "949bd35e15ea565d678b0a51a067a7e8c431127c395d845d86ae2f9654978261"),
    (2, "a8886ea246bda7de84ecc698aa1cc03cf96654a74818887a43b3d042e5935020", "a7f68d0c19abd06304d01c284cb4f3d972eca094de930e607179037399b28e86"),
    (3, "e05b7300eecd28cd7e31a9d377deea6030b49cf9bfd08b0b47c132230812615b", "44f3a6c107823c2b42c86ae9f96a120d212a10a429bcd4ed64a2a0d513749050"),
    (4, "55c3ed43367f2313bd98059444f498d7ad3efb1aa34846e9543dde3a414085b1", "954cd3e680062826d0744b03ef59dbf53a9e7d55d694c46a5627e45d67a6e45f"),
    (5, "b2271079ecba02c30b299a5659f8b64cad48f697d2c565a754cfede0427a9420", "5bc0a00cd566ebca604dcafd2a36317266aa429c8bd6d24426b81af7b81ff428"),
    (6, "259aa413be633639776254e69323bc335fc8647907e6b499ddbff7b98d92d460", "96e3c271c4b595302742c871508c521bb02568993a17455c7355c22b6af7480f"),
    (7, "5387590c6b14b2b1cea975eeb354600cb4154a9c45a4ff17da5137526afc592b", "fcb369adca4122c5fc1174326ca70899296906b5172dcee56324e4b371c7d191"),
    (9, "b7c34972d370a3ea7942cc7cf246cdf40dbd585093f48144944bb6f2892a9f1c", "f6d213f1b8205192e8445bbbf22686a6d6ed97d214530d290572be8f6f9d400a"),
];

fn check(ok: bool, what: &str, fails: &mut u32) {
    println!("kat {what}: {}", if ok { "ok" } else { "FAIL" });
    *fails += u32::from(!ok);
}

pub fn run_all() -> i32 {
    let mut fails = 0;
    let d = |s: &str| unhex32(s).unwrap();
    check(keccak::keccak256(b"") == d("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"), "keccak256 empty", &mut fails);
    check(keccak::keccak256(b"abc") == d("4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"), "keccak256 abc", &mut fails);
    // multi-block sponge: a 300-byte message hashed whole and in pieces
    let m: Vec<u8> = (0..300u32).map(|i| (i * 7) as u8).collect();
    let mut h = keccak::Keccak256::new();
    h.update(&m[..135]).update(&m[135..137]).update(&m[137..]);
    check(h.finalize() == keccak::keccak256(&m), "keccak256 streaming", &mut fails);
    let mut all = true;
    for (n, root, stmt) in DATA_ROOT {
        let xs: Vec<u8> = (0..32 * n).map(|i| i as u8).collect();
        let r = keccak::data_root(&xs);
        all &= r == d(root) && keccak::leaf_stmt(&r, n) == d(stmt);
    }
    check(all, "dataRoot/leafStmt (data_root.json, 9 vectors)", &mut fails);
    let m: Digest = std::array::from_fn(|i| i as u8 ^ 0x5A);
    let (vk, sig) = format::toy_sign(7, &m);
    let mut bad = sig.clone();
    bad.ots[0][0] ^= 1;
    check(format::sig_ok(&vk, &m, &sig) && !format::sig_ok(&vk, &m, &bad), "SigOk (toy signer)", &mut fails);
    let p = format::Signed { pi: vec![1, 2, 3], tr: vec![(vec![9; 5], [4; 32])], sig };
    let f = format::to_file(&p);
    let mut longer = f.clone();
    longer.push(0);
    check(
        format::from_file(&f).as_ref() == Some(&p) && format::from_file(&longer).is_none() && f.len() == 8 + 3 + 8 + (8 + 5 + 32) + 8 + 4768,
        "signed-proof file round trip (strict)",
        &mut fails,
    );
    fails += fs6_kats();
    fails += terminal_row_kats();
    println!("kat A-layer digest {} (compared with v2's by setup)", hex(&alayer_digest()));
    i32::from(fails > 0)
}

/// v1's A-layer stage (shape B's position stage, `keccak_gkr::unpacked::alayer_stage`, the code `prove_unpacked`
/// runs) on seeded inputs: four states of 1,600 random `x`, `w` and their claim `Σ A·B` (the stage asserts it), each
/// challenge the Keccak-256 of everything sent so far (so any wrong value changes every later one). Returns the
/// chain's final digest, which `selftest` folds into the tier's digest: `setup` keeps a tier only if it equals v2's,
/// so a tier whose build computes the A-layer differently is dropped (no SIMD kernel of its own: the guard is against
/// per-tier codegen).
pub fn alayer_digest() -> Digest {
    use keccak_gkr::unpacked::{AMsg, alayer_stage, alayer_tables};
    use primitives::field::F128;
    let mut s = 0xA1A7_0001_u64;
    let mut next = move || {
        s = s.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = s;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };
    let mut f = move || F128::from(u128::from(next()) << 64 | u128::from(next()));
    let mut h: Digest = [0; 32];
    let absorb = |h: &mut Digest, xs: &[F128]| {
        let mut b = h.to_vec();
        for &x in xs {
            b.extend_from_slice(&u128::from(x).to_le_bytes());
        }
        *h = keccak::keccak256(&b);
        F128::from(u128::from_le_bytes(h[..16].try_into().unwrap()))
    };
    for _ in 0..4 {
        let x: Vec<F128> = (0..1600).map(|_| f()).collect();
        let w: Vec<F128> = (0..1600).map(|_| f()).collect();
        // the stage's claim: `Σ_slot A·B` (`= Σ_j w_j·chi5(x)_j`), which its last round checks
        let (ta, tb) = alayer_tables(&x, &w);
        let value = ta.iter().zip(&tb).fold(F128::ZERO, |acc, (p, q)| acc + *p * *q);
        let (v, y) = alayer_stage(&x, &w, value, |m| match m {
            AMsg::Round(g) => absorb(&mut h, &g[..]),
            AMsg::Pivot(m) => absorb(&mut h, &m[..]),
        });
        absorb(&mut h, &[v]);
        absorb(&mut h, &y);
    }
    h
}

/// Shape B's level-0 leaf kernel: `keccak256::hash_terminal_live_rows` for every zero-word count it dispatches
/// (`1 ..= 5` and `7`; the build ships `PB_L0_ZERO_WORDS`), against the plain scalar sponge (`Keccak256`,
/// anchored by the vectors above) on the full 43-word leaf `key ‖ w0 ‖ 0^(8Z) ‖ rest ‖ tag ‖ id`. On the AVX-512
/// tiers (v4p, v4) whole groups of 8 rows go through `position_batch::<43, 3, false, Z>` and its `absorb` arm `42 − Z`,
/// the tail through the scalar loop; on v2 every row is scalar. Seeded rows (random, all zero, all ones) at counts
/// that give whole groups and tails, an unaligned source, and ids that cross a byte carry. A mismatch is a KAT
/// failure: `setup` drops that tier (v4/v4p) or fails (v2).
fn terminal_row_kats() -> u32 {
    let mut s = 0x7A37_0001_u64;
    let mut next = move || {
        s = s.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = s;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };
    let mut bad = Vec::new();
    let mut cases = 0u32;
    for zero in [1usize, 2, 3, 4, 5, 7] {
        let rb = 8 * (43 - zero);
        for (fill, count, first, tag) in [(0u8, 8usize, 0x0080_fffe_u32, 0xe4_u8), (0, 23, 0xffff_ffe9, 0x03),
                                          (1, 16, 0, 0xe4), (2, 17, 0x00ff_fff9, 0xff)] {
            let key: [u8; 32] = std::array::from_fn(|_| next() as u8);
            let buf: Vec<u8> = (0..1 + count * rb).map(|_| match fill { 1 => 0, 2 => 0xff, _ => next() as u8 }).collect();
            let rows = &buf[1..];
            let mut got = vec![[0u8; 32]; count];
            keccak256::hash_terminal_live_rows(&key, rows, zero, tag, first, &mut got);
            for (i, row) in rows.chunks_exact(rb).enumerate() {
                let mut h = keccak::Keccak256::new();
                h.update(&key).update(&row[..8]);
                for _ in 0..zero {
                    h.update(&[0u8; 8]);
                }
                h.update(&row[8..]).update(&[tag]).update(&(first + i as u32).to_le_bytes());
                if got[i] != h.finalize() {
                    bad.push(format!("Z {zero} fill {fill} row {i}/{count}"));
                    break;
                }
            }
            cases += 1;
        }
    }
    let what = format!("terminal rows Z 1..5, 7 ({cases} cases; ships Z {})", fs6::sub32_l0::PB_L0_ZERO_WORDS);
    if !bad.is_empty() {
        println!("kat {what}: mismatches {}", bad.join(", "));
    }
    let mut fails = 0;
    check(bad.is_empty(), &what, &mut fails);
    fails
}

/// FORMAT6's examples and counts, through this build (the crate's unit tests hold the full set: `cargo test -p fs6`).
fn fs6_kats() -> u32 {
    use fs6::oracle::Oracle;
    let mut fails = 0;
    let a: Digest = std::array::from_fn(|i| i as u8);
    let e = fs6::codec::chi(&a);
    check(
        e == [0x0706050403020100, 0x0f0e0d0c0b0a0908]
            && fs6::codec::pow_lane(&a) == 0x1716151413121110
            && fs6::codec::pow_ok(&a, 3)
            && !fs6::codec::pow_ok(&a, 4),
        "FORMAT6 §1/§4 codec, chi, PoW lane",
        &mut fails,
    );
    // R9: and v2.6's (`P17`): level 0 at `ht = 20`, level 4 at `ht = 16` (8 positions a draw: all 128 bits, the last
    // position from bits 112–127)
    check(
        fs6::merkle::positions(&[e], 21, 6) == [131328, 532504, 115073, 1315344, 1097904, 493318]
            && fs6::merkle::positions(&[e], 20, 6) == [131328, 16432, 460293, 36992, 789258, 57552]
            && fs6::merkle::positions(&[e], 16, 8) == [256, 770, 1284, 1798, 2312, 2826, 3340, 3854],
        "FORMAT6 §5 positions example",
        &mut fails,
    );
    let sh = &fs6::params::SHAPE;
    let mut tot = (0, 0, 0);
    let mut pending = 0;
    let mut ok = true;
    for (name, items) in fs6::schedule::fixed_parts(sh, false) {
        let (t, p) = fs6::schedule::tally_from(sh, &items, pending, true).unwrap();
        pending = p;
        ok &= fs6::schedule::fs_len_ok_for(sh, &t);
        let _ = name;
        tot = (tot.0 + t.body, tot.1 + t.queries, tot.2 + t.nonces);
    }
    // v2.4 (frozen): everything but §6.3's core (sponge caller + link 1,232 B / 44 / 44, typed 3,488 / 84 / 84,
    // mini-bus 3,448 / 53 / 43); with the core (23,688 / 298 / 293) and HDR: qS 4,349, |π| 238,152, 868 nonces.
    // R9, v2.6 (`P17`): fixed parts 197,784 / 3,626 / 391, typed 3,448 / 83 / 83: 205,912 B, 3,806, 561 (qS 4,106,
    // |π| 230,424, 854 nonces). The line's text at `P18` is r8's.
    // H7 (`P17S` = C4″, `h7-work/SPEC-S.md` v2): fixed parts 214,888 / 3,790 / 391 with the same §T parts: 223,016 B,
    // 3,970, 561 (with the core: qS 4,270, |π| 247,528, 854 nonces; the trace stream's `B` 4,020).
    #[cfg(any(feature = "every", feature = "p17"))]
    {
        check(
            // Mask27 (`every`): 74 level-0 leaves of 216 bytes, not 256 (-2,960 B, -22 trace blocks)
            ok && tot == if fs6::params::MASK27 { (168_752, 3_233, 794) } else { (171_712, 3_233, 794) }
                && (sh.qs, sh.pi_len, sh.trace_rows)
                    == if fs6::params::MASK27 { (3_340, 175_096, 3_021) } else { (3_340, 178_056, 3_043) }
                && fs6::schedule::trace_len(sh) == if fs6::params::MASK27 { 410_816 } else { 413_776 }
                && fs6::schedule::trace_len(sh) / 136 + 1 == sh.trace_rows,
            "EV-KING-544-1OOD Fix 1A P17 schedule without §6.3 core",
            &mut fails,
        );
        let mut front = vec![0u8; crate::smallcaps::FRONT_BYTES];
        let mut off = 0usize;
        for &(c, w) in crate::smallcaps::FRONT_WIDTHS {
            let (c, w) = (c as usize, w as usize);
            for i in 0..c {
                for b in 0..w {
                    front[off + 8 * i + b] = ((off + i + b) as u8).wrapping_mul(37).wrapping_add(11);
                }
            }
            off += 8 * c;
        }
        let packed_front = crate::smallcaps::pack_front(&front);
        let mut full_packed = packed_front.clone().unwrap_or_default();
        full_packed.resize(crate::smallcaps::PACKED_BYTES, 0);
        check(
            packed_front.as_ref().is_some_and(|p| p.len() == crate::smallcaps::SHORT_FRONT_BYTES)
                && crate::smallcaps::expand_front(&full_packed).as_deref() == Some(front.as_slice()),
            "SmallCaps front pack/expand roundtrip",
            &mut fails,
        );
    }
    #[cfg(not(any(feature = "every", feature = "p17")))]
    {
        check(
            ok && tot == (205_472 + 1_232 + 3_488 + 3_448, 3_868 + 44 + 84 + 53, 404 + 44 + 84 + 43),
            "FORMAT6 v2.4 schedule without §6.3's core: 213,640 B, 4,049 queries, 575 nonces, fsLenOK",
            &mut fails,
        );
    }
    // L7: shape B's literals against its schedule in this build's variant (C12 `LVM6_B_HOTWIRE`):
    // qS, raw |π|, the logical and short CompactB fronts, |π_16|, fsLenOK, and the ShortFront table's totals
    #[cfg(not(feature = "every"))]
    if sh.log_blocks == 17 {
        let pb = &fs6::params::PB;
        let all: Vec<_> = fs6::schedule::fixed_parts_b(pb).into_iter().flat_map(|(_, v)| v).collect();
        let (a, _) = fs6::schedule::tally_from(pb, &all, 0, false).unwrap();
        let table = fs6::params::short_front_widths();
        // L9 DIET / DIET-Wire: the wire front is the active codec's, not the ShortFront table's
        let short: usize = if fs6::params::B_DIET {
            fs6::diet::wire_len()
        } else if fs6::params::B_WIRE_DIET {
            fs6::diet::wire_diet_len()
        } else {
            table.iter().map(|&(c, w)| c * w).sum()
        };
        let logical: usize = table.iter().map(|&(c, _)| 8 * c).sum();
        let diet = if fs6::params::B_DIET {
            use fs6::diet::Word;
            let l = fs6::diet::layout();
            let bits: usize = l.iter().map(|w| if let Word::Nonce(b) = w { *b } else { 0 }).sum();
            let data = l.iter().filter(|w| **w == Word::Data).count();
            format!(" (diet: H0 {} B, D {} scalars {} B, {data} data words, nonce stream {bits} bits {} B)",
                8 * fs6::diet::HDR_CONST_WORDS.len(), fs6::diet::DERIVED, 16 * fs6::diet::DERIVED, bits.div_ceil(8))
        } else if fs6::params::B_WIRE_DIET {
            use fs6::diet::WireWord;
            let l = fs6::diet::wire_diet_layout();
            let bits: usize = l.iter().map(|w| if let WireWord::Nonce(b) = w { *b } else { 0 }).sum();
            let data = l.iter().filter(|w| **w == WireWord::Data).count();
            let copy = l.iter().filter(|w| matches!(w, WireWord::Copy(_))).count();
            let zero = l.iter().filter(|w| **w == WireWord::Zero).count();
            format!(" (wire-diet v2: {data} data words, 3 const, {copy} copy, {zero} zero, nonce stream {bits} bits {} B)", bits.div_ceil(8))
        } else {
            String::new()
        };
        check(
            (2 + a.queries, pb.hdr_len() + a.body) == (pb.qs, pb.pi_len)
                && fs6::schedule::fs_len_ok_for(pb, &a)
                && (logical, short) == (fs6::params::PB_COMPACT_FRONT, fs6::params::PB_COMPACT_SHORT_FRONT)
                && fs6::params::PB_COMPACT_LEN == fs6::params::PB_COMPACT_SHORT_FRONT + fs6::params::PB_COMPACT_PAYLOAD,
            &format!(
                "shape B (hotwire {}{}): qS {}, nonces {}, raw |π| {}, logical front {}, short front {}{diet}, payload {}, CompactB |π| {}, fsLenOK",
                fs6::params::B_HOTWIRE as u8,
                // L9: the flags in force
                [(fs6::params::B_C2, ", c2 1"), (fs6::params::B_DIET, ", diet 1"), (fs6::params::B_WIRE_DIET, ", wire-diet 1")].iter().filter(|x| x.0).map(|x| x.1).collect::<String>(),
                pb.qs,
                a.nonces,
                pb.pi_len,
                fs6::params::PB_COMPACT_FRONT,
                fs6::params::PB_COMPACT_SHORT_FRONT,
                fs6::params::PB_COMPACT_PAYLOAD,
                fs6::params::PB_COMPACT_LEN
            ),
            &mut fails,
        );
    }
    let k: [u8; 32] = std::array::from_fn(|i| (i as u8).wrapping_mul(7).wrapping_add(1));
    let o = fs6::oracle::Local::keyed(&k);
    let want = [
        (0usize, "99d1533d5b1f52d46ed078f873d9e797591d47911c8622346cba44a38b23c06b"),
        (103, "a4ba618092f332e9048ff740f6fa4305bf51b5b1adfebdf7c896312ee813452b"),
        (104, "3913ae29a58b62726b99621f00b73af350943cf39dc430fe6987ad7c0b04365d"),
        (239, "fa7e05dde3c2eb6d1e346b6a4b866ad80edee8a553f46559802eacca168f2f92"),
    ];
    let all = want.iter().all(|&(n, w)| {
        let q: Vec<u8> = (0..n).map(|i| (i as u8).wrapping_mul(31) ^ 0xA5).collect();
        o.ask(&q) == unhex32(w).unwrap()
    });
    check(all, "PRF Keccak-256(k ‖ q) at 0/103/104/239 B (fixed key, independent vectors)", &mut fails);
    fails
}

/// `kat prf KEYHEX`: the local PRF against `QUERY` of the service at `$RF_ORACLE` (whose key is `KEYHEX`, e.g.
/// from its `replay` line).
pub fn run_prf(key_hex: &str) -> i32 {
    let Some(k) = unhex32(key_hex) else {
        eprintln!("kat prf: KEYHEX is 64 hex characters");
        return 2;
    };
    let path = std::env::var("RF_ORACLE").unwrap_or_else(|_| "/run/rf/oracle.sock".into());
    let svc = crate::service::Service::connect(&path).unwrap_or_else(|e| crate::service::fatal(&e));
    match crate::stream::prf_kat(&crate::oracle::Local::keyed(&k), &svc) {
        Ok(()) => {
            println!("kat prf: local PRF = QUERY at 0, 103, 104, 239 bytes: ok (vk {})", hex(&svc.vk()));
            0
        }
        Err(e) => {
            println!("kat prf: FAIL: {e}");
            1
        }
    }
}
