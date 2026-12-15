//! Known answers: every worked example of FORMAT6.md, byte for byte; §6's table and §7's counts; the PRF on 0-,
//! 103-, 104- and 239-byte queries under a fixed key (vectors from an independent Python Keccak-256); the nonce
//! rule; a skeleton run of the whole fixed schedule at a small shape whose bytes and queries match the counts.

use std::sync::Mutex;

use crate::codec::{self, E};
use crate::merkle::{self, Tree6};
use crate::oracle::{Local, Oracle};
use crate::params::{Level, P17, P17S, P18, SHAPE, Shape};
use crate::schedule::{self, Item};
use crate::transcript::{self, Q0, Transcript};
use crate::{Digest, Trace};

/// An oracle that answers `00 01 … 1f` to everything and records the queries.
struct Const(Mutex<Vec<Vec<u8>>>);

impl Oracle for Const {
    fn ask(&self, q: &[u8]) -> Digest {
        self.0.lock().unwrap().push(q.to_vec());
        std::array::from_fn(|i| i as u8)
    }
    fn name(&self) -> &'static str {
        "const"
    }
}

fn key() -> [u8; 32] {
    std::array::from_fn(|i| (i as u8).wrapping_mul(7).wrapping_add(1))
}

fn hexd(s: &str) -> Digest {
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}

/// §1: the 16 bytes `00 01 … 0f` are `c₀ = 0x0706050403020100`, `c₁ = 0x0f0e0d0c0b0a0908`.
#[test]
fn codec_example() {
    let b: Vec<u8> = (0..16).collect();
    assert_eq!(codec::get_e(&b), [0x0706050403020100, 0x0f0e0d0c0b0a0908]);
    let mut back = Vec::new();
    codec::put_e(&mut back, [0x0706050403020100, 0x0f0e0d0c0b0a0908]);
    assert_eq!(back, b);
}

/// §3: `q₀` is the 7 bytes `6C 76 6D 36 2F 31 00`; the first trace item ends at byte `1 + 8 + 7 + 32 = 48`; the
/// seed is `a₀ ‖ HDR` (v2.5), `168 + 16v` bytes (856 at `P18`).
#[test]
fn q0_seed_and_alignment() {
    assert_eq!(Q0, [0x6C, 0x76, 0x6D, 0x36, 0x2F, 0x31, 0x00]);
    assert_eq!((1 + 8 + Q0.len() + 32) % 8, 0);
    assert_eq!(1 + 8 + Q0.len() + 32, 48);
    let o = Local::keyed(&key());
    let hdr = schedule::header(&P18, 0, 262144, &[3; 32], &[0; 32], &[1; 32], None);
    let t = Transcript::start(&o, &hdr);
    let (_, tr) = t.finish();
    assert_eq!(tr[0].0, Q0.to_vec());
    assert_eq!(tr[0].1, o.ask(&Q0));
    assert_eq!(tr[1].0.len(), 168 + 16 * P18.phi_vars);
    assert_eq!(tr[1].0.len(), 856);
    assert_eq!(tr[1].0, [&tr[0].1[..], &hdr[..]].concat());
    assert_eq!(&hdr[88..120], &[1; 32], "vk at HDR offset 88");
    assert_eq!(tr[1].1, o.ask(&tr[1].0));
}

/// §4 ground-group example: query `st ‖ m₁ ‖ m₂ ‖ LE64(ν)`, 72 bytes; answer `00 … 1f` gives
/// `χ = (0x0706050403020100, 0x0f0e0d0c0b0a0908)` and PoW lane `0x1716151413121110` (in `[2^60, 2^61)`: passes at
/// `g ≤ 3`, fails at `g ≥ 4`, so at 5 as FORMAT6 says).
#[test]
fn ground_group_example() {
    let o = Const(Mutex::new(Vec::new()));
    let mut t = Transcript::start(&o, &[]);
    let st = t.state();
    let (m1, m2): (E, E) = ([1, 2], [3, 4]);
    t.absorb_e(&[m1, m2]);
    let chi = t.ground(3);
    let mut want = st.to_vec();
    codec::put_e(&mut want, m1);
    codec::put_e(&mut want, m2);
    want.extend_from_slice(&0u64.to_le_bytes());
    // the search asked a window from ν = 0; candidate 0 is the 72-byte query and it passes (answer 00 … 1f)
    let qs = o.0.lock().unwrap().clone();
    assert_eq!(qs[2], want);
    assert_eq!(chi, [0x0706050403020100, 0x0f0e0d0c0b0a0908]);
    let a: Digest = std::array::from_fn(|i| i as u8);
    assert_eq!(codec::pow_lane(&a), 0x1716151413121110);
    assert!(codec::pow_lane(&a) < 1 << 61 && codec::pow_lane(&a) >= 1 << 60);
    assert!(codec::pow_ok(&a, 1) && codec::pow_ok(&a, 3));
    assert!(!codec::pow_ok(&a, 4) && !codec::pow_ok(&a, 5));
    // the nonce is in BODY, absorbed last: BODY = m1 ‖ m2 ‖ LE64(0)
    let (body, tr) = t.finish();
    assert_eq!(body, want[32..].to_vec());
    assert_eq!(tr.len(), 3);
    assert_eq!(tr[2].0.len(), 72);
    assert_eq!(tr[2].0, want, "the trace holds the passing candidate only");
}

/// §4 `(α, β)` example: `absorb v_G, v_F, t₀, t₁, ν`; draw (104 bytes, `g = 10`) → `α`, state `st₁`; draw (query
/// `st₁`, 32 bytes) → `β`, state `st₂`.
#[test]
fn alpha_beta_example() {
    let o = Local::keyed(&key());
    let mut t = Transcript::start(&o, &[]);
    let st0 = t.state();
    let msgs: [E; 4] = [[1, 0], [2, 0], [3, 0], [4, 0]];
    t.absorb_e(&msgs);
    let alpha = t.ground(10);
    let st1 = t.state();
    let beta = t.draw();
    let st2 = t.state();
    let (body, tr) = t.finish();
    let (q1, a1) = &tr[2];
    assert_eq!(q1.len(), 104);
    assert_eq!(&q1[..32], &st0);
    let nonce = codec::le64(&q1[96..104]);
    assert_eq!(*a1, st1);
    assert_eq!(alpha, codec::chi(&st1));
    assert!(codec::pow_ok(&st1, 10));
    // the least nonce: no smaller one passes
    for nu in 0..nonce {
        let mut q = q1[..96].to_vec();
        q.extend_from_slice(&nu.to_le_bytes());
        assert!(!codec::pow_ok(&o.ask(&q), 10), "nonce {nu} < {nonce} passes");
    }
    assert_eq!(tr[3].0, st1.to_vec());
    assert_eq!(tr[3].1, st2);
    assert_eq!(beta, codec::chi(&st2));
    assert_eq!(body.len(), 4 * 16 + 8);
}

/// §4: a point of 18 coordinates is `G(5)`, `D(17)`: 18 queries, one nonce, each further draw from the previous state.
#[test]
fn point_of_18() {
    let o = Local::keyed(&key());
    let mut t = Transcript::start(&o, &[]);
    t.absorb_e(&[[9, 9]]);
    let mut pt = vec![t.ground(5)];
    pt.extend(t.draws(17));
    assert_eq!(pt.len(), 18);
    assert_eq!(t.nonces, 1);
    let (body, tr) = t.finish();
    assert_eq!(tr.len(), 2 + 18);
    assert_eq!(body.len(), 16 + 8);
    for k in 3..20 {
        assert_eq!(tr[k].0, tr[k - 1].1.to_vec(), "D's query is the previous state");
        assert_eq!(codec::chi(&tr[k].1), pt[k - 2]);
    }
}

/// §4: no draw outside a group, and a further draw needs an empty buffer.
#[test]
#[should_panic(expected = "no draw outside a group")]
fn no_draw_outside_a_group() {
    let o = Local::keyed(&key());
    let mut t = Transcript::start(&o, &[]);
    t.draw();
}

#[test]
#[should_panic(expected = "empty buffer")]
fn further_draw_needs_empty_buffer() {
    let o = Local::keyed(&key());
    let mut t = Transcript::start(&o, &[]);
    t.ground(1);
    t.absorb_e(&[[1, 1]]);
    t.draw();
}

/// §3 length rule, enforced at run time: a chain query of 64 bytes (st + 24 + nonce) is refused.
#[test]
#[should_panic(expected = "length rule")]
fn length_rule_enforced() {
    let o = Local::keyed(&key());
    let mut t = Transcript::start(&o, &[]);
    t.absorb_k(&[1, 2, 3]);
    t.ground(1);
}

/// §4: the nonce is the least passing one, also with a `usable` filter, and for any window split.
#[test]
fn least_nonce_is_least() {
    let o = Local::keyed(&key());
    for (g, plen) in [(1u32, 40usize), (3, 72), (6, 56), (9, 1064)] {
        let prefix: Vec<u8> = (0..plen).map(|i| (i * 13 + g as usize) as u8).collect();
        let usable = |e: E| e[1] & 3 != 0;
        let (nu, a, _) = transcript::least_nonce(&o, &prefix, g, &usable);
        let brute = (0u64..)
            .find(|&n| {
                let a = o.ask(&[&prefix[..], &n.to_le_bytes()].concat());
                codec::pow_ok(&a, g) && usable(codec::chi(&a))
            })
            .unwrap();
        assert_eq!(nu, brute, "g = {g}");
        assert_eq!(a, o.ask(&[&prefix[..], &nu.to_le_bytes()].concat()));
    }
}

/// §5 positions example: answer `00 … 1f` at level 0 (`ht = 21`).
#[test]
fn positions_example() {
    let a: Digest = std::array::from_fn(|i| i as u8);
    assert_eq!(merkle::positions(&[codec::chi(&a)], 21, 6), [131328, 532504, 115073, 1315344, 1097904, 493318]);
    // 6 per draw at levels 0–2, 7 at levels 3–4; draws 19, 8, 5, 3, 3
    assert_eq!(P18.levels.iter().map(|l| l.per_draw()).collect::<Vec<_>>(), [6, 6, 6, 7, 7]);
    assert_eq!(P18.levels.iter().map(|l| l.position_draws()).collect::<Vec<_>>(), [19, 8, 5, 3, 3]);
    // surplus positions of the last draw are dropped
    assert_eq!(merkle::positions(&[codec::chi(&a), codec::chi(&a)], 21, 7).len(), 7);
}

/// §5 path example: level 0, `p = 1234567`: bits 0–13 are `1,1,1,0,0,0,0,1,0,1,1,0,1,0`; the first node query is
/// `s₀ ‖ d₀`, the fourth `d₃ ‖ s₃`; the cap entry is `p >> 14 = 75`.
#[test]
fn path_example() {
    let p = 1234567usize;
    assert_eq!((0..14).map(|t| (p >> t) & 1).collect::<Vec<_>>(), [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0]);
    let o = Local::keyed(&key());
    let leaf = vec![0xAB; 368];
    let sib: Vec<Digest> = (0..14u8).map(|i| [i + 1; 32]).collect();
    let mut tr: Trace = Vec::new();
    assert_eq!(merkle::opening_trace_asked(&o, p, &leaf, &sib, &mut tr), 75);
    assert_eq!(tr.len(), 15);
    assert_eq!(tr[0].0, leaf);
    let d = |k: usize| tr[k].1; // d_t = the answer before node query t + 1
    assert_eq!(tr[1].0, [&sib[0][..], &d(0)[..]].concat(), "first node query s₀ ‖ d₀");
    assert_eq!(tr[4].0, [&d(3)[..], &sib[3][..]].concat(), "fourth node query d₃ ‖ s₃");
    for (k, (q, a)) in tr.iter().enumerate() {
        assert_eq!(*a, o.ask(q), "answer {k}");
    }
}

/// §5 the tree: leaves, nodes, cap, siblings, and V's opening queries from stored nodes equal the asked ones.
#[test]
fn tree_cap_and_openings() {
    let o = Local::keyed(&key());
    let (ht, lv) = (6u32, 2u32);
    let leaf = |p: usize, b: &mut Vec<u8>| b.extend((0..256).map(|j| (p * 3 + j) as u8));
    let tree = Tree6::build(&o, ht, lv, &leaf);
    assert_eq!(tree.cap().len(), 4);
    // a naive tree
    let mut lvl: Vec<Digest> = (0..64)
        .map(|p| {
            let mut b = Vec::new();
            leaf(p, &mut b);
            o.ask(&b)
        })
        .collect();
    for _ in 0..ht - lv {
        lvl = lvl.chunks(2).map(|c| o.ask(&[&c[0][..], &c[1][..]].concat())).collect();
    }
    assert_eq!(tree.cap(), &lvl[..]);
    for p in [0usize, 5, 37, 63] {
        let mut b = Vec::new();
        leaf(p, &mut b);
        let (mut t1, mut t2) = (Vec::new(), Vec::new());
        tree.opening_trace(p, &b, &mut t1);
        let idx = merkle::opening_trace_asked(&o, p, &b, &tree.siblings(p), &mut t2);
        assert_eq!(t1, t2);
        assert_eq!(t1.last().unwrap().1, tree.cap()[idx], "the last answer is the cap entry");
    }
}

// Adapted from eylonyogev's PR 327. Only the historical fixtures use the
// old 12x2 tree. Keep the deployed H19 schedule exactly as the prover reads it.
fn counts_parts(sh: &Shape) -> Vec<(String, Vec<Item>)> {
    let mut parts = schedule::fixed_parts(sh, true);
    assert_eq!(parts[1].0, "6.2");
    assert_eq!(parts[1].1, schedule::tree_batch(sh));
    if *sh != P17S {
        use crate::params::{P17F, P17F3, P17G, P17H};
        assert!([P18, P17, P17H, P17G, P17F, P17F3].contains(sh), "unknown historical shape");
        parts[1].1 = schedule::tree_batch_12x2(sh);
    }
    parts
}

fn legacy_trace_len(sh: &Shape) -> usize {
    let items: Vec<_> = counts_parts(sh).into_iter().flat_map(|(_, v)| v).collect();
    let (t, _) = schedule::tally_from(sh, &items, 0, false).unwrap();
    let paths: usize = sh.levels.iter().map(|l| l.queries * (l.leaf_bytes + 64 * l.path())).sum();
    1 + 40 * (2 + t.queries) + 7 + 32 + sh.hdr_len() + t.chain_lengths.iter().sum::<usize>() + paths
}

/// §6's table, §6.2's sub-counts, §6.3's core, §7's `qS` and `|π|`, and the length rule `fsLenOK` for `P18`.
#[test]
fn schedule_counts_p18() {
    let sh = &P18;
    let mut pending = 0;
    let mut in_group = false;
    let mut total = schedule::Tally::default();
    let mut rows = Vec::new();
    for (name, items) in counts_parts(sh) {
        let (t, p) = schedule::tally_from(sh, &items, pending, in_group).unwrap();
        pending = p;
        in_group = true;
        rows.push((name.clone(), t.body, t.queries, t.nonces));
        if !name.starts_with("6.3") && !name.starts_with("6.4") {
            total.body += t.body;
            total.queries += t.queries;
            total.nonces += t.nonces;
            total.draws += t.draws;
            total.binds += t.binds;
            total.opening_queries += t.opening_queries;
        }
        assert!(schedule::fs_len_ok(&t), "{name}: length rule");
        total.chain_lengths.extend(t.chain_lengths);
    }
    let want = [
        ("6.1", 4_120, 26, 1),
        ("6.2", 27_120, 390, 368),
        ("6.3caller", 504, 13, 13),
        ("6.3core", 23_688, 298, 293),
        ("6.3link", 728, 31, 31),
        ("6.4ty", 3_488, 84, 84),
        ("6.4mb", 3_448, 53, 43),
        ("6.5", 8, 34, 1),
        ("6.6L0", 92_368, 1_702, 8),
        ("6.6L1", 33_088, 708, 6),
        ("6.6L2", 21_120, 446, 6),
        ("6.6L3", 15_520, 314, 6),
        ("6.6L4", 12_128, 248, 8),
    ];
    assert_eq!(rows, want.map(|(n, b, q, k)| (n.to_string(), b, q, k)));
    assert_eq!((total.body, total.queries, total.nonces), (205_472, 3_868, 404));
    assert_eq!((total.draws, total.binds, total.opening_queries), (589, 6, 3_273));
    // §6.2: 512 bytes before row 6, 26,608 from row 6 on
    let tb = schedule::tree_batch_12x2(sh);
    let (head, _) = schedule::tally_from(sh, &tb[..6], 16, true).unwrap();
    assert_eq!(head.body, 512);
    let (core, _) = schedule::tally_from(sh, &tb[6..], 0, true).unwrap();
    assert_eq!(core.body, 26_608);
    // §7 (v2.4, frozen): qS = 2 + 3,868 + 298 + 44 + 84 + 53 = 4,349; |π| = 824 + 229,160 + 1,232 + 3,488 + 3,448
    // = 238,152; nonces 404 + 293 + 44 + 84 + 43 = 868
    let all: Vec<Item> = counts_parts(sh).into_iter().flat_map(|(_, v)| v).collect();
    let (a, _) = schedule::tally_from(sh, &all, 0, false).unwrap();
    assert_eq!((2 + a.queries, sh.hdr_len() + a.body, a.nonces), (4_349, 238_152, 868));
    assert_eq!(2 + total.queries + 298 + 44 + 84 + 53, 4_349);
    assert_eq!(total.body + 23_688, 229_160);
    assert_eq!(sh.hdr_len(), 824);
    assert!(schedule::fs_len_ok(&a), "fsLenOK over the whole schedule");
    assert!(4_349 <= sh.qv, "qS within qV");
    // §3: the δ group 88; bind queries after caps 4,128, 2,176, 1,120 (32 + 16ℓ + 32·2^c); ground queries after a
    // bind 40; every other chain query 32 or ≡ 8 (mod 16); the longest is the first bind, 4,128
    // v2.2's cost rule holds everywhere but §6.6 level 4's G(13) after the final E(12) (RT-transcript.md)
    let exceptions: Vec<_> = counts_parts(sh)
        .iter()
        .flat_map(|(_, items)| schedule::bind_rule_exceptions(&schedule::tally_from(sh, items, 0, true).unwrap().0))
        .collect();
    assert!(exceptions.is_empty(), "{exceptions:?}");
    // §6.4b's fingerprint G(16) grinds on an empty buffer (40-byte query); §6.4's chain queries are 32 or ≡ 8 (16)
    let (mb, _) = schedule::tally_from(sh, &schedule::mini_bus(sh), 0, true).unwrap();
    assert_eq!(mb.ground_bufs[0], (16, 8));
    let (ty, _) = schedule::tally_from(sh, &schedule::typed_phases(sh), 0, true).unwrap();
    assert!(ty.chain_lengths.iter().chain(&mb.chain_lengths).all(|&l| l == 32 || l % 16 == 8));
    // §6.3 (v2.4): no group with g ≥ 15; caller and link queries 1,064 (after an E(64)), 440, 72, 40
    for items in [schedule::sponge_caller(sh), schedule::sponge_link(sh)] {
        let (t, _) = schedule::tally_from(sh, &items, 1_024, true).unwrap();
        assert!(t.ground_bufs.iter().all(|&(g, _)| g < 15) && t.chain_lengths.iter().all(|&l| l % 16 == 8));
        assert_eq!(t.chain_lengths[0], 1_064);
    }
    let cl = &total.chain_lengths;
    for want in [88usize, 4_128, 2_176, 1_120, 40] {
        assert!(cl.contains(&want), "{want}");
    }
    let binds = [4_128usize, 2_176, 1_120, 1_120]; // §6.5's bind is 32 bytes after §6.4b's last y (v2.3)
    assert!(cl.iter().all(|&l| l == 32 || l % 16 == 8 || binds.contains(&l)), "chain lengths");
    assert_eq!(*cl.iter().max().unwrap(), 4_128);
    // §8: a stream of 16 steps makes 1 + 2·15 signatures
    assert_eq!(1 + 2 * (16 - 1), 31);
    // §5 table: path queries 14, 14, 14, 13, 12; the cap bytes of §6.1
    assert_eq!(sh.levels.iter().map(|l| l.path()).collect::<Vec<_>>(), [14, 14, 14, 13, 12]);
    assert_eq!(sh.levels[0].cap_bytes(), 4_096);
}

/// R9: FORMAT6 v2.6's counts for `P17` (P17-freeze §1.3, §2): §6's table, §6.2's sub-counts, §7's `qS = 4,106`
/// and `|π| = 230,424`, the length rule, and level 4's `G(18)` on 136 bytes as the one bind-rule exception (v2.6 §4).
#[test]
fn schedule_counts_p17() {
    let sh = &P17;
    let mut pending = 0;
    let mut in_group = false;
    let mut total = schedule::Tally::default();
    let mut rows = Vec::new();
    for (name, items) in counts_parts(sh) {
        let (t, p) = schedule::tally_from(sh, &items, pending, in_group).unwrap();
        pending = p;
        in_group = true;
        rows.push((name.clone(), t.body, t.queries, t.nonces));
        if !name.starts_with("6.3") && !name.starts_with("6.4") {
            total.body += t.body;
            total.queries += t.queries;
            total.nonces += t.nonces;
            total.draws += t.draws;
            total.binds += t.binds;
            total.opening_queries += t.opening_queries;
        }
        assert!(schedule::fs_len_ok(&t) && schedule::fs_len_ok_for(sh, &t), "{name}: length rule");
        total.chain_lengths.extend(t.chain_lengths);
    }
    let want = [
        ("6.1", 4_120, 25, 1),
        ("6.2", 26_640, 377, 356),
        ("6.3caller", 504, 13, 13),
        ("6.3core", 23_688, 298, 293),
        ("6.3link", 728, 31, 31),
        ("6.4ty", 3_448, 83, 83),
        ("6.4mb", 3_448, 53, 43),
        ("6.5", 8, 34, 1),
        ("6.6L0", 88_848, 1_591, 8),
        ("6.6L1", 31_648, 662, 6),
        ("6.6L2", 20_224, 416, 6),
        ("6.6L3", 14_848, 292, 6),
        ("6.6L4", 11_448, 229, 7),
    ];
    assert_eq!(rows, want.map(|(n, b, q, k)| (n.to_string(), b, q, k)));
    assert_eq!((total.body, total.queries, total.nonces), (197_784, 3_626, 391));
    assert_eq!((total.draws, total.binds, total.opening_queries), (569, 6, 3_051));
    // §6.2: 512 bytes before row 6, 26,128 from row 6 on
    let tb = schedule::tree_batch_12x2(sh);
    let (head, _) = schedule::tally_from(sh, &tb[..6], 16, true).unwrap();
    assert_eq!(head.body, 512);
    let (core, _) = schedule::tally_from(sh, &tb[6..], 0, true).unwrap();
    assert_eq!(core.body, 26_128);
    // §7: qS = 2 + 3,626 + 298 + 44 + 83 + 53 = 4,106; |π| = 824 + 221,472 + 1,232 + 3,448 + 3,448 = 230,424
    let all: Vec<Item> = counts_parts(sh).into_iter().flat_map(|(_, v)| v).collect();
    let (a, _) = schedule::tally_from(sh, &all, 0, false).unwrap();
    assert_eq!((2 + a.queries, sh.hdr_len() + a.body, a.nonces), (4_106, 230_424, 854));
    assert_eq!((sh.qs, sh.pi_len), (4_106, 230_424));
    assert_eq!(2 + total.queries + 298 + 44 + 83 + 53, 4_106);
    assert_eq!(total.body + 23_688, 221_472);
    assert_eq!((sh.hdr_len(), sh.hdr_len() + 32), (824, 856));
    assert!(schedule::fs_len_ok(&a) && schedule::fs_len_ok_for(sh, &a), "fsLenOK over the whole schedule");
    assert!(4_106 * 3 / 2 <= sh.qv, "qS·3/2 within qV");
    // v2.6 §4: the bind rule holds everywhere but level 4's position group, G(18) on E(8) + its nonce = 136 bytes
    let exceptions: Vec<_> = counts_parts(sh)
        .iter()
        .flat_map(|(_, items)| schedule::bind_rule_exceptions(&schedule::tally_from(sh, items, 0, true).unwrap().0))
        .collect();
    assert_eq!(exceptions, [(18, 136)]);
    // §3: the bind queries after caps 4,128, 2,176, 1,120; the final-polynomial ground query 32 + 8·16 + 8 = 168
    let cl = &total.chain_lengths;
    for want in [88usize, 4_128, 2_176, 1_120, 40, 168] {
        assert!(cl.contains(&want), "{want}");
    }
    let binds = [4_128usize, 2_176, 1_120, 1_120];
    assert!(cl.iter().all(|&l| l == 32 || l % 16 == 8 || binds.contains(&l)), "chain lengths");
    assert_eq!(*cl.iter().max().unwrap(), 4_128);
    // §5 table: positions 6, 6, 7, 7, 8 a draw, draws 19, 8, 4, 3, 3; paths 13, 13, 13, 12, 11
    assert_eq!(sh.levels.iter().map(|l| l.per_draw()).collect::<Vec<_>>(), [6, 6, 7, 7, 8]);
    assert_eq!(sh.levels.iter().map(|l| l.position_draws()).collect::<Vec<_>>(), [19, 8, 4, 3, 3]);
    assert_eq!(sh.levels.iter().map(|l| l.path()).collect::<Vec<_>>(), [13, 13, 13, 12, 11]);
    assert_eq!(sh.levels.iter().map(|l| l.ht).collect::<Vec<_>>(), [20, 19, 18, 17, 16]);
    assert_eq!(sh.levels[0].cap_bytes(), 4_096);
    // the ladder: M = 18 + 6, each level's columns the previous level's after its fold, 2^2 + 4 final coefficients
    let l = sh.levels;
    assert_eq!(l[0].log_msg_cols as usize + l[0].fold, sh.stack_log as usize);
    for i in 1..5 {
        assert_eq!(l[i].log_msg_cols as usize + l[i].fold, l[i - 1].log_msg_cols as usize);
        assert_eq!(l[i].ht, l[i].log_msg_cols + l[i].log_inv_rate);
    }
    assert_eq!(sh.final_coeffs, (1 << l[4].log_msg_cols) + 4);
    assert_eq!(sh.tail_rounds, l[4].log_msg_cols as usize);
    assert_eq!((sh.relayout, sh.kappa, sh.stack_log, sh.log_blocks), (18, 18, 24, 17));
}

/// R9: the shape literals `qs`, `pi_len` of both shapes against the schedule, and the build's [`SHAPE`].
#[test]
fn shape_counts_match_schedule() {
    for sh in [&P18, &P17, &P17S, &crate::params::P17H, &crate::params::P17G, &crate::params::P17F, &crate::params::P17F3] {
        let all: Vec<Item> = counts_parts(sh).into_iter().flat_map(|(_, v)| v).collect();
        let (a, _) = schedule::tally_from(sh, &all, 0, false).unwrap();
        assert_eq!((2 + a.queries, sh.hdr_len() + a.body), (sh.qs, sh.pi_len));
    }
    assert!(SHAPE == P18 || SHAPE == P17S);
    assert_eq!(SHAPE == P17S, cfg!(feature = "p17"));
}

/// Four-level H19 `P17S` has `qS = 4,366`, `|π| = 246,040`, nonces, the trace stream's `hashedLen6`
/// and `B`, the length rule, and `P17`/`P18`'s `B` (3,816 and 4,002, FORMAT6 v2.6/v2.5.1) from the same formula.
#[test]
fn p17s_counts() {
    use crate::params::PB;
    assert_eq!(legacy_trace_len(&P18), 544_152);
    assert_eq!(legacy_trace_len(&P17), 518_928);
    for sh in [&P18, &P17] {
        assert_eq!(legacy_trace_len(sh) / 136 + 1, sh.trace_rows);
    }
    let sh = &P17S;
    let all: Vec<Item> = schedule::fixed_parts(sh, true).into_iter().flat_map(|(_, v)| v).collect();
    let (a, _) = schedule::tally_from(sh, &all, 0, false).unwrap();
    let l = schedule::trace_len(sh);
    eprintln!("P17S: qS {} |pi| {} body {} nonces {} draws {} binds {} opening queries {} hashedLen {} B {}",
        2 + a.queries, sh.hdr_len() + a.body, a.body, a.nonces, a.draws, a.binds, a.opening_queries, l, l / 136 + 1);
    let mut pend = 0;
    for (name, items) in schedule::fixed_parts(sh, true) {
        let (t, p) = schedule::tally_from(sh, &items, pend, true).unwrap();
        pend = p;
        if name == "6.2" {
            // §6.2 includes rows 1–5 and the 24-layer tree core at κ = 18.
            assert_eq!((t.body, t.queries, t.nonces), (49_792, 682, 662));
        }
        eprintln!("P17S part {name}: body {} queries {} nonces {} draws {} binds {} items {:?}", t.body, t.queries, t.nonces, t.draws, t.binds,
            if name.starts_with("6.6") || name == "6.1" || name == "6.5" { format!("{items:?}") } else { String::new() });
    }
    eprintln!("P17S bind-rule exceptions {:?}", schedule::bind_rule_exceptions(&a));
    eprintln!("P17S max chain {}", a.chain_lengths.iter().max().unwrap());
    eprintln!("PB hashedLen {}", schedule::trace_len(&PB));
    let want = (4366, 246_040, 4059);
    assert_eq!((2 + a.queries, sh.hdr_len() + a.body, sh.trace_rows), want);
    // R15Schedule.lean proves blocks_P17T24 and nonceCount_P17T24.
    assert_eq!((l, a.nonces), (551_952, 1_158));
    assert_eq!(l / 136 + 1, sh.trace_rows);
    assert_eq!(PB.trace_rows, sh.trace_rows, "shape B's children are P17S proofs");
    assert!(schedule::fs_len_ok_for(sh, &a) && schedule::fs_len_ok(&a));
    assert_eq!(sh.forbidden_lengths(), vec![64, 224, 256]);
    // Compare §6.2–6.5 with the same 24-layer core on the P17 geometry.
    let (p, q) = (schedule::fixed_parts(sh, true), schedule::fixed_parts(&P17, true));
    for i in 1..8 {
        if p[i].0 == "6.5" && crate::params::S_J0 {
            // m2a (d): §6.5 grinds the batch row at 12 (P17's 17); the part is otherwise P17's
            let g = schedule::Item::G(P17.grind_batch);
            let want: Vec<Item> = q[i].1.iter().map(|o| if *o == g { schedule::Item::G(sh.grind_batch) } else { *o }).collect();
            assert_eq!((&p[i].0, &p[i].1), (&q[i].0, &want), "part {}", p[i].0);
            continue;
        }
        assert_eq!(p[i], q[i], "part {}", p[i].0);
    }
}

/// Shape B's literals against its schedule (`D = 3, S = 8`, unpacked `packBits = 0`, `lanes = 26`, 3-level B1 + Idea 024A + Idea 023: mini-bus `|π| = 105,264`, `qS = 2,258`, 301 nonces;
/// H+ 102,696, 2,228, 264),
/// its length rule (leaf 208 B, node 64, `E`-leaf 512), and `mini_bus_at(12)` = P17's mini-bus.
#[test]
fn shape_b_counts() {
    let sh = &crate::params::PB;
    let all: Vec<Item> = schedule::fixed_parts_b(sh).into_iter().flat_map(|(_, v)| v).collect();
    let (a, _) = schedule::tally_from(sh, &all, 0, false).unwrap();
    // L7/C12: the lookup trades the mini-bus's 51 nonces for 14 (link, `α`, 12 row rounds)
    let hot = if crate::params::B_HOTWIRE { 51 - 14 } else { 0 };
    let fold = usize::from(crate::params::B_ONEFOLD) + usize::from(crate::params::B_NOFOLD) + 8 * usize::from(crate::params::B_NOMID) + 14 * usize::from(crate::params::B_NOLINK);
    assert_eq!((2 + a.queries, sh.hdr_len() + a.body, a.nonces), (sh.qs, sh.pi_len, 301 - hot - fold));
    let (dq, db) = (
        crate::params::PB_DQ + crate::params::PB_C2_DQ + crate::params::PB_OOD2_DQ,
        crate::params::PB_DB + crate::params::PB_C2_DB + crate::params::PB_OOD2_DB,
    );
    assert_eq!((sh.qs as isize - dq, sh.pi_len as isize - db), (2258, 105_264));
    assert!(schedule::fs_len_ok_for(sh, &a), "shape B's chain lengths avoid {:?}", sh.forbidden_lengths());
    assert_eq!(sh.forbidden_lengths(), if crate::params::B_C2 {
        if crate::params::B_SWAP { vec![64, 8 * crate::params::PB_L0_WORDS, 256, 512, 237] } else { vec![64, 400, 256, 512] }
    } else { vec![64, 208, 512] });
    // L7: the generated ShortFront table is d1fe85b6's in the mini-bus build, and its totals are the fronts'
    let table = crate::params::short_front_widths();
    if !crate::params::B_HOTWIRE {
        assert_eq!(table, crate::params::PB_COMPACT_FRONT_WIDTHS);
    }
    // L9 DIET / DIET-Wire: the wire front is the active codec's, not the ShortFront table's
    let short = if crate::params::B_DIET {
        crate::diet::wire_len()
    } else if crate::params::B_WIRE_DIET {
        crate::diet::wire_diet_len()
    } else {
        table.iter().map(|&(c, w)| c * w).sum::<usize>()
    };
    assert_eq!(short, crate::params::PB_COMPACT_SHORT_FRONT);
    assert_eq!(table.iter().map(|&(c, _)| 8 * c).sum::<usize>(), crate::params::PB_COMPACT_FRONT);
    if !crate::params::B_ONEFOLD {
        assert_eq!(crate::diet::layout().len() * 8, crate::params::PB_COMPACT_FRONT);
    }
    assert_eq!(schedule::mini_bus_at(12), schedule::mini_bus(sh));
    assert_eq!((schedule::mb_grind_ab(12), schedule::mb_grind_ab(13)), (16, 17));
}

/// L18s: the text of the Lean entry's file `file` (`submissions/final/lean`, or `$LVM6_LEAN_DIR`).
fn lean_file(file: &str) -> String {
    let dir = std::env::var("LVM6_LEAN_DIR")
        .unwrap_or_else(|_| concat!(env!("CARGO_MANIFEST_DIR"), "/../../../lean").to_string());
    let path = format!("{dir}/{file}");
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e} (set LVM6_LEAN_DIR to the entry's lean/)"))
}

/// L18s: the decimal integers of `text` between its only `anchor` and the first `stop` after it.
fn lean_nums(text: &str, anchor: &str, stop: &str) -> Vec<u64> {
    assert_eq!(text.matches(anchor).count(), 1, "`{anchor}`: not exactly once");
    let rest = &text[text.find(anchor).unwrap() + anchor.len()..];
    let body = &rest[..rest.find(stop).unwrap_or_else(|| panic!("no `{stop}` after `{anchor}`"))];
    body.split(|c: char| !c.is_ascii_digit()).filter(|w| !w.is_empty()).map(|w| w.parse().unwrap()).collect()
}

/// L18s (Lean wiring of the slack package): the literals of the Lean verifier, read from its files
/// (`Lvm6Params17BS`, `Lvm6Params17B`, `Lvm6FormatP17B`, `ShortFrontBDef`, `CompactBVerify`, `R15Terminal`), are this build's under
/// the default `LVM6_B_SLACK=1`: the WHIR thresholds, ends, lists, fold rounds and queries, `J₀`, the lanes, `L₀`,
/// `qS`, the raw `|π|`, the CompactB sizes and DIET-Wire v2's slot table `frontSpec`. Not compared here (decided in
/// the Lean instead): the fold needs `foldNeed` (least budgets, `foldNeed_pred_fails`), the per-round witnesses, the
/// grinds (`tBits` of the thresholds, `P17B_slackGrinds`) and the CompactB regions and frames.
#[test]
fn lean_l18s_literals() {
    use crate::params::{self as p, PbGroup};
    if !p::PB_SLACK_LADDER || !p::B_FRAC || !p::B_FOLDG || !p::B_WIRE_DIET {
        // the Lean pins the default build only: nothing to compare in a build with a slack flag off
        eprintln!("lean_l18s_literals: skipped (a slack flag is off; the Lean verifier pins the default build)");
        return;
    }
    let u = |v: &[usize]| v.iter().map(|&x| x as u64).collect::<Vec<u64>>();
    // `Params17BS.foldT`, `queryT`, `batchT`; two-sample OOD groups have no threshold
    let bs = lean_file("Lvm6Params17BS.lean");
    let fold: Vec<u64> = (0..3).map(|i| p::pb_t(PbGroup::Fold(i)).unwrap()).collect();
    let query: Vec<u64> = (0..3).map(|i| p::pb_t(PbGroup::Query(i)).unwrap()).collect();
    assert_eq!(fold, [4_700_320_636_137_407, 5_042_455_815_212_701, 4_555_715_795_793_355]);
    assert_eq!(fold, lean_nums(&bs, "\ndef foldT : List ℕ :=", "\n"));
    assert_eq!(query, [1_660_198_132_846, 11_607_141_741_667, 30_634_053_343_870]);
    assert_eq!(query, lean_nums(&bs, "\ndef queryT : List ℕ :=", "\n"));
    let batch = p::pb_t(PbGroup::Batch).unwrap();
    assert_eq!(batch, 1_448_783_867_201_854);
    assert_eq!(vec![batch], lean_nums(&bs, "\ndef batchT : ℕ :=", "\n"));
    assert!((0..3).all(|i| p::pb_ood_samples(i) == 2 && p::pb_t(PbGroup::Ood(i)).is_none()));
    // the ladder's ends, fold rounds and lists (`Params17BS.levels`, `lists_eq`), the queries, `J₀ = 10`
    assert_eq!(p::PB_SLACK_ENDS.0, [1_052_893, 187_436, 24_640]);
    assert_eq!(p::PB_SLACK_ENDS.1, [12, 12, 12]);
    assert_eq!(p::PB_SLACK_LISTS, [857, 991, 829]);
    assert_eq!(p::PB_J0, 10);
    let lv = lean_nums(&bs, "\ndef levels : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=", "\n\n");
    let (mut at, mut ends, mut folds) = (0usize, Vec::new(), Vec::new());
    while at < lv.len() {
        let k = lv[at + 2] as usize;
        folds.push(k);
        ends.push(lv[at + 3]);
        at += 4 + 3 * k;
    }
    assert_eq!(at, lv.len());
    assert_eq!(ends, p::PB_SLACK_ENDS.0);
    assert_eq!(ends, p::PB.levels.iter().map(|l| l.agreement_end).collect::<Vec<_>>());
    assert_eq!(folds, p::PB.levels.iter().map(|l| l.fold).collect::<Vec<_>>());
    assert_eq!(u(&p::PB_SLACK_LISTS), lean_nums(&bs, "\ntheorem lists_eq : levels.map listOf =", ":="));
    let queries: Vec<usize> = p::PB.levels.iter().map(|l| l.queries).collect();
    assert_eq!(u(&queries), lean_nums(&bs, "\ndef queries : List ℕ :=", "\n"));
    assert_eq!(vec![p::PB_J0 as u64], lean_nums(&bs, "\ndef stackedClaims : ℕ :=", "\n"));
    // the schedule's grinds (`P17B_slackGrinds`: fold 12, OOD 0, query 24/21/20) and l54’s 46 committed lanes
    let g: Vec<_> = p::PB.levels.iter().map(|l| (l.grind_fold, l.grind_ood, l.grind_query)).collect();
    assert_eq!(g, [(12, 0, 24), (12, 0, 21), (12, 0, 20)]);
    assert_eq!(p::PB.lanes, 46);
    // `P17B`'s shape (`Lvm6FormatP17B`): lanes, per-level queries and folds, `J₀`, `qS`, `L₀`, the raw `|π|`
    let fb = lean_file("Lvm6FormatP17B.lean");
    let shape = &fb[fb.find("\ndef P17B : Shape :=").expect("`def P17B`")..];
    let shape = &shape[..shape.find("\n\n").unwrap() + 1];
    assert_eq!(vec![p::PB.lanes as u64], lean_nums(shape, "\n    lanes :=", "\n"));
    let sl = lean_nums(shape, "\n    levels :=", "]");
    assert_eq!(sl.len(), 8 * p::PB.levels.len());
    let qf: Vec<(usize, usize)> = p::PB.levels.iter().map(|l| (l.queries, l.fold)).collect();
    assert_eq!(qf, sl.chunks(8).map(|c| (c[3] as usize, c[4] as usize)).collect::<Vec<_>>());
    assert_eq!(vec![p::PB_J0 as u64], lean_nums(shape, "\n    J₀ :=", "\n"));
    assert_eq!(vec![p::PB.qs as u64], lean_nums(shape, "\n    qS :=", "\n"));
    assert_eq!(vec![p::PB_LIST0 as u64], lean_nums(shape, "\n    L₀ :=", "\n"));
    assert_eq!(vec![p::PB.pi_len as u64], lean_nums(shape, "\n    piLen :=", "\n"));
    assert_eq!(vec![p::PB.qs as u64], lean_nums(&lean_file("Lvm6Params17B.lean"), "\ndef qS : ℕ :=", "\n"));
    // the CompactB sizes (`logicalFrontB`, `shortFrontBytes`, `payloadBytes`, `pzBC`) and `qS`, the raw `|π|`
    // (size audit `hot-zero`: the omitted pointer slice's 16 B)
    let hz = if p::B_HOT_ZERO { 16 } else { 0 };
    // `narrow`: 159 nonce bits fewer, the trailing stream 20 B shorter (and no pad bit)
    let nw = if p::B_NARROW { 20 } else { 0 };
    let nb = if p::B_NARROW { 159 } else { 0 };
    assert_eq!(
        (p::PB_COMPACT_FRONT, p::PB_COMPACT_SHORT_FRONT, p::PB_COMPACT_PAYLOAD, p::PB_COMPACT_LEN),
        (16_520, 14_732 - hz - nw, 59_061, 73_793 - hz - nw)
    );
    assert_eq!((p::PB.qs, p::PB.pi_len), (2_201, 98_328));
    let sf = lean_file("ShortFrontBDef.lean");
    let abbrev = |n: &str| lean_nums(&sf, &format!("\nabbrev {n} : Nat :="), "\n");
    assert_eq!(abbrev("logicalFrontB"), [p::PB_COMPACT_FRONT as u64]);
    assert_eq!(abbrev("shortFrontBytes"), [p::PB_COMPACT_SHORT_FRONT as u64]);
    let cv = lean_file("CompactBVerify.lean");
    let terminal = lean_file("R15Terminal.lean");
    assert!(cv.contains("\ndef payloadBytes : Nat := H19.payloadBytes\n"));
    assert_eq!(lean_nums(&terminal, "\ndef payloadBytes : Nat :=", "\n"), [p::PB_COMPACT_PAYLOAD as u64]);
    assert_eq!(lean_nums(&terminal, "\ndef shortFrontBytes : Nat :=", "\n"), [p::PB_COMPACT_SHORT_FRONT as u64]);
    assert_eq!((p::PB_L0_WORDS, p::PB_L0_OMIT, p::PB_L0_WIRE), (46, 132, 236));
    assert_eq!(p::PB.forbidden_lengths(), vec![64, 368, 256, 512, p::PB_L0_WIRE + 1]);
    assert_eq!(lean_nums(&terminal, "\ntheorem size_expandRows (r : ByteArray) (h : r.size = ", ")"), [p::PB_L0_WIRE as u64]);
    if p::B_VARLEN {
        assert!(cv.contains("\ndef cutsBC : List Nat := H19.cutsBC\n"));
        assert_eq!(lean_nums(&terminal, "\ndef cutsBC : List Nat :=", "\n"), u(p::PB_COMPACT_CUTS));
        assert_eq!(p::PB_COMPACT_CUTS, &[0, 114, 200, 314, 399, 455, 542, 655, 740, 855]);
        let lengths: Vec<u64> = p::PB_COMPACT_CUTS.iter().map(|&cut| (p::PB_COMPACT_LEN - cut) as u64).collect();
        assert_eq!(lean_nums(&terminal, "\ntheorem sizes : sizesBC = [", "]"), lengths);
    }
    // H19's fixed sponge lane tables live with the terminal decoder.
    let hex = |anchor: &str| -> Vec<u64> {
        assert_eq!(terminal.matches(anchor).count(), 1, "`{anchor}`: not exactly once");
        let rest = &terminal[terminal.find(anchor).unwrap() + anchor.len()..];
        rest[..rest.find(']').unwrap()].split("0x").skip(1).map(|w| u64::from_str_radix(&w[..16], 16).unwrap()).collect()
    };
    assert_eq!(hex("\ndef spongeStates : Array UInt64 := #["), crate::fixed::STATES);
    assert_eq!(hex("\ndef basisScales : Array UInt64 := #["), crate::fixed::SCALES);
    assert_eq!(hex("\ndef basisInverses : Array UInt64 := #["), crate::fixed::INVERSES);
    // DIET-Wire v2's slot table (`ShortFrontBDef.denseWordsB`, `frontSpec`)
    let slots = crate::diet::wire_diet_slots();
    assert_eq!(slots.len(), 2_065);
    assert_eq!(abbrev("denseWordsB"), [slots.len() as u64]);
    let spec = lean_nums(&sf, "\ndef frontSpec : Array (Nat × Nat) := #[", "]");
    let runs = wire_diet_runs();
    assert_eq!(runs.len(), if p::B_HOT_ZERO { 432 } else { 430 });
    assert_eq!(spec.chunks(2).map(|c| (c[0], c[1])).collect::<Vec<_>>(), runs);
    // the nonce bits (`wireNonceBitsB`, `wireMainNonceBitsB`: slot widths 1..63; data and copies are 64, constants 65,
    // zero words 0) and the main stream's zero pad bits (`wirePadBitsB`, checked by `expandFront`, `wirePad_eq`)
    let bits: usize = slots.iter().filter(|s| (1..64).contains(&s.1)).map(|s| s.1).sum();
    let main = bits - crate::diet::WIRE_HDR_NONCE_BITS + crate::diet::SELECTOR_BITS;
    let pad = if p::B_NARROW { 0 } else { 1 };
    assert_eq!((bits, main, 8 * main.div_ceil(8) - main), (1_299 - nb, 1_311 - nb, pad));
    assert_eq!(crate::diet::WIRE_HDR_NONCE_BITS, 48);
    assert_eq!(crate::diet::wire_diet_len(), p::PB_COMPACT_SHORT_FRONT);
    // `narrow`: the query fields 29/28/28 bits; offsets move by the 154 bits narrowed before L0's
    let (q0, q1, q2, nq): (usize, usize, usize, u64) = if p::B_NARROW { (29, 28, 28, 154) } else { (30, 30, 30, 0) };
    assert_eq!(slots[1402], (117_621 - 8 * hz as u64 - nq, q0));
    assert_eq!(slots[1456], (117_715 - 8 * hz as u64 - nq - (30 - q0) as u64, q1));
    assert_eq!(slots[2024], (117_825 - 8 * hz as u64 - nq - (30 - q0 + 30 - q1) as u64, q2));
    assert_eq!(slots.iter().filter(|s| (20..64).contains(&s.1)).count(), 3);
    // Fill each field to its maximum, including the three G(1) roots.
    let mut full = vec![0xff; p::PB_COMPACT_SHORT_FRONT];
    full[0] = 0x53;
    full[7] = 0x03;
    *full.last_mut().unwrap() = 0xff >> pad;
    let ds = 14_568 - hz; // the main stream's first byte (size audit `hot-zero`: 2 data words fewer)
    let mut first = u64::from_le_bytes(full[ds..ds + 8].try_into().unwrap()) & (!0 << 60);
    for (j, word) in [221usize, 221, 221, 1146, 1146, 1146].iter().enumerate() {
        first |= ((*word - 193) as u64) << (10*j);
    }
    full[ds..ds + 8].copy_from_slice(&first.to_le_bytes());
    let logical = crate::diet::unpack_wire(&full).unwrap();
    // an early G(2) field holds `2^G2 − 1`; three selectors each add `2^G2`
    let g2 = 1u64 << p::NARROW_G2_BITS;
    for word in [221usize, 1146] {
        assert_eq!(u64::from_le_bytes(logical[8*word..8*word+8].try_into().unwrap()), 4 * g2 - 1);
    }
    let mut overflow = logical.clone();
    overflow[8*221] = (5 * g2 - 1) as u8;
    assert!(std::panic::catch_unwind(|| crate::diet::pack_wire(&overflow)).is_err());
    assert_eq!(crate::diet::pack_wire(&logical), full);
    // Malformed selector codes still have deterministic, bounded semantics.
    // Corrections follow Copy(924) and Copy(925), and arithmetic wraps.
    assert_eq!(slots[924], slots[926]);
    assert_eq!(slots[925], slots[927]);
    for code in [0usize, 1, 731, 732, 733, 734, 1023] {
        for shift in (0..60).step_by(10) {
            let mut mutated = full.clone();
            let tags = (!0u64 << 60) | ((code as u64) << shift);
            mutated[ds..ds + 8].copy_from_slice(&tags.to_le_bytes());
            let decoded = crate::diet::unpack_wire(&mutated).unwrap();
            for k in [194, 924, 925, 926, 927, 1216] {
                let got = u64::from_le_bytes(decoded[8*k..8*k+8].try_into().unwrap());
                assert_eq!(got, if 193 + code == k { u64::MAX.wrapping_add(g2) } else { u64::MAX });
            }
            assert_eq!(&decoded[..824], &logical[..824]);
            for cap in [189, 1393, 1447] {
                assert_eq!(&decoded[8*cap..8*cap+32], &logical[8*cap..8*cap+32]);
            }
        }
    }
    let mut g1 = Vec::new();
    for (i, word) in crate::schedule::front_words_b(&p::PB).into_iter().enumerate() {
        let Some(n) = word else { continue };
        if n.g != 1 {
            continue;
        }
        let max = u64::from_le_bytes(logical[8*i..8*i+8].try_into().unwrap());
        let run = matches!((n.part.as_str(), n.idx),
            ("6.3caller", 0..=13) | ("6.3link", 0..=18) | ("6.4ty", 0..=20));
        if run {
            g1.push(max);
            let len = match n.part.as_str() { "6.3caller" => 14, "6.3link" => 19, _ => 21 };
            assert_eq!(max, if n.idx == 0 { 255 } else if n.idx + 11 >= len { 1 } else { 3 });
        } else {
            assert_eq!(max, if p::B_NARROW && n.part == "6.4ty" { 15 } else { 31 });
        }
    }
    assert_eq!(g1.len(), 54);
    assert_eq!(g1.iter().filter(|&&x| x == 255).count(), 3);
    if pad > 0 {
        *full.last_mut().unwrap() = 0xff;
        assert!(crate::diet::unpack_wire(&full).is_none());
    }
    assert_eq!(abbrev("wireNonceBitsB"), [bits as u64]);
    assert_eq!(abbrev("wireMainNonceBitsB"), [(main - crate::diet::SELECTOR_BITS) as u64]);
    assert_eq!(abbrev("wirePadBitsB"), [(8 * main.div_ceil(8) - main) as u64]);
}

/// P17F: the final step's shapes read `P17`'s widths item for item (the union scheme's read rule), and their caps
/// agree with `P17`'s at every common `(height, row width)` (its cap rule).
#[test]
fn p17f_union_rules() {
    let widths = |sh: &Shape| -> Vec<usize> {
        counts_parts(sh).into_iter().flat_map(|(_, v)| v).flat_map(|it| match it {
            Item::E(k) => vec![16; k],
            Item::K(k) => vec![8; k],
            Item::G(_) => vec![8],
            _ => vec![],
        }).collect()
    };
    for f in [&crate::params::P17G, &crate::params::P17F, &crate::params::P17F3] {
        assert_eq!(widths(f), widths(&P17));
        for (i, l) in f.levels.iter().enumerate() {
            for (j, m) in P17.levels.iter().enumerate() {
                if l.ht == m.ht && (i == 0) == (j == 0) {
                    assert_eq!(l.lv, m.lv, "cap at height {}", l.ht);
                }
            }
        }
    }
    // H3: P17H reads P17's widths up to level 3's fold rounds, then the final level's (68 scalars, a nonce, 6 tail
    // rounds), and its caps agree with P17's at every common (height, row width)
    let h = &crate::params::P17H;
    let (wh, wa) = (widths(h), widths(&P17));
    let p = wh.iter().zip(&wa).take_while(|(a, b)| a == b).count();
    // level 3's fold rounds end at read 4181 in both; the first 4 final scalars line up with P17's 4 high-part
    // scalars, so the widths first differ at read 4185
    assert_eq!((p, wa.len(), wh.len()), (4185, 4223, 4181 + 68 + 1 + 3 * 6));
    assert!(wh[4181..4181 + 68].iter().all(|&w| w == 16) && wh[4181 + 68] == 8);
    for (i, l) in h.levels.iter().enumerate() {
        for (j, m) in P17.levels.iter().enumerate() {
            if l.ht == m.ht && (i == 0) == (j == 0) {
                assert_eq!(l.lv, m.lv, "cap at height {}", l.ht);
            }
        }
    }
}

/// R9: §5's v2.6 examples (`P17`): level 0 (`ht = 20`) and level 4 (`ht = 16`, 8 positions a draw: position 7 is
/// bits 112–127, no surplus bits), answer `00 … 1f`; path at level 0, `p = 185991`: bits 0–12, cap entry 22.
#[test]
fn positions_example_p17() {
    let a: Digest = std::array::from_fn(|i| i as u8);
    assert_eq!(merkle::positions(&[codec::chi(&a)], 20, 6), [131328, 16432, 460293, 36992, 789258, 57552]);
    assert_eq!(merkle::positions(&[codec::chi(&a)], 16, 8), [256, 770, 1284, 1798, 2312, 2826, 3340, 3854]);
    let n = u128::from_le_bytes(a[..16].try_into().unwrap());
    assert_eq!(merkle::positions(&[codec::chi(&a)], 16, 8)[7] as u128, n >> 112);
    let p = 185991usize;
    assert_eq!((0..13).map(|t| (p >> t) & 1).collect::<Vec<_>>(), [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1]);
    assert_eq!(p >> 13, 22);
}

/// §2 (v2.2): the header's layout (`vk` at 88, `accIn` at 120, `|HDR| = 136 + 16v`), `parseHdr`'s rules, `hdrOk`.
#[test]
fn header_layout() {
    let sh = &P18;
    let (h, vk) = ([7u8; 32], [8u8; 32]);
    let hdr = schedule::header(sh, 0, 262144, &h, &[0; 32], &vk, None);
    assert_eq!(hdr.len(), 136 + 16 * sh.phi_vars);
    assert_eq!(&hdr[..8], &[0x53, 0x6C, 0x76, 0x6D, 0x36, 0, 0, 1]);
    assert_eq!(hdr[0], b'S');
    assert_eq!(&hdr[88..120], &vk);
    assert!(hdr[120..].iter().all(|&b| b == 0), "accIn zero at b = 0 (§2.1)");
    let (x, rest) = schedule::parse_header(sh, &hdr).unwrap();
    assert!(rest.is_empty());
    assert_eq!((x.b, x.n, x.h, x.c_prev, x.vk), (0, 262144, h, [0; 32], vk));
    let l = keccak256::hash(&[&[0x4Cu8][..], &h, &262144u64.to_le_bytes()].concat());
    assert!(schedule::hdr_ok(&vk, &l, &x) && !schedule::hdr_ok(&[9; 32], &l, &x) && !schedule::hdr_ok(&vk, &h, &x));
    let mut bad = hdr.clone();
    bad[56] = 1; // b = 0 with c' ≠ 0
    assert!(schedule::parse_header(sh, &bad).is_none());
    let mut bad = hdr.clone();
    bad[8] = 2; // b ∉ {0, 1}
    assert!(schedule::parse_header(sh, &bad).is_none());
    let node = schedule::header(sh, 1, 262144, &h, &[9; 32], &vk, None);
    let x = schedule::parse_header(sh, &node).unwrap().0;
    assert_eq!(x.c_prev, [9; 32]);
    let c = keccak256::hash(&[&[0x4Eu8][..], &[9; 32], &l].concat());
    assert!(schedule::hdr_ok(&vk, &c, &x));
}

/// §4 bind `B` (v2.2): one query `st ‖ buf` whose value is ignored; the state moves; the next ground query is
/// `st' ‖ LE64(ν)`, 40 bytes; no further draw directly after a bind.
#[test]
fn bind_item() {
    let o = Local::keyed(&key());
    let mut t = Transcript::start(&o, &[]);
    let cap: Vec<Digest> = (0..128u8).map(|i| [i; 32]).collect();
    let st0 = t.state();
    t.absorb_cap(&cap);
    t.bind();
    let st1 = t.state();
    t.ground(18);
    t.draws(2);
    let (body, tr) = t.finish();
    assert_eq!(tr[2].0.len(), 4_128);
    assert_eq!(&tr[2].0[..32], &st0);
    assert_eq!(tr[2].1, st1);
    assert_eq!(tr[3].0.len(), 40);
    assert_eq!(&tr[3].0[..32], &st1);
    assert_eq!(body.len(), 4_096 + 8, "a bind writes nothing to BODY");
}

/// The PRF `Keccak-256(k ‖ q)` on 0-, 103-, 104- and 239-byte queries (1, 1, 2, 2 permutations), against vectors
/// from an independent Keccak-256 (`k_i = 7i + 1`, `q_i = 31i ⊕ 0xA5`).
#[test]
fn prf_vectors() {
    let o = Local::keyed(&key());
    for (n, want) in [
        (0usize, "99d1533d5b1f52d46ed078f873d9e797591d47911c8622346cba44a38b23c06b"),
        (103, "a4ba618092f332e9048ff740f6fa4305bf51b5b1adfebdf7c896312ee813452b"),
        (104, "3913ae29a58b62726b99621f00b73af350943cf39dc430fe6987ad7c0b04365d"),
        (239, "fa7e05dde3c2eb6d1e346b6a4b866ad80edee8a553f46559802eacca168f2f92"),
    ] {
        let q: Vec<u8> = (0..n).map(|i| (i as u8).wrapping_mul(31) ^ 0xA5).collect();
        assert_eq!(o.ask(&q), hexd(want), "{n} bytes");
        assert_eq!(crate::oracle::perms(n), [1, 1, 2, 2][[0, 103, 104, 239].iter().position(|&m| m == n).unwrap()]);
        // the nonce path hashes the prefix once: same answers
        if n >= 8 {
            let mut out = [[0u8; 32]];
            o.ask_nonces_here(&q[..n - 8], codec::le64(&q[n - 8..]), &mut out);
            assert_eq!(out[0], hexd(want));
        }
    }
}

/// A small shape for an end-to-end skeleton run: three levels (FORMAT6 v2.2 is generic in their number), heights
/// 10, 9, 8, low grinds; P18's counts otherwise.
fn test_shape() -> Shape {
    const fn lvl(ht: u32, lv: u32, leaf_bytes: usize, queries: usize, fold: usize, cols: u32, gq: u32) -> Level {
        Level {
            ht,
            lv,
            leaf_bytes,
            queries,
            fold,
            log_msg_cols: cols,
            log_inv_rate: ht - cols,
            agreement_end: 0,
            grind_fold: 3,
            grind_ood: 4,
            grind_query: gq,
        }
    }
    static LEVELS: [Level; 3] = [lvl(10, 3, 368, 9, 6, 8, 4), lvl(9, 3, 256, 5, 4, 6, 3), lvl(8, 2, 256, 4, 4, 5, 3)];
    Shape { levels: &LEVELS, grind_batch: 4, ..P18 }
}

/// The skeleton executor at a small shape: `|BODY|`, the trace and the nonces equal the schedule's counts; every
/// query after `q₀` is a whole number of lanes; the run is a function of its inputs (two runs, same bytes).
#[test]
fn skeleton_matches_counts() {
    let sh = test_shape();
    let o = Local::keyed(&key());
    let items: Vec<Item> = schedule::fixed_parts(&sh, true).into_iter().flat_map(|(_, v)| v).collect();
    let (t, _) = schedule::tally_from(&sh, &items, 0, false).unwrap();
    assert!(schedule::fs_len_ok(&t));
    let run = || {
        let hdr = schedule::header(&sh, 0, 6, &[1; 32], &[0; 32], &[2; 32], None);
        let mut tr = Transcript::start(&o, &hdr);
        schedule::run_skeleton(&mut tr, &sh, &items, 77);
        let nonces = tr.nonces;
        let (body, trace) = tr.finish();
        (body, trace, nonces)
    };
    let (body, trace, nonces) = run();
    assert_eq!(body.len(), t.body);
    assert_eq!(trace.len(), 2 + t.queries);
    assert_eq!(t.binds, 2 + sh.levels.len() - 1, "a bind after every cap and before G(17)");
    assert_eq!(nonces, t.nonces);
    assert!(trace[1..].iter().all(|(q, _)| q.len() % 8 == 0));
    for (q, a) in trace.iter().step_by(97) {
        assert_eq!(*a, o.ask(q));
    }
    let again = run();
    assert_eq!((again.0, again.1), (body, trace));
}

/// L7 (dev): every nonce word of shape B's front with its width in the shipped table and the generated rule's.
#[test]
#[ignore]
fn short_front_dump() {
    let sh = &crate::params::PB;
    let words = schedule::front_words_b(sh);
    let shipped: Vec<usize> =
        crate::params::PB_COMPACT_FRONT_WIDTHS.iter().flat_map(|&(c, w)| std::iter::repeat_n(w, c)).collect();
    println!("words {} shipped {}", words.len(), shipped.len());
    for (i, (w, &b)) in words.iter().zip(&shipped).enumerate() {
        match w {
            None => assert_eq!(b, 8, "data word {i} at width {b}"),
            Some(n) => println!("{i} {} g{} q{} o{} f{} l{} idx{} shipped {b} rule {}", n.part, n.g, n.query as u8, n.ood as u8, n.first_fold as u8, n.last as u8, n.idx, crate::params::short_front_width(n)),
        }
    }
}

/// L7 (dev): this build's generated ShortFront table, for `ShortFrontBDef.frontWidths`.
#[test]
#[ignore]
fn short_front_table() {
    println!("table {:?}", crate::params::short_front_widths());
}

/// DIET-Wire: this build's `(tag, arg)` run table, the form of `ShortFrontBDef.frontSpec`:
/// `(0, count)` = `count` sequential Data words, `(1, count)` = `count` Zero words,
/// `(2, srcDataWord)` = Copy of aligned Data word `srcDataWord`, `(3, bitWidth)` = Nonce of `bitWidth` bits,
/// `(4, value)` = a constant header word.
fn wire_diet_runs() -> Vec<(u64, u64)> {
    use crate::diet::{self, WireWord};
    let l = diet::wire_diet_layout();
    let mut data_idx = vec![usize::MAX; l.len()];
    let mut n_data = 0usize;
    for (k, w) in l.iter().enumerate() {
        if *w == WireWord::Data {
            data_idx[k] = n_data;
            n_data += 1;
        }
    }
    let mut runs: Vec<(u64, u64)> = Vec::new();
    for w in &l {
        match *w {
            WireWord::Data => {
                if let Some((0, c)) = runs.last_mut() {
                    *c += 1;
                } else {
                    runs.push((0, 1));
                }
            }
            WireWord::Const(val) => runs.push((4, val)),
            WireWord::Zero | WireWord::Nonce(0) => {
                if let Some((1, c)) = runs.last_mut() {
                    *c += 1;
                } else {
                    runs.push((1, 1));
                }
            }
            WireWord::Copy(src) => runs.push((2, data_idx[src] as u64)),
            WireWord::Nonce(b) => runs.push((3, b as u64)),
        }
    }
    runs
}

/// DIET-Wire (dev): prints [`wire_diet_runs`], the generated `ShortFrontBDef.frontSpec`.
#[test]
#[ignore]
fn wire_diet_table() {
    use crate::diet::{self, WireWord};
    let l = diet::wire_diet_layout();
    let runs = wire_diet_runs();
    let n_data = l.iter().filter(|w| **w == WireWord::Data).count();
    let bits: usize = l.iter().map(|w| if let WireWord::Nonce(b) = w { *b } else { 0 }).sum();
    println!("runs_len {} n_data {} bits {} wire_len {}", runs.len(), n_data, bits, diet::wire_diet_len());
    for chunk in runs.chunks(10) {
        let s: Vec<String> = chunk.iter().map(|(t, a)| format!("({t}, {a})")).collect();
        println!("  {},", s.join(", "));
    }
}

/// L9 DIET: the diet's layout (H0's 7 words, D's 10 scalars, one field per nonce), its wire length, and `pack` and
/// `unpack` as inverses on a synthetic logical front (random data, nonces at their fields' top bit, shape B's header
/// constants, the derived slots zero as `unpack` writes them); `unpack` rejects a nonzero padding bit and a wrong length.
#[test]
fn diet_layout_and_round_trip() {
    if crate::params::B_ONEFOLD {
        return;
    }
    use crate::diet::{self, Word};
    let l = diet::layout();
    let count = |x: Word| l.iter().filter(|w| **w == x).count();
    assert_eq!((count(Word::Const), count(Word::Derived)), (7, 2 * diet::DERIVED));
    let nonces: Vec<usize> = l.iter().filter_map(|w| if let Word::Nonce(b) = w { Some(*b) } else { None }).collect();
    assert_eq!(nonces.len(), 264);
    let bits: usize = nonces.iter().sum();
    assert_eq!(diet::wire_len(), 8 * count(Word::Data) + bits.div_ceil(8));
    println!("diet: data words {}, nonce bits {bits} ({} B), wire front {}", count(Word::Data), bits.div_ceil(8), diet::wire_len());
    // the nonce fields by grind and kind, with the ShortFront width they replace
    let mut h: std::collections::BTreeMap<(bool, u32, usize, usize), usize> = Default::default();
    for n in schedule::front_words_b(&crate::params::PB).into_iter().flatten() {
        *h.entry((n.query, n.g, crate::params::short_front_width(&n), diet::nonce_bits(&n))).or_default() += 1;
    }
    for ((q, g, bytes, b), c) in h {
        println!("diet nonces: {} g{g} x{c}: ShortFront {bytes} B, field {b} bits", if q { "query" } else { "one-shot" });
    }
    let vk: crate::Digest = std::array::from_fn(|i| i as u8 ^ 0x5a);
    let mut front = Vec::with_capacity(8 * l.len());
    for (k, w) in l.iter().enumerate() {
        let r = schedule::mix(k as u64 ^ 0xd1e7);
        let v = match *w {
            Word::Data => r,
            Word::Const => match k {
                0 => u64::from_le_bytes(schedule::MAGIC_B),
                1 => 1,
                2 => 1 << 17,
                _ => u64::from_le_bytes(vk[8 * (k - 11)..8 * (k - 10)].try_into().unwrap()),
            },
            Word::Derived => 0,
            Word::Nonce(0) => 0,
            Word::Nonce(b) => (1u64 << (b - 1)) | (r & ((1u64 << (b - 1)) - 1)),
        };
        front.extend_from_slice(&v.to_le_bytes());
    }
    let wire = diet::pack(&front);
    assert_eq!(diet::unpack(&wire, &vk).as_deref(), Some(&front[..]));
    if bits % 8 != 0 {
        let mut t = wire.clone();
        *t.last_mut().unwrap() ^= 0x80;
        assert_eq!(diet::unpack(&t, &vk), None, "nonzero padding");
    }
    assert_eq!(diet::unpack(&wire[1..], &vk), None, "length");
}

/// DIET-Wire v2: sound wire layout, round-trip, tag/padding rejection,
/// and slot-level equivalence to bit extraction.
#[test]
fn wire_diet_layout_and_round_trip() {
    use crate::diet::{self, WireWord};
    let fold = usize::from(crate::params::B_ONEFOLD);
    let top3 = usize::from(crate::params::B_TOP3);
    let l = diet::wire_diet_layout();
    // `l12-derive` drops 12 words (`abc₂`, `c_out`, `in`, three `t₀`)
    let der = if crate::params::B_ABC2 { 2 } else { 0 } + if crate::params::B_COUT { 2 } else { 0 } + if crate::params::B_LINKIN { 2 } else { 0 } + if crate::params::B_T0 { 6 } else { 0 } + if crate::params::B_SLICE0 { 2 } else { 0 };
    // `no-fold` drops h₁'s 82 words (80 data, its 2 copy words) and t₁'s nonce
    let nofold = crate::params::B_NOFOLD;
    let (nf_words, nf_data, nf_copy, nf_nonce) = if nofold { (83, 80, 2, 1) } else { (0, 0, 0, 0) };
    // `b1-mid` drops the middle opening's 8 rounds (32 data words, 8 nonces) before the typed phases
    let nomid = crate::params::B_NOMID;
    let (nm_words, nm_data, nm_nonce) = if nomid { (40, 32, 8) } else { (0, 0, 0) };
    // `b1-link` drops the link's 14 shift rounds (56 data words, 14 nonces) and its `E(3)` (6 data words)
    let nolink = crate::params::B_NOLINK;
    let (nm_words, nm_data, nm_nonce) = if nolink { (nm_words + 76, nm_data + 62, nm_nonce + 14) } else { (nm_words, nm_data, nm_nonce) };
    let nf_words = nf_words + nm_words;
    let saved = 48 + 6 + if crate::params::B_HOTWIRE { 2 * crate::params::HOT_D } else { 0 };
    // L18s B_OOD2: each second OOD answer adds two words (§6.1's before every index checked below)
    let ood2 = (crate::params::PB_OOD2_DB / 8) as usize;
    let o0 = 2 * crate::params::B_OOD2_L0 as usize;
    assert_eq!(l.len(), 2429 - saved - 89 * fold - 6 * top3 - der - nf_words + ood2);
    let n_data = l.iter().filter(|w| **w == WireWord::Data).count();
    let n_const = l.iter().filter(|w| matches!(w, WireWord::Const(_))).count();
    let n_zero = l.iter().filter(|w| **w == WireWord::Zero).count();
    let n_copy = l.iter().filter(|w| matches!(w, WireWord::Copy(_))).count();
    let nonces: Vec<usize> = l.iter().filter_map(|w| if let WireWord::Nonce(b) = w { Some(*b) } else { None }).collect();
    let bits: usize = nonces.iter().sum();
    let main_bits = bits - diet::WIRE_HDR_NONCE_BITS + diet::SELECTOR_BITS;
    let high_words = 2 * usize::from(crate::params::B_SWAP);
    // size audit `hot-zero`: the zero pointer slice's two words move from data to zero
    let hz = 2 * usize::from(crate::params::B_HOT_ZERO);
    assert_eq!(
        (n_data, n_const, n_zero, n_copy, nonces.len()),
        (2156 - saved - 88 * fold - 6 * top3 - der - nf_data - nm_data + ood2 + high_words - hz, 3, 2 - high_words + hz, 4 - nf_copy, 264 - fold - nf_nonce - nm_nonce)
    );
    assert_eq!(diet::wire_diet_len(), 8 + 8 * n_data + main_bits.div_ceil(8));
    assert_eq!(diet::wire_diet_len(), crate::params::PB_WIRE_DIET_FRONT);
    // HDR 0..3 are constants; HDR 3..103 sit at physical words 1..101 (bytes 8..808)
    let slots = diet::wire_diet_slots();
    assert_eq!(slots.len(), l.len());
    assert_eq!(slots[0], (u64::from_le_bytes(schedule::MAGIC_B), 65));
    assert_eq!(slots[1], (1, 65));
    assert_eq!(slots[2], (1 << 17, 65));
    for k in 3..103 {
        assert_eq!(slots[k], (64 * (k - 2) as u64, 64));
    }
    let slack = crate::params::PB_SLACK_NONCE_DBITS != 0 || crate::params::PB_OOD2_DB != 0;
    if crate::params::B_C2 && crate::params::B_ONEFOLD && crate::params::B_TOP3 && der == 14 && nofold && !nomid && !slack {
        assert_eq!(bits, 1824);
        assert_eq!(main_bits, 1776);
        assert_eq!(diet::wire_diet_len(), 15_478);
    }
    if crate::params::B_C2 && crate::params::B_ONEFOLD && crate::params::B_TOP3 && der == 14 && nofold && nomid && !nolink && !slack {
        assert_eq!(bits, 1776);
        assert_eq!(main_bits, 1728);
        assert_eq!(diet::wire_diet_len(), 15_216);
    }
    if crate::params::B_C2 && crate::params::B_ONEFOLD && crate::params::B_TOP3 && der == 14 && nofold && nomid && nolink && !slack {
        assert_eq!(bits, 1692);
        assert_eq!(main_bits, 1644);
        assert_eq!(diet::wire_diet_len(), 14_710);
    }
    // Check exact indices for H+ build
    if crate::params::B_HOTWIRE {
        let zc = 1100 - 48 - if crate::params::B_COUT { 2 } else { 0 } - if crate::params::B_LINKIN { 2 } else { 0 } - if crate::params::B_T0 { 6 } else { 0 } - if crate::params::B_SLICE0 { 2 } else { 0 } - nm_words + o0;
        assert_eq!(l[zc], WireWord::Copy(zc - 2));
        assert_eq!(l[zc + 1], WireWord::Copy(zc - 1));
        let h10 = 1343 - 48 - 6 - der - nm_words + o0;
        if !nofold {
            assert_eq!(l[h10], WireWord::Copy(101));
            assert_eq!(l[h10 + 1], WireWord::Copy(102));
        }
        let l0_hi_zero = if crate::params::B_C2 { 1759 } else { 1748 } - saved - 89 * fold - 6 * top3 - der - nf_words + o0;
        let last = if crate::params::B_SWAP { WireWord::Data } else { WireWord::Zero };
        assert_eq!(l[l0_hi_zero], last);
        assert_eq!(l[l0_hi_zero + 1], last);
    }
    // Synthetic logical front obeying the const/zero/copy invariants
    let mut front_words = vec![0u64; l.len()];
    for (k, w) in l.iter().enumerate() {
        let r = schedule::mix(k as u64 ^ 0x51a7);
        front_words[k] = match *w {
            WireWord::Data => r,
            WireWord::Const(val) => val,
            WireWord::Zero => 0,
            WireWord::Copy(src) => front_words[src],
            WireWord::Nonce(0) => 0,
            WireWord::Nonce(b) => (1u64 << (b - 1)) | (r & ((1u64 << (b - 1)) - 1)),
        };
    }
    let mut front = Vec::with_capacity(8 * l.len());
    for v in &front_words {
        front.extend_from_slice(&v.to_le_bytes());
    }
    let wire = diet::pack_wire(&front);
    assert_eq!((wire[0], wire[7]), (0x53, 0x03));
    assert_eq!(diet::unpack_wire(&wire).as_deref(), Some(&front[..]));
    // Verify slot-based bit extraction agrees word-for-word
    for (k, &(arg, bit_width)) in slots.iter().enumerate() {
        let got = if bit_width == 65 {
            arg
        } else {
            let bit_off = arg as usize;
            let mut v = 0u64;
            for j in 0..bit_width {
                let at = bit_off + j;
                v |= u64::from((wire[at / 8] >> (at % 8)) & 1) << j;
            }
            v
        };
        assert_eq!(got, front_words[k], "slot mismatch at logical word {k}");
    }
    if main_bits % 8 != 0 {
        let mut t = wire.clone();
        *t.last_mut().unwrap() ^= 0x80;
        assert_eq!(diet::unpack_wire(&t), None, "nonzero padding must reject");
    }
    assert_eq!(diet::unpack_wire(&wire[1..]), None, "wrong length must reject");
    let mut bad0 = wire.clone();
    bad0[0] ^= 1;
    assert_eq!(diet::unpack_wire(&bad0), None, "wrong byte 0 must reject");
    let mut bad7 = wire.clone();
    bad7[7] ^= 1;
    assert_eq!(diet::unpack_wire(&bad7), None, "wrong byte 7 must reject");
    let mut longer = wire.clone();
    longer.push(0);
    assert_eq!(diet::unpack_wire(&longer), None, "extra byte must reject");
}
