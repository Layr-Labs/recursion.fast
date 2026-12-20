//! `full6` (WP R3, dev): complete lvm6 proofs at the build's shape (`P18`; `P17` with the feature `p17`) through [`crate::prove6`], toy-signed over the keyed local
//! oracle; `refv-full` (tools/r3v) checks each file as `acc` does.
//!
//! `lvm6-prover full6 OUT [SEED] [PARTS] [FLAGS]`: `PARTS` is `all` (default) or a comma list of `tree`, `sponge`,
//! `typed`, `mb` (dev: omitted parts are not proved; `refv-full` must be told the same list). `FLAGS`, comma list:
//! `check` asserts every stack claim natively and the opening's running claim at every level; `node` makes step 1
//! (leaf mode) in `OUT/leaf` and then step 2 (node mode, over step 1's signed proof, with a toy `σ_leaf`) in
//! `OUT/node`. Without `node` the leaf proof is written to `OUT` itself. P17F: `final` (with `node`) makes step 2 at the
//! final step's shape (`fs6::params::final_shape`, `HDR` magic `MAGIC_F`).

use std::path::Path;
use std::time::Instant;

use crate::format::{Signed, to_file, toy_sign, trace_digest};
use crate::keccak::keccak256;
use crate::prove6::{Child, Opts, Proved, prove6};
use crate::smoke::SplitMix;
use crate::stream::hex;

/// The dev oracle key and toy signer seed (as `tree6`).
pub const KEY: [u8; 32] = [0x5A; 32];
pub const SIGN_SEED: u8 = 7;

fn test_sign_seed() -> u8 {
    std::env::var("RF_TEST_SIGN_SEED").ok().and_then(|v| v.parse().ok()).unwrap_or(SIGN_SEED)
}

fn peak_rss_mib() -> f64 {
    let s = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    s.lines()
        .find(|l| l.starts_with("VmHWM:"))
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|v| v.parse::<f64>().ok())
        .map_or(0.0, |kb| kb / 1024.0)
}

fn data(seed: u64, n: usize) -> Vec<u8> {
    let mut rng = SplitMix(seed ^ n as u64);
    (0..4 * n).flat_map(|_| rng.next_u64().to_le_bytes()).collect()
}

fn write(out: &Path, p: &Proved, signed: &Signed, parts: &str, seed: u64, vk: &[u8; 32], secs: f64) {
    std::fs::create_dir_all(out).expect("OUT dir");
    let file = to_file(signed);
    std::fs::write(out.join("full6.signed"), &file).expect("write proof");
    let meta = format!(
        "seed {seed}\nparts {parts}\nkey {}\nvk {}\nc {}\nh {}\n",
        hex(&KEY),
        hex(vk),
        hex(&p.c),
        hex(&p.h)
    );
    std::fs::write(out.join("meta.txt"), &meta).expect("write meta");
    let tline: Vec<String> = p.times.iter().map(|(n, s)| format!("{n} {s:.3}")).collect();
    println!(
        "full6 {} tier {} threads {} parts {parts}: |pi| {} trace {} claims {} file keccak {} | {} | total {secs:.3} s | peak {:.0} MiB",
        out.display(),
        crate::VARIANT,
        parallel::num_threads(),
        p.pi.len(),
        p.trace.len(),
        p.claims,
        hex(&keccak256(&file)),
        tline.join(", "),
        peak_rss_mib()
    );
}

pub fn run(args: &[String]) -> i32 {
    let out = std::path::PathBuf::from(args.get(2).expect("OUT dir"));
    let seed: u64 = args.get(3).map_or(1, |v| v.parse().expect("SEED"));
    let parts_arg = args.get(4).map_or("all", String::as_str).to_string();
    let has = |p: &str| parts_arg == "all" || parts_arg.split(',').any(|x| x == p);
    assert!(has("tree"), "the tree batch is every proof's");
    let flags = args.get(5).map_or("", String::as_str);
    let flag = |f: &str| flags.split(',').any(|x| x == f);
    let opts = Opts {
        sponge: has("sponge"),
        typed: has("typed"),
        mb: !cfg!(any(feature = "every", feature = "p17")) && has("mb"),
        check: flag("check"),
        fin: None,
    };
    let parts = if parts_arg == "all" {
        if cfg!(any(feature = "every", feature = "p17")) { "tree,sponge,typed".to_string() } else { "tree,sponge,typed,mb".to_string() }
    } else {
        parts_arg.clone()
    };
    parallel::init();
    crate::oracle::install(Box::new(crate::oracle::Local::keyed(&[std::env::var("RF_TEST_KEY").ok().and_then(|v| v.parse().ok()).unwrap_or(KEY[0]);32])));
    // `mem-reuse`: as the stream before `ready` (mem.rs; `thp-heap`: before `preload`)
    eprintln!("prefault: {:.3} s", crate::mem::prefault(crate::mem::STEP_BYTES + crate::mem::PRELOAD_BYTES));
    crate::mem::early_release();
    // R8: as the stream before `ready` (untimed there; here outside the steps' totals)
    if opts.typed {
        crate::prove6::preload();
    }
    let n = 1usize << fs6::params::SHAPE.log_blocks;
    let (vk, _) = toy_sign(test_sign_seed(), &[0; 32]);

    // Step 1 (leaf mode).
    let t = Instant::now();
    // Dev (R7): `LVM6_LEAF_FROM=DIR` takes step 1 from `DIR/full6.signed` (+ `meta.txt`'s `c`) instead of proving it.
    let (s1, c1, acc1) = if let Some(d) = std::env::var_os("LVM6_LEAF_FROM").filter(|_| flag("node")) {
        let d = std::path::PathBuf::from(d);
        let s1 = crate::format::from_file(&std::fs::read(d.join("full6.signed")).expect("leaf file")).expect("leaf parse");
        let meta = std::fs::read_to_string(d.join("meta.txt")).expect("leaf meta");
        let ch = meta.lines().find_map(|l| l.strip_prefix("c ")).expect("meta c");
        let c1: [u8; 32] = std::array::from_fn(|i| u8::from_str_radix(&ch[2 * i..2 * i + 2], 16).unwrap());
        eprintln!("full6: step 1 from {}", d.display());
        let acc = opts.typed.then(|| crate::prove6::child_acc_out(&s1));
        (s1, c1, acc)
    } else {
        let xs = data(seed, n);
        let p1 = prove6(n as u64, &xs, &vk, None, &opts);
        let (vk1, sig) = toy_sign(test_sign_seed(), &trace_digest(&p1.trace));
        assert_eq!(vk, vk1);
        let s1 = Signed { pi: p1.pi.clone(), tr: p1.trace.clone(), sig };
        let dir1 = if flag("node") { out.join("leaf") } else { out.clone() };
        write(&dir1, &p1, &s1, &parts, seed, &vk, t.elapsed().as_secs_f64());
        if !flag("node") {
            return 0;
        }
        (s1, p1.c, p1.acc_out.clone())
    };

    // Step 2 (node mode) over step 1: σ_leaf signs `traceDigest []` (toy key; a real stream uses a fresh one-time key).
    let t = Instant::now();
    let (_, sigma_leaf) = toy_sign(test_sign_seed(), &trace_digest(&Vec::new()));
    let acc_out = acc1.unwrap_or_else(|| r3typed::Acc::leaf(r3typed::circuit()));
    if opts.typed {
        assert_eq!(crate::prove6::child_acc_out(&s1), acc_out, "accOut recomputed from the signed file");
    }
    let sigma_leaf = crate::prove6::SigmaLeaf::ready(sigma_leaf);
    let child = Child { c_prev: c1, signed: &s1, sigma_leaf: &sigma_leaf, acc_out };
    let xs2 = data(seed + 1, n);
    // H6 (`pureb` flag): step 2 as the stream's shape-B final step: the leaf proof of `xs2` (toy-signed), then the
    // pure-node proof over (step 1, that leaf proof), written to `OUT/node` (and the leaf proof to `OUT/leaf2`)
    if flag("pureb") {
        crate::mem::keep_heap();
        let pl = prove6(n as u64, &xs2, &vk, None, &opts);
        let (_, sigl) = toy_sign(test_sign_seed(), &trace_digest(&pl.trace));
        let sl = Signed { pi: pl.pi.clone(), tr: pl.trace.clone(), sig: sigl };
        write(&out.join("leaf2"), &pl, &sl, &parts, seed + 1, &vk, t.elapsed().as_secs_f64());
        let t = Instant::now();
        let acc_b = pl.acc_out.clone().expect("accOut");
        assert_eq!(crate::prove6::child_acc_out(&sl), acc_b, "the leaf proof's accOut from its signed file");
        #[cfg(feature = "every")]
        let p2: crate::prove6::Proved = unreachable!("shape B disabled in every build");
        #[cfg(not(feature = "every"))]
        let p2 = {
            crate::prove_b::prezero();
            crate::prove_b::prove_b(n as u64, &pl.h, &vk, &child, &sl, &pl.c, &acc_b, &sigma_leaf)
        };
        let (_, sig2) = toy_sign(test_sign_seed(), &trace_digest(&p2.trace));
        let s2 = Signed { pi: p2.pi.clone(), tr: p2.trace.clone(), sig: sig2 };
        write(&out.join("node"), &p2, &s2, &parts, seed + 1, &vk, t.elapsed().as_secs_f64());
        return 0;
    }
    // P17F (`final` flag): step 2 at the final step's shape (`fs6::params::final_shape`)
    let opts2 = Opts { fin: if flag("final") { fs6::params::final_shape() } else { None }, ..opts };
    let p2 = prove6(n as u64, &xs2, &vk, Some(&child), &opts2);
    let (_, sig2) = toy_sign(test_sign_seed(), &trace_digest(&p2.trace));
    let s2 = Signed { pi: p2.pi.clone(), tr: p2.trace.clone(), sig: sig2 };
    write(&out.join("node"), &p2, &s2, &parts, seed + 1, &vk, t.elapsed().as_secs_f64());
    0
}

fn format_jsonl_step(
    cmd: &str,
    step_name: &str,
    seed: u64,
    out_dir: &Path,
    p: &Proved,
    file_bytes: &[u8],
    prove_s: f64,
    total_s: f64,
    faults_delta: u64,
) -> String {
    use std::fmt::Write as _;
    let mut stages = String::new();
    for (idx, (k, s)) in p.times.iter().enumerate() {
        if idx > 0 {
            stages.push_str(", ");
        }
        let _ = write!(stages, "\"{k}\": {:.3}", s * 1000.0);
    }
    format!(
        "{{\"cmd\":\"{cmd}\",\"step\":\"{step_name}\",\"seed\":{seed},\"tier\":\"{}\",\"threads\":{},\"pi_bytes\":{},\"file_bytes\":{},\"q_count\":{},\"claims\":{},\"prove_ms\":{:.3},\"total_ms\":{:.3},\"minor_faults\":{faults_delta},\"peak_rss_mib\":{:.2},\"file_keccak\":\"{}\",\"path\":\"{}\",\"stages_ms\":{{{stages}}}}}\n",
        crate::VARIANT,
        parallel::num_threads(),
        p.pi.len(),
        file_bytes.len(),
        p.trace.len(),
        p.claims,
        prove_s * 1000.0,
        total_s * 1000.0,
        peak_rss_mib(),
        hex(&keccak256(file_bytes)),
        out_dir.join("full6.signed").display()
    )
}

/// Persistent-preload file-based P17 development benchmark (`lvm6-prover full6-batch SPEC_FILE OUT_JSONL`).
/// Pre-faults the step heap and preloads circuit `Q` ONCE, then executes whitespace-separated commands from
/// `SPEC_FILE` with zero Unix domain sockets, writing signed files + `meta.txt` identical to `full6`:
///   `pair_node  <SEED> <OUT_DIR>`   — leaf(SEED) + recursive node(SEED+1), byte-identical to `full6 OUT SEED all node`
///   `pair_pureb <SEED> <OUT_DIR>`   — leaf(SEED) + leaf2(SEED+1) + Shape-B node, byte-identical to `full6 OUT SEED all node,pureb`
///   `chain16    <SEED> <OUT_DIR>`   — full 16-step P17 recursive stream (`step01` leaf, `step02..15` node, `step16_leaf` + `step16` Shape B)
pub fn run_batch(args: &[String]) -> i32 {
    let spec_path = std::path::PathBuf::from(args.get(2).expect("SPEC_FILE"));
    let jsonl_path = std::path::PathBuf::from(args.get(3).expect("OUT_JSONL"));
    let spec_text = std::fs::read_to_string(&spec_path).expect("read SPEC_FILE");
    let opts = Opts {
        sponge: true,
        typed: true,
        mb: !cfg!(any(feature = "every", feature = "p17")),
        check: false,
        fin: None,
    };
    let parts = if cfg!(any(feature = "every", feature = "p17")) {
        "tree,sponge,typed"
    } else {
        "tree,sponge,typed,mb"
    };
    parallel::init();
    let key_byte = std::env::var("RF_TEST_KEY").ok().and_then(|v| v.parse().ok()).unwrap_or(KEY[0]);
    crate::oracle::install(Box::new(crate::oracle::Local::keyed(&[key_byte; 32])));
    let t_pre0 = Instant::now();
    let prefault_s = crate::mem::prefault(crate::mem::STEP_BYTES + crate::mem::PRELOAD_BYTES);
    crate::mem::keep_heap();
    crate::prove6::preload();
    let startup_s = t_pre0.elapsed().as_secs_f64();
    eprintln!("full6-batch preload ready in {startup_s:.3} s (prefault {prefault_s:.3} s)");

    let n = 1usize << fs6::params::SHAPE.log_blocks;
    let sign_seed = test_sign_seed();
    let (vk, _) = toy_sign(sign_seed, &[0; 32]);
    let (_, raw_sigma_leaf) = toy_sign(sign_seed, &trace_digest(&Vec::new()));
    let sigma_leaf = crate::prove6::SigmaLeaf::ready(raw_sigma_leaf);

    if let Some(parent) = jsonl_path.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    let mut out_jsonl = String::new();

    let emit_step = |cmd: &str,
                     step_name: &str,
                     seed: u64,
                     dir: &Path,
                     p: &Proved,
                     prove_s: f64,
                     t_all: Instant,
                     f0: u64,
                     out_jsonl: &mut String|
     -> Signed {
        let (_, sig) = toy_sign(sign_seed, &trace_digest(&p.trace));
        let signed = Signed { pi: p.pi.clone(), tr: p.trace.clone(), sig };
        std::fs::create_dir_all(dir).expect("create step dir");
        let file = to_file(&signed);
        let total_s = t_all.elapsed().as_secs_f64();
        let df = crate::mem::minor_faults().saturating_sub(f0);
        std::fs::write(dir.join("full6.signed"), &file).expect("write full6.signed");
        let meta = format!(
            "seed {seed}\nparts {parts}\nkey {}\nvk {}\nc {}\nh {}\n",
            hex(&[key_byte; 32]),
            hex(&vk),
            hex(&p.c),
            hex(&p.h)
        );
        std::fs::write(dir.join("meta.txt"), &meta).expect("write meta.txt");
        out_jsonl.push_str(&format_jsonl_step(cmd, step_name, seed, dir, p, &file, prove_s, total_s, df));
        signed
    };

    for raw_line in spec_text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let toks: Vec<&str> = line.split_whitespace().collect();
        let kind = toks[0];
        let seed: u64 = toks.get(1).expect("SEED").parse().expect("u64 SEED");
        let out_dir = std::path::PathBuf::from(toks.get(2).expect("OUT_DIR"));
        match kind {
            "pair_node" => {
                let xs1 = data(seed, n);
                let f0 = crate::mem::minor_faults();
                let t0 = Instant::now();
                let p1 = prove6(n as u64, &xs1, &vk, None, &opts);
                let ps1 = t0.elapsed().as_secs_f64();
                let s1 = emit_step("pair_node", "leaf", seed, &out_dir.join("leaf"), &p1, ps1, t0, f0, &mut out_jsonl);

                let acc1 = p1.acc_out.clone().expect("accOut");
                let child = Child { c_prev: p1.c, signed: &s1, sigma_leaf: &sigma_leaf, acc_out: acc1 };
                let xs2 = data(seed + 1, n);
                let f0 = crate::mem::minor_faults();
                let t0 = Instant::now();
                let p2 = prove6(n as u64, &xs2, &vk, Some(&child), &opts);
                let ps2 = t0.elapsed().as_secs_f64();
                let _ = emit_step("pair_node", "node", seed + 1, &out_dir.join("node"), &p2, ps2, t0, f0, &mut out_jsonl);
            }
            "pair_pureb" => {
                let xs1 = data(seed, n);
                let f0 = crate::mem::minor_faults();
                let t0 = Instant::now();
                let p1 = prove6(n as u64, &xs1, &vk, None, &opts);
                let ps1 = t0.elapsed().as_secs_f64();
                let s1 = emit_step("pair_pureb", "leaf", seed, &out_dir.join("leaf"), &p1, ps1, t0, f0, &mut out_jsonl);

                let xs2 = data(seed + 1, n);
                let f0 = crate::mem::minor_faults();
                let t0 = Instant::now();
                let pl = prove6(n as u64, &xs2, &vk, None, &opts);
                let psl = t0.elapsed().as_secs_f64();
                let sl = emit_step("pair_pureb", "leaf2", seed + 1, &out_dir.join("leaf2"), &pl, psl, t0, f0, &mut out_jsonl);

                let acc1 = p1.acc_out.clone().expect("accOut");
                let acc_b = pl.acc_out.clone().expect("accOut");
                let child = Child { c_prev: p1.c, signed: &s1, sigma_leaf: &sigma_leaf, acc_out: acc1 };
                #[cfg(not(feature = "every"))]
                {
                    // Prezero off the pure `prove_b` clock (matching `stream.rs` idle SIGN overlap), while recording both!
                    let t_all = Instant::now();
                    crate::prove_b::prezero();
                    let f0 = crate::mem::minor_faults();
                    let t_pb = Instant::now();
                    let p2 = crate::prove_b::prove_b(n as u64, &pl.h, &vk, &child, &sl, &pl.c, &acc_b, &sigma_leaf);
                    let ps2 = t_pb.elapsed().as_secs_f64();
                    let _ = emit_step("pair_pureb", "node", seed + 1, &out_dir.join("node"), &p2, ps2, t_all, f0, &mut out_jsonl);
                }
            }
            "chain16" => {
                // Step 1: leaf (`seed`, matching `full6 ... <seed> all node` step 1)
                let xs1 = data(seed, n);
                let f0 = crate::mem::minor_faults();
                let t0 = Instant::now();
                let p1 = prove6(n as u64, &xs1, &vk, None, &opts);
                let ps1 = t0.elapsed().as_secs_f64();
                let mut prev_s = emit_step("chain16", "step01", seed, &out_dir.join("step01"), &p1, ps1, t0, f0, &mut out_jsonl);
                let mut prev_c = p1.c;
                let mut prev_acc = p1.acc_out.clone().expect("accOut");

                // Steps 2..=15: 14 recursive P17S nodes (`seed + 1 ..= seed + 14`)
                for k in 2u64..=15 {
                    let s_k = seed + k - 1;
                    let xsk = data(s_k, n);
                    let child = Child { c_prev: prev_c, signed: &prev_s, sigma_leaf: &sigma_leaf, acc_out: prev_acc };
                    let f0 = crate::mem::minor_faults();
                    let t0 = Instant::now();
                    let pk = prove6(n as u64, &xsk, &vk, Some(&child), &opts);
                    let psk = t0.elapsed().as_secs_f64();
                    let name = format!("step{k:02}");
                    prev_s = emit_step("chain16", &name, s_k, &out_dir.join(&name), &pk, psk, t0, f0, &mut out_jsonl);
                    prev_c = pk.c;
                    prev_acc = pk.acc_out.clone().expect("accOut");
                }

                // Step 16: leaf16 (`seed + 15`) + Shape-B final proof (matches `chain.py` seeds 900..914!)
                let s16 = seed + 15;
                let xs16 = data(s16, n);
                let f0 = crate::mem::minor_faults();
                let t0 = Instant::now();
                let pl = prove6(n as u64, &xs16, &vk, None, &opts);
                let psl = t0.elapsed().as_secs_f64();
                let sl = emit_step("chain16", "step16_leaf", s16, &out_dir.join("step16_leaf"), &pl, psl, t0, f0, &mut out_jsonl);
                let acc_b = pl.acc_out.clone().expect("accOut");
                let child = Child { c_prev: prev_c, signed: &prev_s, sigma_leaf: &sigma_leaf, acc_out: prev_acc };
                #[cfg(not(feature = "every"))]
                {
                    let t_all = Instant::now();
                    crate::prove_b::prezero();
                    let f0 = crate::mem::minor_faults();
                    let t_pb = Instant::now();
                    let p16 = crate::prove_b::prove_b(n as u64, &pl.h, &vk, &child, &sl, &pl.c, &acc_b, &sigma_leaf);
                    let ps16 = t_pb.elapsed().as_secs_f64();
                    let _ = emit_step("chain16", "step16_final", s16, &out_dir.join("step16_final"), &p16, ps16, t_all, f0, &mut out_jsonl);
                }
            }
            other => panic!("full6-batch: unknown command {other}"),
        }
    }
    std::fs::write(&jsonl_path, out_jsonl).expect("write OUT_JSONL");
    0
}
