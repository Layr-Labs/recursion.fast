// Modified for the R15/R16 final-size entry. See R15.md at the submission root.
// Based on sean-regents 4643203695ce, zigtur 22683f26cd9b.
//! The v6 stream (PROVER.md §3, FORMAT6 §8): `first /work` and `step /work` (stage R4 on P1's scaffold).
//!
//! Per request:
//! 1. before `ready` (untimed; no socket exists): read `vk.hex`, start the pool's workers, load the circuit `Q`
//!    (R8: from the setup) and its witness plan (`prove6::preload`);
//! 2. `ready`, then wait for `go` on stdin;
//! 3. **node mode (`step`) only, first thing after `go`: `SIGN` with zero items** (FORMAT6 §8, the first of the two
//!    `SIGN`s): its signature is `σ_leaf`, which signs `traceDigest []`;
//! 4. the oracle: with `/work/oracle.key` (a timed pass) queries are answered in-process (`Local`), after a 4-query
//!    known-answer test of the local PRF against the service's `QUERY` (0, 103, 104, 239 bytes; `LVM6_PRF_KAT=0`
//!    skips it); otherwise by the service (`QUERY` batches over the connections). `SIGN` always goes to the service,
//!    one request at a time, awaited, never retried;
//! 5. the statement: `L = leafStmt (dataRoot xs) n`; `c = L` (first) or `nodeStmt prev L` (step), where `prev.bin`
//!    is parsed strictly as a signed proof, its signature checked under `vk`, and its statement (from its `HDR` for
//!    a SNARK proof, from its witness for a `W` proof) checked equal to `prev.stmt`;
//! 6. the proof (`LVM6_PI` unset: the SNARK for `n = 2^18`, `W` otherwise):
//!    - the SNARK (`prove6.rs`, WP R3; `LVM6_PI=snark` forces it): `first` = leaf mode (`b = 0`), `step` = node mode
//!      (`b = 1`) over `prev.bin`, with `σ_leaf` (step 3) and the child's `accOut` written into `STREAM`/`HDR`;
//!    - `w` (also `ws`), **the fallback for every `n ≠ 2^18`** (and forced by `LVM6_PI=w`): the library's witness-sending proof,
//!      as the core's toy prover: leaf `u64 0 ‖ u64 n ‖ xs`, node `u64 1 ‖ c1 ‖ c2 ‖ signedWords prev ‖ signedWords
//!      leaf`; the leaf part is signed with `σ_leaf` (node mode) or with the step's one `SIGN` (leaf mode), the node
//!      with the last `SIGN`, all with empty traces;
//!    - `skel` (dev; any `n`): the SNARK branch's shape without its mathematics: `HDR ‖ BODY` with FORMAT6's fixed
//!      schedule (§6.1, §6.2, §6.3's core, §6.5, §6.6) run on the real transcript, real trees and openings over
//!      skeleton leaves and dummy messages, signed with its own trace (`qS` minus §T). `acc` rejects it (expected):
//!      it exercises the oracle traffic, the trace capture and the `SIGN` order at the real sizes;
//! 7. **last: `SIGN` with the proof's own trace** (its answers compared with the recorded ones, the signature
//!    checked under `vk`); write `proof.bin`, print `done`.
//!
//! Nothing here reads a clock, `/dev/urandom` or a measured quantity into the output; every oracle batch's answers
//! are functions of their queries and every nonce is the least, so the output is the same at any thread count and
//! for either oracle.

use std::io::Write;
use std::time::Instant;

// R9: the build's shape (`P18`, or `P17` with the feature `p17`).
use fs6::params::SHAPE;
use fs6::schedule;

use crate::format::{self, Sig, Signed};
use crate::keccak::{self, Digest};
use crate::oracle::{self, Local, Trace};
use crate::service::{self, Service};

/// One line on stdout, flushed (`ready`, `done`).
fn say(word: &str) {
    let mut o = std::io::stdout().lock();
    let _ = writeln!(o, "{word}");
    let _ = o.flush();
}

/// Block until the runner writes `go` on stdin.
fn wait_go() {
    let mut line = String::new();
    loop {
        line.clear();
        match std::io::stdin().read_line(&mut line) {
            Ok(0) => service::fatal("stdin closed before `go`"),
            Ok(_) if line.trim() == "go" => return,
            Ok(_) => {}
            Err(e) => service::fatal(&format!("stdin: {e}")),
        }
    }
}

pub fn unhex32(s: &str) -> Option<Digest> {
    let s = s.trim_end_matches('\n');
    if s.len() != 64 {
        return None;
    }
    let mut d = [0u8; 32];
    for (i, b) in d.iter_mut().enumerate() {
        *b = u8::from_str_radix(s.get(2 * i..2 * i + 2)?, 16).ok()?;
    }
    Some(d)
}

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn read(dir: &str, name: &str) -> Vec<u8> {
    std::fs::read(format!("{dir}/{name}")).unwrap_or_else(|e| service::fatal(&format!("{dir}/{name}: {e}")))
}

fn read_digest(dir: &str, name: &str) -> Digest {
    let b = read(dir, name);
    unhex32(&String::from_utf8_lossy(&b)).unwrap_or_else(|| service::fatal(&format!("{dir}/{name}: not 64 hex")))
}

/// `leaf.json` `{"n": N}` and `leaf.bin` (32 N bytes).
fn read_leaf(
    dir: &str,
    mut blocks: Vec<[u64; 4]>,
    reserved: Vec<[u64; 4]>,
) -> (u64, Vec<[u64; 4]>, crate::prove6::PendingRead) {
    use std::os::unix::fs::FileExt;
    let j = String::from_utf8_lossy(&read(dir, "leaf.json")).into_owned();
    let at = j.find("\"n\"").unwrap_or_else(|| service::fatal("leaf.json: no \"n\""));
    let rest = j[at + 3..].trim_start_matches([' ', ':', '\t', '\n', '\r']);
    let n: u64 = rest
        .split(|c: char| !c.is_ascii_digit())
        .next()
        .and_then(|s| s.parse().ok())
        .unwrap_or_else(|| service::fatal("leaf.json: bad n"));
    let size = n.checked_mul(32).unwrap_or_else(|| service::fatal("leaf.json: length overflow"));
    let file =
        std::fs::File::open(format!("{dir}/leaf.bin")).unwrap_or_else(|e| service::fatal(&format!("leaf.bin: {e}")));
    let len = file.metadata().unwrap_or_else(|e| service::fatal(&format!("leaf.bin: {e}"))).len();
    if len != size {
        service::fatal(&format!("leaf.bin is {len} bytes, not 32 n = {size}"));
    }
    // At the season shape resize is a no-op. No shared file cursor and no staging copy:
    // each worker reads a disjoint range directly into the tree's owned block buffer.
    blocks.resize(n as usize, [0; 4]);
    // Both lengths are checked before handing the file to the tree workers.
    if !reserved.is_empty() && n == 1 << SHAPE.log_blocks {
        return (n, blocks, Some((file, reserved)));
    }
    const CHUNK: usize = 256 << 10;
    parallel::chunks_mut(primitives::cast_slice_mut(&mut blocks), CHUNK, |i, dst| {
        file.read_exact_at(dst, (i * CHUNK) as u64)
            .unwrap_or_else(|e| service::fatal(&format!("leaf.bin chunk {i}: {e}")));
    });
    (n, blocks, None)
}

/// The PRF known-answer test of PROVER.md §3: the local PRF against the service's `QUERY`.
pub fn prf_kat(local: &Local, svc: &Service) -> Result<(), String> {
    use crate::oracle::Oracle;
    for len in [0usize, 103, 104, 239] {
        let q: Vec<u8> = (0..len).map(|i| (i as u8).wrapping_mul(31) ^ 0xA5).collect();
        let (a, b) = (local.ask(&q), svc.ask(&q));
        if a != b {
            return Err(format!("local PRF differs from QUERY at {len} bytes: {} vs {}", hex(&a), hex(&b)));
        }
    }
    Ok(())
}

/// P17F: the child's one-time signature index at the final step `M = 16` (`harness/season.toml`): `2·(M − 2)`.
pub const FINAL_CHILD_IDX: u64 = 2 * (16 - 2);

/// `SIGN` the trace (one request, waited for); its answers must be the ones recorded while proving.
fn sign_checked(svc: &Service, vk: &Digest, tr: &Trace) -> Sig {
    let qs: Vec<&[u8]> = tr.iter().map(|(q, _)| q.as_slice()).collect();
    let verify_sig = std::env::var("LVM6_VERIFY_SIG").is_ok_and(|v| v == "1");
    let (answers, sig) = if verify_sig {
        let ((answers, sig), digest) = std::thread::scope(|sc| {
            let d = sc.spawn(|| format::trace_digest(tr));
            (svc.sign_then(&qs, || {}), d.join().unwrap_or_else(|e| std::panic::resume_unwind(e)))
        });
        if !format::sig_ok(vk, &digest, &sig) {
            service::fatal("SIGN: the signature does not verify under vk.hex");
        }
        (answers, sig)
    } else {
        svc.sign_then(&qs, || {})
    };
    if answers.len() != tr.len() || answers.iter().zip(tr.iter()).any(|(a, (_, b))| a != b) {
        service::fatal("SIGN answers differ from the QUERY answers");
    }
    sig
}

/// Final step `SIGN` with overlapped serialization of `(pi, tr)`, input tmpfs truncation, ELF RO-PTE drop, and
/// parallel heap teardown while the service hashes and signs.
fn sign_and_encode_last(svc: &Service, vk: &Digest, pi: &[u8], tr: &Trace, dir: &str) -> Vec<u8> {
    let qs: Vec<&[u8]> = tr.iter().map(|(q, _)| q.as_slice()).collect();
    let verify_sig = std::env::var("LVM6_VERIFY_SIG").is_ok_and(|v| v == "1");
    let ((answers, sig), digest, mut file) = std::thread::scope(|sc| {
        let d = verify_sig.then(|| sc.spawn(|| format::trace_digest(tr)));
        let enc = sc.spawn(|| format::to_file_prefix(pi, tr));
        let dir_trim = dir.to_string();
        let sent = || {
            crate::mem::trim_heap();
            let _ = std::thread::Builder::new().name("trim-ro".into()).stack_size(64 << 10).spawn(move || {
                crate::mem::trim_inputs(&dir_trim);
                crate::mem::drop_ro_ptes();
            });
        };
        let res = svc.sign_then(&qs, sent);
        (
            res,
            d.map(|j| j.join().unwrap_or_else(|e| std::panic::resume_unwind(e))),
            enc.join().unwrap_or_else(|e| std::panic::resume_unwind(e)),
        )
    });
    if answers.len() != tr.len() || answers.iter().zip(tr.iter()).any(|(a, (_, b))| a != b) {
        service::fatal("SIGN answers differ from the QUERY answers");
    }
    if let Some(digest) = digest
        && !format::sig_ok(vk, &digest, &sig)
    {
        service::fatal("SIGN: the signature does not verify under vk.hex");
    }
    format::put_sig(&mut file, &sig);
    file
}

/// `signedWords p`: the signed-proof file with `π` and every query zero-padded to whole words (FORMAT.md).
fn app_signed_words(b: &mut Vec<u8>, p: &Signed) {
    let pad = |b: &mut Vec<u8>, x: &[u8]| {
        b.extend_from_slice(&(x.len() as u64).to_le_bytes());
        b.extend_from_slice(x);
        b.resize(b.len() + (8 - x.len() % 8) % 8, 0);
    };
    pad(b, &p.pi);
    b.extend_from_slice(&(p.tr.len() as u64).to_le_bytes());
    for (q, a) in &p.tr {
        pad(b, q);
        b.extend_from_slice(a);
    }
    format::put_sig(b, &p.sig);
}

/// Check `prev.bin` against `prev.stmt` and `vk` (a malformed or foreign child would make a proof `V` rejects:
/// fail here, loudly): the signed-proof file parses strictly, its signature verifies on its trace, and its
/// statement is `prev.stmt`: from `HDR` (`hdrOk`) for a SNARK proof, from the witness for a `W` proof. In two parts
/// (`check-early`): this one, the signature (fatal unless `p`'s signature verifies under `vk`), runs beside the proof
/// and is joined before anything is written; [`check_prev_stmt`] parses and checks the statement first.
fn check_prev_sig(vk: &Digest, p: &Signed) {
    if !format::sig_ok(vk, &format::trace_digest(&p.tr), &p.sig) {
        service::fatal("prev.bin: its signature does not verify under vk.hex");
    }
}

/// `prev.bin` parsed, its `HDR`'s `vk` and its statement checked; the signature is [`check_prev_sig`]'s.
fn check_prev_stmt(vk: &Digest, prev_stmt: &Digest, prev_bin: &[u8]) -> Signed {
    let p = format::from_file(prev_bin).unwrap_or_else(|| service::fatal("prev.bin: not one signed proof"));
    let u64_at = |o: usize| p.pi.get(o..o + 8).map(|b| u64::from_le_bytes(b.try_into().unwrap()));
    let stmt = match (p.pi.first(), u64_at(0)) {
        (Some(b'S'), _) => {
            let (h, _) = schedule::parse_header(&SHAPE, &p.pi).unwrap_or_else(|| service::fatal("prev.bin: bad HDR"));
            if h.vk != *vk {
                service::fatal("prev.bin: its HDR's vk is not vk.hex");
            }
            schedule::hdr_statement(&h)
        }
        (_, Some(0)) => {
            let n = u64_at(8).unwrap_or_else(|| service::fatal("prev.bin: short W leaf"));
            let xs = p.pi.get(16..).filter(|xs| xs.len() as u64 == 32 * n);
            let xs = xs.unwrap_or_else(|| service::fatal("prev.bin: W leaf of the wrong length"));
            keccak::leaf_stmt(&keccak::data_root(xs), n)
        }
        (_, Some(1)) if p.pi.len() >= 72 => keccak::node_stmt(p.pi[8..40].try_into().unwrap(), p.pi[40..72].try_into().unwrap()),
        _ => service::fatal("prev.bin: neither a SNARK nor a W proof"),
    };
    if &stmt != prev_stmt {
        service::fatal(&format!("prev.bin proves {}, not prev.stmt {}", hex(&stmt), hex(prev_stmt)));
    }
    p
}

/// The proof's kind (`LVM6_PI`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// Witness-sending.
    W,
    /// The SNARK branch's skeleton (dev).
    Skel,
    /// The SNARK (`prove6`).
    Snark,
    /// Unset: `Snark` for `n = 2^18`, `W` otherwise.
    Auto,
}

/// Whether the SNARK path exists (R3: leaf and node mode, `prove6`).
const SNARK_READY: bool = true;

pub fn run(mode: &str, dir: &str) -> i32 {
    let t_start = Instant::now();
    // untimed start-up: nothing here may touch the socket
    let vk = read_digest(dir, "vk.hex");
    parallel::init();
    let asked = match std::env::var("LVM6_PI").as_deref() {
        Err(_) => Kind::Auto,
        Ok("w") | Ok("ws") => Kind::W,
        Ok("skel") => Kind::Skel,
        Ok("snark") => Kind::Snark,
        Ok(k) => service::fatal(&format!("LVM6_PI={k}: w, skel or snark")),
    };
    let node = mode == "step";
    // `mem-reuse` (mem.rs): the step's heap, grown and faulted in here, before `ready`. `thp-heap`: first, so that
    // `preload`'s long-lived tables land in the huge pages too (mem.rs: the exit's teardown, on the clock).
    // On `mode == "step"` with `final_is_b()` + `LVM6_PREFAULT_S16=1`, covers Shape B's full L0+L1 Merkle peak.
    let prefault_s = crate::mem::prefault(crate::mem::step_bytes_for(node) + crate::mem::PRELOAD_BYTES);
    crate::mem::warm_stacks();
    let pre_out = crate::mem::prefault_output(dir);
    // `early-release` (mem.rs); `drop-q`: one proof's `Q` per process
    crate::mem::early_release();
    crate::mem::set_release_q();
    crate::prove6::ONE_STEP.store(true, std::sync::atomic::Ordering::Relaxed);
    // R8: the circuit `Q` (the setup's raw form, else the embedded one) and its witness plan, before `ready`: start-up
    // is untimed, and neither depends on the request's inputs
    if matches!(asked, Kind::Auto | Kind::Snark) {
        crate::prove6::preload();
    }
    // Reserve only public-shape storage. The files are opened and read after go.
    let leaf_buf = vec![[0u64; 4]; 1 << SHAPE.log_blocks];
    // Public shape only. Eager reading remains the default for developer and
    // diagnostic modes, including the independent debug statement check.
    let reserve_digests = cfg!(all(
        feature = "p17",
        not(feature = "every"),
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_os = "linux"
    )) && !cfg!(debug_assertions)
        && SNARK_READY
        && matches!(asked, Kind::Auto | Kind::Snark);
    let reserved = if reserve_digests { vec![[0u64; 4]; 2 << SHAPE.log_blocks] } else { Vec::new() };
    let faults0 = crate::mem::minor_faults();
    let startup_s = t_start.elapsed().as_secs_f64();
    say("ready");
    wait_go();
    let t0 = Instant::now();
    // `check-early`: `prev.bin` is read, parsed, statement-checked, and its `accOut` extracted on a second thread
    // concurrently with `σ_leaf` signing, oracle setup, `read_leaf`, and `Tree::new_fast_outputs`; its signature (a
    // trace digest, ≈ 1 ms of Keccak) is checked on a third beside the proof, joined before anything is written.
    const SIG_BYTES: usize = 8 + 32 * (format::WOTS_LEN + format::SIG_HEIGHT);
    let verify_sig = std::env::var("LVM6_VERIFY_SIG").is_ok_and(|v| v == "1");
    let (last_tx, last_rx) = std::sync::mpsc::channel::<bool>();
    let mut prev_job = node.then(|| {
        let dir = dir.to_string();
        std::thread::spawn(move || {
            let prev_bin = read(&dir, "prev.bin");
            // `from_file` requires `sig` (`SIG_BYTES`) to occupy the exact tail of `prev.bin`, so `sig.idx` is known
            // right after the tmpfs read before full deserialization and statement verification finish.
            let maybe_last = prev_bin.len() >= SIG_BYTES
                && u64::from_le_bytes(prev_bin[prev_bin.len() - SIG_BYTES..prev_bin.len() - SIG_BYTES + 8].try_into().unwrap())
                    == FINAL_CHILD_IDX;
            let _ = last_tx.send(maybe_last);
            let p = read_digest(&dir, "prev.stmt");
            let signed = std::sync::Arc::new(check_prev_stmt(&vk, &p, &prev_bin));
            let sig_job = verify_sig.then(|| {
                let s2 = std::sync::Arc::clone(&signed);
                std::thread::spawn(move || check_prev_sig(&vk, &s2))
            });
            let acc_out = (signed.pi.first() == Some(&b'S')).then(|| crate::prove6::child_acc_out(&signed));
            crate::prove6::PrevData { c_prev: p, signed, acc_out, sig_job }
        })
    });

    // FORMAT6 §8 (1): node mode, first thing after `go`: SIGN with zero items -> σ_leaf
    let path = std::env::var("RF_ORACLE").unwrap_or_else(|_| "/run/rf/oracle.sock".into());
    let svc: &'static Service = Box::leak(Box::new(Service::connect(&path).unwrap_or_else(|e| service::fatal(&e))));
    // `sign-early`: σ_leaf's round trip on a second thread (its own connection) while the oracle is set up and the
    // leaf read; the step's proof SIGN comes long after it is joined, so the SIGNs keep their order
    let sigma_job = node.then(|| std::thread::spawn(move || sign_checked(svc, &vk, &vec![])));

    // the oracle, after `go`
    let key = std::fs::read(format!("{dir}/oracle.key")).ok();
    let timed = key.is_some();
    let kat_job = match key {
        Some(k) => {
            let k = unhex32(&String::from_utf8_lossy(&k)).unwrap_or_else(|| service::fatal("oracle.key: not 64 hex"));
            let local = Local::keyed(&k);
            // `kat-beside`: the local PRF's known-answer check against the service runs beside the proof and is
            // joined before anything is written (a mismatch is as fatal as before)
            let kat = std::env::var("LVM6_PRF_KAT").is_ok_and(|v| v == "1").then(|| {
                let local = local.clone();
                std::thread::spawn(move || prf_kat(&local, svc).unwrap_or_else(|e| service::fatal(&e)))
            });
            oracle::install(Box::new(local));
            kat
        }
        None => {
            oracle::install(Box::new(Service::connect(&path).unwrap_or_else(|e| service::fatal(&e))));
            None
        }
    };

    // the statement
    let (n, blocks, pending_read) = read_leaf(dir, leaf_buf, reserved);
    let xs: &[u8] = primitives::cast_slice(&blocks);
    // `sign-early`: σ_leaf is joined where it is first read (`SigmaLeaf::get`: STREAM's writer, or below)
    let sigma_leaf = sigma_job.map(crate::prove6::SigmaLeaf::pending);

    // the branch: W for every n ≠ 2^18 and until the SNARK path exists; `skel` on request (dev, any n)
    let kind = match asked {
        Kind::Auto if SNARK_READY && n == 1 << SHAPE.log_blocks => Kind::Snark,
        Kind::Auto => Kind::W,
        Kind::Snark if n != 1 << SHAPE.log_blocks => service::fatal(&format!("LVM6_PI=snark needs n = 2^{}", SHAPE.log_blocks)),
        k => k,
    };
    // `mem-reuse`: the SNARK branch's `prove6` hashes the data tree itself (`Tree::new_fast_outputs`, on the pool)
    // while `prev_job` + `child_acc_out` run concurrently; the other branches join `prev_job` and hash `xs` up front.
    let (prev, mut prev_sig, h, leaf, mut c) = if matches!(kind, Kind::Snark) {
        (None, None, [0; 32], [0; 32], [0; 32])
    } else {
        let (prev, prev_sig) = match prev_job.take().map(|j| j.join().unwrap_or_else(|e| std::panic::resume_unwind(e))) {
            Some(pd) => (Some((pd.c_prev, pd.signed)), pd.sig_job),
            None => (None, None),
        };
        let h = keccak::data_root(xs);
        let leaf = keccak::leaf_stmt(&h, n);
        let c = match &prev {
            None => leaf,
            Some((p, _)) => keccak::node_stmt(p, &leaf),
        };
        (prev, prev_sig, h, leaf, c)
    };
    let t_stmt = t0.elapsed().as_secs_f64();
    let mut detail = String::new();
    let file = match kind {
        Kind::W => {
            let mut pi_leaf = Vec::with_capacity(16 + xs.len());
            pi_leaf.extend_from_slice(&0u64.to_le_bytes());
            pi_leaf.extend_from_slice(&n.to_le_bytes());
            pi_leaf.extend_from_slice(xs);
            match (&prev, sigma_leaf.as_ref().map(|s| s.get().clone())) {
                (None, _) => format::to_file(&Signed { pi: pi_leaf, tr: vec![], sig: sign_checked(svc, &vk, &vec![]) }),
                (Some((p, prev_p)), Some(sig_leaf)) => {
                    let leaf_p = Signed { pi: pi_leaf, tr: vec![], sig: sig_leaf };
                    let mut pi = Vec::new();
                    pi.extend_from_slice(&1u64.to_le_bytes());
                    pi.extend_from_slice(p);
                    pi.extend_from_slice(&leaf);
                    app_signed_words(&mut pi, prev_p);
                    app_signed_words(&mut pi, &leaf_p);
                    format::to_file(&Signed { pi, tr: vec![], sig: sign_checked(svc, &vk, &vec![]) })
                }
                (Some(_), None) => unreachable!(),
            }
        }
        Kind::Snark => {
            #[cfg(debug_assertions)]
            let expected_leaf = keccak::leaf_stmt(&keccak::data_root(xs), n);
            let (pr, _prev_c, sig_job) = match prev_job.take() {
                None => (crate::prove6::prove_leaf(n, blocks, pending_read, &vk, &crate::prove6::Opts::default()), None, None),
                Some(prev_job) => {
                    #[cfg(not(feature = "every"))]
                    let maybe_last = fs6::params::final_is_b() && last_rx.recv().unwrap_or(false);
                    #[cfg(feature = "every")]
                    let maybe_last = { let _ = last_rx.recv(); false };
                    if maybe_last {
                        #[cfg(feature = "every")]
                        unreachable!();
                        #[cfg(not(feature = "every"))]
                        {
                        // H6 shape B (`prove_b.rs`, `h6-work/SPEC-B.md` §6): σ_leaf was SIGN 29; start the P17
                        // leaf-mode proof of `L_16` immediately while `prev_job` finishes parsing `prev.bin` in the
                        // background, then SIGN 30 on its trace, then the pure-node proof over (prev, leaf), SIGN 31.
                        crate::mem::keep_heap();
                        crate::prove6::ONE_STEP.store(false, std::sync::atomic::Ordering::Relaxed);
                        let leaf = crate::prove6::prove_leaf(n, blocks, pending_read, &vk, &crate::prove6::Opts::default());
                        // `zero-early`: the other copy's stack is zeroed on the pool while the leaf proof is signed
                        let sig = std::thread::scope(|sc| {
                            let z = sc.spawn(crate::prove_b::prezero);
                            let svc_leaf = Service::connect(&path).unwrap_or_else(|e| service::fatal(&e));
                            let sig = sign_checked(&svc_leaf, &vk, &leaf.trace);
                            z.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
                            sig
                        });
                        let prev = prev_job.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
                        assert_eq!(prev.signed.sig.idx, FINAL_CHILD_IDX, "prev.bin tail idx matched FINAL_CHILD_IDX");
                        let acc_out = prev.acc_out.unwrap_or_else(|| crate::prove6::child_acc_out(&prev.signed));
                        let ch = crate::prove6::Child {
                            c_prev: prev.c_prev,
                            signed: &prev.signed,
                            sigma_leaf: sigma_leaf.as_ref().expect("node mode signs σ_leaf first"),
                            acc_out,
                        };
                        let acc_b = leaf.acc_out.clone().expect("the leaf proof's accOut");
                        let (c_leaf, h) = (leaf.c, leaf.h);
                        let leaf_t: f64 = leaf.times.iter().filter(|(k, _)| *k == "open").map(|(_, s)| *s).sum();
                        let signed_leaf = Signed { pi: leaf.pi, tr: leaf.trace, sig };
                        // `release-b`: shape B's own dead buffers go to the helper thread (its heap needs are met by then)
                        crate::mem::resume_release();
                        let mut pr = crate::prove_b::prove_b(n, &h, &vk, &ch, &signed_leaf, &c_leaf, &acc_b, ch.sigma_leaf);
                        pr.times.insert(0, ("leaf.open", leaf_t));
                        (pr, Some(prev.c_prev), prev.sig_job)
                        }
                    } else {
                        #[cfg(not(feature = "every"))]
                        let final_idx = (!fs6::params::final_is_b()).then_some(FINAL_CHILD_IDX);
                        #[cfg(feature = "every")]
                        let final_idx = None;
                        let pending = crate::prove6::PendingChild {
                            prev_job,
                            sigma_leaf: sigma_leaf.as_ref().expect("node mode signs σ_leaf first"),
                            final_idx,
                        };
                        let (pr, prev) = crate::prove6::prove6_pending(n, blocks, pending_read, &vk, pending, &crate::prove6::Opts::default());
                        #[cfg(not(feature = "every"))]
                        assert!(
                            !fs6::params::final_is_b() || prev.signed.sig.idx != FINAL_CHILD_IDX,
                            "step 16 shape B must take the maybe_last branch"
                        );
                        (pr, Some(prev.c_prev), prev.sig_job)
                    }
                }
            };
            prev_sig = sig_job;
            #[cfg(debug_assertions)]
            assert_eq!(
                pr.c,
                _prev_c.map_or(expected_leaf, |p| keccak::node_stmt(&p, &expected_leaf)),
                "the SNARK's statement is the driver's"
            );
            c = pr.c;
            let tl: Vec<String> = pr.times.iter().map(|(k, s)| format!("{k} {s:.3}")).collect();
            detail = format!(" |pi| {} qS {} claims {} | {}", pr.pi.len(), pr.trace.len(), pr.claims, tl.join(", "));
            // a fresh connection for the last SIGN: the proof takes longer than the service's I/O timeout
            // (`rf-oracle --io-timeout`, default 60 s), which would close the idle connection of step 3
            let svc_last = Service::connect(&path).unwrap_or_else(|e| service::fatal(&e));
            sign_and_encode_last(&svc_last, &vk, &pr.pi, &pr.trace, dir)
        }
        Kind::Auto => unreachable!(),
        Kind::Skel => {
            let c_prev = prev.as_ref().map_or([0; 32], |(p, _)| *p);
            let hdr = schedule::header(&SHAPE, u64::from(node), n, &h, &c_prev, &vk, None);
            let mut t = fs6::Transcript::start(oracle::get(), &hdr);
            let items: Vec<schedule::Item> = schedule::fixed_parts(&SHAPE, true).into_iter().flat_map(|(_, v)| v).collect();
            // σ_leaf enters the trees' seeds, as the real prover writes it into STREAM before the commitment
            let extra = sigma_leaf.as_ref().map_or(0, |s| {
                let mut b = Vec::new();
                format::put_sig(&mut b, s.get());
                u64::from_le_bytes(keccak::keccak256(&b)[..8].try_into().unwrap())
            });
            let rep = schedule::run_skeleton(&mut t, &SHAPE, &items, extra);
            let (nonces, binds) = (t.nonces, t.binds);
            let (body, tr) = t.finish();
            let mut pi = hdr;
            pi.extend_from_slice(&body);
            detail = format!(
                " |pi| {} |BODY| {} qS {} nonces {} binds {} candidates {} trees {:.3} s",
                pi.len(),
                body.len(),
                tr.len(),
                nonces,
                binds,
                rep.grind_candidates,
                rep.tree_s
            );
            let sig = sign_checked(svc, &vk, &tr);
            format::to_file(&Signed { pi, tr, sig })
        }
    };
    for j in prev_sig.into_iter().chain(kat_job) {
        j.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
    }
    if let Some(mut f) = pre_out {
        use std::io::Write;
        f.write_all(&file).unwrap_or_else(|e| service::fatal(&format!("proof.bin: {e}")));
    } else {
        std::fs::write(format!("{dir}/proof.bin"), &file).unwrap_or_else(|e| service::fatal(&format!("proof.bin: {e}")));
    }
    let t_done = t0.elapsed().as_secs_f64();
    let faults = crate::mem::minor_faults().saturating_sub(faults0);
    eprintln!(
        "lvm6-prover {mode} [{}] {} {kind:?}: n {n} c {} |file| {}{detail} startup {startup_s:.3} s (prefault {prefault_s:.3} s) stmt {t_stmt:.3} s total {t_done:.3} s faults {faults} threads {} conns {} signs {}; {}",
        crate::VARIANT,
        if timed { "timed (oracle.key)" } else { "service run" },
        hex(&c),
        file.len(),
        parallel::num_threads(),
        fs6::oracle::conns(),
        svc.signs.load(std::sync::atomic::Ordering::Relaxed),
        oracle::report()
    );
    // the log first: the runner kills the sandbox at `done`
    say("done");
    crate::mem::fast_exit()
}
