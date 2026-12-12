//! w44: the support audit behind shape B's 44-lane layout (`r3core::layout::b`), on a compact circuit `Q`
//! (`qbin`, e.g. the bytes of `qblob.s`; the deployed one has SHA-256 911d4f81…b017).
//!
//!   LVM6_AUDIT_QBIN=q.bin cargo test -p r3typed --features fs6/p17 --release --test w44_audit -- --nocapture
//!
//! A word of a committed region is *referenced* when a matrix entry, the witness order, a BITS, BOUT, CSUM or XSRC
//! line, or a mini-bus column names it. The test checks, for both copies: every referenced `com` and stream word has a
//! place (`com_pos`, `stream_pos`), no two referenced words share a cell, all cells lie below lane 44; the mini-bus
//! read columns lie in the whole pieces 8–14 and the seed value columns in the trace (below stream word `2^17`), which
//! is what the run-time guard `capInB` asks. Without `LVM6_AUDIT_QBIN` it does nothing.
use r3core::layout::b;

#[test]
fn w44_support_audit() {
    let Ok(p) = std::env::var("LVM6_AUDIT_QBIN") else { return };
    let (_id, l) = r3typed::qbin::decode(&std::fs::read(p).unwrap()).unwrap();
    let c = &l.c;
    let n_y: usize = c.regs.iter().map(|r| r.base + r.len()).max().unwrap();
    let mut refd = vec![false; n_y + 1];
    let mut mark = |y: usize| {
        if y < refd.len() {
            refd[y] = true;
        }
    };
    c.ents.iter().for_each(|e| mark(e.y as usize));
    c.outs.iter().for_each(|&(_, y)| mark(y as usize));
    for a in &l.bits {
        mark(a.y as usize);
        a.dst.iter().flatten().for_each(|&d| mark(d as usize));
    }
    for o in &l.bout {
        mark(o.y as usize);
        mark(o.d as usize);
    }
    for s in &l.csum {
        mark(s.bw as usize);
        s.c.iter().chain(s.bd.iter()).for_each(|&x| mark(x as usize));
    }
    l.xsrc.iter().for_each(|&(_, _, y)| mark(y as usize));
    // referenced words by their P17 stack index, then as `com` / stream offsets
    let stub = r3core::layout::P17_PLACE.stub_com;
    let rb = r3typed::circuit::REC_BASE;
    let mut com = vec![false; 1 << 20];
    let mut stream = vec![false; 1 << 18];
    for r in c.regs.iter().filter(|r| r.src.committed()) {
        for i in (0..r.len()).filter(|&i| refd[r.base + i]) {
            let s = r.stack_idx(i);
            if (stub..stub + (1 << 20)).contains(&s) {
                com[s - stub] = true;
            } else if (rb..rb + (1 << 18)).contains(&s) {
                stream[s - rb] = true;
            }
        }
    }
    let mb = l.minibus.as_ref().expect("the deployed Q has a MINIBUS section");
    let cols = mb.seeds.iter().flat_map(|s| s.4.iter().map(move |&x| (x, s.3)).chain([(s.5, s.3)]));
    let cols = cols.chain(mb.reads.iter().flat_map(|r| r.3.iter().map(move |&x| (x, r.1)).chain([(r.2, r.1), (r.4, r.1)])));
    for (col, tau) in cols {
        for w in col..col + (1 << tau) {
            if (stub..stub + (1 << 20)).contains(&w) {
                com[w - stub] = true;
            } else if (rb..rb + (1 << 18)).contains(&w) {
                stream[w - rb] = true;
            }
        }
    }
    let mut cells = std::collections::HashMap::new();
    for cp in 0..2 {
        for y in (0..com.len()).filter(|&y| com[y]) {
            let d = b::com_pos(cp, y).unwrap_or_else(|| panic!("copy {cp}: referenced com word {y} has no place"));
            assert!(d < fs6::params::PB_L0_WORDS << 17);
            assert!(cells.insert(d, (cp, "com", y)).is_none(), "copy {cp}: com word {y} shares cell {d}");
        }
        for w in (0..stream.len()).filter(|&w| stream[w]) {
            let d = b::stream_pos(cp, w).unwrap_or_else(|| panic!("copy {cp}: referenced stream word {w} has no place"));
            assert!(d < fs6::params::PB_L0_WORDS << 17);
            assert!(cells.insert(d, (cp, "stream", w)).is_none(), "copy {cp}: stream word {w} shares cell {d}");
        }
    }
    for r in &mb.reads {
        for col in [r.2, r.3[0]] {
            let off = col - stub;
            assert!((8 << 16..15 << 16).contains(&off) && off + (1 << r.1) <= 15 << 16, "read column {col} in pieces 8–14");
        }
    }
    for s in &mb.seeds {
        for &col in &s.4 {
            if (rb..rb + (1 << 18)).contains(&col) {
                assert!(col - rb + (1 << s.3) <= 1 << 17, "seed column {col} in the trace");
            }
        }
    }
    let per: Vec<usize> = (0..16).map(|k| (0..64).filter(|&j| com[(k << 16) + (j << 10)..(k << 16) + ((j + 1) << 10)].iter().any(|&u| u)).count()).collect();
    println!("w44 audit: {} referenced cells placed, injective, below lane {}; used 1024-blocks per piece {per:?}", cells.len(), fs6::params::PB_L0_WORDS);
}
