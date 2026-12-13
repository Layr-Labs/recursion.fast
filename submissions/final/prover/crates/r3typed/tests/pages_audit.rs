//! pages: the support audit behind shape B's 42-live-lane layout (C36) (`r3core::layout::b`), on a compact circuit `Q`
//! (`qbin`, e.g. the bytes of `qblob.s`; the deployed one has SHA-256 53ae30ce…6d94).
//!
//!   LVM6_AUDIT_QBIN=q.bin cargo test -p r3typed --features fs6/p17 --release --test pages_audit -- --nocapture
//!
//! A word of a committed region is *referenced* when a matrix entry, the witness order, a BITS, BOUT, CSUM or XSRC
//! line, or a mini-bus column names it. The test checks, for both copies: every referenced `com` and stream word has a
//! place (`com_pos`, `stream_pos`), no two referenced words share a cell, all cells lie below lane 41 (C41); the mini-bus
//! read columns are contiguous and aligned on the B stack and the seed value columns in the trace (below stream word `2^17`), which
//! is what the run-time guard `capInB` asks. Without `LVM6_AUDIT_QBIN` it does nothing.
use r3core::layout::b;

#[test]
fn pages_support_audit() {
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
    // dev: the referenced `com` and stream words as one byte each (`com` then stream), for the page packer
    if let Ok(out) = std::env::var("LVM6_AUDIT_DUMP") {
        let bytes: Vec<u8> = com.iter().chain(stream.iter()).map(|&r| u8::from(r)).collect();
        std::fs::write(out, bytes).unwrap();
    }
    assert!(!stream[69_632..1 << 17].iter().any(|&v| v));
    assert!(!stream[(1 << 17) + 1194..].iter().any(|&v| v));
    for cp in 0..2 {
        for x in 0..1194 {
            let sig = (39 << 17) + 32_768 + cp * 65_536 + x;
            assert_eq!(b::stream_pos(cp, (1 << 17) + x), Some(sig));
            assert_eq!(b::com_pos(cp, 7 * 65_536 + 32_768 + x), Some(sig));
        }
    }
    let mut cursor = 0;
    let mut pages = std::collections::HashSet::new();
    for (log, first, second) in b::RESULT_RUNS {
        assert!((b::PAGE_LOG..=16).contains(&log));
        let len = 1 << log;
        assert_eq!(cursor % len, 0);
        for dest in [first, second] {
            assert_eq!((dest << b::PAGE_LOG) % len, 0);
            assert!((dest << b::PAGE_LOG) + len <= 46 << 17);
            for page in dest..dest + (len >> b::PAGE_LOG) {
                // C41: the trace lanes take result pages only from the trace tail (stream word 69,632) on
                assert!(!matches!((page << b::PAGE_LOG) >> 17, 30 | 32) || (page << b::PAGE_LOG) % (1 << 17) >= b::TRACE_TAIL_PAGE << b::PAGE_LOG);
                assert!(pages.insert(page));
            }
        }
        cursor += len;
    }
    assert_eq!(cursor, 15 << 16);
    let mut cells = std::collections::HashMap::new();
    for cp in 0..2 {
        for y in (0..com.len()).filter(|&y| com[y]) {
            let d = b::com_pos(cp, y).unwrap_or_else(|| panic!("copy {cp}: referenced com word {y} has no place"));
            assert!(d < 41 << 17);
            assert!(cells.insert(d, (cp, "com", y)).is_none(), "copy {cp}: com word {y} shares cell {d}");
        }
        for w in (0..stream.len()).filter(|&w| stream[w]) {
            let d = b::stream_pos(cp, w).unwrap_or_else(|| panic!("copy {cp}: referenced stream word {w} has no place"));
            assert!(d < 41 << 17);
            assert!(cells.insert(d, (cp, "stream", w)).is_none(), "copy {cp}: stream word {w} shares cell {d}");
        }
    }
    for r in &mb.reads {
        for col in r.3.iter().copied().chain([r.2, r.4]) {
            if !(stub..stub + (1 << 20)).contains(&col) { continue; }
            let off = col - stub;
            // C36 (C29): a read column of up to 2^6 words lies contiguous and aligned on the B stack (16-word minimum)
            for cp in 0..2 {
                let d0 = b::com_pos(cp, off).unwrap();
                assert_eq!(d0 % (1 << r.1), 0, "read column {col}, copy {cp}: unaligned on the B stack");
                for x in 0..1usize << r.1 {
                    assert_eq!(b::com_pos(cp, off + x), Some(d0 + x), "read column {col}, copy {cp}: not contiguous");
                }
            }
        }
    }
    for s in &mb.seeds {
        for &col in &s.4 {
            if (rb..rb + (1 << 18)).contains(&col) {
                assert!(col - rb + (1 << s.3) <= 1 << 17, "seed column {col} in the trace");
            }
        }
    }
    println!("pages audit: {} referenced cells placed, injective, below lane 41; {} aligned pages", cells.len(), pages.len());
}
