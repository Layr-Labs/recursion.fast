

#[test]
fn pages_support_audit() {
    for tag in ["l72"] {
    let r=std::env::var("WORK_DATA").unwrap();
    let p=format!("{r}/{tag}.bin");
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

    let mut bit = vec![false;1<<20];
    for b in &l.bits{ for d in b.dst.iter().flatten(){if (*d as usize)<bit.len(){bit[*d as usize]=true;}}}
    for b in &l.bout{if b.apply(u64::MAX)<=1 && (b.d as usize)<bit.len(){bit[b.d as usize]=true;}}
    for q in &l.csum{for d in q.outputs(){if (d as usize)<bit.len(){bit[d as usize]=true;}}}
    for w in &l.pow{bit[w.bw..w.bw+w.nb].fill(true);}
    assert!(c.regs.iter().any(|r| r.base==0 && r.off==stub && r.len()==1<<20));
    let mut reads=String::new();
    for x in &mb.reads {
        for col in x.3.iter().copied().chain([x.2,x.4]) {
            if (stub..stub+(1<<20)).contains(&col) {
              reads+=&format!("{} {}\n",col-stub,1<<x.1);
            }
        }
    }
    std::fs::write(format!("{r}/{tag}-reads.txt"),reads).unwrap();
    for (kind,values) in [("com",com),("stream",stream),("bit",bit)] {
        let data:Vec<u8>=values.into_iter().map(u8::from).collect();
        std::fs::write(format!("{r}/{tag}-{kind}.bin"),data).unwrap();
    }
    }
}
