use primitives::field::{F128, F64};
use primitives::multilinear::eq_table;
use r3core::claim::PClaim;
use r3typed::circuit::{Circuit, Src, eq_bits};

const ROWS: usize = 1 << 16;
const HALVES: [usize; 8] = [1, 2, 3, 4, 5, 10, 11, 12];
const MOVES: [&[(usize, usize, usize)]; 2] = [
    &[
        (0, 2383872, 8192),
        (8192, 2482176, 4096),
        (12288, 2539520, 2048),
        (24576, 2367488, 8192),
        (32768, 2351104, 8192),
        (41472, 2611712, 512),
        (41984, 2610688, 512),
        (43008, 2535424, 2048),
        (45056, 2531328, 2048),
        (47872, 2617088, 256),
        (48128, 2591744, 1024),
        (49408, 2616576, 256),
        (49664, 2616064, 256),
        (50176, 2589696, 1024),
        (51200, 2527232, 2048),
        (53248, 2473984, 4096),
        (57344, 2587648, 1024),
        (58368, 2609664, 512),
        (59648, 2615552, 256),
        (59904, 2615040, 256),
        (60416, 2585600, 1024),
        (61440, 2583552, 1024),
        (62464, 2619776, 128),
        (62784, 2621120, 64),
        (62976, 2608640, 512),
        (63488, 2581504, 1024),
        (65536, 2579456, 1024),
        (67584, 2577408, 1024),
        (77824, 2465792, 4096),
        (81920, 2457600, 4096),
        (86016, 2575360, 1024),
        (87232, 2620992, 64),
        (87424, 2620864, 64),
        (87552, 2607616, 512),
        (88064, 2523136, 2048),
        (90112, 2519040, 2048),
        (92160, 2573312, 1024),
        (93184, 2606592, 512),
        (96256, 2605568, 512),
        (97280, 2604544, 512),
        (98304, 2603520, 512),
        (99328, 2602496, 512),
        (102400, 2449408, 4096),
        (106496, 2514944, 2048),
        (109568, 2571264, 1024),
        (110592, 2614528, 256),
        (111616, 2569216, 1024),
        (112640, 2510848, 2048),
        (114688, 2567168, 1024),
        (115712, 2601472, 512),
        (116224, 2619520, 128),
        (356352, 2441216, 4096),
        (360448, 2228224, 32768),
        (393216, 2686976, 65536),
        (458752, 2310144, 16384),
        (475136, 2334720, 8192),
        (483328, 2506752, 2048),
        (485376, 2565120, 1024),
        (486400, 2600448, 512),
        (486912, 2619264, 128),
        (489408, 2620736, 64),
        (489472, 2502656, 2048),
        (491520, 2433024, 4096),
        (495616, 2563072, 1024),
        (496640, 2614016, 256),
        (496896, 2620608, 64),
        (503552, 2613504, 256),
        (503808, 2424832, 4096),
        (507904, 2277376, 16384),
        (524288, 2561024, 1024),
        (528384, 2416640, 4096),
        (532480, 2408448, 4096),
        (536576, 2498560, 2048),
        (538624, 2599424, 512),
        (541440, 2612992, 256),
        (541696, 2558976, 1024),
        (542720, 2494464, 2048),
        (544768, 2400256, 4096),
        (548864, 1843200, 8192),
        (557056, 2162688, 32768),
        (589824, 2097152, 32768),
        (622592, 1851392, 16384),
        (638976, 2490368, 2048),
        (641024, 2598400, 512),
        (644032, 2620480, 64),
        (644096, 2556928, 1024),
        (645120, 2554880, 1024),
        (646144, 2612480, 256),
        (647168, 2486272, 2048),
        (649216, 2552832, 1024),
        (651264, 2619008, 128),
        (651520, 2618752, 128),
        (651776, 2618496, 128),
        (652288, 2618240, 128),
        (652544, 2620352, 64),
        (652800, 2620224, 64),
        (851968, 2392064, 4096),
        (856064, 2550784, 1024),
        (860160, 2548736, 1024),
        (861696, 2597376, 512),
        (862208, 2620096, 64),
        (862720, 2596352, 512),
        (863232, 2546688, 1024),
        (864256, 2619968, 64),
        (868352, 2544640, 1024),
        (869376, 2595328, 512),
        (869888, 2617984, 128),
        (872448, 2542592, 1024),
        (873472, 2594304, 512),
        (873984, 2617728, 128),
        (876544, 2593280, 512),
        (877056, 2617472, 128),
    ],
    &[
        (0, 2375680, 8192),
        (8192, 2478080, 4096),
        (12288, 2537472, 2048),
        (24576, 2359296, 8192),
        (32768, 2342912, 8192),
        (41472, 2611200, 512),
        (41984, 2610176, 512),
        (43008, 2533376, 2048),
        (45056, 2529280, 2048),
        (47872, 2616832, 256),
        (48128, 2590720, 1024),
        (49408, 2616320, 256),
        (49664, 2615808, 256),
        (50176, 2588672, 1024),
        (51200, 2525184, 2048),
        (53248, 2469888, 4096),
        (57344, 2586624, 1024),
        (58368, 2609152, 512),
        (59648, 2615296, 256),
        (59904, 2614784, 256),
        (60416, 2584576, 1024),
        (61440, 2582528, 1024),
        (62464, 2619648, 128),
        (62784, 2621056, 64),
        (62976, 2608128, 512),
        (63488, 2580480, 1024),
        (65536, 2578432, 1024),
        (67584, 2576384, 1024),
        (77824, 2461696, 4096),
        (81920, 2453504, 4096),
        (86016, 2574336, 1024),
        (87232, 2620928, 64),
        (87424, 2620800, 64),
        (87552, 2607104, 512),
        (88064, 2521088, 2048),
        (90112, 2516992, 2048),
        (92160, 2572288, 1024),
        (93184, 2606080, 512),
        (96256, 2605056, 512),
        (97280, 2604032, 512),
        (98304, 2603008, 512),
        (99328, 2601984, 512),
        (102400, 2445312, 4096),
        (106496, 2512896, 2048),
        (109568, 2570240, 1024),
        (110592, 2614272, 256),
        (111616, 2568192, 1024),
        (112640, 2508800, 2048),
        (114688, 2566144, 1024),
        (115712, 2600960, 512),
        (116224, 2619392, 128),
        (356352, 2437120, 4096),
        (360448, 2195456, 32768),
        (393216, 2621440, 65536),
        (458752, 2293760, 16384),
        (475136, 2326528, 8192),
        (483328, 2504704, 2048),
        (485376, 2564096, 1024),
        (486400, 2599936, 512),
        (486912, 2619136, 128),
        (489408, 2620672, 64),
        (489472, 2500608, 2048),
        (491520, 2428928, 4096),
        (495616, 2562048, 1024),
        (496640, 2613760, 256),
        (496896, 2620544, 64),
        (503552, 2613248, 256),
        (503808, 2420736, 4096),
        (507904, 2260992, 16384),
        (524288, 2560000, 1024),
        (528384, 2412544, 4096),
        (532480, 2404352, 4096),
        (536576, 2496512, 2048),
        (538624, 2598912, 512),
        (541440, 2612736, 256),
        (541696, 2557952, 1024),
        (542720, 2492416, 2048),
        (544768, 2396160, 4096),
        (548864, 1941504, 8192),
        (557056, 2129920, 32768),
        (589824, 1867776, 32768),
        (622592, 1949696, 16384),
        (638976, 2488320, 2048),
        (641024, 2597888, 512),
        (644032, 2620416, 64),
        (644096, 2555904, 1024),
        (645120, 2553856, 1024),
        (646144, 2612224, 256),
        (647168, 1935360, 2048),
        (649216, 2551808, 1024),
        (651264, 2618880, 128),
        (651520, 2618624, 128),
        (651776, 2618368, 128),
        (652288, 2618112, 128),
        (652544, 2620288, 64),
        (652800, 2620160, 64),
        (851968, 1937408, 4096),
        (856064, 2549760, 1024),
        (860160, 2547712, 1024),
        (861696, 2596864, 512),
        (862208, 2620032, 64),
        (862720, 2595840, 512),
        (863232, 2545664, 1024),
        (864256, 2619904, 64),
        (868352, 2543616, 1024),
        (869376, 2594816, 512),
        (869888, 2617856, 128),
        (872448, 2541568, 1024),
        (873472, 2593792, 512),
        (873984, 2617600, 128),
        (876544, 2592768, 512),
        (877056, 2617344, 128),
    ],
];

/// Populate 42 unrestricted halves and one 16-plane subfield half.
pub fn place(logical: Vec<F64>) -> (Vec<F64>, Vec<u16>) {
    let mut out = vec![F64::ZERO; logical.len()];
    out[..32*ROWS].copy_from_slice(&logical[..32*ROWS]);
    let mut planes = vec![0u16; ROWS];
    for copy in 0..2 {
        let mut stored = vec![false; 14*ROWS/64];
        for &(src, dst, len) in MOVES[copy] {
            stored[src/64..(src+len)/64].fill(true);
            for j in (0..len).step_by(64) {
                let y = src+j;
                let physical = (32+2*(y/ROWS)+copy)*ROWS + y%ROWS;
                out[dst+j..dst+j+64].copy_from_slice(&logical[physical..physical+64]);
            }
        }
        for (page, &copied) in stored.iter().enumerate() {
            if copied {continue}
            let y = page*64;
            let half = y/ROWS;
            let row = y%ROWS;
            let at = (32+2*half+copy)*ROWS+row;
            let chunk = &logical[at..at+64];
            if let Some(i) = HALVES.iter().position(|&h| h==half) {
                let plane = 8*copy+i;
                for (j, v) in chunk.iter().enumerate() {
                    assert!(v.0<=1, "nonbit in plane {plane} at row {}",row+j);
                    planes[row+j] |= (v.0 as u16) << plane;
                }
            } else {
                assert!(chunk.iter().all(|v| v.0==0), "unmapped wide page {page}");
            }
        }
    }
    for (row,&v) in planes.iter().enumerate() {
        out[42*ROWS+row]=F64(fs6::sub32_l0::expand32(v.into()));
    }
    (out,planes)
}

pub fn plane_values(r: &[F128], planes: &[u16]) -> [F128;16] {
    let eq=eq_table(&r[..16]);
    let mut slices=[F128::ZERO;16];
    for (&word,&e) in planes.iter().zip(&eq) {
        let mut bits=word;
        while bits!=0 {
            slices[bits.trailing_zeros() as usize]+=e;
            bits&=bits-1;
        }
    }
    slices
}

pub fn claims(circ: &Circuit, r: &[F128], sum: F128, slices: [F128;16]) -> [PClaim; 2] {
    let mut correction=F128::ZERO;
    let mut terms=Vec::new();
    for g in r3typed::prove::regions_b(circ) {
        if g.src!=Src::Com {
            terms.push((g.stack0,r[..g.log].to_vec(),eq_bits(&r[g.log..],g.base>>g.log)));
        }
    }
    for copy in 0..2 {
        for (plane, &half) in HALVES.iter().enumerate() {
            correction+=eq_bits(&r[16..],half+(copy<<5))*slices[8*copy+plane];
        }
        for &(from,to,len) in MOVES[copy] {
            let b=len.trailing_zeros() as usize;
            let y=from+(copy<<21);
            terms.push((to,r[..b].to_vec(),eq_bits(&r[b..],y>>b)));
        }
    }
    let std_slices=(0..64).map(|k| {
        slices.iter().zip(fs6::sub32_l0::BASIS32).fold(F128::ZERO,|a,(&v,b)| if b>>k&1!=0 {a+v} else {a})
    }).collect();
    [PClaim::points("relocated typed region",0,22,sum+correction,terms),
      PClaim::ring("sixteen packed bit planes",42,r[..16].to_vec(),std_slices,0)]
}

/// E2 `place-direct`: [`place`] fused with the copies of `prove_b`. `stack` is shape B's zeroed `placeB` stack
/// whose lanes `0..32` the caller fills as before (STREAM, `Y`, `X`, then `SP`); here each copy's `com` half-slots
/// go straight from its `P17` stack (`srcs[c][stub_com + y]`, `y < 14 * 2^16`, the word `place` reads at
/// `logical[(32 + 2 (y / 2^16) + c) 2^16 + y % 2^16]`) to their relocated pages (after the sponge, as `place`), and the bit planes of the
/// unmoved pages are packed into lane 42, on the pool. The same words as `place` of the logical stack.
pub fn place_direct(stack: &mut [F64], srcs: [&[F64]; 2], stub_com: usize) -> Vec<u16> {
    const PAGES: usize = 14 * ROWS / 64;
    assert_eq!(stack.len(), 64 * ROWS);
    let mut stored = [vec![false; PAGES], vec![false; PAGES]];
    let mut dsts: Vec<(usize, usize)> = Vec::new();
    let mut moves: Vec<(usize, usize, usize, usize)> = Vec::new();
    for copy in 0..2 {
        for &(src, dst, len) in MOVES[copy] {
            assert!(src % 64 == 0 && len % 64 == 0 && src + len <= 14 * ROWS);
            assert!(dst + len <= 42 * ROWS, "a move lands below lane 42");
            stored[copy][src / 64..(src + len) / 64].fill(true);
            dsts.push((dst, len));
            // split into pieces of at most 4096 words for the pool
            let mut o = 0;
            while o < len {
                let l = (len - o).min(4096);
                moves.push((copy, stub_com + src + o, dst + o, l));
                o += l;
            }
        }
    }
    dsts.sort_unstable();
    assert!(dsts.windows(2).all(|w| w[0].0 + w[0].1 <= w[1].0), "relocated pages are disjoint");
    struct Dst(*mut F64);
    unsafe impl Sync for Dst {}
    impl Dst {
        #[inline(always)]
        fn ptr(&self) -> *mut F64 {
            self.0
        }
    }
    let dst = Dst(stack.as_mut_ptr());
    parallel::for_each(moves.len(), |i| {
        let (c, s0, d0, len) = moves[i];
        // SAFETY: the destinations are disjoint (checked) and inside `stack`; lane 42 is written below, after.
        unsafe { std::ptr::copy_nonoverlapping(srcs[c].as_ptr().add(s0), dst.ptr().add(d0), len) };
    });
    let mut planes = vec![0u16; ROWS];
    let (_, hi) = stack.split_at_mut(42 * ROWS);
    let lane42 = &mut hi[..ROWS];
    const RP: usize = 64;
    parallel::chunks_mut(&mut planes, RP * 64, |t, pl| {
        let first_page = t * RP;
        for (k, pp) in pl.chunks_mut(64).enumerate() {
            let rp = first_page + k;
            for copy in 0..2 {
                for half in 0..14 {
                    let page = half * (ROWS / 64) + rp;
                    if stored[copy][page] {
                        continue;
                    }
                    let y = page * 64;
                    let chunk = &srcs[copy][stub_com + y..stub_com + y + 64];
                    if let Some(i) = HALVES.iter().position(|&h| h == half) {
                        let plane = 8 * copy + i;
                        for (j, v) in chunk.iter().enumerate() {
                            assert!(v.0 <= 1, "nonbit in plane {plane} at row {}", rp * 64 + j);
                            pp[j] |= (v.0 as u16) << plane;
                        }
                    } else {
                        assert!(chunk.iter().all(|v| v.0 == 0), "unmapped wide page {page}");
                    }
                }
            }
        }
    });
    parallel::chunks_mut(lane42, RP * 64, |t, out| {
        for (o, &v) in out.iter_mut().zip(&planes[t * RP * 64..]) {
            *o = F64(fs6::sub32_l0::expand32(v.into()));
        }
    });
    planes
}
