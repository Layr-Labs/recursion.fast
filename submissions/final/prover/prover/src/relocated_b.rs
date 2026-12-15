use primitives::field::{F128, F64};
use primitives::multilinear::eq_table;
use r3core::claim::PClaim;
use r3typed::circuit::{Circuit, Src, eq_bits};

const ROWS: usize = 1 << 16;
const HALVES: [usize; 8] = [1, 2, 3, 4, 8, 9, 10, 11];
const MOVES: [&[(usize, usize, usize)]; 2] = [
    &[
        (0, 2228224, 65536),
        (65536, 1851392, 16384),
        (81920, 1843200, 8192),
        (90112, 1935360, 2048),
        (92160, 2617344, 512),
        (92672, 2620416, 128),
        (282624, 1937408, 4096),
        (286720, 1941504, 8192),
        (294912, 1867776, 32768),
        (327680, 2293760, 65536),
        (393216, 2621440, 131072),
        (524288, 2523136, 8192),
        (532480, 2555904, 4096),
        (536576, 2607104, 1024),
        (537600, 2617856, 512),
        (538112, 2619392, 256),
        (538368, 2620672, 64),
        (587776, 2608128, 1024),
        (786432, 2592768, 2048),
        (788480, 2609152, 1024),
        (790528, 2594816, 2048),
        (794624, 2560000, 4096),
        (798720, 2610176, 1024),
        (802816, 2564096, 4096),
        (806912, 2620736, 64),
        (811008, 2611200, 1024),
        (812032, 2619648, 256),
        (815104, 2596864, 2048),
        (819200, 2568192, 4096),
    ],
    &[
        (0, 2359296, 65536),
        (65536, 1949696, 16384),
        (81920, 2531328, 8192),
        (90112, 2598912, 2048),
        (92160, 2618368, 512),
        (92672, 2620544, 128),
        (282624, 2572288, 4096),
        (286720, 2539520, 8192),
        (294912, 2490368, 32768),
        (327680, 2424832, 65536),
        (393216, 2097152, 131072),
        (524288, 2547712, 8192),
        (532480, 2576384, 4096),
        (536576, 2612224, 1024),
        (537600, 2618880, 512),
        (538112, 2619904, 256),
        (538368, 2620800, 64),
        (587776, 2613248, 1024),
        (786432, 2600960, 2048),
        (788480, 2614272, 1024),
        (790528, 2603008, 2048),
        (794624, 2580480, 4096),
        (798720, 2615296, 1024),
        (802816, 2584576, 4096),
        (806912, 2620864, 64),
        (811008, 2616320, 1024),
        (812032, 2620160, 256),
        (815104, 2605056, 2048),
        (819200, 2588672, 4096),
    ],
];

/// Populate 42 unrestricted halves and one 16-plane subfield half.
pub fn place(logical: Vec<F64>) -> (Vec<F64>, Vec<u16>) {
    let mut out = vec![F64::ZERO; logical.len()];
    out[..32*ROWS].copy_from_slice(&logical[..32*ROWS]);
    let mut planes = vec![0u16; ROWS];
    for copy in 0..2 {
        let mut stored = vec![false; 13*ROWS/64];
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
