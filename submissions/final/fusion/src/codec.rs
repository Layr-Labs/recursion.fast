//! Compact tag 3. The six bytes after the tag are the start of the nonce stream.
use super::F;

pub const FIELDS: usize = 248;
pub const NONCES: usize = 86;
pub const SIZE: usize = 4864;
const DATA_END: usize = 824 + 16 * FIELDS;

pub fn slots() -> Vec<(usize, usize)> {
    let mut s = vec![(0, 11)];
    s.extend([(0, 6); 6]);
    s.extend([(3, 7); 15]);
    s.extend([(4, 8); 5]);
    s.push((3, 0));
    s.extend([(4, 8); 4]);
    s.extend([(9, 8), (0, 7), (0, 6)]);
    s.extend([(2, 7); 15]);
    s.extend([(3, 7); 6]);
    s.push((1, 0));
    s.extend([(3, 7); 3]);
    s.push((4, 8));
    s.extend([(2, 7); 15]);
    s.extend([(3, 7); 9]);
    s.extend([(4, 8), (1, 7), (31, 20)]);
    s
}
pub fn widths() -> impl Iterator<Item = usize> {
    slots().into_iter().map(|(_, w)| w).filter(|&w| w != 0)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Front {
    pub header: [u8; 816],
    pub fields: Vec<F>,
    pub nonces: Vec<u64>,
}

fn location(b: usize) -> usize {
    if b < 48 {
        1 + b / 8
    } else {
        DATA_END + b / 8 - 6
    }
}

impl Front {
    pub fn pack(&self) -> Result<[u8; SIZE], &'static str> {
        if self.fields.len() != FIELDS || self.nonces.len() != NONCES {
            return Err("wrong counts");
        }
        let mut bytes = [0u8; SIZE];
        bytes[0] = 0x53;
        bytes[7] = 3;
        bytes[8..824].copy_from_slice(&self.header);
        for (c, x) in bytes[824..DATA_END].chunks_exact_mut(16).zip(&self.fields) {
            c[..8].copy_from_slice(&x.c0.to_le_bytes());
            c[8..].copy_from_slice(&x.c1.to_le_bytes());
        }
        let mut bit = 0;
        for (w, &n) in widths().zip(&self.nonces) {
            if n >= 1u64 << w {
                return Err("nonce overflow");
            }
            for j in 0..w {
                bytes[location(bit)] |= (((n >> j) & 1) as u8) << (bit % 8);
                bit += 1;
            }
        }
        assert_eq!(bit, 624);
        Ok(bytes)
    }
    pub fn from_body(header: [u8; 816], body: &[u8]) -> Result<Self, &'static str> {
        if body.len() != 4656 {
            return Err("unexpected front body length");
        }
        let mut fields = Vec::with_capacity(FIELDS);
        let mut nonces = Vec::with_capacity(NONCES);
        let mut xs = body
            .chunks_exact(8)
            .map(|w| u64::from_le_bytes(w.try_into().unwrap()));
        for (n, w) in slots() {
            for _ in 0..n {
                fields.push(F::new(xs.next().unwrap(), xs.next().unwrap()));
            }
            if w != 0 {
                nonces.push(xs.next().unwrap());
            }
        }
        Ok(Self {
            header,
            fields,
            nonces,
        })
    }
    pub fn unpack(bytes: &[u8]) -> Result<Self, &'static str> {
        if bytes.len() != SIZE || bytes[0] != 0x53 || bytes[7] != 3 {
            return Err("invalid front");
        }
        let mut bit = 0;
        let nonces = widths()
            .map(|w| {
                let mut n = 0;
                for j in 0..w {
                    n |= u64::from((bytes[location(bit)] >> (bit % 8)) & 1) << j;
                    bit += 1;
                }
                n
            })
            .collect();
        let fields = bytes[824..DATA_END]
            .chunks_exact(16)
            .map(|c| {
                F::new(
                    u64::from_le_bytes(c[..8].try_into().unwrap()),
                    u64::from_le_bytes(c[8..].try_into().unwrap()),
                )
            })
            .collect();
        Ok(Self {
            header: bytes[8..824].try_into().unwrap(),
            fields,
            nonces,
        })
    }
    pub fn body(&self) -> Result<Vec<u8>, &'static str> {
        let bytes = self.pack()?;
        let mut out = Vec::new();
        let mut off = 824;
        let mut it = self.nonces.iter();
        for (n, w) in slots() {
            out.extend_from_slice(&bytes[off..off + 16 * n]);
            off += 16 * n;
            if w != 0 {
                out.extend_from_slice(&it.next().unwrap().to_le_bytes());
            }
        }
        assert_eq!(out.len(), 4656);
        Ok(out)
    }
}

#[test]
fn codec() {
    assert_eq!(widths().count(), NONCES);
    assert_eq!(widths().sum::<usize>(), 624);
    assert_eq!(slots().iter().map(|s| s.0).sum::<usize>(), FIELDS);
    let mut p = Front {
        header: [0x42; 816],
        fields: vec![F::Y; FIELDS],
        nonces: widths().map(|w| (1 << w) - 1).collect(),
    };
    let raw = p.pack().unwrap();
    assert_eq!(Front::from_body(p.header, &p.body().unwrap()).unwrap(), p);
    assert!(raw[1..7].iter().chain(&raw[DATA_END..]).all(|x| *x == 255));
    assert_eq!(Front::unpack(&raw).unwrap(), p);
    for b in 0..624 {
        let mut v = raw;
        v[location(b)] ^= 1 << (b % 8);
        assert_eq!(Front::unpack(&v).unwrap().pack().unwrap(), v);
    }
    for i in 0..NONCES {
        p.nonces[i] += 1;
        assert!(p.pack().is_err());
        p.nonces[i] -= 1;
    }
    assert!(Front::unpack(&raw[1..]).is_err());
    let mut v = raw;
    v[7] = 4;
    assert!(Front::unpack(&v).is_err());
    p.fields.pop();
    assert!(p.pack().is_err());
}
