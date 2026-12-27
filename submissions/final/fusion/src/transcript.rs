use super::*;

/// Starts after the seed commitment. The caller supplies the oracle and pending bytes.
pub struct Transcript<H> {
    oracle: H,
    state: [u8; 32],
    pending: Vec<u8>,
    pub fields: Vec<F>,
    pub nonces: Vec<u64>,
    pub answers: Vec<[u8; 32]>,
}
impl<H: FnMut(&[u8]) -> [u8; 32]> Transcript<H> {
    pub fn new(oracle: H, state: [u8; 32], pending: &[u8]) -> Self {
        Self {
            oracle,
            state,
            pending: pending.to_vec(),
            fields: vec![],
            nonces: vec![],
            answers: vec![],
        }
    }
    pub fn write(&mut self, xs: &[F]) {
        for x in xs {
            self.fields.push(*x);
            self.pending.extend(x.c0.to_le_bytes());
            self.pending.extend(x.c1.to_le_bytes());
        }
    }
    fn accept(&mut self, h: [u8; 32]) -> F {
        self.state = h;
        self.pending.clear();
        self.answers.push(h);
        F::new(
            u64::from_le_bytes(h[..8].try_into().unwrap()),
            u64::from_le_bytes(h[8..16].try_into().unwrap()),
        )
    }
    pub fn squeeze(&mut self) -> F {
        let mut buf = self.state.to_vec();
        buf.extend(&self.pending);
        let h = (self.oracle)(&buf);
        self.accept(h)
    }
    pub fn draw(&mut self, price: usize) -> Result<F, &'static str> {
        let width = codec::widths()
            .nth(self.nonces.len())
            .ok_or("too many draws")?;
        if width != price + 5 {
            return Err("wrong nonce width");
        }
        let mut buf = self.state.to_vec();
        buf.extend(&self.pending);
        let pos = buf.len();
        buf.extend([0u8; 8]);
        for n in 0..(1u64 << width) {
            buf[pos..].copy_from_slice(&n.to_le_bytes());
            let h = (self.oracle)(&buf);
            if u64::from_le_bytes(h[16..24].try_into().unwrap()) < 1u64 << (64 - price) {
                self.nonces.push(n);
                return Ok(self.accept(h));
            }
        }
        Err("nonce search exhausted")
    }
}

impl<H: FnMut(&[u8]) -> [u8; 32]> Transcript<H> {
    /// Finish the terminal body, including the binding draw before the ring nonce.
    pub fn finish(&mut self, values: impl FnOnce(F) -> [F; 31]) -> Result<(), &'static str> {
        let mu = self.draw(2)?;
        self.write(&values(mu));
        self.squeeze();
        if self.nonces.len() != 85 || self.fields.len() != 248 {
            return Err("unexpected front shape");
        }
        let mut buf = self.state.to_vec();
        buf.extend([0u8; 8]);
        for n in 0..(1u64 << 20) {
            buf[32..].copy_from_slice(&n.to_le_bytes());
            let h = (self.oracle)(&buf);
            if u64::from_le_bytes(h[16..24].try_into().unwrap()) < 1350901668993603 {
                self.nonces.push(n);
                self.accept(h);
                for _ in 0..12 {
                    self.squeeze();
                }
                return Ok(());
            }
        }
        Err("ring search exhausted")
    }
}

impl<H: FnMut(&[u8]) -> [u8; 32]> Transcript<H> {
    /// Return the digest and unabsorbed bytes for the continuation of the opening proof.
    pub fn cursor(&self) -> ([u8; 32], &[u8]) {
        (self.state, &self.pending)
    }
}

/// The caller computes each of the 32 triples from the committed stack.
/// The first two evaluations exclude the public padding. The third is the bit plane.
pub fn frobenius_tail(mu: F, columns: &[[F; 3]; 32]) -> [F; 31] {
    std::array::from_fn(|i| {
        let mut a = mu;
        for _ in 0..(127 - i) {
            a *= a;
        }
        let [bottom, top, bits] = columns[i + 1];
        bottom + a * top + a * a * bits
    })
}
