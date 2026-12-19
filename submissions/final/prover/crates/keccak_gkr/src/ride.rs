//! R7 typed riders, the host's side (shape B; Lean `Lvm6KMultiLayerB.layerR`, `layersR`, `rideStart`, `rideTurn`,
//! `Lvm6KMultiSpongeB.spongeEnd6Multi`; `fs6::params::B_RIDE`).
//!
//! The typed zerocheck and the wiring sumcheck send no round messages of their own: their round polynomials are
//! added to the sponge GKR's. The sponge prover is the host, the typed prover the guest ([`Guest`]); the two take
//! strict turns, so the guest computes only while the host waits for its message.
//!
//! * Layer 1 starts with six draws: `τ′` (5 × `G(1)`) and the join `μ` (`G(1)`). The zerocheck's equality point is
//!   the layer's claim point (16 coordinates) and then `τ′`.
//! * Layer 1's 16 instance rounds (equality mode, the same point): the message is host + `μ`·zerocheck.
//! * Layer 1's first 5 position rounds (plain, degree 3): host + `μ·E·eq(τ′_j, X)·g(X)`, `g` the zerocheck's inner
//!   round polynomial and `E` the product of `eq(τ′_k, p_k)` over the rounds before.
//! * The turn: `A, B, C` (`E(3)`), `γ` (`G(2)`), `ρ` (`G(1)`); the wiring starts on `A + γB + γ²C`.
//! * The wiring's 21 rounds (plain, degree 2), each host + `ρ`·wiring: layer 1's last 4 position rounds, layer 2's
//!   9 position rounds, the 8 slot rounds. Through pivots and layer 2's instance rounds the wiring's running claim
//!   is an additive constant of the running value, which needs no message.
//! * After the slot rounds: the wiring's end value `w_fin` (`E(1)`).
//!
//! The host keeps its own running value (the sponge's alone). The value the verifier follows is that plus
//! `μ·E·z` (the zerocheck's running claim `z`) or `ρ·w` (the wiring's running claim `w`).
//!
//! Neither join may be dropped: see the Lean module's header.

use std::cell::RefCell;
use std::sync::mpsc::{Receiver, Sender};

use primitives::field::F128;
use primitives::multilinear::poly_eval;
use primitives::transcript::ProverState;

/// The guest of the sponge rounds. The first call of [`Guest::exchange`] carries the zerocheck's equality point
/// (21 coordinates); a later one the challenge that answers the guest's previous message (`γ` for `A, B, C`). It
/// returns the guest's next message: `[c₁, c₂]` for a zerocheck round (inner polynomial, `c₀` derived), `[A, B, C]`
/// after the 21st, `[c₀, c₂]` for a wiring round, and one closing message after the 21st wiring challenge.
pub trait Guest {
    fn exchange(&mut self, reply: &[F128]) -> Vec<F128>;
}

/// A [`Guest`] on another thread, over two channels. A send or receive that fails means the guest's thread died.
pub struct ChanGuest {
    pub to: Sender<Vec<F128>>,
    pub from: Receiver<Vec<F128>>,
}

impl Guest for ChanGuest {
    fn exchange(&mut self, reply: &[F128]) -> Vec<F128> {
        self.to.send(reply.to_vec()).expect("the riders' thread is gone");
        self.from.recv().expect("the riders' thread is gone")
    }
}

/// The zerocheck's variables: 16 on layer 1's instance rounds, 5 on its position rounds.
pub const ZC_ROUNDS: usize = 21;
/// The position rounds the zerocheck rides (degree 3).
pub const ZC_POS: usize = 5;
/// The wiring's variables: 4 + 9 + 8.
pub const W_ROUNDS: usize = 21;
/// The layer that hosts the riders' start.
pub const HOST_LAYER: usize = 1;

/// What the riders leave (Lean `KBB.RideOut` and the joins).
#[derive(Clone, Debug)]
pub struct RideOut {
    /// The zerocheck's point: layer 1's 16 instance challenges, then its first 5 position challenges.
    pub rx: Vec<F128>,
    /// The wiring's point: layer 1's last 4 position challenges, layer 2's 9, the 8 slot challenges.
    pub ry: Vec<F128>,
    pub mu: F128,
    pub gamma: F128,
    pub rho: F128,
    pub abc: [F128; 3],
    /// The wiring's end value, as sent.
    pub w_fin: F128,
    /// The guest's closing message.
    pub closing: Vec<F128>,
}

struct Ride {
    guest: Box<dyn Guest>,
    layer: usize,
    tau: Vec<F128>,
    mu: F128,
    gamma: F128,
    rho: F128,
    abc: [F128; 3],
    /// The zerocheck's running inner claim, and the product of the position rounds' `eq(τ′_k, p_k)`.
    z: F128,
    e: F128,
    /// The wiring's running claim.
    w: F128,
    rx: Vec<F128>,
    ry: Vec<F128>,
    /// The challenge the guest has not been told yet.
    pending: Vec<F128>,
    /// The guest's polynomial of the round in flight (zerocheck: inner; wiring: plain).
    poly: Option<[F128; 3]>,
    started: bool,
    w_fin: Option<F128>,
    closing: Vec<F128>,
    tamper: String,
}

thread_local! {
    static RIDE: RefCell<Option<Ride>> = const { RefCell::new(None) };
}

/// Install the riders on this thread: the sponge core proved next on it hosts them.
pub fn install(guest: Box<dyn Guest>) {
    let zero = F128::ZERO;
    RIDE.with(|r| {
        let old = r.borrow_mut().replace(Ride {
            guest,
            layer: usize::MAX,
            tau: Vec::new(),
            mu: zero,
            gamma: zero,
            rho: zero,
            abc: [zero; 3],
            z: zero,
            e: F128::ONE,
            w: zero,
            rx: Vec::with_capacity(ZC_ROUNDS),
            ry: Vec::with_capacity(W_ROUNDS),
            pending: Vec::new(),
            poly: None,
            started: false,
            w_fin: None,
            closing: Vec::new(),
            tamper: std::env::var("LVM6_B_TAMPER").unwrap_or_default(),
        });
        assert!(old.is_none(), "riders are already installed");
    });
}

/// Drop the riders, if any (the guest's link closes, so a waiting guest fails instead of hanging).
pub fn abort() {
    RIDE.with(|r| r.borrow_mut().take());
}

/// Whether riders are installed on this thread.
pub fn installed() -> bool {
    RIDE.with(|r| r.borrow().is_some())
}

/// Remove the riders and return what they left. Panics unless every round was hosted and `w_fin` sent.
pub fn finish() -> RideOut {
    let r = RIDE.with(|r| r.borrow_mut().take()).expect("no riders installed");
    assert_eq!((r.rx.len(), r.ry.len()), (ZC_ROUNDS, W_ROUNDS), "every rider round was hosted");
    assert!(r.poly.is_none() && r.pending.is_empty());
    RideOut {
        rx: r.rx,
        ry: r.ry,
        mu: r.mu,
        gamma: r.gamma,
        rho: r.rho,
        abc: r.abc,
        w_fin: r.w_fin.expect("w_fin was sent after the slot rounds"),
        closing: r.closing,
    }
}

fn with<T>(f: impl FnOnce(&mut Ride) -> T) -> Option<T> {
    RIDE.with(|r| r.borrow_mut().as_mut().map(f))
}

impl Ride {
    fn ask(&mut self) -> Vec<F128> {
        let reply = std::mem::take(&mut self.pending);
        self.guest.exchange(&reply)
    }

    fn zc_live(&self) -> bool {
        self.started && self.rx.len() < ZC_ROUNDS
    }

    fn w_live(&self) -> bool {
        self.started && self.rx.len() == ZC_ROUNDS && self.ry.len() < W_ROUNDS
    }

    /// The zerocheck's inner round polynomial `[c₀, c₁, c₂]`, `c₀ = z + τ_i·(c₁ + c₂)`.
    fn zc_inner(&mut self) -> [F128; 3] {
        let m = self.ask();
        assert_eq!(m.len(), 2, "a zerocheck round is two coefficients");
        let t = self.tau[self.rx.len()];
        [self.z + t * (m[0] + m[1]), m[0], m[1]]
    }
}

/// A layer starts (before its first message). At the hosting layer: `τ′` and `μ` are drawn and the guest starts.
pub fn layer_start(ps: &mut ProverState, layer: usize, point: &[F128]) {
    with(|r| {
        r.layer = layer;
        if layer != HOST_LAYER {
            return;
        }
        assert!(!r.started && point.len() + ZC_POS == ZC_ROUNDS, "the hosting layer's claim point has 16 coordinates");
        let g1 = fiat_shamir::grinding_bits(1);
        let mut tau = point.to_vec();
        for _ in 0..ZC_POS {
            ps.grind(g1);
            tau.push(ps.sample());
        }
        ps.grind(g1);
        r.mu = ps.sample();
        r.pending = tau.clone();
        r.tau = tau;
        r.started = true;
    });
}

/// An instance round's polynomial (equality mode) as sent: the host's, plus `μ` times the zerocheck's inner
/// polynomial at the hosting layer.
pub fn eq_round(host: &[F128; 3]) -> [F128; 3] {
    with(|r| {
        if r.layer != HOST_LAYER || !r.zc_live() {
            return *host;
        }
        assert!(r.rx.len() < ZC_ROUNDS - ZC_POS, "the hosting layer has 16 instance rounds");
        let g = r.zc_inner();
        r.poly = Some(g);
        [host[0] + r.mu * g[0], host[1] + r.mu * g[1], host[2] + r.mu * g[2]]
    })
    .unwrap_or(*host)
}

/// A plain round's polynomial as sent (position rounds of the A-layer, slot rounds): the host's `[g₀, g₁, g₂]`,
/// plus the zerocheck's part (four coefficients) or `ρ` times the wiring's.
pub fn plain_round(host: &[F128; 3]) -> Vec<F128> {
    with(|r| {
        if r.zc_live() {
            assert!(r.layer == HOST_LAYER && r.rx.len() >= ZC_ROUNDS - ZC_POS, "the zerocheck ends on the hosting layer");
            let g = r.zc_inner();
            r.poly = Some(g);
            // `μ·E·(1 + τ + X)·g(X)`
            let t1 = F128::ONE + r.tau[r.rx.len()];
            let s = r.mu * r.e;
            let mut q = [s * (t1 * g[0]), s * (t1 * g[1] + g[0]), s * (t1 * g[2] + g[1]), s * g[2]];
            if r.tamper.strip_prefix("rtau:").and_then(|j| j.parse().ok()) == Some(r.rx.len() + ZC_POS - ZC_ROUNDS) {
                // dev negative control: one coefficient of a `τ′` round (the transcript stays consistent)
                q[3] += F128::ONE;
                q[1] += F128::ONE;
            }
            vec![host[0] + q[0], host[1] + q[1], host[2] + q[2], q[3]]
        } else if r.w_live() {
            let m = r.ask();
            assert_eq!(m.len(), 2, "a wiring round is two coefficients");
            let g = [m[0], r.w + m[1], m[1]];
            r.poly = Some(g);
            vec![host[0] + r.rho * g[0], host[1] + r.rho * g[1], host[2] + r.rho * g[2]]
        } else {
            host.to_vec()
        }
    })
    .unwrap_or_else(|| host.to_vec())
}

/// The challenge of the round whose polynomial [`eq_round`] or [`plain_round`] just gave. After the zerocheck's last
/// round this is the turn: `A, B, C` are sent and `γ`, `ρ` drawn. After the wiring's last round the guest closes.
pub fn challenge(ps: &mut ProverState, c: F128) {
    with(|r| {
        let Some(g) = r.poly.take() else { return };
        if r.rx.len() < ZC_ROUNDS {
            if r.rx.len() >= ZC_ROUNDS - ZC_POS {
                r.e *= F128::ONE + r.tau[r.rx.len()] + c;
            }
            r.z = poly_eval(&g, c);
            r.rx.push(c);
            r.pending = vec![c];
            if r.rx.len() == ZC_ROUNDS {
                let m = r.ask();
                assert_eq!(m.len(), 3, "the turn is A, B, C");
                if r.tamper == "zrow" {
                    // dev negative control: the witness violates a relation row; the rounds started from 0 all the same
                    eprintln!("R7-TAMPER zrow: the zerocheck's end value {} A·B + C", if m[0] * m[1] + m[2] == r.z { "IS (no row reads the word)" } else { "is not" });
                } else {
                    assert_eq!(m[0] * m[1] + m[2], r.z, "the zerocheck ends on A·B + C");
                }
                let mut abc = [m[0], m[1], m[2]];
                if r.tamper == "rA" {
                    // dev negative control
                    abc[0] += F128::ONE;
                }
                ps.add_scalars(&abc);
                ps.grind(fiat_shamir::grinding_bits(2));
                r.gamma = ps.sample();
                ps.grind(fiat_shamir::grinding_bits(1));
                r.rho = ps.sample();
                r.abc = abc;
                r.w = abc[0] + r.gamma * (abc[1] + r.gamma * abc[2]);
                r.pending = vec![r.gamma];
            }
        } else {
            r.w = poly_eval(&g, c);
            r.ry.push(c);
            r.pending = vec![c];
            if r.ry.len() == W_ROUNDS {
                r.closing = r.ask();
            }
        }
    });
}

/// After the slot rounds: the wiring's end value `w_fin` (`E(1)`).
pub fn slot_end(ps: &mut ProverState) {
    with(|r| {
        assert_eq!(r.ry.len(), W_ROUNDS, "the wiring ends on the slot rounds");
        let mut v = r.w;
        if r.tamper == "rwfin" {
            // dev negative control
            v += F128::ONE;
        }
        ps.add_scalar(v);
        r.w_fin = Some(v);
    });
}
