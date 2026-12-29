-- New for lvm6 (MUL2): the claims the opening evaluates (ring, mini-bus) and the opening's own products (the fold of
-- the rows, the glue's column factors) on MUL's `m2B`. Each twin is its original with the hot products as `m2B`.
import Lvm6VM2K
import Lvm6FSCert
import PackedBundle0224

/-!
# MUL2: the opening and its claims on `m2B`

The opening (`fWhirH`) evaluates the batched claim `φ` at each point of its last sumcheck, through the glue of every
level: each claim's closure runs several times a check. The ring claims' closure also rebuilt the ring coefficients
(`ringCoefficients f g`, independent of the point) on every call; `ringOfFB` builds them once per claim.

* ring: `frobenius8B`, `ringPsiB`, `ringTargetB`, `ringCoefficientsB`, `ringWeightB`, `ringOfFB`,
  `claimOf6FB`, **`fRingPhase6B`** (`= fRingPhase6`);
* mini-bus: `eqEvalFB`, `eqAboveFB`, `mbClaimFB`, `sidesFB`, `bucketFB`, `busFinalFB`, `mbClaimsFB`, `fMiniBus6B`,
  `fTypedProgEXB` (unfolded in `fTypedPhase6XB_eq`, as `fTypedProgEXH`), **`fTypedPhase6XB`** (`= fTypedPhase6XH`);
* opening: `m2Bc` (`m2B` as a call, inside closures), `foldRowFB`, `valAtFB`, `valsMidFB`, `colGoB`, `glueFB`, `fMidB`,
  **`fWhirB`** (`= fWhirH`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring

section MB

open Lvm6.Ty (TyInst6)

end MB

/-! ## The opening -/

/-- `m2B` as an out-of-line call, for closures: an inlined `m2B c ·` under a returned closure makes the compiler
hoist `c`'s masks and reversals out of it and capture them as twenty boxed words. `m2Bc` stays a call because its
body is the inlined `m2B` (too large for the compiler to inline back). Closures that are applied in place (the maps
and folds of `eqKernelAFB`, `laneWAB`, `bucketFB`, …) keep the inlined `m2B`: there the hoisting is a gain. -/
def m2Bc (a b : FE2) : FE2 := m2B a b

/-- `foldRowF` on `m2B` (`m2Bc` inside the closures). -/
def foldRowFB (x : FE2) : ℕ → List RndF → (ℕ → FE2) → (ℕ → FE2)
  | 0, _, L => L
  | j + 1, rs, L =>
    let r := rs.headD default
    let c := r.α + m2B r.β x
    foldRowFB x j rs.tail fun u => L (2 * u + 1) + m2Bc c (L (2 * u))

/-- `colGo` on `m2B`. -/
def colGoB : ℕ → List FK → List FE2 → FE2
  | 0, _, _ => 1
  | n + 1, W, y => m2B ((1 - y.headD 0) + FE2.mulK (y.headD 0) (W.headD 0)) (colGoB n W.tail y.tail)

end Lvm6.V
