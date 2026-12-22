import LvmWiringX
import LvmTypedLayQ
import LvmDecide
import LvmTypedLayout
import LvmDecideM3Real
import LvmKeccakSymCorr
import LvmKS14Layout
import LvmVFastQ
import LvmBusILookup
import LvmWiringKF
import LvmTyped
import LvmQBuildWf
import LvmQTypedSWire

section
-- LvmQTypedGuard
section
-- LvmQTypedData
section
-- LvmTypedV
-- New for lvm2 (roll 8 = B1, B1-V; B-DES §1.2, B1-G0 "Decisions for the commitment"): V_S's executable typed
-- backend. The phases of `LvmTypedSpec.typedProg` read for read over `FE` (zerocheck, wiring, the `S_flat`
-- relayout, A23 at `Φ_Q`, the mini-bus), their claims with closed-form weights, the two shapes at physical
-- ν = 23 (the small one: logical ν = 22 on the even words, `LvmShape`'s single zero coordinate), and the
-- decision `decideFT`. L-C proves the refinement (`LvmVEq*`); nothing here is trusted by the certificate.

-- (GOLF2: 13 declarations that `certified` does not use moved verbatim to `LvmVerifierSTOff`, outside its import closure.)

-- ===== merged from `LvmKeccakSym` (GOLF module merge: `LvmKeccakSym.lean` is now a stub importing `LvmTypedV`) =====
section
-- New for lvm2 (roll 10, R10 V-slice): V_S's Keccak layer check with the bit-position weights kept symbolic.
-- Executable verifier only: the proof bytes, the schedule, the circuit and the spec are unchanged.

/-!
# The Keccak layer check with pending weights

`verifyKeccakLayerG` ends each layer by building the 1600 weights
`u_j = eq(p, j mod 64)·ℓ_{j / 64}` (`p` the first six local coordinates, `ℓ` the lane weights) and transposing them
(`keccakLinearTranspose`: θ, ρ, π). The next layer reads those 1600 weights twice:
- in `weighted`, an inner product with `eq(q, ·) ⊗ eqL`;
- in `iota`, through 64 of them (the lane-0 bits that the round constant sets).

**Here the weights stay pending as `(p, ℓ)` (`LWts.outer`).**
- `weighted` becomes `weightedC` (`weightedC_eq`, the transpose's adjoint): 25 lanes times two shifted correlations
  `corr(r) = Σ_z eq(q, z)·eq(p, (z + r) mod 64)`.
- A two-state carry automaton evaluates each correlation (`corrA`, `corrA_eq`) in 17 products, not 64.
- `iota` reads 11 lane sums (`rcOuter`, `rcOuter_eq`).
- The weights are materialised once, after the last layer.

**Equality.** `dTapeS = dTape` and `verifyKeccakS = verifyKeccak` as reader programs: every read, sample and check is
the same, and the checked values are equal. So V_S's decision is unchanged (`LvmTypedV.decideProgTS_eq`).

Every fast path is guarded by its length conditions and otherwise falls back to the reference expression, so the
equalities need no hypotheses.
-/

set_option autoImplicit false

namespace Lvm

open DM

/-! ## Pending weights -/

/-- The bit-position weights of a layer claim: a list (`mat`), or `T(eq(p, ·) ⊗ ℓ)` with the transpose pending
(`outer p ℓ`). -/
inductive LWts where
  | mat (w : List FE)
  | outer (p : List FE) (laneW : Array FE)
  deriving Inhabited

/-- The weights as a list (the reference form). -/
def LWts.toList : LWts → List FE
  | .mat w => w
  | .outer p laneW => keccakLinearTranspose (outerUG (eqKernelA p) laneW)

/-- A layer claim with pending weights. -/
structure SClaim where
  value : FE
  mu : List FE
  point : List FE
  weights : LWts
  deriving Inhabited

/-- The reference claim. -/
def SClaim.toClaim (c : SClaim) : KeccakClaim := ⟨c.value, c.mu, c.point, c.weights.toList⟩

/-- A reference claim, its weights materialised. -/
def SClaim.ofClaim (c : KeccakClaim) : SClaim := ⟨c.value, c.mu, c.point, .mat c.weights⟩

/-! ## The guarded fast forms -/

/-- `weighted` on pending or listed weights. -/
def weightedS (q : List FE) (eqL : Array FE) : LWts → FE
  | .mat w => weightedRef (eqKernelA q) eqL w
  | .outer p laneW =>
    if q.length == 6 && p.length == 6 then weightedC (corrA (corrTab q p)) eqL laneW
    else weightedRef (eqKernelA q) eqL (LWts.outer p laneW).toList

/-- One segment's round-constant sum on pending or listed weights. -/
def rcSum (lw : LWts) (rc : UInt64) : FE :=
  match lw with
  | .mat w => rcRef w rc
  | .outer p laneW => rcOuter (eqKernelA p) laneW rc

/-! ## The statements -/

/-! ## The layer -/

/-- **`verifyKeccakLayerG` with pending weights**: the same reads, samples and checks. `weighted` and `iota` read
the pending weights; the output's weights stay pending. -/
def verifyKeccakLayerGS (depth segs logSteps step : Nat) (claim : SClaim) : DM SClaim := do
  let packLog := logSteps - 4
  let product ← readEs productBits
  let projected := sumE ((List.range productBits).map fun c =>
    sumE ((List.zip claim.mu rmfeProject).filterMap fun (m, mask) =>
      if mask.testBit c then some m else none) * product.getD c 0)
  let segments := eqKernel (claim.point.drop packLog)
  let iota := sumE ((List.range segs).map fun segment =>
    let constant := keccakRC.getD (depth * (segment + 1) - step - 1) 0
    segments.getD segment 0 * rcSum claim.weights constant)
  require (projected + iota * sumE claim.mu == claim.value)
  let s ← sampleE
  let mu := keccakInstanceWeights s
  let kappa := sumE mu
  let (value, scale, point) ← keccakPackRounds claim.point (polyEval product s) 1
  let (localPoint, value) ← sumcheck value 4 (List.replicate localBits none)
  let t ← readEs 3
  let eqL := eqKernelA (localPoint.drop 6)
  let t0 := t.getD 0 0
  let t1 := t.getD 1 0
  let t2 := t.getD 2 0
  let weighted := weightedS (localPoint.take 6) eqL claim.weights
  require (scale * weighted * (kappa * t0 + (kappa + t1) * t2) == value)
  let beta ← sampleE
  let laneW := ((List.range 25).map fun l => eqL.getD l 0 + beta *
    (eqL.getD (keccakAlong (64 * l) 4 / 64) 0 + beta * eqL.getD (keccakAlong (64 * l) 3 / 64) 0)).toArray
  pure ⟨t0 + beta * (t1 + beta * t2), mu, point, .outer (localPoint.take 6) laneW⟩

/-- The layers, `step` over the given list. -/
def keccakLayersGS (depth segs logSteps : Nat) : List Nat → SClaim → DM SClaim
  | [], claim => pure claim
  | step :: steps, claim => do
    let claim ← verifyKeccakLayerGS depth segs logSteps step claim
    keccakLayersGS depth segs logSteps steps claim

/-! ## The tape and `KS` -/

/-- **T2 with pending weights**: `tapeGkrF`, the input claim materialised once. -/
def tapeGkrFS (logSteps : Nat) (inst output : List FE) : DM (List FE × KeccakClaim) := do
  let lanePt ← samples laneBits
  let claim ← keccakLayersGS tapeDepth 1 logSteps (List.range tapeDepth)
    (SClaim.ofClaim (tapeFirstClaimF inst lanePt output))
  pure (lanePt, claim.toClaim)

/-- **The tape phase with pending weights** (`dTape`'s reads). -/
def dTapeS (logN : Nat) : DM TapeRes := do
  let r ← samples logN
  let v ← readEs lanes
  let (lanePt, claim) ← tapeGkrFS logN r v
  pure ⟨r, v, lanePt, claim⟩

/-- **`verify_keccak` with pending weights** (`KS`; `verifyKeccak`'s reads). -/
def verifyKeccakS (logSteps : Nat) (inst output : List FE) : DM KeccakOut := do
  let packLog := logSteps - 4
  let rLow := inst.take 4
  let segment ← samples segmentBits
  let lanePoint ← samples laneBits
  let committed ← readE
  let first := keccakFirstClaim inst segment lanePoint output committed
  let claimS ← keccakLayersGS gkrDepth gkrSegments logSteps (List.range gkrDepth) (SClaim.ofClaim first)
  let claim := claimS.toClaim
  let (slot, weights, value) ← keccakOpen logSteps first 1 (gkrSegments - 1) committed
  let word ← readE
  require (weights.headD 0 * word == value)
  let (low, value) ← sumcheck claim.value 3 (List.replicate 4 none)
  let (slot', weights', value) ← keccakOpen logSteps claim 0 gkrSegments value
  let slices ← readEs kBits
  require (multilinearEval claim.mu low * dot weights' slices == value)
  pure ⟨rLow ++ inst.drop 4 ++ slot, word, low ++ claim.point.take packLog ++ slot', slices⟩

end Lvm
end
-- ===== end of `LvmKeccakSym` =====

/-!
# V_S's typed backend (executable)

**The instance** `TNat`: the word space's regions with their targets (`NReg`: a committed, `KS` or `σ′` region
is an aligned run of commitment words, the `S_flat` region the stream positions, the `PUB` region the header
lanes), the executable `Φ_Q` (B1-K's `PhiQC`, **QLT's constants included**: an operand naming a QLT cell is an entry
on the word `1`, B-DES §1.3, B1-Q's decision), the mini-bus's tables. `TNat.okB` is the decidable shape check the
closed forms below rely on, and the region shape B1-Q's circuit assumes (`LvmQTyped`, assumptions 1–3, 8).

**Closed forms** (B1-V's V-LEV pass on the typed phases; each is the corresponding `LvmTypedSpec` sum, region
by region; equality lemmas are L-C's, `tool/TVCheck.lean` checks them against the brute-force sums):
* `affW`: `regClaim`'s weight, `Σ_reg eq(r_hi, base_hi)·eq(r_lo, X_lo)·eq(X_hi, dst_hi)`: `O(ν)` per region;
* `relayKernF`: `relayKern` by a long-division automaton over the position's bits, high to low, with the
  remainder (`< 17`, the stream lane) as state: `19·17·2` products for any `S_flat` region (the brute-force
  sum is `2^19` terms), plus a two-state comparator for the positions past the stream (`sflatWord`'s identity
  part, B1-Q's convention);
* `virtEF`: `virtE`, the `PUB` region by its multilinear extension at `r_y`, the `1` region by its `eq` weight
  alone (`virtE`'s `QLT` term is `0`: `okB` admits no `QLT` region).

**The phases** (`typedProg`'s order, B1-P's prover follows `LvmTypedVSched.phasesT`): `dZeroT`, `dWiringT`,
`dRelayT`, `dAccT` (A23 at `Φ_Q`: the folded claim is checked by `decideFT`, as `decideF` does), `dMiniT`
(today's bus and table phase at the record's `busDepth`, then the fixed columns natively, `tableCheckR`).

**The decision** `decideProgT`: commit, the typed phases, tape, wire, `KS`, `KS` link, the opening
(`dOpenT`: `C_main`'s claims through `onStackZBN` when `smallT`). `decideFT = decideCoreT ∧ Φ_Q(acc_out)`.

**M′ (lvm2 roll 11, R11-E `S2GM`).** One commitment: `C_rec`'s content (the stream, `σ'`, the `X` rows) is `C_main`'s
stream block `S` (`layout0`); the relayout's point claim is on `S`, `σ'`'s region claim, the `KS` link's `M` and the
mini-bus's seed columns are on `C_main`; there is no `C_rec` cap and no `C_rec` opening.
-/

set_option autoImplicit false

namespace Lvm.TypedV

open Lvm DM
open Lvm.Typed (YSrc xVars yVars)

/-! ## The executable instance -/

/-- A region of the word space with its target: `2^log` words from `base` (aligned); word `base + i` reads
`dst + i` of its source (a `C_main` word for `com`, `ks` and (M′) `sigma`, a stream position for
`sflat`, a header lane for `pub`; unused for `one`; `okB` admits no `qlt` region). -/
structure NReg where
  /-- The first word. -/
  base : Nat
  /-- `log₂` of the size. -/
  log : Nat
  /-- The source. -/
  src : YSrc
  /-- The target of the first word. -/
  dst : Nat
  deriving DecidableEq, Repr, Inhabited

/-- **The executable typed instance** (INT fills it at the refreeze from B1-K's layout and B1-Q's tables). -/
structure TNat where
  /-- The word space's regions (sorted by `base`, disjoint: B1-K's `yregs` with targets). -/
  regs : List NReg
  /-- `Φ_Q` natively (B1-K's `PhiQC cache`), at `κ ‖ r_x ‖ r_y`. -/
  phi : List FE → FE
  /-- The mini-bus's tables (B1-Q's `mbT`). -/
  mbT : List Lvm.M3.Tab

/-- The stream's lanes (the stream block's columns; B1: `C_rec`'s): position `p` is lane `p mod 17`, row `p div 17`. -/
abbrev sLanes : Nat := recStreamCols

/-- The relayout's rounds: the stream block's variables (B1: `C_rec`'s), 14 row bits and 5 column bits
(`LvmTypedSpec.relayRounds`). -/
abbrev relayRoundsN : Nat := 19

/-- A stream position's bits: `17 · 2^14 ≤ 2^19`. -/
abbrev posBits : Nat := 19

/-- The stream block's row bits (`P20.recRowsLog`). -/
abbrev recRowBits : Nat := 14

/-- `Φ_Q`'s variables: 2 selector bits, `x`, `y`. -/
abbrev phiVarsN : Nat := 2 + xVars + yVars

/-- The stream's positions: `17·2^14`. -/
abbrev sPos : Nat := sLanes * 2 ^ recRowBits

/-- The stream block's word of a stream position (B1: `C_rec`'s): column `p mod 17`, row `p div 17`; a position
past the stream (`p ≥ 17·2^14`) is the block's word `p` (B1-Q's convention, `LvmQTyped`: an `S_flat` region of
`2^19` words is a permutation of the block's words). -/
def sflatWord (p : Nat) : Nat := if p < sPos then p % sLanes * 2 ^ recRowBits + p / sLanes else p

/-- The regions of a source. -/
def TNat.regsOf (N : TNat) (s : YSrc) : List NReg := N.regs.filter (·.src == s)

/-- **The shape check** the closed forms rely on: every region aligned (`base`, and the target of `com`, `ks`,
`sigma` and `sflat` regions) and below `2^21`; `com` and `ks` regions inside `C_main` and above `D`'s
`2^22` words (so their claims have no mass on `D`'s tail in the small shape, as roll 7's `colsHiB`) and below
the small shape's room (`7·2^20`); `sigma` likewise (M′: `σ'` is in `C_main`'s stream block); `sflat` within the stream's `17·2^14` positions;
no `QLT` region (B-DES §1.3, B1-Q's `LvmQTyped` assumption 4: `QLT`'s cells are constants of `Φ_Q`); exactly one
`S_flat` region (`2^19` words, positions from 0), one `PUB` region (`2^10` header lanes from lane 0, zero past
them) and one `1` word (B1-Q's assumptions 1, 3, 8); the regions sorted and disjoint. -/
def TNat.okB (N : TNat) (nuMain nuRec : Nat) : Bool :=
  N.regs.all (fun r => r.base % 2 ^ r.log == 0 && decide (r.base + 2 ^ r.log ≤ 2 ^ yVars) &&
    match r.src with
    | .com | .ks => r.dst % 2 ^ r.log == 0 && decide (2 ^ 22 ≤ r.dst) &&
        decide (r.dst + 2 ^ r.log ≤ min (2 ^ nuMain) (7 * 2 ^ 20))
    | .sigma => r.dst % 2 ^ r.log == 0 && decide (2 ^ 22 ≤ r.dst) &&
        decide (r.dst + 2 ^ r.log ≤ min (2 ^ nuMain) (7 * 2 ^ 20))
    | .sflat => r.dst % 2 ^ r.log == 0 && decide (r.dst + 2 ^ r.log ≤ 2 ^ posBits)
    | .pub => r.log == 10 && r.dst == 0
    | .one => r.log == 0
    | .qlt => false) &&
  (N.regsOf .sflat).length == 1 && (N.regsOf .sflat).all (fun r => r.log == posBits && r.dst == 0) &&
  (N.regsOf .pub).length == 1 && (N.regsOf .one).length == 1 &&
  (N.regs.zip N.regs.tail).all fun (a, b) => decide (a.base + 2 ^ a.log ≤ b.base)

/-! ## Closed forms (V-LEV) -/

/-- `eq(a, b)` on one coordinate. -/
@[inline] def eq1 (a : FE) (b : Bool) : FE := if b then a else 1 + a

/-- A region's `eq` weight above its own bits: `eq(r.drop log, base >>> log)`. -/
def hiW (r : List FE) (log base : Nat) : FE := eqAtF (r.drop log) (base >>> log)

/-- **A region claim's weight** (`regClaim`): `X ↦ Σ_reg eq(r, base)_hi · eq(r_lo, X_lo) · eq(X_hi, dst_hi)`
over the regions of `s`, each term's `r`-side factors computed once. -/
def affW (N : TNat) (s : YSrc) (r : List FE) : List FE → FE :=
  let terms := (N.regsOf s).map fun g => (hiW r g.log g.base, r.take g.log, g.log, g.dst >>> g.log)
  fun X => terms.foldl (fun acc t => acc + t.1 * eqEval t.2.1 (X.take t.2.2.1) * eqAtF (X.drop t.2.2.1) t.2.2.2) 0

/-- **The long-division automaton**: `Σ_{i < 2^log, p0 + i < 17·2^14} eq(ρ, i) · eq(rlo, (p0 + i) / 17) ·
eq(rhi, (p0 + i) mod 17)` for `p0` aligned to `2^log` and `p0 + 2^log ≤ 2^19`. The position's `19` bits are read
high to low; the state is the remainder (`< 17`); each bit appends one quotient bit (`q_k`, paired with `rlo_k`;
a quotient bit at `k ≥ 14` is the indicator of `p ≥ 17·2^14` and weighs `0`); a bit below `log` is free and
weighs `eq(ρ_k, ·)`, one above is `p0`'s. -/
def divKern (p0 log : Nat) (ρ rlo rhi : List FE) : FE :=
  let ρa := ρ.toArray
  let ra := rlo.toArray
  let step (V : Array FE) (k : Nat) : Array FE :=
    let free := decide (k < log)
    let bits : List Bool := if free then [false, true] else [p0.testBit k]
    let fac (b q : Bool) : FE :=
      (if free then eq1 (ρa.getD k 0) b else 1) * (if k < recRowBits then eq1 (ra.getD k 0) q else if q then 0 else 1)
    let f00 := fac false false
    let f01 := fac false true
    let f10 := fac true false
    let f11 := fac true true
    (List.range sLanes).foldl (fun W rem =>
      let v := V.getD rem 0
      bits.foldl (fun W b =>
        let t := 2 * rem + (if b then 1 else 0)
        let q := decide (sLanes ≤ t)
        let f := if b then (if q then f11 else f10) else (if q then f01 else f00)
        W.modify (if q then t - sLanes else t) (· + v * f)) W) (Array.replicate sLanes 0)
  let V := (List.range posBits).reverse.foldl step ((Array.replicate sLanes (0 : FE)).set! 0 1)
  (List.range sLanes).foldl (fun acc rem => acc + V.getD rem 0 * eqAtF rhi rem) 0

/-- `Σ_{i < 2^log, i ≥ c} eq(ρ, i)·eq(r, i)`, the bits high to low with two states (equal so far, above). -/
def geKern (c log : Nat) (ρ r : List FE) : FE :=
  let ρa := ρ.toArray
  let ra := r.toArray
  let t (k : Nat) (b : Bool) : FE := eq1 (ρa.getD k 0) b * eq1 (ra.getD k 0) b
  let st := (List.range log).reverse.foldl (fun (st : FE × FE) k =>
    let full := t k false + t k true
    if c.testBit k then (st.1 * t k true, st.2 * full) else (st.1 * t k false, st.2 * full + st.1 * t k true))
    ((1 : FE), (0 : FE))
  st.1 + st.2

/-- **The relayout's kernel** (`relayKern`) at `(r_y, r)`: per `S_flat` region, its `eq` weight above its bits
times the automaton (positions in the stream) plus the identity part (positions past it, the stream block's word
`p`). -/
def relayKernF (N : TNat) (ry r : List FE) : FE :=
  (N.regsOf .sflat).foldl (fun acc g =>
    let ρ := ry.take g.log
    let idp : FE := if g.dst + 2 ^ g.log ≤ sPos then 0
      else eqAtF (r.drop g.log) (g.dst >>> g.log) * geKern (sPos - min sPos g.dst) g.log ρ (r.take g.log)
    acc + hiW ry g.log g.base * (divKern g.dst g.log ρ (r.take recRowBits) (r.drop recRowBits) + idp)) 0

/-- `Σ_{i < 2^log} eq(pt, i) · v(i)` (the multilinear extension of `K` values at an `E` point). -/
def mleK (log : Nat) (v : Nat → FK) (pt : List FE) : FE :=
  let k := eqKernelA (pt.take log)
  (List.range (2 ^ log)).foldl (fun acc i => acc + FE.smulBase (v i) (k.getD i 0)) 0

/-- **The natively computed part of `z̃(r_y)`** (`virtE`): the `PUB` region (header lanes from `dst`, zero past
them), the `1` region (its `eq` weight). `QLT` is not a region (`okB`): its constants are in `Φ_Q`. -/
def virtEF (N : TNat) (pub : Pub) (ry : List FE) : FE :=
  let hdr := pub.hdrLanes.toArray
  N.regs.foldl (fun acc g => match g.src with
    | .pub => acc + hiW ry g.log g.base * mleK g.log (fun i => hdr.getD (g.dst + i) 0) ry
    | .one => acc + hiW ry g.log g.base
    | _ => acc) 0

/-! ## The phases (`typedProg`, read for read) -/

/-- **Zerocheck** (`zeroProg`): `τ`, 20 rounds in equality mode (2 scalars each), `a*, b*, c*`, the final
claim against `a*·b* + c*`. -/
def dZeroT : DM (List FE × FE × FE × FE) := do
  let tau ← samples xVars
  let rf ← sumcheck 0 3 (tau.map some)
  let abc ← readEs 3
  let a := abc.getD 0 0
  let b := abc.getD 1 0
  let c := abc.getD 2 0
  require (rf.2 == a * b + c)
  pure (rf.1, a, b, c)

/-- **Wiring** (`wireProg`): `γ`, 21 rounds (2 scalars each) from `a* + γb* + γ²c*`, the four matrix values,
the four region values (`C_main`'s committed block, `S_flat`, `σ′`, `KS`); the final claim against
`(v_A + γv_B + γ²(v_D + v_W))·(Σ regions + virtE)`. -/
def dWiringT (N : TNat) (pub : Pub) (abc : FE × FE × FE) : DM (List FE × List FE × List FE) := do
  let g ← sampleE
  let rf ← sumcheck (abc.1 + g * abc.2.1 + g * g * abc.2.2) 3 (List.replicate yVars none)
  let vs ← readEs 4
  let rv ← readEs 4
  require (rf.2 == (vs.getD 0 0 + g * vs.getD 1 0 + g * g * (vs.getD 2 0 + vs.getD 3 0)) *
    (sumE rv + virtEF N pub rf.1))
  pure (rf.1, vs, rv)

/-- **The `S_flat` relayout** (`relayProg`): 19 rounds from `v_S`, `v_R`, the final claim against
`kern(r_y, r)·v_R`. -/
def dRelayT (N : TNat) (ry : List FE) (vS : FE) : DM (List FE × FE) := do
  let rf ← sumcheck vS 3 (List.replicate relayRoundsN none)
  let vR ← readE
  require (rf.2 == relayKernF N ry rf.1 * vR)
  pure (rf.1, vR)

/-- **A23 at `Φ_Q`** (`accProgQ`): `κ` (2), `h` (44 coefficients), `t`, the zero scalar; `h(0) = acc_in.y`,
`h(1) = Σ_o eq(κ, o)·v_o`; the folded claim `(line(t), h(t))`, the line from `acc_in.pt` to `κ ‖ r_x ‖ r_y`
(its check is `decideFT`'s). -/
def dAccT (pub : Pub) (rxy vs : List FE) : DM Acc := do
  let kappa ← samples 2
  let h ← readEs (phiVarsN + 1)
  let t ← sampleE
  let z ← readE
  require (h.headD 0 == pub.accIn.y)
  require (sumE h == dot (eqKernel kappa) vs)
  require (z == 0)
  pure ⟨accLine pub.accIn.pt (kappa ++ rxy) t, polyEval h t⟩

/-- The mini-bus's executable instance: `M3.real` on its tables (the record's `busDepth`, `tableRounds`,
`tableEvals` are the mini-bus's; `KS`'s blocks and links are the record's). -/
def TNat.m3 (N : TNat) (p : Params) : M3 := M3.real p fun _ => N.mbT

/-- **The mini-bus** (`miniBusProg`): the bus at `p.busDepth`, the table sumcheck, then the fixed columns
natively (`tableCheckR`: the pre-A23 check; the mini-bus's fixed columns are not in `Φ_Q`); the evaluations. -/
def dMiniT (p : Params) (m : M3) (tabs : List Lvm.M3.Tab) (pub : Pub) : DM (List (List FE × List FE)) := do
  let alphas ← samples busBits
  let beta ← sampleE
  let (countRoot, point, values) ← verifyGkrGrandProducts p.busDepth
  require (countRoot != 0)
  let leafdec ← readEs p.leafdecReads
  let bus := m.busFinal ⟨alphas, beta, countRoot, point, values, leafdec, pub⟩
  require bus.ok
  let xi ← sampleE
  let tables := m.tables pub
  let nC := (tables.map (·.nConstraints)).sum
  let xiPowers := powers xi (nC + 3)
  let formPowers := xiPowers.drop nC
  let evals ← tableSumcheck p.tableRounds tables bus.forms (xiPowers.take nC) formPowers
    point (dot formPowers bus.totals)
  require (Lvm.M3.tableCheckR (Lvm.M3.sumcheckTabs tabs) evals)
  pure evals

/-- **The record fits the mini-bus** (as `fitsR` for the bus path, without A23's conditions): one
leaf-decomposition scalar, `busDepth = ⌈log₂⌉` of the push leaves in `[1, 22]`, `tableRounds` the tallest
sumcheck table, `tableEvals` the widths' sum, every committed column aligned (`colsFitB`) and, for the small
shape, off `D` (`colsHiB`) and below `7·2^20` (inside the small shape's room). -/
def fitsMiniB (p : Params) (tabs : List Lvm.M3.Tab) : Bool :=
  let st := Lvm.M3.sumcheckTabs tabs
  p.leafdecReads == 1 && p.busDepth == log2Ceil (Lvm.M3.pushLeavesR tabs) && decide (1 ≤ p.busDepth) &&
    decide (p.busDepth ≤ 22) && p.tableRounds == (st.map (·.τ)).foldl max 0 &&
    p.tableEvals == (st.map (·.w)).sum && Lvm.M3.colsFitB p tabs && Lvm.M3.colsHiB tabs &&
    tabs.all fun t => t.cols.all fun c => match c with
      | .com rec off => rec || decide (off + 2 ^ t.τ ≤ 7 * 2 ^ 20)
      | .fix _ _ => true

/-- **The typed phases' claims** (`typedClaims`' order), tail `0` (`okB`: off `D`): the relayout's point claim (on
the stream block `S`, M′) and `σ′`'s, the committed block's and the `KS` aliases'; all on `C_main` (M′, `S2GM`).
Each region claim is one claim on the whole stack. -/
def typedClaimsN (N : TNat) (p : Params) (ry rv rr : List FE) (vR : FE) : List (Com × BlockClaim × FE) :=
  [(.main, BlockClaim.point ⟨p.nuRec, (layout0 p).s⟩ rr vR, 0),
   (.main, ⟨⟨p.nuMain, 0⟩, affW N .sigma ry, rv.getD 2 0⟩, 0),
   (.main, ⟨⟨p.nuMain, 0⟩, affW N .com ry, rv.getD 0 0⟩, 0),
   (.main, ⟨⟨p.nuMain, 0⟩, affW N .ks ry, rv.getD 3 0⟩, 0)]

/-! ## The two shapes at physical ν -/

/-- The relocated regions of the small shape at physical `ν` (logical `ν − 1`): `D_l`'s live `2^18` rows, then
the `2^20` blocks above `D` (big block `4 + j`, small `1 + j`, `j < 2^(ν−21) − 1`). `regionsN 24` is roll 7's
roll 7's `Shape.regions`; at ν = 23 (B1) the blocks are three, `Shape.regions` (`regionsN_23`). -/
def regionsN (nu : Nat) : List (Nat × Nat × Nat) :=
  ((List.range 4).map fun l => (18, l * 2 ^ 20, l * 2 ^ 18)) ++
    ((List.range (2 ^ (nu - 21) - 1)).map fun j => (20, (4 + j) * 2 ^ 20, (1 + j) * 2 ^ 20))

/-- `relocF` at physical `ν`. -/
def relocN (nu : Nat) (x : List FE) (r : Nat × Nat × Nat) : List FE :=
  (x.tail ++ List.replicate (nu - 1) 0).take r.1 ++ selectorPoint (r.2.1 >>> r.1) (nu - r.1)

/-- `onStackZB` at physical `ν`: a big-stack block claim on the small physical stack, its tail given. -/
def onStackZBN (nu : Nat) (c : BlockClaim) (t : FE) : StackClaim :=
  (fun x => (1 - x.headD 0) * (((regionsN nu).filter (Shape.meets c.block)).map fun r =>
      (⟨r.1, r.2.2⟩ : Placement).eqAbove x.tail * c.onStack.1 (relocN nu x r)).sum,
    c.value - t)

/-- The spec side's regions are `regionsN 23` (B1: `CMain.nu20 = 23`; roll 7's were `regionsN 24`). -/
theorem regionsN_23 : regionsN 23 = Shape.regions := rfl

/-- The spec side's relocation is `relocN 23`. -/
theorem relocN_23 : relocN 23 = Shape.relocF := rfl

/-- The physical ν of B1's `C_main` (B1-G0: ν = 23, both shapes). -/
abbrev nuT : Nat := 23

/-- **The shape bit at ν = 23** (B1-G0 decision 2): `P20`'s record at physical ν = 23 and `n ≤ 2^18` (stride 2,
logical ν = 22 on the even words); stride 1 above. -/
def smallT (p : Params) (pub : Pub) : Bool :=
  p.logN == 20 && p.nuMain == nuT && decide (pub.n ≤ 2 ^ 18)

/-- **The opening in both shapes** (M′, `S2GM`: one commitment): `C_main`'s claims, through `onStackZBN p.nuMain`
when small. A claim on `C_rec` (none is made: `typedClaimsN`, the `KS` link and the mini-bus claim on `C_main`
only) is rejected, not dropped. -/
def dOpenT (p : Params) (s : Bool) (claims : List (Com × BlockClaim × FE)) : DM Unit := do
  require (claims.all (·.1 == .main))
  let cm := (claims.filter (·.1 == .main)).map (·.2)
  verifyStackedOpening p.mainLevels p.nuMain
    (if s then cm.map fun e => onStackZBN p.nuMain e.1 e.2 else cm.map (·.1.onStack)) false p.grind p.mainOod

/-! ## The decision -/

/-- **The typed phases** (`typedProg`): zerocheck, wiring, relayout, A23, the mini-bus; the folded
accumulator and the claims (typed first, then the mini-bus's table claims). -/
def dTypedT (p : Params) (N : TNat) (m : M3) (pub : Pub) :
    DM (Acc × List (Com × BlockClaim × FE) × List (List FE × List FE)) := do
  let z ← dZeroT
  let w ← dWiringT N pub z.2
  let r ← dRelayT N w.1 (w.2.2.getD 1 0)
  let acc ← dAccT pub (z.1 ++ w.1) w.2.1
  let evals ← dMiniT p m N.mbT pub
  pure (acc, typedClaimsN N p w.1 w.2.2 r.1 r.2, evals)

/-- **The typed decision program**: commit, the typed phases, tape, wire, `KS`, `KS` link, the openings
(`C_main`'s claims on the small stack when `smallT`); its value is the folded accumulator. The Keccak phases
and their claims are `decideProg`'s (`dClaimsZ` with no bus claims and the mini-bus's evaluations). -/
def decideProgT (p : Params) (N : TNat) (vk c : Vector UInt8 32) : DM Acc := do
  let sig ← read
  let pub := pubOf vk c sig
  let m := N.m3 p
  -- 1] commit (M′: `C_main`'s cap alone)
  skip (nodeBytes * 2 ^ (p.level ⟨.main, 0⟩).cap)
  -- 2] the typed phases
  let (acc, tcl, evals) ← dTypedT p N m pub
  -- 3] the tape, the wire
  let tp ← dTape p.logN
  dRange p pub
  let (wo, rcs) ← Shape.dWireC p pub tp.claim
  -- 4] KS
  let rk ← samples p.ksLog
  let vks ← readEs lanes
  let kko ← verifyKeccak p.ksLog rk vks
  let kring ← ringSwitch kko.slicePoint kko.slices
  let ksClaims := keccakClaims m.ksBlock kko kring
  -- 5] KS link
  let kchal ← samples (p.ksLog + laneBits)
  let kshift ← sumcheck (m.ksShiftTarget kchal) 3 (List.replicate p.ksLog none)
  let kvals ← readEs 4
  let (okK, kLinkClaims) := m.ksLink ⟨kchal, kshift, kvals, rk, pub⟩
  require okK
  -- 6] the openings
  dOpenT p (smallT p pub) (tcl ++ Shape.dClaimsZ m p pub [] evals tp wo rcs rk vks ksClaims kLinkClaims)
  pure acc

/-- **`decideProgT` with pending Keccak weights** (R10): the tape and `KS` through `dTapeS` and `verifyKeccakS`
(`LvmKeccakSym`), the same program (`decideProgTS_eq`). `decideFT` runs it. (M′ `S2GM`, R11-N's merge: one root
skip, as `decideProgT`.) -/
def decideProgTS (p : Params) (N : TNat) (vk c : Vector UInt8 32) : DM Acc := do
  let sig ← read
  let pub := pubOf vk c sig
  let m := N.m3 p
  skip (nodeBytes * 2 ^ (p.level ⟨.main, 0⟩).cap)
  let (acc, tcl, evals) ← dTypedT p N m pub
  let tp ← dTapeS p.logN
  dRange p pub
  let (wo, rcs) ← Shape.dWireC p pub tp.claim
  let rk ← samples p.ksLog
  let vks ← readEs lanes
  let kko ← verifyKeccakS p.ksLog rk vks
  let kring ← ringSwitch kko.slicePoint kko.slices
  let ksClaims := keccakClaims m.ksBlock kko kring
  let kchal ← samples (p.ksLog + laneBits)
  let kshift ← sumcheck (m.ksShiftTarget kchal) 3 (List.replicate p.ksLog none)
  let kvals ← readEs 4
  let (okK, kLinkClaims) := m.ksLink ⟨kchal, kshift, kvals, rk, pub⟩
  require okK
  dOpenT p (smallT p pub) (tcl ++ Shape.dClaimsZ m p pub [] evals tp wo rcs rk vks ksClaims kLinkClaims)
  pure acc

/-- **`decideCoreT`**: every check of the typed program held and it read `Σ` to the end. -/
def decideCoreT (p : Params) (N : TNat) (vk c : Vector UInt8 32) (sig : ByteArray) : Bool :=
  let (_, s) := (decideProgT p N vk c).runOn sig
  s.ok && s.ent == sig.size && s.msg == 0

/-- **`F` of the typed backend**: `decideCoreT` and the folded claim at `Φ_Q` (`N.phi`, the one executable
evaluation of the wiring), from one run. -/
def decideFT (p : Params) (N : TNat) (vk c : Vector UInt8 32) (sig : ByteArray) : Bool :=
  let (a, s) := (decideProgTS p N vk c).runOn sig
  (s.ok && s.ent == sig.size && s.msg == 0) && N.phi a.pt == a.y

end Lvm.TypedV

end

-- New for lvm2 (roll 8 = B1, B1-IX): the B program's static data from its typed layout. The frozen placements
-- (`TFrz`: the word space's regions with their `C_main`/`C_rec` targets, the mini-bus's column words) give B1-Q's
-- `TData` (the circuit's) and B1-V's `TNat` (V_S's); `frzOf` computes them from a layout (the generator,
-- `qasm genb`, writes them as data, `LvmQAsmDataB20`/`B8`).

/-!
# The B program's static data

* **Targets** (B1-IX's layout of `C_main`, `layout0`): the committed region `[0, 2^comLog)` of the word space is
  `C_main`'s typed region `T` from `(layout0 p).t`; a `KS` alias region (`inRegs`' `xs` column `l`, `ys` lane `l`,
  `md` word `l`) is its `C_main` run (`ksDst`: `X_l` from row 0, `KS` lane `l` from the split, lane `l`'s last trace
  row; M′: `X_l` is the stream block's column `l` from the split, `xCol`); `σ′`'s region is the stream block's column
17 from row 0 (`sCol p 17`, a `C_main` word); `S_flat`'s is the stream from position 0; `PUB`'s the header
  from lane 0.
* **The mini-bus's columns** sit past the fixed blocks (`(layout0 p).freeLo`), largest first, aligned (`mbPlace`):
  the read tables' count columns and the seeds' finalize columns; the read tables' address and value columns are the
  layout's words of `capTpl`'s cells (`mbW`).
* **`tdataOf C F`** (the circuit's `TData`) and **`tnatOf C lay F c`** (V_S's `TNat`, `Φ_Q` = `PhiQC c`) read one
  `TFrz`, so the circuit and V_S see the same regions and tables.
-/

set_option autoImplicit false

namespace Lvm.QTyped

open Lvm Lvm.Loop Lvm.QAsm Lvm.Typed
open Lvm.M3 (Tab pushLeavesR sumcheckTabs)

/-- **The frozen placements** of the B program's static data. -/
structure TFrz where
  /-- The committed regions (word space → `C_main`). -/
  com : List TReg
  /-- The `KS` alias regions (word space → `C_main`'s `KS` blocks). -/
  ks : List TReg
  /-- `σ′`'s regions (word space → `C_main`: M′, the stream block's column 17). -/
  sig : List TReg
  /-- `S_flat`'s base in the word space. -/
  sflat : Nat
  /-- `PUB`'s base. -/
  pub : Nat
  /-- The word `1`. -/
  one : Nat
  /-- The `C_main` word of each `K` cell a read table reads (`capTpl`'s address and result cells at iteration 0). -/
  mbW : List (Nat × Nat)
  /-- The seeds' finalize columns (`C_main` words). -/
  mbFin : List Nat
  /-- The read tables' count columns (`C_main` words). -/
  mbCnt : List Nat
  deriving Repr, Inhabited, DecidableEq

/-- The `C_main` word of a read table's cell. -/
def TFrz.wordK (F : TFrz) (n : Nat) : Nat := ((F.mbW.find? (·.1 == n)).map (·.2)).getD 0

/-- **The mini-bus's tables** at the frozen placements (B1-Q's `mbT`). -/
def mbTOf (C : QCfg) (F : TFrz) : List Tab :=
  mbT C F.wordK (fun k => (false, F.mbFin.getD k 0)) (fun k => F.mbCnt.getD k 0)

/-- **The circuit's static data** at the frozen placements (QLT's cells are constants of `Φ_Q`: no region). -/
def tdataOf (C : QCfg) (F : TFrz) : TData :=
  let ts := mbTOf C F
  ⟨F.com, F.ks, F.sig, F.sflat, F.pub, F.one, none, ts.map Tab.shape, (ts.map (·.τ)).foldl max 0, mbFixOf C,
    log2Ceil (pushLeavesR ts)⟩

/-- The target of a word-space region of base `b` (the frozen `com`, `ks`, `σ′` regions; `0` for the others). -/
def TFrz.dst (F : TFrz) (b : Nat) : Nat :=
  (((F.com ++ F.ks ++ F.sig).find? (·.base == b)).map (·.off)).getD 0

/-- **V_S's regions**: the layout's, with the frozen targets. -/
def nregsOf (lay : Typed.Lay) (F : TFrz) : List TypedV.NReg := lay.yregs.map fun y => ⟨y.base, y.log, y.src, F.dst y.base⟩

/-- The executable regions are the layout's (`TypedV.TNat.layOk`, restated here so that V's instance does not import the
specification; `layOkN_eq` in `LvmSubmissionST`). -/
def layOkN (N : TypedV.TNat) (lay : Typed.Lay) : Bool :=
  lay.yregs == N.regs.map fun r ↦ (⟨r.base, r.log, r.src⟩ : YReg)

/-- **V_S's typed instance** on a layout, the frozen placements and an evaluator cache. -/
def tnatOf (C : QCfg) (lay : Typed.Lay) (F : TFrz) (c : PhiCache) : TypedV.TNat := ⟨nregsOf lay F, PhiQC c, mbTOf C F⟩

/-! ## The placements of a layout (the generator) -/

/-- The `C_main` word of `KS`'s output lane `l`'s row 0: slot `50 + l` of the `KS` block up to S2GT; at stage `3`
(S2GU, lvm2 U-TAPE) lane `l` of the `Y` block (`(layout0 p).ks` holds the `Y` block there). -/
def ksYCol (p : Params) (l : Nat) : Nat :=
  if p.stage = 3 then (layout0 p).ks + 2 ^ p.ksLog * l else (layout0 p).ks + 2 ^ p.ksLog * (50 + l)

/-- The `C_main` word of the `KS` alias region from input cell `lo` (`inRegs`' entries). -/
def ksDst (C : QCfg) (lo : Nat) : Nat :=
  let p := C.p
  if lo < ysB C then Lvm.xCol p ((lo - xsB C) / 2 ^ 9) + (lo - xsB C) % 2 ^ 9
  else if lo < mdB C then ksYCol p ((lo - ysB C) / 2 ^ ysLog C) + ysRow0 C + (lo - ysB C) % 2 ^ ysLog C
  else ksYCol p (lo - mdB C) + (spongeBlocks p - 1)

/-- The `C_main` word of lane `l`'s row 0 of a lane-split `KS` alias region from input cell `lo` (`xs`: `X_l`;
`ys`: `KS` output lane `l` from the split). -/
def ksDstL (C : QCfg) (lo l : Nat) : Nat :=
  let p := C.p
  if lo < ysB C then Lvm.xCol p l else ksYCol p l + ysRow0 C

/-- Offsets for items of log-heights `items`, largest first (stable), aligned, from `lo` (by item index). -/
def mbPlace (items : List Nat) (lo : Nat) : List Nat := Id.run do
  let sorted := items.zipIdx.mergeSort fun a b => decide (b.1 ≤ a.1)
  let top := (sorted.head?.map (·.1)).getD 0
  let mut off := (lo + 2 ^ top - 1) / 2 ^ top * 2 ^ top
  let mut out := Array.replicate items.length 0
  for (τ, i) in sorted do
    out := out.set! i off
    off := off + 2 ^ τ
  return out.toList

/-- The read tables' `(block, row)`s and their log-heights. -/
def readRowsOf (C : QCfg) : List ((Nat × Nat) × Nat) :=
  let Q := qlinkProg C
  (capReadRows Q).map fun x => (x, (Q.blk x.1).lsize)

/-- **The placements of a layout** (`qasm genb`). -/
def frzOf (C : QCfg) (lay : Typed.Lay) : TFrz :=
  let p := C.p
  let L := layout0 p
  let ins := (inRegs C).zip lay.inp
  let reg (e : (ℕ × ℕ × YSrc) × DReg) (dst : Nat) : TReg := ⟨e.2.bases.headD 0, Typed.clog2 (e.1.2.1 - e.1.1), dst⟩
  let comLog := (lay.yregs.headD default).log
  let Q := qlinkProg C
  let rr := readRowsOf C
  let nSeed := (mbBlocks p).length
  let offs := mbPlace (rr.map (·.2) ++ List.replicate nSeed mbBlk) L.freeLo
  { com := [⟨0, comLog, L.t⟩]
    ks := (ins.filter (·.1.2.2 == .ks)).flatMap fun e =>
      if e.2.lanes ≤ 1 then [reg e (ksDst C e.1.1)]
      else (List.range e.2.lanes).map fun l =>
        ⟨e.2.laneBases.getD l 0, Typed.clog2 (e.2.n / e.2.lanes), ksDstL C e.1.1 l⟩
    sig := (ins.filter (·.1.2.2 == .sigma)).map fun e => reg e (Lvm.sCol p recStreamCols)
    sflat := ((ins.find? (·.1.2.2 == .sflat)).map (·.2.bases.headD 0)).getD 0
    pub := ((ins.find? (·.1.2.2 == .pub)).map (·.2.bases.headD 0)).getD 0
    one := lay.one
    mbW := rr.flatMap fun x =>
      [(adrCell Q x.1.1 x.1.2 0, L.t + lay.wordK (adrCell Q x.1.1 x.1.2 0)),
       (resCell Q x.1.1 x.1.2 0, L.t + lay.wordK (resCell Q x.1.1 x.1.2 0))]
    mbFin := offs.drop rr.length
    mbCnt := offs.take rr.length }

/-- The words the mini-bus's columns occupy past `freeLo` (their end). -/
def mbTop (C : QCfg) (F : TFrz) : Nat :=
  let rr := readRowsOf C
  ((rr.zip F.mbCnt).map (fun (x : ((Nat × Nat) × Nat) × Nat) => x.2 + 2 ^ x.1.2) ++
    F.mbFin.map (· + 2 ^ mbBlk)).foldl max (layout0 C.p).freeLo

end Lvm.QTyped

end

-- New for lvm2 (roll 8 = B1, B1-IX): the B program's one-pass builder, the typed static guard and its facts, generic
-- in the configuration (split out of `LvmQTypedInst` so that `P8`'s instance, `LvmQTypedInst8`, does not import
-- `P20`'s closed constants: every executable initialises the closed constants of the modules it imports).

-- (GOLF2: 16 declarations that `certified` does not use moved verbatim to `LvmE2VWidthsFOff`, outside its import closure.)

-- ===== merged from `LvmFinSegs` (GOLF module merge: `LvmFinSegs.lean` is now a stub importing `LvmQTypedGuard`) =====
section
-- Split out of `LvmFinStatic` (lvm2 roll 8, B1-IX): QL's one-pass program check (`segsOkF`, `segsOkF_eq`), generic
-- in the program, so that the typed path's static guard (`LvmQTypedInst`) reads it without importing the bus
-- program's closed constants.

set_option autoImplicit false

namespace Lvm.Fin

open Lvm Lvm.Loop Lvm.Loop.Build

/-! ## The program check in one pass per block (adapted from WP-16a-QFX's uncommitted
`LvmQAsmFactsFast`): `blockOkAt` recomputes a row's rank (a prefix of the template) per row, quadratic
in the template (6.3 s natively at `P20`); `rowsOkF` advances a pointer, with the block's widths
computed once. -/

/-- A block's rows from the pointer `c` on (the pointer advanced past each row). -/
def rowsOkF (dims : List Nat) (tw : Ty → Nat) : Ptr → List Row → Bool
  | _, [] => true
  | c, r :: rs => rowOkC c.at dims tw r && rowsOkF dims tw (c.adv [.row r]) rs

/-- The widths `k`, `e` as a function of the memory (built inside the per-row check: the compiler
must not re-evaluate `B.tw` per operand). -/
def twKE (k e : Nat) : Ty → Nat
  | .K => k
  | .E => e

/-- A block's rows with the widths passed as numbers (evaluated once, at the call). -/
def rowsOkKE (dims : List Nat) (k e : Nat) : Ptr → List Row → Bool
  | _, [] => true
  | c, r :: rs => rowOkC c.at dims (twKE k e) r && rowsOkKE dims k e (c.adv [.row r]) rs

theorem rowsOkKE_eq (dims : List Nat) (k e : Nat) : ∀ (c : Ptr) (rs : List Row),
    rowsOkKE dims k e c rs = rowsOkF dims (twKE k e) c rs
  | _, [] => rfl
  | c, r :: rs => by rw [rowsOkKE, rowsOkF, rowsOkKE_eq dims k e _ rs]

theorem twKE_tw (B : Block) : twKE (B.tw .K) (B.tw .E) = B.tw := by
  funext τ; cases τ <;> rfl

/-- `blockOkAt` in one pass. -/
def blockOkF (p : Ptr) (B : Block) : Bool := rowsOkKE B.dims (B.tw .K) (B.tw .E) p B.tpl

/-- `segsOk` with `blockOkF`. -/
def segsOkF : Ptr → List Seg → Bool
  | _, [] => true
  | p, .row r :: δ => rowOkC p.at [] (fun _ => 0) r && segsOkF (p.adv [.row r]) δ
  | p, .blk B :: δ => blockOkF p B && segsOkF (p.adv [.blk B]) δ

theorem adv_row_at (c : Ptr) (r : Row) (τ : Ty) : (c.adv [.row r]).at τ = c.at τ + r.w τ := by
  cases τ <;> simp [Ptr.adv, Ptr.at, segsW, Seg.w]

theorem rowsOkF_eq (dims : List Nat) (tw : Ty → Nat) : ∀ (c : Ptr) (rs : List Row),
    rowsOkF dims tw c rs = (List.range rs.length).all fun t =>
      rowOkC (fun τ => c.at τ + ((rs.take t).map (Row.w τ)).sum) dims tw (rs.getD t default)
  | c, [] => by simp [rowsOkF]
  | c, r :: rs => by
    rw [rowsOkF, rowsOkF_eq dims tw _ rs, List.length_cons, List.range_succ_eq_map, List.all_cons,
      List.all_map]
    have h0 : (fun τ => c.at τ + (((r :: rs).take 0).map (Row.w τ)).sum) = c.at := by
      funext τ; simp
    have h1 : ∀ t, (fun τ => c.at τ + (((r :: rs).take (t + 1)).map (Row.w τ)).sum) =
        fun τ => (c.adv [.row r]).at τ + ((rs.take t).map (Row.w τ)).sum := fun t => by
      funext τ; rw [adv_row_at]; simp [Nat.add_assoc]
    simp only [h0, List.getD_cons_zero, Function.comp_def, h1, List.getD_cons_succ]

theorem blockOkF_eq (p : Ptr) (B : Block) : blockOkF p B = blockOkAt p B := by
  rw [blockOkF, rowsOkKE_eq, twKE_tw, rowsOkF_eq]; rfl

theorem segsOkF_eq : ∀ (p : Ptr) (δ : List Seg), segsOkF p δ = segsOk p δ
  | _, [] => rfl
  | p, .row r :: δ => by rw [segsOkF, segsOk, segsOkF_eq _ δ]
  | p, .blk B :: δ => by rw [segsOkF, segsOk, segsOkF_eq _ δ, blockOkF_eq]

end Lvm.Fin
end
-- ===== end of `LvmFinSegs` =====

-- ===== merged from `LvmQTypedSCache` (GOLF module merge: `LvmQTypedSCache.lean` is now a stub importing `LvmQTypedGuard`) =====
section
-- New for lvm2 (roll 8 = B1, B1-IX-S): the typed V_S's start-up. `Φ_Q`'s entries tabulated once (`EntTab`), read
-- by the class derivation and by the class check: one enumeration instead of two.

/-!
# One table of the entries

`EntTab.of G`: every row's entries at every iteration (`FLF`'s), as arrays: `rows[b][t][jf]`, `aux[k][r][j]`.
`EntTab.get`: a lookup, else the entries (`EntTab.get_of`: it *is* the entry function, at every row and
iteration). The derivation (`deriveTermsG`) and the check (`checkTermsGA`) both read it.
-/

set_option autoImplicit false

namespace Lvm.Typed.K

open Lvm.Loop

/-- A function of three indices tabulated on `i < n`, `j < m i`, `l < k i j`. -/
def tab3 {α : Type} (n : ℕ) (m : ℕ → ℕ) (k : ℕ → ℕ → ℕ) (f : ℕ → ℕ → ℕ → α) : Array (Array (Array α)) :=
  (Array.range n).map fun i ↦ (Array.range (m i)).map fun j ↦ (Array.range (k i j)).map fun l ↦ f i j l

/-- A lookup in a three-index table, else `d ()`. -/
def look3 {α : Type} (A : Array (Array (Array α))) (i j l : ℕ) (d : Unit → α) : α :=
  match (A[i]?.bind (·[j]?)).bind (·[l]?) with
  | some x => x
  | none => d ()

/-- **Every row's entries at every iteration**, as arrays. -/
structure EntTab where
  /-- `rows[b][t][jf]`: template row `t` of block `b`. -/
  rows : Array (Array (Array (Array Ent)))
  /-- `aux[k][r][j]`: row `r` of auxiliary block `k`. -/
  aux : Array (Array (Array (Array Ent)))

/-- **The table of `FLF`'s entries.** -/
def EntTab.of (G : FLF) : EntTab :=
  ⟨tab3 G.F.qb.size (fun b ↦ (G.F.tpls.getD b #[]).size) (fun b t ↦ 2 ^ G.F.srcL (.row b t))
      (fun b t jf ↦ (G.srcEnts (.row b t) jf).toArray),
    tab3 G.F.lay.aux.length (fun k ↦ (G.F.lay.aux.getD k default).rows.length) (fun k r ↦ 2 ^ G.F.srcL (.aux k r))
      (fun k r j ↦ (G.srcEnts (.aux k r) j).toArray)⟩

/-- A row's entries at an iteration, from the table (else computed). -/
def EntTab.get (E : EntTab) (G : FLF) : TSrc → ℕ → Array Ent
  | .row b t, jf => look3 E.rows b t jf fun _ ↦ (G.srcEnts (.row b t) jf).toArray
  | .aux k r, j => look3 E.aux k r j fun _ ↦ (G.srcEnts (.aux k r) j).toArray

/-- **The terms and their check on one table** (`G = FLF.ofLay Q lay`): `(terms, check)`. -/
def termsChecked (G : FLF) : Array CTerm × Bool :=
  let ea := (EntTab.of G).get G
  let ts := deriveTermsG ea G.F
  (ts, checkTermsGA ea CTerm.atF ts)

end Lvm.Typed.K
end
-- ===== end of `LvmQTypedSCache` =====

/-!
# The typed static guard, generic in the configuration

The B program's one-pass builder (`qprogBF`, V-PERF's phases 4–7 with `wireGadgetF`), the mini-bus read tables' fit
(`mbFitB`, `mbFitBF`), the typed static guard (`staticOkTC`, `staticOkTS`, `staticOkTOf`) and the facts it gives
(`StaticFactsT`, `staticFactsTC`/`TS`/`TOf`), the cache of a term array (`cacheOfTerms`). The instances are
`LvmQTypedInst` (`P20`, the badge's) and `LvmQTypedInst8` (`P8`); this module has no closed constants of either.
-/

set_option autoImplicit false

namespace Lvm.QTyped

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QAsm Lvm.Typed
open Lvm.M3 (Tab pushLeavesR)

/-! ## The B program's segments in one pass (V-PERF's phases 4–7) -/

section
open Lvm.Har Lvm.Loop.QRing Lvm.Q1

/-- QW's `wireGadget` with V-PERF's `loopF` (its text otherwise; B1-IX-S: `loop`'s ranks are quadratic in its
template, and the wiring's glue templates are long: 3.7 s of the builder's 4.5 s at P20 [measured]). -/
def wireGadgetF (P qw : Nat) (cv : Nat → Cell) (mb sb : List Cell) (b : Cell) (zE : Nat) : BM Lvm.Q1.WireOut :=
  let w := P + 5
  let D := Nat.log2 (2 * w - 1)
  let G := Lvm.Q1.preW P (fun j => gkS (cv j)) (mb.map gkS) (sb.map gkS) (gkS b) 0
  VF.loopF [] (tplOf G.2) >>= fun pre =>
  scGadget D 2 qw .plain (G.1.target.gkCell pre) >>= fun sc =>
  let σ := (List.range w).map fun i => sc.cell 2 i
  let H := Lvm.Q1.postW P (qw + 15 * w) (fun j => gkS (cv j)) (mb.map gkS) (σ.map gkS)
    (G.1.lt.map (Src.gkOut pre)) (G.1.z.gkOut pre) (G.1.one.gkOut pre) (gkS (sc.cell 5 (w - 1))) (gkS b) 0
  VF.loopF [] (tplOf H.2) >>= fun post =>
  scGadget 1 2 (qw + 15 * w + 3) .plain (H.1.gkCell post) >>= fun sl =>
  let τ := (List.range 2).map fun i => sl.cell 2 i
  VF.loopF [] (tplOf (Lvm.Q1.slotW (qw + 15 * w + 33) (G.1.om.map (Src.gkOut pre)) (τ.map gkS) (G.1.z.gkOut pre)
    (G.1.one.gkOut pre) (gkS (sl.cell 5 1)) (gkS b) 0).2) >>= fun _ =>
  ringG (qw + 15 * w + 225) (qw + 15 * w + 33) zE >>= fun rg =>
  pure ⟨σ, H.1.gkCell post, τ, rg⟩

/-- V-PERF's `phases47F` with `wireGadgetF`. -/
def phases47S (C : QCfg) : BM Lvm.Har.P47Out := do
  let g := kc (pbB C)
  let p := C.p
  let r ← Lvm.Har.loadEs (QAsm.clog2 p.logN) (Lvm.Har.aLane p 0) 9
  let v ← Lvm.Har.loadEs 5 (Lvm.Har.aLane p 1) 3
  let tp ← VF.tapeGadgetF (p.logN - 5) (Lvm.Har.aLane p 2) (fun i => r.cell 0 i) (fun l => v.cell 0 l) g
  let z ← const .E 0 (kc 0)
  let one ← const .E 1 (kc 0)
  let mb ← Lvm.Har.borrow ((sigIn C).bn + 2) one.n p.logN
  let wo ← wireGadgetF (p.logN - 5) (Lvm.Har.aLane p 3) tp.cv mb (Lvm.Har.sbCells C) g z.n
  let rk ← Lvm.Har.loadEs (QAsm.clog2 p.ksLog) (Lvm.Har.aLane p 4) 9
  let vk ← Lvm.Har.loadEs 5 (Lvm.Har.aLane p 5) 3
  let kko ← VF.gkrGadgetF (p.ksLog - 4) (Lvm.Har.aLane p 6) (fun i => rk.cell 0 i) (fun l => vk.cell 0 l) g
  Lvm.Q1.ksLinkGadget p (QAsm.clog2 p.ksLog) (Lvm.Har.aLane p 7) g
  pure ⟨(List.range p.logN).map (r.cell 0), (List.range 25).map (v.cell 0), tp, mb, wo,
    (List.range p.ksLog).map (rk.cell 0), (List.range 25).map (vk.cell 0), kko⟩

end

/-- The B program's segments with V-PERF's linear-time phases 4–7 (`wireGadgetF`: B1-IX-S). -/
def qprogBF (C : QCfg) (T : TData) : BM Unit := do
  Lvm.QLink.qlink C.p (lay C)
  let _ ← Lvm.QSig.qsig (sigIn C)
  phases47S C >>= qarithB C T

/-! ## The layout's fit of the mini-bus's read tables -/

/-- **`MbFit`, decided** on a word map `wk` of `K` cells (`C_main` words). -/
def mbFitBW (C : QCfg) (wk : Nat → Nat) : Bool :=
  let Q := qlinkProg C
  (capReadRows Q).all fun x =>
    (List.range (2 ^ (Q.blk x.1).lsize)).all fun jf =>
      wk (adrCell Q x.1 x.2 jf) == wk (adrCell Q x.1 x.2 0) + jf &&
        wk (resCell Q x.1 x.2 jf) == wk (resCell Q x.1 x.2 0) + jf

/-- **`MbFit`, decided** on the layout's words (`C_main` words from `T`'s offset). -/
def mbFitB (C : QCfg) (lay : Typed.Lay) : Bool := mbFitBW C fun n => (layout0 C.p).t + lay.wordK n

/-- `mbFitB` on the layout's array caches (B1-IX-S: `K.FL.wordK`'s owner is a binary search, `Lay.wordK`'s a scan of
the blocks; `mbFitBF_eq` on a checked layout). -/
def mbFitBF (C : QCfg) (Q : Program) (lay : Typed.Lay) : Bool :=
  let t := (layout0 C.p).t
  let F := K.FL.ofLay Q lay
  mbFitBW C fun n => t + F.wordK n

theorem mbFitBF_eq (C : QCfg) (Q : Program) (lay : Typed.Lay) (hlay : lay.Ok Q) : mbFitBF C Q lay = mbFitB C lay := by
  unfold mbFitBF mbFitB
  simp only [K.fl_wordK Q lay hlay]

theorem mbFit_of (C : QCfg) (lay : Typed.Lay) (h : mbFitB C lay = true) :
    MbFit C fun n => (layout0 C.p).t + lay.wordK n := by
  intro x hx jf hjf
  simp only [mbFitB, mbFitBW, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  exact h x hx jf hjf

/-! ## The static guard -/

/-- **The facts the typed guard gives**, in their consumers' forms. -/
structure StaticFactsT (C : QCfg) (T : TData) (F : TFrz) (Q : Program) (lay : Typed.Lay) (c : PhiCache)
    (N : TypedV.TNat) : Prop where
  /-- `typed_sound`'s `hwf`. -/
  wf : Q.wf = true
  /-- `typed_sound`'s `hlay`, `PhiQC_eq`'s `hlay`. -/
  hlay : lay.Ok Q
  /-- `PhiQC_eq`'s `hc`. -/
  cache : c.okB Q lay = true
  /-- V_S's region check (B1-V's closed forms). -/
  regs : N.okB C.p.nuMain C.p.nuRec = true
  /-- V_S's regions are the layout's (`TNat.layOk`, `layOkN_eq`; `src?_inst`). -/
  hlayOk : layOkN N lay = true
  /-- The record is the mini-bus's. -/
  mini : TypedV.fitsMiniB C.p N.mbT = true
  /-- The layout places the read tables' cells consecutively (`MbFit`). -/
  mbFit : MbFit C fun n => (layout0 C.p).t + lay.wordK n
  /-- The frozen read words are the layout's. -/
  mbW : ∀ e ∈ F.mbW, e.2 = (layout0 C.p).t + lay.wordK e.1
  /-- **QLT's cells are the layout's constants** (`typed_sound`'s `Inputs` on QLT, L-D's `NodeSound`). -/
  cst : lay.cst = qltCst C
  /-- `typed_sound`'s `hinj` (`g`-injectivity below the cell bound). -/
  inj : GInj (max (Q.cells .K) (Q.cells .E))
  /-- lvm2 E2F: no `E2` row (the old typed path's `holds_of_wiring`). -/
  noE2 : Typed.NoE2 Q

/-! ## The cache of a term array -/

/-- The cache of a term array (`cacheW`'s form, compiled by the fast `K.compileTF`, which is `K.compileT`:
`K.compileTF_eq`; CTF). -/
def cacheOfTerms (ts : Array CTerm) : PhiCache := ⟨ts.toList, K.compileTF ts⟩

end Lvm.QTyped

end

-- New for lvm2 E2-FT (E2F-C): the fast twins of statement 13's cache (`cacheWX`) and its check (`PhiCacheX.okB`) on
-- roll 11's array caches (`K.FLF`: the layout's words and slots, the writer counts), as roll 11's `cacheT20` /
-- `termsChecked`: the entries of the twin `e2` rows read through `FLF`, not through `Lay`'s list scans.

/-!
# The coordinate-split cache, fast

* **`K.FLF.rowEntsX`**: `FLF.rowEnts` with the `e2` twin rows' entries (`instEntsX`'s, through the caches).
* **`srcEntsXF G s`**: coordinate `s`'s entries (`srcEntsX`'s filter and retag) on `FLF`.
* **`srcEntsXF_eq`**: on a checked layout they are `srcEntsX` (the same entries, so the same check).
* **`deriveTermsXF`**, **`cacheWXF`** (`K.compileTF`), **`PhiCache.okBXF`**, **`PhiCacheX.okBF`**: the cache and the
  check computed on `srcEntsXF`; **`cacheWXF_eq`**, **`okBF_eq`**: equal to `cacheWX`, `PhiCacheX.okB` on a checked
  layout, so `PhiQCX_eq` (statement 13) applies to the fast cache under the fast check (**`PhiQCX_eqF`**).
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop LeanVM.Parameters

namespace K.FL

variable (F : FL)

/-- **`FL.rowEnts` with the `e2` twin rows** (the proof's intermediate: `FLF.rowEntsX` with the writer counts read
from the blocks). -/
def rowEntsX (b t jf : ℕ) : List Ent :=
  let Bq := F.qb.getD b default
  let row := (F.tpls.getD b #[]).getD t default
  let j := unflat Bq.dims jf
  let x := match (F.crA.getD b #[]).getD t none with
    | some r => F.slotR b r jf
    | none => 0
  let arg (k : ℕ) (w : FE) : List (ℕ × FE) :=
    let a := row.args.getD k default
    F.cellEnts a.ty (a.at j) w
  let ck := F.stK.getD b 0 + Bq.tw .K * jf + (F.rkK.getD b #[]).getD t 0
  let ce := F.stE.getD b 0 + Bq.tw .E * jf + (F.rkE.getD b #[]).getD t 0
  let res : List (ℕ × FE) := F.cellEnts row.ty (match row.ty with | .K => ck | .E => ce) 1
  let res1 : List (ℕ × FE) := F.cellEnts .K (ck + 1) 1
  match row.op with
  | .e2 .mul false =>
      tagE 0 x (arg 0 1) ++ tagE 4 x (arg 1 1) ++ tagE 1 x (arg 2 1) ++ tagE 5 x (arg 3 1) ++
      tagE 2 x (arg 4 1) ++ tagE 6 x (arg 5 1) ++ tagE 3 x res ++ tagE 7 x res1
  | .e2 (.lin k k₀ k₁) false =>
      tagE 2 x (arg 0 1 ++ arg 2 (FE.ofK k) ++ [(F.lay.one, FE.ofK k₀)]) ++
      tagE 6 x (arg 1 1 ++ arg 3 (FE.ofK k) ++ [(F.lay.one, FE.ofK k₁)]) ++
      tagE 3 x res ++ tagE 7 x res1
  | .e2 _ true => []
  | _ => F.rowEnts b t jf

end K.FL

namespace K.FLF

variable (G : FLF)

/-- **`FLF.rowEnts` with the `e2` twin rows** (`instEntsX` on the caches): a twin's first row carries both
coordinates' entries at its slot, the second none; every other row is `rowEnts`'s. -/
def rowEntsX (b t jf : ℕ) : List Ent :=
  let F := G.F
  let Bq := F.qb.getD b default
  let row := (F.tpls.getD b #[]).getD t default
  let j := unflat Bq.dims jf
  let x := match (F.crA.getD b #[]).getD t none with
    | some r => F.slotR b r jf
    | none => 0
  let arg (k : ℕ) (w : FE) : List (ℕ × FE) :=
    let a := row.args.getD k default
    F.cellEntsF a.ty (a.at j) w
  let ck := F.stK.getD b 0 + G.twK.getD b 0 * jf + (F.rkK.getD b #[]).getD t 0
  let ce := F.stE.getD b 0 + G.twE.getD b 0 * jf + (F.rkE.getD b #[]).getD t 0
  let res : List (ℕ × FE) := F.cellEntsF row.ty (match row.ty with | .K => ck | .E => ce) 1
  let res1 : List (ℕ × FE) := F.cellEntsF .K (ck + 1) 1
  match row.op with
  | .e2 .mul false =>
      tagE 0 x (arg 0 1) ++ tagE 4 x (arg 1 1) ++ tagE 1 x (arg 2 1) ++ tagE 5 x (arg 3 1) ++
      tagE 2 x (arg 4 1) ++ tagE 6 x (arg 5 1) ++ tagE 3 x res ++ tagE 7 x res1
  | .e2 (.lin k k₀ k₁) false =>
      tagE 2 x (arg 0 1 ++ arg 2 (FE.ofK k) ++ [(F.lay.one, FE.ofK k₀)]) ++
      tagE 6 x (arg 1 1 ++ arg 3 (FE.ofK k) ++ [(F.lay.one, FE.ofK k₁)]) ++
      tagE 3 x res ++ tagE 7 x res1
  | .e2 _ true => []
  | _ => G.rowEnts b t jf

end K.FLF

/-- **Coordinate `s`'s entries on the caches** (`srcEntsX`'s filter and retag on `FLF.rowEntsX`). -/
def srcEntsXF (G : K.FLF) (s : Bool) : TSrc → ℕ → List Ent
  | .row b t, jf => ((G.rowEntsX b t jf).filter fun e ↦ (e.o / 4 == 1) == s).map fun e ↦ { e with o := e.o % 4 }
  | .aux k r, j => if s then [] else G.auxEnts k r j

/-- **The terms of coordinate `s`** on the caches (`deriveTermsX`'s order and counts). -/
def deriveTermsXF (Q : Program) (lay : Lay) (s : Bool) : Array CTerm :=
  let E := srcEntsXF (K.FLF.ofLay Q lay) s
  let ents : TSrc → ℕ → Array Ent := fun src jf ↦ (E src jf).toArray
  ((rowsOf Q lay).map fun src ↦ K.rowTermsG ents src (srcL Q lay src) (E src 0).length
    (match src with
      | .row b _ => K.fields (Q.blk b).dims
      | .aux k _ => [(0, (lay.aux.getD k default).l)])).foldl (· ++ ·) #[]

/-- **The coordinate-split cache on the caches** (`K.compileTF`). -/
def cacheWXF (Q : Program) (lay : Lay) : PhiCacheX :=
  let t0 := deriveTermsXF Q lay false
  let t1 := deriveTermsXF Q lay true
  ⟨⟨t0.toList, K.compileTF t0⟩, ⟨t1.toList, K.compileTF t1⟩⟩

/-- **The class check of one coordinate on the caches** (`PhiCache.okBX`'s, the entries on `FLF`, the check on
arrays). -/
def PhiCache.okBXF (Q : Program) (lay : Lay) (s : Bool) (c : PhiCache) : Bool :=
  let E := srcEntsXF (K.FLF.ofLay Q lay) s
  c.terms.map (fun t ↦ (t.src, t.idx)) ==
      (rowsOf Q lay).flatMap (fun src ↦ (List.range (E src 0).length).map (src, ·)) &&
    c.terms.all (fun t ↦ t.l == srcL Q lay t.src && K.termWFB t) &&
    K.checkTermsGA (fun src jf ↦ (E src jf).toArray) CTerm.atF c.terms.toArray

/-- **The class check of the coordinate-split cache on the caches.** -/
def PhiCacheX.okBF (Q : Program) (lay : Lay) (c : PhiCacheX) : Bool :=
  c.c0.okBXF Q lay false && c.c1.okBXF Q lay true

/-! ## The fast twins are the definitions -/

/-- `FLF.rowEntsX` is `FL.rowEntsX` (the writer counts from the arrays, the cell words from one owner search). -/
theorem flf_rowEntsX (Q : Program) (lay : Lay) (b t jf : ℕ) :
    (K.FLF.ofLay Q lay).rowEntsX b t jf = (K.FL.ofLay Q lay).rowEntsX b t jf := by
  have hK : (K.FLF.ofLay Q lay).twK.getD b 0 = ((K.FL.ofLay Q lay).qb.getD b default).tw .K :=
    K.sw_getD_map _ _ (K.sw_tw_default .K) b
  have hE : (K.FLF.ofLay Q lay).twE.getD b 0 = ((K.FL.ofLay Q lay).qb.getD b default).tw .E :=
    K.sw_getD_map _ _ (K.sw_tw_default .E) b
  unfold K.FLF.rowEntsX K.FL.rowEntsX
  rw [hK, hE, K.flf_rowEnts]
  simp only [K.cellEntsF_eq]
  rfl

/-- **The cached entries of a template row are its instance's** (`instEntsX`; `rowEnts_eq`'s row case with the
twin rows): on a checked layout. -/
theorem fl_rowEntsX (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (b t jf : ℕ) :
    (K.FL.ofLay Q lay).rowEntsX b t jf = instEntsX Q lay (Q.inst b jf t) := by
  unfold K.FL.rowEntsX K.FL.rowEnts instEntsX instEnts Lay.slot
  simp only [K.fl_qb_getD, K.fl_tpls_getD, K.fl_crA_getD, K.fl_cellEnts_app Q lay hlay, K.fl_lay, K.fl_Q,
    Program.inst, Lay.argEnts, Lay.resEnts]
  have hsl : ∀ r, (lay.blocks.getD b default).cr.getD t none = some r →
      (K.FL.ofLay Q lay).slotR b r jf = lay.slotR b r jf := by
    intro r hr
    refine K.fl_slotR Q lay b r jf ?_
    by_contra hb
    rw [K.fl_getD_ge lay.blocks b default (by omega)] at hr
    cases hr
  have hbd : ((Q.blk b).tpl.getD t default).op ≠ .assert0 → b < Q.blocks.length ∧ t < (Q.blk b).tpl.length := by
    intro h
    by_contra hc
    apply h
    by_cases ht : t < (Q.blk b).tpl.length
    · have hb : ¬ b < Q.blocks.length := fun hb ↦ hc ⟨hb, ht⟩
      have : Q.blk b = default := K.fl_getD_ge Q.blocks b default (by omega)
      rw [this] at ht; cases ht
    · rw [K.fl_getD_ge _ t default (by omega)]; rfl
  have hck : ((Q.blk b).tpl.getD t default).op ≠ .assert0 →
      (K.FL.ofLay Q lay).stK.getD b 0 + (Q.blk b).tw Ty.K * jf + ((K.FL.ofLay Q lay).rkK.getD b #[]).getD t 0 =
        Q.start .K b + (Q.blk b).tw .K * jf + (Q.blk b).rank .K t := by
    intro h
    obtain ⟨hb, ht⟩ := hbd h
    rw [K.fl_stK Q lay b hb.le, K.fl_rkK Q lay b t hb ht.le]
  have hce : ((Q.blk b).tpl.getD t default).op ≠ .assert0 →
      (K.FL.ofLay Q lay).stE.getD b 0 + (Q.blk b).tw Ty.E * jf + ((K.FL.ofLay Q lay).rkE.getD b #[]).getD t 0 =
        Q.start .E b + (Q.blk b).tw .E * jf + (Q.blk b).rank .E t := by
    intro h
    obtain ⟨hb, ht⟩ := hbd h
    rw [K.fl_stE Q lay b hb.le, K.fl_rkE Q lay b t hb ht.le]
  clear hbd
  generalize hc : (lay.blocks.getD b default).cr.getD t none = c at hsl
  generalize (Q.blk b).tpl.getD t default = row at hck hce
  obtain ⟨op, ty, args⟩ := row
  rcases c with _ | r <;>
  rcases op with _ | _ | _ | _ | _ | _ | ⟨_ | _, _ | _⟩ <;> cases ty <;>
    simp only [Inst.clock, ne_eq, reduceCtorEq, not_false_eq_true, hck, hce, hsl]

/-- **The cached entries are the entries** (coordinate-split): on a checked layout. -/
theorem srcEntsXF_eq (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (s : Bool) :
    srcEntsXF (K.FLF.ofLay Q lay) s = srcEntsX Q lay s := by
  funext src jf
  cases src with
  | row b t =>
    simp only [srcEntsXF, srcEntsX]
    rw [flf_rowEntsX, fl_rowEntsX Q lay hlay]
  | aux k r =>
    simp only [srcEntsXF, srcEntsX]
    have h := rowEnts_eq Q lay hlay (.aux k r) jf
    rw [← K.flf_srcEnts] at h
    simp only [K.FLF.srcEnts, srcEnts] at h
    rw [h]

theorem deriveTermsXF_eq (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (s : Bool) :
    deriveTermsXF Q lay s = deriveTermsX Q lay s := by
  unfold deriveTermsXF deriveTermsX
  rw [srcEntsXF_eq Q lay hlay s]
  rfl

/-- **The fast cache is `cacheWX`** on a checked layout. -/
theorem cacheWXF_eq (Q : Program) (lay : Lay) (hlay : lay.Ok Q) : cacheWXF Q lay = cacheWX Q lay := by
  unfold cacheWXF cacheWX
  rw [deriveTermsXF_eq Q lay hlay false, deriveTermsXF_eq Q lay hlay true, K.compileTF_eq]

theorem okBXF_eq (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (s : Bool) (c : PhiCache) :
    c.okBXF Q lay s = c.okBX Q lay s := by
  unfold PhiCache.okBXF PhiCache.okBX termKeysX
  rw [srcEntsXF_eq Q lay hlay s, K.cterm_atF, K.checkTermsG_eqA]

/-- **The fast check is `PhiCacheX.okB`** on a checked layout. -/
theorem okBF_eq (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (c : PhiCacheX) : c.okBF Q lay = c.okB Q lay := by
  unfold PhiCacheX.okBF PhiCacheX.okB
  rw [okBXF_eq Q lay hlay false, okBXF_eq Q lay hlay true]

/-- **Statement 13 on the fast cache and check.** -/
theorem PhiQCX_eqF (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (hc : (cacheWXF Q lay).okBF Q lay = true)
    (pt : List FE) (hpt : pt.length = phiVarsX) : PhiQCX (cacheWXF Q lay) pt = PhiQFX Q lay pt := by
  rw [cacheWXF_eq Q lay hlay] at hc ⊢
  rw [okBF_eq Q lay hlay] at hc
  exact PhiQCX_eq Q lay hlay hc pt hpt

end Lvm.Typed
