import PackedBundle0090
import PackedBundle0091
import PackedBundle0090Part2
import LvmKeccakSymCorr
import PackedBundle0105Part1
import PackedBundle0063Part1
import PackedBundle0063
import PackedBundle0062

section ScopeLvmTypedV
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

end ScopeLvmTypedV

section ScopeLvmQSumcheck



-- (GOLF2: 7 declarations that `certified` does not use moved verbatim to `LvmQTypedHarZOff`, outside its import closure.)

/-!
# QA1: the generic sumcheck rounds (`F`'s `sumcheck`) as a LoopIR loop block

**`F` side** (`LvmDecideSumcheck.sumcheck`, a port of leanVM `LeanVmVerifier.lean:1146-1164`). The
reader's position `p = ent + msg` (the next message byte is `p + 40`) determines every read:
round `i` reads its `count − 1` scalars at `p_i + 40 + 24k` and its challenge at
`p_i + 40 + 24(count − 1)`, and `p_{i+1} = p_i + roundLen count`. `scSpec` is that computation on a
view `v` of the stream's scalars (`v = feAt Σ`); **`sumcheck_run`**: `F`'s `sumcheck` is `scSpec`
on `feAt Σ`, its state moved to `p + |eqs|·roundLen` with `ok` untouched (a sumcheck checks
nothing; its final claim is checked by the caller).

**Circuit side.** One round is a template (`roundIns`): load the `count − 1` message scalars and the
challenge from the stream lanes (`loadE`), the omitted coefficient (`lin` chain; plain mode
`c₁ = claim + Σ_{k≥2} c_k`, equality mode `c₀ = claim + r·Σ_{k≥1} c_k`, one `muladd`), Horner at
the challenge (`count − 1` `muladd`s). The claim is carried from the previous iteration (`prev`,
the template's last row); the loop block `scBlock` has `dims = [D]` and runs `2^D ≥ rounds`
iterations (the iterations past the rounds compute values nobody reads: no assertion, no
padding constraint). The initial claim is the `E` cell just before the block (`L.sE − 1`).
**`sc_cells`**: in every memory with `BHolds` and the stream's lanes, iteration `i < rounds` holds
challenge `i` and the claim after round `i + 1` of `scSpec`.

Row costs (WP-10 widths): plain `count = 3`: 3 `loadE` + 1 `lin` + 2 `muladd` = 74 words per round;
`count = 4`: 4 + 2 + 3 = 112; equality mode `count = 3`: 3 `loadE`, 1 `lin`, 3 `muladd` = 90.
-/

set_option autoImplicit false

namespace Lvm.Q1

open Lvm Lvm.Loop Lvm.Loop.Build DM

/-! ## `F`'s sumcheck on a view of the stream -/

/-- `n` scalars at bytes `o, o + 24, …`. -/
def scalarsAt (v : Nat → FE) (o n : Nat) : List FE := (List.range n).map fun k => v (o + 24 * k)

/-- The bytes of one round's FS entry: length, state, `count − 1` scalars, answer. -/
def roundLen (count : Nat) : Nat := 72 + 24 * (count - 1)

/-- The round polynomial `F` forms from the message at position `p` (`sumcheckRoundPoly`). -/
def roundPoly (v : Nat → FE) (p count : Nat) (claim : FE) : Option FE → List FE
  | none => v (p + 40) :: (claim + sumE (scalarsAt v (p + 64) (count - 2))) ::
      scalarsAt v (p + 64) (count - 2)
  | some r => (claim + r * sumE (scalarsAt v (p + 40) (count - 1))) :: scalarsAt v (p + 40) (count - 1)

/-- **`F`'s sumcheck from position `p`**: the challenges and the final claim. -/
def scSpec (v : Nat → FE) (count : Nat) : Nat → FE → List (Option FE) → List FE × FE
  | _, claim, [] => ([], claim)
  | p, claim, e :: es =>
    let ch := v (p + 40 + 24 * (count - 1))
    let r := scSpec v count (p + roundLen count) (polyEval (roundPoly v p count claim e) ch) es
    (ch :: r.1, r.2)

/-! ## Reading lemmas -/

theorem readE_run (sig : ByteArray) (s : RS) :
    readE sig s = (feAt sig (s.ent + 40 + s.msg), { s with msg := s.msg + 24 }) := rfl

theorem sampleE_run (sig : ByteArray) (s : RS) :
    sampleE sig s = (feAt sig (s.ent + 40 + s.msg), { s with ent := s.ent + 72 + s.msg, msg := 0 }) :=
  rfl

theorem bind_run {α β : Type} (m : DM α) (f : α → DM β) (sig : ByteArray) (s : RS) :
    (m >>= f) sig s = f (m sig s).1 sig (m sig s).2 := rfl

theorem pure_run {α : Type} (a : α) (sig : ByteArray) (s : RS) : (pure a : DM α) sig s = (a, s) := rfl

theorem readEs_succ (n : Nat) :
    readEs (n + 1) = (readE >>= fun x => readEs n >>= fun xs => pure (x :: xs)) := rfl

theorem readEs_run (sig : ByteArray) : ∀ (n : Nat) (s : RS),
    readEs n sig s = (scalarsAt (feAt sig) (s.ent + s.msg + 40) n, { s with msg := s.msg + 24 * n })
  | 0, s => rfl
  | n + 1, s => by
    rw [readEs_succ, bind_run, readE_run, bind_run, readEs_run sig n, pure_run]
    generalize feAt sig = v
    simp only [scalarsAt, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
    have h1 : s.ent + 40 + s.msg = s.ent + s.msg + 40 + 24 * 0 := by omega
    have h2 : ∀ k, s.ent + (s.msg + 24) + 40 + 24 * k = s.ent + s.msg + 40 + 24 * (k + 1) := by
      intro k; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
    have h3 : s.msg + 24 + 24 * n = s.msg + 24 * (n + 1) := by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
    simp only [h1, h2, h3]

theorem roundPoly_run (sig : ByteArray) (count : Nat) (hc : 2 ≤ count) (claim : FE) (e : Option FE)
    (s : RS) :
    sumcheckRoundPoly count claim e sig s =
      (roundPoly (feAt sig) (s.ent + s.msg) count claim e, { s with msg := s.msg + 24 * (count - 1) }) := by
  cases e with
  | none =>
    rw [show sumcheckRoundPoly count claim none = (readE >>= fun constant => readEs (count - 2) >>=
      fun tail => pure (constant :: (claim + sumE tail) :: tail)) from rfl]
    rw [bind_run, readE_run, bind_run, readEs_run, pure_run]
    generalize feAt sig = v
    have h1 : s.ent + (s.msg + 24) + 40 = s.ent + s.msg + 64 := by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
    have h2 : s.ent + 40 + s.msg = s.ent + s.msg + 40 := by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
    have h3 : s.msg + 24 + 24 * (count - 2) = s.msg + 24 * (count - 1) := by (clear * - hc; omega)
    simp only [roundPoly, h1, h2, h3]
  | some r =>
    rw [show sumcheckRoundPoly count claim (some r) = (readEs (count - 1) >>=
      fun tail => pure ((claim + r * sumE tail) :: tail)) from rfl]
    rw [bind_run, readEs_run, pure_run]
    generalize feAt sig = v
    simp only [roundPoly, Nat.add_comm 40]

/-- The reader's state after the rounds `es` of `count` coefficients from `s`. -/
def scState (count : Nat) (s : RS) : List (Option FE) → RS
  | [] => s
  | es => ⟨s.ent + s.msg + es.length * roundLen count, 0, s.ok⟩

theorem sumcheck_cons (claim : FE) (count : Nat) (e : Option FE) (es : List (Option FE)) :
    sumcheck claim count (e :: es) = (sumcheckRoundPoly count claim e >>= fun message =>
      sampleE >>= fun challenge => sumcheck (polyEval message challenge) count es >>= fun r =>
        pure (challenge :: r.1, r.2)) := rfl

/-- **`F`'s sumcheck is `scSpec`** on the stream's scalars; it moves the position by
`|eqs| · roundLen count` and checks nothing. -/
theorem sumcheck_run (sig : ByteArray) (count : Nat) (hc : 2 ≤ count) :
    ∀ (eqs : List (Option FE)) (claim : FE) (s : RS),
      sumcheck claim count eqs sig s = (scSpec (feAt sig) count (s.ent + s.msg) claim eqs, scState count s eqs)
  | [], claim, s => rfl
  | e :: es, claim, s => by
    rw [sumcheck_cons, bind_run, roundPoly_run sig count hc, bind_run, sampleE_run, bind_run,
      sumcheck_run sig count hc es, pure_run]
    have h1 : s.ent + 40 + (s.msg + 24 * (count - 1)) = s.ent + s.msg + 40 + 24 * (count - 1) := by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
    have h2 : s.ent + 72 + (s.msg + 24 * (count - 1)) + 0 = s.ent + s.msg + roundLen count := by
      simp only [roundLen]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
    generalize feAt sig = v
    simp only [h1, h2, scSpec]
    cases es with
    | nil => simp only [scState, List.length_cons, List.length_nil]; congr 2; simp [roundLen]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
    | cons e' es' =>
      simp only [scState, List.length_cons]
      congr 1
      simp only [roundLen]
      ring

/-! ## The round template -/

/-- A round's mode: plain, or equality mode with the factor `r` read at an `E` address. -/
inductive Mode where
  | plain
  | eq (r : Addr)

/-- The sources `loc a, …, loc (a + n − 1)`. -/
def locs (a n : Nat) : List Src := (List.range n).map fun m => .loc (a + m)

/-- The `d + 1` loads of a round: the `d` message scalars from lane `q`, then the challenge. -/
def loadsIns (d q str : Nat) : List Ins := (List.range (d + 1)).map fun m => loadI (q + 3 * m) [str]

/-- **One round** of `d + 1 = count` coefficients (degree `d`), its message's first lane at `q`
and `str` lanes per round. Plain: `c₀, c₂ … c_d` loaded at `0 … d − 1`, the challenge at `d`,
`c₁ = claim + c₂ + … + c_d` at `2d − 1`, Horner at `2d … 3d − 1`. Equality: `c₁ … c_d` at
`0 … d − 1`, `c₀ = r·(c₁ + … + c_d) + claim` at `2d`, Horner at `2d + 1 … 3d`. The claim is the
previous iteration's last row. -/
def roundIns (d q str : Nat) : Mode → List Ins
  | .plain => loadsIns d q str ++ sumIns (d + 1) (.prev (3 * d - 1)) (locs 1 (d - 1)) ++
      hornerIns (.loc d) (2 * d) (.loc (d - 1)) ((locs 1 (d - 2)).reverse ++ [.loc (2 * d - 1), .loc 0])
  | .eq r => loadsIns d q str ++ sumIns (d + 1) (.loc 0) (locs 1 (d - 1)) ++
      [mulI (.ext r) (sumSrc (d + 1) (.loc 0) (locs 1 (d - 1))) (.prev (3 * d))] ++
      hornerIns (.loc d) (2 * d + 1) (.loc (d - 1)) ((locs 0 (d - 1)).reverse ++ [.loc (2 * d)])

/-- The template's last instruction: the new claim. -/
def Mode.last (d : Nat) : Mode → Nat
  | .plain => 3 * d - 1
  | .eq _ => 3 * d

theorem locs_map (xv : Src → FE) (V : List FE) (a n : Nat) :
    (locs a n).map (Src.val xv V) = (List.range n).map fun m => V.getD (a + m) 0 := by
  simp [locs, Src.val]

theorem loadsIns_length (d q str : Nat) : (loadsIns d q str).length = d + 1 := by simp [loadsIns]

theorem roundIns_length_plain (d q str : Nat) (hd : 2 ≤ d) : (roundIns d q str .plain).length = 3 * d := by
  simp [roundIns, loadsIns_length, sumIns_length, hornerIns_length, locs]; omega

/-- The value of load `m` of a round. -/
theorem load_val {xv : Src → FE} {ins : List Ins} {V : List FE} (hF : Fix xv ins V) {d q str : Nat}
    (hseg : Seg ins 0 (loadsIns d q str)) (hlen : d + 1 ≤ ins.length) {m : Nat} (hm : m ≤ d) :
    V.getD m 0 = xv (.ext ⟨.K, q + 3 * m, [str]⟩) + FE.y * xv (.ext ⟨.K, q + 3 * m + 1, [str]⟩) +
      FE.y * FE.y * xv (.ext ⟨.K, q + 3 * m + 2, [str]⟩) := by
  have h := hseg m (by rw [loadsIns_length]; (clear * - hm; omega))
  rw [Nat.zero_add, show (loadsIns d q str).getD m default = loadI (q + 3 * m) [str] by
    simp [loadsIns, List.getD_eq_getElem?_getD, show m < d + 1 by (clear * - hm; omega)]] at h
  rw [fix_at hF (by (clear * - hlen hm; omega)) h (by simp [loadI])]
  rfl

theorem reverse_locs_append (xv : Src → FE) (V : List FE) (a n : Nat) (tail : List Src) :
    ((locs a n).reverse ++ tail).reverse.map (Src.val xv V) =
      tail.reverse.map (Src.val xv V) ++ (List.range n).map fun m => V.getD (a + m) 0 := by
  simp [locs, Src.val, List.reverse_append]

/-- **A plain round's value**: the new claim is `polyEval [c₀, c₁, c₂ … c_d] ρ` with
`c₁ = claim + c₂ + … + c_d`. -/
theorem round_plain_val {xv : Src → FE} {V : List FE} {d q str : Nat} (hd : 2 ≤ d)
    (hF : Fix xv (roundIns d q str .plain) V) :
    V.getD (3 * d - 1) 0 = polyEval (V.getD 0 0 :: (xv (.prev (3 * d - 1)) +
      ((List.range (d - 1)).map fun m => V.getD (1 + m) 0).sum) ::
        ((List.range (d - 1)).map fun m => V.getD (1 + m) 0)) (V.getD d 0) := by
  have hlen := roundIns_length_plain d q str hd
  have hA := loadsIns_length d q str
  have hB := sumIns_length (d + 1) (.prev (3 * d - 1)) (locs 1 (d - 1))
  have hsum := sum_val hF (locs 1 (d - 1)) (d + 1) (.prev (3 * d - 1))
    (by have := seg_append (loadsIns d q str) (sumIns (d + 1) (.prev (3 * d - 1)) (locs 1 (d - 1)))
          (hornerIns (.loc d) (2 * d) (.loc (d - 1)) ((locs 1 (d - 2)).reverse ++ [Src.loc (2 * d - 1), Src.loc 0]))
        rw [hA] at this; exact this)
    (by rw [hlen]; simp [locs]; (clear * - hd hA; omega))
  have hhor := horner_val hF (.loc d) ((locs 1 (d - 2)).reverse ++ [Src.loc (2 * d - 1), Src.loc 0]) (2 * d)
    (.loc (d - 1))
    (by have := seg_append (loadsIns d q str ++ sumIns (d + 1) (.prev (3 * d - 1)) (locs 1 (d - 1)))
          (hornerIns (.loc d) (2 * d) (.loc (d - 1)) ((locs 1 (d - 2)).reverse ++ [Src.loc (2 * d - 1), Src.loc 0])) []
        rw [List.append_nil, List.length_append, hA, hB, show (locs 1 (d - 1)).length = d - 1 by simp [locs],
          show d + 1 + (d - 1) = 2 * d by (clear * - hd hA; omega)] at this
        exact this)
    (by rw [hlen]; simp [locs]; (clear * - hd hA; omega))
  have hs1 : sumSrc (d + 1) (.prev (3 * d - 1)) (locs 1 (d - 1)) = .loc (2 * d - 1) := by
    simp only [sumSrc, locs, List.map_eq_nil_iff, List.range_eq_nil, List.length_map, List.length_range]
    rw [if_neg (by (clear * - hd hA; omega))]; congr 1; (clear * - hd hA; omega)
  have hs2 : sumSrc (2 * d) (.loc (d - 1)) ((locs 1 (d - 2)).reverse ++ [Src.loc (2 * d - 1), Src.loc 0]) =
      .loc (3 * d - 1) := by
    simp [sumSrc, locs]; (clear * - hd hA; omega)
  rw [hs1] at hsum
  rw [hs2] at hhor
  change V.getD (3 * d - 1) 0 = _ at hhor
  rw [hhor, show hornerVal _ _ _ = hornerVal _ _ (((locs 1 (d - 2)).reverse ++
      [Src.loc (2 * d - 1), .loc 0]).reverse.reverse.map (Src.val xv V)) by rw [List.reverse_reverse],
    List.map_reverse, ← polyEval_horner, reverse_locs_append]
  change polyEval (_ ++ [V.getD (d - 1) 0]) (V.getD d 0) = _
  congr 1
  change V.getD (2 * d - 1) 0 = _ at hsum
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.singleton_append,
    List.map_cons, List.map_nil, Src.val]
  rw [hsum, locs_map]
  have hr : (List.range (d - 1)) = List.range (d - 2) ++ [d - 2] := by
    rw [show d - 1 = d - 2 + 1 by (clear * - hd hA; omega), List.range_succ]
  rw [hr]
  simp only [List.map_append, List.map_cons, List.map_nil, show 1 + (d - 2) = d - 1 by (clear * - hd hA; omega)]
  rfl

/-! ## `scSpec`, round by round -/

/-- One round of `F`'s sumcheck at position `p`. -/
def scStep (v : Nat → FE) (count p : Nat) (claim : FE) (e : Option FE) : FE :=
  polyEval (roundPoly v p count claim e) (v (p + 40 + 24 * (count - 1)))

theorem scSpec_snd_take (v : Nat → FE) (count : Nat) : ∀ (i : Nat) (es : List (Option FE)) (p : Nat) (claim : FE),
    i < es.length →
    (scSpec v count p claim (es.take (i + 1))).2 =
      scStep v count (p + i * roundLen count) (scSpec v count p claim (es.take i)).2 (es.getD i none)
  | 0, e :: es, p, claim, _ => by simp [scSpec, scStep]
  | i + 1, e :: es, p, claim, h => by
    simp only [List.take_succ_cons, scSpec, List.getD_cons_succ]
    rw [scSpec_snd_take v count i es _ _ (by simp at h; omega)]
    congr 1
    ring

theorem scSpec_fst_getD (v : Nat → FE) (count : Nat) : ∀ (i : Nat) (es : List (Option FE)) (p : Nat) (claim : FE),
    i < es.length →
    (scSpec v count p claim es).1.getD i 0 = v (p + i * roundLen count + 40 + 24 * (count - 1))
  | 0, e :: es, p, claim, _ => by simp [scSpec]
  | i + 1, e :: es, p, claim, h => by
    simp only [scSpec, List.getD_cons_succ]
    rw [scSpec_fst_getD v count i es _ _ (by simp at h; omega)]
    congr 1
    ring

/-! ## The gadget -/

/-- Lanes per round: `roundLen count / 8`. -/
def roundLanes (count : Nat) : Nat := 9 + 3 * (count - 1)

theorem roundLen_eq (count : Nat) : roundLen count = 8 * roundLanes count := by
  simp only [roundLen, roundLanes]; omega

/-- The template of a sumcheck of `d + 1` coefficients whose first message lane is `q`. -/
def scTpl (d q : Nat) (mode : Mode) : List Ins := roundIns d q (roundLanes (d + 1)) mode

/-- **The sumcheck gadget**: `2^D` iterations of the round template after a prologue holding the
initial claim. Rounds past the sumcheck's (`R ≤ 2^D`) compute values nobody reads. -/
def scGadget (D d q : Nat) (mode : Mode) (claim : Cell) : BM LoopOut :=
  loopP [D] (tplOf (scTpl d q mode)) (fun _ => claim)

theorem scTpl_ok_2 (q : Nat) : SLok (scTpl 2 q .plain) = true := rfl
/-- The loads of iteration `jf` are the stream's scalars. -/
theorem sc_loads {c : Ctx} {M : Mem} {p : Ptr} {D d q : Nat} {mode : Mode} {claim : Cell}
    {sig : ByteArray} {T : Nat} (hok : SLok (scTpl d q mode) = true)
    (hS : Streamed M sig T) (h : SegsHold c M p (scGadget D d q mode claim p).2) {jf : Nat}
    (hjf : jf < 2 ^ D) (hT : q + roundLanes (d + 1) * jf + 3 * d + 3 ≤ T) {m : Nat} (hm : m ≤ d) :
    (iterV M (scGadget D d q mode claim p).1 (scTpl d q mode).length jf).getD m 0 =
      feAt sig (8 * (q + 3 * m + roundLanes (d + 1) * jf)) := by
  have hF : Fix (iterXv M (scGadget D d q mode claim p).1 jf) (scTpl d q mode)
      (iterV M (scGadget D d q mode claim p).1 (scTpl d q mode).length jf) :=
    fix_of_loopP (dims := [D]) hok h (jf := jf) (by simpa using hjf)
  have hlen : d + 1 ≤ (scTpl d q mode).length := by
    cases mode <;> simp [scTpl, roundIns, loadsIns_length]
  have hseg : Seg (scTpl d q mode) 0 (loadsIns d q (roundLanes (d + 1))) := by
    obtain ⟨B, hB⟩ : ∃ B, scTpl d q mode = loadsIns d q (roundLanes (d + 1)) ++ B := by
      cases mode <;> exact ⟨_, by simp only [scTpl, roundIns, List.append_assoc]; rfl⟩
    rw [hB]
    have := seg_append [] (loadsIns d q (roundLanes (d + 1))) B
    simpa using this
  rw [load_val hF hseg hlen hm]
  have ho : (scGadget D d q mode claim p).1.dims = [D] := rfl
  rw [iterXv_ext1 M _ ho hjf, iterXv_ext1 M _ ho hjf, iterXv_ext1 M _ ho hjf]
  simp only [Mem.rd]
  rw [show q + 3 * m + 1 + roundLanes (d + 1) * jf = q + 3 * m + roundLanes (d + 1) * jf + 1 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega),
    show q + 3 * m + 2 + roundLanes (d + 1) * jf = q + 3 * m + roundLanes (d + 1) * jf + 2 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  exact load_feAt hS (by (clear * - hT hm; omega))

theorem sc_pos (q d jf : Nat) (hq : 5 ≤ q) (m : Nat) :
    8 * q - 40 + jf * roundLen (d + 1) + 40 + 24 * m = 8 * (q + 3 * m + roundLanes (d + 1) * jf) := by
  rw [roundLen_eq]; ring_nf; omega

theorem sumE_eq_sum (l : List FE) : sumE l = l.sum := by
  rw [sumE, foldl_add, zero_add]

/-- One iteration of the plain gadget is one round of `F`'s sumcheck, from the claim its `prev`
operand reads. -/
theorem sc_iter_plain {c : Ctx} {M : Mem} {p : Ptr} {D d q : Nat} {claim : Cell}
    {sig : ByteArray} {T : Nat} (hd : 2 ≤ d) (hok : SLok (scTpl d q .plain) = true)
    (hq : 5 ≤ q) (hS : Streamed M sig T) (h : SegsHold c M p (scGadget D d q .plain claim p).2)
    {jf : Nat} (hjf : jf < 2 ^ D) (hT : q + roundLanes (d + 1) * jf + 3 * d + 3 ≤ T) :
    ((scGadget D d q .plain claim p).1.cell d jf).val M =
        feAt sig (8 * q - 40 + jf * roundLen (d + 1) + 40 + 24 * d) ∧
    ((scGadget D d q .plain claim p).1.cell (3 * d - 1) jf).val M =
      scStep (feAt sig) (d + 1) (8 * q - 40 + jf * roundLen (d + 1))
        ((Opd.prev (3 * d - 1)).val M (scGadget D d q .plain claim p).1 jf) none := by
  have hlen : (scTpl d q .plain).length = 3 * d := roundIns_length_plain d q _ hd
  have hF : Fix (iterXv M (scGadget D d q .plain claim p).1 jf) (scTpl d q .plain)
      (iterV M (scGadget D d q .plain claim p).1 (scTpl d q .plain).length jf) :=
    fix_of_loopP (dims := [D]) hok h (jf := jf) (by simpa using hjf)
  have hv : ∀ m ≤ d, (iterV M (scGadget D d q .plain claim p).1 (scTpl d q .plain).length jf).getD m 0 =
      feAt sig (8 * q - 40 + jf * roundLen (d + 1) + 40 + 24 * m) := by
    intro m hm
    rw [sc_loads hok hS h hjf hT hm, sc_pos q d jf hq m]
  have hc : ∀ t < 3 * d, ((scGadget D d q .plain claim p).1.cell t jf).val M =
      (iterV M (scGadget D d q .plain claim p).1 (scTpl d q .plain).length jf).getD t 0 := by
    intro t ht; rw [iterV_getD M _ (by (clear * - hlen ht; omega))]
  refine ⟨by rw [hc d (by (clear * - hd; omega)), hv d le_rfl], ?_⟩
  rw [hc _ (by (clear * - hd; omega)), round_plain_val hd hF]
  unfold scStep roundPoly
  rw [hv 0 (by (clear * - hd; omega)), hv d le_rfl, sumE_eq_sum]
  have hl : ((List.range (d - 1)).map fun m =>
      (iterV M (scGadget D d q .plain claim p).1 (scTpl d q .plain).length jf).getD (1 + m) 0) =
      scalarsAt (feAt sig) (8 * q - 40 + jf * roundLen (d + 1) + 64) (d + 1 - 2) := by
    rw [show d + 1 - 2 = d - 1 by (clear * - hd; omega), scalarsAt]
    apply List.map_congr_left
    intro m hm
    rw [hv (1 + m) (by simp at hm; (clear * - hd hm; omega))]
    congr 1; ring
  rw [hl]
  rfl

theorem roundIns_noA (d q str : Nat) (mode : Mode) :
    ∀ i ∈ roundIns d q str mode, i.op ≠ .assert0 := by
  have hs : ∀ (n : Nat) (s : Src) (cs : List Src), ∀ i ∈ sumIns n s cs, i.op ≠ .assert0 := by
    intro n s cs
    induction cs generalizing n s with
    | nil => simp [sumIns]
    | cons c cs ih =>
      intro i hi
      simp only [sumIns, List.mem_cons] at hi
      rcases hi with rfl | hi
      · simp [addI, linI]
      · exact ih _ _ i hi
  have hh : ∀ (x : Src) (n : Nat) (s : Src) (cs : List Src), ∀ i ∈ hornerIns x n s cs, i.op ≠ .assert0 := by
    intro x n s cs
    induction cs generalizing n s with
    | nil => simp [hornerIns]
    | cons c cs ih =>
      intro i hi
      simp only [hornerIns, List.mem_cons] at hi
      rcases hi with rfl | hi
      · simp [mulI]
      · exact ih _ _ i hi
  have hl : ∀ i ∈ loadsIns d q str, i.op ≠ .assert0 := by
    intro i hi
    simp only [loadsIns, List.mem_map] at hi
    obtain ⟨_, _, rfl⟩ := hi
    simp [loadI]
  intro i hi
  cases mode with
  | plain =>
    simp only [roundIns, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact hl i hi
    · exact hs _ _ _ i hi
    · exact hh _ _ _ _ i hi
  | eq r =>
    simp only [roundIns, List.mem_append, List.mem_singleton] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · exact hl i hi
    · exact hs _ _ _ i hi
    · rw [hi]; simp [mulI]
    · exact hh _ _ _ _ i hi

theorem tplOf_op_ne (ins : List Ins) (hA : ∀ i ∈ ins, i.op ≠ .assert0) {t : Nat} (ht : t < ins.length) :
    ((tplOf ins).getD t default).op ≠ .assert0 := by
  rw [tplOf_getD ins ht]
  exact hA _ (by rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht)

/-- **The plain sumcheck gadget computes `F`'s sumcheck**: iteration `i < R` holds challenge `i`
(row `d`) and the claim after round `i + 1` (the last row). -/
theorem sc_spec_plain {c : Ctx} {M : Mem} {p : Ptr} {D d q R : Nat} {claim : Cell}
    {sig : ByteArray} {T : Nat} (hd : 2 ≤ d) (hok : SLok (scTpl d q .plain) = true) (hR : R ≤ 2 ^ D)
    (hq : 5 ≤ q) (hS : Streamed M sig T) (hT : q + roundLanes (d + 1) * R + 3 * d + 3 ≤ T)
    (h : SegsHold c M p (scGadget D d q .plain claim p).2) :
    ∀ i < R,
      ((scGadget D d q .plain claim p).1.cell d i).val M =
          (scSpec (feAt sig) (d + 1) (8 * q - 40) (claim.val M) (List.replicate R none)).1.getD i 0 ∧
      ((scGadget D d q .plain claim p).1.cell (3 * d - 1) i).val M =
          (scSpec (feAt sig) (d + 1) (8 * q - 40) (claim.val M) ((List.replicate R none).take (i + 1))).2 := by
  have hlen : (scTpl d q .plain).length = 3 * d := roundIns_length_plain d q _ hd
  have hstr : ∀ i < R, q + roundLanes (d + 1) * i + 3 * d + 3 ≤ T := by
    intro i hi
    have : roundLanes (d + 1) * i ≤ roundLanes (d + 1) * R := Nat.mul_le_mul_left _ hi.le
    (clear * - hT this; omega)
  have hch : ∀ i < R, ((scGadget D d q .plain claim p).1.cell d i).val M =
      (scSpec (feAt sig) (d + 1) (8 * q - 40) (claim.val M) (List.replicate R none)).1.getD i 0 := by
    intro i hi
    rw [(sc_iter_plain hd hok hq hS h (by (clear * - hR hi; omega)) (hstr i hi)).1,
      scSpec_fst_getD _ _ i _ _ _ (by simpa using hi)]
    congr 1
  intro i
  induction i with
  | zero =>
    intro hi
    refine ⟨hch 0 hi, ?_⟩
    rw [(sc_iter_plain hd hok hq hS h (jf := 0) (by (clear * - hR hi; omega)) (hstr 0 hi)).2,
      scSpec_snd_take _ _ 0 _ _ _ (by simpa using hi)]
    have hp : (Opd.prev (3 * d - 1)).val M (scGadget D d q .plain claim p).1 0 = claim.val M :=
      loopP_prev_zero h (by rw [tplOf, List.length_map, hlen]; (clear * - hd; omega))
        (tplOf_op_ne _ (roundIns_noA d q _ .plain) (by rw [roundIns_length_plain _ _ _ hd]; (clear * - hd; omega)))
    rw [hp]
    simp [scSpec, List.getD_eq_getElem?_getD]
  | succ i ih =>
    intro hi
    refine ⟨hch (i + 1) hi, ?_⟩
    rw [(sc_iter_plain hd hok hq hS h (jf := i + 1) (by (clear * - hR hi; omega)) (hstr (i + 1) hi)).2,
      scSpec_snd_take _ _ (i + 1) _ _ _ (by simpa using hi)]
    have hp : (Opd.prev (3 * d - 1)).val M (scGadget D d q .plain claim p).1 (i + 1) =
        ((scGadget D d q .plain claim p).1.cell (3 * d - 1) i).val M :=
      loopP_prev_succ M [D] _ _ p (by simp; (clear * - hR hi; omega)) _
    rw [hp, (ih (by (clear * - hi; omega))).2]
    simp [List.getD_eq_getElem?_getD, show i + 1 < R from hi]

end Lvm.Q1

end ScopeLvmQSumcheck

section ScopeLvmReplay
-- New for lvm (WP-11b-QL): the replay theorem of BLUEPRINT §4.6 for lvm's driver. The statement's
-- shape is FR's (`FRVIRSpecCore.runSeq_runIR`, `FRNodeReadCore.readTrace_of_stream`; rf-k@8bff272b).




-- (GOLF2: 10 declarations that `certified` does not use moved verbatim to `LvmSubmissionSOff`, outside its import closure.)

-- ===== merged from `LvmReplayDrive` (GOLF module merge: `LvmReplayDrive.lean` is now a stub importing `LvmReplay`) =====
section
-- New for lvm (WP-11b-QL). FR's replay (`FRVIRSpecCore.runSeq_runIR`, `exec_append`) is for its IR
-- interpreter, not for a CPS driver; the shape of the statement (`runSeq` of the program on the trace
-- = the semantics on the trace) is FR's, the induction over `driveItems` is new.

/-!
# Replay, part 2: the driver on `reassemble tr` asks exactly `tr`

`items_run`: if the trace meets its plan (`Good` at every entry), the proof `π` holds the trace's
contributions (`(bl π).drop pend = bodyFrom …`), and the driver's state matches the walk's (`Inv`,
`PosInv`), then `driveItems` over the schedule items consumes exactly the items' entries of the
trace and continues with a state that again matches. Proved by induction over the items, with one
lemma per driver function: `fs_step` (one Fiat–Shamir query), `posLoop_run` (the positions
queries), `climb_run` (a Merkle path), `openLoop_run` (an opening), and the cap check from the caps
relation `CapsRel`.
-/

set_option autoImplicit false

namespace Lvm.Replay

open RecursionFast Lvm

/-! ## The invariant -/

/-- The driver's caps (π offsets) against the walk's: pending caps sit at `pend + P` with
`P + bytes ≤ wpend`; absorbed caps hold, byte for byte, the bytes of their FS query. -/
def CapsRel (tr : Trace) (π : ByteArray) (pend wpend : Nat) :
    List (Ref × Nat × Nat) → List (Ref × Nat) → List (Ref × Nat × Nat × Nat) → Prop
  | [], dc, wc => List.Forall₂ (fun d c => d.1 = c.1 ∧
      ∀ x < c.2.2.2, π.get! (d.2 + x) = (qOf tr c.2.1).get! (c.2.2.1 + x)) dc wc
  | c :: pc, d :: dc, wc => d.1 = c.1 ∧ d.2 = pend + c.2.1 ∧ c.2.1 + c.2.2 ≤ wpend ∧
      CapsRel tr π pend wpend pc dc wc
  | _ :: _, [], _ => False

/-- **The driver's state matches the walk's** on the trace `tr` and the proof `π`. -/
structure Inv (p : Params) (tr : Trace) (π : ByteArray) (s : DSt) (w : WS) : Prop where
  log : s.log = (tr.take w.i).reverse
  st : s.st = aOf tr w.st
  off : s.off = s.pend + w.pend
  body : (bl π).drop s.pend = bodyFrom tr (plan p) w.i
  le : s.pend ≤ π.size
  caps : CapsRel tr π s.pend w.pend w.pcaps s.caps w.caps

/-- The driver's positions are the walk's oracle's. -/
def PosInv (p : Params) (tr : Trace) (s : DSt) (w : WS) : Prop :=
  ∀ r, w.posRef = some r → s.pos = (List.range (p.level r).t).map (posVal tr w.pe (p.level r).height)

/-- The trace meets its plan at every entry. -/
def AllGood (p : Params) (tr : Trace) : Prop := ∀ i < tr.length, Good tr i ((plan p).getD i default)

/-! ## Small facts -/

theorem entry_eq (tr : Trace) {i : Nat} (hi : i < tr.length) : (qOf tr i, aOf tr i) = tr[i] := by
  simp only [qOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, aOf,
      Prod.mk.eta]

theorem drop_cons_getD (tr : Trace) {i : Nat} (hi : i < tr.length) :
    tr.drop i = (qOf tr i, aOf tr i) :: tr.drop (i + 1) := by
  rw [entry_eq tr hi]; exact List.drop_eq_getElem_cons hi

theorem take_succ_rev (tr : Trace) {i : Nat} (hi : i < tr.length) :
    (tr.take (i + 1)).reverse = (qOf tr i, aOf tr i) :: (tr.take i).reverse := by
  rw [entry_eq tr hi, List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.take_append_getElem, List.reverse_eq_cons_iff,
      List.reverse_reverse]

theorem getD_drop' (l : List UInt8) (a b : Nat) : (l.drop a).getD b 0 = l.getD (a + b) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

theorem ask_run (q : ByteArray) (s : DSt) (k : DSt → Digest → OProg Bool) (e : ByteArray × Digest)
    (rest : Trace) (h : e.1 = q) :
    (ask q s k).runSeq (e :: rest) = (k { s with log := (q, e.2) :: s.log } e.2).runSeq rest := by
  obtain ⟨q', a⟩ := e
  simp only at h
  subst h
  simp only [ask, OProg.runSeq, ↓reduceIte]

/-- A byte of `π` inside the body read at `pend`. -/
theorem get!_body {π : ByteArray} {pend : Nat} {c rest : List UInt8} (h : (bl π).drop pend = c ++ rest)
    {y : Nat} (hy : y < c.length) : π.get! (pend + y) = c.getD y 0 := by
  rw [get!_bl, ← getD_drop', h, List.getD_append _ _ _ _ hy]

/-- The bytes `[a, a + n)` of `π`, inside the body read at `a`. -/
theorem bl_extract_body {π : ByteArray} {a : Nat} {c rest : List UInt8} (h : (bl π).drop a = c ++ rest)
    {n : Nat} (hn : c.length = n) : bl (π.extract a (a + n)) = c := by
  rw [bl_extract, h, Nat.add_sub_cancel_left, List.take_left' hn]

theorem le_of_body {π : ByteArray} {a : Nat} {c rest : List UInt8} (h : (bl π).drop a = c ++ rest)
    (ha : a ≤ π.size) : a + c.length ≤ π.size := by
  have := congrArg List.length h
  rw [List.length_drop, List.length_append, ← size_bl] at this
  (clear * - ha this; omega)

theorem drop_body {π : ByteArray} {a : Nat} {c rest : List UInt8} (h : (bl π).drop a = c ++ rest) :
    (bl π).drop (a + c.length) = rest := by
  rw [← List.drop_drop, h, List.drop_left]

/-! ## Caps -/

theorem capsRel_wpend {tr : Trace} {π : ByteArray} {pend wpend wpend' : Nat} (hw : wpend ≤ wpend') :
    ∀ (pc : List (Ref × Nat × Nat)) (dc : List (Ref × Nat)) (wc : List (Ref × Nat × Nat × Nat)),
    CapsRel tr π pend wpend pc dc wc → CapsRel tr π pend wpend' pc dc wc
  | [], dc, wc, h => h
  | c :: pc, d :: dc, wc, ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, by (clear * - hw h3; omega), capsRel_wpend hw pc dc wc h4⟩
  | _ :: _, [], _, h => h.elim

theorem capsRel_settle {tr : Trace} {π : ByteArray} {pend wpend i : Nat}
    (hb : ∀ y < wpend, π.get! (pend + y) = (qOf tr i).get! (32 + y)) (pend' : Nat) :
    ∀ (pc : List (Ref × Nat × Nat)) (dc : List (Ref × Nat)) (wc : List (Ref × Nat × Nat × Nat)),
    CapsRel tr π pend wpend pc dc wc →
      CapsRel tr π pend' 0 [] dc (pc.map (fun c => (c.1, i, 32 + c.2.1, c.2.2)) ++ wc)
  | [], dc, wc, h => h
  | c :: pc, d :: dc, wc, ⟨h1, h2, h3, h4⟩ => by
    refine List.Forall₂.cons ⟨h1, fun x hx => ?_⟩ (capsRel_settle hb pend' pc dc wc h4)
    simp only at hx ⊢
    rw [h2, Nat.add_assoc, hb _ (by (clear * - h3 hx; omega)), Nat.add_assoc]
  | _ :: _, [], _, h => h.elim

/-- With no pending cap, the driver finds a ref's cap where the walk does, with the same bytes. -/
theorem capsRel_find {tr : Trace} {π : ByteArray} (r : Ref) :
    ∀ (dc : List (Ref × Nat)) (wc : List (Ref × Nat × Nat × Nat)),
    List.Forall₂ (fun d c => d.1 = c.1 ∧
      ∀ x < c.2.2.2, π.get! (d.2 + x) = (qOf tr c.2.1).get! (c.2.2.1 + x)) dc wc →
    ∀ {r' : Ref} {ce co nb : Nat}, wc.find? (·.1 == r) = some (r', ce, co, nb) →
    ∃ capOff, (dc.find? (·.1 == r)).map (·.2) = some capOff ∧
      ∀ x < nb, π.get! (capOff + x) = (qOf tr ce).get! (co + x)
  | [], [], _, _, _, _, _, h => by simp only [List.find?_nil, reduceCtorEq] at h
  | d :: dc, ⟨r'', ce', co', nb'⟩ :: wc, h, r', ce, co, nb, hf => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := List.forall₂_cons.mp h
    simp only at h1 h2
    by_cases hc : r'' = r
    · subst hc
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨-, rfl, rfl, rfl⟩ := hf
      exact ⟨d.2, by simp only [h1, BEq.rfl, List.find?_cons_of_pos, Option.map_some], h2⟩
    · have hne : (r'' == r) = false := by simpa using hc
      have hf' : wc.find? (·.1 == r) = some (r', ce, co, nb) := by
        simpa [List.find?_cons, hne] using hf
      obtain ⟨o, ho, hb⟩ := capsRel_find r dc wc h3 hf'
      exact ⟨o, by simpa [List.find?_cons, h1, hne] using ho, hb⟩
  | [], _ :: _, h, _, _, _, _, _ => by simp only [List.forall₂_nil_left_iff, reduceCtorEq] at h
  | _ :: _, [], h, _, _, _, _, _ => by simp only [List.forall₂_nil_right_iff, reduceCtorEq] at h

/-! ## One Fiat–Shamir query -/

/-- The walk after one FS query at entry `w.i`. -/
def WS.stepFS (w : WS) : WS := { w.settle with i := w.i + 1, pend := 0, st := w.i }

/-- The driver after one FS query answered by entry `i`. -/
def dStep (tr : Trace) (i : Nat) (s : DSt) : DSt :=
  { s with log := (qOf tr i, aOf tr i) :: s.log, st := aOf tr i, pend := s.off }

theorem fs_step {p : Params} {tr : Trace} {π : ByteArray} {s : DSt} {w : WS} (hI : Inv p tr π s w)
    (hi : w.i < tr.length) (hn : tr.length = (plan p).length)
    (hP : (plan p).getD w.i default = ⟨.fs w.st, 32 + w.pend⟩) (hG : Good tr w.i ⟨.fs w.st, 32 + w.pend⟩)
    (k : DSt → Digest → OProg Bool) :
    (fsQuery π s k).runSeq (tr.drop w.i) = (k (dStep tr w.i s) (aOf tr w.i)).runSeq (tr.drop (w.i + 1)) ∧
      Inv p tr π (dStep tr w.i s) w.stepFS := by
  obtain ⟨hlen, hpre⟩ := hG
  simp only at hlen hpre
  have hbody : (bl π).drop s.pend = (bl (qOf tr w.i)).drop 32 ++ bodyFrom tr (plan p) (w.i + 1) := by
    rw [hI.body, bodyFrom_cons _ _ (by (clear * - hi hn; omega)), hP]; rfl
  have hcl : ((bl (qOf tr w.i)).drop 32).length = w.pend := by
    rw [List.length_drop, ← size_bl, hlen]; (clear * - w; omega)
  have hq : digestBytes s.st ++ π.extract s.pend s.off = qOf tr w.i := by
    apply ba_ext
    rw [bl_append, bl_digestBytes, hI.st, hI.off, bl_extract_body hbody hcl, ← hpre, List.take_append_drop]
  refine ⟨?_, ⟨?_, rfl, by simp only [dStep, WS.stepFS, add_zero], ?_, ?_, ?_⟩⟩
  · rw [fsQuery, drop_cons_getD tr hi, ask_run _ _ _ (qOf tr w.i, aOf tr w.i) _ hq.symm, hq]; rfl
  · simp only [dStep, WS.stepFS, WS.settle]; rw [take_succ_rev tr hi, hI.log]
  · simp only [dStep, WS.stepFS, WS.settle]
    rw [hI.off, ← hcl]; exact drop_body hbody
  · simp only [dStep]; rw [hI.off, ← hcl]; exact le_of_body hbody hI.le
  · simp only [dStep, WS.stepFS, WS.settle]
    refine capsRel_settle (fun y hy => ?_) _ _ _ _ hI.caps
    rw [get!_body hbody (by (clear * - hcl hy; omega)), get!_bl, getD_drop']

/-! ## The positions -/

/-- The positions `posLoop` draws from the answers of entries `e, e + 1, …` (`n` answers, `rem`
positions still to draw). -/
def posOut (tr : Trace) (h : Nat) : (e n rem : Nat) → List Nat
  | _, 0, _ => []
  | e, n + 1, rem =>
    (List.range (min positionsPerAnswer rem)).map (fun j => (answerBits (aOf tr e) >>> (j * h)) % 2 ^ h) ++
      posOut tr h (e + 1) n (rem - min positionsPerAnswer rem)

/-- The positions one answer gives (`posLoop`'s `ps`). -/
def posBatch (tr : Trace) (h e cnt : Nat) : List Nat :=
  (List.range cnt).map fun j => (answerBits (aOf tr e) >>> (j * h)) % 2 ^ h

theorem posOut_eq (tr : Trace) (h : Nat) : ∀ (n e rem : Nat), rem ≤ positionsPerAnswer * n →
    posOut tr h e n rem =
      (List.range rem).map fun j => (answerBits (aOf tr (e + j / 8)) >>> (j % 8 * h)) % 2 ^ h
  | 0, e, rem, hr => by simp only [posOut, show rem = 0 by simpa [positionsPerAnswer] using hr,
      List.range_zero, List.map_nil]
  | n + 1, e, rem, hr => by
    simp only [posOut]
    rw [posOut_eq tr h n (e + 1) _ (by simp only [positionsPerAnswer, tsub_le_iff_right] at hr ⊢; (clear * - rem n hr; omega))]
    have hc : min positionsPerAnswer rem + (rem - min positionsPerAnswer rem) = rem := by (clear * - rem; omega)
    conv_rhs => rw [← hc, List.range_add, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · refine List.map_congr_left fun j hj => ?_
      have : j < 8 := by simp only [positionsPerAnswer, List.mem_range, lt_min_iff] at hj; (clear * - hj; omega)
      rw [Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, Nat.add_zero]
    · refine List.map_congr_left fun j hj => ?_
      simp only [Function.comp, positionsPerAnswer] at hj ⊢
      by_cases h8 : 8 ≤ rem
      · rw [show min 8 rem = 8 by (clear * - hc h8; omega), show (8 + j) / 8 = j / 8 + 1 by (clear * - j; omega),
          show (8 + j) % 8 = j % 8 by (clear * - j; omega), Nat.add_comm (j / 8) 1, ← Nat.add_assoc]
      · simp only [List.mem_range] at hj; (clear * - hc h8 hj; omega)

theorem stepFS_iter (w : WS) : ∀ n, 1 ≤ n →
    (WS.stepFS^[n] w).i = w.i + n ∧ (WS.stepFS^[n] w).pend = 0 ∧ (WS.stepFS^[n] w).st = w.i + n - 1 ∧
      (WS.stepFS^[n] w).pcaps = [] ∧ (WS.stepFS^[n] w).caps = w.settle.caps
  | 0, h => absurd h (by omega)
  | 1, _ => by simp only [Function.iterate_one, WS.stepFS, WS.settle, Nat.add_left_cancel_iff,
      add_tsub_cancel_right, and_self]
  | n + 2, _ => by
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2, h3, h4, h5⟩ := stepFS_iter w.stepFS (n + 1) (by (clear * - n; omega))
    refine ⟨by rw [h1]; simp only [WS.stepFS, WS.settle]; (clear * -; (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done)), h2, by rw [h3]; simp only [WS.stepFS, WS.settle, Nat.add_succ_sub_one]; (clear * -; (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done)),
      h4, by rw [h5]; simp only [WS.settle, WS.stepFS, List.map_nil, List.nil_append]⟩

theorem posLoop_run {p : Params} {tr : Trace} {π : ByteArray} (hn : tr.length = (plan p).length)
    (hG : AllGood p tr) (h : Nat) (k : DSt → OProg Bool) :
    ∀ (n rem : Nat) (s : DSt) (w : WS), Inv p tr π s w → w.i + n ≤ tr.length →
    (∀ x < n, (plan p).getD (w.i + x) default =
      ⟨.fs (if x = 0 then w.st else w.i + x - 1), if x = 0 then 32 + w.pend else 32⟩) →
    ∃ s', Inv p tr π s' (WS.stepFS^[n] w) ∧ s'.pos = s.pos ++ posOut tr h w.i n rem ∧
      (posLoop π h n rem s k).runSeq (tr.drop w.i) = (k s').runSeq (tr.drop (w.i + n))
  | 0, rem, s, w, hI, _, _ => ⟨s, hI, by simp only [posOut, List.append_nil], by simp only [posLoop, add_zero]⟩
  | n + 1, rem, s, w, hI, hl, hP => by
    have hP0 := hP 0 (by (clear * - n; omega))
    simp only [ite_true, Nat.add_zero] at hP0
    have hG0 : Good tr w.i ⟨.fs w.st, 32 + w.pend⟩ := by rw [← hP0]; exact hG _ (by (clear * - hn hl; omega))
    have hI' := (fs_step (k := fun _ _ => OProg.ret false) hI (by (clear * - hn hl; omega)) hn hP0 hG0).2
    have hI2 : Inv p tr π { (dStep tr w.i s) with
        pos := (dStep tr w.i s).pos ++ posBatch tr h w.i (min positionsPerAnswer rem) } w.stepFS :=
      ⟨hI'.log, hI'.st, hI'.off, hI'.body, hI'.le, hI'.caps⟩
    obtain ⟨s', hI3, hpos3, hrun3⟩ := posLoop_run hn hG h k n (rem - min positionsPerAnswer rem) _ _ hI2
      (by simp only [WS.stepFS, WS.settle]; (clear * - hn hl; omega)) (fun x hx => by
        have := hP (x + 1) (by (clear * - hx; omega))
        rw [show w.i + (x + 1) = w.stepFS.i + x by simp only [WS.stepFS, WS.settle]; (clear * -; (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done))] at this
        rw [this]
        rcases x with _ | x <;> simp only [zero_add, one_ne_zero, ↓reduceIte, WS.stepFS, WS.settle, add_zero, add_tsub_cancel_right, Nat.add_eq_zero_iff, and_false, and_self, Nat.add_succ_sub_one] <;> omega)
    refine ⟨s', by rw [Function.iterate_succ_apply]; exact hI3, ?_, ?_⟩
    · rw [hpos3]; simp only [dStep, posBatch, WS.stepFS, WS.settle, List.append_assoc, posOut]
    · rw [posLoop, (fs_step hI (by (clear * - hn hl; omega)) hn hP0 hG0 _).1]
      rw [show w.i + (n + 1) = w.stepFS.i + n by simp only [WS.stepFS, WS.settle]; (clear * -; (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done)), ← hrun3]
      rfl

/-! ## Merkle paths and openings -/

/-- **The compare rule is the position rule** on a node entry that meets its plan. -/
theorem compare_rule {q : List UInt8} {cur : List UInt8} {b : Prop} [Decidable b] (hq : q.length = 64)
    (h : (if b then q.take 32 else q.drop 32) = cur) :
    (if q.take 32 = cur then q.drop 32 else q.take 32) = (if b then q.drop 32 else q.take 32) := by
  by_cases hb : b
  · rw [if_pos hb] at h; rw [if_pos h, if_pos hb]
  · rw [if_neg hb] at h
    rw [if_neg hb]
    split
    · next h' => rw [h', ← h]
    · rfl

theorem climb_run {p : Params} {tr : Trace} {π : ByteArray} (hn : tr.length = (plan p).length)
    (hG : AllGood p tr) (pe h j : Nat) (k : DSt → Digest → OProg Bool) :
    ∀ (m lvl : Nat) (cur : Digest) (s : DSt) (i : Nat),
    s.log = (tr.take i).reverse → (bl π).drop s.off = bodyFrom tr (plan p) i → s.off ≤ π.size →
    cur = aOf tr (i - 1) → i + m ≤ tr.length →
    (∀ x < m, ∃ cap, (plan p).getD (i + x) default = ⟨.node pe h j (lvl + x) cap, 64⟩) →
    (climb π (posVal tr pe h j) m lvl cur s k).runSeq (tr.drop i) =
      (k { s with off := s.off + 32 * m, log := (tr.take (i + m)).reverse }
        (if m = 0 then cur else aOf tr (i + m - 1))).runSeq (tr.drop (i + m)) ∧
      (bl π).drop (s.off + 32 * m) = bodyFrom tr (plan p) (i + m) ∧ s.off + 32 * m ≤ π.size
  | 0, lvl, cur, s, i, hlog, hb, hle, _, _, _ => by
    refine ⟨?_, by simpa using hb, by simpa using hle⟩
    simp only [climb, Nat.mul_zero, Nat.add_zero, ite_true]
    rw [← hlog]
  | m + 1, lvl, cur, s, i, hlog, hb, hle, hcur, hl, hP => by
    obtain ⟨cap, hPi⟩ := hP 0 (by (clear * - m; omega))
    simp only [Nat.add_zero] at hPi
    obtain ⟨hlen, hhalf, -⟩ := (show Good tr i ⟨.node pe h j lvl cap, 64⟩ by rw [← hPi]; exact hG i (by (clear * - hn hl; omega)))
    have hq64 : (bl (qOf tr i)).length = 64 := by rw [← size_bl]; exact hlen
    have hbody : (bl π).drop s.off =
        (if (posVal tr pe h j >>> lvl) % 2 = 0 then (bl (qOf tr i)).drop 32 else (bl (qOf tr i)).take 32) ++
          bodyFrom tr (plan p) (i + 1) := by
      rw [hb, bodyFrom_cons _ _ (by (clear * - hn hl; omega)), hPi]
      congr 1
      show (if (bl (qOf tr i)).take 32 = (aOf tr (i - 1)).toList then (bl (qOf tr i)).drop 32
        else (bl (qOf tr i)).take 32) = _
      exact compare_rule hq64 hhalf
    have hcl : (if (posVal tr pe h j >>> lvl) % 2 = 0 then (bl (qOf tr i)).drop 32
        else (bl (qOf tr i)).take 32).length = 32 := by
      split <;> simp only [List.length_drop, hq64, Nat.reduceSub, List.length_take,
          Nat.reduceLeDiff, inf_of_le_left]
    have hq : (if (posVal tr pe h j >>> lvl) % 2 = 0 then
        digestBytes cur ++ π.extract s.off (s.off + 32) else π.extract s.off (s.off + 32) ++ digestBytes cur) =
        qOf tr i := by
      apply ba_ext
      split
      · next h0 =>
        rw [bl_append, bl_digestBytes, bl_extract_body hbody hcl, if_pos h0, hcur, ← hhalf, if_pos h0,
          List.take_append_drop]
      · next h0 =>
        rw [bl_append, bl_digestBytes, bl_extract_body hbody hcl, if_neg h0, hcur, ← hhalf, if_neg h0,
          List.take_append_drop]
    have hl' : s.off + 32 ≤ π.size := by rw [← hcl]; exact le_of_body hbody hle
    have hb' : (bl π).drop (s.off + 32) = bodyFrom tr (plan p) (i + 1) := by
      rw [← hcl]; exact drop_body hbody
    obtain ⟨ih1, ih2, ih3⟩ := climb_run hn hG pe h j k m (lvl + 1) (aOf tr i)
      { s with off := s.off + 32, log := (qOf tr i, aOf tr i) :: s.log } (i + 1)
      (by simp only; rw [take_succ_rev tr (by (clear * - hn hl; omega)), hlog]) hb' hl' (by simp only [add_tsub_cancel_right]) (by (clear * - hn hl; omega))
      (fun x hx => by
        obtain ⟨c, hc⟩ := hP (x + 1) (by (clear * - hx; omega))
        exact ⟨c, by rw [show i + 1 + x = i + (x + 1) by (clear * -; (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done)), hc]; congr 2; (clear * -; (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done))⟩)
    refine ⟨?_, ?_, ?_⟩
    · rw [climb, drop_cons_getD tr (by (clear * - hn hl; omega))]
      rw [ask_run _ _ _ (qOf tr i, aOf tr i) _ hq.symm, hq]
      simp only at ih1
      rw [ih1]
      have e1 : i + 1 + m = i + (m + 1) := by (clear * -; (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done))
      have e3 : s.off + 32 + 32 * m = s.off + 32 * (m + 1) := by ring
      have e2 : (if m = 0 then aOf tr i else aOf tr (i + 1 + m - 1)) =
          (if m + 1 = 0 then cur else aOf tr (i + (m + 1) - 1)) := by
        rcases m with _ | m
        · simp only [↓reduceIte, zero_add, one_ne_zero, add_tsub_cancel_right]
        · simp only [Nat.add_one_ne_zero, ite_false]; congr 1; (clear * -; (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done))
      rw [e2, e3, e1]
    · simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 32, show i + 1 + m = i + (m + 1) by (clear * -; (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done))] using ih2
    · have : s.off + 32 + 32 * m = s.off + 32 * (m + 1) := by ring
      simp only at ih3
      (clear * - ih3; omega)

theorem shiftRight_lt_pow {n h k : Nat} (hn : n < 2 ^ h) (hk : k ≤ h) : n >>> k < 2 ^ (h - k) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add,
    Nat.sub_add_cancel hk]
  exact hn

theorem posVal_lt (tr : Trace) (pe h j : Nat) : posVal tr pe h j < 2 ^ h := Nat.mod_lt _ (Nat.two_pow_pos h)

/-- The entries of positions `j₀ … j₀ + m − 1` of an opening. -/
def openPart (L : Level) (pe ce co j₀ m : Nat) : List PE :=
  (List.range' j₀ m).flatMap fun j => ⟨.leaf, L.row⟩ :: (List.range L.path).map fun lvl =>
    ⟨.node pe L.height j lvl (if lvl + 1 = L.path then some (ce, co, L.path) else none), 64⟩

theorem openPlan_eq (L : Level) (pe ce co : Nat) : openPlan L pe ce co = openPart L pe ce co 0 L.t := by
  simp only [openPlan, List.range_eq_range', openPart]

theorem openLoop_run {p : Params} {tr : Trace} {π : ByteArray} (hn : tr.length = (plan p).length)
    (hG : AllGood p tr) (L : Level) (capOff pe ce co nb : Nat)
    (hcap : ∀ x < nb, π.get! (capOff + x) = (qOf tr ce).get! (co + x))
    (hnb : nodeBytes * 2 ^ (L.height - L.path) ≤ nb) (hp1 : 1 ≤ L.path) (hph : L.path ≤ L.height)
    (k : DSt → OProg Bool) :
    ∀ (m j₀ : Nat) (s : DSt) (i : Nat), s.log = (tr.take i).reverse →
    (bl π).drop s.off = bodyFrom tr (plan p) i → s.off ≤ π.size →
    Al (plan p) i (openPart L pe ce co j₀ m) →
    (openLoop π L capOff ((List.range' j₀ m).map (posVal tr pe L.height)) s k).runSeq (tr.drop i) =
      (k { s with
            off := s.off + m * (L.row + 32 * L.path)
            log := (tr.take (i + m * (1 + L.path))).reverse }).runSeq (tr.drop (i + m * (1 + L.path))) ∧
      (bl π).drop (s.off + m * (L.row + 32 * L.path)) = bodyFrom tr (plan p) (i + m * (1 + L.path)) ∧
      s.off + m * (L.row + 32 * L.path) ≤ π.size
  | 0, j₀, s, i, hlog, hb, hle, _ => by
    refine ⟨?_, by simpa using hb, by simpa using hle⟩
    simp only [List.range'_zero, List.map_nil, openLoop, Nat.zero_mul, Nat.add_zero]
    rw [← hlog]
  | m + 1, j₀, s, i, hlog, hb, hle, hal => by
    have hsplit : openPart L pe ce co j₀ (m + 1) = (⟨.leaf, L.row⟩ :: (List.range L.path).map fun lvl =>
        (⟨.node pe L.height j₀ lvl (if lvl + 1 = L.path then some (ce, co, L.path) else none), 64⟩ : PE)) ++
        openPart L pe ce co (j₀ + 1) m := by
      simp only [openPart, List.range'_succ, List.flatMap_cons, List.cons_append]
    rw [hsplit, Al_append] at hal
    obtain ⟨hal1, hal2⟩ := hal
    obtain ⟨hi, hPi⟩ := Al_head hal1
    have hal1' := Al_tail hal1
    simp only [List.length_cons, List.length_map, List.length_range] at hal2
    have hlt : i + 1 + L.path ≤ tr.length := by have := hal1.1; simp only [List.length_cons, List.length_map, List.length_range] at this; (clear * - hn this; omega)
    obtain ⟨hlen, -⟩ := (show Good tr i ⟨.leaf, L.row⟩ by rw [← hPi]; exact hG i (by (clear * - hn hi; omega)))
    have hbody : (bl π).drop s.off = bl (qOf tr i) ++ bodyFrom tr (plan p) (i + 1) := by
      rw [hb, bodyFrom_cons _ _ hi, hPi]; rfl
    have hcl : (bl (qOf tr i)).length = L.row := by rw [← size_bl]; exact hlen
    have hq : π.extract s.off (s.off + L.row) = qOf tr i := ba_ext (bl_extract_body hbody hcl)
    have hb1 : (bl π).drop (s.off + L.row) = bodyFrom tr (plan p) (i + 1) := by
      rw [← hcl]; exact drop_body hbody
    have hle1 : s.off + L.row ≤ π.size := by rw [← hcl]; exact le_of_body hbody hle
    obtain ⟨c1, c2, c3⟩ := climb_run hn hG pe L.height j₀
      (fun s top => if top == digestAt π (capOff + nodeBytes * (posVal tr pe L.height j₀ >>> L.path)) then
        openLoop π L capOff ((List.range' (j₀ + 1) m).map (posVal tr pe L.height)) s k else .ret false)
      L.path 0 (aOf tr i) { s with off := s.off + L.row, log := (qOf tr i, aOf tr i) :: s.log } (i + 1)
      (by simp only; rw [take_succ_rev tr (by (clear * - hn hi; omega)), hlog]) hb1 hle1 (by simp only [add_tsub_cancel_right]) hlt
      (fun x hx => ⟨if x + 1 = L.path then some (ce, co, L.path) else none, by
        have := hal1'.2 x (by simpa using hx)
        rw [this]; simp only [List.getD_eq_getElem?_getD, List.length_map, List.length_range, hx, getElem?_pos, List.getElem_map, List.getElem_range, Option.getD_some, zero_add]⟩)
    -- the cap check holds
    have hlast : Good tr (i + L.path) ((plan p).getD (i + L.path) default) := hG _ (by (clear * - hn hlt; omega))
    have hPl : (plan p).getD (i + L.path) default =
        ⟨.node pe L.height j₀ (L.path - 1) (some (ce, co, L.path)), 64⟩ := by
      have := hal1'.2 (L.path - 1) (by simp only [List.length_map, List.length_range, tsub_lt_self_iff, Order.lt_one_iff, and_true]; (clear * - hp1; omega))
      rw [show i + 1 + (L.path - 1) = i + L.path by (clear * - hp1; omega)] at this
      rw [this]; simp only [List.getD_eq_getElem?_getD, List.length_map, List.length_range,
          show L.path - 1 < L.path by (clear * - hp1; omega), getElem?_pos, List.getElem_map,
          List.getElem_range, show L.path - 1 + 1 = L.path by (clear * - hp1; omega), ↓reduceIte,
          Option.getD_some]
    rw [hPl] at hlast
    obtain ⟨-, -, hcapEq⟩ := hlast
    simp only at hcapEq
    have hidx := shiftRight_lt_pow (posVal_lt tr pe L.height j₀) hph
    have htop : aOf tr (i + L.path) = digestAt π (capOff + nodeBytes * (posVal tr pe L.height j₀ >>> L.path)) := by
      rw [hcapEq, digestAt]
      apply Vector.ext; intro x hx
      simp only [Vector.getElem_ofFn]
      have hb32 : nodeBytes * (posVal tr pe L.height j₀ >>> L.path) + nodeBytes ≤
          nodeBytes * 2 ^ (L.height - L.path) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hidx
      rw [Nat.add_assoc capOff, hcap _ (by simp only [nodeBytes] at hb32 hnb ⊢; (clear * - hnb hidx hx; omega)), Nat.add_assoc]
    obtain ⟨d1, d2, d3⟩ := openLoop_run hn hG L capOff pe ce co nb hcap hnb hp1 hph k m (j₀ + 1)
      { s with off := s.off + L.row + 32 * L.path, log := (tr.take (i + 1 + L.path)).reverse } (i + 1 + L.path)
      rfl (by simpa using c2) (by simpa using c3) (by rw [show i + 1 + L.path = i + (L.path + 1) by (clear * -; (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done))]; exact hal2)
    refine ⟨?_, ?_, ?_⟩
    · rw [List.range'_succ, List.map_cons, openLoop, drop_cons_getD tr (by (clear * - hn hi; omega))]
      rw [ask_run _ _ _ (qOf tr i, aOf tr i) _ hq.symm, hq]
      simp only at c1
      rw [c1]
      simp only [show L.path ≠ 0 by (clear * - hp1; omega), ite_false, show i + 1 + L.path - 1 = i + L.path by (clear * - hp1; omega), ← htop,
        beq_self_eq_true, ite_true]
      simp only at d1
      rw [d1]
      have e : s.off + L.row + 32 * L.path + m * (L.row + 32 * L.path) =
          s.off + (m + 1) * (L.row + 32 * L.path) := by ring
      have e' : i + 1 + L.path + m * (1 + L.path) = i + (m + 1) * (1 + L.path) := by ring
      rw [e, e']
    · have e : s.off + L.row + 32 * L.path + m * (L.row + 32 * L.path) = s.off + (m + 1) * (L.row + 32 * L.path) := by ring
      have e' : i + 1 + L.path + m * (1 + L.path) = i + (m + 1) * (1 + L.path) := by ring
      simpa [e, e'] using d2
    · have e : s.off + L.row + 32 * L.path + m * (L.row + 32 * L.path) = s.off + (m + 1) * (L.row + 32 * L.path) := by ring
      simp only at d3
      (clear * - d3 e; omega)

/-! ## The items -/

theorem Inv.congr {p : Params} {tr : Trace} {π : ByteArray} {s : DSt} {w₁ w₂ : WS} (h : Inv p tr π s w₁)
    (hi : w₁.i = w₂.i) (hp : w₁.pend = w₂.pend) (hs : w₁.st = w₂.st) (hpc : w₁.pcaps = w₂.pcaps)
    (hc : w₁.caps = w₂.caps) : Inv p tr π s w₂ :=
  ⟨hi ▸ h.log, hs ▸ h.st, hp ▸ h.off, hi ▸ h.body, h.le, hp ▸ hpc ▸ hc ▸ h.caps⟩

theorem nPosQ_ge (L : Level) : L.t ≤ positionsPerAnswer * L.nPosQ := by
  simp only [Level.nPosQ, positionsPerAnswer]; (clear * - L; omega)

/-- **One item**: the driver runs it on its entries and continues with the rest. -/
theorem item_step {p : Params} {tr : Trace} {π : ByteArray} (hn : tr.length = (plan p).length)
    (hG : AllGood p tr) (k : DSt → OProg Bool) (its : List Item) (it : Item) (w : WS) (s : DSt)
    (hI : Inv p tr π s w) (hPo : PosInv p tr s w) (hok : (planItem p w it).2.ok = true)
    (hal : Al (plan p) w.i (planItem p w it).1) :
    ∃ s1, Inv p tr π s1 (planItem p w it).2 ∧ PosInv p tr s1 (planItem p w it).2 ∧
      (driveItems p π (it :: its) s k).runSeq (tr.drop w.i) =
        (driveItems p π its s1 k).runSeq (tr.drop (planItem p w it).2.i) := by
  have hlen := hal.1
  cases it with
  | read m =>
    refine ⟨{ s with off := s.off + eBytes * m }, ⟨hI.log, hI.st, ?_, hI.body, hI.le,
      capsRel_wpend (by simp only [planItem, le_add_iff_nonneg_right, zero_le]) _ _ _ hI.caps⟩, hPo, rfl⟩
    simp only [planItem]; rw [hI.off]; (clear * -; (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done))
  | readW m wd =>
    refine ⟨{ s with off := s.off + wd * m }, ⟨hI.log, hI.st, ?_, hI.body, hI.le,
      capsRel_wpend (by simp only [planItem, le_add_iff_nonneg_right, zero_le]) _ _ _ hI.caps⟩, hPo, rfl⟩
    simp only [planItem]; rw [hI.off]; (clear * -; (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done))
  | cap c r =>
    refine ⟨{ s with caps := (r, s.off) :: s.caps, off := s.off + nodeBytes * 2 ^ c },
      ⟨hI.log, hI.st, ?_, hI.body, hI.le, ⟨rfl, hI.off, by simp only [planItem, Std.le_refl], capsRel_wpend (by simp only [planItem, le_add_iff_nonneg_right, zero_le]) _ _ _ hI.caps⟩⟩,
      hPo, rfl⟩
    simp only [planItem]; rw [hI.off]; (clear * -; (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done))
  | sample =>
    have hP0 : (plan p).getD w.i default = ⟨.fs w.st, 32 + w.pend⟩ := by
      simpa [planItem] using (Al_head (es := []) (by simpa [planItem] using hal)).2
    have hG0 : Good tr w.i ⟨.fs w.st, 32 + w.pend⟩ := by rw [← hP0]; exact hG _ (by simp only [planItem, List.length_cons, List.length_nil, zero_add, Order.add_one_le_iff] at hlen; (clear * - hn hlen; omega))
    obtain ⟨hrun, hI1⟩ := fs_step hI (by simp only [planItem, List.length_cons, List.length_nil, zero_add, Order.add_one_le_iff] at hlen; (clear * - hn hlen; omega)) hn hP0 hG0
      (fun s _ => driveItems p π its s k)
    exact ⟨dStep tr w.i s, hI1, fun r hr => hPo r hr, hrun⟩
  | positions r =>
    have hn1 : 1 ≤ (p.level r).nPosQ := by
      simp only [planItem, WS.settle, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.2
    have hPx : ∀ x < (p.level r).nPosQ, (plan p).getD (w.i + x) default =
        ⟨.fs (if x = 0 then w.st else w.i + x - 1), if x = 0 then 32 + w.pend else 32⟩ := by
      intro x hx
      rw [hal.2 x (by simpa [planItem] using hx)]
      simp only [planItem]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx]
      simp only [Option.map_some, Option.getD_some]
      split_ifs <;> rfl
    obtain ⟨s', hI', hpos', hrun'⟩ := posLoop_run (π := π) hn hG (p.level r).height
      (fun s => driveItems p π its s k) (p.level r).nPosQ (p.level r).t { s with pos := [] } w
      ⟨hI.log, hI.st, hI.off, hI.body, hI.le, hI.caps⟩ (by simp only [planItem, List.length_map, List.length_range] at hlen; (clear * - hn hlen; omega)) hPx
    obtain ⟨h1, h2, h3, h4, h5⟩ := stepFS_iter w _ hn1
    refine ⟨s', hI'.congr (by simp only [h1, planItem, WS.settle, Nat.add_left_cancel_iff]) (by simp only [h2, planItem, WS.settle])
      (by simp only [h3, planItem, WS.settle]) (by simp only [h4, planItem, WS.settle])
      (by simp only [h5, planItem]), fun r' hr' => ?_, ?_⟩
    · simp only [planItem, WS.settle, Option.some.injEq] at hr'
      subst hr'
      rw [hpos', List.nil_append, posOut_eq _ _ _ _ _ (nPosQ_ge _)]
      simp only [planItem, WS.settle, List.map_inj_left, List.mem_range, posVal, implies_true]
    · rw [driveItems, hrun']
      simp only [planItem, WS.settle]
  | opening r =>
    cases hf : w.caps.find? (·.1 == r) with
    | none => simp only [planItem, hf, Bool.false_eq_true] at hok
    | some c =>
      obtain ⟨r', ce, co, nb⟩ := c
      simp only [planItem, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        List.isEmpty_iff] at hok hal hlen ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hpend⟩, hpc⟩, hpr⟩, hp1⟩, hph⟩, hnb⟩, hrow⟩, -⟩, -⟩ := hok
      have hcr := hI.caps
      rw [hpc] at hcr
      obtain ⟨capOff, hco, hbytes⟩ := capsRel_find r _ _ hcr hf
      have hpos := hPo r hpr
      have hoff : s.off = s.pend := by rw [hI.off, hpend, Nat.add_zero]
      obtain ⟨o1, o2, o3⟩ := openLoop_run (π := π) hn hG (p.level r) capOff w.pe ce co nb hbytes hnb hp1 hph
        (fun s => driveItems p π its { s with pend := s.off } k) (p.level r).t 0 s w.i hI.log
        (by rw [hoff]; exact hI.body) (by rw [hoff]; exact hI.le) (by rw [← openPlan_eq]; exact hal)
      refine ⟨{ s with
            off := s.off + (p.level r).t * ((p.level r).row + 32 * (p.level r).path)
            log := (tr.take (w.i + (p.level r).t * (1 + (p.level r).path))).reverse
            pend := s.off + (p.level r).t * ((p.level r).row + 32 * (p.level r).path) },
        ⟨by simp only, hI.st, by simp only [hpend, add_zero, Nat.add_left_cancel_iff], by simpa [Nat.mul_comm] using o2,
          by simpa using o3, by show CapsRel tr π _ _ w.pcaps s.caps w.caps; rw [hpc]; exact hcr⟩,
        fun r' hr' => hPo r' hr', ?_⟩
      rw [driveItems]
      simp only [capOffset, hco, hrow, ite_true]
      rw [hpos, List.range_eq_range', o1]
      simp only [Nat.mul_comm]
      rw [← List.range_eq_range', ← hpos]

end Lvm.Replay
end
-- ===== end of `LvmReplayDrive` =====

/-!
# Replay (BLUEPRINT §4.6)

**`VS_replay`**: for every parameter set whose plan passes its static checks (`PlanOk`), every
trace `tr` that is a trace of the schedule (`LinkOk p tr`: the plan's length, and at every entry
the plan's query length and link, which is what Q_link asserts on the stream), and a header that
`V_S` accepts natively,

  `(V_S vk c (reassemble p tr)).runSeq tr = some (F vk c (traceBytesB tr))`,

where `F = decideF p m vk c` is `V_S`'s decision on the stream `Σ = tagTrace ‖ traceBytes tr`.
`drive_replay` is the driver alone (no header check), for any decision `F`.

The proof (`LvmReplayDrive`) runs the driver item by item against the walk that defines the plan:
every query the driver forms from `π = reassemble p tr` and the answers so far is the trace's
entry, because `π` is the concatenation of the entries' contributions and every entry starts with
the state, holds the current node in the half its position bit selects, and ends each path on the
cap node. At the end every body byte has been read (`off = |π|`) and the log is `tr`.

`PlanOk P20`, `PlanOk P8` are decided; `plan_P20`/`plan_P8` check the plan against
WP-11a's schedule tallies (`qS`, `piSize`, the query lengths of `queryList`).
-/

set_option autoImplicit false

namespace Lvm.Replay

open RecursionFast Lvm

theorem items_run {p : Params} {tr : Trace} {π : ByteArray} (hn : tr.length = (plan p).length)
    (hG : AllGood p tr) (k : DSt → OProg Bool) :
    ∀ (its : List Item) (w : WS) (s : DSt), Inv p tr π s w → PosInv p tr s w →
    (planItems p w its).2.ok = true → Al (plan p) w.i (planItems p w its).1 →
    ∃ s', Inv p tr π s' (planItems p w its).2 ∧ PosInv p tr s' (planItems p w its).2 ∧
      (driveItems p π its s k).runSeq (tr.drop w.i) = (k s').runSeq (tr.drop (planItems p w its).2.i)
  | [], w, s, hI, hPo, _, _ => ⟨s, hI, hPo, by simp only [planItems, driveItems]⟩
  | it :: its, w, s, hI, hPo, hok, hal => by
    obtain ⟨hal1, hal2⟩ := Al_planItems p hal
    have hok1 : (planItem p w it).2.ok = true := planItems_ok p _ its hok
    obtain ⟨s1, hI1, hPo1, hrun1⟩ := item_step hn hG k its it w s hI hPo hok1 hal1
    obtain ⟨s', hI', hPo', hrun'⟩ := items_run hn hG k its _ s1 hI1 hPo1 hok hal2
    exact ⟨s', hI', hPo', by rw [hrun1, hrun']; rfl⟩

theorem plan_length (p : Params) : (plan p).length = 2 + (planAll p).1.length := by
  simp only [plan, List.length_cons]; (clear * - p; omega)

theorem bl_reassemble (p : Params) (tr : Trace) : bl (reassemble p tr) = hdr8 ++ bodyFrom tr (plan p) 0 :=
  bl_mk _

/-- **Replay of the driver**: on a trace of the schedule, the driver on the reassembled proof asks
exactly the trace and returns `F` of its stream (any stage: the header to `headerBytesP p`). -/
theorem drive_replayP (p : Params) (hP : PlanOk p) (tr : Trace) (hL : LinkOk p tr)
    (F : ByteArray → Bool) :
    (drive p (reassemble p tr) F).runSeq tr = some (F (traceBytesB tr)) := by
  obtain ⟨hn, hG⟩ := hL
  have hH8 : 8 ≤ headerBytes := by decide
  have hsl : seedLenP p = 32 + (headerBytesP p - 8) := seedLenP_eq p
  have h8 : 8 ≤ headerBytesP p := eight_le_hdrP p
  have hlen2 : 2 ≤ tr.length := by rw [hn, plan_length]; (clear * - p tr; omega)
  set π := reassemble p tr with hπ
  set P := plan p with hPdef
  -- the first two entries
  have hP0 : P.getD 0 default = ⟨.q0, 7⟩ := rfl
  have hP1 : P.getD 1 default = ⟨.fs 0, seedLenP p⟩ := rfl
  obtain ⟨-, hq0⟩ := (show Good tr 0 ⟨.q0, 7⟩ by rw [← hP0]; exact hG 0 (by (clear * - tr p hlen2 hn; omega)))
  obtain ⟨hs1, hq1⟩ := (show Good tr 1 ⟨.fs 0, seedLenP p⟩ by rw [← hP1]; exact hG 1 (by (clear * - tr p hlen2 hn; omega)))
  simp only at hq0 hq1 hs1
  have hPl : 2 ≤ (plan p).length := by rw [← hPdef, ← hn]; exact hlen2
  have hbody0 : (bl π).drop 8 = (bl (qOf tr 1)).drop 32 ++ bodyFrom tr P 2 := by
    rw [hπ, bl_reassemble, List.drop_left' (by rfl : hdr8.length = 8), bodyFrom_cons _ _ (by (clear * - p tr hPl; omega)),
      bodyFrom_cons _ _ (by (clear * - p tr hPl; omega)), hP0, hP1]
    -- the two contributions by name: a closing `rfl` here sent the kernel through `bodyFrom tr (plan p)` (the
    -- schedule's items) to align `[] ++ (c ++ b)` with `c ++ b` (GOLF-DEC2: 4.4 s of kernel time)
    have c0 : contrib tr 0 ⟨.q0, 7⟩ = [] := rfl
    have c1 : contrib tr (0 + 1) ⟨.fs 0, seedLenP p⟩ = (bl (qOf tr 1)).drop 32 := rfl
    rw [c0, c1, List.nil_append]
  have hcl1 : ((bl (qOf tr 1)).drop 32).length = headerBytesP p - 8 := by
    rw [List.length_drop, ← size_bl, hs1, hsl]; (clear * - p tr hsl hs1; omega)
  have hseed : seedQuery π (aOf tr 0) (headerBytesP p) = qOf tr 1 := by
    apply ba_ext
    rw [seedQuery, bl_append, bl_digestBytes, ← hq1,
      show headerBytesP p = 8 + (headerBytesP p - 8) by (clear * - p tr hsl h8 hs1 hcl1; omega), bl_extract_body hbody0 hcl1, List.take_append_drop]
  have hle8 : 8 ≤ π.size := by rw [size_bl, hπ, bl_reassemble]; simp only [hdr8, List.cons_append,
      List.nil_append, List.length_cons, le_add_iff_nonneg_left, zero_le]
  have hbodyH : (bl π).drop (headerBytesP p) = bodyFrom tr P 2 := by
    rw [show headerBytesP p = 8 + ((bl (qOf tr 1)).drop 32).length by rw [hcl1]; (clear * - p tr hsl h8 hs1 hcl1; omega), ← List.drop_drop,
      hbody0, List.drop_left]
  have hleH : headerBytesP p ≤ π.size := by
    have := le_of_body hbody0 hle8; rw [hcl1] at this
    (clear * - p π tr hsl h8 hs1 hcl1 this; omega)
  -- the walk from entry 2
  have hI0 : Inv p tr π ⟨headerBytesP p, headerBytesP p, aOf tr 1,
      [(seedQuery π (aOf tr 0) (headerBytesP p), aOf tr 1), (q0Query, aOf tr 0)], [], []⟩ w0 := by
    refine ⟨?_, rfl, rfl, hbodyH, hleH, List.Forall₂.nil⟩
    show _ = (tr.take 2).reverse
    rw [hseed, ← hq0]
    have e0 := entry_eq tr (i := 0) (by (clear * - tr p hlen2 hn; omega))
    have e1 := entry_eq tr (i := 1) (by (clear * - tr p hlen2 hn; omega))
    rw [show 2 = 0 + 1 + 1 from rfl, List.take_add_one, List.take_add_one, List.take_zero,
      List.getElem?_eq_getElem (by (clear * - tr p hlen2 hn; omega)), List.getElem?_eq_getElem (by (clear * - tr p hlen2 hn; omega)), ← e0, ← e1]
    rfl
  have hal : Al P w0.i (planAll p).1 := by
    refine ⟨by simp only [w0, hPdef, plan_length]; (clear * - p tr; omega), fun x hx => ?_⟩
    simp only [w0, hPdef, plan, List.getD_eq_getElem?_getD]
    rw [show 2 + x = x + 1 + 1 by (clear * - x p tr; omega)]
    simp only [List.getElem?_cons_succ]
  obtain ⟨hok, hpend, -⟩ := hP
  obtain ⟨s', hI', -, hrun⟩ := items_run (π := π) hn hG
    (fun s => .ret (s.off == π.size && F (streamOf s.log))) (schedule p) w0 _ hI0
    (fun _ h => by simp only [w0, reduceCtorEq] at h) hok hal
  have hend : (planAll p).2.i = tr.length := by
    rw [planAll, planItems_i, hn, plan_length]; simp only [w0, planAll, Nat.add_left_cancel_iff]
  have hoff : s'.off = π.size := by
    have h1 := hI'.off
    have h2 := hI'.body
    have h3 := hI'.le
    rw [show (planItems p w0 (schedule p)).2 = (planAll p).2 from rfl] at h1 h2
    rw [hpend] at h1
    rw [hend, hn, bodyFrom_end _ _ le_rfl, List.drop_eq_nil_iff, ← size_bl] at h2
    (clear * - s' π p tr h1 h2 h3; omega)
  have hlog : s'.log = tr.reverse := by
    rw [hI'.log, show (planItems p w0 (schedule p)).2 = (planAll p).2 from rfl, hend, List.take_length]
  -- run
  have htr : tr = (qOf tr 0, aOf tr 0) :: (qOf tr 1, aOf tr 1) :: tr.drop 2 := by
    rw [← drop_cons_getD tr (i := 1) (by (clear * - tr p hlen2 hn s' hend; omega)), ← drop_cons_getD tr (i := 0) (by (clear * - tr p hlen2 hn s' hend; omega))]; rfl
  have hrun' := hrun
  rw [show (planItems p w0 (schedule p)).2 = (planAll p).2 from rfl, hend, List.drop_length] at hrun'
  conv_lhs => rw [htr]
  simp only [drive, OProg.runSeq, hq0, ite_true, hseed]
  simp only [w0, hseed] at hrun'
  rw [hrun']
  simp only [OProg.runSeq, hoff, BEq.rfl, streamOf, hlog, List.reverse_reverse, Bool.true_and]

/-! ## The production and test sets -/

/-- `P20` with its WHIR levels written out (`levels_P20`, `t_P20`), so that the kernel does not
recompute the query counts at every use. -/
def P20L : Params := { P20 with
  mainLevels := [⟨0, 6, 17, 2, 19, 8, 11, 115, 376⟩, ⟨1, 4, 13, 3, 16, 7, 9, 77, 384⟩,
    ⟨2, 4, 9, 4, 13, 7, 6, 58, 384⟩]
  recLevels := [] }

theorem P20_eq : P20 = P20L := by
  have h1 : P20.mainLevels = P20L.mainLevels := by decide +kernel
  have h2 : P20.recLevels = P20L.recLevels := by decide +kernel
  show P20 = { P20 with mainLevels := P20L.mainLevels, recLevels := P20L.recLevels }
  rw [← h1, ← h2]

set_option maxRecDepth 200000 in
/-- `PlanOk P20` and the walk's last entry (WP-16b: one decision; the plan's length from it by
`plan_length`, `planItems_i`, without evaluating the entries). -/
theorem planSt_P20 : PlanOk P20 ∧ (planAll P20).2.i = 3895 := by
  -- the schedule from `phases_P20_lit` (GOLF-MID's literal), not rebuilt here (GOLF-DEC3)
  rw [PlanOk, planAll, schedule, phases_P20_lit, P20_eq]; decide +kernel

theorem planOk_P20 : PlanOk P20 := planSt_P20.1

end Lvm.Replay

end ScopeLvmReplay

section ScopeLvmQWhirFold


/-!
# QA2: WHIR row folds (`foldRow0`, `foldRowE`) as builder gadgets

The hot loop of `Q_arith` (BLUEPRINT §4.6): per opened position `q`, the fold of its row
`Σ_k eq(α, k) · row_q[k]` (`LvmDecideWhir.foldRow0`, `foldRowE`). Per chunk of `2^a` positions:
one loop of dims `[l, a]` (word `k` fastest) with **one template row**, a running sum over all
`(q, k)`: `acc(k + 2^l q) = row_q[k] · e[k] + acc(previous)` (`Opd.prev`; at iteration 0 it reads
whatever cell precedes the loop); then a loop of dims `[a]` taking differences of prefix cells
(`prefix_diff`: characteristic 2, so no zero prologue is needed). Cost per position: level 0,
`2^l` `E·K` rows (14 words) + one `lin` (12); later levels `2^l` × (`loadE` 10 + `E·E` 16) + one
`lin`. Two pieces per chunk.

* `rowFold0 l a lb S er`: word `k` of position `q` is the `K` cell `lb + k + S·q` (a stream lane);
  `e[k]` is the `E` cell `er + k`. For an occupied width `w ≤ 2^l`, these cells hold
  `eq[w − 1 − k]` for `k < w` and zero for `w ≤ k < 2^l`: `foldRow0` pairs `eq[k]` with
  word `w − 1 − k`, and the loop's remaining lane reads meet zero weights.
* `rowFoldE l a lb S er`: scalar `k` of position `q` is lanes `lb + 3k + S·q + (0, 1, 2)` (a
  `loadE` row); `e[k]` the `eq` table in natural order.

`rowFold0_spec` and `rowFoldE_spec` express the fold cells as sums of cells. `rowFold0_window`
identifies the level-zero fold with `F`'s `foldRow0` of the `w` occupied words; `rowFoldE_eq`
identifies the later-level fold with `F`'s `foldRowE` of the full row.
-/

set_option autoImplicit false

namespace Lvm.Loop.Build

open Lvm.Loop

/-- Level-0 row folds of `2^a` positions with `2^l` words each; the fold cells. -/
def rowFold0 (l a lb S er : Nat) : BM (Nat → Cell) := do
  let p ← getPtr
  let _ ← loop [l, a] [⟨.muladd, .E, [.abs ⟨.K, lb, [1, S]⟩, .abs ⟨.E, er, [1, 0]⟩, .prev 0]⟩]
  let d ← loop [a] [⟨.lin 1 0, .E,
    [.abs ⟨.E, p.e - 1 + 1 * 2 ^ l, [1 * 2 ^ l]⟩, .abs ⟨.E, p.e - 1, [1 * 2 ^ l]⟩]⟩]
  pure fun q => d.cell 0 q

/-- Later-level row folds of `2^a` positions with `2^l` `E` scalars each; the fold cells. -/
def rowFoldE (l a lb S er : Nat) : BM (Nat → Cell) := do
  let p ← getPtr
  let _ ← loop [l, a]
    [⟨.loadE, .E, [.abs ⟨.K, lb, [3, S]⟩, .abs ⟨.K, lb + 1, [3, S]⟩, .abs ⟨.K, lb + 2, [3, S]⟩]⟩,
     ⟨.muladd, .E, [.cur 0, .abs ⟨.E, er, [1, 0]⟩, .prev 1]⟩]
  let d ← loop [a] [⟨.lin 1 0, .E,
    [.abs ⟨.E, p.e - 1 + 2 * 2 ^ l, [2 * 2 ^ l]⟩, .abs ⟨.E, p.e - 1, [2 * 2 ^ l]⟩]⟩]
  pure fun q => d.cell 0 q

theorem unflat_lt {l a x : Nat} (hx : x < 2 ^ (l + a)) :
    unflat [l, a] x = [x % 2 ^ l, x / 2 ^ l] := by
  have : x / 2 ^ l < 2 ^ a := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm]; exact hx
  simp [unflat, Nat.mod_eq_of_lt this]

theorem split_la {l q i : Nat} (hi : i < 2 ^ l) :
    (2 ^ l * q + i) % 2 ^ l = i ∧ (2 ^ l * q + i) / 2 ^ l = q := by
  constructor
  · rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hi
  · rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hi, Nat.add_zero]

theorem flat_split {l x : Nat} : x = x % 2 ^ l + 2 ^ l * (x / 2 ^ l) := by
  have := Nat.div_add_mod x (2 ^ l); omega

variable {c : Ctx} {M : Mem}

/-- The difference loop: from a prefix law on the cells `p₀ + w·m`, its cell `q` is the window
sum. -/
theorem diff_spec {p : Ptr} {l a w p₀ : Nat} (f : Nat → FE)
    (h : SegsHold c M p (loop [a] [⟨.lin 1 0, .E,
      [.abs ⟨.E, p₀ + w * 2 ^ l, [w * 2 ^ l]⟩, .abs ⟨.E, p₀, [w * 2 ^ l]⟩]⟩] p).2)
    (hpre : ∀ m ≤ 2 ^ (l + a), M.e (p₀ + w * m) = M.e p₀ + ∑ i ∈ Finset.range m, f i)
    {q : Nat} (hq : q < 2 ^ a) :
    ((loop [a] [⟨.lin 1 0, .E,
      [.abs ⟨.E, p₀ + w * 2 ^ l, [w * 2 ^ l]⟩, .abs ⟨.E, p₀, [w * 2 ^ l]⟩]⟩] p).1.cell 0 q).val M =
      ∑ i ∈ Finset.range (2 ^ l), f (2 ^ l * q + i) := by
  have hr := loop_rel h (jf := q) (t := 0) (by simpa using hq) (by simp)
  simp only [LRel, List.getD_cons_zero, LoopOut.arg, List.getD_cons_succ, loop_apply,
    Opd.val_abs, Mem.rd_E, Addr.at, dot, unflat, Nat.mod_eq_of_lt hq] at hr
  have hq1 : 2 ^ l * (q + 1) ≤ 2 ^ (l + a) := by rw [pow_add]; exact Nat.mul_le_mul_left _ hq
  rw [loop_apply, hr, show p₀ + w * 2 ^ l + (w * 2 ^ l * q + 0) = p₀ + w * (2 ^ l * q + 2 ^ l) by ring,
    show p₀ + (w * 2 ^ l * q + 0) = p₀ + w * (2 ^ l * q) by ring,
    hpre _ (by rw [← Nat.mul_succ]; exact hq1),
    hpre _ (le_trans (Nat.mul_le_mul_left _ (by (clear * -; omega))) hq1), ofK_one, ofK_zero, one_mul, add_zero]
  exact prefix_diff _ _ _ _

theorem rowFold0_step {p : Ptr} {l a lb S er : Nat} {x : Nat}
    (h : SegsHold c M p (loop [l, a]
      [⟨.muladd, .E, [.abs ⟨.K, lb, [1, S]⟩, .abs ⟨.E, er, [1, 0]⟩, .prev 0]⟩] p).2)
    (hx : x < 2 ^ (l + a)) :
    M.e (p.e + 1 * x) = FE.ofK (M.k (lb + x % 2 ^ l + S * (x / 2 ^ l))) * M.e (er + x % 2 ^ l) +
      M.e (p.e - 1 + 1 * x) := by
  have hx' : x < 2 ^ [l, a].sum := by simpa using hx
  have hr := loop_rel h (jf := x) (t := 0) hx' (by simp)
  simp only [LRel, List.getD_cons_zero, LoopOut.arg, List.getD_cons_succ, loop_apply,
    LoopOut.cell_val, Opd.val_abs] at hr
  rw [Opd.val_prev M _ hx'] at hr
  simp [lrank, ltw, LRow.w, Row.w, Row.writes, Ptr.at, Addr.at, dot, unflat_lt hx] at hr
  simp only [Mem.rd_E, Mem.rd_K, Nat.one_mul] at hr ⊢
  rw [hr, ← Nat.add_assoc]

theorem rowFoldE_step {p : Ptr} {l a lb S er : Nat} {x : Nat}
    (h : SegsHold c M p (loop [l, a]
      [⟨.loadE, .E, [.abs ⟨.K, lb, [3, S]⟩, .abs ⟨.K, lb + 1, [3, S]⟩, .abs ⟨.K, lb + 2, [3, S]⟩]⟩,
       ⟨.muladd, .E, [.cur 0, .abs ⟨.E, er, [1, 0]⟩, .prev 1]⟩] p).2)
    (hx : x < 2 ^ (l + a)) :
    M.e (p.e + 1 + 2 * x) =
      (⟨M.k (lb + 3 * (x % 2 ^ l) + S * (x / 2 ^ l)), M.k (lb + 1 + 3 * (x % 2 ^ l) + S * (x / 2 ^ l)),
        M.k (lb + 2 + 3 * (x % 2 ^ l) + S * (x / 2 ^ l))⟩ : FE) * M.e (er + x % 2 ^ l) +
      M.e (p.e + 1 - 2 + 2 * x) := by
  have hx' : x < 2 ^ [l, a].sum := by simpa using hx
  have hl := loop_rel h (jf := x) (t := 0) hx' (by simp)
  have hr := loop_rel h (jf := x) (t := 1) hx' (by simp)
  simp only [LRel, List.getD_cons_zero, LoopOut.arg, List.getD_cons_succ, loop_apply,
    LoopOut.cell_val, Opd.val_abs] at hl hr
  rw [Opd.val_prev M _ hx', Opd.val_cur M _ hx'] at hr
  simp [lrank, ltw, LRow.w, Row.w, Row.writes, Ptr.at, Addr.at, dot, unflat_lt hx,
    LoopOut.cell_val] at hl hr
  simp only [Mem.rd_E, Mem.rd_K] at hl hr ⊢
  rw [loadE_eq] at hl
  have e := flat_split (l := l) (x := x)
  rw [hr, hl, show p.e - 1 + 2 * x = p.e + 1 - 2 + 2 * x by (clear * -; omega)]
  congr 3 <;> ring_nf

/-- **Level-0 row folds**: fold cell `q` is `Σ_k word_q[k] · e[k]`. -/
theorem rowFold0_spec {p : Ptr} {l a lb S er : Nat} (h : SegsHold c M p (rowFold0 l a lb S er p).2)
    (hp : 1 ≤ p.e) {q : Nat} (hq : q < 2 ^ a) :
    ((rowFold0 l a lb S er p).1 q).val M =
      ∑ k ∈ Finset.range (2 ^ l), FE.ofK (M.k (lb + k + S * q)) * M.e (er + k) := by
  simp only [rowFold0, bind_apply, getPtr, pure_apply, List.nil_append, List.append_nil,
    Ptr.adv_nil] at h ⊢
  rw [segsHold_append] at h
  let f : Nat → FE := fun x =>
    FE.ofK (M.k (lb + x % 2 ^ l + S * (x / 2 ^ l))) * M.e (er + x % 2 ^ l)
  have hpre := prefix_cells M.e p.e 1 (2 ^ (l + a)) hp f fun x hx => rowFold0_step h.1 hx
  rw [diff_spec f h.2 hpre hq]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hm, hdv⟩ := split_la (q := q) (Finset.mem_range.mp hi)
  simp only [f, hm, hdv]

/-- **Later-level row folds**: fold cell `q` is `Σ_k row_q[k] · e[k]`, `row_q[k]` the `E` scalar
in lanes `lb + 3k + S·q + (0, 1, 2)`. -/
theorem rowFoldE_spec {p : Ptr} {l a lb S er : Nat} (h : SegsHold c M p (rowFoldE l a lb S er p).2)
    (hp : 1 ≤ p.e) {q : Nat} (hq : q < 2 ^ a) :
    ((rowFoldE l a lb S er p).1 q).val M =
      ∑ k ∈ Finset.range (2 ^ l), (⟨M.k (lb + 3 * k + S * q), M.k (lb + 1 + 3 * k + S * q),
        M.k (lb + 2 + 3 * k + S * q)⟩ : FE) * M.e (er + k) := by
  simp only [rowFoldE, bind_apply, getPtr, pure_apply, List.nil_append, List.append_nil,
    Ptr.adv_nil] at h ⊢
  rw [segsHold_append] at h
  let f : Nat → FE := fun x =>
    (⟨M.k (lb + 3 * (x % 2 ^ l) + S * (x / 2 ^ l)), M.k (lb + 1 + 3 * (x % 2 ^ l) + S * (x / 2 ^ l)),
      M.k (lb + 2 + 3 * (x % 2 ^ l) + S * (x / 2 ^ l))⟩ : FE) * M.e (er + x % 2 ^ l)
  have hpre := prefix_cells M.e (p.e + 1) 2 (2 ^ (l + a)) (by (clear * - hp; omega)) f
    fun x hx => rowFoldE_step h.1 hx
  rw [show p.e + 1 - 2 = p.e - 1 by (clear * - hp; omega)] at hpre
  rw [diff_spec f h.2 hpre hq]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hm, hdv⟩ := split_la (q := q) (Finset.mem_range.mp hi)
  simp only [f, hm, hdv]

/-! ## Equivalence with `F` -/

/-- **Q_arith_eq, the level-0 fold of a narrowed leaf** (Z2): when the table's cells `er + k` hold
`eq[w − 1 − k]` for `k < w` and zero for `w ≤ k < 2^l`, the loop is `F`'s `foldRow0` of the leaf's
`w` words at byte `8 (lb + S q)` (the lanes it reads past them meet zero cells). -/
theorem rowFold0_window {p : Ptr} {l a lb S er : Nat} (h : SegsHold c M p (rowFold0 l a lb S er p).2)
    (hp : 1 ≤ p.e) (sig : ByteArray) (eq : Array FE) {q w : Nat} (hq : q < 2 ^ a) (hw : w ≤ 2 ^ l)
    (hS : ∀ k < w, M.k (lb + k + S * q) = lane sig (lb + k + S * q))
    (he : ∀ k < w, M.e (er + k) = eq.getD (w - 1 - k) 0)
    (hz : ∀ k, w ≤ k → k < 2 ^ l → M.e (er + k) = 0) :
    ((rowFold0 l a lb S er p).1 q).val M = foldRow0 sig eq (8 * (lb + S * q)) w := by
  rw [rowFold0_spec h hp hq, foldRow0_eq]
  conv_rhs => rw [← Finset.sum_range_reflect]
  calc
    _ = ∑ k ∈ Finset.range w, FE.ofK (M.k (lb + k + S * q)) * M.e (er + k) := by
      symm
      apply Finset.sum_subset (Finset.range_mono hw)
      intro k hk hkw
      rw [hz k (by simpa using hkw) (Finset.mem_range.mp hk), mul_zero]
    _ = _ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [hS k hk', he k hk', lane]
      rw [show w - 1 - (w - 1 - k) = k by (clear * - hk'; omega),
        show 8 * (lb + k + S * q) = 8 * (lb + S * q) + 8 * k by ring]

/-- **Q_arith_eq, later-level row fold**: `F`'s `foldRowE` of the row at byte `8 (lb + S q)`. -/
theorem rowFoldE_eq {p : Ptr} {l a lb S er : Nat} (h : SegsHold c M p (rowFoldE l a lb S er p).2)
    (hp : 1 ≤ p.e) (sig : ByteArray) (eq : Array FE) {q : Nat} (hq : q < 2 ^ a)
    (hS : ∀ k < 2 ^ l, ∀ c < 3, M.k (lb + c + 3 * k + S * q) = lane sig (lb + c + 3 * k + S * q))
    (he : ∀ k < 2 ^ l, M.e (er + k) = eq.getD k 0) :
    ((rowFoldE l a lb S er p).1 q).val M = foldRowE sig eq (8 * (lb + S * q)) (2 ^ l) := by
  rw [rowFoldE_spec h hp hq, foldRowE_eq]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have h0 := hS k hk' 0 (by (clear * -; omega))
  have h1' := hS k hk' 1 (by (clear * -; omega))
  have h2 := hS k hk' 2 (by (clear * -; omega))
  simp only [Nat.add_zero] at h0
  have key : (⟨lane sig (lb + 3 * k + S * q), lane sig (lb + 1 + 3 * k + S * q),
      lane sig (lb + 2 + 3 * k + S * q)⟩ : FE) = feAt sig (8 * (lb + S * q) + 24 * k) := by
    have e0 : 8 * (lb + 3 * k + S * q) = 8 * (lb + S * q) + 24 * k := by ring
    have e1 : 8 * (lb + 1 + 3 * k + S * q) = 8 * (lb + S * q) + 24 * k + 8 := by ring
    have e2 : 8 * (lb + 2 + 3 * k + S * q) = 8 * (lb + S * q) + 24 * k + 16 := by ring
    simp only [lane, feAt]
    rw [e0, e1, e2]
  rw [h0, h1', h2, he k hk', key]

end Lvm.Loop.Build

end ScopeLvmQWhirFold

section ScopeLvmQLinkArith



-- (GOLF2: 29 declarations that `certified` does not use moved verbatim to `LvmQTypedHarZOff`, outside its import closure.)

/-!
# QA1 links: closed forms of the `CH` and `KS` link checks of `M3.ofParts` (the links of the former `M3.v0`) (WP-11b QA1)

`F`'s link functions (`LvmDecideV0`: `chShiftTarget0`, `chSc2Target0`, `chLink0`, `ksLink0`, WP-15a's
links, reviewed correct by WP-8) read `eq` tables as arrays (`eqKernelA`) and the shift kernel as
an `O(n²)` sum (`shiftEval`); `ksLink0`'s `contShift` sums over ≈ 9 k rows of two `2^ksLog` tables (`2^14` at `P20`, KS14).
The circuit evaluates the same values in `O(log)` rows; this module proves the forms equal:

* `eqKernel_getD`, `eqKernelA_eq`: `eqKernel a` at `z` is WP-10's `eqW a z` (first coordinate the
  low bit); `eqKernelA a = (eqKernel a).toArray`.
* `padConst_eq`, `chShiftTarget0_eq`: `C(1 + eq(ρ, 1ⁿ))` from six `eq` entries.
* `shiftEval_cons`: the shift kernel's low-bit recursion `S(x₀x, y₀y) = (1+x₀)y₀·eq(x,y) + x₀(1+y₀)·S(x,y)`
  (FR `FRShift.shiftPair`'s recursion, rf-k flock-recursive `FRShift.lean@8bff272b`; proved here for
  `F`'s index form directly).
* `chLink_sum_eq`: `Σ_q W̃(μ, q)·yS_q = α·Σ_{q<56} eq(ζ, q+8)·yS_q + β·Σ_{q<8} eq(ζ, q)·yS_{q+56}`,
  `α = Σ_m eq(μ,m)eq(λ,m)`, `β = Σ_m eq(μ,m)eq(λ,m+1)`.
* `contShift_eq`: `contShift` = `pre(B−1) + pre(K+30) + pre(K−1)` with `K = 2^r + 400`,
  `pre(H) = Σ_{k<H} eq(ρ', k)·eq(ρ, k+1)` in closed form by a low-bit recursion with three values
  per level (`preCF`, **`preCF_eq`**).
-/

set_option autoImplicit false

namespace Lvm.Q1

open Lvm Lvm.Loop

/-! ## `eq` tables -/

/-- One doubling of `eqKernel`. -/
def eqStep (out : List FE) (r : FE) : List FE := out.map (· * (1 + r)) ++ out.map (· * r)

theorem eqKernel_foldl (a : List FE) : eqKernel a = a.foldl eqStep [1] := rfl

theorem sub_eq_add' (a b : FE) : a - b = a + b := CharTwo.sub_eq_add a b

theorem eqStep_length (out : List FE) (r : FE) : (eqStep out r).length = 2 * out.length := by
  simp [eqStep]; omega

theorem eqStep_getD (out : List FE) (r : FE) {w : Nat} (hw : w < 2 * out.length) :
    (eqStep out r).getD w 0 =
      if w < out.length then out.getD w 0 * (1 + r) else out.getD (w - out.length) 0 * r := by
  unfold eqStep
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; (clear * - h; omega))]
    simp only [List.length_map, List.getElem?_map]
    rw [List.getD_eq_getElem?_getD]
    cases out[w - out.length]? <;> simp

theorem foldl_eqStep_length : ∀ (a acc : List FE), (a.foldl eqStep acc).length = acc.length * 2 ^ a.length
  | [], acc => by simp
  | r :: rs, acc => by
    rw [List.foldl_cons, foldl_eqStep_length rs, eqStep_length, List.length_cons, pow_succ]; ring

theorem foldl_eqStep_getD : ∀ (a acc : List FE) (z : Nat), z < acc.length * 2 ^ a.length →
    (a.foldl eqStep acc).getD z 0 = acc.getD (z % acc.length) 0 * eqW a (z / acc.length)
  | [], acc, z, hz => by
    simp only [List.foldl_nil, List.length_nil, pow_zero, Nat.mul_one] at hz ⊢
    rw [Nat.mod_eq_of_lt hz]; simp [eqW]
  | r :: rs, acc, z, hz => by
    have hN : 0 < acc.length := by
      rcases Nat.eq_zero_or_pos acc.length with h | h
      · rw [h] at hz; simp at hz
      · exact h
    rw [List.foldl_cons, foldl_eqStep_getD rs (eqStep acc r) z
      (by rw [eqStep_length]; simp [pow_succ] at hz ⊢; nlinarith), eqStep_length]
    have hw : z % (2 * acc.length) < 2 * acc.length := Nat.mod_lt _ (by (clear * - hN; omega))
    rw [eqStep_getD acc r hw, eqW]
    have hdiv : z / (2 * acc.length) = z / acc.length / 2 := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [hdiv]
    have key : z % (2 * acc.length) = z % acc.length + acc.length * (z / acc.length % 2) := by
      rw [Nat.mul_comm 2 acc.length, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one (z / acc.length) with h0 | h1
    · rw [key, h0, Nat.mul_zero, Nat.add_zero, if_pos (Nat.mod_lt _ hN), if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))]
      rw [sub_eq_add']; ring
    · rw [key, h1, Nat.mul_one, if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)), if_pos rfl, Nat.add_sub_cancel]
      ring

/-- **`eqKernel a` at `z` is `eq(a, z)`** (`eqW`, first coordinate the low bit). -/
theorem eqKernel_getD (a : List FE) {z : Nat} (hz : z < 2 ^ a.length) :
    (eqKernel a).getD z 0 = eqW a z := by
  rw [eqKernel_foldl, foldl_eqStep_getD a [1] z (by simpa using hz)]
  simp [Nat.mod_one]

theorem eqKernel_length_lk (a : List FE) : (eqKernel a).length = 2 ^ a.length := by
  rw [eqKernel_foldl, foldl_eqStep_length]; simp

theorem eqKernelA_foldl : ∀ (a acc : List FE),
    a.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) acc.toArray =
      (a.foldl eqStep acc).toArray
  | [], acc => rfl
  | r :: rs, acc => by
    rw [List.foldl_cons, List.foldl_cons, ← eqKernelA_foldl rs]
    congr 1
    simp [eqStep]

theorem eqKernelA_eq (a : List FE) : eqKernelA a = (eqKernel a).toArray :=
  eqKernelA_foldl a [1]

theorem arr_getD (l : List FE) (i : Nat) : l.toArray.getD i 0 = l.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- An `eqKernelA` entry. -/
theorem eqKernelA_getD (a : List FE) {z : Nat} (hz : z < 2 ^ a.length) :
    (eqKernelA a).getD z 0 = eqW a z := by
  rw [eqKernelA_eq, arr_getD, eqKernel_getD a hz]

/-! ## List sums and products as `Finset` sums -/

theorem list_sum_range (f : Nat → FE) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n, Finset.sum_range_succ]
    simp

theorem foldl_mul (a : FE) (l : List FE) : l.foldl (· * ·) a = a * l.prod := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih, mul_assoc]

/-- `eqEval` of two points of length `n`: `Π (1 + x_i + y_i)`. -/
theorem eqEval_cons (x0 y0 : FE) (x y : List FE) : eqEval (x0 :: x) (y0 :: y) = (1 + x0 + y0) * eqEval x y := by
  unfold eqEval
  rw [List.zipWith_cons_cons, List.foldl_cons, foldl_mul, foldl_mul]
  ring

/-! ## The `CH` link -/

/-! ## The `KS` link: interval shift sums in closed form -/

end Lvm.Q1

end ScopeLvmQLinkArith

section ScopeLvmQLinkArithRead



-- (GOLF2: 14 declarations that `certified` does not use moved verbatim to `LvmQTypedHarZOff`, outside its import closure.)

/-!
# QA1 links: what `F` reads in the link phases (phases 5 and 7 of `decideProg`)

`chLinkPhase`, `ksLinkPhase` are the two link phases of `decideProg` (`LvmDecide`, lines "5] CH link",
"7] KS link"), verbatim, as `DM` programs. **`chLinkPhase_run`**, **`ksLinkPhase_run`**: on any reader
state `s`, at position `P = s.ent + s.msg`, the phase reads the view `feAt Σ` at fixed offsets from `P`
(`chLinkView`, `ksLinkView`: every sample, sumcheck and scalar of the phase), adds exactly the link's
check to `ok`, and moves the position by a constant (`chLinkLen`, `ksLinkLen`).
-/

set_option autoImplicit false

namespace Lvm.Q1

open Lvm DM

section
/- `feAt` sealed here: `congr 1` below otherwise tries to close the tail goal by unfolding `feAt` into byte reads
(a failing defeq of 20 s); the proof term is the same. -/
attribute [local irreducible] feAt

theorem samples_val (sig : ByteArray) : ∀ (n : Nat) (s : RS),
    (samples n sig s).1 = (List.range n).map fun i => feAt sig (s.ent + s.msg + 40 + 72 * i)
  | 0, s => rfl
  | n + 1, s => by
    have e : (samples (n + 1) sig s).1 = feAt sig (s.ent + 40 + s.msg) ::
        (samples n sig ⟨s.ent + 72 + s.msg, 0, s.ok⟩).1 := rfl
    rw [e, samples_val sig n, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def]
    rw [show s.ent + 40 + s.msg = s.ent + s.msg + 40 + 72 * 0 by omega]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [show s.ent + 72 + s.msg + 0 + 40 + 72 * i = s.ent + s.msg + 40 + 72 * (i + 1) by omega]

end

/-- One step of `samples`, evaluated (the kernel unfolds the left side once; `samples_st` rewrites
with it instead of comparing two `samples` terms by `rfl`). -/
theorem samples_succ_run (sig : ByteArray) (n : Nat) (s : RS) : samples (n + 1) sig s =
    (feAt sig (s.ent + 40 + s.msg) :: (samples n sig ⟨s.ent + 72 + s.msg, 0, s.ok⟩).1,
      (samples n sig ⟨s.ent + 72 + s.msg, 0, s.ok⟩).2) := rfl

theorem samples_st (sig : ByteArray) : ∀ (n : Nat) (s : RS), 1 ≤ n →
    (samples n sig s).2 = ⟨s.ent + s.msg + 72 * n, 0, s.ok⟩
  | 0, _, h => by omega
  | 1, s, _ => by
    show (⟨s.ent + 72 + s.msg, 0, s.ok⟩ : RS) = _
    rw [show s.ent + 72 + s.msg = s.ent + s.msg + 72 * 1 by omega]
  | n + 2, s, _ => by
    have e : (samples (n + 2) sig s).2 = (samples (n + 1) sig ⟨s.ent + 72 + s.msg, 0, s.ok⟩).2 := by
      rw [samples_succ_run]
    rw [e, samples_st sig (n + 1) _ (by omega)]
    simp only []
    rw [show s.ent + 72 + s.msg + 0 + 72 * (n + 1) = s.ent + s.msg + 72 * (n + 2) by omega]

/-- `n` challenges from position `P`: the answers at `P + 40 + 72i`. -/
theorem samples_run (sig : ByteArray) (n : Nat) (s : RS) (hn : 1 ≤ n) :
    samples n sig s = ((List.range n).map fun i => feAt sig (s.ent + s.msg + 40 + 72 * i),
      ⟨s.ent + s.msg + 72 * n, 0, s.ok⟩) := by
  rw [← samples_val, ← samples_st sig n s hn]
  rfl

/-! ## Phase 5: the `CH` link -/

/-- The positions of phase 5 from its start `P`: the shift sumcheck, the `in` slices, the second
sumcheck, the `Y` slices, the constant lanes, the end. -/
def chP1 (p : Params) (P : Nat) : Nat := P + 72 * (p.logN + 3 + 6)
def chP2 (p : Params) (P : Nat) : Nat := chP1 p P + p.logN * roundLen 3
def chP3 (p : Params) (P : Nat) : Nat := chP2 p P + 24 * kBits + 72 * ringStages
/-- `n` challenges at `P + 40 + 72i` of the view. -/
def samplesAt (v : Nat → FE) (P n : Nat) : List FE := (List.range n).map fun i => v (P + 40 + 72 * i)

/-! ## Phase 7: the `KS` link -/

/-- The positions of phase 7: the shift sumcheck, the four scalars. -/
def ksP1 (p : Params) (P : Nat) : Nat := P + 72 * (p.ksLog + laneBits)
def ksP2 (p : Params) (P : Nat) : Nat := ksP1 p P + p.ksLog * roundLen 3

end Lvm.Q1

end ScopeLvmQLinkArithRead
