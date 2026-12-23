-- New for lvm6 K1: the tree batch's and the sponge batch's Keccak programs on the v6 transcript
-- (`FORMAT6.md` §4, §6.2 rows 1–10, §6.3), in season 1's DSL at `E2`. Frozen with `Lvm6KStmt`
-- (`docs/lvm6/stages/K1-keccak.md`).
import Lvm6KPackLayer
import LvmE2VZero

/-!
# The v6 Keccak programs (tree batch and sponge core)

Category B (transcribed from `FORMAT6.md` §6.2, §6.3 and leanVM `fdb317982`'s `verify_keccak`, with
the changes BLUEPRINT §2.3 v3 states). Every item of the schedule is one DSL step:

| `FORMAT6.md` | here |
|---|---|
| `E(k)` | `e2Reads k` (16-byte scalars) |
| `K(k)` | `kReads k` (8-byte words, lane 0 of a read) |
| `G(g)` | `e2Sample g`: the nonce (a read), the draw, `powOK g` (lane 2 `< 2^(64−g)`), lanes 0–1 |
| `D(k)` | `dDraws k`: `k` draws with no read and no proof of work |
| `R(n, g)` | one round of `sumcheckE2 g` / `packRoundsN g` |

There is no separator (`e2Sep`) anywhere: `layer6` is K0's `verifyKeccakLayerE2N` without it.

* `kHead6 P base inst output`: rows 6–9 for a batch of `2^(P+4)` rows: `G(3) D(5)` → `r_seg`,
  `r_lane`; `c_st`; leanVM's first claim (`firstClaimSF Shape.v1`: one weight vector for both
  segments); 12 normalized layers; the middle-state opening on slots `base + ℓ` (6 rounds, `c_out`).
* `treeEnd6 P claim`: row 10 of §6.2, the split input end: the constants off the claim, 4 low row
  bits, the top row bit, 6 slot bits, 64 slices, the check with `W(z)` (byte shift `pw^P`, `pw^L`).
* `spongeEnd6 P claim`: row 10 for the sponge (§6.3): 4 low bits, 6 slot bits, slots `25m + ℓ`.
* `treeProg κ`: §6.2 rows 1–10 (`δ`, `ρ`, `D^b`, `u`, `o₄ … o₂₄`, the reduction).
* `spongeCore6 P inst output`, `spCaller6 h`: the sponge core and season 1's caller around it
  (`h` instance coordinates `G(1)` each, 25 output scalars), the row switch replaced by ring
  switching (the slices are returned).
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm.E2V Lvm6.KPack
open Finset

/-! ## Grinds of the tree groups (`P.groups` 0–2; the layer and round grinds are S1's `gC*`) -/

/-- The wiring point `ρ` (numerator 18). -/
abbrev gRho : ℕ := 5
/-- The fold challenge `u` (numerator 1). -/
abbrev gU : ℕ := 1
/-- The segment and lane point `(r_seg, r_lane)` (numerator 6). -/
abbrev gSeg : ℕ := 3

/-! ## Transcript items -/

/-- **A `K` word** (8 bytes, `K(1)`): lane 0 of a read. -/
def kRead : VerifierProgram K := VerifierProgram.readScalar >>= fun x ↦ pure (x.limb 0)

/-- `n` `K` words. -/
def kReads : ℕ → VerifierProgram (List K)
  | 0 => pure []
  | n + 1 => kRead >>= fun x ↦ kReads n >>= fun xs ↦ pure (x :: xs)

/-- **A further draw** (`D(1)`): one draw, no nonce, no proof of work; lanes 0–1. -/
def dDraw : VerifierProgram E2 := VerifierProgram.sampleChallenge >>= fun c ↦ pure (e2OfE c)

/-- `n` further draws. -/
def dDraws : ℕ → VerifierProgram (List E2)
  | 0 => pure []
  | n + 1 => dDraw >>= fun x ↦ dDraws n >>= fun xs ↦ pure (x :: xs)

/-- **A ground group with further draws** (`G(g) D(n)`): `n + 1` coordinates, one nonce. -/
def gPoint (g n : ℕ) : VerifierProgram (List E2) :=
  e2Sample g >>= fun c ↦ dDraws n >>= fun cs ↦ pure (c :: cs)

/-! ## The layers (zero-midstate `16:1` packed RMFE `D = 24, S = 1`, `Shape.tape`, normalized, no separator) -/

/-- The verifier's `iota` term for zero-midstate `D = 24, S = 1` (generalized in `rc`). -/
def iotaGT {F : Type} [Field F] (step : ℕ) (rc : UInt64 → F) : F :=
  rc (Lvm.keccakRC.getD (23 - step) 0)

/-- The verifier's `iota` term on a `KClaim F` (zero-midstate `D = 24, S = 1`). -/
def iotaST {F : Type} [Field F] (step : ℕ) (claim : KClaim F) : F :=
  iotaGT step fun c ↦
    sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none)

/-- The `16:1` packed RMFE first claim for zero-midstate `D = 24, S = 1` (`Shape.tape`):
`mu = eq(inst.take 4)`, `point = inst.drop 4`, output lanes weighted by `r_lane`. -/
def firstClaimT {F : Type} [Field F] [Algebra K F] (inst lanesPt output : List F) : KClaim F :=
  ⟨dotF ((eqKernelF lanesPt).take 25) output, eqKernelF (inst.take 4), inst.drop 4, firstWeightsF lanesPt⟩

/-- **One zero-midstate `16:1` packed RMFE layer** (§6.2 row 8, `Shape.tape`): `E(47)` product,
projection + `ι` check, `G(6)` → `s`, `κ − 4` eq-mode rounds, `11` plain position rounds,
`E(3)`, final check, `G(2)` → `β`. -/
def layer6 (κ step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF Shape.tape κ step claim *
    sumF claim.mu = claim.value) >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate keccakLocalBits none) >>= fun lv ↦
  layerTailE2N claim s vp.2 lv

/-- Layer 0 with vacuous rounds: `layer6` whose position rounds 9–11 (lane bits 2–4) are vacuous (`sumcheckVacE2`): the tree's layer 0,
whose first claim has no weight on a position `j ≥ 2^8`. The messages are still read and the challenges drawn. -/
def layer6K (κ step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF Shape.tape κ step claim *
    sumF claim.mu = claim.value) >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  sumcheckVacE2 gC3 vp.1 4 8 3 >>= fun lv ↦
  layerTailE2N claim s vp.2 lv

/-- The layers `steps`, in order. -/
def layers6 (κ : ℕ) : List ℕ → KClaim E2 → VerifierProgram (KClaim E2)
  | [], claim => pure claim
  | step :: steps, claim => layer6 κ step claim >>= fun c ↦ layers6 κ steps c

/-! ## The weights (closed forms) -/

/-- The byte-shift pull-back of slot `o`'s bit `z` (`Sh`): the input bit it lands on is bit
`z + 8` of lane `o` (`z < 56`) or bit `z − 56` of lane `o + 1`. -/
def shW (w : List E2) (o z : ℕ) : E2 :=
  if z < 56 then w.getD (64 * o + z + 8) 0 else w.getD (64 * (o + 1) + z - 56) 0

/-- `pw^L(o, z)`: the leaf map's pull-back (slots `0 … 3`). -/
def pwL (w : List E2) (o z : ℕ) : E2 := if o < 4 then shW w o z else 0

/-- `pw^P(o, z)`: the parent map's pull-back (slots `0 … 7`). -/
def pwP (w : List E2) (o z : ℕ) : E2 := if o < 8 then shW w o z else 0

/-- The set bits of the parent constants `c^P` (`0x44`, pad at byte 65, `0x80` at byte 135). -/
def cPbits : List ℕ := [2, 6, 520, 1087]

/-- The set bits of the leaf constants `c^L` (`0x48`, pad at byte 33, `0x80` at byte 135). -/
def cLbits : List ℕ := [3, 6, 264, 1087]

/-- `C^t = Σ_j w_j` over the set bits of `c_t`. -/
def cW (w : List E2) (bits : List ℕ) : E2 := (bits.map fun j ↦ w.getD j 0).sum

/-- **The tree input end's weight** of slice `z` (zero-midstate `D = 24, S = 1`, slots `0..7`):
`Σ_{o<8} eq(ϱ_slot, o)·((1+r_top)(1+ϱ_top)·pw^P + r_top·ϱ_top·pw^L)`. -/
def treeWt (rtop ϱtop : E2) (w ϱs : List E2) (z : ℕ) : E2 :=
  ∑ o ∈ range 8, eqAtF ϱs o *
    ((1 + rtop) * (1 + ϱtop) * pwP w o z + rtop * ϱtop * pwL w o z)

/-! ## The reduction -/

/-- What a multi-segment head returns (`KB.kHead6Multi` / `SpOut`). -/
structure HeadOut where
  /-- `r_seg ++ r_lane` (`8` coordinates for `D = 3, S = 8`). -/
  sl : List E2
  /-- The committed share `c_st`. -/
  cst : E2
  /-- The claim after the layers. -/
  claim : KClaim E2
  /-- The middle-state opening's slot point (`8` coordinates for `D = 3, S = 8`). -/
  ϱm : List E2
  /-- The middle-state word `c_out`. -/
  cout : E2

/-- What the zero-midstate tree head returns: `r_lane` (5 coords) and the claim after 24 layers. -/
structure TreeHeadOut where
  /-- `r_lane` (5 coordinates). -/
  lanes : List E2
  /-- The claim after the 24 layers. -/
  claim : KClaim E2

/-- The digest is in four lanes. Draw the same five coordinates, but
    evaluate the lane table on the first two coordinates and three zeros. -/
def digestPt {F : Type} [Zero F] (p : List F) : List F := p.take 2 ++ [0, 0, 0]

/-- **Rows 6–8** for the zero-midstate `16:1` RMFE tree (`D = 24, S = 1`): `G(3) D(4)` → `r_lane`,
the packed first claim, 24 `Shape.tape` RMFE layers, no middle-state opening. -/
def kHead6 (κ : ℕ) (inst output : List E2) : VerifierProgram TreeHeadOut :=
  gPoint gSeg 4 >>= fun lanes ↦
  -- R13: the first claim at `digestPt lanes = (r₀, r₁, 0, 0, 0)`: its weights vanish on every output lane `ℓ ≥ 4`.
  -- Layer 0's position rounds 9–11 vacuous (`layer6K`), then layers 1–23.
  layer6K κ 0 (firstClaimT inst (digestPt lanes) output) >>= fun c0 ↦
  layers6 κ (List.range' 1 23) c0 >>= fun claim ↦
  pure ⟨lanes, claim⟩

/-- What an input end returns: the opening's sumcheck point, the slice point, the 64 slices. -/
structure EndOut where
  /-- The input opening's challenges (8 for `16:1` RMFE zero-midstate tree, 8 for multi-segment sponge). -/
  ϱ : List E2
  /-- The point of the 64 slice claims (`κ + 4` coords for zero-midstate tree, `h + 8` for multi-segment sponge). -/
  pt : List E2
  /-- The slices `s₀ … s₆₃`. -/
  s : List E2

/-- The claim value after the constants come off (`value'`, `16:1` RMFE zero-midstate §6.2). -/
def treeV' (κ : ℕ) (claim : KClaim E2) : E2 :=
  claim.value + sumF claim.mu *
    ((1 + claim.point.getD (κ - 5) 0) * cW claim.weights cPbits +
      claim.point.getD (κ - 5) 0 * cW claim.weights cLbits)

/-- **The tree's input end** (`16:1` RMFE zero-midstate §6.2): the constants off, 8 plain rounds
(4 low row bits + top row bit + 3 slot bits for slots `0..7`), 64 slices, final check. Slice point
on the `M = κ + 4` stack is `lv.1.take 4 ++ claim.point.take (κ - 5) ++ lv.1.drop 4 ++ [0]`. -/
def treeEnd6 (κ : ℕ) (claim : KClaim E2) : VerifierProgram EndOut :=
  sumcheckE2 gC2 (treeV' κ claim) 3 (List.replicate 8 none) >>= fun lv ↦
  e2Reads 64 >>= fun s ↦
  VerifierProgram.require (multilinearEvalF claim.mu (lv.1.take 4) *
    ∑ z ∈ range 64, treeWt (claim.point.getD (κ - 5) 0)
      (lv.1.getD 4 0) claim.weights (lv.1.drop 5) z * s.getD z 0 = lv.2) >>= fun _ ↦
  pure ⟨lv.1, lv.1.take 4 ++ claim.point.take (κ - 5) ++ lv.1.drop 4 ++ [0], s⟩

/-! ## The tree batch (§6.2) -/

/-- What the tree batch returns. -/
structure TreeOut where
  /-- `δ₀ … δ₃` (row 1). -/
  δ : List K
  /-- `ρ ∈ E^(κ−1)` (row 2). -/
  ρ : List E2
  /-- `D⁰₀ … D⁰₃, D¹₀ … D¹₃` (row 3). -/
  dd : List E2
  /-- `u` (row 4). -/
  u : E2
  /-- `o₀ … o₂₄`: `o_m = (1+u)·D⁰_m + u·D¹_m` for `m < 4`, then row 5's `o₄ … o₂₄`. -/
  o : List E2
  /-- Rows 6–8 (`D = 24, S = 1`, `Shape.tape`). -/
  hd : TreeHeadOut
  /-- Row 10 (8 rounds + 64 slices). -/
  en : EndOut

/-- `o_m = (1+u)·D⁰_m + u·D¹_m`, `m < 4` (row 4). -/
def oLow (u : E2) (dd : List E2) : List E2 :=
  (List.range 4).map fun m ↦ (1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0

/-- **The tree batch** for `2^κ` heap rows (`κ = logN + 1`, zero-midstate `16:1` RMFE `D = 24, S = 1`). -/
def treeProg (κ : ℕ) : VerifierProgram TreeOut :=
  kReads 4 >>= fun δ ↦
  gPoint gRho (κ - 2) >>= fun ρ ↦
  e2Reads 8 >>= fun dd ↦
  e2Sample gU >>= fun u ↦
  e2Reads 21 >>= fun o' ↦
  kHead6 κ (u :: ρ) (oLow u dd ++ o') >>= fun hd ↦
  treeEnd6 κ hd.claim >>= fun en ↦
  pure ⟨δ, ρ, dd, u, oLow u dd ++ o', hd, en⟩

/-- What the multi-segment sponge caller returns: `r`, the 25 output scalars, the core's output. -/
abbrev SpOut : Type := List E2 × List E2 × (HeadOut × EndOut)

end Lvm6.K
